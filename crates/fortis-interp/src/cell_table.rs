//! Generational slot table for cell addresses (replacing `Rc`).
//!
//! Each `Cell<C>` has a single owner, and its `Addr<C>` is a copyable
//! number packing a slot index and a generation. Closing increments the
//! generation, so a stale address never becomes valid again even after
//! the slot is reused for a new cell (D10). This module is agnostic to
//! language values and message layouts: `S` is cell state and `M` is a
//! message.

use std::collections::VecDeque;
use std::fmt;

/// Cell address: slot index and generation packed into one `u64`.
///
/// The upper 32 bits hold the slot index and the lower 32 bits hold the
/// generation. Generation `0` is never issued, so `CellAddr::default()` is never alive.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct CellAddr(u64);

impl CellAddr {
    /// Packs a slot index and generation into an address.
    pub const fn pack(slot: u32, generation: u32) -> CellAddr {
        CellAddr(((slot as u64) << 32) | generation as u64)
    }

    /// Returns the slot index in the table.
    pub const fn slot(self) -> u32 {
        (self.0 >> 32) as u32
    }

    /// Returns the slot generation.
    pub const fn generation(self) -> u32 {
        self.0 as u32
    }

    /// Unpacks the address into `(slot, generation)`.
    pub const fn unpack(self) -> (u32, u32) {
        (self.slot(), self.generation())
    }
}

impl fmt::Display for CellAddr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.slot(), self.generation())
    }
}

impl fmt::Debug for CellAddr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CellAddr({}:{})", self.slot(), self.generation())
    }
}

/// Table error using the same codes as Fortis runtime faults.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CellError {
    /// `R1009`: the address outlived its closed cell.
    Stopped,
    /// `R1008`: the cell is busy and cannot be re-entered.
    Busy,
    /// Attempted to finish closing while messages remain queued (D6).
    Pending,
}

/// Contents of a table slot.
#[derive(Debug)]
enum Slot<S, M> {
    /// Free slot: the next cell placed here receives this generation.
    Free { generation: u32 },
    /// Active cell slot.
    Live {
        generation: u32,
        state: S,
        waiting: VecDeque<M>,
        /// Closing in progress: entry is closed, queued messages still drain.
        closing: bool,
    },
    /// Generations exhausted: the slot is permanently retired (D10).
    Retired,
}

/// Cell slots and their generations.
///
/// `S` is cell state and `M` is a queued message. The table attaches no
/// semantics to state values or message execution.
#[derive(Debug)]
pub struct CellTable<S, M> {
    slots: Vec<Slot<S, M>>,
    /// Indices of free slots available for reuse by new cells.
    free: Vec<u32>,
}

impl<S, M> Default for CellTable<S, M> {
    fn default() -> Self {
        CellTable {
            slots: Vec::new(),
            free: Vec::new(),
        }
    }
}

impl<S, M> CellTable<S, M> {
    /// Creates an empty slot table.
    pub fn new() -> Self {
        CellTable::default()
    }

    /// Allocates a cell with `state` and returns its address.
    ///
    /// Freed slots are reused with an incremented generation; once a slot
    /// reaches `u32::MAX`, it is retired permanently so no stale address can
    /// ever come back to life (D10, E2, E3).
    pub fn create(&mut self, state: S) -> CellAddr {
        if let Some(index) = self.free.pop() {
            let generation = match &self.slots[index as usize] {
                Slot::Free { generation } => *generation,
                _ => unreachable!("a slot in the free list is free"),
            };
            self.slots[index as usize] = Slot::Live {
                generation,
                state,
                waiting: VecDeque::new(),
                closing: false,
            };
            return CellAddr::pack(index, generation);
        }
        let index = u32::try_from(self.slots.len())
            .expect("the slot index fits in 32 bits");
        self.slots.push(Slot::Live {
            generation: 1,
            state,
            waiting: VecDeque::new(),
            closing: false,
        });
        CellAddr::pack(index, 1)
    }

    /// Returns `true` if the cell is live and its generation matches `addr`.
    pub fn is_alive(&self, addr: CellAddr) -> bool {
        matches!(
            self.slots.get(addr.slot() as usize),
            Some(Slot::Live { generation, .. })
                if *generation == addr.generation()
        )
    }

    /// Total number of slots created (live, free, and retired).
    pub fn slots(&self) -> usize {
        self.slots.len()
    }

    /// Number of currently live cells.
    pub fn alive_slots(&self) -> usize {
        self.slots
            .iter()
            .filter(|slot| matches!(slot, Slot::Live { .. }))
            .count()
    }

    /// Looks up the live slot for `addr`.
    fn slot(&self, addr: CellAddr) -> Result<&Slot<S, M>, CellError> {
        let slot = self
            .slots
            .get(addr.slot() as usize)
            .ok_or(CellError::Stopped)?;
        let alive = matches!(
            slot,
            Slot::Live { generation, .. }
                if *generation == addr.generation()
        );
        if alive {
            Ok(slot)
        } else {
            Err(CellError::Stopped)
        }
    }

    fn slot_mut(
        &mut self,
        addr: CellAddr,
    ) -> Result<&mut Slot<S, M>, CellError> {
        let slot = self
            .slots
            .get_mut(addr.slot() as usize)
            .ok_or(CellError::Stopped)?;
        let alive = matches!(
            slot,
            Slot::Live { generation, .. }
                if *generation == addr.generation()
        );
        if alive {
            Ok(slot)
        } else {
            Err(CellError::Stopped)
        }
    }

    /// Returns a shared reference to the cell state for `addr`.
    ///
    /// Closed or stale addresses return `CellError::Stopped` (`R1009`);
    /// closing cells deny access with `CellError::Busy` (`R1008`).
    pub fn resolve(&self, addr: CellAddr) -> Result<&S, CellError> {
        match self.slot(addr)? {
            Slot::Live {
                state,
                closing: false,
                ..
            } => Ok(state),
            _ => Err(CellError::Busy),
        }
    }

    /// Returns a mutable reference to the cell state under the same rules.
    pub fn resolve_mut(
        &mut self,
        addr: CellAddr,
    ) -> Result<&mut S, CellError> {
        match self.slot_mut(addr)? {
            Slot::Live {
                state,
                closing: false,
                ..
            } => Ok(state),
            _ => Err(CellError::Busy),
        }
    }

    /// Appends a message to the queue. Busy cells still accept queued
    /// messages, preserving FIFO order for self-sends (E4).
    pub fn enqueue(
        &mut self,
        addr: CellAddr,
        message: M,
    ) -> Result<(), CellError> {
        let slot = self.slot_mut(addr)?;
        let Slot::Live { waiting, .. } = slot else {
            unreachable!("a checked slot is `Live`");
        };
        waiting.push_back(message);
        Ok(())
    }

    /// Pops the next queued message, or `None` if the queue is empty.
    pub fn pop_next(
        &mut self,
        addr: CellAddr,
    ) -> Result<Option<M>, CellError> {
        let slot = self.slot_mut(addr)?;
        let Slot::Live { waiting, .. } = slot else {
            unreachable!("a checked slot is `Live`");
        };
        Ok(waiting.pop_front())
    }

    /// Marks the cell as closing: new entry stops while queued messages drain.
    pub fn begin_close(
        &mut self,
        addr: CellAddr,
    ) -> Result<(), CellError> {
        let slot = self.slot_mut(addr)?;
        let Slot::Live { closing, .. } = slot else {
            unreachable!("a checked slot is `Live`");
        };
        *closing = true;
        Ok(())
    }

    /// Finishes closing the cell: drops state, bumps the generation, and
    /// renders old addresses `CellError::Stopped` (D6).
    ///
    /// Returns `CellError::Pending` if messages remain in the queue, since
    /// closing now would drop accepted messages.
    pub fn finish_close(
        &mut self,
        addr: CellAddr,
    ) -> Result<(), CellError> {
        let slot = self.slot(addr)?;
        let Slot::Live {
            generation,
            waiting,
            ..
        } = slot
        else {
            unreachable!("a checked slot is `Live`");
        };
        if !waiting.is_empty() {
            return Err(CellError::Pending);
        }
        let next = generation.checked_add(1);
        let index = addr.slot() as usize;
        self.slots[index] = match next {
            Some(generation) => {
                self.free.push(addr.slot());
                Slot::Free { generation }
            }
            None => Slot::Retired,
        };
        Ok(())
    }

    /// Closes a cell whose message queue is empty.
    pub fn close(&mut self, addr: CellAddr) -> Result<(), CellError> {
        self.begin_close(addr)?;
        self.finish_close(addr)
    }
}

/// Single cell owner tracked within a scope.
#[derive(Debug)]
struct Owner {
    addr: CellAddr,
    /// Whether this owner has already been closed (explicitly or on exit).
    closed: bool,
}

/// Cell owners belonging to a single lexical block.
///
/// An owner is recorded on creation and closed on block exit in LIFO
/// order (C1, C6). Moving ownership to another binding in the same
/// block keeps the same address (C4).
#[derive(Debug, Default)]
pub struct ScopeOwners {
    owners: Vec<Owner>,
}

impl ScopeOwners {
    /// Registers a new owner in this block.
    pub fn own(&mut self, addr: CellAddr) {
        self.owners.push(Owner {
            addr,
            closed: false,
        });
    }

    /// Transfers ownership to another binding in the same block (C4).
    ///
    /// The address stays the same, no duplicate entry is created, and the
    /// cell is still closed exactly once.
    pub fn move_owner(&mut self, addr: CellAddr) -> CellAddr {
        debug_assert!(
            self.owners
                .iter()
                .any(|owner| owner.addr == addr && !owner.closed),
            "moving an unregistered owner"
        );
        addr
    }

    /// Marks an owner as explicitly closed (`c.drain();`) so block exit
    /// will not close it a second time.
    pub fn drain(&mut self, addr: CellAddr) -> bool {
        match self.owners.iter_mut().find(|o| o.addr == addr) {
            Some(owner) if !owner.closed => {
                owner.closed = true;
                true
            }
            _ => false,
        }
    }

    /// Returns live owners in LIFO closing order.
    ///
    /// Each returned owner is marked closed so repeated exits of the same
    /// block are no-ops.
    pub fn leave(&mut self) -> Vec<CellAddr> {
        let mut live = Vec::new();
        for owner in self.owners.iter_mut().rev() {
            if !owner.closed {
                owner.closed = true;
                live.push(owner.addr);
            }
        }
        self.owners.clear();
        live
    }
}

/// Stack of cell owners across active blocks.
///
/// Blocks are pushed on entry and popped on every exit path (normal,
/// `return`, `break`, `continue`, `.or_return()`) (C12). Blocks with
/// no created owners have nothing to close (C14).
#[derive(Debug, Default)]
pub struct OwnerStack {
    scopes: Vec<ScopeOwners>,
}

impl OwnerStack {
    /// Creates an empty owner stack.
    pub fn new() -> Self {
        OwnerStack::default()
    }

    /// Enters a new block scope.
    pub fn enter(&mut self) {
        self.scopes.push(ScopeOwners::default());
    }

    /// Registers an owner in the innermost block.
    pub fn own(&mut self, addr: CellAddr) {
        self.current().own(addr);
    }

    /// Moves ownership within the innermost block, keeping the address (C4).
    pub fn move_owner(&mut self, addr: CellAddr) -> CellAddr {
        self.current().move_owner(addr)
    }

    /// Marks an owner as drained in the block where it was registered.
    pub fn drain(&mut self, addr: CellAddr) -> bool {
        for scope in self.scopes.iter_mut().rev() {
            if scope.drain(addr) {
                return true;
            }
        }
        false
    }

    /// Leaves the innermost block and returns live owners in LIFO order.
    pub fn leave(&mut self) -> Vec<CellAddr> {
        match self.scopes.pop() {
            Some(mut scope) => scope.leave(),
            None => Vec::new(),
        }
    }

    /// Leaves the innermost block, closing owners in LIFO order and keeping
    /// the first fault as primary (D5).
    ///
    /// All remaining owners are still closed even if an earlier close fails.
    pub fn leave_closing<E>(
        &mut self,
        mut close: impl FnMut(CellAddr) -> Result<(), E>,
    ) -> Result<(), E> {
        let owners = self.leave();
        let mut first = None;
        for addr in owners {
            if let Err(error) = close(addr) {
                if first.is_none() {
                    first = Some(error);
                }
            }
        }
        match first {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }

    fn current(&mut self) -> &mut ScopeOwners {
        self.scopes.last_mut().expect("an owner exists only inside a block")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Table = CellTable<i32, &'static str>;

    fn table() -> Table {
        Table::new()
    }

    fn close(table: &mut Table, addr: CellAddr) {
        table.close(addr).expect("пустая ячейка закрывается");
    }

    #[test]
    fn address_is_a_slot_and_a_generation() {
        let addr = CellAddr::pack(3, 7);
        assert_eq!(addr.unpack(), (3, 7));
        assert_eq!(addr.slot(), 3);
        assert_eq!(addr.generation(), 7);
        assert_eq!(addr.to_string(), "3:7");
        assert_eq!(format!("{addr:?}"), "CellAddr(3:7)");
        assert_ne!(CellAddr::pack(1, 2), CellAddr::pack(2, 1));
        assert_eq!(CellAddr::default().generation(), 0);
    }

    #[test]
    fn c1_an_unused_owner_closes_once_on_block_exit() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        let c = table.create(1);
        owners.own(c);
        assert_eq!(owners.leave(), vec![c]);
        close(&mut table, c);
        assert!(!table.is_alive(c));
        assert_eq!(owners.leave(), Vec::new());
    }

    #[test]
    fn c4_a_move_keeps_the_address_and_one_close() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        let owner = table.create(1);
        owners.own(owner);
        let moved = owners.move_owner(owner);
        assert_eq!(moved, owner);
        assert!(table.is_alive(moved));
        assert_eq!(owners.leave(), vec![owner]);
        close(&mut table, owner);
        assert!(!table.is_alive(owner));
    }

    #[test]
    fn c6_two_cells_close_lifo_and_release_their_slots() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        let a = table.create(1);
        owners.own(a);
        let b = table.create(2);
        owners.own(b);
        assert_eq!(owners.leave(), vec![b, a]);
        close(&mut table, b);
        close(&mut table, a);
        assert!(!table.is_alive(a));
        assert!(!table.is_alive(b));
        let c = table.create(3);
        assert_eq!(table.slots(), 2);
        assert!(!table.is_alive(a));
        assert!(!table.is_alive(b));
        assert!(table.is_alive(c));
    }

    #[test]
    fn c7_a_thousand_cells_do_not_grow_the_table() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        for _ in 0..1000 {
            owners.enter();
            let c = table.create(0);
            owners.own(c);
            for addr in owners.leave() {
                close(&mut table, addr);
            }
        }
        assert_eq!(table.slots(), 1);
    }

    #[test]
    fn c12_an_early_exit_closes_before_the_block_ends() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        owners.enter();
        let c = table.create(1);
        owners.own(c);
        let early = owners.leave();
        assert_eq!(early, vec![c]);
        close(&mut table, c);
        assert!(!table.is_alive(c));
        assert_eq!(owners.leave(), Vec::new());
    }

    #[test]
    fn c12_a_drained_owner_does_not_close_twice() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        let c = table.create(1);
        owners.own(c);
        assert!(owners.drain(c));
        close(&mut table, c);
        assert!(!table.is_alive(c));
        assert_eq!(owners.leave(), Vec::new());
    }

    #[test]
    fn c14_a_branch_without_a_cell_closes_nothing() {
        let mut owners = OwnerStack::new();
        owners.enter();
        assert!(owners.leave().is_empty());
        assert!(!owners.drain(CellAddr::pack(0, 1)));
    }

    #[test]
    fn d5_the_first_fault_during_closing_stays_primary() {
        let mut owners = OwnerStack::new();
        owners.enter();
        let first = CellAddr::pack(0, 1);
        let second = CellAddr::pack(1, 1);
        owners.own(first);
        owners.own(second);
        let mut closed = Vec::new();
        let got: Result<(), &str> = owners.leave_closing(|addr| {
            closed.push(addr);
            if addr == second {
                Err("главная")
            } else {
                Ok(())
            }
        });
        assert_eq!(closed, vec![second, first]);
        assert_eq!(got, Err("главная"));
    }

    #[test]
    fn d6_close_plays_the_queue_before_the_door_shuts() {
        let mut table = table();
        let c = table.create(0);
        table.enqueue(c, "первое").unwrap();
        table.enqueue(c, "второе").unwrap();
        table.begin_close(c).unwrap();
        assert_eq!(table.pop_next(c), Ok(Some("первое")));
        assert_eq!(table.pop_next(c), Ok(Some("второе")));
        table.finish_close(c).unwrap();
        assert!(!table.is_alive(c));
        assert_eq!(table.resolve(c), Err(CellError::Stopped));
    }

    #[test]
    fn d6_the_door_does_not_shut_on_a_full_queue() {
        let mut table = table();
        let c = table.create(0);
        table.enqueue(c, "письмо").unwrap();
        assert_eq!(table.finish_close(c), Err(CellError::Pending));
        assert!(table.is_alive(c));
        assert_eq!(table.pop_next(c), Ok(Some("письмо")));
        close(&mut table, c);
    }

    #[test]
    fn d6_closing_drops_the_state() {
        use std::cell::Cell;
        use std::rc::Rc;

        struct Watched(Rc<Cell<bool>>);
        impl Drop for Watched {
            fn drop(&mut self) {
                self.0.set(true);
            }
        }

        let mut table: CellTable<Watched, ()> = CellTable::new();
        let gone = Rc::new(Cell::new(false));
        let c = table.create(Watched(Rc::clone(&gone)));
        assert!(!gone.get());
        table.close(c).unwrap();
        assert!(gone.get());
    }

    #[test]
    fn e1_a_stopped_address_is_never_read() {
        let mut table = table();
        let c = table.create(1);
        close(&mut table, c);
        assert!(!table.is_alive(c));
        assert_eq!(table.resolve(c), Err(CellError::Stopped));
        let late = table.enqueue(c, "поздно");
        assert_eq!(late, Err(CellError::Stopped));
        assert_eq!(table.pop_next(c), Err(CellError::Stopped));
    }

    #[test]
    fn e2_a_reused_slot_kills_the_old_address() {
        let mut table = table();
        let old = table.create(1);
        close(&mut table, old);
        let new = table.create(2);
        assert_eq!(old.slot(), new.slot());
        assert_eq!(new.generation(), old.generation() + 1);
        assert_ne!(old, new);
        assert_eq!(table.resolve(old), Err(CellError::Stopped));
        assert_eq!(table.resolve(new), Ok(&2));
    }

    #[test]
    fn e3_an_exhausted_generation_retires_the_slot() {
        let mut table = table();
        let first = table.create(1);
        close(&mut table, first);
        table.slots[0] = Slot::Free {
            generation: u32::MAX - 1,
        };
        let last = table.create(2);
        assert_eq!(last.generation(), u32::MAX - 1);
        close(&mut table, last);
        let max = table.create(3);
        assert_eq!(max.generation(), u32::MAX);
        close(&mut table, max);
        assert!(!table.is_alive(max));
        assert_eq!(table.resolve(max), Err(CellError::Stopped));
        let fresh = table.create(4);
        assert_ne!(fresh.slot(), max.slot());
        assert_eq!(table.slots(), 2);
        assert!(table.is_alive(fresh));
    }

    #[test]
    fn e4_messages_keep_the_order_they_came() {
        let mut table = table();
        let c = table.create(0);
        table.enqueue(c, "раз").unwrap();
        table.enqueue(c, "два").unwrap();
        assert_eq!(table.pop_next(c), Ok(Some("раз")));
        assert_eq!(table.pop_next(c), Ok(Some("два")));
        assert_eq!(table.pop_next(c), Ok(None));
    }
}
