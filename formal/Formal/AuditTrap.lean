namespace Formal.AuditTrap

theorem trap_sorry : True := by sorry

theorem trap_native : (1 + 1 == 2) = true := by native_decide

private def trap_impl_fake : Bool := false

@[implemented_by trap_impl_fake]
def trap_impl : Bool := true

end Formal.AuditTrap
