import Lean

/-!
TCB axiom and modifier auditor for `formal`.
Verifies that every specification and proof declaration relies only on allowed
foundational axioms and no unsafe/partial/extern/implemented_by
shortcuts. Semantic adequacy of `Formal.Spec.*` and theorem statements is
checked separately by spec review, witness/negative theorems, and `diff-rust`.
-/

open Lean

namespace Formal.Audit

private def contractsTheorems : List Name := [
  `widen_extensive, `widen_monotone, `widen_idempotent,
  `pure_permits_only_panic, `pure_implies_no_alloc, `parallel_implies_thread_safe,
  `accepts_refl, `accepts_trans_ground,
  `common_accepts_left, `common_accepts_right,
  `common_accepts_left_ground, `common_accepts_right_ground,
  `common_keeps_write_left, `common_keeps_write_right,
  `substituted_empty_eq, `substituted_io_permits_fs,
  `substituted_ffi_no_alloc_forbids_alloc, `substituted_preserves_callee_forbids,
  `valid_fromEffects, `valid_substituted, `valid_common, `forbids_disjoint_permits,
  `pure_forbids_write, `pure_rejects_no_alloc,
  `idempotent_not_thread_safe, `no_capture_not_implied_by_pure, `accepts_chain_witness,
  `accepts_not_transitive_open
]

private def graphTheorems : List Name := [
  `outlives_refl, `outlives_trans, `outlives_antisymm, `outlives_not_symm,
  `reachable_is_fixpoint, `reachable_sound, `reachable_least,
  `store_before_load_not_live_in, `loop_witness, `endsOnEdge_spec, `lastNeeded_spec,
  `leaves_empty_sound, `leaves_witness_invalid, `escaping_store_reported
]

private def decimalTheorems : List Name := [
  `pow10_inI128, `add_valid, `sub_valid, `mul_valid, `rem_valid, `div_valid,
  `div_none_iff, `div_some_iff, `divFast_valid, `nextDigit_eq, `longDiv_eq,
  `divSlow_eq_div, `divFast_eq_div, `divRun_eq_div, `div_wide_witness,
  `add_exact, `sub_exact, `mul_exact, `div_no_min_div_neg_one, `div_bump_no_overflow,
  `keyEq_refl, `keyEq_iff_canon_eq, `keyCmp_exact, `keyCmp_swap, `keyCmp_trans,
  `keyCmp_eq_iff_keyEq, `div_by_zero_none, `rem_by_zero_none, `mul_scale_overflow_none,
  `div_min_divisor_rounds_to_zero, `add_tenth_fifth_exact, `div_half_away_from_zero_witness,
  `sticky_round_correct
]

private def trapTheorems : List Name := [
  `reason_code_roundtrip, `reason_code_injective, `reason_name_injective,
  `reason_id_injective, `retired_r1013_absent, `cause_new_only_cause_channel,
  `cause_new_site_fits,
  `trap_only_never_cause, `cause_new_reason_roundtrip, `receivedAt_sets_first,
  `receivedAt_preserves_first, `receivedAt_chain_keeps_first, `receivedAt_oob_noop,
  `receivedAt_preserves_code_and_site, `cause_pack_unpack,
  `cause_lifecycle_witness
]

private def layoutTheorems : List Name := [
  `size_add_comm, `size_add_zero_left, `size_add_unknown_absorbs, `size_add_valid,
  `size_max_comm, `size_max_idemp, `size_max_assoc, `tagBytes_sufficient,
  `tagBytes_boundaries, `optionalSize_least_nine, `fieldOffsetsFrom_length,
  `fieldOffsets_length, `fieldOffsets_none_sticky, `fieldOffsets_non_overlapping,
  `size_add_overflow_is_unknown, `layout_witness
]

private def capabilitiesTheorems : List Name := [
  `ordered_implies_equatable_closed, `hasCapability_subst_sound,
  `subst_id, `subst_comp, `copyable_not_holdsCell_closed,
  `fn_noCapture_copyable_holdsCell_caveat, `copyable_not_holdsFn_capturing,
  `fn_never_equatable, `fn_never_ordered, `refIssue_rejects_scalar,
  `refIssue_rejects_cell, `refIssue_rejects_ptr, `refIssue_allows_list,
  `ptrAllowed_rejects_nested_ptr, `ptrAllowed_rejects_ref_and_fn,
  `capabilities_subst_witness
]

private def arenaTheorems : List Name := [
  `lowerBlock_nil, `blockExits_append, `blockExits_eq_false_iff,
  `lowerBlock_append_ge, `lowerBlock_append_eq_of_blockExits_false,
  `lowerBlock_ifDyn_le_append_left, `lowerBlock_ifDyn_le_append_right,
  `lowerBlock_ifKnown_true_le_append, `lowerBlock_ifKnown_false_le_append,
  `execBlock_exited_implies_blockExits,
  `lowerBlock_le_exec, `e5009_sound, `lowerBlock_app_le,
  `lowerBlock_stops_at_exit, `lowerStmt_ifDyn_le_left,
  `lowerStmt_ifDyn_le_right, `lowerStmt_ifKnown_true,
  `lowerStmt_ifKnown_false, `lowerStmt_while_ignores_body,
  `lowerStmt_undo_zero, `if_or_exit_still_sound,
  `e5009_rejects_witness, `e5009_accepts_under_cap_witness,
  `while_exit_sound_witness
]

private def freeingTheorems : List Name := [
  `freeing_untouched_only_entry, `freeing_entry_iff_untouched,
  `freeing_all_same_binding, `freeing_onEdge_dead_in_target,
  `freeing_onEdge_succ_exists, `freeing_after_from_lastNeeded_not_live_out,
  `freeing_skips_given_lastNeeded, `overwritten_precedes_store,
  `overwritten_not_given, `freeing_given_read_not_freed_counterexample,
  `freeing_overwrite_witness, `freeing_loop_edge_witness
]

private def movesTheorems : List Name := [
  `fieldPathsOverlap_refl, `fieldPathsOverlap_symm,
  `fieldPathsOverlap_nil_left, `fieldPathsOverlap_iff_prefix,
  `recordMoved_preserves_antichain, `recordMoved_blocks_inserted,
  `recordMoved_monotone_blocked, `recordWhole_eq_singleton,
  `mergeMoved_preserves_antichain, `mergeMoved_blocked_iff,
  `assignField_whole_clears, `assignField_ancestor_moved_none,
  `assignField_restores_field, `pathsOverlap_refl, `pathsOverlap_symm,
  `pathsOverlap_distinct_fields_false, `sibling_field_not_blocked_witness,
  `parent_absorbs_child_witness, `pathsOverlap_indices_conservative_witness,
  `undo_hits_every_element, `carrier_projection_keeps_conflict,
  `mayLeave_append, `owner_never_leaves
]

private def lostCostTheorems : List Name := [
  `carries_optional_unit_true, `carries_optional_nonUnit_true,
  `carries_non_optional_false, `tail_answer_never_thrownAway,
  `leaving_never_thrownAway, `thrownAway_iff,
  `compound_assign_never_overwrittenUnread,
  `read_between_prevents_overwrittenUnread,
  `rhs_self_read_prevents_overwrittenUnread,
  `overwritten_unread_witness,
  `discard_between_prevents_overwrittenUnread_witness,
  `let_between_reading_prevents_overwrittenUnread_witness,
  `requestsMemory_iff, `indirection_allowed_under_noAlloc,
  `allocation_and_copy_rejected_under_noAlloc,
  `shared_optional_transparent, `shared_classification_witness
]

private def constSpecTheorems : List Name := [
  `constOrderValid_iff, `constAllowed_iff, `const_dep_strict_decrease,
  `const_deps_acyclic, `constOrderValid_false_of_dep_ge,
  `const_self_ref_rejected, `const_forward_ref_rejected,
  `const_non_pure_rejected, `const_non_const_name_rejected,
  `const_order_valid_witness,
  `insertSpec_mem_iff, `insertSpec_contains_self, `insertSpec_eq_self_of_mem,
  `insertSpec_preserves_nodup, `insertSpec_idempotent, `insertSpec_monotone_mem,
  `mergeSpecs_mem_iff, `mergeSpecs_preserves_nodup,
  `mergeSpecs_monotone_left, `mergeSpecs_monotone_right, `mergeSpecs_self,
  `spec_dedup_witness,
  `expandStep_mem_iff, `expandStep_preserves_nodup, `expandStep_extensive,
  `expandStep_monotone, `expandFuel_preserves_nodup, `expandFuel_extensive,
  `expandFuel_fixed, `expandFuel_reaches_fixpoint_of_eq,
  `insertSpec_length_le, `insertSpec_length_of_not_mem,
  `stepSpec_duplicate_skipped, `stepSpec_limit_seen_rejects,
  `stepSpec_limit_checked_rejects, `stepSpec_accepted_preserves_nodup,
  `stepSpec_accepted_preserves_bound, `stepSpec_limit_witness,
  `canSee_iff, `pub_visible_everywhere, `sameModule_sees_all,
  `private_visible_in_same_module, `priv_hidden_outside_module,
  `pkg_hidden_externally, `unspecified_hidden_in_scenario,
  `canSee_monotone,
  `visibility_monotone_witness, `cell_field_hidden_externally
]

private def writeProofTheorems : List Name := [
  `origin_owned_not_external, `origin_borrowed_is_external,
  `origin_unknown_is_external, `summary_le_refl, `summary_le_trans,
  `join_le_left, `join_le_right, `propagateOne_extensive,
  `propagateOne_includes_direct, `failClosedUnknown_writes_external,
  `originOrUnknown_none_is_external, `localOwned_not_external_write,
  `pureAllows_iff, `hasWrite_bit20_not_bit0, `conditional_discharge_sound,
  `conditional_unresolved_fail_closed,
  `r1_foreign_call_independent_of_local_summaries,
  `r1_foreign_unknown_fail_closed, `boundaryOrigins_external,
  `r1_declared_mut_param_witness, `call_chain_and_mutual_recursion_write_witness,
  `encloses_refl, `encloses_parent, `encloses_trans, `encloses_antisymm,
  `globalConst_always_allowed, `enumSymbol_always_allowed,
  `temporary_always_allowed, `same_scope_allowed,
  `inner_scope_rejected, `shadow_inner_scope_rejected,
  `invariantValid_iff, `nested_arena_and_root_invariant_witness
]

private def layoutRecTheorems : List Name := [
  `measureTy_valid, `measureTy_optional_eq, `measureTy_optional_ge_nine,
  `measureTy_record_nil, `measureTy_record_cons,
  `measureTy_record_unknown_absorbs, `measureTy_enum_empty,
  `measureTy_enum_ge_tag, `recordOffsets_length,
  `recordOffsets_non_overlapping, `measureTy_nested_struct_witness,
  `measureTy_optional_overflow_unknown_witness,
  `measureTy_record_overflow_unknown_witness,
  `measureTy_dynamic_distinct_from_unknown_witness
]

private def freeingViewsTheorems : List Name := [
  `mem_viewsOf_iff, `mem_ownersOf_iff, `empty_views_eq_plain,
  `neededWithViews_of_self, `neededWithViews_of_view,
  `freeingWithViews_untouched_only_entry,
  `freeingWithViews_entry_iff_untouched,
  `freeingWithViews_all_same_binding,
  `freeingWithViews_never_while_view_live,
  `freeingWithViews_onEdge_dead_owner_and_views,
  `freeingWithViews_onEdge_succ_exists,
  `freeingWithViews_monotone_views,
  `freeingWithViews_overwritten_precedes_store,
  `view_delays_owner_freeing_witness,
  `viewsClosure_contains_owner,
  `viewClosed_protects_transitive_view,
  `viewsClosure_two_hop_witness
]

private def freeingRegTheorems : List Name := [
  `usedUntil_ge_at, `usedUntil_lt_end, `usedUntil_no_dest,
  `usedUntil_respects_direct_use, `usedUntil_respects_view_use,
  `neededUntil_ge_last, `neededUntil_lt_end, `neededUntil_no_dests_eq_last,
  `usedUntil_le_neededUntil, `freeingReg_untouched_only_entry,
  `freeingReg_entry_iff_untouched, `freeingReg_all_same_binding,
  `freeingReg_never_while_view_live, `freeingReg_onEdge_dead_owner_and_views,
  `freeingReg_onEdge_succ_exists,
  `freeingReg_overwritten_strictly_precedes_store,
  `freeingReg_no_regs_eq_freeingViews, `reg_use_delays_freeing_witness,
  `view_reg_chain_delays_freeing_witness,
  `non_view_reg_stops_chain_witness,
  `overwrite_reg_use_delays_but_precedes_store_witness,
  `overwrite_then_return_witness, `foreign_read_delays_freeing_witness
]

private def userContractsTheorems : List Name := [
  `envLookup_bind_same, `envLookup_bind_ne, `eval_intLit, `eval_boolLit,
  `eval_ite_true, `eval_ite_false, `eval_letIn, `eval_and_true_iff,
  `eval_or_true_iff, `eval_not_true_iff, `allHold_nil, `allHold_cons,
  `allHold_append, `substOne_avoids_capture, `eval_letIn_shadow_sound,
  `eval_wrapArgs, `wrapArgs_isolates_callee,
  `wrapArgs_preserves_caller_reads, `callVC_sound, `vc_sound,
  `callVC_iff_obligations, `callVC_monotone_assumptions,
  `branch_guard_satisfies_requires, `safeDivReq_iff,
  `safeDiv_nonzero_vc_sound, `divide_guarded_call_witness,
  `positive_sum_requires_witness,
  `inI64Bool_iff, `i64CheckedAdd_in_bounds, `i64CheckedSub_in_bounds,
  `i64CheckedMul_in_bounds, `i64CheckedNeg_in_bounds,
  `i64CheckedDiv_in_bounds, `i64CheckedMod_in_bounds,
  `i64CheckedAdd_overflow_none, `i64CheckedNeg_min_none,
  `i64CheckedDiv_zero_none, `i64CheckedMod_zero_none,
  `i64CheckedDiv_min_neg1_none, `i64CheckedMod_min_neg1_zero,
  `i64CheckedAdd_eq_of_inI64, `i64CheckedSub_eq_of_inI64,
  `i64CheckedMul_eq_of_inI64, `eval_add64_eq_of_inI64,
  `eval_sub64_eq_of_inI64, `eval_mul64_eq_of_inI64,
  `eval_three_valued_sound,
  `eval_tdiv_neg_witness, `eval_tmod_neg_witness,
  `eval_add64_overflow_none, `entry_condition_even_witness,
  `evalResult_ok_iff_holds, `guard_removal_preserves, `guard_removal_iff_ok,
  `callVC_guards_removable, `guard_removal_fault_witness,
  `guard_removal_uses_earlier_guards,
  `runGuards_done_iff, `call_eq_runBody, `call_returned_entered,
  `call_entered_not_rejected, `exitVC_sound, `learned_sound,
  `erasure_preserves_call, `erasure_equals_checked, `eval_congr_reads,
  `postResult_congr_reads,
  `usable_fact_holds, `write_invalidates_fact, `unrelated_write_keeps_fact,
  `stale_fact_witness, `guardedFn_exitVC, `rejected_entry_witness,
  `present_empty_witness, `rollback_refutes_earlier_fact,
  `rollback_exits_told_apart, `reversible_change_witness
]

private def machineLayoutTheorems : List Name := [
  `kindSize_basic_bounds, `kindSize_handle, `kindSize_decimal,
  `kindSize_range, `kindSize_missing_record, `kindSize_missing_variant,
  `fieldOffsets_length, `recordSize_eq_prefixSum_length,
  `fieldOffsets_monotone, `slots_disjoint, `slotRanges_disjoint,
  `slotOffset_succ, `slot_within_record,
  `writeFitsSlot_iff, `writeFitsSlot_preservesNeighbors,
  `declared_write_safe, `oversized_write_corrupts_neighbor,
  `machineLayout_positive_witness, `machineLayout_negative_witness,
  `queryWrite_witness
]

private def matchTheorems : List Name := [
  `irrefutable_matches_all, `coversPatList_sound,
  `isUseful_complete_witness, `isExhaustive_sound, `exhaustive_sound,
  `irrefutable_arm_exhaustive, `wildcard_exhaustive,
  `bool_exhaustive_iff, `enum_missing_variant_not_exhaustive,
  `enum_missing_variant_syntactic_not_exhaustive,
  `duplicate_const_unreachable, `duplicate_intLit_unreachable,
  `duplicate_range_unreachable, `duplicate_const_second_unreachable,
  `bug1_duplicate_const_witness, `bug1_first_unreachable_witness,
  `bug2_bool_variant_exhaustive_witness,
  `bug2_record_variant_exhaustive_witness,
  `bug2_incomplete_variant_not_exhaustive_witness,
  `bug2_duplicate_arm_unreachable_witness,
  `duplicate_int_and_range_witness,
  `wildcard_and_missing_wildcard_witness
]

private def rollbackTheorems : List Name := [
  `mapWrite_none_iff, `mapWrite_insert, `mapWrite_after_remove, `mapWrite_keeps_keys,
  `dropLast_append_one, `applyUndoEntry_push_inverse,
  `applyUndoEntry_put_inverse, `applyUndoLog_append,
  `runRollback_commit, `runRollback_abort, `scope_commit_outer,
  `scope_abort_outer, `stack_depth_balanced, `runRollback_stack_balanced,
  `commit_preserves_mutations, `execLocal_undo_direct,
  `abort_restores_store, `direct_append, `localStep_scope_abort_direct,
  `execLocal_scope_abort_direct, `execLocal_append,
  `abort_restores_with_aborted_nested, `nested_abort_preserves_outer,
  `localStep_scope_commit, `nested_commit_not_spliced, `putMap_putMap,
  `nested_commit_then_outer_abort_restores,
  `witness_push_put_abort, `witness_push_put_commit,
  `witness_nested_abort_preserves_outer, `witness_nested_commit_outer_abort,
  `rollbackEpochs_restores, `rollbackEpochs_observes, `rollbackEpochs_pair,
  `epoch_lifo_witness, `epoch_put_lifo_witness,
  `take_take_min, `take_length_self, `peer_beq_self,
  `append_take_length, `take_append_of_length, `newFrame_empty,
  `abort_keeps_outer_frames,
  `armSlot_unarmed, `rollbackFrame_newFrame, `unwindFrames_newFrames,
  `unwindFrames_tracked, `map_armSlot_of_unarmed,
  `pushArmed_tail_unarmed, `nested_commit_unarmed_outer_final,
  `rollbackFrame_eq_fold, `rollbackFrame_epoch_succ,
  `sameEpochFrame_epoch, `sameEpochFrame_observers,
  `sameEpochFrame_backs, `sameEpochFrame_slots_le,
  `sameEpochFrame_no_higher, `rollbackStep_sameEpoch_eq,
  `foldl_rollbackStep_same, `sameEpochFrame_rollback,
  `armSlot_of_current_armed, `nestedPushStore_eq,
  `foldl_pushList_listGet, `simple_armed_abort,
  `nested_commits_armed_outer_restores, `unwindFrames_append,
  `witness_three_frames_observes,
  `armCurrent_armed, `armSlot_armed, `armCurrent_slot_armed, `map_armSlot_armed,
  `armAllFrames_armed, `fold_push_contains, `frameEnter_head_contains,
  `nestedDepthRun_frames, `nestedDepthRun_store,
  `nested_depth_restores, `multiEpoch_distinct_observers
]

private def cellsTheorems : List Name := [
  `accepted_owner_placement_cases, `accepted_payload_excludes_forbidden,
  `drain_accepted_implies_owner, `ask_accepted_implies_hasAnswer,
  `post_accepted_implies_void, `emit_accepted_implies_inAtomic_and_void,
  `post_requires_conc_and_panic, `post_requires_alloc, `emit_requires_alloc, `drain_requires_wait, `ask_requires_alloc,
  `ask_requires_wait,
  `atomic_accepted_excludes_immediate_post_and_ask,
  `emit_in_atomic_defers_recipient_io, `stopped_cell_always_traps_R1009,
  `busy_cell_ask_traps_R1008, `busy_cell_drain_traps_R1008,
  `busy_cell_post_succeeds, `drain_ready_transitions_to_stopped,
  `post_after_drain_traps_R1009, `atomic_commit_delivers_letters,
  `atomic_rollback_restores_state_and_drops_letters,
  `atomic_fault_returns_payload_and_restores_state, `boundary_decision_witness,
  `message_effect_decision_witness, `atomic_deferred_emit_decision_witness
]

private def sortTheorems : List Name := [
  `machine_sorts, `sort_perm, `sort_sorted, `sort_stable,
  `ascending_strict, `descending_strict, `merge_perm, `merge_good,
  `run_good, `question_in_range, `swap_in_range, `pending_fits
]

private def actionsTheorems : List Name := [
  `drive_eq, `run_eq, `loop_append, `find_result, `any_result, `count_result,
  `keep_result, `map_result, `sum_result, `run_of_stages, `run_of_staged,
  `staged_of_run
]

private def metaPropertiesTheorems : List Name := [
  `viewsClosure_empty, `viewsClosureStep_contains_direct,
  `viewsClosure_contains_direct, `viewsClosure_step_closed_of_fixpoint,
  `viewsClosure_contains_two_hop, `viewsClosureFuel_fixed,
  `viewsClosureStep_monotone_mem, `viewsClosureFuel_contains_pathN,
  `viewsClosure_contains_path_le,
  `summariesLe_refl, `summariesLe_trans, `propagateStep_length,
  `propagateStep_extensive, `propagateFuel_preserves_length,
  `propagateFuel_extensive, `propagateFuel_fixed,
  `pureAllows_antitone, `propagateStep_monotone,
  `measureFields_valid, `measureFields_append, `measureTy_record_pair,
  `measureFields_ge_head, `recordOffsets_some_implies_prefix_known,
  `measureTy_unknown_not_last_yields_offsets_none,
  `recordOffsets_unknown_last_witness
]

private def contractOperations : List Name := [
  `add, `fromWords, `fromEffectsStep, `fromEffects, `boundary,
  `substitutedStep, `substituted, `has, `words, `permits, `forbids,
  `accepts, `common, `Valid, `hasNoVars
]

private def graphOperations : List Name := [
  `outlives, `reachable, `lastNeeded, `endsOnEdge, `leaves
]

private def decimalOperations : List Name := [
  `fromInt, `rescale, `align, `add, `sub, `mul, `rem, `div, `divFast, `divSlow, `divRun,
  `canonAux, `canon, `keyEq, `exactCmp, `keyCmp, `Valid, `toF64Bits, `toF32Bits
]

private def decimalTopOperations : List Name := [
  `bitLen, `roundDrop, `roundToPrecision, `stickyShift, `stickyOdd, `stickyRound,
  `floorLog2Ratio, `roundRatioSignificand, `floatBits, `decimalFloatBits,
  `intToF64Bits, `intToF32Bits
]

private def trapOperations : List Name := [
  `Reason.fromCode, `Reason.code, `Reason.id, `Reason.name, `Reason.channel,
  `unplaced, `maxSites, `codeShift, `siteShift, `fieldMask,
  `Cause.new, `Cause.received?, `Cause.receivedAt, `Cause.pack,
  `Cause.unpack, `Cause.reason
]

private def layoutOperations : List Name := [
  `Size.add, `Size.max, `Size.Valid, `tagBytes, `optionalSize, `enumSize,
  `fieldOffsets, `listAt?
]

private def capsOperations : List Name := [
  `has, `elaborate, `withCap
]

private def tyOperations : List Name := [
  `subst, `isClosed, `unwrapOptional, `movesWhole, `holdsRef, `holdsPtr,
  `holdsCell, `holdsFn, `isOrdered, `isEquatable, `isCopyable, `isPrintable,
  `hasCapability
]

private def capabilitiesTopOperations : List Name := [
  `refIssue, `ptrAllowed
]

private def arenaOperations : List Name := [
  `stmtExits, `blockExits, `lowerStmt, `lowerBlock, `ExecBlock
]

private def freeingOperations : List Name := [
  `untouched, `isGivenLoad, `givesBinding, `overwritten,
  `lastNeededFreeing, `edgeFreeing, `freeing
]

private def movesOperations : List Name := [
  `isPrefix, `fieldPathsOverlap, `Antichain, `recordMoved, `recordWhole,
  `mergeMoved, `isBlocked, `assignField, `pathsOverlap, `loanConflicts,
  `projectLoan, `Root, `mayLeave
]

private def lostCostOperations : List Name := [
  `carries, `thrownAway, `findLastWrite, `stmtReadsVar, `writtenTy,
  `overwrittenUnreadAt, `countLostErrors, `SpendKind.requestsMemory,
  `CostTy.shared, `placeReadSpend, `noAllocOk
]

private def constSpecOperations : List Name := [
  `constOrderValid, `constAllowed, `EnvOrderValid, `maxSpecializations,
  `insertSpec, `mergeSpecs, `expandStep, `expandFuel, `memSpec, `stepSpec,
  `Vis.isPublic, `outside, `canSee, `visRank, `Vis.le, `FieldDecl.visibleAt
]

private def writeProofOperations : List Name := [
  `Origin.isExternal, `insertNat, `memNat, `unionNat,
  `WriteSummary.empty, `WriteSummary.join, `WriteSummary.le,
  `originOrUnknown, `recordWriteOrigins, `listGetD, `applyCall,
  `propagateOne, `propagateStep, `propagateFuel, `pureAllows,
  `writeBit, `ConditionalDemand, `EffectSubst, `hasWrite,
  `dischargeDemand, `Signature, `Signature.unknown, `summaryOfSignature,
  `boundaryOrigins, `applyForeignCall, `applyCallWithBoundary,
  `ScopeWF, `parentOf, `enclosesFuel, `encloses,
  `invariantRefAllowed, `invariantValid
]

private def layoutRecOperations : List Name := [
  `TyDesc.isStatic, `fieldsAreStatic, `variantsAreStatic,
  `measureTy, `measureFields, `measureVariants, `sequenceOptions, `recordOffsets
]

private def freeingViewsOperations : List Name := [
  `ownersOf, `viewsOf, `ViewClosed, `viewsClosureStep, `viewsClosureFuel,
  `viewsClosure, `allBindingsWithViews, `neededWithViews,
  `untouchedWithViews, `overwriteBlockWithViews, `overwrittenWithViews,
  `lastNeededFreeingWithViews, `edgeFreeingWithViews, `freeingWithViews
]

private def freeingRegOperations : List Name := [
  `natMem, `natAny, `anyIn, `listGetOpt, `dropList, `regTouches,
  `getRegBlock, `getReachInto, `eraseInstrs, `eraseRegsBlock, `eraseRegs,
  `usedUntilStep, `usedUntilLoop, `usedUntil, `lastWriteBeforeGo,
  `lastWriteBefore, `neededUntilGo, `neededUntil, `overwriteBlockReg,
  `overwrittenReg, `lastNeededFreeingReg, `edgeFreeingReg, `freeingReg,
  `carries, `addView, `carriedBy, `carriedByAny, `passes, `growViews, `viewsLoop,
  `allInstrs, `regViews, `anyCarries, `lastRegTouch, `foreignReads,
  `blockForeignReads, `touchUntil
]

private def userContractsOperations : List Name := [
  `envLookup, `envBind, `asInt, `asBool, `evalIntBin, `evalIntBinOpt,
  `i64Min, `i64Max, `inI64, `inI64Bool, `intTdivOpt, `intTmodOpt,
  `i64CheckedAdd, `i64CheckedSub, `i64CheckedMul, `i64CheckedNeg,
  `i64CheckedDiv, `i64CheckedMod, `valEq, `evalBin,
  `eval, `EvalResult, `evalResult, `holds, `allHold, `exprBound,
  `substUnder, `substOne, `evalArgs,
  `bindValues, `bindArgs, `CallObligation, `evalFailure, `closeScope,
  `argsBound, `paramsBound, `stageArgs, `stageValues, `bindSlots,
  `wrapArgs, `callVC, `safeDivReq, `evenReq,
  `GuardOutcome, `runGuards, `Removable, `allChecked, `quotientReq,
  `Layered, `Pat, `Post, `peel, `armEnv, `postResult, `postsHold,
  `ResultExpr, `evalLayered, `runWrites, `Exit, `CallOutcome, `rolledBack,
  `leave, `runBody, `EnsuredFn, `call, `ExitObligation, `exitVCFrom, `exitVC,
  `observed, `stateAfter, `eraseEnsures, `postsCheck, `callChecked,
  `Store, `Store.write, `Store.trace, `exprReads, `postReads, `Fact,
  `importFact, `Fact.usable, `guardedFn, `undoFn, `placeIs
]

private def machineLayoutOperations : List Name := [
  `fieldKind, `kindSizeFuel, `kindSize, `offsetsFrom, `fieldOffsets, `recordSize,
  `slotOffset, `slotSize, `slotRange, `intervalOverlap,
  `writeFitsSlot, `writePreservesNeighbors,
  `writeSafe, `queryWrite
]

private def matchOperations : List Name := [
  `listAt?, `hasType, `allHasType, `isIrrefutable, `allIrrefutable,
  `symbolicMatchesPat, `symbolicAllMatches, `patFits, `allPatFits,
  `MatchTy.size, `tysSize, `variantsSize,
  `withIndices, `pairsSize, `wilds,
  `specConcrete, `specWild, `specRecord, `specVariant,
  `rangeEmpty, `rangeContains, `rangeCoverRows,
  `coversPatList, `coversVariantList, `coversOneVariant,
  `isUseful, `isExhaustive, `isExactDupLit, `armReachable,
  `firstUnreachableGo, `firstUnreachableArm
]

private def rollbackOperations : List Name := [
  `emptyStore, `listGet, `listSet, `mapLookup, `mapGet, `mapSet, `mapRemove, `mapWrite,
  `pushList, `dropLast, `popList, `putMap, `applyUndoEntry, `applyUndoLog,
  `recordEntry, `execOp, `execOps, `localStep, `execLocal, `direct,
  `runRollback, `Epochs, `epochStates, `rollbackEpochs,
  `Slot, `emptySlot, `Frame, `newFrame, `frameSlot, `setFrameSlot,
  `frameObserver, `hasArmedSlot, `armCurrent, `armSlot, `armAllFrames,
  `applyCut, `pushArmed,
  `restoreBack, `applyBacksEpoch, `applyCutEntry, `applyCutsEpoch,
  `RollbackAction, `applyRollbackAction, `applyActionsEpoch, `rollbackStep,
  `rollbackFrame, `unwindFrames, `addObserver, `frameEnter, `frameCommit,
  `logCut, `armAllFramesLog, `pushArmedLog, `frameAbort, `RbCmd, `RbState,
  `rbStep, `runRbCmds
]

private def cellsOperations : List Name := [
  `ownerPlacementError, `payloadError, `boundaryAccepted, `boundaryErrors,
  `handlerErrors, `messageErrors, `opRequiredEffects, `opEffectsSatisfied,
  `missingEffectError, `messageFullErrors, `atomicErrors, `stepLifecycle,
  `resolveAtomicTurn
]

private def sortOperations : List Name := [
  `middle, `ask, `popLive, `nextPair, `proceed, `start, `split, `settle,
  `rotate, `item, `asks, `answer, `turn, `tick, `search, `merge, `mergePass,
  `mergeFrom, `sort, `ascending, `descending
]

private def actionsOperations : List Name := [
  `Stages, `Final, `Next, `Next.result, `Stages.item, `Final.first,
  `Final.step, `body, `drive, `run, `keepAll, `mapAll, `Stages.all, `staged,
  `Final.whole
]

private def utf8Theorems : List Name := [
  `encode_nonempty, `encode_width, `encode_lead, `scalar_encode,
  `encode_bytes, `encodeAll_injective, `valid_nil, `valid_append,
  `valid_cut, `valid_around
]

private def utf8Operations : List Name := [
  `Scalar, `encode, `encodeAll, `Valid, `continuation, `width,
  `leadPayload, `scalar
]

private def textTheorems : List Name := [
  `matchesAt_iff, `find_some_iff, `find_none_iff, `startsWith_iff,
  `endsWith_iff, `slice_some_iff, `slice_valid, `stripPrefix_iff,
  `stripSuffix_iff, `split_nonempty, `join_split, `split_parts_clean,
  `split_valid, `split_chars, `replace_eq_join, `replace_size,
  `replace_valid, `trimStart_chars, `trimEnd_chars, `trim_chars
]

private def textOperations : List Name := [
  `Bytes, `cut, `matchesAt, `locate, `stopOf, `find, `startsWith,
  `endsWith, `boundary, `slice, `stripPrefix, `stripSuffix, `charsFrom,
  `splitFrom, `split, `hitsFrom, `replaceFrom, `replace, `join,
  `isSpace, `trimLeftFrom, `trimLeft, `leadBefore, `trimRightFrom,
  `trimRight, `trim, `trimStart, `trimEnd
]

private def lineTheorems : List Name := [
  `special_encode, `put_chars, `escaped_is_plain, `escaped_is_one_line,
  `escape_injective, `write_whole, `write_fits, `write_once, `civil_epoch,
  `civil_next, `civil_valid, `clock_exact
]

private def lineOperations : List Name := [
  `refused, `special, `hexDigit, `hexCount, `escape, `putFrom, `put,
  `escapeText, `Line, `send, `raw, `write, `Date, `yearOfEra, `civil,
  `date, `leap, `monthLength, `nextDay, `clock
]

private def parseTheorems : List Name := [
  `int_iff, `u64_iff, `bad_radix, `valueOf_nonneg, `showNat_digits,
  `parse_show
]

private def parseOperations : List Name := [
  `digit, `within, `i128, `gather, `integer, `int, `u64, `valueOf,
  `Digits, `showNat, `showInt
]

private def poolTheorems : List Name := [
  `handle_place, `handle_generation, `handle_bits_or, `handle_bits_and,
  `empty_good, `step_good, `run_good,
  `insert_get, `insert_is_new, `insert_issues, `insert_keeps,
  `insert_refused_iff, `remove_keeps, `remove_ends, `remove_twice,
  `edit_changes_one, `issued_has_value, `step_keeps_issued,
  `stale_stays_stale, `other_pool_refused, `forged_breaks_pool
]

private def poolOperations : List Name := [
  `limit, `orBits, `andBits, `Slot, `Handle, `Handle.place,
  `Handle.generation, `handleOf, `Pool, `empty, `insert, `has, `get,
  `remove, `edit, `Op, `step, `run, `Good, `Issued, `Fair, `FairRun
]

private def typeRingsTheorems : List Name := [
  `reach_iff, `reach_nodup, `ring_iff, `accepted_has_size,
  `ring_has_no_size, `endless_iff, `accepted_is_bounded,
  `refused_is_unbounded
]

private def typeRingsOperations : List Name := [
  `Edge, `fresh, `reachFrom, `reach, `ring, `endless, `Path
]

private def treeTheorems : List Name := [
  `at_list, `insert_ok, `remove_ok, `find_found, `find_absent,
  `height_bound, `levels_at_most_21
]

private def treeOperations : List Name := [
  `least, `most, `Leaf, `Inner, `Node, `total, `entries, `count,
  `weave, `toList, `Good, `childAt, `halve, `joinNodes, `fromLeft,
  `fromRight, `splitKid, `mergeKids, `setPair, `atRank, `search, `find,
  `insertInto, `lastEntry, `firstEntry, `prepare, `removeFrom, `Tree,
  `Tree.list, `Tree.Good, `Tree.at, `Tree.find, `Tree.insert,
  `Tree.lower, `Tree.remove, `Ordered
]

private def qualified (ns : Name) (names : List Name) : List Name :=
  names.map (ns ++ ·)

private def specTargets : List Name :=
  [`Formal.Contracts.widen] ++ qualified `Formal.Contracts.ContractSpec contractOperations ++
    qualified `Formal.Graph graphOperations ++
    [`Formal.Decimal.pow10] ++ qualified `Formal.Decimal.Decimal decimalOperations ++
    qualified `Formal.Decimal decimalTopOperations ++
    qualified `Formal.Trap trapOperations ++
    qualified `Formal.Layout layoutOperations ++
    qualified `Formal.Capabilities.Caps capsOperations ++
    qualified `Formal.Capabilities.Ty tyOperations ++
    qualified `Formal.Capabilities capabilitiesTopOperations ++
    qualified `Formal.Arena arenaOperations ++
    qualified `Formal.Freeing freeingOperations ++
    qualified `Formal.Moves movesOperations ++
    qualified `Formal.LostCost lostCostOperations ++
    qualified `Formal.ConstSpec constSpecOperations ++
    qualified `Formal.WriteProof writeProofOperations ++
    qualified `Formal.LayoutRec layoutRecOperations ++
    qualified `Formal.FreeingViews freeingViewsOperations ++
    qualified `Formal.FreeingReg freeingRegOperations ++
    qualified `Formal.UserContracts userContractsOperations ++
    qualified `Formal.MachineLayout machineLayoutOperations ++
    qualified `Formal.Match matchOperations ++
    qualified `Formal.Rollback rollbackOperations ++
    qualified `Formal.Cells cellsOperations ++
    qualified `Formal.Sort sortOperations ++
    qualified `Formal.Actions actionsOperations ++
    qualified `Formal.Utf8 utf8Operations ++
    qualified `Formal.Text textOperations ++
    qualified `Formal.Line lineOperations ++
    qualified `Formal.Parse parseOperations ++
    qualified `Formal.Pool poolOperations ++
    qualified `Formal.TypeRings typeRingsOperations ++
    qualified `Formal.Tree treeOperations

private def trapTargets : List (Name × Bool) := [
  (`Formal.AuditTrap.trap_sorry, true),
  (`Formal.AuditTrap.trap_native, true),
  (`Formal.AuditTrap.trap_impl, false)
]

private def allowedAxiom (allowChoice : Bool) (name : Name) : Bool :=
  name == `propext || name == `Quot.sound || (allowChoice && name == `Classical.choice)

private def isCompilerCtorIdxImpl (env : Environment) (name implName : Name) : Bool :=
  match name with
  | .str parent "ctorIdx" =>
    match env.find? parent with
    | some (.inductInfo _) => implName == .str name "_impl"
    | _ => false
  | _ => false

private def hasUntrustedImplementation (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
    let root := (env.header.moduleNames[idx.toNat]?.getD .anonymous).getRoot
    root != `Init && root != `Std && root != `Lean
  | none => true

private def violations (env : Environment) (root : Name) (expectTheorem allowChoice : Bool) : IO (Array String) := do
  let mut visited : NameSet := {}
  let mut pending := [root]
  let mut failures := #[]
  while let name :: rest := pending do
    pending := rest
    if visited.contains name then continue
    visited := visited.insert name
    let some info := env.find? name
      | failures := failures.push s!"missing declaration {name}"; continue
    if name == root && expectTheorem then
      if ! (match info with | .thmInfo _ => true | _ => false) then
        failures := failures.push s!"{name} is not a theorem"
    if info.isAxiom && !allowedAxiom allowChoice name then
      failures := failures.push s!"forbidden axiom {name}"
    if info.isUnsafe then
      failures := failures.push s!"unsafe declaration {name}"
    if info.isPartial then
      failures := failures.push s!"partial declaration {name}"
    -- Lean's standard library attaches native implementations to primitives
    -- such as natural number arithmetic. Forbid those overrides in the model.
    if hasUntrustedImplementation env name then
      if let some implName := Compiler.getImplementedBy? env name then
        if !isCompilerCtorIdxImpl env name implName then
          failures := failures.push s!"implemented_by attribute on {name} -> {implName}"
      if isExtern env name then
        failures := failures.push s!"extern attribute on {name}"
    pending := info.type.getUsedConstants.toList ++ pending
    if let .inductInfo inductiveInfo := info then
      pending := inductiveInfo.ctors ++ pending
    if let some value := info.value? (allowOpaque := true) then
      pending := value.getUsedConstants.toList ++ pending
  return failures

private def modelDeclarations (env : Environment) (root : Name) : Array Name := Id.run do
  let mut names := #[]
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if (`Formal.Spec).isPrefixOf modName || (`Formal.Proofs).isPrefixOf modName ||
        (root != `Formal && modName == root) then
      names := names ++ env.header.moduleData[i]!.constNames
  return names

/-- These executable auxiliaries accompany kernel-checked definitions. The
    ordinary declaration still gets the full dependency check. -/
private def isGeneratedImplementation (env : Environment) (name : Name) : Bool :=
  if let some parent := Compiler.isUnsafeRecName? name then
    match env.find? parent, env.find? name with
    | some (.defnInfo checked), some (.defnInfo compiled) =>
      (match checked.safety, compiled.safety with | .safe, .partial => true | _, _ => false) &&
        checked.type == compiled.type
    | some (.opaqueInfo checked), some (.defnInfo compiled) =>
      !checked.isUnsafe && (match compiled.safety with | .partial => true | _ => false) &&
        checked.type == compiled.type
    | _, _ => false
  else if let .str parent "_impl" := name then
    Compiler.getImplementedBy? env parent == some name && isCompilerCtorIdxImpl env parent name
  else false

def run (args : List String) : IO UInt32 := do
  let (root, targets) ←
    match args with
    | [] =>
      let contractsThms :=
        (qualified `Formal.Proofs.Contracts contractsTheorems).map (·, true)
      let graphThms :=
        (qualified `Formal.Graph graphTheorems).map (·, true)
      let decimalThms :=
        (qualified `Formal.Proofs.Decimal decimalTheorems).map (·, true)
      let trapThms :=
        (qualified `Formal.Proofs.Trap trapTheorems).map (·, true)
      let layoutThms :=
        (qualified `Formal.Proofs.Layout layoutTheorems).map (·, true)
      let capabilitiesThms :=
        (qualified `Formal.Proofs.Capabilities capabilitiesTheorems).map (·, true)
      let arenaThms :=
        (qualified `Formal.Proofs.Arena arenaTheorems).map (·, true)
      let freeingThms :=
        (qualified `Formal.Proofs.Freeing freeingTheorems).map (·, true)
      let movesThms :=
        (qualified `Formal.Proofs.Moves movesTheorems).map (·, true)
      let lostCostThms :=
        (qualified `Formal.Proofs.LostCost lostCostTheorems).map (·, true)
      let constSpecThms :=
        (qualified `Formal.Proofs.ConstSpec constSpecTheorems).map (·, true)
      let writeProofThms :=
        (qualified `Formal.Proofs.WriteProof writeProofTheorems).map (·, true)
      let layoutRecThms :=
        (qualified `Formal.Proofs.LayoutRec layoutRecTheorems).map (·, true)
      let freeingViewsThms :=
        (qualified `Formal.Proofs.FreeingViews freeingViewsTheorems).map (·, true)
      let freeingRegThms :=
        (qualified `Formal.Proofs.FreeingReg freeingRegTheorems).map (·, true)
      let userContractsThms :=
        (qualified `Formal.Proofs.UserContracts userContractsTheorems).map (·, true)
      let machineLayoutThms :=
        (qualified `Formal.Proofs.MachineLayout machineLayoutTheorems).map (·, true)
      let matchThms :=
        (qualified `Formal.Proofs.Match matchTheorems).map (·, true)
      let rollbackThms :=
        (qualified `Formal.Proofs.Rollback rollbackTheorems).map (·, true)
      let cellsThms :=
        (qualified `Formal.Proofs.Cells cellsTheorems).map (·, true)
      let sortThms :=
        (qualified `Formal.Proofs.Sort sortTheorems).map (·, true)
      let actionsThms :=
        (qualified `Formal.Proofs.Actions actionsTheorems).map (·, true)
      let metaPropsThms :=
        (qualified `Formal.Proofs.MetaProperties metaPropertiesTheorems).map (·, true)
      let utf8Thms := (qualified `Formal.Proofs.Utf8 utf8Theorems).map (·, true)
      let textThms := (qualified `Formal.Proofs.Text textTheorems).map (·, true)
      let lineThms := (qualified `Formal.Proofs.Line lineTheorems).map (·, true)
      let parseThms := (qualified `Formal.Proofs.Parse parseTheorems).map (·, true)
      let poolThms := (qualified `Formal.Proofs.Pool poolTheorems).map (·, true)
      let ringsThms :=
        (qualified `Formal.Proofs.TypeRings typeRingsTheorems).map (·, true)
      let treeThms := (qualified `Formal.Proofs.Tree treeTheorems).map (·, true)
      let specs := specTargets.map (·, false)
      pure (`Formal,
        contractsThms ++ graphThms ++ decimalThms ++ trapThms ++ layoutThms ++
          capabilitiesThms ++ arenaThms ++ freeingThms ++
          movesThms ++ lostCostThms ++ constSpecThms ++
          writeProofThms ++ layoutRecThms ++ freeingViewsThms ++
          freeingRegThms ++ userContractsThms ++ machineLayoutThms ++
          matchThms ++ rollbackThms ++ cellsThms ++ sortThms ++
          actionsThms ++ metaPropsThms ++ utf8Thms ++ textThms ++ lineThms ++
          parseThms ++ poolThms ++ ringsThms ++ treeThms ++ specs)
    | ["--trap"] => pure (`Formal.AuditTrap, trapTargets)
    | _ => throw (IO.userError "usage: formal-audit [--trap]")
  initSearchPath (← findSysroot)
  -- Import kernel declarations and persisted attribute entries without running initializers.
  let env ← importModules #[{ module := root }] {}
  let exemptions : Std.HashSet String ←
    if root == `Formal then
      let path := System.FilePath.mk "Formal/choice-allowlist.txt"
      let lines := (← IO.FS.readFile path).splitOn "\n"
      pure (lines.foldl (fun table line =>
        let stripped := (line.splitOn "#")[0]!.trimAscii.toString
        if stripped.isEmpty then table else table.insert stripped) {})
    else pure {}
  let mut failed := false
  let mut rejectedPrivateChoice := false
  let mut audited : NameSet := {}
  let mut count := 0
  for (name, expectTheorem) in targets.toArray ++ (modelDeclarations env root).map (·, false) do
    if audited.contains name then continue
    audited := audited.insert name
    if isGeneratedImplementation env name then continue
    count := count + 1
    for violation in ← violations env name expectTheorem (exemptions.contains name.toString) do
      failed := true
      if isPrivateName name && violation == "forbidden axiom Classical.choice" then
        rejectedPrivateChoice := true
      IO.eprintln s!"{name}: {violation}"
  if root == `Formal.AuditTrap && !rejectedPrivateChoice then
    IO.eprintln "formal-audit missed the private declaration in the trap module"
    return 2
  if failed then return 1
  IO.println s!"ok: audited {count} declarations in {root}"
  return 0

end Formal.Audit

def main (args : List String) : IO UInt32 := Formal.Audit.run args
