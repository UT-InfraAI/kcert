(** A complete physical cell retains every source member. Before the barrier,
    its completed prefix waits and its pending suffix remains at prepared
    entry. After release, its completed prefix is finished and its pending
    suffix retains the original post controls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext execution.BoundedStructured base.BoundedBindingDomain coalesce.CoalescedIdentityTransport prefix.PurePrefix base.BoundedEnvironment coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseControl coarsen.CoarsenedMemberBoundary coarsen.CoarsenedPostEntry scheduling.WorkgroupMemberCursor scheduling.SilentThreadPath scheduling.ScopedIdentityAgreement correspondence.SourceContinuationRefocus collective.OrdinaryBarrierArrival collective.CollectivePostReplay execution.RegionExitTransport.
Import ListNotations.

Definition coarsened_prepared_member factor original physical source(source_setups:nat->runtime_environment)member:=
 nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat member))0
 (fragment_control(coarsened_source_pre_frame source)
 (ThreadRunning YieldExit[](fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))(source_setups member)FinishThread)).
Definition coarsened_waiting_member factor original physical source(source_setups:nat->runtime_environment)member thread:=
 exists env,thread=arrived_ordinary_thread(coarsened_virtual_context factor original physical(Z.of_nat member))0 ReturnExit[]
 (coarsened_phase_barrier source)(coarsened_phase_after source)env FinishThread /\
 environments_agree_in_scope(source_region_identity_scope(coarsened_phase_after source))env(source_setups member).
Definition coarsened_resumed_member factor original physical source(source_setups:nat->runtime_environment)member thread:=
 exists env,thread=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat member))1
 (initial_thread_control(coarsened_phase_after source)env) /\
 environments_agree_in_scope(source_region_identity_scope(coarsened_phase_after source))env(source_setups member).
Definition coarsened_finished_member factor original physical member:=
 nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat member))1 ThreadFinished.

Definition coarsened_member_status count cursor
 (completed pending:nat->barrier_thread->Prop)(members:list(option barrier_thread)):=
 length members=count /\(cursor<=count)%nat /\
 forall member,(member<count)%nat ->exists thread,nth_error members member=Some(Some thread) /\
 if Nat.ltb member cursor then completed member thread else pending member thread.

Definition coarsened_phase_remaining factor original bound source body cursor following:=
 fold_right RegionDo following
 (map(fun member=>coarsened_phase_member factor original bound(Z.of_nat member)(coarsened_phase_setup source)body)
 (seq cursor(Z.to_nat factor-cursor))).
Definition coarsened_pre_selection factor original bound source parent cursor:=
 ThreadRunning ReturnExit[]
 (coarsened_phase_remaining factor original bound source
 (fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))cursor
 (RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_following factor original bound source)))parent FinishThread.
Definition coarsened_post_selection factor original bound source parent cursor:=
 ThreadRunning ReturnExit[]
 (coarsened_phase_remaining factor original bound source(region_with_exit YieldExit(coarsened_phase_after source))cursor
 (RegionEnd ReturnExit[]))parent FinishThread.

Section Cell.
Variable bound:nat.
Variable limits:launch_limits.
Variable cfg:byte_memory_config.
Variable factor:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable source:coarsened_phase_source.
Variable parent:runtime_environment.
Variable roots setups:nat->runtime_environment.
Let count:=Z.to_nat factor.
Let prepared:=fun member thread=>thread=coarsened_prepared_member factor original physical source setups member.
Let waiting:=coarsened_waiting_member factor original physical source setups.
Let resumed:=coarsened_resumed_member factor original physical source setups.
Let finished:=fun member thread=>thread=coarsened_finished_member factor original physical member.
Let before:=fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source).
Let after:=coarsened_phase_after source.

Record coarsened_cell_setup:Prop:={
 ccs_parent_fresh:environment_absent_above(bound+1)%nat parent;
 ccs_parent_truth:lookup_scalar parent bound=Returned(Bits(Integer W1)1);
 ccs_source_roots:forall member,(member<count)%nat ->environments_agree_below bound(roots member)parent;
 ccs_source_setups:forall member,(member<count)%nat ->
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical(Z.of_nat member)))
 (coarsened_phase_setup source)(roots member)=Returned(setups member)
}.

Inductive coarsened_cell_state(members:list(option barrier_thread)):barrier_thread->Prop:=
 |CoarsenedCellPreController:forall cursor current remaining,
 coarsened_member_status count cursor waiting prepared members ->
 silent_thread_path(launch_index_width limits)cfg(PhysicalContext limits physical)current remaining
 (coarsened_pre_selection factor original bound source parent cursor) ->
 coarsened_cell_state members(nonwaiting_thread physical 0 current)
 |CoarsenedCellPreActive:forall cursor first current remaining local_setup following,
 (cursor<count)%nat ->
 coarsened_member_status count cursor waiting
 (fun member thread=>if Nat.eqb member cursor then
 thread=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))0
 (fragment_control(coarsened_source_pre_frame source)first)else prepared member thread)members ->
 following=match coarsened_pre_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|ThreadFinished=>RegionEnd ReturnExit[]end ->
 workgroup_member_cursor bound(structured_region_identities before)(source_region_identity_scope after)(setups cursor)
 (launch_index_width limits)cfg(PhysicalContext limits physical)(coarsened_source_pre_frame source)
 (coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)remaining
 (fragment_control(coarsened_source_pre_frame source)first)current ->
 first<>ThreadFinished ->
 coarsened_cell_state members(nonwaiting_thread physical 0 current)
 |CoarsenedCellWaiting:
 coarsened_member_status count count waiting prepared members ->
 coarsened_cell_state members(arrived_ordinary_thread physical 0 ReturnExit[](coarsened_phase_barrier source)
 (coarsened_phase_following factor original bound source)parent FinishThread)
 |CoarsenedCellPostController:forall cursor current remaining,
 coarsened_member_status count cursor finished resumed members ->
 silent_thread_path(launch_index_width limits)cfg(PhysicalContext limits physical)current remaining
 (coarsened_post_selection factor original bound source parent cursor) ->
 coarsened_cell_state members(nonwaiting_thread physical 1 current)
 |CoarsenedCellPostActive:forall cursor first current remaining local_setup following source_after,
 (cursor<count)%nat ->
 coarsened_member_status count cursor finished
 (fun member thread=>if Nat.eqb member cursor then
 thread=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))1
 (fragment_control coarsened_source_post_frame first)else resumed member thread)members ->
 following=match coarsened_post_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|ThreadFinished=>RegionEnd ReturnExit[]end ->
 workgroup_member_cursor bound(structured_region_identities after)(fun _=>False)source_after
 (launch_index_width limits)cfg(PhysicalContext limits physical)coarsened_source_post_frame
 (coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)remaining
 (fragment_control coarsened_source_post_frame first)current ->
 first<>ThreadFinished ->
 coarsened_cell_state members(nonwaiting_thread physical 1 current)
 |CoarsenedCellFinished:
 coarsened_member_status count count finished resumed members ->
 coarsened_cell_state members(nonwaiting_thread physical 1 ThreadFinished).
End Cell.
