(** Build a complete cell from actual source setup entries and one fresh truth binding. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain scheduling.WorkgroupEntryTransport prefix.PurePrefix admission.PoolSetupAdmission coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseControl coarsen.CoarsenedCellState coarsen.CoarsenedMemberBoundary coarsen.CoarsenedGroupedPool coarsen.CoarsenedPoolCorrespondence coalesce.CoalescedPoolCorrespondence scheduling.SilentThreadPath collective.CollectivePostReplay.
Import ListNotations.

Definition coarsened_parent_entry bound(env:runtime_environment):runtime_environment:=
 fun other=>if Nat.eqb other bound then Some(ScalarBinding(Bits(Integer W1)1))else env other.

Theorem coarsened_parent_entry_facts:forall bound env,
 environment_absent_above bound env ->
 bind_fresh env bound(ScalarBinding(Bits(Integer W1)1))=Returned(coarsened_parent_entry bound env) /\
 environments_agree_below bound env(coarsened_parent_entry bound env) /\
 lookup_scalar(coarsened_parent_entry bound env)bound=Returned(Bits(Integer W1)1) /\
 environment_absent_above(bound+1)%nat(coarsened_parent_entry bound env).
Proof.
 intros bound env Absent.
 destruct(coarsened_entry_truth_complete bound env Absent)as[parent[Bind[Agree[Truth Fresh]]]].
 assert(Exact:bind_fresh env bound(ScalarBinding(Bits(Integer W1)1))=Returned(coarsened_parent_entry bound env)).
 { unfold bind_fresh;rewrite(Absent bound ltac:(lia));reflexivity. }
 rewrite Exact in Bind;injection Bind as <-;repeat split;try assumption.
 replace(bound+1)%nat with(S bound)by lia;exact Fresh.
Qed.

Theorem pure_pool_setup_pair_lookup:forall settings prefix following first_pool second_pool index first,
 Forall2(pure_pool_setup_pair settings prefix following)first_pool second_pool ->nth_error first_pool index=Some first ->
 exists second,nth_error second_pool index=Some second /\pure_pool_setup_pair settings prefix following first second.
Proof.
 intros settings prefix following first_pool second_pool index first Pairs;revert index first.
 induction Pairs;intros[|index]first Selected;cbn in Selected;try discriminate.
 - injection Selected as <-;exists y;auto.
 - exact(IHPairs _ _ Selected).
Qed.

Theorem pure_pool_setup_contexts:forall settings prefix following first_pool second_pool,
 Forall2(pure_pool_setup_pair settings prefix following)first_pool second_pool ->
 map(fun thread=>thread_context(collective_thread thread))second_pool=
 map(fun thread=>thread_context(collective_thread thread))first_pool.
Proof.
 intros settings prefix following first_pool second_pool Pairs;induction Pairs;[reflexivity|].
 destruct H as[context[generation[expected[types[env[rest[local[-> [-> Setup]]]]]]]]].
 cbn;f_equal;exact IHPairs.
Qed.

Theorem pure_pool_setup_at_initial_entry:forall settings prefix following first second context env,
 pure_pool_setup_pair settings prefix following first second ->
 first=nonwaiting_thread context 0(initial_thread_control(fold_right RegionDo following prefix)env) ->
 exists local,second=nonwaiting_thread context 0(ThreadRunning ReturnExit[]following local FinishThread) /\
 eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)prefix env=Returned local.
Proof.
 intros settings prefix following first second context env Pair First.
 destruct Pair as[physical[generation[expected[types[root[rest[local[Old[New Setup]]]]]]]]].
 rewrite First in Old;inversion Old;subst;exists local;auto.
Qed.

Theorem coarsened_initial_control_path:forall bound limits cfg factor original physical source root,
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 environment_absent_above bound root ->
 silent_thread_path(launch_index_width limits)cfg(PhysicalContext limits physical)
 (initial_thread_control(coarsened_phase_program factor original bound source)root)1
 (coarsened_pre_selection factor original bound source(coarsened_parent_entry bound root)0).
Proof.
 intros bound limits cfg factor original physical source root Context Fresh.
 destruct(coarsened_parent_entry_facts bound root Fresh)as[Bind Rest].
 eapply SilentPathStep;[|constructor];intro memory;split;[|reflexivity].
 unfold step_thread;rewrite Context;cbn[bind_execution initial_thread_control coarsened_phase_program].
 rewrite pure_instruction_memory_independent by reflexivity.
 unfold eval_pure_instruction;rewrite Context;cbn[bind_execution].
 cbn[lookup_scalars bind_execution].
 assert(Constant:ScalarSemantics.eval_scalar(launch_index_width limits)
 {|ScalarOps.scalar_instruction:=ScalarOps.Constant 1;ScalarOps.scalar_operands:=[];
 ScalarOps.scalar_result:=Integer W1;ScalarOps.scalar_properties:=[]|}[]=Returned(Bits(Integer W1)1))by reflexivity.
 rewrite Constant;cbn[bind_execution];rewrite Bind;cbn[bind_execution].
 unfold coarsened_pre_selection,coarsened_phase_remaining,coarsened_phase_member_calls,coarsened_phase_following.
 rewrite Nat.sub_0_r;reflexivity.
Qed.

Theorem coarsened_initial_cell:forall bound limits cfg factor original physical source root setups members,
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 environment_absent_above bound root ->
 length members=Z.to_nat factor ->
 (forall member,(member<Z.to_nat factor)%nat ->
 nth_error members member=Some(Some(coarsened_prepared_member factor original physical source setups member))) ->
 coarsened_cell_state bound limits cfg factor original physical source(coarsened_parent_entry bound root)setups members
 (nonwaiting_thread physical 0(initial_thread_control(coarsened_phase_program factor original bound source)root)).
Proof.
 intros bound limits cfg factor original physical source root setups members Context Fresh Length Members.
 eapply CoarsenedCellPreController with(cursor:=0%nat)(remaining:=1%nat).
 - split;[exact Length|];split;[lia|];intros member Range.
   exists(coarsened_prepared_member factor original physical source setups member);split;[apply Members;exact Range|reflexivity].
 - apply coarsened_initial_control_path;assumption.
Qed.
