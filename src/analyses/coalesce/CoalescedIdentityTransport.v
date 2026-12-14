(** Existing scalar instructions implement virtual GPU identity queries. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints prefix.PurePrefix readonly.ReadonlyPrefixReadSetTransport prefix.PurePrefixFreshness mapping.RectangularPrefixBindings affine.LaunchDimensionConstants memory.BoundedIndexArithmetic coalesce.CoalescedBlockLayout coalesce.CoalescedLaunch coalesce.CoalescedIndexArithmetic coalesce.CoalescedSetup.
Import ListNotations.
Open Scope Z_scope.
Lemma coalesced_valid_context_checked:forall limits context,
 launch_context_valid limits context->
 check_execution_context(launch_index_width limits)(PhysicalContext limits context)=Returned tt.
Proof.
 intros limits context[Limits[Shape[Block Thread]]].
 cbn[check_execution_context];rewrite(proj2(index_width_eqb_spec _ _)eq_refl).
 unfold check_launch_context,check_launch;rewrite(proj2(launch_limits_check_spec _)Limits),
 (proj2(launch_validb_spec _ _)Shape);cbn[bind_execution].
 rewrite(proj2(coordinates_check_spec _ _)Block),(proj2(coordinates_check_spec _ _)Thread);reflexivity.
Qed.
Lemma coalesced_agree_bind_fresh:forall observations first second id value local,
 environments_agree_on observations first second->In id observations->
 bind_fresh first id value=Returned local->
 exists after,bind_fresh second id value=Returned after /\environments_agree_on observations local after.
Proof.
 intros observations first second id value local Agree Member Bind.
 assert(Fresh:first id=None).
 { unfold bind_fresh in Bind;destruct(first id);[discriminate|reflexivity]. }
 destruct(readset_bind_fresh first second id value observations local)as[after[Bound[Related Frame]]].
 - intros other Present;apply Agree;apply remove_read_id_spec in Present;tauto.
 - rewrite <-(Agree id Member);exact Fresh.
 - exact Bind.
 - exists after;auto.
Qed.
Lemma coalesced_known_binary_pure:forall iw context env result code first second left right value,
 check_execution_context iw context=Returned tt->
 env first=Some(ScalarBinding(Bits Index left))->env second=Some(ScalarBinding(Bits Index right))->
 eval_scalar iw(unsigned_index_binary_operation code)[Bits Index left;Bits Index right]=Returned(Bits Index value)->
 eval_pure_instruction iw context(ScalarInstruction result(unsigned_index_binary_operation code)[first;second])env=
 bind_fresh env result(ScalarBinding(Bits Index value)).
Proof.
 intros iw context env result code first second left right value Context First Second Execute.
 unfold eval_pure_instruction;rewrite Context;cbn[lookup_scalars bind_execution];rewrite First,Second;
 cbn[bind_execution];rewrite Execute;reflexivity.
Qed.
Theorem coalesced_thread_query_transport:forall limits groups original physical setup observations first second result local,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 coalesced_setup_bindings groups setup physical second->environments_agree_on observations first second->In result observations->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (generated_identity_instruction GpuThreadId result)first=Returned local->
 exists after,eval_pure_instruction(launch_index_width limits)(PhysicalContext limits physical)
 (ScalarInstruction result(unsigned_index_binary_operation DivU)[(setup+1)%nat;setup])second=Returned after /\
 environments_agree_on observations local after.
Proof.
 intros limits groups original physical setup observations first second result local Checked Shape Context
 [Group[Thread Slot]]Agree Member Execute.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coalesced_valid_context_checked _ _(coalesced_virtual_context_valid _ _ _ _ Checked Shape Physical))as Virtual.
 rewrite(generated_identity_pure_exact _ _ _ _ _ _ Virtual)in Execute.
 change(bind_fresh first result(ScalarBinding(Bits Index(coalesced_virtual_thread groups(dim_x(context_thread_coordinates physical)))))=Returned local)in Execute.
 pose proof(proj1(proj2(coalesced_coordinate_instructions_exact _ _ _ _ Checked Shape Physical)))as Divide.
 rewrite(coalesced_known_binary_pure _ _ _ _ _ _ _ _ _ _ Context Thread Group Divide).
 eapply coalesced_agree_bind_fresh;eassumption.
Qed.
Theorem coalesced_block_query_transport:forall limits groups original physical setup fresh observations first second result local,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 (setup+3<=fresh)%nat->(forall id,In id observations->(id<fresh)%nat)->
 (forall id,(fresh<=id)%nat->second id=None)->
 coalesced_setup_bindings groups setup physical second->environments_agree_on observations first second->In result observations->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (generated_identity_instruction GpuBlockId result)first=Returned local->
 exists after,eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 [generated_identity_instruction GpuBlockId fresh;
  ScalarInstruction(fresh+1)%nat(unsigned_index_binary_operation Mul)[fresh;setup];
  ScalarInstruction result(unsigned_index_binary_operation Add)[(fresh+1)%nat;(setup+2)%nat]]second=Returned after /\
 environments_agree_on observations local after /\
 (forall id,(fresh+2<=id)%nat->after id=None).
Proof.
 intros limits groups original physical setup fresh observations first second result local Checked Shape Context
 SetupBelow ObservationsBelow Absent[Group[Thread Slot]]Agree Member Execute.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coalesced_valid_context_checked _ _(coalesced_virtual_context_valid _ _ _ _ Checked Shape Physical))as Virtual.
 rewrite(generated_identity_pure_exact _ _ _ _ _ _ Virtual)in Execute.
 change(bind_fresh first result(ScalarBinding(Bits Index(coalesced_virtual_block groups
 (dim_x(context_block_coordinates physical))(dim_x(context_thread_coordinates physical)))))=Returned local)in Execute.
 destruct(coalesced_bind_available second fresh
 (ScalarBinding(Bits Index(dim_x(context_block_coordinates physical))))(Absent fresh ltac:(lia)))as[queried Query].
 assert(MultiplyAbsent:queried(fresh+1)%nat=None).
 { rewrite(bind_fresh_frame _ _ _ _ _ Query)by lia;apply Absent;lia. }
 destruct(coalesced_bind_available queried(fresh+1)%nat
 (ScalarBinding(Bits Index(dim_x(context_block_coordinates physical)*groups)))MultiplyAbsent)as[scaled Scale].
 assert(QueryValue:queried fresh=Some(ScalarBinding(Bits Index(dim_x(context_block_coordinates physical))))).
 { eapply bind_fresh_lookup;exact Query. }
 assert(GroupValue:queried setup=Some(ScalarBinding(Bits Index groups))).
 { rewrite(bind_fresh_frame _ _ _ _ _ Query)by lia;exact Group. }
 assert(ScaleValue:scaled(fresh+1)%nat=Some(ScalarBinding(Bits Index(dim_x(context_block_coordinates physical)*groups)))).
 { eapply bind_fresh_lookup;exact Scale. }
 assert(SlotValue:scaled(setup+2)%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)mod groups)))).
 { rewrite(bind_fresh_frame _ _ _ _ _ Scale)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Query)by lia;exact Slot. }
 assert(ScaledAgree:environments_agree_on observations first scaled).
 { intros id Present;rewrite(bind_fresh_frame _ _ _ _ _ Scale)by(pose proof(ObservationsBelow id Present);lia).
   rewrite(bind_fresh_frame _ _ _ _ _ Query)by(pose proof(ObservationsBelow id Present);lia);apply Agree;exact Present. }
 destruct(coalesced_agree_bind_fresh _ _ _ _ _ _ ScaledAgree Member Execute)as[after[Bound Related]].
 destruct(proj2(proj2(coalesced_coordinate_instructions_exact _ _ _ _ Checked Shape Physical)))as[Multiply AddExecute].
 exists after;split.
 - cbn[eval_pure_prefix];rewrite(generated_identity_pure_exact _ _ _ _ _ _ Context).
   change(bind_execution(bind_fresh second fresh(ScalarBinding(Bits Index(dim_x(context_block_coordinates physical)))))
   (fun next=>eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
   [ScalarInstruction(fresh+1)%nat(unsigned_index_binary_operation Mul)[fresh;setup];
    ScalarInstruction result(unsigned_index_binary_operation Add)[(fresh+1)%nat;(setup+2)%nat]]next)=Returned after).
   rewrite Query;cbn[bind_execution eval_pure_prefix].
   rewrite(coalesced_known_binary_pure _ _ _ _ _ _ _ _ _ _ Context QueryValue GroupValue Multiply),Scale;cbn[bind_execution eval_pure_prefix].
   rewrite(coalesced_known_binary_pure _ _ _ _ _ _ _ _ _ _ Context ScaleValue SlotValue AddExecute),Bound;reflexivity.
 - split;[exact Related|];intros id Range.
   rewrite(bind_fresh_frame _ _ _ _ _ Bound)by(pose proof(ObservationsBelow result Member);lia).
   rewrite(bind_fresh_frame _ _ _ _ _ Scale)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Query)by lia;apply Absent;lia.
Qed.
