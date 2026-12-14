(** Existing SSA instructions construct each virtual participant coordinate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix prefix.PurePrefixFreshness mapping.RectangularPrefixBindings affine.LaunchDimensionConstants coalesce.CoalescedSetup coalesce.CoalescedIdentityTransport coarsen.CoarsenedLaunch coarsen.CoarsenedIndexArithmetic scheduling.ParticipantCoarseningCounts memory.BoundedIndexArithmetic.
Import ListNotations.
Open Scope Z_scope.
Definition coarsened_thread_setup factor member base:=
 [ScalarInstruction base(launch_index_constant factor)[];
 ScalarInstruction(base+1)%nat(launch_index_constant member)[];
 generated_identity_instruction GpuThreadId(base+2)%nat;
 ScalarInstruction(base+3)%nat(unsigned_index_binary_operation Mul)[(base+2)%nat;base];
 ScalarInstruction(base+4)%nat(unsigned_index_binary_operation Add)[(base+3)%nat;(base+1)%nat]].
Theorem coarsened_thread_setup_complete:forall limits factor original physical member base env,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->0<=member<factor->
 environment_absent_above base env->exists after,
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)(coarsened_thread_setup factor member base)env=Returned after/\
 after(base+4)%nat=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))/\
 environments_agree_below base env after/\environment_absent_above(base+5)%nat after.
Proof.
 intros limits factor original physical member base env Checked Shape Context Member Absent.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 destruct(coarsened_physical_index_ranges _ _ _ _ _ Checked Shape Physical Member)as[Factor[Slot[Thread[Product Virtual]]]].
 destruct(coarsened_coordinate_instructions_exact _ _ _ _ _ Checked Shape Physical Member)as[Multiply AddValue].
 destruct(coalesced_bind_available env base(ScalarBinding(Bits Index factor))(Absent base ltac:(lia)))as[first First].
 assert(AbsentSecond:first(base+1)%nat=None)by(rewrite(bind_fresh_frame _ _ _ _ _ First)by lia;apply Absent;lia).
 destruct(coalesced_bind_available first(base+1)%nat(ScalarBinding(Bits Index member))AbsentSecond)as[second Second].
 assert(AbsentThread:second(base+2)%nat=None).
 { rewrite(bind_fresh_frame _ _ _ _ _ Second)by lia;rewrite(bind_fresh_frame _ _ _ _ _ First)by lia;apply Absent;lia. }
 destruct(coalesced_bind_available second(base+2)%nat(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical))))AbsentThread)as[third Third].
 assert(AbsentProduct:third(base+3)%nat=None).
 { rewrite(bind_fresh_frame _ _ _ _ _ Third)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Second)by lia;rewrite(bind_fresh_frame _ _ _ _ _ First)by lia;apply Absent;lia. }
 destruct(coalesced_bind_available third(base+3)%nat(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)*factor)))AbsentProduct)as[fourth Fourth].
 assert(AbsentVirtual:fourth(base+4)%nat=None).
 { rewrite(bind_fresh_frame _ _ _ _ _ Fourth)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Third)by lia;
 rewrite(bind_fresh_frame _ _ _ _ _ Second)by lia;rewrite(bind_fresh_frame _ _ _ _ _ First)by lia;apply Absent;lia. }
 destruct(coalesced_bind_available fourth(base+4)%nat
 (ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))AbsentVirtual)as[after Fifth].
 assert(ThreadValue:third(base+2)%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)))))by(eapply bind_fresh_lookup;exact Third).
 assert(FactorValue:third base=Some(ScalarBinding(Bits Index factor))).
 { rewrite(bind_fresh_frame _ _ _ _ _ Third)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Second)by lia;eapply bind_fresh_lookup;exact First. }
 assert(ProductValue:fourth(base+3)%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)*factor))))by(eapply bind_fresh_lookup;exact Fourth).
 assert(MemberValue:fourth(base+1)%nat=Some(ScalarBinding(Bits Index member))).
 { rewrite(bind_fresh_frame _ _ _ _ _ Fourth)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Third)by lia;eapply bind_fresh_lookup;exact Second. }
 assert(FactorValid:value_well_formed(launch_index_width limits)(Bits Index factor))by(unfold value_well_formed;pose proof(index_half_below_modulus(launch_index_width limits));lia).
 assert(MemberValid:value_well_formed(launch_index_width limits)(Bits Index member))by(unfold value_well_formed;pose proof(index_half_below_modulus(launch_index_width limits));lia).
 exists after;split.
 - unfold coarsened_thread_setup;cbn[eval_pure_prefix].
   rewrite(pure_launch_index_constant_exact _ _ _ _ _ Context FactorValid),First;cbn[bind_execution eval_pure_prefix].
   rewrite(pure_launch_index_constant_exact _ _ _ _ _ Context MemberValid),Second;cbn[bind_execution eval_pure_prefix].
   rewrite(generated_identity_pure_exact _ _ _ _ _ _ Context).
   change(bind_execution(bind_fresh second(base+2)%nat(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)))))
    (fun next=>eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
    [ScalarInstruction(base+3)%nat(unsigned_index_binary_operation Mul)[(base+2)%nat;base];
     ScalarInstruction(base+4)%nat(unsigned_index_binary_operation Add)[(base+3)%nat;(base+1)%nat]]next)=Returned after).
   rewrite Third;cbn[bind_execution eval_pure_prefix].
   rewrite(coalesced_known_binary_pure _ _ _ _ _ _ _ _ _ _ Context ThreadValue FactorValue Multiply),Fourth;cbn[bind_execution eval_pure_prefix].
   rewrite(coalesced_known_binary_pure _ _ _ _ _ _ _ _ _ _ Context ProductValue MemberValue AddValue),Fifth;reflexivity.
 - split;[eapply bind_fresh_lookup;exact Fifth|];split.
   + intros id Below;symmetry.
     rewrite(bind_fresh_frame _ _ _ _ _ Fifth)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Fourth)by lia;
     rewrite(bind_fresh_frame _ _ _ _ _ Third)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Second)by lia;rewrite(bind_fresh_frame _ _ _ _ _ First)by lia;reflexivity.
   + intros id Above.
     rewrite(bind_fresh_frame _ _ _ _ _ Fifth)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Fourth)by lia;
     rewrite(bind_fresh_frame _ _ _ _ _ Third)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Second)by lia;rewrite(bind_fresh_frame _ _ _ _ _ First)by lia;apply Absent;lia.
Qed.
