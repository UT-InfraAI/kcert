From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemref MemoryEquivalence.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput halfdot.HalfDotForm readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Numerics Require Import CanonicalGuardedDotStore.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
From Kcert.Test.ir Require Import PairedOutputFramingRegression.
From Kcert.Test.ir Require Import GuardedHalfDotOutputExecutionRegression.
From Kcert.Test.ir Require Import GuardedHalfDotOutputNumericsRegression.
From Kcert.Domains.halfdot Require Import GuardedHalfDotConstructorCoupling.
From Kcert.Numerics.output Require Import CanonicalGuardedDotStoreNumerics.
Import ListNotations.
Open Scope Z_scope.

Definition canonical_store_budget count left right :=fun (_:floating_output_slot)=>original_half_dot_local_budget(guarded_loop_form output_shape)50 Index64 output_cfg output_context
 (output_env count left right)14 0 count paired_memory.

Example canonical_actual_nonzero_dot_store:
 actual_paired_floating_store Index64 paired_cfg paired_context paired_context Binary16(ordered_output_slot Binary16 0 0 0)
 (canonical_store_budget 17 15360 11878)paired_memory paired_memory(paired_after 16076)(paired_after 16074).
Proof.
 eapply actual_canonical_guarded_dot_store with(shape:=output_shape)(guard:=output_guard)(ids:=output_ids)(result:=29%nat)
 (source_fuel:=50%nat)(truncate_fuel:=8%nat)(candidate_fuel:=300%nat)(iw:=Index64)(cfg:=output_cfg)(context:=output_context)
 (source_parent:=output_env 17 15360 11878)(source_after:=output_source_after 17 15360 11878 1071221760)
 (source_truncated:=output_source_truncated 17 15360 11878 1071221760 16076)(candidate_first:=output_env 17 15360 11878)
 (upper:=17)(source_value:=FloatingBinding(FloatBits Binary16 16076))(candidate_value:=FloatingBinding(FloatBits Binary16 16074))
 (source_view:=paired_view 0)(candidate_view:=paired_view 0)(source_args:=[Bits Index 0])(candidate_args:=[Bits Index 0]).
 - vm_compute;reflexivity.
 - reflexivity.
 - discriminate.
 - discriminate.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - change(17<=256)%nat;lia.
 - intros id Member;reflexivity.
 - apply output_all_raw_constructor_facts;intros id;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example canonical_actual_nonzero_store_initializes_processed_slot:
 processed_output_memory LittleEndian(canonical_store_budget 17 15360 11878)paired_memory paired_memory
 [ordered_output_slot Binary16 0 0 0](paired_after 16076)(paired_after 16074).
Proof.
 eapply processed_output_memory_store with(iw:=Index64)(cfg:=paired_cfg)(source_context:=paired_context)(candidate_context:=paired_context)(format:=Binary16).
 - apply processed_output_memory_empty;apply byte_memory_equiv_refl.
 - intros slot[].
 - exact canonical_actual_nonzero_dot_store.
Qed.

Example canonical_exception_budget_zero:canonical_store_budget 2 32256 16384(ordered_output_slot Binary16 0 0 0)=0.
Proof. vm_compute;reflexivity. Qed.
Example canonical_actual_exception_exact_store:
 actual_paired_floating_store Index64 paired_cfg paired_context paired_context Binary16(ordered_output_slot Binary16 0 0 0)
 (canonical_store_budget 2 32256 16384)paired_memory paired_memory(paired_after 32256)(paired_after 32256).
Proof.
 eapply actual_canonical_guarded_dot_store with(shape:=output_shape)(guard:=output_guard)(ids:=output_ids)(result:=29%nat)
 (source_fuel:=50%nat)(truncate_fuel:=8%nat)(candidate_fuel:=300%nat)(iw:=Index64)(cfg:=output_cfg)(context:=output_context)
 (source_parent:=output_env 2 32256 16384)(source_after:=output_source_after 2 32256 16384 2143289344)
 (source_truncated:=output_source_truncated 2 32256 16384 2143289344 32256)(candidate_first:=output_env 2 32256 16384)
 (upper:=2)(source_value:=FloatingBinding(FloatBits Binary16 32256))(candidate_value:=FloatingBinding(FloatBits Binary16 32256))
 (source_view:=paired_view 0)(candidate_view:=paired_view 0)(source_args:=[Bits Index 0])(candidate_args:=[Bits Index 0]).
 - vm_compute;reflexivity.
 - reflexivity.
 - discriminate.
 - discriminate.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - change(2<=256)%nat;lia.
 - intros id Member;reflexivity.
 - apply output_all_raw_constructor_facts;intros id;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
