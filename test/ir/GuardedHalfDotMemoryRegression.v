From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory FloatingOps FloatingCompute
  ExecutionOutcome FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemref MemoryEquivalence.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace.
From Kcert.Test.ir Require Import GuardedHalfDotFoldRegression GuardedHalfDotOutputCorrectnessRegression NumericalOutputStoreRegression.
From Kcert.Analyses Require Import memory.NumericalOutputStore.
From Kcert.Analyses.numerics Require Import GuardedHalfDotMemory.
Import ListNotations.
Open Scope Z_scope.

Example actual_differing_half_dot_stores_preserve_complete_slot : forall order,
  budgeted_memory_observation order [output_slot 0]
    (fun _=>dot_output_budget DotFP16 3 281749854617600)
    (floating_write_memory order store_initial 0 store_allocation 0 Binary16 15361)
    (floating_write_memory order store_initial 0 store_allocation 0 Binary16 15360) /\
  floating_observation_defined order [output_slot 0]
    (floating_write_memory order store_initial 0 store_allocation 0 Binary16 15361).
Proof.
  intros order.
  destruct(budgeted_observation_empty order (fun _=>dot_output_budget DotFP16 3 281749854617600)
    store_initial store_initial (byte_memory_equiv_refl store_initial)) as [Prior Defined].
  eapply actual_guarded_half_dot_store_extend with (iw:=Index64) (cfg:=store_cfg order)
    (source_context:=store_context) (candidate_context:=store_context) (tail:=output_tail)
    (initial:=test_float 0) (samples:=tie_samples) (accumulator:=test_float 1065361408)
    (stored:=test_half 15361) (candidate:=test_half 15360)
    (terms:=[281474976710656;137438953472;137438953472])
    (source_view:=store_view) (candidate_view:=store_view) (source_args:=[Bits Index 0])
    (candidate_args:=[Bits Index 0]) (offset:=0) (id:=0%nat).
  - vm_compute;reflexivity.
  - exact source_tie_rounding_fold.
  - exact candidate_tie_rounding_fold.
  - change (3<=256)%nat;lia.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - change(dot_output_budget DotFP16 3 281749854617600<=dot_output_budget DotFP16 3 281749854617600);lia.
  - exact Prior.
  - exact Defined.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - destruct order;vm_compute;reflexivity.
  - destruct order;vm_compute;reflexivity.
  - intros slot [].
Qed.

Print Assumptions actual_differing_half_dot_stores_preserve_complete_slot.
