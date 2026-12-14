(** A generated readonly FP32 local reduction with a sticky product guard. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute FloatingConversions.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFmaExecution halfdot.GuardedHalfDotSyntax readonly.ReadonlyRegion.
Import ListNotations.
Definition local_fp32_types := [FloatingType Binary32;ScalarType (Integer W1)].
Definition local_fp32_guard_instructions tail ids := [
  FloatingInstruction (guarded_dot_lower_ok ids) (FloatCompare Binary32 FloatOrderedLessEqual)
    [guarded_dot_negative_constant ids;half_dot_product tail];
  FloatingInstruction (guarded_dot_upper_ok ids) (FloatCompare Binary32 FloatOrderedLessEqual)
    [half_dot_product tail;guarded_dot_positive_constant ids];
  ScalarInstruction (guarded_dot_pair_ok ids) guarded_half_dot_and_operation
    [guarded_dot_lower_ok ids;guarded_dot_upper_ok ids];
  ScalarInstruction (guarded_dot_next_ok ids) guarded_half_dot_and_operation
    [guarded_dot_valid_carry ids;guarded_dot_pair_ok ids];
  FloatingInstruction (half_dot_next tail) (FloatBinary Binary32 NearestEven ComputeAdd)
    [half_dot_carry tail;half_dot_product tail]
].
Definition local_fp32_tail_instructions tail ids := half_dot_fma_common tail++local_fp32_guard_instructions tail ids.
Definition local_fp32_tail_region tail ids := fold_right RegionDo
  (RegionEnd YieldExit [half_dot_next tail;guarded_dot_next_ok ids]) (local_fp32_tail_instructions tail ids).
Definition local_fp32_form_region form ids := fold_right RegionDo
  (local_fp32_tail_region (half_dot_suffix form) ids) (half_dot_prefix form).
Theorem local_fp32_tail_readonly : forall tail ids,readonly_regionb (local_fp32_tail_region tail ids)=true.
Proof. reflexivity. Qed.
Theorem local_fp32_form_readonly : forall form ids,
 forallb readonly_primitiveb (half_dot_prefix form)=true ->readonly_regionb (local_fp32_form_region form ids)=true.
Proof.
 intros [prefix tail] ids Readonly;cbn [local_fp32_form_region half_dot_prefix half_dot_suffix] in *.
 induction prefix as [|instruction prefix IH];cbn in *.
 - reflexivity.
 - apply Bool.andb_true_iff in Readonly as [Head Rest];specialize(IH Rest).
   destruct instruction;cbn in Head|-*;try discriminate;exact IH.
Qed.
Theorem local_fp32_form_memory : forall form ids iw cfg context fuel env memory values final,
 forallb readonly_primitiveb (half_dot_prefix form)=true ->
 eval_region_in_context fuel iw cfg context YieldExit local_fp32_types (local_fp32_form_region form ids)
 env memory=Returned(values,final)->final=memory.
Proof. intros;eapply readonly_region_memory;[eapply local_fp32_form_readonly;exact H|exact H0]. Qed.
