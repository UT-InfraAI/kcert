(** * Flag-guarded branches of the staged candidate.
    Every conditional in the candidate tests one bound flag and either yields one
    value or nothing. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext AccessEvents.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun ScalarSteps.
From Kcert.Forms.row_scan_stage Require Import StagedThread.
Import ListNotations.
Open Scope Z_scope.

Section Control.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.

Lemma segment_choice : forall expected types condition result ty yes no rest env memory (flag:bool) steps branch_env yielded value
    final_memory,
  env condition=Some (ScalarBinding (Bits (Integer W1) (flag_value flag))) ->
  segment_run Index64 cfg context YieldExit [ty] (if flag then yes else no) env memory steps (RegionEnd YieldExit [yielded])
    branch_env final_memory ->
  branch_env yielded=Some value -> runtime_binding_check Index64 ty value=true -> env result=None ->
  segment_run Index64 cfg context expected types (RegionDo (IfInstruction condition [result] [ty] yes no) rest) env memory
    (None::steps++[None]) rest (extend env result value) final_memory.
Proof.
  intros expected types condition result ty yes no rest env memory flag steps branch_env yielded value final_memory
    Condition Branch Yielded Typed Fresh.
  eapply segment_if with (values:=[value]).
  - exact checked.
  - unfold lookup_scalar;rewrite Condition;reflexivity.
  - apply flag_branch_check.
  - rewrite flag_branch_select;exact Branch.
  - cbn [lookup_bindings];rewrite Yielded;reflexivity.
  - cbn [runtime_arguments_check];rewrite Typed;reflexivity.
  - cbn [bind_runtime_values];rewrite (bind_fresh_extend _ _ _ Fresh);reflexivity.
Qed.

Lemma segment_guard : forall expected types condition yes no rest env memory (flag:bool) steps branch_env final_memory,
  env condition=Some (ScalarBinding (Bits (Integer W1) (flag_value flag))) ->
  segment_run Index64 cfg context YieldExit [] (if flag then yes else no) env memory steps (RegionEnd YieldExit [])
    branch_env final_memory ->
  segment_run Index64 cfg context expected types (RegionDo (IfInstruction condition [] [] yes no) rest) env memory
    (None::steps++[None]) rest env final_memory.
Proof.
  intros expected types condition yes no rest env memory flag steps branch_env final_memory Condition Branch.
  eapply segment_if with (values:=[]).
  - exact checked.
  - unfold lookup_scalar;rewrite Condition;reflexivity.
  - apply flag_branch_check.
  - rewrite flag_branch_select;exact Branch.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma segment_floating_step : forall expected types result operation operands rest env memory arguments value local,
  lookup_bindings env operands=Returned arguments -> eval_floating Index64 operation arguments=Returned value ->
  bind_fresh env result value=Returned local ->
  segment_run Index64 cfg context expected types (RegionDo (FloatingInstruction result operation operands) rest)
    env memory [None] rest local memory.
Proof.
  intros expected types result operation operands rest env memory arguments value local Lookup Eval Bind.
  apply segment_primitive;[reflexivity|exact checked| |intros;reflexivity].
  unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution];rewrite Lookup;cbn [bind_execution];
    rewrite (eval_floating_in_reference _ _ _ _ _ Eval);cbn [bind_execution];rewrite Bind;reflexivity.
Qed.

Lemma floating_check_bits : forall raw,floating_raw_validb Binary32 raw=true ->
  runtime_binding_check Index64 (FloatingType Binary32) (FloatingBinding (FloatBits Binary32 raw))=true.
Proof. intros raw Raw;cbn [runtime_binding_check floating_value_format floating_value_validb];rewrite Raw;reflexivity. Qed.

Lemma normalized_word_valid : forall z,floating_raw_validb Binary32 (normalize_bits Index64 (Integer W32) z)=true.
Proof.
  intros z;unfold floating_raw_validb,normalize_bits;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt.
  change (scalar_modulus Index64 (Integer W32)) with (2^32);change (floating_capacity Binary32) with (2^32).
  pose proof (Z.mod_pos_bound z (2^32) ltac:(lia));lia.
Qed.
End Control.
