(** * Exact scalar result specification for KernelBench ReLU.
    Comparison and selection preserve actual NaN payload bits.
    Negative zero and nonpositive numerical inputs produce positive zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Floats.SpecFloat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingCompute FloatingConversions FloatingOps.
Import ListNotations.
Open Scope Z_scope.

Definition relu_nonpositive raw := floating_compare_result FloatOrderedLessEqual
  (SpecFloat.SFcompare (floating_compute_decode Binary32 raw) (S754_zero false)).
Definition relu_raw raw := if relu_nonpositive raw then 0 else raw.
Definition relu_input_valid values := Forall (floating_raw_valid Binary32) values.
Definition relu_result values := map relu_raw values.
Definition relu_scalar_evaluate raw :=
  bind_execution (eval_floating Index64 (FloatCompare Binary32 FloatOrderedLessEqual)
    [FloatingBinding (FloatBits Binary32 raw);FloatingBinding (FloatBits Binary32 0)])
    (fun condition=>eval_floating Index64 (FloatSelect Binary32)
      [condition;FloatingBinding (FloatBits Binary32 0);FloatingBinding (FloatBits Binary32 raw)]).

Lemma relu_positive_zero_valid : floating_raw_valid Binary32 0.
Proof. change (0<=0<4294967296);lia. Qed.

Lemma relu_raw_valid : forall raw,floating_raw_valid Binary32 raw ->
  floating_raw_valid Binary32 (relu_raw raw).
Proof. intros;unfold relu_raw;destruct (relu_nonpositive raw);[apply relu_positive_zero_valid|exact H]. Qed.

Theorem relu_result_valid : forall values,relu_input_valid values -> relu_input_valid (relu_result values).
Proof.
  intros values H;unfold relu_input_valid,relu_result in *.
  induction H;cbn;constructor;auto using relu_raw_valid.
Qed.

Theorem relu_result_length : forall values,length (relu_result values)=length values.
Proof. intros;apply length_map. Qed.

Lemma relu_comparison : forall raw,floating_raw_valid Binary32 raw ->
  floating_compute_compare Binary32 FloatOrderedLessEqual raw 0=Some (relu_nonpositive raw).
Proof.
  intros raw Hv;apply floating_raw_validb_spec in Hv.
  unfold floating_compute_compare;rewrite Hv;change
    (Some (floating_compare_result FloatOrderedLessEqual
      (SpecFloat.SFcompare (floating_compute_decode Binary32 raw) (S754_zero false)))=
      Some (relu_nonpositive raw));reflexivity.
Qed.

Lemma relu_compare_eval : forall raw,floating_raw_valid Binary32 raw ->
  eval_floating Index64 (FloatCompare Binary32 FloatOrderedLessEqual)
    [FloatingBinding (FloatBits Binary32 raw);FloatingBinding (FloatBits Binary32 0)]=
  Returned (ScalarBinding (Bits (Integer W1) (if relu_nonpositive raw then 1 else 0))).
Proof.
  intros raw Hv;pose proof (relu_comparison raw Hv) as E.
  apply floating_raw_validb_spec in Hv.
  apply eval_floating_checked_payload.
  - reflexivity.
  - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check
      floating_value_format floating_format_eqb floating_value_validb];rewrite Hv;reflexivity.
  - cbn [eval_floating_payload];rewrite E;destruct (relu_nonpositive raw);reflexivity.
  - destruct (relu_nonpositive raw);reflexivity.
Qed.

Lemma relu_select_eval : forall raw (condition:bool),floating_raw_valid Binary32 raw ->
  eval_floating Index64 (FloatSelect Binary32)
    [ScalarBinding (Bits (Integer W1) (if condition then 1 else 0));
     FloatingBinding (FloatBits Binary32 0);FloatingBinding (FloatBits Binary32 raw)]=
  Returned (FloatingBinding (FloatBits Binary32 (if condition then 0 else raw))).
Proof.
  intros raw condition Hv;apply floating_raw_validb_spec in Hv.
  apply eval_floating_checked_payload.
  - reflexivity.
  - destruct condition;cbn [floating_operation_operands runtime_arguments_check runtime_binding_check
      floating_value_format floating_format_eqb floating_value_validb];rewrite Hv;reflexivity.
  - destruct condition;reflexivity.
  - destruct condition;[reflexivity|exact Hv].
Qed.

Theorem relu_scalar_refinement : forall raw,floating_raw_valid Binary32 raw ->
  relu_scalar_evaluate raw=Returned (FloatingBinding (FloatBits Binary32 (relu_raw raw))).
Proof.
  intros raw Hv;unfold relu_scalar_evaluate,relu_raw.
  rewrite relu_compare_eval by exact Hv;cbn [bind_execution].
  apply relu_select_eval;exact Hv.
Qed.

Theorem relu_nan_transport : forall raw,
  floating_compute_decode Binary32 raw=S754_nan -> relu_raw raw=raw.
Proof. intros raw E;unfold relu_raw,relu_nonpositive;rewrite E;reflexivity. Qed.

Theorem relu_nonpositive_zero : forall raw,
  relu_nonpositive raw=true -> relu_raw raw=0.
Proof. intros raw E;unfold relu_raw;rewrite E;reflexivity. Qed.

Theorem relu_other_transport : forall raw,
  relu_nonpositive raw=false -> relu_raw raw=raw.
Proof. intros raw E;unfold relu_raw;rewrite E;reflexivity. Qed.

Theorem relu_select_outcome_exact : forall args actual reference,
  floating_operation_outcome Index64 (FloatSelect Binary32) args actual ->
  eval_floating Index64 (FloatSelect Binary32) args=Returned reference -> actual=reference.
Proof.
  intros args actual reference [chosen [E H]] Er.
  cbn [floating_operation_arithmetic] in H;rewrite Er in E;inversion E;subst;congruence.
Qed.
