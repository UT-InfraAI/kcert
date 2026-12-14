(** * Exact finite-width index operations for the ReLU execution proof. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Policies.kernelbench_relu Require Import Program Model Initialization.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Lemma relu_scalar_index_valid : forall value,0<=value<=relu_count ->
  value_wfb Index64 (Bits Index value)=true.
Proof.
  intros value Hv;apply value_wfb_spec.
  change (0<=value<18446744073709551616);unfold relu_count in *;lia.
Qed.
Lemma relu_scalar_index_bits : forall value,0<=value<=relu_count ->
  make_bits Index64 Index value=Bits Index value.
Proof.
  intros value Hv;unfold make_bits;rewrite normalize_bits_small;
    [reflexivity|change (0<=value<18446744073709551616);unfold relu_count in *;lia].
Qed.
Lemma relu_index_add_eval : forall x y,0<=x<=relu_count -> 0<=y<=relu_count -> x+y<=relu_count ->
  eval_scalar Index64 (relu_binary Add) [Bits Index x;Bits Index y]=Returned (Bits Index (x+y)).
Proof.
  intros x y Hx Hy Hsum.
  assert (Eargs:scalar_arguments_check Index64 [Index;Index] [Bits Index x;Bits Index y]=true).
  { cbn [scalar_arguments_check value_type scalar_type_eqb];rewrite !relu_scalar_index_valid by assumption;reflexivity. }
  change ((if scalar_arguments_check Index64 [Index;Index] [Bits Index x;Bits Index y]
    then Returned (make_bits Index64 Index (x+y)) else Unsupported "scalar operand binding")=Returned (Bits Index (x+y))).
  rewrite Eargs,relu_scalar_index_bits by lia;reflexivity.
Qed.
Lemma relu_index_mul_eval : forall x y,0<=x<=relu_count -> 0<=y<=relu_count -> x*y<=relu_count ->
  eval_scalar Index64 (relu_binary Mul) [Bits Index x;Bits Index y]=Returned (Bits Index (x*y)).
Proof.
  intros x y Hx Hy Hproduct.
  assert (Eargs:scalar_arguments_check Index64 [Index;Index] [Bits Index x;Bits Index y]=true).
  { cbn [scalar_arguments_check value_type scalar_type_eqb];rewrite !relu_scalar_index_valid by assumption;reflexivity. }
  change ((if scalar_arguments_check Index64 [Index;Index] [Bits Index x;Bits Index y]
    then Returned (make_bits Index64 Index (x*y)) else Unsupported "scalar operand binding")=Returned (Bits Index (x*y))).
  rewrite Eargs,relu_scalar_index_bits by nia;reflexivity.
Qed.
Lemma relu_index_constant_eval : forall value,0<=value<=relu_count ->
  eval_scalar Index64 (relu_constant value) []=Returned (Bits Index value).
Proof.
  intros value Hv.
  change ((if value_wfb Index64 (Bits Index value) then Returned (make_bits Index64 Index value)
    else Unsupported "scalar operation schema")=Returned (Bits Index value)).
  rewrite relu_scalar_index_valid,relu_scalar_index_bits by assumption;reflexivity.
Qed.
Lemma relu_scalar_context_checked : forall program block thread,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  check_launch_context a100_launch_limits (relu_context program block thread)=Returned tt.
Proof.
  intros program block thread Hb Ht.
  pose proof (relu_context_checked program block thread ltac:(lia) ltac:(lia)) as E.
  unfold check_bound_launch_context in E.
  assert (Es:launch_shape_eqb (context_launch (relu_context program block thread)) (relu_shape program)=true).
  { apply launch_shape_eqb_spec;reflexivity. }
  rewrite Es in E;exact E.
Qed.
Lemma relu_identity_block_eval : forall program block thread,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  eval_gpu_identity Index64 a100_launch_limits (relu_context program block thread)
    (relu_identity GpuBlockId) []=Returned (Bits Index (Z.of_nat block)).
Proof.
  intros program block thread Hb Ht.
  change (bind_execution (check_launch_context a100_launch_limits (relu_context program block thread))
    (fun _=>Returned (Bits Index (Z.of_nat block)))=Returned (Bits Index (Z.of_nat block))).
  rewrite relu_scalar_context_checked by assumption;reflexivity.
Qed.
Lemma relu_identity_thread_eval : forall program block thread,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  eval_gpu_identity Index64 a100_launch_limits (relu_context program block thread)
    (relu_identity GpuThreadId) []=Returned (Bits Index (Z.of_nat thread)).
Proof.
  intros program block thread Hb Ht.
  change (bind_execution (check_launch_context a100_launch_limits (relu_context program block thread))
    (fun _=>Returned (Bits Index (Z.of_nat thread)))=Returned (Bits Index (Z.of_nat thread))).
  rewrite relu_scalar_context_checked by assumption;reflexivity.
Qed.
Lemma relu_execution_context : forall program block thread,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  check_execution_context Index64 (PhysicalContext a100_launch_limits (relu_context program block thread))=Returned tt.
Proof. intros;change (check_launch_context a100_launch_limits (relu_context program block thread)=Returned tt);apply relu_scalar_context_checked;assumption. Qed.
