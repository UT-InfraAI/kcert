(** Word observations after writing a consecutive prefix of a stage output. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome
  FloatingBits FloatingValue FloatingCompute FloatingSoftware FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.phases Require Import ScalarSteps.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy SourceMemory.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition output_prefix cfg initial id (f : Z -> Z) limit next :=
  forall other j, flat_word cfg next other j =
    if Nat.eqb other id && (0 <=? j) && (j <? limit) then f j else flat_word cfg initial other j.

Lemma prefix_empty : forall cfg m id f, output_prefix cfg m id f 0 m.
Proof.
  intros * other j; destruct (Nat.eqb other id), (Z.leb_spec 0 j), (Z.ltb_spec j 0);
    cbn [andb]; try reflexivity; lia.
Qed.

Lemma prefix_frame : forall cfg initial id f n m other j,
  output_prefix cfg initial id f n m -> other <> id -> flat_word cfg m other j = flat_word cfg initial other j.
Proof. intros * Prefix Other; rewrite Prefix, (proj2 (Nat.eqb_neq _ _) Other); reflexivity. Qed.

Lemma prefix_next : forall cfg initial id f n m next, 0 <= n ->
  output_prefix cfg initial id f n m ->
  (forall other j, flat_word cfg next other j =
    if Nat.eqb other id && (j =? n) then f n else flat_word cfg m other j) ->
  output_prefix cfg initial id f (n+1) next.
Proof.
  intros * N Prefix Store other j. rewrite Store, Prefix.
  destruct (Nat.eqb other id), (Z.eqb_spec j n), (Z.leb_spec 0 j),
    (Z.ltb_spec j n), (Z.ltb_spec j (n+1)); cbn [andb]; subst; try reflexivity; lia.
Qed.

Lemma expr_binary_valid : forall op x y, floating_raw_valid Binary32 (policy_binary op x y).
Proof.
  intros; unfold policy_binary; destruct (floating_compute_binary _ _ _ _ _) eqn:E.
  - eapply floating_compute_binary_valid; exact E.
  - change (0 <= 0 < 4294967296); lia.
Qed.

Lemma expr_exp_valid : forall x, floating_raw_valid Binary32 (policy_exp x).
Proof.
  intros; unfold policy_exp; destruct (FloatingApproxSoftware.fp32_exp_approx x) eqn:E.
  - eapply (floating_software_valid SoftwareFP32ExpApproxV1); exact E.
  - change (0 <= 0 < 4294967296); lia.
Qed.

Lemma eval_index_divu_positive : forall x d, 0 <= x < scalar_modulus Index64 Index ->
  0 < d < scalar_modulus Index64 Index ->
  eval_scalar Index64 (index_binary DivU) [Bits Index x; Bits Index d] = Returned (Bits Index (x/d)).
Proof.
  intros * X D. unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index x),(value_wfb_index d) by lia.
  change (bind_execution (if d =? 0 then Undefined "division or remainder by zero"
    else Returned (PayloadBits (x/d))) (fun p => Returned (pack_scalar Index64 Index p)) = Returned (Bits Index (x/d))).
  rewrite (proj2 (Z.eqb_neq d 0) ltac:(lia)); cbn [bind_execution pack_scalar].
  unfold make_bits,normalize_bits; rewrite Z.mod_small; [reflexivity|].
  split; [apply Z.div_pos;lia|apply Z.div_lt_upper_bound; nia].
Qed.
