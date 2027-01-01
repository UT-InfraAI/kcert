(** * Canonical affine index & scalar expression DAG recognizers with runtime soundness.

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Provides:
    1. Parameter buffer metadata extraction from [decoded_function_parameters];
    2. Symbolic [index_expr] and canonical [affine_linear] normalization with
       both pure integer soundness ([index_expr_to_affine_sound]), runtime
       soundness ([eval_index_expr_rt_to_affine_sound],
       [eval_index_expr_rt_mod_to_affine_sound]), and Euclidean split-half
       disjointness ([split_half_disjoint_sound]);
    3. Canonical straight-line [bound_scalar_expr] / [bound_bool_expr] /
       [i32_bit_expr] / [bound_scalar_dag] recognizer with strict policy-separated
       normalization ([normalize_scalar_expr_for]) and exact IEEE-754 binary32
       filter ([bound_scalar_expr_exact_okb]);
    4. Concrete runtime evaluators ([eval_index_expr_rt],
       [eval_bound_scalar_expr], [eval_bound_bool_expr], [eval_i32_bit_expr],
       [eval_sym_store], [eval_sym_stores]) matching KCert's [StructuredIR]
       semantics 1-to-1;
    5. End-to-end soundness theorems:
       - [step_straight_instr_sound]
       - [run_straight_instrs_sound] & [run_straight_instrs_readonly_sound]
       - [eval_region_split_straight_sound]
       - [eval_bound_scalar_expr_exact_sound]. *)

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome
  RuntimeBinding RuntimeTypes Structured StructuredIR RuntimeMemory
  FloatingBits FloatingValue FloatingMode FloatingCompute FloatingUnary
  FloatingConversions FloatingBitcast FloatingSoftware FloatingHardware FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedMemref LaunchContext.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.tile Require Import ScratchpadTileIR AtomicTileSemantics.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ** 1. Storage widths and function parameter metadata *)

Definition floating_format_storage (f : floating_format) : storage_width :=
  match f with
  | Binary32 => Store32
  | Binary16 | BFloat16 => Store16
  | Float8E4M3FN | Float8E5M2 => Store8
  end.

Record param_buf_info := {
  pbi_pos : nat;
  pbi_ssa_id : nat;
  pbi_format : floating_format;
  pbi_extent : Z;
}.

Fixpoint extract_param_bufs_aux (pos : nat) (params : list (nat * runtime_type))
    : list param_buf_info :=
  match params with
  | [] => []
  | (sid, FloatingMemrefType fmt constraints) :: rest =>
      match iteration_view_shape (FloatingMemrefType fmt constraints) with
      | Some (w, ext) =>
          if storage_eqb w (floating_format_storage fmt) && (0 <? ext) then
            {| pbi_pos := pos; pbi_ssa_id := sid; pbi_format := fmt; pbi_extent := ext |}
              :: extract_param_bufs_aux (S pos) rest
          else extract_param_bufs_aux (S pos) rest
      | None => extract_param_bufs_aux (S pos) rest
      end
  | _ :: rest => extract_param_bufs_aux (S pos) rest
  end.

Definition extract_param_bufs (params : list (nat * runtime_type)) : list param_buf_info :=
  extract_param_bufs_aux 0%nat params.

Definition lookup_param_buf_by_ssa (bufs : list param_buf_info) (sid : nat)
    : option param_buf_info :=
  find (fun b => Nat.eqb (pbi_ssa_id b) sid) bufs.

Definition lookup_param_buf_by_pos (bufs : list param_buf_info) (pos : nat)
    : option param_buf_info :=
  find (fun b => Nat.eqb (pbi_pos b) pos) bufs.

Fixpoint lookup_param_float_aux (pos : nat) (params : list (nat * runtime_type)) (sid : nat)
    : option (nat * floating_format) :=
  match params with
  | [] => None
  | (pid, FloatingType fmt) :: rest =>
      if Nat.eqb pid sid then Some (pos, fmt) else lookup_param_float_aux (S pos) rest sid
  | _ :: rest => lookup_param_float_aux (S pos) rest sid
  end.

Definition lookup_param_float (params : list (nat * runtime_type)) (sid : nat)
    : option (nat * floating_format) :=
  lookup_param_float_aux 0%nat params sid.

Lemma extract_param_bufs_aux_pos_ge : forall params base b,
  In b (extract_param_bufs_aux base params) -> (base <= pbi_pos b)%nat.
Proof.
  induction params as [|[sid ty] rest IH]; intros base b Hin; cbn [extract_param_bufs_aux] in Hin; [contradiction|].
  destruct ty; try (specialize (IH (S base) b Hin); lia).
  destruct (iteration_view_shape (FloatingMemrefType format ty)) as [[w ext]|]; [|specialize (IH (S base) b Hin); lia].
  destruct (storage_eqb w (floating_format_storage format) && (0 <? ext));
    [|specialize (IH (S base) b Hin); lia].
  destruct Hin as [<-|Hin]; [cbn; lia | specialize (IH (S base) b Hin); lia].
Qed.

Lemma extract_param_bufs_aux_pos_ext : forall params base b,
  In b (extract_param_bufs_aux base params) ->
  0 < pbi_extent b /\
  exists constraints,
    nth_error params (pbi_pos b - base)%nat =
      Some (pbi_ssa_id b, FloatingMemrefType (pbi_format b) constraints).
Proof.
  induction params as [|[sid ty] rest IH]; intros base b Hin; cbn [extract_param_bufs_aux] in Hin; [contradiction|].
  destruct ty as [sc|cs|fmt|fmt cs].
  - destruct (IH (S base) b Hin) as [Hext [c Hnth]].
    pose proof (extract_param_bufs_aux_pos_ge rest (S base) b Hin) as Hpos.
    split; [exact Hext|exists c; replace (pbi_pos b - base)%nat with (S (pbi_pos b - S base))%nat by lia; exact Hnth].
  - destruct (IH (S base) b Hin) as [Hext [c Hnth]].
    pose proof (extract_param_bufs_aux_pos_ge rest (S base) b Hin) as Hpos.
    split; [exact Hext|exists c; replace (pbi_pos b - base)%nat with (S (pbi_pos b - S base))%nat by lia; exact Hnth].
  - destruct (IH (S base) b Hin) as [Hext [c Hnth]].
    pose proof (extract_param_bufs_aux_pos_ge rest (S base) b Hin) as Hpos.
    split; [exact Hext|exists c; replace (pbi_pos b - base)%nat with (S (pbi_pos b - S base))%nat by lia; exact Hnth].
  - destruct (iteration_view_shape (FloatingMemrefType fmt cs)) as [[w ext]|] eqn:Esh.
    + destruct (storage_eqb w (floating_format_storage fmt) && (0 <? ext)) eqn:Eok.
      * destruct Hin as [<-|Hin].
        -- apply Bool.andb_true_iff in Eok as [_ Hext]; apply Z.ltb_lt in Hext.
           cbn; rewrite Nat.sub_diag; split; [exact Hext|exists cs; reflexivity].
        -- destruct (IH (S base) b Hin) as [Hext [c Hnth]].
           pose proof (extract_param_bufs_aux_pos_ge rest (S base) b Hin) as Hpos.
           split; [exact Hext|exists c; replace (pbi_pos b - base)%nat with (S (pbi_pos b - S base))%nat by lia; exact Hnth].
      * destruct (IH (S base) b Hin) as [Hext [c Hnth]].
        pose proof (extract_param_bufs_aux_pos_ge rest (S base) b Hin) as Hpos.
        split; [exact Hext|exists c; replace (pbi_pos b - base)%nat with (S (pbi_pos b - S base))%nat by lia; exact Hnth].
    + destruct (IH (S base) b Hin) as [Hext [c Hnth]].
      pose proof (extract_param_bufs_aux_pos_ge rest (S base) b Hin) as Hpos.
      split; [exact Hext|exists c; replace (pbi_pos b - base)%nat with (S (pbi_pos b - S base))%nat by lia; exact Hnth].
Qed.

Lemma extract_param_bufs_sound : forall params b,
  In b (extract_param_bufs params) ->
  0 < pbi_extent b /\
  exists constraints,
    nth_error params (pbi_pos b) =
      Some (pbi_ssa_id b, FloatingMemrefType (pbi_format b) constraints).
Proof.
  intros params b Hin.
  destruct (extract_param_bufs_aux_pos_ext params 0%nat b Hin) as [Hext [c Hnth]].
  rewrite Nat.sub_0_r in Hnth; split; [exact Hext|exists c; exact Hnth].
Qed.

Lemma lookup_param_buf_by_pos_sound : forall params pos b,
  lookup_param_buf_by_pos (extract_param_bufs params) pos = Some b ->
  pbi_pos b = pos /\ 0 < pbi_extent b /\
  exists constraints,
    nth_error params pos = Some (pbi_ssa_id b, FloatingMemrefType (pbi_format b) constraints).
Proof.
  intros params pos b H.
  unfold lookup_param_buf_by_pos in H.
  apply find_some in H as [Hin Heq].
  apply Nat.eqb_eq in Heq; subst pos.
  destruct (extract_param_bufs_sound params b Hin) as [Hext [c Hnth]].
  repeat split; [exact Hext|exists c; exact Hnth].
Qed.

Lemma lookup_param_buf_by_ssa_sound : forall params sid b,
  lookup_param_buf_by_ssa (extract_param_bufs params) sid = Some b ->
  pbi_ssa_id b = sid /\ 0 < pbi_extent b /\
  exists constraints,
    nth_error params (pbi_pos b) = Some (sid, FloatingMemrefType (pbi_format b) constraints).
Proof.
  intros params sid b H.
  unfold lookup_param_buf_by_ssa in H.
  apply find_some in H as [Hin Heq].
  apply Nat.eqb_eq in Heq; subst sid.
  destruct (extract_param_bufs_sound params b Hin) as [Hext [c Hnth]].
  repeat split; [exact Hext|exists c; exact Hnth].
Qed.

Lemma lookup_param_float_aux_sound : forall params base sid pos fmt,
  lookup_param_float_aux base params sid = Some (pos, fmt) ->
  (base <= pos)%nat /\
  nth_error params (pos - base)%nat = Some (sid, FloatingType fmt).
Proof.
  induction params as [|[pid ty] rest IH]; intros base sid pos fmt H; cbn in H; [discriminate|].
  destruct ty; try (destruct (IH (S base) sid pos fmt H) as [Hge Hnth];
    split; [lia|replace (pos - base)%nat with (S (pos - S base))%nat by lia; exact Hnth]).
  destruct (Nat.eqb pid sid) eqn:Eid.
  - apply Nat.eqb_eq in Eid; injection H as <- <-; subst pid.
    rewrite Nat.sub_diag; split; [lia|reflexivity].
  - destruct (IH (S base) sid pos fmt H) as [Hge Hnth].
    split; [lia|replace (pos - base)%nat with (S (pos - S base))%nat by lia; exact Hnth].
Qed.

Lemma lookup_param_float_sound : forall params sid pos fmt,
  lookup_param_float params sid = Some (pos, fmt) ->
  nth_error params pos = Some (sid, FloatingType fmt).
Proof.
  intros params sid pos fmt H.
  destruct (lookup_param_float_aux_sound params 0%nat sid pos fmt H) as [_ Hnth].
  rewrite Nat.sub_0_r in Hnth; exact Hnth.
Qed.

(** ** 2. Small decidable equality helpers *)

Definition integer_predicate_eqb (a b : integer_predicate) : bool :=
  match a, b with
  | Eq, Eq | Ne, Ne | SLt, SLt | SLe, SLe | SGt, SGt | SGe, SGe
  | ULt, ULt | ULe, ULe | UGt, UGt | UGe, UGe => true
  | _, _ => false
  end.

Lemma integer_predicate_eqb_spec : forall a b,
  integer_predicate_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.

Definition floating_predicate_eqb (a b : floating_predicate) : bool :=
  match a, b with
  | FloatAlwaysFalse, FloatAlwaysFalse
  | FloatOrderedEqual, FloatOrderedEqual
  | FloatOrderedGreater, FloatOrderedGreater
  | FloatOrderedGreaterEqual, FloatOrderedGreaterEqual
  | FloatOrderedLess, FloatOrderedLess
  | FloatOrderedLessEqual, FloatOrderedLessEqual
  | FloatOrderedNotEqual, FloatOrderedNotEqual
  | FloatOrdered, FloatOrdered
  | FloatUnorderedEqual, FloatUnorderedEqual
  | FloatUnorderedGreater, FloatUnorderedGreater
  | FloatUnorderedGreaterEqual, FloatUnorderedGreaterEqual
  | FloatUnorderedLess, FloatUnorderedLess
  | FloatUnorderedLessEqual, FloatUnorderedLessEqual
  | FloatUnorderedNotEqual, FloatUnorderedNotEqual
  | FloatUnordered, FloatUnordered
  | FloatAlwaysTrue, FloatAlwaysTrue => true
  | _, _ => false
  end.

Lemma floating_predicate_eqb_spec : forall a b,
  floating_predicate_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.

Definition floating_software_algorithm_eqb (a b : floating_software_algorithm) : bool :=
  match a, b with
  | SoftwareFP32ExpV2, SoftwareFP32ExpV2
  | SoftwareFP32ExpApproxV1, SoftwareFP32ExpApproxV1
  | SoftwareFP32LogApproxV1, SoftwareFP32LogApproxV1
  | SoftwareFP32Log1pApproxV1, SoftwareFP32Log1pApproxV1
  | SoftwareFP32ErfApproxV1, SoftwareFP32ErfApproxV1 => true
  | _, _ => false
  end.

Lemma floating_software_algorithm_eqb_spec : forall a b,
  floating_software_algorithm_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.

Definition floating_software_binary_algorithm_eqb (a b : floating_software_binary_algorithm) : bool :=
  match a, b with
  | SoftwareFP32DivApproxV1, SoftwareFP32DivApproxV1 => true
  end.

Lemma floating_software_binary_algorithm_eqb_spec : forall a b,
  floating_software_binary_algorithm_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.

Definition fp32_hopper_unary_eqb (a b : fp32_hopper_unary) : bool :=
  match a, b with
  | HopperFP32Tanh, HopperFP32Tanh
  | HopperFP32Rsqrt, HopperFP32Rsqrt => true
  | _, _ => false
  end.

Lemma fp32_hopper_unary_eqb_spec : forall a b,
  fp32_hopper_unary_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.

Definition floating_hardware_algorithm_eqb (a b : floating_hardware_algorithm) : bool :=
  match a, b with
  | HardwareFP32ExpV1, HardwareFP32ExpV1
  | HardwareFP32LogV1, HardwareFP32LogV1
  | HardwareFP32ErfV1, HardwareFP32ErfV1 => true
  | HardwareFP32HopperUnary h1, HardwareFP32HopperUnary h2 => fp32_hopper_unary_eqb h1 h2
  | _, _ => false
  end.

Lemma floating_hardware_algorithm_eqb_spec : forall a b,
  floating_hardware_algorithm_eqb a b = true <-> a = b.
Proof.
  destruct a, b; cbn; split; intro H; try discriminate; try reflexivity; try congruence.
  - apply fp32_hopper_unary_eqb_spec in H; congruence.
  - inversion H; subst; apply fp32_hopper_unary_eqb_spec; reflexivity.
Qed.

Definition floating_hardware_binary_algorithm_eqb (a b : floating_hardware_binary_algorithm) : bool :=
  match a, b with
  | HardwareFP32DivV1, HardwareFP32DivV1 => true
  end.

Lemma floating_hardware_binary_algorithm_eqb_spec : forall a b,
  floating_hardware_binary_algorithm_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.

Definition nat_inb (x : nat) (xs : list nat) : bool :=
  existsb (Nat.eqb x) xs.

Lemma nat_inb_spec : forall x xs, nat_inb x xs = true <-> In x xs.
Proof.
  intros x xs; unfold nat_inb; rewrite existsb_exists; split.
  - intros [y [Hin Heq]]; apply Nat.eqb_eq in Heq; subst; exact Hin.
  - intros Hin; exists x; split; [exact Hin|apply Nat.eqb_refl].
Qed.

Fixpoint nat_dedup (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: rest => if nat_inb x rest then nat_dedup rest else x :: nat_dedup rest
  end.

Lemma nat_dedup_in : forall xs x, In x (nat_dedup xs) <-> In x xs.
Proof.
  induction xs as [|h t IH]; intro x; cbn; [tauto|].
  destruct (nat_inb h t) eqn:E.
  - apply nat_inb_spec in E; rewrite IH; split; [right; auto|intros [->|Ht]; auto].
  - cbn; rewrite IH; tauto.
Qed.

(** ** 3. Symbolic index expressions and canonical affine form *)

Inductive index_expr :=
  | IdxConst (z : Z)
  | IdxVar (id : nat)
  | IdxAdd (a b : index_expr)
  | IdxSub (a b : index_expr)
  | IdxMul (a b : index_expr)
  | IdxDivU (a : index_expr) (d : Z)
  | IdxRemU (a : index_expr) (d : Z).

Fixpoint index_expr_eqb (a b : index_expr) : bool :=
  match a, b with
  | IdxConst x, IdxConst y => Z.eqb x y
  | IdxVar x, IdxVar y => Nat.eqb x y
  | IdxAdd a1 a2, IdxAdd b1 b2
  | IdxSub a1 a2, IdxSub b1 b2
  | IdxMul a1 a2, IdxMul b1 b2 => index_expr_eqb a1 b1 && index_expr_eqb a2 b2
  | IdxDivU a1 d1, IdxDivU b1 d2
  | IdxRemU a1 d1, IdxRemU b1 d2 => index_expr_eqb a1 b1 && Z.eqb d1 d2
  | _, _ => false
  end.

Lemma index_expr_eqb_spec : forall a b, index_expr_eqb a b = true <-> a = b.
Proof.
  induction a as [x|x|a1 IH1 a2 IH2|a1 IH1 a2 IH2|a1 IH1 a2 IH2|a1 IH1 d1|a1 IH1 d1];
    intros [y|y|b1 b2|b1 b2|b1 b2|b1 d2|b1 d2]; cbn; split; intro H;
    try discriminate.
  - apply Z.eqb_eq in H; subst; reflexivity.
  - inversion H; subst; apply Z.eqb_refl.
  - apply Nat.eqb_eq in H; subst; reflexivity.
  - inversion H; subst; apply Nat.eqb_refl.
  - apply Bool.andb_true_iff in H as [H1 H2]; apply IH1 in H1; apply IH2 in H2; subst; reflexivity.
  - inversion H; subst; rewrite (proj2 (IH1 _) eq_refl), (proj2 (IH2 _) eq_refl); reflexivity.
  - apply Bool.andb_true_iff in H as [H1 H2]; apply IH1 in H1; apply IH2 in H2; subst; reflexivity.
  - inversion H; subst; rewrite (proj2 (IH1 _) eq_refl), (proj2 (IH2 _) eq_refl); reflexivity.
  - apply Bool.andb_true_iff in H as [H1 H2]; apply IH1 in H1; apply IH2 in H2; subst; reflexivity.
  - inversion H; subst; rewrite (proj2 (IH1 _) eq_refl), (proj2 (IH2 _) eq_refl); reflexivity.
  - apply Bool.andb_true_iff in H as [H1 H2]; apply IH1 in H1; apply Z.eqb_eq in H2; subst; reflexivity.
  - inversion H; subst; rewrite (proj2 (IH1 _) eq_refl), Z.eqb_refl; reflexivity.
  - apply Bool.andb_true_iff in H as [H1 H2]; apply IH1 in H1; apply Z.eqb_eq in H2; subst; reflexivity.
  - inversion H; subst; rewrite (proj2 (IH1 _) eq_refl), Z.eqb_refl; reflexivity.
Qed.

Fixpoint index_expr_no_divrem (e : index_expr) : bool :=
  match e with
  | IdxConst _ | IdxVar _ => true
  | IdxAdd a b | IdxSub a b | IdxMul a b => index_expr_no_divrem a && index_expr_no_divrem b
  | IdxDivU _ _ | IdxRemU _ _ => false
  end.

Fixpoint eval_index_expr (env : nat -> Z) (e : index_expr) : Z :=
  match e with
  | IdxConst z => z
  | IdxVar id => env id
  | IdxAdd a b => eval_index_expr env a + eval_index_expr env b
  | IdxSub a b => eval_index_expr env a - eval_index_expr env b
  | IdxMul a b => eval_index_expr env a * eval_index_expr env b
  | IdxDivU a d => eval_index_expr env a / d
  | IdxRemU a d => eval_index_expr env a mod d
  end.

Inductive index_atom :=
  | AtomVar (v : nat)
  | AtomDiv (v : nat) (d : Z)
  | AtomRem (v : nat) (d : Z)
  | AtomDivDiv (v : nat) (d1 d2 : Z)
  | AtomDivRem (v : nat) (d1 d2 : Z)
  | AtomRemDiv (v : nat) (d1 d2 : Z)
  | AtomRemRem (v : nat) (d1 d2 : Z).

Definition index_atom_eqb (a b : index_atom) : bool :=
  match a, b with
  | AtomVar x, AtomVar y => Nat.eqb x y
  | AtomDiv x dx, AtomDiv y dy => Nat.eqb x y && Z.eqb dx dy
  | AtomRem x dx, AtomRem y dy => Nat.eqb x y && Z.eqb dx dy
  | AtomDivDiv x d1 d2, AtomDivDiv y e1 e2 => Nat.eqb x y && Z.eqb d1 e1 && Z.eqb d2 e2
  | AtomDivRem x d1 d2, AtomDivRem y e1 e2 => Nat.eqb x y && Z.eqb d1 e1 && Z.eqb d2 e2
  | AtomRemDiv x d1 d2, AtomRemDiv y e1 e2 => Nat.eqb x y && Z.eqb d1 e1 && Z.eqb d2 e2
  | AtomRemRem x d1 d2, AtomRemRem y e1 e2 => Nat.eqb x y && Z.eqb d1 e1 && Z.eqb d2 e2
  | _, _ => false
  end.

Lemma index_atom_eqb_spec : forall a b, index_atom_eqb a b = true <-> a = b.
Proof.
  intros [x|x d1|x d1|x d1 d2|x d1 d2|x d1 d2|x d1 d2]
         [y|y e1|y e1|y e1 e2|y e1 e2|y e1 e2|y e1 e2]; cbn; split; intro H;
    try discriminate.
  - apply Nat.eqb_eq in H; congruence.
  - inversion H; subst; apply Nat.eqb_refl.
  - apply Bool.andb_true_iff in H as [H1 H2]; apply Nat.eqb_eq in H1; apply Z.eqb_eq in H2; congruence.
  - inversion H; subst; rewrite Nat.eqb_refl, Z.eqb_refl; reflexivity.
  - apply Bool.andb_true_iff in H as [H1 H2]; apply Nat.eqb_eq in H1; apply Z.eqb_eq in H2; congruence.
  - inversion H; subst; rewrite Nat.eqb_refl, Z.eqb_refl; reflexivity.
  - repeat rewrite Bool.andb_true_iff in H; destruct H as [[H1 H2] H3];
      apply Nat.eqb_eq in H1; apply Z.eqb_eq in H2, H3; congruence.
  - inversion H; subst; rewrite Nat.eqb_refl, !Z.eqb_refl; reflexivity.
  - repeat rewrite Bool.andb_true_iff in H; destruct H as [[H1 H2] H3];
      apply Nat.eqb_eq in H1; apply Z.eqb_eq in H2, H3; congruence.
  - inversion H; subst; rewrite Nat.eqb_refl, !Z.eqb_refl; reflexivity.
  - repeat rewrite Bool.andb_true_iff in H; destruct H as [[H1 H2] H3];
      apply Nat.eqb_eq in H1; apply Z.eqb_eq in H2, H3; congruence.
  - inversion H; subst; rewrite Nat.eqb_refl, !Z.eqb_refl; reflexivity.
  - repeat rewrite Bool.andb_true_iff in H; destruct H as [[H1 H2] H3];
      apply Nat.eqb_eq in H1; apply Z.eqb_eq in H2, H3; congruence.
  - inversion H; subst; rewrite Nat.eqb_refl, !Z.eqb_refl; reflexivity.
Qed.

Definition eval_index_atom (env : nat -> Z) (a : index_atom) : Z :=
  match a with
  | AtomVar v => env v
  | AtomDiv v d => env v / d
  | AtomRem v d => env v mod d
  | AtomDivDiv v d1 d2 => (env v / d1) / d2
  | AtomDivRem v d1 d2 => (env v / d1) mod d2
  | AtomRemDiv v d1 d2 => (env v mod d1) / d2
  | AtomRemRem v d1 d2 => (env v mod d1) mod d2
  end.

Definition affine_linear := (Z * list (index_atom * Z))%type.

Fixpoint eval_affine_terms (env : nat -> Z) (ts : list (index_atom * Z)) : Z :=
  match ts with
  | [] => 0
  | (a, c) :: rest => c * eval_index_atom env a + eval_affine_terms env rest
  end.

Definition eval_affine (env : nat -> Z) (aff : affine_linear) : Z :=
  fst aff + eval_affine_terms env (snd aff).

Fixpoint affine_add_term (a : index_atom) (k : Z) (ts : list (index_atom * Z))
    : list (index_atom * Z) :=
  if k =? 0 then ts
  else match ts with
       | [] => [(a, k)]
       | (a', k') :: rest =>
           if index_atom_eqb a a' then
             let s := k + k' in
             if s =? 0 then rest else (a', s) :: rest
           else (a', k') :: affine_add_term a k rest
       end.

Fixpoint affine_merge_terms (t1 t2 : list (index_atom * Z)) : list (index_atom * Z) :=
  match t1 with
  | [] => t2
  | (a, k) :: rest => affine_add_term a k (affine_merge_terms rest t2)
  end.

Definition affine_add (x y : affine_linear) : affine_linear :=
  (fst x + fst y, affine_merge_terms (snd x) (snd y)).

Definition affine_scale_terms (k : Z) (ts : list (index_atom * Z)) : list (index_atom * Z) :=
  if k =? 0 then [] else map (fun '(a, c) => (a, k * c)) ts.

Definition affine_scale (k : Z) (x : affine_linear) : affine_linear :=
  (k * fst x, affine_scale_terms k (snd x)).

Definition affine_sub (x y : affine_linear) : affine_linear :=
  affine_add x (affine_scale (-1) y).

Fixpoint index_expr_to_affine (e : index_expr) : option affine_linear :=
  match e with
  | IdxConst z => Some (z, [])
  | IdxVar v => Some (0, [(AtomVar v, 1)])
  | IdxAdd a b =>
      match index_expr_to_affine a, index_expr_to_affine b with
      | Some ax, Some bx => Some (affine_add ax bx)
      | _, _ => None
      end
  | IdxSub a b =>
      match index_expr_to_affine a, index_expr_to_affine b with
      | Some ax, Some bx => Some (affine_sub ax bx)
      | _, _ => None
      end
  | IdxMul a b =>
      match index_expr_to_affine a, index_expr_to_affine b with
      | Some (ka, []), Some bx => Some (affine_scale ka bx)
      | Some ax, Some (kb, []) => Some (affine_scale kb ax)
      | _, _ => None
      end
  | IdxDivU a d =>
      if 0 <? d then
        match index_expr_to_affine a with
        | Some (c, []) => Some (c / d, [])
        | Some (0, [(AtomVar v, 1)]) => Some (0, [(AtomDiv v d, 1)])
        | Some (0, [(AtomDiv v d1, 1)]) => Some (0, [(AtomDivDiv v d1 d, 1)])
        | Some (0, [(AtomRem v d1, 1)]) => Some (0, [(AtomRemDiv v d1 d, 1)])
        | _ => None
        end
      else None
  | IdxRemU a d =>
      if 0 <? d then
        match index_expr_to_affine a with
        | Some (c, []) => Some (c mod d, [])
        | Some (0, [(AtomVar v, 1)]) => Some (0, [(AtomRem v d, 1)])
        | Some (0, [(AtomDiv v d1, 1)]) => Some (0, [(AtomDivRem v d1 d, 1)])
        | Some (0, [(AtomRem v d1, 1)]) => Some (0, [(AtomRemRem v d1 d, 1)])
        | _ => None
        end
      else None
  end.

Lemma eval_affine_add_term : forall env a k ts,
  eval_affine_terms env (affine_add_term a k ts) = k * eval_index_atom env a + eval_affine_terms env ts.
Proof.
  intros env a k ts; induction ts as [|[a' k'] rest IH]; cbn.
  - destruct (k =? 0) eqn:Hk; [apply Z.eqb_eq in Hk; subst; cbn; lia | cbn; lia].
  - destruct (k =? 0) eqn:Hk; [apply Z.eqb_eq in Hk; subst; cbn; lia|].
    destruct (index_atom_eqb a a') eqn:Ea.
    + apply index_atom_eqb_spec in Ea; subst a'.
      destruct (k + k' =? 0) eqn:Hs; [apply Z.eqb_eq in Hs; nia | cbn; nia].
    + cbn; rewrite IH; lia.
Qed.

Lemma eval_affine_merge_terms : forall env t1 t2,
  eval_affine_terms env (affine_merge_terms t1 t2) =
  eval_affine_terms env t1 + eval_affine_terms env t2.
Proof.
  intros env t1; induction t1 as [|[a k] rest IH]; intros t2; cbn; [lia|].
  rewrite eval_affine_add_term, IH; lia.
Qed.

Lemma eval_affine_scale_terms : forall env k ts,
  eval_affine_terms env (affine_scale_terms k ts) = k * eval_affine_terms env ts.
Proof.
  intros env k ts; unfold affine_scale_terms.
  destruct (k =? 0) eqn:Hk; [apply Z.eqb_eq in Hk; subst; cbn; lia|].
  induction ts as [|[a c] rest IH]; cbn; [lia|rewrite IH; nia].
Qed.

Lemma eval_affine_add : forall env x y,
  eval_affine env (affine_add x y) = eval_affine env x + eval_affine env y.
Proof.
  intros env [cx tx] [cy ty]; unfold eval_affine, affine_add; cbn.
  rewrite eval_affine_merge_terms; lia.
Qed.

Lemma eval_affine_scale : forall env k x,
  eval_affine env (affine_scale k x) = k * eval_affine env x.
Proof.
  intros env k [cx tx]; unfold eval_affine, affine_scale; cbn.
  rewrite eval_affine_scale_terms; nia.
Qed.

Lemma eval_affine_sub : forall env x y,
  eval_affine env (affine_sub x y) = eval_affine env x - eval_affine env y.
Proof.
  intros env x y; unfold affine_sub; rewrite eval_affine_add, eval_affine_scale; lia.
Qed.

Theorem index_expr_to_affine_sound : forall env e aff,
  index_expr_to_affine e = Some aff ->
  eval_affine env aff = eval_index_expr env e.
Proof.
  intros env e; induction e as [z|v|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa d|a IHa d];
    intros aff H; cbn [index_expr_to_affine eval_index_expr] in *.
  - injection H as <-; unfold eval_affine; cbn [fst snd eval_affine_terms]; lia.
  - injection H as <-; unfold eval_affine; cbn [fst snd eval_affine_terms eval_index_atom]; lia.
  - destruct (index_expr_to_affine a) as [ax|] eqn:Ea; [|discriminate].
    destruct (index_expr_to_affine b) as [bx|] eqn:Eb; [|discriminate].
    injection H as <-; rewrite eval_affine_add, (IHa _ eq_refl), (IHb _ eq_refl); reflexivity.
  - destruct (index_expr_to_affine a) as [ax|] eqn:Ea; [|discriminate].
    destruct (index_expr_to_affine b) as [bx|] eqn:Eb; [|discriminate].
    injection H as <-; rewrite eval_affine_sub, (IHa _ eq_refl), (IHb _ eq_refl); reflexivity.
  - destruct (index_expr_to_affine a) as [[ca ta]|] eqn:Ea; [|discriminate].
    destruct (index_expr_to_affine b) as [[cb tb]|] eqn:Eb; [|destruct ta; discriminate].
    destruct ta as [|ha ta'].
    + injection H as <-; rewrite eval_affine_scale, (IHb _ eq_refl).
      specialize (IHa _ eq_refl); unfold eval_affine in IHa; cbn [fst snd eval_affine_terms] in IHa; nia.
    + destruct tb as [|hb tb']; [|discriminate].
      injection H as <-; rewrite eval_affine_scale, (IHa _ eq_refl).
      specialize (IHb _ eq_refl); unfold eval_affine in IHb; cbn [fst snd eval_affine_terms] in IHb; nia.
  - destruct (0 <? d); [|discriminate].
    destruct (index_expr_to_affine a) as [[ca ta]|] eqn:Ea; [|discriminate].
    specialize (IHa _ eq_refl); unfold eval_affine in IHa; cbn [fst snd eval_affine_terms] in IHa.
    destruct ta as [|[at0 k0] [|h2 t2]].
    + destruct ca; injection H as <-; unfold eval_affine; cbn [fst snd eval_affine_terms];
        rewrite Z.add_0_r, <- IHa; f_equal; lia.
    + destruct ca; try discriminate; destruct at0; try discriminate;
        destruct k0 as [|p0|p0]; try discriminate; destruct p0; try discriminate;
        injection H as <-; unfold eval_affine; cbn [fst snd eval_affine_terms eval_index_atom] in *;
        rewrite Z.add_0_l, Z.add_0_r, Z.mul_1_l, <- IHa; f_equal; lia.
    + destruct ca; try discriminate; destruct at0; destruct k0 as [|p0|p0]; try destruct p0; discriminate.
  - destruct (0 <? d); [|discriminate].
    destruct (index_expr_to_affine a) as [[ca ta]|] eqn:Ea; [|discriminate].
    specialize (IHa _ eq_refl); unfold eval_affine in IHa; cbn [fst snd eval_affine_terms] in IHa.
    destruct ta as [|[at0 k0] [|h2 t2]].
    + destruct ca; injection H as <-; unfold eval_affine; cbn [fst snd eval_affine_terms];
        rewrite Z.add_0_r, <- IHa; f_equal; lia.
    + destruct ca; try discriminate; destruct at0; try discriminate;
        destruct k0 as [|p0|p0]; try discriminate; destruct p0; try discriminate;
        injection H as <-; unfold eval_affine; cbn [fst snd eval_affine_terms eval_index_atom] in *;
        rewrite Z.add_0_l, Z.add_0_r, Z.mul_1_l, <- IHa; f_equal; lia.
    + destruct ca; try discriminate; destruct at0; destruct k0 as [|p0|p0]; try destruct p0; discriminate.
Qed.

(** Canonical coefficient lookup and exact matching on [affine_linear]. *)
Fixpoint affine_coeff_terms (a : index_atom) (ts : list (index_atom * Z)) : Z :=
  match ts with
  | [] => 0
  | (a', k) :: rest => if index_atom_eqb a a' then k + affine_coeff_terms a rest else affine_coeff_terms a rest
  end.

Definition affine_coeff (a : index_atom) (aff : affine_linear) : Z :=
  affine_coeff_terms a (snd aff).

Definition affine_eqb (x y : affine_linear) : bool :=
  Z.eqb (fst x) (fst y) &&
  forallb (fun '(a, _) => Z.eqb (affine_coeff a x) (affine_coeff a y)) (snd x) &&
  forallb (fun '(a, _) => Z.eqb (affine_coeff a x) (affine_coeff a y)) (snd y).

Definition affine_matches (e : index_expr) (expected : affine_linear) : bool :=
  match index_expr_to_affine e with
  | Some aff => affine_eqb aff expected
  | None => false
  end.

(** ** 4. Split-half Euclidean disjointness theorem (RoPE / paired-half stores) *)

Theorem split_half_disjoint_sound : forall H r1 r2 j1 j2,
  0 < H ->
  0 <= j1 < H ->
  0 <= j2 < H ->
  r1 * (2 * H) + j1 <> r2 * (2 * H) + (H + j2).
Proof.
  intros H r1 r2 j1 j2 Hpos Hj1 Hj2 Heq.
  assert (Hdiff : (r1 - r2) * (2 * H) = H + j2 - j1) by lia.
  assert (Hlo : 0 < H + j2 - j1) by lia.
  assert (Hhi : H + j2 - j1 < 2 * H) by lia.
  destruct (Z_le_gt_dec (r1 - r2) 0) as [Hle|Hgt]; [nia|].
  assert (Hge1 : 1 <= r1 - r2) by lia.
  nia.
Qed.

(** ** 5. Canonical Scalar Expression DAG *)

Inductive bound_unary_op :=
  | UnaryNeg
  | UnaryAbs
  | UnarySqrt
  | UnaryRsqrt
  | UnaryExp
  | UnaryLog
  | UnaryLog1p
  | UnaryErf
  | UnaryTanh
  | UnaryRecip
  | UnarySilu
  | UnaryExpScaled (scale_bits : Z).

Definition bound_unary_op_eqb (a b : bound_unary_op) : bool :=
  match a, b with
  | UnaryNeg, UnaryNeg | UnaryAbs, UnaryAbs | UnarySqrt, UnarySqrt | UnaryRsqrt, UnaryRsqrt
  | UnaryExp, UnaryExp | UnaryLog, UnaryLog | UnaryLog1p, UnaryLog1p | UnaryErf, UnaryErf
  | UnaryTanh, UnaryTanh | UnaryRecip, UnaryRecip | UnarySilu, UnarySilu => true
  | UnaryExpScaled s1, UnaryExpScaled s2 => Z.eqb s1 s2
  | _, _ => false
  end.

Lemma bound_unary_op_eqb_spec : forall a b, bound_unary_op_eqb a b = true <-> a = b.
Proof.
  destruct a, b; cbn; split; intro H; try discriminate; try reflexivity; try congruence.
  - apply Z.eqb_eq in H; congruence.
  - inversion H; subst; apply Z.eqb_refl.
Qed.

Inductive bound_binary_op :=
  | BinAdd | BinSub | BinMul | BinDiv | BinMax | BinMin.

Definition bound_binary_op_eqb (a b : bound_binary_op) : bool :=
  match a, b with
  | BinAdd, BinAdd | BinSub, BinSub | BinMul, BinMul
  | BinDiv, BinDiv | BinMax, BinMax | BinMin, BinMin => true
  | _, _ => false
  end.

Lemma bound_binary_op_eqb_spec : forall a b, bound_binary_op_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.

Inductive bound_scalar_expr :=
  | SEConstF (fmt : floating_format) (raw : Z)
  | SEParamFloat (param_pos : nat) (fmt : floating_format)
  | SECarry (ssa_id : nat)
  | SELoad (buf_pos : nat) (fmt : floating_format) (idx : index_expr)
  | SEConvert (src dst : floating_format) (sat : bool) (x : bound_scalar_expr)
  | SEUnary (op : bound_unary_op) (x : bound_scalar_expr)
  | SEBinary (op : bound_binary_op) (a b : bound_scalar_expr)
  | SEFma (a b c : bound_scalar_expr)
  | SESelect (cond : bound_bool_expr) (yes no : bound_scalar_expr)
  | SESoftUnary (alg : floating_software_algorithm) (x : bound_scalar_expr)
  | SEHwUnary (alg : floating_hardware_algorithm) (x : bound_scalar_expr)
  | SESoftBinary (alg : floating_software_binary_algorithm) (a b : bound_scalar_expr)
  | SEHwBinary (alg : floating_hardware_binary_algorithm) (a b : bound_scalar_expr)
with bound_bool_expr :=
  | BECmpF (pred : floating_predicate) (a b : bound_scalar_expr)
  | BECmpI (pred : integer_predicate) (a b : index_expr)
  | BEAnd (a b : bound_bool_expr)
  | BEOr (a b : bound_bool_expr)
  | BENot (a : bound_bool_expr).

Fixpoint bound_scalar_expr_eqb (a b : bound_scalar_expr) : bool :=
  match a, b with
  | SEConstF f1 r1, SEConstF f2 r2 => floating_format_eqb f1 f2 && Z.eqb r1 r2
  | SEParamFloat p1 f1, SEParamFloat p2 f2 => Nat.eqb p1 p2 && floating_format_eqb f1 f2
  | SECarry id1, SECarry id2 => Nat.eqb id1 id2
  | SELoad b1 f1 i1, SELoad b2 f2 i2 =>
      Nat.eqb b1 b2 && floating_format_eqb f1 f2 && index_expr_eqb i1 i2
  | SEConvert s1 d1 sat1 x1, SEConvert s2 d2 sat2 x2 =>
      floating_format_eqb s1 s2 && floating_format_eqb d1 d2 &&
      Bool.eqb sat1 sat2 && bound_scalar_expr_eqb x1 x2
  | SEUnary o1 x1, SEUnary o2 x2 => bound_unary_op_eqb o1 o2 && bound_scalar_expr_eqb x1 x2
  | SEBinary o1 x1 y1, SEBinary o2 x2 y2 =>
      bound_binary_op_eqb o1 o2 && bound_scalar_expr_eqb x1 x2 && bound_scalar_expr_eqb y1 y2
  | SEFma a1 b1 c1, SEFma a2 b2 c2 =>
      bound_scalar_expr_eqb a1 a2 && bound_scalar_expr_eqb b1 b2 && bound_scalar_expr_eqb c1 c2
  | SESelect k1 y1 n1, SESelect k2 y2 n2 =>
      bound_bool_expr_eqb k1 k2 && bound_scalar_expr_eqb y1 y2 && bound_scalar_expr_eqb n1 n2
  | SESoftUnary a1 x1, SESoftUnary a2 x2 =>
      floating_software_algorithm_eqb a1 a2 && bound_scalar_expr_eqb x1 x2
  | SEHwUnary a1 x1, SEHwUnary a2 x2 =>
      floating_hardware_algorithm_eqb a1 a2 && bound_scalar_expr_eqb x1 x2
  | SESoftBinary a1 x1 y1, SESoftBinary a2 x2 y2 =>
      floating_software_binary_algorithm_eqb a1 a2 &&
      bound_scalar_expr_eqb x1 x2 && bound_scalar_expr_eqb y1 y2
  | SEHwBinary a1 x1 y1, SEHwBinary a2 x2 y2 =>
      floating_hardware_binary_algorithm_eqb a1 a2 &&
      bound_scalar_expr_eqb x1 x2 && bound_scalar_expr_eqb y1 y2
  | _, _ => false
  end
with bound_bool_expr_eqb (a b : bound_bool_expr) : bool :=
  match a, b with
  | BECmpF p1 x1 y1, BECmpF p2 x2 y2 =>
      floating_predicate_eqb p1 p2 && bound_scalar_expr_eqb x1 x2 && bound_scalar_expr_eqb y1 y2
  | BECmpI p1 x1 y1, BECmpI p2 x2 y2 =>
      integer_predicate_eqb p1 p2 && index_expr_eqb x1 x2 && index_expr_eqb y1 y2
  | BEAnd x1 y1, BEAnd x2 y2 | BEOr x1 y1, BEOr x2 y2 =>
      bound_bool_expr_eqb x1 x2 && bound_bool_expr_eqb y1 y2
  | BENot x1, BENot x2 => bound_bool_expr_eqb x1 x2
  | _, _ => false
  end.

Scheme bound_scalar_expr_mutind := Induction for bound_scalar_expr Sort Prop
with bound_bool_expr_mutind := Induction for bound_bool_expr Sort Prop.
Combined Scheme bound_expr_mutind from bound_scalar_expr_mutind, bound_bool_expr_mutind.

Lemma bound_expr_eqb_spec_mut :
  (forall a b, bound_scalar_expr_eqb a b = true <-> a = b) /\
  (forall a b, bound_bool_expr_eqb a b = true <-> a = b).
Proof.
  apply bound_expr_mutind; intros; split; intro Heq;
    try (subst; cbn; rewrite ?Nat.eqb_refl, ?Z.eqb_refl, ?Bool.eqb_reflx,
         ?(proj2 (floating_format_eqb_spec _ _) eq_refl),
         ?(proj2 (index_expr_eqb_spec _ _) eq_refl),
         ?(proj2 (bound_unary_op_eqb_spec _ _) eq_refl),
         ?(proj2 (bound_binary_op_eqb_spec _ _) eq_refl),
         ?(proj2 (floating_predicate_eqb_spec _ _) eq_refl),
         ?(proj2 (integer_predicate_eqb_spec _ _) eq_refl),
         ?(proj2 (floating_software_algorithm_eqb_spec _ _) eq_refl),
         ?(proj2 (floating_hardware_algorithm_eqb_spec _ _) eq_refl),
         ?(proj2 (floating_software_binary_algorithm_eqb_spec _ _) eq_refl),
         ?(proj2 (floating_hardware_binary_algorithm_eqb_spec _ _) eq_refl);
         try (repeat match goal with IH : forall _, _ <-> _ |- _ => rewrite (proj2 (IH _) eq_refl) end);
         reflexivity).
  - destruct b; cbn in Heq; try discriminate.
    apply Bool.andb_true_iff in Heq as [Hf Hr]; apply floating_format_eqb_spec in Hf; apply Z.eqb_eq in Hr; congruence.
  - destruct b; cbn in Heq; try discriminate.
    apply Bool.andb_true_iff in Heq as [Hp Hf]; apply Nat.eqb_eq in Hp; apply floating_format_eqb_spec in Hf; congruence.
  - destruct b; cbn in Heq; try discriminate; apply Nat.eqb_eq in Heq; congruence.
  - destruct b; cbn in Heq; try discriminate.
    repeat rewrite Bool.andb_true_iff in Heq; destruct Heq as [[Hb Hf] Hi].
    apply Nat.eqb_eq in Hb; apply floating_format_eqb_spec in Hf; apply index_expr_eqb_spec in Hi; congruence.
  - destruct b; cbn in Heq; try discriminate.
    repeat rewrite Bool.andb_true_iff in Heq; destruct Heq as [[[Hs Hd] Hsat] Hx].
    apply floating_format_eqb_spec in Hs, Hd; apply Bool.eqb_prop in Hsat; apply H in Hx; congruence.
  - destruct b; cbn in Heq; try discriminate.
    apply Bool.andb_true_iff in Heq as [Ho Hx]; apply bound_unary_op_eqb_spec in Ho; apply H in Hx; congruence.
  - destruct b0; cbn in Heq; try discriminate.
    repeat rewrite Bool.andb_true_iff in Heq; destruct Heq as [[Ho Ha] Hb].
    apply bound_binary_op_eqb_spec in Ho; apply H in Ha; apply H0 in Hb; congruence.
  - destruct b0; cbn in Heq; try discriminate.
    repeat rewrite Bool.andb_true_iff in Heq; destruct Heq as [[Ha Hb] Hc].
    apply H in Ha; apply H0 in Hb; apply H1 in Hc; congruence.
  - destruct b; cbn in Heq; try discriminate.
    repeat rewrite Bool.andb_true_iff in Heq; destruct Heq as [[Hk Hy] Hn].
    apply H in Hk; apply H0 in Hy; apply H1 in Hn; congruence.
  - destruct b; cbn in Heq; try discriminate.
    apply Bool.andb_true_iff in Heq as [Ha Hx]; apply floating_software_algorithm_eqb_spec in Ha; apply H in Hx; congruence.
  - destruct b; cbn in Heq; try discriminate.
    apply Bool.andb_true_iff in Heq as [Ha Hx]; apply floating_hardware_algorithm_eqb_spec in Ha; apply H in Hx; congruence.
  - destruct b0; cbn in Heq; try discriminate.
    repeat rewrite Bool.andb_true_iff in Heq; destruct Heq as [[Hal Ha] Hb].
    apply floating_software_binary_algorithm_eqb_spec in Hal; apply H in Ha; apply H0 in Hb; congruence.
  - destruct b0; cbn in Heq; try discriminate.
    repeat rewrite Bool.andb_true_iff in Heq; destruct Heq as [[Hal Ha] Hb].
    apply floating_hardware_binary_algorithm_eqb_spec in Hal; apply H in Ha; apply H0 in Hb; congruence.
  - destruct b0; cbn in Heq; try discriminate.
    repeat rewrite Bool.andb_true_iff in Heq; destruct Heq as [[Hp Ha] Hb].
    apply floating_predicate_eqb_spec in Hp; apply H in Ha; apply H0 in Hb; congruence.
  - destruct b0; cbn in Heq; try discriminate.
    repeat rewrite Bool.andb_true_iff in Heq; destruct Heq as [[Hp Ha] Hb].
    apply integer_predicate_eqb_spec in Hp; apply index_expr_eqb_spec in Ha, Hb; congruence.
  - destruct b0; cbn in Heq; try discriminate.
    apply Bool.andb_true_iff in Heq as [Ha Hb]; apply H in Ha; apply H0 in Hb; congruence.
  - destruct b0; cbn in Heq; try discriminate.
    apply Bool.andb_true_iff in Heq as [Ha Hb]; apply H in Ha; apply H0 in Hb; congruence.
  - destruct b; cbn in Heq; try discriminate; apply H in Heq; congruence.
Qed.

Lemma bound_scalar_expr_eqb_spec : forall a b, bound_scalar_expr_eqb a b = true <-> a = b.
Proof. exact (proj1 bound_expr_eqb_spec_mut). Qed.

Lemma bound_bool_expr_eqb_spec : forall a b, bound_bool_expr_eqb a b = true <-> a = b.
Proof. exact (proj2 bound_expr_eqb_spec_mut). Qed.

(** ** 6. Buffer read sets, carry-freedom predicates, and exact-policy filter *)

Fixpoint scalar_expr_reads_raw (e : bound_scalar_expr) : list nat :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ | SECarry _ => []
  | SELoad buf _ _ => [buf]
  | SEConvert _ _ _ x | SEUnary _ x | SESoftUnary _ x | SEHwUnary _ x => scalar_expr_reads_raw x
  | SEBinary _ a b | SESoftBinary _ a b | SEHwBinary _ a b =>
      scalar_expr_reads_raw a ++ scalar_expr_reads_raw b
  | SEFma a b c => scalar_expr_reads_raw a ++ scalar_expr_reads_raw b ++ scalar_expr_reads_raw c
  | SESelect k y n => bool_expr_reads_raw k ++ scalar_expr_reads_raw y ++ scalar_expr_reads_raw n
  end
with bool_expr_reads_raw (b : bound_bool_expr) : list nat :=
  match b with
  | BECmpF _ x y => scalar_expr_reads_raw x ++ scalar_expr_reads_raw y
  | BECmpI _ _ _ => []
  | BEAnd x y | BEOr x y => bool_expr_reads_raw x ++ bool_expr_reads_raw y
  | BENot x => bool_expr_reads_raw x
  end.

Definition scalar_expr_read_bufs (e : bound_scalar_expr) : list nat :=
  nat_dedup (scalar_expr_reads_raw e).

Fixpoint scalar_expr_uses_carry (cid : nat) (e : bound_scalar_expr) : bool :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ | SELoad _ _ _ => false
  | SECarry id => Nat.eqb id cid
  | SEConvert _ _ _ x | SEUnary _ x | SESoftUnary _ x | SEHwUnary _ x =>
      scalar_expr_uses_carry cid x
  | SEBinary _ a b | SESoftBinary _ a b | SEHwBinary _ a b =>
      scalar_expr_uses_carry cid a || scalar_expr_uses_carry cid b
  | SEFma a b c =>
      scalar_expr_uses_carry cid a || scalar_expr_uses_carry cid b || scalar_expr_uses_carry cid c
  | SESelect k y n =>
      bool_expr_uses_carry cid k || scalar_expr_uses_carry cid y || scalar_expr_uses_carry cid n
  end
with bool_expr_uses_carry (cid : nat) (b : bound_bool_expr) : bool :=
  match b with
  | BECmpF _ x y => scalar_expr_uses_carry cid x || scalar_expr_uses_carry cid y
  | BECmpI _ _ _ => false
  | BEAnd x y | BEOr x y => bool_expr_uses_carry cid x || bool_expr_uses_carry cid y
  | BENot x => bool_expr_uses_carry cid x
  end.

Inductive expr_carry_free (cid : nat) : bound_scalar_expr -> Prop :=
  | ECFConst : forall f r, expr_carry_free cid (SEConstF f r)
  | ECFParam : forall p f, expr_carry_free cid (SEParamFloat p f)
  | ECFCarryOther : forall id, id <> cid -> expr_carry_free cid (SECarry id)
  | ECFLoad : forall b f i, expr_carry_free cid (SELoad b f i)
  | ECFConvert : forall s d sat x, expr_carry_free cid x -> expr_carry_free cid (SEConvert s d sat x)
  | ECFUnary : forall op x, expr_carry_free cid x -> expr_carry_free cid (SEUnary op x)
  | ECFBinary : forall op a b, expr_carry_free cid a -> expr_carry_free cid b -> expr_carry_free cid (SEBinary op a b)
  | ECFFma : forall a b c, expr_carry_free cid a -> expr_carry_free cid b -> expr_carry_free cid c -> expr_carry_free cid (SEFma a b c)
  | ECFSelect : forall k y n, bool_carry_free cid k -> expr_carry_free cid y -> expr_carry_free cid n -> expr_carry_free cid (SESelect k y n)
  | ECFSoftUnary : forall alg x, expr_carry_free cid x -> expr_carry_free cid (SESoftUnary alg x)
  | ECFHwUnary : forall alg x, expr_carry_free cid x -> expr_carry_free cid (SEHwUnary alg x)
  | ECFSoftBinary : forall alg a b, expr_carry_free cid a -> expr_carry_free cid b -> expr_carry_free cid (SESoftBinary alg a b)
  | ECFHwBinary : forall alg a b, expr_carry_free cid a -> expr_carry_free cid b -> expr_carry_free cid (SEHwBinary alg a b)
with bool_carry_free (cid : nat) : bound_bool_expr -> Prop :=
  | BCFCmpF : forall p a b, expr_carry_free cid a -> expr_carry_free cid b -> bool_carry_free cid (BECmpF p a b)
  | BCFCmpI : forall p a b, bool_carry_free cid (BECmpI p a b)
  | BCFAnd : forall a b, bool_carry_free cid a -> bool_carry_free cid b -> bool_carry_free cid (BEAnd a b)
  | BCFOr : forall a b, bool_carry_free cid a -> bool_carry_free cid b -> bool_carry_free cid (BEOr a b)
  | BCFNot : forall a, bool_carry_free cid a -> bool_carry_free cid (BENot a).

Lemma scalar_expr_uses_carry_sound_mut : forall cid,
  (forall e, scalar_expr_uses_carry cid e = false -> expr_carry_free cid e) /\
  (forall b, bool_expr_uses_carry cid b = false -> bool_carry_free cid b).
Proof.
  intro cid; apply bound_expr_mutind; intros; cbn in *;
    repeat match goal with
    | H : (_ || _) = false |- _ => apply Bool.orb_false_iff in H as [? ?]
    end;
    try (constructor; auto).
  apply Nat.eqb_neq; exact H.
Qed.

Theorem scalar_expr_uses_carry_sound : forall cid e,
  scalar_expr_uses_carry cid e = false -> expr_carry_free cid e.
Proof. intro cid; exact (proj1 (scalar_expr_uses_carry_sound_mut cid)). Qed.

(** Strict IEEE-754 binary32 filter: accepts ONLY nodes directly executable by
    [AtomicTileSemantics.tile_hw_exact_ieee] without approximation, LUTs,
    non-binary32 formats, narrowing casts, FMA, div, min/max, or select. *)
Fixpoint bound_scalar_expr_exact_okb (e : bound_scalar_expr) : bool :=
  match e with
  | SEConstF Binary32 raw => floating_raw_validb Binary32 raw
  | SEParamFloat _ Binary32 => true
  | SECarry _ => true
  | SELoad _ Binary32 _ => true
  | SEConvert Binary32 Binary32 false x => bound_scalar_expr_exact_okb x
  | SEUnary UnaryNeg x => bound_scalar_expr_exact_okb x
  | SEUnary UnaryAbs x => bound_scalar_expr_exact_okb x
  | SEBinary BinAdd a b
  | SEBinary BinSub a b
  | SEBinary BinMul a b =>
      bound_scalar_expr_exact_okb a && bound_scalar_expr_exact_okb b
  | _ => false
  end.

(** ** 7. Policy-Parameterized Algebraic Idiom Recognizer *)

Definition fp32_pos_zero : Z := 0.
Definition fp32_neg_zero : Z := 2147483648.      (* 0x80000000 *)
Definition fp32_pos_one : Z := 1065353216.       (* 0x3f800000 *)
Definition fp32_neg_one : Z := 3212836864.       (* 0xbf800000 *)
Definition fp32_neg_inf : Z := 4286578688.       (* 0xff800000 *)
Definition fp32_sign_mask : Z := 2147483648.     (* 0x80000000 = Z.shiftl 1 31 *)
Definition fp32_abs_mask : Z := 2147483647.      (* 0x7fffffff = Z.shiftl 1 31 - 1 *)

Definition is_fp32_const (raw : Z) (e : bound_scalar_expr) : bool :=
  match e with
  | SEConstF Binary32 r => Z.eqb r raw
  | _ => false
  end.

Definition is_fp32_zero (e : bound_scalar_expr) : bool :=
  is_fp32_const fp32_pos_zero e || is_fp32_const fp32_neg_zero e.

Definition is_one_plus_exp_neg (x : bound_scalar_expr) (denom : bound_scalar_expr) : bool :=
  match denom with
  | SEBinary BinAdd a b =>
      (is_fp32_const fp32_pos_one a &&
       match b with SEUnary UnaryExp (SEUnary UnaryNeg y) => bound_scalar_expr_eqb x y | _ => false end) ||
      (is_fp32_const fp32_pos_one b &&
       match a with SEUnary UnaryExp (SEUnary UnaryNeg y) => bound_scalar_expr_eqb x y | _ => false end)
  | _ => false
  end.

Definition recognize_minmax (cond : bound_bool_expr) (yes no : bound_scalar_expr)
    : option bound_scalar_expr :=
  match cond with
  | BECmpF FloatOrderedGreater a b | BECmpF FloatOrderedGreaterEqual a b =>
      if bound_scalar_expr_eqb a yes && bound_scalar_expr_eqb b no then Some (SEBinary BinMax yes no)
      else if bound_scalar_expr_eqb a no && bound_scalar_expr_eqb b yes then Some (SEBinary BinMin yes no)
      else None
  | BECmpF FloatOrderedLess a b | BECmpF FloatOrderedLessEqual a b =>
      if bound_scalar_expr_eqb a no && bound_scalar_expr_eqb b yes then Some (SEBinary BinMax yes no)
      else if bound_scalar_expr_eqb a yes && bound_scalar_expr_eqb b no then Some (SEBinary BinMin yes no)
      else None
  | BEOr (BECmpF FloatOrderedGreater a b) (BECmpF FloatUnordered a1 a2) =>
      if bound_scalar_expr_eqb a yes && bound_scalar_expr_eqb b no &&
         bound_scalar_expr_eqb a1 yes && bound_scalar_expr_eqb a2 yes
      then Some (SEBinary BinMax yes no) else None
  | _ => None
  end.

Definition norm_exp (x' : bound_scalar_expr) : bound_scalar_expr :=
  match x' with
  | SEBinary BinMul (SEConstF Binary32 s) y =>
      if Z.eqb s fp32_neg_one then SEUnary UnaryExp (SEUnary UnaryNeg y)
      else SEUnary (UnaryExpScaled s) y
  | SEBinary BinMul y (SEConstF Binary32 s) =>
      if Z.eqb s fp32_neg_one then SEUnary UnaryExp (SEUnary UnaryNeg y)
      else SEUnary (UnaryExpScaled s) y
  | _ => SEUnary UnaryExp x'
  end.

Definition norm_mul_recip_left (a' b' : bound_scalar_expr) : bound_scalar_expr :=
  match a' with
  | SEUnary UnaryRecip d =>
      if is_one_plus_exp_neg b' d then SEUnary UnarySilu b'
      else SEBinary BinMul a' b'
  | _ => SEBinary BinMul a' b'
  end.

Definition norm_mul (a' b' : bound_scalar_expr) : bound_scalar_expr :=
  if is_fp32_const fp32_neg_one a' then SEUnary UnaryNeg b'
  else if is_fp32_const fp32_neg_one b' then SEUnary UnaryNeg a'
  else match b' with
       | SEUnary UnaryRecip d =>
           if is_one_plus_exp_neg a' d then SEUnary UnarySilu a'
           else norm_mul_recip_left a' b'
       | _ => norm_mul_recip_left a' b'
       end.

Definition norm_div (a' b' : bound_scalar_expr) : bound_scalar_expr :=
  if is_one_plus_exp_neg a' b' then SEUnary UnarySilu a'
  else if is_fp32_const fp32_pos_one a' then
    match b' with
    | SEUnary UnarySqrt v => SEUnary UnaryRsqrt v
    | _ => SEUnary UnaryRecip b'
    end
  else SEBinary BinDiv a' b'.

Definition norm_select (k' : bound_bool_expr) (y' n' : bound_scalar_expr) : bound_scalar_expr :=
  match recognize_minmax k' y' n' with
  | Some mm => mm
  | None =>
      match k', y', n' with
      | BECmpF FloatOrderedGreaterEqual a z, yv, SEUnary UnaryNeg nv =>
          if is_fp32_zero z && bound_scalar_expr_eqb a yv && bound_scalar_expr_eqb yv nv
          then SEUnary UnaryAbs yv
          else SESelect k' y' n'
      | BECmpF FloatOrderedLess a z, SEUnary UnaryNeg yv, nv =>
          if is_fp32_zero z && bound_scalar_expr_eqb a nv && bound_scalar_expr_eqb yv nv
          then SEUnary UnaryAbs nv
          else SESelect k' y' n'
      | _, _, _ => SESelect k' y' n'
      end
  end.

(** Bounded-policy algebraic idiom normalizer. NEVER invoked under [TilePolicyExact]. *)
Fixpoint normalize_scalar_expr (e : bound_scalar_expr) : bound_scalar_expr :=
  match e with
  | SEConstF f r => SEConstF f r
  | SEParamFloat p f => SEParamFloat p f
  | SECarry id => SECarry id
  | SELoad b f i => SELoad b f i
  | SEConvert s d sat x => SEConvert s d sat (normalize_scalar_expr x)
  | SEUnary UnaryExp x => norm_exp (normalize_scalar_expr x)
  | SEUnary op x => SEUnary op (normalize_scalar_expr x)
  | SEBinary BinSub a b =>
      let a' := normalize_scalar_expr a in
      let b' := normalize_scalar_expr b in
      if is_fp32_zero a' then SEUnary UnaryNeg b' else SEBinary BinSub a' b'
  | SEBinary BinMul a b => norm_mul (normalize_scalar_expr a) (normalize_scalar_expr b)
  | SEBinary BinDiv a b => norm_div (normalize_scalar_expr a) (normalize_scalar_expr b)
  | SEBinary op a b => SEBinary op (normalize_scalar_expr a) (normalize_scalar_expr b)
  | SEFma a b c =>
      SEFma (normalize_scalar_expr a) (normalize_scalar_expr b) (normalize_scalar_expr c)
  | SESelect k y n =>
      norm_select (normalize_bool_expr k) (normalize_scalar_expr y) (normalize_scalar_expr n)
  | SESoftUnary SoftwareFP32ExpV2 x
  | SESoftUnary SoftwareFP32ExpApproxV1 x
  | SEHwUnary HardwareFP32ExpV1 x => norm_exp (normalize_scalar_expr x)
  | SESoftUnary SoftwareFP32LogApproxV1 x
  | SEHwUnary HardwareFP32LogV1 x => SEUnary UnaryLog (normalize_scalar_expr x)
  | SESoftUnary SoftwareFP32Log1pApproxV1 x => SEUnary UnaryLog1p (normalize_scalar_expr x)
  | SESoftUnary SoftwareFP32ErfApproxV1 x
  | SEHwUnary HardwareFP32ErfV1 x => SEUnary UnaryErf (normalize_scalar_expr x)
  | SEHwUnary (HardwareFP32HopperUnary HopperFP32Tanh) x =>
      SEUnary UnaryTanh (normalize_scalar_expr x)
  | SEHwUnary (HardwareFP32HopperUnary HopperFP32Rsqrt) x =>
      SEUnary UnaryRsqrt (normalize_scalar_expr x)
  | SESoftBinary SoftwareFP32DivApproxV1 a b
  | SEHwBinary HardwareFP32DivV1 a b =>
      norm_div (normalize_scalar_expr a) (normalize_scalar_expr b)
  end
with normalize_bool_expr (b : bound_bool_expr) : bound_bool_expr :=
  match b with
  | BECmpF p x y => BECmpF p (normalize_scalar_expr x) (normalize_scalar_expr y)
  | BECmpI p x y => BECmpI p x y
  | BEAnd x y => BEAnd (normalize_bool_expr x) (normalize_bool_expr y)
  | BEOr x y => BEOr (normalize_bool_expr x) (normalize_bool_expr y)
  | BENot x => BENot (normalize_bool_expr x)
  end.

(** Policy-parameterized normalization: identity under [TilePolicyExact] so
    signed-zero and NaN semantics are never altered by algebraic rewrites. *)
Definition normalize_scalar_expr_for (pol : tile_numerical_policy) (e : bound_scalar_expr)
    : bound_scalar_expr :=
  match pol with
  | TilePolicyExact => e
  | TilePolicyBounded => normalize_scalar_expr e
  end.

Definition normalize_bool_expr_for (pol : tile_numerical_policy) (b : bound_bool_expr)
    : bound_bool_expr :=
  match pol with
  | TilePolicyExact => b
  | TilePolicyBounded => normalize_bool_expr b
  end.

Lemma normalize_scalar_expr_for_exact : forall e,
  normalize_scalar_expr_for TilePolicyExact e = e.
Proof. reflexivity. Qed.

Lemma recognize_minmax_reads_subset : forall k y n mm b,
  recognize_minmax k y n = Some mm ->
  In b (scalar_expr_reads_raw mm) ->
  In b (bool_expr_reads_raw k ++ scalar_expr_reads_raw y ++ scalar_expr_reads_raw n).
Proof.
  intros k y n mm b H Hin.
  unfold recognize_minmax in H.
  destruct k; try discriminate.
  - destruct pred; try discriminate;
      repeat match type of H with context [if ?c then _ else _] => destruct c; [injection H as <-; cbn in Hin; rewrite !in_app_iff in *; tauto|] end;
      discriminate.
  - destruct k1; try discriminate; destruct pred; try discriminate.
    destruct k2; try discriminate; destruct pred; try discriminate.
    destruct (_ && _ && _ && _); [|discriminate].
    injection H as <-; cbn in Hin; rewrite !in_app_iff in *; tauto.
Qed.

Lemma norm_exp_reads_subset : forall x b,
  In b (scalar_expr_reads_raw (norm_exp x)) -> In b (scalar_expr_reads_raw x).
Proof.
  intros x b Hin; unfold norm_exp in Hin.
  destruct x as [| | | | | | bop a c| | | | | |]; cbn in Hin; try exact Hin.
  destruct bop; cbn in Hin; try exact Hin.
  cbn [scalar_expr_reads_raw].
  destruct a as [fa ra| | | | | | | | | | | |];
    [destruct fa;
     [..|destruct (ra =? fp32_neg_one); cbn in Hin; rewrite in_app_iff; right; exact Hin| | |]
    |..];
  destruct c as [fc rc| | | | | | | | | | | |]; cbn in Hin; try exact Hin;
    destruct fc; cbn in Hin; try exact Hin;
    destruct (rc =? fp32_neg_one); cbn in Hin; rewrite in_app_iff; left; exact Hin.
Qed.

Lemma norm_mul_recip_left_reads_subset : forall a c b,
  In b (scalar_expr_reads_raw (norm_mul_recip_left a c)) ->
  In b (scalar_expr_reads_raw a ++ scalar_expr_reads_raw c).
Proof.
  intros a c b Hin; unfold norm_mul_recip_left in Hin.
  destruct a as [| | | | | op_a d_a| | | | | | |]; try exact Hin.
  destruct op_a; try exact Hin.
  destruct (is_one_plus_exp_neg c d_a); [cbn in Hin; rewrite in_app_iff; right; exact Hin|exact Hin].
Qed.

Lemma norm_mul_reads_subset : forall a c b,
  In b (scalar_expr_reads_raw (norm_mul a c)) ->
  In b (scalar_expr_reads_raw a ++ scalar_expr_reads_raw c).
Proof.
  intros a c b Hin; unfold norm_mul in Hin.
  destruct (is_fp32_const fp32_neg_one a); [cbn in Hin; rewrite in_app_iff; right; exact Hin|].
  destruct (is_fp32_const fp32_neg_one c); [cbn in Hin; rewrite in_app_iff; left; exact Hin|].
  destruct c as [| | | | | op_c d_c| | | | | | |]; try (apply norm_mul_recip_left_reads_subset; exact Hin).
  destruct op_c; try (apply norm_mul_recip_left_reads_subset; exact Hin).
  destruct (is_one_plus_exp_neg a d_c);
    [cbn in Hin; rewrite in_app_iff; left; exact Hin | apply norm_mul_recip_left_reads_subset; exact Hin].
Qed.

Lemma norm_div_reads_subset : forall a c b,
  In b (scalar_expr_reads_raw (norm_div a c)) ->
  In b (scalar_expr_reads_raw a ++ scalar_expr_reads_raw c).
Proof.
  intros a c b Hin; unfold norm_div in Hin.
  destruct (is_one_plus_exp_neg a c); [cbn in Hin; rewrite in_app_iff; left; exact Hin|].
  destruct (is_fp32_const fp32_pos_one a); [|exact Hin].
  destruct c as [| | | | | op_c v_c| | | | | | |]; cbn in Hin; try (rewrite in_app_iff; right; exact Hin).
  destruct op_c; cbn in Hin; rewrite in_app_iff; right; exact Hin.
Qed.

Lemma norm_select_reads_subset : forall k y n b,
  In b (scalar_expr_reads_raw (norm_select k y n)) ->
  In b (bool_expr_reads_raw k ++ scalar_expr_reads_raw y ++ scalar_expr_reads_raw n).
Proof.
  intros k y n b Hin; unfold norm_select in Hin.
  destruct (recognize_minmax k y n) as [mm|] eqn:Emm.
  - eapply recognize_minmax_reads_subset; eassumption.
  - destruct k as [pred a z| | | |]; try exact Hin.
    destruct pred; try exact Hin.
    + destruct n as [| | | | | op_n nv| | | | | | |]; try exact Hin.
      destruct op_n; try exact Hin.
      destruct (is_fp32_zero z && _ && _); [cbn in Hin; rewrite !in_app_iff; right; left; exact Hin|exact Hin].
    + destruct y as [| | | | | op_y yv| | | | | | |]; try exact Hin.
      destruct op_y; try exact Hin.
      destruct (is_fp32_zero z && _ && _); [cbn in Hin; rewrite !in_app_iff; right; right; exact Hin|exact Hin].
Qed.

Lemma normalize_reads_subset_mut :
  (forall e b, In b (scalar_expr_reads_raw (normalize_scalar_expr e)) -> In b (scalar_expr_reads_raw e)) /\
  (forall k b, In b (bool_expr_reads_raw (normalize_bool_expr k)) -> In b (bool_expr_reads_raw k)).
Proof.
  apply bound_expr_mutind; intros; cbn in *; try assumption.
  - apply H; exact H0.
  - destruct op; cbn in H0; try (apply H; exact H0).
    apply H; apply norm_exp_reads_subset; exact H0.
  - destruct op; cbn in H1; rewrite in_app_iff in *.
    + destruct H1; [left; apply H|right; apply H0]; assumption.
    + destruct (is_fp32_zero (normalize_scalar_expr a)).
      * cbn in H1; right; apply H0; exact H1.
      * cbn in H1; rewrite in_app_iff in H1; destruct H1; [left; apply H|right; apply H0]; assumption.
    + apply norm_mul_reads_subset in H1; rewrite in_app_iff in H1; destruct H1; [left; apply H|right; apply H0]; assumption.
    + apply norm_div_reads_subset in H1; rewrite in_app_iff in H1; destruct H1; [left; apply H|right; apply H0]; assumption.
    + destruct H1; [left; apply H|right; apply H0]; assumption.
    + destruct H1; [left; apply H|right; apply H0]; assumption.
  - rewrite !in_app_iff in *; destruct H2 as [Ha|[Hb|Hc]]; [left; apply H|right; left; apply H0|right; right; apply H1]; assumption.
  - apply norm_select_reads_subset in H2; rewrite !in_app_iff in *.
    destruct H2 as [Hk|[Hy|Hn]]; [left; apply H|right; left; apply H0|right; right; apply H1]; assumption.
  - destruct alg; cbn in H0; try (apply H; exact H0);
      apply H; apply norm_exp_reads_subset; exact H0.
  - destruct alg as [| | |hu]; cbn in H0; try (apply H; exact H0).
    + apply H; apply norm_exp_reads_subset; exact H0.
    + destruct hu; cbn in H0; apply H; exact H0.
  - destruct alg; apply norm_div_reads_subset in H1; rewrite in_app_iff in *;
      destruct H1; [left; apply H|right; apply H0]; assumption.
  - destruct alg; apply norm_div_reads_subset in H1; rewrite in_app_iff in *;
      destruct H1; [left; apply H|right; apply H0]; assumption.
  - rewrite !in_app_iff in *; destruct H1; [left; apply H|right; apply H0]; assumption.
  - rewrite !in_app_iff in *; destruct H1; [left; apply H|right; apply H0]; assumption.
  - rewrite !in_app_iff in *; destruct H1; [left; apply H|right; apply H0]; assumption.
  - apply H; exact H0.
Qed.

Theorem normalize_scalar_expr_preserves_reads : forall e b,
  In b (scalar_expr_read_bufs (normalize_scalar_expr e)) ->
  In b (scalar_expr_read_bufs e).
Proof.
  intros e b Hin; unfold scalar_expr_read_bufs in *.
  rewrite nat_dedup_in in *; apply (proj1 normalize_reads_subset_mut); exact Hin.
Qed.

Theorem normalize_scalar_expr_for_preserves_reads : forall pol e b,
  In b (scalar_expr_read_bufs (normalize_scalar_expr_for pol e)) ->
  In b (scalar_expr_read_bufs e).
Proof.
  intros [] e b Hin; [exact Hin|apply normalize_scalar_expr_preserves_reads; exact Hin].
Qed.

Record bound_scalar_dag := {
  bsd_expr : bound_scalar_expr;
  bsd_reads : list nat;
}.

Definition make_scalar_dag (e : bound_scalar_expr) : bound_scalar_dag :=
  let n := normalize_scalar_expr e in
  {| bsd_expr := n; bsd_reads := scalar_expr_read_bufs n |}.

Definition make_scalar_dag_for (pol : tile_numerical_policy) (e : bound_scalar_expr)
    : bound_scalar_dag :=
  let n := normalize_scalar_expr_for pol e in
  {| bsd_expr := n; bsd_reads := scalar_expr_read_bufs n |}.

Lemma make_scalar_dag_reads_complete : forall e b,
  In b (scalar_expr_reads_raw (bsd_expr (make_scalar_dag e))) ->
  In b (bsd_reads (make_scalar_dag e)).
Proof.
  intros e b Hin; unfold make_scalar_dag in *; cbn in *.
  unfold scalar_expr_read_bufs; rewrite nat_dedup_in; exact Hin.
Qed.

Lemma make_scalar_dag_for_reads_complete : forall pol e b,
  In b (scalar_expr_reads_raw (bsd_expr (make_scalar_dag_for pol e))) ->
  In b (bsd_reads (make_scalar_dag_for pol e)).
Proof.
  intros pol e b Hin; unfold make_scalar_dag_for in *; cbn in *.
  unfold scalar_expr_read_bufs; rewrite nat_dedup_in; exact Hin.
Qed.

(** ** 8. Symbolic straight-line environment and instruction interpreter *)

Inductive i32_bit_expr :=
  | I32Const (bits : Z)
  | I32FromFloat (e : bound_scalar_expr)
  | I32XorSign (e : bound_scalar_expr)
  | I32AndAbs (e : bound_scalar_expr).

Record sym_store := {
  ss_buf_pos : nat;
  ss_buf_fmt : floating_format;
  ss_idx : index_expr;
  ss_val : bound_scalar_expr;
}.

Record sym_env := {
  se_params : list (nat * runtime_type);
  se_bufs : list param_buf_info;
  se_idx : list (nat * index_expr);
  se_float : list (nat * bound_scalar_expr);
  se_bool : list (nat * bound_bool_expr);
  se_i32 : list (nat * i32_bit_expr);
  se_stores : list sym_store;
}.

Definition empty_sym_env (params : list (nat * runtime_type)) : sym_env :=
  {| se_params := params;
     se_bufs := extract_param_bufs params;
     se_idx := [];
     se_float := [];
     se_bool := [];
     se_i32 := [];
     se_stores := [] |}.

Definition env_find {A : Type} (xs : list (nat * A)) (id : nat) : option A :=
  option_map snd (find (fun p => Nat.eqb (fst p) id) xs).

Lemma env_find_cons_eq : forall {A : Type} (id : nat) (v : A) (xs : list (nat * A)),
  env_find ((id, v) :: xs) id = Some v.
Proof.
  intros A id v xs; unfold env_find; cbn; rewrite Nat.eqb_refl; reflexivity.
Qed.

Lemma env_find_cons_neq : forall {A : Type} (id other : nat) (v : A) (xs : list (nat * A)),
  other <> id ->
  env_find ((id, v) :: xs) other = env_find xs other.
Proof.
  intros A id other v xs Hneq; unfold env_find; cbn.
  assert (Hneq' : Nat.eqb id other = false) by (apply Nat.eqb_neq; congruence).
  rewrite Hneq'; reflexivity.
Qed.

Definition se_bind_idx (env : sym_env) (id : nat) (e : index_expr) : sym_env :=
  {| se_params := se_params env; se_bufs := se_bufs env;
     se_idx := (id, e) :: se_idx env;
     se_float := se_float env; se_bool := se_bool env; se_i32 := se_i32 env;
     se_stores := se_stores env |}.

Definition se_bind_float (env : sym_env) (id : nat) (e : bound_scalar_expr) : sym_env :=
  {| se_params := se_params env; se_bufs := se_bufs env;
     se_idx := se_idx env;
     se_float := (id, e) :: se_float env;
     se_bool := se_bool env; se_i32 := se_i32 env;
     se_stores := se_stores env |}.

Definition se_bind_bool (env : sym_env) (id : nat) (e : bound_bool_expr) : sym_env :=
  {| se_params := se_params env; se_bufs := se_bufs env;
     se_idx := se_idx env; se_float := se_float env;
     se_bool := (id, e) :: se_bool env;
     se_i32 := se_i32 env;
     se_stores := se_stores env |}.

Definition se_bind_i32 (env : sym_env) (id : nat) (e : i32_bit_expr) : sym_env :=
  {| se_params := se_params env; se_bufs := se_bufs env;
     se_idx := se_idx env; se_float := se_float env; se_bool := se_bool env;
     se_i32 := (id, e) :: se_i32 env;
     se_stores := se_stores env |}.

Definition se_add_store (env : sym_env) (st : sym_store) : sym_env :=
  {| se_params := se_params env; se_bufs := se_bufs env;
     se_idx := se_idx env; se_float := se_float env; se_bool := se_bool env;
     se_i32 := se_i32 env;
     se_stores := se_stores env ++ [st] |}.

Definition se_clear_stores (env : sym_env) : sym_env :=
  {| se_params := se_params env; se_bufs := se_bufs env;
     se_idx := se_idx env; se_float := se_float env; se_bool := se_bool env;
     se_i32 := se_i32 env;
     se_stores := [] |}.

Definition se_lookup_idx (env : sym_env) (id : nat) : option index_expr :=
  env_find (se_idx env) id.

Definition se_lookup_const_idx (env : sym_env) (id : nat) : option Z :=
  match se_lookup_idx env id with
  | Some (IdxConst z) => Some z
  | Some e =>
      if index_expr_no_divrem e then
        match index_expr_to_affine e with
        | Some (z, []) => Some z
        | _ => None
        end
      else None
  | None => None
  end.

Definition se_lookup_float (env : sym_env) (id : nat) : option bound_scalar_expr :=
  match env_find (se_float env) id with
  | Some e => Some e
  | None =>
      match lookup_param_float (se_params env) id with
      | Some (pos, fmt) => Some (SEParamFloat pos fmt)
      | None => None
      end
  end.

Definition se_lookup_bool (env : sym_env) (id : nat) : option bound_bool_expr :=
  env_find (se_bool env) id.

Definition step_scalar_instr (env : sym_env) (id : nat) (op : scalar_operation) (ops : list nat)
    : option sym_env :=
  match scalar_instruction op, scalar_result op, ops with
  | Constant z, Index, [] =>
      if (0 <=? z) && (z <? scalar_half Index64 Index) then
        Some (se_bind_idx env id (IdxConst z))
      else None
  | Constant z, Integer W32, [] =>
      Some (se_bind_i32 env id (I32Const z))
  | Binary Add, Index, [a; b] =>
      match se_lookup_idx env a, se_lookup_idx env b with
      | Some ea, Some eb => Some (se_bind_idx env id (IdxAdd ea eb))
      | _, _ => None
      end
  | Binary Sub, Index, [a; b] =>
      match se_lookup_idx env a, se_lookup_idx env b with
      | Some ea, Some eb => Some (se_bind_idx env id (IdxSub ea eb))
      | _, _ => None
      end
  | Binary Mul, Index, [a; b] =>
      match se_lookup_idx env a, se_lookup_idx env b with
      | Some ea, Some eb => Some (se_bind_idx env id (IdxMul ea eb))
      | _, _ => None
      end
  | Binary DivU, Index, [a; b] =>
      match se_lookup_idx env a, se_lookup_const_idx env b with
      | Some ea, Some d => if 0 <? d then Some (se_bind_idx env id (IdxDivU ea d)) else None
      | _, _ => None
      end
  | Binary RemU, Index, [a; b] =>
      match se_lookup_idx env a, se_lookup_const_idx env b with
      | Some ea, Some d => if 0 <? d then Some (se_bind_idx env id (IdxRemU ea d)) else None
      | _, _ => None
      end
  | Compare pred, Integer W1, [a; b] =>
      match se_lookup_idx env a, se_lookup_idx env b with
      | Some ea, Some eb => Some (se_bind_bool env id (BECmpI pred ea eb))
      | _, _ => None
      end
  | Binary And, Integer W1, [a; b] =>
      match se_lookup_bool env a, se_lookup_bool env b with
      | Some ea, Some eb => Some (se_bind_bool env id (BEAnd ea eb))
      | _, _ => None
      end
  | Binary Or, Integer W1, [a; b] =>
      match se_lookup_bool env a, se_lookup_bool env b with
      | Some ea, Some eb => Some (se_bind_bool env id (BEOr ea eb))
      | _, _ => None
      end
  | Binary Xor, Integer W32, [a; b] =>
      match env_find (se_i32 env) a, env_find (se_i32 env) b with
      | Some (I32FromFloat ef), Some (I32Const m) =>
          if Z.eqb m fp32_sign_mask then Some (se_bind_i32 env id (I32XorSign ef)) else None
      | Some (I32Const m), Some (I32FromFloat ef) =>
          if Z.eqb m fp32_sign_mask then Some (se_bind_i32 env id (I32XorSign ef)) else None
      | _, _ => None
      end
  | Binary And, Integer W32, [a; b] =>
      match env_find (se_i32 env) a, env_find (se_i32 env) b with
      | Some (I32FromFloat ef), Some (I32Const m) =>
          if Z.eqb m fp32_abs_mask then Some (se_bind_i32 env id (I32AndAbs ef)) else None
      | Some (I32Const m), Some (I32FromFloat ef) =>
          if Z.eqb m fp32_abs_mask then Some (se_bind_i32 env id (I32AndAbs ef)) else None
      | _, _ => None
      end
  | _, _, _ => None
  end.

Definition step_float_instr (env : sym_env) (id : nat) (op : floating_operation) (ops : list nat)
    : option sym_env :=
  match op, ops with
  | FloatConstant fmt raw, [] =>
      Some (se_bind_float env id (SEConstF fmt raw))
  | FloatBinary _ NearestEven ComputeAdd, [a; b] =>
      match se_lookup_float env a, se_lookup_float env b with
      | Some ea, Some eb => Some (se_bind_float env id (SEBinary BinAdd ea eb))
      | _, _ => None
      end
  | FloatBinary _ NearestEven ComputeSubtract, [a; b] =>
      match se_lookup_float env a, se_lookup_float env b with
      | Some ea, Some eb => Some (se_bind_float env id (SEBinary BinSub ea eb))
      | _, _ => None
      end
  | FloatBinary _ NearestEven ComputeMultiply, [a; b] =>
      match se_lookup_float env a, se_lookup_float env b with
      | Some ea, Some eb => Some (se_bind_float env id (SEBinary BinMul ea eb))
      | _, _ => None
      end
  | FloatBinary _ NearestEven ComputeDivide, [a; b] =>
      match se_lookup_float env a, se_lookup_float env b with
      | Some ea, Some eb => Some (se_bind_float env id (SEBinary BinDiv ea eb))
      | _, _ => None
      end
  | FloatSoftwareBinary alg, [a; b] =>
      match se_lookup_float env a, se_lookup_float env b with
      | Some ea, Some eb => Some (se_bind_float env id (SESoftBinary alg ea eb))
      | _, _ => None
      end
  | FloatHardwareBinary alg, [a; b] =>
      match se_lookup_float env a, se_lookup_float env b with
      | Some ea, Some eb => Some (se_bind_float env id (SEHwBinary alg ea eb))
      | _, _ => None
      end
  | FloatFMA _ NearestEven, [a; b; c] =>
      match se_lookup_float env a, se_lookup_float env b, se_lookup_float env c with
      | Some ea, Some eb, Some ec => Some (se_bind_float env id (SEFma ea eb ec))
      | _, _, _ => None
      end
  | FloatUnary _ NearestEven ComputeSqrt, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEUnary UnarySqrt ea))
      | None => None
      end
  | FloatSoftwareUnary alg, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SESoftUnary alg ea))
      | None => None
      end
  | FloatHardwareUnary alg, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEHwUnary alg ea))
      | None => None
      end
  | FloatExtend, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEConvert Binary16 Binary32 false ea))
      | None => None
      end
  | FloatTruncate NearestEven, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEConvert Binary32 Binary16 false ea))
      | None => None
      end
  | FloatConvert src dst NearestEven sat, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEConvert src dst sat ea))
      | None => None
      end
  | FloatCompare _ pred, [a; b] =>
      match se_lookup_float env a, se_lookup_float env b with
      | Some ea, Some eb => Some (se_bind_bool env id (BECmpF pred ea eb))
      | _, _ => None
      end
  | FloatSelect _, [k; y; n] =>
      match se_lookup_bool env k, se_lookup_float env y, se_lookup_float env n with
      | Some ek, Some ey, Some en => Some (se_bind_float env id (SESelect ek ey en))
      | _, _, _ => None
      end
  | FloatBitcast false Binary32, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_i32 env id (I32FromFloat ea))
      | None => None
      end
  | FloatBitcast true Binary32, [a] =>
      match env_find (se_i32 env) a with
      | Some (I32XorSign ef) => Some (se_bind_float env id (SEUnary UnaryNeg ef))
      | Some (I32AndAbs ef) => Some (se_bind_float env id (SEUnary UnaryAbs ef))
      | _ => None
      end
  | _, _ => None
  end.

Definition step_straight_instr (allow_stores : bool) (env : sym_env) (instr : structured_instruction)
    : option sym_env :=
  match instr with
  | ScalarInstruction id op ops => step_scalar_instr env id op ops
  | FloatingInstruction id op ops => step_float_instr env id op ops
  | LoadInstruction id view [idx_id] =>
      match lookup_param_buf_by_ssa (se_bufs env) view, se_lookup_idx env idx_id with
      | Some pbi, Some eidx =>
          Some (se_bind_float env id (SELoad (pbi_pos pbi) (pbi_format pbi) eidx))
      | _, _ => None
      end
  | StoreInstruction view val_id [idx_id] =>
      if allow_stores then
        match lookup_param_buf_by_ssa (se_bufs env) view,
              se_lookup_idx env idx_id,
              se_lookup_float env val_id with
        | Some pbi, Some eidx, Some eval =>
            Some (se_add_store env
              {| ss_buf_pos := pbi_pos pbi;
                 ss_buf_fmt := pbi_format pbi;
                 ss_idx := eidx;
                 ss_val := eval |})
        | _, _, _ => None
        end
      else None
  | _ => None
  end.

Fixpoint run_straight_instrs (allow_stores : bool) (env : sym_env) (instrs : list structured_instruction)
    : option sym_env :=
  match instrs with
  | [] => Some env
  | i :: rest =>
      match step_straight_instr allow_stores env i with
      | Some env' => run_straight_instrs allow_stores env' rest
      | None => None
      end
  end.

(** Split a [structured_region] into leading straight-line instructions and the remaining tail. *)
Definition is_straight_instrb (instr : structured_instruction) : bool :=
  match instr with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _
  | LoadInstruction _ _ _ | StoreInstruction _ _ _ => true
  | _ => false
  end.

Fixpoint split_straight_region (r : structured_region)
    : list structured_instruction * structured_region :=
  match r with
  | RegionDo instr next =>
      if is_straight_instrb instr then
        let '(pre, tail) := split_straight_region next in
        (instr :: pre, tail)
      else ([], r)
  | RegionEnd _ _ => ([], r)
  end.

Fixpoint region_prepend_instrs (instrs : list structured_instruction) (tail : structured_region)
    : structured_region :=
  match instrs with
  | [] => tail
  | i :: rest => RegionDo i (region_prepend_instrs rest tail)
  end.

Lemma split_straight_region_reconstruct : forall r pre tail,
  split_straight_region r = (pre, tail) ->
  r = region_prepend_instrs pre tail.
Proof.
  induction r as [kind vals|instr next IH]; intros pre tail H; cbn in H.
  - injection H as <- <-; reflexivity.
  - destruct (is_straight_instrb instr).
    + destruct (split_straight_region next) as [pre' tail'] eqn:Es.
      injection H as <- <-; cbn; f_equal; apply IH; reflexivity.
    + injection H as <- <-; reflexivity.
Qed.

(** Helper: check unit-step zero-lower positive-constant-bound [ForInstruction]. *)
Definition check_unit_for_bounds (env : sym_env) (lo hi step : nat) : option Z :=
  match se_lookup_const_idx env lo, se_lookup_const_idx env hi, se_lookup_const_idx env step with
  | Some vlo, Some vhi, Some vstep =>
      if (vlo =? 0) && (vstep =? 1) && (0 <? vhi) then Some vhi else None
  | _, _, _ => None
  end.

Lemma check_unit_for_bounds_pos : forall env lo hi step n,
  check_unit_for_bounds env lo hi step = Some n -> 0 < n.
Proof.
  intros env lo hi step n H; unfold check_unit_for_bounds in H.
  destruct (se_lookup_const_idx env lo) as [vlo|]; [|discriminate].
  destruct (se_lookup_const_idx env hi) as [vhi|]; [|discriminate].
  destruct (se_lookup_const_idx env step) as [vstep|]; [|discriminate].
  destruct ((vlo =? 0) && (vstep =? 1) && (0 <? vhi)) eqn:E; [|discriminate].
  injection H as <-; repeat rewrite Bool.andb_true_iff in E; destruct E as [[_ _] Hpos].
  apply Z.ltb_lt in Hpos; exact Hpos.
Qed.

(** ** 9. Concrete Runtime Evaluators over KCert [StructuredIR] Semantics *)

Fixpoint eval_index_expr_rt (iw : index_width) (renv : runtime_environment)
    (e : index_expr) : option Z :=
  match e with
  | IdxConst z => Some (normalize_bits iw Index z)
  | IdxVar id =>
      match renv id with
      | Some (ScalarBinding (Bits Index z)) =>
          if value_wfb iw (Bits Index z) then Some z else None
      | _ => None
      end
  | IdxAdd a b =>
      match eval_index_expr_rt iw renv a, eval_index_expr_rt iw renv b with
      | Some x, Some y => Some (normalize_bits iw Index (x + y))
      | _, _ => None
      end
  | IdxSub a b =>
      match eval_index_expr_rt iw renv a, eval_index_expr_rt iw renv b with
      | Some x, Some y => Some (normalize_bits iw Index (x - y))
      | _, _ => None
      end
  | IdxMul a b =>
      match eval_index_expr_rt iw renv a, eval_index_expr_rt iw renv b with
      | Some x, Some y => Some (normalize_bits iw Index (x * y))
      | _, _ => None
      end
  | IdxDivU a d =>
      let dn := normalize_bits iw Index d in
      if dn =? 0 then None
      else match eval_index_expr_rt iw renv a with
           | Some x => Some (normalize_bits iw Index (Z.div x dn))
           | None => None
           end
  | IdxRemU a d =>
      let dn := normalize_bits iw Index d in
      if dn =? 0 then None
      else match eval_index_expr_rt iw renv a with
           | Some x => Some (normalize_bits iw Index (Z.modulo x dn))
           | None => None
           end
  end.

Lemma eval_index_expr_rt_wf : forall iw renv e r,
  eval_index_expr_rt iw renv e = Some r ->
  value_well_formed iw (Bits Index r).
Proof.
  intros iw renv e; induction e; intros r H; cbn [eval_index_expr_rt] in H;
    try (injection H as <-; apply normalize_bits_range).
  - destruct (renv id) as [[[t v|t]| | |]|]; try discriminate.
    destruct t; try discriminate.
    destruct (value_wfb iw (Bits Index v)) eqn:Ewf; [|discriminate].
    injection H as <-; apply value_wfb_spec; exact Ewf.
  - destruct (eval_index_expr_rt iw renv e1), (eval_index_expr_rt iw renv e2);
      try discriminate; injection H as <-; apply normalize_bits_range.
  - destruct (eval_index_expr_rt iw renv e1), (eval_index_expr_rt iw renv e2);
      try discriminate; injection H as <-; apply normalize_bits_range.
  - destruct (eval_index_expr_rt iw renv e1), (eval_index_expr_rt iw renv e2);
      try discriminate; injection H as <-; apply normalize_bits_range.
  - destruct (normalize_bits iw Index d =? 0); [discriminate|].
    destruct (eval_index_expr_rt iw renv e); [|discriminate].
    injection H as <-; apply normalize_bits_range.
  - destruct (normalize_bits iw Index d =? 0); [discriminate|].
    destruct (eval_index_expr_rt iw renv e); [|discriminate].
    injection H as <-; apply normalize_bits_range.
Qed.

Definition eval_bound_unary_rt (op : bound_unary_op) (fmt : floating_format) (raw : Z)
    : option (floating_format * Z) :=
  match op with
  | UnaryNeg =>
      match fmt with
      | Binary32 =>
          if floating_raw_validb Binary32 raw then
            Some (Binary32, Z.lxor raw fp32_sign_mask)
          else None
      | _ => None
      end
  | UnaryAbs =>
      match fmt with
      | Binary32 =>
          if floating_raw_validb Binary32 raw then
            Some (Binary32, Z.land raw fp32_abs_mask)
          else None
      | _ => None
      end
  | UnarySqrt =>
      match floating_compute_unary fmt NearestEven ComputeSqrt raw with
      | Some res => Some (fmt, res)
      | None => None
      end
  | UnaryRecip =>
      match fmt with
      | Binary32 =>
          match floating_compute_binary Binary32 NearestEven ComputeDivide fp32_pos_one raw with
          | Some res => Some (Binary32, res)
          | None => None
          end
      | _ => None
      end
  | UnaryRsqrt =>
      match fmt with
      | Binary32 =>
          match floating_compute_unary Binary32 NearestEven ComputeSqrt raw with
          | Some sq =>
              match floating_compute_binary Binary32 NearestEven ComputeDivide fp32_pos_one sq with
              | Some res => Some (Binary32, res)
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  | UnaryExp =>
      match fmt with
      | Binary32 =>
          match floating_software_compute SoftwareFP32ExpV2 raw with
          | Some res => Some (Binary32, res)
          | None => None
          end
      | _ => None
      end
  | UnaryLog =>
      match fmt with
      | Binary32 =>
          match floating_software_compute SoftwareFP32LogApproxV1 raw with
          | Some res => Some (Binary32, res)
          | None => None
          end
      | _ => None
      end
  | UnaryLog1p =>
      match fmt with
      | Binary32 =>
          match floating_software_compute SoftwareFP32Log1pApproxV1 raw with
          | Some res => Some (Binary32, res)
          | None => None
          end
      | _ => None
      end
  | UnaryErf =>
      match fmt with
      | Binary32 =>
          match floating_software_compute SoftwareFP32ErfApproxV1 raw with
          | Some res => Some (Binary32, res)
          | None => None
          end
      | _ => None
      end
  | UnaryExpScaled sc =>
      match fmt with
      | Binary32 =>
          match floating_compute_binary Binary32 NearestEven ComputeMultiply sc raw with
          | Some prod =>
              match floating_software_compute SoftwareFP32ExpV2 prod with
              | Some res => Some (Binary32, res)
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  | UnarySilu =>
      match fmt with
      | Binary32 =>
          if floating_raw_validb Binary32 raw then
            match floating_software_compute SoftwareFP32ExpV2 (Z.lxor raw fp32_sign_mask) with
            | Some ex =>
                match floating_compute_binary Binary32 NearestEven ComputeAdd fp32_pos_one ex with
                | Some denom =>
                    match floating_compute_binary Binary32 NearestEven ComputeDivide raw denom with
                    | Some res => Some (Binary32, res)
                    | None => None
                    end
                | None => None
                end
            | None => None
            end
          else None
      | _ => None
      end
  | UnaryTanh => None
  end.

Definition eval_bound_binary_rt (op : bound_binary_op) (fmt : floating_format) (xa xb : Z)
    : option (floating_format * Z) :=
  match op with
  | BinAdd =>
      option_map (pair fmt) (floating_compute_binary fmt NearestEven ComputeAdd xa xb)
  | BinSub =>
      option_map (pair fmt) (floating_compute_binary fmt NearestEven ComputeSubtract xa xb)
  | BinMul =>
      option_map (pair fmt) (floating_compute_binary fmt NearestEven ComputeMultiply xa xb)
  | BinDiv =>
      option_map (pair fmt) (floating_compute_binary fmt NearestEven ComputeDivide xa xb)
  | BinMax =>
      match fmt with
      | Binary32 => option_map (pair Binary32) (fp32_exact_max xa xb)
      | _ => None
      end
  | BinMin =>
      match fmt with
      | Binary32 => option_map (pair Binary32) (fp32_exact_min xa xb)
      | _ => None
      end
  end.

Fixpoint eval_bound_scalar_expr (params : list (nat * runtime_type))
    (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (renv : runtime_environment) (mem : byte_memory) (e : bound_scalar_expr)
    : option (floating_format * Z) :=
  match e with
  | SEConstF fmt raw =>
      if floating_raw_validb fmt raw then Some (fmt, raw) else None
  | SEParamFloat pos fmt =>
      match nth_error params pos with
      | Some (sid, FloatingType fmt') =>
          if floating_format_eqb fmt fmt' then
            match renv sid with
            | Some (FloatingBinding (FloatBits fmt'' raw)) =>
                if floating_format_eqb fmt'' fmt && floating_raw_validb fmt raw then
                  Some (fmt, raw)
                else None
            | _ => None
            end
          else None
      | _ => None
      end
  | SECarry sid =>
      match renv sid with
      | Some (FloatingBinding (FloatBits fmt raw)) =>
          if floating_raw_validb fmt raw then Some (fmt, raw) else None
      | _ => None
      end
  | SELoad buf_pos fmt idx =>
      match nth_error params buf_pos, eval_index_expr_rt iw renv idx with
      | Some (sid, FloatingMemrefType fmt' _), Some idx_z =>
          if floating_format_eqb fmt fmt' then
            match renv sid with
            | Some (FloatingMemrefBinding fmt'' desc) =>
                if floating_format_eqb fmt'' fmt then
                  match eval_runtime_memref_load iw cfg ctx mem
                          (FloatingMemrefBinding fmt desc) [Bits Index idx_z] with
                  | Returned (FloatingBinding (FloatBits fmt_r raw)) =>
                      if floating_format_eqb fmt_r fmt && floating_raw_validb fmt raw then
                        Some (fmt, raw)
                      else None
                  | _ => None
                  end
                else None
            | _ => None
            end
          else None
      | _, _ => None
      end
  | SEConvert src dst sat x =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem x with
      | Some (fx, rx) =>
          if floating_format_eqb fx src then
            option_map (pair dst) (floating_compute_format_sat src dst NearestEven sat rx)
          else None
      | None => None
      end
  | SEUnary op x =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem x with
      | Some (fx, rx) => eval_bound_unary_rt op fx rx
      | None => None
      end
  | SEBinary op a b =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem a,
            eval_bound_scalar_expr params iw cfg ctx renv mem b with
      | Some (fa, ra), Some (fb, rb) =>
          if floating_format_eqb fa fb then eval_bound_binary_rt op fa ra rb else None
      | _, _ => None
      end
  | SEFma a b c =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem a,
            eval_bound_scalar_expr params iw cfg ctx renv mem b,
            eval_bound_scalar_expr params iw cfg ctx renv mem c with
      | Some (fa, ra), Some (fb, rb), Some (fc, rc) =>
          if floating_format_eqb fa fb && floating_format_eqb fa fc then
            option_map (pair fa) (floating_compute_fma fa NearestEven ra rb rc)
          else None
      | _, _, _ => None
      end
  | SESelect k y n =>
      match eval_bound_bool_expr params iw cfg ctx renv mem k,
            eval_bound_scalar_expr params iw cfg ctx renv mem y,
            eval_bound_scalar_expr params iw cfg ctx renv mem n with
      | Some bk, Some (fy, ry), Some (fn_, rn) =>
          if floating_format_eqb fy fn_ then
            Some (if bk then (fy, ry) else (fn_, rn))
          else None
      | _, _, _ => None
      end
  | SESoftUnary alg x =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem x with
      | Some (Binary32, rx) =>
          option_map (pair Binary32) (floating_software_compute alg rx)
      | _ => None
      end
  | SEHwUnary alg x =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem x with
      | Some (Binary32, rx) =>
          option_map (pair Binary32) (floating_hardware_compute (config_hardware cfg) alg rx)
      | _ => None
      end
  | SESoftBinary alg a b =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem a,
            eval_bound_scalar_expr params iw cfg ctx renv mem b with
      | Some (Binary32, ra), Some (Binary32, rb) =>
          option_map (pair Binary32) (floating_software_binary_compute alg ra rb)
      | _, _ => None
      end
  | SEHwBinary alg a b =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem a,
            eval_bound_scalar_expr params iw cfg ctx renv mem b with
      | Some (Binary32, ra), Some (Binary32, rb) =>
          option_map (pair Binary32)
            (floating_hardware_binary_compute (config_hardware cfg) alg ra rb)
      | _, _ => None
      end
  end
with eval_bound_bool_expr (params : list (nat * runtime_type))
    (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (renv : runtime_environment) (mem : byte_memory) (b : bound_bool_expr)
    : option bool :=
  match b with
  | BECmpF pred a b =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem a,
            eval_bound_scalar_expr params iw cfg ctx renv mem b with
      | Some (fa, ra), Some (fb, rb) =>
          if floating_format_eqb fa fb then floating_compute_compare fa pred ra rb else None
      | _, _ => None
      end
  | BECmpI pred a b =>
      match eval_index_expr_rt iw renv a, eval_index_expr_rt iw renv b with
      | Some xa, Some xb => Some (compare_bits iw Index pred xa xb)
      | _, _ => None
      end
  | BEAnd a b =>
      match eval_bound_bool_expr params iw cfg ctx renv mem a,
            eval_bound_bool_expr params iw cfg ctx renv mem b with
      | Some ba, Some bb => Some (ba && bb)
      | _, _ => None
      end
  | BEOr a b =>
      match eval_bound_bool_expr params iw cfg ctx renv mem a,
            eval_bound_bool_expr params iw cfg ctx renv mem b with
      | Some ba, Some bb => Some (ba || bb)
      | _, _ => None
      end
  | BENot a =>
      option_map negb (eval_bound_bool_expr params iw cfg ctx renv mem a)
  end.

Definition eval_i32_bit_expr (params : list (nat * runtime_type))
    (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (renv : runtime_environment) (mem : byte_memory) (b : i32_bit_expr)
    : option Z :=
  match b with
  | I32Const bits => Some (normalize_bits iw (Integer W32) bits)
  | I32FromFloat e =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem e with
      | Some (Binary32, raw) =>
          if floating_raw_validb Binary32 raw then Some raw else None
      | _ => None
      end
  | I32XorSign e =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem e with
      | Some (Binary32, raw) =>
          if floating_raw_validb Binary32 raw then
            Some (Z.lxor raw fp32_sign_mask)
          else None
      | _ => None
      end
  | I32AndAbs e =>
      match eval_bound_scalar_expr params iw cfg ctx renv mem e with
      | Some (Binary32, raw) =>
          if floating_raw_validb Binary32 raw then
            Some (Z.land raw fp32_abs_mask)
          else None
      | _ => None
      end
  end.

Definition eval_sym_store (params : list (nat * runtime_type)) (iw : index_width)
    (cfg : byte_memory_config) (ctx : access_context)
    (renv0 : runtime_environment) (mem0 : byte_memory)
    (mem : byte_memory) (st : sym_store) : execution_outcome byte_memory :=
  match nth_error params (ss_buf_pos st) with
  | Some (sid, FloatingMemrefType fmt _) =>
      if floating_format_eqb fmt (ss_buf_fmt st) then
        match renv0 sid,
              eval_index_expr_rt iw renv0 (ss_idx st),
              eval_bound_scalar_expr params iw cfg ctx renv0 mem0 (ss_val st) with
        | Some (FloatingMemrefBinding fmt' desc), Some idx_z, Some (vfmt, vraw) =>
            if floating_format_eqb fmt' fmt && floating_format_eqb vfmt fmt then
              eval_runtime_memref_store iw cfg ctx mem
                (FloatingMemrefBinding fmt desc)
                [Bits Index idx_z]
                (FloatingBinding (FloatBits vfmt vraw))
            else Unsupported "store format mismatch"
        | _, _, _ => Unsupported "store operand evaluation failed"
        end
      else Unsupported "store buffer format mismatch"
  | _ => Unsupported "unknown store buffer parameter"
  end.

Fixpoint eval_sym_stores (params : list (nat * runtime_type)) (iw : index_width)
    (cfg : byte_memory_config) (ctx : access_context)
    (renv0 : runtime_environment) (mem0 : byte_memory)
    (mem : byte_memory) (stores : list sym_store) : execution_outcome byte_memory :=
  match stores with
  | [] => Returned mem
  | st :: rest =>
      bind_execution (eval_sym_store params iw cfg ctx renv0 mem0 mem st)
        (fun mem' => eval_sym_stores params iw cfg ctx renv0 mem0 mem' rest)
  end.

Lemma eval_sym_stores_app : forall params iw cfg ctx renv0 mem0 mem s1 s2,
  eval_sym_stores params iw cfg ctx renv0 mem0 mem (s1 ++ s2) =
  bind_execution (eval_sym_stores params iw cfg ctx renv0 mem0 mem s1)
    (fun mem1 => eval_sym_stores params iw cfg ctx renv0 mem0 mem1 s2).
Proof.
  intros params iw cfg ctx renv0 mem0 mem s1; revert mem.
  induction s1 as [|st rest IH]; intros mem s2; cbn; [reflexivity|].
  destruct (eval_sym_store params iw cfg ctx renv0 mem0 mem st) as [m1|r| |r|r];
    cbn; try reflexivity; apply IH.
Qed.

(** ** 10. Bitwise and Memory Frame Helpers *)

Local Lemma fp32_lxor_sign_valid : forall raw,
  floating_raw_valid Binary32 raw ->
  floating_raw_valid Binary32 (Z.lxor raw fp32_sign_mask).
Proof.
  intros raw Hraw.
  change (0 <= raw < 2 ^ 32) in Hraw.
  change (0 <= Z.lxor raw 2147483648 < 2 ^ 32).
  assert (Hnn : 0 <= Z.lxor raw 2147483648).
  { apply Z.lxor_nonneg; lia. }
  assert (Hland : Z.land (Z.lxor raw 2147483648) (Z.ones 32) = Z.lxor raw 2147483648).
  { apply Z.bits_inj; intro k.
    destruct (Z_lt_ge_dec k 0) as [Hk|Hk].
    - rewrite !Z.testbit_neg_r by lia; reflexivity.
    - rewrite Z.land_spec.
      destruct (Z_lt_ge_dec k 32) as [Hlt|Hge].
      + rewrite Z.ones_spec_low by lia; apply Bool.andb_true_r.
      + rewrite Z.ones_spec_high by lia; rewrite Bool.andb_false_r.
        rewrite Z.lxor_spec.
        assert (H1 : Z.testbit raw k = false).
        { apply Z.bits_above_log2; [lia|].
          destruct (Z.eq_dec raw 0) as [->|Hnz]; [cbn; lia|].
          pose proof (proj1 (Z.log2_lt_pow2 raw 32 ltac:(lia)) (proj2 Hraw)); lia. }
        assert (H2 : Z.testbit 2147483648 k = false).
        { apply Z.bits_above_log2; [lia|change (Z.log2 2147483648) with 31; lia]. }
        rewrite H1, H2; reflexivity. }
  rewrite <- Hland, Z.land_ones by lia.
  apply Z.mod_pos_bound; lia.
Qed.

Local Lemma fp32_land_abs_valid : forall raw,
  floating_raw_valid Binary32 raw ->
  floating_raw_valid Binary32 (Z.land raw fp32_abs_mask).
Proof.
  intros raw Hraw.
  change (0 <= raw < 2 ^ 32) in Hraw.
  change (0 <= Z.land raw 2147483647 < 2 ^ 32).
  replace 2147483647 with (Z.ones 31) by reflexivity.
  rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound raw (2 ^ 31) ltac:(lia)).
  lia.
Qed.

Local Lemma normalize_bits_w32_fp32 : forall iw raw,
  floating_raw_valid Binary32 raw ->
  normalize_bits iw (Integer W32) raw = raw.
Proof.
  intros iw raw Hraw.
  apply normalize_bits_small.
  change (0 <= raw < 2 ^ 32) in Hraw.
  destruct iw; exact Hraw.
Qed.

Local Lemma eval_byte_load_mem_agree : forall iw cfg ctx m1 m2 alloc off w,
  m1 alloc = m2 alloc ->
  eval_byte_load iw cfg ctx m1 alloc off w =
  eval_byte_load iw cfg ctx m2 alloc off w.
Proof.
  intros iw cfg ctx m1 m2 alloc off w H.
  unfold eval_byte_load; rewrite H; reflexivity.
Qed.

Local Lemma admit_descriptor_mem_agree : forall iw cfg m1 m2 d,
  m1 (view_allocation d) = m2 (view_allocation d) ->
  admit_descriptor iw cfg m1 d = admit_descriptor iw cfg m2 d.
Proof.
  intros iw cfg m1 m2 d H.
  unfold admit_descriptor; rewrite H; reflexivity.
Qed.

Lemma eval_runtime_memref_load_mem_agree : forall iw cfg ctx m1 m2 fmt d args,
  m1 (view_allocation d) = m2 (view_allocation d) ->
  eval_runtime_memref_load iw cfg ctx m1 (FloatingMemrefBinding fmt d) args =
  eval_runtime_memref_load iw cfg ctx m2 (FloatingMemrefBinding fmt d) args.
Proof.
  intros iw cfg ctx m1 m2 fmt d args H.
  rewrite !runtime_load_erasure_equation.
  cbn [runtime_view_check runtime_view_layout].
  destruct (typed_view_check _); [|reflexivity].
  unfold eval_memref_load.
  rewrite (admit_descriptor_mem_agree iw cfg m1 m2 d H).
  destruct (admit_descriptor iw cfg m2 d) as [[]|r| |r|r]; cbn; try reflexivity.
  destruct (resolve_memref_access iw d args) as [off|r| |r|r]; cbn; try reflexivity.
  rewrite (eval_byte_load_mem_agree iw cfg ctx m1 m2 (view_allocation d) off (view_element d) H).
  reflexivity.
Qed.

Lemma eval_sym_store_frame_other : forall params iw cfg ctx renv0 mem0 mem st mem' alloc,
  eval_sym_store params iw cfg ctx renv0 mem0 mem st = Returned mem' ->
  (forall sid fmt cs desc,
     nth_error params (ss_buf_pos st) = Some (sid, FloatingMemrefType fmt cs) ->
     renv0 sid = Some (FloatingMemrefBinding fmt desc) ->
     alloc <> view_allocation desc) ->
  mem' alloc = mem alloc.
Proof.
  intros params iw cfg ctx renv0 mem0 mem st mem' alloc H Hneq.
  unfold eval_sym_store in H.
  destruct (nth_error params (ss_buf_pos st)) as [[sid [| | |fmt cs]]|] eqn:Enth; try discriminate.
  destruct (floating_format_eqb fmt (ss_buf_fmt st)); [|discriminate].
  destruct (renv0 sid) as [[| | |fmt' desc]|] eqn:Er; try discriminate.
  destruct (eval_index_expr_rt iw renv0 (ss_idx st)) as [idx_z|]; try discriminate.
  destruct (eval_bound_scalar_expr params iw cfg ctx renv0 mem0 (ss_val st)) as [[vfmt vraw]|]; try discriminate.
  destruct (floating_format_eqb fmt' fmt && floating_format_eqb vfmt fmt) eqn:Ef; [|discriminate].
  apply Bool.andb_true_iff in Ef as [Ef1 _]; apply floating_format_eqb_spec in Ef1; subst fmt'.
  rewrite runtime_store_erasure_equation in H.
  cbn [runtime_view_check runtime_view_layout] in H.
  destruct (typed_view_check _); [|discriminate].
  destruct (runtime_store_value _ _) as [container|r| |r|r]; cbn in H; try discriminate.
  eapply eval_memref_store_frame_other; [exact H|].
  exact (Hneq sid fmt cs desc eq_refl Er).
Qed.

Lemma eval_sym_stores_frame_other : forall params iw cfg ctx renv0 mem0 stores mem mem' alloc,
  eval_sym_stores params iw cfg ctx renv0 mem0 mem stores = Returned mem' ->
  (forall st sid fmt cs desc,
     In st stores ->
     nth_error params (ss_buf_pos st) = Some (sid, FloatingMemrefType fmt cs) ->
     renv0 sid = Some (FloatingMemrefBinding fmt desc) ->
     alloc <> view_allocation desc) ->
  mem' alloc = mem alloc.
Proof.
  intros params iw cfg ctx renv0 mem0 stores.
  induction stores as [|st rest IH]; intros mem mem' alloc H Hneq; cbn in H.
  - injection H as <-; reflexivity.
  - destruct (eval_sym_store params iw cfg ctx renv0 mem0 mem st) as [m1|r| |r|r] eqn:Es;
      cbn in H; try discriminate.
    rewrite (IH m1 mem' alloc H).
    + eapply eval_sym_store_frame_other; [exact Es|].
      intros sid fmt cs desc Enth Er; eapply Hneq; [left; reflexivity|exact Enth|exact Er].
    + intros st' sid fmt cs desc Hin Enth Er.
      eapply Hneq; [right; exact Hin|exact Enth|exact Er].
Qed.

(** ** 11. Runtime Index-to-Affine Soundness Theorems *)

Definition renv_index_map (renv : runtime_environment) (id : nat) : Z :=
  match renv id with
  | Some (ScalarBinding (Bits Index z)) => z
  | _ => 0
  end.

Fixpoint index_expr_no_overflow (iw : index_width) (env : nat -> Z) (e : index_expr) : Prop :=
  match e with
  | IdxConst z => 0 <= z < scalar_modulus iw Index
  | IdxVar id => 0 <= env id < scalar_modulus iw Index
  | IdxAdd a b =>
      index_expr_no_overflow iw env a /\ index_expr_no_overflow iw env b /\
      0 <= eval_index_expr env a + eval_index_expr env b < scalar_modulus iw Index
  | IdxSub a b =>
      index_expr_no_overflow iw env a /\ index_expr_no_overflow iw env b /\
      0 <= eval_index_expr env a - eval_index_expr env b < scalar_modulus iw Index
  | IdxMul a b =>
      index_expr_no_overflow iw env a /\ index_expr_no_overflow iw env b /\
      0 <= eval_index_expr env a * eval_index_expr env b < scalar_modulus iw Index
  | IdxDivU a d =>
      index_expr_no_overflow iw env a /\ 0 < d < scalar_modulus iw Index
  | IdxRemU a d =>
      index_expr_no_overflow iw env a /\ 0 < d < scalar_modulus iw Index
  end.

Lemma eval_index_expr_rt_mod_sound : forall iw renv e v,
  index_expr_no_divrem e = true ->
  eval_index_expr_rt iw renv e = Some v ->
  v = normalize_bits iw Index (eval_index_expr (renv_index_map renv) e).
Proof.
  intros iw renv e; induction e as [z|id|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa d|a IHa d];
    intros v Hnd Hrt; cbn [index_expr_no_divrem eval_index_expr_rt] in Hnd, Hrt; try discriminate.
  - injection Hrt as <-; reflexivity.
  - cbn [eval_index_expr]; unfold renv_index_map; destruct (renv id) as [[[t z|t]| | |]|]; try discriminate.
    destruct t; try discriminate.
    destruct (value_wfb iw (Bits Index z)) eqn:Ewf; [|discriminate].
    injection Hrt as <-; apply value_wfb_spec in Ewf; symmetry; apply normalize_bits_small; exact Ewf.
  - apply Bool.andb_true_iff in Hnd as [Ha Hb].
    destruct (eval_index_expr_rt iw renv a) as [va|] eqn:Ea; [|discriminate].
    destruct (eval_index_expr_rt iw renv b) as [vb|] eqn:Eb; [|discriminate].
    injection Hrt as <-.
    rewrite (IHa va Ha eq_refl), (IHb vb Hb eq_refl).
    cbn [eval_index_expr]; unfold normalize_bits; rewrite <- Zplus_mod; reflexivity.
  - apply Bool.andb_true_iff in Hnd as [Ha Hb].
    destruct (eval_index_expr_rt iw renv a) as [va|] eqn:Ea; [|discriminate].
    destruct (eval_index_expr_rt iw renv b) as [vb|] eqn:Eb; [|discriminate].
    injection Hrt as <-.
    rewrite (IHa va Ha eq_refl), (IHb vb Hb eq_refl).
    cbn [eval_index_expr]; unfold normalize_bits; rewrite <- Zminus_mod; reflexivity.
  - apply Bool.andb_true_iff in Hnd as [Ha Hb].
    destruct (eval_index_expr_rt iw renv a) as [va|] eqn:Ea; [|discriminate].
    destruct (eval_index_expr_rt iw renv b) as [vb|] eqn:Eb; [|discriminate].
    injection Hrt as <-.
    rewrite (IHa va Ha eq_refl), (IHb vb Hb eq_refl).
    cbn [eval_index_expr]; unfold normalize_bits; rewrite <- Zmult_mod; reflexivity.
Qed.

Theorem eval_index_expr_rt_mod_to_affine_sound : forall iw renv e aff v,
  index_expr_no_divrem e = true ->
  index_expr_to_affine e = Some aff ->
  eval_index_expr_rt iw renv e = Some v ->
  v = normalize_bits iw Index (eval_affine (renv_index_map renv) aff).
Proof.
  intros iw renv e aff v Hnd Haff Hrt.
  rewrite (index_expr_to_affine_sound (renv_index_map renv) e aff Haff).
  eapply eval_index_expr_rt_mod_sound; eassumption.
Qed.

Lemma eval_index_expr_rt_no_overflow_sound : forall iw renv e v,
  index_expr_no_overflow iw (renv_index_map renv) e ->
  eval_index_expr_rt iw renv e = Some v ->
  v = eval_index_expr (renv_index_map renv) e.
Proof.
  intros iw renv e; induction e as [z|id|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa d|a IHa d];
    intros v Hno Hrt; cbn [index_expr_no_overflow eval_index_expr_rt] in Hno, Hrt.
  - injection Hrt as <-; apply normalize_bits_small; exact Hno.
  - cbn [eval_index_expr]; unfold renv_index_map in *.
    destruct (renv id) as [[[t z|t]| | |]|]; try discriminate.
    destruct t; try discriminate.
    destruct (value_wfb iw (Bits Index z)); [|discriminate].
    injection Hrt as <-; reflexivity.
  - destruct Hno as [Ha [Hb Hab]].
    destruct (eval_index_expr_rt iw renv a) as [va|] eqn:Ea; [|discriminate].
    destruct (eval_index_expr_rt iw renv b) as [vb|] eqn:Eb; [|discriminate].
    injection Hrt as <-.
    rewrite (IHa va Ha eq_refl), (IHb vb Hb eq_refl).
    apply normalize_bits_small; exact Hab.
  - destruct Hno as [Ha [Hb Hab]].
    destruct (eval_index_expr_rt iw renv a) as [va|] eqn:Ea; [|discriminate].
    destruct (eval_index_expr_rt iw renv b) as [vb|] eqn:Eb; [|discriminate].
    injection Hrt as <-.
    rewrite (IHa va Ha eq_refl), (IHb vb Hb eq_refl).
    apply normalize_bits_small; exact Hab.
  - destruct Hno as [Ha [Hb Hab]].
    destruct (eval_index_expr_rt iw renv a) as [va|] eqn:Ea; [|discriminate].
    destruct (eval_index_expr_rt iw renv b) as [vb|] eqn:Eb; [|discriminate].
    injection Hrt as <-.
    rewrite (IHa va Ha eq_refl), (IHb vb Hb eq_refl).
    apply normalize_bits_small; exact Hab.
  - destruct Hno as [Ha Hd].
    rewrite (normalize_bits_small iw Index d ltac:(lia)) in Hrt.
    destruct (d =? 0) eqn:Ez; [apply Z.eqb_eq in Ez; lia|].
    destruct (eval_index_expr_rt iw renv a) as [va|] eqn:Ea; [|discriminate].
    injection Hrt as <-.
    pose proof (eval_index_expr_rt_wf iw renv a va Ea) as Hwf; cbn [value_well_formed] in Hwf.
    rewrite (IHa va Ha eq_refl) in *.
    cbn [eval_index_expr]; apply normalize_bits_small.
    split; [apply Z.div_pos; [exact (proj1 Hwf)|exact (proj1 Hd)]|].
    pose proof (Z.div_le_upper_bound (eval_index_expr (renv_index_map renv) a) d
                  (scalar_modulus iw Index - 1) (proj1 Hd) ltac:(nia)).
    lia.
  - destruct Hno as [Ha Hd].
    rewrite (normalize_bits_small iw Index d ltac:(lia)) in Hrt.
    destruct (d =? 0) eqn:Ez; [apply Z.eqb_eq in Ez; lia|].
    destruct (eval_index_expr_rt iw renv a) as [va|] eqn:Ea; [|discriminate].
    injection Hrt as <-.
    rewrite (IHa va Ha eq_refl) in *.
    cbn [eval_index_expr]; apply normalize_bits_small.
    pose proof (Z.mod_pos_bound (eval_index_expr (renv_index_map renv) a) d (proj1 Hd)).
    lia.
Qed.

Theorem eval_index_expr_rt_to_affine_sound : forall iw renv e aff v,
  index_expr_to_affine e = Some aff ->
  index_expr_no_overflow iw (renv_index_map renv) e ->
  eval_index_expr_rt iw renv e = Some v ->
  v = eval_affine (renv_index_map renv) aff.
Proof.
  intros iw renv e aff v Haff Hno Hrt.
  rewrite (index_expr_to_affine_sound (renv_index_map renv) e aff Haff).
  eapply eval_index_expr_rt_no_overflow_sound; eassumption.
Qed.

(** ** 12. Symbolic Environment Soundness ([sym_env_matches], [step_straight_instr_sound], [run_straight_instrs_sound]) *)

Definition params_well_typed_in_renv (iw : index_width)
    (params : list (nat * runtime_type)) (renv0 : runtime_environment) : Prop :=
  forall pos sid ty,
    nth_error params pos = Some (sid, ty) ->
    exists v,
      renv0 sid = Some v /\
      runtime_binding_check iw ty v = true /\
      (forall fmt, v <> FloatingBinding (FloatPoison fmt)).

Definition sym_stores_disjoint_from_load
    (params : list (nat * runtime_type)) (renv0 : runtime_environment)
    (stores : list sym_store) (read_buf_pos : nat) : Prop :=
  forall st sid_r fmt_r cs_r desc_r sid_w fmt_w cs_w desc_w,
    In st stores ->
    nth_error params read_buf_pos = Some (sid_r, FloatingMemrefType fmt_r cs_r) ->
    renv0 sid_r = Some (FloatingMemrefBinding fmt_r desc_r) ->
    nth_error params (ss_buf_pos st) = Some (sid_w, FloatingMemrefType fmt_w cs_w) ->
    renv0 sid_w = Some (FloatingMemrefBinding fmt_w desc_w) ->
    view_allocation desc_r <> view_allocation desc_w.

Record sym_env_matches (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (renv0 renv : runtime_environment) (mem0 mem : byte_memory) (senv : sym_env) : Prop := {
  sem_bufs_eq : se_bufs senv = extract_param_bufs (se_params senv);
  sem_params_typed : params_well_typed_in_renv iw (se_params senv) renv0;
  sem_env_ext : existing_bindings_preserved renv0 renv;
  sem_idx_match : forall id ie,
    se_lookup_idx senv id = Some ie ->
    exists z,
      eval_index_expr_rt iw renv0 ie = Some z /\
      renv id = Some (ScalarBinding (Bits Index z)) /\
      value_well_formed iw (Bits Index z);
  sem_float_match : forall id fe,
    env_find (se_float senv) id = Some fe ->
    exists fmt raw,
      eval_bound_scalar_expr (se_params senv) iw cfg ctx renv0 mem0 fe = Some (fmt, raw) /\
      renv id = Some (FloatingBinding (FloatBits fmt raw)) /\
      floating_raw_valid fmt raw;
  sem_bool_match : forall id be,
    se_lookup_bool senv id = Some be ->
    exists b,
      eval_bound_bool_expr (se_params senv) iw cfg ctx renv0 mem0 be = Some b /\
      renv id = Some (ScalarBinding (Bits (Integer W1) (if b then 1 else 0)));
  sem_i32_match : forall id i32e,
    env_find (se_i32 senv) id = Some i32e ->
    exists bits,
      eval_i32_bit_expr (se_params senv) iw cfg ctx renv0 mem0 i32e = Some bits /\
      renv id = Some (ScalarBinding (Bits (Integer W32) bits)) /\
      value_well_formed iw (Bits (Integer W32) bits);
  sem_stores_match :
    eval_sym_stores (se_params senv) iw cfg ctx renv0 mem0 mem0 (se_stores senv) = Returned mem;
}.

(** Ergonomic constructors for [sym_env_matches] (for Track 3 loop lowering). *)

Lemma sym_env_matches_empty : forall iw cfg ctx params renv0 mem0,
  params_well_typed_in_renv iw params renv0 ->
  sym_env_matches iw cfg ctx renv0 renv0 mem0 mem0 (empty_sym_env params).
Proof.
  intros iw cfg ctx params renv0 mem0 Hparams.
  constructor; cbn; try reflexivity; try exact Hparams;
    try (intros id v H; exact H);
    intros id e H; unfold se_lookup_idx, se_lookup_bool, env_find in H; cbn in H; discriminate.
Qed.

Lemma sym_env_matches_bind_idx_var : forall iw cfg ctx renv0 renv mem0 mem senv id z,
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  renv0 id = Some (ScalarBinding (Bits Index z)) ->
  value_well_formed iw (Bits Index z) ->
  sym_env_matches iw cfg ctx renv0 renv mem0 mem (se_bind_idx senv id (IdxVar id)).
Proof.
  intros iw cfg ctx renv0 renv mem0 mem senv id z Hm Hr0 Hwf.
  constructor; cbn [se_bind_idx se_params se_bufs se_idx se_float se_bool se_i32 se_stores];
    try exact (sem_bufs_eq _ _ _ _ _ _ _ _ Hm);
    try exact (sem_params_typed _ _ _ _ _ _ _ _ Hm);
    try exact (sem_env_ext _ _ _ _ _ _ _ _ Hm);
    try exact (sem_float_match _ _ _ _ _ _ _ _ Hm);
    try exact (sem_bool_match _ _ _ _ _ _ _ _ Hm);
    try exact (sem_i32_match _ _ _ _ _ _ _ _ Hm);
    try exact (sem_stores_match _ _ _ _ _ _ _ _ Hm).
  intros other ie Hfind; unfold se_lookup_idx in Hfind; cbn [se_bind_idx se_idx] in Hfind.
  destruct (Nat.eq_dec other id) as [->|Hneq].
  - rewrite env_find_cons_eq in Hfind; injection Hfind as <-.
    exists z; split; [|split].
    + cbn [eval_index_expr_rt]; rewrite Hr0, (proj2 (value_wfb_spec iw (Bits Index z)) Hwf); reflexivity.
    + apply (sem_env_ext _ _ _ _ _ _ _ _ Hm); exact Hr0.
    + exact Hwf.
  - rewrite env_find_cons_neq in Hfind by exact Hneq.
    apply (sem_idx_match _ _ _ _ _ _ _ _ Hm); exact Hfind.
Qed.

Lemma sym_env_matches_bind_carry : forall iw cfg ctx renv0 renv mem0 mem senv id fmt raw,
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  renv0 id = Some (FloatingBinding (FloatBits fmt raw)) ->
  floating_raw_valid fmt raw ->
  sym_env_matches iw cfg ctx renv0 renv mem0 mem (se_bind_float senv id (SECarry id)).
Proof.
  intros iw cfg ctx renv0 renv mem0 mem senv id fmt raw Hm Hr0 Hval.
  constructor; cbn [se_bind_float se_params se_bufs se_idx se_float se_bool se_i32 se_stores];
    try exact (sem_bufs_eq _ _ _ _ _ _ _ _ Hm);
    try exact (sem_params_typed _ _ _ _ _ _ _ _ Hm);
    try exact (sem_env_ext _ _ _ _ _ _ _ _ Hm);
    try exact (sem_idx_match _ _ _ _ _ _ _ _ Hm);
    try exact (sem_bool_match _ _ _ _ _ _ _ _ Hm);
    try exact (sem_i32_match _ _ _ _ _ _ _ _ Hm);
    try exact (sem_stores_match _ _ _ _ _ _ _ _ Hm).
  intros other fe Hfind; cbn [se_float] in Hfind.
  destruct (Nat.eq_dec other id) as [->|Hneq].
  - rewrite env_find_cons_eq in Hfind; injection Hfind as <-.
    exists fmt, raw; split; [|split].
    + cbn [eval_bound_scalar_expr]; rewrite Hr0, (proj2 (floating_raw_validb_spec fmt raw) Hval); reflexivity.
    + apply (sem_env_ext _ _ _ _ _ _ _ _ Hm); exact Hr0.
    + exact Hval.
  - rewrite env_find_cons_neq in Hfind by exact Hneq.
    apply (sem_float_match _ _ _ _ _ _ _ _ Hm); exact Hfind.
Qed.

Lemma sym_env_matches_lookup_float : forall iw cfg ctx renv0 renv mem0 mem senv id fe,
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  se_lookup_float senv id = Some fe ->
  exists fmt raw,
    eval_bound_scalar_expr (se_params senv) iw cfg ctx renv0 mem0 fe = Some (fmt, raw) /\
    renv id = Some (FloatingBinding (FloatBits fmt raw)) /\
    floating_raw_valid fmt raw.
Proof.
  intros iw cfg ctx renv0 renv mem0 mem senv id fe Hm Hlu.
  unfold se_lookup_float in Hlu.
  destruct (env_find (se_float senv) id) as [e|] eqn:Ef.
  - injection Hlu as <-; apply (sem_float_match _ _ _ _ _ _ _ _ Hm); exact Ef.
  - destruct (lookup_param_float (se_params senv) id) as [[pos fmt]|] eqn:Ep; [|discriminate].
    injection Hlu as <-.
    pose proof (lookup_param_float_sound (se_params senv) id pos fmt Ep) as Hnth.
    destruct (sem_params_typed _ _ _ _ _ _ _ _ Hm pos id (FloatingType fmt) Hnth) as [v [Hr0 [Hchk Hnp]]].
    destruct v as [| |[fmt' raw|fmt']|]; cbn in Hchk; try discriminate.
    + apply Bool.andb_true_iff in Hchk as [Hf Hval].
      apply floating_format_eqb_spec in Hf; subst fmt'.
      apply floating_raw_validb_spec in Hval.
      exists fmt, raw; split; [|split].
      * cbn; rewrite Hnth, (proj2 (floating_format_eqb_spec fmt fmt) eq_refl), Hr0,
          (proj2 (floating_format_eqb_spec fmt fmt) eq_refl),
          (proj2 (floating_raw_validb_spec fmt raw) Hval); reflexivity.
      * apply (sem_env_ext _ _ _ _ _ _ _ _ Hm); exact Hr0.
      * exact Hval.
    + exfalso; exact (Hnp fmt' eq_refl).
Qed.

Lemma sym_env_matches_lookup_const_idx : forall iw cfg ctx renv0 renv mem0 mem senv id d,
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  se_lookup_const_idx senv id = Some d ->
  renv id = Some (ScalarBinding (Bits Index (normalize_bits iw Index d))).
Proof.
  intros iw cfg ctx renv0 renv mem0 mem senv id d Hm Hlu.
  unfold se_lookup_const_idx in Hlu.
  destruct (se_lookup_idx senv id) as [ie|] eqn:Ei; [|discriminate].
  destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm id ie Ei) as [z [Hrt [Hr _]]].
  destruct ie; try (
    destruct (index_expr_no_divrem _) eqn:Hnd; [|discriminate];
    destruct (index_expr_to_affine _) as [[c ts]|] eqn:Haff; [|discriminate];
    destruct ts; [|discriminate];
    injection Hlu as <-;
    pose proof (eval_index_expr_rt_mod_to_affine_sound iw renv0 _ (c, []) z Hnd Haff Hrt) as Heq;
    unfold eval_affine in Heq; cbn [fst snd eval_affine_terms] in Heq;
    rewrite Z.add_0_r in Heq; subst z; exact Hr).
  - injection Hlu as <-; cbn in Hrt; injection Hrt as <-; exact Hr.
Qed.

(** Helper: extending [renv] with [bind_fresh] while updating one symbolic map. *)
Local Lemma sym_env_matches_step_idx : forall iw cfg ctx renv0 renv renv' mem0 mem senv id ie z,
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  bind_fresh renv id (ScalarBinding (Bits Index z)) = Returned renv' ->
  eval_index_expr_rt iw renv0 ie = Some z ->
  value_well_formed iw (Bits Index z) ->
  sym_env_matches iw cfg ctx renv0 renv' mem0 mem (se_bind_idx senv id ie).
Proof.
  intros iw cfg ctx renv0 renv renv' mem0 mem senv id ie z Hm Hbf Hrt Hwf.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Hbf) as Hext.
  pose proof (bind_fresh_lookup _ _ _ _ Hbf) as Hlu.
  constructor; cbn [se_bind_idx se_bind_float se_bind_bool se_bind_i32 se_params se_bufs se_idx se_float se_bool se_i32 se_stores];
    try exact (sem_bufs_eq _ _ _ _ _ _ _ _ Hm);
    try exact (sem_params_typed _ _ _ _ _ _ _ _ Hm);
    try exact (sem_stores_match _ _ _ _ _ _ _ _ Hm).
  - intros k v Hk; apply Hext; apply (sem_env_ext _ _ _ _ _ _ _ _ Hm); exact Hk.
  - intros other ie' Hfind; unfold se_lookup_idx in Hfind; cbn [se_bind_idx se_idx] in Hfind.
    destruct (Nat.eq_dec other id) as [->|Hneq].
    + rewrite env_find_cons_eq in Hfind; injection Hfind as <-; exists z; auto.
    + rewrite env_find_cons_neq in Hfind by exact Hneq.
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm other ie' Hfind) as [z' [Hrt' [Hr' Hwf']]].
      exists z'; split; [exact Hrt'|split; [apply Hext; exact Hr'|exact Hwf']].
  - intros other fe Hfind.
    destruct (sem_float_match _ _ _ _ _ _ _ _ Hm other fe Hfind) as [f [r [He [Hr Hv]]]].
    exists f, r; split; [exact He|split; [apply Hext; exact Hr|exact Hv]].
  - intros other be Hfind.
    destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm other be Hfind) as [b [He Hr]].
    exists b; split; [exact He|apply Hext; exact Hr].
  - intros other i32e Hfind.
    destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm other i32e Hfind) as [b [He [Hr Hv]]].
    exists b; split; [exact He|split; [apply Hext; exact Hr|exact Hv]].
Qed.

Local Lemma sym_env_matches_step_float : forall iw cfg ctx renv0 renv renv' mem0 mem senv id fe fmt raw,
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  bind_fresh renv id (FloatingBinding (FloatBits fmt raw)) = Returned renv' ->
  eval_bound_scalar_expr (se_params senv) iw cfg ctx renv0 mem0 fe = Some (fmt, raw) ->
  floating_raw_valid fmt raw ->
  sym_env_matches iw cfg ctx renv0 renv' mem0 mem (se_bind_float senv id fe).
Proof.
  intros iw cfg ctx renv0 renv renv' mem0 mem senv id fe fmt raw Hm Hbf He Hval.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Hbf) as Hext.
  pose proof (bind_fresh_lookup _ _ _ _ Hbf) as Hlu.
  constructor; cbn [se_bind_idx se_bind_float se_bind_bool se_bind_i32 se_params se_bufs se_idx se_float se_bool se_i32 se_stores];
    try exact (sem_bufs_eq _ _ _ _ _ _ _ _ Hm);
    try exact (sem_params_typed _ _ _ _ _ _ _ _ Hm);
    try exact (sem_stores_match _ _ _ _ _ _ _ _ Hm).
  - intros k v Hk; apply Hext; apply (sem_env_ext _ _ _ _ _ _ _ _ Hm); exact Hk.
  - intros other ie Hfind.
    destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm other ie Hfind) as [z [Hrt [Hr Hwf]]].
    exists z; split; [exact Hrt|split; [apply Hext; exact Hr|exact Hwf]].
  - intros other fe' Hfind; cbn [se_float] in Hfind.
    destruct (Nat.eq_dec other id) as [->|Hneq].
    + rewrite env_find_cons_eq in Hfind; injection Hfind as <-; exists fmt, raw; auto.
    + rewrite env_find_cons_neq in Hfind by exact Hneq.
      destruct (sem_float_match _ _ _ _ _ _ _ _ Hm other fe' Hfind) as [f [r [He' [Hr' Hv']]]].
      exists f, r; split; [exact He'|split; [apply Hext; exact Hr'|exact Hv']].
  - intros other be Hfind.
    destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm other be Hfind) as [b [He' Hr]].
    exists b; split; [exact He'|apply Hext; exact Hr].
  - intros other i32e Hfind.
    destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm other i32e Hfind) as [b [He' [Hr Hv]]].
    exists b; split; [exact He'|split; [apply Hext; exact Hr|exact Hv]].
Qed.

Local Lemma sym_env_matches_step_bool : forall iw cfg ctx renv0 renv renv' mem0 mem senv id be (bv : bool),
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  bind_fresh renv id (ScalarBinding (Bits (Integer W1) (if bv then 1 else 0))) = Returned renv' ->
  eval_bound_bool_expr (se_params senv) iw cfg ctx renv0 mem0 be = Some bv ->
  sym_env_matches iw cfg ctx renv0 renv' mem0 mem (se_bind_bool senv id be).
Proof.
  intros iw cfg ctx renv0 renv renv' mem0 mem senv id be bv Hm Hbf He.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Hbf) as Hext.
  pose proof (bind_fresh_lookup _ _ _ _ Hbf) as Hlu.
  constructor; cbn [se_bind_idx se_bind_float se_bind_bool se_bind_i32 se_params se_bufs se_idx se_float se_bool se_i32 se_stores];
    try exact (sem_bufs_eq _ _ _ _ _ _ _ _ Hm);
    try exact (sem_params_typed _ _ _ _ _ _ _ _ Hm);
    try exact (sem_stores_match _ _ _ _ _ _ _ _ Hm).
  - intros k v Hk; apply Hext; apply (sem_env_ext _ _ _ _ _ _ _ _ Hm); exact Hk.
  - intros other ie Hfind.
    destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm other ie Hfind) as [z [Hrt [Hr Hwf]]].
    exists z; split; [exact Hrt|split; [apply Hext; exact Hr|exact Hwf]].
  - intros other fe Hfind.
    destruct (sem_float_match _ _ _ _ _ _ _ _ Hm other fe Hfind) as [f [r [He' [Hr Hv]]]].
    exists f, r; split; [exact He'|split; [apply Hext; exact Hr|exact Hv]].
  - intros other be' Hfind; unfold se_lookup_bool in Hfind; cbn [se_bind_bool se_bool] in Hfind.
    destruct (Nat.eq_dec other id) as [->|Hneq].
    + rewrite env_find_cons_eq in Hfind; injection Hfind as <-; exists bv; auto.
    + rewrite env_find_cons_neq in Hfind by exact Hneq.
      destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm other be' Hfind) as [b [He' Hr]].
      exists b; split; [exact He'|apply Hext; exact Hr].
  - intros other i32e Hfind.
    destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm other i32e Hfind) as [b [He' [Hr Hv]]].
    exists b; split; [exact He'|split; [apply Hext; exact Hr|exact Hv]].
Qed.

Local Lemma sym_env_matches_step_i32 : forall iw cfg ctx renv0 renv renv' mem0 mem senv id i32e bits,
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  bind_fresh renv id (ScalarBinding (Bits (Integer W32) bits)) = Returned renv' ->
  eval_i32_bit_expr (se_params senv) iw cfg ctx renv0 mem0 i32e = Some bits ->
  value_well_formed iw (Bits (Integer W32) bits) ->
  sym_env_matches iw cfg ctx renv0 renv' mem0 mem (se_bind_i32 senv id i32e).
Proof.
  intros iw cfg ctx renv0 renv renv' mem0 mem senv id i32e bits Hm Hbf He Hwf.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Hbf) as Hext.
  pose proof (bind_fresh_lookup _ _ _ _ Hbf) as Hlu.
  constructor; cbn [se_bind_idx se_bind_float se_bind_bool se_bind_i32 se_params se_bufs se_idx se_float se_bool se_i32 se_stores];
    try exact (sem_bufs_eq _ _ _ _ _ _ _ _ Hm);
    try exact (sem_params_typed _ _ _ _ _ _ _ _ Hm);
    try exact (sem_stores_match _ _ _ _ _ _ _ _ Hm).
  - intros k v Hk; apply Hext; apply (sem_env_ext _ _ _ _ _ _ _ _ Hm); exact Hk.
  - intros other ie Hfind.
    destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm other ie Hfind) as [z [Hrt [Hr Hwf']]].
    exists z; split; [exact Hrt|split; [apply Hext; exact Hr|exact Hwf']].
  - intros other fe Hfind.
    destruct (sem_float_match _ _ _ _ _ _ _ _ Hm other fe Hfind) as [f [r [He' [Hr Hv]]]].
    exists f, r; split; [exact He'|split; [apply Hext; exact Hr|exact Hv]].
  - intros other be Hfind.
    destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm other be Hfind) as [b [He' Hr]].
    exists b; split; [exact He'|apply Hext; exact Hr].
  - intros other i32e' Hfind; cbn [se_i32] in Hfind.
    destruct (Nat.eq_dec other id) as [->|Hneq].
    + rewrite env_find_cons_eq in Hfind; injection Hfind as <-; exists bits; auto.
    + rewrite env_find_cons_neq in Hfind by exact Hneq.
      destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm other i32e' Hfind) as [b [He' [Hr Hv]]].
      exists b; split; [exact He'|split; [apply Hext; exact Hr|exact Hv]].
Qed.

Local Lemma make_bits_w1_bool : forall iw (b : bool),
  make_bits iw (Integer W1) (if b then 1 else 0) = Bits (Integer W1) (if b then 1 else 0).
Proof. intros iw []; destruct iw; reflexivity. Qed.

Local Lemma step_scalar_instr_sound : forall iw cfg ctx renv0 renv mem0 mem senv id op ops senv' args v renv',
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  step_scalar_instr senv id op ops = Some senv' ->
  lookup_scalars renv ops = Returned args ->
  eval_scalar iw op args = Returned v ->
  bind_fresh renv id (ScalarBinding v) = Returned renv' ->
  sym_env_matches iw cfg ctx renv0 renv' mem0 mem senv'.
Proof.
  intros iw cfg ctx renv0 renv mem0 mem senv id op ops senv' args v renv' Hm Hstep Hargs Heval Hbf.
  unfold eval_scalar in Heval.
  destruct (validate_scalar_operation iw op) eqn:Hvop; [|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands op) args) eqn:Hvargs; [|discriminate].
  destruct (eval_scalar_payload iw op args) as [pay|r| |r|r] eqn:Hpay; cbn [floating_raw_outcome bind_execution] in Heval; try discriminate.
  injection Heval as <-.
  unfold step_scalar_instr in Hstep.
  destruct (scalar_instruction op) as [z|bop|pred|cop| |uname] eqn:Einst;
    destruct (scalar_result op) as [[| | | |]|] eqn:Eres;
    destruct ops as [|a [|b [|c rest]]]; try discriminate;
    try (destruct bop; discriminate);
    unfold eval_scalar_payload in Hpay; rewrite Einst in Hpay.
  - (* Constant z, Integer W32, [] *)
    injection Hstep as <-. cbn in Hargs; injection Hargs as <-.
    cbn in Hpay; injection Hpay as <-.
    unfold pack_scalar, make_bits in Hbf.
    eapply sym_env_matches_step_i32; [exact Hm|exact Hbf|reflexivity|apply normalize_bits_range].
  - (* Constant z, Index, [] *)
    destruct ((0 <=? z) && (z <? scalar_half Index64 Index)); [|discriminate].
    injection Hstep as <-. cbn in Hargs; injection Hargs as <-.
    cbn in Hpay; injection Hpay as <-.
    unfold pack_scalar, make_bits in Hbf.
    eapply sym_env_matches_step_idx; [exact Hm|exact Hbf|reflexivity|apply normalize_bits_range].
  - (* Binary bop, Integer W1, [a; b] *)
    destruct bop; try discriminate.
    + (* And *)
      destruct (se_lookup_bool senv a) as [ea|] eqn:Ea; [|discriminate].
      destruct (se_lookup_bool senv b) as [eb|] eqn:Eb; [|discriminate].
      injection Hstep as <-.
      destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm a ea Ea) as [ba [Hea Hra]].
      destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm b eb Eb) as [bb [Heb Hrb]].
      cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
      cbn [eval_binary_payload payload_of] in Hpay.
      injection Hpay as <-; cbn [pack_scalar] in Hbf.
      assert (Hland : make_bits iw (Integer W1) (Z.land (if ba then 1 else 0) (if bb then 1 else 0)) =
                      Bits (Integer W1) (if ba && bb then 1 else 0)).
      { destruct ba, bb, iw; reflexivity. }
      rewrite Hland in Hbf.
      eapply sym_env_matches_step_bool; [exact Hm|exact Hbf|].
      cbn; rewrite Hea, Heb; reflexivity.
    + (* Or *)
      destruct (se_lookup_bool senv a) as [ea|] eqn:Ea; [|discriminate].
      destruct (se_lookup_bool senv b) as [eb|] eqn:Eb; [|discriminate].
      injection Hstep as <-.
      destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm a ea Ea) as [ba [Hea Hra]].
      destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm b eb Eb) as [bb [Heb Hrb]].
      cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
      cbn [eval_binary_payload payload_of] in Hpay.
      injection Hpay as <-; cbn [pack_scalar] in Hbf.
      assert (Hlor : make_bits iw (Integer W1) (Z.lor (if ba then 1 else 0) (if bb then 1 else 0)) =
                     Bits (Integer W1) (if ba || bb then 1 else 0)).
      { destruct ba, bb, iw; reflexivity. }
      rewrite Hlor in Hbf.
      eapply sym_env_matches_step_bool; [exact Hm|exact Hbf|].
      cbn; rewrite Hea, Heb; reflexivity.
  - (* Binary bop, Integer W32, [a; b] *)
    destruct bop; try discriminate.
    + (* And -> I32AndAbs *)
      destruct (env_find (se_i32 senv) a) as [[ma|efa| |]|] eqn:Ea; try discriminate;
      destruct (env_find (se_i32 senv) b) as [[mb|efb| |]|] eqn:Eb; try discriminate.
      * (* Const, FromFloat *)
        destruct (ma =? fp32_abs_mask) eqn:Em; [|discriminate]; apply Z.eqb_eq in Em; subst ma.
        injection Hstep as <-.
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm a _ Ea) as [ba [Hea [Hra _]]].
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm b _ Eb) as [bb [Heb [Hrb _]]].
        cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
        cbn [eval_binary_payload payload_of] in Hpay; injection Hpay as <-.
        cbn [eval_i32_bit_expr] in Hea, Heb.
        assert (Hba : ba = fp32_abs_mask) by (destruct iw; injection Hea as <-; reflexivity); subst ba.
        destruct (eval_bound_scalar_expr (se_params senv) iw cfg ctx renv0 mem0 efb) as [[fb rb]|] eqn:Efb; try discriminate.
        destruct fb; try discriminate.
        destruct (floating_raw_validb Binary32 rb) eqn:Hvb; [|discriminate].
        injection Heb as Hbb; subst bb.
        pose proof (fp32_land_abs_valid rb (proj1 (floating_raw_validb_spec Binary32 rb) Hvb)) as Hlandv.
        unfold pack_scalar, make_bits in Hbf.
        rewrite (Z.land_comm fp32_abs_mask rb) in Hbf.
        rewrite (normalize_bits_w32_fp32 iw _ Hlandv) in Hbf.
        eapply sym_env_matches_step_i32; [exact Hm|exact Hbf| |].
        -- cbn [eval_i32_bit_expr]; rewrite Efb, Hvb; reflexivity.
        -- change (0 <= Z.land rb fp32_abs_mask < scalar_modulus iw (Integer W32)).
           change (0 <= Z.land rb fp32_abs_mask < 2 ^ 32) in Hlandv; destruct iw; exact Hlandv.
      * (* FromFloat, Const *)
        destruct (mb =? fp32_abs_mask) eqn:Em; [|discriminate]; apply Z.eqb_eq in Em; subst mb.
        injection Hstep as <-.
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm a _ Ea) as [ba [Hea [Hra _]]].
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm b _ Eb) as [bb [Heb [Hrb _]]].
        cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
        cbn [eval_binary_payload payload_of] in Hpay; injection Hpay as <-.
        cbn [eval_i32_bit_expr] in Hea, Heb.
        assert (Hbb : bb = fp32_abs_mask) by (destruct iw; injection Heb as <-; reflexivity); subst bb.
        destruct (eval_bound_scalar_expr (se_params senv) iw cfg ctx renv0 mem0 efa) as [[fa ra]|] eqn:Efa; try discriminate.
        destruct fa; try discriminate.
        destruct (floating_raw_validb Binary32 ra) eqn:Hva; [|discriminate].
        injection Hea as Hba; subst ba.
        pose proof (fp32_land_abs_valid ra (proj1 (floating_raw_validb_spec Binary32 ra) Hva)) as Hlandv.
        unfold pack_scalar, make_bits in Hbf.
        rewrite (normalize_bits_w32_fp32 iw _ Hlandv) in Hbf.
        eapply sym_env_matches_step_i32; [exact Hm|exact Hbf| |].
        -- cbn [eval_i32_bit_expr]; rewrite Efa, Hva; reflexivity.
        -- change (0 <= Z.land ra fp32_abs_mask < scalar_modulus iw (Integer W32)).
           change (0 <= Z.land ra fp32_abs_mask < 2 ^ 32) in Hlandv; destruct iw; exact Hlandv.
    + (* Xor -> I32XorSign *)
      destruct (env_find (se_i32 senv) a) as [[ma|efa| |]|] eqn:Ea; try discriminate;
      destruct (env_find (se_i32 senv) b) as [[mb|efb| |]|] eqn:Eb; try discriminate.
      * (* Const, FromFloat *)
        destruct (ma =? fp32_sign_mask) eqn:Em; [|discriminate]; apply Z.eqb_eq in Em; subst ma.
        injection Hstep as <-.
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm a _ Ea) as [ba [Hea [Hra _]]].
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm b _ Eb) as [bb [Heb [Hrb _]]].
        cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
        cbn [eval_binary_payload payload_of] in Hpay; injection Hpay as <-.
        cbn [eval_i32_bit_expr] in Hea, Heb.
        assert (Hba : ba = fp32_sign_mask) by (destruct iw; injection Hea as <-; reflexivity); subst ba.
        destruct (eval_bound_scalar_expr (se_params senv) iw cfg ctx renv0 mem0 efb) as [[fb rb]|] eqn:Efb; try discriminate.
        destruct fb; try discriminate.
        destruct (floating_raw_validb Binary32 rb) eqn:Hvb; [|discriminate].
        injection Heb as Hbb; subst bb.
        pose proof (fp32_lxor_sign_valid rb (proj1 (floating_raw_validb_spec Binary32 rb) Hvb)) as Hxorv.
        unfold pack_scalar, make_bits in Hbf.
        rewrite Z.lxor_comm, (normalize_bits_w32_fp32 iw _ Hxorv) in Hbf.
        eapply sym_env_matches_step_i32; [exact Hm|exact Hbf| |].
        -- cbn [eval_i32_bit_expr]; rewrite Efb, Hvb; reflexivity.
        -- change (0 <= Z.lxor rb fp32_sign_mask < scalar_modulus iw (Integer W32)).
           change (0 <= Z.lxor rb fp32_sign_mask < 2 ^ 32) in Hxorv; destruct iw; exact Hxorv.
      * (* FromFloat, Const *)
        destruct (mb =? fp32_sign_mask) eqn:Em; [|discriminate]; apply Z.eqb_eq in Em; subst mb.
        injection Hstep as <-.
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm a _ Ea) as [ba [Hea [Hra _]]].
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm b _ Eb) as [bb [Heb [Hrb _]]].
        cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
        cbn [eval_binary_payload payload_of] in Hpay; injection Hpay as <-.
        cbn [eval_i32_bit_expr] in Hea, Heb.
        assert (Hbb : bb = fp32_sign_mask) by (destruct iw; injection Heb as <-; reflexivity); subst bb.
        destruct (eval_bound_scalar_expr (se_params senv) iw cfg ctx renv0 mem0 efa) as [[fa ra]|] eqn:Efa; try discriminate.
        destruct fa; try discriminate.
        destruct (floating_raw_validb Binary32 ra) eqn:Hva; [|discriminate].
        injection Hea as Hba; subst ba.
        pose proof (fp32_lxor_sign_valid ra (proj1 (floating_raw_validb_spec Binary32 ra) Hva)) as Hxorv.
        unfold pack_scalar, make_bits in Hbf.
        rewrite (normalize_bits_w32_fp32 iw _ Hxorv) in Hbf.
        eapply sym_env_matches_step_i32; [exact Hm|exact Hbf| |].
        -- cbn [eval_i32_bit_expr]; rewrite Efa, Hva; reflexivity.
        -- change (0 <= Z.lxor ra fp32_sign_mask < scalar_modulus iw (Integer W32)).
           change (0 <= Z.lxor ra fp32_sign_mask < 2 ^ 32) in Hxorv; destruct iw; exact Hxorv.
  - (* Binary bop, Index, [a; b] *)
    destruct bop; try discriminate.
    + (* Add *)
      destruct (se_lookup_idx senv a) as [ea|] eqn:Ea; [|discriminate].
      destruct (se_lookup_idx senv b) as [eb|] eqn:Eb; [|discriminate].
      injection Hstep as <-.
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm a ea Ea) as [za [Hea [Hra _]]].
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm b eb Eb) as [zb [Heb [Hrb _]]].
      cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
      cbn [eval_binary_payload payload_of] in Hpay; injection Hpay as <-.
      unfold pack_scalar, make_bits in Hbf.
      eapply sym_env_matches_step_idx; [exact Hm|exact Hbf| |apply normalize_bits_range].
      cbn; rewrite Hea, Heb; reflexivity.
    + (* Sub *)
      destruct (se_lookup_idx senv a) as [ea|] eqn:Ea; [|discriminate].
      destruct (se_lookup_idx senv b) as [eb|] eqn:Eb; [|discriminate].
      injection Hstep as <-.
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm a ea Ea) as [za [Hea [Hra _]]].
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm b eb Eb) as [zb [Heb [Hrb _]]].
      cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
      cbn [eval_binary_payload payload_of] in Hpay; injection Hpay as <-.
      unfold pack_scalar, make_bits in Hbf.
      eapply sym_env_matches_step_idx; [exact Hm|exact Hbf| |apply normalize_bits_range].
      cbn; rewrite Hea, Heb; reflexivity.
    + (* Mul *)
      destruct (se_lookup_idx senv a) as [ea|] eqn:Ea; [|discriminate].
      destruct (se_lookup_idx senv b) as [eb|] eqn:Eb; [|discriminate].
      injection Hstep as <-.
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm a ea Ea) as [za [Hea [Hra _]]].
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm b eb Eb) as [zb [Heb [Hrb _]]].
      cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
      cbn [eval_binary_payload payload_of] in Hpay; injection Hpay as <-.
      unfold pack_scalar, make_bits in Hbf.
      eapply sym_env_matches_step_idx; [exact Hm|exact Hbf| |apply normalize_bits_range].
      cbn; rewrite Hea, Heb; reflexivity.
    + (* DivU *)
      destruct (se_lookup_idx senv a) as [ea|] eqn:Ea; [|discriminate].
      destruct (se_lookup_const_idx senv b) as [d|] eqn:Eb; [|discriminate].
      destruct (0 <? d); [|discriminate]; injection Hstep as <-.
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm a ea Ea) as [za [Hea [Hra _]]].
      pose proof (sym_env_matches_lookup_const_idx _ _ _ _ _ _ _ _ _ _ Hm Eb) as Hrb.
      cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
      cbn [eval_binary_payload payload_of] in Hpay.
      destruct (normalize_bits iw Index d =? 0) eqn:Ez; [discriminate|].
      injection Hpay as <-; unfold pack_scalar, make_bits in Hbf.
      eapply sym_env_matches_step_idx; [exact Hm|exact Hbf| |apply normalize_bits_range].
      cbn; rewrite Ez, Hea; reflexivity.
    + (* RemU *)
      destruct (se_lookup_idx senv a) as [ea|] eqn:Ea; [|discriminate].
      destruct (se_lookup_const_idx senv b) as [d|] eqn:Eb; [|discriminate].
      destruct (0 <? d); [|discriminate]; injection Hstep as <-.
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm a ea Ea) as [za [Hea [Hra _]]].
      pose proof (sym_env_matches_lookup_const_idx _ _ _ _ _ _ _ _ _ _ Hm Eb) as Hrb.
      cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
      cbn [eval_binary_payload payload_of] in Hpay.
      destruct (normalize_bits iw Index d =? 0) eqn:Ez; [discriminate|].
      injection Hpay as <-; unfold pack_scalar, make_bits in Hbf.
      eapply sym_env_matches_step_idx; [exact Hm|exact Hbf| |apply normalize_bits_range].
      cbn; rewrite Ez, Hea; reflexivity.
  - (* Compare pred, Integer W1, [a; b] *)
    destruct (se_lookup_idx senv a) as [ea|] eqn:Ea; [|discriminate].
    destruct (se_lookup_idx senv b) as [eb|] eqn:Eb; [|discriminate].
    injection Hstep as <-.
    destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm a ea Ea) as [za [Hea [Hra _]]].
    destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm b eb Eb) as [zb [Heb [Hrb _]]].
    cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_compare_payload payload_of value_type] in Hpay; injection Hpay as <-.
    cbn [pack_scalar] in Hbf; rewrite make_bits_w1_bool in Hbf.
    eapply sym_env_matches_step_bool; [exact Hm|exact Hbf|].
    cbn; rewrite Hea, Heb; reflexivity.
Qed.

Local Lemma step_float_instr_sound : forall iw cfg ctx renv0 renv mem0 mem senv id op ops senv' args v renv',
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  step_float_instr senv id op ops = Some senv' ->
  lookup_bindings renv ops = Returned args ->
  eval_floating_in (config_hardware cfg) iw op args = Returned v ->
  bind_fresh renv id v = Returned renv' ->
  sym_env_matches iw cfg ctx renv0 renv' mem0 mem senv'.
Proof.
  intros iw cfg ctx renv0 renv mem0 mem senv id op ops senv' args v renv' Hm Hstep Hargs Heval Hbf.
  pose proof (eval_floating_in_checked (config_hardware cfg) iw op args v Heval) as [Hop [Hta Htr]].
  unfold step_float_instr in Hstep.
  destruct op as [fmt raw | fmt mode bop | fmt mode uop | fmt mode | fmt pred | | mode | | | fmt | to_f fmt | sal | sbal | | hal | hbal | src dst mode sat];
    destruct ops as [|a [|b [|c [|d rest]]]]; try discriminate;
    try (destruct mode; discriminate);
    try (destruct mode, bop; discriminate);
    try (destruct mode, uop; discriminate);
    try (destruct to_f, fmt; discriminate).
  - (* FloatConstant fmt raw *)
    injection Hstep as <-. cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [eval_floating_payload bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    apply Bool.andb_true_iff in Echk as [Hvalid _]; cbn in Hvalid.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |apply floating_raw_validb_spec; exact Hvalid].
    cbn; rewrite Hvalid; reflexivity.
  - (* FloatBinary fmt mode bop, [a; b] *)
    destruct mode; try discriminate.
    destruct bop;
      (destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate]);
      (destruct (se_lookup_float senv b) as [eb|] eqn:Eb; [|discriminate]);
      injection Hstep as <-;
      destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]];
      destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Eb) as [fb [rb [Heb [Hrb Hvb]]]];
      cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-;
      cbn [eval_floating_in] in Heval; unfold eval_floating in Heval;
      (destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate]);
      cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
           runtime_binding_check floating_value_format floating_value_validb] in Echk;
      repeat rewrite Bool.andb_true_iff in Echk;
      destruct Echk as [[Hfa _] [[Hfb _] _]];
      apply floating_format_eqb_spec in Hfa, Hfb; subst fa fb;
      cbn [eval_floating_payload floating_raw_outcome] in Heval;
      (destruct (floating_compute_binary fmt NearestEven _ ra rb) as [res|] eqn:Eres; [|discriminate]);
      cbn [floating_raw_outcome bind_execution] in Heval;
      (destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate]);
      injection Heval as <-;
      cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er;
      apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres;
      (eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres]);
      cbn; rewrite Hea, Heb, (proj2 (floating_format_eqb_spec fmt fmt) eq_refl);
      cbn [eval_bound_binary_rt]; rewrite Eres; reflexivity.
  - (* FloatUnary fmt mode uop, [a] *)
    destruct mode; try discriminate; destruct uop.
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate]; injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    cbn in Hargs; rewrite Hra in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] _].
    apply floating_format_eqb_spec in Hfa; subst fa.
    cbn [eval_floating_payload floating_raw_outcome] in Heval.
    destruct (floating_compute_unary fmt NearestEven ComputeSqrt ra) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er.
    apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres].
    cbn; rewrite Hea; cbn [eval_bound_unary_rt]; rewrite Eres; reflexivity.
  - (* FloatFMA fmt mode, [a; b; c] *)
    destruct mode; try discriminate.
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate].
    destruct (se_lookup_float senv b) as [eb|] eqn:Eb; [|discriminate].
    destruct (se_lookup_float senv c) as [ec|] eqn:Ec; [|discriminate].
    injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Eb) as [fb [rb [Heb [Hrb Hvb]]]].
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ec) as [fc [rc [Hec [Hrc Hvc]]]].
    cbn in Hargs; rewrite Hra, Hrb, Hrc in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands repeat runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] [[Hfb _] [[Hfc _] _]]].
    apply floating_format_eqb_spec in Hfa, Hfb, Hfc; subst fa fb fc.
    cbn [eval_floating_payload floating_raw_outcome] in Heval.
    destruct (floating_compute_fma fmt NearestEven ra rb rc) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er.
    apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres].
    cbn; rewrite Hea, Heb, Hec, (proj2 (floating_format_eqb_spec fmt fmt) eq_refl), Eres; reflexivity.
  - (* FloatCompare fmt pred, [a; b] *)
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate].
    destruct (se_lookup_float senv b) as [eb|] eqn:Eb; [|discriminate].
    injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Eb) as [fb [rb [Heb [Hrb Hvb]]]].
    cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] [[Hfb _] _]].
    apply floating_format_eqb_spec in Hfa, Hfb; subst fa fb.
    cbn [eval_floating_payload] in Heval.
    destruct (floating_compute_compare fmt pred ra rb) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-; rewrite make_bits_w1_bool in Hbf.
    eapply sym_env_matches_step_bool; [exact Hm|exact Hbf|].
    cbn; rewrite Hea, Heb, (proj2 (floating_format_eqb_spec fmt fmt) eq_refl), Eres; reflexivity.
  - (* FloatExtend, [a] *)
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate]; injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    cbn in Hargs; rewrite Hra in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] _].
    apply floating_format_eqb_spec in Hfa; subst fa.
    cbn [eval_floating_payload floating_raw_outcome] in Heval.
    destruct (floating_compute_format_sat Binary16 Binary32 NearestEven false ra) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er.
    apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres].
    cbn; rewrite Hea, Eres; reflexivity.
  - (* FloatTruncate NearestEven, [a] *)
    destruct mode; try discriminate.
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate]; injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    cbn in Hargs; rewrite Hra in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] _].
    apply floating_format_eqb_spec in Hfa; subst fa.
    cbn [eval_floating_payload floating_raw_outcome] in Heval.
    destruct (floating_compute_format_sat Binary32 Binary16 NearestEven false ra) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er.
    apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres].
    cbn; rewrite Hea, Eres; reflexivity.
  - (* FloatSelect fmt, [a; b; c] *)
    destruct (se_lookup_bool senv a) as [ek|] eqn:Ek; [|discriminate].
    destruct (se_lookup_float senv b) as [ey|] eqn:Ey; [|discriminate].
    destruct (se_lookup_float senv c) as [en|] eqn:En; [|discriminate].
    injection Hstep as <-.
    destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm a ek Ek) as [bk [Hek Hrk]].
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ey) as [fy [ry [Hey [Hry Hvy]]]].
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm En) as [fn_ [rn [Hen [Hrn Hvn]]]].
    cbn in Hargs; rewrite Hrk, Hry, Hrn in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [_ [[Hfy _] [[Hfn _] _]]].
    apply floating_format_eqb_spec in Hfy, Hfn; subst fy fn_.
    cbn [eval_floating_payload bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    destruct bk; cbn in Hbf.
    + eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvy].
      cbn; rewrite Hek, Hey, Hen, (proj2 (floating_format_eqb_spec fmt fmt) eq_refl); reflexivity.
    + eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvn].
      cbn; rewrite Hek, Hey, Hen, (proj2 (floating_format_eqb_spec fmt fmt) eq_refl); reflexivity.
  - (* FloatBitcast to_f fmt, [a] *)
    destruct to_f, fmt; try discriminate.
    + (* true, Binary32 *)
      destruct (env_find (se_i32 senv) a) as [[| |ef|ef]|] eqn:Ea; try discriminate.
      * (* I32XorSign ef -> UnaryNeg ef *)
        injection Hstep as <-.
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm a _ Ea) as [bits [Hea [Hra Hwfa]]].
        cbn in Hea.
        destruct (eval_bound_scalar_expr (se_params senv) iw cfg ctx renv0 mem0 ef) as [[ff rf]|] eqn:Eef; try discriminate.
        destruct ff; try discriminate.
        destruct (floating_raw_validb Binary32 rf) eqn:Hvf; [|discriminate].
        injection Hea as <-.
        cbn in Hargs; rewrite Hra in Hargs; cbn in Hargs; injection Hargs as <-.
        cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
        destruct (floating_operation_check _ && runtime_arguments_check _ _ _); [|discriminate].
        cbn [eval_floating_payload floating_bitcast_from_integer bind_execution] in Heval.
        destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
        injection Heval as <-.
        pose proof (fp32_lxor_sign_valid rf (proj1 (floating_raw_validb_spec Binary32 rf) Hvf)) as Hxv.
        eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hxv].
        cbn; rewrite Eef; cbn [eval_bound_unary_rt]; rewrite Hvf; reflexivity.
      * (* I32AndAbs ef -> UnaryAbs ef *)
        injection Hstep as <-.
        destruct (sem_i32_match _ _ _ _ _ _ _ _ Hm a _ Ea) as [bits [Hea [Hra Hwfa]]].
        cbn in Hea.
        destruct (eval_bound_scalar_expr (se_params senv) iw cfg ctx renv0 mem0 ef) as [[ff rf]|] eqn:Eef; try discriminate.
        destruct ff; try discriminate.
        destruct (floating_raw_validb Binary32 rf) eqn:Hvf; [|discriminate].
        injection Hea as <-.
        cbn in Hargs; rewrite Hra in Hargs; cbn in Hargs; injection Hargs as <-.
        cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
        destruct (floating_operation_check _ && runtime_arguments_check _ _ _); [|discriminate].
        cbn [eval_floating_payload floating_bitcast_from_integer bind_execution] in Heval.
        destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
        injection Heval as <-.
        pose proof (fp32_land_abs_valid rf (proj1 (floating_raw_validb_spec Binary32 rf) Hvf)) as Hav.
        eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hav].
        cbn; rewrite Eef; cbn [eval_bound_unary_rt]; rewrite Hvf; reflexivity.
    + (* false, Binary32 *)
      destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate]; injection Hstep as <-.
      destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
      cbn in Hargs; rewrite Hra in Hargs; cbn in Hargs; injection Hargs as <-.
      cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
      destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
      cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
           runtime_binding_check floating_value_format floating_value_validb] in Echk.
      repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] _].
      apply floating_format_eqb_spec in Hfa; subst fa.
      cbn [eval_floating_payload floating_bitcast_to_integer floating_bitcast_width bind_execution] in Heval.
      destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
      injection Heval as <-.
      eapply sym_env_matches_step_i32; [exact Hm|exact Hbf| |].
      * cbn; rewrite Hea, (proj2 (floating_raw_validb_spec Binary32 ra) Hva); reflexivity.
      * change (0 <= ra < scalar_modulus iw (Integer W32)).
        change (0 <= ra < 2 ^ 32) in Hva; destruct iw; exact Hva.
  - (* FloatSoftwareUnary sal, [a] *)
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate]; injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    cbn in Hargs; rewrite Hra in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] _].
    apply floating_format_eqb_spec in Hfa; subst fa.
    cbn [eval_floating_payload floating_raw_outcome] in Heval.
    destruct (floating_software_compute sal ra) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er.
    apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres].
    cbn; rewrite Hea, Eres; reflexivity.
  - (* FloatSoftwareBinary sbal, [a; b] *)
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate].
    destruct (se_lookup_float senv b) as [eb|] eqn:Eb; [|discriminate].
    injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Eb) as [fb [rb [Heb [Hrb Hvb]]]].
    cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] [[Hfb _] _]].
    apply floating_format_eqb_spec in Hfa, Hfb; subst fa fb.
    cbn [eval_floating_payload floating_raw_outcome] in Heval.
    destruct (floating_software_binary_compute sbal ra rb) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er.
    apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres].
    cbn; rewrite Hea, Heb, Eres; reflexivity.
  - (* FloatHardwareUnary hal, [a] *)
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate]; injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    cbn in Hargs; rewrite Hra in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating_hardware in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] _].
    apply floating_format_eqb_spec in Hfa; subst fa.
    cbn [eval_floating_hardware_payload floating_raw_outcome] in Heval.
    destruct (floating_hardware_compute (config_hardware cfg) hal ra) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er.
    apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres].
    cbn; rewrite Hea, Eres; reflexivity.
  - (* FloatHardwareBinary hbal, [a; b] *)
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate].
    destruct (se_lookup_float senv b) as [eb|] eqn:Eb; [|discriminate].
    injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Eb) as [fb [rb [Heb [Hrb Hvb]]]].
    cbn in Hargs; rewrite Hra, Hrb in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating_hardware in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] [[Hfb _] _]].
    apply floating_format_eqb_spec in Hfa, Hfb; subst fa fb.
    cbn [eval_floating_hardware_payload floating_raw_outcome] in Heval.
    destruct (floating_hardware_binary_compute (config_hardware cfg) hbal ra rb) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er.
    apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres].
    cbn; rewrite Hea, Heb, Eres; reflexivity.
  - (* FloatConvert src dst NearestEven sat, [a] *)
    destruct mode; try discriminate.
    destruct (se_lookup_float senv a) as [ea|] eqn:Ea; [|discriminate]; injection Hstep as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Ea) as [fa [ra [Hea [Hra Hva]]]].
    cbn in Hargs; rewrite Hra in Hargs; cbn in Hargs; injection Hargs as <-.
    cbn [eval_floating_in] in Heval; unfold eval_floating in Heval.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    cbn [andb floating_operation_check floating_operation_operands runtime_arguments_check
         runtime_binding_check floating_value_format floating_value_validb] in Echk.
    repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[Hfa _] _].
    apply floating_format_eqb_spec in Hfa; subst fa.
    cbn [eval_floating_payload floating_raw_outcome] in Heval.
    destruct (floating_compute_format_sat src dst NearestEven sat ra) as [res|] eqn:Eres; [|discriminate].
    cbn [floating_raw_outcome bind_execution] in Heval.
    destruct (runtime_binding_check _ _ _) eqn:Er; [|discriminate].
    injection Heval as <-.
    cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb] in Er.
    apply Bool.andb_true_iff in Er as [_ Hvres]; apply floating_raw_validb_spec in Hvres.
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hvres].
    cbn; rewrite Hea, (proj2 (floating_format_eqb_spec src src) eq_refl), Eres; reflexivity.
Qed.

(** Single-instruction soundness: stepping one straight-line instruction with
    [step_straight_instr] and [eval_instruction_in_context] preserves
    [sym_env_matches]. *)
Theorem step_straight_instr_sound :
  forall allow_stores iw cfg context fuel run renv0 renv mem0 mem senv instr senv' renv' mem',
    sym_env_matches iw cfg (execution_access_context context) renv0 renv mem0 mem senv ->
    step_straight_instr allow_stores senv instr = Some senv' ->
    eval_instruction_in_context iw cfg context fuel run instr renv mem = Returned (renv', mem') ->
    (forall id view idxs pbi,
       instr = LoadInstruction id view idxs ->
       lookup_param_buf_by_ssa (se_bufs senv) view = Some pbi ->
       sym_stores_disjoint_from_load (se_params senv) renv0 (se_stores senv) (pbi_pos pbi)) ->
    sym_env_matches iw cfg (execution_access_context context) renv0 renv' mem0 mem' senv' /\
    (allow_stores = false -> mem' = mem /\ se_stores senv' = se_stores senv).
Proof.
  intros allow_stores iw cfg context fuel run renv0 renv mem0 mem senv instr senv' renv' mem'
    Hm Hstep Heval Hdisj.
  unfold eval_instruction_in_context in Heval.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [floating_raw_outcome bind_execution] in Heval; try discriminate.
  destruct instr as [id op ops | id view idxs | view val_id idxs | | | | | | | | id op ops |];
    cbn [step_straight_instr] in Hstep; try discriminate.
  - (* ScalarInstruction *)
    destruct (lookup_scalars renv ops) as [args|r| |r|r] eqn:Hargs; cbn [bind_execution] in Heval; try discriminate.
    destruct (eval_scalar iw op args) as [v|r| |r|r] eqn:Hv; cbn [bind_execution] in Heval; try discriminate.
    destruct (bind_fresh renv id (ScalarBinding v)) as [next|r| |r|r] eqn:Hbf; cbn [bind_execution] in Heval; try discriminate.
    injection Heval as <- <-.
    split.
    + eapply step_scalar_instr_sound; eassumption.
    + intros _; split; [reflexivity|].
      unfold step_scalar_instr in Hstep.
      destruct (scalar_instruction op), (scalar_result op) as [[| | | |]|], ops as [|a [|b [|c rest]]];
        try discriminate;
        repeat match goal with
        | H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate
        | H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate
        end;
        injection Hstep as <-; reflexivity.
  - (* LoadInstruction *)
    destruct idxs as [|idx_id [|? ?]]; try discriminate.
    destruct (lookup_param_buf_by_ssa (se_bufs senv) view) as [pbi|] eqn:Epbi; [|discriminate].
    destruct (se_lookup_idx senv idx_id) as [eidx|] eqn:Eidx; [|discriminate].
    injection Hstep as <-.
    destruct (lookup_runtime_view renv view) as [vb|r| |r|r] eqn:Hview; cbn [bind_execution] in Heval; try discriminate.
    destruct (lookup_scalars renv [idx_id]) as [sargs|r| |r|r] eqn:Hargs; cbn [bind_execution] in Heval; try discriminate.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) mem vb sargs)
      as [lv|r| |r|r] eqn:Hload; cbn [bind_execution] in Heval; try discriminate.
    destruct (bind_fresh renv id lv) as [next|r| |r|r] eqn:Hbf; cbn [bind_execution] in Heval; try discriminate.
    injection Heval as <- <-.
    rewrite (sem_bufs_eq _ _ _ _ _ _ _ _ Hm) in Epbi.
    destruct (lookup_param_buf_by_ssa_sound _ _ _ Epbi) as [Hsid [Hext [cs Hnth]]].
    destruct (sem_params_typed _ _ _ _ _ _ _ _ Hm (pbi_pos pbi) view
                (FloatingMemrefType (pbi_format pbi) cs) Hnth) as [pv [Hpv0 [Hpvchk _]]].
    destruct pv as [| | |pfmt desc]; cbn [runtime_binding_check] in Hpvchk; try discriminate.
    repeat rewrite Bool.andb_true_iff in Hpvchk; destruct Hpvchk as [[Hfeq _] _].
    apply floating_format_eqb_spec in Hfeq; subst pfmt.
    pose proof (sem_env_ext _ _ _ _ _ _ _ _ Hm view _ Hpv0) as Hpv.
    unfold lookup_runtime_view in Hview; rewrite Hpv in Hview; injection Hview as <-.
    destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm idx_id eidx Eidx) as [idx_z [Heidx [Hri Hwfi]]].
    cbn in Hargs; rewrite Hri in Hargs; cbn in Hargs; injection Hargs as <-.
    destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ Hload) as [raw [-> [Hraw _]]].
    assert (Hmem_eq : mem (view_allocation desc) = mem0 (view_allocation desc)).
    { eapply eval_sym_stores_frame_other; [exact (sem_stores_match _ _ _ _ _ _ _ _ Hm)|].
      intros st sid_w fmt_w cs_w desc_w Hin Enth_w Er_w.
      assert (Epbi' : lookup_param_buf_by_ssa (se_bufs senv) view = Some pbi)
        by (rewrite (sem_bufs_eq _ _ _ _ _ _ _ _ Hm); exact Epbi).
      eapply (Hdisj id view [idx_id] pbi eq_refl Epbi'
                st view (pbi_format pbi) cs desc sid_w fmt_w cs_w desc_w); eassumption. }
    rewrite (eval_runtime_memref_load_mem_agree iw cfg (execution_access_context context)
               mem mem0 (pbi_format pbi) desc [Bits Index idx_z] Hmem_eq) in Hload.
    split; [|intros _; split; reflexivity].
    eapply sym_env_matches_step_float; [exact Hm|exact Hbf| |exact Hraw].
    cbn; rewrite Hnth, Heidx, (proj2 (floating_format_eqb_spec _ _) eq_refl), Hpv0,
      (proj2 (floating_format_eqb_spec _ _) eq_refl), Hload,
      (proj2 (floating_format_eqb_spec _ _) eq_refl),
      (proj2 (floating_raw_validb_spec _ _) Hraw); reflexivity.
  - (* StoreInstruction *)
    destruct idxs as [|idx_id [|? ?]]; try discriminate.
    destruct allow_stores; [|discriminate].
    destruct (lookup_param_buf_by_ssa (se_bufs senv) view) as [pbi|] eqn:Epbi; [|discriminate].
    destruct (se_lookup_idx senv idx_id) as [eidx|] eqn:Eidx; [|discriminate].
    destruct (se_lookup_float senv val_id) as [eval_e|] eqn:Eval; [|discriminate].
    injection Hstep as <-.
    destruct (lookup_runtime_view renv view) as [vb|r| |r|r] eqn:Hview; cbn [bind_execution] in Heval; try discriminate.
    destruct (lookup_binding renv val_id) as [sv|r| |r|r] eqn:Hval; cbn [bind_execution] in Heval; try discriminate.
    destruct (lookup_scalars renv [idx_id]) as [sargs|r| |r|r] eqn:Hargs; cbn [bind_execution] in Heval; try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) mem vb sargs sv)
      as [m1|r| |r|r] eqn:Hst; cbn [bind_execution] in Heval; try discriminate.
    injection Heval as <- <-.
    rewrite (sem_bufs_eq _ _ _ _ _ _ _ _ Hm) in Epbi.
    destruct (lookup_param_buf_by_ssa_sound _ _ _ Epbi) as [Hsid [Hext [cs Hnth]]].
    destruct (sem_params_typed _ _ _ _ _ _ _ _ Hm (pbi_pos pbi) view
                (FloatingMemrefType (pbi_format pbi) cs) Hnth) as [pv [Hpv0 [Hpvchk _]]].
    destruct pv as [| | |pfmt desc]; cbn [runtime_binding_check] in Hpvchk; try discriminate.
    repeat rewrite Bool.andb_true_iff in Hpvchk; destruct Hpvchk as [[Hfeq _] _].
    apply floating_format_eqb_spec in Hfeq; subst pfmt.
    pose proof (sem_env_ext _ _ _ _ _ _ _ _ Hm view _ Hpv0) as Hpv.
    unfold lookup_runtime_view in Hview; rewrite Hpv in Hview; injection Hview as <-.
    destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm idx_id eidx Eidx) as [idx_z [Heidx [Hri _]]].
    cbn in Hargs; rewrite Hri in Hargs; cbn in Hargs; injection Hargs as <-.
    destruct (sym_env_matches_lookup_float _ _ _ _ _ _ _ _ _ _ Hm Eval) as [vfmt [vraw [Hev [Hrv Hvv]]]].
    unfold lookup_binding in Hval; rewrite Hrv in Hval; injection Hval as <-.
    assert (Hvfmt : vfmt = pbi_format pbi).
    { rewrite runtime_store_erasure_equation in Hst.
      cbn [runtime_view_check runtime_view_layout runtime_store_value] in Hst.
      destruct (typed_view_check _); [|discriminate].
      destruct (floating_format_eqb vfmt (pbi_format pbi) && floating_raw_validb vfmt vraw) eqn:Efv;
        [|discriminate].
      apply Bool.andb_true_iff in Efv as [Hfv _]; apply floating_format_eqb_spec in Hfv; exact Hfv. }
    subst vfmt.
    split; [|discriminate].
    constructor; cbn [se_add_store se_params se_bufs se_idx se_float se_bool se_i32 se_stores];
      try exact (sem_bufs_eq _ _ _ _ _ _ _ _ Hm);
      try exact (sem_params_typed _ _ _ _ _ _ _ _ Hm);
      try exact (sem_env_ext _ _ _ _ _ _ _ _ Hm);
      try exact (sem_idx_match _ _ _ _ _ _ _ _ Hm);
      try exact (sem_float_match _ _ _ _ _ _ _ _ Hm);
      try exact (sem_bool_match _ _ _ _ _ _ _ _ Hm);
      try exact (sem_i32_match _ _ _ _ _ _ _ _ Hm).
    rewrite eval_sym_stores_app, (sem_stores_match _ _ _ _ _ _ _ _ Hm); cbn [bind_execution eval_sym_stores].
    unfold eval_sym_store; cbn [ss_buf_pos ss_buf_fmt ss_idx ss_val].
    rewrite Hnth, (proj2 (floating_format_eqb_spec _ _) eq_refl), Hpv0, Heidx, Hev,
      (proj2 (floating_format_eqb_spec _ _) eq_refl); cbn [andb].
    rewrite Hst; reflexivity.
  - (* FloatingInstruction *)
    destruct (lookup_bindings renv ops) as [args|r| |r|r] eqn:Hargs; cbn [bind_execution] in Heval; try discriminate.
    destruct (eval_floating_in (config_hardware cfg) iw op args) as [v|r| |r|r] eqn:Hv; cbn [bind_execution] in Heval; try discriminate.
    destruct (bind_fresh renv id v) as [next|r| |r|r] eqn:Hbf; cbn [bind_execution] in Heval; try discriminate.
    injection Heval as <- <-.
    split.
    + eapply step_float_instr_sound; eassumption.
    + intros _; split; [reflexivity|].
      unfold step_float_instr in Hstep.
      destruct op, ops as [|a [|b [|c [|d rest]]]]; try discriminate;
        repeat match goal with
        | H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate
        end;
        injection Hstep as <-; reflexivity.
Qed.

(** No read-after-write aliasing across a straight-line instruction list:
    at every [LoadInstruction], its buffer's allocation is disjoint from every
    buffer position already stored in [written]. Vacuously [True] when all loads
    precede all stores (even for in-place kernels) or when [allow_stores = false]. *)
Fixpoint instrs_no_raw_alias
    (params : list (nat * runtime_type)) (renv0 : runtime_environment)
    (written : list nat) (bufs : list param_buf_info)
    (instrs : list structured_instruction) : Prop :=
  match instrs with
  | [] => True
  | LoadInstruction _ view _ :: rest =>
      (forall pbi,
         lookup_param_buf_by_ssa bufs view = Some pbi ->
         forall wpos sid_r fmt_r cs_r desc_r sid_w fmt_w cs_w desc_w,
           In wpos written ->
           nth_error params (pbi_pos pbi) = Some (sid_r, FloatingMemrefType fmt_r cs_r) ->
           renv0 sid_r = Some (FloatingMemrefBinding fmt_r desc_r) ->
           nth_error params wpos = Some (sid_w, FloatingMemrefType fmt_w cs_w) ->
           renv0 sid_w = Some (FloatingMemrefBinding fmt_w desc_w) ->
           view_allocation desc_r <> view_allocation desc_w) /\
      instrs_no_raw_alias params renv0 written bufs rest
  | StoreInstruction view _ _ :: rest =>
      let written' :=
        match lookup_param_buf_by_ssa bufs view with
        | Some pbi => written ++ [pbi_pos pbi]
        | None => written
        end in
      instrs_no_raw_alias params renv0 written' bufs rest
  | _ :: rest =>
      instrs_no_raw_alias params renv0 written bufs rest
  end.

Local Lemma step_straight_instr_meta : forall allow_stores senv i senv',
  step_straight_instr allow_stores senv i = Some senv' ->
  se_params senv' = se_params senv /\
  se_bufs senv' = se_bufs senv /\
  match i with
  | StoreInstruction view _ _ =>
      match lookup_param_buf_by_ssa (se_bufs senv) view with
      | Some pbi => map ss_buf_pos (se_stores senv') = map ss_buf_pos (se_stores senv) ++ [pbi_pos pbi]
      | None => False
      end
  | _ => se_stores senv' = se_stores senv
  end.
Proof.
  intros allow_stores senv i senv' H.
  destruct i as [id op ops | id view idxs | view val_id idxs | | | | | | | | id op ops |];
    cbn [step_straight_instr] in H; try discriminate.
  - unfold step_scalar_instr in H.
    destruct (scalar_instruction op), (scalar_result op) as [[| | | |]|], ops as [|a [|b [|c rest]]];
      try discriminate;
      repeat match goal with
      | H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate
      | H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate
      end;
      injection H as <-; repeat split; reflexivity.
  - destruct idxs as [|idx_id [|? ?]]; try discriminate.
    destruct (lookup_param_buf_by_ssa (se_bufs senv) view), (se_lookup_idx senv idx_id); try discriminate.
    injection H as <-; repeat split; reflexivity.
  - destruct idxs as [|idx_id [|? ?]]; try discriminate.
    destruct allow_stores; [|discriminate].
    destruct (lookup_param_buf_by_ssa (se_bufs senv) view) as [pbi|]; [|discriminate].
    destruct (se_lookup_idx senv idx_id), (se_lookup_float senv val_id); try discriminate.
    injection H as <-; repeat split; cbn.
    rewrite map_app; reflexivity.
  - unfold step_float_instr in H.
    destruct op, ops as [|a [|b [|c [|d rest]]]]; try discriminate;
      repeat match goal with
      | H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate
      end;
      injection H as <-; repeat split; reflexivity.
Qed.

(** Multi-instruction soundness: running [run_straight_instrs] over a straight-line
    prefix matches [eval_region_in_context] instruction-for-instruction, preserving
    [sym_env_matches] up to the remaining tail region. *)
Theorem run_straight_instrs_sound :
  forall allow_stores instrs tail fuel iw cfg context expected types
         renv0 renv1 mem0 mem1 senv0 senv1 res,
    run_straight_instrs allow_stores senv0 instrs = Some senv1 ->
    sym_env_matches iw cfg (execution_access_context context) renv0 renv1 mem0 mem1 senv0 ->
    instrs_no_raw_alias (se_params senv0) renv0 (map ss_buf_pos (se_stores senv0)) (se_bufs senv0) instrs ->
    eval_region_in_context fuel iw cfg context expected types
      (region_prepend_instrs instrs tail) renv1 mem1 = Returned res ->
    exists fuel' renv2 mem2,
      (fuel' <= fuel)%nat /\
      sym_env_matches iw cfg (execution_access_context context) renv0 renv2 mem0 mem2 senv1 /\
      eval_region_in_context fuel' iw cfg context expected types tail renv2 mem2 = Returned res /\
      (allow_stores = false -> mem2 = mem1 /\ se_stores senv1 = se_stores senv0).
Proof.
  intros allow_stores instrs; induction instrs as [|i rest IH];
    intros tail fuel iw cfg context expected types renv0 renv1 mem0 mem1 senv0 senv1 res
    Hrun Hm Halias Heval; cbn [run_straight_instrs region_prepend_instrs] in *.
  - injection Hrun as <-. exists fuel, renv1, mem1;
      split; [lia|split; [exact Hm|split; [exact Heval|intros _; split; reflexivity]]].
  - destruct (step_straight_instr allow_stores senv0 i) as [senv_mid|] eqn:Hstep; [|discriminate].
    destruct fuel as [|fuel1]; cbn [eval_region_in_context] in Heval.
    + destruct (check_execution_context iw context); discriminate.
    + destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ec;
        cbn [floating_raw_outcome bind_execution] in Heval; try discriminate.
      destruct (eval_instruction_in_context iw cfg context fuel1
                  (eval_region_in_context fuel1 iw cfg context) i renv1 mem1)
        as [[renv_mid mem_mid]|r| |r|r] eqn:Ei; cbn [floating_raw_outcome bind_execution] in Heval; try discriminate.
      pose proof (step_straight_instr_meta allow_stores senv0 i senv_mid Hstep) as [Hp [Hb Hs]].
      assert (Hdisj : forall id view idxs pbi,
                i = LoadInstruction id view idxs ->
                lookup_param_buf_by_ssa (se_bufs senv0) view = Some pbi ->
                sym_stores_disjoint_from_load (se_params senv0) renv0 (se_stores senv0) (pbi_pos pbi)).
      { intros id view idxs pbi -> Epbi.
        destruct Halias as [Hload _].
        intros st sid_r fmt_r cs_r desc_r sid_w fmt_w cs_w desc_w Hin Hr1 Hr2 Hw1 Hw2.
        eapply (Hload pbi Epbi (ss_buf_pos st) sid_r fmt_r cs_r desc_r sid_w fmt_w cs_w desc_w);
          [apply in_map; exact Hin|exact Hr1|exact Hr2|exact Hw1|exact Hw2]. }
      destruct (step_straight_instr_sound allow_stores iw cfg context fuel1
                  (eval_region_in_context fuel1 iw cfg context)
                  renv0 renv1 mem0 mem1 senv0 i senv_mid renv_mid mem_mid Hm Hstep Ei Hdisj)
        as [Hm_mid Hro1].
      assert (Halias' : instrs_no_raw_alias (se_params senv_mid) renv0
                          (map ss_buf_pos (se_stores senv_mid)) (se_bufs senv_mid) rest).
      { rewrite Hp, Hb.
        destruct i; cbn [instrs_no_raw_alias] in Halias.
        all: try (rewrite Hs; exact Halias).
        - destruct Halias as [_ Hrest]; rewrite Hs; exact Hrest.
        - destruct (lookup_param_buf_by_ssa (se_bufs senv0) view) as [pbi|];
            [rewrite Hs; exact Halias|contradiction]. }
      destruct (IH tail fuel1 iw cfg context expected types
                  renv0 renv_mid mem0 mem_mid senv_mid senv1 res Hrun Hm_mid Halias' Heval)
        as [fuel' [renv2 [mem2 [Hle [Hm2 [Heval2 Hro2]]]]]].
      exists fuel', renv2, mem2;
        split; [lia|split; [exact Hm2|split; [exact Heval2|intro Hro; destruct (Hro1 Hro), (Hro2 Hro); split; congruence]]].
Qed.

Lemma instrs_no_raw_alias_readonly : forall params renv0 bufs instrs,
  (forall view val idxs, ~ In (StoreInstruction view val idxs) instrs) ->
  instrs_no_raw_alias params renv0 [] bufs instrs.
Proof.
  intros params renv0 bufs instrs; induction instrs as [|i rest IH]; intro Hns; cbn; [exact I|].
  destruct i; try (apply IH; intros v val idxs Hin; apply (Hns v val idxs); right; exact Hin).
  - split.
    + intros pbi _ wpos sid_r fmt_r cs_r desc_r sid_w fmt_w cs_w desc_w Hin; inversion Hin.
    + apply IH; intros v val idxs Hin; apply (Hns v val idxs); right; exact Hin.
  - exfalso; apply (Hns view value indices); left; reflexivity.
Qed.

Lemma run_straight_instrs_false_no_stores : forall instrs senv0 senv1,
  run_straight_instrs false senv0 instrs = Some senv1 ->
  forall view val idxs, ~ In (StoreInstruction view val idxs) instrs.
Proof.
  induction instrs as [|i rest IH]; intros senv0 senv1 Hrun view val idxs Hin;
    cbn in Hrun, Hin; [contradiction|].
  destruct (step_straight_instr false senv0 i) as [senv'|] eqn:Hs; [|discriminate].
  destruct Hin as [Heq|Hin].
  - subst i; cbn in Hs; destruct idxs as [|? [|? ?]]; discriminate.
  - eapply IH; eassumption.
Qed.

(** Read-only corollary: when [allow_stores = false] and [se_stores senv0 = []],
    no aliasing hypothesis is needed and memory is completely unchanged. *)
Theorem run_straight_instrs_readonly_sound :
  forall instrs tail fuel iw cfg context expected types
         renv0 renv1 mem0 senv0 senv1 res,
    run_straight_instrs false senv0 instrs = Some senv1 ->
    se_stores senv0 = [] ->
    sym_env_matches iw cfg (execution_access_context context) renv0 renv1 mem0 mem0 senv0 ->
    eval_region_in_context fuel iw cfg context expected types
      (region_prepend_instrs instrs tail) renv1 mem0 = Returned res ->
    exists fuel' renv2,
      (fuel' <= fuel)%nat /\
      sym_env_matches iw cfg (execution_access_context context) renv0 renv2 mem0 mem0 senv1 /\
      se_stores senv1 = [] /\
      eval_region_in_context fuel' iw cfg context expected types tail renv2 mem0 = Returned res.
Proof.
  intros instrs tail fuel iw cfg context expected types renv0 renv1 mem0 senv0 senv1 res
    Hrun Hst0 Hm Heval.
  assert (Halias : instrs_no_raw_alias (se_params senv0) renv0
                     (map ss_buf_pos (se_stores senv0)) (se_bufs senv0) instrs).
  { rewrite Hst0; cbn [map]; apply instrs_no_raw_alias_readonly.
    eapply run_straight_instrs_false_no_stores; exact Hrun. }
  destruct (run_straight_instrs_sound false instrs tail fuel iw cfg context expected types
              renv0 renv1 mem0 mem0 senv0 senv1 res Hrun Hm Halias Heval)
    as [fuel' [renv2 [mem2 [Hle [Hm2 [Heval2 Hro]]]]]].
  destruct (Hro eq_refl) as [-> Hst1].
  exists fuel', renv2; split; [exact Hle|split; [exact Hm2|split; [congruence|exact Heval2]]].
Qed.

(** Combined region-splitting theorem for Track 3: directly links
    [split_straight_region r = (pre, tail)] and [run_straight_instrs] to
    [eval_region_in_context]. *)
Theorem eval_region_split_straight_sound :
  forall allow_stores r pre tail fuel iw cfg context expected types
         renv0 renv1 mem0 mem1 senv0 senv1 res,
    split_straight_region r = (pre, tail) ->
    run_straight_instrs allow_stores senv0 pre = Some senv1 ->
    sym_env_matches iw cfg (execution_access_context context) renv0 renv1 mem0 mem1 senv0 ->
    instrs_no_raw_alias (se_params senv0) renv0 (map ss_buf_pos (se_stores senv0)) (se_bufs senv0) pre ->
    eval_region_in_context fuel iw cfg context expected types r renv1 mem1 = Returned res ->
    exists fuel' renv2 mem2,
      (fuel' <= fuel)%nat /\
      sym_env_matches iw cfg (execution_access_context context) renv0 renv2 mem0 mem2 senv1 /\
      eval_region_in_context fuel' iw cfg context expected types tail renv2 mem2 = Returned res.
Proof.
  intros allow_stores r pre tail fuel iw cfg context expected types
    renv0 renv1 mem0 mem1 senv0 senv1 res Hsplit Hrun Hm Halias Heval.
  pose proof (split_straight_region_reconstruct r pre tail Hsplit) as Hrec.
  rewrite Hrec in Heval.
  destruct (run_straight_instrs_sound allow_stores pre tail fuel iw cfg context expected types
              renv0 renv1 mem0 mem1 senv0 senv1 res Hrun Hm Halias Heval)
    as [fuel' [renv2 [mem2 [Hle [Hm2 [Heval2 _]]]]]].
  exists fuel', renv2, mem2; auto.
Qed.

(** ** 13. Exact IEEE-754 Binary32 Hardware Evaluator & Soundness Bridge *)

(** Direct recursive evaluator of exact binary32 scalar expressions over
    [AtomicTileSemantics.tile_hw_ops] (e.g., [tile_hw_exact_ieee]). *)
Fixpoint eval_scalar_expr_hw (hw : tile_hw_ops)
    (read_param : nat -> option Z)
    (read_carry : nat -> option Z)
    (read_load : nat -> index_expr -> option Z)
    (e : bound_scalar_expr) : option Z :=
  match e with
  | SEConstF Binary32 raw =>
      if floating_raw_validb Binary32 raw then Some raw else None
  | SEParamFloat pos Binary32 => read_param pos
  | SECarry sid => read_carry sid
  | SELoad buf Binary32 idx => read_load buf idx
  | SEConvert Binary32 Binary32 false x =>
      match eval_scalar_expr_hw hw read_param read_carry read_load x with
      | Some rx => thw_uop hw (TileUnaryCast TileF32) rx
      | None => None
      end
  | SEUnary UnaryNeg x =>
      match eval_scalar_expr_hw hw read_param read_carry read_load x with
      | Some rx => thw_uop hw TileUnaryNeg rx
      | None => None
      end
  | SEUnary UnaryAbs x =>
      match eval_scalar_expr_hw hw read_param read_carry read_load x with
      | Some rx => thw_uop hw TileUnaryAbs rx
      | None => None
      end
  | SEBinary BinAdd a b =>
      match eval_scalar_expr_hw hw read_param read_carry read_load a,
            eval_scalar_expr_hw hw read_param read_carry read_load b with
      | Some ra, Some rb => thw_bin_op hw TileBinAdd ra rb
      | _, _ => None
      end
  | SEBinary BinSub a b =>
      match eval_scalar_expr_hw hw read_param read_carry read_load a,
            eval_scalar_expr_hw hw read_param read_carry read_load b with
      | Some ra, Some rb => thw_bin_op hw TileBinSub ra rb
      | _, _ => None
      end
  | SEBinary BinMul a b =>
      match eval_scalar_expr_hw hw read_param read_carry read_load a,
            eval_scalar_expr_hw hw read_param read_carry read_load b with
      | Some ra, Some rb => thw_bin_op hw TileBinMul ra rb
      | _, _ => None
      end
  | _ => None
  end.

Definition rt_read_param_f32 (params : list (nat * runtime_type))
    (renv : runtime_environment) (pos : nat) : option Z :=
  match nth_error params pos with
  | Some (sid, FloatingType Binary32) =>
      match renv sid with
      | Some (FloatingBinding (FloatBits Binary32 raw)) =>
          if floating_raw_validb Binary32 raw then Some raw else None
      | _ => None
      end
  | _ => None
  end.

Definition rt_read_carry_f32 (renv : runtime_environment) (sid : nat) : option Z :=
  match renv sid with
  | Some (FloatingBinding (FloatBits Binary32 raw)) =>
      if floating_raw_validb Binary32 raw then Some raw else None
  | _ => None
  end.

Definition rt_read_load_f32 (params : list (nat * runtime_type))
    (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (renv : runtime_environment) (mem : byte_memory)
    (buf : nat) (idx : index_expr) : option Z :=
  match nth_error params buf, eval_index_expr_rt iw renv idx with
  | Some (sid, FloatingMemrefType Binary32 _), Some idx_z =>
      match renv sid with
      | Some (FloatingMemrefBinding Binary32 desc) =>
          match eval_runtime_memref_load iw cfg ctx mem
                  (FloatingMemrefBinding Binary32 desc) [Bits Index idx_z] with
          | Returned (FloatingBinding (FloatBits Binary32 raw)) =>
              if floating_raw_validb Binary32 raw then Some raw else None
          | _ => None
          end
      | _ => None
      end
  | _, _ => None
  end.

(** Exactness bridge: whenever [bound_scalar_expr_exact_okb e = true] and all
    referenced carries hold [Binary32] values, [eval_bound_scalar_expr] coincides
    bit-for-bit with [eval_scalar_expr_hw tile_hw_exact_ieee]. *)
Theorem eval_bound_scalar_expr_exact_sound :
  forall params iw cfg ctx renv mem e,
    bound_scalar_expr_exact_okb e = true ->
    (forall sid fmt raw,
       scalar_expr_uses_carry sid e = true ->
       renv sid = Some (FloatingBinding (FloatBits fmt raw)) ->
       fmt = Binary32) ->
    eval_bound_scalar_expr params iw cfg ctx renv mem e =
    option_map (pair Binary32)
      (eval_scalar_expr_hw tile_hw_exact_ieee
         (rt_read_param_f32 params renv)
         (rt_read_carry_f32 renv)
         (rt_read_load_f32 params iw cfg ctx renv mem) e).
Proof.
  intros params iw cfg ctx renv mem e.
  induction e as [fmt raw | pos fmt | sid | buf fmt idx | src dst sat x IHx |
                  op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                  alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    intros Hok Hcar; cbn [bound_scalar_expr_exact_okb] in Hok; try discriminate.
  - (* SEConstF *)
    destruct fmt; try discriminate.
    cbn; rewrite Hok; reflexivity.
  - (* SEParamFloat *)
    destruct fmt; try discriminate.
    cbn; unfold rt_read_param_f32.
    destruct (nth_error params pos) as [[sid [| |fmt'|]]|]; try reflexivity.
    destruct fmt'; try reflexivity; cbn.
    destruct (renv sid) as [[| |[fmt'' raw|]|]|]; try reflexivity.
    destruct fmt''; try reflexivity; cbn.
    destruct (floating_raw_validb Binary32 raw); reflexivity.
  - (* SECarry *)
    cbn; unfold rt_read_carry_f32.
    destruct (renv sid) as [[| |[fmt raw|]|]|] eqn:Hr; try reflexivity.
    assert (Hfmt : fmt = Binary32).
    { eapply Hcar; [cbn; apply Nat.eqb_refl|exact Hr]. }
    subst fmt; destruct (floating_raw_validb Binary32 raw); reflexivity.
  - (* SELoad *)
    destruct fmt; try discriminate.
    cbn [eval_bound_scalar_expr eval_scalar_expr_hw]; unfold rt_read_load_f32.
    destruct (nth_error params buf) as [[sid [| | |[] cs]]|];
      destruct (eval_index_expr_rt iw renv idx) as [idx_z|]; try reflexivity.
    destruct (renv sid) as [[| | |[] desc]|]; try reflexivity.
    destruct (eval_runtime_memref_load iw cfg ctx mem (FloatingMemrefBinding Binary32 desc) [Bits Index idx_z])
      as [[| |[[] raw|]|]| | | |]; try reflexivity.
    cbn [floating_format_eqb andb]; destruct (floating_raw_validb Binary32 raw); reflexivity.
  - (* SEConvert Binary32 Binary32 false x *)
    destruct src, dst, sat; try discriminate.
    cbn [eval_bound_scalar_expr eval_scalar_expr_hw].
    rewrite (IHx Hok).
    + destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ x) as [rx|]; [|reflexivity].
      cbn; reflexivity.
    + intros sid fmt raw Huse Hr; eapply Hcar; [cbn; exact Huse|exact Hr].
  - (* SEUnary UnaryNeg / UnaryAbs *)
    destruct op; try discriminate.
    + (* UnaryNeg *)
      cbn [eval_bound_scalar_expr eval_scalar_expr_hw].
      rewrite (IHx Hok).
      * destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ x) as [rx|]; [|reflexivity].
        cbn [option_map eval_bound_unary_rt thw_uop tile_hw_exact_ieee fp32_exact_uop].
        change (Z.shiftl 1 31) with fp32_sign_mask.
        destruct (floating_raw_validb Binary32 rx); reflexivity.
      * intros sid fmt raw Huse Hr; eapply Hcar; [cbn; exact Huse|exact Hr].
    + (* UnaryAbs *)
      cbn [eval_bound_scalar_expr eval_scalar_expr_hw].
      rewrite (IHx Hok).
      * destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ x) as [rx|]; [|reflexivity].
        cbn [option_map eval_bound_unary_rt thw_uop tile_hw_exact_ieee fp32_exact_uop].
        change (Z.shiftl 1 31 - 1) with fp32_abs_mask.
        destruct (floating_raw_validb Binary32 rx); reflexivity.
      * intros sid fmt raw Huse Hr; eapply Hcar; [cbn; exact Huse|exact Hr].
  - (* SEBinary BinAdd / BinSub / BinMul *)
    destruct op; try discriminate;
      apply Bool.andb_true_iff in Hok as [Hoka Hokb];
      cbn [eval_bound_scalar_expr eval_scalar_expr_hw];
      rewrite (IHa Hoka), (IHb Hokb);
      try (intros sid fmt raw Huse Hr; eapply Hcar;
           [cbn; rewrite Huse; try rewrite Bool.orb_true_r; reflexivity|exact Hr]);
      destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ a) as [ra|];
      destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ b) as [rb|];
      reflexivity.
Qed.

Theorem eval_bound_scalar_expr_exact_some :
  forall params iw cfg ctx renv mem e fmt raw,
    bound_scalar_expr_exact_okb e = true ->
    (forall sid f r,
       scalar_expr_uses_carry sid e = true ->
       renv sid = Some (FloatingBinding (FloatBits f r)) ->
       f = Binary32) ->
    eval_bound_scalar_expr params iw cfg ctx renv mem e = Some (fmt, raw) ->
    fmt = Binary32 /\
    eval_scalar_expr_hw tile_hw_exact_ieee
      (rt_read_param_f32 params renv)
      (rt_read_carry_f32 renv)
      (rt_read_load_f32 params iw cfg ctx renv mem) e = Some raw.
Proof.
  intros params iw cfg ctx renv mem e fmt raw Hok Hcar Hev.
  rewrite (eval_bound_scalar_expr_exact_sound params iw cfg ctx renv mem e Hok Hcar) in Hev.
  destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ e) as [r|]; cbn in Hev; try discriminate.
  injection Hev as <- <-; split; reflexivity.
Qed.
