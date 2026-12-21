(** * Canonical affine index & scalar expression DAG recognizers for Tile binders.

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Operates directly on KCert's decoded
    [StructuredIR] instructions and regions, with zero axioms and zero [Reals].

    Provides:
    - Parameter buffer metadata extraction from [decoded_function_parameters];
    - Symbolic [index_expr] and canonical [affine_linear] normalization with a
      soundness proof ([index_expr_to_affine_sound]) and Euclidean split-half
      disjointness theorem ([split_half_disjoint_sound]);
    - Canonical straight-line [bound_scalar_expr] / [bound_scalar_dag] builder
      supporting constants, affine buffer loads, float conversions, strict
      arithmetic, FMA, comparisons/selects, software/hardware transcendentals,
      bitcast neg/abs, and algebraic idiom recognition ([Silu], [Rsqrt],
      [Recip], [ExpScaled], [BinMax], [BinMin]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR
  FloatingBits FloatingValue FloatingMode FloatingCompute FloatingUnary FloatingConversions
  FloatingSoftware FloatingHardware FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Analyses.execution Require Import IterationFootprints.
Import ListNotations.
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
         ?(proj2 (integer_predicate_eqb_spec _ _) eq_refl);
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

(** ** 6. Buffer read sets and carry-freedom predicates *)

Fixpoint scalar_expr_reads_raw (e : bound_scalar_expr) : list nat :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ | SECarry _ => []
  | SELoad buf _ _ => [buf]
  | SEConvert _ _ _ x | SEUnary _ x => scalar_expr_reads_raw x
  | SEBinary _ a b => scalar_expr_reads_raw a ++ scalar_expr_reads_raw b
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
  | SEConvert _ _ _ x | SEUnary _ x => scalar_expr_uses_carry cid x
  | SEBinary _ a b => scalar_expr_uses_carry cid a || scalar_expr_uses_carry cid b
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

(** ** 7. Algebraic Idiom Recognizer *)

Definition fp32_pos_zero : Z := 0.
Definition fp32_neg_zero : Z := 2147483648.      (* 0x80000000 *)
Definition fp32_pos_one : Z := 1065353216.       (* 0x3f800000 *)
Definition fp32_neg_one : Z := 3212836864.       (* 0xbf800000 *)
Definition fp32_neg_inf : Z := 4286578688.       (* 0xff800000 *)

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
  end
with normalize_bool_expr (b : bound_bool_expr) : bound_bool_expr :=
  match b with
  | BECmpF p x y => BECmpF p (normalize_scalar_expr x) (normalize_scalar_expr y)
  | BECmpI p x y => BECmpI p x y
  | BEAnd x y => BEAnd (normalize_bool_expr x) (normalize_bool_expr y)
  | BEOr x y => BEOr (normalize_bool_expr x) (normalize_bool_expr y)
  | BENot x => BENot (normalize_bool_expr x)
  end.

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
  destruct x as [| | | | | | bop a c| |]; cbn in Hin; try exact Hin.
  destruct bop; cbn in Hin; try exact Hin.
  cbn [scalar_expr_reads_raw].
  destruct a as [fa ra| | | | | | | |];
    [destruct fa;
     [..|destruct (ra =? fp32_neg_one); cbn in Hin; rewrite in_app_iff; right; exact Hin| | |]
    |..];
  destruct c as [fc rc| | | | | | | |]; cbn in Hin; try exact Hin;
    destruct fc; cbn in Hin; try exact Hin;
    destruct (rc =? fp32_neg_one); cbn in Hin; rewrite in_app_iff; left; exact Hin.
Qed.

Lemma norm_mul_recip_left_reads_subset : forall a c b,
  In b (scalar_expr_reads_raw (norm_mul_recip_left a c)) ->
  In b (scalar_expr_reads_raw a ++ scalar_expr_reads_raw c).
Proof.
  intros a c b Hin; unfold norm_mul_recip_left in Hin.
  destruct a as [| | | | | op_a d_a| | |]; try exact Hin.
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
  destruct c as [| | | | | op_c d_c| | |]; try (apply norm_mul_recip_left_reads_subset; exact Hin).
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
  destruct c as [| | | | | op_c v_c| | |]; cbn in Hin; try (rewrite in_app_iff; right; exact Hin).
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
    + destruct n as [| | | | | op_n nv| | |]; try exact Hin.
      destruct op_n; try exact Hin.
      destruct (is_fp32_zero z && _ && _); [cbn in Hin; rewrite !in_app_iff; right; left; exact Hin|exact Hin].
    + destruct y as [| | | | | op_y yv| | |]; try exact Hin.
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

Record bound_scalar_dag := {
  bsd_expr : bound_scalar_expr;
  bsd_reads : list nat;
}.

Definition make_scalar_dag (e : bound_scalar_expr) : bound_scalar_dag :=
  let n := normalize_scalar_expr e in
  {| bsd_expr := n; bsd_reads := scalar_expr_read_bufs n |}.

Lemma make_scalar_dag_reads_complete : forall e b,
  In b (scalar_expr_reads_raw (bsd_expr (make_scalar_dag e))) ->
  In b (bsd_reads (make_scalar_dag e)).
Proof.
  intros e b Hin; unfold make_scalar_dag in *; cbn in *.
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
      match index_expr_to_affine e with
      | Some (z, []) => Some z
      | _ => None
      end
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

Definition fp32_sign_mask : Z := 2147483648.    (* 0x80000000 *)
Definition fp32_abs_mask : Z := 2147483647.     (* 0x7fffffff *)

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
  | FloatBinary _ NearestEven ComputeDivide, [a; b]
  | FloatSoftwareBinary SoftwareFP32DivApproxV1, [a; b]
  | FloatHardwareBinary HardwareFP32DivV1, [a; b] =>
      match se_lookup_float env a, se_lookup_float env b with
      | Some ea, Some eb => Some (se_bind_float env id (SEBinary BinDiv ea eb))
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
  | FloatSoftwareUnary SoftwareFP32ExpV2, [a]
  | FloatSoftwareUnary SoftwareFP32ExpApproxV1, [a]
  | FloatHardwareUnary HardwareFP32ExpV1, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEUnary UnaryExp ea))
      | None => None
      end
  | FloatSoftwareUnary SoftwareFP32LogApproxV1, [a]
  | FloatHardwareUnary HardwareFP32LogV1, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEUnary UnaryLog ea))
      | None => None
      end
  | FloatSoftwareUnary SoftwareFP32Log1pApproxV1, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEUnary UnaryLog1p ea))
      | None => None
      end
  | FloatSoftwareUnary SoftwareFP32ErfApproxV1, [a]
  | FloatHardwareUnary HardwareFP32ErfV1, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEUnary UnaryErf ea))
      | None => None
      end
  | FloatHardwareUnary (HardwareFP32HopperUnary HopperFP32Tanh), [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEUnary UnaryTanh ea))
      | None => None
      end
  | FloatHardwareUnary (HardwareFP32HopperUnary HopperFP32Rsqrt), [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEUnary UnaryRsqrt ea))
      | None => None
      end
  | FloatExtend, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEConvert Binary16 Binary32 false ea))
      | None => None
      end
  | FloatTruncate _, [a] =>
      match se_lookup_float env a with
      | Some ea => Some (se_bind_float env id (SEConvert Binary32 Binary16 false ea))
      | None => None
      end
  | FloatConvert src dst _ sat, [a] =>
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
