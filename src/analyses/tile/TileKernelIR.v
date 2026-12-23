(** * Unified Indexed Tile Kernel IR, Target Capabilities, and Hardened Exact-Policy Soundness.

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Defines the target-neutral executable indexed tile kernel IR
    ([tile_program] / [tile_stmt]) shared by AWS Trainium ([nc_v2], [nc_v3])
    and Google TPU ([tpu_v5e], [tpu_v6e]) backends:
    1. Target capability record ([tile_target_caps]) and lookup
       ([tile_target_caps_of_arch]) anchored to exact [Limits.v] constants.
    2. Indexed expression, slice, buffer reference, scalar, condition,
       statement, and program ASTs ([tix_expr], [tile_slice], [tile_buf_ref],
       [tile_ref], [tile_scalar], [tile_cond], [tile_stmt], [tile_program]).
    3. Expression equality, free-variable queries, constant evaluation,
       simplification, capture-respecting substitution ([subst_tix_stmts]),
       and full index-variable mention checking ([tile_stmt_mentions_var]).
    4. Hardened IEEE-754 FP32 exact-scalar and exact-policy validation
       ([int_fp32_exactb], [sci_fp32_exactb], [ratio_fp32_exactb],
       [tile_stmts_policy_okb], [tile_program_policy_okb]), deep-membership
       soundness theorems ([tile_stmts_policy_exact_sound],
       [tile_program_policy_exact_sound]), and LUT/contraction query proofs
       ([tile_program_exact_no_lut_obligations]). *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Limits.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Limits.
From Kcert.Analyses.tile Require Import ScratchpadTileIR.
Import ListNotations.

(** ** 1. Target Capability Record *)

Record tile_target_caps : Type := mk_tile_target_caps {
  ttc_arch : string;
  ttc_tile_p : nat;
  ttc_tile_f : nat;
  ttc_tile_k : nat;
  ttc_scratchpad_bytes : Z;
  ttc_accum_banks : nat;
  ttc_needs_lhs_transpose : bool;
  ttc_has_act_reduce : bool;
  ttc_has_psum_scalar_drain : bool;
  ttc_has_silu_lut : bool;
  ttc_supports_nd_tiles : bool;
  ttc_supports_tile_slices : bool;
  ttc_allow_scoped_allocs : bool;
  ttc_uses_static_tail_peel : bool
}.

Definition trn1_tile_target_caps : tile_target_caps := {|
  ttc_arch := "nc_v2"%string;
  ttc_tile_p := 128%nat;
  ttc_tile_f := 512%nat;
  ttc_tile_k := 128%nat;
  ttc_scratchpad_bytes := trn1_sbuf_partition_bytes;
  ttc_accum_banks := 8%nat;
  ttc_needs_lhs_transpose := true;
  ttc_has_act_reduce := true;
  ttc_has_psum_scalar_drain := true;
  ttc_has_silu_lut := true;
  ttc_supports_nd_tiles := true;
  ttc_supports_tile_slices := true;
  ttc_allow_scoped_allocs := true;
  ttc_uses_static_tail_peel := false
|}.

Definition trn2_tile_target_caps : tile_target_caps := {|
  ttc_arch := "nc_v3"%string;
  ttc_tile_p := 128%nat;
  ttc_tile_f := 512%nat;
  ttc_tile_k := 128%nat;
  ttc_scratchpad_bytes := trn2_sbuf_partition_bytes;
  ttc_accum_banks := 8%nat;
  ttc_needs_lhs_transpose := true;
  ttc_has_act_reduce := true;
  ttc_has_psum_scalar_drain := true;
  ttc_has_silu_lut := true;
  ttc_supports_nd_tiles := true;
  ttc_supports_tile_slices := true;
  ttc_allow_scoped_allocs := true;
  ttc_uses_static_tail_peel := false
|}.

Definition tpu_v5e_tile_target_caps : tile_target_caps := {|
  ttc_arch := "tpu_v5e"%string;
  ttc_tile_p := 128%nat;
  ttc_tile_f := 128%nat;
  ttc_tile_k := 128%nat;
  ttc_scratchpad_bytes := tpu_v5e_vmem_bytes;
  ttc_accum_banks := 0%nat;
  ttc_needs_lhs_transpose := false;
  ttc_has_act_reduce := false;
  ttc_has_psum_scalar_drain := false;
  ttc_has_silu_lut := false;
  ttc_supports_nd_tiles := false;
  ttc_supports_tile_slices := false;
  ttc_allow_scoped_allocs := false;
  ttc_uses_static_tail_peel := true
|}.

Definition tpu_v6e_tile_target_caps : tile_target_caps := {|
  ttc_arch := "tpu_v6e"%string;
  ttc_tile_p := 256%nat;
  ttc_tile_f := 256%nat;
  ttc_tile_k := 256%nat;
  ttc_scratchpad_bytes := tpu_v6e_vmem_bytes;
  ttc_accum_banks := 0%nat;
  ttc_needs_lhs_transpose := false;
  ttc_has_act_reduce := false;
  ttc_has_psum_scalar_drain := false;
  ttc_has_silu_lut := false;
  ttc_supports_nd_tiles := false;
  ttc_supports_tile_slices := false;
  ttc_allow_scoped_allocs := false;
  ttc_uses_static_tail_peel := true
|}.

Definition tile_target_caps_of_arch (arch : string) : option tile_target_caps :=
  if String.eqb arch "nc_v2"%string then Some trn1_tile_target_caps
  else if String.eqb arch "nc_v3"%string then Some trn2_tile_target_caps
  else if String.eqb arch "tpu_v5e"%string then Some tpu_v5e_tile_target_caps
  else if String.eqb arch "tpu_v6e"%string then Some tpu_v6e_tile_target_caps
  else None.

Theorem tile_target_caps_limits_exact :
  ttc_scratchpad_bytes trn1_tile_target_caps = 196608%Z /\
  ttc_scratchpad_bytes trn2_tile_target_caps = 229376%Z /\
  ttc_scratchpad_bytes tpu_v5e_tile_target_caps = 16777216%Z /\
  ttc_scratchpad_bytes tpu_v6e_tile_target_caps = 33554432%Z.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem tile_target_caps_rejects_cuda :
  tile_target_caps_of_arch "sm_80"%string = None /\
  tile_target_caps_of_arch "sm_90a"%string = None.
Proof.
  vm_compute. split; reflexivity.
Qed.

Theorem tile_target_caps_of_arch_sound : forall arch caps,
  tile_target_caps_of_arch arch = Some caps ->
  ttc_arch caps = arch.
Proof.
  intros arch caps H.
  unfold tile_target_caps_of_arch in H.
  destruct (String.eqb arch "nc_v2"%string) eqn:E1.
  - apply String.eqb_eq in E1. injection H as <-. symmetry. exact E1.
  - destruct (String.eqb arch "nc_v3"%string) eqn:E2.
    + apply String.eqb_eq in E2. injection H as <-. symmetry. exact E2.
    + destruct (String.eqb arch "tpu_v5e"%string) eqn:E3.
      * apply String.eqb_eq in E3. injection H as <-. symmetry. exact E3.
      * destruct (String.eqb arch "tpu_v6e"%string) eqn:E4.
        -- apply String.eqb_eq in E4. injection H as <-. symmetry. exact E4.
        -- discriminate.
Qed.

(** ** 2. Executable Indexed Tile IR Types *)

Inductive tix_expr : Type :=
| TixConst (z : Z)
| TixVar (v : string)
| TixAdd (a b : tix_expr)
| TixSub (a b : tix_expr)
| TixMul (a b : tix_expr)
| TixFloorDiv (a b : tix_expr)
| TixMin (a b : tix_expr)
| TixProgramId (axis : nat).

Inductive tile_slice : Type :=
| TisIndex (e : tix_expr)
| TisRange (lo hi : tix_expr).

Inductive tile_buf_ref : Type :=
| TbrHbm (buf_id : nat) (name : string)
| TbrTile (tid : nat) (name : string)
| TbrAccum (bank : Z) (name : string)
| TbrScalarParam (pid : nat) (name : string).

Record tile_ref : Type := mk_tile_ref {
  tr_id : tile_buf_ref;
  tr_slices : list tile_slice
}.

Definition tile_var_ref (tid : nat) (name : string) : tile_ref :=
  mk_tile_ref (TbrTile tid name) [].

Definition hbm_var_ref (bid : nat) (name : string) : tile_ref :=
  mk_tile_ref (TbrHbm bid name) [].

Definition accum_var_ref (bank : Z) (name : string) : tile_ref :=
  mk_tile_ref (TbrAccum bank name) [].

Definition scalar_param_ref (pid : nat) (name : string) : tile_ref :=
  mk_tile_ref (TbrScalarParam pid name) [].

Inductive tile_scalar : Type :=
| TscInt (z : Z)
| TscSci (mantissa exp10 : Z)
| TscRatio (num den : Z)
| TscRef (ref : tile_ref).

Inductive tile_cmp_op : Type :=
| TcmpLt
| TcmpLe
| TcmpEq
| TcmpNe
| TcmpGt
| TcmpGe.

Inductive tile_cond : Type :=
| TcondCmp (op : tile_cmp_op) (lhs rhs : tix_expr)
| TcondAnd (a b : tile_cond)
| TcondOr (a b : tile_cond).

Inductive tile_loop_kind : Type :=
| TlkParallel
| TlkReduce
| TlkSequential.

Inductive tile_acc_mode : Type :=
| TamOverwrite
| TamAccum
| TamOnLoopIv (iv : string).

Inductive tile_act_kind : Type :=
| TactExp
| TactTanh
| TactSilu
| TactRsqrt
| TactSqrt
| TactSquare
| TactRecip
| TactCopy.

Record tile_hbm_decl : Type := mk_tile_hbm_decl {
  thd_buf_id : nat;
  thd_name : string;
  thd_shape : list tix_expr;
  thd_static_shape : list nat;
  thd_dt : tile_dtype;
  thd_is_output : bool;
  thd_shared : bool
}.

Inductive tile_stmt : Type :=
| TsAllocTile (tid : nat) (name : string) (p_dim : nat) (f_dims : list nat)
    (dt : tile_dtype) (zeroed : bool)
| TsZeroTile (tid : nat) (name : string)
| TsFreeTile (tid : nat)
| TsAllocAccum (bank : Z) (name : string) (p_dim f_dim : nat)
| TsLet (iv : string) (expr : tix_expr)
| TsFor (iv : string) (lo hi step : tix_expr) (kind : tile_loop_kind)
    (body : list tile_stmt)
| TsIf (cond : tile_cond) (then_b else_b : list tile_stmt)
| TsHbmLoad (dst src : tile_ref) (p_len f_len : nat) (zero_pad : bool)
| TsHbmStore (dst src : tile_ref) (p_len f_len : nat)
| TsContraction (bank : Z) (acc_ref lhs rhs : tile_ref) (m k n : nat)
    (in_dt : tile_dtype) (acc : tile_acc_mode) (double_row : bool)
| TsAccumDrain (dst : tile_ref) (bank : Z) (acc_name : string) (m n : nat)
    (scale_opt : option tile_scalar) (use_se : bool)
| TsTranspose (tmp_bank : Z) (tmp_name : string) (dst src : tile_ref)
    (rows cols : nat) (dt : tile_dtype) (bit_exact : bool)
| TsRowReduce (dst src : tile_ref) (rop : tile_reduce_op) (axis : nat) (p f : nat)
| TsBroadcastRow (dst src : tile_ref) (p f : nat) (dt : tile_dtype)
| TsElemBinary (dst lhs rhs : tile_ref) (bop : tile_bin_op)
    (dims_opt : option (nat * nat))
| TsElemScalar (dst src : tile_ref) (op0 : tile_bin_op) (c0 : tile_scalar)
    (op1_opt : option (tile_bin_op * tile_scalar)) (use_se : bool)
    (dims_opt : option (nat * nat))
| TsFillScalar (dst : tile_ref) (c0 : tile_scalar) (dims_opt : option (nat * nat))
| TsElemLut (dst src : tile_ref) (lop : tile_lut_op)
    (scale_opt : option tile_scalar)
    (domain_opt : option (tile_scalar * tile_scalar))
    (use_ve_recip : bool) (dims_opt : option (nat * nat))
| TsElemUnaryExact (dst src : tile_ref) (uop : tile_exact_uop)
    (use_se : bool) (dims_opt : option (nat * nat))
| TsActReduce (dst src : tile_ref) (act : tile_act_kind)
    (bias_opt : option tile_ref) (rop : tile_reduce_op) (red_dst : tile_ref)
    (p f : nat)
| TsCausalMask (dst src : tile_ref) (width : nat) (offset_expr : tix_expr)
    (on_false : tile_scalar)
| TsAffineScan (dst a_ref b_ref init_ref : tile_ref) (op0 op1 : tile_bin_op)
    (p f : nat)
| TsCoreBarrier (tid_opt : option (nat * string)).

Record tile_program : Type := mk_tile_program {
  tp_name : string;
  tp_arch : string;
  tp_hbm_decls : list tile_hbm_decl;
  tp_param_names : list string;
  tp_return_names : list string;
  tp_arg_bufs : list nat;
  tp_written_bufs : list nat;
  tp_discarded_bufs : list nat;
  tp_lnc_cores : Z;
  tp_sbuf_ssa_unpin : bool;
  tp_body : list tile_stmt
}.

(** ** 3. Shape & Index Expression Utilities *)

Fixpoint tile_dims_prod (ds : list nat) : nat :=
  match ds with
  | [] => 1%nat
  | d :: rest => (d * tile_dims_prod rest)%nat
  end.

Lemma tile_dims_prod_pos : forall ds,
  forallb (Nat.ltb 0%nat) ds = true ->
  (0 < tile_dims_prod ds)%nat.
Proof.
  induction ds as [|d rest IH]; cbn; intro H; [lia|].
  apply Bool.andb_true_iff in H as [Hd Hr].
  destruct d; [discriminate|].
  specialize (IH Hr). nia.
Qed.

Fixpoint tix_eqb (a b : tix_expr) : bool :=
  match a, b with
  | TixConst x, TixConst y => Z.eqb x y
  | TixVar u, TixVar v => String.eqb u v
  | TixAdd a1 a2, TixAdd b1 b2 => tix_eqb a1 b1 && tix_eqb a2 b2
  | TixSub a1 a2, TixSub b1 b2 => tix_eqb a1 b1 && tix_eqb a2 b2
  | TixMul a1 a2, TixMul b1 b2 => tix_eqb a1 b1 && tix_eqb a2 b2
  | TixFloorDiv a1 a2, TixFloorDiv b1 b2 => tix_eqb a1 b1 && tix_eqb a2 b2
  | TixMin a1 a2, TixMin b1 b2 => tix_eqb a1 b1 && tix_eqb a2 b2
  | TixProgramId x, TixProgramId y => Nat.eqb x y
  | _, _ => false
  end.

Lemma tix_eqb_refl : forall e, tix_eqb e e = true.
Proof.
  induction e; cbn;
    try apply Z.eqb_refl;
    try apply String.eqb_refl;
    try apply Nat.eqb_refl;
    rewrite IHe1, IHe2; reflexivity.
Qed.

Lemma tix_eqb_eq : forall a b, tix_eqb a b = true <-> a = b.
Proof.
  induction a; destruct b; cbn; split; intro H;
    try discriminate; try (subst; apply tix_eqb_refl).
  - apply Z.eqb_eq in H. congruence.
  - injection H as ->. apply Z.eqb_refl.
  - apply String.eqb_eq in H. congruence.
  - injection H as ->. apply String.eqb_refl.
  - apply Bool.andb_true_iff in H as [H1 H2].
    apply IHa1 in H1. apply IHa2 in H2. congruence.
  - injection H as -> ->. rewrite !tix_eqb_refl. reflexivity.
  - apply Bool.andb_true_iff in H as [H1 H2].
    apply IHa1 in H1. apply IHa2 in H2. congruence.
  - injection H as -> ->. rewrite !tix_eqb_refl. reflexivity.
  - apply Bool.andb_true_iff in H as [H1 H2].
    apply IHa1 in H1. apply IHa2 in H2. congruence.
  - injection H as -> ->. rewrite !tix_eqb_refl. reflexivity.
  - apply Bool.andb_true_iff in H as [H1 H2].
    apply IHa1 in H1. apply IHa2 in H2. congruence.
  - injection H as -> ->. rewrite !tix_eqb_refl. reflexivity.
  - apply Bool.andb_true_iff in H as [H1 H2].
    apply IHa1 in H1. apply IHa2 in H2. congruence.
  - injection H as -> ->. rewrite !tix_eqb_refl. reflexivity.
  - apply Nat.eqb_eq in H. congruence.
  - injection H as ->. apply Nat.eqb_refl.
Qed.

Fixpoint tix_has_var (v : string) (e : tix_expr) : bool :=
  match e with
  | TixConst _ | TixProgramId _ => false
  | TixVar u => String.eqb u v
  | TixAdd a b | TixSub a b | TixMul a b | TixFloorDiv a b | TixMin a b =>
      tix_has_var v a || tix_has_var v b
  end.

Fixpoint tix_eval_const (e : tix_expr) : option Z :=
  match e with
  | TixConst z => Some z
  | TixVar _ | TixProgramId _ => None
  | TixAdd a b =>
      match tix_eval_const a, tix_eval_const b with
      | Some x, Some y => Some (x + y)%Z
      | _, _ => None
      end
  | TixSub a b =>
      match tix_eval_const a, tix_eval_const b with
      | Some x, Some y => Some (x - y)%Z
      | _, _ => None
      end
  | TixMul a b =>
      match tix_eval_const a, tix_eval_const b with
      | Some x, Some y => Some (x * y)%Z
      | _, _ => None
      end
  | TixFloorDiv a b =>
      match tix_eval_const a, tix_eval_const b with
      | Some x, Some y =>
          if Z.eqb y 0%Z then None else Some (Z.div x y)
      | _, _ => None
      end
  | TixMin a b =>
      match tix_eval_const a, tix_eval_const b with
      | Some x, Some y => Some (Z.min x y)
      | _, _ => None
      end
  end.

Fixpoint tix_simplify (e : tix_expr) : tix_expr :=
  match e with
  | TixConst _ | TixVar _ | TixProgramId _ => e
  | TixAdd a b =>
      let a' := tix_simplify a in
      let b' := tix_simplify b in
      match a', b' with
      | TixConst x, TixConst y => TixConst (x + y)%Z
      | TixConst 0%Z, _ => b'
      | _, TixConst 0%Z => a'
      | _, _ => TixAdd a' b'
      end
  | TixSub a b =>
      let a' := tix_simplify a in
      let b' := tix_simplify b in
      match a', b' with
      | TixConst x, TixConst y => TixConst (x - y)%Z
      | _, TixConst 0%Z => a'
      | _, _ => TixSub a' b'
      end
  | TixMul a b =>
      let a' := tix_simplify a in
      let b' := tix_simplify b in
      match a', b' with
      | TixConst x, TixConst y => TixConst (x * y)%Z
      | TixConst 0%Z, _ => TixConst 0%Z
      | _, TixConst 0%Z => TixConst 0%Z
      | TixConst 1%Z, _ => b'
      | _, TixConst 1%Z => a'
      | _, _ => TixMul a' b'
      end
  | TixFloorDiv a b =>
      let a' := tix_simplify a in
      let b' := tix_simplify b in
      match a', b' with
      | TixConst x, TixConst y =>
          if Z.eqb y 0%Z then TixFloorDiv a' b' else TixConst (Z.div x y)
      | _, TixConst 1%Z => a'
      | _, _ => TixFloorDiv a' b'
      end
  | TixMin a b =>
      let a' := tix_simplify a in
      let b' := tix_simplify b in
      match a', b' with
      | TixConst x, TixConst y => TixConst (Z.min x y)
      | _, _ => TixMin a' b'
      end
  end.

Lemma tix_simplify_has_var : forall v e,
  tix_has_var v (tix_simplify e) = true ->
  tix_has_var v e = true.
Proof.
  intros v e.
  induction e; cbn [tix_simplify tix_has_var]; intro H; try exact H;
    generalize IHe1 IHe2 H; clear IHe1 IHe2 H;
    destruct (tix_simplify e1) as [za| | | | | | |];
    destruct (tix_simplify e2) as [zb| | | | | | |];
    try (destruct za as [|[pa|pa|]|pa]);
    try (destruct zb as [|[pb|pb|]|pb]);
    intros IH1 IH2 H;
    cbn [tix_has_var orb] in H;
    try discriminate;
    try (destruct (Z.eqb _ 0%Z); cbn in H; discriminate);
    try (apply Bool.orb_true_iff in H as [H1 | H2];
         [try discriminate; apply Bool.orb_true_iff; left; apply IH1; exact H1
         |try discriminate; apply Bool.orb_true_iff; right; apply IH2; exact H2]);
    apply Bool.orb_true_iff;
    first [ left; apply IH1; exact H
          | right; apply IH2; exact H ].
Qed.

(** ** 4. Capture-Respecting Index Substitution *)

Fixpoint subst_tix (v : string) (rep : tix_expr) (e : tix_expr) : tix_expr :=
  match e with
  | TixConst _ | TixProgramId _ => e
  | TixVar u => if String.eqb u v then rep else e
  | TixAdd a b => TixAdd (subst_tix v rep a) (subst_tix v rep b)
  | TixSub a b => TixSub (subst_tix v rep a) (subst_tix v rep b)
  | TixMul a b => TixMul (subst_tix v rep a) (subst_tix v rep b)
  | TixFloorDiv a b => TixFloorDiv (subst_tix v rep a) (subst_tix v rep b)
  | TixMin a b => TixMin (subst_tix v rep a) (subst_tix v rep b)
  end.

Definition subst_tix_slice (v : string) (rep : tix_expr) (s : tile_slice) : tile_slice :=
  match s with
  | TisIndex e => TisIndex (subst_tix v rep e)
  | TisRange lo hi => TisRange (subst_tix v rep lo) (subst_tix v rep hi)
  end.

Definition subst_tix_ref (v : string) (rep : tix_expr) (r : tile_ref) : tile_ref :=
  mk_tile_ref (tr_id r) (map (subst_tix_slice v rep) (tr_slices r)).

Definition subst_tix_scalar (v : string) (rep : tix_expr) (sc : tile_scalar) : tile_scalar :=
  match sc with
  | TscInt _ | TscSci _ _ | TscRatio _ _ => sc
  | TscRef r => TscRef (subst_tix_ref v rep r)
  end.

Fixpoint subst_tix_cond (v : string) (rep : tix_expr) (c : tile_cond) : tile_cond :=
  match c with
  | TcondCmp op l r => TcondCmp op (subst_tix v rep l) (subst_tix v rep r)
  | TcondAnd a b => TcondAnd (subst_tix_cond v rep a) (subst_tix_cond v rep b)
  | TcondOr a b => TcondOr (subst_tix_cond v rep a) (subst_tix_cond v rep b)
  end.

(** When substituting [v -> rep] into [TamOnLoopIv iv'] with [iv' = v]:
    - [TixConst 0] specializes to [TamOverwrite];
    - [TixConst k] with [k > 0] specializes to [TamAccum];
    - [TixVar v'] renames to [TamOnLoopIv v']. *)
Definition subst_tix_acc_mode (v : string) (rep : tix_expr) (am : tile_acc_mode)
    : tile_acc_mode :=
  match am with
  | TamOverwrite => TamOverwrite
  | TamAccum => TamAccum
  | TamOnLoopIv iv' =>
      if String.eqb v iv' then
        match tix_eval_const rep with
        | Some k =>
            if Z.eqb k 0%Z then TamOverwrite
            else if (0 <? k)%Z then TamAccum
            else TamOnLoopIv iv'
        | None =>
            match rep with
            | TixVar v' => TamOnLoopIv v'
            | _ => TamOnLoopIv iv'
            end
        end
      else TamOnLoopIv iv'
  end.

Definition tile_stmt_let_shadows (v : string) (st : tile_stmt) : bool :=
  match st with
  | TsLet iv _ => String.eqb iv v
  | _ => false
  end.

Fixpoint subst_tix_stmt (v : string) (rep : tix_expr) (st : tile_stmt) {struct st}
    : tile_stmt :=
  let fix go (xs : list tile_stmt) {struct xs} : list tile_stmt :=
    match xs with
    | [] => []
    | s :: rest =>
        subst_tix_stmt v rep s ::
        (if tile_stmt_let_shadows v s then rest else go rest)
    end in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsCoreBarrier _ => st
  | TsLet iv e => TsLet iv (subst_tix v rep e)
  | TsFor iv lo hi step kind body =>
      TsFor iv (subst_tix v rep lo) (subst_tix v rep hi) (subst_tix v rep step) kind
        (if String.eqb iv v then body else go body)
  | TsIf c tb eb =>
      TsIf (subst_tix_cond v rep c) (go tb) (go eb)
  | TsHbmLoad dst src p f zp =>
      TsHbmLoad (subst_tix_ref v rep dst) (subst_tix_ref v rep src) p f zp
  | TsHbmStore dst src p f =>
      TsHbmStore (subst_tix_ref v rep dst) (subst_tix_ref v rep src) p f
  | TsContraction b acc lhs rhs m k n dt am dr =>
      TsContraction b (subst_tix_ref v rep acc) (subst_tix_ref v rep lhs)
        (subst_tix_ref v rep rhs) m k n dt (subst_tix_acc_mode v rep am) dr
  | TsAccumDrain dst b an m n sc_opt use_se =>
      TsAccumDrain (subst_tix_ref v rep dst) b an m n
        (option_map (subst_tix_scalar v rep) sc_opt) use_se
  | TsTranspose tb tn dst src r c dt be =>
      TsTranspose tb tn (subst_tix_ref v rep dst) (subst_tix_ref v rep src) r c dt be
  | TsRowReduce dst src rop ax p f =>
      TsRowReduce (subst_tix_ref v rep dst) (subst_tix_ref v rep src) rop ax p f
  | TsBroadcastRow dst src p f dt =>
      TsBroadcastRow (subst_tix_ref v rep dst) (subst_tix_ref v rep src) p f dt
  | TsElemBinary dst lhs rhs bop dims =>
      TsElemBinary (subst_tix_ref v rep dst) (subst_tix_ref v rep lhs)
        (subst_tix_ref v rep rhs) bop dims
  | TsElemScalar dst src op0 c0 op1_opt use_se dims =>
      TsElemScalar (subst_tix_ref v rep dst) (subst_tix_ref v rep src) op0
        (subst_tix_scalar v rep c0)
        (option_map (fun p => (fst p, subst_tix_scalar v rep (snd p))) op1_opt)
        use_se dims
  | TsFillScalar dst c0 dims =>
      TsFillScalar (subst_tix_ref v rep dst) (subst_tix_scalar v rep c0) dims
  | TsElemLut dst src lop sc_opt dom_opt ve dims =>
      TsElemLut (subst_tix_ref v rep dst) (subst_tix_ref v rep src) lop
        (option_map (subst_tix_scalar v rep) sc_opt)
        (option_map (fun p => (subst_tix_scalar v rep (fst p),
                               subst_tix_scalar v rep (snd p))) dom_opt)
        ve dims
  | TsElemUnaryExact dst src uop use_se dims =>
      TsElemUnaryExact (subst_tix_ref v rep dst) (subst_tix_ref v rep src) uop use_se dims
  | TsActReduce dst src act bias_opt rop red_dst p f =>
      TsActReduce (subst_tix_ref v rep dst) (subst_tix_ref v rep src) act
        (option_map (subst_tix_ref v rep) bias_opt) rop (subst_tix_ref v rep red_dst)
        p f
  | TsCausalMask dst src w off on_false =>
      TsCausalMask (subst_tix_ref v rep dst) (subst_tix_ref v rep src) w
        (subst_tix v rep off) (subst_tix_scalar v rep on_false)
  | TsAffineScan dst a b init op0 op1 p f =>
      TsAffineScan (subst_tix_ref v rep dst) (subst_tix_ref v rep a)
        (subst_tix_ref v rep b) (subst_tix_ref v rep init) op0 op1 p f
  end.

Fixpoint subst_tix_stmts (v : string) (rep : tix_expr) (stmts : list tile_stmt)
    : list tile_stmt :=
  match stmts with
  | [] => []
  | s :: rest =>
      subst_tix_stmt v rep s ::
      (if tile_stmt_let_shadows v s then rest else subst_tix_stmts v rep rest)
  end.

(** ** 5. Full Index-Variable Mention Queries (Free & Bound Variables) *)

Definition tile_slice_mentions_var (v : string) (s : tile_slice) : bool :=
  match s with
  | TisIndex e => tix_has_var v e
  | TisRange lo hi => tix_has_var v lo || tix_has_var v hi
  end.

Definition tile_ref_mentions_var (v : string) (r : tile_ref) : bool :=
  existsb (tile_slice_mentions_var v) (tr_slices r).

Definition tile_scalar_mentions_var (v : string) (sc : tile_scalar) : bool :=
  match sc with
  | TscRef r => tile_ref_mentions_var v r
  | _ => false
  end.

Definition tile_scalar_opt_mentions_var (v : string) (o : option tile_scalar) : bool :=
  match o with
  | Some sc => tile_scalar_mentions_var v sc
  | None => false
  end.

Fixpoint tile_cond_mentions_var (v : string) (c : tile_cond) : bool :=
  match c with
  | TcondCmp _ l r => tix_has_var v l || tix_has_var v r
  | TcondAnd a b | TcondOr a b =>
      tile_cond_mentions_var v a || tile_cond_mentions_var v b
  end.

Definition tile_acc_mode_mentions_var (v : string) (am : tile_acc_mode) : bool :=
  match am with
  | TamOverwrite | TamAccum => false
  | TamOnLoopIv iv => String.eqb iv v
  end.

(** Returns [true] if index variable [v] appears anywhere (free or bound) in [st]:
    including [TsLet] binders, [TsFor] induction variables and bounds,
    [TamOnLoopIv] accumulation modes, [tile_ref] slices, [TsIf] conditions,
    and [TsCausalMask] offset expressions. *)
Fixpoint tile_stmt_mentions_var (v : string) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => tile_stmt_mentions_var v s || any rest
    end in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsCoreBarrier _ => false
  | TsLet iv e => String.eqb iv v || tix_has_var v e
  | TsFor iv lo hi step _ body =>
      String.eqb iv v || tix_has_var v lo || tix_has_var v hi ||
      tix_has_var v step || any body
  | TsIf cond tb eb =>
      tile_cond_mentions_var v cond || any tb || any eb
  | TsHbmLoad dst src _ _ _ | TsHbmStore dst src _ _
  | TsTranspose _ _ dst src _ _ _ _ | TsRowReduce dst src _ _ _ _
  | TsBroadcastRow dst src _ _ _ | TsElemUnaryExact dst src _ _ _ =>
      tile_ref_mentions_var v dst || tile_ref_mentions_var v src
  | TsContraction _ acc lhs rhs _ _ _ _ am _ =>
      tile_ref_mentions_var v acc || tile_ref_mentions_var v lhs ||
      tile_ref_mentions_var v rhs || tile_acc_mode_mentions_var v am
  | TsAccumDrain dst _ _ _ _ sc_opt _ =>
      tile_ref_mentions_var v dst || tile_scalar_opt_mentions_var v sc_opt
  | TsElemBinary dst lhs rhs _ _ =>
      tile_ref_mentions_var v dst || tile_ref_mentions_var v lhs ||
      tile_ref_mentions_var v rhs
  | TsElemScalar dst src _ c0 op1_opt _ _ =>
      tile_ref_mentions_var v dst || tile_ref_mentions_var v src ||
      tile_scalar_mentions_var v c0 ||
      match op1_opt with
      | Some (_, c1) => tile_scalar_mentions_var v c1
      | None => false
      end
  | TsFillScalar dst c0 _ =>
      tile_ref_mentions_var v dst || tile_scalar_mentions_var v c0
  | TsElemLut dst src _ sc_opt dom_opt _ _ =>
      tile_ref_mentions_var v dst || tile_ref_mentions_var v src ||
      tile_scalar_opt_mentions_var v sc_opt ||
      match dom_opt with
      | Some (lo, hi) => tile_scalar_mentions_var v lo || tile_scalar_mentions_var v hi
      | None => false
      end
  | TsActReduce dst src _ bias_opt _ red_dst _ _ =>
      tile_ref_mentions_var v dst || tile_ref_mentions_var v src ||
      tile_ref_mentions_var v red_dst ||
      match bias_opt with
      | Some b => tile_ref_mentions_var v b
      | None => false
      end
  | TsCausalMask dst src _ off on_false =>
      tile_ref_mentions_var v dst || tile_ref_mentions_var v src ||
      tix_has_var v off || tile_scalar_mentions_var v on_false
  | TsAffineScan dst a b init _ _ _ _ =>
      tile_ref_mentions_var v dst || tile_ref_mentions_var v a ||
      tile_ref_mentions_var v b || tile_ref_mentions_var v init
  end.

Definition tile_stmts_mentions_var (v : string) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_mentions_var v) stmts.

Lemma tile_stmts_mentions_var_app : forall v s1 s2,
  tile_stmts_mentions_var v (s1 ++ s2) =
  tile_stmts_mentions_var v s1 || tile_stmts_mentions_var v s2.
Proof.
  intros v s1 s2. unfold tile_stmts_mentions_var. apply existsb_app.
Qed.

(** ** 6. Hardened Exact-Policy Validator and Soundness *)

(** Exact integer representability in IEEE-754 binary32: [|z| <= 2^24]. *)
Definition int_fp32_exactb (z : Z) : bool :=
  (Z.abs z <=? 16777216)%Z.

(** Exact scientific-notation representability in IEEE-754 binary32:
    non-negative exponent [0 <= e <= 7] and [|m * 10^e| <= 2^24].
    Rejects negative exponents (e.g., [1e-5] or rounded 9-digit TPU literals
    such as [333333333e-9]). *)
Definition sci_fp32_exactb (m e : Z) : bool :=
  (0 <=? e)%Z && (e <=? 7)%Z && int_fp32_exactb (m * Z.pow 10 e)%Z.

(** Exact rational representability in IEEE-754 binary32:
    [den <> 0], reduced numerator satisfies [|n| <= 2^24], and reduced
    denominator [d] is a power of 2 in [[1, 2^126]] (so [n / d] is an exact
    zero or normal binary32 float with zero rounding). *)
Definition ratio_fp32_exactb (num den : Z) : bool :=
  if Z.eqb den 0%Z then false
  else
    let g := Z.gcd num den in
    let n := Z.abs (Z.div num g) in
    let d := Z.abs (Z.div den g) in
    int_fp32_exactb n &&
    (1 <=? d)%Z &&
    (d <=? Z.shiftl 1 126)%Z &&
    Z.eqb (Z.land d (d - 1)) 0%Z.

Definition tile_scalar_val_exact_okb (sv : tile_scalar) : bool :=
  match sv with
  | TscInt z => int_fp32_exactb z
  | TscSci m e => sci_fp32_exactb m e
  | TscRatio num den => ratio_fp32_exactb num den
  | TscRef _ => true
  end.

(** Exact zero-scalar predicate aligned with [sci_fp32_exactb]:
    [TscInt 0] or [TscSci 0 e] with [sci_fp32_exactb 0 e = true] (i.e. [0 <= e <= 7]). *)
Definition tile_scalar_is_zero (sc : tile_scalar) : bool :=
  match sc with
  | TscInt 0%Z => true
  | TscSci 0%Z e => sci_fp32_exactb 0%Z e
  | _ => false
  end.

Lemma tile_scalar_is_zero_exact_okb : forall sc,
  tile_scalar_is_zero sc = true ->
  tile_scalar_val_exact_okb sc = true.
Proof.
  intros [z | m e | n d | r] H; cbn in H |- *; try discriminate.
  - destruct z; try discriminate; reflexivity.
  - destruct m; try discriminate; exact H.
Qed.

Definition tile_bop_exact_okb (bop : tile_bin_op) : bool :=
  match bop with
  | TileBinDiv => false
  | _ => true
  end.

Definition tile_uop_exact_okb (uop : tile_exact_uop) : bool :=
  match uop with
  | TileUnaryNeg | TileUnaryAbs | TileUnarySquare | TileUnaryCopy
  | TileUnaryCast TileF32 => true
  | TileUnarySqrt | TileUnaryCast TileBF16 | TileUnaryCast TileF8E4M3 => false
  end.

Fixpoint tile_stmt_exact_okb (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsContraction _ _ _ _ _ _ _ _ _ _ => false
  | TsElemLut _ _ _ _ _ _ _ => false
  | TsActReduce _ _ _ _ _ _ _ _ => false
  | TsCausalMask _ _ _ _ _ => false
  | TsAffineScan _ _ _ _ _ _ _ _ => false
  | TsTranspose _ _ _ _ _ _ _ bit_exact => bit_exact
  | TsRowReduce _ _ TileRedAdd _ _ f => negb (Nat.ltb 1%nat f)
  | TsElemBinary _ _ _ bop _ => tile_bop_exact_okb bop
  | TsElemScalar _ _ op0 c0 op1_opt _ _ =>
      tile_bop_exact_okb op0 && tile_scalar_val_exact_okb c0 &&
      match op1_opt with
      | None => true
      | Some (b1, c1) => tile_bop_exact_okb b1 && tile_scalar_val_exact_okb c1
      end
  | TsFillScalar _ c0 _ => tile_scalar_val_exact_okb c0
  | TsElemUnaryExact _ _ uop _ _ => tile_uop_exact_okb uop
  | TsAccumDrain _ _ _ _ _ sc_opt _ =>
      match sc_opt with
      | None => true
      | Some sv => tile_scalar_val_exact_okb sv
      end
  | TsFor _ _ _ _ _ body => forallb tile_stmt_exact_okb body
  | TsIf _ tb eb => forallb tile_stmt_exact_okb tb && forallb tile_stmt_exact_okb eb
  | _ => true
  end.

Definition tile_stmts_policy_okb (pol : tile_numerical_policy) (stmts : list tile_stmt)
    : bool :=
  match pol with
  | TilePolicyBounded => true
  | TilePolicyExact => forallb tile_stmt_exact_okb stmts
  end.

Definition tile_program_policy_okb (pol : tile_numerical_policy) (tp : tile_program)
    : bool :=
  tile_stmts_policy_okb pol (tp_body tp).

Inductive tile_stmt_in_stmts (target : tile_stmt) : list tile_stmt -> Prop :=
| TsInHere : forall stmts,
    In target stmts ->
    tile_stmt_in_stmts target stmts
| TsInFor : forall iv lo hi step kind body stmts,
    In (TsFor iv lo hi step kind body) stmts ->
    tile_stmt_in_stmts target body ->
    tile_stmt_in_stmts target stmts
| TsInIfThen : forall cond tb eb stmts,
    In (TsIf cond tb eb) stmts ->
    tile_stmt_in_stmts target tb ->
    tile_stmt_in_stmts target stmts
| TsInIfElse : forall cond tb eb stmts,
    In (TsIf cond tb eb) stmts ->
    tile_stmt_in_stmts target eb ->
    tile_stmt_in_stmts target stmts.

Definition tile_stmt_exact_safe (st : tile_stmt) : Prop :=
  match st with
  | TsContraction _ _ _ _ _ _ _ _ _ _ => False
  | TsElemLut _ _ _ _ _ _ _ => False
  | TsActReduce _ _ _ _ _ _ _ _ => False
  | TsCausalMask _ _ _ _ _ => False
  | TsAffineScan _ _ _ _ _ _ _ _ => False
  | TsTranspose _ _ _ _ _ _ _ bit_exact => bit_exact = true
  | TsRowReduce _ _ TileRedAdd _ _ f => (f <= 1)%nat
  | TsElemBinary _ _ _ bop _ => tile_bop_exact_okb bop = true
  | TsElemScalar _ _ op0 c0 op1_opt _ _ =>
      tile_bop_exact_okb op0 = true /\
      tile_scalar_val_exact_okb c0 = true /\
      match op1_opt with
      | None => True
      | Some (b1, c1) => tile_bop_exact_okb b1 = true /\ tile_scalar_val_exact_okb c1 = true
      end
  | TsFillScalar _ c0 _ => tile_scalar_val_exact_okb c0 = true
  | TsElemUnaryExact _ _ uop _ _ => tile_uop_exact_okb uop = true
  | TsAccumDrain _ _ _ _ _ sc_opt _ =>
      match sc_opt with
      | None => True
      | Some sv => tile_scalar_val_exact_okb sv = true
      end
  | _ => True
  end.

Lemma tile_stmt_exact_okb_safe : forall st,
  tile_stmt_exact_okb st = true ->
  tile_stmt_exact_safe st.
Proof.
  intros st Hok.
  destruct st; cbn in *; try exact I; try discriminate; try exact Hok.
  - destruct scale_opt as [sv|]; [exact Hok | exact I].
  - destruct rop; [|exact I].
    destruct f as [|[|f']]; cbn in Hok; try discriminate; lia.
  - apply Bool.andb_true_iff in Hok as [H01 H2].
    apply Bool.andb_true_iff in H01 as [H0 H1].
    repeat split; try assumption.
    destruct op1_opt as [[b1 c1]|]; [|exact I].
    apply Bool.andb_true_iff in H2. exact H2.
Qed.

Theorem tile_stmts_policy_exact_sound : forall stmts st,
  tile_stmts_policy_okb TilePolicyExact stmts = true ->
  tile_stmt_in_stmts st stmts ->
  tile_stmt_exact_safe st.
Proof.
  intros stmts st Hok Hin.
  induction Hin as [ss Hmem | iv lo hi step kind body ss Hfor Hsub IH
                   | cond tb eb ss Hif Hsub IH | cond tb eb ss Hif Hsub IH].
  - cbn in Hok. rewrite forallb_forall in Hok.
    apply tile_stmt_exact_okb_safe. apply Hok. exact Hmem.
  - cbn in Hok. rewrite forallb_forall in Hok.
    specialize (Hok (TsFor iv lo hi step kind body) Hfor).
    cbn in Hok. apply IH. exact Hok.
  - cbn in Hok. rewrite forallb_forall in Hok.
    specialize (Hok (TsIf cond tb eb) Hif).
    cbn in Hok. apply Bool.andb_true_iff in Hok as [Htb _].
    apply IH. exact Htb.
  - cbn in Hok. rewrite forallb_forall in Hok.
    specialize (Hok (TsIf cond tb eb) Hif).
    cbn in Hok. apply Bool.andb_true_iff in Hok as [_ Heb].
    apply IH. exact Heb.
Qed.

Theorem tile_program_policy_exact_sound : forall tp st,
  tile_program_policy_okb TilePolicyExact tp = true ->
  tile_stmt_in_stmts st (tp_body tp) ->
  tile_stmt_exact_safe st /\
  (forall b a l r m k n dt am dr, st <> TsContraction b a l r m k n dt am dr) /\
  (forall d s lop sc dom ve dims, st <> TsElemLut d s lop sc dom ve dims) /\
  (forall d s act bo rop rd p f, st <> TsActReduce d s act bo rop rd p f) /\
  (forall d s w off fv, st <> TsCausalMask d s w off fv) /\
  (forall d a b init o0 o1 p f, st <> TsAffineScan d a b init o0 o1 p f) /\
  (forall tb tn d s r c dt be, st = TsTranspose tb tn d s r c dt be -> be = true) /\
  (forall d s ax p f, st = TsRowReduce d s TileRedAdd ax p f -> (f <= 1)%nat) /\
  (forall d s uop se dims, st = TsElemUnaryExact d s uop se dims -> tile_uop_exact_okb uop = true) /\
  (forall d l r bop dims, st = TsElemBinary d l r bop dims -> bop <> TileBinDiv).
Proof.
  intros tp st Hok Hin.
  pose proof (tile_stmts_policy_exact_sound (tp_body tp) st Hok Hin) as Hsafe.
  repeat split.
  - exact Hsafe.
  - intros b a l r m k n dt am dr Heq. subst st. exact Hsafe.
  - intros d s lop sc dom ve dims Heq. subst st. exact Hsafe.
  - intros d s act bo rop rd p f Heq. subst st. exact Hsafe.
  - intros d s w off fv Heq. subst st. exact Hsafe.
  - intros d a b init o0 o1 p f Heq. subst st. exact Hsafe.
  - intros tb tn d s r c dt be Heq. subst st. exact Hsafe.
  - intros d s ax p f Heq. subst st. exact Hsafe.
  - intros d s uop se dims Heq. subst st. exact Hsafe.
  - intros d l r bop dims Heq Hdiv. subst st bop. cbn in Hsafe. discriminate.
Qed.

Local Lemma subst_tix_scalar_exact_okb : forall v rep sv,
  tile_scalar_val_exact_okb (subst_tix_scalar v rep sv) = tile_scalar_val_exact_okb sv.
Proof.
  intros v rep []; reflexivity.
Qed.

Local Fixpoint subst_tix_stmt_exact_okb (v : string) (rep : tix_expr) (st : tile_stmt)
    {struct st} :
  tile_stmt_exact_okb (subst_tix_stmt v rep st) = tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - destruct (String.eqb iv v); [reflexivity|].
    induction body as [|hd tl IH]; cbn; [reflexivity|].
    rewrite subst_tix_stmt_exact_okb.
    destruct (tile_stmt_let_shadows v hd); [reflexivity | rewrite IH; reflexivity].
  - f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite subst_tix_stmt_exact_okb.
      destruct (tile_stmt_let_shadows v hd); [reflexivity | rewrite IH; reflexivity].
    + induction else_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite subst_tix_stmt_exact_okb.
      destruct (tile_stmt_let_shadows v hd); [reflexivity | rewrite IH; reflexivity].
  - destruct scale_opt as [sv|]; [apply subst_tix_scalar_exact_okb | reflexivity].
  - rewrite subst_tix_scalar_exact_okb.
    destruct op1_opt as [[b1 c1]|]; [cbn; rewrite subst_tix_scalar_exact_okb |]; reflexivity.
  - apply subst_tix_scalar_exact_okb.
Qed.

Theorem subst_tix_stmts_preserves_exact : forall v rep stmts,
  tile_stmts_policy_okb TilePolicyExact (subst_tix_stmts v rep stmts) =
  tile_stmts_policy_okb TilePolicyExact stmts.
Proof.
  intros v rep stmts. cbn.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite subst_tix_stmt_exact_okb.
  destruct (tile_stmt_let_shadows v s); [reflexivity | rewrite IH; reflexivity].
Qed.

(** ** 7. Program Queries & LUT Obligations *)

Fixpoint tile_stmt_has_contraction (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsContraction _ _ _ _ _ _ _ _ _ _ => true
  | TsFor _ _ _ _ _ body => existsb tile_stmt_has_contraction body
  | TsIf _ tb eb => existsb tile_stmt_has_contraction tb || existsb tile_stmt_has_contraction eb
  | _ => false
  end.

Definition tile_program_has_contraction (tp : tile_program) : bool :=
  existsb tile_stmt_has_contraction (tp_body tp).

Fixpoint tile_stmt_has_fp8_contraction (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsContraction _ _ _ _ _ _ _ TileF8E4M3 _ _ => true
  | TsContraction _ _ _ _ _ _ _ _ _ true => true
  | TsFor _ _ _ _ _ body => existsb tile_stmt_has_fp8_contraction body
  | TsIf _ tb eb =>
      existsb tile_stmt_has_fp8_contraction tb || existsb tile_stmt_has_fp8_contraction eb
  | _ => false
  end.

Definition tile_program_has_fp8_contraction (tp : tile_program) : bool :=
  existsb tile_stmt_has_fp8_contraction (tp_body tp).

Fixpoint tile_stmt_has_lut (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsElemLut _ _ _ _ _ _ _ => true
  | TsActReduce _ _ act _ _ _ _ _ =>
      match act with
      | TactCopy | TactSquare => false
      | _ => true
      end
  | TsFor _ _ _ _ _ body => existsb tile_stmt_has_lut body
  | TsIf _ tb eb => existsb tile_stmt_has_lut tb || existsb tile_stmt_has_lut eb
  | _ => false
  end.

Definition tile_program_has_lut (tp : tile_program) : bool :=
  existsb tile_stmt_has_lut (tp_body tp).

Definition tile_act_kind_lut_obligations (act : tile_act_kind) : list tile_lut_op :=
  match act with
  | TactExp => [TileLutExp]
  | TactTanh => [TileLutTanh]
  | TactSilu => [TileLutSilu]
  | TactRsqrt => [TileLutRsqrt]
  | TactRecip => [TileLutRecip]
  | TactSqrt | TactSquare | TactCopy => []
  end.

Fixpoint tile_stmt_lut_obligations (st : tile_stmt) {struct st} : list tile_lut_op :=
  match st with
  | TsElemLut _ _ lop _ _ _ _ => [lop]
  | TsActReduce _ _ act _ _ _ _ _ => tile_act_kind_lut_obligations act
  | TsFor _ _ _ _ _ body => flat_map tile_stmt_lut_obligations body
  | TsIf _ tb eb =>
      flat_map tile_stmt_lut_obligations tb ++ flat_map tile_stmt_lut_obligations eb
  | _ => []
  end.

Definition tile_stmts_lut_obligations (stmts : list tile_stmt) : list tile_lut_op :=
  flat_map tile_stmt_lut_obligations stmts.

Definition tile_program_lut_obligations (tp : tile_program) : list tile_lut_op :=
  tile_stmts_lut_obligations (tp_body tp).

Local Fixpoint tile_stmt_exact_no_lut_obligations (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb st = true ->
  tile_stmt_lut_obligations st = [].
Proof.
  destruct st; cbn; intro H; try reflexivity; try discriminate.
  - induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    rewrite (tile_stmt_exact_no_lut_obligations hd H1), (IH H2). reflexivity.
  - apply Bool.andb_true_iff in H as [Ht He].
    assert (H1 : flat_map tile_stmt_lut_obligations then_b = []).
    { induction then_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in Ht as [Ha Hb].
      rewrite (tile_stmt_exact_no_lut_obligations hd Ha), (IH Hb). reflexivity. }
    assert (H2 : flat_map tile_stmt_lut_obligations else_b = []).
    { induction else_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in He as [Ha Hb].
      rewrite (tile_stmt_exact_no_lut_obligations hd Ha), (IH Hb). reflexivity. }
    rewrite H1, H2. reflexivity.
Qed.

Theorem tile_program_exact_no_lut_obligations : forall tp,
  tile_program_policy_okb TilePolicyExact tp = true ->
  tile_program_lut_obligations tp = [].
Proof.
  intro tp. unfold tile_program_policy_okb, tile_program_lut_obligations,
    tile_stmts_lut_obligations. cbn.
  induction (tp_body tp) as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [Hs Hr].
  rewrite (tile_stmt_exact_no_lut_obligations s Hs), (IH Hr). reflexivity.
Qed.

Local Fixpoint tile_stmt_exact_no_lut (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb st = true ->
  tile_stmt_has_lut st = false.
Proof.
  destruct st; cbn; intro H; try reflexivity; try discriminate.
  - induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    rewrite (tile_stmt_exact_no_lut hd H1), (IH H2). reflexivity.
  - apply Bool.andb_true_iff in H as [Ht He].
    assert (H1 : existsb tile_stmt_has_lut then_b = false).
    { induction then_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in Ht as [Ha Hb].
      rewrite (tile_stmt_exact_no_lut hd Ha), (IH Hb). reflexivity. }
    assert (H2 : existsb tile_stmt_has_lut else_b = false).
    { induction else_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in He as [Ha Hb].
      rewrite (tile_stmt_exact_no_lut hd Ha), (IH Hb). reflexivity. }
    rewrite H1, H2. reflexivity.
Qed.

Theorem tile_program_exact_no_lut : forall tp,
  tile_program_policy_okb TilePolicyExact tp = true ->
  tile_program_has_lut tp = false.
Proof.
  intro tp. unfold tile_program_policy_okb, tile_program_has_lut. cbn.
  induction (tp_body tp) as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [Hs Hr].
  rewrite (tile_stmt_exact_no_lut s Hs), (IH Hr). reflexivity.
Qed.

Local Fixpoint tile_stmt_exact_no_contraction (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb st = true ->
  tile_stmt_has_contraction st = false.
Proof.
  destruct st; cbn; intro H; try reflexivity; try discriminate.
  - induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    rewrite (tile_stmt_exact_no_contraction hd H1), (IH H2). reflexivity.
  - apply Bool.andb_true_iff in H as [Ht He].
    assert (H1 : existsb tile_stmt_has_contraction then_b = false).
    { induction then_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in Ht as [Ha Hb].
      rewrite (tile_stmt_exact_no_contraction hd Ha), (IH Hb). reflexivity. }
    assert (H2 : existsb tile_stmt_has_contraction else_b = false).
    { induction else_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in He as [Ha Hb].
      rewrite (tile_stmt_exact_no_contraction hd Ha), (IH Hb). reflexivity. }
    rewrite H1, H2. reflexivity.
Qed.

Theorem tile_program_exact_no_contraction : forall tp,
  tile_program_policy_okb TilePolicyExact tp = true ->
  tile_program_has_contraction tp = false.
Proof.
  intro tp. unfold tile_program_policy_okb, tile_program_has_contraction. cbn.
  induction (tp_body tp) as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [Hs Hr].
  rewrite (tile_stmt_exact_no_contraction s Hs), (IH Hr). reflexivity.
Qed.

(** ** 8. Hardened Exact-Policy Positive & Negative Controls *)

Theorem exact_policy_scalar_and_op_controls :
  (* Exact scalars accepted *)
  tile_scalar_val_exact_okb (TscInt 16777216%Z) = true /\
  tile_scalar_val_exact_okb (TscInt (-16777216)%Z) = true /\
  tile_scalar_val_exact_okb (TscSci 1%Z 7%Z) = true /\
  tile_scalar_val_exact_okb (TscRatio (-1)%Z 2%Z) = true /\
  tile_scalar_val_exact_okb (TscRatio 0%Z 3%Z) = true /\
  (* Inexact scalars rejected *)
  tile_scalar_val_exact_okb (TscInt 16777217%Z) = false /\
  tile_scalar_val_exact_okb (TscSci 1%Z (-5)%Z) = false /\
  tile_scalar_val_exact_okb (TscSci 333333333%Z (-9)%Z) = false /\
  tile_scalar_val_exact_okb (TscSci 2%Z 7%Z) = false /\
  tile_scalar_val_exact_okb (TscRatio 1%Z 3%Z) = false /\
  tile_scalar_val_exact_okb (TscRatio 16777217%Z 2%Z) = false /\
  tile_scalar_val_exact_okb (TscRatio 1%Z (Z.shiftl 1 127)) = false /\
  tile_scalar_val_exact_okb (TscRatio 1%Z 0%Z) = false /\
  (* Narrowing casts, sqrt, and affine scan rejected; widening to F32 accepted *)
  tile_uop_exact_okb (TileUnaryCast TileF32) = true /\
  tile_uop_exact_okb (TileUnaryCast TileBF16) = false /\
  tile_uop_exact_okb (TileUnaryCast TileF8E4M3) = false /\
  tile_uop_exact_okb TileUnarySqrt = false /\
  tile_stmt_exact_okb
    (TsAffineScan (tile_var_ref 0%nat "d"%string) (tile_var_ref 1%nat "a"%string)
       (tile_var_ref 2%nat "b"%string) (tile_var_ref 3%nat "i"%string)
       TileBinMul TileBinAdd 128%nat 128%nat) = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
