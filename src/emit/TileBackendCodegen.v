(** * Thin Mechanical Tile Backend Translator & Semantic Refinement for AWS Trainium & Google TPU (Layer 2 — Kcert.Emit)

    Pure mechanical 1-to-1 translation from verified, allocated Layer 1
    [TileKernelIR.tile_program] + [TileProgramAlloc.tile_program_placement]
    into typed [NkiAtomicPrinter.nki_kernel] (AWS Trainium [trn1@v0] / [trn2@v0])
    and [MosaicAtomicPrinter.mosaic_kernel] (Google TPU [tpu_v5e@v0] / [tpu_v6e@v0])
    ASTs, with machine-checked big-step operational refinement theorems
    ([lower_stmts_nki_refines], [lower_stmts_mos_refines],
     [compile_tile_program_to_artifact_sound]) connecting emitted atomic backend
    programs back to [AtomicTileSemantics.eval_tile_stmts].

    Minimal-TCB & architectural invariants:
    - ZERO workload-specific builders, fusion logic, or scheduling heuristics.
    - ZERO raw NKI Python strings and ZERO raw Mosaic MLIR strings are
      constructed in this module.
    - All code and JSON manifests are emitted EXCLUSIVELY via
      [emit_verified_nki_kernel] and [emit_verified_mosaic_kernel].
    - Policy validation and premise extraction run directly over the lowered
      atomic backend ASTs (and Layer 1 [tile_program_policy_okb]).

    Zero axioms. Zero [Admitted]. Zero [Reals]. Strict Layer 2 compliance. *)

From Stdlib Require Import Strings.String Strings.Ascii Lists.List ZArith.ZArith
  Bool.Bool Arith.PeanoNat Floats.SpecFloat Lia.
From Kcert.Spec.ir Require Import FloatingCompute.
From Kcert.Spec.target Require Import
  Baseline TrnScratchpad TrnTileLifecycle Trn2Extensions TpuScratchpad TpuDmaLifecycle.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Analyses.trainium Require Import TrnLifecycleTheory.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileKernelIR AtomicTileSemantics TileProgramAlloc.
From Kcert.Emit Require Import
  NormalizedPrinter NkiAtomicPrinter MosaicAtomicPrinter AtomicBackendSemantics.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(** ** 1. Compiled Artifact Record & Shared Utilities *)

Record compiled_tile_artifact : Type := mk_compiled_tile_artifact {
  cta_backend : string;
  cta_artifact_ext : string;
  cta_code : string;
  cta_manifest_json : string;
  cta_policy : string;
  cta_lnc_cores : Z;
  cta_premises : list string;
  cta_discarded_bufs : list nat;
  cta_arg_bufs : list nat;
  cta_write_bufs : list nat;
  cta_scalar_arg_positions : list nat
}.

Definition tile_ref_scalar_param_ids (r : tile_ref) : list nat :=
  match tr_id r with
  | TbrScalarParam pid _ => [pid]
  | _ => []
  end.

Definition tile_ref_opt_scalar_param_ids (o : option tile_ref) : list nat :=
  match o with
  | Some r => tile_ref_scalar_param_ids r
  | None => []
  end.

Definition tile_scalar_param_ids (sc : tile_scalar) : list nat :=
  match sc with
  | TscRef r => tile_ref_scalar_param_ids r
  | _ => []
  end.

Definition tile_scalar_opt_param_ids (o : option tile_scalar) : list nat :=
  match o with
  | Some sc => tile_scalar_param_ids sc
  | None => []
  end.

Definition tile_op_scalar_opt_param_ids (o : option (tile_bin_op * tile_scalar)) : list nat :=
  match o with
  | Some (_, sc) => tile_scalar_param_ids sc
  | None => []
  end.

Definition tile_dom_opt_param_ids (o : option (tile_scalar * tile_scalar)) : list nat :=
  match o with
  | Some (lo, hi) => tile_scalar_param_ids lo ++ tile_scalar_param_ids hi
  | None => []
  end.

Fixpoint tile_stmt_scalar_param_ids_raw (st : tile_stmt) {struct st} : list nat :=
  let fix go (xs : list tile_stmt) {struct xs} : list nat :=
    match xs with [] => [] | s :: r => tile_stmt_scalar_param_ids_raw s ++ go r end in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsLet _ _ | TsCoreBarrier _ => []
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | TsHbmLoad dst src _ _ _ | TsHbmStore dst src _ _
  | TsTranspose _ _ dst src _ _ _ _ | TsRowReduce dst src _ _ _ _
  | TsBroadcastRow dst src _ _ _ | TsElemUnaryExact dst src _ _ _ =>
      tile_ref_scalar_param_ids dst ++ tile_ref_scalar_param_ids src
  | TsContraction _ acc_ref lhs rhs _ _ _ _ _ _ =>
      tile_ref_scalar_param_ids acc_ref ++
      tile_ref_scalar_param_ids lhs ++
      tile_ref_scalar_param_ids rhs
  | TsAccumDrain dst _ _ _ _ sc_opt _ =>
      tile_ref_scalar_param_ids dst ++ tile_scalar_opt_param_ids sc_opt
  | TsElemBinary dst lhs rhs _ _ =>
      tile_ref_scalar_param_ids dst ++
      tile_ref_scalar_param_ids lhs ++
      tile_ref_scalar_param_ids rhs
  | TsElemScalar dst src _ c0 op1_opt _ _ =>
      tile_ref_scalar_param_ids dst ++
      tile_ref_scalar_param_ids src ++
      tile_scalar_param_ids c0 ++
      tile_op_scalar_opt_param_ids op1_opt
  | TsFillScalar dst c0 _ =>
      tile_ref_scalar_param_ids dst ++ tile_scalar_param_ids c0
  | TsElemLut dst src _ sc_opt dom_opt _ _ =>
      tile_ref_scalar_param_ids dst ++
      tile_ref_scalar_param_ids src ++
      tile_scalar_opt_param_ids sc_opt ++
      tile_dom_opt_param_ids dom_opt
  | TsActReduce dst src _ bias_opt _ red_dst _ _ =>
      tile_ref_scalar_param_ids dst ++
      tile_ref_scalar_param_ids src ++
      tile_ref_opt_scalar_param_ids bias_opt ++
      tile_ref_scalar_param_ids red_dst
  | TsCausalMask dst src _ _ fv =>
      tile_ref_scalar_param_ids dst ++
      tile_ref_scalar_param_ids src ++
      tile_scalar_param_ids fv
  | TsAffineScan dst a_ref b_ref init_ref _ _ _ _ =>
      tile_ref_scalar_param_ids dst ++
      tile_ref_scalar_param_ids a_ref ++
      tile_ref_scalar_param_ids b_ref ++
      tile_ref_scalar_param_ids init_ref
  end.

Fixpoint insert_nat_sorted_dedup (x : nat) (xs : list nat) : list nat :=
  match xs with
  | [] => [x]
  | y :: rest =>
      if Nat.ltb x y then x :: y :: rest
      else if Nat.eqb x y then y :: rest
      else y :: insert_nat_sorted_dedup x rest
  end.

Definition sort_dedup_nats (xs : list nat) : list nat :=
  fold_right insert_nat_sorted_dedup [] xs.

Definition collect_tile_scalar_param_ids (stmts : list tile_stmt) : list nat :=
  sort_dedup_nats (flat_map tile_stmt_scalar_param_ids_raw stmts).

Fixpoint map_option {A B : Type} (f : A -> option B) (xs : list A) : option (list B) :=
  match xs with
  | [] => Some []
  | x :: rest =>
      match f x, map_option f rest with
      | Some y, Some ys => Some (y :: ys)
      | _, _ => None
      end
  end.

Definition ratio_to_mosaic_float (num den : Z) : mosaic_float :=
  let scale12 : Z := 1000000000000%Z in
  let neg := xorb (num <? 0)%Z (den <? 0)%Z in
  let anum := Z.abs num in
  let aden := Z.abs den in
  let mag : Z := ((anum * scale12 + aden / 2) / aden)%Z in
  let scaled : Z := if neg then (-mag)%Z else mag in
  MfltSci scaled (-12)%Z.

Lemma ratio_to_mosaic_float_neg_half :
  ratio_to_mosaic_float (-1)%Z 2%Z = MfltSci (-500000000000)%Z (-12)%Z /\
  ratio_to_mosaic_float 1%Z (-2)%Z = MfltSci (-500000000000)%Z (-12)%Z /\
  ratio_to_mosaic_float (-2)%Z 3%Z = MfltSci (-666666666667)%Z (-12)%Z /\
  render_mosaic_float (ratio_to_mosaic_float (-1)%Z 2%Z) = "-500000000000e-12"%string.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition tile_buf_ref_name (b : tile_buf_ref) : string :=
  match b with
  | TbrHbm _ v | TbrTile _ v | TbrAccum _ v | TbrScalarParam _ v => v
  end.

Definition is_hbm_refb (r : tile_ref) : bool :=
  match tr_id r with TbrHbm _ _ => true | _ => false end.

Definition is_tile_refb (r : tile_ref) : bool :=
  match tr_id r with TbrTile _ _ => true | _ => false end.

Definition tile_ref_tile_id_name (r : tile_ref) : option (nat * string) :=
  match tr_id r with
  | TbrTile tid v => Some (tid, v)
  | _ => None
  end.

Definition tile_ref_unsliced_tile_id_name (r : tile_ref) : option (nat * string) :=
  match tr_id r, tr_slices r with
  | TbrTile tid v, [] => Some (tid, v)
  | _, _ => None
  end.

Definition tile_ref_unsliced_accum_name (r : tile_ref) : option string :=
  match tr_id r, tr_slices r with
  | TbrAccum _ v, [] => Some v
  | _, _ => None
  end.

Definition nki_scalar_space_okb (sc : tile_scalar) : bool :=
  match sc with
  | TscRef r => is_tile_refb r
  | _ => true
  end.

Definition opt_dims_eqb (a b : option (nat * nat)) : bool :=
  match a, b with
  | None, None => true
  | Some (p1, f1), Some (p2, f2) => Nat.eqb p1 p2 && Nat.eqb f1 f2
  | _, _ => false
  end.

Lemma opt_dims_eqb_eq : forall a b,
  opt_dims_eqb a b = true -> a = b.
Proof.
  intros [ [p1 f1] | ] [ [p2 f2] | ] H; cbn in H; try discriminate; try reflexivity.
  apply Bool.andb_true_iff in H as [Hp Hf].
  apply Nat.eqb_eq in Hp. apply Nat.eqb_eq in Hf. subst. reflexivity.
Qed.

(** Index-expression helpers guaranteeing exact bidirectional [tix_simplify]
    and loop-invariance checks. *)

Definition tix_is_const (e : tix_expr) : bool :=
  match e with TixConst _ => true | _ => false end.

Definition tix_is_const_zero (e : tix_expr) : bool :=
  match e with TixConst 0%Z => true | _ => false end.

Fixpoint tix_no_zero_mulb (e : tix_expr) : bool :=
  match e with
  | TixConst _ | TixVar _ | TixProgramId _ => true
  | TixMul a b =>
      tix_no_zero_mulb a && tix_no_zero_mulb b &&
      (negb (tix_is_const_zero (tix_simplify a)) || tix_is_const (tix_simplify b)) &&
      (negb (tix_is_const_zero (tix_simplify b)) || tix_is_const (tix_simplify a))
  | TixAdd a b | TixSub a b | TixFloorDiv a b | TixMin a b =>
      tix_no_zero_mulb a && tix_no_zero_mulb b
  end.

Local Lemma opt_bind_id_eq : forall (o : option Z) (f : Z -> Z),
  (forall z, f z = z) ->
  o = match o with Some z => Some (f z) | None => None end.
Proof.
  intros [z|] f Hf; [f_equal; symmetry; apply Hf | reflexivity].
Qed.

Lemma eval_tix_simplify_exact : forall env pid e,
  tix_no_zero_mulb e = true ->
  eval_tix env pid (tix_simplify e) = eval_tix env pid e.
Proof.
  intros env pid e. induction e; cbn [tix_no_zero_mulb tix_simplify]; intro H;
    try reflexivity.
  - (* TixAdd *)
    apply Bool.andb_true_iff in H as [H1 H2].
    specialize (IHe1 H1). specialize (IHe2 H2).
    cbn [eval_tix]. rewrite <- IHe1, <- IHe2.
    set (a' := tix_simplify e1). set (b' := tix_simplify e2).
    destruct a' as [z1| | | | | | |]; destruct b' as [z2| | | | | | |];
      try destruct z1; try destruct z2;
      try reflexivity;
      try (change (eval_tix env pid (TixConst ?c)) with (Some c); cbn iota;
           try reflexivity;
           first [ apply (opt_bind_id_eq _ (fun z => (0 + z)%Z)); intro; lia
                 | apply (opt_bind_id_eq _ (fun z => (z + 0)%Z)); intro; lia ]).
  - (* TixSub *)
    apply Bool.andb_true_iff in H as [H1 H2].
    specialize (IHe1 H1). specialize (IHe2 H2).
    cbn [eval_tix]. rewrite <- IHe1, <- IHe2.
    set (a' := tix_simplify e1). set (b' := tix_simplify e2).
    destruct a' as [z1| | | | | | |]; destruct b' as [z2| | | | | | |];
      try destruct z2; try reflexivity;
      change (eval_tix env pid (TixConst ?c)) with (Some c); cbn iota;
      try reflexivity;
      apply (opt_bind_id_eq _ (fun z => (z - 0)%Z)); intro; lia.
  - (* TixMul *)
    repeat rewrite Bool.andb_true_iff in H.
    destruct H as [[[H1 H2] Hz1] Hz2].
    specialize (IHe1 H1). specialize (IHe2 H2).
    cbn [eval_tix]. rewrite <- IHe1, <- IHe2.
    set (a' := tix_simplify e1) in *. set (b' := tix_simplify e2) in *.
    destruct a' as [z1| | | | | | |]; destruct b' as [z2| | | | | | |];
      try (destruct z1 as [|p1|p1]; [cbn in Hz1; try discriminate|try destruct p1|]);
      try (destruct z2 as [|p2|p2]; [cbn in Hz2; try discriminate|try destruct p2|]);
      try reflexivity;
      change (eval_tix env pid (TixConst ?c)) with (Some c); cbn iota;
      try reflexivity;
      first [ apply (opt_bind_id_eq _ (fun z => (1 * z)%Z)); intro; lia
            | apply (opt_bind_id_eq _ (fun z => (z * 1)%Z)); intro; lia ].
  - (* TixFloorDiv *)
    apply Bool.andb_true_iff in H as [H1 H2].
    specialize (IHe1 H1). specialize (IHe2 H2).
    cbn [eval_tix]. rewrite <- IHe1, <- IHe2.
    set (a' := tix_simplify e1). set (b' := tix_simplify e2).
    destruct a' as [z1| | | | | | |]; destruct b' as [z2| | | | | | |];
      try (destruct z2 as [|p2|p2]; [|try destruct p2|]);
      try reflexivity;
      try (destruct (Z.eqb _ 0%Z) eqn:Hz0;
           [ cbn [eval_tix]; rewrite Hz0; reflexivity
           | change (eval_tix env pid (TixConst ?c)) with (Some c); cbn iota;
             rewrite Hz0; reflexivity ]);
      change (eval_tix env pid (TixConst 1%Z)) with (Some 1%Z); cbn iota;
      apply (opt_bind_id_eq _ (fun z => Z.div z 1%Z)); intro; apply Z.div_1_r.
  - (* TixMin *)
    apply Bool.andb_true_iff in H as [H1 H2].
    specialize (IHe1 H1). specialize (IHe2 H2).
    cbn [eval_tix]. rewrite <- IHe1, <- IHe2.
    destruct (tix_simplify e1) as [z1| | | | | | |];
    destruct (tix_simplify e2) as [z2| | | | | | |]; reflexivity.
Qed.

Lemma tix_eval_const_sound : forall env pid e z0,
  tix_eval_const e = Some z0 ->
  eval_tix env pid e = Some z0.
Proof.
  intros env pid e. induction e; intros z0 H; cbn in H |- *;
    try exact H; try discriminate.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). exact H.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). exact H.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). exact H.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). exact H.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). exact H.
Qed.

Lemma tix_eval_const_simplify : forall e z0,
  tix_eval_const e = Some z0 ->
  tix_simplify e = TixConst z0.
Proof.
  induction e; intros z0 H; cbn in H |- *; try discriminate.
  - congruence.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    injection H as <-.
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). destruct x, y; reflexivity.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    injection H as <-.
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). destruct x, y; reflexivity.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    injection H as <-.
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl).
    destruct x as [|px|px], y as [|py|py]; try destruct px; try destruct py; reflexivity.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    destruct (Z.eqb y 0%Z) eqn:Hy; [discriminate|].
    injection H as <-.
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl).
    destruct y as [|py|py]; [discriminate | destruct py |]; cbn in Hy |- *; reflexivity.
  - destruct (tix_eval_const e1) as [x|] eqn:E1; [|discriminate].
    destruct (tix_eval_const e2) as [y|] eqn:E2; [|discriminate].
    injection H as <-.
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). reflexivity.
Qed.

Fixpoint tix_vars (e : tix_expr) : list string :=
  match e with
  | TixConst _ | TixProgramId _ => []
  | TixVar u => [u]
  | TixAdd a b | TixSub a b | TixMul a b | TixFloorDiv a b | TixMin a b =>
      tix_vars a ++ tix_vars b
  end.

Lemma tix_has_var_in_vars : forall v e,
  tix_has_var v e = true -> In v (tix_vars e).
Proof.
  intros v e. induction e; cbn; intro H; try discriminate.
  - apply String.eqb_eq in H. left. exact H.
  - apply Bool.orb_true_iff in H as [H|H]; apply in_or_app; [left; auto | right; auto].
  - apply Bool.orb_true_iff in H as [H|H]; apply in_or_app; [left; auto | right; auto].
  - apply Bool.orb_true_iff in H as [H|H]; apply in_or_app; [left; auto | right; auto].
  - apply Bool.orb_true_iff in H as [H|H]; apply in_or_app; [left; auto | right; auto].
  - apply Bool.orb_true_iff in H as [H|H]; apply in_or_app; [left; auto | right; auto].
Qed.

Definition tix_vars_free_of_bodyb (iv : string) (body : list tile_stmt) (e : tix_expr) : bool :=
  forallb (fun v => negb (String.eqb v iv) && negb (tile_stmts_binds_var v body)) (tix_vars e).

Lemma tix_vars_free_of_bodyb_spec : forall iv body e v,
  tix_vars_free_of_bodyb iv body e = true ->
  tix_has_var v e = true ->
  v <> iv /\ tile_stmts_binds_var v body = false.
Proof.
  intros iv body e v Hfree Hhas.
  unfold tix_vars_free_of_bodyb in Hfree.
  rewrite forallb_forall in Hfree.
  specialize (Hfree v (tix_has_var_in_vars v e Hhas)).
  apply Bool.andb_true_iff in Hfree as [Hne Hnb].
  apply Bool.negb_true_iff in Hne. apply String.eqb_neq in Hne.
  apply Bool.negb_true_iff in Hnb.
  split; assumption.
Qed.

(** ** 2. Policy Gates & Premise Extraction Directly Over Lowered Atomic ASTs (Hardened H1 & L2) *)

Fixpoint nki_stmt_has_matmul (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => nki_stmt_has_matmul s || go r end in
  match st with
  | NsMatmul _ _ _ _ _ _ | NsMatmulLoopStep _ _ _ _ _ _ => true
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

Definition ratio_exact_12_decb (num den : Z) : bool :=
  ratio_fp32_exactb num den &&
  (Z.modulo (Z.abs num * 1000000000000%Z) (Z.abs den) =? 0)%Z.

(** Hardened H1: NKI scalar exactness uses exact IEEE-754 binary32 bounds from [TileKernelIR]. *)
Definition nki_scalar_exact_okb (sv : nki_scalar_val) : bool :=
  match sv with
  | NsvInt z => int_fp32_exactb z
  | NsvSci m e => sci_fp32_exactb m e
  | NsvRatio num den => ratio_fp32_exactb num den
  | NsvTensor _ => true
  end.

(** Hardened H1: Mosaic scalar exactness uses exact binary32 bounds AND 12-decimal exactness
    for lowered rational literals. *)
Definition tile_scalar_mos_exact_okb (sc : tile_scalar) : bool :=
  match sc with
  | TscInt z => int_fp32_exactb z
  | TscSci m e => sci_fp32_exactb m e
  | TscRatio num den => ratio_fp32_exactb num den && ratio_exact_12_decb num den
  | TscRef _ => true
  end.

Fixpoint tile_stmt_mos_exact_okb (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsFor _ _ _ _ _ body => forallb tile_stmt_mos_exact_okb body
  | TsIf _ tb eb => forallb tile_stmt_mos_exact_okb tb && forallb tile_stmt_mos_exact_okb eb
  | TsAccumDrain _ _ _ _ _ sc_opt _ =>
      match sc_opt with Some sc => tile_scalar_mos_exact_okb sc | None => true end
  | TsElemScalar _ _ _ c0 op1_opt _ _ =>
      tile_scalar_mos_exact_okb c0 &&
      match op1_opt with Some (_, c1) => tile_scalar_mos_exact_okb c1 | None => true end
  | TsBroadcastRow _ _ _ _ _ => true
  | TsFillScalar _ c0 _ => tile_scalar_mos_exact_okb c0
  | TsElemLut _ _ _ sc_opt dom_opt _ _ =>
      match sc_opt with Some sc => tile_scalar_mos_exact_okb sc | None => true end &&
      match dom_opt with
      | Some (lo, hi) => tile_scalar_mos_exact_okb lo && tile_scalar_mos_exact_okb hi
      | None => true
      end
  | TsCausalMask _ _ _ _ fv => tile_scalar_mos_exact_okb fv
  | _ => true
  end.

Definition nki_dtype_bytes (dt : nki_dtype) : nat :=
  match dt with
  | NkiF32 => 4%nat
  | NkiBF16 => 2%nat
  | NkiF8E4M3 => 1%nat
  end.

Fixpoint nki_lookup_sbuf_dtype (env : list (string * nki_dtype)) (v : string)
    : option nki_dtype :=
  match env with
  | [] => None
  | (k, dt) :: rest => if String.eqb k v then Some dt else nki_lookup_sbuf_dtype rest v
  end.

Definition nki_dtype_is_fp8b (dt : nki_dtype) : bool :=
  match dt with NkiF8E4M3 => true | _ => false end.

Definition nki_ref_is_fp8b (env : list (string * nki_dtype)) (r : nki_tensor_ref) : bool :=
  match nki_lookup_sbuf_dtype env (ntr_var r) with
  | Some dt => nki_dtype_is_fp8b dt
  | None => false
  end.

Definition nki_matmul_is_fp8b (env : list (string * nki_dtype))
    (stat mov : nki_tensor_ref) (dr : bool) : bool :=
  dr || nki_ref_is_fp8b env stat || nki_ref_is_fp8b env mov.

(** Fix L2: [nki_stmt_matmul_kinds] merges [NsIfGuard] branch environments
    ([e_tb ++ e_eb]) so SBUF dtypes allocated in either branch remain visible
    to subsequent statements. *)
Fixpoint nki_stmt_matmul_kinds (env : list (string * nki_dtype)) (st : nki_stmt)
    {struct st} : bool * bool * list (string * nki_dtype) :=
  let fix go (e : list (string * nki_dtype)) (xs : list nki_stmt) {struct xs}
      : bool * bool * list (string * nki_dtype) :=
    match xs with
    | [] => (false, false, e)
    | s :: r =>
        let '(bf1, fp1, e1) := nki_stmt_matmul_kinds e s in
        let '(bf2, fp2, e2) := go e1 r in
        (bf1 || bf2, fp1 || fp2, e2)
    end in
  match st with
  | NsSbufAlloc _ var _ dt _ | NsSbufAllocNd _ var _ _ dt _ =>
      (false, false, (var, dt) :: env)
  | NsMatmul _ _ stat mov _ dr | NsMatmulLoopStep _ _ _ stat mov dr =>
      let is_fp8 := nki_matmul_is_fp8b env stat mov dr in
      (negb is_fp8, is_fp8, env)
  | NsFor _ _ body =>
      let '(bf, fp, e_b) := go env body in (bf, fp, e_b)
  | NsIfGuard _ tb eb =>
      let '(bf1, fp1, e_tb) := go env tb in
      let '(bf2, fp2, e_eb) := go env eb in
      (bf1 || bf2, fp1 || fp2, e_tb ++ e_eb)
  | _ => (false, false, env)
  end.

Fixpoint nki_stmts_matmul_kinds (env : list (string * nki_dtype)) (xs : list nki_stmt)
    : bool * bool * list (string * nki_dtype) :=
  match xs with
  | [] => (false, false, env)
  | s :: r =>
      let '(bf1, fp1, e1) := nki_stmt_matmul_kinds env s in
      let '(bf2, fp2, e2) := nki_stmts_matmul_kinds e1 r in
      (bf1 || bf2, fp1 || fp2, e2)
  end.

Fixpoint nki_stmt_has_lut (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => nki_stmt_has_lut s || go r end in
  match st with
  | NsActivation _ _ op _ | NsActivationReduce _ _ op _ _ _ =>
      match op with
      | NkiActCopy | NkiActSquare => false
      | _ => true
      end
  | NsReciprocal _ _ _ => true
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

(** Hardened H1: tracks allocated SBUF dtypes to reject narrowing casts
    ([NsSbufCopy] F32->BF16/FP8, BF16->FP8, and [NsPsumDrain*]` to non-F32),
    [NkiActSqrt], [NsTensorScan], and non-binary32-exact scalars. *)
Fixpoint nki_stmt_has_non_exact_ops_env (env : list (string * nki_dtype)) (st : nki_stmt)
    {struct st} : bool * list (string * nki_dtype) :=
  let fix go (e : list (string * nki_dtype)) (xs : list nki_stmt) {struct xs}
      : bool * list (string * nki_dtype) :=
    match xs with
    | [] => (false, e)
    | s :: r =>
        let '(b1, e1) := nki_stmt_has_non_exact_ops_env e s in
        let '(b2, e2) := go e1 r in
        (b1 || b2, e2)
    end in
  match st with
  | NsSbufAlloc _ var _ dt _ | NsSbufAllocNd _ var _ _ dt _ =>
      (false, (var, dt) :: env)
  | NsMatmul _ _ _ _ _ _ | NsMatmulLoopStep _ _ _ _ _ _ => (true, env)
  | NsTranspose _ _ _ _ true => (true, env)
  | NsTensorReduce _ _ NkiAdd => (true, env)
  | NsActivationReduce _ _ _ _ _ _ => (true, env)
  | NsReciprocal _ _ _ => (true, env)
  | NsAffineSelectCausal _ _ _ _ _ => (true, env)
  | NsTensorScan _ _ _ _ _ _ => (true, env)
  | NsActivation _ _ op sc_opt =>
      let bad :=
        match op with
        | NkiActCopy | NkiActSquare =>
            match sc_opt with Some sc => negb (nki_scalar_exact_okb sc) | None => false end
        | NkiActSqrt | NkiActExp | NkiActTanh | NkiActSilu | NkiActRsqrt | NkiActReciprocal => true
        end in
      (bad, env)
  | NsSbufCopy dst src =>
      let narrow :=
        match nki_lookup_sbuf_dtype env (ntr_var dst), nki_lookup_sbuf_dtype env (ntr_var src) with
        | Some dt_d, Some dt_s => Nat.ltb (nki_dtype_bytes dt_d) (nki_dtype_bytes dt_s)
        | _, _ => true
        end in
      (narrow, env)
  | NsPsumDrain _ dst _ _ =>
      let narrow :=
        match nki_lookup_sbuf_dtype env (ntr_var dst) with
        | Some dt_d => Nat.ltb (nki_dtype_bytes dt_d) 4%nat
        | None => true
        end in
      (narrow, env)
  | NsPsumDrainScaled _ dst _ sc =>
      let narrow :=
        match nki_lookup_sbuf_dtype env (ntr_var dst) with
        | Some dt_d => Nat.ltb (nki_dtype_bytes dt_d) 4%nat
        | None => true
        end in
      (narrow || negb (nki_scalar_exact_okb sc), env)
  | NsTensorScalar _ _ _ c0 op1_opt _ =>
      let bad :=
        negb (nki_scalar_exact_okb c0) ||
        match op1_opt with Some (_, c1) => negb (nki_scalar_exact_okb c1) | None => false end in
      (bad, env)
  | NsMemset _ val => (negb (nki_scalar_exact_okb val), env)
  | NsFor _ _ body => go env body
  | NsIfGuard _ tb eb =>
      let '(b1, e_tb) := go env tb in
      let '(b2, e_eb) := go env eb in
      (b1 || b2, e_tb ++ e_eb)
  | _ => (false, env)
  end.

Fixpoint nki_stmts_has_non_exact_ops_env (env : list (string * nki_dtype)) (xs : list nki_stmt)
    : bool * list (string * nki_dtype) :=
  match xs with
  | [] => (false, env)
  | s :: r =>
      let '(b1, e1) := nki_stmt_has_non_exact_ops_env env s in
      let '(b2, e2) := nki_stmts_has_non_exact_ops_env e1 r in
      (b1 || b2, e2)
  end.

Definition nki_stmt_has_non_exact_ops (env : list (string * nki_dtype)) (st : nki_stmt) : bool :=
  fst (nki_stmt_has_non_exact_ops_env env st).

Definition nki_stmts_has_non_exact_ops (xs : list nki_stmt) : bool :=
  fst (nki_stmts_has_non_exact_ops_env [] xs).

Definition nki_stmts_has_matmul (xs : list nki_stmt) : bool :=
  existsb nki_stmt_has_matmul xs.

Definition nki_stmts_has_fp8_matmul (xs : list nki_stmt) : bool :=
  snd (fst (nki_stmts_matmul_kinds [] xs)).

Definition nki_stmts_has_bf16_matmul (xs : list nki_stmt) : bool :=
  fst (fst (nki_stmts_matmul_kinds [] xs)).

Definition nki_stmts_has_lut (xs : list nki_stmt) : bool :=
  existsb nki_stmt_has_lut xs.

Definition nki_policy_okb (pol : tile_numerical_policy) (stmts : list nki_stmt) : bool :=
  match pol with
  | TilePolicyBounded => true
  | TilePolicyExact => negb (nki_stmts_has_non_exact_ops stmts)
  end.

Definition nki_premises_for (pol : tile_numerical_policy) (stmts : list nki_stmt) : list string :=
  match pol with
  | TilePolicyExact => []
  | TilePolicyBounded =>
      (if nki_stmts_has_bf16_matmul stmts then ["trn_nc_matmul_bf16_conformance"] else []) ++
      (if nki_stmts_has_fp8_matmul stmts then ["trn2_nc_matmul_fp8_conformance"] else []) ++
      (if nki_stmts_has_lut stmts then ["trn_activation_conformance"] else [])
  end.

Fixpoint mosaic_stmt_has_mxu (st : mosaic_stmt) {struct st} : bool :=
  let fix go (xs : list mosaic_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => mosaic_stmt_has_mxu s || go r end in
  match st with
  | MsMatmul _ _ _ _ _ _ _ _ _ _ => true
  | MsFor _ _ _ _ body => go body
  | _ => false
  end.

Fixpoint mosaic_stmt_has_vpu_approx (st : mosaic_stmt) {struct st} : bool :=
  let fix go (xs : list mosaic_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => mosaic_stmt_has_vpu_approx s || go r end in
  match st with
  | MsVpuUnary _ _ _ _ op _ _ =>
      match op with
      | MunExp | MunTanh | MunRsqrt | MunReciprocal | MunSqrt => true
      | MunNeg | MunAbs | MunCastBf16 | MunCastF32 | MunCopy => false
      end
  | MsVpuBinary _ _ _ _ _ _ MbinDiv _ => true
  | MsVpuScalar _ _ _ MscDiv _ _ => true
  | MsFor _ _ _ _ body => go body
  | _ => false
  end.

(** Hardened M-5: binary32 exactness check directly over lowered [mosaic_float]
    literals (aligned with [eval_mosaic_float] and [tile_hw_exact_ieee]). *)
Definition mosaic_float_exact_okb (mf : mosaic_float) : bool :=
  match mf with
  | MfltInt z => int_fp32_exactb z
  | MfltSci m e =>
      if (0 <=? e)%Z then sci_fp32_exactb m e
      else (-12 <=? e)%Z && ratio_fp32_exactb m (Z.pow 10 (- e))
  end.

(** Hardened H1 + M-5: rejects [MunSqrt], narrowing [MunCastBf16], multi-element
    [MredAdd] on either axis, [MscDiv], and inexact [MsVpuScalar] literals. *)
Fixpoint mosaic_stmt_has_non_exact_ops (st : mosaic_stmt) {struct st} : bool :=
  let fix go (xs : list mosaic_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => mosaic_stmt_has_non_exact_ops s || go r end in
  match st with
  | MsMatmul _ _ _ _ _ _ _ _ _ _ => true
  | MsVpuReduce _ _ _ _ MredAdd axis rows cols =>
      if Nat.eqb axis 1%nat then Nat.ltb 1%nat cols else Nat.ltb 1%nat rows
  | MsVpuUnary _ _ _ _ op _ _ =>
      match op with
      | MunExp | MunTanh | MunRsqrt | MunReciprocal | MunSqrt | MunCastBf16 => true
      | MunNeg | MunAbs | MunCastF32 | MunCopy => false
      end
  | MsVpuBinary _ _ _ _ _ _ MbinDiv _ => true
  | MsVpuScalar _ _ _ op val _ =>
      match op with
      | MscDiv => true
      | _ => negb (mosaic_float_exact_okb val)
      end
  | MsFor _ _ _ _ body => go body
  | _ => false
  end.

Definition mosaic_policy_okb (pol : tile_numerical_policy) (stmts : list mosaic_stmt) : bool :=
  match pol with
  | TilePolicyBounded => true
  | TilePolicyExact => negb (existsb mosaic_stmt_has_non_exact_ops stmts)
  end.

Definition mosaic_premises_for (pol : tile_numerical_policy) (stmts : list mosaic_stmt) : list string :=
  match pol with
  | TilePolicyExact => []
  | TilePolicyBounded =>
      (if existsb mosaic_stmt_has_mxu stmts then ["tpu_mxu_bf16_conformance"] else []) ++
      (if existsb mosaic_stmt_has_vpu_approx stmts then ["tpu_vpu_conformance"] else [])
  end.

(** ** 3. Pure Mechanical 1-to-1 AWS Trainium NKI Translator (Hardened M2 & L1) *)

Definition dt_nki (dt : tile_dtype) : nki_dtype :=
  match dt with
  | TileF32 => NkiF32
  | TileBF16 => NkiBF16
  | TileF8E4M3 => NkiF8E4M3
  end.

Definition alu_nki (op : tile_bin_op) : option nki_alu_op :=
  match op with
  | TileBinAdd => Some NkiAdd
  | TileBinSub => Some NkiSub
  | TileBinMul => Some NkiMul
  | TileBinMax => Some NkiMax
  | TileBinMin => Some NkiMin
  | TileBinDiv => None
  end.

Definition red_nki (rop : tile_reduce_op) : nki_alu_op :=
  match rop with
  | TileRedAdd => NkiAdd
  | TileRedMax => NkiMax
  end.

Definition act_nki (act : tile_act_kind) : nki_act_op :=
  match act with
  | TactExp => NkiActExp
  | TactTanh => NkiActTanh
  | TactSilu => NkiActSilu
  | TactRsqrt => NkiActRsqrt
  | TactSqrt => NkiActSqrt
  | TactSquare => NkiActSquare
  | TactRecip => NkiActReciprocal
  | TactCopy => NkiActCopy
  end.

Definition lut_act_nki (lop : tile_lut_op) : nki_act_op :=
  match lop with
  | TileLutExp => NkiActExp
  | TileLutTanh => NkiActTanh
  | TileLutSilu => NkiActSilu
  | TileLutRsqrt => NkiActRsqrt
  | TileLutRecip => NkiActReciprocal
  end.

Definition cmp_nki (op : tile_cmp_op) : nki_cmp_op :=
  match op with
  | TcmpLt => NcmpLt
  | TcmpLe => NcmpLe
  | TcmpEq => NcmpEq
  | TcmpNe => NcmpNe
  | TcmpGt => NcmpGt
  | TcmpGe => NcmpGe
  end.

Fixpoint lower_tix_nki (e : tix_expr) : nki_index_expr :=
  match e with
  | TixConst z => NixConst z
  | TixVar v => NixVar v
  | TixAdd a b => NixAdd (lower_tix_nki a) (lower_tix_nki b)
  | TixSub a b => NixSub (lower_tix_nki a) (lower_tix_nki b)
  | TixMul a b => NixMul (lower_tix_nki a) (lower_tix_nki b)
  | TixFloorDiv a b => NixFloorDiv (lower_tix_nki a) (lower_tix_nki b)
  | TixMin a b => NixMin (lower_tix_nki a) (lower_tix_nki b)
  | TixProgramId ax => NixProgramId ax
  end.

Definition lower_slice_nki (s : tile_slice) : nki_dim_slice :=
  match s with
  | TisIndex e => NdsIndex (lower_tix_nki e)
  | TisRange lo hi => NdsRange (lower_tix_nki lo) (lower_tix_nki hi)
  end.

Definition lower_ref_nki (r : tile_ref) : nki_tensor_ref :=
  mk_nki_tensor_ref (tile_buf_ref_name (tr_id r)) (map lower_slice_nki (tr_slices r)).

Definition lower_scalar_nki (sc : tile_scalar) : nki_scalar_val :=
  match sc with
  | TscInt z => NsvInt z
  | TscSci m e => NsvSci m e
  | TscRatio n d => NsvRatio n d
  | TscRef r => NsvTensor (lower_ref_nki r)
  end.

Fixpoint lower_cond_nki (c : tile_cond) : nki_cond :=
  match c with
  | TcondCmp op l r => NcondCmp (cmp_nki op) (lower_tix_nki l) (lower_tix_nki r)
  | TcondAnd a b => NcondAnd (lower_cond_nki a) (lower_cond_nki b)
  | TcondOr a b => NcondOr (lower_cond_nki a) (lower_cond_nki b)
  end.

(** Uses [TileKernelIR.tile_scalar_is_zero] aligned with [sci_fp32_exactb]. *)

Definition nki_is_unit_zero_loopb (lo step : tix_expr) : bool :=
  tix_eqb (tix_simplify lo) (TixConst 0%Z) &&
  tix_eqb (tix_simplify step) (TixConst 1%Z).

(** Fix L-1b: helpers to detect variable bindings in lowered [nki_stmt]s and
    rewrite [NsMatmulLoopStep _ old_iv ...] -> [NsMatmulLoopStep _ new_iv ...]
    when normalizing [lo = 0, step > 1] loops so lifecycle checking tracks the
    synthesized 0-based loop counter [iv_i]. *)
Fixpoint nki_stmt_binds_var (v : string) (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => nki_stmt_binds_var v s || go r end in
  match st with
  | NsLetIndex iv _ => String.eqb v iv
  | NsFor iv _ body => String.eqb v iv || go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

Definition nki_stmts_binds_var (v : string) (stmts : list nki_stmt) : bool :=
  existsb (nki_stmt_binds_var v) stmts.

Fixpoint nki_subst_matmul_iv_stmt (old_iv new_iv : string) (st : nki_stmt)
    {struct st} : nki_stmt :=
  let fix go (xs : list nki_stmt) {struct xs} : list nki_stmt :=
    match xs with [] => [] | s :: r => nki_subst_matmul_iv_stmt old_iv new_iv s :: go r end in
  match st with
  | NsMatmulLoopStep bank ki psum stat mov dr =>
      if String.eqb ki old_iv then NsMatmulLoopStep bank new_iv psum stat mov dr else st
  | NsFor iv trip body => NsFor iv trip (go body)
  | NsIfGuard c tb eb => NsIfGuard c (go tb) (go eb)
  | _ => st
  end.

Definition nki_subst_matmul_iv_stmts (old_iv new_iv : string) (stmts : list nki_stmt)
    : list nki_stmt :=
  map (nki_subst_matmul_iv_stmt old_iv new_iv) stmts.

Definition nki_norm_loop_body (iv iv_i : string) (lo : tix_expr)
    (body' : list nki_stmt) : list nki_stmt :=
  if (match tix_eval_const lo with Some 0%Z => true | _ => false end) &&
     negb (nki_stmts_binds_var iv body') &&
     negb (nki_stmts_binds_var iv_i body')
  then nki_subst_matmul_iv_stmts iv iv_i body'
  else body'.

(** Synthesized loop-counter variables introduced by non-unit-step [TsFor]
    normalization. *)
Fixpoint nki_synth_vars_stmt (st : tile_stmt) {struct st} : list string :=
  let fix go (xs : list tile_stmt) {struct xs} : list string :=
    match xs with [] => [] | s :: r => nki_synth_vars_stmt s ++ go r end in
  match st with
  | TsFor iv lo _ step _ body =>
      if nki_is_unit_zero_loopb lo step then go body
      else String.append iv "_i" :: go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition nki_synth_vars (stmts : list tile_stmt) : list string :=
  flat_map nki_synth_vars_stmt stmts.

Definition nki_transpose_site_name (idx : nat) : string :=
  "t_psum_" ++ normalized_natural idx.

Fixpoint count_transpose_sites_stmt (st : tile_stmt) {struct st} : nat :=
  let fix go (xs : list tile_stmt) {struct xs} : nat :=
    match xs with [] => 0%nat | s :: r => (count_transpose_sites_stmt s + go r)%nat end in
  match st with
  | TsTranspose _ _ _ _ _ _ _ _ => 1%nat
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => (go tb + go eb)%nat
  | _ => 0%nat
  end.

Definition count_transpose_sites_stmts (stmts : list tile_stmt) : nat :=
  fold_right (fun s acc => (count_transpose_sites_stmt s + acc)%nat) 0%nat stmts.

Definition nki_transpose_site_names (n : nat) : list string :=
  map nki_transpose_site_name (seq 0%nat n).

Definition nki_synth_vars_freshb (stmts : list tile_stmt) : bool :=
  forallb (fun v => negb (tile_stmts_mentions_var v stmts)) (nki_synth_vars stmts) &&
  forallb (fun v => negb (tile_stmts_mentions_var v stmts))
    (nki_transpose_site_names (count_transpose_sites_stmts stmts)).

Fixpoint lower_stmt_nki_idx (pl : trn_tile_placement) (idx : nat) (st : tile_stmt) {struct st}
    : option (list nki_stmt * nat) :=
  let fix go (i : nat) (xs : list tile_stmt) {struct xs} : option (list nki_stmt * nat) :=
    match xs with
    | [] => Some ([], i)
    | s :: rest =>
        match lower_stmt_nki_idx pl i s with
        | None => None
        | Some (ys, i1) =>
            match go i1 rest with
            | None => None
            | Some (zs, i2) => Some (ys ++ zs, i2)
            end
        end
    end in
  match st with
  | TsAllocTile tid name _ f_dims dt zeroed =>
      match lookup_trn_placement pl tid with
      | None => None
      | Some rect =>
          match f_dims with
          | [] => None
          | [_] => Some ([NsSbufAlloc tid name rect (dt_nki dt) zeroed], idx)
          | _ :: _ :: _ => Some ([NsSbufAllocNd tid name rect f_dims (dt_nki dt) zeroed], idx)
          end
      end
  | TsZeroTile tid name => Some ([NsSbufZero tid name], idx)
  | TsFreeTile tid => Some ([NsSbufFree tid], idx)
  | TsAllocAccum bank name p_dim f_dim => Some ([NsPsumAlloc bank name p_dim f_dim], idx)
  | TsLet iv expr => Some ([NsLetIndex iv (lower_tix_nki expr)], idx)
  | TsFor iv lo hi step _ body =>
      (* Fix L1: require exact tix_simplify, non-empty lowered body, positive constant
         step for normalization, full freshness of iv_i, and body-invariance of lo/step. *)
      if negb (tix_no_zero_mulb lo && tix_no_zero_mulb hi && tix_no_zero_mulb step) then None
      else
        match go idx body with
        | None | Some ([], _) => None
        | Some (body', idx') =>
            if nki_is_unit_zero_loopb lo step then
              Some ([NsFor iv (lower_tix_nki (tix_simplify hi)) body'], idx')
            else
              match tix_eval_const step with
              | Some s =>
                  let iv_i := String.append iv "_i" in
                  if (0 <? s)%Z &&
                     negb (String.eqb iv_i iv) &&
                     negb (tile_stmts_mentions_var iv_i body) &&
                     negb (tix_has_var iv_i lo) &&
                     negb (tix_has_var iv_i hi) &&
                     negb (tix_has_var iv_i step) &&
                     tix_vars_free_of_bodyb iv body lo &&
                     tix_vars_free_of_bodyb iv body step
                  then
                    let trip_raw :=
                      TixFloorDiv
                        (TixAdd (TixSub hi lo) (TixSub step (TixConst 1%Z)))
                        step in
                    let iv_raw := TixAdd lo (TixMul (TixVar iv_i) step) in
                    Some ([NsFor iv_i (lower_tix_nki (tix_simplify trip_raw))
                             (NsLetIndex iv (lower_tix_nki (tix_simplify iv_raw))
                              :: nki_norm_loop_body iv iv_i lo body')], idx')
                  else None
              | None => None
              end
        end
  | TsIf cond tb eb =>
      match go idx tb with
      | Some ([], _) | None => None
      | Some (tb', idx1) =>
          match go idx1 eb with
          | Some (eb', idx2) => Some ([NsIfGuard (lower_cond_nki cond) tb' eb'], idx2)
          | None => None
          end
      end
  | TsHbmLoad dst src _ _ zero_pad =>
      if negb (is_hbm_refb src && is_tile_refb dst) then None
      else
        let load_s := NsDmaLoad (lower_ref_nki dst) (lower_ref_nki src) in
        if zero_pad then
          match tr_id dst, tr_slices dst with
          | TbrTile tid var, [] => Some ([NsSbufZero tid var; load_s], idx)
          | _, _ => None
          end
        else Some ([load_s], idx)
  | TsHbmStore dst src _ _ =>
      if is_hbm_refb dst && is_tile_refb src then
        Some ([NsDmaStore (lower_ref_nki dst) (lower_ref_nki src)], idx)
      else None
  | TsContraction bank acc_ref lhs rhs _ _ _ _ acc dr =>
      if negb (is_tile_refb lhs && is_tile_refb rhs) then None
      else
        match tile_ref_unsliced_accum_name acc_ref with
        | None => None
        | Some p =>
            let l := lower_ref_nki lhs in
            let r := lower_ref_nki rhs in
            match acc with
            | TamOverwrite => Some ([NsMatmul bank p l r false dr], idx)
            | TamAccum => Some ([NsMatmul bank p l r true dr], idx)
            | TamOnLoopIv ki => Some ([NsMatmulLoopStep bank ki p l r dr], idx)
            end
        end
  | TsAccumDrain dst bank acc_name _ _ scale_opt use_se =>
      if negb (is_tile_refb dst) then None
      else
        let d := lower_ref_nki dst in
        match scale_opt with
        | Some sc =>
            if use_se || negb (nki_scalar_space_okb sc) then None
            else Some ([NsPsumDrainScaled bank d acc_name (lower_scalar_nki sc)], idx)
        | None => Some ([NsPsumDrain bank d acc_name use_se], idx)
        end
  | TsTranspose tmp_bank _ dst src rows cols _ bit_exact =>
      let dim_lim := if bit_exact then 32%nat else 128%nat in
      if is_tile_refb dst && is_tile_refb src &&
         (0 <? rows)%nat && (0 <? cols)%nat &&
         (rows <=? dim_lim)%nat && (cols <=? dim_lim)%nat then
        let pt := nki_transpose_site_name idx in
        Some ([NsPsumAlloc tmp_bank pt cols rows;
               NsTranspose tmp_bank pt (lower_ref_nki dst) (lower_ref_nki src) (negb bit_exact)],
              S idx)
      else None
  | TsRowReduce dst src rop axis _ f =>
      if is_tile_refb dst && is_tile_refb src && Nat.eqb axis 1%nat && Nat.ltb 0%nat f then
        if Nat.eqb f 1%nat then
          Some ([NsSbufCopy (lower_ref_nki dst) (lower_ref_nki src)], idx)
        else
          Some ([NsTensorReduce (lower_ref_nki dst) (lower_ref_nki src) (red_nki rop)], idx)
      else None
  | TsBroadcastRow dst src p f _ =>
      (* Fix M2: require p = 128, unsliced refs, and TbrTile spaces. *)
      if negb (Nat.eqb p 128%nat) then None
      else
        match tile_ref_unsliced_tile_id_name dst, tile_ref_unsliced_tile_id_name src with
        | Some (_, dv), Some (_, sv) => Some ([NsStreamShuffleBcastRow dv sv f], idx)
        | _, _ => None
        end
  | TsElemBinary dst lhs rhs bop _ =>
      if negb (is_tile_refb dst && is_tile_refb lhs && is_tile_refb rhs) then None
      else
        match alu_nki bop with
        | Some op =>
            Some ([NsTensorBinary (lower_ref_nki dst) (lower_ref_nki lhs) (lower_ref_nki rhs) op], idx)
        | None => None
        end
  | TsElemScalar dst src op0 c0 op1_opt use_se _ =>
      if negb (is_tile_refb dst && is_tile_refb src && nki_scalar_space_okb c0) then None
      else
        match op0, op1_opt, use_se, c0 with
        | TileBinMul, None, true, TscInt _
        | TileBinMul, None, true, TscSci _ _
        | TileBinMul, None, true, TscRatio _ _ =>
            Some ([NsActivation (lower_ref_nki dst) (lower_ref_nki src)
                     NkiActCopy (Some (lower_scalar_nki c0))], idx)
        | _, _, _, _ =>
            match alu_nki op0 with
            | None => None
            | Some a0 =>
                match op1_opt with
                | None =>
                    Some ([NsTensorScalar (lower_ref_nki dst) (lower_ref_nki src)
                             a0 (lower_scalar_nki c0) None use_se], idx)
                | Some (op1, c1) =>
                    if negb (nki_scalar_space_okb c1) then None
                    else
                      match alu_nki op1 with
                      | Some a1 =>
                          Some ([NsTensorScalar (lower_ref_nki dst) (lower_ref_nki src)
                                   a0 (lower_scalar_nki c0) (Some (a1, lower_scalar_nki c1)) use_se], idx)
                      | None => None
                      end
                end
            end
        end
  | TsFillScalar dst c0 dims_opt =>
      if negb (is_tile_refb dst) then None
      else
        match c0 with
        | TscRef _ => None
        | _ =>
            match tr_id dst, tr_slices dst, dims_opt with
            | TbrTile tid var, [], None =>
                if tile_scalar_is_zero c0 then Some ([NsSbufZero tid var], idx)
                else Some ([NsMemset (nki_var_ref var) (lower_scalar_nki c0)], idx)
            | _, _, _ =>
                Some ([NsMemset (lower_ref_nki dst) (lower_scalar_nki c0)], idx)
            end
        end
  | TsElemLut dst src lop sc_opt _ use_ve_recip _ =>
      let sc_ok := match sc_opt with Some sc => nki_scalar_space_okb sc | None => true end in
      if negb (is_tile_refb dst && is_tile_refb src && sc_ok) then None
      else
        let d := lower_ref_nki dst in
        let s := lower_ref_nki src in
        match lop, sc_opt with
        | TileLutRecip, None => Some ([NsReciprocal d s use_ve_recip], idx)
        | _, _ => Some ([NsActivation d s (lut_act_nki lop) (option_map lower_scalar_nki sc_opt)], idx)
        end
  | TsElemUnaryExact dst src uop use_se _ =>
      if negb (is_tile_refb dst && is_tile_refb src) then None
      else
        let d := lower_ref_nki dst in
        let s := lower_ref_nki src in
        match uop with
        | TileUnaryCopy | TileUnaryCast _ => Some ([NsSbufCopy d s], idx)
        | TileUnaryNeg =>
            if use_se then
              Some ([NsActivation d s NkiActCopy (Some (NsvInt (-1)%Z))], idx)
            else
              Some ([NsTensorScalar d s NkiMul (NsvInt (-1)%Z) None false], idx)
        | TileUnarySqrt => Some ([NsActivation d s NkiActSqrt None], idx)
        | TileUnarySquare => Some ([NsActivation d s NkiActSquare None], idx)
        | TileUnaryAbs => None
        end
  | TsActReduce dst src act bias_opt rop red_dst _ _ =>
      let bias_ok := match bias_opt with Some b => is_tile_refb b | None => true end in
      if is_tile_refb dst && is_tile_refb src && is_tile_refb red_dst && bias_ok then
        Some ([NsActivationReduce (lower_ref_nki dst) (lower_ref_nki src)
                 (act_nki act) (option_map lower_ref_nki bias_opt)
                 (red_nki rop) (lower_ref_nki red_dst)], idx)
      else None
  | TsCausalMask dst src width offset_expr on_false =>
      if is_tile_refb dst && is_tile_refb src && nki_scalar_space_okb on_false then
        Some ([NsAffineSelectCausal (lower_ref_nki dst) (lower_ref_nki src)
                 width (lower_tix_nki offset_expr) (lower_scalar_nki on_false)], idx)
      else None
  | TsAffineScan dst a_ref b_ref init_ref op0 op1 _ _ =>
      if negb (is_tile_refb dst && is_tile_refb a_ref &&
               is_tile_refb b_ref && is_tile_refb init_ref) then None
      else
        match alu_nki op0, alu_nki op1 with
        | Some a0, Some a1 =>
            Some ([NsTensorScan (lower_ref_nki dst) (lower_ref_nki a_ref)
                     (lower_ref_nki b_ref) (lower_ref_nki init_ref) a0 a1], idx)
        | _, _ => None
        end
  | TsCoreBarrier tid_opt =>
      Some ([NsCoreBarrier (option_map snd tid_opt)], idx)
  end.

Fixpoint lower_stmts_nki_idx (pl : trn_tile_placement) (idx : nat) (stmts : list tile_stmt)
    : option (list nki_stmt * nat) :=
  match stmts with
  | [] => Some ([], idx)
  | s :: rest =>
      match lower_stmt_nki_idx pl idx s with
      | None => None
      | Some (ys, idx1) =>
          match lower_stmts_nki_idx pl idx1 rest with
          | None => None
          | Some (zs, idx2) => Some (ys ++ zs, idx2)
          end
      end
  end.

Definition lower_stmt_nki (pl : trn_tile_placement) (st : tile_stmt)
    : option (list nki_stmt) :=
  option_map fst (lower_stmt_nki_idx pl 0%nat st).

Definition lower_stmts_nki (pl : trn_tile_placement) (stmts : list tile_stmt)
    : option (list nki_stmt) :=
  option_map fst (lower_stmts_nki_idx pl 0%nat stmts).

(** Decidable check verifying that runtime SBUF/PSUM descriptor metadata
    ([nki_meta_of_stmts body']) agrees with every explicit shape/dtype
    annotation in [tp_body tp]. *)

Definition nki_meta_dims_eqb (meta : nki_buf_meta_env) (v : string) (p f : nat) : bool :=
  match meta v with
  | Some bm => Nat.eqb (nbm_rows bm) p && Nat.eqb (nbm_cols bm) f
  | None => false
  end.

Definition nki_meta_full_eqb (meta : nki_buf_meta_env) (v : string)
    (p f : nat) (dt : tile_dtype) : bool :=
  match meta v with
  | Some bm => Nat.eqb (nbm_rows bm) p && Nat.eqb (nbm_cols bm) f && tile_dtype_eqb (nbm_dt bm) dt
  | None => false
  end.

Definition nki_meta_dt_eqb (meta : nki_buf_meta_env) (v : string) (dt : tile_dtype) : bool :=
  match meta v with
  | Some bm => tile_dtype_eqb (nbm_dt bm) dt
  | None => false
  end.

Definition nki_meta_same_dt_okb (meta : nki_buf_meta_env) (src dst : string) : bool :=
  match meta src, meta dst with
  | Some bs, Some bd => tile_dtype_eqb (nbm_dt bs) (nbm_dt bd)
  | _, _ => true
  end.

Fixpoint tix_aff_add_term (e : tix_expr) (k : Z) (terms : list (tix_expr * Z))
    : list (tix_expr * Z) :=
  if Z.eqb k 0%Z then terms
  else
    match terms with
    | [] => [(e, k)]
    | (e0, k0) :: rest =>
        if tix_eqb e e0 then
          let k' := (k + k0)%Z in
          if Z.eqb k' 0%Z then rest else (e0, k') :: rest
        else (e0, k0) :: tix_aff_add_term e k rest
    end.

Definition tix_aff_add (a b : Z * list (tix_expr * Z)) : Z * list (tix_expr * Z) :=
  let '(ca, ta) := a in
  let '(cb, tb) := b in
  ((ca + cb)%Z, fold_left (fun acc '(e, k) => tix_aff_add_term e k acc) tb ta).

Definition tix_aff_scale (s : Z) (a : Z * list (tix_expr * Z)) : Z * list (tix_expr * Z) :=
  if Z.eqb s 0%Z then (0%Z, [])
  else
    let '(c, ts) := a in
    ((s * c)%Z, map (fun '(e, k) => (e, (s * k)%Z)) ts).

Fixpoint tix_as_affine (e : tix_expr) : Z * list (tix_expr * Z) :=
  match e with
  | TixConst z => (z, [])
  | TixAdd a b => tix_aff_add (tix_as_affine a) (tix_as_affine b)
  | TixSub a b => tix_aff_add (tix_as_affine a) (tix_aff_scale (-1)%Z (tix_as_affine b))
  | TixMul a b =>
      match tix_eval_const a with
      | Some k => tix_aff_scale k (tix_as_affine b)
      | None =>
          match tix_eval_const b with
          | Some k => tix_aff_scale k (tix_as_affine a)
          | None => (0%Z, [(e, 1%Z)])
          end
      end
  | _ => (0%Z, [(e, 1%Z)])
  end.

Definition tix_affine_const (e : tix_expr) : option Z :=
  match tix_as_affine e with
  | (c, []) => Some c
  | (_, _ :: _) => None
  end.

Definition tix_affine_diff (lo hi : tix_expr) : option Z :=
  match tix_aff_add (tix_as_affine hi) (tix_aff_scale (-1)%Z (tix_as_affine lo)) with
  | (d, []) => Some d
  | (_, _ :: _) => None
  end.

Definition nki_slice_range_okb (s : tile_slice) (exp_dim alloc_dim : nat) : bool :=
  match s with
  | TisRange lo hi =>
      (0 <? exp_dim)%nat && (exp_dim <=? alloc_dim)%nat &&
      match tix_affine_diff lo hi with
      | Some d =>
          Z.eqb d (Z.of_nat exp_dim) &&
          match tix_affine_const lo, tix_affine_const hi with
          | Some l, Some h => (0 <=? l)%Z && (h <=? Z.of_nat alloc_dim)%Z
          | _, _ => true
          end
      | None => false
      end
  | TisIndex _ => false
  end.

(** Validates that a tile reference [r] (unsliced, 2D-sliced, or 3D mid-indexed
    sliced) has runtime metadata matching dtype [dt], slice extents
    [(exp_p, exp_f)], and stays within the allocated SBUF/PSUM bounds. *)
Definition nki_meta_ref_dims_okb (meta : nki_buf_meta_env) (r : tile_ref)
    (exp_p exp_f : nat) (dt : tile_dtype) : bool :=
  match meta (tile_buf_ref_name (tr_id r)) with
  | None => false
  | Some bm =>
      tile_dtype_eqb (nbm_dt bm) dt &&
      (0 <? exp_p)%nat && (0 <? exp_f)%nat &&
      match tr_slices r with
      | [] =>
          Nat.eqb (nbm_rows bm) exp_p && Nat.eqb (nbm_cols bm) exp_f
      | [s0; s1] =>
          nki_slice_range_okb s0 exp_p (nbm_rows bm) &&
          nki_slice_range_okb s1 exp_f (nbm_cols bm)
      | [s0; TisIndex mid; s1] =>
          nki_slice_range_okb s0 exp_p (nbm_rows bm) &&
          nki_slice_range_okb s1 exp_f (nbm_cols bm) &&
          match tix_eval_const mid with
          | Some m => (0 <=? m)%Z && (((Z.to_nat m + 1) * exp_f)%nat <=? nbm_cols bm)%nat
          | None => true
          end
      | _ => false
      end
  end.

Definition nki_ref_part_dim (meta : nki_buf_meta_env) (r : tile_ref)
    (dims_opt : option (nat * nat)) : option nat :=
  match tr_slices r with
  | [] =>
      match nki_meta_dims meta (tile_buf_ref_name (tr_id r)) with
      | Some (p, _) => Some p
      | None => option_map fst dims_opt
      end
  | TisRange lo hi :: _ =>
      match tix_affine_diff lo hi with
      | Some d => if (0 <? d)%Z then Some (Z.to_nat d) else None
      | None => None
      end
  | _ => None
  end.

Fixpoint tile_stmt_nki_meta_okb (meta : nki_buf_meta_env) (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsAllocTile _ name _ _ dt _ =>
      match meta name with
      | Some bm => tile_dtype_eqb (nbm_dt bm) dt
      | None => false
      end
  | TsFor _ _ _ _ _ body => forallb (tile_stmt_nki_meta_okb meta) body
  | TsIf _ tb eb =>
      forallb (tile_stmt_nki_meta_okb meta) tb && forallb (tile_stmt_nki_meta_okb meta) eb
  | TsHbmLoad dst _ p f _ =>
      match tr_slices dst with
      | [] => nki_meta_dims_eqb meta (tile_buf_ref_name (tr_id dst)) p (Nat.max 1%nat f)
      | [_] =>
          match meta (tile_buf_ref_name (tr_id dst)) with
          | Some bm => Nat.eqb (nbm_cols bm) (Nat.max 1%nat f)
          | None => false
          end
      | _ :: _ :: _ =>
          match meta (tile_buf_ref_name (tr_id dst)) with
          | Some _ => true
          | None => false
          end
      end
  | TsHbmStore dst src p f =>
      match tr_slices dst with
      | [] => nki_meta_dims_eqb meta (tile_buf_ref_name (tr_id src)) p (Nat.max 1%nat f)
      | [_] =>
          match meta (tile_buf_ref_name (tr_id src)) with
          | Some bm => Nat.eqb (nbm_cols bm) (Nat.max 1%nat f)
          | None => false
          end
      | _ :: _ :: _ =>
          match meta (tile_buf_ref_name (tr_id src)) with
          | Some _ => true
          | None => false
          end
      end
  | TsContraction _ acc_ref lhs _ m k n in_dt _ _ =>
      nki_meta_dims_eqb meta (tile_buf_ref_name (tr_id acc_ref)) m n &&
      match meta (tile_buf_ref_name (tr_id lhs)) with
      | Some bm => Nat.eqb (nbm_rows bm) k && tile_dtype_eqb (nbm_dt bm) in_dt
      | None => false
      end
  | TsAccumDrain dst _ acc_name m n _ _ =>
      nki_meta_dims_eqb meta acc_name m n &&
      match meta (tile_buf_ref_name (tr_id dst)) with
      | Some _ => true
      | None => false
      end
  | TsTranspose _ _ dst src rows cols dt bit_exact =>
      let dim_lim := if bit_exact then 32%nat else 128%nat in
      (0 <? rows)%nat && (0 <? cols)%nat &&
      (rows <=? dim_lim)%nat && (cols <=? dim_lim)%nat &&
      nki_meta_ref_dims_okb meta src rows cols dt &&
      nki_meta_ref_dims_okb meta dst cols rows dt
  | TsRowReduce dst src _ _ p f =>
      if Nat.eqb f 1%nat then
        nki_meta_dims_eqb meta (tile_buf_ref_name (tr_id dst)) p 1%nat &&
        nki_meta_same_dt_okb meta (tile_buf_ref_name (tr_id src)) (tile_buf_ref_name (tr_id dst))
      else
        nki_meta_dims_eqb meta (tile_buf_ref_name (tr_id src)) p f
  | TsElemBinary dst _ _ _ dims_opt =>
      opt_dims_eqb dims_opt (nki_meta_dims meta (tile_buf_ref_name (tr_id dst)))
  | TsElemScalar dst _ _ _ _ _ dims_opt =>
      opt_dims_eqb dims_opt (nki_meta_dims meta (tile_buf_ref_name (tr_id dst)))
  | TsFillScalar dst c0 dims_opt =>
      match tr_id dst, tr_slices dst, dims_opt with
      | TbrTile _ _, [], None =>
          if tile_scalar_is_zero c0 then true
          else opt_dims_eqb dims_opt (nki_meta_dims meta (tile_buf_ref_name (tr_id dst)))
      | _, _, _ =>
          opt_dims_eqb dims_opt (nki_meta_dims meta (tile_buf_ref_name (tr_id dst)))
      end
  | TsElemLut dst _ _ sc_opt _ _ dims_opt =>
      opt_dims_eqb dims_opt (nki_meta_dims meta (tile_buf_ref_name (tr_id dst))) &&
      match sc_opt with
      | Some (TscRef r_sc) =>
          match nki_ref_part_dim meta dst dims_opt with
          | Some p => nki_meta_ref_dims_okb meta r_sc p 1%nat TileF32
          | None => false
          end
      | _ => true
      end
  | TsElemUnaryExact dst src uop _ dims_opt =>
      let sv := tile_buf_ref_name (tr_id src) in
      let dv := tile_buf_ref_name (tr_id dst) in
      match uop with
      | TileUnaryCopy =>
          opt_dims_eqb dims_opt (nki_meta_dims meta dv) &&
          nki_meta_same_dt_okb meta sv dv
      | TileUnaryCast dt =>
          match meta sv, meta dv with
          | Some bs, Some bd =>
              negb (tile_dtype_eqb (nbm_dt bs) (nbm_dt bd)) &&
              tile_dtype_eqb (nbm_dt bd) dt &&
              opt_dims_eqb dims_opt (Some (nbm_rows bd, nbm_cols bd))
          | _, _ => false
          end
      | _ => opt_dims_eqb dims_opt (nki_meta_dims meta dv)
      end
  | TsActReduce dst _ _ _ _ _ p f =>
      nki_meta_dims_eqb meta (tile_buf_ref_name (tr_id dst)) p f
  | TsAffineScan dst _ _ _ _ _ p f =>
      nki_meta_dims_eqb meta (tile_buf_ref_name (tr_id dst)) p f
  | _ => true
  end.

Definition tile_stmts_nki_meta_okb (meta : nki_buf_meta_env) (stmts : list tile_stmt) : bool :=
  forallb (tile_stmt_nki_meta_okb meta) stmts.

(** Decidable check verifying every emitted [NsPsumAlloc _ var p f] agrees with
    runtime PSUM descriptor metadata [meta var = Some (p, f, _)] (in particular
    every synthesized transpose temporary [t_psum_k], allowing sliced [src]
    references on [TsTranspose]). *)
Fixpoint nki_psum_alloc_meta_okb_stmt (meta : nki_buf_meta_env) (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with
    | [] => true
    | s :: r => nki_psum_alloc_meta_okb_stmt meta s && go r
    end in
  match st with
  | NsPsumAlloc _ var p f => nki_meta_dims_eqb meta var p f
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb && go eb
  | _ => true
  end.

Definition nki_psum_alloc_meta_okb (meta : nki_buf_meta_env) (stmts : list nki_stmt) : bool :=
  forallb (nki_psum_alloc_meta_okb_stmt meta) stmts.

(** Fresh output HBM allocation predicate for NKI: an output HBM buffer
    ([thd_is_output = true]) is freshly allocated with [NsHbmAlloc] iff it is
    NOT passed as a kernel parameter in [params]. In-place read-write buffers
    carry [thd_is_output = true] (preserving write-set containment in
    [tp_written_hbm_names]) AND appear in [tp_param_names], so they retain
    caller-provided initial HBM contents with NO [NsHbmAlloc]. *)
Definition nki_hbm_is_fresh_alloc (params : list string) (d : tile_hbm_decl) : bool :=
  thd_is_output d && negb (existsb (String.eqb (thd_name d)) params).

Definition lower_output_hbm_decls_nki (params : list string) (decls : list tile_hbm_decl)
    : list nki_stmt :=
  flat_map (fun d =>
    if nki_hbm_is_fresh_alloc params d then
      [NsHbmAlloc (thd_name d) (map lower_tix_nki (thd_shape d))
         (dt_nki (thd_dt d)) (thd_shared d)]
    else []) decls.

Definition nki_hbm_alloc_names (params : list string) (decls : list tile_hbm_decl)
    : list string :=
  map thd_name (filter (nki_hbm_is_fresh_alloc params) decls).

(** Write-only enforcement for freshly allocated output HBM buffers: rejects ANY
    [TsHbmLoad] that reads from an HBM buffer allocated with [NsHbmAlloc]
    ([nki_hbm_is_fresh_alloc = true]), preventing silent reads of fresh
    uninitialized HBM allocations. *)
Fixpoint tile_stmt_hbm_reads_disjointb (alloc_names : list string) (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsHbmLoad _ src _ _ _ =>
      match tr_id src with
      | TbrHbm _ nm => negb (existsb (String.eqb nm) alloc_names)
      | _ => true
      end
  | TsFor _ _ _ _ _ body => forallb (tile_stmt_hbm_reads_disjointb alloc_names) body
  | TsIf _ tb eb =>
      forallb (tile_stmt_hbm_reads_disjointb alloc_names) tb &&
      forallb (tile_stmt_hbm_reads_disjointb alloc_names) eb
  | _ => true
  end.

Definition tile_stmts_hbm_reads_disjointb (alloc_names : list string)
    (stmts : list tile_stmt) : bool :=
  forallb (tile_stmt_hbm_reads_disjointb alloc_names) stmts.

(** Every non-allocated HBM buffer referenced by [TsHbmLoad] or [TsHbmStore]
    must be passed as a kernel parameter in [tp_param_names]. *)
Fixpoint tile_stmt_non_alloc_hbm_in_paramsb (alloc_names params : list string)
    (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsHbmLoad _ src _ _ _ =>
      match tr_id src with
      | TbrHbm _ nm =>
          if existsb (String.eqb nm) alloc_names then true
          else existsb (String.eqb nm) params
      | _ => true
      end
  | TsHbmStore dst _ _ _ =>
      match tr_id dst with
      | TbrHbm _ nm =>
          if existsb (String.eqb nm) alloc_names then true
          else existsb (String.eqb nm) params
      | _ => true
      end
  | TsFor _ _ _ _ _ body =>
      forallb (tile_stmt_non_alloc_hbm_in_paramsb alloc_names params) body
  | TsIf _ tb eb =>
      forallb (tile_stmt_non_alloc_hbm_in_paramsb alloc_names params) tb &&
      forallb (tile_stmt_non_alloc_hbm_in_paramsb alloc_names params) eb
  | _ => true
  end.

Definition tile_program_nki_hbm_okb (tp : tile_program) : bool :=
  let alloc_names := nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp) in
  tile_stmts_hbm_reads_disjointb alloc_names (tp_body tp) &&
  forallb (fun nm => negb (existsb (String.eqb nm) (tp_param_names tp))) alloc_names &&
  forallb (tile_stmt_non_alloc_hbm_in_paramsb alloc_names (tp_param_names tp)) (tp_body tp).

(** Decidable flow check ensuring every [TsAccumDrain] writes into an SBUF tile
    previously allocated by [TsAllocTile] along the enclosing scope, so runtime
    [tes_sbuf_dt st dst] matches static [nki_buf_meta_env] dtype for BF16/FP32
    accumulator drain rounding. *)
Fixpoint tile_stmt_drain_dst_alloced_step (known : list string) (st : tile_stmt) {struct st}
    : option (list string) :=
  let fix go (k : list string) (xs : list tile_stmt) {struct xs} : option (list string) :=
    match xs with
    | [] => Some k
    | s :: rest =>
        match tile_stmt_drain_dst_alloced_step k s with
        | Some k' => go k' rest
        | None => None
        end
    end in
  match st with
  | TsAllocTile _ name _ _ _ _ => Some (name :: known)
  | TsAccumDrain dst _ _ _ _ _ _ =>
      if existsb (String.eqb (tile_buf_ref_name (tr_id dst))) known
      then Some known else None
  | TsFor _ _ _ _ _ body =>
      match go known body with
      | Some _ => Some known
      | None => None
      end
  | TsIf _ tb eb =>
      match go known tb, go known eb with
      | Some _, Some _ => Some known
      | _, _ => None
      end
  | _ => Some known
  end.

Fixpoint tile_stmts_drain_dst_alloced_step (known : list string) (stmts : list tile_stmt)
    : option (list string) :=
  match stmts with
  | [] => Some known
  | s :: rest =>
      match tile_stmt_drain_dst_alloced_step known s with
      | Some k' => tile_stmts_drain_dst_alloced_step k' rest
      | None => None
      end
  end.

Definition tile_stmts_drain_dst_alloced_okb (stmts : list tile_stmt) : bool :=
  match tile_stmts_drain_dst_alloced_step [] stmts with
  | Some _ => true
  | None => false
  end.

Definition lower_tile_program_to_nki (_gen : trn_nc_gen)
    (tp : tile_program) (pl : trn_tile_placement) : option nki_kernel :=
  if negb (nki_synth_vars_freshb (tp_body tp) &&
           tile_program_nki_hbm_okb tp &&
           tile_stmts_drain_dst_alloced_okb (tp_body tp)) then None
  else
    match lower_stmts_nki pl (tp_body tp) with
    | None => None
    | Some body' =>
        let hbm_allocs := lower_output_hbm_decls_nki (tp_param_names tp) (tp_hbm_decls tp) in
        let full_body := fold_nki_alloc_zero_stmts (hbm_allocs ++ body') in
        if tile_stmts_nki_meta_okb (nki_meta_of_stmts full_body) (tp_body tp) &&
           nki_psum_alloc_meta_okb (nki_meta_of_stmts full_body) body' then
          Some (mk_nki_kernel
                  (tp_name tp) (tp_param_names tp) (tp_return_names tp)
                  (tp_sbuf_ssa_unpin tp) (tp_lnc_cores tp) full_body)
        else None
    end.

(** ** 4. Pure Mechanical 1-to-1 Google TPU Mosaic MLIR Translator (Hardened M1 & Slice Soundness) *)

Definition dt_mos (dt : tile_dtype) : option mosaic_dtype :=
  match dt with
  | TileBF16 => Some MosBf16
  | TileF32 => Some MosF32
  | TileF8E4M3 => None
  end.

Definition bin_mos (op : tile_bin_op) : mosaic_binary_op :=
  match op with
  | TileBinAdd => MbinAdd
  | TileBinSub => MbinSub
  | TileBinMul => MbinMul
  | TileBinDiv => MbinDiv
  | TileBinMax => MbinMax
  | TileBinMin => MbinMin
  end.

Definition sc_mos (op : tile_bin_op) : mosaic_scalar_op :=
  match op with
  | TileBinAdd => MscAdd
  | TileBinSub => MscSub
  | TileBinMul => MscMul
  | TileBinDiv => MscDiv
  | TileBinMax => MscMax
  | TileBinMin => MscMin
  end.

Definition red_mos (rop : tile_reduce_op) : mosaic_reduce_op :=
  match rop with
  | TileRedAdd => MredAdd
  | TileRedMax => MredMax
  end.

Definition lut_mos (lop : tile_lut_op) : option mosaic_unary_op :=
  match lop with
  | TileLutExp => Some MunExp
  | TileLutTanh => Some MunTanh
  | TileLutRsqrt => Some MunRsqrt
  | TileLutRecip => Some MunReciprocal
  | TileLutSilu => None
  end.

Definition uop_mos (uop : tile_exact_uop) : option mosaic_unary_op :=
  match uop with
  | TileUnaryCopy => Some MunCopy
  | TileUnaryNeg => Some MunNeg
  | TileUnaryAbs => Some MunAbs
  | TileUnarySqrt => Some MunSqrt
  | TileUnarySquare => None
  | TileUnaryCast TileBF16 => Some MunCastBf16
  | TileUnaryCast TileF32 => Some MunCastF32
  | TileUnaryCast TileF8E4M3 => None
  end.

Definition acc_mos (am : tile_acc_mode) : mosaic_accum_mode :=
  match am with
  | TamOverwrite => MaccFalse
  | TamAccum => MaccTrue
  | TamOnLoopIv iv => MaccGtZero iv
  end.

(** Affine index extraction for exact Mosaic index lowering and DMA slice-extent checking,
    including nested affine sums/differences such as [(iv + 128) + 128] used by
    double-buffered ping-pong loops. *)
Fixpoint tix_affine_fold (e : tix_expr) : option (option string * Z) :=
  match e with
  | TixConst z => Some (None, z)
  | TixVar iv => Some (Some iv, 0%Z)
  | TixAdd a b =>
      match tix_affine_fold a, tix_affine_fold b with
      | Some (None, x), Some (v, y) => Some (v, (x + y)%Z)
      | Some (v, x), Some (None, y) => Some (v, (x + y)%Z)
      | _, _ => None
      end
  | TixSub a b =>
      match tix_affine_fold a, tix_affine_fold b with
      | Some (v, x), Some (None, y) => Some (v, (x - y)%Z)
      | _, _ => None
      end
  | _ =>
      match tix_eval_const e with
      | Some z => Some (None, z)
      | None => None
      end
  end.

Definition tix_to_affine_opt (e : tix_expr) : option (option string * Z) :=
  if negb (tix_no_zero_mulb e) then None
  else tix_affine_fold (tix_simplify e).

Definition opt_str_eqb (a b : option string) : bool :=
  match a, b with
  | None, None => true
  | Some u, Some v => String.eqb u v
  | _, _ => false
  end.

Definition lower_tix_mos (e : tix_expr) : option mosaic_idx :=
  match tix_to_affine_opt e with
  | None => None
  | Some (None, z) => Some (MidxConst z)
  | Some (Some iv, d) =>
      if Z.eqb d 0%Z then Some (MidxVar iv)
      else if (0 <=? d)%Z then Some (MidxVarAdd iv d)
      else Some (MidxVarSub iv (-d)%Z)
  end.

Definition tile_slice_len_mosb (s : tile_slice) (len : nat) : bool :=
  match s with
  | TisIndex e =>
      match tix_to_affine_opt e with
      | Some _ => Nat.eqb len 1%nat
      | None => false
      end
  | TisRange lo hi =>
      match tix_to_affine_opt lo, tix_to_affine_opt hi with
      | Some (v1, d1), Some (v2, d2) =>
          opt_str_eqb v1 v2 && Z.eqb (d2 - d1) (Z.of_nat len)
      | _, _ => false
      end
  end.

Definition tile_slices_match_dims_mosb (ss : list tile_slice) (p f : nat) : bool :=
  match ss with
  | [] => true
  | [s0] => tile_slice_len_mosb s0 p
  | [s0; s1] => tile_slice_len_mosb s0 p && tile_slice_len_mosb s1 (Nat.max 1%nat f)
  | _ => false
  end.

Definition lower_slice_mos (s : tile_slice) : option mosaic_idx :=
  match s with
  | TisIndex e => lower_tix_mos e
  | TisRange lo _ => lower_tix_mos lo
  end.

Definition lower_vmem_idx_mos (r : tile_ref) (f_len : nat) : option (list mosaic_idx) :=
  match tr_slices r with
  | [] =>
      Some (if Nat.eqb f_len 0%nat then [MidxConst 0%Z] else [MidxConst 0%Z; MidxConst 0%Z])
  | sls => map_option lower_slice_mos sls
  end.

Definition lower_scalar_mos (sc : tile_scalar) : option mosaic_float :=
  match sc with
  | TscInt z => Some (MfltInt z)
  | TscSci m e => Some (MfltSci m e)
  | TscRatio num den =>
      if Z.eqb den 0%Z then None else Some (ratio_to_mosaic_float num den)
  | TscRef _ => None
  end.

Definition lower_scalar_step_mos (sid : nat) (sv : string) (did : nat) (dv : string)
    (op : tile_bin_op) (c : tile_scalar) (dims_opt : option (nat * nat))
    : option mosaic_stmt :=
  match lower_scalar_mos c with
  | Some mf => Some (MsVpuScalar (Some (sid, sv)) did dv (sc_mos op) mf dims_opt)
  | None =>
      match c with
      | TscRef r_sc =>
          match tile_ref_unsliced_tile_id_name r_sc with
          | Some (rid, rv) => Some (MsVpuBinary sid rid did sv rv dv (bin_mos op) dims_opt)
          | None => None
          end
      | _ => None
      end
  end.

Definition lower_dom_mos (dom_opt : option (tile_scalar * tile_scalar))
    : option (option (mosaic_float * mosaic_float)) :=
  match dom_opt with
  | None => Some None
  | Some (lo, hi) =>
      match lower_scalar_mos lo, lower_scalar_mos hi with
      | Some l, Some h => Some (Some (l, h))
      | _, _ => None
      end
  end.

Fixpoint lower_stmt_mos (pl : tpu_tile_placement) (sem_next : Z) (st : tile_stmt)
    {struct st} : option (list mosaic_stmt * Z) :=
  let fix go (sn : Z) (xs : list tile_stmt) {struct xs}
      : option (list mosaic_stmt * Z) :=
    match xs with
    | [] => Some ([], sn)
    | s :: rest =>
        match lower_stmt_mos pl sn s with
        | None => None
        | Some (ys, sn1) =>
            match go sn1 rest with
            | None => None
            | Some (zs, sn2) => Some (ys ++ zs, sn2)
            end
        end
    end in
  match st with
  | TsAllocTile tid name p_dim f_dims dt zeroed =>
      match lookup_tpu_placement pl tid, dt_mos dt with
      | Some buf, Some mdt =>
          Some ([MsVmemAlloc tid name (p_dim :: f_dims) mdt buf zeroed], sem_next)
      | _, _ => None
      end
  | TsZeroTile tid name => Some ([MsVmemZero tid name], sem_next)
  | TsFreeTile tid => Some ([MsVmemFree tid], sem_next)
  | TsAllocAccum _ _ _ _ => Some ([], sem_next)
  (* Fix M1: fail closed on TsLet for TPU Mosaic (no Mosaic scalar-index let statement). *)
  | TsLet _ _ => None
  | TsFor iv lo hi step _ body =>
      match tix_eval_const lo, tix_eval_const hi, tix_eval_const step, go sem_next body with
      | Some l, Some h, Some s, Some (body', sn') =>
          match body' with
          | [] => None
          | _ =>
              if (0 <=? l)%Z && (0 <? s)%Z then Some ([MsFor iv l h s body'], sn') else None
          end
      | _, _, _, _ => None
      end
  | TsHbmLoad dst src p_len f_len zero_pad =>
      if negb (is_hbm_refb src) then None
      else if zero_pad && negb (match tr_slices dst with [] => true | _ => false end) then None
      else if negb (tile_slices_match_dims_mosb (tr_slices src) p_len f_len &&
                    tile_slices_match_dims_mosb (tr_slices dst) p_len f_len) then None
      else
        match tile_ref_tile_id_name dst with
        | None => None
        | Some (dst_tid, dst_v) =>
            match lookup_tpu_placement pl dst_tid,
                  map_option lower_slice_mos (tr_slices src),
                  lower_vmem_idx_mos dst f_len with
            | Some buf, Some src_idx, Some dst_idx =>
                let hbm_v := tile_buf_ref_name (tr_id src) in
                let sem := Z.modulo sem_next 8%Z in
                let pre := if zero_pad then [MsVmemZero dst_tid dst_v] else [] in
                Some (pre ++
                      [MsEnqueueDma sem dst_tid (tvb_byte_len buf)
                         hbm_v src_idx dst_v dst_idx p_len f_len;
                       MsWaitDma sem],
                      (sem_next + 1)%Z)
            | _, _, _ => None
            end
        end
  | TsHbmStore dst src p_len f_len =>
      if negb (is_hbm_refb dst) then None
      else if negb (tile_slices_match_dims_mosb (tr_slices src) p_len f_len &&
                    tile_slices_match_dims_mosb (tr_slices dst) p_len f_len) then None
      else
        match tile_ref_tile_id_name src with
        | None => None
        | Some (src_tid, src_v) =>
            match lookup_tpu_placement pl src_tid,
                  lower_vmem_idx_mos src f_len,
                  map_option lower_slice_mos (tr_slices dst) with
            | Some buf, Some src_idx, Some dst_idx =>
                let hbm_v := tile_buf_ref_name (tr_id dst) in
                let sem := Z.modulo sem_next 8%Z in
                Some ([MsEnqueueDma sem src_tid (tvb_byte_len buf)
                         src_v src_idx hbm_v dst_idx p_len f_len;
                       MsWaitDma sem],
                      (sem_next + 1)%Z)
            | _, _, _ => None
            end
        end
  | TsContraction _ acc_ref lhs rhs m k n in_dt acc dr =>
      if negb (tile_dtype_eqb in_dt TileBF16 && negb dr) then None
      else
        match tile_ref_unsliced_tile_id_name lhs, tile_ref_unsliced_tile_id_name rhs,
              tile_ref_unsliced_tile_id_name acc_ref with
        | Some (lid, lv), Some (rid, rv), Some (aid, av) =>
            (* TsContraction carries (m, k, n); MsMatmul takes (m, n, k). *)
            Some ([MsMatmul lid rid aid lv rv av m n k (acc_mos acc)], sem_next)
        | _, _, _ => None
        end
  | TsTranspose _ _ dst src rows cols dt _ =>
      match dt_mos dt, tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst with
      | Some _, Some (sid, sv), Some (did, dv) =>
          Some ([MsXluTranspose sid did sv dv rows cols], sem_next)
      | _, _, _ => None
      end
  | TsRowReduce dst src rop axis p f =>
      if negb (Nat.eqb axis 0%nat || Nat.eqb axis 1%nat) then None
      else
        match tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst with
        | Some (sid, sv), Some (did, dv) =>
            Some ([MsVpuReduce sid did sv dv (red_mos rop) axis p f], sem_next)
        | _, _ => None
        end
  | TsBroadcastRow dst src p f dt =>
      match dt_mos dt, tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst with
      | Some _, Some (sid, sv), Some (did, dv) =>
          Some ([MsVpuUnary sid did sv dv MunCopy None (Some (p, f))], sem_next)
      | _, _, _ => None
      end
  | TsElemBinary dst lhs rhs bop dims_opt =>
      match tile_ref_unsliced_tile_id_name lhs, tile_ref_unsliced_tile_id_name rhs,
            tile_ref_unsliced_tile_id_name dst with
      | Some (lid, lv), Some (rid, rv), Some (did, dv) =>
          Some ([MsVpuBinary lid rid did lv rv dv (bin_mos bop) dims_opt], sem_next)
      | _, _, _ => None
      end
  | TsElemScalar dst src op0 c0 op1_opt _ dims_opt =>
      match tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst with
      | Some (sid, sv), Some (did, dv) =>
          match lower_scalar_step_mos sid sv did dv op0 c0 dims_opt with
          | Some st0 =>
              match op1_opt with
              | None => Some ([st0], sem_next)
              | Some (op1, c1) =>
                  let c1_no_alias :=
                    match c1 with
                    | TscRef r1 => negb (String.eqb dv (tile_buf_ref_name (tr_id r1)))
                    | _ => true
                    end in
                  if c1_no_alias then
                    match lower_scalar_step_mos did dv did dv op1 c1 dims_opt with
                    | Some st1 => Some ([st0; st1], sem_next)
                    | None => None
                    end
                  else None
              end
          | None => None
          end
      | _, _ => None
      end
  | TsFillScalar dst c0 dims_opt =>
      match tile_ref_unsliced_tile_id_name dst with
      | Some (did, dv) =>
          match lower_scalar_mos c0 with
          | Some mf0 =>
              Some ([MsVpuScalar None did dv MscFill mf0 dims_opt], sem_next)
          | None =>
              match c0 with
              | TscRef r_sc =>
                  match tile_ref_unsliced_tile_id_name r_sc with
                  | Some (sid, sv) =>
                      Some ([MsVpuUnary sid did sv dv MunCopy None dims_opt], sem_next)
                  | None => None
                  end
              | _ => None
              end
          end
      | None => None
      end
  | TsElemLut dst src lop sc_opt domain_opt _ dims_opt =>
      match tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst,
            lut_mos lop, lower_dom_mos domain_opt with
      | Some (sid, sv), Some (did, dv), Some muop, Some dom' =>
          match sc_opt with
          | None => Some ([MsVpuUnary sid did sv dv muop dom' dims_opt], sem_next)
          | Some sc =>
              match lower_scalar_mos sc with
              | Some mf =>
                  Some ([MsVpuScalar (Some (sid, sv)) did dv MscMul mf dims_opt;
                         MsVpuUnary did did dv dv muop dom' dims_opt], sem_next)
              | None => None
              end
          end
      | _, _, _, _ => None
      end
  | TsElemUnaryExact dst src uop _ dims_opt =>
      match tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst with
      | Some (sid, sv), Some (did, dv) =>
          match uop with
          | TileUnarySquare =>
              Some ([MsVpuBinary sid sid did sv sv dv MbinMul dims_opt], sem_next)
          | _ =>
              match uop_mos uop with
              | Some muop => Some ([MsVpuUnary sid did sv dv muop None dims_opt], sem_next)
              | None => None
              end
          end
      | _, _ => None
      end
  | TsAccumDrain _ _ _ _ _ _ _
  | TsIf _ _ _ | TsActReduce _ _ _ _ _ _ _ _ | TsCausalMask _ _ _ _ _
  | TsAffineScan _ _ _ _ _ _ _ _ | TsCoreBarrier _ => None
  end.

Fixpoint lower_stmts_mos (pl : tpu_tile_placement) (sem_next : Z)
    (stmts : list tile_stmt) : option (list mosaic_stmt * Z) :=
  match stmts with
  | [] => Some ([], sem_next)
  | s :: rest =>
      match lower_stmt_mos pl sem_next s with
      | None => None
      | Some (ys, sn1) =>
          match lower_stmts_mos pl sn1 rest with
          | None => None
          | Some (zs, sn2) => Some (ys ++ zs, sn2)
          end
      end
  end.

(** Decidable check verifying disjoint HBM vs VMEM variable classification for
    Mosaic DMA direction disambiguation. *)
Fixpoint tile_stmt_mos_spaces_okb (is_vmem : string -> bool) (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsFor _ _ _ _ _ body => forallb (tile_stmt_mos_spaces_okb is_vmem) body
  | TsHbmLoad dst src _ _ _ =>
      negb (is_vmem (tile_buf_ref_name (tr_id src))) &&
      is_vmem (tile_buf_ref_name (tr_id dst))
  | TsHbmStore dst src _ _ =>
      is_vmem (tile_buf_ref_name (tr_id src)) &&
      negb (is_vmem (tile_buf_ref_name (tr_id dst)))
  | _ => true
  end.

Definition tile_stmts_mos_spaces_okb (is_vmem : string -> bool) (stmts : list tile_stmt) : bool :=
  forallb (tile_stmt_mos_spaces_okb is_vmem) stmts.

(** Decidable VMEM broadcast-shape compatibility validators ensuring that every
    [MsVpuBinary] read via [mosaic_bcast_read] agrees exactly with the
    corresponding [TileKernelIR] pointwise, column-vector, row-vector, or
    scalar-broadcast read semantics. *)
Definition mos_shape_no_bcast_okb (shapes : mosaic_vmem_shape_env)
    (dims_opt : option (nat * nat)) (v : string) : bool :=
  match shapes v with
  | Some (rp, rf) =>
      match dims_opt with
      | Some (p, f) =>
          (negb (Nat.eqb rp 1%nat) || Nat.leb p 1%nat) &&
          (negb (Nat.eqb rf 1%nat) || Nat.leb f 1%nat)
      | None => negb (Nat.eqb rp 1%nat) && negb (Nat.eqb rf 1%nat)
      end
  | None => false
  end.

Definition mos_shape_col_vec_okb (shapes : mosaic_vmem_shape_env)
    (dims_opt : option (nat * nat)) (v : string) : bool :=
  match shapes v with
  | Some (rp, rf) =>
      match dims_opt with
      | Some (p, f) =>
          (negb (Nat.eqb rp 1%nat) || Nat.leb p 1%nat) &&
          (Nat.eqb rf 1%nat || Nat.leb f 1%nat)
      | None => negb (Nat.eqb rp 1%nat) && Nat.eqb rf 1%nat
      end
  | None => false
  end.

Definition mos_shape_row_vec_okb (shapes : mosaic_vmem_shape_env)
    (dims_opt : option (nat * nat)) (v : string) : bool :=
  match shapes v with
  | Some (rp, rf) =>
      match dims_opt with
      | Some (p, f) =>
          (Nat.eqb rp 1%nat || Nat.leb p 1%nat) &&
          (negb (Nat.eqb rf 1%nat) || Nat.leb f 1%nat)
      | None => Nat.eqb rp 1%nat && negb (Nat.eqb rf 1%nat)
      end
  | None => false
  end.

Definition mos_shape_scalar_okb (shapes : mosaic_vmem_shape_env)
    (dims_opt : option (nat * nat)) (v : string) : bool :=
  match shapes v with
  | Some (rp, rf) =>
      match dims_opt with
      | Some (p, f) =>
          (Nat.eqb rp 1%nat || Nat.leb p 1%nat) &&
          (Nat.eqb rf 1%nat || Nat.leb f 1%nat)
      | None => Nat.eqb rp 1%nat && Nat.eqb rf 1%nat
      end
  | None => false
  end.

Definition tile_scalar_step_mos_shapes_okb (shapes : mosaic_vmem_shape_env)
    (dims_opt : option (nat * nat)) (sv : string) (c : tile_scalar) : bool :=
  match c with
  | TscRef r_sc =>
      mos_shape_no_bcast_okb shapes dims_opt sv &&
      mos_shape_col_vec_okb shapes dims_opt (tile_buf_ref_name (tr_id r_sc))
  | _ => true
  end.

Fixpoint tile_stmt_mos_shapes_okb (shapes : mosaic_vmem_shape_env) (st : tile_stmt)
    {struct st} : bool :=
  match st with
  | TsFor _ _ _ _ _ body => forallb (tile_stmt_mos_shapes_okb shapes) body
  | TsBroadcastRow _ src p f _ =>
      mos_shape_row_vec_okb shapes (Some (p, f)) (tile_buf_ref_name (tr_id src))
  | TsElemBinary _ lhs rhs _ dims_opt =>
      mos_shape_no_bcast_okb shapes dims_opt (tile_buf_ref_name (tr_id lhs)) &&
      mos_shape_no_bcast_okb shapes dims_opt (tile_buf_ref_name (tr_id rhs))
  | TsElemScalar dst src _ c0 op1_opt _ dims_opt =>
      tile_scalar_step_mos_shapes_okb shapes dims_opt (tile_buf_ref_name (tr_id src)) c0 &&
      match op1_opt with
      | None => true
      | Some (_, c1) =>
          tile_scalar_step_mos_shapes_okb shapes dims_opt (tile_buf_ref_name (tr_id dst)) c1
      end
  | TsFillScalar _ c0 dims_opt =>
      match c0 with
      | TscRef r_sc =>
          mos_shape_scalar_okb shapes dims_opt (tile_buf_ref_name (tr_id r_sc))
      | _ => true
      end
  | TsElemLut dst src _ sc_opt _ _ dims_opt =>
      match sc_opt with
      | None => mos_shape_no_bcast_okb shapes dims_opt (tile_buf_ref_name (tr_id src))
      | Some _ => mos_shape_no_bcast_okb shapes dims_opt (tile_buf_ref_name (tr_id dst))
      end
  | TsElemUnaryExact _ src _ _ dims_opt =>
      mos_shape_no_bcast_okb shapes dims_opt (tile_buf_ref_name (tr_id src))
  | _ => true
  end.

Definition tile_stmts_mos_shapes_okb (shapes : mosaic_vmem_shape_env)
    (stmts : list tile_stmt) : bool :=
  forallb (tile_stmt_mos_shapes_okb shapes) stmts.

Definition lower_hbm_arg_mos (d : tile_hbm_decl) : option mosaic_hbm_arg :=
  match dt_mos (thd_dt d) with
  | Some mdt => Some (mk_mosaic_hbm_arg (thd_name d) (thd_static_shape d) mdt)
  | None => None
  end.

(** Fix M-1: verify that every [TamOnLoopIv iv] in a Mosaic program is enclosed
    by a [TsFor iv] with constant non-negative start and positive step, so
    [MaccGtZero iv] ([0 < z]) coincides with [TamOnLoopIv iv] ([z <> 0]). *)
Fixpoint tile_stmt_mos_ivs_okb (ivs : list string) (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsFor iv lo _ step _ body =>
      match tix_eval_const lo, tix_eval_const step with
      | Some l, Some s =>
          (0 <=? l)%Z && (0 <? s)%Z &&
          forallb (tile_stmt_mos_ivs_okb (iv :: ivs)) body
      | _, _ => false
      end
  | TsContraction _ _ _ _ _ _ _ _ (TamOnLoopIv iv) _ => string_inb iv ivs
  | _ => true
  end.

Definition tile_stmts_mos_ivs_okb (ivs : list string) (stmts : list tile_stmt) : bool :=
  forallb (tile_stmt_mos_ivs_okb ivs) stmts.

(** Proved TPU Multi-Semaphore Async DMA Wait-Sinking Pass ([mosaic_pipeline_dma_stmts]):
    Sinks each [MsWaitDma sem] paired with [MsEnqueueDma sem ...] as late as
    possible within its enclosing block across semaphores [0..7], flushing
    selectively before any conflicting semaphore reuse, VMEM buffer access,
    HBM RAW/WAR/WAW hazard, [MsFor] boundary, or block exit.
    Preserves [mosaic_strip_waits] identically, yielding an axiom-free
    bidirectional equivalence under [eval_mosaic_stmts] while allowing batched
    multi-semaphore loads/stores and DMA+compute overlap across independent
    VMEM buffers. *)
Record mos_pending_dma : Type := mk_mos_pending_dma {
  mpd_sem : Z;
  mpd_vmem_id : nat;
  mpd_src_var : string;
  mpd_dst_var : string
}.

Definition mos_flush_waits (ps : list mos_pending_dma) : list mosaic_stmt :=
  map (fun p => MsWaitDma (mpd_sem p)) ps.

Definition mosaic_stmt_vmem_ids (st : mosaic_stmt) : list nat :=
  match st with
  | MsVmemAlloc bid _ _ _ _ _ | MsVmemZero bid _ | MsVmemUse bid _ | MsVmemFree bid => [bid]
  | MsEnqueueDma _ bid _ _ _ _ _ _ _ => [bid]
  | MsWaitDma _ => []
  | MsMatmul lid rid aid _ _ _ _ _ _ _ => [lid; rid; aid]
  | MsXluTranspose sid did _ _ _ _ => [sid; did]
  | MsVpuReduce sid did _ _ _ _ _ _ => [sid; did]
  | MsVpuUnary sid did _ _ _ _ _ => [sid; did]
  | MsVpuBinary lid rid did _ _ _ _ _ => [lid; rid; did]
  | MsVpuScalar (Some (sid, _)) did _ _ _ _ => [sid; did]
  | MsVpuScalar None did _ _ _ _ => [did]
  | MsFor _ _ _ _ _ => []
  end.

Definition mos_pending_conflicts_stmt (p : mos_pending_dma) (st : mosaic_stmt) : bool :=
  match st with
  | MsFor _ _ _ _ _ => true
  | MsWaitDma sem => Z.eqb (mpd_sem p) sem
  | MsEnqueueDma sem bid _ sv _ dv _ _ _ =>
      Z.eqb (mpd_sem p) sem ||
      Nat.eqb (mpd_vmem_id p) bid ||
      String.eqb (mpd_dst_var p) sv ||
      String.eqb (mpd_dst_var p) dv ||
      String.eqb (mpd_src_var p) dv
  | _ => existsb (Nat.eqb (mpd_vmem_id p)) (mosaic_stmt_vmem_ids st)
  end.

Fixpoint mosaic_pipeline_dma_stmt (st : mosaic_stmt) {struct st} : mosaic_stmt :=
  let fix go (pending : list mos_pending_dma) (xs : list mosaic_stmt) {struct xs}
      : list mosaic_stmt :=
    match xs with
    | [] => mos_flush_waits pending
    | (MsEnqueueDma sem bid bytes sv si dv di rows cols as enq) :: tl =>
        let to_flush := filter (fun p => mos_pending_conflicts_stmt p enq) pending in
        let keep := filter (fun p => negb (mos_pending_conflicts_stmt p enq)) pending in
        match tl with
        | MsWaitDma sem' :: rest =>
            if Z.eqb sem sem' then
              let entry := mk_mos_pending_dma sem bid sv dv in
              mos_flush_waits to_flush ++ enq :: go (keep ++ [entry]) rest
            else
              mos_flush_waits to_flush ++ enq :: go keep tl
        | _ =>
            mos_flush_waits to_flush ++ enq :: go keep tl
        end
    | MsWaitDma sem :: rest =>
        mos_flush_waits pending ++ MsWaitDma sem :: go [] rest
    | (MsFor _ _ _ _ _ as lp) :: rest =>
        mos_flush_waits pending ++
        mosaic_pipeline_dma_stmt lp :: go [] rest
    | s :: rest =>
        let to_flush := filter (fun p => mos_pending_conflicts_stmt p s) pending in
        let keep := filter (fun p => negb (mos_pending_conflicts_stmt p s)) pending in
        mos_flush_waits to_flush ++ s :: go keep rest
    end in
  match st with
  | MsFor iv start stop step body => MsFor iv start stop step (go [] body)
  | _ => st
  end.

Fixpoint mosaic_pipeline_dma_go (pending : list mos_pending_dma) (xs : list mosaic_stmt)
    {struct xs} : list mosaic_stmt :=
  match xs with
  | [] => mos_flush_waits pending
  | (MsEnqueueDma sem bid bytes sv si dv di rows cols as enq) :: tl =>
      let to_flush := filter (fun p => mos_pending_conflicts_stmt p enq) pending in
      let keep := filter (fun p => negb (mos_pending_conflicts_stmt p enq)) pending in
      match tl with
      | MsWaitDma sem' :: rest =>
          if Z.eqb sem sem' then
            let entry := mk_mos_pending_dma sem bid sv dv in
            mos_flush_waits to_flush ++ enq :: mosaic_pipeline_dma_go (keep ++ [entry]) rest
          else
            mos_flush_waits to_flush ++ enq :: mosaic_pipeline_dma_go keep tl
      | _ =>
          mos_flush_waits to_flush ++ enq :: mosaic_pipeline_dma_go keep tl
      end
  | MsWaitDma sem :: rest =>
      mos_flush_waits pending ++ MsWaitDma sem :: mosaic_pipeline_dma_go [] rest
  | (MsFor _ _ _ _ _ as lp) :: rest =>
      mos_flush_waits pending ++
      mosaic_pipeline_dma_stmt lp :: mosaic_pipeline_dma_go [] rest
  | s :: rest =>
      let to_flush := filter (fun p => mos_pending_conflicts_stmt p s) pending in
      let keep := filter (fun p => negb (mos_pending_conflicts_stmt p s)) pending in
      mos_flush_waits to_flush ++ s :: mosaic_pipeline_dma_go keep rest
  end.

Definition mosaic_pipeline_dma_stmts (xs : list mosaic_stmt) : list mosaic_stmt :=
  mosaic_pipeline_dma_go [] xs.

Definition lower_tile_program_to_mosaic (_gen : tpu_gen)
    (tp : tile_program) (pl : tpu_tile_placement) : option mosaic_kernel :=
  match map_option lower_hbm_arg_mos (tp_hbm_decls tp),
        lower_stmts_mos pl 0%Z (tp_body tp) with
  | Some args, Some (body', _) =>
      let body_pipe := mosaic_pipeline_dma_stmts body' in
      if tile_stmts_mos_spaces_okb (mosaic_vmem_vars body_pipe) (tp_body tp) &&
         tile_stmts_mos_shapes_okb (mosaic_vmem_shapes body_pipe) (tp_body tp) &&
         tile_stmts_mos_ivs_okb [] (tp_body tp) then
        Some (mk_mosaic_kernel (tp_name tp) args body_pipe)
      else None
  | _, _ => None
  end.

(** ** 5. Minimal-TCB Verified Finalizers & Unified Artifact Compiler *)

Definition finalize_nki_artifact (target : baseline_target) (pol : tile_numerical_policy)
    (discarded arg_bufs write_bufs scalar_arg_positions : list nat) (nk : nki_kernel)
    : option compiled_tile_artifact :=
  if nki_policy_okb pol (nk_body nk) then
    match emit_verified_nki_kernel target nk with
    | Some (code, manifest) =>
        Some {| cta_backend := "neuron-nki";
                cta_artifact_ext := ".nki.py";
                cta_code := code;
                cta_manifest_json := manifest;
                cta_policy := tile_numerical_policy_name pol;
                cta_lnc_cores := nk_lnc_cores nk;
                cta_premises := nki_premises_for pol (nk_body nk);
                cta_discarded_bufs := discarded;
                cta_arg_bufs := arg_bufs;
                cta_write_bufs := write_bufs;
                cta_scalar_arg_positions := scalar_arg_positions |}
    | None => None
    end
  else None.

Definition finalize_mosaic_artifact (target : baseline_target) (pol : tile_numerical_policy)
    (discarded arg_bufs write_bufs scalar_arg_positions : list nat) (mk : mosaic_kernel)
    : option compiled_tile_artifact :=
  if mosaic_policy_okb pol (mk_body mk) then
    match emit_verified_mosaic_kernel target mk with
    | Some (code, manifest) =>
        Some {| cta_backend := "mosaic-tpu";
                cta_artifact_ext := ".tpu.mlir";
                cta_code := code;
                cta_manifest_json := manifest;
                cta_policy := tile_numerical_policy_name pol;
                cta_lnc_cores := 1%Z;
                cta_premises := mosaic_premises_for pol (mk_body mk);
                cta_discarded_bufs := discarded;
                cta_arg_bufs := arg_bufs;
                cta_write_bufs := write_bufs;
                cta_scalar_arg_positions := scalar_arg_positions |}
    | None => None
    end
  else None.

Definition compile_tile_program_to_artifact
    (target : baseline_target) (pol : tile_numerical_policy)
    (tp : tile_program) (pl : tile_program_placement)
    : option compiled_tile_artifact :=
  if negb (tile_program_policy_okb pol tp) then None
  else
    let scalar_arg_pos := collect_tile_scalar_param_ids (tp_body tp) in
    match nki_target_gen target, pl with
    | Some gen, PlTrn trn_pl =>
        match lower_tile_program_to_nki gen tp trn_pl with
        | Some nk =>
            finalize_nki_artifact target pol
              (tp_discarded_bufs tp) (tp_arg_bufs tp) (tp_written_bufs tp) scalar_arg_pos nk
        | None => None
        end
    | None, PlTpu tpu_pl =>
        match mosaic_target_gen target with
        | Some gen =>
            let mos_ratio_ok :=
              match pol with
              | TilePolicyBounded => true
              | TilePolicyExact => forallb tile_stmt_mos_exact_okb (tp_body tp)
              end in
            if mos_ratio_ok then
              match lower_tile_program_to_mosaic gen tp tpu_pl with
              | Some mk =>
                  finalize_mosaic_artifact target pol
                    (tp_discarded_bufs tp) (tp_arg_bufs tp) (tp_written_bufs tp) scalar_arg_pos mk
              | None => None
              end
            else None
        | None => None
        end
    | _, _ => None
    end.

(** ** 6. Hardware Algebraic Laws for Faithful Backend Refinement (Fix H-2) *)

(** IEEE-754 binary32 non-NaN predicate (pure integer arithmetic, zero [Reals]). *)
Definition fp32_non_nanb (x : Z) : bool :=
  match floating_compute_decode Binary32 x with
  | S754_nan => false
  | _ => true
  end.

Fixpoint tile_stmt_has_unary_negb (st : tile_stmt) {struct st} : bool :=
  let fix go (xs : list tile_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => tile_stmt_has_unary_negb s || go r end in
  match st with
  | TsElemUnaryExact _ _ TileUnaryNeg _ _ => true
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb || go eb
  | _ => false
  end.

Definition tile_stmts_has_unary_negb (stmts : list tile_stmt) : bool :=
  existsb tile_stmt_has_unary_negb stmts.

(** Honest IEEE-754 binary32 NaN-payload guard for NKI [TileUnaryNeg]:
    On real binary32 hardware ([tile_hw_exact_ieee]), multiplying by [-1.0]
    equals bitwise sign-flip [Z.lxor x (2^31)] on EVERY non-NaN binary32 word
    ([nhl_uop_neg]), differing ONLY on non-canonical NaN payloads.
    For kernels without [TileUnaryNeg] (or hardware matching on NaN payloads),
    [nki_neg_nan_ok] holds unconditionally. *)
Definition hw_neg_nan_match (hw : tile_hw_ops) : Prop :=
  forall neg1 x,
    thw_eval_int hw (-1)%Z = Some neg1 ->
    fp32_non_nanb x = false ->
    thw_bin_op hw TileBinMul x neg1 = thw_uop hw TileUnaryNeg x.

Definition nki_neg_nan_ok (hw : tile_hw_ops) (stmts : list tile_stmt) : Prop :=
  tile_stmts_has_unary_negb stmts = false \/ hw_neg_nan_match hw.

Record nki_hw_laws (pol : tile_numerical_policy) (hw : tile_hw_ops) : Prop := mk_nki_hw_laws {
  nhl_ext : tile_hw_extensional hw;
  nhl_eval_zero_int : thw_eval_int hw 0%Z = Some 0%Z;
  nhl_eval_zero_sci : forall e,
    sci_fp32_exactb 0%Z e = true ->
    thw_eval_sci hw 0%Z e = Some 0%Z;
  nhl_act_copy_scale : forall sc x,
    thw_act_op hw TactCopy (Some sc) None x = thw_bin_op hw TileBinMul x sc;
  nhl_lut_act : pol = TilePolicyBounded ->
    forall lop sc x,
      thw_act_op hw (nki_act_to_tile (lut_act_nki lop)) sc None x =
      thw_lut_op hw lop sc x;
  nhl_uop_copy : forall x, thw_uop hw TileUnaryCopy x = Some x;
  nhl_uop_neg : forall neg1 x,
    thw_eval_int hw (-1)%Z = Some neg1 ->
    fp32_non_nanb x = true ->
    thw_bin_op hw TileBinMul x neg1 = thw_uop hw TileUnaryNeg x;
  nhl_act_sqrt : forall x, thw_act_op hw TactSqrt None None x = thw_uop hw TileUnarySqrt x;
  nhl_act_square : forall x, thw_act_op hw TactSquare None None x = thw_uop hw TileUnarySquare x
}.

Record mosaic_hw_laws (pol : tile_numerical_policy) (hw : tile_hw_ops) : Prop := mk_mosaic_hw_laws {
  mhl_ext : tile_hw_extensional hw;
  mhl_transpose_bit_exact : forall be dt rows cols g,
    (pol = TilePolicyExact -> be = true) ->
    dt <> TileF8E4M3 ->
    thw_transpose hw true TileF32 rows cols g = thw_transpose hw be dt rows cols g;
  mhl_ratio_12_exact : forall num den,
    ratio_exact_12_decb num den = true ->
    ratio_fp32_exactb num den = true ->
    eval_mosaic_float hw (ratio_to_mosaic_float num den) = thw_eval_ratio hw num den;
  mhl_ratio_12_bounded : pol = TilePolicyBounded ->
    forall num den,
      den <> 0%Z ->
      eval_mosaic_float hw (ratio_to_mosaic_float num den) = thw_eval_ratio hw num den;
  mhl_sci_neg_ratio : pol = TilePolicyBounded ->
    forall m e,
      (-12 <= e < 0)%Z ->
      thw_eval_ratio hw m (Z.pow 10 (- e)) = thw_eval_sci hw m e;
  mhl_lut_prescale : pol = TilePolicyBounded ->
    forall lop sc x y,
      thw_bin_op hw TileBinMul x sc = Some y ->
      thw_lut_op hw lop None y = thw_lut_op hw lop (Some sc) x;
  mhl_uop_square : forall x,
    thw_bin_op hw TileBinMul x x = thw_uop hw TileUnarySquare x;
  mhl_uop_copy : forall x,
    thw_uop hw TileUnaryCopy x = Some x;
  mhl_bcast_row : forall p f g r c,
    (r < p)%nat -> (c < f)%nat ->
    thw_bcast_row hw p f g r c = g 0%nat c
}.

(** ** 7. Core NKI Semantic Refinement Proof ([lower_stmts_nki_refines]) *)

Local Lemma eval_lower_tix_nki : forall env pid e,
  eval_nix env pid (lower_tix_nki e) = eval_tix env pid e.
Proof.
  intros env pid e. induction e; cbn; try reflexivity;
    rewrite IHe1, IHe2; reflexivity.
Qed.

Local Lemma eval_lower_cond_nki : forall env pid c,
  eval_nki_cond env pid (lower_cond_nki c) = eval_tcond env pid c.
Proof.
  intros env pid c. induction c; cbn.
  - rewrite !eval_lower_tix_nki.
    destruct op; reflexivity.
  - rewrite IHc1, IHc2. reflexivity.
  - rewrite IHc1, IHc2. reflexivity.
Qed.

Local Lemma eval_lower_slice_nki : forall env pid s,
  eval_nki_slice env pid (lower_slice_nki s) = eval_slice_axis env pid s.
Proof.
  intros env pid [e | lo hi]; cbn; rewrite !eval_lower_tix_nki; reflexivity.
Qed.

Local Lemma eval_lower_slices_nki : forall env pid ss,
  eval_nki_slices env pid (map lower_slice_nki ss) = eval_slices_all env pid ss.
Proof.
  intros env pid ss. induction ss as [|s rest IH]; cbn; [reflexivity|].
  rewrite eval_lower_slice_nki, IH. reflexivity.
Qed.

Local Lemma eval_lower_ref_read_nki_hbm : forall st r,
  is_hbm_refb r = true ->
  eval_nki_ref_read NmsHbm st (lower_ref_nki r) = eval_ref_read st r.
Proof.
  intros st [id sls] Hhbm. cbn in Hhbm.
  destruct id; try discriminate.
  unfold eval_nki_ref_read, eval_ref_read. cbn.
  rewrite eval_lower_slices_nki. reflexivity.
Qed.

Local Lemma eval_lower_ref_read_nki_sbuf : forall st r,
  is_tile_refb r = true ->
  eval_nki_ref_read NmsSbuf st (lower_ref_nki r) = eval_ref_read st r.
Proof.
  intros st [id sls] Htile. cbn in Htile.
  destruct id; try discriminate.
  unfold eval_nki_ref_read, eval_ref_read. cbn.
  rewrite eval_lower_slices_nki. reflexivity.
Qed.

Local Lemma eval_lower_ref_write_nki_hbm : forall st r dims g,
  is_hbm_refb r = true ->
  eval_nki_ref_write NmsHbm st (lower_ref_nki r) dims g = eval_ref_write st r dims g.
Proof.
  intros st [id sls] dims g Hhbm. cbn in Hhbm.
  destruct id; try discriminate.
  unfold eval_nki_ref_write, eval_ref_write. cbn.
  rewrite eval_lower_slices_nki. reflexivity.
Qed.

Local Lemma eval_lower_ref_write_nki_sbuf : forall st r dims g,
  is_tile_refb r = true ->
  eval_nki_ref_write NmsSbuf st (lower_ref_nki r) dims g = eval_ref_write st r dims g.
Proof.
  intros st [id sls] dims g Htile. cbn in Htile.
  destruct id; try discriminate.
  unfold eval_nki_ref_write, eval_ref_write. cbn.
  rewrite eval_lower_slices_nki. reflexivity.
Qed.

Local Lemma eval_lower_scalar_nki : forall hw st sc,
  nki_scalar_space_okb sc = true ->
  eval_nki_scalar hw st (lower_scalar_nki sc) = eval_tile_scalar hw st sc.
Proof.
  intros hw st [z | m e | n d | r] Hok; cbn in *; try reflexivity.
  rewrite eval_lower_ref_read_nki_sbuf by exact Hok. reflexivity.
Qed.

Local Lemma eval_lower_scalar_opt_nki : forall hw st o,
  (match o with Some sc => nki_scalar_space_okb sc | None => true end) = true ->
  eval_nki_scalar_opt hw st (option_map lower_scalar_nki o) = eval_tile_scalar_opt hw st o.
Proof.
  intros hw st [sc|] Hok; cbn; [rewrite eval_lower_scalar_nki by exact Hok |]; reflexivity.
Qed.

Local Lemma eval_lower_scalar_row_nki : forall hw st sc,
  nki_scalar_space_okb sc = true ->
  eval_nki_scalar_row hw st (lower_scalar_nki sc) = eval_tile_scalar_row hw st sc.
Proof.
  intros hw st [z | m e | n d | r] Hok; cbn in *; try reflexivity.
  destruct r as [id sls]. cbn in Hok. destruct id; try discriminate.
  unfold eval_nki_ref_read, eval_ref_read. cbn.
  rewrite eval_lower_slices_nki. reflexivity.
Qed.

Local Lemma eval_lower_scalar_row_opt_nki : forall hw st o,
  (match o with Some sc => nki_scalar_space_okb sc | None => true end) = true ->
  eval_nki_scalar_row_opt hw st (option_map lower_scalar_nki o) = eval_tile_scalar_row_opt hw st o.
Proof.
  intros hw st [sc|] Hok; cbn; [rewrite eval_lower_scalar_row_nki by exact Hok |]; reflexivity.
Qed.

Local Lemma nki_psum_alloc_meta_go_eq : forall meta xs,
  (fix go (l : list nki_stmt) : bool :=
     match l with [] => true | s :: r => nki_psum_alloc_meta_okb_stmt meta s && go r end) xs =
  nki_psum_alloc_meta_okb meta xs.
Proof.
  intros meta xs. induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma nki_psum_alloc_meta_okb_app : forall meta xs ys,
  nki_psum_alloc_meta_okb meta (xs ++ ys) =
  nki_psum_alloc_meta_okb meta xs && nki_psum_alloc_meta_okb meta ys.
Proof.
  intros meta xs ys. unfold nki_psum_alloc_meta_okb. apply forallb_app.
Qed.

Local Fixpoint nki_psum_alloc_meta_okb_subst_stmt (meta : nki_buf_meta_env) (old_iv new_iv : string)
    (st : nki_stmt) {struct st} :
  nki_psum_alloc_meta_okb_stmt meta (nki_subst_matmul_iv_stmt old_iv new_iv st) =
  nki_psum_alloc_meta_okb_stmt meta st.
Proof.
  destruct st; cbn [nki_subst_matmul_iv_stmt]; try reflexivity.
  - destruct (String.eqb ki_var old_iv); reflexivity.
  - cbn [nki_psum_alloc_meta_okb_stmt]. rewrite !nki_psum_alloc_meta_go_eq.
    unfold nki_psum_alloc_meta_okb.
    induction body as [|hd tl IH]; cbn; [reflexivity|].
    rewrite nki_psum_alloc_meta_okb_subst_stmt, IH. reflexivity.
  - cbn [nki_psum_alloc_meta_okb_stmt]. rewrite !nki_psum_alloc_meta_go_eq.
    unfold nki_psum_alloc_meta_okb. f_equal.
    + clear else_b. induction then_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite nki_psum_alloc_meta_okb_subst_stmt, IH. reflexivity.
    + clear then_b. induction else_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite nki_psum_alloc_meta_okb_subst_stmt, IH. reflexivity.
Qed.

Local Lemma nki_psum_alloc_meta_okb_norm_loop_body : forall meta iv iv_i lo xs,
  nki_psum_alloc_meta_okb meta (nki_norm_loop_body iv iv_i lo xs) =
  nki_psum_alloc_meta_okb meta xs.
Proof.
  intros meta iv iv_i lo xs. unfold nki_norm_loop_body.
  destruct (_ && _ && _); [|reflexivity].
  unfold nki_psum_alloc_meta_okb, nki_subst_matmul_iv_stmts.
  induction xs as [|hd tl IH]; cbn; [reflexivity|].
  rewrite nki_psum_alloc_meta_okb_subst_stmt, IH. reflexivity.
Qed.

Local Lemma nki_alu_to_tile_alu_nki : forall bop op,
  alu_nki bop = Some op -> nki_alu_to_tile op = bop.
Proof.
  intros [] op H; cbn in H; try discriminate; injection H as <-; reflexivity.
Qed.

Local Lemma nki_alu_to_red_red_nki : forall rop,
  nki_alu_to_red (red_nki rop) = Some rop.
Proof.
  intros []; reflexivity.
Qed.

Local Lemma nki_act_to_tile_act_nki : forall act,
  nki_act_to_tile (act_nki act) = act.
Proof.
  intros []; reflexivity.
Qed.

Local Lemma tile_dtype_eqb_eq : forall d1 d2,
  tile_dtype_eqb d1 d2 = true <-> d1 = d2.
Proof.
  intros [] []; cbn; split; intro H; try reflexivity; try discriminate.
Qed.

Local Lemma nki_dtype_to_tile_dt_nki : forall dt,
  nki_dtype_to_tile (dt_nki dt) = dt.
Proof.
  intros []; reflexivity.
Qed.

Local Lemma mos_dtype_to_tile_dt_mos : forall dt mdt,
  dt_mos dt = Some mdt ->
  mos_dtype_to_tile mdt = dt.
Proof.
  intros [] mdt H; cbn in H; try discriminate; injection H as <-; reflexivity.
Qed.

Local Lemma eval_tile_stmts_preserves_env_pid_local : forall hw v,
  (forall s1 st s1', eval_tile_stmt hw s1 st s1' ->
     (forall ax, tes_pid s1' ax = tes_pid s1 ax) /\
     (tile_stmt_binds_var v st = false -> tes_env s1' v = tes_env s1 v)) /\
  (forall s1 ss s1', eval_tile_stmts hw s1 ss s1' ->
     (forall ax, tes_pid s1' ax = tes_pid s1 ax) /\
     (tile_stmts_binds_var v ss = false -> tes_env s1' v = tes_env s1 v)) /\
  (forall iv l s k rem body s1 s1', eval_tile_for_iter hw iv l s k rem body s1 s1' ->
     (forall ax, tes_pid s1' ax = tes_pid s1 ax) /\
     (iv <> v -> tile_stmts_binds_var v body = false -> tes_env s1' v = tes_env s1 v)).
Proof.
  intros hw v.
  assert (Hfix : forall l,
    (fix any (xs : list tile_stmt) : bool :=
       match xs with [] => false | s :: r => tile_stmt_binds_var v s || any r end) l =
    tile_stmts_binds_var v l).
  { induction l as [|a r IH]; cbn; [reflexivity | rewrite IH; reflexivity]. }
  assert (Hrw : forall st r dims g st',
    eval_ref_write st r dims g = Some st' ->
    tes_env st' = tes_env st /\ tes_pid st' = tes_pid st).
  { intros st r dims g st' Hw. unfold eval_ref_write in Hw.
    destruct (eval_slices_all (tes_env st) (tes_pid st) (tr_slices r)); [|discriminate].
    destruct (slices_2d_window_strided (ref_row_stride st (tr_id r)) 0%nat l) as [[[? ?] ?] ?].
    destruct (tr_id r); try discriminate; injection Hw as <-; split; reflexivity. }
  apply (eval_tile_mut_ind hw
    (fun s1 st s1' _ =>
       (forall ax, tes_pid s1' ax = tes_pid s1 ax) /\
       (tile_stmt_binds_var v st = false -> tes_env s1' v = tes_env s1 v))
    (fun s1 ss s1' _ =>
       (forall ax, tes_pid s1' ax = tes_pid s1 ax) /\
       (tile_stmts_binds_var v ss = false -> tes_env s1' v = tes_env s1 v))
    (fun iv l s k rem body s1 s1' _ =>
       (forall ax, tes_pid s1' ax = tes_pid s1 ax) /\
       (iv <> v -> tile_stmts_binds_var v body = false -> tes_env s1' v = tes_env s1 v)));
    intros; cbn in *;
    try (split; [intro; reflexivity | intro; reflexivity]);
    try (repeat match goal with
         | Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
             destruct (Hrw _ _ _ _ _ Hw) as [He_w Hp_w];
             rewrite ?He_w, ?Hp_w; clear Hw He_w Hp_w
         end; split; [intro; reflexivity | intro; reflexivity]).
  - (* EvalLet *)
    split; [intro; reflexivity|].
    intro Hne. apply String.eqb_neq in Hne.
    unfold env_set. destruct (String.eqb_spec v iv); [congruence | reflexivity].
  - (* EvalFor *)
    match goal with
    | IH : (forall ax, tes_pid _ ax = _) /\ _ |- _ =>
        destruct IH as [Hp He]; split; [exact Hp|];
        rewrite Hfix; intro Hno; apply Bool.orb_false_iff in Hno as [Hiv Hb];
        apply String.eqb_neq in Hiv; exact (He Hiv Hb)
    end.
  - (* EvalIfTrue *)
    match goal with
    | IH : (forall ax, tes_pid _ ax = _) /\ _ |- _ =>
        destruct IH as [Hp He]; split; [exact Hp|];
        rewrite !Hfix; intro Hno; apply Bool.orb_false_iff in Hno as [Htb _]; exact (He Htb)
    end.
  - (* EvalIfFalse *)
    match goal with
    | IH : (forall ax, tes_pid _ ax = _) /\ _ |- _ =>
        destruct IH as [Hp He]; split; [exact Hp|];
        rewrite !Hfix; intro Hno; apply Bool.orb_false_iff in Hno as [_ Heb]; exact (He Heb)
    end.
  - (* EvalStmtsCons *)
    match goal with
    | IH1 : (forall ax, tes_pid ?s1 ax = tes_pid ?s0 ax) /\ _,
      IH2 : (forall ax, tes_pid ?s2 ax = tes_pid ?s1 ax) /\ _ |- _ =>
        destruct IH1 as [Hp1 He1]; destruct IH2 as [Hp2 He2]; split;
        [ intro ax; rewrite Hp2, Hp1; reflexivity
        | intro Hno; apply Bool.orb_false_iff in Hno as [H1 H2];
          rewrite (He2 H2), (He1 H1); reflexivity ]
    end.
  - (* EvalForStep *)
    match goal with
    | IH1 : (forall ax, tes_pid ?s1 ax = _) /\ _,
      IH2 : (forall ax, tes_pid ?s2 ax = tes_pid ?s1 ax) /\ _ |- _ =>
        destruct IH1 as [Hp1 He1]; destruct IH2 as [Hp2 He2]; split;
        [ intro ax; rewrite Hp2, Hp1; reflexivity
        | intros Hiv Hno; rewrite (He2 Hiv Hno), (He1 Hno);
          cbn; unfold env_set; destruct (String.eqb_spec v iv); [congruence | reflexivity] ]
    end.
Qed.

Local Lemma lower_stmt_nki_idx_go_eq : forall pl idx xs,
  (fix go (i : nat) (l : list tile_stmt) : option (list nki_stmt * nat) :=
     match l with
     | [] => Some ([], i)
     | s :: rest =>
         match lower_stmt_nki_idx pl i s with
         | None => None
         | Some (ys, i1) =>
             match go i1 rest with
             | None => None
             | Some (zs, i2) => Some (ys ++ zs, i2)
             end
         end
     end) idx xs = lower_stmts_nki_idx pl idx xs.
Proof.
  intros pl idx xs. revert idx.
  induction xs as [|s rest IH]; intro idx; cbn; [reflexivity|].
  destruct (lower_stmt_nki_idx pl idx s) as [[ys i1]|]; [rewrite IH |]; reflexivity.
Qed.

Local Lemma nki_synth_vars_go_eq : forall xs,
  (fix go (l : list tile_stmt) : list string :=
     match l with [] => [] | s :: r => nki_synth_vars_stmt s ++ go r end) xs =
  nki_synth_vars xs.
Proof.
  induction xs as [|s rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma tile_stmts_mentions_var_agree_sub : forall skip s1 s2,
  (forall v, In v skip -> tile_stmts_mentions_var v (s1 :: s2) = false) ->
  (forall v, In v skip -> tile_stmt_mentions_var v s1 = false) /\
  (forall v, In v skip -> tile_stmts_mentions_var v s2 = false).
Proof.
  intros skip s1 s2 Hall. split; intros v Hv;
    specialize (Hall v Hv); cbn in Hall; apply Bool.orb_false_iff in Hall; tauto.
Qed.

Local Lemma eval_nki_ref_write_zero_pad_equiv : forall st tid var p f g_src st_nki,
  eval_nki_ref_write NmsSbuf (sbuf_set st var tile_grid_zero)
    (mk_nki_tensor_ref var []) (Some (p, f)) g_src = Some st_nki ->
  exists st_tile,
    eval_ref_write st (mk_tile_ref (TbrTile tid var) []) None
      (fun r c => if (r <? p)%nat && (c <? f)%nat then g_src r c else 0%Z) = Some st_tile /\
    tile_state_equiv st_nki st_tile.
Proof.
  intros st tid var p f g_src st_nki Hw.
  unfold eval_nki_ref_write in Hw. cbn in Hw.
  injection Hw as <-.
  unfold eval_ref_write. cbn.
  eexists. split; [reflexivity|].
  repeat split; try (intros; reflexivity).
  intros nm i j. unfold sbuf_set, grid_map_set. cbn.
  destruct (String.eqb_spec nm var); [|reflexivity].
  subst. rewrite !Nat.sub_0_r, String.eqb_refl. unfold tile_grid_zero.
  destruct (i <? p)%nat, (j <? f)%nat; reflexivity.
Qed.

Local Lemma eval_tix_env_agree_local : forall env1 env2 pid e,
  (forall v, tix_has_var v e = true -> env1 v = env2 v) ->
  eval_tix env1 pid e = eval_tix env2 pid e.
Proof.
  intros env1 env2 pid e. induction e; intros Hag; cbn in *; try reflexivity.
  - apply Hag. apply String.eqb_refl.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))). reflexivity.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))). reflexivity.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))). reflexivity.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))). reflexivity.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))). reflexivity.
Qed.

Local Lemma eval_tix_pid_agree_local : forall env pid1 pid2 e,
  (forall ax, pid1 ax = pid2 ax) ->
  eval_tix env pid1 e = eval_tix env pid2 e.
Proof.
  intros env pid1 pid2 e Hpid. induction e; cbn; try reflexivity;
    try (rewrite IHe1, IHe2; reflexivity).
  rewrite Hpid. reflexivity.
Qed.

Local Lemma eval_tcond_agree_except_list_local : forall skip env1 env2 pid1 pid2 c,
  (forall v, In v skip -> tile_cond_mentions_var v c = false) ->
  (forall v, ~ In v skip -> env1 v = env2 v) ->
  (forall ax, pid1 ax = pid2 ax) ->
  eval_tcond env1 pid1 c = eval_tcond env2 pid2 c.
Proof.
  intros skip env1 env2 pid1 pid2 c. induction c; intros Hno Henv Hpid; cbn in *.
  - rewrite (eval_tix_agree_except_list skip env1 env2 pid1 pid2 lhs
               (fun v Hv => proj1 (proj1 (Bool.orb_false_iff _ _) (Hno v Hv))) Henv Hpid),
            (eval_tix_agree_except_list skip env1 env2 pid1 pid2 rhs
               (fun v Hv => proj2 (proj1 (Bool.orb_false_iff _ _) (Hno v Hv))) Henv Hpid).
    reflexivity.
  - rewrite (IHc1 (fun v Hv => proj1 (proj1 (Bool.orb_false_iff _ _) (Hno v Hv))) Henv Hpid),
            (IHc2 (fun v Hv => proj2 (proj1 (Bool.orb_false_iff _ _) (Hno v Hv))) Henv Hpid).
    reflexivity.
  - rewrite (IHc1 (fun v Hv => proj1 (proj1 (Bool.orb_false_iff _ _) (Hno v Hv))) Henv Hpid),
            (IHc2 (fun v Hv => proj2 (proj1 (Bool.orb_false_iff _ _) (Hno v Hv))) Henv Hpid).
    reflexivity.
Qed.

Local Lemma nki_trip_count_unit_zero : forall n : Z,
  Z.to_nat (Z.max 0%Z n) = tile_for_trip_count 0%Z n 1%Z.
Proof.
  intro n. unfold tile_for_trip_count.
  destruct (n <=? 0)%Z eqn:Hle.
  - apply Z.leb_le in Hle. rewrite Z.max_l by lia. reflexivity.
  - apply Z.leb_gt in Hle. rewrite Z.max_r by lia.
    f_equal. rewrite Z.div_1_r. lia.
Qed.

Local Lemma some_eq_inv : forall (A : Type) (x y : A),
  Some x = Some y -> x = y.
Proof. intros A x y H. injection H. exact (fun e => e). Qed.

Local Lemma tix_no_zero_mulb_norm_trip : forall lo hi step,
  tix_no_zero_mulb lo = true ->
  tix_no_zero_mulb hi = true ->
  tix_no_zero_mulb step = true ->
  tix_no_zero_mulb (TixFloorDiv (TixAdd (TixSub hi lo) (TixSub step (TixConst 1%Z))) step) = true.
Proof.
  intros lo hi step H1 H2 H3. cbn. rewrite H1, H2, H3. reflexivity.
Qed.

Local Lemma tix_no_zero_mulb_norm_iv : forall lo step iv_i s,
  tix_no_zero_mulb lo = true ->
  tix_no_zero_mulb step = true ->
  tix_eval_const step = Some s ->
  (0 < s)%Z ->
  tix_no_zero_mulb (TixAdd lo (TixMul (TixVar iv_i) step)) = true.
Proof.
  intros lo step iv_i s H1 H2 Hc Hs.
  cbn. rewrite H1, H2, (tix_eval_const_simplify step s Hc).
  destruct s; try lia; cbn; reflexivity.
Qed.

Local Lemma eval_slices_all_length : forall env pid ss axs,
  eval_slices_all env pid ss = Some axs ->
  length axs = length ss.
Proof.
  intros env pid ss. induction ss as [|s rest IH]; intros axs H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (eval_slice_axis env pid s); [|discriminate].
    destruct (eval_slices_all env pid rest) as [r|] eqn:Hr; [|discriminate].
    injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Local Lemma slices_2d_window_strided_len_ge2 : forall r_strides f_stride axs,
  (2 <= length axs)%nat ->
  exists r0 c0 rl cl, slices_2d_window_strided r_strides f_stride axs = (r0, c0, Some rl, Some cl).
Proof.
  intros r_strides f_stride [|[r0 rl] [|[c0 cl] [|[c1 cl1] rest]]] Hlen; cbn in Hlen; try lia.
  - unfold slices_2d_window_strided. repeat eexists.
  - unfold slices_2d_window_strided.
    destruct rest as [|[c2 cl2] [|hd tl]].
    + destruct r_strides as [|rs [|? ?]];
        repeat match goal with |- context [if ?b then _ else _] => destruct b end;
        repeat eexists.
    + destruct r_strides as [|hs [|ms [|? ?]]];
        repeat match goal with |- context [if ?b then _ else _] => destruct b end;
        repeat eexists.
    + repeat eexists.
Qed.

Local Lemma eval_ref_write_dims_compat : forall st r p1 f1 p2 f2 g st',
  (tr_slices r = [] -> p1 = p2 /\ f1 = f2) ->
  (length (tr_slices r) = 1%nat -> f1 = f2) ->
  eval_ref_write st r (Some (p1, f1)) g = Some st' ->
  eval_ref_write st r (Some (p2, f2)) g = Some st'.
Proof.
  intros st r p1 f1 p2 f2 g st' H0 H1 Hw.
  unfold eval_ref_write in *.
  destruct (eval_slices_all (tes_env st) (tes_pid st) (tr_slices r)) as [axs|] eqn:Haxs;
    [|discriminate].
  pose proof (eval_slices_all_length _ _ _ _ Haxs) as Hlen.
  destruct (tr_slices r) as [|s0 [|s1 sr]] eqn:Esls.
  - destruct (H0 eq_refl) as [-> ->]. exact Hw.
  - specialize (H1 eq_refl). subst f2.
    destruct axs as [|[r0 rl] [|? ?]]; cbn in Hlen; try lia.
    cbn [slices_2d_window_strided] in *. exact Hw.
  - destruct (slices_2d_window_strided_len_ge2 (ref_row_stride st (tr_id r)) 0%nat axs ltac:(cbn in Hlen; lia))
      as [r0 [c0 [rl [cl Hwin]]]].
    rewrite Hwin in *. exact Hw.
Qed.

Local Lemma nki_stmt_binds_var_go_eq : forall v xs,
  (fix go (l : list nki_stmt) : bool :=
     match l with [] => false | s :: r => nki_stmt_binds_var v s || go r end) xs =
  nki_stmts_binds_var v xs.
Proof.
  intros v xs. induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma nki_subst_matmul_iv_for_eq : forall o n iv trip body,
  nki_subst_matmul_iv_stmt o n (NsFor iv trip body) =
  NsFor iv trip (nki_subst_matmul_iv_stmts o n body).
Proof. intros. reflexivity. Qed.

Local Lemma nki_subst_matmul_iv_if_eq : forall o n c tb eb,
  nki_subst_matmul_iv_stmt o n (NsIfGuard c tb eb) =
  NsIfGuard c (nki_subst_matmul_iv_stmts o n tb) (nki_subst_matmul_iv_stmts o n eb).
Proof. intros. reflexivity. Qed.

Scheme eval_nki_stmt_ind_m := Induction for eval_nki_stmt Sort Prop
  with eval_nki_stmts_ind_m := Induction for eval_nki_stmts Sort Prop
  with eval_nki_for_ind_m := Induction for eval_nki_for_iter Sort Prop.

Combined Scheme eval_nki_mut_ind from
  eval_nki_stmt_ind_m, eval_nki_stmts_ind_m, eval_nki_for_ind_m.

Local Lemma eval_nki_ref_write_preserves_env : forall sp st r dims g st',
  eval_nki_ref_write sp st r dims g = Some st' ->
  tes_env st' = tes_env st.
Proof.
  intros sp st r dims g st' H. unfold eval_nki_ref_write in H.
  destruct (eval_nki_slices (tes_env st) (tes_pid st) (ntr_slices r)); [|discriminate].
  destruct (slices_2d_window_strided _ _ _) as [[[? ?] ?] ?].
  injection H as <-. destruct sp; reflexivity.
Qed.

Local Lemma eval_nki_binds_preserves_env : forall meta hw v,
  (forall st s st',
     eval_nki_stmt meta hw st s st' ->
     nki_stmt_binds_var v s = false ->
     tes_env st' v = tes_env st v) /\
  (forall st ss st',
     eval_nki_stmts meta hw st ss st' ->
     nki_stmts_binds_var v ss = false ->
     tes_env st' v = tes_env st v) /\
  (forall iv k rem body st st',
     eval_nki_for_iter meta hw iv k rem body st st' ->
     String.eqb v iv = false ->
     nki_stmts_binds_var v body = false ->
     tes_env st' v = tes_env st v).
Proof.
  intros meta hw v.
  apply (eval_nki_mut_ind meta hw
    (fun st s st' _ => nki_stmt_binds_var v s = false -> tes_env st' v = tes_env st v)
    (fun st ss st' _ => nki_stmts_binds_var v ss = false -> tes_env st' v = tes_env st v)
    (fun iv k rem body st st' _ =>
       String.eqb v iv = false -> nki_stmts_binds_var v body = false ->
       tes_env st' v = tes_env st v));
    intros; cbn [nki_stmt_binds_var tes_env state_env_set sbuf_alloc_state hbm_set] in *; try reflexivity;
    repeat match goal with
           | H : eval_nki_ref_write _ _ _ _ _ = Some _ |- _ =>
               rewrite (eval_nki_ref_write_preserves_env _ _ _ _ _ _ H)
           end; try reflexivity.
  - (* EvalNkiLetIndex *)
    lazymatch goal with H : String.eqb v _ = false |- _ => unfold env_set; rewrite H; reflexivity end.
  - (* EvalNkiFor *)
    lazymatch goal with
    | IH : String.eqb v _ = false -> nki_stmts_binds_var v _ = false -> _,
      Hb : (_ || _)%bool = false |- _ =>
        rewrite nki_stmt_binds_var_go_eq in Hb;
        apply Bool.orb_false_iff in Hb as [Hiv Hbd];
        exact (IH Hiv Hbd)
    end.
  - (* EvalNkiIfTrue *)
    lazymatch goal with
    | IH : nki_stmts_binds_var v _ = false -> _,
      Hb : (_ || _)%bool = false |- _ =>
        rewrite !nki_stmt_binds_var_go_eq in Hb;
        apply Bool.orb_false_iff in Hb as [Htb _];
        exact (IH Htb)
    end.
  - (* EvalNkiIfFalse *)
    lazymatch goal with
    | IH : nki_stmts_binds_var v _ = false -> _,
      Hb : (_ || _)%bool = false |- _ =>
        rewrite !nki_stmt_binds_var_go_eq in Hb;
        apply Bool.orb_false_iff in Hb as [_ Heb];
        exact (IH Heb)
    end.
  - (* EvalNkiStmtsCons *)
    lazymatch goal with
    | IHs : nki_stmt_binds_var v _ = false -> _,
      IHr : nki_stmts_binds_var v _ = false -> _,
      Hb : nki_stmts_binds_var v (_ :: _) = false |- _ =>
        unfold nki_stmts_binds_var in Hb; cbn [existsb] in Hb;
        apply Bool.orb_false_iff in Hb as [Hs Hr];
        rewrite (IHr Hr), (IHs Hs); reflexivity
    end.
  - (* EvalNkiForStep *)
    lazymatch goal with
    | IHb : nki_stmts_binds_var v _ = false -> _,
      IHr : String.eqb v _ = false -> nki_stmts_binds_var v _ = false -> _,
      Hiv : String.eqb v _ = false,
      Hbd : nki_stmts_binds_var v _ = false |- _ =>
        rewrite (IHr Hiv Hbd), (IHb Hbd); cbn; unfold env_set; rewrite Hiv; reflexivity
    end.
Qed.

Local Lemma eval_nki_unsubst_matmul_iv_aux : forall meta hw old_iv new_iv,
  (forall st s' st',
     eval_nki_stmt meta hw st s' st' ->
     forall s,
       s' = nki_subst_matmul_iv_stmt old_iv new_iv s ->
       nki_stmt_binds_var old_iv s = false ->
       nki_stmt_binds_var new_iv s = false ->
       (exists z_old z_new,
          tes_env st old_iv = Some z_old /\
          tes_env st new_iv = Some z_new /\
          negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)) ->
       eval_nki_stmt meta hw st s st') /\
  (forall st ss' st',
     eval_nki_stmts meta hw st ss' st' ->
     forall ss,
       ss' = nki_subst_matmul_iv_stmts old_iv new_iv ss ->
       nki_stmts_binds_var old_iv ss = false ->
       nki_stmts_binds_var new_iv ss = false ->
       (exists z_old z_new,
          tes_env st old_iv = Some z_old /\
          tes_env st new_iv = Some z_new /\
          negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)) ->
       eval_nki_stmts meta hw st ss st') /\
  (forall iv k rem body' st st',
     eval_nki_for_iter meta hw iv k rem body' st st' ->
     forall body,
       body' = nki_subst_matmul_iv_stmts old_iv new_iv body ->
       String.eqb old_iv iv = false ->
       String.eqb new_iv iv = false ->
       nki_stmts_binds_var old_iv body = false ->
       nki_stmts_binds_var new_iv body = false ->
       (exists z_old z_new,
          tes_env st old_iv = Some z_old /\
          tes_env st new_iv = Some z_new /\
          negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)) ->
       eval_nki_for_iter meta hw iv k rem body st st').
Proof.
  intros meta hw old_iv new_iv.
  apply (eval_nki_mut_ind meta hw
    (fun st s' st' _ =>
       forall s,
         s' = nki_subst_matmul_iv_stmt old_iv new_iv s ->
         nki_stmt_binds_var old_iv s = false ->
         nki_stmt_binds_var new_iv s = false ->
         (exists z_old z_new,
            tes_env st old_iv = Some z_old /\
            tes_env st new_iv = Some z_new /\
            negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)) ->
         eval_nki_stmt meta hw st s st')
    (fun st ss' st' _ =>
       forall ss,
         ss' = nki_subst_matmul_iv_stmts old_iv new_iv ss ->
         nki_stmts_binds_var old_iv ss = false ->
         nki_stmts_binds_var new_iv ss = false ->
         (exists z_old z_new,
            tes_env st old_iv = Some z_old /\
            tes_env st new_iv = Some z_new /\
            negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)) ->
         eval_nki_stmts meta hw st ss st')
    (fun iv k rem body' st st' _ =>
       forall body,
         body' = nki_subst_matmul_iv_stmts old_iv new_iv body ->
         String.eqb old_iv iv = false ->
         String.eqb new_iv iv = false ->
         nki_stmts_binds_var old_iv body = false ->
         nki_stmts_binds_var new_iv body = false ->
         (exists z_old z_new,
            tes_env st old_iv = Some z_old /\
            tes_env st new_iv = Some z_new /\
            negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)) ->
         eval_nki_for_iter meta hw iv k rem body st st')).
  all: try (intros;
    match goal with
    | Hs : _ = nki_subst_matmul_iv_stmt _ _ ?s |- _ =>
        destruct s; cbn in Hs; try discriminate;
        try (destruct (String.eqb _ _); discriminate);
        injection Hs; intros; subst;
        first [ eapply EvalNkiSbufCopyCast; eassumption
              | econstructor; revgoals; eassumption
              | econstructor; eassumption ]
    end).
  - (* EvalNkiMatmulLoopStep *)
    intros st bank ki_var psum_var stat_ref mov_ref dr z bm_acc bm_stat g_stat g_mov g_out st'
           Henv Hma Hms Hstat Hmov Hmm Hwr s Hs _ _ Hrel.
    destruct s; cbn in Hs; try discriminate.
    destruct (String.eqb ki_var0 old_iv) eqn:Eki; injection Hs; intros; subst.
    + apply String.eqb_eq in Eki. subst ki_var0.
      destruct Hrel as [z_old [z_new [Hold [Hnew Hnz]]]].
      rewrite Henv in Hnew. injection Hnew as <-.
      rewrite <- Hnz in Hmm.
      eapply EvalNkiMatmulLoopStep; eassumption.
    + eapply EvalNkiMatmulLoopStep; eassumption.
  - (* EvalNkiFor *)
    intros st iv trip body' n st' Htrip Hiter IH s Hs Hbo Hbn Hrel.
    destruct s; try (cbn [nki_subst_matmul_iv_stmt] in Hs; discriminate);
      try (cbn [nki_subst_matmul_iv_stmt] in Hs;
           lazymatch type of Hs with context [String.eqb ?a ?b] => destruct (String.eqb a b); discriminate end).
    rewrite nki_subst_matmul_iv_for_eq in Hs.
    injection Hs as <- <- Hbe.
    cbn [nki_stmt_binds_var] in Hbo, Hbn. rewrite !nki_stmt_binds_var_go_eq in Hbo, Hbn.
    apply Bool.orb_false_iff in Hbo as [Hio Hbo].
    apply Bool.orb_false_iff in Hbn as [Hin Hbn].
    eapply EvalNkiFor; [exact Htrip | exact (IH body Hbe Hio Hin Hbo Hbn Hrel)].
  - (* EvalNkiIfTrue *)
    intros st cond tb' eb' st' Hc Htb IH s Hs Hbo Hbn Hrel.
    destruct s; try (cbn [nki_subst_matmul_iv_stmt] in Hs; discriminate);
      try (cbn [nki_subst_matmul_iv_stmt] in Hs;
           lazymatch type of Hs with context [String.eqb ?a ?b] => destruct (String.eqb a b); discriminate end).
    rewrite nki_subst_matmul_iv_if_eq in Hs.
    injection Hs as <- Htb_e _.
    cbn [nki_stmt_binds_var] in Hbo, Hbn. rewrite !nki_stmt_binds_var_go_eq in Hbo, Hbn.
    apply Bool.orb_false_iff in Hbo as [Hbo _].
    apply Bool.orb_false_iff in Hbn as [Hbn _].
    apply EvalNkiIfTrue; [exact Hc | exact (IH then_b Htb_e Hbo Hbn Hrel)].
  - (* EvalNkiIfFalse *)
    intros st cond tb' eb' st' Hc Heb IH s Hs Hbo Hbn Hrel.
    destruct s; try (cbn [nki_subst_matmul_iv_stmt] in Hs; discriminate);
      try (cbn [nki_subst_matmul_iv_stmt] in Hs;
           lazymatch type of Hs with context [String.eqb ?a ?b] => destruct (String.eqb a b); discriminate end).
    rewrite nki_subst_matmul_iv_if_eq in Hs.
    injection Hs as <- _ Heb_e.
    cbn [nki_stmt_binds_var] in Hbo, Hbn. rewrite !nki_stmt_binds_var_go_eq in Hbo, Hbn.
    apply Bool.orb_false_iff in Hbo as [_ Hbo].
    apply Bool.orb_false_iff in Hbn as [_ Hbn].
    apply EvalNkiIfFalse; [exact Hc | exact (IH else_b Heb_e Hbo Hbn Hrel)].
  - (* EvalNkiStmtsNil *)
    intros st ss Hs _ _ _. destruct ss; [constructor | cbn in Hs; discriminate].
  - (* EvalNkiStmtsCons *)
    intros st s' rest' st1 st2 Hs_ev IHs Hr_ev IHr ss Hss Hbo Hbn Hrel.
    destruct ss as [|s rest]; cbn in Hss; [discriminate|].
    injection Hss as Hs Hrest.
    cbn in Hbo, Hbn.
    apply Bool.orb_false_iff in Hbo as [Hbo_s Hbo_r].
    apply Bool.orb_false_iff in Hbn as [Hbn_s Hbn_r].
    pose proof (IHs s Hs Hbo_s Hbn_s Hrel) as Hs_orig.
    assert (Hrel1 : exists z_old z_new,
              tes_env st1 old_iv = Some z_old /\
              tes_env st1 new_iv = Some z_new /\
              negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)).
    { destruct Hrel as [zo [zn [Ho [Hn Hnz]]]].
      exists zo, zn.
      rewrite (proj1 (eval_nki_binds_preserves_env meta hw old_iv) _ _ _ Hs_orig Hbo_s).
      rewrite (proj1 (eval_nki_binds_preserves_env meta hw new_iv) _ _ _ Hs_orig Hbn_s).
      auto. }
    econstructor; [exact Hs_orig | exact (IHr rest Hrest Hbo_r Hbn_r Hrel1)].
  - (* EvalNkiForDone *)
    intros iv k body' st body _ _ _ _ _ _. apply EvalNkiForDone.
  - (* EvalNkiForStep *)
    intros iv k rem body' st st1 st2 Hb_ev IHb Hr_ev IHr body Hbody Hio Hin Hbo Hbn Hrel.
    assert (Hrel_k : exists z_old z_new,
              tes_env (state_env_set st iv (Z.of_nat k)) old_iv = Some z_old /\
              tes_env (state_env_set st iv (Z.of_nat k)) new_iv = Some z_new /\
              negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)).
    { destruct Hrel as [zo [zn [Ho [Hn Hnz]]]].
      exists zo, zn. cbn. unfold env_set. rewrite Hio, Hin. auto. }
    pose proof (IHb body Hbody Hbo Hbn Hrel_k) as Hb_orig.
    assert (Hrel1 : exists z_old z_new,
              tes_env st1 old_iv = Some z_old /\
              tes_env st1 new_iv = Some z_new /\
              negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)).
    { destruct Hrel_k as [zo [zn [Ho [Hn Hnz]]]].
      exists zo, zn.
      rewrite (proj1 (proj2 (eval_nki_binds_preserves_env meta hw old_iv)) _ _ _ Hb_orig Hbo).
      rewrite (proj1 (proj2 (eval_nki_binds_preserves_env meta hw new_iv)) _ _ _ Hb_orig Hbn).
      auto. }
    eapply EvalNkiForStep; [exact Hb_orig | exact (IHr body Hbody Hio Hin Hbo Hbn Hrel1)].
Qed.

Local Lemma eval_nki_stmts_unsubst_matmul_iv :
  forall meta hw old_iv new_iv ss st st',
    nki_stmts_binds_var old_iv ss = false ->
    nki_stmts_binds_var new_iv ss = false ->
    (exists z_old z_new,
       tes_env st old_iv = Some z_old /\
       tes_env st new_iv = Some z_new /\
       negb (Z.eqb z_old 0%Z) = negb (Z.eqb z_new 0%Z)) ->
    eval_nki_stmts meta hw st (nki_subst_matmul_iv_stmts old_iv new_iv ss) st' ->
    eval_nki_stmts meta hw st ss st'.
Proof.
  intros meta hw old_iv new_iv ss st st' Hbo Hbn Hrel Hev.
  exact (proj1 (proj2 (eval_nki_unsubst_matmul_iv_aux meta hw old_iv new_iv))
           st _ st' Hev ss eq_refl Hbo Hbn Hrel).
Qed.

Local Lemma nki_norm_loop_body_unsubst :
  forall meta hw iv iv_i lo l s k0 body' st sn sn_1,
    iv_i <> iv ->
    (0 < s)%Z ->
    eval_tix (tes_env st) (tes_pid st) lo = Some l ->
    eval_nki_stmts meta hw
      (state_env_set (state_env_set sn iv_i (Z.of_nat k0)) iv (l + Z.of_nat k0 * s)%Z)
      (nki_norm_loop_body iv iv_i lo body') sn_1 ->
    eval_nki_stmts meta hw
      (state_env_set (state_env_set sn iv_i (Z.of_nat k0)) iv (l + Z.of_nat k0 * s)%Z)
      body' sn_1.
Proof.
  intros meta hw iv iv_i lo l s k0 body' st sn sn_1 Hne Hs_pos Elo_n Hev_e.
  unfold nki_norm_loop_body in Hev_e.
  destruct ((match tix_eval_const lo with Some 0%Z => true | _ => false end) &&
            negb (nki_stmts_binds_var iv body') &&
            negb (nki_stmts_binds_var iv_i body')) eqn:Hds; [|exact Hev_e].
  repeat rewrite Bool.andb_true_iff in Hds.
  destruct Hds as [[Hlo0 Hbo_iv] Hbo_ivi].
  apply Bool.negb_true_iff in Hbo_iv, Hbo_ivi.
  destruct (tix_eval_const lo) as [l0|] eqn:Elo_c; [|discriminate].
  destruct l0; [|discriminate | discriminate].
  pose proof (tix_eval_const_sound (tes_env st) (tes_pid st) lo 0%Z Elo_c) as Hlo_is0.
  rewrite Elo_n in Hlo_is0. injection Hlo_is0 as Hl_eq. subst l.
  eapply eval_nki_stmts_unsubst_matmul_iv;
    [exact Hbo_iv | exact Hbo_ivi | | exact Hev_e].
  exists (0 + Z.of_nat k0 * s)%Z, (Z.of_nat k0).
  cbn [tes_env state_env_set]. unfold env_set.
  rewrite String.eqb_refl.
  destruct (String.eqb_spec iv_i iv); [contradiction|].
  rewrite String.eqb_refl.
  repeat split; try reflexivity.
  destruct (Z.eqb_spec (0 + Z.of_nat k0 * s) 0%Z) as [Hz1|Hz1],
           (Z.eqb_spec (Z.of_nat k0) 0%Z) as [Hz2|Hz2];
    try reflexivity.
  - rewrite Z.add_0_l in Hz1. apply Z.mul_eq_0 in Hz1 as [H0|H0]; lia.
  - rewrite Hz2 in Hz1. lia.
Qed.

Local Lemma tile_stmt_has_unary_negb_go_eq : forall xs,
  (fix go (l : list tile_stmt) : bool :=
     match l with [] => false | s :: r => tile_stmt_has_unary_negb s || go r end) xs =
  tile_stmts_has_unary_negb xs.
Proof.
  induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Opaque tix_simplify.

Local Lemma eval_tile_scalar_is_zero : forall pol hw st sc,
  nki_hw_laws pol hw ->
  tile_scalar_is_zero sc = true ->
  eval_tile_scalar hw st sc = Some 0%Z.
Proof.
  intros pol hw st [z | m e | n d | r] Hlaws Hz; cbn in Hz |- *; try discriminate.
  - destruct z; try discriminate. exact (nhl_eval_zero_int pol hw Hlaws).
  - destruct m; try discriminate. exact (nhl_eval_zero_sci pol hw Hlaws e Hz).
Qed.

Local Fixpoint tile_stmt_depth (s : tile_stmt) {struct s} : nat :=
  let fix go (xs : list tile_stmt) {struct xs} : nat :=
    match xs with [] => 0%nat | a :: r => Nat.max (tile_stmt_depth a) (go r) end in
  match s with
  | TsFor _ _ _ _ _ body => S (go body)
  | TsIf _ tb eb => S (Nat.max (go tb) (go eb))
  | _ => 0%nat
  end.

Local Lemma tile_stmt_depth_go_lt : forall xs n,
  ((fix go (l : list tile_stmt) : nat :=
      match l with [] => 0%nat | a :: r => Nat.max (tile_stmt_depth a) (go r) end) xs < n)%nat ->
  forall s0, In s0 xs -> (tile_stmt_depth s0 < n)%nat.
Proof.
  induction xs as [|a r IH]; intros n Hlt s0 Hin; [inversion Hin|].
  cbn in Hlt. destruct Hin as [<- | Hin]; [lia | apply IH; [lia | exact Hin]].
Qed.

Definition sbuf_dt_meta_ok (meta : nki_buf_meta_env) (known : list string)
    (st : tile_exec_state) : Prop :=
  forall v bm, In v known -> meta v = Some bm -> tes_sbuf_dt st v = nbm_dt bm.

Local Lemma tile_stmt_drain_dst_alloced_step_go_eq : forall k xs,
  (fix go (k0 : list string) (l : list tile_stmt) : option (list string) :=
     match l with
     | [] => Some k0
     | s :: rest =>
         match tile_stmt_drain_dst_alloced_step k0 s with
         | Some k' => go k' rest
         | None => None
         end
     end) k xs = tile_stmts_drain_dst_alloced_step k xs.
Proof.
  intros k xs. revert k. induction xs as [|s rest IH]; intro k; cbn; [reflexivity|].
  destruct (tile_stmt_drain_dst_alloced_step k s) as [k'|]; [exact (IH k') | reflexivity].
Qed.

Local Lemma tile_stmt_drain_dst_alloced_mono : forall s k k',
  tile_stmt_drain_dst_alloced_step k s = Some k' ->
  forall v, In v k -> In v k'.
Proof.
  destruct s; intros kn kn' H v Hin; cbn in H;
    try (injection H as <-; exact Hin).
  - injection H as <-. right. exact Hin.
  - rewrite tile_stmt_drain_dst_alloced_step_go_eq in H.
    destruct (tile_stmts_drain_dst_alloced_step kn body); [injection H as <-; exact Hin | discriminate].
  - rewrite tile_stmt_drain_dst_alloced_step_go_eq in H.
    destruct (tile_stmts_drain_dst_alloced_step kn then_b); [|discriminate].
    cbn in H. rewrite tile_stmt_drain_dst_alloced_step_go_eq in H.
    destruct (tile_stmts_drain_dst_alloced_step kn else_b);
      [injection H as <-; exact Hin | discriminate].
  - destruct (existsb (String.eqb (tile_buf_ref_name (tr_id dst))) kn);
      [injection H as <-; exact Hin | discriminate].
Qed.

Local Lemma tile_stmts_drain_dst_alloced_mono : forall xs k k',
  tile_stmts_drain_dst_alloced_step k xs = Some k' ->
  forall v, In v k -> In v k'.
Proof.
  induction xs as [|s rest IH]; intros k k' H v Hin; cbn in H.
  - injection H as <-. exact Hin.
  - destruct (tile_stmt_drain_dst_alloced_step k s) as [k1|] eqn:Hs; [|discriminate].
    apply (IH k1 k' H). eapply tile_stmt_drain_dst_alloced_mono; eassumption.
Qed.

Local Lemma eval_ref_write_preserves_sbuf_dt_local : forall st r dims g st',
  eval_ref_write st r dims g = Some st' ->
  tes_sbuf_dt st' = tes_sbuf_dt st.
Proof.
  intros st r dims g st' Hw. unfold eval_ref_write in Hw.
  destruct (eval_slices_all (tes_env st) (tes_pid st) (tr_slices r)); [|discriminate].
  destruct (slices_2d_window_strided (ref_row_stride st (tr_id r)) 0%nat l) as [[[? ?] ?] ?].
  destruct (tr_id r); try discriminate; injection Hw as <-; reflexivity.
Qed.

Local Lemma sbuf_alloc_sbuf_dt_meta_ok : forall meta st known nm dt z bm_a,
  meta nm = Some bm_a ->
  nbm_dt bm_a = dt ->
  sbuf_dt_meta_ok meta known st ->
  sbuf_dt_meta_ok meta (nm :: known) (sbuf_alloc_state st nm dt z).
Proof.
  intros meta st known nm dt z bm_a Hma Hdt Hok v bm Hin Hmv.
  unfold sbuf_alloc_state, sbuf_dt_set. cbn [tes_sbuf_dt]. cbv beta.
  destruct (String.eqb_spec v nm) as [-> | Hne].
  - rewrite Hma in Hmv. injection Hmv as <-. symmetry. exact Hdt.
  - destruct Hin as [Heq | Hin']; [congruence | exact (Hok v bm Hin' Hmv)].
Qed.

Local Lemma eval_tile_mut_sbuf_dt_meta_preserves : forall hw meta,
  (forall st s st', eval_tile_stmt hw st s st' ->
     forall known known',
       tile_stmt_nki_meta_okb meta s = true ->
       tile_stmt_drain_dst_alloced_step known s = Some known' ->
       sbuf_dt_meta_ok meta known st ->
       sbuf_dt_meta_ok meta known' st') /\
  (forall st ss st', eval_tile_stmts hw st ss st' ->
     forall known known',
       forallb (tile_stmt_nki_meta_okb meta) ss = true ->
       tile_stmts_drain_dst_alloced_step known ss = Some known' ->
       sbuf_dt_meta_ok meta known st ->
       sbuf_dt_meta_ok meta known' st') /\
  (forall iv l s k rem body st st', eval_tile_for_iter hw iv l s k rem body st st' ->
     forall known k_body,
       forallb (tile_stmt_nki_meta_okb meta) body = true ->
       tile_stmts_drain_dst_alloced_step known body = Some k_body ->
       sbuf_dt_meta_ok meta known st ->
       sbuf_dt_meta_ok meta known st').
Proof.
  intros hw meta.
  apply (eval_tile_mut_ind hw
    (fun st s st' _ =>
       forall known known',
         tile_stmt_nki_meta_okb meta s = true ->
         tile_stmt_drain_dst_alloced_step known s = Some known' ->
         sbuf_dt_meta_ok meta known st ->
         sbuf_dt_meta_ok meta known' st')
    (fun st ss st' _ =>
       forall known known',
         forallb (tile_stmt_nki_meta_okb meta) ss = true ->
         tile_stmts_drain_dst_alloced_step known ss = Some known' ->
         sbuf_dt_meta_ok meta known st ->
         sbuf_dt_meta_ok meta known' st')
    (fun iv l s k rem body st st' _ =>
       forall known k_body,
         forallb (tile_stmt_nki_meta_okb meta) body = true ->
         tile_stmts_drain_dst_alloced_step known body = Some k_body ->
         sbuf_dt_meta_ok meta known st ->
         sbuf_dt_meta_ok meta known st'));
    intros;
    try (match goal with
         | Hdr : tile_stmt_drain_dst_alloced_step ?k (TsAllocTile ?tid ?nm ?p ?f ?dt ?z) = Some ?k',
           Hm : tile_stmt_nki_meta_okb meta (TsAllocTile _ _ _ _ _ _) = true,
           Hok : sbuf_dt_meta_ok meta ?k ?st |- _ =>
             cbn [tile_stmt_drain_dst_alloced_step] in Hdr; injection Hdr as <-;
             cbn [tile_stmt_nki_meta_okb] in Hm;
             destruct (meta nm) as [bm_a|] eqn:Hma; [|discriminate];
             apply tile_dtype_eqb_eq in Hm;
             exact (sbuf_alloc_sbuf_dt_meta_ok meta st k nm dt z bm_a Hma Hm Hok)
         end);
    try (match goal with
         | Hdr : tile_stmt_drain_dst_alloced_step ?kn (TsAccumDrain ?dst _ _ _ _ _ _) = Some ?kn',
           Hok : sbuf_dt_meta_ok meta ?kn ?st |- _ =>
             cbn [tile_stmt_drain_dst_alloced_step] in Hdr;
             destruct (existsb (String.eqb (tile_buf_ref_name (tr_id dst))) kn);
               [injection Hdr as <- | discriminate];
             intros v_nm bm_v Hin_v Hmv_v;
             repeat match goal with
                    | Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
                        rewrite (eval_ref_write_preserves_sbuf_dt_local _ _ _ _ _ Hw); clear Hw
                    end;
             exact (Hok v_nm bm_v Hin_v Hmv_v)
         end);
    try (match goal with
         | Hdr : tile_stmt_drain_dst_alloced_step ?kn _ = Some ?kn',
           Hok : sbuf_dt_meta_ok meta ?kn ?st |- _ =>
             cbn [tile_stmt_drain_dst_alloced_step] in Hdr; injection Hdr as <-;
             intros v_nm bm_v Hin_v Hmv_v;
             repeat match goal with
                    | Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
                        rewrite (eval_ref_write_preserves_sbuf_dt_local _ _ _ _ _ Hw); clear Hw
                    end;
             exact (Hok v_nm bm_v Hin_v Hmv_v)
         end).
  - (* EvalFor *)
    lazymatch goal with
    | IH : forall known k_body, _ -> _ -> sbuf_dt_meta_ok meta known _ -> sbuf_dt_meta_ok meta known _,
      Hm : tile_stmt_nki_meta_okb meta (TsFor _ _ _ _ _ ?body) = true,
      Hdr : tile_stmt_drain_dst_alloced_step ?k (TsFor _ _ _ _ _ ?body) = Some ?k',
      Hok : sbuf_dt_meta_ok meta ?k _ |- _ =>
        cbn [tile_stmt_nki_meta_okb] in Hm;
        cbn [tile_stmt_drain_dst_alloced_step] in Hdr;
        rewrite tile_stmt_drain_dst_alloced_step_go_eq in Hdr;
        destruct (tile_stmts_drain_dst_alloced_step k body) as [kb|] eqn:Hkb;
          [injection Hdr as <- | discriminate];
        exact (IH k kb Hm Hkb Hok)
    end.
  - (* EvalIfTrue *)
    lazymatch goal with
    | IH : forall known known', _ -> _ -> sbuf_dt_meta_ok meta known _ -> sbuf_dt_meta_ok meta known' _,
      Hm : tile_stmt_nki_meta_okb meta (TsIf _ ?tb ?eb) = true,
      Hdr : tile_stmt_drain_dst_alloced_step ?k (TsIf _ ?tb ?eb) = Some ?k',
      Hok : sbuf_dt_meta_ok meta ?k _ |- _ =>
        cbn [tile_stmt_nki_meta_okb] in Hm;
        apply Bool.andb_true_iff in Hm as [Hm_tb _];
        cbn [tile_stmt_drain_dst_alloced_step] in Hdr;
        rewrite tile_stmt_drain_dst_alloced_step_go_eq in Hdr;
        destruct (tile_stmts_drain_dst_alloced_step k tb) as [ktb|] eqn:Hktb; [|discriminate];
        cbn in Hdr; rewrite tile_stmt_drain_dst_alloced_step_go_eq in Hdr;
        destruct (tile_stmts_drain_dst_alloced_step k eb) as [keb|] eqn:Hkeb; [injection Hdr as <- | discriminate];
        intros v bm Hin Hmv;
        exact (IH k ktb Hm_tb Hktb Hok v bm (tile_stmts_drain_dst_alloced_mono tb k ktb Hktb v Hin) Hmv)
    end.
  - (* EvalIfFalse *)
    lazymatch goal with
    | IH : forall known known', _ -> _ -> sbuf_dt_meta_ok meta known _ -> sbuf_dt_meta_ok meta known' _,
      Hm : tile_stmt_nki_meta_okb meta (TsIf _ ?tb ?eb) = true,
      Hdr : tile_stmt_drain_dst_alloced_step ?k (TsIf _ ?tb ?eb) = Some ?k',
      Hok : sbuf_dt_meta_ok meta ?k _ |- _ =>
        cbn [tile_stmt_nki_meta_okb] in Hm;
        apply Bool.andb_true_iff in Hm as [_ Hm_eb];
        cbn [tile_stmt_drain_dst_alloced_step] in Hdr;
        rewrite tile_stmt_drain_dst_alloced_step_go_eq in Hdr;
        destruct (tile_stmts_drain_dst_alloced_step k tb) as [ktb|] eqn:Hktb; [|discriminate];
        cbn in Hdr; rewrite tile_stmt_drain_dst_alloced_step_go_eq in Hdr;
        destruct (tile_stmts_drain_dst_alloced_step k eb) as [keb|] eqn:Hkeb; [injection Hdr as <- | discriminate];
        intros v bm Hin Hmv;
        exact (IH k keb Hm_eb Hkeb Hok v bm (tile_stmts_drain_dst_alloced_mono eb k keb Hkeb v Hin) Hmv)
    end.
  - (* EvalStmtsNil *)
    lazymatch goal with
    | Hdr : tile_stmts_drain_dst_alloced_step ?k [] = Some ?k',
      Hok : sbuf_dt_meta_ok meta ?k _ |- _ =>
        cbn in Hdr; injection Hdr as <-; exact Hok
    end.
  - (* EvalStmtsCons *)
    lazymatch goal with
    | IH1 : forall k k', _ -> _ -> sbuf_dt_meta_ok meta k _ -> sbuf_dt_meta_ok meta k' _,
      IH2 : forall k k', _ -> _ -> sbuf_dt_meta_ok meta k _ -> sbuf_dt_meta_ok meta k' _,
      Hm : forallb _ (_ :: _) = true,
      Hdr : tile_stmts_drain_dst_alloced_step ?k (?s :: ?r) = Some ?k',
      Hok : sbuf_dt_meta_ok meta ?k _ |- _ =>
        cbn in Hm, Hdr; apply Bool.andb_true_iff in Hm as [Hm1 Hm2];
        destruct (tile_stmt_drain_dst_alloced_step k s) as [k1|] eqn:Hk1; [|discriminate];
        exact (IH2 k1 k' Hm2 Hdr (IH1 k k1 Hm1 Hk1 Hok))
    end.
  - (* EvalForDone *)
    intros; assumption.
  - (* EvalForStep *)
    lazymatch goal with
    | IHb : forall k0 k1, _ -> _ -> sbuf_dt_meta_ok meta k0 _ -> sbuf_dt_meta_ok meta k1 _,
      IHr : forall k0 kb0, _ -> _ -> sbuf_dt_meta_ok meta k0 _ -> sbuf_dt_meta_ok meta k0 _,
      Hm : forallb _ ?body = true,
      Hkb : tile_stmts_drain_dst_alloced_step ?kn ?body = Some ?knb,
      Hok : sbuf_dt_meta_ok meta ?kn _ |- _ =>
        eapply IHr; [exact Hm | exact Hkb|];
        intros v bm Hin Hmv;
        exact (IHb kn knb Hm Hkb Hok v bm (tile_stmts_drain_dst_alloced_mono body kn knb Hkb v Hin) Hmv)
    end.
Qed.

Local Lemma eval_tile_stmt_nki_refines_aux :
  forall pol pl meta hw skip (s : tile_stmt) known known',
    nki_hw_laws pol hw ->
    (pol = TilePolicyExact -> tile_stmt_exact_okb s = true) ->
    (tile_stmt_has_unary_negb s = false \/ hw_neg_nan_match hw) ->
    (forall v, In v (nki_synth_vars_stmt s) -> In v skip) ->
    (forall v, In v skip -> tile_stmt_mentions_var v s = false) ->
    tile_stmt_nki_meta_okb meta s = true ->
    tile_stmt_drain_dst_alloced_step known s = Some known' ->
    forall idx ns idx', lower_stmt_nki_idx pl idx s = Some (ns, idx') ->
    nki_psum_alloc_meta_okb meta ns = true ->
    forall st st_nki st_t,
      tile_state_agree_except_list skip st st_t ->
      sbuf_dt_meta_ok meta known st ->
      eval_nki_stmts meta hw st ns st_nki ->
      exists st_t',
        eval_tile_stmt hw st_t s st_t' /\
        tile_state_agree_except_list skip st_nki st_t' /\
        sbuf_dt_meta_ok meta known' st_nki.
Proof.
  intros pol pl meta hw skip s0 known0 known0'.
  assert (Hmain : forall depth (s : tile_stmt) known known',
    (tile_stmt_depth s < depth)%nat ->
    nki_hw_laws pol hw ->
    (pol = TilePolicyExact -> tile_stmt_exact_okb s = true) ->
    (tile_stmt_has_unary_negb s = false \/ hw_neg_nan_match hw) ->
    (forall v, In v (nki_synth_vars_stmt s) -> In v skip) ->
    (forall v, In v skip -> tile_stmt_mentions_var v s = false) ->
    tile_stmt_nki_meta_okb meta s = true ->
    tile_stmt_drain_dst_alloced_step known s = Some known' ->
    forall idx ns idx', lower_stmt_nki_idx pl idx s = Some (ns, idx') ->
    nki_psum_alloc_meta_okb meta ns = true ->
    forall st st_nki st_t,
      tile_state_agree_except_list skip st st_t ->
      sbuf_dt_meta_ok meta known st ->
      eval_nki_stmts meta hw st ns st_nki ->
      exists st_t',
        eval_tile_stmt hw st_t s st_t' /\
        tile_state_agree_except_list skip st_nki st_t' /\
        sbuf_dt_meta_ok meta known' st_nki).
  { induction depth as [|depth IHstmt];
      intros s known known' Hdep Hlaws Hpol Hneg_nan Hsub Hfresh Hmeta Hdr idx ns idx' Hlow Hpm st st_nki st_t Hag Hdt0 Hev;
      [lia|].
    assert (Hext : tile_hw_extensional hw) by exact (nhl_ext pol hw Hlaws).
  (* Helper to transport an exact tile_stmt evaluation from [st] to [st_t] across [Hag]
     and propagate [sbuf_dt_meta_ok] automatically. *)
  assert (Hlift : forall st_mid,
    eval_tile_stmt hw st s st_mid ->
    tile_state_agree_except_list skip st_nki st_mid ->
    exists st_t',
      eval_tile_stmt hw st_t s st_t' /\
      tile_state_agree_except_list skip st_nki st_t' /\
      sbuf_dt_meta_ok meta known' st_nki).
  { intros st_mid Hts Hmid.
    destruct (proj1 (eval_tile_mut_agree_except_list hw skip Hext) _ _ _ Hts Hfresh st_t Hag)
      as [st_t' [Ht' Hag']].
    exists st_t'. split; [exact Ht'|].
    split; [exact (tile_state_agree_except_list_trans skip st_nki st_mid st_t' Hmid Hag')|].
    intros v bm Hin Hmv.
    destruct Hmid as [_ [_ [_ [_ [_ [Hdt_mid _]]]]]].
    rewrite (Hdt_mid v).
    exact (proj1 (eval_tile_mut_sbuf_dt_meta_preserves hw meta) _ _ _ Hts known known' Hmeta Hdr Hdt0 v bm Hin Hmv). }
  destruct s; cbn [lower_stmt_nki_idx] in Hlow.
  - (* TsAllocTile *)
    destruct (lookup_trn_placement pl tid) as [rect|]; [|discriminate].
    destruct f_dims as [|f0 [|f1 fr]]; [discriminate| |];
      injection Hlow as <- <-;
      inversion Hev as [|? ? ? st1 ? Hs1 Hr1]; subst;
      inversion Hr1; subst;
      (destruct zeroed; inversion Hs1; subst; rewrite nki_dtype_to_tile_dt_nki in *;
       [ apply (Hlift (sbuf_alloc_state st name dt true));
           [apply EvalAllocTileTrue | apply tile_state_agree_except_list_refl]
       | apply (Hlift (sbuf_alloc_state st name dt false));
           [apply EvalAllocTileFalse | apply tile_state_agree_except_list_refl] ]).
  - (* TsZeroTile *)
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hs1 Hr1]; subst.
    inversion Hr1; subst. inversion Hs1; subst.
    apply (Hlift (sbuf_set st name tile_grid_zero));
      [constructor | apply tile_state_agree_except_list_refl].
  - (* TsFreeTile *)
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hs1 Hr1]; subst.
    inversion Hr1; subst. inversion Hs1; subst.
    eapply Hlift; [apply EvalFreeTile | apply tile_state_agree_except_list_refl].
  - (* TsAllocAccum *)
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hs1 Hr1]; subst.
    inversion Hr1; subst. inversion Hs1; subst.
    eapply Hlift; [apply EvalAllocAccum | apply tile_state_agree_except_list_refl].
  - (* TsLet *)
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hs1 Hr1]; subst.
    inversion Hr1; subst. inversion Hs1; subst.
    rewrite eval_lower_tix_nki in H3.
    apply (Hlift (state_env_set st iv z));
      [apply EvalLet; exact H3 | apply tile_state_agree_except_list_refl].
  - (* TsFor *)
    destruct (tix_no_zero_mulb lo && tix_no_zero_mulb hi && tix_no_zero_mulb step) eqn:Hnzm;
      [|discriminate].
    cbn [negb] in Hlow.
    apply Bool.andb_true_iff in Hnzm as [Hnzm12 Hnzm_step].
    apply Bool.andb_true_iff in Hnzm12 as [Hnzm_lo Hnzm_hi].
    rewrite lower_stmt_nki_idx_go_eq in Hlow.
    destruct (lower_stmts_nki_idx pl idx body) as [[[|b0 brest] idx_b]|] eqn:Hbody_low;
      [discriminate | | discriminate].
    set (body' := b0 :: brest) in *.
    assert (Hpm_body : nki_psum_alloc_meta_okb meta body' = true).
    { destruct (nki_is_unit_zero_loopb lo step).
      - injection Hlow as <- _. cbn [nki_psum_alloc_meta_okb forallb nki_psum_alloc_meta_okb_stmt] in Hpm.
        rewrite nki_psum_alloc_meta_go_eq, Bool.andb_true_r in Hpm. exact Hpm.
      - destruct (tix_eval_const step); [|discriminate].
        cbv zeta in Hlow. destruct (_ && _); [|discriminate].
        injection Hlow as <- _. cbn [nki_psum_alloc_meta_okb forallb nki_psum_alloc_meta_okb_stmt] in Hpm.
        rewrite nki_psum_alloc_meta_go_eq in Hpm. cbn [nki_psum_alloc_meta_okb forallb nki_psum_alloc_meta_okb_stmt andb] in Hpm.
        rewrite Bool.andb_true_r in Hpm.
        rewrite nki_psum_alloc_meta_okb_norm_loop_body in Hpm. exact Hpm. }
    cbn [tile_stmt_drain_dst_alloced_step] in Hdr.
    rewrite tile_stmt_drain_dst_alloced_step_go_eq in Hdr.
    destruct (tile_stmts_drain_dst_alloced_step known body) as [k_body|] eqn:Hk_body;
      [injection Hdr as <- | discriminate].
    (* Helper lifting [eval_nki_stmts ... body'] to [eval_tile_stmts ... body] *)
    assert (Hbody_ref :
      forall s_n s_n' s_t0,
        tile_state_agree_except_list skip s_n s_t0 ->
        sbuf_dt_meta_ok meta known s_n ->
        eval_nki_stmts meta hw s_n body' s_n' ->
        exists s_t1,
          eval_tile_stmts hw s_t0 body s_t1 /\
          tile_state_agree_except_list skip s_n' s_t1 /\
          sbuf_dt_meta_ok meta known s_n').
    { clear Hlift Hlow Hpm Hev Hag Hdt0 st st_nki st_t.
      cbn [tile_stmt_nki_meta_okb] in Hmeta.
      cbn [nki_synth_vars_stmt] in Hsub. rewrite nki_synth_vars_go_eq in Hsub.
      assert (Hpol_body : pol = TilePolicyExact -> forallb tile_stmt_exact_okb body = true)
        by (intro Hp; exact (Hpol Hp)).
      assert (Hneg_body : tile_stmts_has_unary_negb body = false \/ hw_neg_nan_match hw).
      { destruct Hneg_nan as [Hn | Hn]; [left | right; exact Hn].
        cbn [tile_stmt_has_unary_negb] in Hn. rewrite tile_stmt_has_unary_negb_go_eq in Hn.
        exact Hn. }
      assert (Hsub_body : forall v, In v (nki_synth_vars body) -> In v skip).
      { intros v Hv. apply Hsub.
        destruct (nki_is_unit_zero_loopb lo step); [exact Hv | right; exact Hv]. }
      assert (Hfresh_body : forall v, In v skip -> tile_stmts_mentions_var v body = false).
      { intros v Hv. specialize (Hfresh v Hv).
        cbn [tile_stmt_mentions_var] in Hfresh.
        repeat rewrite Bool.orb_false_iff in Hfresh.
        destruct Hfresh as [[[[_ _] _] _] Hb].
        clear -Hb.
        induction body as [|hd tl IH]; cbn in *; [reflexivity|].
        apply Bool.orb_false_iff in Hb as [H1 H2].
        apply Bool.orb_false_iff. split; [exact H1 | exact (IH H2)]. }
      assert (Hdep_body : forall s0, In s0 body -> (tile_stmt_depth s0 < depth)%nat).
      { cbn [tile_stmt_depth] in Hdep. apply tile_stmt_depth_go_lt. lia. }
      clear Hsub Hfresh Hpol Hneg_nan Hdep.
      clearbody body'. clear b0 brest.
      assert (Hgen : forall k0 k1 i0 b_nki i',
        lower_stmts_nki_idx pl i0 body = Some (b_nki, i') ->
        nki_psum_alloc_meta_okb meta b_nki = true ->
        forallb (tile_stmt_nki_meta_okb meta) body = true ->
        tile_stmts_drain_dst_alloced_step k0 body = Some k1 ->
        (pol = TilePolicyExact -> forallb tile_stmt_exact_okb body = true) ->
        (tile_stmts_has_unary_negb body = false \/ hw_neg_nan_match hw) ->
        (forall v, In v (nki_synth_vars body) -> In v skip) ->
        (forall v, In v skip -> tile_stmts_mentions_var v body = false) ->
        (forall s0, In s0 body -> (tile_stmt_depth s0 < depth)%nat) ->
        forall s_n s_n' s_t0,
          tile_state_agree_except_list skip s_n s_t0 ->
          sbuf_dt_meta_ok meta k0 s_n ->
          eval_nki_stmts meta hw s_n b_nki s_n' ->
          exists s_t1,
            eval_tile_stmts hw s_t0 body s_t1 /\
            tile_state_agree_except_list skip s_n' s_t1 /\
            sbuf_dt_meta_ok meta k1 s_n').
      { clear idx body' idx_b k_body Hbody_low Hpm_body Hmeta Hk_body Hpol_body Hneg_body Hsub_body Hfresh_body Hdep_body.
        induction body as [|hd tl IH]; intros k0 k1 i0 b_nki i' Hbl Hpmb Hbm Hkb Hpb Hnb Hsb Hfb Hdb s_n s_n' s_t0 Hag0 Hdt_n Hev0.
        - cbn in Hbl, Hkb. injection Hbl as <- <-. injection Hkb as <-. inversion Hev0; subst.
          exists s_t0. split; [constructor | split; [exact Hag0 | exact Hdt_n]].
        - cbn in Hbl, Hkb.
          destruct (lower_stmt_nki_idx pl i0 hd) as [[ys i1]|] eqn:Hhd; [|discriminate].
          destruct (lower_stmts_nki_idx pl i1 tl) as [[zs i2]|] eqn:Htl; [|discriminate].
          destruct (tile_stmt_drain_dst_alloced_step k0 hd) as [k_hd|] eqn:Hkd; [|discriminate].
          injection Hbl as <- <-.
          rewrite nki_psum_alloc_meta_okb_app in Hpmb.
          apply Bool.andb_true_iff in Hpmb as [Hpm_hd Hpm_tl].
          apply eval_nki_stmts_app in Hev0 as [s_n1 [Hev_hd Hev_tl]].
          cbn in Hbm. apply Bool.andb_true_iff in Hbm as [Hbm_hd Hbm_tl].
          assert (Hpb_hd : pol = TilePolicyExact -> tile_stmt_exact_okb hd = true)
            by (intro Hp; specialize (Hpb Hp); cbn in Hpb; apply Bool.andb_true_iff in Hpb; tauto).
          assert (Hpb_tl : pol = TilePolicyExact -> forallb tile_stmt_exact_okb tl = true)
            by (intro Hp; specialize (Hpb Hp); cbn in Hpb; apply Bool.andb_true_iff in Hpb; tauto).
          assert (Hnb_hd : tile_stmt_has_unary_negb hd = false \/ hw_neg_nan_match hw)
            by (destruct Hnb as [Hn|Hn]; [left; cbn in Hn; apply Bool.orb_false_iff in Hn; tauto | right; exact Hn]).
          assert (Hnb_tl : tile_stmts_has_unary_negb tl = false \/ hw_neg_nan_match hw)
            by (destruct Hnb as [Hn|Hn]; [left; cbn in Hn; apply Bool.orb_false_iff in Hn; tauto | right; exact Hn]).
          assert (Hsb_hd : forall v, In v (nki_synth_vars_stmt hd) -> In v skip)
            by (intros v Hv; apply Hsb; cbn; apply in_or_app; left; exact Hv).
          assert (Hsb_tl : forall v, In v (nki_synth_vars tl) -> In v skip)
            by (intros v Hv; apply Hsb; cbn; apply in_or_app; right; exact Hv).
          destruct (tile_stmts_mentions_var_agree_sub skip hd tl Hfb) as [Hfb_hd Hfb_tl].
          destruct (IHstmt hd k0 k_hd (Hdb hd (or_introl eq_refl)) Hlaws Hpb_hd Hnb_hd Hsb_hd Hfb_hd Hbm_hd Hkd i0 ys i1 Hhd Hpm_hd s_n s_n1 s_t0 Hag0 Hdt_n Hev_hd)
            as [s_t1 [Ht_hd [Hag1 Hdt1]]].
          destruct (IH k_hd k1 i1 zs i2 Htl Hpm_tl Hbm_tl Hkb Hpb_tl Hnb_tl Hsb_tl Hfb_tl (fun x Hx => Hdb x (or_intror Hx)) s_n1 s_n' s_t1 Hag1 Hdt1 Hev_tl)
            as [s_t2 [Ht_tl [Hag2 Hdt2]]].
          exists s_t2. split; [econstructor; eassumption | split; [exact Hag2 | exact Hdt2]]. }
      intros s_n s_n' s_t0 Hag0 Hdt_n Hev0.
      destruct (Hgen known k_body idx body' idx_b Hbody_low Hpm_body Hmeta Hk_body Hpol_body Hneg_body Hsub_body Hfresh_body Hdep_body s_n s_n' s_t0 Hag0 Hdt_n Hev0)
        as [s_t1 [Ht1 [Hag1 Hdt1]]].
      exists s_t1. split; [exact Ht1 | split; [exact Hag1|]].
      intros v bm Hin Hmv.
      exact (Hdt1 v bm (tile_stmts_drain_dst_alloced_mono body known k_body Hk_body v Hin) Hmv). }
    (* Now inspect whether unit-step 0-based or general normalized loop. *)
    assert (Hfresh_parts :
      (forall v, In v skip -> v <> iv) /\
      (forall v, In v skip -> tix_has_var v lo = false) /\
      (forall v, In v skip -> tix_has_var v hi = false) /\
      (forall v, In v skip -> tix_has_var v step = false)).
    { repeat split; intros v Hv; specialize (Hfresh v Hv);
        cbn [tile_stmt_mentions_var] in Hfresh;
        repeat rewrite Bool.orb_false_iff in Hfresh;
        destruct Hfresh as [[[[Hiv Hlo] Hhi] Hst] _];
        try exact Hlo; try exact Hhi; try exact Hst.
      apply String.eqb_neq in Hiv. congruence. }
    destruct Hfresh_parts as [Hf_iv [Hf_lo [Hf_hi Hf_step]]].
    destruct (nki_is_unit_zero_loopb lo step) eqn:Huz.
    + (* Unit-step 0-based case *)
      unfold nki_is_unit_zero_loopb in Huz.
      apply Bool.andb_true_iff in Huz as [Elo Estep].
      apply tix_eqb_eq in Elo. apply tix_eqb_eq in Estep.
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hs1 Hr1]; subst.
      inversion Hr1; subst.
      inversion Hs1; subst.
      lazymatch goal with
      | Htrip : eval_nix _ _ (lower_tix_nki (tix_simplify hi)) = Some _,
        Hiter : eval_nki_for_iter _ _ _ _ _ _ _ _ |- _ =>
          rename Htrip into Htrip_u, Hiter into Hiter_u
      end.
      rewrite eval_lower_tix_nki, eval_tix_simplify_exact in Htrip_u by exact Hnzm_hi.
      assert (Hlo_t : eval_tix (tes_env st_t) (tes_pid st_t) lo = Some 0%Z)
        by (rewrite <- eval_tix_simplify_exact by exact Hnzm_lo; rewrite Elo; reflexivity).
      assert (Hstep_t : eval_tix (tes_env st_t) (tes_pid st_t) step = Some 1%Z)
        by (rewrite <- eval_tix_simplify_exact by exact Hnzm_step; rewrite Estep; reflexivity).
      assert (Hhi_t : eval_tix (tes_env st_t) (tes_pid st_t) hi = Some n)
        by (destruct Hag as [Henv [Hpid _]];
            rewrite <- (eval_tix_agree_except_list skip _ _ _ _ hi Hf_hi Henv Hpid); exact Htrip_u).
      assert (Hiter_ref :
        forall rem k s_n s_n' s_t0,
          eval_nki_for_iter meta hw iv k rem body' s_n s_n' ->
          tile_state_agree_except_list skip s_n s_t0 ->
          sbuf_dt_meta_ok meta known s_n ->
          exists s_t1,
            eval_tile_for_iter hw iv 0%Z 1%Z k rem body s_t0 s_t1 /\
            tile_state_agree_except_list skip s_n' s_t1 /\
            sbuf_dt_meta_ok meta known s_n').
      { induction rem as [|rem' IHr]; intros k0 sn sn' st0 Hrun Hag0 Hdt_n.
        - inversion Hrun; subst. exists st0. split; [apply EvalForDone | split; [exact Hag0 | exact Hdt_n]].
        - inversion Hrun as [|? ? ? ? ? sn1 ? Hbn Hrn]; subst.
          assert (Hag_k : tile_state_agree_except_list skip
                            (state_env_set sn iv (Z.of_nat k0))
                            (state_env_set st0 iv (0 + Z.of_nat k0 * 1)%Z)).
          { replace (0 + Z.of_nat k0 * 1)%Z with (Z.of_nat k0) by lia.
            apply state_env_set_agree_except_list;
              [intros Hin; exact (Hf_iv iv Hin eq_refl) | exact Hag0]. }
          destruct (Hbody_ref _ _ _ Hag_k Hdt_n Hbn) as [st1 [Hb1 [Hag1 Hdt1]]].
          destruct (IHr (S k0) _ _ _ Hrn Hag1 Hdt1) as [st2 [Hr2 [Hag2 Hdt2]]].
          exists st2. split; [eapply EvalForStep; eassumption | split; [exact Hag2 | exact Hdt2]]. }
      destruct (Hiter_ref _ 0%nat st st_nki st_t Hiter_u Hag Hdt0) as [st_t' [Ht_iter [Hag' Hdt']]].
      exists st_t'. split; [|split; [exact Hag' | exact Hdt']].
      eapply EvalFor;
        [exact Hlo_t | exact Hhi_t | exact Hstep_t | lia
        | rewrite <- nki_trip_count_unit_zero; exact Ht_iter].
    + (* General normalized loop case *)
      destruct (tix_eval_const step) as [s|] eqn:Es_const; [|discriminate].
      cbv zeta in Hlow.
      set (iv_i := String.append iv "_i") in *.
      destruct ((0 <? s)%Z &&
                negb (String.eqb iv_i iv) &&
                negb (tile_stmts_mentions_var iv_i body) &&
                negb (tix_has_var iv_i lo) &&
                negb (tix_has_var iv_i hi) &&
                negb (tix_has_var iv_i step) &&
                tix_vars_free_of_bodyb iv body lo &&
                tix_vars_free_of_bodyb iv body step) eqn:Hcond; [|discriminate].
      repeat rewrite Bool.andb_true_iff in Hcond.
      destruct Hcond as [[[[[[[Hs_pos Hne_iv] Hno_b] Hno_lo] Hno_hi] Hno_st] Hfree_lo] Hfree_step].
      apply Z.ltb_lt in Hs_pos.
      apply Bool.negb_true_iff in Hne_iv. apply String.eqb_neq in Hne_iv.
      apply Bool.negb_true_iff in Hno_b.
      apply Bool.negb_true_iff in Hno_lo.
      apply Bool.negb_true_iff in Hno_hi.
      apply Bool.negb_true_iff in Hno_st.
      injection Hlow as Hlow_ns _.
      set (trip_raw := TixFloorDiv (TixAdd (TixSub hi lo) (TixSub step (TixConst 1%Z))) step) in *.
      set (iv_raw := TixAdd lo (TixMul (TixVar iv_i) step)) in *.
      rewrite <- Hlow_ns in Hev. clear Hlow_ns.
      inversion Hev as [|? ? ? st1 ? Hs1 Hr1]; subst.
      inversion Hr1; subst.
      inversion Hs1; subst.
      assert (Hiv_i_in : In iv_i skip).
      { apply Hsub. cbn [nki_synth_vars_stmt]. rewrite Huz. left. reflexivity. }
      assert (Hnzm_trip : tix_no_zero_mulb trip_raw = true)
        by (exact (tix_no_zero_mulb_norm_trip lo hi step Hnzm_lo Hnzm_hi Hnzm_step)).
      assert (Hnzm_iv : tix_no_zero_mulb iv_raw = true)
        by (exact (tix_no_zero_mulb_norm_iv lo step iv_i s Hnzm_lo Hnzm_step Es_const Hs_pos)).
      lazymatch goal with
      | Htrip : eval_nix _ _ (lower_tix_nki (tix_simplify trip_raw)) = Some ?n0,
        Hiter : eval_nki_for_iter _ _ _ _ _ _ _ _ |- _ =>
          rename Htrip into Htrip_g, Hiter into Hiter_g
      end.
      rewrite eval_lower_tix_nki, eval_tix_simplify_exact in Htrip_g by exact Hnzm_trip.
      unfold trip_raw in Htrip_g. cbn [eval_tix] in Htrip_g.
      destruct (eval_tix (tes_env st) (tes_pid st) hi) as [h|] eqn:Ehi_n; [|discriminate].
      destruct (eval_tix (tes_env st) (tes_pid st) lo) as [l|] eqn:Elo_n; [|discriminate].
      rewrite (tix_eval_const_sound _ _ step s Es_const) in Htrip_g.
      destruct (Z.eqb s 0%Z) eqn:Hs0; [apply Z.eqb_eq in Hs0; lia|].
      injection Htrip_g as Hn_eq.
      assert (Hlo_t : eval_tix (tes_env st_t) (tes_pid st_t) lo = Some l)
        by (destruct Hag as [Henv [Hpid _]];
            rewrite <- (eval_tix_agree_except_list skip _ _ _ _ lo Hf_lo Henv Hpid); exact Elo_n).
      assert (Hhi_t : eval_tix (tes_env st_t) (tes_pid st_t) hi = Some h)
        by (destruct Hag as [Henv [Hpid _]];
            rewrite <- (eval_tix_agree_except_list skip _ _ _ _ hi Hf_hi Henv Hpid); exact Ehi_n).
      assert (Hstep_t : eval_tix (tes_env st_t) (tes_pid st_t) step = Some s)
        by (apply tix_eval_const_sound; exact Es_const).
      assert (Hiter_ref :
        forall rem k s_n s_n' s_t0,
          eval_nki_for_iter meta hw iv_i k rem
            (NsLetIndex iv (lower_tix_nki (tix_simplify iv_raw)) :: nki_norm_loop_body iv iv_i lo body') s_n s_n' ->
          tile_state_agree_except_list skip s_n s_t0 ->
          sbuf_dt_meta_ok meta known s_n ->
          eval_tix (tes_env s_t0) (tes_pid s_t0) lo = Some l ->
          exists s_t1,
            eval_tile_for_iter hw iv l s k rem body s_t0 s_t1 /\
            tile_state_agree_except_list skip s_n' s_t1 /\
            sbuf_dt_meta_ok meta known s_n').
      { induction rem as [|rem' IHr]; intros k0 sn sn' st0 Hrun Hag0 Hdt_n Hlo0.
        - inversion Hrun; subst. exists st0. split; [apply EvalForDone | split; [exact Hag0 | exact Hdt_n]].
        - inversion Hrun as [| ? ? ? ? ? sn_1 ? Hstep_b Hrest_n]; subst.
          inversion Hstep_b as [| ? ? ? sn_iv ? Hlet Hbody_n]; subst.
          inversion Hlet; subst.
          lazymatch goal with
          | Hiv_ev : eval_nix _ _ (lower_tix_nki (tix_simplify iv_raw)) = Some ?z_iv |- _ =>
              rename Hiv_ev into Hiv_e
          end.
          rewrite eval_lower_tix_nki, eval_tix_simplify_exact in Hiv_e by exact Hnzm_iv.
          assert (Hag_k : tile_state_agree_except_list skip (state_env_set sn iv_i (Z.of_nat k0)) st0).
          { destruct Hag0 as [He [Hp [Hh [Hs [Hps [Hdt Hst]]]]]].
            repeat split; cbn; try assumption.
            intros v Hv. unfold env_set. destruct (String.eqb_spec v iv_i);
              [subst; contradiction | exact (He v Hv)]. }
          assert (Hlo_k : eval_tix (tes_env (state_env_set sn iv_i (Z.of_nat k0)))
                                   (tes_pid (state_env_set sn iv_i (Z.of_nat k0))) lo = Some l)
            by (destruct Hag_k as [He [Hp _]];
                rewrite (eval_tix_agree_except_list skip _ _ _ _ lo Hf_lo He Hp); exact Hlo0).
          unfold iv_raw in Hiv_e. cbn [eval_tix] in Hiv_e.
          rewrite Hlo_k, (tix_eval_const_sound _ _ step s Es_const) in Hiv_e.
          cbn [tes_env state_env_set] in Hiv_e. unfold env_set in Hiv_e. rewrite String.eqb_refl in Hiv_e.
          injection Hiv_e as <-.
          apply (nki_norm_loop_body_unsubst meta hw iv iv_i lo l s k0 body' st sn sn_1
                   Hne_iv Hs_pos Elo_n) in Hbody_n.
          assert (Hag_iv : tile_state_agree_except_list skip
                             (state_env_set (state_env_set sn iv_i (Z.of_nat k0)) iv (l + Z.of_nat k0 * s)%Z)
                             (state_env_set st0 iv (l + Z.of_nat k0 * s)%Z))
            by (apply state_env_set_agree_except_list;
                [intros Hin; exact (Hf_iv iv Hin eq_refl) | exact Hag_k]).
          destruct (Hbody_ref _ _ _ Hag_iv Hdt_n Hbody_n) as [st1 [Ht_b [Hag1 Hdt1]]].
          assert (Hlo1 : eval_tix (tes_env st1) (tes_pid st1) lo = Some l).
          { rewrite (eval_tix_pid_agree_local _ _ (tes_pid (state_env_set st0 iv (l + Z.of_nat k0 * s)%Z)) lo
                       (proj1 (proj1 (proj2 (eval_tile_stmts_preserves_env_pid_local hw ""%string)) _ _ _ Ht_b))).
            cbn [tes_pid]. rewrite <- Hlo0.
            apply eval_tix_env_agree_local. intros v Hv.
            destruct (tix_vars_free_of_bodyb_spec iv body lo v Hfree_lo Hv) as [Hv_ne Hv_ub].
            rewrite (proj2 (proj1 (proj2 (eval_tile_stmts_preserves_env_pid_local hw v)) _ _ _ Ht_b) Hv_ub).
            cbn. unfold env_set. destruct (String.eqb_spec v iv); [congruence | reflexivity]. }
          destruct (IHr (S k0) sn_1 sn' st1 Hrest_n Hag1 Hdt1 Hlo1) as [st2 [Ht_r [Hag2 Hdt2]]].
          exists st2. split; [eapply EvalForStep; [exact Ht_b | exact Ht_r] | split; [exact Hag2 | exact Hdt2]]. }
      destruct (Hiter_ref _ 0%nat st st_nki st_t Hiter_g Hag Hdt0 Hlo_t) as [st_t' [Ht_iter [Hag' Hdt']]].
      exists st_t'. split; [|split; [exact Hag' | exact Hdt']].
      eapply EvalFor; [exact Hlo_t | exact Hhi_t | exact Hstep_t | exact Hs_pos|].
      rewrite <- tile_for_trip_count_norm by exact Hs_pos.
      rewrite <- nki_trip_count_unit_zero.
      replace ((h - l + s - 1) / s)%Z with n by (rewrite <- Hn_eq; f_equal; lia).
      exact Ht_iter.
  - (* TsIf *)
    rewrite lower_stmt_nki_idx_go_eq in Hlow.
    destruct (lower_stmts_nki_idx pl idx then_b) as [[[|tb0 tbr] idx1]|] eqn:Htb_low;
      [discriminate | | discriminate].
    rewrite lower_stmt_nki_idx_go_eq in Hlow.
    destruct (lower_stmts_nki_idx pl idx1 else_b) as [[eb' idx2]|] eqn:Heb_low; [|discriminate].
    injection Hlow as <- <-.
    cbn [nki_psum_alloc_meta_okb forallb nki_psum_alloc_meta_okb_stmt] in Hpm.
    rewrite !nki_psum_alloc_meta_go_eq, Bool.andb_true_r in Hpm.
    apply Bool.andb_true_iff in Hpm as [Hpm_tb Hpm_eb].
    inversion Hev as [|? ? ? st1 ? Hs1 Hr1]; subst.
    inversion Hr1; subst.
    cbn [tile_stmt_nki_meta_okb] in Hmeta.
    apply Bool.andb_true_iff in Hmeta as [Hm_tb Hm_eb].
    cbn [nki_synth_vars_stmt] in Hsub. rewrite !nki_synth_vars_go_eq in Hsub.
    assert (Hsub_tb : forall v, In v (nki_synth_vars then_b) -> In v skip)
      by (intros v Hv; apply Hsub; apply in_or_app; left; exact Hv).
    assert (Hsub_eb : forall v, In v (nki_synth_vars else_b) -> In v skip)
      by (intros v Hv; apply Hsub; apply in_or_app; right; exact Hv).
    assert (Hf_parts :
      (forall v, In v skip -> tile_cond_mentions_var v cond = false) /\
      (forall v, In v skip -> tile_stmts_mentions_var v then_b = false) /\
      (forall v, In v skip -> tile_stmts_mentions_var v else_b = false)).
    { repeat split; intros v Hv; specialize (Hfresh v Hv);
        cbn [tile_stmt_mentions_var] in Hfresh;
        repeat rewrite Bool.orb_false_iff in Hfresh;
        destruct Hfresh as [[Hc Htb] Heb];
        [exact Hc | |].
      - clear -Htb. induction then_b as [|hd tl IH]; cbn in *; [reflexivity|].
        apply Bool.orb_false_iff in Htb as [H1 H2].
        apply Bool.orb_false_iff. split; [exact H1 | exact (IH H2)].
      - clear -Heb. induction else_b as [|hd tl IH]; cbn in *; [reflexivity|].
        apply Bool.orb_false_iff in Heb as [H1 H2].
        apply Bool.orb_false_iff. split; [exact H1 | exact (IH H2)]. }
    destruct Hf_parts as [Hf_c [Hf_tb Hf_eb]].
    assert (Hpol_tb : pol = TilePolicyExact -> forallb tile_stmt_exact_okb then_b = true)
      by (intro Hp; specialize (Hpol Hp); cbn in Hpol; apply Bool.andb_true_iff in Hpol; tauto).
    assert (Hpol_eb : pol = TilePolicyExact -> forallb tile_stmt_exact_okb else_b = true)
      by (intro Hp; specialize (Hpol Hp); cbn in Hpol; apply Bool.andb_true_iff in Hpol; tauto).
    assert (Hneg_tb : tile_stmts_has_unary_negb then_b = false \/ hw_neg_nan_match hw).
    { destruct Hneg_nan as [Hn|Hn]; [left | right; exact Hn].
      cbn [tile_stmt_has_unary_negb] in Hn. rewrite !tile_stmt_has_unary_negb_go_eq in Hn.
      apply Bool.orb_false_iff in Hn; tauto. }
    assert (Hneg_eb : tile_stmts_has_unary_negb else_b = false \/ hw_neg_nan_match hw).
    { destruct Hneg_nan as [Hn|Hn]; [left | right; exact Hn].
      cbn [tile_stmt_has_unary_negb] in Hn. rewrite !tile_stmt_has_unary_negb_go_eq in Hn.
      apply Bool.orb_false_iff in Hn; tauto. }
    cbn [tile_stmt_drain_dst_alloced_step] in Hdr.
    rewrite tile_stmt_drain_dst_alloced_step_go_eq in Hdr.
    destruct (tile_stmts_drain_dst_alloced_step known then_b) as [k_tb|] eqn:Hk_tb; [|discriminate].
    cbn in Hdr. rewrite tile_stmt_drain_dst_alloced_step_go_eq in Hdr.
    destruct (tile_stmts_drain_dst_alloced_step known else_b) as [k_eb|] eqn:Hk_eb; [|discriminate].
    injection Hdr as <-.
    assert (Hlist_ref : forall xs k0 k1 i0 xs_n i',
      lower_stmts_nki_idx pl i0 xs = Some (xs_n, i') ->
      nki_psum_alloc_meta_okb meta xs_n = true ->
      tile_stmts_drain_dst_alloced_step k0 xs = Some k1 ->
      (forall s0, In s0 xs ->
         forall j0 ns0 j1 ka kb, lower_stmt_nki_idx pl j0 s0 = Some (ns0, j1) ->
         nki_psum_alloc_meta_okb meta ns0 = true ->
         (pol = TilePolicyExact -> tile_stmt_exact_okb s0 = true) ->
         (tile_stmt_has_unary_negb s0 = false \/ hw_neg_nan_match hw) ->
         (forall v, In v (nki_synth_vars_stmt s0) -> In v skip) ->
         (forall v, In v skip -> tile_stmt_mentions_var v s0 = false) ->
         tile_stmt_nki_meta_okb meta s0 = true ->
         tile_stmt_drain_dst_alloced_step ka s0 = Some kb ->
         forall a b c, tile_state_agree_except_list skip a c ->
         sbuf_dt_meta_ok meta ka a ->
         eval_nki_stmts meta hw a ns0 b ->
         exists c',
           eval_tile_stmt hw c s0 c' /\
           tile_state_agree_except_list skip b c' /\
           sbuf_dt_meta_ok meta kb b) ->
      (pol = TilePolicyExact -> forallb tile_stmt_exact_okb xs = true) ->
      (tile_stmts_has_unary_negb xs = false \/ hw_neg_nan_match hw) ->
      forallb (tile_stmt_nki_meta_okb meta) xs = true ->
      (forall v, In v (nki_synth_vars xs) -> In v skip) ->
      (forall v, In v skip -> tile_stmts_mentions_var v xs = false) ->
      forall a b c, tile_state_agree_except_list skip a c ->
      sbuf_dt_meta_ok meta k0 a ->
      eval_nki_stmts meta hw a xs_n b ->
      exists c',
        eval_tile_stmts hw c xs c' /\
        tile_state_agree_except_list skip b c' /\
        sbuf_dt_meta_ok meta k1 b).
    { induction xs as [|hd tl IHx]; intros k0 k1 i0 xs_n i' Hxl Hxpm Hxk Hstep Hxp Hxn Hxm Hxs Hxf a b c Hag0 Hdt_a Hev0.
      - cbn in Hxl, Hxk. injection Hxl as <- <-. injection Hxk as <-. inversion Hev0; subst.
        exists c. split; [constructor | split; [exact Hag0 | exact Hdt_a]].
      - cbn in Hxl, Hxk.
        destruct (lower_stmt_nki_idx pl i0 hd) as [[ys i1]|] eqn:Hhd; [|discriminate].
        destruct (lower_stmts_nki_idx pl i1 tl) as [[zs i2]|] eqn:Htl; [|discriminate].
        destruct (tile_stmt_drain_dst_alloced_step k0 hd) as [k_hd|] eqn:Hk_hd; [|discriminate].
        injection Hxl as <- <-.
        rewrite nki_psum_alloc_meta_okb_app in Hxpm.
        apply Bool.andb_true_iff in Hxpm as [Hpm_hd Hpm_tl].
        apply eval_nki_stmts_app in Hev0 as [b1 [Hb_hd Hb_tl]].
        cbn in Hxm. apply Bool.andb_true_iff in Hxm as [Hxm_hd Hxm_tl].
        assert (Hxp_hd : pol = TilePolicyExact -> tile_stmt_exact_okb hd = true)
          by (intro Hp; specialize (Hxp Hp); cbn in Hxp; apply Bool.andb_true_iff in Hxp; tauto).
        assert (Hxp_tl : pol = TilePolicyExact -> forallb tile_stmt_exact_okb tl = true)
          by (intro Hp; specialize (Hxp Hp); cbn in Hxp; apply Bool.andb_true_iff in Hxp; tauto).
        assert (Hxn_hd : tile_stmt_has_unary_negb hd = false \/ hw_neg_nan_match hw)
          by (destruct Hxn as [Hn|Hn]; [left; cbn in Hn; apply Bool.orb_false_iff in Hn; tauto | right; exact Hn]).
        assert (Hxn_tl : tile_stmts_has_unary_negb tl = false \/ hw_neg_nan_match hw)
          by (destruct Hxn as [Hn|Hn]; [left; cbn in Hn; apply Bool.orb_false_iff in Hn; tauto | right; exact Hn]).
        destruct (tile_stmts_mentions_var_agree_sub skip hd tl Hxf) as [Hxf_hd Hxf_tl].
        destruct (Hstep hd (or_introl eq_refl) i0 ys i1 k0 k_hd Hhd Hpm_hd Hxp_hd Hxn_hd
                    (fun v Hv => Hxs v (in_or_app _ _ _ (or_introl Hv))) Hxf_hd Hxm_hd Hk_hd
                    a b1 c Hag0 Hdt_a Hb_hd) as [c1 [Hc1 [Hag1 Hdt1]]].
        destruct (IHx k_hd k1 i1 zs i2 Htl Hpm_tl Hxk (fun s0 Hin => Hstep s0 (or_intror Hin)) Hxp_tl Hxn_tl Hxm_tl
                    (fun v Hv => Hxs v (in_or_app _ _ _ (or_intror Hv))) Hxf_tl
                    b1 b c1 Hag1 Hdt1 Hb_tl) as [c2 [Hc2 [Hag2 Hdt2]]].
        exists c2. split; [econstructor; eassumption | split; [exact Hag2 | exact Hdt2]]. }
    assert (Hdep_tb : forall s0, In s0 then_b -> (tile_stmt_depth s0 < depth)%nat).
    { cbn [tile_stmt_depth] in Hdep. apply tile_stmt_depth_go_lt. lia. }
    assert (Hdep_eb : forall s0, In s0 else_b -> (tile_stmt_depth s0 < depth)%nat).
    { cbn [tile_stmt_depth] in Hdep. apply tile_stmt_depth_go_lt. lia. }
    inversion Hs1; subst.
    + lazymatch goal with
      | Hc : eval_nki_cond _ _ _ = Some true,
        Hb : eval_nki_stmts meta hw st (tb0 :: tbr) st_nki |- _ =>
          rewrite eval_lower_cond_nki in Hc;
          assert (Hc_t : eval_tcond (tes_env st_t) (tes_pid st_t) cond = Some true)
            by (destruct Hag as [Henv [Hpid _]];
                rewrite <- (eval_tcond_agree_except_list_local skip _ _ _ _ cond Hf_c Henv Hpid); exact Hc);
          assert (Hstep_tb :
            forall s0, In s0 then_b ->
            forall j0 ns0 j1 ka kb, lower_stmt_nki_idx pl j0 s0 = Some (ns0, j1) ->
            nki_psum_alloc_meta_okb meta ns0 = true ->
            (pol = TilePolicyExact -> tile_stmt_exact_okb s0 = true) ->
            (tile_stmt_has_unary_negb s0 = false \/ hw_neg_nan_match hw) ->
            (forall v, In v (nki_synth_vars_stmt s0) -> In v skip) ->
            (forall v, In v skip -> tile_stmt_mentions_var v s0 = false) ->
            tile_stmt_nki_meta_okb meta s0 = true ->
            tile_stmt_drain_dst_alloced_step ka s0 = Some kb ->
            forall a b c, tile_state_agree_except_list skip a c ->
            sbuf_dt_meta_ok meta ka a ->
            eval_nki_stmts meta hw a ns0 b ->
            exists c', eval_tile_stmt hw c s0 c' /\ tile_state_agree_except_list skip b c' /\ sbuf_dt_meta_ok meta kb b)
            by (intros s1 Hin1; intros; eapply IHstmt; [exact (Hdep_tb s1 Hin1) | exact Hlaws | eassumption..]);
          destruct (Hlist_ref then_b known k_tb idx (tb0 :: tbr) idx1 Htb_low Hpm_tb Hk_tb Hstep_tb Hpol_tb Hneg_tb Hm_tb Hsub_tb Hf_tb st st_nki st_t Hag Hdt0 Hb)
            as [st_t' [Htb' [Hag' Hdt']]];
          exists st_t'; split; [apply EvalIfTrue; assumption | split; [exact Hag'|]];
          intros v bm Hin Hmv;
          exact (Hdt' v bm (tile_stmts_drain_dst_alloced_mono then_b known k_tb Hk_tb v Hin) Hmv)
      end.
    + lazymatch goal with
      | Hc : eval_nki_cond _ _ _ = Some false,
        Hb : eval_nki_stmts meta hw st eb' st_nki |- _ =>
          rewrite eval_lower_cond_nki in Hc;
          assert (Hc_t : eval_tcond (tes_env st_t) (tes_pid st_t) cond = Some false)
            by (destruct Hag as [Henv [Hpid _]];
                rewrite <- (eval_tcond_agree_except_list_local skip _ _ _ _ cond Hf_c Henv Hpid); exact Hc);
          assert (Hstep_eb :
            forall s0, In s0 else_b ->
            forall j0 ns0 j1 ka kb, lower_stmt_nki_idx pl j0 s0 = Some (ns0, j1) ->
            nki_psum_alloc_meta_okb meta ns0 = true ->
            (pol = TilePolicyExact -> tile_stmt_exact_okb s0 = true) ->
            (tile_stmt_has_unary_negb s0 = false \/ hw_neg_nan_match hw) ->
            (forall v, In v (nki_synth_vars_stmt s0) -> In v skip) ->
            (forall v, In v skip -> tile_stmt_mentions_var v s0 = false) ->
            tile_stmt_nki_meta_okb meta s0 = true ->
            tile_stmt_drain_dst_alloced_step ka s0 = Some kb ->
            forall a b c, tile_state_agree_except_list skip a c ->
            sbuf_dt_meta_ok meta ka a ->
            eval_nki_stmts meta hw a ns0 b ->
            exists c', eval_tile_stmt hw c s0 c' /\ tile_state_agree_except_list skip b c' /\ sbuf_dt_meta_ok meta kb b)
            by (intros s1 Hin1; intros; eapply IHstmt; [exact (Hdep_eb s1 Hin1) | exact Hlaws | eassumption..]);
          destruct (Hlist_ref else_b known k_eb idx1 eb' idx2 Heb_low Hpm_eb Hk_eb Hstep_eb Hpol_eb Hneg_eb Hm_eb Hsub_eb Hf_eb st st_nki st_t Hag Hdt0 Hb)
            as [st_t' [Heb' [Hag' Hdt']]];
          exists st_t'; split; [apply EvalIfFalse; assumption | split; [exact Hag'|]];
          intros v bm Hin Hmv;
          exact (Hdt' v bm (tile_stmts_drain_dst_alloced_mono else_b known k_eb Hk_eb v Hin) Hmv)
      end.
  - (* TsHbmLoad *)
    destruct (is_hbm_refb src && is_tile_refb dst) eqn:Hsp; [|discriminate].
    apply Bool.andb_true_iff in Hsp as [Hsrc_hbm Hdst_tile].
    cbn [tile_stmt_nki_meta_okb] in Hmeta.
    destruct zero_pad; cbn [negb] in Hlow.
    + destruct dst as [dst_id dst_sls]. cbn in Hlow, Hmeta, Hdst_tile.
      destruct dst_id as [|tid var| |]; try discriminate.
      destruct dst_sls; [|discriminate].
      cbn in Hmeta. unfold nki_meta_dims_eqb in Hmeta.
      destruct (meta var) as [bm|] eqn:Hbm; [|discriminate].
      apply Bool.andb_true_iff in Hmeta as [Hp_eq Hf_eq].
      apply Nat.eqb_eq in Hp_eq. apply Nat.eqb_eq in Hf_eq.
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hz Hrest]; subst.
      inversion Hz; subst.
      inversion Hrest as [|? ? ? st2 ? Hld Hnil]; subst.
      inversion Hnil; subst.
      inversion Hld; subst.
      lazymatch goal with
      | Hm : meta _ = Some ?bm0,
        Hr : eval_nki_ref_read NmsHbm _ _ = Some ?gs,
        Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
          cbn in Hm, Hw; rewrite Hbm in Hm; injection Hm as <-;
          try rewrite Hp_eq in Hw; try rewrite Hf_eq in Hw;
          assert (Hr_st : eval_ref_read st src = Some gs)
            by (rewrite <- eval_lower_ref_read_nki_hbm by exact Hsrc_hbm; exact Hr);
          destruct (eval_nki_ref_write_zero_pad_equiv st tid var _ _ gs st_nki Hw)
            as [st_tile [Hw_t Heq_t]];
          apply (Hlift st_tile);
            [eapply EvalHbmLoadZeroPad; eassumption
            | apply tile_state_equiv_to_agree_except_list; exact Heq_t]
      end.
    + injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hld Hnil]; subst.
      inversion Hnil; subst. inversion Hld; subst.
      lazymatch goal with
      | Hm : meta _ = Some ?bm0,
        Hr : eval_nki_ref_read NmsHbm _ _ = Some _,
        Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
          cbn [ntr_var lower_ref_nki] in Hm;
          rewrite eval_lower_ref_read_nki_hbm in Hr by exact Hsrc_hbm;
          rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_tile;
          assert (Hw_compat : eval_ref_write st dst (Some (p_len, Nat.max 1%nat f_len)) g_src = Some st_nki)
            by (eapply eval_ref_write_dims_compat; [| | exact Hw];
                [ intro Hnil0; rewrite Hnil0 in Hmeta; unfold nki_meta_dims_eqb in Hmeta;
                  rewrite Hm in Hmeta; apply Bool.andb_true_iff in Hmeta as [Hp Hf];
                  apply Nat.eqb_eq in Hp, Hf; auto
                | intro Hlen1; destruct (tr_slices dst) as [|? [|? ?]]; cbn in Hlen1; try lia;
                  rewrite Hm in Hmeta; apply Nat.eqb_eq in Hmeta; exact Hmeta ]);
          apply (Hlift st_nki);
            [eapply EvalHbmLoadNoPad; eassumption | apply tile_state_agree_except_list_refl]
      end.
  - (* TsHbmStore *)
    destruct (is_hbm_refb dst && is_tile_refb src) eqn:Hsp; [|discriminate].
    apply Bool.andb_true_iff in Hsp as [Hdst_hbm Hsrc_tile].
    cbn [tile_stmt_nki_meta_okb] in Hmeta.
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hst Hnil]; subst.
    inversion Hnil; subst. inversion Hst; subst.
    lazymatch goal with
    | Hm : meta _ = Some ?bm0,
      Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
      Hw : eval_nki_ref_write NmsHbm _ _ _ _ = Some _ |- _ =>
        cbn [ntr_var lower_ref_nki] in Hm;
        rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_tile;
        rewrite eval_lower_ref_write_nki_hbm in Hw by exact Hdst_hbm;
        assert (Hw_compat : eval_ref_write st dst (Some (p_len, Nat.max 1%nat f_len)) g_src = Some st_nki)
          by (eapply eval_ref_write_dims_compat; [| | exact Hw];
              [ intro Hnil0; rewrite Hnil0 in Hmeta; unfold nki_meta_dims_eqb in Hmeta;
                rewrite Hm in Hmeta; apply Bool.andb_true_iff in Hmeta as [Hp Hf];
                apply Nat.eqb_eq in Hp, Hf; auto
              | intro Hlen1; destruct (tr_slices dst) as [|? [|? ?]]; cbn in Hlen1; try lia;
                rewrite Hm in Hmeta; apply Nat.eqb_eq in Hmeta; exact Hmeta ]);
        apply (Hlift st_nki);
          [eapply EvalHbmStore; eassumption | apply tile_state_agree_except_list_refl]
    end.
  - (* TsContraction *)
    destruct (is_tile_refb lhs && is_tile_refb rhs) eqn:Hsp; [|discriminate].
    apply Bool.andb_true_iff in Hsp as [Hlhs_t Hrhs_t].
    cbn [negb] in Hlow.
    destruct acc_ref as [acc_id acc_sls].
    destruct acc_id as [| |ab p|]; try discriminate.
    destruct acc_sls; [|discriminate].
    cbn [tile_stmt_nki_meta_okb tr_id tile_buf_ref_name] in Hmeta.
    unfold nki_meta_dims_eqb in Hmeta.
    apply Bool.andb_true_iff in Hmeta as [Hm_acc Hm_lhs].
    destruct (meta p) as [bm_a|] eqn:Hba; [|discriminate].
    apply Bool.andb_true_iff in Hm_acc as [Hm_eq Hn_eq].
    apply Nat.eqb_eq in Hm_eq. apply Nat.eqb_eq in Hn_eq.
    destruct (meta (tile_buf_ref_name (tr_id lhs))) as [bm_l|] eqn:Hbl; [|discriminate].
    apply Bool.andb_true_iff in Hm_lhs as [Hk_eq Hdt_eq].
    apply Nat.eqb_eq in Hk_eq. apply tile_dtype_eqb_eq in Hdt_eq.
    assert (Hacc_rd : eval_ref_read st (mk_tile_ref (TbrAccum ab p) []) = Some (tes_psum st p))
      by reflexivity.
    assert (Hacc_wr : forall g_out st',
      eval_nki_ref_write NmsPsum st (nki_var_ref p) (Some (m, n)) g_out = Some st' ->
      eval_ref_write st (mk_tile_ref (TbrAccum ab p) []) (Some (m, n)) g_out = Some st').
    { intros g_out st' Hw. unfold eval_nki_ref_write, eval_ref_write in *. cbn in *. exact Hw. }
    destruct acc as [| |ki]; injection Hlow as <- <-;
      inversion Hev as [|? ? ? st1 ? Hmm Hnil]; subst;
      inversion Hnil; subst; inversion Hmm; subst;
      lazymatch goal with
      | Hma : meta p = Some _,
        Hml : meta (ntr_var (lower_ref_nki lhs)) = Some _,
        Hrl : eval_nki_ref_read NmsSbuf st (lower_ref_nki lhs) = Some _,
        Hrr : eval_nki_ref_read NmsSbuf st (lower_ref_nki rhs) = Some _,
        Hmt : thw_matmul _ _ _ _ _ _ _ _ _ _ = Some _,
        Hwr : eval_nki_ref_write NmsPsum _ _ _ _ = Some _ |- _ =>
          cbn [ntr_var lower_ref_nki] in Hml;
          rewrite Hba in Hma; injection Hma as <-;
          rewrite Hbl in Hml; injection Hml as <-;
          try rewrite Hm_eq in Hmt, Hwr; try rewrite Hk_eq in Hmt, Hwr;
          try rewrite Hn_eq in Hmt, Hwr; try rewrite Hdt_eq in Hmt, Hwr;
          rewrite eval_lower_ref_read_nki_sbuf in Hrl by exact Hlhs_t;
          rewrite eval_lower_ref_read_nki_sbuf in Hrr by exact Hrhs_t;
          apply Hacc_wr in Hwr;
          apply (Hlift st_nki);
            [ eapply EvalContraction;
                [ try reflexivity;
                  lazymatch goal with
                  | Henv : tes_env st ki = Some ?z |- _ => cbn; rewrite Henv; reflexivity
                  end
                | exact Hrl | exact Hrr | exact Hacc_rd | exact Hmt | exact Hwr ]
            | apply tile_state_agree_except_list_refl ]
      end.
  - (* TsAccumDrain *)
    destruct (is_tile_refb dst) eqn:Hdst_t; [|discriminate].
    cbn [negb] in Hlow.
    cbn [tile_stmt_nki_meta_okb] in Hmeta.
    apply Bool.andb_true_iff in Hmeta as [Hm_acc Hm_dst].
    unfold nki_meta_dims_eqb in Hm_acc.
    destruct (meta acc_name) as [bm_p|] eqn:Hbp; [|discriminate].
    apply Bool.andb_true_iff in Hm_acc as [Hm_eq Hn_eq].
    apply Nat.eqb_eq in Hm_eq. apply Nat.eqb_eq in Hn_eq.
    cbn [tile_stmt_drain_dst_alloced_step] in Hdr.
    destruct (existsb (String.eqb (tile_buf_ref_name (tr_id dst))) known) eqn:Hdin; [|discriminate].
    apply existsb_exists in Hdin as [v_in [Hv_in Hv_eq]].
    apply String.eqb_eq in Hv_eq. subst v_in.
    destruct scale_opt as [sc|].
    + destruct use_se; [discriminate|].
      destruct (nki_scalar_space_okb sc) eqn:Hsc_sp; [|discriminate].
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hdr_ev Hnil]; subst.
      inversion Hnil; subst. inversion Hdr_ev; subst.
      lazymatch goal with
      | Hm : meta acc_name = Some _,
        Hmd : meta (ntr_var (lower_ref_nki dst)) = Some ?bm_d,
        Hsc : eval_nki_scalar _ _ _ = Some _,
        Hpw : grid_pointwise_ok _ _ _,
        Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
          rewrite Hbp in Hm; injection Hm as <-;
          cbn [ntr_var lower_ref_nki] in Hmd;
          pose proof (Hdt0 (tile_buf_ref_name (tr_id dst)) bm_d Hv_in Hmd) as Hdst_dt;
          change (tile_buf_ref_name (tr_id dst)) with (tile_ref_name dst) in Hdst_dt;
          rewrite <- Hdst_dt in Hpw;
          try rewrite Hm_eq in Hpw, Hw; try rewrite Hn_eq in Hpw, Hw;
          rewrite eval_lower_scalar_nki in Hsc by exact Hsc_sp;
          rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
          apply (Hlift st_nki);
            [eapply EvalAccumDrainScaled; eassumption | apply tile_state_agree_except_list_refl]
      end.
    + injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hdr_ev Hnil]; subst.
      inversion Hnil; subst. inversion Hdr_ev; subst.
      lazymatch goal with
      | Hm : meta acc_name = Some _,
        Hmd : meta (ntr_var (lower_ref_nki dst)) = Some ?bm_d,
        Hpw : grid_pointwise_ok _ _ _,
        Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
          rewrite Hbp in Hm; injection Hm as <-;
          cbn [ntr_var lower_ref_nki] in Hmd;
          pose proof (Hdt0 (tile_buf_ref_name (tr_id dst)) bm_d Hv_in Hmd) as Hdst_dt;
          change (tile_buf_ref_name (tr_id dst)) with (tile_ref_name dst) in Hdst_dt;
          rewrite <- Hdst_dt in Hpw;
          try rewrite Hm_eq in Hpw, Hw; try rewrite Hn_eq in Hpw, Hw;
          rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
          apply (Hlift st_nki);
            [eapply EvalAccumDrainNoScale; eassumption | apply tile_state_agree_except_list_refl]
      end.
  - (* TsTranspose *)
    set (dim_lim := if bit_exact then 32%nat else 128%nat) in Hlow.
    destruct (is_tile_refb dst && is_tile_refb src &&
              (0 <? rows)%nat && (0 <? cols)%nat &&
              (rows <=? dim_lim)%nat && (cols <=? dim_lim)%nat) eqn:Hsp; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hsp.
    destruct Hsp as [[[[[Hdst_t Hsrc_t] _] _] _] _].
    cbn [tile_stmt_nki_meta_okb] in Hmeta.
    repeat rewrite Bool.andb_true_iff in Hmeta.
    destruct Hmeta as [[[[[_ _] _] _] Hsrc_meta] _].
    assert (Hbs_dt : exists bm_s, meta (tile_buf_ref_name (tr_id src)) = Some bm_s /\ nbm_dt bm_s = dt).
    { unfold nki_meta_ref_dims_okb in Hsrc_meta.
      destruct (meta (tile_buf_ref_name (tr_id src))) as [bm_s|] eqn:Hbs; [|discriminate].
      repeat rewrite Bool.andb_true_iff in Hsrc_meta.
      destruct Hsrc_meta as [[[Hdt_eq _] _] _].
      apply tile_dtype_eqb_eq in Hdt_eq. exists bm_s; auto. }
    destruct Hbs_dt as [bm_s [Hbs Hdt_eq]].
    injection Hlow as <- <-.
    cbn [nki_psum_alloc_meta_okb forallb nki_psum_alloc_meta_okb_stmt] in Hpm.
    rewrite !Bool.andb_true_r in Hpm.
    unfold nki_meta_dims_eqb in Hpm.
    destruct (meta (nki_transpose_site_name idx)) as [bm_pt0|] eqn:Hpt; [|discriminate].
    apply Bool.andb_true_iff in Hpm as [Hpt_c Hpt_r].
    apply Nat.eqb_eq in Hpt_c. apply Nat.eqb_eq in Hpt_r.
    inversion Hev as [|? ? ? st1 ? Hpa Hrest]; subst.
    inversion Hpa; subst.
    inversion Hrest as [|? ? ? st2 ? Htr Hnil]; subst.
    inversion Hnil; subst. inversion Htr; subst.
    lazymatch goal with
    | Hmp : meta (nki_transpose_site_name idx) = Some _,
      Hms : meta (ntr_var (lower_ref_nki src)) = Some _,
      Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
      Ht : thw_transpose _ _ _ _ _ _ = Some _,
      Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
        rewrite Hpt in Hmp; injection Hmp as <-;
        cbn in Hms; rewrite Hbs in Hms; injection Hms as <-;
        try rewrite Hpt_c in Ht, Hw; try rewrite Hpt_r in Ht, Hw;
        try rewrite Hdt_eq in Ht, Hw; rewrite Bool.negb_involutive in Ht;
        rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
        rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
        apply (Hlift st_nki);
          [eapply EvalTranspose; eassumption | apply tile_state_agree_except_list_refl]
    end.
  - (* TsRowReduce *)
    destruct (is_tile_refb dst && is_tile_refb src && Nat.eqb axis 1%nat && Nat.ltb 0%nat f)
      eqn:Hok; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hok.
    destruct Hok as [[[Hdst_t Hsrc_t] Hax] Hfpos].
    apply Nat.eqb_eq in Hax. subst axis.
    cbn [tile_stmt_nki_meta_okb] in Hmeta.
    destruct (Nat.eqb f 1%nat) eqn:Hf1.
    + apply Nat.eqb_eq in Hf1. subst f.
      apply Bool.andb_true_iff in Hmeta as [Hm_d Hsame_dt].
      unfold nki_meta_dims_eqb in Hm_d.
      destruct (meta (tile_buf_ref_name (tr_id dst))) as [bm_d|] eqn:Hbd; [|discriminate].
      apply Bool.andb_true_iff in Hm_d as [Hp_eq H1_eq].
      apply Nat.eqb_eq in Hp_eq. apply Nat.eqb_eq in H1_eq.
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hcp Hnil]; subst.
      inversion Hnil; subst. inversion Hcp; subst.
      * lazymatch goal with
        | Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
          Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
            unfold nki_meta_dims in Hw; cbn [ntr_var lower_ref_nki] in Hw;
            rewrite Hbd in Hw; cbn [option_map] in Hw;
            try rewrite Hp_eq in Hw; try rewrite H1_eq in Hw;
            rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
            rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
            apply (Hlift st_nki); [|apply tile_state_agree_except_list_refl];
            eapply EvalRowReduceAxis1; [exact Hr | | exact Hw];
            intros r c Hr0 Hc0; assert (Hc_eq : c = 0%nat) by lia; subst c; reflexivity
        end.
      * lazymatch goal with
        | Hms : meta (ntr_var (lower_ref_nki src)) = Some _,
          Hmd : meta (ntr_var (lower_ref_nki dst)) = Some _,
          Hdf : tile_dtype_eqb _ _ = false |- _ =>
            cbn in Hms, Hmd; unfold nki_meta_same_dt_okb in Hsame_dt;
            rewrite Hms, Hmd in Hsame_dt; rewrite Hdf in Hsame_dt; discriminate
        end.
    + unfold nki_meta_dims_eqb in Hmeta.
      destruct (meta (tile_buf_ref_name (tr_id src))) as [bm_s|] eqn:Hbs; [|discriminate].
      apply Bool.andb_true_iff in Hmeta as [Hp_eq Hf_eq].
      apply Nat.eqb_eq in Hp_eq. apply Nat.eqb_eq in Hf_eq.
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hrd Hnil]; subst.
      inversion Hnil; subst. inversion Hrd; subst.
      lazymatch goal with
      | Hred : nki_alu_to_red _ = Some _,
        Hm : meta _ = Some _,
        Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
        Hpw : grid_pointwise_ok _ _ _,
        Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
          rewrite nki_alu_to_red_red_nki in Hred; injection Hred as <-;
          cbn in Hm; rewrite Hbs in Hm; injection Hm as <-;
          try rewrite Hp_eq in Hpw, Hw; try rewrite Hf_eq in Hpw, Hw;
          rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
          rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
          apply (Hlift st_nki);
            [eapply EvalRowReduceAxis1; eassumption | apply tile_state_agree_except_list_refl]
      end.
  - (* TsBroadcastRow *)
    destruct (Nat.eqb p 128%nat) eqn:Hp128; [|discriminate].
    apply Nat.eqb_eq in Hp128. subst p.
    cbn [negb] in Hlow.
    destruct dst as [did dsls], src as [sid ssls].
    destruct did as [|dtid dv| |], dsls; try discriminate.
    destruct sid as [|stid sv| |], ssls; try discriminate.
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hbc Hnil]; subst.
    inversion Hnil; subst. inversion Hbc; subst.
    lazymatch goal with
    | Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
        assert (Hrd : eval_ref_read st (mk_tile_ref (TbrTile stid sv) []) = Some (tes_sbuf st sv))
          by reflexivity;
        assert (Hwr : eval_ref_write st (mk_tile_ref (TbrTile dtid dv) [])
                        (Some (128%nat, f)) (thw_bcast_row hw 128%nat f (tes_sbuf st sv)) = Some st_nki)
          by exact Hw;
        apply (Hlift st_nki);
          [eapply EvalBroadcastRow; [exact Hrd | exact Hwr] | apply tile_state_agree_except_list_refl]
    end.
  - (* TsElemBinary *)
    destruct (is_tile_refb dst && is_tile_refb lhs && is_tile_refb rhs) eqn:Hsp; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hsp.
    destruct Hsp as [[Hdst_t Hlhs_t] Hrhs_t].
    cbn [negb] in Hlow.
    destruct (alu_nki bop) as [op|] eqn:Hop; [|discriminate].
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hbin Hnil]; subst.
    inversion Hnil; subst. inversion Hbin; subst.
    cbn [tile_stmt_nki_meta_okb] in Hmeta. apply opt_dims_eqb_eq in Hmeta.
    lazymatch goal with
    | Hrl : eval_nki_ref_read NmsSbuf st (lower_ref_nki lhs) = Some _,
      Hrr : eval_nki_ref_read NmsSbuf st (lower_ref_nki rhs) = Some _,
      Hpw : grid_pointwise_ok _ _ _,
      Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
        cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
        rewrite (nki_alu_to_tile_alu_nki bop op Hop) in Hpw;
        rewrite eval_lower_ref_read_nki_sbuf in Hrl by exact Hlhs_t;
        rewrite eval_lower_ref_read_nki_sbuf in Hrr by exact Hrhs_t;
        rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
        apply (Hlift st_nki);
          [eapply EvalElemBinary; eassumption | apply tile_state_agree_except_list_refl]
    end.
  - (* TsElemScalar *)
    destruct (is_tile_refb dst && is_tile_refb src && nki_scalar_space_okb c0) eqn:Hsp;
      [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hsp.
    destruct Hsp as [[Hdst_t Hsrc_t] Hc0_sp].
    cbn [negb] in Hlow.
    cbn [tile_stmt_nki_meta_okb] in Hmeta. apply opt_dims_eqb_eq in Hmeta.
    assert (Hts_branch :
      (match alu_nki op0 with
       | None => None
       | Some a0 =>
           match op1_opt with
           | None =>
               Some ([NsTensorScalar (lower_ref_nki dst) (lower_ref_nki src)
                        a0 (lower_scalar_nki c0) None use_se], idx)
           | Some (op1, c1) =>
               if negb (nki_scalar_space_okb c1) then None
               else
                 match alu_nki op1 with
                 | Some a1 =>
                     Some ([NsTensorScalar (lower_ref_nki dst) (lower_ref_nki src)
                              a0 (lower_scalar_nki c0) (Some (a1, lower_scalar_nki c1)) use_se], idx)
                 | None => None
                 end
           end
       end) = Some (ns, idx') ->
      exists st_t',
        eval_tile_stmt hw st_t (TsElemScalar dst src op0 c0 op1_opt use_se dims_opt) st_t' /\
        tile_state_agree_except_list skip st_nki st_t' /\
        sbuf_dt_meta_ok meta known' st_nki).
    { intro Hn.
      destruct (alu_nki op0) as [a0|] eqn:Ha0; [|discriminate].
      destruct op1_opt as [[op1 c1]|].
      - destruct (nki_scalar_space_okb c1) eqn:Hc1_sp; [|discriminate].
        destruct (alu_nki op1) as [a1|] eqn:Ha1; [|discriminate].
        injection Hn as <- <-.
        inversion Hev as [|? ? ? st1 ? Hsc Hnil]; subst.
        inversion Hnil; subst. inversion Hsc; subst.
        lazymatch goal with
        | Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
          Hs0 : eval_nki_scalar_row _ _ (lower_scalar_nki c0) = Some _,
          Hs1 : eval_nki_scalar_row _ _ (lower_scalar_nki c1) = Some _,
          Hpw : grid_pointwise_ok _ _ _,
          Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
            cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
            rewrite (nki_alu_to_tile_alu_nki op0 a0 Ha0), (nki_alu_to_tile_alu_nki op1 a1 Ha1) in Hpw;
            rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
            rewrite eval_lower_scalar_row_nki in Hs0 by exact Hc0_sp;
            rewrite eval_lower_scalar_row_nki in Hs1 by exact Hc1_sp;
            rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
            apply (Hlift st_nki);
              [eapply EvalElemScalar2; eassumption | apply tile_state_agree_except_list_refl]
        end.
      - injection Hn as <- <-.
        inversion Hev as [|? ? ? st1 ? Hsc Hnil]; subst.
        inversion Hnil; subst. inversion Hsc; subst.
        lazymatch goal with
        | Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
          Hs0 : eval_nki_scalar_row _ _ (lower_scalar_nki c0) = Some _,
          Hpw : grid_pointwise_ok _ _ _,
          Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
            cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
            rewrite (nki_alu_to_tile_alu_nki op0 a0 Ha0) in Hpw;
            rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
            rewrite eval_lower_scalar_row_nki in Hs0 by exact Hc0_sp;
            rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
            apply (Hlift st_nki);
              [eapply EvalElemScalar1; eassumption | apply tile_state_agree_except_list_refl]
        end. }
    assert (Hact_branch :
      op0 = TileBinMul -> op1_opt = None ->
      (match c0 with TscRef _ => False | _ => True end) ->
      ns = [NsActivation (lower_ref_nki dst) (lower_ref_nki src)
              NkiActCopy (Some (lower_scalar_nki c0))] ->
      exists st_t',
        eval_tile_stmt hw st_t (TsElemScalar dst src op0 c0 op1_opt use_se dims_opt) st_t' /\
        tile_state_agree_except_list skip st_nki st_t' /\
        sbuf_dt_meta_ok meta known' st_nki).
    { intros -> -> Hnotref ->.
      inversion Hev as [|? ? ? st1 ? Hact Hnil]; subst.
      inversion Hnil; subst. inversion Hact; subst.
      lazymatch goal with
      | Hr : eval_nki_ref_read NmsSbuf _ _ = Some ?gs,
        Hso : eval_nki_scalar_row_opt _ _ _ = Some _,
        Hpw0 : grid_pointwise_ok _ _ ?go,
        Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
          cbn [ntr_var lower_ref_nki] in Hpw0, Hw; try rewrite <- Hmeta in Hpw0, Hw;
          cbn [eval_nki_scalar_row_opt] in Hso;
          destruct (eval_nki_scalar_row hw st (lower_scalar_nki c0)) as [sc_row|] eqn:Hv; [|discriminate];
          injection Hso as <-;
          rewrite eval_lower_scalar_row_nki in Hv by exact Hc0_sp;
          rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
          rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
          assert (Hpw : grid_pointwise_ok (nki_meta_dims meta (tile_buf_ref_name (tr_id dst)))
                          (fun r c => thw_bin_op hw TileBinMul (gs r c) (sc_row r)) go)
            by (destruct (nki_meta_dims meta (tile_buf_ref_name (tr_id dst))) as [[p f]|];
                [intros r c Hr0 Hc0; rewrite <- (nhl_act_copy_scale pol hw Hlaws); exact (Hpw0 r c Hr0 Hc0)
                | intros r c; rewrite <- (nhl_act_copy_scale pol hw Hlaws); exact (Hpw0 r c)]);
          apply (Hlift st_nki);
            [eapply EvalElemScalar1; [exact Hr | exact Hv | exact Hpw | exact Hw]
            | apply tile_state_agree_except_list_refl]
      end. }
    destruct op0; try (apply Hts_branch; exact Hlow).
    destruct op1_opt; try (apply Hts_branch; exact Hlow).
    destruct use_se; try (apply Hts_branch; exact Hlow).
    destruct c0; try (apply Hts_branch; exact Hlow);
      injection Hlow as <- <-; apply Hact_branch; try exact I; reflexivity.
  - (* TsFillScalar *)
    destruct (is_tile_refb dst) eqn:Hdst_t; [|discriminate].
    cbn [negb] in Hlow.
    assert (Hnotref : match c0 with TscRef _ => False | _ => True end).
    { destruct c0; try exact I; discriminate. }
    assert (Hmemset :
      ns = [NsMemset (lower_ref_nki dst) (lower_scalar_nki c0)] ->
      opt_dims_eqb dims_opt (nki_meta_dims meta (tile_buf_ref_name (tr_id dst))) = true ->
      exists st_t',
        eval_tile_stmt hw st_t (TsFillScalar dst c0 dims_opt) st_t' /\
        tile_state_agree_except_list skip st_nki st_t' /\
        sbuf_dt_meta_ok meta known' st_nki).
    { intros -> Hmd. apply opt_dims_eqb_eq in Hmd.
      inversion Hev as [|? ? ? st1 ? Hms Hnil]; subst.
      inversion Hnil; subst. inversion Hms; subst.
      cbn [ntr_var lower_ref_nki] in *. try rewrite <- Hmd in *.
      rewrite eval_lower_scalar_nki in * by (destruct c0; try contradiction; reflexivity).
      rewrite eval_lower_ref_write_nki_sbuf in * by exact Hdst_t.
      apply (Hlift st_nki);
        [eapply EvalFillScalar; eassumption | apply tile_state_agree_except_list_refl]. }
    destruct c0; try contradiction;
      destruct dst as [did dsls]; destruct did as [|tid var| |]; try discriminate;
      destruct dsls as [|sl0 slr], dims_opt as [[p f]|];
      try (injection Hlow as <- <-; apply Hmemset; [reflexivity | exact Hmeta]).
    all:
      match goal with
      | |- context [TsFillScalar (mk_tile_ref (TbrTile ?tid ?var) []) ?sc None] =>
          destruct (tile_scalar_is_zero sc) eqn:Hz;
          [ injection Hlow as <- <-;
            inversion Hev as [|? ? ? st1 ? Hs1 Hr1]; subst;
            inversion Hr1; subst; inversion Hs1; subst;
            assert (Hev0 : eval_tile_scalar hw st sc = Some 0%Z)
              by (apply (eval_tile_scalar_is_zero pol hw st sc Hlaws Hz));
            eassert (Hw0 : eval_ref_write st (mk_tile_ref (TbrTile tid var) []) None (fun _ _ => 0%Z) = Some _)
              by reflexivity;
            eapply Hlift;
              [eapply EvalFillScalar; [exact Hev0 | exact Hw0]
              | apply tile_state_equiv_to_agree_except_list;
                repeat split; try (intros; reflexivity);
                intros nm i j; unfold sbuf_set, grid_map_set; cbn;
                destruct (String.eqb_spec nm var); reflexivity]
          | injection Hlow as <- <-;
            apply Hmemset; [reflexivity | cbn [tile_stmt_nki_meta_okb] in Hmeta; rewrite Hz in Hmeta; exact Hmeta] ]
      end.
  - (* TsElemLut *)
    destruct (is_tile_refb dst && is_tile_refb src &&
              match scale_opt with Some sc => nki_scalar_space_okb sc | None => true end)
      eqn:Hsp; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hsp.
    destruct Hsp as [[Hdst_t Hsrc_t] Hsc_sp].
    cbn [negb] in Hlow.
    cbn [tile_stmt_nki_meta_okb] in Hmeta.
    apply Bool.andb_true_iff in Hmeta as [Hmeta _].
    apply opt_dims_eqb_eq in Hmeta.
    assert (Hact_lut :
      ns = [NsActivation (lower_ref_nki dst) (lower_ref_nki src)
              (lut_act_nki lop) (option_map lower_scalar_nki scale_opt)] ->
      exists st_t',
        eval_tile_stmt hw st_t (TsElemLut dst src lop scale_opt domain_opt use_ve_recip dims_opt) st_t' /\
        tile_state_agree_except_list skip st_nki st_t' /\
        sbuf_dt_meta_ok meta known' st_nki).
    { intros ->.
      inversion Hev as [|? ? ? st1 ? Hlut Hnil]; subst.
      inversion Hnil; subst. inversion Hlut; subst.
      lazymatch goal with
      | Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
        Hso : eval_nki_scalar_row_opt _ _ _ = Some _,
        Hpw : grid_pointwise_ok _ _ _,
        Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
          cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
          rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
          rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
          rewrite eval_lower_scalar_row_opt_nki in Hso by exact Hsc_sp;
          assert (Hpol_b : pol = TilePolicyBounded)
            by (destruct pol; [exfalso; specialize (Hpol eq_refl); discriminate | reflexivity]);
          apply (Hlift st_nki); [|apply tile_state_agree_except_list_refl];
          eapply EvalElemLut; [exact Hr | exact Hso | | exact Hw];
          lazymatch goal with | |- grid_pointwise_ok ?d _ _ => destruct d as [[p f]|] end;
            [intros r c Hr0 Hc0; rewrite <- (nhl_lut_act pol hw Hlaws Hpol_b); apply Hpw; assumption
            | intros r c; rewrite <- (nhl_lut_act pol hw Hlaws Hpol_b); apply Hpw]
      end. }
    destruct lop, scale_opt as [sc|]; injection Hlow as <- <-;
      try (apply Hact_lut; reflexivity).
    inversion Hev as [|? ? ? st1 ? Hrec Hnil]; subst.
    inversion Hnil; subst. inversion Hrec; subst.
    cbn [ntr_var lower_ref_nki] in *. try rewrite <- Hmeta in *.
    rewrite eval_lower_ref_read_nki_sbuf in * by exact Hsrc_t.
    rewrite eval_lower_ref_write_nki_sbuf in * by exact Hdst_t.
    apply (Hlift st_nki); [|apply tile_state_agree_except_list_refl].
    eapply EvalElemLut; [eassumption | reflexivity | eassumption | eassumption].
  - (* TsElemUnaryExact *)
    destruct (is_tile_refb dst && is_tile_refb src) eqn:Hsp; [|discriminate].
    apply Bool.andb_true_iff in Hsp as [Hdst_t Hsrc_t].
    cbn [negb] in Hlow.
    cbn [tile_stmt_nki_meta_okb] in Hmeta.
    destruct uop.
    + (* TileUnaryNeg *)
      clear IHstmt.
      apply opt_dims_eqb_eq in Hmeta.
      assert (Hneg_nan_r : hw_neg_nan_match hw)
        by (destruct Hneg_nan as [Hn|Hn]; [cbn in Hn; discriminate | exact Hn]).
      clear Hneg_nan.
      destruct use_se; injection Hlow as <- <-;
        inversion Hev as [|? ? ? st1 ? Hu Hnil]; subst;
        inversion Hnil; subst; inversion Hu; subst.
      * lazymatch goal with
        | Hr : eval_nki_ref_read NmsSbuf _ _ = Some ?gs,
          Hso : eval_nki_scalar_row_opt _ _ _ = Some _,
          Hpw : grid_pointwise_ok _ _ _,
          Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
            cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
            rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
            rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
            cbn [eval_nki_scalar_row_opt eval_nki_scalar_row eval_nki_scalar] in Hso;
            destruct (thw_eval_int hw (-1)%Z) as [neg1|] eqn:Hneg; [|discriminate];
            injection Hso as <-;
            apply (Hlift st_nki); [|apply tile_state_agree_except_list_refl];
            eapply EvalElemUnaryExact; [exact Hr | | exact Hw];
            lazymatch goal with | |- grid_pointwise_ok ?d _ _ => destruct d as [[p f]|] end;
              [intros r c Hr0 Hc0;
               destruct (fp32_non_nanb (gs r c)) eqn:Hnn;
                 [rewrite <- (nhl_uop_neg pol hw Hlaws neg1 _ Hneg Hnn), <- (nhl_act_copy_scale pol hw Hlaws)
                 | rewrite <- (Hneg_nan_r neg1 _ Hneg Hnn), <- (nhl_act_copy_scale pol hw Hlaws)];
               exact (Hpw r c Hr0 Hc0)
              | intros r c;
                destruct (fp32_non_nanb (gs r c)) eqn:Hnn;
                  [rewrite <- (nhl_uop_neg pol hw Hlaws neg1 _ Hneg Hnn), <- (nhl_act_copy_scale pol hw Hlaws)
                  | rewrite <- (Hneg_nan_r neg1 _ Hneg Hnn), <- (nhl_act_copy_scale pol hw Hlaws)];
                exact (Hpw r c)]
        end.
      * lazymatch goal with
        | Hr : eval_nki_ref_read NmsSbuf _ _ = Some ?gs,
          Hs0 : eval_nki_scalar_row _ _ _ = Some _,
          Hpw : grid_pointwise_ok _ _ _,
          Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
            cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
            rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
            rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
            cbn [eval_nki_scalar_row eval_nki_scalar] in Hs0;
            destruct (thw_eval_int hw (-1)%Z) as [neg1|] eqn:Hneg; [|discriminate];
            injection Hs0 as <-;
            apply (Hlift st_nki); [|apply tile_state_agree_except_list_refl];
            eapply EvalElemUnaryExact; [exact Hr | | exact Hw];
            lazymatch goal with | |- grid_pointwise_ok ?d _ _ => destruct d as [[p f]|] end;
              [intros r c Hr0 Hc0;
               destruct (fp32_non_nanb (gs r c)) eqn:Hnn;
                 [rewrite <- (nhl_uop_neg pol hw Hlaws neg1 _ Hneg Hnn)
                 | rewrite <- (Hneg_nan_r neg1 _ Hneg Hnn)];
               exact (Hpw r c Hr0 Hc0)
              | intros r c;
                destruct (fp32_non_nanb (gs r c)) eqn:Hnn;
                  [rewrite <- (nhl_uop_neg pol hw Hlaws neg1 _ Hneg Hnn)
                  | rewrite <- (Hneg_nan_r neg1 _ Hneg Hnn)];
                exact (Hpw r c)]
        end.
    + (* TileUnaryAbs *) discriminate.
    + (* TileUnarySqrt *)
      apply opt_dims_eqb_eq in Hmeta.
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hu Hnil]; subst.
      inversion Hnil; subst. inversion Hu; subst.
      lazymatch goal with
      | Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
        Hso : eval_nki_scalar_row_opt _ _ _ = Some _,
        Hpw : grid_pointwise_ok _ _ _,
        Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
          cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
          cbn [eval_nki_scalar_row_opt] in Hso; injection Hso as <-;
          rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
          rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
          apply (Hlift st_nki); [|apply tile_state_agree_except_list_refl];
          eapply EvalElemUnaryExact; [exact Hr | | exact Hw];
          lazymatch goal with | |- grid_pointwise_ok ?d _ _ => destruct d as [[p f]|] end;
            [intros r c Hr0 Hc0; rewrite <- (nhl_act_sqrt pol hw Hlaws); exact (Hpw r c Hr0 Hc0)
            | intros r c; rewrite <- (nhl_act_sqrt pol hw Hlaws); exact (Hpw r c)]
      end.
    + (* TileUnarySquare *)
      apply opt_dims_eqb_eq in Hmeta.
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hu Hnil]; subst.
      inversion Hnil; subst. inversion Hu; subst.
      lazymatch goal with
      | Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
        Hso : eval_nki_scalar_row_opt _ _ _ = Some _,
        Hpw : grid_pointwise_ok _ _ _,
        Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
          cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
          cbn [eval_nki_scalar_row_opt] in Hso; injection Hso as <-;
          rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
          rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
          apply (Hlift st_nki); [|apply tile_state_agree_except_list_refl];
          eapply EvalElemUnaryExact; [exact Hr | | exact Hw];
          lazymatch goal with | |- grid_pointwise_ok ?d _ _ => destruct d as [[p f]|] end;
            [intros r c Hr0 Hc0; rewrite <- (nhl_act_square pol hw Hlaws); exact (Hpw r c Hr0 Hc0)
            | intros r c; rewrite <- (nhl_act_square pol hw Hlaws); exact (Hpw r c)]
      end.
    + (* TileUnaryCopy *)
      apply Bool.andb_true_iff in Hmeta as [Hm_dims Hsame_dt].
      apply opt_dims_eqb_eq in Hm_dims.
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hcp Hnil]; subst.
      inversion Hnil; subst. inversion Hcp; subst.
      * lazymatch goal with
        | Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
          Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
            cbn [ntr_var lower_ref_nki] in Hw; try rewrite <- Hm_dims in Hw;
            rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
            rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
            apply (Hlift st_nki); [|apply tile_state_agree_except_list_refl];
            eapply EvalElemUnaryExact; [exact Hr | | exact Hw];
            lazymatch goal with | |- grid_pointwise_ok ?d _ _ => destruct d as [[p f]|] end;
              [intros r c _ _; apply (nhl_uop_copy pol hw Hlaws)
              | intros r c; apply (nhl_uop_copy pol hw Hlaws)]
        end.
      * lazymatch goal with
        | Hms : meta (ntr_var (lower_ref_nki src)) = Some _,
          Hmd : meta (ntr_var (lower_ref_nki dst)) = Some _,
          Hdf : tile_dtype_eqb _ _ = false |- _ =>
            cbn in Hms, Hmd; unfold nki_meta_same_dt_okb in Hsame_dt;
            rewrite Hms, Hmd in Hsame_dt; rewrite Hdf in Hsame_dt; discriminate
        end.
    + (* TileUnaryCast dt *)
      destruct (meta (tile_buf_ref_name (tr_id src))) as [bs|] eqn:Hbs; [|discriminate].
      destruct (meta (tile_buf_ref_name (tr_id dst))) as [bd|] eqn:Hbd; [|discriminate].
      repeat rewrite Bool.andb_true_iff in Hmeta.
      destruct Hmeta as [[Hdiff Hdt_eq] Hdims_eq].
      apply Bool.negb_true_iff in Hdiff.
      apply tile_dtype_eqb_eq in Hdt_eq.
      apply opt_dims_eqb_eq in Hdims_eq.
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hcp Hnil]; subst.
      inversion Hnil; subst. inversion Hcp; subst.
      * lazymatch goal with
        | Hsame : match meta (ntr_var (lower_ref_nki src)) with _ => _ end |- _ =>
            cbn in Hsame; rewrite Hbs, Hbd in Hsame; congruence
        end.
      * lazymatch goal with
        | Hms : meta (ntr_var (lower_ref_nki src)) = Some _,
          Hmd : meta (ntr_var (lower_ref_nki dst)) = Some _,
          Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
          Hpw : grid_pointwise_ok _ _ _,
          Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
            cbn in Hms, Hmd; rewrite Hbs in Hms; rewrite Hbd in Hmd;
            injection Hms as <-; injection Hmd as <-;
            try rewrite <- Hdims_eq in Hpw, Hw; try rewrite Hdt_eq in Hpw;
            rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
            rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
            apply (Hlift st_nki);
              [eapply EvalElemUnaryExact; eassumption | apply tile_state_agree_except_list_refl]
        end.
  - (* TsActReduce *)
    destruct (is_tile_refb dst && is_tile_refb src && is_tile_refb red_dst &&
              match bias_opt with Some b => is_tile_refb b | None => true end)
      eqn:Hsp; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hsp.
    destruct Hsp as [[[Hdst_t Hsrc_t] Hred_t] Hbias_t].
    cbn [tile_stmt_nki_meta_okb] in Hmeta. unfold nki_meta_dims_eqb in Hmeta.
    destruct (meta (tile_buf_ref_name (tr_id dst))) as [bm|] eqn:Hbm; [|discriminate].
    apply Bool.andb_true_iff in Hmeta as [Hp_eq Hf_eq].
    apply Nat.eqb_eq in Hp_eq. apply Nat.eqb_eq in Hf_eq.
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Har Hnil]; subst.
    inversion Hnil; subst. inversion Har; subst.
    lazymatch goal with
    | Hred : nki_alu_to_red _ = Some _,
      Hm : meta _ = Some ?bm0,
      Hr : eval_nki_ref_read NmsSbuf st (lower_ref_nki src) = Some _,
      Hbias : match option_map lower_ref_nki bias_opt with _ => _ end,
      Hpw1 : grid_pointwise_ok _ (fun r c => thw_act_op _ _ None (option_map _ ?gb_opt) _) _,
      Hw1 : eval_nki_ref_write NmsSbuf st (lower_ref_nki dst) _ _ = Some _,
      Hpw2 : grid_pointwise_ok _ (fun r _ => eval_reduce_list _ _) _,
      Hw2 : eval_nki_ref_write NmsSbuf _ (lower_ref_nki red_dst) _ _ = Some _ |- _ =>
        cbn [ntr_var lower_ref_nki] in Hm; rewrite Hbm in Hm; injection Hm as <-;
        try rewrite Hp_eq in Hpw1, Hw1, Hpw2, Hw2; try rewrite Hf_eq in Hpw1, Hw1, Hpw2, Hw2;
        rewrite nki_alu_to_red_red_nki in Hred; injection Hred as <-;
        rewrite nki_act_to_tile_act_nki in Hpw1;
        rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
        rewrite eval_lower_ref_write_nki_sbuf in Hw1 by exact Hdst_t;
        rewrite eval_lower_ref_write_nki_sbuf in Hw2 by exact Hred_t;
        assert (Hbias_tile :
          match bias_opt, gb_opt with
          | None, None => True
          | Some b, Some gb => eval_ref_read st b = Some gb
          | _, _ => False
          end)
          by (destruct bias_opt as [b|], gb_opt as [gb|]; cbn in *; try exact Hbias; try contradiction;
              rewrite <- eval_lower_ref_read_nki_sbuf by exact Hbias_t; exact Hbias);
        apply (Hlift st_nki);
          [eapply EvalActReduce; eassumption | apply tile_state_agree_except_list_refl]
    end.
  - (* TsCausalMask *)
    destruct (is_tile_refb dst && is_tile_refb src && nki_scalar_space_okb on_false)
      eqn:Hsp; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hsp.
    destruct Hsp as [[Hdst_t Hsrc_t] Hsc_sp].
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hcm Hnil]; subst.
    inversion Hnil; subst. inversion Hcm; subst.
    lazymatch goal with
    | Hr : eval_nki_ref_read NmsSbuf _ _ = Some _,
      Hoff : eval_nix _ _ _ = Some _,
      Hfv : eval_nki_scalar _ _ _ = Some _,
      Hsel : thw_causal_select _ _ _ _ _ = Some _,
      Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
        rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
        rewrite eval_lower_tix_nki in Hoff;
        rewrite eval_lower_scalar_nki in Hfv by exact Hsc_sp;
        rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
        apply (Hlift st_nki);
          [eapply EvalCausalMask; eassumption | apply tile_state_agree_except_list_refl]
    end.
  - (* TsAffineScan *)
    destruct (is_tile_refb dst && is_tile_refb a_ref &&
              is_tile_refb b_ref && is_tile_refb init_ref) eqn:Hsp; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hsp.
    destruct Hsp as [[[Hdst_t Ha_t] Hb_t] Hi_t].
    cbn [negb] in Hlow.
    destruct (alu_nki op0) as [a0|] eqn:Ha0; [|discriminate].
    destruct (alu_nki op1) as [a1|] eqn:Ha1; [|discriminate].
    cbn [tile_stmt_nki_meta_okb] in Hmeta. unfold nki_meta_dims_eqb in Hmeta.
    destruct (meta (tile_buf_ref_name (tr_id dst))) as [bm_d|] eqn:Hbd; [|discriminate].
    apply Bool.andb_true_iff in Hmeta as [Hp_eq Hf_eq].
    apply Nat.eqb_eq in Hp_eq. apply Nat.eqb_eq in Hf_eq.
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Has Hnil]; subst.
    inversion Hnil; subst. inversion Has; subst.
    lazymatch goal with
    | Hm : meta _ = Some _,
      Hra : eval_nki_ref_read NmsSbuf st (lower_ref_nki a_ref) = Some _,
      Hrb : eval_nki_ref_read NmsSbuf st (lower_ref_nki b_ref) = Some _,
      Hri : eval_nki_ref_read NmsSbuf st (lower_ref_nki init_ref) = Some _,
      Hsc : thw_affine_scan _ _ _ _ _ _ _ _ = Some _,
      Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
        cbn in Hm; rewrite Hbd in Hm; injection Hm as <-;
        try rewrite Hp_eq in Hsc, Hw; try rewrite Hf_eq in Hsc, Hw;
        rewrite (nki_alu_to_tile_alu_nki op0 a0 Ha0),
                (nki_alu_to_tile_alu_nki op1 a1 Ha1) in Hsc;
        rewrite eval_lower_ref_read_nki_sbuf in Hra by exact Ha_t;
        rewrite eval_lower_ref_read_nki_sbuf in Hrb by exact Hb_t;
        rewrite eval_lower_ref_read_nki_sbuf in Hri by exact Hi_t;
        rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
        apply (Hlift st_nki);
          [eapply EvalAffineScan; eassumption | apply tile_state_agree_except_list_refl]
    end.
  - (* TsCoreBarrier *)
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hcb Hnil]; subst.
    inversion Hnil; subst. inversion Hcb; subst.
    eapply Hlift; [apply EvalCoreBarrier | apply tile_state_agree_except_list_refl]. }
  exact (Hmain (S (tile_stmt_depth s0)) s0 known0 known0' (Nat.lt_succ_diag_r _)).
Qed.

Transparent tix_simplify.

(** Direct refinement for [TsElemUnaryExact ... TileUnaryNeg] on ANY hardware
    satisfying [nki_hw_laws pol hw] (including real [tile_hw_exact_ieee]),
    requiring ONLY that the read input tile contains no IEEE-754 binary32 NaNs. *)
Theorem lower_stmt_nki_unary_neg_non_nan_refines :
  forall pol pl meta hw dst src use_se dims ns st st',
    nki_hw_laws pol hw ->
    lower_stmt_nki pl (TsElemUnaryExact dst src TileUnaryNeg use_se dims) = Some ns ->
    tile_stmt_nki_meta_okb meta (TsElemUnaryExact dst src TileUnaryNeg use_se dims) = true ->
    (forall g_src,
       eval_ref_read st src = Some g_src ->
       forall r c, fp32_non_nanb (g_src r c) = true) ->
    eval_nki_stmts meta hw st ns st' ->
    eval_tile_stmt hw st (TsElemUnaryExact dst src TileUnaryNeg use_se dims) st'.
Proof.
  intros pol pl meta hw dst src use_se dims ns st st' Hlaws Hlow Hmeta Hnn Hev.
  unfold lower_stmt_nki in Hlow.
  cbn [lower_stmt_nki_idx] in Hlow.
  destruct (is_tile_refb dst && is_tile_refb src) eqn:Hsp; [|discriminate].
  apply Bool.andb_true_iff in Hsp as [Hdst_t Hsrc_t].
  cbn [negb] in Hlow.
  cbn [tile_stmt_nki_meta_okb] in Hmeta. apply opt_dims_eqb_eq in Hmeta.
  destruct use_se; cbn [option_map fst] in Hlow; injection Hlow as <-;
    inversion Hev as [|? ? ? st1 ? Hu Hnil]; subst;
    inversion Hnil; subst; inversion Hu; subst.
  - lazymatch goal with
    | Hr : eval_nki_ref_read NmsSbuf _ _ = Some ?gs,
      Hso : eval_nki_scalar_row_opt _ _ _ = Some _,
      Hpw : grid_pointwise_ok _ _ _,
      Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
        cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
        rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
        rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
        cbn [eval_nki_scalar_row_opt eval_nki_scalar_row eval_nki_scalar] in Hso;
        destruct (thw_eval_int hw (-1)%Z) as [neg1|] eqn:Hneg; [|discriminate];
        injection Hso as <-;
        eapply EvalElemUnaryExact; [exact Hr | | exact Hw];
        lazymatch goal with | |- grid_pointwise_ok ?d _ _ => destruct d as [[p f]|] end;
          [intros r c Hr0 Hc0;
           rewrite <- (nhl_uop_neg pol hw Hlaws neg1 _ Hneg (Hnn gs Hr r c)),
                   <- (nhl_act_copy_scale pol hw Hlaws);
           exact (Hpw r c Hr0 Hc0)
          | intros r c;
            rewrite <- (nhl_uop_neg pol hw Hlaws neg1 _ Hneg (Hnn gs Hr r c)),
                    <- (nhl_act_copy_scale pol hw Hlaws);
            exact (Hpw r c)]
    end.
  - lazymatch goal with
    | Hr : eval_nki_ref_read NmsSbuf _ _ = Some ?gs,
      Hs0 : eval_nki_scalar_row _ _ _ = Some _,
      Hpw : grid_pointwise_ok _ _ _,
      Hw : eval_nki_ref_write NmsSbuf _ _ _ _ = Some _ |- _ =>
        cbn [ntr_var lower_ref_nki] in Hpw, Hw; try rewrite <- Hmeta in Hpw, Hw;
        rewrite eval_lower_ref_read_nki_sbuf in Hr by exact Hsrc_t;
        rewrite eval_lower_ref_write_nki_sbuf in Hw by exact Hdst_t;
        cbn [eval_nki_scalar_row eval_nki_scalar] in Hs0;
        destruct (thw_eval_int hw (-1)%Z) as [neg1|] eqn:Hneg; [|discriminate];
        injection Hs0 as <-;
        eapply EvalElemUnaryExact; [exact Hr | | exact Hw];
        lazymatch goal with | |- grid_pointwise_ok ?d _ _ => destruct d as [[p f]|] end;
          [intros r c Hr0 Hc0;
           rewrite <- (nhl_uop_neg pol hw Hlaws neg1 _ Hneg (Hnn gs Hr r c));
           exact (Hpw r c Hr0 Hc0)
          | intros r c;
            rewrite <- (nhl_uop_neg pol hw Hlaws neg1 _ Hneg (Hnn gs Hr r c));
            exact (Hpw r c)]
    end.
Qed.

Local Lemma lower_stmts_nki_refines_gen :
  forall pol pl meta hw skip stmts known known' idx nki_stmts idx',
    nki_hw_laws pol hw ->
    tile_stmts_policy_okb pol stmts = true ->
    nki_neg_nan_ok hw stmts ->
    lower_stmts_nki_idx pl idx stmts = Some (nki_stmts, idx') ->
    tile_stmts_nki_meta_okb meta stmts = true ->
    nki_psum_alloc_meta_okb meta nki_stmts = true ->
    tile_stmts_drain_dst_alloced_step known stmts = Some known' ->
    (forall v, In v (nki_synth_vars stmts) -> In v skip) ->
    (forall v, In v skip -> tile_stmts_mentions_var v stmts = false) ->
    forall st st_nki st_t,
      tile_state_agree_except_list skip st st_t ->
      sbuf_dt_meta_ok meta known st ->
      eval_nki_stmts meta hw st nki_stmts st_nki ->
      exists st_t',
        eval_tile_stmts hw st_t stmts st_t' /\
        tile_state_agree_except_list skip st_nki st_t' /\
        sbuf_dt_meta_ok meta known' st_nki.
Proof.
  intros pol pl meta hw skip stmts.
  induction stmts as [|s rest IH];
    intros known known' idx nki_stmts idx' Hlaws Hpol Hneg_nan Hlow Hmeta Hpm Hdr Hsub Hfresh st st_nki st_t Hag Hdt0 Hev.
  - cbn in Hlow, Hdr. injection Hlow as <- <-. injection Hdr as <-. inversion Hev; subst.
    exists st_t. split; [constructor | split; [exact Hag | exact Hdt0]].
  - cbn in Hlow, Hdr.
    destruct (lower_stmt_nki_idx pl idx s) as [[ys idx1]|] eqn:Hs; [|discriminate].
    destruct (lower_stmts_nki_idx pl idx1 rest) as [[zs idx2]|] eqn:Hr; [|discriminate].
    destruct (tile_stmt_drain_dst_alloced_step known s) as [k1|] eqn:Hks; [|discriminate].
    injection Hlow as <- <-.
    rewrite nki_psum_alloc_meta_okb_app in Hpm.
    apply Bool.andb_true_iff in Hpm as [Hpm_s Hpm_r].
    apply eval_nki_stmts_app in Hev as [st_n1 [Hev_s Hev_r]].
    unfold tile_stmts_nki_meta_okb in Hmeta. cbn in Hmeta.
    apply Bool.andb_true_iff in Hmeta as [Hm_s Hm_r].
    assert (Hpol_s : pol = TilePolicyExact -> tile_stmt_exact_okb s = true)
      by (intro Hp; subst pol; cbn in Hpol; apply Bool.andb_true_iff in Hpol; tauto).
    assert (Hpol_r : tile_stmts_policy_okb pol rest = true)
      by (destruct pol; [cbn in Hpol |- *; apply Bool.andb_true_iff in Hpol; tauto | reflexivity]).
    assert (Hneg_s : tile_stmt_has_unary_negb s = false \/ hw_neg_nan_match hw)
      by (destruct Hneg_nan as [Hn|Hn]; [left; cbn in Hn; apply Bool.orb_false_iff in Hn; tauto | right; exact Hn]).
    assert (Hneg_r : nki_neg_nan_ok hw rest)
      by (destruct Hneg_nan as [Hn|Hn]; [left; cbn in Hn; apply Bool.orb_false_iff in Hn; tauto | right; exact Hn]).
    destruct (tile_stmts_mentions_var_agree_sub skip s rest Hfresh) as [Hf_s Hf_r].
    assert (Hsub_s : forall v, In v (nki_synth_vars_stmt s) -> In v skip)
      by (intros v Hv; apply Hsub; cbn; apply in_or_app; left; exact Hv).
    assert (Hsub_r : forall v, In v (nki_synth_vars rest) -> In v skip)
      by (intros v Hv; apply Hsub; cbn; apply in_or_app; right; exact Hv).
    destruct (eval_tile_stmt_nki_refines_aux pol pl meta hw skip s known k1 Hlaws Hpol_s Hneg_s
                Hsub_s Hf_s Hm_s Hks idx ys idx1 Hs Hpm_s st st_n1 st_t Hag Hdt0 Hev_s) as [st_t1 [Ht_s [Hag1 Hdt1]]].
    destruct (IH k1 known' idx1 zs idx2 Hlaws Hpol_r Hneg_r Hr Hm_r Hpm_r Hdr Hsub_r Hf_r st_n1 st_nki st_t1 Hag1 Hdt1 Hev_r)
      as [st_t2 [Ht_r [Hag2 Hdt2]]].
    exists st_t2. split; [econstructor; eassumption | split; [exact Hag2 | exact Hdt2]].
Qed.

Theorem lower_stmts_nki_refines :
  forall pol pl meta hw stmts nki_stmts st st',
    nki_hw_laws pol hw ->
    tile_stmts_policy_okb pol stmts = true ->
    nki_neg_nan_ok hw stmts ->
    lower_stmts_nki pl stmts = Some nki_stmts ->
    tile_stmts_nki_meta_okb meta stmts = true ->
    nki_psum_alloc_meta_okb meta nki_stmts = true ->
    nki_synth_vars_freshb stmts = true ->
    tile_stmts_drain_dst_alloced_okb stmts = true ->
    eval_nki_stmts meta hw st nki_stmts st' ->
    exists st_t,
      eval_tile_stmts hw st stmts st_t /\
      tile_state_agree_except_list (nki_synth_vars stmts) st' st_t.
Proof.
  intros pol pl meta hw stmts nki_stmts st st' Hlaws Hpol Hneg_nan Hlow Hmeta Hpm Hfresh Hdr Hev.
  unfold lower_stmts_nki in Hlow.
  destruct (lower_stmts_nki_idx pl 0%nat stmts) as [[ns' idx']|] eqn:Hlow_idx; [|discriminate].
  cbn in Hlow. injection Hlow as <-.
  unfold tile_stmts_drain_dst_alloced_okb in Hdr.
  destruct (tile_stmts_drain_dst_alloced_step [] stmts) as [k_end|] eqn:Hke; [|discriminate].
  destruct (lower_stmts_nki_refines_gen pol pl meta hw (nki_synth_vars stmts) stmts [] k_end 0%nat ns' idx'
              Hlaws Hpol Hneg_nan Hlow_idx Hmeta Hpm Hke (fun v Hv => Hv)
              ltac:(intros v Hv; unfold nki_synth_vars_freshb in Hfresh;
                    apply Bool.andb_true_iff in Hfresh as [Hfresh _];
                    rewrite forallb_forall in Hfresh;
                    specialize (Hfresh v Hv); apply Bool.negb_true_iff in Hfresh; exact Hfresh)
              st st' st (tile_state_agree_except_list_refl _ _)
              (fun _ _ Hin => match Hin with end) Hev)
    as [st_t [Ht [Hag _]]].
  exists st_t. split; [exact Ht | exact Hag].
Qed.

(** ** 8. Core Mosaic Semantic Refinement Proof ([lower_stmts_mos_refines]) *)

Local Lemma tix_affine_fold_sound : forall env pid e v_opt d,
  tix_affine_fold e = Some (v_opt, d) ->
  match v_opt with
  | None => eval_tix env pid e = Some d
  | Some iv => eval_tix env pid e = option_map (fun v => (v + d)%Z) (env iv)
  end.
Proof.
  intros env pid e. induction e; intros v_opt d H; cbn [tix_affine_fold] in H.
  - injection H as <- <-. reflexivity.
  - injection H as <- <-. cbn [eval_tix].
    destruct (env v) as [z|]; cbn; [f_equal; lia | reflexivity].
  - destruct (tix_affine_fold e1) as [[v1 x1]|] eqn:E1; [|discriminate].
    destruct (tix_affine_fold e2) as [[v2 x2]|] eqn:E2; [|destruct v1; discriminate].
    specialize (IHe1 v1 x1 eq_refl). specialize (IHe2 v2 x2 eq_refl).
    destruct v1 as [iv1|], v2 as [iv2|]; try discriminate; injection H as <- <-;
      cbn [eval_tix]; rewrite IHe1, IHe2.
    + destruct (env iv1) as [z|]; cbn; [f_equal; lia | reflexivity].
    + destruct (env iv2) as [z|]; cbn; [f_equal; lia | reflexivity].
    + f_equal; lia.
  - destruct (tix_affine_fold e1) as [[v1 x1]|] eqn:E1; [|discriminate].
    destruct (tix_affine_fold e2) as [[v2 x2]|] eqn:E2; [|destruct v1; discriminate].
    specialize (IHe1 v1 x1 eq_refl). specialize (IHe2 v2 x2 eq_refl).
    destruct v2; [discriminate|].
    injection H as <- <-. destruct v1 as [iv1|]; cbn [eval_tix]; rewrite IHe1, IHe2;
      [destruct (env iv1) as [z|]; cbn; [f_equal; lia | reflexivity] | f_equal; lia].
  - destruct (tix_eval_const (TixMul e1 e2)) as [zc|] eqn:Ec; [|discriminate].
    injection H as <- <-. apply tix_eval_const_sound. exact Ec.
  - destruct (tix_eval_const (TixFloorDiv e1 e2)) as [zc|] eqn:Ec; [|discriminate].
    injection H as <- <-. apply tix_eval_const_sound. exact Ec.
  - destruct (tix_eval_const (TixMin e1 e2)) as [zc|] eqn:Ec; [|discriminate].
    injection H as <- <-. apply tix_eval_const_sound. exact Ec.
  - discriminate.
Qed.

Local Lemma tix_to_affine_opt_sound : forall env pid e v_opt d,
  tix_to_affine_opt e = Some (v_opt, d) ->
  match v_opt with
  | None => eval_tix env pid e = Some d
  | Some iv => eval_tix env pid e = option_map (fun v => (v + d)%Z) (env iv)
  end.
Proof.
  intros env pid e v_opt d H.
  unfold tix_to_affine_opt in H.
  destruct (tix_no_zero_mulb e) eqn:Hnzm; [|discriminate].
  cbn [negb] in H.
  rewrite <- (eval_tix_simplify_exact env pid e Hnzm).
  exact (tix_affine_fold_sound env pid (tix_simplify e) v_opt d H).
Qed.

Local Lemma eval_lower_tix_mos_sound : forall env pid e mi z,
  lower_tix_mos e = Some mi ->
  eval_mosaic_idx env mi = Some z ->
  eval_tix env pid e = Some z.
Proof.
  intros env pid e mi z Hlow Hev.
  unfold lower_tix_mos in Hlow.
  destruct (tix_to_affine_opt e) as [[[iv|] d]|] eqn:Haff; [| |discriminate].
  - pose proof (tix_to_affine_opt_sound env pid e (Some iv) d Haff) as Hs.
    rewrite Hs.
    destruct (Z.eqb d 0%Z) eqn:Hd0.
    + apply Z.eqb_eq in Hd0. subst d. injection Hlow as <-. cbn in Hev.
      rewrite Hev. cbn. f_equal. lia.
    + destruct (0 <=? d)%Z eqn:Hdpos; injection Hlow as <-; cbn in Hev;
        destruct (env iv) as [v|]; try discriminate; injection Hev as <-; cbn; f_equal; lia.
  - injection Hlow as <-. cbn in Hev. injection Hev as <-.
    exact (tix_to_affine_opt_sound env pid e None d Haff).
Qed.

Local Lemma eval_tile_slice_mos_sound : forall env pid s len mi r0,
  tile_slice_len_mosb s len = true ->
  lower_slice_mos s = Some mi ->
  eval_mosaic_idx env mi = Some (Z.of_nat r0) ->
  eval_slice_axis env pid s = Some (r0, len).
Proof.
  intros env pid [e | lo hi] len mi r0 Hlen Hlow Hev; cbn in Hlen, Hlow.
  - destruct (tix_to_affine_opt e) as [[vo d]|] eqn:Haff; [|discriminate].
    apply Nat.eqb_eq in Hlen. subst len.
    pose proof (eval_lower_tix_mos_sound env pid e mi (Z.of_nat r0) Hlow Hev) as He.
    cbn [eval_slice_axis]. rewrite He.
    destruct (0 <=? Z.of_nat r0)%Z eqn:Hge; [|apply Z.leb_gt in Hge; lia].
    rewrite Nat2Z.id. reflexivity.
  - destruct (tix_to_affine_opt lo) as [[v1 d1]|] eqn:Haff1; [|discriminate].
    destruct (tix_to_affine_opt hi) as [[v2 d2]|] eqn:Haff2; [|discriminate].
    apply Bool.andb_true_iff in Hlen as [Hv_eq Hd_eq].
    apply Z.eqb_eq in Hd_eq.
    pose proof (eval_lower_tix_mos_sound env pid lo mi (Z.of_nat r0) Hlow Hev) as Hlo_e.
    pose proof (tix_to_affine_opt_sound env pid lo v1 d1 Haff1) as Hs1.
    pose proof (tix_to_affine_opt_sound env pid hi v2 d2 Haff2) as Hs2.
    assert (Hhi_e : eval_tix env pid hi = Some (Z.of_nat r0 + Z.of_nat len)%Z).
    { destruct v1 as [u1|], v2 as [u2|]; cbn in Hv_eq; try discriminate.
      - apply String.eqb_eq in Hv_eq. subst u2.
        rewrite Hs1 in Hlo_e. rewrite Hs2.
        destruct (env u1) as [v|]; [|discriminate].
        cbn in Hlo_e |- *. injection Hlo_e as Hlo_eq. f_equal. lia.
      - rewrite Hs1 in Hlo_e. rewrite Hs2. injection Hlo_e as Hlo_eq. f_equal. lia. }
    cbn [eval_slice_axis]. rewrite Hlo_e, Hhi_e.
    destruct ((0 <=? Z.of_nat r0)%Z && (Z.of_nat r0 <=? Z.of_nat r0 + Z.of_nat len)%Z) eqn:Hok.
    + rewrite Nat2Z.id. f_equal. f_equal.
      replace (Z.of_nat r0 + Z.of_nat len - Z.of_nat r0)%Z with (Z.of_nat len) by lia.
      apply Nat2Z.id.
    + apply Bool.andb_false_iff in Hok as [H1 | H2]; apply Z.leb_gt in H1 || apply Z.leb_gt in H2; lia.
Qed.

Local Lemma eval_mosaic_idx_list_cons : forall env m ms offs,
  eval_mosaic_idx_list env (m :: ms) = Some offs ->
  exists r0 rest,
    offs = r0 :: rest /\
    eval_mosaic_idx env m = Some (Z.of_nat r0) /\
    eval_mosaic_idx_list env ms = Some rest.
Proof.
  intros env m ms offs H. cbn in H.
  destruct (eval_mosaic_idx env m) as [z|] eqn:Hz; [|discriminate].
  destruct (eval_mosaic_idx_list env ms) as [zs|] eqn:Hzs; [|discriminate].
  destruct (0 <=? z)%Z eqn:Hge; [|discriminate].
  apply Z.leb_le in Hge. injection H as <-.
  exists (Z.to_nat z), zs. rewrite Z2Nat.id by lia. auto.
Qed.

Local Lemma eval_tile_slices_mos_sound : forall env pid ss p f idxs offs,
  tile_slices_match_dims_mosb ss p f = true ->
  map_option lower_slice_mos ss = Some idxs ->
  eval_mosaic_idx_list env idxs = Some offs ->
  exists axs,
    eval_slices_all env pid ss = Some axs /\
    let '(r0, c0) := mosaic_idx_2d_offset offs in
    forall r_stride,
      let '(tr0, tc0, rl_opt, cl_opt) := slices_2d_window_strided r_stride 0%nat axs in
      tr0 = r0 /\ tc0 = c0 /\
      (match rl_opt with Some rl => rl = p | None => True end) /\
      (match cl_opt with Some cl => cl = Nat.max 1%nat f | None => True end).
Proof.
  intros env pid ss p f idxs offs Hmatch Hmap Hev.
  destruct ss as [|s0 [|s1 [|s2 sr]]]; try discriminate.
  - cbn in Hmap. injection Hmap as <-. cbn in Hev. injection Hev as <-.
    exists []. split; [reflexivity | intro r_stride; cbn; auto].
  - cbn in Hmatch, Hmap.
    destruct (lower_slice_mos s0) as [m0|] eqn:Hm0; [|discriminate].
    injection Hmap as <-.
    destruct (eval_mosaic_idx_list_cons env m0 [] offs Hev) as [r0 [rest [-> [Hev0 Hrest]]]].
    cbn in Hrest. injection Hrest as <-.
    pose proof (eval_tile_slice_mos_sound env pid s0 p m0 r0 Hmatch Hm0 Hev0) as Hs0.
    exists [(r0, p)]. split; [cbn; rewrite Hs0; reflexivity | intro r_stride; cbn; auto].
  - cbn in Hmatch, Hmap. apply Bool.andb_true_iff in Hmatch as [Hm0 Hm1].
    destruct (lower_slice_mos s0) as [m0|] eqn:Hm0'; [|discriminate].
    destruct (lower_slice_mos s1) as [m1|] eqn:Hm1'; [|discriminate].
    injection Hmap as <-.
    destruct (eval_mosaic_idx_list_cons env m0 [m1] offs Hev) as [r0 [rest1 [-> [Hev0 Hrest1]]]].
    destruct (eval_mosaic_idx_list_cons env m1 [] rest1 Hrest1) as [c0 [rest2 [-> [Hev1 Hrest2]]]].
    cbn in Hrest2. injection Hrest2 as <-.
    pose proof (eval_tile_slice_mos_sound env pid s0 p m0 r0 Hm0 Hm0' Hev0) as Hs0.
    pose proof (eval_tile_slice_mos_sound env pid s1 (Nat.max 1%nat f) m1 c0 Hm1 Hm1' Hev1) as Hs1.
    exists [(r0, p); (c0, Nat.max 1%nat f)].
    split; [cbn; rewrite Hs0, Hs1; reflexivity | intro r_stride; cbn; auto].
Qed.

Local Lemma eval_vmem_idx_mos_sound : forall env pid r p f idxs offs,
  tile_slices_match_dims_mosb (tr_slices r) p f = true ->
  lower_vmem_idx_mos r f = Some idxs ->
  eval_mosaic_idx_list env idxs = Some offs ->
  exists axs,
    eval_slices_all env pid (tr_slices r) = Some axs /\
    let '(r0, c0) := mosaic_idx_2d_offset offs in
    forall r_stride,
      let '(tr0, tc0, rl_opt, cl_opt) := slices_2d_window_strided r_stride 0%nat axs in
      tr0 = r0 /\ tc0 = c0 /\
      (match rl_opt with Some rl => rl = p | None => True end) /\
      (match cl_opt with Some cl => cl = Nat.max 1%nat f | None => True end).
Proof.
  intros env pid r p f idxs offs Hmatch Hlow Hev.
  unfold lower_vmem_idx_mos in Hlow.
  destruct (tr_slices r) as [|s0 slr] eqn:Esls.
  - injection Hlow as <-.
    destruct (Nat.eqb f 0%nat); cbn in Hev; injection Hev as <-;
      exists []; (split; [reflexivity | intro r_stride; cbn; auto]).
  - eapply eval_tile_slices_mos_sound; [exact Hmatch | exact Hlow | exact Hev].
Qed.

Local Lemma eval_lower_scalar_mos_sound : forall pol hw st sc mf,
  mosaic_hw_laws pol hw ->
  (pol = TilePolicyExact -> tile_scalar_mos_exact_okb sc = true) ->
  lower_scalar_mos sc = Some mf ->
  eval_mosaic_float hw mf = eval_tile_scalar hw st sc.
Proof.
  intros pol hw st [z | m e | num den | r] mf Hlaws Hpol Hlow; cbn in Hlow; try discriminate.
  - injection Hlow as <-. reflexivity.
  - injection Hlow as <-. cbn [eval_mosaic_float eval_tile_scalar].
    destruct (0 <=? e)%Z eqn:Hge; [reflexivity|].
    destruct pol.
    + specialize (Hpol eq_refl). cbn [tile_scalar_mos_exact_okb] in Hpol.
      unfold sci_fp32_exactb in Hpol. rewrite Hge in Hpol. discriminate.
    + destruct (-12 <=? e)%Z eqn:Hm12; [|reflexivity].
      apply Z.leb_le in Hm12. apply Z.leb_gt in Hge.
      exact (mhl_sci_neg_ratio TilePolicyBounded hw Hlaws eq_refl m e (conj Hm12 Hge)).
  - destruct (Z.eqb den 0%Z) eqn:Hd0; [discriminate|].
    apply Z.eqb_neq in Hd0. injection Hlow as <-.
    destruct pol.
    + specialize (Hpol eq_refl). cbn [tile_scalar_mos_exact_okb] in Hpol.
      apply Bool.andb_true_iff in Hpol as [Hfp32 H12].
      exact (mhl_ratio_12_exact TilePolicyExact hw Hlaws num den H12 Hfp32).
    + exact (mhl_ratio_12_bounded TilePolicyBounded hw Hlaws eq_refl num den Hd0).
Qed.

Local Lemma mosaic_bin_to_tile_bin_mos : forall bop,
  mosaic_bin_to_tile (bin_mos bop) = bop.
Proof. intros []; reflexivity. Qed.

Local Lemma mosaic_sc_to_tile_sc_mos : forall bop,
  mosaic_sc_to_tile (sc_mos bop) = Some bop.
Proof. intros []; reflexivity. Qed.

Local Lemma mosaic_red_to_tile_red_mos : forall rop,
  mosaic_red_to_tile (red_mos rop) = rop.
Proof. intros []; reflexivity. Qed.

Local Lemma eval_mosaic_accum_acc_mos : forall ivs env am,
  (forall v, In v ivs -> exists z, env v = Some z /\ (0 <= z)%Z) ->
  (match am with TamOnLoopIv iv => string_inb iv ivs = true | _ => True end) ->
  eval_mosaic_accum env (acc_mos am) = eval_acc_mode env am.
Proof.
  intros ivs env [] Hnn Hin; try reflexivity.
  cbn. apply string_inb_iff in Hin.
  destruct (Hnn iv Hin) as [z [Hz Hge]].
  rewrite Hz. f_equal.
  destruct (0 <? z)%Z eqn:Hlt, (Z.eqb z 0%Z) eqn:Hz0; cbn;
    try reflexivity;
    try (apply Z.ltb_lt in Hlt; apply Z.eqb_eq in Hz0; lia);
    try (apply Z.ltb_ge in Hlt; apply Z.eqb_neq in Hz0; lia).
Qed.

Local Lemma lower_stmt_mos_go_eq : forall pl sn xs,
  (fix go (sn0 : Z) (l : list tile_stmt) : option (list mosaic_stmt * Z) :=
     match l with
     | [] => Some ([], sn0)
     | s :: rest =>
         match lower_stmt_mos pl sn0 s with
         | None => None
         | Some (ys, sn1) =>
             match go sn1 rest with
             | None => None
             | Some (zs, sn2) => Some (ys ++ zs, sn2)
             end
         end
     end) sn xs = lower_stmts_mos pl sn xs.
Proof.
  intros pl sn xs. revert sn.
  induction xs as [|s rest IH]; intro sn; cbn; [reflexivity|].
  destruct (lower_stmt_mos pl sn s) as [[ys sn1]|]; [rewrite IH |]; reflexivity.
Qed.

Local Lemma mosaic_dma_write_equiv : forall old g_src g_mos r0 c0 rl_opt cl_opt p f,
  (match rl_opt with Some rl => rl = p | None => True end) ->
  (match cl_opt with Some cl => cl = f | None => True end) ->
  (forall i j, (i < p)%nat -> (j < f)%nat -> g_mos i j = g_src i j) ->
  forall i j,
    mosaic_write_window old g_mos r0 c0 (Some (p, f)) i j =
    let r_lim := match rl_opt with Some rl => Some rl | None => Some p end in
    let c_lim := match cl_opt with Some cl => Some cl | None => Some f end in
    let in_r := (r0 <=? i)%nat && match r_lim with Some rl => (i <? r0 + rl)%nat | None => true end in
    let in_c := (c0 <=? j)%nat && match c_lim with Some cl => (j <? c0 + cl)%nat | None => true end in
    if in_r && in_c then g_src (i - r0)%nat (j - c0)%nat else old i j.
Proof.
  intros old g_src g_mos r0 c0 rl_opt cl_opt p f Hrl Hcl Hg i j.
  unfold mosaic_write_window.
  destruct rl_opt as [rl|]; [subst rl|];
  (destruct cl_opt as [cl|]; [subst cl|]);
  destruct (r0 <=? i)%nat eqn:Hr0; destruct (i <? r0 + p)%nat eqn:Hrp;
  destruct (c0 <=? j)%nat eqn:Hc0; destruct (j <? c0 + f)%nat eqn:Hcf;
  cbn; try reflexivity;
  apply Nat.leb_le in Hr0; apply Nat.ltb_lt in Hrp;
  apply Nat.leb_le in Hc0; apply Nat.ltb_lt in Hcf;
  apply Hg; lia.
Qed.

Local Lemma mosaic_write_window_ref_write_equiv : forall st tid v dims_opt g,
  exists st_mid,
    eval_ref_write st (mk_tile_ref (TbrTile tid v) []) dims_opt g = Some st_mid /\
    tile_state_equiv
      (sbuf_set st v (mosaic_write_window (tes_sbuf st v) g 0%nat 0%nat dims_opt))
      st_mid.
Proof.
  intros st tid v dims_opt g. unfold eval_ref_write. cbn.
  eexists. split; [reflexivity|].
  repeat split; try (intros; reflexivity).
  intros nm i j. unfold sbuf_set, grid_map_set, mosaic_write_window. cbn.
  destruct (String.eqb_spec nm v); [|reflexivity].
  destruct dims_opt as [[p f]|]; reflexivity.
Qed.

Local Lemma mosaic_write_window_ref_write_equiv_ext : forall st tid v dims_opt g g_tgt,
  (forall r c,
     (match dims_opt with Some (p, f) => (r < p)%nat /\ (c < f)%nat | None => True end) ->
     g r c = g_tgt r c) ->
  exists st_mid,
    eval_ref_write st (mk_tile_ref (TbrTile tid v) []) dims_opt g_tgt = Some st_mid /\
    tile_state_equiv
      (sbuf_set st v (mosaic_write_window (tes_sbuf st v) g 0%nat 0%nat dims_opt))
      st_mid.
Proof.
  intros st tid v dims_opt g g_tgt Hext.
  unfold eval_ref_write. cbn [tr_slices tr_id eval_slices_all slices_2d_window_strided ref_row_stride].
  eexists. split; [reflexivity|].
  repeat split; try (intros; reflexivity).
  intros nm i j. unfold sbuf_set, grid_map_set, mosaic_write_window. cbn [tes_sbuf].
  destruct (String.eqb_spec nm v); [|reflexivity].
  destruct dims_opt as [[p f]|].
  - rewrite !Nat.add_0_l, !Nat.sub_0_r.
    destruct (i <? p)%nat eqn:Hi, (j <? f)%nat eqn:Hj; cbn; try reflexivity.
    apply Nat.ltb_lt in Hi. apply Nat.ltb_lt in Hj.
    exact (Hext i j (conj Hi Hj)).
  - cbn. rewrite !Nat.sub_0_r. exact (Hext i j I).
Qed.

Local Lemma mosaic_write_window_twice_ref_write_equiv : forall st tid v dims_opt g1 g2,
  exists st_mid,
    eval_ref_write st (mk_tile_ref (TbrTile tid v) []) dims_opt g2 = Some st_mid /\
    tile_state_equiv
      (sbuf_set (sbuf_set st v (mosaic_write_window (tes_sbuf st v) g1 0%nat 0%nat dims_opt))
         v (mosaic_write_window
              (tes_sbuf (sbuf_set st v (mosaic_write_window (tes_sbuf st v) g1 0%nat 0%nat dims_opt)) v)
              g2 0%nat 0%nat dims_opt))
      st_mid.
Proof.
  intros st tid v dims_opt g1 g2.
  unfold eval_ref_write. cbn [tr_slices tr_id eval_slices_all slices_2d_window_strided ref_row_stride].
  eexists. split; [reflexivity|].
  repeat split; try (intros; reflexivity).
  intros nm i j. unfold sbuf_set, grid_map_set, mosaic_write_window. cbn [tes_sbuf].
  destruct (String.eqb_spec nm v); [|reflexivity].
  rewrite String.eqb_refl.
  destruct dims_opt as [[p f]|]; [|cbn; reflexivity].
  rewrite !Nat.add_0_l. destruct (i <? p)%nat, (j <? f)%nat; reflexivity.
Qed.

Local Lemma mosaic_write_window_twice_ref_write_equiv_ext : forall st tid v dims_opt g1 g2 g_tgt,
  (forall r c,
     (match dims_opt with Some (p, f) => (r < p)%nat /\ (c < f)%nat | None => True end) ->
     g2 r c = g_tgt r c) ->
  exists st_mid,
    eval_ref_write st (mk_tile_ref (TbrTile tid v) []) dims_opt g_tgt = Some st_mid /\
    tile_state_equiv
      (sbuf_set (sbuf_set st v (mosaic_write_window (tes_sbuf st v) g1 0%nat 0%nat dims_opt))
         v (mosaic_write_window
              (tes_sbuf (sbuf_set st v (mosaic_write_window (tes_sbuf st v) g1 0%nat 0%nat dims_opt)) v)
              g2 0%nat 0%nat dims_opt))
      st_mid.
Proof.
  intros st tid v dims_opt g1 g2 g_tgt Hext.
  unfold eval_ref_write. cbn [tr_slices tr_id eval_slices_all slices_2d_window_strided ref_row_stride].
  eexists. split; [reflexivity|].
  repeat split; try (intros; reflexivity).
  intros nm i j. unfold sbuf_set, grid_map_set, mosaic_write_window. cbn [tes_sbuf].
  destruct (String.eqb_spec nm v); [|reflexivity].
  rewrite String.eqb_refl.
  destruct dims_opt as [[p f]|].
  - rewrite !Nat.add_0_l, !Nat.sub_0_r.
    destruct (i <? p)%nat eqn:Hi, (j <? f)%nat eqn:Hj; cbn; try reflexivity.
    apply Nat.ltb_lt in Hi. apply Nat.ltb_lt in Hj.
    exact (Hext i j (conj Hi Hj)).
  - cbn. rewrite !Nat.sub_0_r. exact (Hext i j I).
Qed.

Local Lemma mos_shape_no_bcast_read_eq : forall shapes dims_opt v g r c,
  mos_shape_no_bcast_okb shapes dims_opt v = true ->
  (match dims_opt with Some (p, f) => (r < p)%nat /\ (c < f)%nat | None => True end) ->
  mosaic_bcast_read (shapes v) g r c = g r c.
Proof.
  intros shapes dims_opt v g r c H Hdim.
  unfold mos_shape_no_bcast_okb in H. unfold mosaic_bcast_read.
  destruct (shapes v) as [[rp rf]|]; [|discriminate].
  destruct dims_opt as [[p f]|].
  - destruct Hdim as [Hr Hc].
    apply Bool.andb_true_iff in H as [Hp Hf].
    apply Bool.orb_true_iff in Hp; apply Bool.orb_true_iff in Hf.
    f_equal.
    + destruct (Nat.eqb rp 1%nat) eqn:Erp; [|reflexivity].
      destruct Hp as [H1 | Hle]; [discriminate|].
      apply Nat.leb_le in Hle. lia.
    + destruct (Nat.eqb rf 1%nat) eqn:Erf; [|reflexivity].
      destruct Hf as [H1 | Hle]; [discriminate|].
      apply Nat.leb_le in Hle. lia.
  - apply Bool.andb_true_iff in H as [Hp Hf].
    apply Bool.negb_true_iff in Hp. apply Bool.negb_true_iff in Hf.
    rewrite Hp, Hf. reflexivity.
Qed.

Local Lemma mos_shape_col_vec_read_eq : forall shapes dims_opt v g r c,
  mos_shape_col_vec_okb shapes dims_opt v = true ->
  (match dims_opt with Some (p, f) => (r < p)%nat /\ (c < f)%nat | None => True end) ->
  mosaic_bcast_read (shapes v) g r c = g r 0%nat.
Proof.
  intros shapes dims_opt v g r c H Hdim.
  unfold mos_shape_col_vec_okb in H. unfold mosaic_bcast_read.
  destruct (shapes v) as [[rp rf]|]; [|discriminate].
  destruct dims_opt as [[p f]|].
  - destruct Hdim as [Hr Hc].
    apply Bool.andb_true_iff in H as [Hp Hf].
    apply Bool.orb_true_iff in Hp; apply Bool.orb_true_iff in Hf.
    f_equal.
    + destruct (Nat.eqb rp 1%nat) eqn:Erp; [|reflexivity].
      destruct Hp as [H1 | Hle]; [discriminate|].
      apply Nat.leb_le in Hle. lia.
    + destruct (Nat.eqb rf 1%nat) eqn:Erf; [reflexivity|].
      destruct Hf as [H1 | Hle]; [discriminate|].
      apply Nat.leb_le in Hle. lia.
  - apply Bool.andb_true_iff in H as [Hp Hf].
    apply Bool.negb_true_iff in Hp.
    rewrite Hp, Hf. reflexivity.
Qed.

Local Lemma mos_shape_row_vec_read_eq : forall shapes dims_opt v g r c,
  mos_shape_row_vec_okb shapes dims_opt v = true ->
  (match dims_opt with Some (p, f) => (r < p)%nat /\ (c < f)%nat | None => True end) ->
  mosaic_bcast_read (shapes v) g r c = g 0%nat c.
Proof.
  intros shapes dims_opt v g r c H Hdim.
  unfold mos_shape_row_vec_okb in H. unfold mosaic_bcast_read.
  destruct (shapes v) as [[rp rf]|]; [|discriminate].
  destruct dims_opt as [[p f]|].
  - destruct Hdim as [Hr Hc].
    apply Bool.andb_true_iff in H as [Hp Hf].
    apply Bool.orb_true_iff in Hp; apply Bool.orb_true_iff in Hf.
    f_equal.
    + destruct (Nat.eqb rp 1%nat) eqn:Erp; [reflexivity|].
      destruct Hp as [H1 | Hle]; [discriminate|].
      apply Nat.leb_le in Hle. lia.
    + destruct (Nat.eqb rf 1%nat) eqn:Erf; [|reflexivity].
      destruct Hf as [H1 | Hle]; [discriminate|].
      apply Nat.leb_le in Hle. lia.
  - apply Bool.andb_true_iff in H as [Hp Hf].
    apply Bool.negb_true_iff in Hf.
    rewrite Hp, Hf. reflexivity.
Qed.

Local Lemma mos_shape_scalar_read_eq : forall shapes dims_opt v g r c,
  mos_shape_scalar_okb shapes dims_opt v = true ->
  (match dims_opt with Some (p, f) => (r < p)%nat /\ (c < f)%nat | None => True end) ->
  mosaic_bcast_read (shapes v) g r c = g 0%nat 0%nat.
Proof.
  intros shapes dims_opt v g r c H Hdim.
  unfold mos_shape_scalar_okb in H. unfold mosaic_bcast_read.
  destruct (shapes v) as [[rp rf]|]; [|discriminate].
  destruct dims_opt as [[p f]|].
  - destruct Hdim as [Hr Hc].
    apply Bool.andb_true_iff in H as [Hp Hf].
    apply Bool.orb_true_iff in Hp; apply Bool.orb_true_iff in Hf.
    f_equal.
    + destruct (Nat.eqb rp 1%nat) eqn:Erp; [reflexivity|].
      destruct Hp as [H1 | Hle]; [discriminate|].
      apply Nat.leb_le in Hle. lia.
    + destruct (Nat.eqb rf 1%nat) eqn:Erf; [reflexivity|].
      destruct Hf as [H1 | Hle]; [discriminate|].
      apply Nat.leb_le in Hle. lia.
  - apply Bool.andb_true_iff in H as [Hp Hf].
    rewrite Hp, Hf. reflexivity.
Qed.

Local Lemma eval_lower_scalar_step_mos_sound :
  forall pol is_vmem shapes hw st sid sv did dv op c dims_opt ms st1,
    mosaic_hw_laws pol hw ->
    (pol = TilePolicyExact -> tile_scalar_mos_exact_okb c = true) ->
    tile_scalar_step_mos_shapes_okb shapes dims_opt sv c = true ->
    lower_scalar_step_mos sid sv did dv op c dims_opt = Some ms ->
    eval_mosaic_stmt is_vmem shapes hw st ms st1 ->
    exists s0 g_out,
      eval_tile_scalar_row hw st c = Some s0 /\
      grid_pointwise_ok dims_opt
        (fun r c0 => thw_bin_op hw op (tes_sbuf st sv r c0) (s0 r)) g_out /\
      st1 = sbuf_set st dv (mosaic_write_window (tes_sbuf st dv) g_out 0%nat 0%nat dims_opt).
Proof.
  intros pol is_vmem shapes hw st sid sv did dv op c dims_opt ms st1 Hlaws Hpol Hsh Hlow Hev.
  unfold lower_scalar_step_mos in Hlow.
  destruct (lower_scalar_mos c) as [mf|] eqn:Hmf.
  - injection Hlow as <-.
    inversion Hev; subst.
    lazymatch goal with
    | Hsc : mosaic_sc_to_tile (sc_mos op) = Some _,
      Hf : eval_mosaic_float hw mf = Some ?v1,
      Hpw : grid_pointwise_ok dims_opt _ ?go |- _ =>
        rewrite mosaic_sc_to_tile_sc_mos in Hsc; injection Hsc as <-;
        rewrite (eval_lower_scalar_mos_sound pol hw st c mf Hlaws Hpol Hmf) in Hf;
        assert (Hc_row : eval_tile_scalar_row hw st c = Some (fun _ => v1))
          by (destruct c; try discriminate; cbn in Hf |- *; rewrite Hf; reflexivity);
        exists (fun _ => v1), go; auto
    end.
  - destruct c as [| | | r_sc]; try discriminate.
    destruct r_sc as [rid_b rsls].
    destruct rid_b as [|rtid rv| |], rsls; try discriminate.
    injection Hlow as <-.
    inversion Hev; subst.
    cbn [tile_scalar_step_mos_shapes_okb tr_id tile_buf_ref_name] in Hsh.
    apply Bool.andb_true_iff in Hsh as [Hsv Hrv].
    lazymatch goal with
    | Hpw : grid_pointwise_ok dims_opt _ ?go |- _ =>
        rewrite mosaic_bin_to_tile_bin_mos in Hpw;
        exists (fun r => tes_sbuf st rv r 0%nat), go;
        split; [reflexivity|];
        split; [|reflexivity];
        destruct dims_opt as [[p f]|];
        [ intros r c0 Hr Hc0;
          specialize (Hpw r c0 Hr Hc0); cbn beta in Hpw;
          rewrite (mos_shape_no_bcast_read_eq shapes (Some (p, f)) sv _ r c0 Hsv (conj Hr Hc0)) in Hpw;
          rewrite (mos_shape_col_vec_read_eq shapes (Some (p, f)) rv _ r c0 Hrv (conj Hr Hc0)) in Hpw;
          exact Hpw
        | intros r c0;
          specialize (Hpw r c0); cbn beta in Hpw;
          rewrite (mos_shape_no_bcast_read_eq shapes None sv _ r c0 Hsv I) in Hpw;
          rewrite (mos_shape_col_vec_read_eq shapes None rv _ r c0 Hrv I) in Hpw;
          exact Hpw ]
    end.
Qed.

Local Lemma eval_tile_stmt_mos_refines_aux :
  forall pol pl is_vmem shapes hw (s : tile_stmt),
    mosaic_hw_laws pol hw ->
    (pol = TilePolicyExact -> tile_stmt_exact_okb s = true /\ tile_stmt_mos_exact_okb s = true) ->
    tile_stmt_mos_spaces_okb is_vmem s = true ->
    tile_stmt_mos_shapes_okb shapes s = true ->
    forall ivs,
      tile_stmt_mos_ivs_okb ivs s = true ->
      forall sem ms sem', lower_stmt_mos pl sem s = Some (ms, sem') ->
      forall st st_mos st_t,
        tile_state_equiv st st_t ->
        (forall v, In v ivs -> exists z, tes_env st v = Some z /\ (0 <= z)%Z) ->
        eval_mosaic_stmts is_vmem shapes hw st ms st_mos ->
        exists st_t',
          eval_tile_stmt hw st_t s st_t' /\
          tile_state_equiv st_mos st_t' /\
          (forall v, In v ivs -> exists z, tes_env st_mos v = Some z /\ (0 <= z)%Z).
Proof.
  intros pol pl is_vmem shapes hw s0.
  assert (Hmain : forall depth (s : tile_stmt),
    (tile_stmt_depth s < depth)%nat ->
    mosaic_hw_laws pol hw ->
    (pol = TilePolicyExact -> tile_stmt_exact_okb s = true /\ tile_stmt_mos_exact_okb s = true) ->
    tile_stmt_mos_spaces_okb is_vmem s = true ->
    tile_stmt_mos_shapes_okb shapes s = true ->
    forall ivs,
      tile_stmt_mos_ivs_okb ivs s = true ->
      forall sem ms sem', lower_stmt_mos pl sem s = Some (ms, sem') ->
      forall st st_mos st_t,
        tile_state_equiv st st_t ->
        (forall v, In v ivs -> exists z, tes_env st v = Some z /\ (0 <= z)%Z) ->
        eval_mosaic_stmts is_vmem shapes hw st ms st_mos ->
        exists st_t',
          eval_tile_stmt hw st_t s st_t' /\
          tile_state_equiv st_mos st_t' /\
          (forall v, In v ivs -> exists z, tes_env st_mos v = Some z /\ (0 <= z)%Z)).
  { induction depth as [|depth IHstmt];
      intros s Hdep Hlaws Hpol Hsp Hsh ivs Hivs sem ms sem' Hlow st st_mos st_t Heq Hnn Hev; [lia|].
    assert (Hext : tile_hw_extensional hw) by exact (mhl_ext pol hw Hlaws).
  assert (Hlift : forall st_mid,
    eval_tile_stmt hw st s st_mid ->
    tile_state_equiv st_mos st_mid ->
    (forall v, In v ivs -> exists z, tes_env st_mos v = Some z /\ (0 <= z)%Z) ->
    exists st_t',
      eval_tile_stmt hw st_t s st_t' /\
      tile_state_equiv st_mos st_t' /\
      (forall v, In v ivs -> exists z, tes_env st_mos v = Some z /\ (0 <= z)%Z)).
  { intros st_mid Hts Hmid Hnn'.
    destruct (proj1 (eval_tile_mut_agree_except_list hw [] Hext) _ _ _ Hts
                (fun _ Hin => match Hin with end) st_t
                (tile_state_equiv_to_agree_except_list [] _ _ Heq))
      as [st_t' [Ht' Hag']].
    exists st_t'. split; [exact Ht'|].
    split; [|exact Hnn'].
    eapply tile_state_equiv_trans; [exact Hmid | apply tile_state_agree_except_nil_equiv; exact Hag']. }
  destruct s; cbn [lower_stmt_mos] in Hlow; try discriminate.
  - (* TsAllocTile *)
    destruct (lookup_tpu_placement pl tid) as [buf|]; [|discriminate].
    destruct (dt_mos dt) as [mdt|] eqn:Hmdt; [|discriminate].
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hs1 Hnil]; subst.
    inversion Hnil; subst.
    destruct zeroed; inversion Hs1; subst;
      rewrite (mos_dtype_to_tile_dt_mos dt mdt Hmdt) in *;
      [ apply (Hlift (sbuf_alloc_state st name dt true));
          [apply EvalAllocTileTrue | apply tile_state_equiv_refl | exact Hnn]
      | apply (Hlift (sbuf_alloc_state st name dt false));
          [apply EvalAllocTileFalse | apply tile_state_equiv_refl | exact Hnn] ].
  - (* TsZeroTile *)
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hs1 Hnil]; subst.
    inversion Hnil; subst. inversion Hs1; subst.
    apply (Hlift (sbuf_set st name tile_grid_zero));
      [constructor | apply tile_state_equiv_refl | exact Hnn].
  - (* TsFreeTile *)
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hs1 Hnil]; subst.
    inversion Hnil; subst. inversion Hs1; subst.
    eapply Hlift; [apply EvalFreeTile | apply tile_state_equiv_refl | exact Hnn].
  - (* TsAllocAccum *)
    injection Hlow as <- <-.
    inversion Hev; subst.
    eapply Hlift; [apply EvalAllocAccum | apply tile_state_equiv_refl | exact Hnn].
  - (* TsFor *)
    rewrite lower_stmt_mos_go_eq in Hlow.
    destruct (tix_eval_const lo) as [l|] eqn:Elo; [|discriminate].
    destruct (tix_eval_const hi) as [h|] eqn:Ehi; [|discriminate].
    destruct (tix_eval_const step) as [s|] eqn:Estep; [|discriminate].
    destruct (lower_stmts_mos pl sem body) as [[[|b0 br] sn']|] eqn:Hbl; [discriminate | | discriminate].
    destruct ((0 <=? l)%Z && (0 <? s)%Z) eqn:Hls; [|discriminate].
    apply Bool.andb_true_iff in Hls as [Hl0 Hspos].
    apply Z.leb_le in Hl0. apply Z.ltb_lt in Hspos.
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hfor Hnil]; subst.
    inversion Hnil; subst. inversion Hfor; subst.
    set (body' := b0 :: br) in *.
    cbn [tile_stmt_mos_spaces_okb] in Hsp.
    cbn [tile_stmt_mos_shapes_okb] in Hsh.
    cbn [tile_stmt_mos_ivs_okb] in Hivs.
    rewrite Elo, Estep in Hivs.
    repeat rewrite Bool.andb_true_iff in Hivs.
    destruct Hivs as [[_ _] Hivs_b].
    assert (Hpol_b : pol = TilePolicyExact ->
              forallb tile_stmt_exact_okb body = true /\
              forallb tile_stmt_mos_exact_okb body = true)
      by (intro Hp; exact (Hpol Hp)).
    assert (Hdep_b : forall s0, In s0 body -> (tile_stmt_depth s0 < depth)%nat).
    { cbn [tile_stmt_depth] in Hdep. apply tile_stmt_depth_go_lt. lia. }
    assert (Hbody_ref :
      forall s_m s_m' s_t0,
        tile_state_equiv s_m s_t0 ->
        (forall v, In v (iv :: ivs) -> exists z, tes_env s_m v = Some z /\ (0 <= z)%Z) ->
        eval_mosaic_stmts is_vmem shapes hw s_m body' s_m' ->
        exists s_t1,
          eval_tile_stmts hw s_t0 body s_t1 /\
          tile_state_equiv s_m' s_t1 /\
          (forall v, In v (iv :: ivs) -> exists z, tes_env s_m' v = Some z /\ (0 <= z)%Z)).
    { clear -IHstmt Hlaws Hpol_b Hbl Hsp Hsh Hivs_b Hdep_b.
      clearbody body'. clear b0 br.
      revert sem body' sn' Hbl Hsp Hsh Hivs_b Hpol_b Hdep_b.
      induction body as [|hd tl IH]; intros sn0 b_m sn' Hbl Hsp Hsh Hivs Hpb Hdb sm sm' st0 Heq0 Hnn0 Hev0.
      - cbn in Hbl. injection Hbl as <- <-. inversion Hev0; subst.
        exists st0. split; [constructor | split; [exact Heq0 | exact Hnn0]].
      - cbn in Hbl.
        destruct (lower_stmt_mos pl sn0 hd) as [[ys sn1]|] eqn:Hhd; [|discriminate].
        destruct (lower_stmts_mos pl sn1 tl) as [[zs sn2]|] eqn:Htl; [|discriminate].
        injection Hbl as <- <-.
        apply eval_mosaic_stmts_app in Hev0 as [sm1 [Hev_hd Hev_tl]].
        cbn in Hsp, Hsh, Hivs.
        apply Bool.andb_true_iff in Hsp as [Hsp_hd Hsp_tl].
        apply Bool.andb_true_iff in Hsh as [Hsh_hd Hsh_tl].
        apply Bool.andb_true_iff in Hivs as [Hivs_hd Hivs_tl].
        assert (Hpb_hd : pol = TilePolicyExact ->
                  tile_stmt_exact_okb hd = true /\ tile_stmt_mos_exact_okb hd = true)
          by (intro Hp; destruct (Hpb Hp) as [H1 H2]; cbn in H1, H2;
              apply Bool.andb_true_iff in H1; apply Bool.andb_true_iff in H2; tauto).
        assert (Hpb_tl : pol = TilePolicyExact ->
                  forallb tile_stmt_exact_okb tl = true /\ forallb tile_stmt_mos_exact_okb tl = true)
          by (intro Hp; destruct (Hpb Hp) as [H1 H2]; cbn in H1, H2;
              apply Bool.andb_true_iff in H1; apply Bool.andb_true_iff in H2; tauto).
        destruct (IHstmt hd (Hdb hd (or_introl eq_refl)) Hlaws Hpb_hd Hsp_hd Hsh_hd (iv :: ivs) Hivs_hd sn0 ys sn1 Hhd sm sm1 st0 Heq0 Hnn0 Hev_hd)
          as [st1 [Ht_hd [Heq1 Hnn1]]].
        destruct (IH sn1 zs sn2 Htl Hsp_tl Hsh_tl Hivs_tl Hpb_tl (fun x Hx => Hdb x (or_intror Hx)) sm1 sm' st1 Heq1 Hnn1 Hev_tl)
          as [st2 [Ht_tl [Heq2 Hnn2]]].
        exists st2. split; [econstructor; eassumption | split; [exact Heq2 | exact Hnn2]]. }
    assert (Hiter_ref :
      forall rem k sm sm' st0,
        eval_mosaic_for_iter is_vmem shapes hw iv l s k rem body' sm sm' ->
        tile_state_equiv sm st0 ->
        (forall v, In v ivs -> exists z, tes_env sm v = Some z /\ (0 <= z)%Z) ->
        exists st1,
          eval_tile_for_iter hw iv l s k rem body st0 st1 /\
          tile_state_equiv sm' st1 /\
          (forall v, In v ivs -> exists z, tes_env sm' v = Some z /\ (0 <= z)%Z)).
    { induction rem as [|rem' IHr]; intros k0 sm sm' st0 Hrun Heq0 Hnn0.
      - inversion Hrun; subst.
        exists st0. split; [apply EvalForDone | split; [exact Heq0 | exact Hnn0]].
      - inversion Hrun as [|? ? ? ? ? ? ? sm1 ? Hbm Hrm]; subst.
        assert (Heq_k : tile_state_equiv
                          (state_env_set sm iv (l + Z.of_nat k0 * s)%Z)
                          (state_env_set st0 iv (l + Z.of_nat k0 * s)%Z)).
        { destruct Heq0 as [He1 [He2 [He3 [He4 [He5 [He6 He7]]]]]].
          repeat split; cbn; try assumption.
          intro v. unfold env_set. destruct (String.eqb v iv); [reflexivity | apply He1]. }
        assert (Hnn_k : forall v, In v (iv :: ivs) ->
                  exists z, tes_env (state_env_set sm iv (l + Z.of_nat k0 * s)%Z) v = Some z /\ (0 <= z)%Z).
        { intros v [<- | Hin]; cbn; unfold env_set.
          - rewrite String.eqb_refl. exists (l + Z.of_nat k0 * s)%Z. split; [reflexivity | nia].
          - destruct (String.eqb_spec v iv);
              [exists (l + Z.of_nat k0 * s)%Z; split; [reflexivity | nia]
              | exact (Hnn0 v Hin)]. }
        destruct (Hbody_ref _ _ _ Heq_k Hnn_k Hbm) as [st1 [Hb1 [Heq1 Hnn1]]].
        assert (Hnn1_sub : forall v, In v ivs -> exists z, tes_env sm1 v = Some z /\ (0 <= z)%Z)
          by (intros v Hv; exact (Hnn1 v (or_intror Hv))).
        destruct (IHr (S k0) _ _ _ Hrm Heq1 Hnn1_sub) as [st2 [Hr2 [Heq2 Hnn2]]].
        exists st2. split; [eapply EvalForStep; eassumption | split; [exact Heq2 | exact Hnn2]]. }
    lazymatch goal with
    | Hiter : eval_mosaic_for_iter is_vmem shapes hw iv l s 0%nat _ body' st st_mos |- _ =>
        destruct (Hiter_ref _ 0%nat st st_mos st_t Hiter Heq Hnn) as [st_t' [Ht_iter [Heq' Hnn']]];
        exists st_t'; split; [|split; [exact Heq' | exact Hnn']];
        eapply EvalFor;
          [apply tix_eval_const_sound; exact Elo
          | apply tix_eval_const_sound; exact Ehi
          | apply tix_eval_const_sound; exact Estep
          | exact Hspos
          | exact Ht_iter]
    end.
  - (* TsHbmLoad *)
    destruct (is_hbm_refb src) eqn:Hsrc_hbm; [|discriminate].
    cbn [negb] in Hlow.
    destruct (zero_pad && negb (match tr_slices dst with [] => true | _ => false end))
      eqn:Hzp_ok; [discriminate|].
    destruct (tile_slices_match_dims_mosb (tr_slices src) p_len f_len &&
              tile_slices_match_dims_mosb (tr_slices dst) p_len f_len)
      eqn:Hsl_ok; [|discriminate].
    apply Bool.andb_true_iff in Hsl_ok as [Hsl_src Hsl_dst].
    destruct (tile_ref_tile_id_name dst) as [[dst_tid dst_v]|] eqn:Hdst_t; [|discriminate].
    destruct (lookup_tpu_placement pl dst_tid) as [buf|] eqn:Hbuf; [|discriminate].
    destruct (map_option lower_slice_mos (tr_slices src)) as [src_idx|] eqn:Hsrc_idx; [|discriminate].
    destruct (lower_vmem_idx_mos dst f_len) as [dst_idx|] eqn:Hdst_idx; [|discriminate].
    injection Hlow as <- <-.
    destruct src as [src_id src_sls]. cbn in Hsrc_hbm.
    destruct src_id as [hbm_id hbm_v | | |]; try discriminate.
    destruct dst as [dst_id dst_sls]. cbn in Hdst_t.
    destruct dst_id as [|dtid dv| |]; try discriminate.
    injection Hdst_t as <- <-.
    cbn [tile_stmt_mos_spaces_okb tr_id tile_buf_ref_name] in Hsp.
    apply Bool.andb_true_iff in Hsp as [Hsrc_notv Hdst_v].
    apply Bool.negb_true_iff in Hsrc_notv.
    destruct zero_pad; cbn [app] in Hev.
    + destruct dst_sls; [|cbn in Hzp_ok; discriminate].
      inversion Hev as [|? ? ? st1 ? Hz Hrest]; subst.
      inversion Hz; subst.
      inversion Hrest as [|? ? ? st2 ? Hdma Hrest2]; subst.
      inversion Hrest2 as [|? ? ? st3 ? Hwait Hnil]; subst.
      inversion Hnil; subst. inversion Hwait; subst.
      inversion Hdma; subst; try congruence.
      lazymatch goal with
      | Hs_il : eval_mosaic_idx_list _ src_idx = Some ?so,
        Hd_il : eval_mosaic_idx_list _ dst_idx = Some ?do0,
        Hs_off : mosaic_idx_2d_offset ?so = (?sr0, ?sc0),
        Hd_off : mosaic_idx_2d_offset ?do0 = (?dr0, ?dc0) |- _ =>
          destruct (eval_tile_slices_mos_sound (tes_env st) (tes_pid st) src_sls p_len f_len
                      src_idx so Hsl_src Hsrc_idx Hs_il) as [s_axs [Hs_ev Hs_win]];
          destruct (eval_vmem_idx_mos_sound (tes_env st) (tes_pid st)
                      (mk_tile_ref (TbrTile dtid dv) []) p_len f_len dst_idx do0
                      Hsl_dst Hdst_idx Hd_il) as [d_axs [Hd_ev Hd_win]];
          rewrite Hs_off in Hs_win; rewrite Hd_off in Hd_win;
          specialize (Hs_win (tes_hbm_row_stride st hbm_v));
          specialize (Hd_win []);
          destruct (slices_2d_window_strided (tes_hbm_row_stride st hbm_v) 0%nat s_axs)
            as [[[sr0' sc0'] srl] scl] eqn:Esw;
          destruct Hs_win as [-> [-> [Hsrl Hscl]]];
          cbn in Hd_ev; injection Hd_ev as <-; cbn in Hd_win;
          destruct Hd_win as [<- [<- _]];
          assert (Hr_src : eval_ref_read st (mk_tile_ref (TbrHbm hbm_id hbm_v) src_sls) =
                           Some (fun i j =>
                                   let in_r := match srl with Some rl => (i <? rl)%nat | None => true end in
                                   let in_c := match scl with Some cl => (j <? cl)%nat | None => true end in
                                   if in_r && in_c then tes_hbm st hbm_v (sr0 + i)%nat (sc0 + j)%nat else 0%Z))
            by (unfold eval_ref_read; cbn; rewrite Hs_ev, Esw; reflexivity);
          eassert (Hw_dst : eval_ref_write st (mk_tile_ref (TbrTile dtid dv) []) None _ = Some _)
            by reflexivity;
          eapply Hlift;
            [ eapply EvalHbmLoadZeroPad; [exact Hr_src | exact Hw_dst]
            | repeat split; try (intros; reflexivity);
              intros nm i j; unfold sbuf_set, grid_map_set, mosaic_write_window, tile_grid_zero;
              cbn [tes_sbuf tes_hbm];
              destruct (String.eqb_spec nm dv); [|reflexivity];
              rewrite !Nat.sub_0_r, !Nat.add_0_l, String.eqb_refl;
              destruct srl as [rl|]; [subst rl|];
              (destruct scl as [cl|]; [subst cl|]);
              destruct (i <? p_len)%nat, (j <? Nat.max 1%nat f_len)%nat; reflexivity
            | exact Hnn ]
      end.
    + inversion Hev as [|? ? ? st2 ? Hdma Hrest2]; subst.
      inversion Hrest2 as [|? ? ? st3 ? Hwait Hnil]; subst.
      inversion Hnil; subst. inversion Hwait; subst.
      inversion Hdma; subst; try congruence.
      lazymatch goal with
      | Hs_il : eval_mosaic_idx_list _ src_idx = Some ?so,
        Hd_il : eval_mosaic_idx_list _ dst_idx = Some ?do0,
        Hs_off : mosaic_idx_2d_offset ?so = (?sr0, ?sc0),
        Hd_off : mosaic_idx_2d_offset ?do0 = (?dr0, ?dc0) |- _ =>
          destruct (eval_tile_slices_mos_sound (tes_env st) (tes_pid st) src_sls p_len f_len
                      src_idx so Hsl_src Hsrc_idx Hs_il) as [s_axs [Hs_ev Hs_win]];
          destruct (eval_vmem_idx_mos_sound (tes_env st) (tes_pid st)
                      (mk_tile_ref (TbrTile dtid dv) dst_sls) p_len f_len dst_idx do0
                      Hsl_dst Hdst_idx Hd_il) as [d_axs [Hd_ev Hd_win]];
          rewrite Hs_off in Hs_win; rewrite Hd_off in Hd_win;
          specialize (Hs_win (tes_hbm_row_stride st hbm_v));
          specialize (Hd_win []);
          destruct (slices_2d_window_strided (tes_hbm_row_stride st hbm_v) 0%nat s_axs)
            as [[[sr0' sc0'] srl] scl] eqn:Esw;
          destruct Hs_win as [-> [-> [Hsrl Hscl]]];
          destruct (slices_2d_window_strided [] 0%nat d_axs) as [[[dr0' dc0'] drl] dcl] eqn:Edw;
          destruct Hd_win as [-> [-> [Hdrl Hdcl]]];
          set (g_src := fun i j =>
                 let in_r := match srl with Some rl => (i <? rl)%nat | None => true end in
                 let in_c := match scl with Some cl => (j <? cl)%nat | None => true end in
                 if in_r && in_c then tes_hbm st hbm_v (sr0 + i)%nat (sc0 + j)%nat else 0%Z);
          assert (Hr_src : eval_ref_read st (mk_tile_ref (TbrHbm hbm_id hbm_v) src_sls) = Some g_src)
            by (unfold eval_ref_read; cbn; rewrite Hs_ev, Esw; reflexivity);
          assert (Hw_dst : exists st_mid,
                    eval_ref_write st (mk_tile_ref (TbrTile dtid dv) dst_sls)
                      (Some (p_len, Nat.max 1%nat f_len)) g_src = Some st_mid /\
                    tile_state_equiv
                      (sbuf_set st dv
                         (mosaic_write_window (tes_sbuf st dv)
                            (fun i j => tes_hbm st hbm_v (sr0 + i)%nat (sc0 + j)%nat)
                            dr0 dc0 (Some (p_len, Nat.max 1%nat f_len))))
                      st_mid)
            by (cbn [tr_slices] in Hd_ev; unfold eval_ref_write; cbn; rewrite Hd_ev, Edw;
                eexists; split; [reflexivity|];
                repeat split; try (intros; reflexivity);
                intros nm i j; unfold sbuf_set, grid_map_set; cbn;
                destruct (String.eqb_spec nm dv); [|reflexivity];
                apply (mosaic_dma_write_equiv (tes_sbuf st dv) g_src
                         (fun i0 j0 => tes_hbm st hbm_v (sr0 + i0)%nat (sc0 + j0)%nat)
                         dr0 dc0 drl dcl p_len (Nat.max 1%nat f_len) Hdrl Hdcl);
                intros i0 j0 Hi0 Hj0; unfold g_src;
                apply Nat.ltb_lt in Hi0; apply Nat.ltb_lt in Hj0;
                destruct srl as [rl|]; [subst rl; rewrite Hi0|];
                (destruct scl as [cl|]; [subst cl; rewrite Hj0|]); reflexivity);
          destruct Hw_dst as [st_mid [Hw_mid Heq_mid]];
          apply (Hlift st_mid);
            [eapply EvalHbmLoadNoPad; eassumption | exact Heq_mid | exact Hnn]
      end.
  - (* TsHbmStore *)
    destruct (is_hbm_refb dst) eqn:Hdst_hbm; [|discriminate].
    cbn [negb] in Hlow.
    destruct (tile_slices_match_dims_mosb (tr_slices src) p_len f_len &&
              tile_slices_match_dims_mosb (tr_slices dst) p_len f_len)
      eqn:Hsl_ok; [|discriminate].
    apply Bool.andb_true_iff in Hsl_ok as [Hsl_src Hsl_dst].
    destruct (tile_ref_tile_id_name src) as [[src_tid src_v]|] eqn:Hsrc_t; [|discriminate].
    destruct (lookup_tpu_placement pl src_tid) as [buf|] eqn:Hbuf; [|discriminate].
    destruct (lower_vmem_idx_mos src f_len) as [src_idx|] eqn:Hsrc_idx; [|discriminate].
    destruct (map_option lower_slice_mos (tr_slices dst)) as [dst_idx|] eqn:Hdst_idx; [|discriminate].
    injection Hlow as <- <-.
    destruct dst as [dst_id dst_sls]. cbn in Hdst_hbm.
    destruct dst_id as [hbm_id hbm_v | | |]; try discriminate.
    destruct src as [src_id src_sls]. cbn in Hsrc_t.
    destruct src_id as [|stid sv| |]; try discriminate.
    injection Hsrc_t as <- <-.
    cbn [tile_stmt_mos_spaces_okb tr_id tile_buf_ref_name] in Hsp.
    apply Bool.andb_true_iff in Hsp as [Hsrc_v Hdst_notv].
    apply Bool.negb_true_iff in Hdst_notv.
    inversion Hev as [|? ? ? st2 ? Hdma Hrest2]; subst.
    inversion Hrest2 as [|? ? ? st3 ? Hwait Hnil]; subst.
    inversion Hnil; subst. inversion Hwait; subst.
    inversion Hdma; subst; try congruence.
    lazymatch goal with
    | Hs_il : eval_mosaic_idx_list _ src_idx = Some ?so,
      Hd_il : eval_mosaic_idx_list _ dst_idx = Some ?do0,
      Hs_off : mosaic_idx_2d_offset ?so = (?sr0, ?sc0),
      Hd_off : mosaic_idx_2d_offset ?do0 = (?dr0, ?dc0) |- _ =>
        destruct (eval_vmem_idx_mos_sound (tes_env st) (tes_pid st)
                    (mk_tile_ref (TbrTile stid sv) src_sls) p_len f_len src_idx so
                    Hsl_src Hsrc_idx Hs_il) as [s_axs [Hs_ev Hs_win]];
        destruct (eval_tile_slices_mos_sound (tes_env st) (tes_pid st) dst_sls p_len f_len
                    dst_idx do0 Hsl_dst Hdst_idx Hd_il) as [d_axs [Hd_ev Hd_win]];
        rewrite Hs_off in Hs_win; rewrite Hd_off in Hd_win;
        specialize (Hs_win []);
        specialize (Hd_win (tes_hbm_row_stride st hbm_v));
        destruct (slices_2d_window_strided [] 0%nat s_axs) as [[[sr0' sc0'] srl] scl] eqn:Esw;
        destruct Hs_win as [-> [-> [Hsrl Hscl]]];
        destruct (slices_2d_window_strided (tes_hbm_row_stride st hbm_v) 0%nat d_axs)
          as [[[dr0' dc0'] drl] dcl] eqn:Edw;
        destruct Hd_win as [-> [-> [Hdrl Hdcl]]];
        set (g_src := fun i j =>
               let in_r := match srl with Some rl => (i <? rl)%nat | None => true end in
               let in_c := match scl with Some cl => (j <? cl)%nat | None => true end in
               if in_r && in_c then tes_sbuf st sv (sr0 + i)%nat (sc0 + j)%nat else 0%Z);
        assert (Hr_src : eval_ref_read st (mk_tile_ref (TbrTile stid sv) src_sls) = Some g_src)
          by (cbn [tr_slices] in Hs_ev; unfold eval_ref_read; cbn; rewrite Hs_ev, Esw; reflexivity);
        assert (Hw_dst : exists st_mid,
                  eval_ref_write st (mk_tile_ref (TbrHbm hbm_id hbm_v) dst_sls)
                    (Some (p_len, Nat.max 1%nat f_len)) g_src = Some st_mid /\
                  tile_state_equiv
                    (hbm_set st hbm_v
                       (mosaic_write_window (tes_hbm st hbm_v)
                          (fun i j => tes_sbuf st sv (sr0 + i)%nat (sc0 + j)%nat)
                          dr0 dc0 (Some (p_len, Nat.max 1%nat f_len))))
                    st_mid)
          by (unfold eval_ref_write; cbn; rewrite Hd_ev, Edw;
              eexists; split; [reflexivity|];
              repeat split; try (intros; reflexivity);
              intros nm i j; unfold hbm_set, grid_map_set; cbn;
              destruct (String.eqb_spec nm hbm_v); [|reflexivity];
              apply (mosaic_dma_write_equiv (tes_hbm st hbm_v) g_src
                       (fun i0 j0 => tes_sbuf st sv (sr0 + i0)%nat (sc0 + j0)%nat)
                       dr0 dc0 drl dcl p_len (Nat.max 1%nat f_len) Hdrl Hdcl);
              intros i0 j0 Hi0 Hj0; unfold g_src;
              apply Nat.ltb_lt in Hi0; apply Nat.ltb_lt in Hj0;
              destruct srl as [rl|]; [subst rl; rewrite Hi0|];
              (destruct scl as [cl|]; [subst cl; rewrite Hj0|]); reflexivity);
        destruct Hw_dst as [st_mid [Hw_mid Heq_mid]];
        apply (Hlift st_mid);
          [eapply EvalHbmStore; eassumption | exact Heq_mid | exact Hnn]
    end.
  - (* TsContraction *)
    destruct (tile_dtype_eqb in_dt TileBF16 && negb double_row) eqn:Hbf; [|discriminate].
    apply Bool.andb_true_iff in Hbf as [Hdt Hdr].
    apply tile_dtype_eqb_eq in Hdt. subst in_dt.
    apply Bool.negb_true_iff in Hdr. subst double_row.
    cbn [negb] in Hlow.
    destruct lhs as [lid lsls], rhs as [rid rsls], acc_ref as [aid asls].
    destruct lid as [|ltid lv| |], lsls; try discriminate.
    destruct rid as [|rtid rv| |], rsls; try discriminate.
    destruct aid as [|atid av| |], asls; try discriminate.
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hmm Hnil]; subst.
    inversion Hnil; subst. inversion Hmm; subst.
    assert (Hacc_in : match acc with TamOnLoopIv iv => string_inb iv ivs = true | _ => True end)
      by (destruct acc; cbn in Hivs; [exact I | exact I | exact Hivs]).
    lazymatch goal with
    | Hacc : eval_mosaic_accum _ _ = Some _,
      Hmt : thw_matmul _ _ _ _ _ _ _ _ _ _ = Some _ |- _ =>
        rewrite (eval_mosaic_accum_acc_mos ivs _ acc Hnn Hacc_in) in Hacc;
        eapply Hlift;
          [ eapply EvalContraction; [exact Hacc | reflexivity | reflexivity | reflexivity | exact Hmt | reflexivity]
          | apply tile_state_equiv_refl
          | exact Hnn ]
    end.
  - (* TsTranspose *)
    destruct (dt_mos dt) as [mdt|] eqn:Hmdt; [|discriminate].
    destruct src as [sid ssls], dst as [did dsls].
    destruct sid as [|stid sv| |], ssls; try discriminate.
    destruct did as [|dtid dv| |], dsls; try discriminate.
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Htr Hnil]; subst.
    inversion Hnil; subst. inversion Htr; subst.
    assert (Hnotfp8 : dt <> TileF8E4M3) by (destruct dt; cbn in Hmdt; discriminate).
    assert (Hbe_ex : pol = TilePolicyExact -> bit_exact = true)
      by (intro Hp; destruct (Hpol Hp) as [H1 _]; exact H1).
    lazymatch goal with
    | Ht : thw_transpose _ _ _ _ _ _ = Some _ |- _ =>
        rewrite (mhl_transpose_bit_exact pol hw Hlaws bit_exact dt rows cols _ Hbe_ex Hnotfp8) in Ht;
        eapply Hlift;
          [ eapply EvalTranspose; [reflexivity | exact Ht | reflexivity]
          | apply tile_state_equiv_refl
          | exact Hnn ]
    end.
  - (* TsRowReduce *)
    destruct (Nat.eqb axis 0%nat || Nat.eqb axis 1%nat) eqn:Hax; [|discriminate].
    cbn [negb] in Hlow.
    destruct src as [sid ssls], dst as [did dsls].
    destruct sid as [|stid sv| |], ssls; try discriminate.
    destruct did as [|dtid dv| |], dsls; try discriminate.
    injection Hlow as <- <-.
    inversion Hev as [|? ? ? st1 ? Hrd Hnil]; subst.
    inversion Hnil; subst. inversion Hrd; subst;
      lazymatch goal with
      | Hpw : grid_pointwise_ok _ _ _ |- _ =>
          rewrite mosaic_red_to_tile_red_mos in Hpw;
          eapply Hlift;
            [ first [ eapply EvalRowReduceAxis1; [reflexivity | exact Hpw | reflexivity]
                    | eapply EvalRowReduceAxis0; [reflexivity | exact Hpw | reflexivity] ]
            | apply tile_state_equiv_refl
            | exact Hnn ]
      end.
  - (* TsBroadcastRow *)
    destruct (dt_mos dt) as [mdt|] eqn:Hmdt; [|discriminate].
    destruct src as [sid ssls], dst as [did dsls].
    destruct sid as [|stid sv| |], ssls; try discriminate.
    destruct did as [|dtid dv| |], dsls; try discriminate.
    cbn [tile_ref_unsliced_tile_id_name tr_id tr_slices] in Hlow.
    injection Hlow as <- <-.
    cbn [tile_stmt_mos_shapes_okb tr_id tile_buf_ref_name] in Hsh.
    inversion Hev as [|? ? ? st1 ? Hun Hnil]; subst.
    inversion Hnil; subst. inversion Hun; subst.
    lazymatch goal with
    | Hpw : grid_pointwise_ok (Some (p, f)) _ ?go |- _ =>
        assert (Hgo_eq : forall r c, (r < p)%nat /\ (c < f)%nat ->
                  go r c = thw_bcast_row hw p f (tes_sbuf st sv) r c)
          by (intros r c [Hr Hc];
              specialize (Hpw r c Hr Hc); cbn beta in Hpw;
              cbn [eval_mosaic_unary_op] in Hpw;
              rewrite (mos_shape_row_vec_read_eq shapes (Some (p, f)) sv _ r c Hsh (conj Hr Hc)) in Hpw;
              rewrite (mhl_uop_copy pol hw Hlaws) in Hpw;
              injection Hpw as Hpw_eq;
              rewrite <- Hpw_eq;
              symmetry; exact (mhl_bcast_row pol hw Hlaws p f (tes_sbuf st sv) r c Hr Hc));
        destruct (mosaic_write_window_ref_write_equiv_ext st dtid dv (Some (p, f))
                    go (thw_bcast_row hw p f (tes_sbuf st sv)) Hgo_eq)
          as [st_mid [Hw_m Heq_m]];
        apply (Hlift st_mid);
          [ eapply EvalBroadcastRow; [reflexivity | exact Hw_m]
          | exact Heq_m
          | exact Hnn ]
    end.
  - (* TsElemBinary *)
    destruct lhs as [lid lsls], rhs as [rid rsls], dst as [did dsls].
    destruct lid as [|ltid lv| |], lsls; try discriminate.
    destruct rid as [|rtid rv| |], rsls; try discriminate.
    destruct did as [|dtid dv| |], dsls; try discriminate.
    injection Hlow as <- <-.
    cbn [tile_stmt_mos_shapes_okb tr_id tile_buf_ref_name] in Hsh.
    apply Bool.andb_true_iff in Hsh as [Hsh_l Hsh_r].
    inversion Hev as [|? ? ? st1 ? Hbin Hnil]; subst.
    inversion Hnil; subst. inversion Hbin; subst.
    lazymatch goal with
    | Hpw : grid_pointwise_ok _ _ ?go |- _ =>
        rewrite mosaic_bin_to_tile_bin_mos in Hpw;
        assert (Hpw' : grid_pointwise_ok dims_opt
                         (fun r c => thw_bin_op hw bop (tes_sbuf st lv r c) (tes_sbuf st rv r c)) go)
          by (destruct dims_opt as [[p f]|];
              [ intros r c Hr Hc;
                specialize (Hpw r c Hr Hc); cbn beta in Hpw;
                rewrite (mos_shape_no_bcast_read_eq shapes (Some (p, f)) lv _ r c Hsh_l (conj Hr Hc)) in Hpw;
                rewrite (mos_shape_no_bcast_read_eq shapes (Some (p, f)) rv _ r c Hsh_r (conj Hr Hc)) in Hpw;
                exact Hpw
              | intros r c;
                specialize (Hpw r c); cbn beta in Hpw;
                rewrite (mos_shape_no_bcast_read_eq shapes None lv _ r c Hsh_l I) in Hpw;
                rewrite (mos_shape_no_bcast_read_eq shapes None rv _ r c Hsh_r I) in Hpw;
                exact Hpw ]);
        destruct (mosaic_write_window_ref_write_equiv st dtid dv dims_opt go) as [st_mid [Hw_m Heq_m]];
        apply (Hlift st_mid);
          [ eapply EvalElemBinary; [reflexivity | reflexivity | exact Hpw' | exact Hw_m]
          | exact Heq_m
          | exact Hnn ]
    end.
  - (* TsElemScalar *)
    destruct src as [sid ssls], dst as [did dsls].
    destruct sid as [|stid sv| |], ssls; try discriminate.
    destruct did as [|dtid dv| |], dsls; try discriminate.
    cbn [tile_ref_unsliced_tile_id_name tr_id tr_slices] in Hlow.
    destruct (lower_scalar_step_mos stid sv dtid dv op0 c0 dims_opt) as [ms0|] eqn:Hms0; [|discriminate].
    cbn [tile_stmt_mos_shapes_okb tr_id tile_buf_ref_name] in Hsh.
    apply Bool.andb_true_iff in Hsh as [Hsh0 Hsh1].
    assert (Hpol_c0 : pol = TilePolicyExact -> tile_scalar_mos_exact_okb c0 = true)
      by (intro Hp; destruct (Hpol Hp) as [_ H2]; cbn in H2; apply Bool.andb_true_iff in H2; tauto).
    destruct op1_opt as [[op1 c1]|].
    + destruct (match c1 with
                | TscRef r1 => negb (String.eqb dv (tile_buf_ref_name (tr_id r1)))
                | _ => true
                end) eqn:Hna; [|discriminate].
      destruct (lower_scalar_step_mos dtid dv dtid dv op1 c1 dims_opt) as [ms1|] eqn:Hms1; [|discriminate].
      assert (Hpol_c1 : pol = TilePolicyExact -> tile_scalar_mos_exact_okb c1 = true)
        by (intro Hp; destruct (Hpol Hp) as [_ H2]; cbn in H2; apply Bool.andb_true_iff in H2; tauto).
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hs1 Hrest]; subst.
      inversion Hrest as [|? ? ? st2 ? Hs2 Hnil]; subst.
      inversion Hnil; subst.
      destruct (eval_lower_scalar_step_mos_sound pol is_vmem shapes hw st stid sv dtid dv op0 c0 dims_opt ms0 st1
                  Hlaws Hpol_c0 Hsh0 Hms0 Hs1) as [sc0 [g1 [Hc0_row [Hpw1 Hst1]]]].
      destruct (eval_lower_scalar_step_mos_sound pol is_vmem shapes hw st1 dtid dv dtid dv op1 c1 dims_opt ms1 st_mos
                  Hlaws Hpol_c1 Hsh1 Hms1 Hs2) as [sc1 [g2 [Hc1_row1 [Hpw2 Hst2]]]].
      assert (Hc1_row : eval_tile_scalar_row hw st c1 = Some sc1).
      { subst st1. destruct c1 as [| | | r1]; try exact Hc1_row1.
        destruct r1 as [r1_id r1_sls].
        cbn [tr_id tile_buf_ref_name] in Hna.
        apply Bool.negb_true_iff in Hna. apply String.eqb_neq in Hna.
        unfold eval_tile_scalar_row, eval_ref_read in Hc1_row1 |- *.
        cbn [tes_env tes_pid tr_id tr_slices] in Hc1_row1 |- *.
        destruct r1_id as [h_id h_nm | t_id t_nm | a_id a_nm | sp_id sp_nm];
          cbn [read_buf_grid tes_hbm tes_sbuf tes_psum] in Hc1_row1 |- *; try exact Hc1_row1.
        unfold sbuf_set, grid_map_set in Hc1_row1. cbn [tes_sbuf] in Hc1_row1.
        assert (Hne_t : String.eqb t_nm dv = false) by (apply String.eqb_neq; intro H; apply Hna; symmetry; exact H).
        rewrite Hne_t in Hc1_row1. exact Hc1_row1. }
      assert (Hpw_all : grid_pointwise_ok dims_opt
                          (fun r c =>
                             match thw_bin_op hw op0 (tes_sbuf st sv r c) (sc0 r) with
                             | Some mid => thw_bin_op hw op1 mid (sc1 r)
                             | None => None
                             end) g2).
      { subst st1.
        destruct dims_opt as [[p f]|].
        - intros r c Hr Hc.
          specialize (Hpw1 r c Hr Hc). specialize (Hpw2 r c Hr Hc).
          rewrite Hpw1. unfold sbuf_set, grid_map_set, mosaic_write_window in Hpw2.
          cbn [tes_sbuf] in Hpw2. rewrite !Nat.add_0_l, String.eqb_refl in Hpw2.
          apply Nat.ltb_lt in Hr. apply Nat.ltb_lt in Hc.
          rewrite Hr, Hc, !Nat.sub_0_r in Hpw2. cbn in Hpw2. exact Hpw2.
        - intros r c.
          specialize (Hpw1 r c). specialize (Hpw2 r c).
          rewrite Hpw1. unfold sbuf_set, grid_map_set, mosaic_write_window in Hpw2.
          cbn in Hpw2. rewrite String.eqb_refl, !Nat.sub_0_r in Hpw2. exact Hpw2. }
      subst st_mos st1.
      destruct (mosaic_write_window_twice_ref_write_equiv st dtid dv dims_opt g1 g2)
        as [st_mid [Hw_m Heq_m]].
      apply (Hlift st_mid);
        [ eapply EvalElemScalar2; [reflexivity | exact Hc0_row | exact Hc1_row | exact Hpw_all | exact Hw_m]
        | exact Heq_m
        | exact Hnn ].
    + injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hs1 Hnil]; subst.
      inversion Hnil; subst.
      destruct (eval_lower_scalar_step_mos_sound pol is_vmem shapes hw st stid sv dtid dv op0 c0 dims_opt ms0 st_mos
                  Hlaws Hpol_c0 Hsh0 Hms0 Hs1) as [sc0 [go [Hc0_row [Hpw1 Hst1]]]].
      subst st_mos.
      destruct (mosaic_write_window_ref_write_equiv st dtid dv dims_opt go) as [st_mid [Hw_m Heq_m]].
      apply (Hlift st_mid);
        [ eapply EvalElemScalar1; [reflexivity | exact Hc0_row | exact Hpw1 | exact Hw_m]
        | exact Heq_m
        | exact Hnn ].
  - (* TsFillScalar *)
    destruct dst as [did dsls].
    destruct did as [|dtid dv| |], dsls; try discriminate.
    cbn [tile_ref_unsliced_tile_id_name tr_id tr_slices] in Hlow.
    destruct (lower_scalar_mos c0) as [mf0|] eqn:Hmf0.
    + assert (Hpol_c0 : pol = TilePolicyExact -> tile_scalar_mos_exact_okb c0 = true)
        by (intro Hp; destruct (Hpol Hp) as [_ H2]; destruct c0; try discriminate; exact H2).
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hfill Hnil]; subst.
      inversion Hnil; subst. inversion Hfill; subst.
      lazymatch goal with
      | Hf : eval_mosaic_float hw mf0 = Some ?v0 |- _ =>
          rewrite (eval_lower_scalar_mos_sound pol hw st c0 mf0 Hlaws Hpol_c0 Hmf0) in Hf;
          destruct (mosaic_write_window_ref_write_equiv st dtid dv dims_opt (fun _ _ => v0))
            as [st_mid [Hw_m Heq_m]];
          apply (Hlift st_mid);
            [ eapply EvalFillScalar; [exact Hf | exact Hw_m]
            | exact Heq_m
            | exact Hnn ]
      end.
    + destruct c0 as [| | | r_sc]; try discriminate.
      destruct r_sc as [sid ssls].
      destruct sid as [|stid sv| |], ssls; try discriminate.
      cbn [tile_ref_unsliced_tile_id_name tr_id tr_slices] in Hlow.
      injection Hlow as <- <-.
      cbn [tile_stmt_mos_shapes_okb tr_id tile_buf_ref_name] in Hsh.
      inversion Hev as [|? ? ? st1 ? Hun Hnil]; subst.
      inversion Hnil; subst. inversion Hun; subst.
      lazymatch goal with
      | Hpw : grid_pointwise_ok dims_opt _ ?go |- _ =>
          assert (Hgo_eq : forall r c,
                    (match dims_opt with Some (p, f) => (r < p)%nat /\ (c < f)%nat | None => True end) ->
                    go r c = tes_sbuf st sv 0%nat 0%nat)
            by (destruct dims_opt as [[p f]|];
                [ intros r c [Hr Hc];
                  specialize (Hpw r c Hr Hc); cbn beta in Hpw;
                  cbn [eval_mosaic_unary_op] in Hpw;
                  rewrite (mos_shape_scalar_read_eq shapes (Some (p, f)) sv _ r c Hsh (conj Hr Hc)) in Hpw;
                  rewrite (mhl_uop_copy pol hw Hlaws) in Hpw;
                  injection Hpw as Hpw_eq; symmetry; exact Hpw_eq
                | intros r c _;
                  specialize (Hpw r c); cbn beta in Hpw;
                  cbn [eval_mosaic_unary_op] in Hpw;
                  rewrite (mos_shape_scalar_read_eq shapes None sv _ r c Hsh I) in Hpw;
                  rewrite (mhl_uop_copy pol hw Hlaws) in Hpw;
                  injection Hpw as Hpw_eq; symmetry; exact Hpw_eq ]);
          destruct (mosaic_write_window_ref_write_equiv_ext st dtid dv dims_opt
                      go (fun _ _ => tes_sbuf st sv 0%nat 0%nat) Hgo_eq)
            as [st_mid [Hw_m Heq_m]];
          apply (Hlift st_mid);
            [ eapply EvalFillScalar; [reflexivity | exact Hw_m]
            | exact Heq_m
            | exact Hnn ]
      end.
  - (* TsElemLut *)
    destruct src as [sid ssls], dst as [did dsls].
    destruct sid as [|stid sv| |], ssls; try discriminate.
    destruct did as [|dtid dv| |], dsls; try discriminate.
    destruct (lut_mos lop) as [muop|] eqn:Hmuop; [|discriminate].
    destruct (lower_dom_mos domain_opt) as [dom'|] eqn:Hdom; [|discriminate].
    assert (Hpol_b : pol = TilePolicyBounded)
      by (destruct pol; [exfalso; destruct (Hpol eq_refl) as [H1 _]; discriminate | reflexivity]).
    assert (Hmuop_eval : forall x, eval_mosaic_unary_op hw muop x = thw_lut_op hw lop None x).
    { destruct lop; cbn in Hmuop; try discriminate; injection Hmuop as <-; intro; reflexivity. }
    cbn [tile_stmt_mos_shapes_okb tr_id tile_buf_ref_name] in Hsh.
    destruct scale_opt as [sc|].
    + destruct (lower_scalar_mos sc) as [mf|] eqn:Hmf; [|discriminate].
      assert (Hpol_sc : pol = TilePolicyExact -> tile_scalar_mos_exact_okb sc = true)
        by (intro Hp; rewrite Hpol_b in Hp; discriminate).
      injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hsc Hrest]; subst.
      inversion Hrest as [|? ? ? st2 ? Hun Hnil]; subst.
      inversion Hnil; subst.
      inversion Hsc; subst. inversion Hun; subst.
      lazymatch goal with
      | Hsc1 : mosaic_sc_to_tile MscMul = Some _,
        Hf1 : eval_mosaic_float hw mf = Some ?v1,
        Hpw1 : grid_pointwise_ok dims_opt (fun r c => thw_bin_op hw _ (tes_sbuf st sv r c) ?v1) ?g1,
        Hpw2 : grid_pointwise_ok dims_opt (fun r c => eval_mosaic_unary_op hw muop _) ?g2 |- _ =>
          cbn in Hsc1; injection Hsc1 as <-;
          rewrite (eval_lower_scalar_mos_sound TilePolicyBounded hw st sc mf Hlaws Hpol_sc Hmf) in Hf1;
          assert (Hpw_all : grid_pointwise_ok dims_opt
                              (fun r c => thw_lut_op hw lop (Some v1) (tes_sbuf st sv r c)) g2)
            by (destruct dims_opt as [[p f]|];
                [ intros r c Hr Hc;
                  specialize (Hpw1 r c Hr Hc); specialize (Hpw2 r c Hr Hc); cbn beta in Hpw2;
                  rewrite (mos_shape_no_bcast_read_eq shapes (Some (p, f)) dv _ r c Hsh (conj Hr Hc)) in Hpw2;
                  unfold sbuf_set, grid_map_set, mosaic_write_window in Hpw2;
                  cbn [tes_sbuf] in Hpw2; rewrite !Nat.add_0_l, String.eqb_refl in Hpw2;
                  apply Nat.ltb_lt in Hr; apply Nat.ltb_lt in Hc;
                  rewrite Hr, Hc, !Nat.sub_0_r, Hmuop_eval in Hpw2; cbn in Hpw2;
                  rewrite <- (mhl_lut_prescale TilePolicyBounded hw Hlaws eq_refl lop v1 (tes_sbuf st sv r c) (g1 r c) Hpw1);
                  exact Hpw2
                | intros r c;
                  specialize (Hpw1 r c); specialize (Hpw2 r c); cbn beta in Hpw2;
                  rewrite (mos_shape_no_bcast_read_eq shapes None dv _ r c Hsh I) in Hpw2;
                  unfold sbuf_set, grid_map_set, mosaic_write_window in Hpw2;
                  cbn in Hpw2; rewrite String.eqb_refl, !Nat.sub_0_r, Hmuop_eval in Hpw2;
                  rewrite <- (mhl_lut_prescale TilePolicyBounded hw Hlaws eq_refl lop v1 (tes_sbuf st sv r c) (g1 r c) Hpw1);
                  exact Hpw2 ]);
          destruct (mosaic_write_window_twice_ref_write_equiv st dtid dv dims_opt g1 g2)
            as [st_mid [Hw_m Heq_m]];
          assert (Hsc_row : eval_tile_scalar_row_opt hw st (Some sc) = Some (fun _ => Some v1))
            by (destruct sc; try discriminate; cbn in Hf1 |- *; rewrite Hf1; reflexivity);
          apply (Hlift st_mid);
            [ eapply EvalElemLut; [reflexivity | exact Hsc_row | exact Hpw_all | exact Hw_m]
            | exact Heq_m
            | exact Hnn ]
      end.
    + injection Hlow as <- <-.
      inversion Hev as [|? ? ? st1 ? Hun Hnil]; subst.
      inversion Hnil; subst. inversion Hun; subst.
      lazymatch goal with
      | Hpw1 : grid_pointwise_ok dims_opt _ ?g1 |- _ =>
          assert (Hpw : grid_pointwise_ok dims_opt
                          (fun r c => thw_lut_op hw lop None (tes_sbuf st sv r c)) g1)
            by (destruct dims_opt as [[p f]|];
                [intros r c Hr Hc;
                 specialize (Hpw1 r c Hr Hc); cbn beta in Hpw1;
                 rewrite (mos_shape_no_bcast_read_eq shapes (Some (p, f)) sv _ r c Hsh (conj Hr Hc)) in Hpw1;
                 rewrite <- Hmuop_eval; exact Hpw1
                | intros r c;
                  specialize (Hpw1 r c); cbn beta in Hpw1;
                  rewrite (mos_shape_no_bcast_read_eq shapes None sv _ r c Hsh I) in Hpw1;
                  rewrite <- Hmuop_eval; exact Hpw1]);
          destruct (mosaic_write_window_ref_write_equiv st dtid dv dims_opt g1) as [st_mid [Hw_m Heq_m]];
          apply (Hlift st_mid);
            [ eapply EvalElemLut; [reflexivity | reflexivity | exact Hpw | exact Hw_m]
            | exact Heq_m
            | exact Hnn ]
      end.
  - (* TsElemUnaryExact *)
    destruct src as [sid ssls], dst as [did dsls].
    destruct sid as [|stid sv| |], ssls; try discriminate.
    destruct did as [|dtid dv| |], dsls; try discriminate.
    cbn [tile_stmt_mos_shapes_okb tr_id tile_buf_ref_name] in Hsh.
    destruct uop as [| | | | |[]]; cbn in Hlow; try discriminate;
      injection Hlow as <- <-;
      inversion Hev as [|? ? ? st1 ? Hu Hnil]; subst;
      inversion Hnil; subst; inversion Hu; subst;
      lazymatch goal with
      | Hpw : grid_pointwise_ok dims_opt _ ?go |- _ =>
          destruct (mosaic_write_window_ref_write_equiv st dtid dv dims_opt go) as [st_mid [Hw_m Heq_m]];
          apply (Hlift st_mid); [|exact Heq_m | exact Hnn];
          eapply EvalElemUnaryExact; [reflexivity | | exact Hw_m];
          destruct dims_opt as [[p f]|];
            [ intros r c Hr Hc;
              specialize (Hpw r c Hr Hc); cbn beta in Hpw;
              rewrite (mos_shape_no_bcast_read_eq shapes (Some (p, f)) sv _ r c Hsh (conj Hr Hc)) in Hpw;
              try rewrite <- (mhl_uop_square pol hw Hlaws); exact Hpw
            | intros r c;
              specialize (Hpw r c); cbn beta in Hpw;
              rewrite (mos_shape_no_bcast_read_eq shapes None sv _ r c Hsh I) in Hpw;
              try rewrite <- (mhl_uop_square pol hw Hlaws); exact Hpw ]
      end. }
  exact (Hmain (S (tile_stmt_depth s0)) s0 (Nat.lt_succ_diag_r _)).
Qed.

Local Lemma lower_stmts_mos_refines_gen :
  forall pol pl is_vmem shapes hw stmts ivs sem mos_stmts sem',
    mosaic_hw_laws pol hw ->
    tile_stmts_policy_okb pol stmts = true ->
    (pol = TilePolicyExact -> forallb tile_stmt_mos_exact_okb stmts = true) ->
    lower_stmts_mos pl sem stmts = Some (mos_stmts, sem') ->
    tile_stmts_mos_spaces_okb is_vmem stmts = true ->
    tile_stmts_mos_shapes_okb shapes stmts = true ->
    tile_stmts_mos_ivs_okb ivs stmts = true ->
    forall st st_mos st_t,
      tile_state_equiv st st_t ->
      (forall v, In v ivs -> exists z, tes_env st v = Some z /\ (0 <= z)%Z) ->
      eval_mosaic_stmts is_vmem shapes hw st mos_stmts st_mos ->
      exists st_t',
        eval_tile_stmts hw st_t stmts st_t' /\
        tile_state_equiv st_mos st_t' /\
        (forall v, In v ivs -> exists z, tes_env st_mos v = Some z /\ (0 <= z)%Z).
Proof.
  intros pol pl is_vmem shapes hw stmts.
  induction stmts as [|s rest IH];
    intros ivs sem mos_stmts sem' Hlaws Hpol Hmos_ex Hlow Hsp Hsh Hivs st st_mos st_t Heq Hnn Hev.
  - cbn in Hlow. injection Hlow as <- <-. inversion Hev; subst.
    exists st_t. split; [constructor | split; [exact Heq | exact Hnn]].
  - cbn in Hlow.
    destruct (lower_stmt_mos pl sem s) as [[ys sn1]|] eqn:Hs; [|discriminate].
    destruct (lower_stmts_mos pl sn1 rest) as [[zs sn2]|] eqn:Hr; [|discriminate].
    injection Hlow as <- <-.
    apply eval_mosaic_stmts_app in Hev as [st_m1 [Hev_s Hev_r]].
    unfold tile_stmts_mos_spaces_okb in Hsp. cbn in Hsp.
    apply Bool.andb_true_iff in Hsp as [Hsp_s Hsp_r].
    unfold tile_stmts_mos_shapes_okb in Hsh. cbn in Hsh.
    apply Bool.andb_true_iff in Hsh as [Hsh_s Hsh_r].
    unfold tile_stmts_mos_ivs_okb in Hivs. cbn in Hivs.
    apply Bool.andb_true_iff in Hivs as [Hivs_s Hivs_r].
    assert (Hpol_s : pol = TilePolicyExact ->
              tile_stmt_exact_okb s = true /\ tile_stmt_mos_exact_okb s = true).
    { intro Hp. subst pol. cbn in Hpol. apply Bool.andb_true_iff in Hpol as [H1 _].
      specialize (Hmos_ex eq_refl). cbn in Hmos_ex. apply Bool.andb_true_iff in Hmos_ex as [H2 _].
      auto. }
    assert (Hpol_r : tile_stmts_policy_okb pol rest = true)
      by (destruct pol; [cbn in Hpol |- *; apply Bool.andb_true_iff in Hpol; tauto | reflexivity]).
    assert (Hmos_ex_r : pol = TilePolicyExact -> forallb tile_stmt_mos_exact_okb rest = true)
      by (intro Hp; specialize (Hmos_ex Hp); cbn in Hmos_ex; apply Bool.andb_true_iff in Hmos_ex; tauto).
    destruct (eval_tile_stmt_mos_refines_aux pol pl is_vmem shapes hw s Hlaws Hpol_s Hsp_s Hsh_s ivs Hivs_s
                sem ys sn1 Hs st st_m1 st_t Heq Hnn Hev_s) as [st_t1 [Ht_s [Heq1 Hnn1]]].
    destruct (IH ivs sn1 zs sn2 Hlaws Hpol_r Hmos_ex_r Hr Hsp_r Hsh_r Hivs_r st_m1 st_mos st_t1 Heq1 Hnn1 Hev_r)
      as [st_t2 [Ht_r [Heq2 Hnn2]]].
    exists st_t2. split; [econstructor; eassumption | split; [exact Heq2 | exact Hnn2]].
Qed.

Theorem lower_stmts_mos_refines :
  forall pol pl is_vmem shapes hw sem stmts mos_stmts sem' st st',
    mosaic_hw_laws pol hw ->
    tile_stmts_policy_okb pol stmts = true ->
    (pol = TilePolicyExact -> forallb tile_stmt_mos_exact_okb stmts = true) ->
    lower_stmts_mos pl sem stmts = Some (mos_stmts, sem') ->
    tile_stmts_mos_spaces_okb is_vmem stmts = true ->
    tile_stmts_mos_shapes_okb shapes stmts = true ->
    tile_stmts_mos_ivs_okb [] stmts = true ->
    eval_mosaic_stmts is_vmem shapes hw st mos_stmts st' ->
    exists st_t,
      eval_tile_stmts hw st stmts st_t /\
      tile_state_equiv st' st_t.
Proof.
  intros pol pl is_vmem shapes hw sem stmts mos_stmts sem' st st' Hlaws Hpol Hmos_ex Hlow Hsp Hsh Hivs Hev.
  destruct (lower_stmts_mos_refines_gen pol pl is_vmem shapes hw stmts [] sem mos_stmts sem'
              Hlaws Hpol Hmos_ex Hlow Hsp Hsh Hivs st st' st (tile_state_equiv_refl st)
              (fun _ Hin => match Hin with end) Hev)
    as [st_t [Ht [Heq _]]].
  exists st_t. split; assumption.
Qed.

Local Lemma mosaic_strip_waits_flush : forall ps,
  mosaic_strip_waits (mos_flush_waits ps) = [].
Proof.
  induction ps as [|p rest IH]; cbn; [reflexivity | exact IH].
Qed.

Local Lemma mosaic_pipeline_dma_go_strip_of_stmt : forall xs,
  (forall s, In s xs ->
     mosaic_strip_waits_stmt (mosaic_pipeline_dma_stmt s) = mosaic_strip_waits_stmt s) ->
  forall pending,
    mosaic_strip_waits (mosaic_pipeline_dma_go pending xs) = mosaic_strip_waits xs.
Proof.
  intro xs.
  assert (Hlen : forall n xs0,
            (length xs0 <= n)%nat ->
            (forall s, In s xs0 ->
               mosaic_strip_waits_stmt (mosaic_pipeline_dma_stmt s) = mosaic_strip_waits_stmt s) ->
            forall pending,
              mosaic_strip_waits (mosaic_pipeline_dma_go pending xs0) = mosaic_strip_waits xs0).
  { induction n as [|n IH]; intros [|s1 tl] Hle Hall pending;
      [apply mosaic_strip_waits_flush | cbn in Hle; lia | apply mosaic_strip_waits_flush |].
    cbn in Hle.
    destruct s1;
      try (cbn [mosaic_pipeline_dma_go];
           rewrite mosaic_strip_waits_app, mosaic_strip_waits_flush; cbn [app mosaic_strip_waits];
           rewrite (IH tl ltac:(lia) (fun s Hs => Hall s (or_intror Hs))); reflexivity).
    - (* MsEnqueueDma *)
      cbn [mosaic_pipeline_dma_go]. cbv zeta.
      destruct tl as [|s2 rest]; cbv iota.
      + rewrite mosaic_strip_waits_app, mosaic_strip_waits_flush;
          cbn [app mosaic_strip_waits mosaic_pipeline_dma_go].
        rewrite mosaic_strip_waits_flush. reflexivity.
      + cbn [length] in Hle.
        destruct s2; cbv iota;
          try (rewrite mosaic_strip_waits_app, mosaic_strip_waits_flush; cbn [app mosaic_strip_waits];
               rewrite (IH (_ :: rest) ltac:(cbn [length]; lia) (fun s Hs => Hall s (or_intror Hs))); reflexivity).
        match goal with
        | |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b)
        end.
        * rewrite mosaic_strip_waits_app, mosaic_strip_waits_flush;
            cbn [app mosaic_strip_waits mosaic_strip_waits_stmt].
          rewrite (IH rest ltac:(lia) (fun s Hs => Hall s (or_intror (or_intror Hs)))).
          reflexivity.
        * rewrite mosaic_strip_waits_app, mosaic_strip_waits_flush; cbn [app mosaic_strip_waits].
          rewrite (IH (_ :: rest) ltac:(cbn [length]; lia) (fun s Hs => Hall s (or_intror Hs))).
          reflexivity.
    - (* MsFor *)
      cbn [mosaic_pipeline_dma_go].
      rewrite mosaic_strip_waits_app, mosaic_strip_waits_flush; cbn [app mosaic_strip_waits].
      rewrite (Hall _ (or_introl eq_refl)).
      rewrite (IH tl ltac:(lia) (fun s Hs => Hall s (or_intror Hs))).
      reflexivity. }
  exact (Hlen (length xs) xs (Nat.le_refl _)).
Qed.

Local Lemma mosaic_pipeline_dma_go_eq : forall pending xs,
  (fix go (p0 : list mos_pending_dma) (l : list mosaic_stmt) {struct l} : list mosaic_stmt :=
     match l with
     | [] => mos_flush_waits p0
     | (MsEnqueueDma sem bid bytes sv si dv di rows cols as enq) :: tl =>
         let to_flush := filter (fun p => mos_pending_conflicts_stmt p enq) p0 in
         let keep := filter (fun p => negb (mos_pending_conflicts_stmt p enq)) p0 in
         match tl with
         | MsWaitDma sem' :: rest =>
             if Z.eqb sem sem' then
               let entry := mk_mos_pending_dma sem bid sv dv in
               mos_flush_waits to_flush ++ enq :: go (keep ++ [entry]) rest
             else
               mos_flush_waits to_flush ++ enq :: go keep tl
         | _ => mos_flush_waits to_flush ++ enq :: go keep tl
         end
     | MsWaitDma sem :: rest =>
         mos_flush_waits p0 ++ MsWaitDma sem :: go [] rest
     | (MsFor _ _ _ _ _ as lp) :: rest =>
         mos_flush_waits p0 ++ mosaic_pipeline_dma_stmt lp :: go [] rest
     | s :: rest =>
         let to_flush := filter (fun p => mos_pending_conflicts_stmt p s) p0 in
         let keep := filter (fun p => negb (mos_pending_conflicts_stmt p s)) p0 in
         mos_flush_waits to_flush ++ s :: go keep rest
     end) pending xs =
  mosaic_pipeline_dma_go pending xs.
Proof.
  intros pending xs. reflexivity.
Qed.

Local Lemma mosaic_strip_waits_go_eq : forall xs,
  (fix go (l : list mosaic_stmt) : list mosaic_stmt :=
     match l with [] => [] | s :: r => mosaic_strip_waits_stmt s ++ go r end) xs =
  mosaic_strip_waits xs.
Proof.
  induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Fixpoint mosaic_pipeline_dma_stmt_strip_waits (s : mosaic_stmt) {struct s} :
  mosaic_strip_waits_stmt (mosaic_pipeline_dma_stmt s) = mosaic_strip_waits_stmt s.
Proof.
  destruct s; cbn [mosaic_pipeline_dma_stmt]; try reflexivity.
  rewrite mosaic_pipeline_dma_go_eq.
  cbn [mosaic_strip_waits_stmt].
  rewrite !mosaic_strip_waits_go_eq.
  f_equal. f_equal.
  apply mosaic_pipeline_dma_go_strip_of_stmt.
  induction body as [|hd tl IH]; intros x Hin; [inversion Hin|].
  destruct Hin as [<- | Hin]; [apply mosaic_pipeline_dma_stmt_strip_waits | exact (IH x Hin)].
Qed.

Theorem mosaic_pipeline_dma_strip_waits : forall xs,
  mosaic_strip_waits (mosaic_pipeline_dma_stmts xs) = mosaic_strip_waits xs.
Proof.
  intro xs. unfold mosaic_pipeline_dma_stmts.
  apply mosaic_pipeline_dma_go_strip_of_stmt.
  intros s _. apply mosaic_pipeline_dma_stmt_strip_waits.
Qed.

Theorem eval_mosaic_stmts_pipeline_dma_iff :
  forall is_vmem shapes hw st xs st',
    eval_mosaic_stmts is_vmem shapes hw st (mosaic_pipeline_dma_stmts xs) st' <->
    eval_mosaic_stmts is_vmem shapes hw st xs st'.
Proof.
  intros is_vmem shapes hw st xs st'.
  rewrite <- eval_mosaic_stmts_strip_waits_iff, mosaic_pipeline_dma_strip_waits,
          eval_mosaic_stmts_strip_waits_iff.
  reflexivity.
Qed.

(** ** 8b. TPU Async DMA Wait-Multiplicity Preservation & Hazard-Freedom Proofs *)

Definition mos_stmt_is_atomic (s : mosaic_stmt) : Prop :=
  match s with
  | MsEnqueueDma _ _ _ _ _ _ _ _ _ | MsWaitDma _ | MsFor _ _ _ _ _ => False
  | _ => True
  end.

Lemma mos_pending_no_conflict_enqueue :
  forall p sem bid bytes sv si dv di rows cols,
    mos_pending_conflicts_stmt p
      (MsEnqueueDma sem bid bytes sv si dv di rows cols) = false ->
    mpd_sem p <> sem /\
    mpd_vmem_id p <> bid /\
    mpd_dst_var p <> sv /\
    mpd_dst_var p <> dv /\
    mpd_src_var p <> dv.
Proof.
  intros p sem bid bytes sv si dv di rows cols H.
  cbn [mos_pending_conflicts_stmt] in H.
  repeat rewrite Bool.orb_false_iff in H.
  destruct H as [[[[Hsem Hbid] Hraw] Hwaw] Hwar].
  repeat split.
  - intro E; subst; rewrite Z.eqb_refl in Hsem; discriminate.
  - intro E; subst; rewrite Nat.eqb_refl in Hbid; discriminate.
  - intro E; subst; rewrite String.eqb_refl in Hraw; discriminate.
  - intro E; subst; rewrite String.eqb_refl in Hwaw; discriminate.
  - intro E; subst; rewrite String.eqb_refl in Hwar; discriminate.
Qed.

Lemma mos_pending_no_conflict_atomic :
  forall p s,
    mos_stmt_is_atomic s ->
    mos_pending_conflicts_stmt p s = false ->
    ~ In (mpd_vmem_id p) (mosaic_stmt_vmem_ids s).
Proof.
  intros p s Hat Hc Hin.
  assert (Hex : existsb (Nat.eqb (mpd_vmem_id p)) (mosaic_stmt_vmem_ids s) = true).
  { apply existsb_exists. exists (mpd_vmem_id p). split; [exact Hin | apply Nat.eqb_refl]. }
  destruct s; try contradiction;
    unfold mos_pending_conflicts_stmt in Hc;
    rewrite Hex in Hc; discriminate.
Qed.

(** Per-semaphore [MsWaitDma] multiplicity counter (proving that
    [mosaic_pipeline_dma_stmts] never silently erases duplicate waits). *)
Fixpoint mosaic_count_waits_sem_stmt (sem : Z) (st : mosaic_stmt) {struct st} : nat :=
  let fix go (xs : list mosaic_stmt) {struct xs} : nat :=
    match xs with
    | [] => 0%nat
    | s :: r => (mosaic_count_waits_sem_stmt sem s + go r)%nat
    end in
  match st with
  | MsWaitDma s => if Z.eqb s sem then 1%nat else 0%nat
  | MsFor _ _ _ _ body => go body
  | _ => 0%nat
  end.

Fixpoint mosaic_count_waits_sem (sem : Z) (xs : list mosaic_stmt) : nat :=
  match xs with
  | [] => 0%nat
  | s :: r => (mosaic_count_waits_sem_stmt sem s + mosaic_count_waits_sem sem r)%nat
  end.

Fixpoint mos_pending_count_sem (sem : Z) (ps : list mos_pending_dma) : nat :=
  match ps with
  | [] => 0%nat
  | p :: r => ((if Z.eqb (mpd_sem p) sem then 1%nat else 0%nat) + mos_pending_count_sem sem r)%nat
  end.

Local Lemma mosaic_count_waits_sem_go_eq : forall sem xs,
  (fix go (l : list mosaic_stmt) : nat :=
     match l with [] => 0%nat | s :: r => (mosaic_count_waits_sem_stmt sem s + go r)%nat end) xs =
  mosaic_count_waits_sem sem xs.
Proof.
  intros sem xs. induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma mosaic_count_waits_sem_app : forall sem xs ys,
  mosaic_count_waits_sem sem (xs ++ ys) =
  (mosaic_count_waits_sem sem xs + mosaic_count_waits_sem sem ys)%nat.
Proof.
  intros sem xs ys. induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; lia].
Qed.

Local Lemma mosaic_count_waits_sem_flush : forall sem ps,
  mosaic_count_waits_sem sem (mos_flush_waits ps) = mos_pending_count_sem sem ps.
Proof.
  intros sem ps. unfold mos_flush_waits.
  induction ps as [|p r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma mos_pending_count_sem_app : forall sem ps1 ps2,
  mos_pending_count_sem sem (ps1 ++ ps2) =
  (mos_pending_count_sem sem ps1 + mos_pending_count_sem sem ps2)%nat.
Proof.
  intros sem ps1 ps2. induction ps1 as [|p r IH]; cbn; [reflexivity | rewrite IH; lia].
Qed.

Local Lemma mos_pending_count_sem_filter_split : forall sem f ps,
  (mos_pending_count_sem sem (filter f ps) +
   mos_pending_count_sem sem (filter (fun p => negb (f p)) ps))%nat =
  mos_pending_count_sem sem ps.
Proof.
  intros sem f ps. induction ps as [|p r IH]; cbn; [reflexivity|].
  destruct (f p); cbn; lia.
Qed.

Local Lemma mosaic_pipeline_dma_go_count_waits_sem : forall sem xs,
  (forall s, In s xs ->
     mosaic_count_waits_sem_stmt sem (mosaic_pipeline_dma_stmt s) =
     mosaic_count_waits_sem_stmt sem s) ->
  forall pending,
    mosaic_count_waits_sem sem (mosaic_pipeline_dma_go pending xs) =
    (mos_pending_count_sem sem pending + mosaic_count_waits_sem sem xs)%nat.
Proof.
  intros sem xs.
  assert (Hlen : forall n xs0,
            (length xs0 <= n)%nat ->
            (forall s, In s xs0 ->
               mosaic_count_waits_sem_stmt sem (mosaic_pipeline_dma_stmt s) =
               mosaic_count_waits_sem_stmt sem s) ->
            forall pending,
              mosaic_count_waits_sem sem (mosaic_pipeline_dma_go pending xs0) =
              (mos_pending_count_sem sem pending + mosaic_count_waits_sem sem xs0)%nat).
  { induction n as [|n IH]; intros [|s1 tl] Hle Hall pending;
      [cbn [mosaic_pipeline_dma_go mosaic_count_waits_sem]; rewrite mosaic_count_waits_sem_flush; lia
      | cbn in Hle; lia
      | cbn [mosaic_pipeline_dma_go mosaic_count_waits_sem]; rewrite mosaic_count_waits_sem_flush; lia |].
    cbn [length] in Hle.
    destruct s1;
      try (cbn [mosaic_pipeline_dma_go];
           rewrite mosaic_count_waits_sem_app, mosaic_count_waits_sem_flush;
           cbn [mosaic_count_waits_sem mosaic_count_waits_sem_stmt];
           rewrite (IH tl ltac:(lia) (fun s Hs => Hall s (or_intror Hs)));
           match goal with
           | |- context [filter (fun p => mos_pending_conflicts_stmt p ?e) pending] =>
               pose proof (mos_pending_count_sem_filter_split sem
                             (fun p => mos_pending_conflicts_stmt p e) pending);
               lia
           end).
    - (* MsEnqueueDma *)
      cbn [mosaic_pipeline_dma_go]. cbv zeta.
      match goal with
      | |- context [filter (fun p => mos_pending_conflicts_stmt p ?e) pending] =>
          pose proof (mos_pending_count_sem_filter_split sem
                        (fun p => mos_pending_conflicts_stmt p e) pending) as Hsp
      end.
      destruct tl as [|s2 rest]; cbv iota.
      + rewrite mosaic_count_waits_sem_app, mosaic_count_waits_sem_flush.
        cbn [mosaic_count_waits_sem mosaic_count_waits_sem_stmt mosaic_pipeline_dma_go].
        rewrite mosaic_count_waits_sem_flush. lia.
      + cbn [length] in Hle.
        destruct s2; cbv iota;
          try (rewrite mosaic_count_waits_sem_app, mosaic_count_waits_sem_flush;
               cbn [mosaic_count_waits_sem mosaic_count_waits_sem_stmt];
               rewrite (IH (_ :: rest) ltac:(cbn [length]; lia) (fun s Hs => Hall s (or_intror Hs)));
               cbn [mosaic_count_waits_sem mosaic_count_waits_sem_stmt]; lia).
        match goal with
        | |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) eqn:Eeq
        end.
        * apply Z.eqb_eq in Eeq. subst.
          rewrite mosaic_count_waits_sem_app, mosaic_count_waits_sem_flush.
          cbn [mosaic_count_waits_sem mosaic_count_waits_sem_stmt].
          rewrite (IH rest ltac:(lia) (fun s Hs => Hall s (or_intror (or_intror Hs)))).
          rewrite mos_pending_count_sem_app. cbn [mos_pending_count_sem mpd_sem]. lia.
        * rewrite mosaic_count_waits_sem_app, mosaic_count_waits_sem_flush.
          cbn [mosaic_count_waits_sem mosaic_count_waits_sem_stmt].
          rewrite (IH (_ :: rest) ltac:(cbn [length]; lia) (fun s Hs => Hall s (or_intror Hs))).
          cbn [mosaic_count_waits_sem mosaic_count_waits_sem_stmt]. lia.
    - (* MsWaitDma *)
      cbn [mosaic_pipeline_dma_go].
      rewrite mosaic_count_waits_sem_app, mosaic_count_waits_sem_flush.
      cbn [mosaic_count_waits_sem mosaic_count_waits_sem_stmt].
      rewrite (IH tl ltac:(lia) (fun s Hs => Hall s (or_intror Hs)) []).
      cbn [mos_pending_count_sem]. lia.
    - (* MsFor *)
      cbn [mosaic_pipeline_dma_go].
      rewrite mosaic_count_waits_sem_app, mosaic_count_waits_sem_flush.
      cbn [mosaic_count_waits_sem].
      rewrite (Hall _ (or_introl eq_refl)).
      rewrite (IH tl ltac:(lia) (fun s Hs => Hall s (or_intror Hs)) []).
      cbn [mos_pending_count_sem]. lia. }
  exact (Hlen (length xs) xs (Nat.le_refl _)).
Qed.

Local Fixpoint mosaic_pipeline_dma_stmt_count_waits_sem (sem : Z) (s : mosaic_stmt) {struct s} :
  mosaic_count_waits_sem_stmt sem (mosaic_pipeline_dma_stmt s) =
  mosaic_count_waits_sem_stmt sem s.
Proof.
  destruct s; cbn [mosaic_pipeline_dma_stmt]; try reflexivity.
  rewrite mosaic_pipeline_dma_go_eq.
  cbn [mosaic_count_waits_sem_stmt].
  rewrite !mosaic_count_waits_sem_go_eq.
  rewrite (mosaic_pipeline_dma_go_count_waits_sem sem body).
  - cbn [mos_pending_count_sem]. reflexivity.
  - induction body as [|hd tl IH]; intros x Hin; [inversion Hin|].
    destruct Hin as [<- | Hin];
      [apply mosaic_pipeline_dma_stmt_count_waits_sem | exact (IH x Hin)].
Qed.

Theorem mosaic_pipeline_dma_count_waits_sem : forall sem xs,
  mosaic_count_waits_sem sem (mosaic_pipeline_dma_stmts xs) =
  mosaic_count_waits_sem sem xs.
Proof.
  intros sem xs. unfold mosaic_pipeline_dma_stmts.
  rewrite mosaic_pipeline_dma_go_count_waits_sem;
    [cbn [mos_pending_count_sem]; reflexivity | intros s _; apply mosaic_pipeline_dma_stmt_count_waits_sem].
Qed.

(** Structural invariant satisfied by all lowered Mosaic statement lists from
    [lower_stmts_mos]: every [MsEnqueueDma sem ...] is immediately paired with
    its matching [MsWaitDma sem], and recursively inside every [MsFor] body. *)
Inductive mosaic_dma_paired_stmts : list mosaic_stmt -> Prop :=
| MdpNil : mosaic_dma_paired_stmts []
| MdpDmaPair : forall sem bid bytes sv si dv di rows cols rest,
    mosaic_dma_paired_stmts rest ->
    mosaic_dma_paired_stmts
      (MsEnqueueDma sem bid bytes sv si dv di rows cols :: MsWaitDma sem :: rest)
| MdpFor : forall iv start stop step body rest,
    mosaic_dma_paired_stmts body ->
    mosaic_dma_paired_stmts rest ->
    mosaic_dma_paired_stmts (MsFor iv start stop step body :: rest)
| MdpAtomic : forall s rest,
    mos_stmt_is_atomic s ->
    mosaic_dma_paired_stmts rest ->
    mosaic_dma_paired_stmts (s :: rest).

(** Explicit async-DMA non-interference / HBM+VMEM+semaphore hazard-freedom
    predicate over an emitted Mosaic statement list:
    - [MadsNil]: zero leaked in-flight DMAs at block exit ([pending = []]);
    - [MadsEnqueue]: zero semaphore reuse, zero VMEM collision, and zero
      HBM/VMEM RAW/WAR/WAW hazard with any in-flight DMA in [pending] (only
      HBM-to-HBM RAR loads on distinct VMEMs & semaphores can overlap), then
      adds the new DMA to [pending];
    - [MadsWait]: retires an actual in-flight DMA matching semaphore [sem];
    - [MadsFor]: flushes all in-flight DMAs ([pending = []]) before entering
      the loop, and both loop body and continuation satisfy the invariant;
    - [MadsAtomic]: zero VMEM RAW/WAR/WAW hazard between any compute / VMEM
      operation and any in-flight DMA in [pending]. *)
Inductive mosaic_async_dma_safe_stmts : list mos_pending_dma -> list mosaic_stmt -> Prop :=
| MadsNil :
    mosaic_async_dma_safe_stmts [] []
| MadsEnqueue : forall pending sem bid bytes sv si dv di rows cols rest,
    let enq := MsEnqueueDma sem bid bytes sv si dv di rows cols in
    Forall (fun p => mos_pending_conflicts_stmt p enq = false) pending ->
    mosaic_async_dma_safe_stmts (pending ++ [mk_mos_pending_dma sem bid sv dv]) rest ->
    mosaic_async_dma_safe_stmts pending (enq :: rest)
| MadsWait : forall pre pd post rest,
    mosaic_async_dma_safe_stmts (pre ++ post) rest ->
    mosaic_async_dma_safe_stmts (pre ++ pd :: post) (MsWaitDma (mpd_sem pd) :: rest)
| MadsFor : forall iv start stop step body rest,
    mosaic_async_dma_safe_stmts [] body ->
    mosaic_async_dma_safe_stmts [] rest ->
    mosaic_async_dma_safe_stmts [] (MsFor iv start stop step body :: rest)
| MadsAtomic : forall pending s rest,
    mos_stmt_is_atomic s ->
    Forall (fun p => mos_pending_conflicts_stmt p s = false) pending ->
    mosaic_async_dma_safe_stmts pending rest ->
    mosaic_async_dma_safe_stmts pending (s :: rest).

Local Lemma mosaic_async_dma_safe_flush_filter_acc :
  forall (f : mos_pending_dma -> bool) pending acc rest,
    mosaic_async_dma_safe_stmts (acc ++ filter (fun p => negb (f p)) pending) rest ->
    mosaic_async_dma_safe_stmts (acc ++ pending)
      (mos_flush_waits (filter f pending) ++ rest).
Proof.
  intros f pending. induction pending as [|p tl IH]; intros acc rest H; cbn [filter] in *.
  - cbn [mos_flush_waits map app] in *. exact H.
  - destruct (f p) eqn:Hfp; cbn [negb] in *.
    + cbn [mos_flush_waits map app]. apply MadsWait. exact (IH acc rest H).
    + replace (acc ++ p :: tl) with ((acc ++ [p]) ++ tl)
        by (rewrite <- app_assoc; reflexivity).
      apply IH. rewrite <- app_assoc. exact H.
Qed.

Local Lemma mosaic_async_dma_safe_flush_filter :
  forall (f : mos_pending_dma -> bool) pending rest,
    mosaic_async_dma_safe_stmts (filter (fun p => negb (f p)) pending) rest ->
    mosaic_async_dma_safe_stmts pending
      (mos_flush_waits (filter f pending) ++ rest).
Proof.
  intros f pending rest H.
  exact (mosaic_async_dma_safe_flush_filter_acc f pending [] rest H).
Qed.

Local Lemma filter_true_id : forall (A : Type) (xs : list A),
  filter (fun _ => true) xs = xs.
Proof.
  intros A xs. induction xs as [|x r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma filter_false_nil : forall (A : Type) (xs : list A),
  filter (fun _ => false) xs = [].
Proof.
  intros A xs. induction xs as [|x r IH]; cbn; [reflexivity | exact IH].
Qed.

Local Lemma mosaic_async_dma_safe_flush_all :
  forall pending rest,
    mosaic_async_dma_safe_stmts [] rest ->
    mosaic_async_dma_safe_stmts pending (mos_flush_waits pending ++ rest).
Proof.
  intros pending rest H.
  pose proof (mosaic_async_dma_safe_flush_filter (fun _ => true) pending rest) as Hf.
  cbn [negb] in Hf. rewrite filter_true_id, filter_false_nil in Hf.
  exact (Hf H).
Qed.

Local Lemma forall_filter_negb_false :
  forall (A : Type) (f : A -> bool) (xs : list A),
    Forall (fun x => f x = false) (filter (fun x => negb (f x)) xs).
Proof.
  intros A f xs. apply Forall_forall. intros x Hin.
  apply filter_In in Hin as [_ Hneg].
  apply Bool.negb_true_iff in Hneg. exact Hneg.
Qed.

Local Lemma mosaic_pipeline_dma_go_async_safe :
  forall ss,
    mosaic_dma_paired_stmts ss ->
    forall pending,
      mosaic_async_dma_safe_stmts pending (mosaic_pipeline_dma_go pending ss).
Proof.
  intros ss Hpair. induction Hpair; intro pending.
  - cbn [mosaic_pipeline_dma_go].
    rewrite <- (app_nil_r (mos_flush_waits pending)).
    apply mosaic_async_dma_safe_flush_all. apply MadsNil.
  - cbn [mosaic_pipeline_dma_go]. rewrite Z.eqb_refl.
    apply mosaic_async_dma_safe_flush_filter.
    apply MadsEnqueue.
    + apply forall_filter_negb_false.
    + apply IHHpair.
  - cbn [mosaic_pipeline_dma_go mosaic_pipeline_dma_stmt].
    rewrite mosaic_pipeline_dma_go_eq.
    apply mosaic_async_dma_safe_flush_all.
    apply MadsFor; [apply IHHpair1 | apply IHHpair2].
  - destruct s; try contradiction;
      (cbn [mosaic_pipeline_dma_go];
       apply mosaic_async_dma_safe_flush_filter;
       apply MadsAtomic;
       [exact I | apply forall_filter_negb_false | apply IHHpair]).
Qed.

Theorem mosaic_pipeline_dma_stmts_async_safe :
  forall ss,
    mosaic_dma_paired_stmts ss ->
    mosaic_async_dma_safe_stmts [] (mosaic_pipeline_dma_stmts ss).
Proof.
  intros ss Hpair. unfold mosaic_pipeline_dma_stmts.
  apply mosaic_pipeline_dma_go_async_safe. exact Hpair.
Qed.

Local Lemma mosaic_dma_paired_stmts_app : forall xs ys,
  mosaic_dma_paired_stmts xs ->
  mosaic_dma_paired_stmts ys ->
  mosaic_dma_paired_stmts (xs ++ ys).
Proof.
  intros xs ys Hx Hy. induction Hx; cbn [app];
    [exact Hy | apply MdpDmaPair; exact IHHx
    | apply MdpFor; assumption | apply MdpAtomic; assumption].
Qed.

Local Lemma lower_scalar_step_mos_atomic :
  forall sid sv did dv op c dims s,
    lower_scalar_step_mos sid sv did dv op c dims = Some s ->
    mos_stmt_is_atomic s.
Proof.
  intros sid sv did dv op c dims s H.
  unfold lower_scalar_step_mos in H.
  destruct (lower_scalar_mos c).
  - injection H as <-. exact I.
  - destruct c; try discriminate.
    destruct (tile_ref_unsliced_tile_id_name ref) as [[rid rv]|]; [|discriminate].
    injection H as <-. exact I.
Qed.

Local Fixpoint lower_stmt_mos_dma_paired (pl : tpu_tile_placement) (st : tile_stmt) {struct st} :
  forall sem ys sem',
    lower_stmt_mos pl sem st = Some (ys, sem') ->
    mosaic_dma_paired_stmts ys.
Proof.
  destruct st; intros sem ys sem' H; cbn [lower_stmt_mos] in H; try discriminate.
  - (* TsAllocTile *)
    destruct (lookup_tpu_placement pl tid), (dt_mos dt); try discriminate.
    injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsZeroTile *)
    injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsFreeTile *)
    injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsAllocAccum *)
    injection H as <- _. apply MdpNil.
  - (* TsFor *)
    destruct (tix_eval_const lo), (tix_eval_const hi), (tix_eval_const step); try discriminate.
    rewrite lower_stmt_mos_go_eq in H.
    destruct (lower_stmts_mos pl sem body) as [[body' sn']|] eqn:Hb; [|discriminate].
    destruct body' as [|b0 br]; [discriminate|].
    destruct ((0 <=? z)%Z && (0 <? z1)%Z); [|discriminate].
    injection H as <- _.
    apply MdpFor; [|apply MdpNil].
    assert (Hgo : forall xs s0 zs s1,
              (forall x, In x xs -> forall a b c, lower_stmt_mos pl a x = Some (b, c) -> mosaic_dma_paired_stmts b) ->
              lower_stmts_mos pl s0 xs = Some (zs, s1) ->
              mosaic_dma_paired_stmts zs).
    { induction xs as [|hd tl IH]; intros s0 zs s1 Hall Hls; cbn in Hls.
      - injection Hls as <- _. apply MdpNil.
      - destruct (lower_stmt_mos pl s0 hd) as [[y1 sn1]|] eqn:Hhd; [|discriminate].
        destruct (lower_stmts_mos pl sn1 tl) as [[y2 sn2]|] eqn:Htl; [|discriminate].
        injection Hls as <- _.
        apply mosaic_dma_paired_stmts_app.
        + exact (Hall hd (or_introl eq_refl) _ _ _ Hhd).
        + exact (IH _ _ _ (fun x Hx => Hall x (or_intror Hx)) Htl). }
    eapply Hgo; [|exact Hb].
    clear Hb. induction body as [|hd tl IH]; intros x Hx; [inversion Hx|].
    destruct Hx as [<- | Hx]; [apply lower_stmt_mos_dma_paired | exact (IH x Hx)].
  - (* TsHbmLoad *)
    destruct (negb (is_hbm_refb src)); [discriminate|].
    destruct (zero_pad && negb match tr_slices dst with [] => true | _ => false end); [discriminate|].
    destruct (negb (tile_slices_match_dims_mosb (tr_slices src) p_len f_len &&
                    tile_slices_match_dims_mosb (tr_slices dst) p_len f_len)); [discriminate|].
    destruct (tile_ref_tile_id_name dst) as [[dtid dv]|]; [|discriminate].
    destruct (lookup_tpu_placement pl dtid), (map_option lower_slice_mos (tr_slices src)),
             (lower_vmem_idx_mos dst f_len); try discriminate.
    injection H as <- _. destruct zero_pad; cbn [app].
    + apply MdpAtomic; [exact I | apply MdpDmaPair; apply MdpNil].
    + apply MdpDmaPair; apply MdpNil.
  - (* TsHbmStore *)
    destruct (negb (is_hbm_refb dst)); [discriminate|].
    destruct (negb (tile_slices_match_dims_mosb (tr_slices src) p_len f_len &&
                    tile_slices_match_dims_mosb (tr_slices dst) p_len f_len)); [discriminate|].
    destruct (tile_ref_tile_id_name src) as [[stid sv]|]; [|discriminate].
    destruct (lookup_tpu_placement pl stid), (lower_vmem_idx_mos src f_len),
             (map_option lower_slice_mos (tr_slices dst)); try discriminate.
    injection H as <- _. apply MdpDmaPair; apply MdpNil.
  - (* TsContraction *)
    destruct (negb (tile_dtype_eqb in_dt TileBF16 && negb double_row)); [discriminate|].
    destruct (tile_ref_unsliced_tile_id_name lhs) as [[lid lv]|],
             (tile_ref_unsliced_tile_id_name rhs) as [[rid rv]|],
             (tile_ref_unsliced_tile_id_name acc_ref) as [[aid av]|]; try discriminate.
    injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsTranspose *)
    destruct (dt_mos dt), (tile_ref_unsliced_tile_id_name src) as [[sid sv]|],
             (tile_ref_unsliced_tile_id_name dst) as [[did dv]|]; try discriminate.
    injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsRowReduce *)
    destruct (negb (Nat.eqb axis 0%nat || Nat.eqb axis 1%nat)); [discriminate|].
    destruct (tile_ref_unsliced_tile_id_name src) as [[sid sv]|],
             (tile_ref_unsliced_tile_id_name dst) as [[did dv]|]; try discriminate.
    injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsBroadcastRow *)
    destruct (dt_mos dt), (tile_ref_unsliced_tile_id_name src) as [[sid sv]|],
             (tile_ref_unsliced_tile_id_name dst) as [[did dv]|]; try discriminate.
    injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsElemBinary *)
    destruct (tile_ref_unsliced_tile_id_name lhs) as [[lid lv]|],
             (tile_ref_unsliced_tile_id_name rhs) as [[rid rv]|],
             (tile_ref_unsliced_tile_id_name dst) as [[did dv]|]; try discriminate.
    injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsElemScalar *)
    destruct (tile_ref_unsliced_tile_id_name src) as [[sid sv]|],
             (tile_ref_unsliced_tile_id_name dst) as [[did dv]|]; try discriminate.
    destruct (lower_scalar_step_mos sid sv did dv op0 c0 dims_opt) as [st0|] eqn:Hs0; [|discriminate].
    destruct op1_opt as [[op1 c1]|].
    + destruct (match c1 with TscRef r1 => negb (String.eqb dv (tile_buf_ref_name (tr_id r1))) | _ => true end);
        [|discriminate].
      destruct (lower_scalar_step_mos did dv did dv op1 c1 dims_opt) as [st1|] eqn:Hs1; [|discriminate].
      injection H as <- _.
      apply MdpAtomic; [eapply lower_scalar_step_mos_atomic; exact Hs0|].
      apply MdpAtomic; [eapply lower_scalar_step_mos_atomic; exact Hs1 | apply MdpNil].
    + injection H as <- _.
      apply MdpAtomic; [eapply lower_scalar_step_mos_atomic; exact Hs0 | apply MdpNil].
  - (* TsFillScalar *)
    destruct (tile_ref_unsliced_tile_id_name dst) as [[did dv]|]; [|discriminate].
    destruct (lower_scalar_mos c0).
    + injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
    + destruct c0; try discriminate.
      destruct (tile_ref_unsliced_tile_id_name ref) as [[sid sv]|]; [|discriminate].
      injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsElemLut *)
    destruct (tile_ref_unsliced_tile_id_name src) as [[sid sv]|],
             (tile_ref_unsliced_tile_id_name dst) as [[did dv]|],
             (lut_mos lop), (lower_dom_mos domain_opt); try discriminate.
    destruct scale_opt as [sc|].
    + destruct (lower_scalar_mos sc); [|discriminate].
      injection H as <- _.
      apply MdpAtomic; [exact I | apply MdpAtomic; [exact I | apply MdpNil]].
    + injection H as <- _. apply MdpAtomic; [exact I | apply MdpNil].
  - (* TsElemUnaryExact *)
    destruct (tile_ref_unsliced_tile_id_name src) as [[sid sv]|],
             (tile_ref_unsliced_tile_id_name dst) as [[did dv]|]; try discriminate.
    destruct uop; try (destruct (uop_mos _); try discriminate);
      (injection H as <- _; apply MdpAtomic; [exact I | apply MdpNil]).
Qed.

Theorem lower_stmts_mos_dma_paired :
  forall pl sem stmts ys sem',
    lower_stmts_mos pl sem stmts = Some (ys, sem') ->
    mosaic_dma_paired_stmts ys.
Proof.
  intros pl sem stmts. revert sem.
  induction stmts as [|s rest IH]; intros sem ys sem' H; cbn in H.
  - injection H as <- _. apply MdpNil.
  - destruct (lower_stmt_mos pl sem s) as [[y1 sn1]|] eqn:Hs; [|discriminate].
    destruct (lower_stmts_mos pl sn1 rest) as [[y2 sn2]|] eqn:Hr; [|discriminate].
    injection H as <- _.
    apply mosaic_dma_paired_stmts_app.
    + eapply lower_stmt_mos_dma_paired; exact Hs.
    + eapply IH; exact Hr.
Qed.

Theorem lower_tile_program_to_mosaic_async_safe :
  forall gen tp pl mk,
    lower_tile_program_to_mosaic gen tp pl = Some mk ->
    mosaic_async_dma_safe_stmts [] (mk_body mk).
Proof.
  intros gen tp pl mk H.
  unfold lower_tile_program_to_mosaic in H.
  destruct (map_option lower_hbm_arg_mos (tp_hbm_decls tp)); [|discriminate].
  destruct (lower_stmts_mos pl 0%Z (tp_body tp)) as [[body' sem']|] eqn:Hlow; [|discriminate].
  destruct (tile_stmts_mos_spaces_okb _ _ && tile_stmts_mos_shapes_okb _ _ &&
            tile_stmts_mos_ivs_okb _ _); [|discriminate].
  injection H as <-. cbn [mk_body].
  apply mosaic_pipeline_dma_stmts_async_safe.
  eapply lower_stmts_mos_dma_paired; exact Hlow.
Qed.

(** ** 9. Closed Master Soundness Theorems (Zero Axioms, Zero [Admitted]) *)

Local Lemma finalize_nki_artifact_sound :
  forall target pol disc args writes scalar_pos nk art,
    finalize_nki_artifact target pol disc args writes scalar_pos nk = Some art ->
    cta_backend art = "neuron-nki"%string /\
    cta_policy art = tile_numerical_policy_name pol /\
    cta_lnc_cores art = nk_lnc_cores nk /\
    cta_discarded_bufs art = disc /\
    emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
    (pol = TilePolicyExact -> cta_premises art = []).
Proof.
  intros target pol disc args writes scalar_pos nk art H.
  unfold finalize_nki_artifact in H.
  destruct (nki_policy_okb pol (nk_body nk)); [|discriminate].
  destruct (emit_verified_nki_kernel target nk) as [[code man]|] eqn:Hemit; [|discriminate].
  injection H as <-. cbn.
  repeat split; try reflexivity.
  intros ->. reflexivity.
Qed.

Local Lemma finalize_mosaic_artifact_sound :
  forall target pol disc args writes scalar_pos mk art,
    finalize_mosaic_artifact target pol disc args writes scalar_pos mk = Some art ->
    cta_backend art = "mosaic-tpu"%string /\
    cta_policy art = tile_numerical_policy_name pol /\
    cta_lnc_cores art = 1%Z /\
    cta_discarded_bufs art = disc /\
    emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
    (pol = TilePolicyExact -> cta_premises art = []).
Proof.
  intros target pol disc args writes scalar_pos mk art H.
  unfold finalize_mosaic_artifact in H.
  destruct (mosaic_policy_okb pol (mk_body mk)); [|discriminate].
  destruct (emit_verified_mosaic_kernel target mk) as [[code man]|] eqn:Hemit; [|discriminate].
  injection H as <-. cbn.
  repeat split; try reflexivity.
  intros ->. reflexivity.
Qed.

(** State frame induced by [NsHbmAlloc] declarations for write-only output
    HBM buffers: every non-allocated HBM buffer (and all env/pid/sbuf/psum/
    dtype/stride state) is preserved identically, while each allocated output
    buffer receives an arbitrary fresh grid [g_fresh]. *)
Definition hbm_alloc_frame (alloc_names : list string) (s1 s2 : tile_exec_state) : Prop :=
  (forall v, tes_env s1 v = tes_env s2 v) /\
  (forall ax, tes_pid s1 ax = tes_pid s2 ax) /\
  (forall nm r c, ~ In nm alloc_names -> tes_hbm s1 nm r c = tes_hbm s2 nm r c) /\
  (forall nm r c, tes_sbuf s1 nm r c = tes_sbuf s2 nm r c) /\
  (forall nm r c, tes_psum s1 nm r c = tes_psum s2 nm r c) /\
  (forall nm, tes_sbuf_dt s1 nm = tes_sbuf_dt s2 nm) /\
  (forall nm, tes_hbm_row_stride s1 nm = tes_hbm_row_stride s2 nm).

Local Lemma eval_nki_stmts_hbm_allocs_frame : forall meta hw params decls st st',
  eval_nki_stmts meta hw st (lower_output_hbm_decls_nki params decls) st' ->
  hbm_alloc_frame (nki_hbm_alloc_names params decls) st st'.
Proof.
  intros meta hw params decls. induction decls as [|d rest IH]; intros st st' Hev; cbn in Hev.
  - inversion Hev; subst. repeat split; intros; reflexivity.
  - unfold nki_hbm_alloc_names. cbn [filter map].
    destruct (nki_hbm_is_fresh_alloc params d).
    + inversion Hev as [|? ? ? st1 ? Hs Hr]; subst.
      inversion Hs; subst.
      destruct (IH _ _ Hr) as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
      repeat split; try assumption.
      intros nm r c Hnin.
      rewrite <- Hhbm by (intro Hin; apply Hnin; right; exact Hin).
      unfold hbm_set, grid_map_set. cbn [tes_hbm].
      destruct (String.eqb_spec nm (thd_name d)) as [Heq | _];
        [exfalso; apply Hnin; left; symmetry; exact Heq | reflexivity].
    + exact (IH st st' Hev).
Qed.

Theorem compile_tile_program_to_artifact_rejects_cuda :
  forall dev pol tp pl,
    compile_tile_program_to_artifact (a100_default_target dev) pol tp pl = None /\
    compile_tile_program_to_artifact (h100_default_target dev) pol tp pl = None.
Proof.
  intros dev pol tp pl.
  unfold compile_tile_program_to_artifact.
  split; destruct (tile_program_policy_okb pol tp); cbn; try reflexivity;
    destruct pl; reflexivity.
Qed.

Lemma compile_tile_program_to_artifact_policy_name :
  forall target pol tp pl art,
    compile_tile_program_to_artifact target pol tp pl = Some art ->
    cta_policy art = tile_numerical_policy_name pol.
Proof.
  intros target pol tp pl art H.
  unfold compile_tile_program_to_artifact in H.
  destruct (tile_program_policy_okb pol tp); [|discriminate].
  cbn [negb] in H.
  destruct (nki_target_gen target) as [ngen|], pl as [tpl|mpl]; try discriminate.
  - destruct (lower_tile_program_to_nki ngen tp tpl) as [nk|]; [|discriminate].
    apply finalize_nki_artifact_sound in H as [_ [Hpol _]]. exact Hpol.
  - destruct (mosaic_target_gen target) as [mgen|]; [|discriminate].
    destruct (match pol with TilePolicyBounded => true | TilePolicyExact => forallb tile_stmt_mos_exact_okb (tp_body tp) end); [|discriminate].
    destruct (lower_tile_program_to_mosaic mgen tp mpl) as [mk|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in H as [_ [Hpol _]]. exact Hpol.
Qed.

Lemma compile_tile_program_to_artifact_exact_no_premises :
  forall target tp pl art,
    compile_tile_program_to_artifact target TilePolicyExact tp pl = Some art ->
    cta_premises art = [].
Proof.
  intros target tp pl art H.
  unfold compile_tile_program_to_artifact in H.
  destruct (tile_program_policy_okb TilePolicyExact tp); [|discriminate].
  cbn [negb] in H.
  destruct (nki_target_gen target) as [ngen|], pl as [tpl|mpl]; try discriminate.
  - destruct (lower_tile_program_to_nki ngen tp tpl) as [nk|]; [|discriminate].
    apply finalize_nki_artifact_sound in H as [_ [_ [_ [_ [_ Hex]]]]]. exact (Hex eq_refl).
  - destruct (mosaic_target_gen target) as [mgen|]; [|discriminate].
    destruct (forallb tile_stmt_mos_exact_okb (tp_body tp)); [|discriminate].
    destruct (lower_tile_program_to_mosaic mgen tp mpl) as [mk|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in H as [_ [_ [_ [_ [_ Hex]]]]]. exact (Hex eq_refl).
Qed.

(** End-to-end master soundness theorem packaging:
    - Target isolation (NKI vs Mosaic; CUDA rejected separately),
    - Policy name, LNC core count, exact-policy zero premises & Layer 1 exact safety,
    - Universal all-paths lifecycle / DMA safety over every concrete control path, AND
    - Big-step operational semantic refinement from emitted backend AST back to [tp_body tp]. *)
Theorem compile_tile_program_to_artifact_sound :
  forall target pol tp pl art,
    compile_tile_program_to_artifact target pol tp pl = Some art ->
    cta_policy art = tile_numerical_policy_name pol /\
    cta_discarded_bufs art = tp_discarded_bufs tp /\
    tile_program_policy_okb pol tp = true /\
    (pol = TilePolicyExact -> cta_premises art = []) /\
    ((cta_backend art = "neuron-nki"%string /\
      cta_lnc_cores art = tp_lnc_cores tp /\
      exists nk gen st_s,
        emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
        nki_target_gen target = Some gen /\
        nki_stmts_ports_legalb gen (nk_body nk) = true /\
        nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
          (nk_body nk) trn_lifecycle_init
          (fun _ st_end =>
             trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
             forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty) /\
        nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
          trn_lifecycle_init = Some st_s /\
        tile_stmts_hbm_reads_disjointb
          (nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp)) (tp_body tp) = true /\
        (forall hw st st',
           nki_hw_laws pol hw ->
           nki_neg_nan_ok hw (tp_body tp) ->
           eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) hw st (nk_body nk) st' ->
           exists st0_alloc st_t,
             hbm_alloc_frame (nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp))
               st st0_alloc /\
             eval_tile_stmts hw st0_alloc (tp_body tp) st_t /\
             tile_state_agree_except_list (nki_synth_vars (tp_body tp)) st' st_t))
     \/
     (cta_backend art = "mosaic-tpu"%string /\
      cta_lnc_cores art = 1%Z /\
      exists mk gen st_s,
        emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
        mosaic_target_gen target = Some gen /\
        mosaic_stmts_geom_okb gen (mk_body mk) = true /\
        mosaic_all_paths_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init
          (fun st_end =>
             tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
             forall sem, tpu_dma_sem_validb sem = true -> tds_sems st_end sem = DmaIdle) /\
        mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
        (forall hw st st',
           mosaic_hw_laws pol hw ->
           eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk))
             hw st (mk_body mk) st' ->
           exists st_t,
             eval_tile_stmts hw st (tp_body tp) st_t /\
             tile_state_equiv st' st_t))).
Proof.
  intros target pol tp pl art Hc.
  unfold compile_tile_program_to_artifact in Hc.
  destruct (tile_program_policy_okb pol tp) eqn:Htpol; [|discriminate].
  cbn [negb] in Hc.
  destruct (nki_target_gen target) as [gen|] eqn:Hgen, pl as [tpl|mpl]; try discriminate.
  - (* AWS Trainium NKI branch *)
    unfold lower_tile_program_to_nki in Hc.
    destruct (nki_synth_vars_freshb (tp_body tp) &&
              tile_program_nki_hbm_okb tp &&
              tile_stmts_drain_dst_alloced_okb (tp_body tp)) eqn:Hpre; [|discriminate].
    cbn [negb] in Hc.
    apply Bool.andb_true_iff in Hpre as [Hpre1 Hdr_ok].
    apply Bool.andb_true_iff in Hpre1 as [Hfresh Hhbm_ok].
    unfold tile_program_nki_hbm_okb in Hhbm_ok.
    apply Bool.andb_true_iff in Hhbm_ok as [Hhbm_ok1 _].
    apply Bool.andb_true_iff in Hhbm_ok1 as [Hdisj _].
    destruct (lower_stmts_nki tpl (tp_body tp)) as [body'|] eqn:Hlow; [|discriminate].
    set (hbm_allocs := lower_output_hbm_decls_nki (tp_param_names tp) (tp_hbm_decls tp)) in *.
    set (full_body := fold_nki_alloc_zero_stmts (hbm_allocs ++ body')) in *.
    destruct (tile_stmts_nki_meta_okb (nki_meta_of_stmts full_body) (tp_body tp) &&
              nki_psum_alloc_meta_okb (nki_meta_of_stmts full_body) body') eqn:Hmeta_all;
      [|discriminate].
    apply Bool.andb_true_iff in Hmeta_all as [Hmeta Hpm].
    set (nk := mk_nki_kernel (tp_name tp) (tp_param_names tp) (tp_return_names tp)
                 (tp_sbuf_ssa_unpin tp) (tp_lnc_cores tp) full_body) in *.
    apply finalize_nki_artifact_sound in Hc as [Hbe [Hpol [Hlnc [Hdisc [Hemit Hex]]]]].
    destruct (emit_verified_nki_all_paths_sound _ _ _ _ Hemit)
      as [gen1 [st_s [Hgen1 [Hrun [_ Hpaths]]]]].
    destruct (emit_verified_nki_ports_legal _ _ _ _ Hemit) as [gen2 [Hgen2 Hports]].
    rewrite Hgen in Hgen1, Hgen2. injection Hgen1 as <-. injection Hgen2 as <-.
    repeat split; try assumption.
    left. repeat split; try assumption.
    exists nk, gen, st_s.
    repeat split; try assumption.
    intros hw st st' Hlaws Hneg_nan Hev.
    unfold nk in Hev. cbn [nk_body] in Hev.
    set (meta := nki_meta_of_stmts full_body) in *.
    unfold full_body in Hev.
    apply (proj1 (fold_nki_alloc_zero_sound _ _ _ _ _)) in Hev.
    apply eval_nki_stmts_app in Hev as [st1 [Hhbm Hbody_ev]].
    pose proof (eval_nki_stmts_hbm_allocs_frame _ _ _ _ _ _ Hhbm) as Hframe.
    destruct (lower_stmts_nki_refines pol tpl meta hw (tp_body tp) body' st1 st'
                Hlaws Htpol Hneg_nan Hlow Hmeta Hpm Hfresh Hdr_ok Hbody_ev)
      as [st_t [Ht Hag]].
    exists st1, st_t. split; [exact Hframe | split; [exact Ht | exact Hag]].
  - (* Google TPU Mosaic branch *)
    destruct (mosaic_target_gen target) as [gen|] eqn:Hgen_m; [|discriminate].
    destruct (match pol with TilePolicyBounded => true | TilePolicyExact => forallb tile_stmt_mos_exact_okb (tp_body tp) end) eqn:Hmos_ex;
      [|discriminate].
    unfold lower_tile_program_to_mosaic in Hc.
    destruct (map_option lower_hbm_arg_mos (tp_hbm_decls tp)) as [args|]; [|discriminate].
    destruct (lower_stmts_mos mpl 0%Z (tp_body tp)) as [[body' sem']|] eqn:Hlow; [|discriminate].
    set (body_pipe := mosaic_pipeline_dma_stmts body') in *.
    destruct (tile_stmts_mos_spaces_okb (mosaic_vmem_vars body_pipe) (tp_body tp) &&
              tile_stmts_mos_shapes_okb (mosaic_vmem_shapes body_pipe) (tp_body tp) &&
              tile_stmts_mos_ivs_okb [] (tp_body tp)) eqn:Hsp_ivs;
      [|discriminate].
    apply Bool.andb_true_iff in Hsp_ivs as [Hsp_sh Hivs].
    apply Bool.andb_true_iff in Hsp_sh as [Hsp Hsh].
    set (mk := mk_mosaic_kernel (tp_name tp) args body_pipe) in *.
    apply finalize_mosaic_artifact_sound in Hc as [Hbe [Hpol [Hlnc [Hdisc [Hemit Hex]]]]].
    destruct (emit_verified_mosaic_all_paths_sound _ _ _ _ Hemit)
      as [gen1 [st_s [Hgen1 [Hgeom [Hrun [_ Hpaths]]]]]].
    rewrite Hgen_m in Hgen1. injection Hgen1 as <-.
    repeat split; try assumption.
    right. repeat split; try assumption.
    exists mk, gen, st_s.
    repeat split; try assumption.
    intros hw st st' Hlaws Hev.
    unfold mk in Hev. cbn [mk_body] in Hev.
    apply (proj1 (eval_mosaic_stmts_pipeline_dma_iff _ _ _ _ _ _)) in Hev.
    eapply lower_stmts_mos_refines;
      [exact Hlaws | exact Htpol | intro Hp; subst pol; exact Hmos_ex
      | exact Hlow | exact Hsp | exact Hsh | exact Hivs | exact Hev].
Qed.
