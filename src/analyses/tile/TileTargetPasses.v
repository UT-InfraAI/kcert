(** * Verified Target-Local ISA Optimization Passes ([T1..T5]) over [TileKernelIR].

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Implements and proves operational semantic preservation over
    [AtomicTileSemantics.eval_tile_stmts] and policy preservation over
    [TileKernelIR.tile_stmts_policy_okb] for all 5 target-local ISA passes:
    - **T1 ([pass_peel_first_psum_iter_stmts])**: First-iteration PSUM peel,
      specializing [TamOnLoopIv iv] to [TamOverwrite] on iteration 0 and
      [TamAccum] on iterations [>= 1] when [iv] is unshadowed and the loop
      body contains no [TsAllocTile]/[TsAllocAccum].
    - **T2 ([pass_rotate_psum_banks_stmts], [pass_scope_transpose_banks_stmts])**:
      Bijective 8-bank PSUM rotation [rot_bank shift b := (b + shift) mod 8]
      and contraction-disjoint sequential transpose bank scoping over free
      PSUM banks.
    - **T3 ([pass_dual_engine_drain_stmts], [row_partition_drain_grid_equiv])**:
      Dual-engine PSUM->SBUF drain split across Vector Engine ([bank < split])
      and Scalar Engine ([bank >= split]) for unscaled drains, preserving
      scaled drains on Vector Engine and both [TrnNCv2] and [TrnNCv3] port
      legality, plus an exact row-partitioned drain grid equivalence theorem.
    - **T4 ([pass_offload_ve_to_se_stmts])**: Vector-to-Scalar Engine offload
      for constant-scalar multiply ([TileBinMul], no fused [op1], non-[TscRef])
      and [TileUnaryNeg]/[TileUnaryAbs]/[TileUnarySquare] (never offloading
      [TileUnaryCopy], [TileUnaryCast], or [TileUnarySqrt]).
    - **T5 ([pass_local_isa_fusion_stmts])**: 4 proved local ISA fusion rules
      with decidable SBUF liveness framing:
      (a) Scaled PSUM drain ([fuse_scaled_drain]),
      (b) Fused [exp(x * const_sc)] ([fuse_exp_scale], bounded mode only),
      (c) Fused [square(x); row_reduce] -> [TsActReduce] ([fuse_act_reduce],
          bounded mode only),
      (d) Copy forwarding ([fuse_copy_forward]).
    - **Master Pipeline ([run_tile_target_passes])**: Target-dispatched
      composition with metadata, policy, and end-to-end HBM soundness proofs
      ([run_tile_target_passes_sound]). *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import TrnScratchpad TrnTileLifecycle.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileKernelIR AtomicTileSemantics
  TileSchedulePasses TileProgramAlloc.
Import ListNotations.

(** ** 0. Shared Size Induction & Tag-Equivalence Infrastructure *)

Fixpoint tile_stmt_size (st : tile_stmt) {struct st} : nat :=
  let fix go (xs : list tile_stmt) {struct xs} : nat :=
    match xs with
    | [] => 0%nat
    | s :: rest => S (tile_stmt_size s + go rest)
    end in
  match st with
  | TsFor _ _ _ _ _ body => S (go body)
  | TsIf _ tb eb => S (go tb + go eb)
  | _ => 1%nat
  end.

Fixpoint tile_stmts_size (xs : list tile_stmt) : nat :=
  match xs with
  | [] => 0%nat
  | s :: rest => S (tile_stmt_size s + tile_stmts_size rest)
  end.

Local Lemma tile_stmt_size_go_eq : forall xs,
  (fix go (l : list tile_stmt) : nat :=
     match l with
     | [] => 0%nat
     | s :: rest => S (tile_stmt_size s + go rest)
     end) xs =
  tile_stmts_size xs.
Proof.
  induction xs as [|s rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma tile_stmt_size_in_list : forall s xs,
  In s xs -> (tile_stmt_size s < tile_stmts_size xs)%nat.
Proof.
  intros s xs. induction xs as [|a rest IH]; cbn; intro Hin; [contradiction|].
  destruct Hin as [<- | Hin]; [lia | specialize (IH Hin); lia].
Qed.

Local Lemma tile_stmt_size_in_for : forall iv lo hi step kind body s,
  In s body ->
  (tile_stmt_size s < tile_stmt_size (TsFor iv lo hi step kind body))%nat.
Proof.
  intros iv lo hi step kind body s Hin.
  cbn. rewrite tile_stmt_size_go_eq.
  pose proof (tile_stmt_size_in_list s body Hin). lia.
Qed.

Local Lemma tile_stmt_size_in_if_then : forall cond tb eb s,
  In s tb ->
  (tile_stmt_size s < tile_stmt_size (TsIf cond tb eb))%nat.
Proof.
  intros cond tb eb s Hin.
  cbn [tile_stmt_size]. rewrite (tile_stmt_size_go_eq tb), (tile_stmt_size_go_eq eb).
  pose proof (tile_stmt_size_in_list s tb Hin). lia.
Qed.

Local Lemma tile_stmt_size_in_if_else : forall cond tb eb s,
  In s eb ->
  (tile_stmt_size s < tile_stmt_size (TsIf cond tb eb))%nat.
Proof.
  intros cond tb eb s Hin.
  cbn [tile_stmt_size]. rewrite (tile_stmt_size_go_eq tb), (tile_stmt_size_go_eq eb).
  pose proof (tile_stmt_size_in_list s eb Hin). lia.
Qed.

Local Lemma tile_stmt_ind_strong : forall (P : tile_stmt -> Prop),
  (forall st, (forall st', (tile_stmt_size st' < tile_stmt_size st)%nat -> P st') -> P st) ->
  forall st, P st.
Proof.
  intros P Hstep st.
  assert (H : forall n s, (tile_stmt_size s <= n)%nat -> P s).
  { induction n as [|n IH]; intros s Hle.
    - apply Hstep. intros s' Hlt. exfalso; lia.
    - apply Hstep. intros s' Hlt. apply IH. lia. }
  exact (H (tile_stmt_size st) st (Nat.le_refl _)).
Qed.

Definition buf_ref_tag_equiv (b1 b2 : tile_buf_ref) : Prop :=
  match b1, b2 with
  | TbrAccum _ nm1, TbrAccum _ nm2 => nm1 = nm2
  | _, _ => b1 = b2
  end.

Definition ref_tag_equiv (r1 r2 : tile_ref) : Prop :=
  buf_ref_tag_equiv (tr_id r1) (tr_id r2) /\ tr_slices r1 = tr_slices r2.

Definition scalar_tag_equiv (sc1 sc2 : tile_scalar) : Prop :=
  match sc1, sc2 with
  | TscRef r1, TscRef r2 => ref_tag_equiv r1 r2
  | _, _ => sc1 = sc2
  end.

Definition opt_scalar_tag_equiv (o1 o2 : option tile_scalar) : Prop :=
  match o1, o2 with
  | None, None => True
  | Some s1, Some s2 => scalar_tag_equiv s1 s2
  | _, _ => False
  end.

Definition opt_op1_tag_equiv
    (o1 o2 : option (tile_bin_op * tile_scalar)) : Prop :=
  match o1, o2 with
  | None, None => True
  | Some (op1, s1), Some (op2, s2) => op1 = op2 /\ scalar_tag_equiv s1 s2
  | _, _ => False
  end.

Definition opt_dom_tag_equiv
    (o1 o2 : option (tile_scalar * tile_scalar)) : Prop :=
  match o1, o2 with
  | None, None => True
  | Some (a1, b1), Some (a2, b2) =>
      scalar_tag_equiv a1 a2 /\ scalar_tag_equiv b1 b2
  | _, _ => False
  end.

Definition opt_ref_tag_equiv (o1 o2 : option tile_ref) : Prop :=
  match o1, o2 with
  | None, None => True
  | Some r1, Some r2 => ref_tag_equiv r1 r2
  | _, _ => False
  end.

Lemma buf_ref_tag_equiv_refl : forall b, buf_ref_tag_equiv b b.
Proof. destruct b; reflexivity. Qed.

Lemma buf_ref_tag_equiv_sym : forall b1 b2,
  buf_ref_tag_equiv b1 b2 -> buf_ref_tag_equiv b2 b1.
Proof. destruct b1, b2; cbn; intro H; try congruence; symmetry; exact H. Qed.

Lemma ref_tag_equiv_refl : forall r, ref_tag_equiv r r.
Proof. intro r. split; [apply buf_ref_tag_equiv_refl | reflexivity]. Qed.

Lemma ref_tag_equiv_sym : forall r1 r2,
  ref_tag_equiv r1 r2 -> ref_tag_equiv r2 r1.
Proof.
  intros r1 r2 [H1 H2]. split; [apply buf_ref_tag_equiv_sym; exact H1 | symmetry; exact H2].
Qed.

Lemma scalar_tag_equiv_refl : forall sc, scalar_tag_equiv sc sc.
Proof. destruct sc; cbn; [reflexivity | reflexivity | reflexivity | apply ref_tag_equiv_refl]. Qed.

Lemma scalar_tag_equiv_sym : forall sc1 sc2,
  scalar_tag_equiv sc1 sc2 -> scalar_tag_equiv sc2 sc1.
Proof.
  destruct sc1, sc2; cbn; intro H; try congruence; apply ref_tag_equiv_sym; exact H.
Qed.

Lemma opt_scalar_tag_equiv_sym : forall o1 o2,
  opt_scalar_tag_equiv o1 o2 -> opt_scalar_tag_equiv o2 o1.
Proof.
  destruct o1, o2; cbn; intro H; try exact H; apply scalar_tag_equiv_sym; exact H.
Qed.

Lemma opt_op1_tag_equiv_sym : forall o1 o2,
  opt_op1_tag_equiv o1 o2 -> opt_op1_tag_equiv o2 o1.
Proof.
  destruct o1 as [[op1 s1]|], o2 as [[op2 s2]|]; cbn; intro H; try exact H.
  destruct H as [Hop Hs]. split; [symmetry; exact Hop | apply scalar_tag_equiv_sym; exact Hs].
Qed.

Lemma opt_dom_tag_equiv_sym : forall o1 o2,
  opt_dom_tag_equiv o1 o2 -> opt_dom_tag_equiv o2 o1.
Proof.
  destruct o1 as [[a1 b1]|], o2 as [[a2 b2]|]; cbn; intro H; try exact H.
  destruct H as [Ha Hb]. split; apply scalar_tag_equiv_sym; assumption.
Qed.

Lemma opt_ref_tag_equiv_sym : forall o1 o2,
  opt_ref_tag_equiv o1 o2 -> opt_ref_tag_equiv o2 o1.
Proof.
  destruct o1, o2; cbn; intro H; try exact H; apply ref_tag_equiv_sym; exact H.
Qed.

Local Lemma ref_tag_equiv_name : forall r1 r2,
  ref_tag_equiv r1 r2 ->
  tile_ref_name r1 = tile_ref_name r2.
Proof.
  intros [b1 sl1] [b2 sl2] [Hb _]. cbn in *.
  destruct b1, b2; cbn in Hb; try discriminate; try (inversion Hb; subst); reflexivity.
Qed.

Lemma eval_ref_read_tag_equiv : forall st r1 r2,
  ref_tag_equiv r1 r2 ->
  eval_ref_read st r1 = eval_ref_read st r2.
Proof.
  intros st [b1 sl1] [b2 sl2] [Hb Hsl]. cbn in *. subst sl2.
  destruct b1, b2; cbn in Hb; try discriminate; try (inversion Hb; subst);
    unfold eval_ref_read; cbn;
    (destruct (eval_slices_all (tes_env st) (tes_pid st) sl1) as [axs|]; [|reflexivity]);
    destruct (slices_2d_window_strided _ 0%nat axs) as [[[r0 c0] rl] cl];
    reflexivity.
Qed.

Lemma eval_ref_write_tag_equiv : forall st r1 r2 dims g,
  ref_tag_equiv r1 r2 ->
  eval_ref_write st r1 dims g = eval_ref_write st r2 dims g.
Proof.
  intros st [b1 sl1] [b2 sl2] dims g [Hb Hsl]. cbn in *. subst sl2.
  destruct b1, b2; cbn in Hb; try discriminate; try (inversion Hb; subst);
    unfold eval_ref_write; cbn;
    (destruct (eval_slices_all (tes_env st) (tes_pid st) sl1) as [axs|]; [|reflexivity]);
    destruct (slices_2d_window_strided _ 0%nat axs) as [[[r0 c0] rl] cl];
    reflexivity.
Qed.

Lemma eval_tile_scalar_tag_equiv : forall hw st sc1 sc2,
  scalar_tag_equiv sc1 sc2 ->
  eval_tile_scalar hw st sc1 = eval_tile_scalar hw st sc2.
Proof.
  intros hw st sc1 sc2 H.
  destruct sc1, sc2; cbn in H |- *; try discriminate; try (inversion H; subst; reflexivity).
  rewrite (eval_ref_read_tag_equiv st ref ref0 H). reflexivity.
Qed.

Lemma eval_tile_scalar_opt_tag_equiv : forall hw st o1 o2,
  opt_scalar_tag_equiv o1 o2 ->
  eval_tile_scalar_opt hw st o1 = eval_tile_scalar_opt hw st o2.
Proof.
  intros hw st [s1|] [s2|] H; cbn in *; try contradiction; [|reflexivity].
  rewrite (eval_tile_scalar_tag_equiv hw st s1 s2 H). reflexivity.
Qed.

Lemma eval_tile_scalar_row_tag_equiv : forall hw st sc1 sc2,
  scalar_tag_equiv sc1 sc2 ->
  eval_tile_scalar_row hw st sc1 = eval_tile_scalar_row hw st sc2.
Proof.
  intros hw st sc1 sc2 H.
  destruct sc1, sc2; cbn in H |- *; try discriminate; try (inversion H; subst; reflexivity).
  rewrite (eval_ref_read_tag_equiv st ref ref0 H).
  destruct H as [Hb _].
  destruct (tr_id ref), (tr_id ref0); cbn in Hb; try discriminate; reflexivity.
Qed.

Lemma eval_tile_scalar_row_opt_tag_equiv : forall hw st o1 o2,
  opt_scalar_tag_equiv o1 o2 ->
  eval_tile_scalar_row_opt hw st o1 = eval_tile_scalar_row_opt hw st o2.
Proof.
  intros hw st [s1|] [s2|] H; cbn in *; try contradiction; [|reflexivity].
  rewrite (eval_tile_scalar_row_tag_equiv hw st s1 s2 H). reflexivity.
Qed.

(** Two statements are tag-equivalent if they differ only in PSUM bank tags
    and [use_se] engine-routing annotations (which do not affect
    [AtomicTileSemantics]). *)
Inductive stmt_tag_equiv : tile_stmt -> tile_stmt -> Prop :=
| SteAllocTile : forall tid nm p f dt z,
    stmt_tag_equiv (TsAllocTile tid nm p f dt z) (TsAllocTile tid nm p f dt z)
| SteZeroTile : forall tid nm,
    stmt_tag_equiv (TsZeroTile tid nm) (TsZeroTile tid nm)
| SteFreeTile : forall tid,
    stmt_tag_equiv (TsFreeTile tid) (TsFreeTile tid)
| SteAllocAccum : forall b1 b2 nm p f,
    stmt_tag_equiv (TsAllocAccum b1 nm p f) (TsAllocAccum b2 nm p f)
| SteLet : forall iv e,
    stmt_tag_equiv (TsLet iv e) (TsLet iv e)
| SteFor : forall iv lo hi step kind body1 body2,
    Forall2 stmt_tag_equiv body1 body2 ->
    stmt_tag_equiv (TsFor iv lo hi step kind body1) (TsFor iv lo hi step kind body2)
| SteIf : forall cond tb1 tb2 eb1 eb2,
    Forall2 stmt_tag_equiv tb1 tb2 ->
    Forall2 stmt_tag_equiv eb1 eb2 ->
    stmt_tag_equiv (TsIf cond tb1 eb1) (TsIf cond tb2 eb2)
| SteHbmLoad : forall d1 d2 s1 s2 p f zp,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 ->
    stmt_tag_equiv (TsHbmLoad d1 s1 p f zp) (TsHbmLoad d2 s2 p f zp)
| SteHbmStore : forall d1 d2 s1 s2 p f,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 ->
    stmt_tag_equiv (TsHbmStore d1 s1 p f) (TsHbmStore d2 s2 p f)
| SteContraction : forall b1 b2 a1 a2 l1 l2 r1 r2 m k n dt am dr,
    ref_tag_equiv a1 a2 -> ref_tag_equiv l1 l2 -> ref_tag_equiv r1 r2 ->
    stmt_tag_equiv (TsContraction b1 a1 l1 r1 m k n dt am dr)
                   (TsContraction b2 a2 l2 r2 m k n dt am dr)
| SteAccumDrain : forall d1 d2 b1 b2 an m n sc1 sc2 se1 se2,
    ref_tag_equiv d1 d2 -> opt_scalar_tag_equiv sc1 sc2 ->
    stmt_tag_equiv (TsAccumDrain d1 b1 an m n sc1 se1)
                   (TsAccumDrain d2 b2 an m n sc2 se2)
| SteTranspose : forall tb1 tb2 tn d1 d2 s1 s2 r c dt be,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 ->
    stmt_tag_equiv (TsTranspose tb1 tn d1 s1 r c dt be)
                   (TsTranspose tb2 tn d2 s2 r c dt be)
| SteRowReduce : forall d1 d2 s1 s2 rop ax p f,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 ->
    stmt_tag_equiv (TsRowReduce d1 s1 rop ax p f) (TsRowReduce d2 s2 rop ax p f)
| SteBroadcastRow : forall d1 d2 s1 s2 p f dt,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 ->
    stmt_tag_equiv (TsBroadcastRow d1 s1 p f dt) (TsBroadcastRow d2 s2 p f dt)
| SteElemBinary : forall d1 d2 l1 l2 r1 r2 bop dims,
    ref_tag_equiv d1 d2 -> ref_tag_equiv l1 l2 -> ref_tag_equiv r1 r2 ->
    stmt_tag_equiv (TsElemBinary d1 l1 r1 bop dims) (TsElemBinary d2 l2 r2 bop dims)
| SteElemScalar : forall d1 d2 s1 s2 op0 c0_1 c0_2 op1_1 op1_2 se1 se2 dims,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 ->
    scalar_tag_equiv c0_1 c0_2 -> opt_op1_tag_equiv op1_1 op1_2 ->
    stmt_tag_equiv (TsElemScalar d1 s1 op0 c0_1 op1_1 se1 dims)
                   (TsElemScalar d2 s2 op0 c0_2 op1_2 se2 dims)
| SteFillScalar : forall d1 d2 c1 c2 dims,
    ref_tag_equiv d1 d2 -> scalar_tag_equiv c1 c2 ->
    stmt_tag_equiv (TsFillScalar d1 c1 dims) (TsFillScalar d2 c2 dims)
| SteElemLut : forall d1 d2 s1 s2 lop sc1 sc2 dom1 dom2 ve dims,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 ->
    opt_scalar_tag_equiv sc1 sc2 -> opt_dom_tag_equiv dom1 dom2 ->
    stmt_tag_equiv (TsElemLut d1 s1 lop sc1 dom1 ve dims)
                   (TsElemLut d2 s2 lop sc2 dom2 ve dims)
| SteElemUnaryExact : forall d1 d2 s1 s2 uop se1 se2 dims,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 ->
    stmt_tag_equiv (TsElemUnaryExact d1 s1 uop se1 dims)
                   (TsElemUnaryExact d2 s2 uop se2 dims)
| SteActReduce : forall d1 d2 s1 s2 act b1 b2 rop rd1 rd2 p f,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 ->
    opt_ref_tag_equiv b1 b2 -> ref_tag_equiv rd1 rd2 ->
    stmt_tag_equiv (TsActReduce d1 s1 act b1 rop rd1 p f)
                   (TsActReduce d2 s2 act b2 rop rd2 p f)
| SteCausalMask : forall d1 d2 s1 s2 w off fv1 fv2,
    ref_tag_equiv d1 d2 -> ref_tag_equiv s1 s2 -> scalar_tag_equiv fv1 fv2 ->
    stmt_tag_equiv (TsCausalMask d1 s1 w off fv1) (TsCausalMask d2 s2 w off fv2)
| SteAffineScan : forall d1 d2 a1 a2 b1 b2 i1 i2 o0 o1 p f,
    ref_tag_equiv d1 d2 -> ref_tag_equiv a1 a2 ->
    ref_tag_equiv b1 b2 -> ref_tag_equiv i1 i2 ->
    stmt_tag_equiv (TsAffineScan d1 a1 b1 i1 o0 o1 p f)
                   (TsAffineScan d2 a2 b2 i2 o0 o1 p f)
| SteCoreBarrier : forall t,
    stmt_tag_equiv (TsCoreBarrier t) (TsCoreBarrier t).

Local Fixpoint stmt_tag_equiv_refl (s : tile_stmt) {struct s} : stmt_tag_equiv s s.
Proof.
  destruct s; constructor;
    try apply ref_tag_equiv_refl;
    try apply scalar_tag_equiv_refl;
    try (destruct scale_opt; cbn; [apply scalar_tag_equiv_refl | exact I]);
    try (destruct op1_opt as [[op1 sc1]|]; cbn; [split; [reflexivity | apply scalar_tag_equiv_refl] | exact I]);
    try (destruct domain_opt as [[lo hi]|]; cbn; [split; apply scalar_tag_equiv_refl | exact I]);
    try (destruct bias_opt; cbn; [apply ref_tag_equiv_refl | exact I]).
  - induction body as [|hd tl IH]; constructor; [apply stmt_tag_equiv_refl | exact IH].
  - induction then_b as [|hd tl IH]; constructor; [apply stmt_tag_equiv_refl | exact IH].
  - induction else_b as [|hd tl IH]; constructor; [apply stmt_tag_equiv_refl | exact IH].
Qed.

Local Lemma Forall2_sym_gen : forall {A : Type} (R : A -> A -> Prop) l1 l2,
  (forall x y, R x y -> R y x) ->
  Forall2 R l1 l2 -> Forall2 R l2 l1.
Proof.
  intros A R l1 l2 Hsym H. induction H; constructor; auto.
Qed.

Local Fixpoint stmt_tag_equiv_sym (s1 s2 : tile_stmt) (H : stmt_tag_equiv s1 s2) {struct H}
    : stmt_tag_equiv s2 s1.
Proof.
  destruct H; constructor;
    try apply ref_tag_equiv_sym;
    try apply scalar_tag_equiv_sym;
    try apply opt_scalar_tag_equiv_sym;
    try apply opt_op1_tag_equiv_sym;
    try apply opt_dom_tag_equiv_sym;
    try apply opt_ref_tag_equiv_sym;
    try assumption.
  - induction H; constructor; [apply stmt_tag_equiv_sym; exact H | exact IHForall2].
  - induction H; constructor; [apply stmt_tag_equiv_sym; exact H | exact IHForall2].
  - induction H0; constructor; [apply stmt_tag_equiv_sym; exact H0 | exact IHForall2].
Qed.

Local Lemma eval_tile_mut_tag_equiv_fwd : forall hw,
  (forall st s1 st', eval_tile_stmt hw st s1 st' ->
     forall s2, stmt_tag_equiv s1 s2 -> eval_tile_stmt hw st s2 st') /\
  (forall st ss1 st', eval_tile_stmts hw st ss1 st' ->
     forall ss2, Forall2 stmt_tag_equiv ss1 ss2 -> eval_tile_stmts hw st ss2 st') /\
  (forall iv l s k rem body1 st st', eval_tile_for_iter hw iv l s k rem body1 st st' ->
     forall body2, Forall2 stmt_tag_equiv body1 body2 ->
     eval_tile_for_iter hw iv l s k rem body2 st st').
Proof.
  intro hw.
  apply (eval_tile_mut_ind hw
    (fun st s1 st' _ => forall s2, stmt_tag_equiv s1 s2 -> eval_tile_stmt hw st s2 st')
    (fun st ss1 st' _ => forall ss2, Forall2 stmt_tag_equiv ss1 ss2 -> eval_tile_stmts hw st ss2 st')
    (fun iv l s k rem body1 st st' _ =>
       forall body2, Forall2 stmt_tag_equiv body1 body2 ->
       eval_tile_for_iter hw iv l s k rem body2 st st')).
  - (* AllocTileFalse *) intros st tid nm p f dt s2 H. inversion H; subst; constructor.
  - (* AllocTileTrue *) intros st tid nm p f dt s2 H. inversion H; subst; constructor.
  - (* ZeroTile *) intros st tid nm s2 H. inversion H; subst; constructor.
  - (* FreeTile *) intros st tid s2 H. inversion H; subst; constructor.
  - (* AllocAccum *) intros st bank nm p f s2 H. inversion H; subst; constructor.
  - (* Let *) intros st iv expr z He s2 H. inversion H; subst; constructor; exact He.
  - (* For *) intros st iv lo hi step kind body l h s st' Hlo Hhi Hs Hpos Hiter IH s2 H.
    inversion H; subst. eapply EvalFor; eauto.
  - (* IfTrue *) intros st cond tb eb st' Hc Htb IH s2 H.
    inversion H; subst. apply EvalIfTrue; [exact Hc | apply IH; assumption].
  - (* IfFalse *) intros st cond tb eb st' Hc Heb IH s2 H.
    inversion H; subst. apply EvalIfFalse; [exact Hc | apply IH; assumption].
  - (* HbmLoadNoPad *) intros st dst src p f g st' Hr Hw s2 H.
    inversion H; subst.
    eapply EvalHbmLoadNoPad;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* HbmLoadZeroPad *) intros st dst src p f g st' Hr Hw s2 H.
    inversion H; subst.
    eapply EvalHbmLoadZeroPad;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* HbmStore *) intros st dst src p f g st' Hr Hw s2 H.
    inversion H; subst.
    eapply EvalHbmStore;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* Contraction *)
    intros st bank acc lhs rhs m k n dt am dr is_acc gl gr ga go st' Ham Hl Hr Ha Hmm Hw s2 H.
    inversion H; subst.
    eapply EvalContraction; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hl | eassumption]
      |erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_read_tag_equiv; [exact Ha | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* AccumDrainNoScale *) intros st dst bank an m n se go st' Hpw Hw s2 H.
    inversion H; subst.
    destruct sc2; [cbn in *; contradiction|].
    eapply EvalAccumDrainNoScale.
    + rewrite <- (ref_tag_equiv_name _ _ ltac:(eassumption)). exact Hpw.
    + erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption].
  - (* AccumDrainScaled *) intros st dst bank an m n sc se sv go st' Hsc Hpw Hw s2 H.
    inversion H; subst.
    destruct sc2 as [sc2'|]; [|cbn in *; contradiction].
    eapply EvalAccumDrainScaled; try eassumption.
    + erewrite <- eval_tile_scalar_tag_equiv; [exact Hsc | eassumption].
    + rewrite <- (ref_tag_equiv_name _ _ ltac:(eassumption)). exact Hpw.
    + erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption].
  - (* Transpose *) intros st tb tn dst src r c dt be gs go st' Hr Htr Hw s2 H.
    inversion H; subst.
    eapply EvalTranspose; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* RowReduceAxis1 *) intros st dst src rop p f gs go st' Hr Hpw Hw s2 H.
    inversion H; subst.
    eapply EvalRowReduceAxis1; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* RowReduceAxis0 *) intros st dst src rop p f gs go st' Hr Hpw Hw s2 H.
    inversion H; subst.
    eapply EvalRowReduceAxis0; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* BroadcastRow *) intros st dst src p f dt gs st' Hr Hw s2 H.
    inversion H; subst.
    eapply EvalBroadcastRow;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* ElemBinary *) intros st dst lhs rhs bop dims gl gr go st' Hl Hr Hpw Hw s2 H.
    inversion H; subst.
    eapply EvalElemBinary; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hl | eassumption]
      |erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* ElemScalar1 *) intros st dst src op0 c0 se dims gs s0 go st' Hr Hs0 Hpw Hw s2 H.
    inversion H; subst.
    destruct op1_2; [cbn in *; contradiction|].
    eapply EvalElemScalar1; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_tile_scalar_row_tag_equiv; [exact Hs0 | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* ElemScalar2 *) intros st dst src op0 c0 op1 c1 se dims gs s0 s1 go st' Hr Hs0 Hs1 Hpw Hw s2 H.
    inversion H; subst.
    destruct op1_2 as [[op1' c1']|]; [|cbn in *; contradiction].
    match goal with
    | Hop : opt_op1_tag_equiv _ _ |- _ => destruct Hop as [<- Hc1]
    end.
    eapply EvalElemScalar2; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_tile_scalar_row_tag_equiv; [exact Hs0 | eassumption]
      |erewrite <- eval_tile_scalar_row_tag_equiv; [exact Hs1 | exact Hc1]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* FillScalar *) intros st dst c0 dims v st' Hc Hw s2 H.
    inversion H; subst.
    eapply EvalFillScalar;
      [erewrite <- eval_tile_scalar_tag_equiv; [exact Hc | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* ElemLut *) intros st dst src lop sc dom ve dims gs sv go st' Hr Hsc Hpw Hw s2 H.
    inversion H; subst.
    eapply EvalElemLut; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_tile_scalar_row_opt_tag_equiv; [exact Hsc | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* ElemUnaryExact *) intros st dst src uop se dims gs go st' Hr Hpw Hw s2 H.
    inversion H; subst.
    eapply EvalElemUnaryExact; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* ActReduce *)
    intros st dst src act bias rop rd p f gs gb ga gr st1 st' Hr Hb Hpw1 Hw1 Hpw2 Hw2 s2 H.
    inversion H; subst.
    eapply EvalActReduce; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |destruct bias as [b1|], b2 as [b2'|], gb as [gb'|];
         cbn in *; try contradiction; try exact I;
       erewrite <- eval_ref_read_tag_equiv; [exact Hb | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw1 | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw2 | eassumption]].
  - (* CausalMask *) intros st dst src w off fv gs ov fvv go st' Hr Hoff Hfv Hcm Hw s2 H.
    inversion H; subst.
    eapply EvalCausalMask; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Hr | eassumption]
      |erewrite <- eval_tile_scalar_tag_equiv; [exact Hfv | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* AffineScan *) intros st dst a b i o0 o1 p f ga gb gi go st' Ha Hb Hi Has Hw s2 H.
    inversion H; subst.
    eapply EvalAffineScan; try eassumption;
      [erewrite <- eval_ref_read_tag_equiv; [exact Ha | eassumption]
      |erewrite <- eval_ref_read_tag_equiv; [exact Hb | eassumption]
      |erewrite <- eval_ref_read_tag_equiv; [exact Hi | eassumption]
      |erewrite <- eval_ref_write_tag_equiv; [exact Hw | eassumption]].
  - (* CoreBarrier *) intros st t s2 H. inversion H; subst; constructor.
  - (* StmtsNil *) intros st ss2 H. inversion H; subst; constructor.
  - (* StmtsCons *) intros st s rest st1 st2 Hs IHs Hrest IHr ss2 H.
    inversion H; subst. econstructor; [apply IHs; eassumption | apply IHr; eassumption].
  - (* ForDone *) intros iv l s k body st body2 _. constructor.
  - (* ForStep *) intros iv l s k rem body st st1 st2 Hb IHb Hrest IHr body2 H.
    econstructor; [apply IHb; exact H | apply IHr; exact H].
Qed.

Lemma eval_tile_stmts_tag_equiv : forall hw st ss1 ss2 st',
  Forall2 stmt_tag_equiv ss1 ss2 ->
  (eval_tile_stmts hw st ss1 st' <-> eval_tile_stmts hw st ss2 st').
Proof.
  intros hw st ss1 ss2 st' H. split; intro Hev.
  - eapply (proj1 (proj2 (eval_tile_mut_tag_equiv_fwd hw))); eassumption.
  - eapply (proj1 (proj2 (eval_tile_mut_tag_equiv_fwd hw)));
      [exact Hev | apply Forall2_sym_gen; [exact stmt_tag_equiv_sym | exact H]].
Qed.

(** ** 1. T1 — First-Iteration PSUM Peel ([pass_peel_first_psum_iter_stmts]) *)

Definition tile_stmt_shadows_var (v : string) (st : tile_stmt) : bool :=
  tile_stmt_binds_var v st.

Definition tile_stmts_shadows_var (v : string) (stmts : list tile_stmt) : bool :=
  tile_stmts_binds_var v stmts.

Definition specialize_acc_mode_iv (iv : string) (mode : tile_acc_mode)
    (am : tile_acc_mode) : tile_acc_mode :=
  match am with
  | TamOnLoopIv v => if String.eqb v iv then mode else am
  | _ => am
  end.

Fixpoint specialize_acc_iv_stmt (iv : string) (mode : tile_acc_mode)
    (st : tile_stmt) {struct st} : tile_stmt :=
  let fix go (xs : list tile_stmt) {struct xs} : list tile_stmt :=
    match xs with
    | [] => []
    | s :: rest =>
        specialize_acc_iv_stmt iv mode s ::
        (if tile_stmt_let_shadows iv s then rest else go rest)
    end in
  match st with
  | TsContraction bank acc lhs rhs m k n dt am dr =>
      TsContraction bank acc lhs rhs m k n dt (specialize_acc_mode_iv iv mode am) dr
  | TsFor iv' lo hi step kind body =>
      TsFor iv' lo hi step kind (if String.eqb iv' iv then body else go body)
  | TsIf cond tb eb =>
      TsIf cond (go tb) (go eb)
  | _ => st
  end.

Fixpoint specialize_acc_iv_stmts (iv : string) (mode : tile_acc_mode)
    (stmts : list tile_stmt) : list tile_stmt :=
  match stmts with
  | [] => []
  | s :: rest =>
      specialize_acc_iv_stmt iv mode s ::
      (if tile_stmt_let_shadows iv s then rest else specialize_acc_iv_stmts iv mode rest)
  end.

Local Lemma specialize_acc_iv_go_eq : forall iv mode xs,
  (fix go (l : list tile_stmt) : list tile_stmt :=
     match l with
     | [] => []
     | s :: rest =>
         specialize_acc_iv_stmt iv mode s ::
         (if tile_stmt_let_shadows iv s then rest else go rest)
     end) xs =
  specialize_acc_iv_stmts iv mode xs.
Proof.
  intros iv mode xs.
  induction xs as [|s rest IH]; cbn; [reflexivity|].
  destruct (tile_stmt_let_shadows iv s); [reflexivity | rewrite IH; reflexivity].
Qed.

Fixpoint tile_stmt_has_allocb (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsAllocAccum _ _ _ _ => true
  | TsFor _ _ _ _ _ body => existsb tile_stmt_has_allocb body
  | TsIf _ tb eb => existsb tile_stmt_has_allocb tb || existsb tile_stmt_has_allocb eb
  | _ => false
  end.

Definition tile_stmts_has_allocb (stmts : list tile_stmt) : bool :=
  existsb tile_stmt_has_allocb stmts.

Fixpoint pass_peel_first_psum_iter_stmt (st : tile_stmt) {struct st}
    : list tile_stmt :=
  let fix go (xs : list tile_stmt) {struct xs} : list tile_stmt :=
    match xs with
    | [] => []
    | s :: rest => pass_peel_first_psum_iter_stmt s ++ go rest
    end in
  match st with
  | TsFor iv (TixConst 0%Z) (TixConst h) (TixConst s) kind body =>
      let body' := go body in
      if (0 <? s)%Z && (0 <? h)%Z &&
         tile_stmts_uses_acc_iv iv body' &&
         negb (tile_stmts_shadows_var iv body') &&
         negb (tile_stmts_has_allocb body') then
        TsLet iv (TixConst 0%Z) ::
        specialize_acc_iv_stmts iv TamOverwrite body' ++
        (if (s <? h)%Z then
           [TsFor iv (TixConst s) (TixConst h) (TixConst s) kind
              (specialize_acc_iv_stmts iv TamAccum body')]
         else [])
      else
        [TsFor iv (TixConst 0%Z) (TixConst h) (TixConst s) kind body']
  | TsFor iv lo hi step kind body =>
      [TsFor iv lo hi step kind (go body)]
  | TsIf cond tb eb =>
      [TsIf cond (go tb) (go eb)]
  | _ => [st]
  end.

Definition pass_peel_first_psum_iter_stmts (stmts : list tile_stmt) : list tile_stmt :=
  flat_map pass_peel_first_psum_iter_stmt stmts.

Local Lemma pass_peel_go_eq : forall xs,
  (fix go (l : list tile_stmt) : list tile_stmt :=
     match l with
     | [] => []
     | s :: rest => pass_peel_first_psum_iter_stmt s ++ go rest
     end) xs =
  pass_peel_first_psum_iter_stmts xs.
Proof.
  induction xs as [|s rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

(** Trip-count arithmetic for peeling iteration 0 of [0, h, s]. *)
Lemma tile_for_trip_count_peel_0 : forall h s : Z,
  (0 < s)%Z ->
  (0 < h)%Z ->
  tile_for_trip_count 0%Z h s =
  S (if (s <? h)%Z then tile_for_trip_count s h s else 0%nat).
Proof.
  intros h s Hs Hh.
  unfold tile_for_trip_count.
  destruct (h <=? 0)%Z eqn:Hh0; [apply Z.leb_le in Hh0; lia|].
  destruct (s <? h)%Z eqn:Hsh.
  - apply Z.ltb_lt in Hsh.
    destruct (h <=? s)%Z eqn:Hhs; [apply Z.leb_le in Hhs; lia|].
    replace (h - 0 + s - 1)%Z with ((h - s + s - 1) + 1 * s)%Z by lia.
    rewrite Z.div_add by lia.
    assert (Hq : (0 <= (h - s + s - 1) / s)%Z) by (apply Z.div_pos; lia).
    lia.
  - apply Z.ltb_ge in Hsh.
    assert (Hq1 : (1 <= (h - 0 + s - 1) / s)%Z) by (apply Z.div_le_lower_bound; lia).
    assert (Hq2 : ((h - 0 + s - 1) / s < 2)%Z) by (apply Z.div_lt_upper_bound; lia).
    lia.
Qed.

Local Lemma eval_ref_write_env_eq : forall st r dims g st',
  eval_ref_write st r dims g = Some st' ->
  tes_env st' = tes_env st.
Proof.
  intros st r dims g st' Hw.
  unfold eval_ref_write in Hw.
  destruct (eval_slices_all (tes_env st) (tes_pid st) (tr_slices r)) as [axs|]; [|discriminate].
  destruct (slices_2d_window_strided (ref_row_stride st (tr_id r)) 0%nat axs) as [[[? ?] ?] ?].
  destruct (tr_id r); try discriminate; injection Hw as <-; reflexivity.
Qed.

Local Lemma eval_ref_write_sbuf_dt_eq : forall st r dims g st',
  eval_ref_write st r dims g = Some st' ->
  tes_sbuf_dt st' = tes_sbuf_dt st.
Proof.
  intros st r dims g st' Hw.
  unfold eval_ref_write in Hw.
  destruct (eval_slices_all (tes_env st) (tes_pid st) (tr_slices r)) as [axs|]; [|discriminate].
  destruct (slices_2d_window_strided (ref_row_stride st (tr_id r)) 0%nat axs) as [[[? ?] ?] ?].
  destruct (tr_id r); try discriminate; injection Hw as <-; reflexivity.
Qed.

Local Lemma tile_stmt_binds_var_go_eq : forall v xs,
  (fix any (l : list tile_stmt) : bool :=
     match l with
     | [] => false
     | s :: rest => tile_stmt_binds_var v s || any rest
     end) xs =
  tile_stmts_binds_var v xs.
Proof.
  intros v xs. induction xs as [|s rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

(** Mutual preservation of unshadowed variable [v] and exact semantic
    equivalence of [specialize_acc_iv_stmts] when [tes_env st v = Some z]. *)
Local Lemma eval_tile_mut_specialize_acc_fwd : forall hw v mode z,
  (mode = TamOverwrite /\ z = 0%Z \/ mode = TamAccum /\ z <> 0%Z) ->
  (forall st s st', eval_tile_stmt hw st s st' ->
     tile_stmt_binds_var v s = false ->
     tes_env st v = Some z ->
     eval_tile_stmt hw st (specialize_acc_iv_stmt v mode s) st' /\
     tes_env st' v = Some z) /\
  (forall st ss st', eval_tile_stmts hw st ss st' ->
     tile_stmts_binds_var v ss = false ->
     tes_env st v = Some z ->
     eval_tile_stmts hw st (specialize_acc_iv_stmts v mode ss) st' /\
     tes_env st' v = Some z) /\
  (forall iv l s k rem body st st', eval_tile_for_iter hw iv l s k rem body st st' ->
     iv <> v ->
     tile_stmts_binds_var v body = false ->
     tes_env st v = Some z ->
     eval_tile_for_iter hw iv l s k rem (specialize_acc_iv_stmts v mode body) st st' /\
     tes_env st' v = Some z).
Proof.
  intros hw v mode z Hmz.
  apply (eval_tile_mut_ind hw
    (fun st s st' _ =>
       tile_stmt_binds_var v s = false ->
       tes_env st v = Some z ->
       eval_tile_stmt hw st (specialize_acc_iv_stmt v mode s) st' /\
       tes_env st' v = Some z)
    (fun st ss st' _ =>
       tile_stmts_binds_var v ss = false ->
       tes_env st v = Some z ->
       eval_tile_stmts hw st (specialize_acc_iv_stmts v mode ss) st' /\
       tes_env st' v = Some z)
    (fun iv l s k rem body st st' _ =>
       iv <> v ->
       tile_stmts_binds_var v body = false ->
       tes_env st v = Some z ->
       eval_tile_for_iter hw iv l s k rem (specialize_acc_iv_stmts v mode body) st st' /\
       tes_env st' v = Some z)).
  - (* AllocTileFalse *) intros st tid nm p f dt _ Hz; split; [constructor | exact Hz].
  - (* AllocTileTrue *) intros st tid nm p f dt _ Hz; split; [constructor | exact Hz].
  - (* ZeroTile *) intros st tid nm _ Hz; split; [constructor | exact Hz].
  - (* FreeTile *) intros st tid _ Hz; split; [constructor | exact Hz].
  - (* AllocAccum *) intros st b nm p f _ Hz; split; [constructor | exact Hz].
  - (* Let *) intros st iv expr val He Hno Hz.
    cbn in Hno. apply String.eqb_neq in Hno.
    split; [constructor; exact He|].
    cbn. unfold env_set. destruct (String.eqb_spec v iv); [congruence | exact Hz].
  - (* For *) intros st iv lo hi step kind body l h s st' Hlo Hhi Hstep Hs Hiter IH Hno Hz.
    cbn in Hno |- *. rewrite tile_stmt_binds_var_go_eq in Hno.
    apply Bool.orb_false_iff in Hno as [Hiv Hb].
    rewrite Hiv, specialize_acc_iv_go_eq.
    apply String.eqb_neq in Hiv.
    destruct (IH Hiv Hb Hz) as [Hiter' Hz'].
    split; [eapply EvalFor; eassumption | exact Hz'].
  - (* IfTrue *) intros st cond tb eb st' Hc Htb IH Hno Hz.
    cbn in Hno |- *. rewrite !tile_stmt_binds_var_go_eq in Hno.
    apply Bool.orb_false_iff in Hno as [Htb_no _].
    rewrite !specialize_acc_iv_go_eq.
    destruct (IH Htb_no Hz) as [Htb' Hz'].
    split; [apply EvalIfTrue; assumption | exact Hz'].
  - (* IfFalse *) intros st cond tb eb st' Hc Heb IH Hno Hz.
    cbn in Hno |- *. rewrite !tile_stmt_binds_var_go_eq in Hno.
    apply Bool.orb_false_iff in Hno as [_ Heb_no].
    rewrite !specialize_acc_iv_go_eq.
    destruct (IH Heb_no Hz) as [Heb' Hz'].
    split; [apply EvalIfFalse; assumption | exact Hz'].
  - (* HbmLoadNoPad *) intros st dst src p f g st' Hr Hw _ Hz.
    split; [eapply EvalHbmLoadNoPad; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* HbmLoadZeroPad *) intros st dst src p f g st' Hr Hw _ Hz.
    split; [eapply EvalHbmLoadZeroPad; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* HbmStore *) intros st dst src p f g st' Hr Hw _ Hz.
    split; [eapply EvalHbmStore; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* Contraction *)
    intros st bank acc lhs rhs m k n dt am dr is_acc gl gr ga go st' Ham Hl Hr Ha Hmm Hw _ Hz.
    split; [|rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
    cbn [specialize_acc_iv_stmt].
    eapply EvalContraction; try eassumption.
    destruct am as [| |u]; cbn in Ham |- *; try exact Ham.
    destruct (String.eqb_spec u v) as [->|Hne]; [|exact Ham].
    rewrite Hz in Ham.
    destruct Hmz as [[-> ->] | [-> Hnz]]; cbn in Ham |- *.
    + exact Ham.
    + destruct (Z.eqb_spec z 0%Z); [congruence | exact Ham].
  - (* AccumDrainNoScale *) intros st dst b an m n se go st' Hpw Hw _ Hz.
    split; [eapply EvalAccumDrainNoScale; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* AccumDrainScaled *) intros st dst b an m n sc se sv go st' Hsc Hpw Hw _ Hz.
    split; [eapply EvalAccumDrainScaled; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* Transpose *) intros st tb tn dst src r c dt be gs go st' Hr Htr Hw _ Hz.
    split; [eapply EvalTranspose; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* RowReduceAxis1 *) intros st dst src rop p f gs go st' Hr Hpw Hw _ Hz.
    split; [eapply EvalRowReduceAxis1; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* RowReduceAxis0 *) intros st dst src rop p f gs go st' Hr Hpw Hw _ Hz.
    split; [eapply EvalRowReduceAxis0; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* BroadcastRow *) intros st dst src p f dt gs st' Hr Hw _ Hz.
    split; [eapply EvalBroadcastRow; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemBinary *) intros st dst l r bop dims gl gr go st' Hl Hr Hpw Hw _ Hz.
    split; [eapply EvalElemBinary; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemScalar1 *) intros st dst src op0 c0 se dims gs s0 go st' Hr Hs0 Hpw Hw _ Hz.
    split; [eapply EvalElemScalar1; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemScalar2 *) intros st dst src op0 c0 op1 c1 se dims gs s0 s1 go st' Hr Hs0 Hs1 Hpw Hw _ Hz.
    split; [eapply EvalElemScalar2; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* FillScalar *) intros st dst c0 dims val st' Hc Hw _ Hz.
    split; [eapply EvalFillScalar; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemLut *) intros st dst src lop sc dom ve dims gs sv go st' Hr Hsc Hpw Hw _ Hz.
    split; [eapply EvalElemLut; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemUnaryExact *) intros st dst src uop se dims gs go st' Hr Hpw Hw _ Hz.
    split; [eapply EvalElemUnaryExact; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ActReduce *)
    intros st dst src act bias rop rd p f gs gb ga gr st1 st' Hr Hb Hpw1 Hw1 Hpw2 Hw2 _ Hz.
    split; [eapply EvalActReduce; eassumption|].
    rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw2), (eval_ref_write_env_eq _ _ _ _ _ Hw1). exact Hz.
  - (* CausalMask *) intros st dst src w off fv gs ov fvv go st' Hr Hoff Hfv Hcm Hw _ Hz.
    split; [eapply EvalCausalMask; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* AffineScan *) intros st dst a b i o0 o1 p f ga gb gi go st' Ha Hb Hi Has Hw _ Hz.
    split; [eapply EvalAffineScan; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* CoreBarrier *) intros st t _ Hz; split; [constructor | exact Hz].
  - (* StmtsNil *) intros st _ Hz; split; [constructor | exact Hz].
  - (* StmtsCons *) intros st s rest st1 st2 Hs IHs Hrest IHr Hno Hz.
    cbn in Hno |- *. apply Bool.orb_false_iff in Hno as [Hs_no Hr_no].
    destruct (IHs Hs_no Hz) as [Hs' Hz1].
    destruct (IHr Hr_no Hz1) as [Hr' Hz2].
    assert (Hnlet : tile_stmt_let_shadows v s = false).
    { destruct s; cbn in *; try reflexivity; exact Hs_no. }
    rewrite Hnlet. split; [econstructor; eassumption | exact Hz2].
  - (* ForDone *) intros iv l s k body st _ _ Hz; split; [constructor | exact Hz].
  - (* ForStep *) intros iv l s k rem body st st1 st2 Hb IHb Hrest IHr Hiv Hno Hz.
    assert (Hzk : tes_env (state_env_set st iv (l + Z.of_nat k * s)%Z) v = Some z).
    { cbn. unfold env_set. destruct (String.eqb_spec v iv); [congruence | exact Hz]. }
    destruct (IHb Hno Hzk) as [Hb' Hz1].
    destruct (IHr Hiv Hno Hz1) as [Hr' Hz2].
    split; [econstructor; eassumption | exact Hz2].
Qed.

Local Lemma eval_tile_mut_specialize_acc_bwd : forall hw v mode z,
  (mode = TamOverwrite /\ z = 0%Z \/ mode = TamAccum /\ z <> 0%Z) ->
  (forall st s_sp st', eval_tile_stmt hw st s_sp st' ->
     forall s, s_sp = specialize_acc_iv_stmt v mode s ->
     tile_stmt_binds_var v s = false ->
     tes_env st v = Some z ->
     eval_tile_stmt hw st s st' /\ tes_env st' v = Some z) /\
  (forall st ss_sp st', eval_tile_stmts hw st ss_sp st' ->
     forall ss, ss_sp = specialize_acc_iv_stmts v mode ss ->
     tile_stmts_binds_var v ss = false ->
     tes_env st v = Some z ->
     eval_tile_stmts hw st ss st' /\ tes_env st' v = Some z) /\
  (forall iv l s k rem body_sp st st', eval_tile_for_iter hw iv l s k rem body_sp st st' ->
     forall body, body_sp = specialize_acc_iv_stmts v mode body ->
     iv <> v ->
     tile_stmts_binds_var v body = false ->
     tes_env st v = Some z ->
     eval_tile_for_iter hw iv l s k rem body st st' /\ tes_env st' v = Some z).
Proof.
  intros hw v mode z Hmz.
  apply (eval_tile_mut_ind hw
    (fun st s_sp st' _ =>
       forall s, s_sp = specialize_acc_iv_stmt v mode s ->
       tile_stmt_binds_var v s = false ->
       tes_env st v = Some z ->
       eval_tile_stmt hw st s st' /\ tes_env st' v = Some z)
    (fun st ss_sp st' _ =>
       forall ss, ss_sp = specialize_acc_iv_stmts v mode ss ->
       tile_stmts_binds_var v ss = false ->
       tes_env st v = Some z ->
       eval_tile_stmts hw st ss st' /\ tes_env st' v = Some z)
    (fun iv l s k rem body_sp st st' _ =>
       forall body, body_sp = specialize_acc_iv_stmts v mode body ->
       iv <> v ->
       tile_stmts_binds_var v body = false ->
       tes_env st v = Some z ->
       eval_tile_for_iter hw iv l s k rem body st st' /\ tes_env st' v = Some z)).
  - (* AllocTileFalse *) intros st tid nm p f dt s Heq _ Hz.
    destruct s; cbn in Heq; try discriminate; inversion Heq; subst; split; [constructor | exact Hz].
  - (* AllocTileTrue *) intros st tid nm p f dt s Heq _ Hz.
    destruct s; cbn in Heq; try discriminate; inversion Heq; subst; split; [constructor | exact Hz].
  - (* ZeroTile *) intros st tid nm s Heq _ Hz.
    destruct s; cbn in Heq; try discriminate; inversion Heq; subst; split; [constructor | exact Hz].
  - (* FreeTile *) intros st tid s Heq _ Hz.
    destruct s; cbn in Heq; try discriminate; inversion Heq; subst; split; [constructor | exact Hz].
  - (* AllocAccum *) intros st b nm p f s Heq _ Hz.
    destruct s; cbn in Heq; try discriminate; inversion Heq; subst; split; [constructor | exact Hz].
  - (* Let *) intros st iv expr val He s Heq Hno Hz.
    destruct s; cbn in Heq; try discriminate; inversion Heq; subst.
    cbn in Hno. apply String.eqb_neq in Hno.
    split; [constructor; exact He|].
    cbn. unfold env_set. destruct (String.eqb_spec v iv0); [congruence | exact Hz].
  - (* For *) intros st iv lo hi step kind body_sp l h s st' Hlo Hhi Hstep Hs Hiter IH st0 Heq Hno Hz.
    destruct st0; cbn in Heq; try discriminate.
    cbn in Hno. rewrite tile_stmt_binds_var_go_eq in Hno.
    apply Bool.orb_false_iff in Hno as [Hiv Hb].
    rewrite Hiv, specialize_acc_iv_go_eq in Heq.
    inversion Heq; subst.
    apply String.eqb_neq in Hiv.
    destruct (IH body eq_refl Hiv Hb Hz) as [Hiter' Hz'].
    split; [eapply EvalFor; eassumption | exact Hz'].
  - (* IfTrue *) intros st cond tb_sp eb_sp st' Hc Htb IH st0 Heq Hno Hz.
    destruct st0; cbn in Heq; try discriminate.
    cbn in Hno. rewrite !tile_stmt_binds_var_go_eq in Hno.
    apply Bool.orb_false_iff in Hno as [Htb_no _].
    rewrite !specialize_acc_iv_go_eq in Heq.
    inversion Heq; subst.
    destruct (IH then_b eq_refl Htb_no Hz) as [Htb' Hz'].
    split; [apply EvalIfTrue; assumption | exact Hz'].
  - (* IfFalse *) intros st cond tb_sp eb_sp st' Hc Heb IH st0 Heq Hno Hz.
    destruct st0; cbn in Heq; try discriminate.
    cbn in Hno. rewrite !tile_stmt_binds_var_go_eq in Hno.
    apply Bool.orb_false_iff in Hno as [_ Heb_no].
    rewrite !specialize_acc_iv_go_eq in Heq.
    inversion Heq; subst.
    destruct (IH else_b eq_refl Heb_no Hz) as [Heb' Hz'].
    split; [apply EvalIfFalse; assumption | exact Hz'].
  - (* HbmLoadNoPad *) intros st dst src p f g st' Hr Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalHbmLoadNoPad; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* HbmLoadZeroPad *) intros st dst src p f g st' Hr Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalHbmLoadZeroPad; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* HbmStore *) intros st dst src p f g st' Hr Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalHbmStore; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* Contraction *)
    intros st bank acc_r lhs rhs m k n dt am dr is_acc gl gr ga go st' Ham Hl Hr Ha Hmm Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [|rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
    eapply EvalContraction with (is_acc := is_acc) (g_lhs := gl) (g_rhs := gr) (g_acc := ga) (g_out := go);
      [| exact Hl | exact Hr | exact Ha | exact Hmm | exact Hw].
    destruct acc as [| |u]; cbn in Ham |- *; try exact Ham.
    destruct (String.eqb u v) eqn:Eu; [|cbn in Ham; exact Ham].
    apply String.eqb_eq in Eu. subst u.
    rewrite Hz.
    destruct Hmz as [[-> ->] | [-> Hnz]]; cbn in Ham |- *.
    + exact Ham.
    + destruct (Z.eqb_spec z 0%Z); [congruence | exact Ham].
  - (* AccumDrainNoScale *) intros st dst b an m n se go st' Hpw Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalAccumDrainNoScale; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* AccumDrainScaled *) intros st dst b an m n sc se sv go st' Hsc Hpw Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalAccumDrainScaled; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* Transpose *) intros st tb tn dst src r c dt be gs go st' Hr Htr Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalTranspose; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* RowReduceAxis1 *) intros st dst src rop p f gs go st' Hr Hpw Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalRowReduceAxis1; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* RowReduceAxis0 *) intros st dst src rop p f gs go st' Hr Hpw Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalRowReduceAxis0; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* BroadcastRow *) intros st dst src p f dt gs st' Hr Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalBroadcastRow; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemBinary *) intros st dst l r bop dims gl gr go st' Hl Hr Hpw Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalElemBinary; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemScalar1 *) intros st dst src op0 c0 se dims gs s0 go st' Hr Hs0 Hpw Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalElemScalar1; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemScalar2 *) intros st dst src op0 c0 op1 c1 se dims gs s0 s1 go st' Hr Hs0 Hs1 Hpw Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalElemScalar2; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* FillScalar *) intros st dst c0 dims val st' Hc Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalFillScalar; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemLut *) intros st dst src lop sc dom ve dims gs sv go st' Hr Hsc Hpw Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalElemLut; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ElemUnaryExact *) intros st dst src uop se dims gs go st' Hr Hpw Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalElemUnaryExact; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* ActReduce *)
    intros st dst src act bias rop rd p f gs gb ga gr st1 st' Hr Hb Hpw1 Hw1 Hpw2 Hw2 st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalActReduce; eassumption|].
    rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw2), (eval_ref_write_env_eq _ _ _ _ _ Hw1). exact Hz.
  - (* CausalMask *) intros st dst src w off fv gs ov fvv go st' Hr Hoff Hfv Hcm Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalCausalMask; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* AffineScan *) intros st dst a b i o0 o1 p f ga gb gi go st' Ha Hb Hi Has Hw st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst.
    split; [eapply EvalAffineScan; eassumption | rewrite (eval_ref_write_env_eq _ _ _ _ _ Hw); exact Hz].
  - (* CoreBarrier *) intros st t st0 Heq _ Hz.
    destruct st0; cbn in Heq; try discriminate; inversion Heq; subst; split; [constructor | exact Hz].
  - (* StmtsNil *) intros st ss Heq _ Hz.
    destruct ss; cbn in Heq; [split; [constructor | exact Hz] | discriminate].
  - (* StmtsCons *) intros st s_sp rest_sp st1 st2 Hs IHs Hrest IHr ss Heq Hno Hz.
    destruct ss as [|s rest]; cbn in Heq; [discriminate|].
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hs_no Hr_no].
    assert (Hnlet : tile_stmt_let_shadows v s = false).
    { destruct s; cbn in *; try reflexivity; exact Hs_no. }
    rewrite Hnlet in Heq. inversion Heq; subst.
    destruct (IHs s eq_refl Hs_no Hz) as [Hs' Hz1].
    destruct (IHr rest eq_refl Hr_no Hz1) as [Hr' Hz2].
    split; [econstructor; eassumption | exact Hz2].
  - (* ForDone *) intros iv l s k body_sp st body _ _ _ Hz.
    split; [constructor | exact Hz].
  - (* ForStep *) intros iv l s k rem body_sp st st1 st2 Hb IHb Hrest IHr body Heq Hiv Hno Hz.
    assert (Hzk : tes_env (state_env_set st iv (l + Z.of_nat k * s)%Z) v = Some z).
    { cbn. unfold env_set. destruct (String.eqb_spec v iv); [congruence | exact Hz]. }
    destruct (IHb body Heq Hno Hzk) as [Hb' Hz1].
    destruct (IHr body Heq Hiv Hno Hz1) as [Hr' Hz2].
    split; [econstructor; eassumption | exact Hz2].
Qed.

Local Lemma eval_for_iter_shift_specialize : forall hw iv s rem k body st st',
  (0 < s)%Z ->
  tile_stmts_binds_var iv body = false ->
  (eval_tile_for_iter hw iv 0%Z s (S k) rem body st st' <->
   eval_tile_for_iter hw iv s s k rem (specialize_acc_iv_stmts iv TamAccum body) st st').
Proof.
  intros hw iv s rem.
  induction rem as [|rem' IH]; intros k body st st' Hs Hno; split; intro H.
  - inversion H; subst; constructor.
  - inversion H; subst; constructor.
  - inversion H as [|? ? ? ? ? ? ? st1 ? Hb Hrest]; subst.
    assert (Hval : (0 + Z.of_nat (S k) * s)%Z = (s + Z.of_nat k * s)%Z) by lia.
    rewrite Hval in Hb.
    assert (Hnz : (s + Z.of_nat k * s)%Z <> 0%Z) by lia.
    assert (Hz : tes_env (state_env_set st iv (s + Z.of_nat k * s)%Z) iv =
                 Some (s + Z.of_nat k * s)%Z)
      by (cbn; unfold env_set; rewrite String.eqb_refl; reflexivity).
    destruct (proj1 (proj2 (eval_tile_mut_specialize_acc_fwd hw iv TamAccum
                (s + Z.of_nat k * s)%Z (or_intror (conj eq_refl Hnz))))
                _ _ _ Hb Hno Hz) as [Hb' _].
    eapply EvalForStep; [exact Hb' | apply (proj1 (IH (S k) body st1 st' Hs Hno)); exact Hrest].
  - inversion H as [|? ? ? ? ? ? ? st1 ? Hb Hrest]; subst.
    assert (Hnz : (s + Z.of_nat k * s)%Z <> 0%Z) by lia.
    assert (Hz : tes_env (state_env_set st iv (s + Z.of_nat k * s)%Z) iv =
                 Some (s + Z.of_nat k * s)%Z)
      by (cbn; unfold env_set; rewrite String.eqb_refl; reflexivity).
    destruct (proj1 (proj2 (eval_tile_mut_specialize_acc_bwd hw iv TamAccum
                (s + Z.of_nat k * s)%Z (or_intror (conj eq_refl Hnz))))
                _ _ _ Hb body eq_refl Hno Hz) as [Hb' _].
    assert (Hval : (s + Z.of_nat k * s)%Z = (0 + Z.of_nat (S k) * s)%Z) by lia.
    rewrite Hval in Hb'.
    eapply EvalForStep; [exact Hb' | apply (proj2 (IH (S k) body st1 st' Hs Hno)); exact Hrest].
Qed.

Local Lemma eval_peel_single_for_equiv : forall hw iv h s kind body st st',
  (0 < s)%Z ->
  (0 < h)%Z ->
  tile_stmts_binds_var iv body = false ->
  (eval_tile_stmts hw st
     (TsLet iv (TixConst 0%Z) ::
      specialize_acc_iv_stmts iv TamOverwrite body ++
      (if (s <? h)%Z then
         [TsFor iv (TixConst s) (TixConst h) (TixConst s) kind
            (specialize_acc_iv_stmts iv TamAccum body)]
       else [])) st' <->
   eval_tile_stmt hw st (TsFor iv (TixConst 0%Z) (TixConst h) (TixConst s) kind body) st').
Proof.
  intros hw iv h s kind body st st' Hs Hh Hno. split; intro H.
  - inversion H as [|? ? ? st0 ? Hlet Hrest]; subst.
    inversion Hlet; subst.
    match goal with
    | He : eval_tix _ _ (TixConst 0%Z) = Some _ |- _ => cbn in He; injection He as <-
    end.
    apply eval_tile_stmts_app in Hrest as [st1 [Hb0 Htail]].
    assert (Hz0 : tes_env (state_env_set st iv 0%Z) iv = Some 0%Z)
      by (cbn; unfold env_set; rewrite String.eqb_refl; reflexivity).
    destruct (proj1 (proj2 (eval_tile_mut_specialize_acc_bwd hw iv TamOverwrite 0%Z
                (or_introl (conj eq_refl eq_refl))))
                _ _ _ Hb0 body eq_refl Hno Hz0) as [Hb0_orig _].
    eapply EvalFor; [reflexivity | reflexivity | reflexivity | exact Hs |].
    rewrite (tile_for_trip_count_peel_0 h s Hs Hh).
    eapply EvalForStep; [replace (0 + Z.of_nat 0 * s)%Z with 0%Z by lia; exact Hb0_orig|].
    destruct (s <? h)%Z eqn:Hsh.
    + inversion Htail as [|? ? ? st2 ? Hfor2 Hnil]; subst.
      inversion Hnil; subst.
      inversion Hfor2 as [| | | | | | ? ? ? ? ? ? ? l2 h2 s2 ? Hl2 Hh2 Hs2 _ Hiter2 | | | | | | | | | | | | | | | | | | | | | |]; subst.
      cbn in Hl2, Hh2, Hs2. injection Hl2 as <-. injection Hh2 as <-. injection Hs2 as <-.
      apply (proj2 (eval_for_iter_shift_specialize hw iv s (tile_for_trip_count s h s) 0%nat body st1 st' Hs Hno)).
      exact Hiter2.
    + inversion Htail; subst. constructor.
  - inversion H as [| | | | | | ? ? ? ? ? ? ? l0 h0 s0 ? Hl0 Hh0 Hs0 _ Hiter | | | | | | | | | | | | | | | | | | | | | |]; subst.
    cbn in Hl0, Hh0, Hs0. injection Hl0 as <-. injection Hh0 as <-. injection Hs0 as <-.
    rewrite (tile_for_trip_count_peel_0 h s Hs Hh) in Hiter.
    inversion Hiter as [|? ? ? ? ? ? ? st1 ? Hb0 Hrest]; subst.
    replace (0 + Z.of_nat 0 * s)%Z with 0%Z in Hb0 by lia.
    assert (Hz0 : tes_env (state_env_set st iv 0%Z) iv = Some 0%Z)
      by (cbn; unfold env_set; rewrite String.eqb_refl; reflexivity).
    destruct (proj1 (proj2 (eval_tile_mut_specialize_acc_fwd hw iv TamOverwrite 0%Z
                (or_introl (conj eq_refl eq_refl))))
                _ _ _ Hb0 Hno Hz0) as [Hb0' _].
    eapply EvalStmtsCons; [apply EvalLet; reflexivity|].
    apply eval_tile_stmts_app. exists st1. split; [exact Hb0'|].
    destruct (s <? h)%Z eqn:Hsh.
    + eapply EvalStmtsCons; [|constructor].
      eapply EvalFor; [reflexivity | reflexivity | reflexivity | exact Hs |].
      apply (proj1 (eval_for_iter_shift_specialize hw iv s (tile_for_trip_count s h s) 0%nat body st1 st' Hs Hno)).
      exact Hrest.
    + inversion Hrest; subst. constructor.
Qed.

Local Lemma eval_for_iter_body_equiv : forall hw iv l s k rem b1 b2 st st',
  (forall a b, eval_tile_stmts hw a b1 b <-> eval_tile_stmts hw a b2 b) ->
  (eval_tile_for_iter hw iv l s k rem b1 st st' <->
   eval_tile_for_iter hw iv l s k rem b2 st st').
Proof.
  intros hw iv l s k rem b1 b2 st st' Heq.
  revert k st. induction rem as [|rem' IH]; intros k st; split; intro H.
  - inversion H; subst; constructor.
  - inversion H; subst; constructor.
  - inversion H as [|? ? ? ? ? ? ? st1 ? Hb Hr]; subst.
    eapply EvalForStep; [apply Heq; exact Hb | apply IH; exact Hr].
  - inversion H as [|? ? ? ? ? ? ? st1 ? Hb Hr]; subst.
    eapply EvalForStep; [apply Heq; exact Hb | apply IH; exact Hr].
Qed.

Local Lemma pass_peel_first_psum_iter_stmt_sem : forall hw st0 st st',
  eval_tile_stmts hw st (pass_peel_first_psum_iter_stmt st0) st' <->
  eval_tile_stmt hw st st0 st'.
Proof.
  intros hw st0.
  assert (Hlist : forall xs,
            (forall s, In s xs -> forall a b,
               eval_tile_stmts hw a (pass_peel_first_psum_iter_stmt s) b <->
               eval_tile_stmt hw a s b) ->
            forall a b,
              eval_tile_stmts hw a (pass_peel_first_psum_iter_stmts xs) b <->
              eval_tile_stmts hw a xs b).
  { induction xs as [|s rest IH]; intros Hall a b; cbn.
    - split; intro H; inversion H; subst; constructor.
    - rewrite eval_tile_stmts_app. split.
      + intros [st1 [H1 H2]].
        econstructor.
        * apply (Hall s (or_introl eq_refl)). exact H1.
        * apply (IH (fun x Hx => Hall x (or_intror Hx))). exact H2.
      + intro H. inversion H; subst.
        exists st1. split.
        * apply (Hall s (or_introl eq_refl)). assumption.
        * apply (IH (fun x Hx => Hall x (or_intror Hx))). assumption. }
  assert (Hsingle : forall s a b,
            eval_tile_stmts hw a [s] b <-> eval_tile_stmt hw a s b).
  { intros s a b. split; intro H.
    - inversion H as [|? ? ? st1 ? H1 Hnil]; subst. inversion Hnil; subst. exact H1.
    - econstructor; [exact H | constructor]. }
  induction st0 as [st0 IH_st] using tile_stmt_ind_strong.
  destruct st0; intros st st'; cbn [pass_peel_first_psum_iter_stmt];
    try apply Hsingle.
  - (* TsFor *)
    rewrite pass_peel_go_eq.
    assert (Hbody : forall a b,
              eval_tile_stmts hw a (pass_peel_first_psum_iter_stmts body) b <->
              eval_tile_stmts hw a body b).
    { apply Hlist. intros s Hs. apply IH_st.
      eapply tile_stmt_size_in_for; exact Hs. }
    assert (Hfor_body : forall lo0 hi0 step0 a b,
              eval_tile_stmt hw a (TsFor iv lo0 hi0 step0 kind (pass_peel_first_psum_iter_stmts body)) b <->
              eval_tile_stmt hw a (TsFor iv lo0 hi0 step0 kind body) b).
    { intros lo0 hi0 step0 a b. split; intro H;
        inversion H; subst; eapply EvalFor; try eassumption;
        eapply eval_for_iter_body_equiv; try eassumption;
        intros x y; try apply Hbody; symmetry; apply Hbody. }
    destruct lo as [[| |]| | | | | | |]; try (rewrite Hsingle; apply Hfor_body).
    destruct hi as [h| | | | | | |]; try (rewrite Hsingle; apply Hfor_body).
    destruct step as [s| | | | | | |]; try (rewrite Hsingle; apply Hfor_body).
    destruct ((0 <? s)%Z && (0 <? h)%Z &&
              tile_stmts_uses_acc_iv iv (pass_peel_first_psum_iter_stmts body) &&
              negb (tile_stmts_shadows_var iv (pass_peel_first_psum_iter_stmts body)) &&
              negb (tile_stmts_has_allocb (pass_peel_first_psum_iter_stmts body))) eqn:Hcond.
    + repeat rewrite Bool.andb_true_iff in Hcond.
      destruct Hcond as [[[[Hs Hh] _] Hnsh] _].
      apply Z.ltb_lt in Hs, Hh.
      apply Bool.negb_true_iff in Hnsh.
      rewrite (eval_peel_single_for_equiv hw iv h s kind _ st st' Hs Hh Hnsh).
      apply Hfor_body.
    + rewrite Hsingle. apply Hfor_body.
  - (* TsIf *)
    rewrite !pass_peel_go_eq, Hsingle.
    assert (Htb : forall a b,
              eval_tile_stmts hw a (pass_peel_first_psum_iter_stmts then_b) b <->
              eval_tile_stmts hw a then_b b).
    { apply Hlist. intros s Hs. apply IH_st.
      eapply tile_stmt_size_in_if_then; exact Hs. }
    assert (Heb : forall a b,
              eval_tile_stmts hw a (pass_peel_first_psum_iter_stmts else_b) b <->
              eval_tile_stmts hw a else_b b).
    { apply Hlist. intros s Hs. apply IH_st.
      eapply tile_stmt_size_in_if_else; exact Hs. }
    split; intro H; inversion H; subst.
    + apply EvalIfTrue; [assumption | apply Htb; assumption].
    + apply EvalIfFalse; [assumption | apply Heb; assumption].
    + apply EvalIfTrue; [assumption | apply Htb; assumption].
    + apply EvalIfFalse; [assumption | apply Heb; assumption].
Qed.

Theorem pass_peel_first_psum_iter_stmts_sem : forall hw st stmts st',
  eval_tile_stmts hw st (pass_peel_first_psum_iter_stmts stmts) st' <->
  eval_tile_stmts hw st stmts st'.
Proof.
  intros hw st stmts st'. revert st.
  induction stmts as [|s rest IH]; intro st; cbn.
  - split; intro H; inversion H; subst; constructor.
  - rewrite eval_tile_stmts_app. split.
    + intros [st1 [H1 H2]].
      econstructor;
        [apply pass_peel_first_psum_iter_stmt_sem; exact H1
        |apply IH; exact H2].
    + intro H. inversion H; subst.
      exists st1. split;
        [apply pass_peel_first_psum_iter_stmt_sem; assumption
        |apply IH; assumption].
Qed.

Local Fixpoint specialize_acc_iv_stmt_exact_okb (iv : string) (mode : tile_acc_mode)
    (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb (specialize_acc_iv_stmt iv mode st) = tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - destruct (String.eqb iv0 iv); [reflexivity|].
    rewrite specialize_acc_iv_go_eq.
    induction body as [|hd tl IH]; cbn; [reflexivity|].
    rewrite specialize_acc_iv_stmt_exact_okb.
    destruct (tile_stmt_let_shadows iv hd); [reflexivity | rewrite IH; reflexivity].
  - rewrite !specialize_acc_iv_go_eq. f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite specialize_acc_iv_stmt_exact_okb.
      destruct (tile_stmt_let_shadows iv hd); [reflexivity | rewrite IH; reflexivity].
    + induction else_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite specialize_acc_iv_stmt_exact_okb.
      destruct (tile_stmt_let_shadows iv hd); [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma specialize_acc_iv_stmts_exact_okb : forall iv mode stmts,
  forallb tile_stmt_exact_okb (specialize_acc_iv_stmts iv mode stmts) =
  forallb tile_stmt_exact_okb stmts.
Proof.
  intros iv mode stmts.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite specialize_acc_iv_stmt_exact_okb.
  destruct (tile_stmt_let_shadows iv s); [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma pass_peel_first_psum_iter_stmt_exact_okb : forall st,
  forallb tile_stmt_exact_okb (pass_peel_first_psum_iter_stmt st) =
  tile_stmt_exact_okb st.
Proof.
  intro st.
  assert (Hlist : forall xs,
            (forall s, In s xs ->
               forallb tile_stmt_exact_okb (pass_peel_first_psum_iter_stmt s) =
               tile_stmt_exact_okb s) ->
            forallb tile_stmt_exact_okb (pass_peel_first_psum_iter_stmts xs) =
            forallb tile_stmt_exact_okb xs).
  { unfold pass_peel_first_psum_iter_stmts.
    induction xs as [|s rest IH]; intro Hall; cbn; [reflexivity|].
    rewrite forallb_app, (Hall s (or_introl eq_refl)),
            (IH (fun x Hx => Hall x (or_intror Hx))).
    reflexivity. }
  induction st as [st IH_st] using tile_stmt_ind_strong.
  destruct st; cbn [pass_peel_first_psum_iter_stmt];
    try (cbn; try rewrite Bool.andb_true_r; reflexivity).
  - (* TsFor *)
    rewrite pass_peel_go_eq.
    assert (Hb : forallb tile_stmt_exact_okb (pass_peel_first_psum_iter_stmts body) =
                 forallb tile_stmt_exact_okb body)
      by (apply Hlist; intros s Hs; apply IH_st; eapply tile_stmt_size_in_for; exact Hs).
    destruct lo as [[| |]| | | | | | |];
      try (cbn; rewrite Hb, Bool.andb_true_r; reflexivity).
    destruct hi as [h| | | | | | |];
      try (cbn; rewrite Hb, Bool.andb_true_r; reflexivity).
    destruct step as [s| | | | | | |];
      try (cbn; rewrite Hb, Bool.andb_true_r; reflexivity).
    destruct ((0 <? s)%Z && (0 <? h)%Z &&
              tile_stmts_uses_acc_iv iv (pass_peel_first_psum_iter_stmts body) &&
              negb (tile_stmts_shadows_var iv (pass_peel_first_psum_iter_stmts body)) &&
              negb (tile_stmts_has_allocb (pass_peel_first_psum_iter_stmts body)));
      cbn [forallb tile_stmt_exact_okb];
      try (rewrite Hb, Bool.andb_true_r; reflexivity).
    rewrite forallb_app, specialize_acc_iv_stmts_exact_okb, Hb.
    destruct (s <? h)%Z; cbn [forallb tile_stmt_exact_okb].
    + rewrite specialize_acc_iv_stmts_exact_okb, Hb, Bool.andb_true_r, Bool.andb_diag.
      reflexivity.
    + rewrite Bool.andb_true_r. reflexivity.
  - (* TsIf *)
    rewrite (pass_peel_go_eq then_b), (pass_peel_go_eq else_b).
    cbn [forallb tile_stmt_exact_okb].
    rewrite (Hlist then_b (fun s Hs => IH_st s (tile_stmt_size_in_if_then _ _ _ s Hs))),
            (Hlist else_b (fun s Hs => IH_st s (tile_stmt_size_in_if_else _ _ _ s Hs))),
            Bool.andb_true_r.
    reflexivity.
Qed.

Theorem pass_peel_first_psum_iter_stmts_policy : forall pol stmts,
  tile_stmts_policy_okb pol (pass_peel_first_psum_iter_stmts stmts) =
  tile_stmts_policy_okb pol stmts.
Proof.
  intros [] stmts; [|reflexivity].
  cbn. unfold pass_peel_first_psum_iter_stmts.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite forallb_app, pass_peel_first_psum_iter_stmt_exact_okb, IH. reflexivity.
Qed.

(** Eliminates all [TamOnLoopIv iv] uses when [specialize_acc_iv_stmts] runs
    with [TamOverwrite] or [TamAccum] and [iv] is not shadowed by [TsLet]. *)
Local Lemma tile_stmt_uses_acc_iv_go_eq : forall iv xs,
  (fix any (l : list tile_stmt) : bool :=
     match l with
     | [] => false
     | s :: r => tile_stmt_uses_acc_iv iv s || any r
     end) xs =
  tile_stmts_uses_acc_iv iv xs.
Proof.
  intros iv xs. induction xs as [|s rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma specialize_acc_iv_stmt_eliminates : forall iv mode st,
  (mode = TamOverwrite \/ mode = TamAccum) ->
  tile_stmt_binds_var iv st = false ->
  tile_stmt_uses_acc_iv iv (specialize_acc_iv_stmt iv mode st) = false.
Proof.
  intros iv mode st Hm.
  induction st as [st IH_st] using tile_stmt_ind_strong.
  intro Hno.
  assert (Hgo : forall xs,
            (forall s, In s xs -> tile_stmt_binds_var iv s = false ->
               tile_stmt_uses_acc_iv iv (specialize_acc_iv_stmt iv mode s) = false) ->
            tile_stmts_binds_var iv xs = false ->
            tile_stmts_uses_acc_iv iv (specialize_acc_iv_stmts iv mode xs) = false).
  { unfold tile_stmts_binds_var, tile_stmts_uses_acc_iv.
    induction xs as [|s rest IH]; intros Hall Hxs; cbn in Hxs |- *; [reflexivity|].
    apply Bool.orb_false_iff in Hxs as [Hs Hr].
    assert (Hnlet : tile_stmt_let_shadows iv s = false)
      by (destruct s; cbn in *; try reflexivity; exact Hs).
    rewrite Hnlet. cbn.
    rewrite (Hall s (or_introl eq_refl) Hs),
            (IH (fun x Hx => Hall x (or_intror Hx)) Hr). reflexivity. }
  destruct st; cbn in Hno |- *; try reflexivity.
  - (* TsFor *)
    rewrite tile_stmt_binds_var_go_eq in Hno.
    apply Bool.orb_false_iff in Hno as [Hiv Hb].
    rewrite Hiv, specialize_acc_iv_go_eq, tile_stmt_uses_acc_iv_go_eq.
    apply Hgo; [intros s Hs; apply IH_st; eapply tile_stmt_size_in_for; exact Hs | exact Hb].
  - (* TsIf *)
    rewrite !tile_stmt_binds_var_go_eq in Hno.
    apply Bool.orb_false_iff in Hno as [Ht He].
    rewrite !specialize_acc_iv_go_eq, !tile_stmt_uses_acc_iv_go_eq.
    rewrite (Hgo then_b (fun s Hs => IH_st s (tile_stmt_size_in_if_then _ _ _ s Hs)) Ht),
            (Hgo else_b (fun s Hs => IH_st s (tile_stmt_size_in_if_else _ _ _ s Hs)) He).
    reflexivity.
  - (* TsContraction *)
    destruct acc as [| |u]; cbn; try reflexivity.
    destruct (String.eqb u iv) eqn:Eu; cbn; [destruct Hm as [-> | ->]; reflexivity | exact Eu].
Qed.

Lemma specialize_acc_iv_stmts_eliminates : forall iv mode stmts,
  (mode = TamOverwrite \/ mode = TamAccum) ->
  tile_stmts_shadows_var iv stmts = false ->
  tile_stmts_uses_acc_iv iv (specialize_acc_iv_stmts iv mode stmts) = false.
Proof.
  intros iv mode stmts Hm Hno.
  unfold tile_stmts_shadows_var, tile_stmts_binds_var, tile_stmts_uses_acc_iv in *.
  induction stmts as [|s rest IH]; cbn in Hno |- *; [reflexivity|].
  apply Bool.orb_false_iff in Hno as [Hs Hr].
  assert (Hnlet : tile_stmt_let_shadows iv s = false)
    by (destruct s; cbn in *; try reflexivity; exact Hs).
  rewrite Hnlet. cbn.
  rewrite (specialize_acc_iv_stmt_eliminates iv mode s Hm Hs), (IH Hr). reflexivity.
Qed.

Local Fixpoint specialize_acc_iv_stmt_has_allocb (iv : string) (mode : tile_acc_mode)
    (st : tile_stmt) {struct st} :
  tile_stmt_has_allocb (specialize_acc_iv_stmt iv mode st) = tile_stmt_has_allocb st.
Proof.
  destruct st; cbn; try reflexivity.
  - destruct (String.eqb iv0 iv); [reflexivity|].
    rewrite specialize_acc_iv_go_eq.
    induction body as [|hd tl IH]; cbn; [reflexivity|].
    rewrite specialize_acc_iv_stmt_has_allocb.
    destruct (tile_stmt_let_shadows iv hd); [reflexivity | rewrite IH; reflexivity].
  - rewrite !specialize_acc_iv_go_eq. f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite specialize_acc_iv_stmt_has_allocb.
      destruct (tile_stmt_let_shadows iv hd); [reflexivity | rewrite IH; reflexivity].
    + induction else_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite specialize_acc_iv_stmt_has_allocb.
      destruct (tile_stmt_let_shadows iv hd); [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma specialize_acc_iv_stmts_has_allocb : forall iv mode stmts,
  tile_stmts_has_allocb (specialize_acc_iv_stmts iv mode stmts) =
  tile_stmts_has_allocb stmts.
Proof.
  intros iv mode stmts. unfold tile_stmts_has_allocb.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite specialize_acc_iv_stmt_has_allocb.
  destruct (tile_stmt_let_shadows iv s); [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma pass_peel_first_psum_iter_stmt_has_allocb : forall st,
  tile_stmts_has_allocb (pass_peel_first_psum_iter_stmt st) =
  tile_stmt_has_allocb st.
Proof.
  intro st.
  assert (Hlist : forall xs,
            (forall s, In s xs ->
               tile_stmts_has_allocb (pass_peel_first_psum_iter_stmt s) =
               tile_stmt_has_allocb s) ->
            tile_stmts_has_allocb (pass_peel_first_psum_iter_stmts xs) =
            tile_stmts_has_allocb xs).
  { unfold pass_peel_first_psum_iter_stmts, tile_stmts_has_allocb.
    induction xs as [|s rest IH]; intro Hall; cbn; [reflexivity|].
    rewrite existsb_app, (Hall s (or_introl eq_refl)),
            (IH (fun x Hx => Hall x (or_intror Hx))).
    reflexivity. }
  induction st as [st IH_st] using tile_stmt_ind_strong.
  destruct st; cbn [pass_peel_first_psum_iter_stmt];
    try (unfold tile_stmts_has_allocb; cbn; try rewrite Bool.orb_false_r; reflexivity).
  - (* TsFor *)
    rewrite pass_peel_go_eq.
    assert (Hb : tile_stmts_has_allocb (pass_peel_first_psum_iter_stmts body) =
                 tile_stmts_has_allocb body)
      by (apply Hlist; intros s Hs; apply IH_st; eapply tile_stmt_size_in_for; exact Hs).
    unfold tile_stmts_has_allocb in Hb.
    destruct lo as [[| |]| | | | | | |];
      try (unfold tile_stmts_has_allocb; cbn [existsb tile_stmt_has_allocb];
           rewrite Bool.orb_false_r; exact Hb).
    destruct hi as [h| | | | | | |];
      try (unfold tile_stmts_has_allocb; cbn [existsb tile_stmt_has_allocb];
           rewrite Bool.orb_false_r; exact Hb).
    destruct step as [s| | | | | | |];
      try (unfold tile_stmts_has_allocb; cbn [existsb tile_stmt_has_allocb];
           rewrite Bool.orb_false_r; exact Hb).
    destruct ((0 <? s)%Z && (0 <? h)%Z &&
              tile_stmts_uses_acc_iv iv (pass_peel_first_psum_iter_stmts body) &&
              negb (tile_stmts_shadows_var iv (pass_peel_first_psum_iter_stmts body)) &&
              negb (tile_stmts_has_allocb (pass_peel_first_psum_iter_stmts body))) eqn:Hcond.
    + repeat rewrite Bool.andb_true_iff in Hcond.
      destruct Hcond as [_ Hna]. apply Bool.negb_true_iff in Hna.
      unfold tile_stmts_has_allocb in Hna |- *. cbn [existsb tile_stmt_has_allocb orb].
      rewrite existsb_app.
      pose proof (specialize_acc_iv_stmts_has_allocb iv TamOverwrite (pass_peel_first_psum_iter_stmts body)) as Ho.
      pose proof (specialize_acc_iv_stmts_has_allocb iv TamAccum (pass_peel_first_psum_iter_stmts body)) as Ha.
      unfold tile_stmts_has_allocb in Ho, Ha.
      rewrite Ho, Hna. cbn [orb].
      destruct (s <? h)%Z; cbn [existsb tile_stmt_has_allocb];
        [rewrite Ha, Hna |]; rewrite <- Hb; symmetry; exact Hna.
    + unfold tile_stmts_has_allocb; cbn [existsb tile_stmt_has_allocb];
      rewrite Bool.orb_false_r; exact Hb.
  - (* TsIf *)
    rewrite (pass_peel_go_eq then_b), (pass_peel_go_eq else_b).
    unfold tile_stmts_has_allocb; cbn [existsb tile_stmt_has_allocb].
    rewrite Bool.orb_false_r.
    pose proof (Hlist then_b (fun s Hs => IH_st s (tile_stmt_size_in_if_then _ _ _ s Hs))) as Ht.
    pose proof (Hlist else_b (fun s Hs => IH_st s (tile_stmt_size_in_if_else _ _ _ s Hs))) as He.
    unfold tile_stmts_has_allocb in Ht, He.
    rewrite Ht, He. reflexivity.
Qed.

Lemma pass_peel_first_psum_iter_stmts_has_allocb : forall stmts,
  tile_stmts_has_allocb (pass_peel_first_psum_iter_stmts stmts) =
  tile_stmts_has_allocb stmts.
Proof.
  unfold pass_peel_first_psum_iter_stmts, tile_stmts_has_allocb.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite existsb_app, pass_peel_first_psum_iter_stmt_has_allocb, IH. reflexivity.
Qed.

Theorem pass_peel_first_psum_iter_eliminates_loop_iv :
  forall iv h s kind body,
    (0 < s)%Z ->
    (0 < h)%Z ->
    let body' := pass_peel_first_psum_iter_stmts body in
    tile_stmts_uses_acc_iv iv body' = true ->
    tile_stmts_shadows_var iv body' = false ->
    tile_stmts_has_allocb body = false ->
    tile_stmts_uses_acc_iv iv
      (pass_peel_first_psum_iter_stmt
         (TsFor iv (TixConst 0%Z) (TixConst h) (TixConst s) kind body)) = false.
Proof.
  intros iv h s kind body Hs Hh body' Huse Hnsh Hna.
  cbn [pass_peel_first_psum_iter_stmt].
  rewrite pass_peel_go_eq. fold body'.
  assert (Hsb : (0 <? s)%Z = true) by (apply Z.ltb_lt; exact Hs).
  assert (Hhb : (0 <? h)%Z = true) by (apply Z.ltb_lt; exact Hh).
  assert (Hna' : tile_stmts_has_allocb body' = false)
    by (unfold body'; rewrite pass_peel_first_psum_iter_stmts_has_allocb; exact Hna).
  rewrite Hsb, Hhb, Huse, Hnsh, Hna'. cbn [andb negb].
  unfold tile_stmts_uses_acc_iv. cbn [existsb tile_stmt_uses_acc_iv orb].
  rewrite existsb_app.
  pose proof (specialize_acc_iv_stmts_eliminates iv TamOverwrite body' (or_introl eq_refl) Hnsh) as Hel.
  unfold tile_stmts_uses_acc_iv in Hel. rewrite Hel.
  destruct (s <? h)%Z; cbn [existsb tile_stmt_uses_acc_iv orb]; [|reflexivity].
  rewrite String.eqb_refl. reflexivity.
Qed.

(** ** 2. T2 — PSUM 8-Bank Rotation & Transpose Bank Scoping *)

Definition rot_bank (shift b : Z) : Z :=
  Z.modulo (b + shift) 8%Z.

Lemma rot_bank_bounds : forall shift b,
  (0 <= rot_bank shift b < 8)%Z.
Proof.
  intros shift b. unfold rot_bank. apply Z.mod_pos_bound. lia.
Qed.

Lemma rot_bank_validb : forall shift b,
  trn_psum_bank_validb (rot_bank shift b) = true.
Proof.
  intros shift b.
  pose proof (rot_bank_bounds shift b) as [Hlo Hhi].
  unfold trn_psum_bank_validb, trn_psum_banks.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. split; assumption.
Qed.

Theorem rot_bank_bijection : forall shift,
  (forall b, (0 <= b < 8)%Z ->
     (0 <= rot_bank shift b < 8)%Z /\
     rot_bank (- shift)%Z (rot_bank shift b) = b /\
     rot_bank shift (rot_bank (- shift)%Z b) = b) /\
  (forall b1 b2, (0 <= b1 < 8)%Z -> (0 <= b2 < 8)%Z ->
     b1 <> b2 -> rot_bank shift b1 <> rot_bank shift b2) /\
  (forall b1 b2, Z.modulo b1 8%Z <> Z.modulo b2 8%Z ->
     rot_bank shift b1 <> rot_bank shift b2).
Proof.
  intro shift. split; [|split].
  - intros b [Hlo Hhi]. repeat split.
    + apply rot_bank_bounds.
    + apply rot_bank_bounds.
    + unfold rot_bank.
      rewrite Z.add_mod_idemp_l by lia.
      replace (b + shift + - shift)%Z with b by lia.
      apply Z.mod_small. lia.
    + unfold rot_bank.
      rewrite Z.add_mod_idemp_l by lia.
      replace (b + - shift + shift)%Z with b by lia.
      apply Z.mod_small. lia.
  - intros b1 b2 H1 H2 Hne Heq.
    apply Hne.
    replace b1 with (rot_bank (- shift)%Z (rot_bank shift b1))
      by (unfold rot_bank; rewrite Z.add_mod_idemp_l by lia;
          replace (b1 + shift + - shift)%Z with b1 by lia;
          apply Z.mod_small; lia).
    replace b2 with (rot_bank (- shift)%Z (rot_bank shift b2))
      by (unfold rot_bank; rewrite Z.add_mod_idemp_l by lia;
          replace (b2 + shift + - shift)%Z with b2 by lia;
          apply Z.mod_small; lia).
    rewrite Heq. reflexivity.
  - intros b1 b2 Hne Heq. apply Hne.
    unfold rot_bank in Heq.
    assert (H1 : Z.modulo (b1 + shift + (- shift)) 8%Z = Z.modulo (b2 + shift + (- shift)) 8%Z).
    { rewrite <- Z.add_mod_idemp_l, Heq, Z.add_mod_idemp_l by lia. reflexivity. }
    replace (b1 + shift + - shift)%Z with b1 in H1 by lia.
    replace (b2 + shift + - shift)%Z with b2 in H1 by lia.
    exact H1.
Qed.

Definition rot_buf_ref (shift : Z) (b : tile_buf_ref) : tile_buf_ref :=
  match b with
  | TbrAccum bank nm => TbrAccum (rot_bank shift bank) nm
  | _ => b
  end.

Definition rot_tile_ref (shift : Z) (r : tile_ref) : tile_ref :=
  mk_tile_ref (rot_buf_ref shift (tr_id r)) (tr_slices r).

Definition rot_tile_scalar (shift : Z) (sc : tile_scalar) : tile_scalar :=
  match sc with
  | TscRef r => TscRef (rot_tile_ref shift r)
  | _ => sc
  end.

Fixpoint pass_rotate_psum_banks_stmt (shift : Z) (st : tile_stmt) {struct st} : tile_stmt :=
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsLet _ _ | TsCoreBarrier _ => st
  | TsAllocAccum bank nm p f =>
      TsAllocAccum (rot_bank shift bank) nm p f
  | TsFor iv lo hi step kind body =>
      TsFor iv lo hi step kind (map (pass_rotate_psum_banks_stmt shift) body)
  | TsIf cond tb eb =>
      TsIf cond (map (pass_rotate_psum_banks_stmt shift) tb)
                (map (pass_rotate_psum_banks_stmt shift) eb)
  | TsHbmLoad dst src p f zp =>
      TsHbmLoad (rot_tile_ref shift dst) (rot_tile_ref shift src) p f zp
  | TsHbmStore dst src p f =>
      TsHbmStore (rot_tile_ref shift dst) (rot_tile_ref shift src) p f
  | TsContraction bank acc lhs rhs m k n dt am dr =>
      TsContraction (rot_bank shift bank)
        (rot_tile_ref shift acc) (rot_tile_ref shift lhs) (rot_tile_ref shift rhs)
        m k n dt am dr
  | TsAccumDrain dst bank an m n sc_opt use_se =>
      TsAccumDrain (rot_tile_ref shift dst) (rot_bank shift bank) an m n
        (option_map (rot_tile_scalar shift) sc_opt) use_se
  | TsTranspose tb tn dst src r c dt be =>
      TsTranspose (rot_bank shift tb) tn
        (rot_tile_ref shift dst) (rot_tile_ref shift src) r c dt be
  | TsRowReduce dst src rop ax p f =>
      TsRowReduce (rot_tile_ref shift dst) (rot_tile_ref shift src) rop ax p f
  | TsBroadcastRow dst src p f dt =>
      TsBroadcastRow (rot_tile_ref shift dst) (rot_tile_ref shift src) p f dt
  | TsElemBinary dst lhs rhs bop dims =>
      TsElemBinary (rot_tile_ref shift dst) (rot_tile_ref shift lhs)
        (rot_tile_ref shift rhs) bop dims
  | TsElemScalar dst src op0 c0 op1_opt use_se dims =>
      TsElemScalar (rot_tile_ref shift dst) (rot_tile_ref shift src) op0
        (rot_tile_scalar shift c0)
        (option_map (fun p => (fst p, rot_tile_scalar shift (snd p))) op1_opt)
        use_se dims
  | TsFillScalar dst c0 dims =>
      TsFillScalar (rot_tile_ref shift dst) (rot_tile_scalar shift c0) dims
  | TsElemLut dst src lop sc_opt dom_opt ve dims =>
      TsElemLut (rot_tile_ref shift dst) (rot_tile_ref shift src) lop
        (option_map (rot_tile_scalar shift) sc_opt)
        (option_map (fun p => (rot_tile_scalar shift (fst p), rot_tile_scalar shift (snd p))) dom_opt)
        ve dims
  | TsElemUnaryExact dst src uop use_se dims =>
      TsElemUnaryExact (rot_tile_ref shift dst) (rot_tile_ref shift src) uop use_se dims
  | TsActReduce dst src act bias_opt rop red_dst p f =>
      TsActReduce (rot_tile_ref shift dst) (rot_tile_ref shift src) act
        (option_map (rot_tile_ref shift) bias_opt) rop (rot_tile_ref shift red_dst) p f
  | TsCausalMask dst src w off fv =>
      TsCausalMask (rot_tile_ref shift dst) (rot_tile_ref shift src) w off
        (rot_tile_scalar shift fv)
  | TsAffineScan dst a b i o0 o1 p f =>
      TsAffineScan (rot_tile_ref shift dst) (rot_tile_ref shift a)
        (rot_tile_ref shift b) (rot_tile_ref shift i) o0 o1 p f
  end.

Definition pass_rotate_psum_banks_stmts (shift : Z) (stmts : list tile_stmt) : list tile_stmt :=
  map (pass_rotate_psum_banks_stmt shift) stmts.

Local Lemma rot_tile_ref_tag_equiv : forall shift r,
  ref_tag_equiv r (rot_tile_ref shift r).
Proof.
  intros shift [b sl]. split; cbn; [destruct b; reflexivity | reflexivity].
Qed.

Local Lemma rot_tile_scalar_tag_equiv : forall shift sc,
  scalar_tag_equiv sc (rot_tile_scalar shift sc).
Proof.
  intros shift [z | m e | n d | r]; cbn; try reflexivity; apply rot_tile_ref_tag_equiv.
Qed.

Local Fixpoint pass_rotate_psum_banks_stmt_tag_equiv (shift : Z) (st : tile_stmt) {struct st} :
  stmt_tag_equiv st (pass_rotate_psum_banks_stmt shift st).
Proof.
  destruct st; cbn; constructor;
    try apply rot_tile_ref_tag_equiv;
    try apply rot_tile_scalar_tag_equiv;
    try (destruct scale_opt; cbn; [apply rot_tile_scalar_tag_equiv | exact I]);
    try (destruct op1_opt as [[o1 s1]|]; cbn; [split; [reflexivity | apply rot_tile_scalar_tag_equiv] | exact I]);
    try (destruct domain_opt as [[a b]|]; cbn; [split; apply rot_tile_scalar_tag_equiv | exact I]);
    try (destruct bias_opt; cbn; [apply rot_tile_ref_tag_equiv | exact I]).
  - induction body as [|hd tl IH]; cbn; constructor; [apply pass_rotate_psum_banks_stmt_tag_equiv | exact IH].
  - induction then_b as [|hd tl IH]; cbn; constructor; [apply pass_rotate_psum_banks_stmt_tag_equiv | exact IH].
  - induction else_b as [|hd tl IH]; cbn; constructor; [apply pass_rotate_psum_banks_stmt_tag_equiv | exact IH].
Qed.

Theorem pass_rotate_psum_banks_stmts_sem : forall hw shift st stmts st',
  eval_tile_stmts hw st (pass_rotate_psum_banks_stmts shift stmts) st' <->
  eval_tile_stmts hw st stmts st'.
Proof.
  intros hw shift st stmts st'.
  symmetry. apply eval_tile_stmts_tag_equiv.
  unfold pass_rotate_psum_banks_stmts.
  induction stmts as [|s rest IH]; cbn; constructor;
    [apply pass_rotate_psum_banks_stmt_tag_equiv | exact IH].
Qed.

Local Fixpoint pass_rotate_psum_banks_stmt_exact_okb (shift : Z) (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb (pass_rotate_psum_banks_stmt shift st) = tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - induction body as [|hd tl IH]; cbn; [reflexivity | rewrite pass_rotate_psum_banks_stmt_exact_okb, IH; reflexivity].
  - f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity | rewrite pass_rotate_psum_banks_stmt_exact_okb, IH; reflexivity].
    + induction else_b as [|hd tl IH]; cbn; [reflexivity | rewrite pass_rotate_psum_banks_stmt_exact_okb, IH; reflexivity].
  - destruct scale_opt as [[]|]; reflexivity.
  - destruct c0; cbn; destruct op1_opt as [[o1 []]|]; reflexivity.
  - destruct c0; reflexivity.
Qed.

Theorem pass_rotate_psum_banks_stmts_policy : forall pol shift stmts,
  tile_stmts_policy_okb pol (pass_rotate_psum_banks_stmts shift stmts) =
  tile_stmts_policy_okb pol stmts.
Proof.
  intros [] shift stmts; [|reflexivity].
  cbn. unfold pass_rotate_psum_banks_stmts.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite pass_rotate_psum_banks_stmt_exact_okb, IH. reflexivity.
Qed.

Local Fixpoint pass_rotate_psum_banks_stmt_ports_legalb (gen : trn_nc_gen) (shift : Z)
    (st : tile_stmt) {struct st} :
  trn_tile_stmt_ports_legalb gen st = true ->
  trn_tile_stmt_ports_legalb gen (pass_rotate_psum_banks_stmt shift st) = true.
Proof.
  destruct st; cbn [pass_rotate_psum_banks_stmt trn_tile_stmt_ports_legalb]; intro H; try exact H.
  - rewrite rot_bank_validb. cbn [andb].
    repeat rewrite Bool.andb_true_iff in H. repeat rewrite Bool.andb_true_iff. tauto.
  - induction body as [|hd tl IH]; cbn in H |- *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Bool.andb_true_iff. split; [apply pass_rotate_psum_banks_stmt_ports_legalb; exact H1 | apply IH; exact H2].
  - apply Bool.andb_true_iff in H as [Ht He].
    apply Bool.andb_true_iff. split.
    + induction then_b as [|hd tl IH]; cbn in Ht |- *; [reflexivity|].
      apply Bool.andb_true_iff in Ht as [H1 H2].
      apply Bool.andb_true_iff. split; [apply pass_rotate_psum_banks_stmt_ports_legalb; exact H1 | apply IH; exact H2].
    + induction else_b as [|hd tl IH]; cbn in He |- *; [reflexivity|].
      apply Bool.andb_true_iff in He as [H1 H2].
      apply Bool.andb_true_iff. split; [apply pass_rotate_psum_banks_stmt_ports_legalb; exact H1 | apply IH; exact H2].
  - rewrite rot_bank_validb. cbn [andb].
    repeat rewrite Bool.andb_true_iff in H. repeat rewrite Bool.andb_true_iff. tauto.
  - rewrite rot_bank_validb. cbn [andb].
    apply Bool.andb_true_iff in H as [_ H].
    destruct scale_opt, use_se; exact H.
  - rewrite rot_bank_validb. cbn [andb].
    repeat rewrite Bool.andb_true_iff in H. repeat rewrite Bool.andb_true_iff. tauto.
  - destruct use_se; [|exact H].
    destruct op0, op1_opt as [[o1 s1]|], c0; cbn in H |- *; exact H.
Qed.

Theorem pass_rotate_psum_banks_stmts_ports_legal : forall gen shift stmts,
  trn_tile_stmts_ports_legalb gen stmts = true ->
  trn_tile_stmts_ports_legalb gen (pass_rotate_psum_banks_stmts shift stmts) = true.
Proof.
  intros gen shift stmts. unfold trn_tile_stmts_ports_legalb, pass_rotate_psum_banks_stmts.
  induction stmts as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.andb_true_iff. split;
    [apply pass_rotate_psum_banks_stmt_ports_legalb; exact H1 | apply IH; exact H2].
Qed.

(** Collect all PSUM banks used by contraction accumulators
    ([TsAllocAccum], [TsContraction], [TsAccumDrain]). *)
Fixpoint collect_contraction_banks_stmt (st : tile_stmt) {struct st} : list Z :=
  let fix go (xs : list tile_stmt) {struct xs} : list Z :=
    match xs with
    | [] => []
    | s :: rest => collect_contraction_banks_stmt s ++ go rest
    end in
  match st with
  | TsAllocAccum bank _ _ _ => [bank]
  | TsContraction bank _ _ _ _ _ _ _ _ _ => [bank]
  | TsAccumDrain _ bank _ _ _ _ _ => [bank]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition collect_contraction_banks (stmts : list tile_stmt) : list Z :=
  flat_map collect_contraction_banks_stmt stmts.

Definition z_in_listb (b : Z) (bs : list Z) : bool :=
  existsb (Z.eqb b) bs.

Local Lemma z_in_listb_iff : forall b bs,
  z_in_listb b bs = true <-> In b bs.
Proof.
  intros b bs. unfold z_in_listb.
  rewrite existsb_exists. split.
  - intros [x [Hin Heq]]. apply Z.eqb_eq in Heq. subst. exact Hin.
  - intro Hin. exists b. split; [exact Hin | apply Z.eqb_refl].
Qed.

(** Free PSUM banks from [0..7] not used by any contraction accumulator in [stmts]. *)
Definition avail_transpose_banks (stmts : list tile_stmt) : list Z :=
  let used := collect_contraction_banks stmts in
  filter (fun b => negb (z_in_listb b used))
    [0%Z; 1%Z; 2%Z; 3%Z; 4%Z; 5%Z; 6%Z; 7%Z].

Lemma in_avail_transpose_banks : forall stmts b,
  In b (avail_transpose_banks stmts) ->
  (0 <= b < 8)%Z /\ ~ In b (collect_contraction_banks stmts).
Proof.
  intros stmts b Hin. unfold avail_transpose_banks in Hin.
  apply filter_In in Hin as [Hbank Hnot]. split.
  - cbn in Hbank.
    destruct Hbank as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; lia.
  - intro Hused. apply z_in_listb_iff in Hused.
    rewrite Hused in Hnot. discriminate.
Qed.

Local Lemma pick_avail_bank_in : forall avail next,
  avail <> [] ->
  In (nth (Z.to_nat (Z.modulo next (Z.of_nat (length avail)))) avail 1%Z) avail.
Proof.
  intros avail next Hne.
  apply nth_In.
  destruct avail as [|a tl]; [contradiction|].
  assert (Hpos : (0 < Z.of_nat (length (a :: tl)))%Z) by (cbn; lia).
  pose proof (Z.mod_pos_bound next (Z.of_nat (length (a :: tl))) Hpos) as [Hlo Hhi].
  lia.
Qed.

(** Per-site sequential transpose bank assignment strictly over [avail]. *)
Fixpoint scope_transpose_banks_stmt (avail : list Z) (next : Z) (st : tile_stmt) {struct st}
    : tile_stmt * Z :=
  let fix go (n : Z) (xs : list tile_stmt) {struct xs} : list tile_stmt * Z :=
    match xs with
    | [] => ([], n)
    | s :: rest =>
        let '(s', n1) := scope_transpose_banks_stmt avail n s in
        let '(rest', n2) := go n1 rest in
        (s' :: rest', n2)
    end in
  match st with
  | TsTranspose _ tn dst src r c dt be =>
      let tb := nth (Z.to_nat (Z.modulo next (Z.of_nat (length avail)))) avail 1%Z in
      (TsTranspose tb tn dst src r c dt be, (next + 1)%Z)
  | TsFor iv lo hi step kind body =>
      let '(body', n1) := go next body in
      (TsFor iv lo hi step kind body', n1)
  | TsIf cond tb eb =>
      let '(tb', n1) := go next tb in
      let '(eb', n2) := go n1 eb in
      (TsIf cond tb' eb', n2)
  | _ => (st, next)
  end.

Fixpoint scope_transpose_banks_stmts_aux (avail : list Z) (next : Z) (stmts : list tile_stmt)
    : list tile_stmt * Z :=
  match stmts with
  | [] => ([], next)
  | s :: rest =>
      let '(s', n1) := scope_transpose_banks_stmt avail next s in
      let '(rest', n2) := scope_transpose_banks_stmts_aux avail n1 rest in
      (s' :: rest', n2)
  end.

Definition pass_scope_transpose_banks_stmts (base : Z) (stmts : list tile_stmt)
    : list tile_stmt :=
  match avail_transpose_banks stmts with
  | [] => stmts
  | b :: tl => fst (scope_transpose_banks_stmts_aux (b :: tl) base stmts)
  end.

Local Lemma scope_transpose_go_eq : forall avail n xs,
  (fix go (k : Z) (l : list tile_stmt) : list tile_stmt * Z :=
     match l with
     | [] => ([], k)
     | s :: rest =>
         let '(s', n1) := scope_transpose_banks_stmt avail k s in
         let '(rest', n2) := go n1 rest in
         (s' :: rest', n2)
     end) n xs =
  scope_transpose_banks_stmts_aux avail n xs.
Proof.
  intros avail n xs. revert n. induction xs as [|s rest IH]; intro n; cbn; [reflexivity|].
  destruct (scope_transpose_banks_stmt avail n s) as [s' n1].
  rewrite IH. reflexivity.
Qed.

Local Lemma scope_transpose_banks_stmt_tag_equiv : forall avail st n,
  stmt_tag_equiv st (fst (scope_transpose_banks_stmt avail n st)).
Proof.
  intros avail st.
  assert (Hlist : forall xs,
            (forall s, In s xs -> forall k, stmt_tag_equiv s (fst (scope_transpose_banks_stmt avail k s))) ->
            forall k, Forall2 stmt_tag_equiv xs (fst (scope_transpose_banks_stmts_aux avail k xs))).
  { induction xs as [|s rest IH]; intros Hall k; cbn; [constructor|].
    destruct (scope_transpose_banks_stmt avail k s) as [s' n1] eqn:Es.
    destruct (scope_transpose_banks_stmts_aux avail n1 rest) as [rest' n2] eqn:Er.
    cbn. constructor.
    - replace s' with (fst (scope_transpose_banks_stmt avail k s)) by (rewrite Es; reflexivity).
      apply Hall; left; reflexivity.
    - replace rest' with (fst (scope_transpose_banks_stmts_aux avail n1 rest)) by (rewrite Er; reflexivity).
      apply IH. intros x Hx. apply Hall; right; exact Hx. }
  induction st as [st IH_st] using tile_stmt_ind_strong.
  destruct st; intro n0; cbn [scope_transpose_banks_stmt];
    try apply stmt_tag_equiv_refl.
  - (* TsFor *)
    rewrite scope_transpose_go_eq.
    destruct (scope_transpose_banks_stmts_aux avail n0 body) as [b' n1] eqn:Eb.
    cbn. constructor.
    replace b' with (fst (scope_transpose_banks_stmts_aux avail n0 body)) by (rewrite Eb; reflexivity).
    apply Hlist. intros s Hs. apply IH_st. eapply tile_stmt_size_in_for; exact Hs.
  - (* TsIf *)
    rewrite (scope_transpose_go_eq avail n0 then_b).
    destruct (scope_transpose_banks_stmts_aux avail n0 then_b) as [tb' n1] eqn:Et.
    rewrite (scope_transpose_go_eq avail n1 else_b).
    destruct (scope_transpose_banks_stmts_aux avail n1 else_b) as [eb' n2] eqn:Ee.
    cbn. constructor.
    + replace tb' with (fst (scope_transpose_banks_stmts_aux avail n0 then_b)) by (rewrite Et; reflexivity).
      apply Hlist. intros s Hs. apply IH_st. eapply tile_stmt_size_in_if_then; exact Hs.
    + replace eb' with (fst (scope_transpose_banks_stmts_aux avail n1 else_b)) by (rewrite Ee; reflexivity).
      apply Hlist. intros s Hs. apply IH_st. eapply tile_stmt_size_in_if_else; exact Hs.
  - (* TsTranspose *)
    cbn. constructor; apply ref_tag_equiv_refl.
Qed.

Theorem pass_scope_transpose_banks_stmts_sem : forall hw base st stmts st',
  eval_tile_stmts hw st (pass_scope_transpose_banks_stmts base stmts) st' <->
  eval_tile_stmts hw st stmts st'.
Proof.
  intros hw base st stmts st'.
  unfold pass_scope_transpose_banks_stmts.
  destruct (avail_transpose_banks stmts) as [|b tl]; [reflexivity|].
  symmetry. apply eval_tile_stmts_tag_equiv.
  revert base. induction stmts as [|s rest IH]; intro base; cbn; [constructor|].
  destruct (scope_transpose_banks_stmt (b :: tl) base s) as [s' n1] eqn:Es.
  destruct (scope_transpose_banks_stmts_aux (b :: tl) n1 rest) as [rest' n2] eqn:Er.
  cbn. constructor.
  - replace s' with (fst (scope_transpose_banks_stmt (b :: tl) base s)) by (rewrite Es; reflexivity).
    apply scope_transpose_banks_stmt_tag_equiv.
  - replace rest' with (fst (scope_transpose_banks_stmts_aux (b :: tl) n1 rest)) by (rewrite Er; reflexivity).
    apply IH.
Qed.

Local Lemma scope_transpose_banks_stmt_exact_okb : forall avail st n,
  tile_stmt_exact_okb (fst (scope_transpose_banks_stmt avail n st)) = tile_stmt_exact_okb st.
Proof.
  intros avail st.
  assert (Hlist : forall xs,
            (forall s, In s xs -> forall k,
               tile_stmt_exact_okb (fst (scope_transpose_banks_stmt avail k s)) = tile_stmt_exact_okb s) ->
            forall k,
              forallb tile_stmt_exact_okb (fst (scope_transpose_banks_stmts_aux avail k xs)) =
              forallb tile_stmt_exact_okb xs).
  { induction xs as [|s rest IH]; intros Hall k; cbn; [reflexivity|].
    destruct (scope_transpose_banks_stmt avail k s) as [s' n1] eqn:Es.
    destruct (scope_transpose_banks_stmts_aux avail n1 rest) as [rest' n2] eqn:Er.
    cbn. f_equal.
    - replace s' with (fst (scope_transpose_banks_stmt avail k s)) by (rewrite Es; reflexivity).
      apply Hall; left; reflexivity.
    - replace rest' with (fst (scope_transpose_banks_stmts_aux avail n1 rest)) by (rewrite Er; reflexivity).
      apply IH. intros x Hx. apply Hall; right; exact Hx. }
  induction st as [st IH_st] using tile_stmt_ind_strong.
  destruct st; intro n0; cbn [scope_transpose_banks_stmt]; try reflexivity.
  - rewrite scope_transpose_go_eq.
    destruct (scope_transpose_banks_stmts_aux avail n0 body) as [b' n1] eqn:Eb.
    cbn.
    replace b' with (fst (scope_transpose_banks_stmts_aux avail n0 body)) by (rewrite Eb; reflexivity).
    apply Hlist. intros s Hs. apply IH_st. eapply tile_stmt_size_in_for; exact Hs.
  - rewrite (scope_transpose_go_eq avail n0 then_b).
    destruct (scope_transpose_banks_stmts_aux avail n0 then_b) as [tb' n1] eqn:Et.
    rewrite (scope_transpose_go_eq avail n1 else_b).
    destruct (scope_transpose_banks_stmts_aux avail n1 else_b) as [eb' n2] eqn:Ee.
    cbn. f_equal.
    + replace tb' with (fst (scope_transpose_banks_stmts_aux avail n0 then_b)) by (rewrite Et; reflexivity).
      apply Hlist. intros s Hs. apply IH_st. eapply tile_stmt_size_in_if_then; exact Hs.
    + replace eb' with (fst (scope_transpose_banks_stmts_aux avail n1 else_b)) by (rewrite Ee; reflexivity).
      apply Hlist. intros s Hs. apply IH_st. eapply tile_stmt_size_in_if_else; exact Hs.
Qed.

Theorem pass_scope_transpose_banks_stmts_policy : forall pol base stmts,
  tile_stmts_policy_okb pol (pass_scope_transpose_banks_stmts base stmts) =
  tile_stmts_policy_okb pol stmts.
Proof.
  intros [] base stmts; [|reflexivity].
  cbn. unfold pass_scope_transpose_banks_stmts.
  destruct (avail_transpose_banks stmts) as [|b tl]; [reflexivity|].
  revert base. induction stmts as [|s rest IH]; intro base; cbn; [reflexivity|].
  destruct (scope_transpose_banks_stmt (b :: tl) base s) as [s' n1] eqn:Es.
  destruct (scope_transpose_banks_stmts_aux (b :: tl) n1 rest) as [rest' n2] eqn:Er.
  cbn. f_equal.
  - replace s' with (fst (scope_transpose_banks_stmt (b :: tl) base s)) by (rewrite Es; reflexivity).
    apply scope_transpose_banks_stmt_exact_okb.
  - replace rest' with (fst (scope_transpose_banks_stmts_aux (b :: tl) n1 rest)) by (rewrite Er; reflexivity).
    apply IH.
Qed.

Local Lemma scope_transpose_banks_stmt_ports_legalb : forall gen avail st n,
  avail <> [] ->
  Forall (fun b => trn_psum_bank_validb b = true) avail ->
  trn_tile_stmt_ports_legalb gen st = true ->
  trn_tile_stmt_ports_legalb gen (fst (scope_transpose_banks_stmt avail n st)) = true.
Proof.
  intros gen avail st n Hne Hval. revert n.
  assert (Hlist : forall xs,
            (forall s, In s xs -> forall k,
               trn_tile_stmt_ports_legalb gen s = true ->
               trn_tile_stmt_ports_legalb gen (fst (scope_transpose_banks_stmt avail k s)) = true) ->
            forall k,
              forallb (trn_tile_stmt_ports_legalb gen) xs = true ->
              forallb (trn_tile_stmt_ports_legalb gen) (fst (scope_transpose_banks_stmts_aux avail k xs)) = true).
  { induction xs as [|s rest IH]; intros Hall k H; cbn in H |- *; [reflexivity|].
    apply Bool.andb_true_iff in H as [Hs Hr].
    destruct (scope_transpose_banks_stmt avail k s) as [s' n1] eqn:Es.
    destruct (scope_transpose_banks_stmts_aux avail n1 rest) as [rest' n2] eqn:Er.
    cbn. apply Bool.andb_true_iff. split.
    - replace s' with (fst (scope_transpose_banks_stmt avail k s)) by (rewrite Es; reflexivity).
      apply Hall; [left; reflexivity | exact Hs].
    - replace rest' with (fst (scope_transpose_banks_stmts_aux avail n1 rest)) by (rewrite Er; reflexivity).
      apply IH; [intros x Hx; apply Hall; right; exact Hx | exact Hr]. }
  induction st as [st IH_st] using tile_stmt_ind_strong.
  destruct st; intros n0 H; cbn [scope_transpose_banks_stmt]; try exact H.
  - rewrite scope_transpose_go_eq.
    destruct (scope_transpose_banks_stmts_aux avail n0 body) as [b' n1] eqn:Eb.
    cbn in H |- *.
    replace b' with (fst (scope_transpose_banks_stmts_aux avail n0 body)) by (rewrite Eb; reflexivity).
    apply Hlist; [intros s Hs; apply IH_st; eapply tile_stmt_size_in_for; exact Hs | exact H].
  - rewrite (scope_transpose_go_eq avail n0 then_b).
    destruct (scope_transpose_banks_stmts_aux avail n0 then_b) as [tb' n1] eqn:Et.
    rewrite (scope_transpose_go_eq avail n1 else_b).
    destruct (scope_transpose_banks_stmts_aux avail n1 else_b) as [eb' n2] eqn:Ee.
    cbn in H |- *. apply Bool.andb_true_iff in H as [Ht He].
    apply Bool.andb_true_iff. split.
    + replace tb' with (fst (scope_transpose_banks_stmts_aux avail n0 then_b)) by (rewrite Et; reflexivity).
      apply Hlist; [intros s Hs; apply IH_st; eapply tile_stmt_size_in_if_then; exact Hs | exact Ht].
    + replace eb' with (fst (scope_transpose_banks_stmts_aux avail n1 else_b)) by (rewrite Ee; reflexivity).
      apply Hlist; [intros s Hs; apply IH_st; eapply tile_stmt_size_in_if_else; exact Hs | exact He].
  - cbn [trn_tile_stmt_ports_legalb fst] in H |- *.
    assert (Hbv : trn_psum_bank_validb
                    (nth (Z.to_nat (Z.modulo n0 (Z.of_nat (length avail)))) avail 1%Z) = true).
    { rewrite Forall_forall in Hval. apply Hval. apply pick_avail_bank_in; exact Hne. }
    rewrite Hbv. cbn [andb].
    repeat rewrite Bool.andb_true_iff in H. repeat rewrite Bool.andb_true_iff. tauto.
Qed.

Theorem pass_scope_transpose_banks_stmts_ports_legal : forall gen base stmts,
  trn_tile_stmts_ports_legalb gen stmts = true ->
  trn_tile_stmts_ports_legalb gen (pass_scope_transpose_banks_stmts base stmts) = true.
Proof.
  intros gen base stmts H.
  unfold trn_tile_stmts_ports_legalb, pass_scope_transpose_banks_stmts in *.
  destruct (avail_transpose_banks stmts) as [|b tl] eqn:Eav; [exact H|].
  assert (Hval : Forall (fun x => trn_psum_bank_validb x = true) (b :: tl)).
  { apply Forall_forall. intros x Hx.
    rewrite <- Eav in Hx.
    destruct (in_avail_transpose_banks stmts x Hx) as [[Hlo Hhi] _].
    unfold trn_psum_bank_validb, trn_psum_banks.
    rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. split; assumption. }
  assert (Hne : b :: tl <> []) by discriminate.
  clear Eav. revert base H.
  induction stmts as [|s rest IH]; intros base H; cbn in H |- *; [reflexivity|].
  apply Bool.andb_true_iff in H as [Hs Hr].
  destruct (scope_transpose_banks_stmt (b :: tl) base s) as [s' n1] eqn:Es.
  destruct (scope_transpose_banks_stmts_aux (b :: tl) n1 rest) as [rest' n2] eqn:Er.
  cbn. apply Bool.andb_true_iff. split.
  - replace s' with (fst (scope_transpose_banks_stmt (b :: tl) base s)) by (rewrite Es; reflexivity).
    apply scope_transpose_banks_stmt_ports_legalb; [exact Hne | exact Hval | exact Hs].
  - replace rest' with (fst (scope_transpose_banks_stmts_aux (b :: tl) n1 rest)) by (rewrite Er; reflexivity).
    apply IH. exact Hr.
Qed.

Local Lemma in_fst_scope_transpose_aux : forall avail y xs n,
  In y (fst (scope_transpose_banks_stmts_aux avail n xs)) ->
  exists s k, In s xs /\ y = fst (scope_transpose_banks_stmt avail k s).
Proof.
  intros avail y xs.
  induction xs as [|s rest IH]; intros n Hin; cbn in Hin; [contradiction|].
  destruct (scope_transpose_banks_stmt avail n s) as [s' n1] eqn:Es.
  destruct (scope_transpose_banks_stmts_aux avail n1 rest) as [rest' n2] eqn:Er.
  cbn in Hin. destruct Hin as [<- | Hin].
  - exists s, n. split; [left; reflexivity | rewrite Es; reflexivity].
  - destruct (IH n1) as [s0 [k [Hs0 Hy]]];
      [rewrite Er; exact Hin | exists s0, k; split; [right; exact Hs0 | exact Hy]].
Qed.

Local Lemma tile_stmt_in_scope_transpose_aux : forall avail target xs n,
  tile_stmt_in_stmts target (fst (scope_transpose_banks_stmts_aux avail n xs)) ->
  exists orig k,
    tile_stmt_in_stmts orig xs /\
    target = fst (scope_transpose_banks_stmt avail k orig).
Proof.
  intros avail target xs n Hin.
  remember (fst (scope_transpose_banks_stmts_aux avail n xs)) as ys eqn:Eys.
  revert xs n Eys.
  induction Hin as [ys Hmem | iv lo hi step kind body ys Hfor Hsub IH
                   | cond tb eb ys Hif Hsub IH | cond tb eb ys Hif Hsub IH];
    intros xs n Eys; subst.
  - apply in_fst_scope_transpose_aux in Hmem as [s [k [Hs Hy]]].
    exists s, k. split; [constructor; exact Hs | exact Hy].
  - apply in_fst_scope_transpose_aux in Hfor as [s [k [Hs Heq]]].
    destruct s; cbn [scope_transpose_banks_stmt] in Heq; try discriminate.
    + rewrite scope_transpose_go_eq in Heq.
      destruct (scope_transpose_banks_stmts_aux avail k body0) as [b' n1] eqn:Eb.
      cbn in Heq. injection Heq as <- <- <- <- <- <-.
      destruct (IH body0 k) as [orig [k0 [Horig Ht]]];
        [rewrite Eb; reflexivity|].
      exists orig, k0. split; [eapply TsInFor; eassumption | exact Ht].
    + rewrite (scope_transpose_go_eq avail k then_b) in Heq.
      destruct (scope_transpose_banks_stmts_aux avail k then_b) as [tb' n1].
      rewrite (scope_transpose_go_eq avail n1 else_b) in Heq.
      destruct (scope_transpose_banks_stmts_aux avail n1 else_b) as [eb' n2].
      cbn in Heq. discriminate.
  - apply in_fst_scope_transpose_aux in Hif as [s [k [Hs Heq]]].
    destruct s; cbn [scope_transpose_banks_stmt] in Heq; try discriminate.
    + rewrite scope_transpose_go_eq in Heq.
      destruct (scope_transpose_banks_stmts_aux avail k body) as [b' n1].
      cbn in Heq. discriminate.
    + rewrite (scope_transpose_go_eq avail k then_b) in Heq.
      destruct (scope_transpose_banks_stmts_aux avail k then_b) as [tb' n1] eqn:Et.
      rewrite (scope_transpose_go_eq avail n1 else_b) in Heq.
      destruct (scope_transpose_banks_stmts_aux avail n1 else_b) as [eb' n2].
      cbn in Heq. injection Heq as <- <- <-.
      destruct (IH then_b k) as [orig [k0 [Horig Ht]]];
        [rewrite Et; reflexivity|].
      exists orig, k0. split; [eapply TsInIfThen; eassumption | exact Ht].
  - apply in_fst_scope_transpose_aux in Hif as [s [k [Hs Heq]]].
    destruct s; cbn [scope_transpose_banks_stmt] in Heq; try discriminate.
    + rewrite scope_transpose_go_eq in Heq.
      destruct (scope_transpose_banks_stmts_aux avail k body) as [b' n1].
      cbn in Heq. discriminate.
    + rewrite (scope_transpose_go_eq avail k then_b) in Heq.
      destruct (scope_transpose_banks_stmts_aux avail k then_b) as [tb' n1].
      rewrite (scope_transpose_go_eq avail n1 else_b) in Heq.
      destruct (scope_transpose_banks_stmts_aux avail n1 else_b) as [eb' n2] eqn:Ee.
      cbn in Heq. injection Heq as <- <- <-.
      destruct (IH else_b n1) as [orig [k0 [Horig Ht]]];
        [rewrite Ee; reflexivity|].
      exists orig, k0. split; [eapply TsInIfElse; eassumption | exact Ht].
Qed.

Theorem pass_scope_transpose_banks_disjoint_from_contraction :
  forall base stmts tb tn dst src r c dt be,
    avail_transpose_banks stmts <> [] ->
    tile_stmt_in_stmts (TsTranspose tb tn dst src r c dt be)
      (pass_scope_transpose_banks_stmts base stmts) ->
    (0 <= tb < 8)%Z /\ ~ In tb (collect_contraction_banks stmts).
Proof.
  intros base stmts tb tn dst src r c dt be Hne Hin.
  unfold pass_scope_transpose_banks_stmts in Hin.
  destruct (avail_transpose_banks stmts) as [|b tl] eqn:Eav; [contradiction|].
  apply tile_stmt_in_scope_transpose_aux in Hin as [orig [k [_ Heq]]].
  destruct orig; cbn [scope_transpose_banks_stmt] in Heq; try discriminate.
  - rewrite scope_transpose_go_eq in Heq.
    destruct (scope_transpose_banks_stmts_aux (b :: tl) k body) as [b' n1].
    cbn in Heq. discriminate.
  - rewrite (scope_transpose_go_eq (b :: tl) k then_b) in Heq.
    destruct (scope_transpose_banks_stmts_aux (b :: tl) k then_b) as [tb' n1].
    rewrite (scope_transpose_go_eq (b :: tl) n1 else_b) in Heq.
    destruct (scope_transpose_banks_stmts_aux (b :: tl) n1 else_b) as [eb' n2].
    cbn in Heq. discriminate.
  - cbn [fst] in Heq. injection Heq as -> _ _ _ _ _ _ _.
    apply in_avail_transpose_banks. rewrite Eav.
    exact (pick_avail_bank_in (b :: tl) k Hne).
Qed.

(** ** 3. T3 — Dual-Engine PSUM Drain Split & Row-Partitioned Drain Grid Proof *)

Fixpoint pass_dual_engine_drain_stmt (split : Z) (st : tile_stmt) {struct st} : tile_stmt :=
  match st with
  | TsAccumDrain dst bank acc_name m n None _ =>
      TsAccumDrain dst bank acc_name m n None (negb (bank <? split)%Z)
  | TsFor iv lo hi step kind body =>
      TsFor iv lo hi step kind (map (pass_dual_engine_drain_stmt split) body)
  | TsIf cond tb eb =>
      TsIf cond (map (pass_dual_engine_drain_stmt split) tb)
                (map (pass_dual_engine_drain_stmt split) eb)
  | _ => st
  end.

Definition pass_dual_engine_drain_stmts (split : Z) (stmts : list tile_stmt) : list tile_stmt :=
  map (pass_dual_engine_drain_stmt split) stmts.

Local Fixpoint pass_dual_engine_drain_stmt_tag_equiv (split : Z) (st : tile_stmt) {struct st} :
  stmt_tag_equiv st (pass_dual_engine_drain_stmt split st).
Proof.
  destruct st; cbn; try apply stmt_tag_equiv_refl.
  - constructor.
    induction body as [|hd tl IH]; cbn; constructor;
      [apply pass_dual_engine_drain_stmt_tag_equiv | exact IH].
  - constructor.
    + induction then_b as [|hd tl IH]; cbn; constructor;
        [apply pass_dual_engine_drain_stmt_tag_equiv | exact IH].
    + induction else_b as [|hd tl IH]; cbn; constructor;
        [apply pass_dual_engine_drain_stmt_tag_equiv | exact IH].
  - destruct scale_opt as [sc|]; [apply stmt_tag_equiv_refl|].
    constructor; [apply ref_tag_equiv_refl | exact I].
Qed.

Theorem pass_dual_engine_drain_stmts_sem : forall hw split st stmts st',
  eval_tile_stmts hw st (pass_dual_engine_drain_stmts split stmts) st' <->
  eval_tile_stmts hw st stmts st'.
Proof.
  intros hw split st stmts st'.
  symmetry. apply eval_tile_stmts_tag_equiv.
  unfold pass_dual_engine_drain_stmts.
  induction stmts as [|s rest IH]; cbn; constructor;
    [apply pass_dual_engine_drain_stmt_tag_equiv | exact IH].
Qed.

Local Fixpoint pass_dual_engine_drain_stmt_exact_okb (split : Z) (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb (pass_dual_engine_drain_stmt split st) = tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - induction body as [|hd tl IH]; cbn; [reflexivity | rewrite pass_dual_engine_drain_stmt_exact_okb, IH; reflexivity].
  - f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity | rewrite pass_dual_engine_drain_stmt_exact_okb, IH; reflexivity].
    + induction else_b as [|hd tl IH]; cbn; [reflexivity | rewrite pass_dual_engine_drain_stmt_exact_okb, IH; reflexivity].
  - destruct scale_opt; reflexivity.
Qed.

Theorem pass_dual_engine_drain_stmts_policy : forall pol split stmts,
  tile_stmts_policy_okb pol (pass_dual_engine_drain_stmts split stmts) =
  tile_stmts_policy_okb pol stmts.
Proof.
  intros [] split stmts; [|reflexivity].
  cbn. unfold pass_dual_engine_drain_stmts.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite pass_dual_engine_drain_stmt_exact_okb, IH. reflexivity.
Qed.

Local Fixpoint pass_dual_engine_drain_stmt_ports_legalb (gen : trn_nc_gen) (split : Z)
    (st : tile_stmt) {struct st} :
  trn_tile_stmt_ports_legalb gen st = true ->
  trn_tile_stmt_ports_legalb gen (pass_dual_engine_drain_stmt split st) = true.
Proof.
  destruct st; cbn [pass_dual_engine_drain_stmt trn_tile_stmt_ports_legalb]; intro H; try exact H.
  - induction body as [|hd tl IH]; cbn in H |- *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Bool.andb_true_iff. split;
      [apply pass_dual_engine_drain_stmt_ports_legalb; exact H1 | apply IH; exact H2].
  - apply Bool.andb_true_iff in H as [Ht He].
    apply Bool.andb_true_iff. split.
    + induction then_b as [|hd tl IH]; cbn in Ht |- *; [reflexivity|].
      apply Bool.andb_true_iff in Ht as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply pass_dual_engine_drain_stmt_ports_legalb; exact H1 | apply IH; exact H2].
    + induction else_b as [|hd tl IH]; cbn in He |- *; [reflexivity|].
      apply Bool.andb_true_iff in He as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply pass_dual_engine_drain_stmt_ports_legalb; exact H1 | apply IH; exact H2].
  - destruct scale_opt; [exact H|].
    apply Bool.andb_true_iff in H as [Hb _].
    cbn. rewrite Hb. cbn.
    destruct gen, (bank <? split)%Z; reflexivity.
Qed.

Theorem pass_dual_engine_drain_stmts_ports_legal : forall gen split stmts,
  trn_tile_stmts_ports_legalb gen stmts = true ->
  trn_tile_stmts_ports_legalb gen (pass_dual_engine_drain_stmts split stmts) = true.
Proof.
  intros gen split stmts. unfold trn_tile_stmts_ports_legalb, pass_dual_engine_drain_stmts.
  induction stmts as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.andb_true_iff. split;
    [apply pass_dual_engine_drain_stmt_ports_legalb; exact H1 | apply IH; exact H2].
Qed.

Local Lemma tile_stmt_in_map_dual_drain : forall split target stmts,
  tile_stmt_in_stmts target (map (pass_dual_engine_drain_stmt split) stmts) ->
  exists orig,
    tile_stmt_in_stmts orig stmts /\
    target = pass_dual_engine_drain_stmt split orig.
Proof.
  intros split target stmts Hin.
  remember (map (pass_dual_engine_drain_stmt split) stmts) as mapped eqn:Em.
  revert stmts Em.
  induction Hin as [ss Hmem
                   | iv lo hi step kind body ss Hfor Hsub IH
                   | cond tb eb ss Hif Hsub IH
                   | cond tb eb ss Hif Hsub IH];
    intros stmts Em; subst.
  - apply in_map_iff in Hmem as [orig [Heq Hin0]].
    exists orig. split; [constructor; exact Hin0 | symmetry; exact Heq].
  - apply in_map_iff in Hfor as [orig [Heq Hin0]].
    destruct orig; cbn in Heq; try discriminate.
    + injection Heq as <- <- <- <- <- <-.
      destruct (IH body0 eq_refl) as [sub [Hsub_in Hsub_eq]].
      exists sub. split; [eapply TsInFor; eassumption | exact Hsub_eq].
    + destruct scale_opt; discriminate.
  - apply in_map_iff in Hif as [orig [Heq Hin0]].
    destruct orig; cbn in Heq; try discriminate.
    + injection Heq as <- <- <-.
      destruct (IH then_b eq_refl) as [sub [Hsub_in Hsub_eq]].
      exists sub. split; [eapply TsInIfThen; eassumption | exact Hsub_eq].
    + destruct scale_opt; discriminate.
  - apply in_map_iff in Hif as [orig [Heq Hin0]].
    destruct orig; cbn in Heq; try discriminate.
    + injection Heq as <- <- <-.
      destruct (IH else_b eq_refl) as [sub [Hsub_in Hsub_eq]].
      exists sub. split; [eapply TsInIfElse; eassumption | exact Hsub_eq].
    + destruct scale_opt; discriminate.
Qed.

Theorem pass_dual_engine_drain_unscaled_port_legal :
  forall gen split stmts dst bank an m n use_se,
    tile_stmt_in_stmts (TsAccumDrain dst bank an m n None use_se)
      (pass_dual_engine_drain_stmts split stmts) ->
    use_se = negb (bank <? split)%Z /\
    let '(eng, pop) := trn_drain_port_of_flag use_se in
    trn_port_legalb gen eng pop = true /\
    trn_op_reads_psumb pop = true.
Proof.
  intros gen split stmts dst bank an m n use_se Hin.
  apply tile_stmt_in_map_dual_drain in Hin as [orig [_ Heq]].
  destruct orig; cbn in Heq; try discriminate.
  destruct scale_opt; [discriminate|].
  injection Heq as <- <- <- <- <- ->.
  split; [reflexivity | apply trn_drain_port_of_flag_legal].
Qed.

(** Row-partitioned dual-engine PSUM drain equivalence theorem:
    draining rows [[0, split_row)] via Vector Engine ([TrnOpTensorCopy]) and
    rows [[split_row, m)] via Scalar Engine ([TrnOpActivation TrnPsum TrnSbuf])
    from offset-matched PSUM slices yields the exact same SBUF grid at every
    coordinate [(r, c)] as a single full [[0, m) x [0, n)] drain. *)
Theorem row_partition_drain_grid_equiv :
  forall (st : tile_exec_state) (tid : nat) (nm : string)
         (m n split_row : nat) (g_psum : tile_grid),
    (0 < split_row)%nat ->
    (split_row < m)%nat ->
    let dst_full := mk_tile_ref (TbrTile tid nm) [] in
    let dst_lo := mk_tile_ref (TbrTile tid nm)
      [TisRange (TixConst 0%Z) (TixConst (Z.of_nat split_row));
       TisRange (TixConst 0%Z) (TixConst (Z.of_nat n))] in
    let dst_hi := mk_tile_ref (TbrTile tid nm)
      [TisRange (TixConst (Z.of_nat split_row)) (TixConst (Z.of_nat m));
       TisRange (TixConst 0%Z) (TixConst (Z.of_nat n))] in
    let g_hi : tile_grid := fun r c => g_psum (split_row + r)%nat c in
    exists st1 st2 st_full,
      eval_ref_write st dst_lo (Some (split_row, n)) g_psum = Some st1 /\
      eval_ref_write st1 dst_hi (Some (m - split_row, n)%nat) g_hi = Some st2 /\
      eval_ref_write st dst_full (Some (m, n)) g_psum = Some st_full /\
      (forall gen,
         trn_port_legalb gen TrnVector TrnOpTensorCopy = true /\
         trn_port_legalb gen TrnScalar (TrnOpActivation TrnPsum TrnSbuf) = true) /\
      tes_env st2 = tes_env st_full /\
      tes_pid st2 = tes_pid st_full /\
      tes_hbm st2 = tes_hbm st_full /\
      tes_psum st2 = tes_psum st_full /\
      (forall nm' r c, tes_sbuf st2 nm' r c = tes_sbuf st_full nm' r c).
Proof.
  intros st tid nm m n split_row g_psum Hs0 Hsm dst_full dst_lo dst_hi g_hi.
  assert (Hlo_ok : eval_slices_all (tes_env st) (tes_pid st) (tr_slices dst_lo) =
                   Some [(0%nat, split_row); (0%nat, n)]).
  { subst dst_lo. cbn.
    replace (0 <=? Z.of_nat split_row)%Z with true by (symmetry; apply Z.leb_le; lia).
    replace (0 <=? Z.of_nat n)%Z with true by (symmetry; apply Z.leb_le; lia).
    rewrite !Z.sub_0_r, !Nat2Z.id. reflexivity. }
  assert (Hhi_ok : forall env pid,
                   eval_slices_all env pid (tr_slices dst_hi) =
                   Some [(split_row, (m - split_row)%nat); (0%nat, n)]).
  { intros env pid. subst dst_hi. cbn.
    replace (0 <=? Z.of_nat split_row)%Z with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.of_nat split_row <=? Z.of_nat m)%Z with true by (symmetry; apply Z.leb_le; lia).
    replace (0 <=? Z.of_nat n)%Z with true by (symmetry; apply Z.leb_le; lia).
    rewrite Z.sub_0_r, !Nat2Z.id, <- Nat2Z.inj_sub by lia.
    rewrite Nat2Z.id. reflexivity. }
  assert (Hfull_ok : eval_slices_all (tes_env st) (tes_pid st) (tr_slices dst_full) = Some [])
    by reflexivity.
  unfold eval_ref_write.
  rewrite Hlo_ok, Hfull_ok.
  set (st1 := sbuf_set st nm
    (fun i j =>
       if (0 <=? i)%nat && (i <? 0 + split_row)%nat &&
          ((0 <=? j)%nat && (j <? 0 + n)%nat)
       then g_psum (i - 0)%nat (j - 0)%nat
       else tes_sbuf st nm i j)).
  set (st2 := sbuf_set st1 nm
    (fun i j =>
       if (split_row <=? i)%nat && (i <? split_row + (m - split_row))%nat &&
          ((0 <=? j)%nat && (j <? 0 + n)%nat)
       then g_hi (i - split_row)%nat (j - 0)%nat
       else tes_sbuf st1 nm i j)).
  set (st_full := sbuf_set st nm
    (fun i j =>
       if (0 <=? i)%nat && (i <? 0 + m)%nat &&
          ((0 <=? j)%nat && (j <? 0 + n)%nat)
       then g_psum (i - 0)%nat (j - 0)%nat
       else tes_sbuf st nm i j)).
  exists st1, st2, st_full.
  repeat split; try reflexivity.
  - rewrite Hhi_ok. reflexivity.
  - intros nm' r c. subst st2 st1 st_full. cbn [tes_sbuf sbuf_set Nat.add Nat.leb].
    unfold grid_map_set.
    destruct (String.eqb nm' nm); [|reflexivity].
    rewrite String.eqb_refl.
    destruct (Nat.ltb_spec c n) as [Hc|Hnc]; cbn [andb];
      [|rewrite !Bool.andb_false_r; reflexivity].
    rewrite !Bool.andb_true_r.
    destruct (Nat.ltb_spec r split_row) as [Hr_lo|Hr_ge].
    + replace (split_row <=? r)%nat with false by (symmetry; apply Nat.leb_gt; lia).
      replace (r <? m)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
      cbn [andb]. rewrite !Nat.sub_0_r. reflexivity.
    + replace (split_row <=? r)%nat with true by (symmetry; apply Nat.leb_le; lia).
      destruct (Nat.ltb_spec r m) as [Hr_m|Hr_gem].
      * replace (r <? split_row + (m - split_row))%nat with true
          by (symmetry; apply Nat.ltb_lt; lia).
        cbn [andb]. subst g_hi.
        rewrite Nat.sub_0_r. f_equal; lia.
      * replace (r <? split_row + (m - split_row))%nat with false
          by (symmetry; apply Nat.ltb_ge; lia).
        cbn [andb]. reflexivity.
Qed.

(** ** 4. T4 — VE -> SE Algebraic Offload ([pass_offload_ve_to_se_stmts]) *)

Definition tile_scalar_is_constb (sc : tile_scalar) : bool :=
  match sc with
  | TscInt _ | TscSci _ _ | TscRatio _ _ => true
  | TscRef _ => false
  end.

Definition stmt_elem_scalar_se_offloadb
    (op0 : tile_bin_op) (c0 : tile_scalar)
    (op1_opt : option (tile_bin_op * tile_scalar)) : bool :=
  match op0, op1_opt with
  | TileBinMul, None => tile_scalar_is_constb c0
  | _, _ => false
  end.

Definition stmt_elem_unary_se_offloadb (uop : tile_exact_uop) : bool :=
  match uop with
  | TileUnaryNeg | TileUnaryAbs | TileUnarySquare => true
  | TileUnaryCopy | TileUnaryCast _ | TileUnarySqrt => false
  end.

Fixpoint pass_offload_ve_to_se_stmt (st : tile_stmt) {struct st} : tile_stmt :=
  match st with
  | TsElemScalar dst src op0 c0 op1_opt _ dims =>
      TsElemScalar dst src op0 c0 op1_opt
        (stmt_elem_scalar_se_offloadb op0 c0 op1_opt) dims
  | TsElemUnaryExact dst src uop _ dims =>
      TsElemUnaryExact dst src uop (stmt_elem_unary_se_offloadb uop) dims
  | TsFor iv lo hi step kind body =>
      TsFor iv lo hi step kind (map pass_offload_ve_to_se_stmt body)
  | TsIf cond tb eb =>
      TsIf cond (map pass_offload_ve_to_se_stmt tb)
                (map pass_offload_ve_to_se_stmt eb)
  | _ => st
  end.

Definition pass_offload_ve_to_se_stmts (stmts : list tile_stmt) : list tile_stmt :=
  map pass_offload_ve_to_se_stmt stmts.

Local Fixpoint pass_offload_ve_to_se_stmt_tag_equiv (st : tile_stmt) {struct st} :
  stmt_tag_equiv st (pass_offload_ve_to_se_stmt st).
Proof.
  destruct st; cbn; try apply stmt_tag_equiv_refl.
  - constructor.
    induction body as [|hd tl IH]; cbn; constructor;
      [apply pass_offload_ve_to_se_stmt_tag_equiv | exact IH].
  - constructor.
    + induction then_b as [|hd tl IH]; cbn; constructor;
        [apply pass_offload_ve_to_se_stmt_tag_equiv | exact IH].
    + induction else_b as [|hd tl IH]; cbn; constructor;
        [apply pass_offload_ve_to_se_stmt_tag_equiv | exact IH].
  - constructor;
      try apply ref_tag_equiv_refl;
      try apply scalar_tag_equiv_refl.
    destruct op1_opt as [[o1 s1]|]; cbn; [split; [reflexivity | apply scalar_tag_equiv_refl] | exact I].
  - constructor; apply ref_tag_equiv_refl.
Qed.

Theorem pass_offload_ve_to_se_stmts_sem : forall hw st stmts st',
  eval_tile_stmts hw st (pass_offload_ve_to_se_stmts stmts) st' <->
  eval_tile_stmts hw st stmts st'.
Proof.
  intros hw st stmts st'.
  symmetry. apply eval_tile_stmts_tag_equiv.
  unfold pass_offload_ve_to_se_stmts.
  induction stmts as [|s rest IH]; cbn; constructor;
    [apply pass_offload_ve_to_se_stmt_tag_equiv | exact IH].
Qed.

Local Fixpoint pass_offload_ve_to_se_stmt_exact_okb (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb (pass_offload_ve_to_se_stmt st) = tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - induction body as [|hd tl IH]; cbn; [reflexivity | rewrite pass_offload_ve_to_se_stmt_exact_okb, IH; reflexivity].
  - f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity | rewrite pass_offload_ve_to_se_stmt_exact_okb, IH; reflexivity].
    + induction else_b as [|hd tl IH]; cbn; [reflexivity | rewrite pass_offload_ve_to_se_stmt_exact_okb, IH; reflexivity].
Qed.

Theorem pass_offload_ve_to_se_stmts_policy : forall pol stmts,
  tile_stmts_policy_okb pol (pass_offload_ve_to_se_stmts stmts) =
  tile_stmts_policy_okb pol stmts.
Proof.
  intros [] stmts; [|reflexivity].
  cbn. unfold pass_offload_ve_to_se_stmts.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite pass_offload_ve_to_se_stmt_exact_okb, IH. reflexivity.
Qed.

Local Fixpoint pass_offload_ve_to_se_stmt_ports_legalb (gen : trn_nc_gen)
    (st : tile_stmt) {struct st} :
  trn_tile_stmt_ports_legalb gen st = true ->
  trn_tile_stmt_ports_legalb gen (pass_offload_ve_to_se_stmt st) = true.
Proof.
  destruct st; cbn [pass_offload_ve_to_se_stmt trn_tile_stmt_ports_legalb]; intro H; try exact H.
  - induction body as [|hd tl IH]; cbn in H |- *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Bool.andb_true_iff. split;
      [apply pass_offload_ve_to_se_stmt_ports_legalb; exact H1 | apply IH; exact H2].
  - apply Bool.andb_true_iff in H as [Ht He].
    apply Bool.andb_true_iff. split.
    + induction then_b as [|hd tl IH]; cbn in Ht |- *; [reflexivity|].
      apply Bool.andb_true_iff in Ht as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply pass_offload_ve_to_se_stmt_ports_legalb; exact H1 | apply IH; exact H2].
    + induction else_b as [|hd tl IH]; cbn in He |- *; [reflexivity|].
      apply Bool.andb_true_iff in He as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply pass_offload_ve_to_se_stmt_ports_legalb; exact H1 | apply IH; exact H2].
  - destruct gen, op0, op1_opt as [[o1 s1]|], c0; reflexivity.
  - destruct gen, uop; reflexivity.
Qed.

Theorem pass_offload_ve_to_se_stmts_ports_legal : forall gen stmts,
  trn_tile_stmts_ports_legalb gen stmts = true ->
  trn_tile_stmts_ports_legalb gen (pass_offload_ve_to_se_stmts stmts) = true.
Proof.
  intros gen stmts. unfold trn_tile_stmts_ports_legalb, pass_offload_ve_to_se_stmts.
  induction stmts as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.andb_true_iff. split;
    [apply pass_offload_ve_to_se_stmt_ports_legalb; exact H1 | apply IH; exact H2].
Qed.

(** ** 5. T5 — Local ISA Fusion (SBUF Liveness Framing + 4 Proved Rules) *)

(** *** 5.1 Decidable SBUF Mention Query & Framing Lemma *)

Definition tile_buf_ref_mentions_sbuf (nm : string) (b : tile_buf_ref) : bool :=
  match b with
  | TbrTile _ v => String.eqb v nm
  | _ => false
  end.

Definition tile_ref_mentions_sbuf (nm : string) (r : tile_ref) : bool :=
  tile_buf_ref_mentions_sbuf nm (tr_id r).

Definition tile_scalar_mentions_sbuf (nm : string) (sc : tile_scalar) : bool :=
  match sc with
  | TscRef r => tile_ref_mentions_sbuf nm r
  | _ => false
  end.

Definition tile_scalar_opt_mentions_sbuf (nm : string) (o : option tile_scalar) : bool :=
  match o with
  | Some sc => tile_scalar_mentions_sbuf nm sc
  | None => false
  end.

Definition tile_dom_opt_mentions_sbuf (nm : string)
    (o : option (tile_scalar * tile_scalar)) : bool :=
  match o with
  | Some (lo, hi) => tile_scalar_mentions_sbuf nm lo || tile_scalar_mentions_sbuf nm hi
  | None => false
  end.

Definition tile_op1_opt_mentions_sbuf (nm : string)
    (o : option (tile_bin_op * tile_scalar)) : bool :=
  match o with
  | Some (_, c1) => tile_scalar_mentions_sbuf nm c1
  | None => false
  end.

(** Returns [true] if [st] semantically reads or writes SBUF tile [nm].
    Note: [TsAllocTile _ _ _ _ _ false] is a semantic no-op in
    [AtomicTileSemantics], so it does not touch [tes_sbuf]. *)
Fixpoint tile_stmt_mentions_sbuf (nm : string) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => tile_stmt_mentions_sbuf nm s || any rest
    end in
  match st with
  | TsAllocTile _ v _ _ _ zeroed => if zeroed then String.eqb v nm else false
  | TsZeroTile _ v => String.eqb v nm
  | TsFreeTile _ | TsAllocAccum _ _ _ _ | TsLet _ _ | TsCoreBarrier _ => false
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | TsHbmLoad dst src _ _ _ | TsHbmStore dst src _ _
  | TsTranspose _ _ dst src _ _ _ _ | TsRowReduce dst src _ _ _ _
  | TsBroadcastRow dst src _ _ _ | TsElemUnaryExact dst src _ _ _ =>
      tile_ref_mentions_sbuf nm dst || tile_ref_mentions_sbuf nm src
  | TsContraction _ acc lhs rhs _ _ _ _ _ _ =>
      tile_ref_mentions_sbuf nm acc || tile_ref_mentions_sbuf nm lhs ||
      tile_ref_mentions_sbuf nm rhs
  | TsAccumDrain dst _ _ _ _ sc_opt _ =>
      tile_ref_mentions_sbuf nm dst || tile_scalar_opt_mentions_sbuf nm sc_opt
  | TsElemBinary dst lhs rhs _ _ =>
      tile_ref_mentions_sbuf nm dst || tile_ref_mentions_sbuf nm lhs ||
      tile_ref_mentions_sbuf nm rhs
  | TsElemScalar dst src _ c0 op1_opt _ _ =>
      tile_ref_mentions_sbuf nm dst || tile_ref_mentions_sbuf nm src ||
      tile_scalar_mentions_sbuf nm c0 || tile_op1_opt_mentions_sbuf nm op1_opt
  | TsFillScalar dst c0 _ =>
      tile_ref_mentions_sbuf nm dst || tile_scalar_mentions_sbuf nm c0
  | TsElemLut dst src _ sc_opt dom_opt _ _ =>
      tile_ref_mentions_sbuf nm dst || tile_ref_mentions_sbuf nm src ||
      tile_scalar_opt_mentions_sbuf nm sc_opt || tile_dom_opt_mentions_sbuf nm dom_opt
  | TsActReduce dst src _ bias_opt _ red_dst _ _ =>
      tile_ref_mentions_sbuf nm dst || tile_ref_mentions_sbuf nm src ||
      tile_ref_mentions_sbuf nm red_dst ||
      match bias_opt with
      | Some b => tile_ref_mentions_sbuf nm b
      | None => false
      end
  | TsCausalMask dst src _ _ fv =>
      tile_ref_mentions_sbuf nm dst || tile_ref_mentions_sbuf nm src ||
      tile_scalar_mentions_sbuf nm fv
  | TsAffineScan dst a b i _ _ _ _ =>
      tile_ref_mentions_sbuf nm dst || tile_ref_mentions_sbuf nm a ||
      tile_ref_mentions_sbuf nm b || tile_ref_mentions_sbuf nm i
  end.

Definition tile_stmts_mentions_sbuf (nm : string) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_mentions_sbuf nm) stmts.

Local Lemma tile_stmt_mentions_sbuf_go_eq : forall nm xs,
  (fix any (l : list tile_stmt) : bool :=
     match l with
     | [] => false
     | s :: rest => tile_stmt_mentions_sbuf nm s || any rest
     end) xs =
  tile_stmts_mentions_sbuf nm xs.
Proof.
  intros nm xs. induction xs as [|s rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma tile_stmts_mentions_sbuf_app : forall nm s1 s2,
  tile_stmts_mentions_sbuf nm (s1 ++ s2) =
  tile_stmts_mentions_sbuf nm s1 || tile_stmts_mentions_sbuf nm s2.
Proof.
  intros nm s1 s2. unfold tile_stmts_mentions_sbuf. apply existsb_app.
Qed.

(** Execution state agreement on all env/pid/HBM/PSUM and on every SBUF
    satisfying predicate [P]. *)
Definition tile_state_agree_on_sbufs (P : string -> Prop) (s1 s2 : tile_exec_state) : Prop :=
  (forall v, tes_env s1 v = tes_env s2 v) /\
  (forall ax, tes_pid s1 ax = tes_pid s2 ax) /\
  (forall nm r c, tes_hbm s1 nm r c = tes_hbm s2 nm r c) /\
  (forall nm r c, P nm -> tes_sbuf s1 nm r c = tes_sbuf s2 nm r c) /\
  (forall nm r c, tes_psum s1 nm r c = tes_psum s2 nm r c) /\
  (forall nm, tes_sbuf_dt s1 nm = tes_sbuf_dt s2 nm) /\
  (forall nm, tes_hbm_row_stride s1 nm = tes_hbm_row_stride s2 nm).

(** Convenience list-exclusion wrapper: agreement on all SBUFs except [skip]. *)
Definition tile_state_agree_except_sbufs (skip : list string) (s1 s2 : tile_exec_state) : Prop :=
  tile_state_agree_on_sbufs (fun nm => ~ In nm skip) s1 s2.

Lemma tile_state_agree_on_sbufs_refl : forall P st,
  tile_state_agree_on_sbufs P st st.
Proof. intros P st. repeat split; intros; reflexivity. Qed.

Lemma tile_state_agree_on_sbufs_sym : forall P s1 s2,
  tile_state_agree_on_sbufs P s1 s2 ->
  tile_state_agree_on_sbufs P s2 s1.
Proof.
  intros P s1 s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; intros; symmetry; auto.
Qed.

Lemma tile_state_agree_on_sbufs_weaken : forall (P Q : string -> Prop) s1 s2,
  (forall nm, Q nm -> P nm) ->
  tile_state_agree_on_sbufs P s1 s2 ->
  tile_state_agree_on_sbufs Q s1 s2.
Proof.
  intros P Q s1 s2 Himp [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; auto.
Qed.

Local Lemma eval_tix_agree_sbufs : forall P s1 s2 e,
  tile_state_agree_on_sbufs P s1 s2 ->
  eval_tix (tes_env s1) (tes_pid s1) e = eval_tix (tes_env s2) (tes_pid s2) e.
Proof.
  intros P s1 s2 e [Henv [Hpid _]].
  induction e; cbn; try reflexivity; try (rewrite IHe1, IHe2; reflexivity);
    [apply Henv | f_equal; apply Hpid].
Qed.

Local Lemma eval_tcond_agree_sbufs : forall P s1 s2 c,
  tile_state_agree_on_sbufs P s1 s2 ->
  eval_tcond (tes_env s1) (tes_pid s1) c = eval_tcond (tes_env s2) (tes_pid s2) c.
Proof.
  intros P s1 s2 c Hag.
  induction c; cbn.
  - rewrite (eval_tix_agree_sbufs P s1 s2 lhs Hag),
            (eval_tix_agree_sbufs P s1 s2 rhs Hag). reflexivity.
  - rewrite IHc1, IHc2. reflexivity.
  - rewrite IHc1, IHc2. reflexivity.
Qed.

Local Lemma eval_slices_all_agree_sbufs : forall P s1 s2 ss,
  tile_state_agree_on_sbufs P s1 s2 ->
  eval_slices_all (tes_env s1) (tes_pid s1) ss =
  eval_slices_all (tes_env s2) (tes_pid s2) ss.
Proof.
  intros P s1 s2 ss Hag.
  induction ss as [|s rest IH]; cbn; [reflexivity|].
  rewrite IH. destruct s as [e | lo hi]; cbn.
  - rewrite (eval_tix_agree_sbufs P s1 s2 e Hag). reflexivity.
  - rewrite (eval_tix_agree_sbufs P s1 s2 lo Hag),
            (eval_tix_agree_sbufs P s1 s2 hi Hag). reflexivity.
Qed.

Local Lemma eval_ref_read_agree_sbufs : forall P s1 s2 r g1,
  (forall nm, tile_ref_mentions_sbuf nm r = true -> P nm) ->
  tile_state_agree_on_sbufs P s1 s2 ->
  eval_ref_read s1 r = Some g1 ->
  exists g2, eval_ref_read s2 r = Some g2 /\ forall i j, g1 i j = g2 i j.
Proof.
  intros P s1 s2 r g1 Hcov Hag Hr1.
  unfold eval_ref_read in *.
  rewrite <- (eval_slices_all_agree_sbufs P s1 s2 (tr_slices r) Hag).
  destruct (eval_slices_all (tes_env s1) (tes_pid s1) (tr_slices r)) as [axs|]; [|discriminate].
  assert (Hstr : ref_row_stride s1 (tr_id r) = ref_row_stride s2 (tr_id r)).
  { destruct Hag as [_ [_ [_ [_ [_ [_ Hstr]]]]]].
    destruct (tr_id r); cbn; [apply Hstr | reflexivity | reflexivity | reflexivity]. }
  rewrite Hstr in Hr1.
  destruct (slices_2d_window_strided (ref_row_stride s2 (tr_id r)) 0%nat axs) as [[[r0 c0] rl] cl].
  injection Hr1 as <-.
  eexists. split; [reflexivity|].
  intros i j. cbv beta zeta.
  match goal with
  | |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; [|reflexivity]
  end.
  destruct Hag as [_ [_ [Hhbm [Hsbuf [Hpsum _]]]]].
  destruct (tr_id r) as [bid nm | tid nm | b nm | pid nm] eqn:Etr; cbn; auto.
  apply Hsbuf. apply Hcov. unfold tile_ref_mentions_sbuf. rewrite Etr. cbn. apply String.eqb_refl.
Qed.

Local Lemma eval_ref_write_agree_sbufs : forall P s1 s2 r dims g1 g2 s1',
  (forall nm, tile_ref_mentions_sbuf nm r = true -> P nm) ->
  tile_state_agree_on_sbufs P s1 s2 ->
  (forall i j, g1 i j = g2 i j) ->
  eval_ref_write s1 r dims g1 = Some s1' ->
  exists s2', eval_ref_write s2 r dims g2 = Some s2' /\
              tile_state_agree_on_sbufs P s1' s2'.
Proof.
  intros P s1 s2 r dims g1 g2 s1' Hcov Hag Hg Hw1.
  unfold eval_ref_write in *.
  rewrite <- (eval_slices_all_agree_sbufs P s1 s2 (tr_slices r) Hag).
  destruct (eval_slices_all (tes_env s1) (tes_pid s1) (tr_slices r)) as [axs|]; [|discriminate].
  assert (Hstr : ref_row_stride s1 (tr_id r) = ref_row_stride s2 (tr_id r)).
  { destruct Hag as [_ [_ [_ [_ [_ [_ Hstr]]]]]].
    destruct (tr_id r); cbn; [apply Hstr | reflexivity | reflexivity | reflexivity]. }
  rewrite Hstr in Hw1.
  destruct (slices_2d_window_strided (ref_row_stride s2 (tr_id r)) 0%nat axs) as [[[r0 c0] rl] cl].
  destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstride]]]]]].
  destruct (tr_id r) as [bid nm | tid nm | b nm | pid nm] eqn:Etr; [| | |discriminate];
    injection Hw1 as <-; eexists;
    (split; [reflexivity|]);
    repeat split; cbn; auto;
    intros nm' i j; try intro HP; unfold grid_map_set;
    destruct (String.eqb_spec nm' nm) as [->|Hne]; auto; cbv beta zeta;
    match goal with
    | |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; auto
    end.
Qed.

Local Lemma eval_tile_scalar_agree_sbufs : forall hw P s1 s2 sc,
  (forall nm, tile_scalar_mentions_sbuf nm sc = true -> P nm) ->
  tile_state_agree_on_sbufs P s1 s2 ->
  eval_tile_scalar hw s1 sc = eval_tile_scalar hw s2 sc.
Proof.
  intros hw P s1 s2 sc Hcov Hag.
  destruct sc; cbn in *; try reflexivity.
  destruct (eval_ref_read s1 ref) as [g1|] eqn:Hr1.
  - destruct (eval_ref_read_agree_sbufs P s1 s2 ref g1 Hcov Hag Hr1) as [g2 [Hr2 Hg]].
    rewrite Hr2, Hg. reflexivity.
  - destruct (eval_ref_read s2 ref) as [g2|] eqn:Hr2; [|reflexivity].
    destruct (eval_ref_read_agree_sbufs P s2 s1 ref g2 Hcov
                (tile_state_agree_on_sbufs_sym P s1 s2 Hag) Hr2) as [g1 [Hr1' _]].
    congruence.
Qed.

Local Lemma eval_tile_scalar_row_agree_sbufs : forall hw P s1 s2 sc f1,
  (forall nm, tile_scalar_mentions_sbuf nm sc = true -> P nm) ->
  tile_state_agree_on_sbufs P s1 s2 ->
  eval_tile_scalar_row hw s1 sc = Some f1 ->
  exists f2, eval_tile_scalar_row hw s2 sc = Some f2 /\ forall row, f1 row = f2 row.
Proof.
  intros hw P s1 s2 sc f1 Hcov Hag H1.
  destruct sc; cbn in Hcov, H1 |- *;
    try (destruct (thw_eval_int hw z) || destruct (thw_eval_sci hw mantissa exp10) ||
         destruct (thw_eval_ratio hw num den); [|discriminate];
         injection H1 as <-; eexists; split; [reflexivity | intro; reflexivity]).
  destruct (eval_ref_read s1 ref) as [g1|] eqn:Hr1; [|destruct (tr_id ref); discriminate].
  destruct (eval_ref_read_agree_sbufs P s1 s2 ref g1 Hcov Hag Hr1) as [g2 [Hr2 Hg]].
  rewrite Hr2.
  destruct (tr_id ref); injection H1 as <-; eexists; (split; [reflexivity | intro; apply Hg]).
Qed.

Local Lemma state_env_set_agree_sbufs : forall P s1 s2 iv z,
  tile_state_agree_on_sbufs P s1 s2 ->
  tile_state_agree_on_sbufs P (state_env_set s1 iv z) (state_env_set s2 iv z).
Proof.
  intros P s1 s2 iv z [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
  repeat split; cbn; auto.
  intro v. unfold env_set. destruct (String.eqb v iv); [reflexivity | apply Henv].
Qed.

Local Lemma eval_tile_mut_agree_on_sbufs : forall hw P,
  tile_hw_extensional hw ->
  (forall s1 st s1', eval_tile_stmt hw s1 st s1' ->
     (forall nm, tile_stmt_mentions_sbuf nm st = true -> P nm) ->
     forall s2, tile_state_agree_on_sbufs P s1 s2 ->
     exists s2', eval_tile_stmt hw s2 st s2' /\ tile_state_agree_on_sbufs P s1' s2') /\
  (forall s1 ss s1', eval_tile_stmts hw s1 ss s1' ->
     (forall nm, tile_stmts_mentions_sbuf nm ss = true -> P nm) ->
     forall s2, tile_state_agree_on_sbufs P s1 s2 ->
     exists s2', eval_tile_stmts hw s2 ss s2' /\ tile_state_agree_on_sbufs P s1' s2') /\
  (forall iv l s k rem body s1 s1', eval_tile_for_iter hw iv l s k rem body s1 s1' ->
     (forall nm, tile_stmts_mentions_sbuf nm body = true -> P nm) ->
     forall s2, tile_state_agree_on_sbufs P s1 s2 ->
     exists s2', eval_tile_for_iter hw iv l s k rem body s2 s2' /\ tile_state_agree_on_sbufs P s1' s2').
Proof.
  intros hw P [Hext_mm [Hext_tr [Hext_bc [Hext_cm Hext_as]]]].
  apply (eval_tile_mut_ind hw
    (fun s1 st s1' _ =>
       (forall nm, tile_stmt_mentions_sbuf nm st = true -> P nm) ->
       forall s2, tile_state_agree_on_sbufs P s1 s2 ->
       exists s2', eval_tile_stmt hw s2 st s2' /\ tile_state_agree_on_sbufs P s1' s2')
    (fun s1 ss s1' _ =>
       (forall nm, tile_stmts_mentions_sbuf nm ss = true -> P nm) ->
       forall s2, tile_state_agree_on_sbufs P s1 s2 ->
       exists s2', eval_tile_stmts hw s2 ss s2' /\ tile_state_agree_on_sbufs P s1' s2')
    (fun iv l s k rem body s1 s1' _ =>
       (forall nm, tile_stmts_mentions_sbuf nm body = true -> P nm) ->
       forall s2, tile_state_agree_on_sbufs P s1 s2 ->
       exists s2', eval_tile_for_iter hw iv l s k rem body s2 s2' /\ tile_state_agree_on_sbufs P s1' s2')).
  - (* AllocTileFalse *) intros st tid nm p f dt _ s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_alloc_state s2 nm dt false). split; [constructor|].
    repeat split; cbn; auto. intro nm'. unfold sbuf_dt_set.
    destruct (String.eqb nm' nm); [reflexivity | apply H6].
  - (* AllocTileTrue *) intros st tid nm p f dt _ s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_alloc_state s2 nm dt true). split; [constructor|].
    repeat split; cbn; auto.
    + intros nm' r c HP. unfold grid_map_set.
      destruct (String.eqb nm' nm); [reflexivity | auto].
    + intro nm'. unfold sbuf_dt_set.
      destruct (String.eqb nm' nm); [reflexivity | apply H6].
  - (* ZeroTile *) intros st tid nm _ s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_set s2 nm tile_grid_zero). split; [constructor|].
    repeat split; cbn; auto. intros nm' r c HP. unfold grid_map_set.
    destruct (String.eqb nm' nm); [reflexivity | auto].
  - (* FreeTile *) intros st tid _ s2 Hag. exists s2; split; [constructor | exact Hag].
  - (* AllocAccum *) intros st b nm p f _ s2 Hag. exists s2; split; [constructor | exact Hag].
  - (* Let *) intros st iv expr z He _ s2 Hag.
    exists (state_env_set s2 iv z). split.
    + constructor. rewrite <- (eval_tix_agree_sbufs P st s2 expr Hag). exact He.
    + apply state_env_set_agree_sbufs. exact Hag.
  - (* For *) intros st iv lo hi step kind body l h s st' Hlo Hhi Hs Hpos Hiter IH Hcov s2 Hag.
    assert (Hbcov : forall nm, tile_stmts_mentions_sbuf nm body = true -> P nm).
    { intros nm Hnm. apply Hcov. cbn. rewrite tile_stmt_mentions_sbuf_go_eq. exact Hnm. }
    destruct (IH Hbcov s2 Hag) as [s2' [Hiter2 Hag']].
    exists s2'. split; [|exact Hag'].
    eapply EvalFor;
      [rewrite <- (eval_tix_agree_sbufs P st s2 lo Hag); exact Hlo
      |rewrite <- (eval_tix_agree_sbufs P st s2 hi Hag); exact Hhi
      |rewrite <- (eval_tix_agree_sbufs P st s2 step Hag); exact Hs
      |exact Hpos | exact Hiter2].
  - (* IfTrue *) intros st cond tb eb st' Hc Htb IH Hcov s2 Hag.
    assert (Ht : forall nm, tile_stmts_mentions_sbuf nm tb = true -> P nm).
    { intros nm Hnm. apply Hcov. cbn. rewrite !tile_stmt_mentions_sbuf_go_eq, Hnm. reflexivity. }
    destruct (IH Ht s2 Hag) as [s2' [Htb2 Hag']].
    exists s2'. split; [apply EvalIfTrue; [rewrite <- (eval_tcond_agree_sbufs P st s2 cond Hag); exact Hc | exact Htb2] | exact Hag'].
  - (* IfFalse *) intros st cond tb eb st' Hc Heb IH Hcov s2 Hag.
    assert (He : forall nm, tile_stmts_mentions_sbuf nm eb = true -> P nm).
    { intros nm Hnm. apply Hcov. cbn. rewrite !tile_stmt_mentions_sbuf_go_eq, Hnm, Bool.orb_true_r. reflexivity. }
    destruct (IH He s2 Hag) as [s2' [Heb2 Hag']].
    exists s2'. split; [apply EvalIfFalse; [rewrite <- (eval_tcond_agree_sbufs P st s2 cond Hag); exact Hc | exact Heb2] | exact Hag'].
  - (* HbmLoadNoPad *) intros st dst src p f g st' Hr Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src g Hs Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ g g2 st' Hd Hag Hg Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalHbmLoadNoPad; eassumption | exact Hag'].
  - (* HbmLoadZeroPad *) intros st dst src p f g st' Hr Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src g Hs Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpad : forall i j,
      (if (i <? p)%nat && (j <? Nat.max 1%nat f)%nat then g i j else 0%Z) =
      (if (i <? p)%nat && (j <? Nat.max 1%nat f)%nat then g2 i j else 0%Z))
      by (intros i j; destruct ((i <? p)%nat && (j <? Nat.max 1%nat f)%nat); auto).
    destruct (eval_ref_write_agree_sbufs P st s2 dst None _ _ st' Hd Hag Hpad Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalHbmLoadZeroPad; eassumption | exact Hag'].
  - (* HbmStore *) intros st dst src p f g st' Hr Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src g Hs Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ g g2 st' Hd Hag Hg Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalHbmStore; eassumption | exact Hag'].
  - (* Contraction *)
    intros st bank acc lhs rhs m k n dt am dr is_acc gl gr ga go st' Ham Hl Hr Ha Hmm Hw Hcov s2 Hag.
    assert (Hacc : forall nm, tile_ref_mentions_sbuf nm acc = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hlhs : forall nm, tile_ref_mentions_sbuf nm lhs = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hrhs : forall nm, tile_ref_mentions_sbuf nm rhs = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Ham2 : eval_acc_mode (tes_env s2) am = Some is_acc).
    { destruct am; cbn in *; try exact Ham. destruct Hag as [Henv _]. rewrite <- Henv. exact Ham. }
    destruct (eval_ref_read_agree_sbufs P st s2 lhs gl Hlhs Hag Hl) as [gl2 [Hl2 Hgl]].
    destruct (eval_ref_read_agree_sbufs P st s2 rhs gr Hrhs Hag Hr) as [gr2 [Hr2 Hgr]].
    destruct (eval_ref_read_agree_sbufs P st s2 acc ga Hacc Hag Ha) as [ga2 [Ha2 Hga]].
    destruct (Hext_mm dt dr m k n gl gl2 gr gr2 ga ga2 is_acc go Hgl Hgr Hga Hmm) as [go2 [Hmm2 Hgo]].
    destruct (eval_ref_write_agree_sbufs P st s2 acc _ go go2 st' Hacc Hag Hgo Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalContraction; eassumption | exact Hag'].
  - (* AccumDrainNoScale *) intros st dst b an m n se go st' Hpw Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hpw2 : grid_pointwise_ok (Some (m, n))
                     (fun r c => drain_cast_val hw (tes_sbuf_dt s2 (tile_ref_name dst))
                                   (tes_psum s2 an r c)) go).
    { intros r c Hrm Hcn. destruct Hag as [_ [_ [_ [_ [Hps [Hdt _]]]]]].
      rewrite <- Hps, <- Hdt. exact (Hpw r c Hrm Hcn). }
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ go go st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalAccumDrainNoScale; eassumption | exact Hag'].
  - (* AccumDrainScaled *) intros st dst b an m n sc se sv go st' Hsc Hpw Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hsc_cov : forall nm, tile_scalar_mentions_sbuf nm sc = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hsc2 : eval_tile_scalar hw s2 sc = Some sv)
      by (rewrite <- (eval_tile_scalar_agree_sbufs hw P st s2 sc Hsc_cov Hag); exact Hsc).
    assert (Hpw2 : grid_pointwise_ok (Some (m, n))
                     (fun r c =>
                        match thw_bin_op hw TileBinMul (tes_psum s2 an r c) sv with
                        | Some prod => drain_cast_val hw (tes_sbuf_dt s2 (tile_ref_name dst)) prod
                        | None => None
                        end) go).
    { intros r c Hrm Hcn. destruct Hag as [_ [_ [_ [_ [Hps [Hdt _]]]]]].
      rewrite <- Hps, <- Hdt. exact (Hpw r c Hrm Hcn). }
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ go go st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalAccumDrainScaled; eassumption | exact Hag'].
  - (* Transpose *) intros st tb tn dst src r c dt be gs go st' Hr Htr Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    destruct (Hext_tr be dt r c gs gs2 go Hgs Htr) as [go2 [Htr2 Hgo]].
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ go go2 st' Hd Hag Hgo Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalTranspose; eassumption | exact Hag'].
  - (* RowReduceAxis1 *) intros st dst src rop p f gs go st' Hr Hpw Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hpw2 : grid_pointwise_ok (Some (p, 1%nat))
                     (fun r _ => eval_reduce_list (thw_red_step hw rop) (map (fun j => gs2 r j) (seq 0 f))) go).
    { intros r c Hrp Hc1.
      replace (map (fun j => gs2 r j) (seq 0 f)) with (map (fun j => gs r j) (seq 0 f))
        by (apply map_ext; intro j; apply Hgs).
      exact (Hpw r c Hrp Hc1). }
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ go go st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalRowReduceAxis1; eassumption | exact Hag'].
  - (* RowReduceAxis0 *) intros st dst src rop p f gs go st' Hr Hpw Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hpw2 : grid_pointwise_ok (Some (1%nat, f))
                     (fun _ c => eval_reduce_list (thw_red_step hw rop) (map (fun i => gs2 i c) (seq 0 p))) go).
    { intros r c Hr1 Hcf.
      replace (map (fun i => gs2 i c) (seq 0 p)) with (map (fun i => gs i c) (seq 0 p))
        by (apply map_ext; intro i; apply Hgs).
      exact (Hpw r c Hr1 Hcf). }
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ go go st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalRowReduceAxis0; eassumption | exact Hag'].
  - (* BroadcastRow *) intros st dst src p f dt gs st' Hr Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ _ _ st' Hd Hag
                (fun i j => Hext_bc p f gs gs2 i j Hgs) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalBroadcastRow; eassumption | exact Hag'].
  - (* ElemBinary *) intros st dst lhs rhs bop dims gl gr go st' Hl Hr Hpw Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hl_c : forall nm, tile_ref_mentions_sbuf nm lhs = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hr_c : forall nm, tile_ref_mentions_sbuf nm rhs = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 lhs gl Hl_c Hag Hl) as [gl2 [Hl2 Hgl]].
    destruct (eval_ref_read_agree_sbufs P st s2 rhs gr Hr_c Hag Hr) as [gr2 [Hr2 Hgr]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_bin_op hw bop (gl2 r c) (gr2 r c)) go).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hgl, <- Hgr; apply Hpw. }
    destruct (eval_ref_write_agree_sbufs P st s2 dst dims go go st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemBinary; eassumption | exact Hag'].
  - (* ElemScalar1 *) intros st dst src op0 c0 se dims gs s0 go st' Hr Hs0 Hpw Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hc0 : forall nm, tile_scalar_mentions_sbuf nm c0 = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    destruct (eval_tile_scalar_row_agree_sbufs hw P st s2 c0 s0 Hc0 Hag Hs0) as [s0' [Hs0' Hfs0]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_bin_op hw op0 (gs2 r c) (s0' r)) go).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hgs, <- Hfs0; apply Hpw. }
    destruct (eval_ref_write_agree_sbufs P st s2 dst dims go go st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemScalar1; eassumption | exact Hag'].
  - (* ElemScalar2 *) intros st dst src op0 c0 op1 c1 se dims gs s0 s1 go st' Hr Hs0 Hs1 Hpw Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hc0 : forall nm, tile_scalar_mentions_sbuf nm c0 = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hc1 : forall nm, tile_scalar_mentions_sbuf nm c1 = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    destruct (eval_tile_scalar_row_agree_sbufs hw P st s2 c0 s0 Hc0 Hag Hs0) as [s0' [Hs0' Hfs0]].
    destruct (eval_tile_scalar_row_agree_sbufs hw P st s2 c1 s1 Hc1 Hag Hs1) as [s1' [Hs1' Hfs1]].
    assert (Hpw2 : grid_pointwise_ok dims
                     (fun r c => match thw_bin_op hw op0 (gs2 r c) (s0' r) with
                                 | Some mid => thw_bin_op hw op1 mid (s1' r) | None => None end) go).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c;
        rewrite <- Hgs, <- Hfs0, <- Hfs1; apply Hpw. }
    destruct (eval_ref_write_agree_sbufs P st s2 dst dims go go st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemScalar2; eassumption | exact Hag'].
  - (* FillScalar *) intros st dst c0 dims val st' Hc Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hc0 : forall nm, tile_scalar_mentions_sbuf nm c0 = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hc2 : eval_tile_scalar hw s2 c0 = Some val)
      by (rewrite <- (eval_tile_scalar_agree_sbufs hw P st s2 c0 Hc0 Hag); exact Hc).
    destruct (eval_ref_write_agree_sbufs P st s2 dst dims _ _ st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalFillScalar; eassumption | exact Hag'].
  - (* ElemLut *) intros st dst src lop sc dom ve dims gs sc_fn go st' Hr Hsc Hpw Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hsc2 : exists sc_fn2, eval_tile_scalar_row_opt hw s2 sc = Some sc_fn2 /\
                                  forall r, sc_fn r = sc_fn2 r).
    { destruct sc as [sc0|]; cbn in *.
      - assert (Hsc_c : forall nm, tile_scalar_mentions_sbuf nm sc0 = true -> P nm)
          by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
        destruct (eval_tile_scalar_row hw st sc0) as [f1|] eqn:Ef1; [|discriminate].
        injection Hsc as <-.
        destruct (eval_tile_scalar_row_agree_sbufs hw P st s2 sc0 f1 Hsc_c Hag Ef1)
          as [f2 [Ef2 Hfeq]].
        rewrite Ef2. eexists; split; [reflexivity | intro r; rewrite Hfeq; reflexivity].
      - injection Hsc as <-. eexists; split; [reflexivity | intro; reflexivity]. }
    destruct Hsc2 as [sc_fn2 [Hsc2 Hfeq]].
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_lut_op hw lop (sc_fn2 r) (gs2 r c)) go).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hgs, <- Hfeq; apply Hpw. }
    destruct (eval_ref_write_agree_sbufs P st s2 dst dims go go st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemLut; eassumption | exact Hag'].
  - (* ElemUnaryExact *) intros st dst src uop se dims gs go st' Hr Hpw Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_uop hw uop (gs2 r c)) go).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hgs; apply Hpw. }
    destruct (eval_ref_write_agree_sbufs P st s2 dst dims go go st' Hd Hag (fun _ _ => eq_refl) Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemUnaryExact; eassumption | exact Hag'].
  - (* ActReduce *)
    intros st dst src act bias rop rd p f gs gb ga gr st1 st' Hr Hb Hpw1 Hw1 Hpw2 Hw2 Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hrd : forall nm, tile_ref_mentions_sbuf nm rd = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hb2 : exists gb2,
      (match bias, gb2 with
       | None, None => True
       | Some b, Some g => eval_ref_read s2 b = Some g
       | _, _ => False
       end) /\
      forall r c, option_map (fun g => g r c) gb = option_map (fun g => g r c) gb2).
    { destruct bias as [b|], gb as [g|]; try contradiction.
      - assert (Hbc : forall nm, tile_ref_mentions_sbuf nm b = true -> P nm)
          by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
        destruct (eval_ref_read_agree_sbufs P st s2 b g Hbc Hag Hb) as [g2 [Hrb Hg2]].
        exists (Some g2). split; [exact Hrb | intros r c; cbn; f_equal; apply Hg2].
      - exists None. split; [exact I | intros; reflexivity]. }
    destruct Hb2 as [gb2 [Hbias2 Hgb_eq]].
    assert (Hpw1' : grid_pointwise_ok (Some (p, f))
      (fun r c => thw_act_op hw act None (option_map (fun g => g r c) gb2) (gs2 r c)) ga).
    { intros r c Hrp Hcf. rewrite <- Hgb_eq, <- Hgs. exact (Hpw1 r c Hrp Hcf). }
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ ga ga st1 Hd Hag (fun _ _ => eq_refl) Hw1) as [s2_1 [Hw1' Hag1]].
    destruct (eval_ref_write_agree_sbufs P st1 s2_1 rd _ gr gr st' Hrd Hag1 (fun _ _ => eq_refl) Hw2) as [s2' [Hw2' Hag2]].
    exists s2'. split; [eapply EvalActReduce; eassumption | exact Hag2].
  - (* CausalMask *) intros st dst src w off fv gs ov fvv go st' Hr Hoff Hfv Hcm Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hs : forall nm, tile_ref_mentions_sbuf nm src = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hfv_c : forall nm, tile_scalar_mentions_sbuf nm fv = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 src gs Hs Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hoff2 : eval_tix (tes_env s2) (tes_pid s2) off = Some ov)
      by (rewrite <- (eval_tix_agree_sbufs P st s2 off Hag); exact Hoff).
    assert (Hfv2 : eval_tile_scalar hw s2 fv = Some fvv)
      by (rewrite <- (eval_tile_scalar_agree_sbufs hw P st s2 fv Hfv_c Hag); exact Hfv).
    destruct (Hext_cm w ov fvv gs gs2 go Hgs Hcm) as [go2 [Hcm2 Hgo]].
    destruct (eval_ref_write_agree_sbufs P st s2 dst None go go2 st' Hd Hag Hgo Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalCausalMask; eassumption | exact Hag'].
  - (* AffineScan *) intros st dst a b i o0 o1 p f ga gb gi go st' Ha Hb Hi Has Hw Hcov s2 Hag.
    assert (Hd : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Ha_c : forall nm, tile_ref_mentions_sbuf nm a = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hb_c : forall nm, tile_ref_mentions_sbuf nm b = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    assert (Hi_c : forall nm, tile_ref_mentions_sbuf nm i = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (eval_ref_read_agree_sbufs P st s2 a ga Ha_c Hag Ha) as [ga2 [Ha2 Hga]].
    destruct (eval_ref_read_agree_sbufs P st s2 b gb Hb_c Hag Hb) as [gb2 [Hb2 Hgb]].
    destruct (eval_ref_read_agree_sbufs P st s2 i gi Hi_c Hag Hi) as [gi2 [Hi2 Hgi]].
    destruct (Hext_as o0 o1 p f ga ga2 gb gb2 gi gi2 go Hga Hgb Hgi Has) as [go2 [Has2 Hgo]].
    destruct (eval_ref_write_agree_sbufs P st s2 dst _ go go2 st' Hd Hag Hgo Hw) as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalAffineScan; eassumption | exact Hag'].
  - (* CoreBarrier *) intros st t _ s2 Hag. exists s2; split; [constructor | exact Hag].
  - (* StmtsNil *) intros st _ s2 Hag. exists s2; split; [constructor | exact Hag].
  - (* StmtsCons *) intros st s rest st1 st2 Hs IHs Hrest IHr Hcov s2 Hag.
    assert (Hs_c : forall nm, tile_stmt_mentions_sbuf nm s = true -> P nm)
      by (intros nm Hnm; apply Hcov; cbn; rewrite Hnm; reflexivity).
    assert (Hr_c : forall nm, tile_stmts_mentions_sbuf nm rest = true -> P nm)
      by (intros nm Hnm; apply Hcov; unfold tile_stmts_mentions_sbuf in Hnm |- *; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity).
    destruct (IHs Hs_c s2 Hag) as [s2_1 [Hs2 Hag1]].
    destruct (IHr Hr_c s2_1 Hag1) as [s2_2 [Hr2 Hag2]].
    exists s2_2. split; [econstructor; eassumption | exact Hag2].
  - (* ForDone *) intros iv l s k body st _ s2 Hag. exists s2; split; [constructor | exact Hag].
  - (* ForStep *) intros iv l s k rem body st st1 st2 Hb IHb Hrest IHr Hcov s2 Hag.
    destruct (IHb Hcov (state_env_set s2 iv (l + Z.of_nat k * s)%Z)
                (state_env_set_agree_sbufs P st s2 iv _ Hag)) as [s2_1 [Hb2 Hag1]].
    destruct (IHr Hcov s2_1 Hag1) as [s2_2 [Hr2 Hag2]].
    exists s2_2. split; [econstructor; eassumption | exact Hag2].
Qed.

(** Direct SBUF framing theorem: if [tile_stmts_mentions_sbuf nm stmts = false],
    then [eval_tile_stmts] is invariant under changing [tes_sbuf st nm] and
    preserves [tes_sbuf st nm]. *)
Theorem eval_tile_stmts_sbuf_frame : forall hw nm stmts s1 s2 s1',
  tile_hw_extensional hw ->
  tile_stmts_mentions_sbuf nm stmts = false ->
  tile_state_agree_except_sbufs [nm] s1 s2 ->
  eval_tile_stmts hw s1 stmts s1' ->
  exists s2',
    eval_tile_stmts hw s2 stmts s2' /\
    tile_state_agree_except_sbufs [nm] s1' s2'.
Proof.
  intros hw nm stmts s1 s2 s1' Hext Hno Hag Hev.
  eapply (proj1 (proj2 (eval_tile_mut_agree_on_sbufs hw (fun x => ~ In x [nm]) Hext)));
    [exact Hev | | exact Hag].
  intros x Hx [<- | []]. congruence.
Qed.

(** *** 5.2 Hardware Laws for Target Passes *)

Definition tile_target_pass_hw_laws
    (pol : tile_numerical_policy) (hw : tile_hw_ops) : Prop :=
  (forall x, thw_uop hw TileUnaryCopy x = Some x) /\
  (pol = TilePolicyBounded ->
     forall x, thw_act_op hw TactSquare None None x = thw_uop hw TileUnarySquare x) /\
  (pol = TilePolicyBounded ->
     forall s x,
       thw_lut_op hw TileLutExp (Some s) x =
       match thw_bin_op hw TileBinMul x s with
       | Some y => thw_lut_op hw TileLutExp None y
       | None => None
       end) /\
  tile_hw_extensional hw.

Theorem tile_target_pass_hw_laws_exact_ieee :
  tile_target_pass_hw_laws TilePolicyExact tile_hw_exact_ieee.
Proof.
  split; [|split; [|split]].
  - intro x. reflexivity.
  - intro H. discriminate.
  - intro H. discriminate.
  - exact tile_hw_exact_ieee_extensional.
Qed.

Lemma tile_target_pass_hw_laws_to_exact : forall pol hw,
  tile_target_pass_hw_laws pol hw ->
  tile_target_pass_hw_laws TilePolicyExact hw.
Proof.
  intros pol hw [Hcopy [_ [_ Hext]]].
  split; [exact Hcopy | split; [intro H; discriminate | split; [intro H; discriminate | exact Hext]]].
Qed.

(** *** 5.3 Four Local ISA Fusion Rules *)

Definition opt_dims_eqb (d1 d2 : option (nat * nat)) : bool :=
  match d1, d2 with
  | None, None => true
  | Some (p1, f1), Some (p2, f2) => Nat.eqb p1 p2 && Nat.eqb f1 f2
  | _, _ => false
  end.

Lemma opt_dims_eqb_eq : forall d1 d2,
  opt_dims_eqb d1 d2 = true <-> d1 = d2.
Proof.
  intros [[p1 f1]|] [[p2 f2]|]; cbn; split; intro H;
    try reflexivity; try discriminate.
  - apply Bool.andb_true_iff in H as [Hp Hf].
    apply Nat.eqb_eq in Hp, Hf. subst. reflexivity.
  - injection H as <- <-. rewrite !Nat.eqb_refl. reflexivity.
Qed.

Definition policy_is_boundedb (pol : tile_numerical_policy) : bool :=
  match pol with
  | TilePolicyBounded => true
  | TilePolicyExact => false
  end.

Definition tile_ref_is_unsliced_sbuf_eqb (nm : string) (r : tile_ref) : bool :=
  match tr_id r, tr_slices r with
  | TbrTile _ v, [] => String.eqb nm v
  | _, _ => false
  end.

Local Definition f32_mem (nm : string) (xs : list string) : bool :=
  existsb (String.eqb nm) xs.

Local Lemma f32_mem_in : forall nm xs,
  f32_mem nm xs = true <-> In nm xs.
Proof.
  intros nm xs. unfold f32_mem. rewrite existsb_exists.
  split.
  - intros [x [Hx Heq]]. apply String.eqb_eq in Heq. subst. exact Hx.
  - intro Hin. exists nm. split; [exact Hin | apply String.eqb_refl].
Qed.

Fixpoint tile_stmt_allocs_non_f32 (nm : string) (s : tile_stmt) : bool :=
  match s with
  | TsAllocTile _ v _ _ TileF32 _ => false
  | TsAllocTile _ v _ _ _ _ => String.eqb nm v
  | TsFor _ _ _ _ _ body => existsb (tile_stmt_allocs_non_f32 nm) body
  | TsIf _ tb eb =>
      existsb (tile_stmt_allocs_non_f32 nm) tb || existsb (tile_stmt_allocs_non_f32 nm) eb
  | _ => false
  end.

Definition tile_stmts_allocs_non_f32 (nm : string) (xs : list tile_stmt) : bool :=
  existsb (tile_stmt_allocs_non_f32 nm) xs.

Definition f32_sbufs_after_stmt (s : tile_stmt) (f32s : list string) : list string :=
  match s with
  | TsAllocTile _ nm _ _ TileF32 _ => nm :: f32s
  | _ => filter (fun nm => negb (tile_stmt_allocs_non_f32 nm s)) f32s
  end.

Definition f32_sbufs_ok (f32s : list string) (st : tile_exec_state) : Prop :=
  forall nm, In nm f32s -> tes_sbuf_dt st nm = TileF32.

Local Lemma sbuf_alloc_preserves_f32 : forall st nm tid v p f d z,
  tile_stmt_allocs_non_f32 nm (TsAllocTile tid v p f d z) = false ->
  tes_sbuf_dt st nm = TileF32 ->
  tes_sbuf_dt (sbuf_alloc_state st v d z) nm = TileF32.
Proof.
  intros st nm tid v p f d z Hnf Hdt.
  unfold sbuf_alloc_state, sbuf_dt_set. cbn [tes_sbuf_dt].
  destruct (String.eqb_spec nm v) as [<- | Hne]; [|exact Hdt].
  destruct d; [reflexivity | |];
    cbn [tile_stmt_allocs_non_f32] in Hnf; rewrite String.eqb_refl in Hnf; discriminate.
Qed.

Local Lemma eval_tile_mut_preserves_f32 : forall hw nm,
  (forall st s st', eval_tile_stmt hw st s st' ->
     tile_stmt_allocs_non_f32 nm s = false ->
     tes_sbuf_dt st nm = TileF32 ->
     tes_sbuf_dt st' nm = TileF32) /\
  (forall st ss st', eval_tile_stmts hw st ss st' ->
     tile_stmts_allocs_non_f32 nm ss = false ->
     tes_sbuf_dt st nm = TileF32 ->
     tes_sbuf_dt st' nm = TileF32) /\
  (forall iv l s k rem body st st', eval_tile_for_iter hw iv l s k rem body st st' ->
     tile_stmts_allocs_non_f32 nm body = false ->
     tes_sbuf_dt st nm = TileF32 ->
     tes_sbuf_dt st' nm = TileF32).
Proof.
  intros hw nm.
  apply (eval_tile_mut_ind hw
    (fun st s st' _ =>
       tile_stmt_allocs_non_f32 nm s = false ->
       tes_sbuf_dt st nm = TileF32 ->
       tes_sbuf_dt st' nm = TileF32)
    (fun st ss st' _ =>
       tile_stmts_allocs_non_f32 nm ss = false ->
       tes_sbuf_dt st nm = TileF32 ->
       tes_sbuf_dt st' nm = TileF32)
    (fun iv l s k rem body st st' _ =>
       tile_stmts_allocs_non_f32 nm body = false ->
       tes_sbuf_dt st nm = TileF32 ->
       tes_sbuf_dt st' nm = TileF32));
    intros;
    cbn [tes_sbuf_dt state_env_set sbuf_set psum_set hbm_set];
    try assumption;
    try (eapply sbuf_alloc_preserves_f32; eassumption);
    try (repeat match goal with
         | Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
             rewrite (eval_ref_write_sbuf_dt_eq _ _ _ _ _ Hw) in *; clear Hw
         end; assumption).
  - (* For *)
    cbn [tile_stmt_allocs_non_f32] in *; unfold tile_stmts_allocs_non_f32 in *; auto.
  - (* IfTrue *)
    cbn [tile_stmt_allocs_non_f32] in *; unfold tile_stmts_allocs_non_f32 in *;
    lazymatch goal with
    | Hf : (_ || _)%bool = false |- _ =>
        apply Bool.orb_false_iff in Hf as [Ht _]; auto
    end.
  - (* IfFalse *)
    cbn [tile_stmt_allocs_non_f32] in *; unfold tile_stmts_allocs_non_f32 in *;
    lazymatch goal with
    | Hf : (_ || _)%bool = false |- _ =>
        apply Bool.orb_false_iff in Hf as [_ He]; auto
    end.
  - (* StmtsCons *)
    cbn [tile_stmts_allocs_non_f32 existsb] in *;
    lazymatch goal with
    | Hf : (_ || _)%bool = false |- _ =>
        apply Bool.orb_false_iff in Hf as [Ha Hb]; eauto
    end.
  - (* ForStep *) eauto.
Qed.

Local Lemma eval_tile_stmt_f32_sbufs_after : forall hw s f32s st st',
  eval_tile_stmt hw st s st' ->
  f32_sbufs_ok f32s st ->
  f32_sbufs_ok (f32_sbufs_after_stmt s f32s) st'.
Proof.
  intros hw s f32s st st' Hev Hok nm Hin.
  destruct s; cbn [f32_sbufs_after_stmt] in Hin.
  1: { destruct dt; try (apply filter_In in Hin as [Hin Hnf]; apply Bool.negb_true_iff in Hnf;
                         eapply (proj1 (eval_tile_mut_preserves_f32 hw nm));
                           [exact Hev | exact Hnf | apply Hok; exact Hin]).
       inversion Hev; subst; unfold sbuf_alloc_state, sbuf_dt_set; cbn [tes_sbuf_dt]; cbv beta;
         (destruct Hin as [<- | Hin'];
          [rewrite String.eqb_refl; reflexivity
          | destruct (String.eqb nm name); [reflexivity | apply Hok; exact Hin']]). }
  all: apply filter_In in Hin as [Hin Hnf]; apply Bool.negb_true_iff in Hnf;
       eapply (proj1 (eval_tile_mut_preserves_f32 hw nm));
         [exact Hev | exact Hnf | apply Hok; exact Hin].
Qed.

(** Attempts to fuse an adjacent pair [(s1, s2)] given the set [f32_sbufs] of
    SBUF names guaranteed to have dtype [TileF32] and the context [dead_ctx]
    of statements that may read any eliminated temporary SBUF.
    Returns [Some (fused_stmt, opt_eliminated_sbuf_name)]. *)
Definition try_fuse_pair_f32
    (pol : tile_numerical_policy) (allow_trn allow_exp_scale : bool)
    (f32_sbufs : list string) (dead_ctx : list tile_stmt) (s1 s2 : tile_stmt)
    : option (tile_stmt * option string) :=
  match s1, s2 with
  (* (a) Scaled PSUM drain (sound iff BOTH [tmp] and [dst] are guaranteed [TileF32],
         so [drain_cast_val] is the identity on both the unfused and fused forms):
         TsAccumDrain tmp bank acc m n None false ;
         TsElemScalar dst tmp TileBinMul sc None _ (Some (m, n))
       -> TsAccumDrain dst bank acc m n (Some sc) false *)
  | TsAccumDrain (mk_tile_ref (TbrTile _ tmp) []) bank acc m n None false,
    TsElemScalar dst (mk_tile_ref (TbrTile _ tmp') []) TileBinMul sc None _ (Some (m', n')) =>
      if allow_trn &&
         String.eqb tmp tmp' && Nat.eqb m m' && Nat.eqb n n' &&
         f32_mem tmp f32_sbufs &&
         f32_mem (tile_ref_name dst) f32_sbufs &&
         tile_scalar_is_constb sc &&
         negb (tile_ref_mentions_sbuf tmp dst) &&
         negb (tile_stmts_mentions_sbuf tmp dead_ctx) then
        Some (TsAccumDrain dst bank acc m n (Some sc) false, Some tmp)
      else None
  (* (b) Fused exp(x * sc) (bounded mode + [allow_exp_scale] only):
         Supports BOTH const scalars AND SBUF column-vector [TscRef] scales,
         and BOTH in-place ([dst = tmp], [opt_elim = None], no dead-temp check)
         and out-of-place ([tmp] dead, [opt_elim = Some tmp]):
         TsElemScalar tmp src TileBinMul sc None _ dims ;
         TsElemLut dst tmp TileLutExp None dom ve dims'
       -> TsElemLut dst src TileLutExp (Some sc) dom ve dims *)
  | TsElemScalar (mk_tile_ref (TbrTile _ tmp) []) src TileBinMul sc None _ dims,
    TsElemLut dst (mk_tile_ref (TbrTile _ tmp') []) TileLutExp None dom ve dims' =>
      if allow_trn && allow_exp_scale && policy_is_boundedb pol &&
         String.eqb tmp tmp' && opt_dims_eqb dims dims' &&
         negb (tile_scalar_mentions_sbuf tmp sc) then
        if tile_ref_is_unsliced_sbuf_eqb tmp dst then
          Some (TsElemLut dst src TileLutExp (Some sc) dom ve dims, None)
        else if negb (tile_ref_mentions_sbuf tmp src) &&
                negb (tile_ref_mentions_sbuf tmp dst) &&
                negb (tile_dom_opt_mentions_sbuf tmp dom) &&
                negb (tile_stmts_mentions_sbuf tmp dead_ctx) then
          Some (TsElemLut dst src TileLutExp (Some sc) dom ve dims, Some tmp)
        else None
      else None
  (* (c) & (d): TsElemUnaryExact fusions, dispatched on [uop] first *)
  | TsElemUnaryExact (mk_tile_ref (TbrTile tid tmp) []) src uop use_se dims_opt, _ =>
      match uop with
      (* (c) Fused square(x) ; row_reduce -> TsActReduce (bounded mode only) *)
      | TileUnarySquare =>
          match dims_opt, s2 with
          | Some (p, f),
            TsRowReduce red_dst (mk_tile_ref (TbrTile _ tmp') []) rop 1%nat p' f' =>
              if allow_trn && policy_is_boundedb pol &&
                 String.eqb tmp tmp' && Nat.eqb p p' && Nat.eqb f f' &&
                 negb (tile_ref_mentions_sbuf tmp red_dst) then
                Some (TsActReduce (mk_tile_ref (TbrTile tid tmp) []) src TactSquare None rop red_dst p f, None)
              else None
          | _, _ => None
          end
      (* (d1/d2/d3) Copy forwarding (Trainium & TPU, Exact & Bounded) *)
      | TileUnaryCopy =>
          match src, use_se, dims_opt with
          | mk_tile_ref (TbrTile sid src_nm) [], false, None =>
              match s2 with
              | TsHbmStore hbm_dst (mk_tile_ref (TbrTile _ tmp') []) p f =>
                  if String.eqb tmp tmp' &&
                     negb (String.eqb tmp src_nm) &&
                     negb (tile_ref_mentions_sbuf tmp hbm_dst) &&
                     negb (tile_stmts_mentions_sbuf tmp dead_ctx) then
                    Some (TsHbmStore hbm_dst (mk_tile_ref (TbrTile sid src_nm) []) p f, Some tmp)
                  else None
              | TsElemScalar dst (mk_tile_ref (TbrTile _ tmp') []) op0 c0 op1_opt use_se2 dims =>
                  if String.eqb tmp tmp' &&
                     negb (String.eqb tmp src_nm) &&
                     negb (tile_ref_mentions_sbuf tmp dst) &&
                     negb (tile_scalar_mentions_sbuf tmp c0) &&
                     negb (tile_op1_opt_mentions_sbuf tmp op1_opt) &&
                     negb (tile_stmts_mentions_sbuf tmp dead_ctx) then
                    Some (TsElemScalar dst (mk_tile_ref (TbrTile sid src_nm) []) op0 c0 op1_opt use_se2 dims, Some tmp)
                  else None
              | TsElemUnaryExact dst (mk_tile_ref (TbrTile _ tmp') []) uop2 use_se2 dims =>
                  if String.eqb tmp tmp' &&
                     negb (String.eqb tmp src_nm) &&
                     negb (tile_ref_mentions_sbuf tmp dst) &&
                     negb (tile_stmts_mentions_sbuf tmp dead_ctx) then
                    Some (TsElemUnaryExact dst (mk_tile_ref (TbrTile sid src_nm) []) uop2 use_se2 dims, Some tmp)
                  else None
              | _ => None
              end
          | _, _, _ => None
          end
      | _ => None
      end
  | _, _ => None
  end.

Definition try_fuse_pair
    (pol : tile_numerical_policy) (allow_trn allow_exp_scale : bool)
    (dead_ctx : list tile_stmt) (s1 s2 : tile_stmt)
    : option (tile_stmt * option string) :=
  try_fuse_pair_f32 pol allow_trn allow_exp_scale [] dead_ctx s1 s2.

Fixpoint local_isa_fusion_stmt
    (pol : tile_numerical_policy) (allow_trn allow_exp_scale : bool)
    (in_loop : bool) (f32s : list string) (live_ctx : list tile_stmt) (st : tile_stmt) {struct st}
    : tile_stmt * list string :=
  let fix go (il : bool) (pfx ctx : list tile_stmt) (f32c : list string) (xs : list tile_stmt) {struct xs}
      : list tile_stmt * list string :=
    match xs with
    | [] => ([], [])
    | s1 :: rest =>
        let ctx_rest := (if il then pfx else []) ++ rest ++ ctx in
        match rest with
        | s2 :: tail =>
            let ctx_tail := (if il then pfx else []) ++ tail ++ ctx in
            match try_fuse_pair_f32 pol allow_trn allow_exp_scale f32c ctx_tail s1 s2 with
            | Some (fused, Some tmp) =>
                let '(tail', elims) := go il (s1 :: s2 :: pfx) ctx f32c tail in
                (fused :: tail', tmp :: elims)
            | Some (fused, None) =>
                let '(tail', elims) := go il (s1 :: s2 :: pfx) ctx f32c tail in
                (fused :: tail', elims)
            | None =>
                let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32c ctx_rest s1 in
                let '(rest', e2) := go il (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32c) rest in
                (s1' :: rest', e1 ++ e2)
            end
        | [] =>
            let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32c ctx_rest s1 in
            ([s1'], e1)
        end
    end in
  match st with
  | TsFor iv lo hi step kind body =>
      let f32s_loop := filter (fun nm => negb (tile_stmts_allocs_non_f32 nm body)) f32s in
      let '(body', e) := go true [] live_ctx f32s_loop body in
      (TsFor iv lo hi step kind body', e)
  | TsIf cond tb eb =>
      let ctx_tb := if in_loop then eb ++ live_ctx else live_ctx in
      let ctx_eb := if in_loop then tb ++ live_ctx else live_ctx in
      let '(tb', et) := go in_loop [] ctx_tb f32s tb in
      let '(eb', ee) := go in_loop [] ctx_eb f32s eb in
      (TsIf cond tb' eb', et ++ ee)
  | _ => (st, [])
  end.

Fixpoint local_isa_fusion_stmts_aux
    (pol : tile_numerical_policy) (allow_trn allow_exp_scale : bool)
    (in_loop : bool) (pfx ctx : list tile_stmt) (f32s : list string) (xs : list tile_stmt) {struct xs}
    : list tile_stmt * list string :=
  match xs with
  | [] => ([], [])
  | s1 :: rest =>
      let ctx_rest := (if in_loop then pfx else []) ++ rest ++ ctx in
      match rest with
      | s2 :: tail =>
          let ctx_tail := (if in_loop then pfx else []) ++ tail ++ ctx in
          match try_fuse_pair_f32 pol allow_trn allow_exp_scale f32s ctx_tail s1 s2 with
          | Some (fused, Some tmp) =>
              let '(tail', elims) :=
                local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale in_loop (s1 :: s2 :: pfx) ctx f32s tail in
              (fused :: tail', tmp :: elims)
          | Some (fused, None) =>
              let '(tail', elims) :=
                local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale in_loop (s1 :: s2 :: pfx) ctx f32s tail in
              (fused :: tail', elims)
          | None =>
              let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale in_loop f32s ctx_rest s1 in
              let '(rest', e2) :=
                local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale in_loop (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) rest in
              (s1' :: rest', e1 ++ e2)
          end
      | [] =>
          let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale in_loop f32s ctx_rest s1 in
          ([s1'], e1)
      end
  end.

Definition pass_local_isa_fusion_stmts_cfg
    (pol : tile_numerical_policy) (allow_trn allow_exp_scale : bool)
    (stmts : list tile_stmt) : list tile_stmt :=
  fst (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false [] [] [] stmts).

Definition pass_local_isa_fusion_stmts
    (pol : tile_numerical_policy) (allow_trn : bool) (stmts : list tile_stmt)
    : list tile_stmt :=
  pass_local_isa_fusion_stmts_cfg pol allow_trn true stmts.

Local Lemma local_isa_fusion_go_eq : forall pol allow_trn allow_exp_scale il pfx ctx f32s xs,
  (fix go (il0 : bool) (pfx0 ctx0 : list tile_stmt) (f32c0 : list string) (l : list tile_stmt) : list tile_stmt * list string :=
     match l with
     | [] => ([], [])
     | s1 :: rest =>
         let ctx_rest := (if il0 then pfx0 else []) ++ rest ++ ctx0 in
         match rest with
         | s2 :: tail =>
             let ctx_tail := (if il0 then pfx0 else []) ++ tail ++ ctx0 in
             match try_fuse_pair_f32 pol allow_trn allow_exp_scale f32c0 ctx_tail s1 s2 with
             | Some (fused, Some tmp) =>
                 let '(tail', elims) := go il0 (s1 :: s2 :: pfx0) ctx0 f32c0 tail in
                 (fused :: tail', tmp :: elims)
             | Some (fused, None) =>
                 let '(tail', elims) := go il0 (s1 :: s2 :: pfx0) ctx0 f32c0 tail in
                 (fused :: tail', elims)
             | None =>
                 let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il0 f32c0 ctx_rest s1 in
                 let '(rest', e2) := go il0 (s1 :: pfx0) ctx0 (f32_sbufs_after_stmt s1 f32c0) rest in
                 (s1' :: rest', e1 ++ e2)
             end
         | [] =>
             let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il0 f32c0 ctx_rest s1 in
             ([s1'], e1)
         end
     end) il pfx ctx f32s xs =
  local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il pfx ctx f32s xs.
Proof.
  intros pol allow_trn allow_exp_scale il pfx ctx f32s xs.
  set (go := fix go (il0 : bool) (pfx1 ctx0 : list tile_stmt) (f32c0 : list string) (l : list tile_stmt) : list tile_stmt * list string :=
               match l with
               | [] => ([], [])
               | s1 :: rest =>
                   let ctx_rest := (if il0 then pfx1 else []) ++ rest ++ ctx0 in
                   match rest with
                   | s2 :: tail =>
                       let ctx_tail := (if il0 then pfx1 else []) ++ tail ++ ctx0 in
                       match try_fuse_pair_f32 pol allow_trn allow_exp_scale f32c0 ctx_tail s1 s2 with
                       | Some (fused, Some tmp) =>
                           let '(tail', elims) := go il0 (s1 :: s2 :: pfx1) ctx0 f32c0 tail in
                           (fused :: tail', tmp :: elims)
                       | Some (fused, None) =>
                           let '(tail', elims) := go il0 (s1 :: s2 :: pfx1) ctx0 f32c0 tail in
                           (fused :: tail', elims)
                       | None =>
                           let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il0 f32c0 ctx_rest s1 in
                           let '(rest', e2) := go il0 (s1 :: pfx1) ctx0 (f32_sbufs_after_stmt s1 f32c0) rest in
                           (s1' :: rest', e1 ++ e2)
                       end
                   | [] =>
                       let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il0 f32c0 ctx_rest s1 in
                       ([s1'], e1)
                   end
               end).
  assert (Hlen : forall n xs0 pfx0 f32c0,
            (length xs0 <= n)%nat ->
            go il pfx0 ctx f32c0 xs0 = local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il pfx0 ctx f32c0 xs0).
  { induction n as [|n IH]; intros [|s1 rest] pfx0 f32c0 Hle;
      [reflexivity | cbn in Hle; lia | reflexivity |].
    assert (Hgo_s : go il pfx0 ctx f32c0 (s1 :: rest) =
      let ctx_rest := (if il then pfx0 else []) ++ rest ++ ctx in
      match rest with
      | [] => let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32c0 ctx_rest s1 in ([s1'], e1)
      | s2 :: tail =>
          let ctx_tail := (if il then pfx0 else []) ++ tail ++ ctx in
          match try_fuse_pair_f32 pol allow_trn allow_exp_scale f32c0 ctx_tail s1 s2 with
          | Some (fused, Some tmp) =>
              let '(tail', elims) := go il (s1 :: s2 :: pfx0) ctx f32c0 tail in
              (fused :: tail', tmp :: elims)
          | Some (fused, None) =>
              let '(tail', elims) := go il (s1 :: s2 :: pfx0) ctx f32c0 tail in
              (fused :: tail', elims)
          | None =>
              let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32c0 ctx_rest s1 in
              let '(rest', e2) := go il (s1 :: pfx0) ctx (f32_sbufs_after_stmt s1 f32c0) rest in
              (s1' :: rest', e1 ++ e2)
          end
      end) by reflexivity.
    assert (Haux_s : local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il pfx0 ctx f32c0 (s1 :: rest) =
      let ctx_rest := (if il then pfx0 else []) ++ rest ++ ctx in
      match rest with
      | [] => let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32c0 ctx_rest s1 in ([s1'], e1)
      | s2 :: tail =>
          let ctx_tail := (if il then pfx0 else []) ++ tail ++ ctx in
          match try_fuse_pair_f32 pol allow_trn allow_exp_scale f32c0 ctx_tail s1 s2 with
          | Some (fused, Some tmp) =>
              let '(tail', elims) :=
                local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: s2 :: pfx0) ctx f32c0 tail in
              (fused :: tail', tmp :: elims)
          | Some (fused, None) =>
              let '(tail', elims) :=
                local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: s2 :: pfx0) ctx f32c0 tail in
              (fused :: tail', elims)
          | None =>
              let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32c0 ctx_rest s1 in
              let '(rest', e2) :=
                local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: pfx0) ctx (f32_sbufs_after_stmt s1 f32c0) rest in
              (s1' :: rest', e1 ++ e2)
          end
      end) by reflexivity.
    rewrite Hgo_s, Haux_s. clear Hgo_s Haux_s.
    cbn in Hle.
    rewrite (IH rest (s1 :: pfx0) (f32_sbufs_after_stmt s1 f32c0) ltac:(lia)).
    destruct rest as [|s2 tail]; [reflexivity|].
    rewrite (IH tail (s1 :: s2 :: pfx0) f32c0 ltac:(cbn in Hle; lia)). reflexivity. }
  apply (Hlen (length xs) xs pfx f32s). lia.
Qed.

Local Lemma local_isa_fusion_stmts_aux_cons2 :
  forall pol allow_trn allow_exp_scale il pfx ctx f32s s1 s2 tail,
    local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il pfx ctx f32s (s1 :: s2 :: tail) =
    let ctx_rest := (if il then pfx else []) ++ (s2 :: tail) ++ ctx in
    let ctx_tail := (if il then pfx else []) ++ tail ++ ctx in
    match try_fuse_pair_f32 pol allow_trn allow_exp_scale f32s ctx_tail s1 s2 with
    | Some (fused, Some tmp) =>
        let '(tail', elims) :=
          local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: s2 :: pfx) ctx f32s tail in
        (fused :: tail', tmp :: elims)
    | Some (fused, None) =>
        let '(tail', elims) :=
          local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: s2 :: pfx) ctx f32s tail in
        (fused :: tail', elims)
    | None =>
        let '(s1', e1) := local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32s ctx_rest s1 in
        let '(rest', e2) :=
          local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail) in
        (s1' :: rest', e1 ++ e2)
    end.
Proof. reflexivity. Qed.

(** *** 5.4 Disjointness of Eliminated SBUF Temporaries from Context *)

Local Lemma try_fuse_pair_f32_no_alloc : forall pol allow_trn allow_exp_scale f32s ctx s1 s2 res,
  try_fuse_pair_f32 pol allow_trn allow_exp_scale f32s ctx s1 s2 = Some res ->
  forall nm, tile_stmt_allocs_non_f32 nm s1 = false /\ tile_stmt_allocs_non_f32 nm s2 = false.
Proof.
  intros pol allow_trn allow_exp_scale f32s ctx s1 s2 res H nm.
  destruct s1; cbn in H; try discriminate.
  - destruct dst as [[|tid tmp| |] [|]]; try discriminate.
    destruct scale_opt; try discriminate. destruct use_se; try discriminate.
    destruct s2; try discriminate; split; reflexivity.
  - destruct dst as [[|tid tmp| |] [|]]; try discriminate.
    destruct op0; try discriminate. destruct op1_opt; try discriminate.
    destruct s2; try discriminate; split; reflexivity.
  - destruct dst as [[|tid tmp| |] [|]]; try discriminate.
    destruct uop; try discriminate.
    + destruct dims_opt as [[p f]|]; try discriminate.
      destruct s2; try discriminate; split; reflexivity.
    + destruct src as [[|sid src_nm| |] [|]]; try discriminate.
      destruct use_se; try discriminate. destruct dims_opt; try discriminate.
      destruct s2; try discriminate; split; reflexivity.
Qed.

Local Lemma try_fuse_pair_f32_elim_disjoint : forall pol allow_trn allow_exp_scale f32s ctx s1 s2 fused tmp,
  try_fuse_pair_f32 pol allow_trn allow_exp_scale f32s ctx s1 s2 = Some (fused, Some tmp) ->
  tile_stmts_mentions_sbuf tmp ctx = false.
Proof.
  intros pol allow_trn allow_exp_scale f32s ctx s1 s2 fused tmp H.
  destruct s1; cbn in H; try discriminate.
  - (* TsAccumDrain *)
    destruct dst as [[|tid tmp0| |] [|]]; try discriminate.
    destruct scale_opt; try discriminate. destruct use_se; try discriminate.
    destruct s2; try discriminate.
    destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
    destruct op0; try discriminate. destruct op1_opt; try discriminate.
    destruct dims_opt as [[m' n']|]; try discriminate.
    match goal with
    | H : (if ?b then _ else _) = Some _ |- _ =>
        destruct b eqn:Hb; [|discriminate]; injection H as _ <-;
        repeat rewrite Bool.andb_true_iff in Hb;
        destruct Hb as [_ Hnd]; apply Bool.negb_true_iff in Hnd; exact Hnd
    end.
  - (* TsElemScalar *)
    destruct dst as [[|tid tmp0| |] [|]]; try discriminate.
    destruct op0; try discriminate. destruct op1_opt; try discriminate.
    destruct s2; try discriminate.
    destruct src0 as [[|tid' tmp'| |] [|]]; try discriminate.
    destruct lop; try discriminate. destruct scale_opt; try discriminate.
    match goal with
    | H : (if ?b then _ else _) = Some _ |- _ =>
        destruct b; [|discriminate]
    end.
    destruct (tile_ref_is_unsliced_sbuf_eqb tmp0 dst); [discriminate|].
    match goal with
    | H : (if ?b then _ else _) = Some _ |- _ =>
        destruct b eqn:Hb; [|discriminate]; injection H as _ <-;
        repeat rewrite Bool.andb_true_iff in Hb;
        destruct Hb as [_ Hnd]; apply Bool.negb_true_iff in Hnd; exact Hnd
    end.
  - (* TsElemUnaryExact *)
    destruct dst as [[|tid tmp0| |] [|]]; try discriminate.
    destruct uop; try discriminate.
    + (* TileUnarySquare -> Rule (c), returns None *)
      destruct dims_opt as [[p f]|]; try discriminate.
      destruct s2; try discriminate.
      destruct src0 as [[|tid' tmp'| |] [|]]; try discriminate.
      destruct axis as [|[|]]; try discriminate.
      match goal with
      | H : (if ?b then _ else _) = Some _ |- _ =>
          destruct b; discriminate
      end.
    + (* TileUnaryCopy -> Rule (d1/d2/d3) *)
      destruct src as [[|sid src_nm| |] [|]]; try discriminate.
      destruct use_se; try discriminate. destruct dims_opt; try discriminate.
      destruct s2; try discriminate.
      * destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
        match goal with
        | H : (if ?b then _ else _) = Some _ |- _ =>
            destruct b eqn:Hb; [|discriminate]; injection H as _ <-;
            repeat rewrite Bool.andb_true_iff in Hb;
            destruct Hb as [_ Hnd]; apply Bool.negb_true_iff in Hnd; exact Hnd
        end.
      * destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
        match goal with
        | H : (if ?b then _ else _) = Some _ |- _ =>
            destruct b eqn:Hb; [|discriminate]; injection H as _ <-;
            repeat rewrite Bool.andb_true_iff in Hb;
            destruct Hb as [_ Hnd]; apply Bool.negb_true_iff in Hnd; exact Hnd
        end.
      * destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
        match goal with
        | H : (if ?b then _ else _) = Some _ |- _ =>
            destruct b eqn:Hb; [|discriminate]; injection H as _ <-;
            repeat rewrite Bool.andb_true_iff in Hb;
            destruct Hb as [_ Hnd]; apply Bool.negb_true_iff in Hnd; exact Hnd
        end.
Qed.

Local Lemma local_isa_fusion_stmt_elims_disjoint :
  forall pol allow_trn allow_exp_scale st il f32s ctx nm,
    In nm (snd (local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32s ctx st)) ->
    tile_stmts_mentions_sbuf nm ctx = false.
Proof.
  intros pol allow_trn allow_exp_scale st.
  assert (Hlist : forall xs,
            (forall s, In s xs -> forall il f32s ctx nm,
               In nm (snd (local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32s ctx s)) ->
               tile_stmts_mentions_sbuf nm ctx = false) ->
            forall il pfx ctx f32s nm,
              In nm (snd (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il pfx ctx f32s xs)) ->
              tile_stmts_mentions_sbuf nm ((if il then pfx else []) ++ ctx) = false).
  { intro xs.
    assert (Hlen : forall n xs0,
              (length xs0 <= n)%nat ->
              (forall s, In s xs0 -> forall il f32s ctx nm,
                 In nm (snd (local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32s ctx s)) ->
                 tile_stmts_mentions_sbuf nm ctx = false) ->
              forall il pfx ctx f32s nm,
                In nm (snd (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il pfx ctx f32s xs0)) ->
                tile_stmts_mentions_sbuf nm ((if il then pfx else []) ++ ctx) = false).
    { induction n as [|n IH]; intros [|s1 [|s2 tail]] Hle Hall il pfx ctx f32s nm Hin;
        [cbn in Hin; contradiction | cbn in Hle; lia | cbn in Hle; lia | cbn in Hin; contradiction | |].
      - cbn in Hle, Hin.
        destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32s _ s1) as [s1' e1] eqn:Es1.
        cbn in Hin.
        assert (H1 : tile_stmts_mentions_sbuf nm ((if il then pfx else []) ++ ctx) = false).
        { apply (Hall s1 (or_introl eq_refl) il f32s _ nm). rewrite Es1. exact Hin. }
        exact H1.
      - cbn in Hle. rewrite local_isa_fusion_stmts_aux_cons2 in Hin. cbv zeta in Hin.
        destruct (try_fuse_pair_f32 pol allow_trn allow_exp_scale f32s ((if il then pfx else []) ++ tail ++ ctx) s1 s2)
          as [[fused [tmp|]]|] eqn:Ef.
        + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: s2 :: pfx) ctx f32s tail)
            as [tail' elims] eqn:Et.
          cbn in Hin. destruct Hin as [<- | Hin'].
          * apply try_fuse_pair_f32_elim_disjoint in Ef.
            rewrite !tile_stmts_mentions_sbuf_app in Ef. rewrite !tile_stmts_mentions_sbuf_app.
            repeat rewrite Bool.orb_false_iff in Ef. repeat rewrite Bool.orb_false_iff. tauto.
          * assert (Ht : tile_stmts_mentions_sbuf nm ((if il then s1 :: s2 :: pfx else []) ++ ctx) = false).
            { apply (IH tail ltac:(lia) (fun x Hx => Hall x (or_intror (or_intror Hx))) il (s1 :: s2 :: pfx) ctx f32s nm).
              rewrite Et. exact Hin'. }
            destruct il; cbn in Ht |- *; [|exact Ht].
            repeat rewrite Bool.orb_false_iff in Ht.
            destruct Ht as [_ [_ Hrest]]. exact Hrest.
        + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: s2 :: pfx) ctx f32s tail)
            as [tail' elims] eqn:Et.
          cbn in Hin.
          assert (Ht : tile_stmts_mentions_sbuf nm ((if il then s1 :: s2 :: pfx else []) ++ ctx) = false).
          { apply (IH tail ltac:(lia) (fun x Hx => Hall x (or_intror (or_intror Hx))) il (s1 :: s2 :: pfx) ctx f32s nm).
            rewrite Et. exact Hin. }
          destruct il; cbn in Ht |- *; [|exact Ht].
          repeat rewrite Bool.orb_false_iff in Ht.
          destruct Ht as [_ [_ Hrest]]. exact Hrest.
        + destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32s _ s1) as [s1' e1] eqn:Es1.
          destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail))
            as [rest' e2] eqn:Er.
          cbn in Hin. apply in_app_iff in Hin as [Hin1 | Hin2].
          * assert (H1 : tile_stmts_mentions_sbuf nm ((if il then pfx else []) ++ (s2 :: tail) ++ ctx) = false).
            { apply (Hall s1 (or_introl eq_refl) il f32s _ nm). rewrite Es1. exact Hin1. }
            rewrite !tile_stmts_mentions_sbuf_app in H1. rewrite !tile_stmts_mentions_sbuf_app.
            repeat rewrite Bool.orb_false_iff in H1. repeat rewrite Bool.orb_false_iff. tauto.
          * assert (H2 : tile_stmts_mentions_sbuf nm ((if il then s1 :: pfx else []) ++ ctx) = false).
            { apply (IH (s2 :: tail) ltac:(cbn; lia) (fun x Hx => Hall x (or_intror Hx)) il (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) nm).
              rewrite Er. exact Hin2. }
            destruct il; cbn in H2 |- *; [|exact H2].
            apply Bool.orb_false_iff in H2 as [_ Hrest]. exact Hrest. }
    exact (Hlen (length xs) xs (Nat.le_refl _)). }
  induction st as [st IH_st] using tile_stmt_ind_strong.
  destruct st; intros il f32s ctx nm Hin; cbn [local_isa_fusion_stmt] in Hin;
    try (cbn in Hin; contradiction).
  - rewrite local_isa_fusion_go_eq in Hin. cbv zeta in Hin.
    destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true [] ctx _ body) as [b' e] eqn:Eb.
    cbn in Hin.
    assert (Hres : tile_stmts_mentions_sbuf nm ([] ++ ctx) = false).
    { eapply (Hlist body (fun s Hs => IH_st s (tile_stmt_size_in_for _ _ _ _ _ _ s Hs)) true [] ctx _ nm).
      rewrite Eb. exact Hin. }
    exact Hres.
  - rewrite !local_isa_fusion_go_eq in Hin.
    destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il []
                (if il then else_b ++ ctx else ctx) f32s then_b) as [tb' et] eqn:Et.
    destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il []
                (if il then then_b ++ ctx else ctx) f32s else_b) as [eb' ee] eqn:Ee.
    cbn in Hin. apply in_app_iff in Hin as [Hint | Hine].
    + assert (Ht : tile_stmts_mentions_sbuf nm
                     ((if il then [] else []) ++ (if il then else_b ++ ctx else ctx)) = false).
      { apply (Hlist then_b (fun s Hs => IH_st s (tile_stmt_size_in_if_then _ _ _ s Hs)) il [] _ f32s nm).
        rewrite Et. exact Hint. }
      destruct il; cbn [app] in Ht; [|exact Ht].
      rewrite tile_stmts_mentions_sbuf_app in Ht.
      apply Bool.orb_false_iff in Ht as [_ Hc]. exact Hc.
    + assert (He : tile_stmts_mentions_sbuf nm
                     ((if il then [] else []) ++ (if il then then_b ++ ctx else ctx)) = false).
      { apply (Hlist else_b (fun s Hs => IH_st s (tile_stmt_size_in_if_else _ _ _ s Hs)) il [] _ f32s nm).
        rewrite Ee. exact Hine. }
      destruct il; cbn [app] in He; [|exact He].
      rewrite tile_stmts_mentions_sbuf_app in He.
      apply Bool.orb_false_iff in He as [_ Hc]. exact Hc.
Qed.

Local Lemma local_isa_fusion_stmts_elims_disjoint :
  forall pol allow_trn allow_exp_scale il pfx ctx f32s xs nm,
    In nm (snd (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il pfx ctx f32s xs)) ->
    tile_stmts_mentions_sbuf nm ((if il then pfx else []) ++ ctx) = false.
Proof.
  intros pol allow_trn allow_exp_scale il pfx ctx f32s xs.
  assert (Hlen : forall n xs0 pfx0 f32c0,
            (length xs0 <= n)%nat ->
            forall nm,
              In nm (snd (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il pfx0 ctx f32c0 xs0)) ->
              tile_stmts_mentions_sbuf nm ((if il then pfx0 else []) ++ ctx) = false).
  { induction n as [|n IH]; intros [|s1 [|s2 tail]] pfx0 f32c0 Hle nm Hin;
      [cbn in Hin; contradiction | cbn in Hle; lia | cbn in Hle; lia | cbn in Hin; contradiction | |].
    - cbn in Hle, Hin.
      destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32c0 _ s1) as [s1' e1] eqn:Es1.
      cbn in Hin.
      pose proof (local_isa_fusion_stmt_elims_disjoint pol allow_trn allow_exp_scale s1 il f32c0 ((if il then pfx0 else []) ++ ctx) nm) as H1.
      rewrite Es1 in H1. specialize (H1 Hin). exact H1.
    - cbn in Hle. rewrite local_isa_fusion_stmts_aux_cons2 in Hin. cbv zeta in Hin.
      destruct (try_fuse_pair_f32 pol allow_trn allow_exp_scale f32c0 ((if il then pfx0 else []) ++ tail ++ ctx) s1 s2)
        as [[fused [tmp|]]|] eqn:Ef.
      + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: s2 :: pfx0) ctx f32c0 tail)
          as [tail' elims] eqn:Et.
        cbn in Hin. destruct Hin as [<- | Hin'].
        * apply try_fuse_pair_f32_elim_disjoint in Ef.
          rewrite !tile_stmts_mentions_sbuf_app in Ef. rewrite !tile_stmts_mentions_sbuf_app.
          repeat rewrite Bool.orb_false_iff in Ef. repeat rewrite Bool.orb_false_iff. tauto.
        * specialize (IH tail (s1 :: s2 :: pfx0) f32c0 ltac:(lia) nm).
          rewrite Et in IH. specialize (IH Hin').
          destruct il; cbn in IH |- *; [|exact IH].
          repeat rewrite Bool.orb_false_iff in IH.
          destruct IH as [_ [_ Hrest]]. exact Hrest.
      + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: s2 :: pfx0) ctx f32c0 tail)
          as [tail' elims] eqn:Et.
        cbn in Hin.
        specialize (IH tail (s1 :: s2 :: pfx0) f32c0 ltac:(lia) nm).
        rewrite Et in IH. specialize (IH Hin).
        destruct il; cbn in IH |- *; [|exact IH].
        repeat rewrite Bool.orb_false_iff in IH.
        destruct IH as [_ [_ Hrest]]. exact Hrest.
      + destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32c0 _ s1) as [s1' e1] eqn:Es1.
        destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale il (s1 :: pfx0) ctx (f32_sbufs_after_stmt s1 f32c0) (s2 :: tail))
          as [rest' e2] eqn:Er.
        cbn in Hin. apply in_app_iff in Hin as [Hin1 | Hin2].
        * pose proof (local_isa_fusion_stmt_elims_disjoint pol allow_trn allow_exp_scale s1 il f32c0 ((if il then pfx0 else []) ++ (s2 :: tail) ++ ctx) nm) as H1.
          rewrite Es1 in H1. specialize (H1 Hin1).
          rewrite !tile_stmts_mentions_sbuf_app in H1. rewrite !tile_stmts_mentions_sbuf_app.
          repeat rewrite Bool.orb_false_iff in H1. repeat rewrite Bool.orb_false_iff. tauto.
        * specialize (IH (s2 :: tail) (s1 :: pfx0) (f32_sbufs_after_stmt s1 f32c0) ltac:(cbn; lia) nm).
          rewrite Er in IH. specialize (IH Hin2).
          destruct il; cbn in IH |- *; [|exact IH].
          apply Bool.orb_false_iff in IH as [_ Hrest]. exact Hrest. }
  exact (Hlen (length xs) xs pfx f32s (Nat.le_refl _)).
Qed.

(** *** 5.5 Soundness of Each of the 4 Local ISA Fusion Rules *)

Local Lemma eval_tile_scalar_const_row : forall hw st sc v,
  tile_scalar_is_constb sc = true ->
  eval_tile_scalar hw st sc = Some v ->
  eval_tile_scalar_row hw st sc = Some (fun _ => v).
Proof.
  intros hw st [z | m e | n d | r] v Hc Hev; cbn in Hc, Hev |- *; try discriminate;
    rewrite Hev; reflexivity.
Qed.

Local Lemma eval_tile_scalar_const_inv_st : forall hw st1 st2 sc,
  tile_scalar_is_constb sc = true ->
  eval_tile_scalar hw st1 sc = eval_tile_scalar hw st2 sc.
Proof.
  intros hw st1 st2 [z | m e | n d | r] Hc; cbn in Hc |- *; try discriminate; reflexivity.
Qed.

Local Lemma sbuf_set_agree_except_single : forall P tmp st g,
  ~ P tmp ->
  tile_state_agree_on_sbufs P st (sbuf_set st tmp g).
Proof.
  intros P tmp st g Hnp.
  repeat split; cbn; auto.
  intros nm r c HP. unfold grid_map_set.
  destruct (String.eqb_spec nm tmp) as [->|Hne]; [contradiction | reflexivity].
Qed.

(** Rule (a): Scaled PSUM drain fusion soundness (requires BOTH [tmp] and [dst]
    to have dtype [TileF32] so [drain_cast_val] is the identity on both sides). *)
Local Lemma fuse_scaled_drain_sound :
  forall hw P st_f st_o st_f' tid tid' tmp bank acc m n sc dst use_se_s,
    tile_scalar_is_constb sc = true ->
    tile_ref_mentions_sbuf tmp dst = false ->
    tes_sbuf_dt st_f tmp = TileF32 ->
    tes_sbuf_dt st_f (tile_ref_name dst) = TileF32 ->
    ~ P tmp ->
    (forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm) ->
    tile_state_agree_on_sbufs P st_f st_o ->
    eval_tile_stmt hw st_f (TsAccumDrain dst bank acc m n (Some sc) false) st_f' ->
    exists st_o',
      eval_tile_stmts hw st_o
        [TsAccumDrain (mk_tile_ref (TbrTile tid tmp) []) bank acc m n None false;
         TsElemScalar dst (mk_tile_ref (TbrTile tid' tmp) []) TileBinMul sc None use_se_s (Some (m, n))]
        st_o' /\
      tile_state_agree_on_sbufs P st_f' st_o'.
Proof.
  intros hw P st_f st_o st_f' tid tid' tmp bank acc m n sc dst use_se_s
         Hconst Hdst_no Hdt_tmp Hdt_dst Hnpt Hdst_cov Hag Hev.
  inversion Hev as [| | | | | | | | | | | | | | ? ? ? ? ? ? ? ? s_val g_out ? Hsc Hpw Hw | | | | | | | | | | | | | |]; subst.
  set (g_tmp := fun i j =>
                  if ((0 <=? i)%nat && (i <? 0 + m)%nat) &&
                     ((0 <=? j)%nat && (j <? 0 + n)%nat)
                  then tes_psum st_o acc (i - 0)%nat (j - 0)%nat
                  else tes_sbuf st_o tmp i j).
  set (st_o1 := sbuf_set st_o tmp g_tmp).
  assert (Hstep1 : eval_tile_stmt hw st_o
                     (TsAccumDrain (mk_tile_ref (TbrTile tid tmp) []) bank acc m n None false) st_o1).
  { eapply EvalAccumDrainNoScale with (g_out := tes_psum st_o acc); [|reflexivity].
    intros r c _ _. cbn [tile_ref_name tr_id].
    destruct Hag as [_ [_ [_ [_ [_ [Hdt _]]]]]].
    rewrite <- Hdt, Hdt_tmp. reflexivity. }
  assert (Hag1 : tile_state_agree_on_sbufs P st_f st_o1).
  { destruct Hag as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    repeat split; cbn; auto.
    intros nm r c HP. unfold grid_map_set.
    destruct (String.eqb_spec nm tmp) as [->|Hne]; [contradiction | apply H4; exact HP]. }
  assert (Hsc_o1 : eval_tile_scalar_row hw st_o1 sc = Some (fun _ => s_val)).
  { apply eval_tile_scalar_const_row; [exact Hconst|].
    rewrite (eval_tile_scalar_const_inv_st hw st_o1 st_f sc Hconst). exact Hsc. }
  assert (Hpw_o1 : grid_pointwise_ok (Some (m, n))
                     (fun r c => thw_bin_op hw TileBinMul (tes_sbuf st_o1 tmp r c) s_val) g_out).
  { intros r c Hrm Hcn. subst st_o1 g_tmp. cbn [tes_sbuf sbuf_set Nat.add].
    unfold grid_map_set. rewrite String.eqb_refl.
    replace (r <? m)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hrm).
    replace (c <? n)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hcn).
    cbn [andb Nat.leb]. rewrite !Nat.sub_0_r.
    destruct Hag as [_ [_ [_ [_ [Hps _]]]]].
    rewrite <- Hps.
    specialize (Hpw r c Hrm Hcn). rewrite Hdt_dst in Hpw.
    destruct (thw_bin_op hw TileBinMul (tes_psum st_f acc r c) s_val); cbn in Hpw; exact Hpw. }
  destruct (eval_ref_write_agree_sbufs P st_f st_o1 dst (Some (m, n)) g_out g_out st_f'
              Hdst_cov Hag1 (fun _ _ => eq_refl) Hw) as [st_o2 [Hw2 Hag2]].
  exists st_o2. split; [|exact Hag2].
  econstructor; [exact Hstep1|].
  econstructor; [|constructor].
  eapply EvalElemScalar1; [reflexivity | exact Hsc_o1 | | exact Hw2].
  intros r c Hrm Hcn. exact (Hpw_o1 r c Hrm Hcn).
Qed.

(** Rule (b) out-of-place: Fused [exp(x * sc)] soundness for const or SBUF per-row [sc]
    (bounded mode, [tmp] dead). *)
Local Lemma fuse_exp_scale_sound :
  forall hw P st_f st_o st_f' tid tid' tmp src dst sc dom ve use_se_s dims,
    tile_target_pass_hw_laws TilePolicyBounded hw ->
    tile_scalar_mentions_sbuf tmp sc = false ->
    tile_ref_mentions_sbuf tmp src = false ->
    tile_ref_mentions_sbuf tmp dst = false ->
    ~ P tmp ->
    (forall nm, tile_ref_mentions_sbuf nm src = true -> P nm) ->
    (forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm) ->
    (forall nm, tile_scalar_mentions_sbuf nm sc = true -> P nm) ->
    tile_state_agree_on_sbufs P st_f st_o ->
    eval_tile_stmt hw st_f (TsElemLut dst src TileLutExp (Some sc) dom ve dims) st_f' ->
    exists st_o',
      eval_tile_stmts hw st_o
        [TsElemScalar (mk_tile_ref (TbrTile tid tmp) []) src TileBinMul sc None use_se_s dims;
         TsElemLut dst (mk_tile_ref (TbrTile tid' tmp) []) TileLutExp None dom ve dims]
        st_o' /\
      tile_state_agree_on_sbufs P st_f' st_o'.
Proof.
  intros hw P st_f st_o st_f' tid tid' tmp src dst sc dom ve use_se_s dims
         [_ [_ [Hexp_law _]]] Hsc_no Hsrc_no Hdst_no Hnpt Hsrc_cov Hdst_cov Hsc_cov Hag Hev.
  inversion Hev as [| | | | | | | | | | | | | | | | | | | | | | | ? ? ? ? ? ? ? ? g_src sc_fn g_out ? Hr Hsc Hpw Hw | | | | |]; subst.
  cbn [eval_tile_scalar_row_opt] in Hsc.
  destruct (eval_tile_scalar_row hw st_f sc) as [s0|] eqn:Hs0_f; [|discriminate].
  injection Hsc as <-.
  destruct (eval_ref_read_agree_sbufs P st_f st_o src g_src Hsrc_cov Hag Hr) as [g_src_o [Hr_o Hg_src]].
  destruct (eval_tile_scalar_row_agree_sbufs hw P st_f st_o sc s0 Hsc_cov Hag Hs0_f) as [s0_o [Hs0_o Hfs0]].
  set (g_mid := fun r c =>
                  match thw_bin_op hw TileBinMul (g_src_o r c) (s0_o r) with
                  | Some y => y
                  | None => 0%Z
                  end).
  assert (Hpw_mid : grid_pointwise_ok dims (fun r c => thw_bin_op hw TileBinMul (g_src_o r c) (s0_o r)) g_mid).
  { destruct dims as [[p f]|]; cbn in Hpw |- *.
    - intros r c Hrp Hcf. specialize (Hpw r c Hrp Hcf).
      rewrite (Hexp_law eq_refl (s0 r) (g_src r c)) in Hpw.
      rewrite <- (Hg_src r c), <- (Hfs0 r). unfold g_mid. rewrite <- (Hg_src r c), <- (Hfs0 r).
      destruct (thw_bin_op hw TileBinMul (g_src r c) (s0 r)); [reflexivity | discriminate].
    - intros r c. specialize (Hpw r c).
      rewrite (Hexp_law eq_refl (s0 r) (g_src r c)) in Hpw.
      rewrite <- (Hg_src r c), <- (Hfs0 r). unfold g_mid. rewrite <- (Hg_src r c), <- (Hfs0 r).
      destruct (thw_bin_op hw TileBinMul (g_src r c) (s0 r)); [reflexivity | discriminate]. }
  destruct (eval_ref_write st_o (mk_tile_ref (TbrTile tid tmp) []) dims g_mid) as [st_o1|] eqn:Hw1;
    [|unfold eval_ref_write in Hw1; cbn in Hw1; discriminate].
  assert (Hstep1 : eval_tile_stmt hw st_o
                     (TsElemScalar (mk_tile_ref (TbrTile tid tmp) []) src TileBinMul sc None use_se_s dims) st_o1)
    by (eapply EvalElemScalar1; eassumption).
  assert (Hst_o1_eq : st_o1 =
    sbuf_set st_o tmp
      (fun i j =>
         let in_r := (0 <=? i)%nat && match dims with Some (p, _) => (i <? 0 + p)%nat | None => true end in
         let in_c := (0 <=? j)%nat && match dims with Some (_, f) => (j <? 0 + f)%nat | None => true end in
         if in_r && in_c then g_mid (i - 0)%nat (j - 0)%nat else tes_sbuf st_o tmp i j)).
  { unfold eval_ref_write in Hw1. cbn in Hw1. destruct dims as [[p f]|]; injection Hw1 as <-; reflexivity. }
  assert (Hag1 : tile_state_agree_on_sbufs P st_f st_o1).
  { rewrite Hst_o1_eq.
    destruct Hag as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    repeat split; cbn; auto.
    intros nm r c HP. unfold grid_map_set.
    destruct (String.eqb_spec nm tmp) as [->|Hne]; [contradiction | apply H4; exact HP]. }
  destruct (eval_ref_read st_o1 (mk_tile_ref (TbrTile tid' tmp) [])) as [g_tmp|] eqn:Hr_tmp;
    [|unfold eval_ref_read in Hr_tmp; cbn in Hr_tmp; discriminate].
  assert (Hg_tmp_eq : match dims with
                      | Some (p, f) => forall r c, (r < p)%nat -> (c < f)%nat -> g_tmp r c = g_mid r c
                      | None => forall r c, g_tmp r c = g_mid r c
                      end).
  { unfold eval_ref_read in Hr_tmp. cbn in Hr_tmp. injection Hr_tmp as <-.
    rewrite Hst_o1_eq.
    destruct dims as [[p f]|].
    - intros r c Hrp Hcf. cbn [tes_sbuf sbuf_set Nat.add]. unfold grid_map_set. rewrite String.eqb_refl.
      replace (r <? p)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hrp).
      replace (c <? f)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hcf).
      cbn [andb Nat.leb]. rewrite !Nat.sub_0_r. reflexivity.
    - intros r c. cbn [tes_sbuf sbuf_set Nat.add]. unfold grid_map_set. rewrite String.eqb_refl.
      cbn [andb Nat.leb]. rewrite !Nat.sub_0_r. reflexivity. }
  assert (Hpw_lut : grid_pointwise_ok dims (fun r c => thw_lut_op hw TileLutExp None (g_tmp r c)) g_out).
  { destruct dims as [[p f]|]; cbn in Hpw, Hg_tmp_eq |- *.
    - intros r c Hrp Hcf. rewrite (Hg_tmp_eq r c Hrp Hcf).
      specialize (Hpw r c Hrp Hcf).
      rewrite (Hexp_law eq_refl (s0 r) (g_src r c)) in Hpw.
      unfold g_mid. rewrite <- (Hg_src r c), <- (Hfs0 r).
      destruct (thw_bin_op hw TileBinMul (g_src r c) (s0 r)); [exact Hpw | discriminate].
    - intros r c. rewrite (Hg_tmp_eq r c).
      specialize (Hpw r c).
      rewrite (Hexp_law eq_refl (s0 r) (g_src r c)) in Hpw.
      unfold g_mid. rewrite <- (Hg_src r c), <- (Hfs0 r).
      destruct (thw_bin_op hw TileBinMul (g_src r c) (s0 r)); [exact Hpw | discriminate]. }
  destruct (eval_ref_write_agree_sbufs P st_f st_o1 dst dims g_out g_out st_f'
              Hdst_cov Hag1 (fun _ _ => eq_refl) Hw) as [st_o2 [Hw2 Hag2]].
  exists st_o2. split; [|exact Hag2].
  econstructor; [exact Hstep1|].
  econstructor; [|constructor].
  eapply EvalElemLut; [exact Hr_tmp | reflexivity | exact Hpw_lut | exact Hw2].
Qed.

(** Rule (b) in-place: Fused [exp(x * sc)] soundness when [dst = tmp] (unsliced),
    for const or SBUF per-row [sc] (bounded mode, [opt_elim = None]). *)
Local Lemma fuse_exp_scale_inplace_sound :
  forall hw P st_f st_o st_f' tid tid' tid_d tmp src sc dom ve use_se_s dims,
    tile_target_pass_hw_laws TilePolicyBounded hw ->
    (forall nm, tile_ref_mentions_sbuf nm src = true -> P nm) ->
    (forall nm, tile_scalar_mentions_sbuf nm sc = true -> P nm) ->
    P tmp ->
    tile_state_agree_on_sbufs P st_f st_o ->
    eval_tile_stmt hw st_f
      (TsElemLut (mk_tile_ref (TbrTile tid_d tmp) []) src TileLutExp (Some sc) dom ve dims) st_f' ->
    exists st_o',
      eval_tile_stmts hw st_o
        [TsElemScalar (mk_tile_ref (TbrTile tid tmp) []) src TileBinMul sc None use_se_s dims;
         TsElemLut (mk_tile_ref (TbrTile tid_d tmp) []) (mk_tile_ref (TbrTile tid' tmp) []) TileLutExp None dom ve dims]
        st_o' /\
      tile_state_agree_on_sbufs P st_f' st_o'.
Proof.
  intros hw P st_f st_o st_f' tid tid' tid_d tmp src sc dom ve use_se_s dims
         [_ [_ [Hexp_law _]]] Hsrc_cov Hsc_cov Hpt Hag Hev.
  inversion Hev as [| | | | | | | | | | | | | | | | | | | | | | | ? ? ? ? ? ? ? ? g_src sc_fn g_out ? Hr Hsc Hpw Hw | | | | |]; subst.
  cbn [eval_tile_scalar_row_opt] in Hsc.
  destruct (eval_tile_scalar_row hw st_f sc) as [s0|] eqn:Hs0_f; [|discriminate].
  injection Hsc as <-.
  destruct (eval_ref_read_agree_sbufs P st_f st_o src g_src Hsrc_cov Hag Hr) as [g_src_o [Hr_o Hg_src]].
  destruct (eval_tile_scalar_row_agree_sbufs hw P st_f st_o sc s0 Hsc_cov Hag Hs0_f) as [s0_o [Hs0_o Hfs0]].
  set (g_mid := fun r c =>
                  match thw_bin_op hw TileBinMul (g_src_o r c) (s0_o r) with
                  | Some y => y
                  | None => 0%Z
                  end).
  assert (Hpw_mid : grid_pointwise_ok dims (fun r c => thw_bin_op hw TileBinMul (g_src_o r c) (s0_o r)) g_mid).
  { destruct dims as [[p f]|]; cbn in Hpw |- *.
    - intros r c Hrp Hcf. specialize (Hpw r c Hrp Hcf).
      rewrite (Hexp_law eq_refl (s0 r) (g_src r c)) in Hpw.
      rewrite <- (Hg_src r c), <- (Hfs0 r). unfold g_mid. rewrite <- (Hg_src r c), <- (Hfs0 r).
      destruct (thw_bin_op hw TileBinMul (g_src r c) (s0 r)); [reflexivity | discriminate].
    - intros r c. specialize (Hpw r c).
      rewrite (Hexp_law eq_refl (s0 r) (g_src r c)) in Hpw.
      rewrite <- (Hg_src r c), <- (Hfs0 r). unfold g_mid. rewrite <- (Hg_src r c), <- (Hfs0 r).
      destruct (thw_bin_op hw TileBinMul (g_src r c) (s0 r)); [reflexivity | discriminate]. }
  destruct (eval_ref_write st_o (mk_tile_ref (TbrTile tid tmp) []) dims g_mid) as [st_o1|] eqn:Hw1;
    [|unfold eval_ref_write in Hw1; cbn in Hw1; discriminate].
  assert (Hstep1 : eval_tile_stmt hw st_o
                     (TsElemScalar (mk_tile_ref (TbrTile tid tmp) []) src TileBinMul sc None use_se_s dims) st_o1)
    by (eapply EvalElemScalar1; eassumption).
  assert (Hst_o1_eq : st_o1 =
    sbuf_set st_o tmp
      (fun i j =>
         let in_r := (0 <=? i)%nat && match dims with Some (p, _) => (i <? 0 + p)%nat | None => true end in
         let in_c := (0 <=? j)%nat && match dims with Some (_, f) => (j <? 0 + f)%nat | None => true end in
         if in_r && in_c then g_mid (i - 0)%nat (j - 0)%nat else tes_sbuf st_o tmp i j)).
  { unfold eval_ref_write in Hw1. cbn in Hw1. destruct dims as [[p f]|]; injection Hw1 as <-; reflexivity. }
  destruct (eval_ref_read st_o1 (mk_tile_ref (TbrTile tid' tmp) [])) as [g_tmp|] eqn:Hr_tmp;
    [|unfold eval_ref_read in Hr_tmp; cbn in Hr_tmp; discriminate].
  assert (Hg_tmp_eq : match dims with
                      | Some (p, f) => forall r c, (r < p)%nat -> (c < f)%nat -> g_tmp r c = g_mid r c
                      | None => forall r c, g_tmp r c = g_mid r c
                      end).
  { unfold eval_ref_read in Hr_tmp. cbn in Hr_tmp. injection Hr_tmp as <-.
    rewrite Hst_o1_eq.
    destruct dims as [[p f]|].
    - intros r c Hrp Hcf. cbn [tes_sbuf sbuf_set Nat.add]. unfold grid_map_set. rewrite String.eqb_refl.
      replace (r <? p)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hrp).
      replace (c <? f)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hcf).
      cbn [andb Nat.leb]. rewrite !Nat.sub_0_r. reflexivity.
    - intros r c. cbn [tes_sbuf sbuf_set Nat.add]. unfold grid_map_set. rewrite String.eqb_refl.
      cbn [andb Nat.leb]. rewrite !Nat.sub_0_r. reflexivity. }
  assert (Hpw_lut : grid_pointwise_ok dims (fun r c => thw_lut_op hw TileLutExp None (g_tmp r c)) g_out).
  { destruct dims as [[p f]|]; cbn in Hpw, Hg_tmp_eq |- *.
    - intros r c Hrp Hcf. rewrite (Hg_tmp_eq r c Hrp Hcf).
      specialize (Hpw r c Hrp Hcf).
      rewrite (Hexp_law eq_refl (s0 r) (g_src r c)) in Hpw.
      unfold g_mid. rewrite <- (Hg_src r c), <- (Hfs0 r).
      destruct (thw_bin_op hw TileBinMul (g_src r c) (s0 r)); [exact Hpw | discriminate].
    - intros r c. rewrite (Hg_tmp_eq r c).
      specialize (Hpw r c).
      rewrite (Hexp_law eq_refl (s0 r) (g_src r c)) in Hpw.
      unfold g_mid. rewrite <- (Hg_src r c), <- (Hfs0 r).
      destruct (thw_bin_op hw TileBinMul (g_src r c) (s0 r)); [exact Hpw | discriminate]. }
  destruct (eval_ref_write st_o1 (mk_tile_ref (TbrTile tid_d tmp) []) dims g_out) as [st_o2|] eqn:Hw2;
    [|unfold eval_ref_write in Hw2; cbn in Hw2; discriminate].
  assert (Hst_f'_eq : st_f' =
    sbuf_set st_f tmp
      (fun i j =>
         let in_r := (0 <=? i)%nat && match dims with Some (p, _) => (i <? 0 + p)%nat | None => true end in
         let in_c := (0 <=? j)%nat && match dims with Some (_, f) => (j <? 0 + f)%nat | None => true end in
         if in_r && in_c then g_out (i - 0)%nat (j - 0)%nat else tes_sbuf st_f tmp i j)).
  { unfold eval_ref_write in Hw. cbn in Hw. destruct dims as [[p f]|]; injection Hw as <-; reflexivity. }
  assert (Hst_o2_eq : st_o2 =
    sbuf_set st_o1 tmp
      (fun i j =>
         let in_r := (0 <=? i)%nat && match dims with Some (p, _) => (i <? 0 + p)%nat | None => true end in
         let in_c := (0 <=? j)%nat && match dims with Some (_, f) => (j <? 0 + f)%nat | None => true end in
         if in_r && in_c then g_out (i - 0)%nat (j - 0)%nat else tes_sbuf st_o1 tmp i j)).
  { unfold eval_ref_write in Hw2. cbn in Hw2. destruct dims as [[p f]|]; injection Hw2 as <-; reflexivity. }
  exists st_o2. split.
  - econstructor; [exact Hstep1|].
    econstructor; [|constructor].
    eapply EvalElemLut; [exact Hr_tmp | reflexivity | exact Hpw_lut | exact Hw2].
  - rewrite Hst_f'_eq, Hst_o2_eq, Hst_o1_eq.
    destruct Hag as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    repeat split; cbn; auto.
    intros nm r c HP. unfold grid_map_set.
    destruct (String.eqb_spec nm tmp) as [->|Hne]; [|apply H4; exact HP].
    cbv beta zeta. rewrite String.eqb_refl. cbv beta zeta.
    match goal with
    | |- (if ?b then _ else _) = (if ?b then _ else _) =>
        destruct b; [reflexivity | apply H4; exact Hpt]
    end.
Qed.

(** Rule (c): Fused [square(x); row_reduce] -> [TsActReduce] soundness (bounded mode). *)
Local Lemma fuse_act_reduce_sound :
  forall hw P st_f st_o st_f' tid tid' tmp src red_dst rop use_se_u p f,
    tile_target_pass_hw_laws TilePolicyBounded hw ->
    (forall nm, tile_ref_mentions_sbuf nm src = true -> P nm) ->
    (forall nm, tile_ref_mentions_sbuf nm red_dst = true -> P nm) ->
    P tmp ->
    tile_state_agree_on_sbufs P st_f st_o ->
    eval_tile_stmt hw st_f
      (TsActReduce (mk_tile_ref (TbrTile tid tmp) []) src TactSquare None rop red_dst p f) st_f' ->
    exists st_o',
      eval_tile_stmts hw st_o
        [TsElemUnaryExact (mk_tile_ref (TbrTile tid tmp) []) src TileUnarySquare use_se_u (Some (p, f));
         TsRowReduce red_dst (mk_tile_ref (TbrTile tid' tmp) []) rop 1%nat p f]
        st_o' /\
      tile_state_agree_on_sbufs P st_f' st_o'.
Proof.
  intros hw P st_f st_o st_f' tid tid' tmp src red_dst rop use_se_u p f
         [_ [Hsq_law _]] Hsrc_cov Hred_cov Hpt Hag Hev.
  inversion Hev as [| | | | | | | | | | | | | | | | | | | | | | | | | ? ? ? ? ? ? ? ? ? g_src g_bias g_act g_red st_f1 ? Hr Hbias Hpw1 Hw1 Hpw2 Hw2 | | |]; subst.
  destruct g_bias; [contradiction|].
  destruct (eval_ref_read_agree_sbufs P st_f st_o src g_src Hsrc_cov Hag Hr) as [g_src_o [Hr_o Hg_src]].
  assert (Hpw_sq : grid_pointwise_ok (Some (p, f)) (fun r c => thw_uop hw TileUnarySquare (g_src_o r c)) g_act).
  { intros r c Hrp Hcf. rewrite <- (Hg_src r c), <- (Hsq_law eq_refl (g_src r c)).
    exact (Hpw1 r c Hrp Hcf). }
  assert (Htmp_cov : forall nm, tile_ref_mentions_sbuf nm (mk_tile_ref (TbrTile tid tmp) []) = true -> P nm).
  { intros nm Hnm. cbn in Hnm. apply String.eqb_eq in Hnm. subst. exact Hpt. }
  destruct (eval_ref_write_agree_sbufs P st_f st_o (mk_tile_ref (TbrTile tid tmp) [])
              (Some (p, f)) g_act g_act st_f1 Htmp_cov Hag (fun _ _ => eq_refl) Hw1)
    as [st_o1 [Hw1_o Hag1]].
  assert (Hst_o1_tmp : forall r c, (r < p)%nat -> (c < f)%nat -> tes_sbuf st_o1 tmp r c = g_act r c).
  { intros r c Hrp Hcf.
    unfold eval_ref_write in Hw1_o.
    cbn [eval_slices_all slices_2d_window slices_2d_window_strided tr_id tr_slices] in Hw1_o.
    injection Hw1_o as <-.
    cbn [tes_sbuf sbuf_set Nat.add Nat.leb]. unfold grid_map_set. rewrite String.eqb_refl.
    replace (r <? p)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hrp).
    replace (c <? f)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hcf).
    cbn [andb]. rewrite !Nat.sub_0_r. reflexivity. }
  assert (Hpw_red : grid_pointwise_ok (Some (p, 1%nat))
                      (fun r _ => eval_reduce_list (thw_red_step hw rop)
                                    (map (fun j => tes_sbuf st_o1 tmp r j) (seq 0 f))) g_red).
  { intros r c Hrp Hc1.
    replace (map (fun j => tes_sbuf st_o1 tmp r j) (seq 0 f))
       with (map (fun j => g_act r j) (seq 0 f)).
    - exact (Hpw2 r c Hrp Hc1).
    - apply map_ext_in. intros j Hj. apply in_seq in Hj. symmetry. apply Hst_o1_tmp; lia. }
  destruct (eval_ref_write_agree_sbufs P st_f1 st_o1 red_dst (Some (p, 1%nat))
              g_red g_red st_f' Hred_cov Hag1 (fun _ _ => eq_refl) Hw2)
    as [st_o2 [Hw2_o Hag2]].
  exists st_o2. split; [|exact Hag2].
  econstructor; [eapply EvalElemUnaryExact; eassumption|].
  econstructor; [|constructor].
  eapply EvalRowReduceAxis1; [reflexivity | exact Hpw_red | exact Hw2_o].
Qed.

(** Shared helper for Rule (d): running [TsElemUnaryExact tmp src TileUnaryCopy false None]
    from [st_o] yields [st_o1] agreeing with [st_f] on [P] and with
    [tes_sbuf st_o1 tmp r c = tes_sbuf st_f src_nm r c]. *)
Local Lemma copy_step_prepare :
  forall hw P st_f st_o tid sid tmp src_nm,
    (forall x, thw_uop hw TileUnaryCopy x = Some x) ->
    tmp <> src_nm ->
    ~ P tmp ->
    P src_nm ->
    tile_state_agree_on_sbufs P st_f st_o ->
    exists st_o1,
      eval_tile_stmt hw st_o
        (TsElemUnaryExact (mk_tile_ref (TbrTile tid tmp) [])
           (mk_tile_ref (TbrTile sid src_nm) []) TileUnaryCopy false None) st_o1 /\
      tile_state_agree_on_sbufs P st_f st_o1 /\
      (forall r c, tes_sbuf st_o1 tmp r c = tes_sbuf st_f src_nm r c).
Proof.
  intros hw P st_f st_o tid sid tmp src_nm Hcopy Hne Hnpt Hpsrc Hag.
  set (g_src := fun i j => tes_sbuf st_o src_nm i j).
  set (g_wr := fun i j => g_src (i - 0)%nat (j - 0)%nat).
  set (st_o1 := sbuf_set st_o tmp g_wr).
  exists st_o1. repeat split.
  - eapply EvalElemUnaryExact; [reflexivity | | reflexivity].
    intros r c. apply Hcopy.
  - destruct Hag as [Henv _]. exact Henv.
  - destruct Hag as [_ [Hpid _]]. exact Hpid.
  - destruct Hag as [_ [_ [Hhbm _]]]. exact Hhbm.
  - intros nm r c HP. cbn. unfold grid_map_set.
    destruct (String.eqb_spec nm tmp) as [->|Hneq]; [contradiction|].
    destruct Hag as [_ [_ [_ [Hsbuf _]]]]. apply Hsbuf. exact HP.
  - destruct Hag as [_ [_ [_ [_ [Hpsum _]]]]]. exact Hpsum.
  - destruct Hag as [_ [_ [_ [_ [_ [Hdt _]]]]]]. exact Hdt.
  - destruct Hag as [_ [_ [_ [_ [_ [_ Hstr]]]]]]. exact Hstr.
  - intros r c. cbn. unfold grid_map_set, g_wr, g_src.
    rewrite String.eqb_refl, !Nat.sub_0_r.
    destruct Hag as [_ [_ [_ [Hsbuf _]]]]. symmetry. apply Hsbuf. exact Hpsrc.
Qed.

(** Unified soundness lemma for [try_fuse_pair_f32]. *)
Local Lemma try_fuse_pair_f32_sound :
  forall hw pol allow_trn allow_exp_scale f32s ctx P s1 s2 fused opt_elim st_f st_o st_f',
    tile_target_pass_hw_laws pol hw ->
    try_fuse_pair_f32 pol allow_trn allow_exp_scale f32s ctx s1 s2 = Some (fused, opt_elim) ->
    f32_sbufs_ok f32s st_f ->
    (match opt_elim with Some tmp => ~ P tmp | None => True end) ->
    (forall nm,
       (tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmt_mentions_sbuf nm s2 = true) ->
       (match opt_elim with Some tmp => nm <> tmp | None => True end) ->
       P nm) ->
    tile_state_agree_on_sbufs P st_f st_o ->
    eval_tile_stmt hw st_f fused st_f' ->
    exists st_o',
      eval_tile_stmts hw st_o [s1; s2] st_o' /\
      tile_state_agree_on_sbufs P st_f' st_o'.
Proof.
  intros hw pol allow_trn allow_exp_scale f32s ctx P s1 s2 fused opt_elim st_f st_o st_f'
         Hlaws Hf Hf32 Helim Hcov Hag Hev.
  destruct s1; cbn in Hf; try discriminate.
  - (* Rule (a): TsAccumDrain + TsElemScalar *)
    destruct dst as [[|tid tmp| |] [|]]; try discriminate.
    destruct scale_opt; try discriminate. destruct use_se; try discriminate.
    destruct s2; try discriminate.
    destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
    destruct op0; try discriminate. destruct op1_opt; try discriminate.
    destruct dims_opt as [[m' n']|]; try discriminate.
    match goal with
    | Hf : (if ?b then _ else _) = Some _ |- _ =>
        destruct b eqn:Hb; [|discriminate]; injection Hf as <- <-
    end.
    repeat rewrite Bool.andb_true_iff in Hb.
    destruct Hb as [[[[[[[[_ Htmp] Hm] Hn] Hf_tmp] Hf_dst] Hconst] Hndst] _].
    apply String.eqb_eq in Htmp. apply Nat.eqb_eq in Hm, Hn.
    apply f32_mem_in in Hf_tmp, Hf_dst.
    apply Bool.negb_true_iff in Hndst. subst tmp' m' n'.
    eapply fuse_scaled_drain_sound;
      try eassumption;
      try (apply Hf32; assumption).
    intros nm Hnm. apply Hcov.
    + right. cbn. rewrite Hnm. reflexivity.
    + intro Heq. subst nm. congruence.
  - (* Rule (b): TsElemScalar + TsElemLut *)
    destruct dst as [[|tid tmp| |] [|]]; try discriminate.
    destruct op0; try discriminate. destruct op1_opt; try discriminate.
    destruct s2; try discriminate.
    destruct src0 as [[|tid' tmp'| |] [|]]; try discriminate.
    destruct lop; try discriminate. destruct scale_opt; try discriminate.
    match goal with
    | Hf : (if ?b then _ else _) = Some _ |- _ =>
        destruct b eqn:Hb0; [|discriminate]
    end.
    repeat rewrite Bool.andb_true_iff in Hb0.
    destruct Hb0 as [[[[[_ _] Hpol] Htmp] Hdims] Hnsc].
    destruct pol; [discriminate|].
    apply String.eqb_eq in Htmp. apply opt_dims_eqb_eq in Hdims.
    apply Bool.negb_true_iff in Hnsc. subst tmp' dims_opt0.
    destruct (tile_ref_is_unsliced_sbuf_eqb tmp dst) eqn:Hinp.
    + (* In-place: dst = unsliced tmp *)
      injection Hf as <- <-.
      destruct dst as [[|tid_d tmp_d| |] [|]]; cbn in Hinp; try discriminate.
      apply String.eqb_eq in Hinp. subst tmp_d.
      eapply fuse_exp_scale_inplace_sound; try eassumption.
      * intros nm Hnm. apply Hcov; [left; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity | exact I].
      * intros nm Hnm. apply Hcov; [left; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity | exact I].
      * apply Hcov; [left; cbn; rewrite String.eqb_refl; reflexivity | exact I].
    + (* Out-of-place: tmp dead *)
      match goal with
      | Hf : (if ?b then _ else _) = Some _ |- _ =>
          destruct b eqn:Hb1; [|discriminate]; injection Hf as <- <-
      end.
      repeat rewrite Bool.andb_true_iff in Hb1.
      destruct Hb1 as [[[Hnsrc Hndst] _] _].
      apply Bool.negb_true_iff in Hnsrc, Hndst.
      eapply fuse_exp_scale_sound; try eassumption.
      * intros nm Hnm. apply Hcov.
        -- left. cbn. rewrite Hnm, Bool.orb_true_r. reflexivity.
        -- intro Heq. subst nm. congruence.
      * intros nm Hnm. apply Hcov.
        -- right. cbn. rewrite Hnm. reflexivity.
        -- intro Heq. subst nm. congruence.
      * intros nm Hnm. apply Hcov.
        -- left. cbn. rewrite Hnm, Bool.orb_true_r. reflexivity.
        -- intro Heq. subst nm. congruence.
  - (* TsElemUnaryExact: Rule (c) or Rule (d1/d2/d3) *)
    destruct dst as [[|tid tmp| |] [|]]; try discriminate.
    destruct uop; try discriminate.
    + (* Rule (c): Square -> RowReduce *)
      destruct dims_opt as [[p f]|]; try discriminate.
      destruct s2; try discriminate.
      destruct src0 as [[|tid' tmp'| |] [|]]; try discriminate.
      destruct axis as [|[|]]; try discriminate.
      match goal with
      | Hf : (if ?b then _ else _) = Some _ |- _ =>
          destruct b eqn:Hb; [|discriminate]; injection Hf as <- <-
      end.
      repeat rewrite Bool.andb_true_iff in Hb.
      destruct Hb as [[[[[_ Hpol] Htmp] Hp] Hf'] _].
      destruct pol; [discriminate|].
      apply String.eqb_eq in Htmp. apply Nat.eqb_eq in Hp, Hf'. subst tmp' p0 f0.
      eapply fuse_act_reduce_sound; try eassumption.
      * intros nm Hnm. apply Hcov; [left; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity | exact I].
      * intros nm Hnm. apply Hcov; [right; cbn; rewrite Hnm; reflexivity | exact I].
      * apply Hcov; [left; cbn; rewrite String.eqb_refl; reflexivity | exact I].
    + (* Rule (d1/d2/d3): Copy -> HbmStore / ElemScalar / ElemUnaryExact *)
      destruct src as [[|sid src_nm| |] [|]]; try discriminate.
      destruct use_se; try discriminate. destruct dims_opt; try discriminate.
      destruct s2; try discriminate.
      * (* Rule (d1): Copy -> HbmStore *)
        destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
        match goal with
        | Hf : (if ?b then _ else _) = Some _ |- _ =>
            destruct b eqn:Hb; [|discriminate]; injection Hf as <- <-
        end.
        repeat rewrite Bool.andb_true_iff in Hb.
        destruct Hb as [[[Htmp Hne] Hndst] _].
        apply String.eqb_eq in Htmp. apply Bool.negb_true_iff in Hne, Hndst.
        apply String.eqb_neq in Hne. subst tmp'.
        assert (Hpsrc : P src_nm).
        { apply Hcov; [left; cbn; rewrite String.eqb_refl, Bool.orb_true_r; reflexivity | congruence]. }
        assert (Hdst_cov : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm).
        { intros nm Hnm. apply Hcov; [right; cbn; rewrite Hnm; reflexivity | intro Heq; subst; congruence]. }
        destruct Hlaws as [Hcopy _].
        destruct (copy_step_prepare hw P st_f st_o tid sid tmp src_nm Hcopy Hne Helim Hpsrc Hag)
          as [st_o1 [Hstep1 [Hag1 Htmp_eq]]].
        inversion Hev as [| | | | | | | | | | | ? ? ? ? ? g_src ? Hr Hw | | | | | | | | | | | | | | | | |]; subst.
        cbn in Hr. injection Hr as <-.
        destruct (eval_ref_write_agree_sbufs P st_f st_o1 dst (Some (p_len, Nat.max 1%nat f_len))
                    (fun i j => tes_sbuf st_f src_nm i j)
                    (fun i j => tes_sbuf st_o1 tmp i j) st_f'
                    Hdst_cov Hag1 (fun i j => eq_sym (Htmp_eq i j)) Hw)
          as [st_o2 [Hw2 Hag2]].
        exists st_o2. split; [|exact Hag2].
        econstructor; [exact Hstep1 | econstructor; [eapply EvalHbmStore; [reflexivity | exact Hw2] | constructor]].
      * (* Rule (d2): Copy -> ElemScalar *)
        destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
        match goal with
        | Hf : (if ?b then _ else _) = Some _ |- _ =>
            destruct b eqn:Hb; [|discriminate]; injection Hf as <- <-
        end.
        repeat rewrite Bool.andb_true_iff in Hb.
        destruct Hb as [[[[[Htmp Hne] Hndst] Hnc0] Hnop1] _].
        apply String.eqb_eq in Htmp. apply Bool.negb_true_iff in Hne, Hndst, Hnc0, Hnop1.
        apply String.eqb_neq in Hne. subst tmp'.
        assert (Hpsrc : P src_nm).
        { apply Hcov; [left; cbn; rewrite String.eqb_refl, Bool.orb_true_r; reflexivity | congruence]. }
        assert (Hdst_cov : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm).
        { intros nm Hnm. apply Hcov; [right; cbn; rewrite Hnm; reflexivity | intro Heq; subst; congruence]. }
        assert (Hc0_cov : forall nm, tile_scalar_mentions_sbuf nm c0 = true -> P nm).
        { intros nm Hnm. apply Hcov; [right; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity | intro Heq; subst; congruence]. }
        destruct Hlaws as [Hcopy _].
        destruct (copy_step_prepare hw P st_f st_o tid sid tmp src_nm Hcopy Hne Helim Hpsrc Hag)
          as [st_o1 [Hstep1 [Hag1 Htmp_eq]]].
        inversion Hev as [| | | | | | | | | | | | | | | | | | | | ? ? ? ? ? ? ? g_src s0 g_out ? Hr Hs0 Hpw Hw
                         | ? ? ? ? ? op1 c1 ? ? g_src s0 s1 g_out ? Hr Hs0 Hs1 Hpw Hw | | | | | | |]; subst.
        -- cbn in Hr. injection Hr as <-.
           destruct (eval_tile_scalar_row_agree_sbufs hw P st_f st_o1 c0 s0 Hc0_cov Hag1 Hs0) as [s0' [Hs0' Hfs0]].
           assert (Hpw2 : grid_pointwise_ok dims_opt
                            (fun r c => thw_bin_op hw op0 (tes_sbuf st_o1 tmp r c) (s0' r)) g_out).
           { destruct dims_opt as [[p f]|]; cbn in Hpw |- *; intros r c;
               rewrite Htmp_eq, <- Hfs0; apply Hpw. }
           destruct (eval_ref_write_agree_sbufs P st_f st_o1 dst dims_opt g_out g_out st_f'
                       Hdst_cov Hag1 (fun _ _ => eq_refl) Hw) as [st_o2 [Hw2 Hag2]].
           exists st_o2. split; [|exact Hag2].
           econstructor; [exact Hstep1 | econstructor; [eapply EvalElemScalar1; [reflexivity | exact Hs0' | exact Hpw2 | exact Hw2] | constructor]].
        -- cbn in Hr. injection Hr as <-.
           assert (Hc1_cov : forall nm, tile_scalar_mentions_sbuf nm c1 = true -> P nm).
           { intros nm Hnm. apply Hcov; [right; cbn; rewrite Hnm, Bool.orb_true_r; reflexivity | intro Heq; subst; cbn in Hnop1; congruence]. }
           destruct (eval_tile_scalar_row_agree_sbufs hw P st_f st_o1 c0 s0 Hc0_cov Hag1 Hs0) as [s0' [Hs0' Hfs0]].
           destruct (eval_tile_scalar_row_agree_sbufs hw P st_f st_o1 c1 s1 Hc1_cov Hag1 Hs1) as [s1' [Hs1' Hfs1]].
           assert (Hpw2 : grid_pointwise_ok dims_opt
                            (fun r c => match thw_bin_op hw op0 (tes_sbuf st_o1 tmp r c) (s0' r) with
                                        | Some mid => thw_bin_op hw op1 mid (s1' r) | None => None end) g_out).
           { destruct dims_opt as [[p f]|]; cbn in Hpw |- *; intros r c;
               rewrite Htmp_eq, <- Hfs0, <- Hfs1; apply Hpw. }
           destruct (eval_ref_write_agree_sbufs P st_f st_o1 dst dims_opt g_out g_out st_f'
                       Hdst_cov Hag1 (fun _ _ => eq_refl) Hw) as [st_o2 [Hw2 Hag2]].
           exists st_o2. split; [|exact Hag2].
           econstructor; [exact Hstep1 | econstructor; [eapply EvalElemScalar2; [reflexivity | exact Hs0' | exact Hs1' | exact Hpw2 | exact Hw2] | constructor]].
      * (* Rule (d3): Copy -> ElemUnaryExact *)
        destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
        match goal with
        | Hf : (if ?b then _ else _) = Some _ |- _ =>
            destruct b eqn:Hb; [|discriminate]; injection Hf as <- <-
        end.
        repeat rewrite Bool.andb_true_iff in Hb.
        destruct Hb as [[[Htmp Hne] Hndst] _].
        apply String.eqb_eq in Htmp. apply Bool.negb_true_iff in Hne, Hndst.
        apply String.eqb_neq in Hne. subst tmp'.
        assert (Hpsrc : P src_nm).
        { apply Hcov; [left; cbn; rewrite String.eqb_refl, Bool.orb_true_r; reflexivity | congruence]. }
        assert (Hdst_cov : forall nm, tile_ref_mentions_sbuf nm dst = true -> P nm).
        { intros nm Hnm. apply Hcov; [right; cbn; rewrite Hnm; reflexivity | intro Heq; subst; congruence]. }
        destruct Hlaws as [Hcopy _].
        destruct (copy_step_prepare hw P st_f st_o tid sid tmp src_nm Hcopy Hne Helim Hpsrc Hag)
          as [st_o1 [Hstep1 [Hag1 Htmp_eq]]].
        inversion Hev as [| | | | | | | | | | | | | | | | | | | | | | | | ? ? ? ? ? ? g_src g_out ? Hr Hpw Hw | | | |]; subst.
        cbn in Hr. injection Hr as <-.
        assert (Hpw2 : grid_pointwise_ok dims_opt (fun r c => thw_uop hw uop (tes_sbuf st_o1 tmp r c)) g_out).
        { destruct dims_opt as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite Htmp_eq; apply Hpw. }
        destruct (eval_ref_write_agree_sbufs P st_f st_o1 dst dims_opt g_out g_out st_f'
                    Hdst_cov Hag1 (fun _ _ => eq_refl) Hw) as [st_o2 [Hw2 Hag2]].
        exists st_o2. split; [|exact Hag2].
        econstructor; [exact Hstep1 | econstructor; [eapply EvalElemUnaryExact; [reflexivity | exact Hpw2 | exact Hw2] | constructor]].
Qed.

(** *** 5.6 Compositional Soundness & Policy Preservation of T5 *)

Local Lemma f32_sbufs_ok_agree : forall P f32s s1 s2,
  tile_state_agree_on_sbufs P s1 s2 ->
  f32_sbufs_ok f32s s1 ->
  f32_sbufs_ok f32s s2.
Proof.
  intros P f32s s1 s2 [_ [_ [_ [_ [_ [Hdt _]]]]]] Hok nm Hin.
  rewrite <- Hdt. exact (Hok nm Hin).
Qed.

Local Lemma eval_for_iter_preserve_agree_f32 :
  forall hw iv l s k rem body_f body_o P f32s st_f st_o st_f',
    (forall a_f a_o a_f',
       tile_state_agree_on_sbufs P a_f a_o ->
       f32_sbufs_ok f32s a_f ->
       eval_tile_stmts hw a_f body_f a_f' ->
       exists a_o', eval_tile_stmts hw a_o body_o a_o' /\
                    tile_state_agree_on_sbufs P a_f' a_o' /\
                    f32_sbufs_ok f32s a_f') ->
    tile_state_agree_on_sbufs P st_f st_o ->
    f32_sbufs_ok f32s st_f ->
    eval_tile_for_iter hw iv l s k rem body_f st_f st_f' ->
    exists st_o',
      eval_tile_for_iter hw iv l s k rem body_o st_o st_o' /\
      tile_state_agree_on_sbufs P st_f' st_o'.
Proof.
  intros hw iv l s k rem body_f body_o P f32s st_f st_o st_f' Hbody.
  revert k st_f st_o.
  induction rem as [|rem' IH]; intros k st_f st_o Hag Hf32 Hrun.
  - inversion Hrun; subst. exists st_o. split; [constructor | exact Hag].
  - inversion Hrun as [|? ? ? ? ? ? ? st_f1 ? Hb Hrest]; subst.
    destruct (Hbody (state_env_set st_f iv (l + Z.of_nat k * s)%Z)
                    (state_env_set st_o iv (l + Z.of_nat k * s)%Z) st_f1
                (state_env_set_agree_sbufs P st_f st_o iv _ Hag) Hf32 Hb)
      as [st_o1 [Hb_o [Hag1 Hf32_1]]].
    destruct (IH (S k) st_f1 st_o1 Hag1 Hf32_1 Hrest) as [st_o2 [Hr_o Hag2]].
    exists st_o2. split; [econstructor; eassumption | exact Hag2].
Qed.

(** Soundness of [local_isa_fusion_stmt] in loop-invariant mode ([in_loop = true])
    and straight-line mode ([in_loop = false]). *)
Local Lemma local_isa_fusion_stmt_sound_both :
  forall (hw : tile_hw_ops) (pol : tile_numerical_policy) (allow_trn allow_exp_scale : bool) (st : tile_stmt),
    tile_target_pass_hw_laws pol hw ->
    (forall f32s ctx P st_f st_o st_f',
       let '(st', E) := local_isa_fusion_stmt pol allow_trn allow_exp_scale true f32s ctx st in
       f32_sbufs_ok f32s st_f ->
       (forall nm, In nm E -> ~ P nm) ->
       (forall nm, tile_stmt_mentions_sbuf nm st = true -> ~ In nm E -> P nm) ->
       tile_state_agree_on_sbufs P st_f st_o ->
       eval_tile_stmt hw st_f st' st_f' ->
       exists st_o', eval_tile_stmt hw st_o st st_o' /\ tile_state_agree_on_sbufs P st_f' st_o') /\
    (forall f32s ctx st_f st_o st_f',
       f32_sbufs_ok f32s st_f ->
       tile_state_agree_on_sbufs (fun nm => tile_stmt_mentions_sbuf nm st = true \/ tile_stmts_mentions_sbuf nm ctx = true) st_f st_o ->
       eval_tile_stmt hw st_f (fst (local_isa_fusion_stmt pol allow_trn allow_exp_scale false f32s ctx st)) st_f' ->
       exists st_o', eval_tile_stmt hw st_o st st_o' /\
         tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm ctx = true) st_f' st_o').
Proof.
  intros hw pol allow_trn allow_exp_scale st Hlaws.
  assert (Hext : tile_hw_extensional hw) by (destruct Hlaws as [_ [_ [_ H]]]; exact H).
  assert (Hlist_loop : forall xs,
            (forall s, In s xs ->
               forall f32s ctx P st_f st_o st_f',
                 let '(s', E) := local_isa_fusion_stmt pol allow_trn allow_exp_scale true f32s ctx s in
                 f32_sbufs_ok f32s st_f ->
                 (forall nm, In nm E -> ~ P nm) ->
                 (forall nm, tile_stmt_mentions_sbuf nm s = true -> ~ In nm E -> P nm) ->
                 tile_state_agree_on_sbufs P st_f st_o ->
                 eval_tile_stmt hw st_f s' st_f' ->
                 exists st_o', eval_tile_stmt hw st_o s st_o' /\ tile_state_agree_on_sbufs P st_f' st_o') ->
            forall pfx ctx f32s P st_f st_o st_f',
              let '(xs', E) := local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true pfx ctx f32s xs in
              f32_sbufs_ok f32s st_f ->
              (forall nm, In nm E -> ~ P nm) ->
              (forall nm, tile_stmts_mentions_sbuf nm xs = true -> ~ In nm E -> P nm) ->
              tile_state_agree_on_sbufs P st_f st_o ->
              eval_tile_stmts hw st_f xs' st_f' ->
              exists st_o', eval_tile_stmts hw st_o xs st_o' /\ tile_state_agree_on_sbufs P st_f' st_o').
  { intro xs.
    assert (Hlen : forall n xs0,
              (length xs0 <= n)%nat ->
              (forall s, In s xs0 ->
                 forall f32s ctx P st_f st_o st_f',
                   let '(s', E) := local_isa_fusion_stmt pol allow_trn allow_exp_scale true f32s ctx s in
                   f32_sbufs_ok f32s st_f ->
                   (forall nm, In nm E -> ~ P nm) ->
                   (forall nm, tile_stmt_mentions_sbuf nm s = true -> ~ In nm E -> P nm) ->
                   tile_state_agree_on_sbufs P st_f st_o ->
                   eval_tile_stmt hw st_f s' st_f' ->
                   exists st_o', eval_tile_stmt hw st_o s st_o' /\ tile_state_agree_on_sbufs P st_f' st_o') ->
              forall pfx ctx f32s P st_f st_o st_f',
                let '(xs', E) := local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true pfx ctx f32s xs0 in
                f32_sbufs_ok f32s st_f ->
                (forall nm, In nm E -> ~ P nm) ->
                (forall nm, tile_stmts_mentions_sbuf nm xs0 = true -> ~ In nm E -> P nm) ->
                tile_state_agree_on_sbufs P st_f st_o ->
                eval_tile_stmts hw st_f xs' st_f' ->
                exists st_o', eval_tile_stmts hw st_o xs0 st_o' /\ tile_state_agree_on_sbufs P st_f' st_o').
    { induction n as [|n IH]; intros [|s1 [|s2 tail]] Hle Hall pfx ctx f32s P st_f st_o st_f';
        [cbn; intros _ _ _ Hag Hev; inversion Hev; subst; exists st_o; split; [constructor | exact Hag]
        |cbn in Hle; lia | cbn in Hle; lia | | |].
      - cbn. intros _ _ _ Hag Hev. inversion Hev; subst. exists st_o; split; [constructor | exact Hag].
      - cbn in Hle |- *.
        destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale true f32s (pfx ++ ctx) s1) as [s1' e1] eqn:Es1.
        intros Hf32 Hne Hcov Hag Hev.
        inversion Hev as [|? ? ? st_f1 ? H1 Hnil]; subst. inversion Hnil; subst.
        pose proof (Hall s1 (or_introl eq_refl) f32s (pfx ++ ctx) P st_f st_o st_f') as Hs1.
        rewrite Es1 in Hs1.
        destruct (Hs1 Hf32 Hne (fun nm Hnm Hnin => Hcov nm (orb_true_intro _ _ (or_introl Hnm)) Hnin) Hag H1)
          as [st_o1 [Ho1 Hag1]].
        exists st_o1. split; [econstructor; [exact Ho1 | constructor] | exact Hag1].
      - cbn in Hle. rewrite local_isa_fusion_stmts_aux_cons2. cbv zeta.
        destruct (try_fuse_pair_f32 pol allow_trn allow_exp_scale f32s (pfx ++ tail ++ ctx) s1 s2)
          as [[fused [tmp|]]|] eqn:Ef.
        + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true (s1 :: s2 :: pfx) ctx f32s tail)
            as [tail' elims] eqn:Et.
          intros Hf32 Hne Hcov Hag Hev.
          inversion Hev as [|? ? ? st_f1 ? H1 H2]; subst.
          assert (Hnpt : ~ P tmp) by (apply Hne; left; reflexivity).
          assert (Hpair_cov : forall nm,
                    (tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmt_mentions_sbuf nm s2 = true) ->
                    nm <> tmp -> P nm).
          { intros nm Hms Hnt. apply Hcov.
            - cbn. destruct Hms as [H | H]; rewrite H; [reflexivity | rewrite Bool.orb_true_r; reflexivity].
            - intros [Heq | Hin_t]; [congruence|].
              pose proof (local_isa_fusion_stmts_elims_disjoint pol allow_trn allow_exp_scale true (s1 :: s2 :: pfx) ctx f32s tail nm) as Hdisj.
              rewrite Et in Hdisj. specialize (Hdisj Hin_t).
              cbn in Hdisj. destruct Hms as [H | H]; rewrite H in Hdisj;
                [discriminate | rewrite Bool.orb_true_r in Hdisj; discriminate]. }
          destruct (try_fuse_pair_f32_sound hw pol allow_trn allow_exp_scale f32s (pfx ++ tail ++ ctx) P s1 s2 fused (Some tmp)
                      st_f st_o st_f1 Hlaws Ef Hf32 Hnpt Hpair_cov Hag H1) as [st_o1 [Ho12 Hag1]].
          assert (Hf32_1 : f32_sbufs_ok f32s st_f1).
          { intros nm Hin.
            destruct (try_fuse_pair_f32_no_alloc _ _ _ _ _ _ _ _ Ef nm) as [Hna1 Hna2].
            destruct Hag1 as [_ [_ [_ [_ [_ [Hdt1 _]]]]]]. rewrite Hdt1.
            eapply (proj1 (proj2 (eval_tile_mut_preserves_f32 hw nm))); [exact Ho12 | cbn; rewrite Hna1, Hna2; reflexivity|].
            destruct Hag as [_ [_ [_ [_ [_ [Hdt0 _]]]]]]. rewrite <- Hdt0. exact (Hf32 nm Hin). }
          assert (Htail_cov : forall nm, tile_stmts_mentions_sbuf nm tail = true -> ~ In nm elims -> P nm).
          { intros nm Hmt Hnin. apply Hcov.
            - unfold tile_stmts_mentions_sbuf in Hmt |- *. cbn. rewrite Hmt, !Bool.orb_true_r. reflexivity.
            - intros [Heq | Hin_t]; [|exact (Hnin Hin_t)].
              subst nm. apply try_fuse_pair_f32_elim_disjoint in Ef.
              rewrite !tile_stmts_mentions_sbuf_app in Ef.
              rewrite Hmt, Bool.orb_true_r in Ef. discriminate. }
          pose proof (IH tail ltac:(lia) (fun x Hx => Hall x (or_intror (or_intror Hx)))
                        (s1 :: s2 :: pfx) ctx f32s P st_f1 st_o1 st_f') as Htail.
          rewrite Et in Htail.
          destruct (Htail Hf32_1 (fun nm H => Hne nm (or_intror H)) Htail_cov Hag1 H2) as [st_o2 [Ho_t Hag2]].
          exists st_o2. split; [|exact Hag2].
          inversion Ho12 as [|? ? ? st_m ? Hs1_o Hr1]; subst.
          inversion Hr1 as [|? ? ? st_m2 ? Hs2_o Hnil]; subst.
          inversion Hnil; subst.
          econstructor; [exact Hs1_o | econstructor; [exact Hs2_o | exact Ho_t]].
        + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true (s1 :: s2 :: pfx) ctx f32s tail)
            as [tail' elims] eqn:Et.
          intros Hf32 Hne Hcov Hag Hev.
          inversion Hev as [|? ? ? st_f1 ? H1 H2]; subst.
          assert (Hpair_cov : forall nm,
                    (tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmt_mentions_sbuf nm s2 = true) ->
                    True -> P nm).
          { intros nm Hms _. apply Hcov.
            - cbn. destruct Hms as [H | H]; rewrite H; [reflexivity | rewrite Bool.orb_true_r; reflexivity].
            - intro Hin_t.
              pose proof (local_isa_fusion_stmts_elims_disjoint pol allow_trn allow_exp_scale true (s1 :: s2 :: pfx) ctx f32s tail nm) as Hdisj.
              rewrite Et in Hdisj. specialize (Hdisj Hin_t).
              cbn in Hdisj. destruct Hms as [H | H]; rewrite H in Hdisj;
                [discriminate | rewrite Bool.orb_true_r in Hdisj; discriminate]. }
          destruct (try_fuse_pair_f32_sound hw pol allow_trn allow_exp_scale f32s (pfx ++ tail ++ ctx) P s1 s2 fused None
                      st_f st_o st_f1 Hlaws Ef Hf32 I Hpair_cov Hag H1) as [st_o1 [Ho12 Hag1]].
          assert (Hf32_1 : f32_sbufs_ok f32s st_f1).
          { intros nm Hin.
            destruct (try_fuse_pair_f32_no_alloc _ _ _ _ _ _ _ _ Ef nm) as [Hna1 Hna2].
            destruct Hag1 as [_ [_ [_ [_ [_ [Hdt1 _]]]]]]. rewrite Hdt1.
            eapply (proj1 (proj2 (eval_tile_mut_preserves_f32 hw nm))); [exact Ho12 | cbn; rewrite Hna1, Hna2; reflexivity|].
            destruct Hag as [_ [_ [_ [_ [_ [Hdt0 _]]]]]]. rewrite <- Hdt0. exact (Hf32 nm Hin). }
          assert (Htail_cov : forall nm, tile_stmts_mentions_sbuf nm tail = true -> ~ In nm elims -> P nm).
          { intros nm Hmt Hnin. apply Hcov; [unfold tile_stmts_mentions_sbuf in Hmt |- *; cbn; rewrite Hmt, !Bool.orb_true_r; reflexivity | exact Hnin]. }
          pose proof (IH tail ltac:(lia) (fun x Hx => Hall x (or_intror (or_intror Hx)))
                        (s1 :: s2 :: pfx) ctx f32s P st_f1 st_o1 st_f') as Htail.
          rewrite Et in Htail.
          destruct (Htail Hf32_1 Hne Htail_cov Hag1 H2) as [st_o2 [Ho_t Hag2]].
          exists st_o2. split; [|exact Hag2].
          inversion Ho12 as [|? ? ? st_m ? Hs1_o Hr1]; subst.
          inversion Hr1 as [|? ? ? st_m2 ? Hs2_o Hnil]; subst.
          inversion Hnil; subst.
          econstructor; [exact Hs1_o | econstructor; [exact Hs2_o | exact Ho_t]].
        + destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale true f32s (pfx ++ (s2 :: tail) ++ ctx) s1)
            as [s1' e1] eqn:Es1.
          destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail))
            as [rest' e2] eqn:Er.
          intros Hf32 Hne Hcov Hag Hev.
          inversion Hev as [|? ? ? st_f1 ? H1 H2]; subst.
          assert (Hs1_cov : forall nm, tile_stmt_mentions_sbuf nm s1 = true -> ~ In nm e1 -> P nm).
          { intros nm Hms Hnin1. apply Hcov.
            - cbn. rewrite Hms. reflexivity.
            - rewrite in_app_iff. intros [Hin1 | Hin2]; [exact (Hnin1 Hin1)|].
              pose proof (local_isa_fusion_stmts_elims_disjoint pol allow_trn allow_exp_scale true (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail) nm) as Hdisj.
              rewrite Er in Hdisj. specialize (Hdisj Hin2).
              cbn in Hdisj. rewrite Hms in Hdisj. discriminate. }
          pose proof (Hall s1 (or_introl eq_refl) f32s (pfx ++ (s2 :: tail) ++ ctx) P st_f st_o st_f1) as Hs1.
          rewrite Es1 in Hs1.
          destruct (Hs1 Hf32 (fun nm H => Hne nm (in_or_app e1 e2 nm (or_introl H))) Hs1_cov Hag H1)
            as [st_o1 [Ho1 Hag1]].
          assert (Hf32_1 : f32_sbufs_ok (f32_sbufs_after_stmt s1 f32s) st_f1).
          { eapply f32_sbufs_ok_agree; [apply tile_state_agree_on_sbufs_sym; exact Hag1|].
            eapply eval_tile_stmt_f32_sbufs_after; [exact Ho1|].
            eapply f32_sbufs_ok_agree; [exact Hag | exact Hf32]. }
          assert (Hr_cov : forall nm, tile_stmts_mentions_sbuf nm (s2 :: tail) = true -> ~ In nm e2 -> P nm).
          { intros nm Hmr Hnin2. apply Hcov.
            - unfold tile_stmts_mentions_sbuf in Hmr |- *. cbn in Hmr |- *. rewrite Hmr, Bool.orb_true_r. reflexivity.
            - rewrite in_app_iff. intros [Hin1 | Hin2]; [|exact (Hnin2 Hin2)].
              pose proof (local_isa_fusion_stmt_elims_disjoint pol allow_trn allow_exp_scale s1 true f32s (pfx ++ (s2 :: tail) ++ ctx) nm) as Hdisj.
              rewrite Es1 in Hdisj. specialize (Hdisj Hin1).
              rewrite !tile_stmts_mentions_sbuf_app in Hdisj.
              rewrite Hmr, Bool.orb_true_r in Hdisj. discriminate. }
          pose proof (IH (s2 :: tail) ltac:(cbn; lia) (fun x Hx => Hall x (or_intror Hx))
                        (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) P st_f1 st_o1 st_f') as Hrest.
          rewrite Er in Hrest.
          destruct (Hrest Hf32_1 (fun nm H => Hne nm (in_or_app e1 e2 nm (or_intror H))) Hr_cov Hag1 H2)
            as [st_o2 [Ho2 Hag2]].
          exists st_o2. split; [econstructor; eassumption | exact Hag2]. }
    exact (Hlen (length xs) xs (Nat.le_refl _)). }
  assert (Hlist_straight : forall xs,
            (forall s, In s xs ->
               forall f32s ctx st_f st_o st_f',
                 let s' := fst (local_isa_fusion_stmt pol allow_trn allow_exp_scale false f32s ctx s) in
                 f32_sbufs_ok f32s st_f ->
                 tile_state_agree_on_sbufs (fun nm => tile_stmt_mentions_sbuf nm s = true \/ tile_stmts_mentions_sbuf nm ctx = true) st_f st_o ->
                 eval_tile_stmt hw st_f s' st_f' ->
                 exists st_o', eval_tile_stmt hw st_o s st_o' /\
                   tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm ctx = true) st_f' st_o') ->
            forall pfx ctx f32s st_f st_o st_f',
              let xs' := fst (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false pfx ctx f32s xs) in
              f32_sbufs_ok f32s st_f ->
              tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm (xs ++ ctx) = true) st_f st_o ->
              eval_tile_stmts hw st_f xs' st_f' ->
              exists st_o', eval_tile_stmts hw st_o xs st_o' /\
                tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm ctx = true) st_f' st_o').
  { intro xs.
    assert (Hlen : forall n xs0,
              (length xs0 <= n)%nat ->
              (forall s, In s xs0 ->
                 forall f32s ctx st_f st_o st_f',
                   let s' := fst (local_isa_fusion_stmt pol allow_trn allow_exp_scale false f32s ctx s) in
                   f32_sbufs_ok f32s st_f ->
                   tile_state_agree_on_sbufs (fun nm => tile_stmt_mentions_sbuf nm s = true \/ tile_stmts_mentions_sbuf nm ctx = true) st_f st_o ->
                   eval_tile_stmt hw st_f s' st_f' ->
                   exists st_o', eval_tile_stmt hw st_o s st_o' /\
                     tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm ctx = true) st_f' st_o') ->
              forall pfx ctx f32s st_f st_o st_f',
                let xs' := fst (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false pfx ctx f32s xs0) in
                f32_sbufs_ok f32s st_f ->
                tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm (xs0 ++ ctx) = true) st_f st_o ->
                eval_tile_stmts hw st_f xs' st_f' ->
                exists st_o', eval_tile_stmts hw st_o xs0 st_o' /\
                  tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm ctx = true) st_f' st_o').
    { induction n as [|n IH]; intros [|s1 [|s2 tail]] Hle Hall pfx ctx f32s st_f st_o st_f';
        [cbn; intros _ Hag Hev; inversion Hev; subst; exists st_o; split; [constructor | exact Hag]
        |cbn in Hle; lia | cbn in Hle; lia | | |].
      - cbn. intros _ Hag Hev. inversion Hev; subst. exists st_o; split; [constructor | exact Hag].
      - cbn in Hle |- *.
        destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale false f32s ctx s1) as [s1' e1] eqn:Es1.
        cbn [fst]. intros Hf32 Hag Hev.
        inversion Hev as [|? ? ? st_f1 ? H1 Hnil]; subst. inversion Hnil; subst.
        pose proof (Hall s1 (or_introl eq_refl) f32s ctx st_f st_o st_f') as Hs1.
        rewrite Es1 in Hs1. cbn [fst] in Hs1.
        assert (Hag' : tile_state_agree_on_sbufs (fun nm => tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmts_mentions_sbuf nm ctx = true) st_f st_o).
        { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag].
          intros nm [H|H]; unfold tile_stmts_mentions_sbuf in H |- *; cbn in H |- *; [rewrite H; reflexivity | rewrite H, Bool.orb_true_r; reflexivity]. }
        destruct (Hs1 Hf32 Hag' H1) as [st_o1 [Ho1 Hag1]].
        exists st_o1. split; [econstructor; [exact Ho1 | constructor] | exact Hag1].
      - cbn in Hle. rewrite local_isa_fusion_stmts_aux_cons2. cbv zeta. rewrite !app_nil_l.
        destruct (try_fuse_pair_f32 pol allow_trn allow_exp_scale f32s (tail ++ ctx) s1 s2)
          as [[fused [tmp|]]|] eqn:Ef.
        + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false (s1 :: s2 :: pfx) ctx f32s tail)
            as [tail' elims] eqn:Et.
          cbn [fst]. intros Hf32 Hag Hev.
          inversion Hev as [|? ? ? st_f1 ? H1 H2]; subst.
          set (Pstep := fun nm => nm <> tmp /\ tile_stmts_mentions_sbuf nm ((s1 :: s2 :: tail) ++ ctx) = true).
          assert (Hag_step : tile_state_agree_on_sbufs Pstep st_f st_o)
            by (eapply tile_state_agree_on_sbufs_weaken; [intros nm [_ H]; exact H | exact Hag]).
          assert (Hnpt : ~ Pstep tmp) by (intros [H _]; exact (H eq_refl)).
          assert (Hcov : forall nm, (tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmt_mentions_sbuf nm s2 = true) -> nm <> tmp -> Pstep nm).
          { intros nm Hms Hnt. split; [exact Hnt|].
            cbn. destruct Hms as [H|H]; rewrite H; [reflexivity | rewrite Bool.orb_true_r; reflexivity]. }
          destruct (try_fuse_pair_f32_sound hw pol allow_trn allow_exp_scale f32s (tail ++ ctx) Pstep s1 s2 fused (Some tmp)
                      st_f st_o st_f1 Hlaws Ef Hf32 Hnpt Hcov Hag_step H1) as [st_o1 [Ho12 Hag1]].
          assert (Hf32_1 : f32_sbufs_ok f32s st_f1).
          { intros nm Hin.
            destruct (try_fuse_pair_f32_no_alloc _ _ _ _ _ _ _ _ Ef nm) as [Hna1 Hna2].
            destruct Hag1 as [_ [_ [_ [_ [_ [Hdt1 _]]]]]]. rewrite Hdt1.
            eapply (proj1 (proj2 (eval_tile_mut_preserves_f32 hw nm))); [exact Ho12 | cbn; rewrite Hna1, Hna2; reflexivity|].
            destruct Hag_step as [_ [_ [_ [_ [_ [Hdt0 _]]]]]]. rewrite <- Hdt0. exact (Hf32 nm Hin). }
          assert (Hag1_t : tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm (tail ++ ctx) = true) st_f1 st_o1).
          { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag1].
            intros nm Hnm. split.
            - intro Heq. subst nm. apply try_fuse_pair_f32_elim_disjoint in Ef. congruence.
            - unfold tile_stmts_mentions_sbuf in Hnm |- *. cbn. rewrite Hnm, !Bool.orb_true_r. reflexivity. }
          pose proof (IH tail ltac:(lia) (fun x Hx => Hall x (or_intror (or_intror Hx)))
                        (s1 :: s2 :: pfx) ctx f32s st_f1 st_o1 st_f') as Htail.
          rewrite Et in Htail. cbn [fst] in Htail.
          destruct (Htail Hf32_1 Hag1_t H2) as [st_o2 [Ho_t Hag2]].
          exists st_o2. split; [|exact Hag2].
          inversion Ho12 as [|? ? ? st_m ? Hs1_o Hr1]; subst.
          inversion Hr1 as [|? ? ? st_m2 ? Hs2_o Hnil]; subst.
          inversion Hnil; subst.
          econstructor; [exact Hs1_o | econstructor; [exact Hs2_o | exact Ho_t]].
        + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false (s1 :: s2 :: pfx) ctx f32s tail)
            as [tail' elims] eqn:Et.
          cbn [fst]. intros Hf32 Hag Hev.
          inversion Hev as [|? ? ? st_f1 ? H1 H2]; subst.
          set (Pstep := fun nm => tile_stmts_mentions_sbuf nm ((s1 :: s2 :: tail) ++ ctx) = true).
          assert (Hcov : forall nm, (tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmt_mentions_sbuf nm s2 = true) -> True -> Pstep nm).
          { intros nm Hms _. unfold Pstep. cbn.
            destruct Hms as [H|H]; rewrite H; [reflexivity | rewrite Bool.orb_true_r; reflexivity]. }
          destruct (try_fuse_pair_f32_sound hw pol allow_trn allow_exp_scale f32s (tail ++ ctx) Pstep s1 s2 fused None
                      st_f st_o st_f1 Hlaws Ef Hf32 I Hcov Hag H1) as [st_o1 [Ho12 Hag1]].
          assert (Hf32_1 : f32_sbufs_ok f32s st_f1).
          { intros nm Hin.
            destruct (try_fuse_pair_f32_no_alloc _ _ _ _ _ _ _ _ Ef nm) as [Hna1 Hna2].
            destruct Hag1 as [_ [_ [_ [_ [_ [Hdt1 _]]]]]]. rewrite Hdt1.
            eapply (proj1 (proj2 (eval_tile_mut_preserves_f32 hw nm))); [exact Ho12 | cbn; rewrite Hna1, Hna2; reflexivity|].
            destruct Hag as [_ [_ [_ [_ [_ [Hdt0 _]]]]]]. rewrite <- Hdt0. exact (Hf32 nm Hin). }
          assert (Hag1_t : tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm (tail ++ ctx) = true) st_f1 st_o1).
          { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag1].
            intros nm Hnm. unfold Pstep, tile_stmts_mentions_sbuf in Hnm |- *. cbn. rewrite Hnm, !Bool.orb_true_r. reflexivity. }
          pose proof (IH tail ltac:(lia) (fun x Hx => Hall x (or_intror (or_intror Hx)))
                        (s1 :: s2 :: pfx) ctx f32s st_f1 st_o1 st_f') as Htail.
          rewrite Et in Htail. cbn [fst] in Htail.
          destruct (Htail Hf32_1 Hag1_t H2) as [st_o2 [Ho_t Hag2]].
          exists st_o2. split; [|exact Hag2].
          inversion Ho12 as [|? ? ? st_m ? Hs1_o Hr1]; subst.
          inversion Hr1 as [|? ? ? st_m2 ? Hs2_o Hnil]; subst.
          inversion Hnil; subst.
          econstructor; [exact Hs1_o | econstructor; [exact Hs2_o | exact Ho_t]].
        + destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale false f32s ((s2 :: tail) ++ ctx) s1)
            as [s1' e1] eqn:Es1.
          destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail))
            as [rest' e2] eqn:Er.
          cbn [fst]. intros Hf32 Hag Hev.
          inversion Hev as [|? ? ? st_f1 ? H1 H2]; subst.
          pose proof (Hall s1 (or_introl eq_refl) f32s ((s2 :: tail) ++ ctx) st_f st_o st_f1) as Hs1.
          rewrite Es1 in Hs1. cbn [fst] in Hs1.
          assert (Hag' : tile_state_agree_on_sbufs (fun nm => tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmts_mentions_sbuf nm ((s2 :: tail) ++ ctx) = true) st_f st_o).
          { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag].
            intros nm [H|H]; unfold tile_stmts_mentions_sbuf in H |- *; cbn in H |- *; [rewrite H; reflexivity | rewrite H, Bool.orb_true_r; reflexivity]. }
          destruct (Hs1 Hf32 Hag' H1) as [st_o1 [Ho1 Hag1]].
          assert (Hf32_1 : f32_sbufs_ok (f32_sbufs_after_stmt s1 f32s) st_f1).
          { eapply f32_sbufs_ok_agree; [apply tile_state_agree_on_sbufs_sym; exact Hag1|].
            eapply eval_tile_stmt_f32_sbufs_after; [exact Ho1|].
            eapply f32_sbufs_ok_agree; [exact Hag' | exact Hf32]. }
          pose proof (IH (s2 :: tail) ltac:(cbn; lia) (fun x Hx => Hall x (or_intror Hx))
                        (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) st_f1 st_o1 st_f') as Hrest.
          rewrite Er in Hrest. cbn [fst] in Hrest.
          destruct (Hrest Hf32_1 Hag1 H2) as [st_o2 [Ho2 Hag2]].
          exists st_o2. split; [econstructor; eassumption | exact Hag2]. }
    exact (Hlen (length xs) xs (Nat.le_refl _)). }
  assert (Hatomic : forall s,
            (forall il f32s ctx, local_isa_fusion_stmt pol allow_trn allow_exp_scale il f32s ctx s = (s, [])) ->
            (forall f32s ctx P st_f st_o st_f',
               let '(st', E) := local_isa_fusion_stmt pol allow_trn allow_exp_scale true f32s ctx s in
               f32_sbufs_ok f32s st_f ->
               (forall nm, In nm E -> ~ P nm) ->
               (forall nm, tile_stmt_mentions_sbuf nm s = true -> ~ In nm E -> P nm) ->
               tile_state_agree_on_sbufs P st_f st_o ->
               eval_tile_stmt hw st_f st' st_f' ->
               exists st_o', eval_tile_stmt hw st_o s st_o' /\ tile_state_agree_on_sbufs P st_f' st_o') /\
            (forall f32s ctx st_f st_o st_f',
               f32_sbufs_ok f32s st_f ->
               tile_state_agree_on_sbufs (fun nm => tile_stmt_mentions_sbuf nm s = true \/ tile_stmts_mentions_sbuf nm ctx = true) st_f st_o ->
               eval_tile_stmt hw st_f (fst (local_isa_fusion_stmt pol allow_trn allow_exp_scale false f32s ctx s)) st_f' ->
               exists st_o', eval_tile_stmt hw st_o s st_o' /\
                 tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm ctx = true) st_f' st_o')).
  { intros s Hs. split.
    - intros f32s ctx P st_f st_o st_f'. rewrite Hs. intros _ _ Hcov Hag Hev.
      eapply (proj1 (eval_tile_mut_agree_on_sbufs hw P Hext));
        [exact Hev | intros nm Hnm; apply Hcov; [exact Hnm | intros Hin; exact Hin] | exact Hag].
    - intros f32s ctx st_f st_o st_f'. rewrite Hs. cbn [fst]. intros _ Hag Hev.
      destruct (proj1 (eval_tile_mut_agree_on_sbufs hw
                         (fun nm => tile_stmt_mentions_sbuf nm s = true \/ tile_stmts_mentions_sbuf nm ctx = true) Hext)
                  st_f s st_f' Hev (fun nm Hnm => or_introl Hnm) st_o Hag)
        as [st_o' [Ho' Hag']].
      exists st_o'. split; [exact Ho'|].
      eapply tile_state_agree_on_sbufs_weaken; [|exact Hag'].
      intros nm H; right; exact H. }
  induction st as [st IH_st] using tile_stmt_ind_strong.
  destruct st; try (apply Hatomic; intros il f32s ctx; reflexivity).
  - (* TsFor *)
    split.
    + intros f32s ctx P st_f st_o st_f'. cbn [local_isa_fusion_stmt].
      rewrite local_isa_fusion_go_eq. cbv zeta.
      set (f32s_loop := filter (fun nm => negb (tile_stmts_allocs_non_f32 nm body)) f32s).
      destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true [] ctx f32s_loop body) as [b' e] eqn:Eb.
      intros Hf32 Hne Hcov Hag Hev.
      inversion Hev as [| | | | | | ? ? ? ? ? ? ? l h s ? Hlo Hhi Hstep Hs Hiter | | | | | | | | | | | | | | | | | | | | | |]; subst.
      assert (Hbcov : forall nm, tile_stmts_mentions_sbuf nm body = true -> ~ In nm e -> P nm).
      { intros nm Hnm Hnin. apply Hcov; [cbn; rewrite tile_stmt_mentions_sbuf_go_eq; exact Hnm | exact Hnin]. }
      assert (Hf32_l : f32_sbufs_ok f32s_loop st_f).
      { intros nm Hin. apply filter_In in Hin as [Hin _]. exact (Hf32 nm Hin). }
      assert (Hstep_body : forall a_f a_o a_f',
                tile_state_agree_on_sbufs P a_f a_o ->
                f32_sbufs_ok f32s_loop a_f ->
                eval_tile_stmts hw a_f b' a_f' ->
                exists a_o', eval_tile_stmts hw a_o body a_o' /\
                             tile_state_agree_on_sbufs P a_f' a_o' /\
                             f32_sbufs_ok f32s_loop a_f').
      { intros a_f a_o a_f' Haga Hf32a Heva.
        pose proof (Hlist_loop body (fun x Hx => proj1 (IH_st x (tile_stmt_size_in_for _ _ _ _ _ _ x Hx)))
                      [] ctx f32s_loop P a_f a_o a_f') as Hlb.
        rewrite Eb in Hlb.
        destruct (Hlb Hf32a Hne Hbcov Haga Heva) as [a_o' [Ho' Hag']].
        exists a_o'. split; [exact Ho' | split; [exact Hag'|]].
        intros nm Hin. pose proof (Hf32a nm Hin) as Hdt_a.
        apply filter_In in Hin as [_ Hnf]. apply Bool.negb_true_iff in Hnf.
        destruct Hag' as [_ [_ [_ [_ [_ [Hdt' _]]]]]]. rewrite Hdt'.
        eapply (proj1 (proj2 (eval_tile_mut_preserves_f32 hw nm))); [exact Ho' | exact Hnf|].
        destruct Haga as [_ [_ [_ [_ [_ [Hdt0 _]]]]]]. rewrite <- Hdt0. exact Hdt_a. }
      destruct (eval_for_iter_preserve_agree_f32 hw iv l s 0%nat (tile_for_trip_count l h s)
                  b' body P f32s_loop st_f st_o st_f' Hstep_body Hag Hf32_l Hiter) as [st_o' [Hiter_o Hag']].
      exists st_o'. split; [|exact Hag'].
      eapply EvalFor;
        [rewrite <- (eval_tix_agree_sbufs P st_f st_o lo Hag); exact Hlo
        |rewrite <- (eval_tix_agree_sbufs P st_f st_o hi Hag); exact Hhi
        |rewrite <- (eval_tix_agree_sbufs P st_f st_o step Hag); exact Hstep
        |exact Hs | exact Hiter_o].
    + intros f32s ctx st_f st_o st_f'. cbn [local_isa_fusion_stmt].
      rewrite local_isa_fusion_go_eq. cbv zeta.
      set (f32s_loop := filter (fun nm => negb (tile_stmts_allocs_non_f32 nm body)) f32s).
      destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true [] ctx f32s_loop body) as [b' e] eqn:Eb.
      cbn [fst]. intros Hf32 Hag Hev.
      inversion Hev as [| | | | | | ? ? ? ? ? ? ? l h s ? Hlo Hhi Hstep Hs Hiter | | | | | | | | | | | | | | | | | | | | | |]; subst.
      set (Ploop := fun nm => ~ In nm e /\ (tile_stmts_mentions_sbuf nm body = true \/ tile_stmts_mentions_sbuf nm ctx = true)).
      assert (Hag_l : tile_state_agree_on_sbufs Ploop st_f st_o).
      { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag].
        intros nm [_ [Hb | Hc]].
        - left. cbn. rewrite tile_stmt_mentions_sbuf_go_eq. exact Hb.
        - right. exact Hc. }
      assert (Hf32_l : f32_sbufs_ok f32s_loop st_f).
      { intros nm Hin. apply filter_In in Hin as [Hin _]. exact (Hf32 nm Hin). }
      assert (Hstep_body : forall a_f a_o a_f',
                tile_state_agree_on_sbufs Ploop a_f a_o ->
                f32_sbufs_ok f32s_loop a_f ->
                eval_tile_stmts hw a_f b' a_f' ->
                exists a_o', eval_tile_stmts hw a_o body a_o' /\
                             tile_state_agree_on_sbufs Ploop a_f' a_o' /\
                             f32_sbufs_ok f32s_loop a_f').
      { intros a_f a_o a_f' Haga Hf32a Heva.
        pose proof (Hlist_loop body (fun x Hx => proj1 (IH_st x (tile_stmt_size_in_for _ _ _ _ _ _ x Hx)))
                      [] ctx f32s_loop Ploop a_f a_o a_f') as Hlb.
        rewrite Eb in Hlb.
        destruct (Hlb Hf32a (fun nm Hin H => proj1 H Hin)
                      (fun nm Hnm Hnin => conj Hnin (or_introl Hnm)) Haga Heva) as [a_o' [Ho' Hag']].
        exists a_o'. split; [exact Ho' | split; [exact Hag'|]].
        intros nm Hin. pose proof (Hf32a nm Hin) as Hdt_a.
        apply filter_In in Hin as [_ Hnf]. apply Bool.negb_true_iff in Hnf.
        destruct Hag' as [_ [_ [_ [_ [_ [Hdt' _]]]]]]. rewrite Hdt'.
        eapply (proj1 (proj2 (eval_tile_mut_preserves_f32 hw nm))); [exact Ho' | exact Hnf|].
        destruct Haga as [_ [_ [_ [_ [_ [Hdt0 _]]]]]]. rewrite <- Hdt0. exact Hdt_a. }
      destruct (eval_for_iter_preserve_agree_f32 hw iv l s 0%nat (tile_for_trip_count l h s)
                  b' body Ploop f32s_loop st_f st_o st_f' Hstep_body Hag_l Hf32_l Hiter) as [st_o' [Hiter_o Hag']].
      exists st_o'. split.
      * eapply EvalFor;
          [rewrite <- (eval_tix_agree_sbufs Ploop st_f st_o lo Hag_l); exact Hlo
          |rewrite <- (eval_tix_agree_sbufs Ploop st_f st_o hi Hag_l); exact Hhi
          |rewrite <- (eval_tix_agree_sbufs Ploop st_f st_o step Hag_l); exact Hstep
          |exact Hs | exact Hiter_o].
      * eapply tile_state_agree_on_sbufs_weaken; [|exact Hag'].
        intros nm Hc. split; [|right; exact Hc].
        intro Hin.
        pose proof (local_isa_fusion_stmts_elims_disjoint pol allow_trn allow_exp_scale true [] ctx f32s_loop body nm) as Hdisj.
        rewrite Eb in Hdisj. specialize (Hdisj Hin). cbn [app] in Hdisj. congruence.
  - (* TsIf *)
    split.
    + intros f32s ctx P st_f st_o st_f'. cbn [local_isa_fusion_stmt].
      rewrite !local_isa_fusion_go_eq. cbv zeta.
      destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true [] (else_b ++ ctx) f32s then_b) as [tb' et] eqn:Et.
      destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale true [] (then_b ++ ctx) f32s else_b) as [eb' ee] eqn:Ee.
      intros Hf32 Hne Hcov Hag Hev.
      inversion Hev as [| | | | | | | ? ? ? ? ? Hc Htb | ? ? ? ? ? Hc Heb | | | | | | | | | | | | | | | | | | | |]; subst.
      * pose proof (Hlist_loop then_b (fun x Hx => proj1 (IH_st x (tile_stmt_size_in_if_then _ _ _ x Hx)))
                      [] (else_b ++ ctx) f32s P st_f st_o st_f') as Hlt.
        rewrite Et in Hlt.
        assert (Ht_cov : forall nm, tile_stmts_mentions_sbuf nm then_b = true -> ~ In nm et -> P nm).
        { intros nm Hnm Hnin. apply Hcov.
          - cbn. rewrite !tile_stmt_mentions_sbuf_go_eq, Hnm. reflexivity.
          - rewrite in_app_iff. intros [Hint | Hine]; [exact (Hnin Hint)|].
            pose proof (local_isa_fusion_stmts_elims_disjoint pol allow_trn allow_exp_scale true [] (then_b ++ ctx) f32s else_b nm) as Hdisj.
            rewrite Ee in Hdisj. specialize (Hdisj Hine).
            cbn [app] in Hdisj. rewrite tile_stmts_mentions_sbuf_app, Hnm in Hdisj. discriminate. }
        destruct (Hlt Hf32 (fun nm H => Hne nm (in_or_app et ee nm (or_introl H))) Ht_cov Hag Htb)
          as [st_o' [Ho' Hag']].
        exists st_o'. split; [apply EvalIfTrue; [rewrite <- (eval_tcond_agree_sbufs P st_f st_o cond Hag); exact Hc | exact Ho'] | exact Hag'].
      * pose proof (Hlist_loop else_b (fun x Hx => proj1 (IH_st x (tile_stmt_size_in_if_else _ _ _ x Hx)))
                      [] (then_b ++ ctx) f32s P st_f st_o st_f') as Hle.
        rewrite Ee in Hle.
        assert (He_cov : forall nm, tile_stmts_mentions_sbuf nm else_b = true -> ~ In nm ee -> P nm).
        { intros nm Hnm Hnin. apply Hcov.
          - cbn. rewrite !tile_stmt_mentions_sbuf_go_eq, Hnm, Bool.orb_true_r. reflexivity.
          - rewrite in_app_iff. intros [Hint | Hine]; [|exact (Hnin Hine)].
            pose proof (local_isa_fusion_stmts_elims_disjoint pol allow_trn allow_exp_scale true [] (else_b ++ ctx) f32s then_b nm) as Hdisj.
            rewrite Et in Hdisj. specialize (Hdisj Hint).
            cbn [app] in Hdisj. rewrite tile_stmts_mentions_sbuf_app, Hnm in Hdisj. discriminate. }
        destruct (Hle Hf32 (fun nm H => Hne nm (in_or_app et ee nm (or_intror H))) He_cov Hag Heb)
          as [st_o' [Ho' Hag']].
        exists st_o'. split; [apply EvalIfFalse; [rewrite <- (eval_tcond_agree_sbufs P st_f st_o cond Hag); exact Hc | exact Ho'] | exact Hag'].
    + intros f32s ctx st_f st_o st_f'. cbn [local_isa_fusion_stmt].
      rewrite !local_isa_fusion_go_eq. cbv zeta.
      destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false [] ctx f32s then_b) as [tb' et] eqn:Et.
      destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false [] ctx f32s else_b) as [eb' ee] eqn:Ee.
      cbn [fst]. intros Hf32 Hag Hev.
      inversion Hev as [| | | | | | | ? ? ? ? ? Hc Htb | ? ? ? ? ? Hc Heb | | | | | | | | | | | | | | | | | | | |]; subst.
      * pose proof (Hlist_straight then_b (fun x Hx => proj2 (IH_st x (tile_stmt_size_in_if_then _ _ _ x Hx)))
                      [] ctx f32s st_f st_o st_f') as Hlt.
        rewrite Et in Hlt. cbn [fst] in Hlt.
        assert (Hagt : tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm (then_b ++ ctx) = true) st_f st_o).
        { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag].
          intros nm Hnm. rewrite tile_stmts_mentions_sbuf_app in Hnm.
          apply Bool.orb_true_iff in Hnm as [Ht | Hc0];
            [left; cbn; rewrite !tile_stmt_mentions_sbuf_go_eq, Ht; reflexivity | right; exact Hc0]. }
        destruct (Hlt Hf32 Hagt Htb) as [st_o' [Ho' Hag']].
        exists st_o'. split; [apply EvalIfTrue; [rewrite <- (eval_tcond_agree_sbufs _ st_f st_o cond Hag); exact Hc | exact Ho'] | exact Hag'].
      * pose proof (Hlist_straight else_b (fun x Hx => proj2 (IH_st x (tile_stmt_size_in_if_else _ _ _ x Hx)))
                      [] ctx f32s st_f st_o st_f') as Hle.
        rewrite Ee in Hle. cbn [fst] in Hle.
        assert (Hage : tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm (else_b ++ ctx) = true) st_f st_o).
        { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag].
          intros nm Hnm. rewrite tile_stmts_mentions_sbuf_app in Hnm.
          apply Bool.orb_true_iff in Hnm as [He0 | Hc0];
            [left; cbn; rewrite !tile_stmt_mentions_sbuf_go_eq, He0, Bool.orb_true_r; reflexivity | right; exact Hc0]. }
        destruct (Hle Hf32 Hage Heb) as [st_o' [Ho' Hag']].
        exists st_o'. split; [apply EvalIfFalse; [rewrite <- (eval_tcond_agree_sbufs _ st_f st_o cond Hag); exact Hc | exact Ho'] | exact Hag'].
Qed.

Theorem pass_local_isa_fusion_stmts_cfg_sound :
  forall hw pol allow_trn allow_exp_scale st stmts st',
    tile_target_pass_hw_laws pol hw ->
    eval_tile_stmts hw st (pass_local_isa_fusion_stmts_cfg pol allow_trn allow_exp_scale stmts) st' ->
    exists st_orig,
      eval_tile_stmts hw st stmts st_orig /\
      (forall v, tes_env st' v = tes_env st_orig v) /\
      (forall ax, tes_pid st' ax = tes_pid st_orig ax) /\
      (forall nm r c, tes_hbm st' nm r c = tes_hbm st_orig nm r c) /\
      (forall nm r c, tes_psum st' nm r c = tes_psum st_orig nm r c).
Proof.
  intros hw pol allow_trn allow_exp_scale st stmts st' Hlaws Hev.
  assert (Hlen : forall n xs pfx ctx f32s st_f st_o st_f',
            (length xs <= n)%nat ->
            f32_sbufs_ok f32s st_f ->
            tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm (xs ++ ctx) = true) st_f st_o ->
            eval_tile_stmts hw st_f (fst (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false pfx ctx f32s xs)) st_f' ->
            exists st_o',
              eval_tile_stmts hw st_o xs st_o' /\
              tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm ctx = true) st_f' st_o').
  { induction n as [|n IH]; intros [|s1 [|s2 tail]] pfx ctx f32s st_f st_o st_f' Hle Hf32 Hag Hev0;
      [cbn in Hev0; inversion Hev0; subst; exists st_o; split; [constructor | exact Hag]
      |cbn in Hle; lia | cbn in Hle; lia | | |].
    - cbn in Hev0. inversion Hev0; subst. exists st_o; split; [constructor | exact Hag].
    - cbn in Hle, Hev0.
      destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale false f32s ctx s1) as [s1' e1] eqn:Es1.
      cbn [fst] in Hev0.
      inversion Hev0 as [|? ? ? st_f1 ? H1 Hnil]; subst. inversion Hnil; subst.
      pose proof (proj2 (local_isa_fusion_stmt_sound_both hw pol allow_trn allow_exp_scale s1 Hlaws) f32s ctx st_f st_o st_f') as Hs1.
      rewrite Es1 in Hs1. cbn [fst] in Hs1.
      assert (Hag' : tile_state_agree_on_sbufs (fun nm => tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmts_mentions_sbuf nm ctx = true) st_f st_o).
      { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag].
        intros nm [H|H]; unfold tile_stmts_mentions_sbuf in H |- *; cbn in H |- *; [rewrite H; reflexivity | rewrite H, Bool.orb_true_r; reflexivity]. }
      destruct (Hs1 Hf32 Hag' H1) as [st_o1 [Ho1 Hag1]].
      exists st_o1. split; [econstructor; [exact Ho1 | constructor] | exact Hag1].
    - cbn in Hle. rewrite local_isa_fusion_stmts_aux_cons2 in Hev0. cbv zeta in Hev0. rewrite !app_nil_l in Hev0.
      destruct (try_fuse_pair_f32 pol allow_trn allow_exp_scale f32s (tail ++ ctx) s1 s2)
        as [[fused [tmp|]]|] eqn:Ef.
      + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false (s1 :: s2 :: pfx) ctx f32s tail)
          as [tail' elims] eqn:Et.
        cbn [fst] in Hev0.
        inversion Hev0 as [|? ? ? st_f1 ? H1 H2]; subst.
        set (Pstep := fun nm => nm <> tmp /\ tile_stmts_mentions_sbuf nm ((s1 :: s2 :: tail) ++ ctx) = true).
        assert (Hag_step : tile_state_agree_on_sbufs Pstep st_f st_o)
          by (eapply tile_state_agree_on_sbufs_weaken; [intros nm [_ H]; exact H | exact Hag]).
        assert (Hnpt : ~ Pstep tmp) by (intros [H _]; exact (H eq_refl)).
        assert (Hcov : forall nm, (tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmt_mentions_sbuf nm s2 = true) -> nm <> tmp -> Pstep nm).
        { intros nm Hms Hnt. split; [exact Hnt|].
          cbn. destruct Hms as [H|H]; rewrite H; [reflexivity | rewrite Bool.orb_true_r; reflexivity]. }
        destruct (try_fuse_pair_f32_sound hw pol allow_trn allow_exp_scale f32s (tail ++ ctx) Pstep s1 s2 fused (Some tmp)
                    st_f st_o st_f1 Hlaws Ef Hf32 Hnpt Hcov Hag_step H1) as [st_o1 [Ho12 Hag1]].
        assert (Hf32_1 : f32_sbufs_ok f32s st_f1).
        { intros nm Hin.
          destruct (try_fuse_pair_f32_no_alloc _ _ _ _ _ _ _ _ Ef nm) as [Hna1 Hna2].
          destruct Hag1 as [_ [_ [_ [_ [_ [Hdt1 _]]]]]]. rewrite Hdt1.
          eapply (proj1 (proj2 (eval_tile_mut_preserves_f32 hw nm))); [exact Ho12 | cbn; rewrite Hna1, Hna2; reflexivity|].
          destruct Hag_step as [_ [_ [_ [_ [_ [Hdt0 _]]]]]]. rewrite <- Hdt0. exact (Hf32 nm Hin). }
        assert (Hag1_t : tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm (tail ++ ctx) = true) st_f1 st_o1).
        { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag1].
          intros nm Hnm. split.
          - intro Heq. subst nm. apply try_fuse_pair_f32_elim_disjoint in Ef. congruence.
          - unfold tile_stmts_mentions_sbuf in Hnm |- *. cbn. rewrite Hnm, !Bool.orb_true_r. reflexivity. }
        destruct (IH tail (s1 :: s2 :: pfx) ctx f32s st_f1 st_o1 st_f' ltac:(lia) Hf32_1 Hag1_t
                    ltac:(rewrite Et; exact H2)) as [st_o2 [Ho_t Hag2]].
        exists st_o2. split; [|exact Hag2].
        inversion Ho12 as [|? ? ? st_m ? Hs1_o Hr1]; subst.
        inversion Hr1 as [|? ? ? st_m2 ? Hs2_o Hnil]; subst.
        inversion Hnil; subst.
        econstructor; [exact Hs1_o | econstructor; [exact Hs2_o | exact Ho_t]].
      + destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false (s1 :: s2 :: pfx) ctx f32s tail)
          as [tail' elims] eqn:Et.
        cbn [fst] in Hev0.
        inversion Hev0 as [|? ? ? st_f1 ? H1 H2]; subst.
        set (Pstep := fun nm => tile_stmts_mentions_sbuf nm ((s1 :: s2 :: tail) ++ ctx) = true).
        assert (Hcov : forall nm, (tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmt_mentions_sbuf nm s2 = true) -> True -> Pstep nm).
        { intros nm Hms _. unfold Pstep. cbn.
          destruct Hms as [H|H]; rewrite H; [reflexivity | rewrite Bool.orb_true_r; reflexivity]. }
        destruct (try_fuse_pair_f32_sound hw pol allow_trn allow_exp_scale f32s (tail ++ ctx) Pstep s1 s2 fused None
                    st_f st_o st_f1 Hlaws Ef Hf32 I Hcov Hag H1) as [st_o1 [Ho12 Hag1]].
        assert (Hf32_1 : f32_sbufs_ok f32s st_f1).
        { intros nm Hin.
          destruct (try_fuse_pair_f32_no_alloc _ _ _ _ _ _ _ _ Ef nm) as [Hna1 Hna2].
          destruct Hag1 as [_ [_ [_ [_ [_ [Hdt1 _]]]]]]. rewrite Hdt1.
          eapply (proj1 (proj2 (eval_tile_mut_preserves_f32 hw nm))); [exact Ho12 | cbn; rewrite Hna1, Hna2; reflexivity|].
          destruct Hag as [_ [_ [_ [_ [_ [Hdt0 _]]]]]]. rewrite <- Hdt0. exact (Hf32 nm Hin). }
        assert (Hag1_t : tile_state_agree_on_sbufs (fun nm => tile_stmts_mentions_sbuf nm (tail ++ ctx) = true) st_f1 st_o1).
        { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag1].
          intros nm Hnm. unfold Pstep, tile_stmts_mentions_sbuf in Hnm |- *. cbn. rewrite Hnm, !Bool.orb_true_r. reflexivity. }
        destruct (IH tail (s1 :: s2 :: pfx) ctx f32s st_f1 st_o1 st_f' ltac:(lia) Hf32_1 Hag1_t
                    ltac:(rewrite Et; exact H2)) as [st_o2 [Ho_t Hag2]].
        exists st_o2. split; [|exact Hag2].
        inversion Ho12 as [|? ? ? st_m ? Hs1_o Hr1]; subst.
        inversion Hr1 as [|? ? ? st_m2 ? Hs2_o Hnil]; subst.
        inversion Hnil; subst.
        econstructor; [exact Hs1_o | econstructor; [exact Hs2_o | exact Ho_t]].
      + destruct (local_isa_fusion_stmt pol allow_trn allow_exp_scale false f32s ((s2 :: tail) ++ ctx) s1)
          as [s1' e1] eqn:Es1.
        destruct (local_isa_fusion_stmts_aux pol allow_trn allow_exp_scale false (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail))
          as [rest' e2] eqn:Er.
        cbn [fst] in Hev0.
        inversion Hev0 as [|? ? ? st_f1 ? H1 H2]; subst.
        pose proof (proj2 (local_isa_fusion_stmt_sound_both hw pol allow_trn allow_exp_scale s1 Hlaws) f32s ((s2 :: tail) ++ ctx) st_f st_o st_f1) as Hs1.
        rewrite Es1 in Hs1. cbn [fst] in Hs1.
        assert (Hag' : tile_state_agree_on_sbufs (fun nm => tile_stmt_mentions_sbuf nm s1 = true \/ tile_stmts_mentions_sbuf nm ((s2 :: tail) ++ ctx) = true) st_f st_o).
        { eapply tile_state_agree_on_sbufs_weaken; [|exact Hag].
          intros nm [H|H]; unfold tile_stmts_mentions_sbuf in H |- *; cbn in H |- *; [rewrite H; reflexivity | rewrite H, Bool.orb_true_r; reflexivity]. }
        destruct (Hs1 Hf32 Hag' H1) as [st_o1 [Ho1 Hag1]].
        assert (Hf32_1 : f32_sbufs_ok (f32_sbufs_after_stmt s1 f32s) st_f1).
        { eapply f32_sbufs_ok_agree; [apply tile_state_agree_on_sbufs_sym; exact Hag1|].
          eapply eval_tile_stmt_f32_sbufs_after; [exact Ho1|].
          eapply f32_sbufs_ok_agree; [exact Hag' | exact Hf32]. }
        destruct (IH (s2 :: tail) (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) st_f1 st_o1 st_f' ltac:(cbn; lia) Hf32_1 Hag1
                    ltac:(rewrite Er; exact H2)) as [st_o2 [Ho2 Hag2]].
        exists st_o2. split; [econstructor; eassumption | exact Hag2]. }
  destruct (Hlen (length stmts) stmts [] [] [] st st st' (Nat.le_refl _)
              (fun _ Hin => match Hin with end)
              (tile_state_agree_on_sbufs_refl _ st) Hev)
    as [st_orig [Horig [H1 [H2 [H3 [_ [H5 _]]]]]]].
  exists st_orig. repeat split; assumption.
Qed.

Theorem pass_local_isa_fusion_stmts_sound :
  forall hw pol allow_trn st stmts st',
    tile_target_pass_hw_laws pol hw ->
    eval_tile_stmts hw st (pass_local_isa_fusion_stmts pol allow_trn stmts) st' ->
    exists st_orig,
      eval_tile_stmts hw st stmts st_orig /\
      (forall v, tes_env st' v = tes_env st_orig v) /\
      (forall ax, tes_pid st' ax = tes_pid st_orig ax) /\
      (forall nm r c, tes_hbm st' nm r c = tes_hbm st_orig nm r c) /\
      (forall nm r c, tes_psum st' nm r c = tes_psum st_orig nm r c).
Proof.
  intros hw pol allow_trn st stmts st' Hlaws Hev.
  exact (pass_local_isa_fusion_stmts_cfg_sound hw pol allow_trn true st stmts st' Hlaws Hev).
Qed.

Local Lemma try_fuse_pair_f32_exact_okb : forall allow_trn allow_exp_scale f32s ctx s1 s2 fused opt_e,
  try_fuse_pair_f32 TilePolicyExact allow_trn allow_exp_scale f32s ctx s1 s2 = Some (fused, opt_e) ->
  tile_stmt_exact_okb s1 = true ->
  tile_stmt_exact_okb s2 = true ->
  tile_stmt_exact_okb fused = true.
Proof.
  intros allow_trn allow_exp_scale f32s ctx s1 s2 fused opt_e Hf H1 H2.
  destruct s1; cbn in Hf; try discriminate.
  - (* TsAccumDrain *)
    destruct dst as [[|tid tmp| |] [|]]; try discriminate.
    destruct scale_opt; try discriminate. destruct use_se; try discriminate.
    destruct s2; try discriminate.
    destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
    destruct op0; try discriminate. destruct op1_opt; try discriminate.
    destruct dims_opt as [[m' n']|]; try discriminate.
    match goal with
    | Hf : (if ?b then _ else _) = Some _ |- _ =>
        destruct b; [|discriminate]; injection Hf as <- _
    end.
    cbn in H2 |- *. rewrite Bool.andb_true_r in H2. exact H2.
  - (* TsElemScalar *)
    destruct dst as [[|tid tmp| |] [|]]; try discriminate.
    destruct op0; try discriminate. destruct op1_opt; try discriminate.
    destruct s2; try discriminate.
  - (* TsElemUnaryExact *)
    destruct dst as [[|tid tmp| |] [|]]; try discriminate.
    destruct uop; try discriminate.
    + destruct dims_opt as [[p f]|]; try discriminate.
      destruct s2; try discriminate.
      destruct src0 as [[|tid' tmp'| |] [|]]; try discriminate.
      destruct axis as [|[|]]; try discriminate.
      rewrite Bool.andb_false_r in Hf. cbn in Hf. discriminate.
    + destruct src as [[|sid src_nm| |] [|]]; try discriminate.
      destruct use_se; try discriminate. destruct dims_opt; try discriminate.
      destruct s2; try discriminate.
      * destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
        match goal with
        | Hf : (if ?b then _ else _) = Some _ |- _ =>
            destruct b; [|discriminate]; injection Hf as <- _; reflexivity
        end.
      * destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
        match goal with
        | Hf : (if ?b then _ else _) = Some _ |- _ =>
            destruct b; [|discriminate]; injection Hf as <- _; exact H2
        end.
      * destruct src as [[|tid' tmp'| |] [|]]; try discriminate.
        match goal with
        | Hf : (if ?b then _ else _) = Some _ |- _ =>
            destruct b; [|discriminate]; injection Hf as <- _; exact H2
        end.
Qed.

Local Lemma local_isa_fusion_stmt_exact_okb : forall allow_trn allow_exp_scale st il f32s ctx,
  tile_stmt_exact_okb st = true ->
  tile_stmt_exact_okb (fst (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale il f32s ctx st)) = true.
Proof.
  intros allow_trn allow_exp_scale st.
  assert (Hlist : forall xs,
            (forall s, In s xs -> forall il f32s ctx,
               tile_stmt_exact_okb s = true ->
               tile_stmt_exact_okb (fst (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale il f32s ctx s)) = true) ->
            forall il pfx ctx f32s,
              forallb tile_stmt_exact_okb xs = true ->
              forallb tile_stmt_exact_okb (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il pfx ctx f32s xs)) = true).
  { intro xs.
    assert (Hlen : forall n xs0,
              (length xs0 <= n)%nat ->
              (forall s, In s xs0 -> forall il f32s ctx,
                 tile_stmt_exact_okb s = true ->
                 tile_stmt_exact_okb (fst (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale il f32s ctx s)) = true) ->
              forall il pfx ctx f32s,
                forallb tile_stmt_exact_okb xs0 = true ->
                forallb tile_stmt_exact_okb (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il pfx ctx f32s xs0)) = true).
    { induction n as [|n IH]; intros [|s1 [|s2 tail]] Hle Hall il pfx ctx f32s H;
        [reflexivity | cbn in Hle; lia | cbn in Hle; lia | reflexivity | |].
      - cbn in Hle, H |- *. apply Bool.andb_true_iff in H as [H1 _].
        destruct (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale il f32s _ s1) as [s1' e1] eqn:Es1.
        cbn. rewrite Bool.andb_true_r.
        replace s1' with (fst (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale il f32s ((if il then pfx else []) ++ ctx) s1))
          by (rewrite Es1; reflexivity).
        apply Hall; [left; reflexivity | exact H1].
      - cbn in Hle, H. rewrite local_isa_fusion_stmts_aux_cons2. cbv zeta.
        apply Bool.andb_true_iff in H as [H1 H23].
        apply Bool.andb_true_iff in H23 as [H2 H3].
        destruct (try_fuse_pair_f32 TilePolicyExact allow_trn allow_exp_scale f32s _ s1 s2) as [[fused [tmp|]]|] eqn:Ef.
        + destruct (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il (s1 :: s2 :: pfx) ctx f32s tail)
            as [t' e'] eqn:Et.
          cbn. apply Bool.andb_true_iff. split;
            [eapply try_fuse_pair_f32_exact_okb; eassumption|].
          replace t' with (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il (s1 :: s2 :: pfx) ctx f32s tail))
            by (rewrite Et; reflexivity).
          apply (IH tail ltac:(lia) (fun x Hx => Hall x (or_intror (or_intror Hx))) il (s1 :: s2 :: pfx) ctx f32s H3).
        + destruct (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il (s1 :: s2 :: pfx) ctx f32s tail)
            as [t' e'] eqn:Et.
          cbn. apply Bool.andb_true_iff. split;
            [eapply try_fuse_pair_f32_exact_okb; eassumption|].
          replace t' with (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il (s1 :: s2 :: pfx) ctx f32s tail))
            by (rewrite Et; reflexivity).
          apply (IH tail ltac:(lia) (fun x Hx => Hall x (or_intror (or_intror Hx))) il (s1 :: s2 :: pfx) ctx f32s H3).
        + destruct (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale il f32s _ s1) as [s1' e1] eqn:Es1.
          destruct (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail))
            as [r' e2] eqn:Er.
          cbn. apply Bool.andb_true_iff. split.
          * replace s1' with (fst (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale il f32s ((if il then pfx else []) ++ (s2 :: tail) ++ ctx) s1))
              by (rewrite Es1; reflexivity).
            apply Hall; [left; reflexivity | exact H1].
          * replace r' with (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail)))
              by (rewrite Er; reflexivity).
            apply (IH (s2 :: tail) ltac:(cbn; lia) (fun x Hx => Hall x (or_intror Hx)) il (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s)).
            cbn. rewrite H2, H3. reflexivity. }
    exact (Hlen (length xs) xs (Nat.le_refl _)). }
  induction st as [st IH_st] using tile_stmt_ind_strong.
  destruct st; intros il f32s ctx H; cbn [local_isa_fusion_stmt]; try exact H.
  - rewrite local_isa_fusion_go_eq. cbv zeta.
    set (f32s_loop := filter (fun nm => negb (tile_stmts_allocs_non_f32 nm body)) f32s).
    destruct (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale true [] ctx f32s_loop body) as [b' e] eqn:Eb.
    cbn in H |- *.
    replace b' with (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale true [] ctx f32s_loop body))
      by (rewrite Eb; reflexivity).
    apply Hlist; [intros s Hs; apply IH_st; eapply tile_stmt_size_in_for; exact Hs | exact H].
  - rewrite !local_isa_fusion_go_eq. cbv zeta.
    destruct (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il [] _ f32s then_b) as [tb' et] eqn:Et.
    destruct (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il [] _ f32s else_b) as [eb' ee] eqn:Ee.
    cbn in H |- *. apply Bool.andb_true_iff in H as [Ht He].
    apply Bool.andb_true_iff. split.
    + replace tb' with (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il [] (if il then else_b ++ ctx else ctx) f32s then_b))
        by (rewrite Et; reflexivity).
      apply Hlist; [intros s Hs; apply IH_st; eapply tile_stmt_size_in_if_then; exact Hs | exact Ht].
    + replace eb' with (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale il [] (if il then then_b ++ ctx else ctx) f32s else_b))
        by (rewrite Ee; reflexivity).
      apply Hlist; [intros s Hs; apply IH_st; eapply tile_stmt_size_in_if_else; exact Hs | exact He].
Qed.

Theorem pass_local_isa_fusion_stmts_cfg_policy : forall pol allow_trn allow_exp_scale stmts,
  tile_stmts_policy_okb pol stmts = true ->
  tile_stmts_policy_okb pol (pass_local_isa_fusion_stmts_cfg pol allow_trn allow_exp_scale stmts) = true.
Proof.
  intros [] allow_trn allow_exp_scale stmts H; [|reflexivity].
  cbn in H |- *. unfold pass_local_isa_fusion_stmts_cfg.
  assert (Hlen : forall n xs pfx ctx f32s,
            (length xs <= n)%nat ->
            forallb tile_stmt_exact_okb xs = true ->
            forallb tile_stmt_exact_okb (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale false pfx ctx f32s xs)) = true).
  { induction n as [|n IH]; intros [|s1 [|s2 tail]] pfx ctx f32s Hle Hxs;
      [reflexivity | cbn in Hle; lia | cbn in Hle; lia | reflexivity | |].
    - cbn in Hle, Hxs |- *. apply Bool.andb_true_iff in Hxs as [H1 _].
      destruct (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale false f32s ctx s1) as [s1' e1] eqn:Es1.
      cbn. rewrite Bool.andb_true_r.
      replace s1' with (fst (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale false f32s ctx s1))
        by (rewrite Es1; reflexivity).
      apply local_isa_fusion_stmt_exact_okb. exact H1.
    - cbn in Hle, Hxs. rewrite local_isa_fusion_stmts_aux_cons2. cbv zeta. rewrite !app_nil_l.
      apply Bool.andb_true_iff in Hxs as [H1 H23].
      apply Bool.andb_true_iff in H23 as [H2 H3].
      destruct (try_fuse_pair_f32 TilePolicyExact allow_trn allow_exp_scale f32s _ s1 s2) as [[fused [tmp|]]|] eqn:Ef.
      + destruct (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale false (s1 :: s2 :: pfx) ctx f32s tail)
          as [t' e'] eqn:Et.
        cbn. apply Bool.andb_true_iff. split;
          [eapply try_fuse_pair_f32_exact_okb; eassumption|].
        replace t' with (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale false (s1 :: s2 :: pfx) ctx f32s tail))
          by (rewrite Et; reflexivity).
        apply IH; [lia | exact H3].
      + destruct (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale false (s1 :: s2 :: pfx) ctx f32s tail)
          as [t' e'] eqn:Et.
        cbn. apply Bool.andb_true_iff. split;
          [eapply try_fuse_pair_f32_exact_okb; eassumption|].
        replace t' with (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale false (s1 :: s2 :: pfx) ctx f32s tail))
          by (rewrite Et; reflexivity).
        apply IH; [lia | exact H3].
      + destruct (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale false f32s ((s2 :: tail) ++ ctx) s1)
          as [s1' e1] eqn:Es1.
        destruct (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale false (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail))
          as [r' e2] eqn:Er.
        cbn. apply Bool.andb_true_iff. split.
        * replace s1' with (fst (local_isa_fusion_stmt TilePolicyExact allow_trn allow_exp_scale false f32s ((s2 :: tail) ++ ctx) s1))
            by (rewrite Es1; reflexivity).
          apply local_isa_fusion_stmt_exact_okb. exact H1.
        * replace r' with (fst (local_isa_fusion_stmts_aux TilePolicyExact allow_trn allow_exp_scale false (s1 :: pfx) ctx (f32_sbufs_after_stmt s1 f32s) (s2 :: tail)))
            by (rewrite Er; reflexivity).
          apply IH; [cbn; lia | cbn; rewrite H2, H3; reflexivity]. }
  apply (Hlen (length stmts)); [lia | exact H].
Qed.

Theorem pass_local_isa_fusion_stmts_policy : forall pol allow_trn stmts,
  tile_stmts_policy_okb pol stmts = true ->
  tile_stmts_policy_okb pol (pass_local_isa_fusion_stmts pol allow_trn stmts) = true.
Proof.
  intros pol allow_trn stmts H.
  exact (pass_local_isa_fusion_stmts_cfg_policy pol allow_trn true stmts H).
Qed.

(** ** 6. Master Target-Pass Pipeline & End-to-End Soundness *)

Definition run_tile_target_passes_body
    (arch : string) (sched : tile_schedule_spec) (pol : tile_numerical_policy)
    (stmts : list tile_stmt) : list tile_stmt :=
  let is_trn := tile_arch_is_trn arch in
  let s1 :=
    if is_trn then pass_peel_first_psum_iter_stmts stmts else stmts in
  let s2 :=
    if is_trn && Nat.ltb 1%nat (tss_psum_banks sched) then
      pass_scope_transpose_banks_stmts 0%Z s1
    else s1 in
  let s3 :=
    if is_trn then
      match tss_dual_engine_split sched with
      | Some split => pass_dual_engine_drain_stmts split s2
      | None => s2
      end
    else s2 in
  let s4 :=
    if is_trn && tss_offload_ve_to_se sched then
      pass_offload_ve_to_se_stmts s3
    else s3 in
  if is_trn then
    pass_local_isa_fusion_stmts_cfg pol true (tss_fuse_exp_scale sched) s4
  else
    pass_local_isa_fusion_stmts_cfg TilePolicyExact false false s4.

Definition run_tile_target_passes
    (sched : tile_schedule_spec) (pol : tile_numerical_policy) (tp : tile_program)
    : tile_program :=
  {| tp_name := tp_name tp;
     tp_arch := tp_arch tp;
     tp_hbm_decls := tp_hbm_decls tp;
     tp_param_names := tp_param_names tp;
     tp_return_names := tp_return_names tp;
     tp_arg_bufs := tp_arg_bufs tp;
     tp_written_bufs := tp_written_bufs tp;
     tp_discarded_bufs := tp_discarded_bufs tp;
     tp_lnc_cores := tp_lnc_cores tp;
     tp_sbuf_ssa_unpin := tp_sbuf_ssa_unpin tp;
     tp_body := run_tile_target_passes_body (tp_arch tp) sched pol (tp_body tp) |}.

Theorem run_tile_target_passes_metadata : forall sched pol tp,
  let tp' := run_tile_target_passes sched pol tp in
  tp_name tp' = tp_name tp /\
  tp_arch tp' = tp_arch tp /\
  tp_hbm_decls tp' = tp_hbm_decls tp /\
  tp_param_names tp' = tp_param_names tp /\
  tp_return_names tp' = tp_return_names tp /\
  tp_arg_bufs tp' = tp_arg_bufs tp /\
  tp_written_bufs tp' = tp_written_bufs tp /\
  tp_discarded_bufs tp' = tp_discarded_bufs tp /\
  tp_lnc_cores tp' = tp_lnc_cores tp /\
  tp_sbuf_ssa_unpin tp' = tp_sbuf_ssa_unpin tp.
Proof.
  intros sched pol tp. repeat split; reflexivity.
Qed.

Theorem run_tile_target_passes_policy : forall sched pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (run_tile_target_passes sched pol tp) = true.
Proof.
  intros sched pol tp Hok.
  unfold tile_program_policy_okb, run_tile_target_passes, run_tile_target_passes_body in *.
  cbn [tp_body].
  set (is_trn := tile_arch_is_trn (tp_arch tp)).
  set (s1 := if is_trn then pass_peel_first_psum_iter_stmts (tp_body tp) else tp_body tp).
  set (s2 := if is_trn && Nat.ltb 1%nat (tss_psum_banks sched)
             then pass_scope_transpose_banks_stmts 0%Z s1
             else s1).
  set (s3 := if is_trn then
               match tss_dual_engine_split sched with
               | Some split => pass_dual_engine_drain_stmts split s2
               | None => s2
               end
             else s2).
  set (s4 := if is_trn && tss_offload_ve_to_se sched then pass_offload_ve_to_se_stmts s3 else s3).
  assert (H1 : tile_stmts_policy_okb pol s1 = true).
  { subst s1. destruct is_trn; [rewrite pass_peel_first_psum_iter_stmts_policy |]; exact Hok. }
  assert (H2 : tile_stmts_policy_okb pol s2 = true).
  { subst s2. destruct (is_trn && Nat.ltb 1%nat (tss_psum_banks sched));
      [rewrite pass_scope_transpose_banks_stmts_policy |]; exact H1. }
  assert (H3 : tile_stmts_policy_okb pol s3 = true).
  { subst s3. destruct is_trn; [|exact H2].
    destruct (tss_dual_engine_split sched) as [sp|];
      [rewrite pass_dual_engine_drain_stmts_policy |]; exact H2. }
  assert (H4 : tile_stmts_policy_okb pol s4 = true).
  { subst s4. destruct (is_trn && tss_offload_ve_to_se sched);
      [rewrite pass_offload_ve_to_se_stmts_policy |]; exact H3. }
  destruct pol; [|reflexivity].
  destruct is_trn.
  - apply pass_local_isa_fusion_stmts_cfg_policy; exact H4.
  - apply pass_local_isa_fusion_stmts_cfg_policy; exact H4.
Qed.

Theorem run_tile_target_passes_sound :
  forall sched pol tp hw st st',
    tile_target_pass_hw_laws pol hw ->
    eval_tile_stmts hw st (tp_body (run_tile_target_passes sched pol tp)) st' ->
    exists st_orig,
      eval_tile_stmts hw st (tp_body tp) st_orig /\
      (forall nm r c, tes_hbm st' nm r c = tes_hbm st_orig nm r c).
Proof.
  intros sched pol tp hw st st' Hlaws Hev.
  unfold run_tile_target_passes, run_tile_target_passes_body in Hev. cbn [tp_body] in Hev.
  set (is_trn := tile_arch_is_trn (tp_arch tp)) in *.
  set (s1 := if is_trn then pass_peel_first_psum_iter_stmts (tp_body tp) else tp_body tp) in *.
  set (s2 := if is_trn && Nat.ltb 1%nat (tss_psum_banks sched)
             then pass_scope_transpose_banks_stmts 0%Z s1
             else s1) in *.
  set (s3 := if is_trn then
               match tss_dual_engine_split sched with
               | Some split => pass_dual_engine_drain_stmts split s2
               | None => s2
               end
             else s2) in *.
  set (s4 := if is_trn && tss_offload_ve_to_se sched then pass_offload_ve_to_se_stmts s3 else s3) in *.
  assert (Hs4 : exists st_orig,
            eval_tile_stmts hw st s4 st_orig /\
            (forall nm r c, tes_hbm st' nm r c = tes_hbm st_orig nm r c)).
  { destruct is_trn.
    - destruct (pass_local_isa_fusion_stmts_cfg_sound hw pol true (tss_fuse_exp_scale sched) st s4 st' Hlaws Hev)
        as [st_o [Ho [_ [_ [Hhbm _]]]]].
      exists st_o; split; [exact Ho | exact Hhbm].
    - destruct (pass_local_isa_fusion_stmts_cfg_sound hw TilePolicyExact false false st s4 st'
                  (tile_target_pass_hw_laws_to_exact pol hw Hlaws) Hev)
        as [st_o [Ho [_ [_ [Hhbm _]]]]].
      exists st_o; split; [exact Ho | exact Hhbm]. }
  destruct Hs4 as [st_orig [Hev4 Hhbm]].
  exists st_orig. split; [|exact Hhbm].
  assert (Hev3 : eval_tile_stmts hw st s3 st_orig).
  { subst s4. destruct (is_trn && tss_offload_ve_to_se sched);
      [rewrite pass_offload_ve_to_se_stmts_sem in Hev4 |]; exact Hev4. }
  assert (Hev2 : eval_tile_stmts hw st s2 st_orig).
  { subst s3. destruct is_trn; [|exact Hev3].
    destruct (tss_dual_engine_split sched) as [sp|];
      [rewrite pass_dual_engine_drain_stmts_sem in Hev3 |]; exact Hev3. }
  assert (Hev1 : eval_tile_stmts hw st s1 st_orig).
  { subst s2. destruct (is_trn && Nat.ltb 1%nat (tss_psum_banks sched));
      [rewrite pass_scope_transpose_banks_stmts_sem in Hev2 |]; exact Hev2. }
  subst s1. destruct is_trn;
    [rewrite pass_peel_first_psum_iter_stmts_sem in Hev1 |]; exact Hev1.
Qed.

(** ** 7. Positive & Negative Controls ([vm_compute]) *)

Section TileTargetPassControls.

Let r_acc (b : Z) := accum_var_ref b "acc"%string.
Let r_lhs := tile_var_ref 1%nat "lhs"%string.
Let r_rhs := tile_var_ref 2%nat "rhs"%string.
Let r_tmp := tile_var_ref 3%nat "tmp"%string.
Let r_dst := tile_var_ref 4%nat "dst"%string.
Let r_red := tile_var_ref 5%nat "red"%string.
Let r_out := hbm_var_ref 0%nat "out"%string.

(** T1 Positive Control: peels iteration 0 of [0, 512, 128] and eliminates [TamOnLoopIv "k"]. *)
Definition t1_pos_input : list tile_stmt :=
  [ TsFor "k"%string (TixConst 0%Z) (TixConst 512%Z) (TixConst 128%Z) TlkReduce
      [ TsContraction 0%Z (r_acc 0%Z) r_lhs r_rhs 128%nat 128%nat 512%nat
          TileBF16 (TamOnLoopIv "k"%string) false ] ].

Theorem t1_peel_positive_control :
  pass_peel_first_psum_iter_stmts t1_pos_input =
  [ TsLet "k"%string (TixConst 0%Z);
    TsContraction 0%Z (r_acc 0%Z) r_lhs r_rhs 128%nat 128%nat 512%nat
      TileBF16 TamOverwrite false;
    TsFor "k"%string (TixConst 128%Z) (TixConst 512%Z) (TixConst 128%Z) TlkReduce
      [ TsContraction 0%Z (r_acc 0%Z) r_lhs r_rhs 128%nat 128%nat 512%nat
          TileBF16 TamAccum false ] ] /\
  tile_stmts_uses_acc_iv "k"%string (pass_peel_first_psum_iter_stmts t1_pos_input) = false.
Proof. vm_compute. split; reflexivity. Qed.

(** T1 Negative Control: refuses to peel when loop variable ["k"] is shadowed by [TsLet]. *)
Definition t1_neg_shadowed : list tile_stmt :=
  [ TsFor "k"%string (TixConst 0%Z) (TixConst 512%Z) (TixConst 128%Z) TlkReduce
      [ TsLet "k"%string (TixConst 1%Z);
        TsContraction 0%Z (r_acc 0%Z) r_lhs r_rhs 128%nat 128%nat 512%nat
          TileBF16 (TamOnLoopIv "k"%string) false ] ].

Theorem t1_peel_negative_control_shadowed :
  pass_peel_first_psum_iter_stmts t1_neg_shadowed = t1_neg_shadowed.
Proof. vm_compute. reflexivity. Qed.

(** T1 Negative Control: refuses to peel when loop body contains [TsAllocTile]. *)
Definition t1_neg_alloc : list tile_stmt :=
  [ TsFor "k"%string (TixConst 0%Z) (TixConst 512%Z) (TixConst 128%Z) TlkReduce
      [ TsAllocTile 1%nat "lhs_k"%string 128%nat [128%nat] TileBF16 false;
        TsContraction 0%Z (r_acc 0%Z) r_lhs r_rhs 128%nat 128%nat 512%nat
          TileBF16 (TamOnLoopIv "k"%string) false;
        TsFreeTile 1%nat ] ].

Theorem t1_peel_negative_control_alloc :
  pass_peel_first_psum_iter_stmts t1_neg_alloc = t1_neg_alloc.
Proof. vm_compute. reflexivity. Qed.

(** T2 Positive Control: bank rotation by 3 mod 8 and contraction-disjoint
    sequential transpose bank scoping (skipping contraction bank 6). *)
Definition t2_pos_input : list tile_stmt :=
  [ TsAllocAccum 6%Z "acc"%string 128%nat 512%nat;
    TsTranspose 0%Z "tp0"%string r_dst r_lhs 128%nat 128%nat TileBF16 false;
    TsTranspose 0%Z "tp1"%string r_tmp r_rhs 128%nat 128%nat TileBF16 false;
    TsContraction 6%Z (r_acc 6%Z) r_dst r_tmp 128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
    TsAccumDrain r_dst 6%Z "acc"%string 128%nat 512%nat None false ].

Theorem t2_rotate_and_scope_positive_control :
  pass_rotate_psum_banks_stmts 3%Z t2_pos_input =
  [ TsAllocAccum 1%Z "acc"%string 128%nat 512%nat;
    TsTranspose 3%Z "tp0"%string r_dst r_lhs 128%nat 128%nat TileBF16 false;
    TsTranspose 3%Z "tp1"%string r_tmp r_rhs 128%nat 128%nat TileBF16 false;
    TsContraction 1%Z (r_acc 1%Z) r_dst r_tmp 128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
    TsAccumDrain r_dst 1%Z "acc"%string 128%nat 512%nat None false ] /\
  pass_scope_transpose_banks_stmts 5%Z t2_pos_input =
  [ TsAllocAccum 6%Z "acc"%string 128%nat 512%nat;
    TsTranspose 5%Z "tp0"%string r_dst r_lhs 128%nat 128%nat TileBF16 false;
    TsTranspose 7%Z "tp1"%string r_tmp r_rhs 128%nat 128%nat TileBF16 false;
    TsContraction 6%Z (r_acc 6%Z) r_dst r_tmp 128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
    TsAccumDrain r_dst 6%Z "acc"%string 128%nat 512%nat None false ].
Proof. vm_compute. split; reflexivity. Qed.

(** T2 Multi-K-Chunk Positive Control ([K = 1280], 10 [TsTranspose] + [TsContraction 0]):
    [run_tile_target_passes] with [tss_psum_banks = 8] assigns ALL 10 transposes
    strictly to banks [{1..7}] (zero bank-0 collisions!) and passes
    [allocate_trn_tile_program TrnNCv2]. *)
Local Fixpoint collect_transpose_banks_stmt (st : tile_stmt) {struct st} : list Z :=
  let fix go (xs : list tile_stmt) {struct xs} : list Z :=
    match xs with
    | [] => []
    | s :: rest => collect_transpose_banks_stmt s ++ go rest
    end in
  match st with
  | TsTranspose tb _ _ _ _ _ _ _ => [tb]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Local Definition collect_transpose_banks (stmts : list tile_stmt) : list Z :=
  flat_map collect_transpose_banks_stmt stmts.

Definition t2_k1280_gemm_step (tp_nm : string) (mode : tile_acc_mode) : list tile_stmt :=
  [ TsTranspose 0%Z tp_nm r_tmp r_lhs 128%nat 128%nat TileBF16 false;
    TsContraction 0%Z (r_acc 0%Z) r_tmp r_rhs 128%nat 128%nat 512%nat TileBF16 mode false ].

Definition t2_k1280_gemm_prog : tile_program := {|
  tp_name := "gemm_k1280"%string;
  tp_arch := "nc_v2"%string;
  tp_hbm_decls :=
    [ {| thd_buf_id := 0%nat; thd_name := "out"%string;
         thd_shape := [TixConst 128%Z; TixConst 512%Z];
         thd_static_shape := [128%nat; 512%nat];
         thd_dt := TileF32; thd_is_output := true; thd_shared := false |} ];
  tp_param_names := [];
  tp_return_names := ["out"%string];
  tp_arg_bufs := [];
  tp_written_bufs := [0%nat];
  tp_discarded_bufs := [];
  tp_lnc_cores := 1%Z;
  tp_sbuf_ssa_unpin := false;
  tp_body :=
    [ TsAllocTile 1%nat "lhs"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "rhs"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 3%nat "tmp"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 4%nat "dst"%string 128%nat [512%nat] TileF32 false;
      TsAllocAccum 0%Z "acc"%string 128%nat 512%nat ] ++
    t2_k1280_gemm_step "tp0"%string TamOverwrite ++
    t2_k1280_gemm_step "tp1"%string TamAccum ++
    t2_k1280_gemm_step "tp2"%string TamAccum ++
    t2_k1280_gemm_step "tp3"%string TamAccum ++
    t2_k1280_gemm_step "tp4"%string TamAccum ++
    t2_k1280_gemm_step "tp5"%string TamAccum ++
    t2_k1280_gemm_step "tp6"%string TamAccum ++
    t2_k1280_gemm_step "tp7"%string TamAccum ++
    t2_k1280_gemm_step "tp8"%string TamAccum ++
    t2_k1280_gemm_step "tp9"%string TamAccum ++
    [ TsAccumDrain r_dst 0%Z "acc"%string 128%nat 512%nat None false;
      TsHbmStore r_out r_dst 128%nat 512%nat;
      TsFreeTile 4%nat;
      TsFreeTile 3%nat;
      TsFreeTile 2%nat;
      TsFreeTile 1%nat ]
|}.

Theorem t2_k1280_disjoint_and_alloc_positive_control :
  let tp' := run_tile_target_passes default_tile_schedule_spec TilePolicyBounded t2_k1280_gemm_prog in
  let tbs := collect_transpose_banks (tp_body tp') in
  tbs = [1%Z; 2%Z; 3%Z; 4%Z; 5%Z; 6%Z; 7%Z; 1%Z; 2%Z; 3%Z] /\
  forallb (fun b => (1 <=? b)%Z && (b <=? 7)%Z) tbs = true /\
  (match allocate_trn_tile_program TrnNCv2 tp' with Some _ => true | None => false end) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** T3 Positive & Negative Control: unscaled banks < 4 stay VE, >= 4 move to SE;
    scaled drains ALWAYS remain on VE ([use_se = false]). *)
Definition t3_input : list tile_stmt :=
  [ TsAccumDrain r_dst 2%Z "acc"%string 128%nat 512%nat None false;
    TsAccumDrain r_dst 5%Z "acc"%string 128%nat 512%nat None false;
    TsAccumDrain r_dst 6%Z "acc"%string 128%nat 512%nat (Some (TscRatio 1%Z 2%Z)) false ].

Theorem t3_dual_drain_controls :
  pass_dual_engine_drain_stmts 4%Z t3_input =
  [ TsAccumDrain r_dst 2%Z "acc"%string 128%nat 512%nat None false;
    TsAccumDrain r_dst 5%Z "acc"%string 128%nat 512%nat None true;
    TsAccumDrain r_dst 6%Z "acc"%string 128%nat 512%nat (Some (TscRatio 1%Z 2%Z)) false ] /\
  trn_tile_stmts_ports_legalb TrnNCv2 (pass_dual_engine_drain_stmts 4%Z t3_input) = true /\
  trn_tile_stmts_ports_legalb TrnNCv3 (pass_dual_engine_drain_stmts 4%Z t3_input) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** T4 Positive & Negative Control: offloads const mul & square/neg/abs to SE,
    keeps [TscRef], [TileUnaryCopy], [TileUnaryCast], and [TileUnarySqrt] on VE. *)
Definition t4_input : list tile_stmt :=
  [ TsElemScalar r_dst r_lhs TileBinMul (TscRatio 1%Z 4%Z) None false (Some (128%nat, 512%nat));
    TsElemScalar r_dst r_lhs TileBinMul (TscRef r_rhs) None false (Some (128%nat, 512%nat));
    TsElemUnaryExact r_dst r_lhs TileUnarySquare false (Some (128%nat, 512%nat));
    TsElemUnaryExact r_dst r_lhs TileUnaryCopy false (Some (128%nat, 512%nat));
    TsElemUnaryExact r_dst r_lhs TileUnarySqrt false (Some (128%nat, 512%nat)) ].

Theorem t4_offload_ve_to_se_controls :
  pass_offload_ve_to_se_stmts t4_input =
  [ TsElemScalar r_dst r_lhs TileBinMul (TscRatio 1%Z 4%Z) None true (Some (128%nat, 512%nat));
    TsElemScalar r_dst r_lhs TileBinMul (TscRef r_rhs) None false (Some (128%nat, 512%nat));
    TsElemUnaryExact r_dst r_lhs TileUnarySquare true (Some (128%nat, 512%nat));
    TsElemUnaryExact r_dst r_lhs TileUnaryCopy false (Some (128%nat, 512%nat));
    TsElemUnaryExact r_dst r_lhs TileUnarySqrt false (Some (128%nat, 512%nat)) ] /\
  trn_tile_stmts_ports_legalb TrnNCv2 (pass_offload_ve_to_se_stmts t4_input) = true /\
  trn_tile_stmts_ports_legalb TrnNCv3 (pass_offload_ve_to_se_stmts t4_input) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** T5 Positive Controls: all 4 fusion rules firing on safe inputs. *)
Definition t5a_pos : list tile_stmt :=
  [ TsAllocTile 3%nat "tmp"%string 128%nat [512%nat] TileF32 false;
    TsAllocTile 4%nat "dst"%string 128%nat [512%nat] TileF32 false;
    TsAccumDrain r_tmp 0%Z "acc"%string 128%nat 512%nat None false;
    TsElemScalar r_dst r_tmp TileBinMul (TscRatio 1%Z 8%Z) None false (Some (128%nat, 512%nat)) ].

Definition t5b_pos : list tile_stmt :=
  [ TsElemScalar r_tmp r_lhs TileBinMul (TscRatio (-1)%Z 2%Z) None false (Some (128%nat, 512%nat));
    TsElemLut r_dst r_tmp TileLutExp None None false (Some (128%nat, 512%nat)) ].

Definition t5c_pos : list tile_stmt :=
  [ TsElemUnaryExact r_tmp r_lhs TileUnarySquare false (Some (128%nat, 512%nat));
    TsRowReduce r_red r_tmp TileRedAdd 1%nat 128%nat 512%nat ].

Definition t5d_pos : list tile_stmt :=
  [ TsElemUnaryExact r_tmp r_lhs TileUnaryCopy false None;
    TsHbmStore r_out r_tmp 128%nat 512%nat ].

Theorem t5_fusion_positive_controls :
  pass_local_isa_fusion_stmts TilePolicyExact true t5a_pos =
    [ TsAllocTile 3%nat "tmp"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 4%nat "dst"%string 128%nat [512%nat] TileF32 false;
      TsAccumDrain r_dst 0%Z "acc"%string 128%nat 512%nat (Some (TscRatio 1%Z 8%Z)) false ] /\
  pass_local_isa_fusion_stmts TilePolicyBounded true t5b_pos =
    [ TsElemLut r_dst r_lhs TileLutExp (Some (TscRatio (-1)%Z 2%Z)) None false (Some (128%nat, 512%nat)) ] /\
  pass_local_isa_fusion_stmts TilePolicyBounded true t5c_pos =
    [ TsActReduce r_tmp r_lhs TactSquare None TileRedAdd r_red 128%nat 512%nat ] /\
  pass_local_isa_fusion_stmts TilePolicyExact false t5d_pos =
    [ TsHbmStore r_out r_lhs 128%nat 512%nat ].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** T5 Negative Controls:
    - Live [tmp] in trailing statement blocks T5a, T5b, and T5d.
    - Non-[TileF32] ([TileBF16]) [tmp] or [dst] blocks T5a (BF16 rounding cast
      does not commute with scaling).
    - Exact mode ([TilePolicyExact]) blocks bounded-only T5b and T5c. *)
Definition t5a_neg_live : list tile_stmt :=
  t5a_pos ++ [ TsHbmStore r_out r_tmp 128%nat 512%nat ].

Definition t5a_neg_bf16_tmp : list tile_stmt :=
  [ TsAllocTile 3%nat "tmp"%string 128%nat [512%nat] TileBF16 false;
    TsAllocTile 4%nat "dst"%string 128%nat [512%nat] TileF32 false;
    TsAccumDrain r_tmp 0%Z "acc"%string 128%nat 512%nat None false;
    TsElemScalar r_dst r_tmp TileBinMul (TscRatio 1%Z 8%Z) None false (Some (128%nat, 512%nat)) ].

Definition t5a_neg_bf16_dst : list tile_stmt :=
  [ TsAllocTile 3%nat "tmp"%string 128%nat [512%nat] TileF32 false;
    TsAllocTile 4%nat "dst"%string 128%nat [512%nat] TileBF16 false;
    TsAccumDrain r_tmp 0%Z "acc"%string 128%nat 512%nat None false;
    TsElemScalar r_dst r_tmp TileBinMul (TscRatio 1%Z 8%Z) None false (Some (128%nat, 512%nat)) ].

Definition t5b_neg_live : list tile_stmt :=
  t5b_pos ++ [ TsHbmStore r_out r_tmp 128%nat 512%nat ].

Definition t5d_neg_live : list tile_stmt :=
  t5d_pos ++ [ TsElemUnaryExact r_dst r_tmp TileUnaryNeg false None ].

Theorem t5_fusion_negative_controls :
  pass_local_isa_fusion_stmts TilePolicyBounded true t5a_neg_live = t5a_neg_live /\
  pass_local_isa_fusion_stmts TilePolicyBounded true t5a_neg_bf16_tmp = t5a_neg_bf16_tmp /\
  pass_local_isa_fusion_stmts TilePolicyBounded true t5a_neg_bf16_dst = t5a_neg_bf16_dst /\
  pass_local_isa_fusion_stmts TilePolicyBounded true t5b_neg_live = t5b_neg_live /\
  pass_local_isa_fusion_stmts TilePolicyBounded true t5d_neg_live = t5d_neg_live /\
  pass_local_isa_fusion_stmts TilePolicyExact true t5b_pos = t5b_pos /\
  pass_local_isa_fusion_stmts TilePolicyExact true t5c_pos = t5c_pos /\
  pass_local_isa_fusion_stmts_cfg TilePolicyBounded true false t5b_pos = t5b_pos /\
  pass_local_isa_fusion_stmts_cfg TilePolicyBounded true false t5c_pos =
    [ TsActReduce r_tmp r_lhs TactSquare None TileRedAdd r_red 128%nat 512%nat ] /\
  run_tile_target_passes_body "nc_v2"%string default_tile_schedule_spec TilePolicyBounded t5c_pos =
    [ TsActReduce r_tmp r_lhs TactSquare None TileRedAdd r_red 128%nat 512%nat ] /\
  run_tile_target_passes_body "nc_v2"%string default_tile_schedule_spec TilePolicyBounded t5b_pos =
    t5b_pos.
Proof. vm_compute. repeat split; reflexivity. Qed.

End TileTargetPassControls.
