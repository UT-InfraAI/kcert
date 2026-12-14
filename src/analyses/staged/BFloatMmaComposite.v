(** * Async-sync-proved BF16 MMA/WGMMA composites for [contraction.bf16_mma_gemm] (#1697, #1701)

    Replaces the inline-PTX [bf_ampere_mma] and [bf_hopper_mma] paths of
    [emit/BFloatDotPlan.v] with typed MLIR/NVVM async composites:
    - Ampere ([rows = 16, columns = 8], 32 threads = 1 warp, zero SMEM):
      loads 4 A pairs and 2 B pairs of [bf16] via typed [memref.load], packs to
      [i32], executes [NvvmMmaSyncU] ([m=16, n=8, k=16, bf16]), and stores [d0..d3]
      guarded by [row < %v3]. Zero shared memory, zero barriers; trivially
      [bridge_safe] and [thread_settled].
    - Hopper ([rows = 64, columns = 8], 128 threads = 4 warps, 17440B dynamic SMEM):
      stages swizzled A ([8192B]) and B ([1024B] + [1024B] scratch pad so all 128
      threads write pairwise-disjoint 4-byte addresses) via [NvvmSmemStoreN],
      executes [NvvmFenceProxyAsync "cta"], [AsyncBarrier], [NvvmWgmmaAccZero],
      [NvvmWgmmaFenceAligned], [NvvmWgmmaMmaAsyncBf16] ([m=64, n=8, k=16]),
      [NvvmWgmmaCommitGroup], [NvvmWgmmaWaitGroup 0], [NvvmWgmmaAccRead], and
      stores [d0..d3] guarded by [row < %v3]. Proved [bridge_safe] and
      [thread_settled] on its exact epoch trace. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedTypes NormalizedPrimitive NormalizedFloating
  FloatingValue FloatingConversions.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncEpochBridge AsyncGenMonad.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition bf_a_ty (rows : Z) : normalized_type :=
  NormalizedFloatingMemref BFloat16 GlobalSpace [Some (rows * 16)%Z] NormalizedIdentity.
Definition bf_b_ty : normalized_type :=
  NormalizedFloatingMemref BFloat16 GlobalSpace [Some 128%Z] NormalizedIdentity.
Definition bf_c_ty (rows : Z) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some (rows * 8)%Z] NormalizedIdentity.
Definition bf_bf16t : normalized_type := NormalizedFloating BFloat16.
Definition bf_i16t : normalized_type := NormalizedInteger 16 Signless.

(** Pack two [bf16] elements at [(base, base + 1)] into one [i32] word:
    [(extui (bitcast lo : bf16 -> i16) : i16 -> i32) | ((extui (bitcast hi) : i32) << 16)]. *)
Definition bf_load_pack_pair (view : nat) (vty : normalized_type) (base c16 : nat) : M nat :=
  p1 <- imm "arith.addi" base 1 ;;
  lo_bf <- op1 "memref.load" bf_bf16t [(view, vty); (base, idx)] [] ;;
  hi_bf <- op1 "memref.load" bf_bf16t [(view, vty); (p1, idx)] [] ;;
  lo16 <- op1 "arith.bitcast" bf_i16t [(lo_bf, bf_bf16t)] [] ;;
  hi16 <- op1 "arith.bitcast" bf_i16t [(hi_bf, bf_bf16t)] [] ;;
  lo32 <- op1 "arith.extui" i32t [(lo16, bf_i16t)] [] ;;
  hi32 <- op1 "arith.extui" i32t [(hi16, bf_i16t)] [] ;;
  hi_sh <- bin "arith.shli" i32t hi32 c16 ;;
  bin "arith.ori" i32t lo32 hi_sh.

(** Load a guarded [bf16] pair from [A]: yields 0 when [row >= %v3]. *)
Definition bf_load_pack_guarded (rows : Z) (row k_off c16 wz : nat) : M nat :=
  ok <- cmp ULt idx row 3 ;;
  r_mul <- imm "arith.muli" row 16 ;;
  base <- ib "arith.addi" r_mul k_off ;;
  th <- region (bf_load_pack_pair 0 (bf_a_ty rows) base c16) ;;
  el <- region (ret wz) ;;
  out <- fresh ;;
  emit (AsyncBranchIfV (vreg ok) [mk_br_res (fst th) (fst el) out i32t] (snd th) (snd el)) ;;;
  ret out.

(** Store four [f32] MMA/WGMMA fragment outputs [d0..d3] guarded by [row < %v3]. *)
Definition bf_store_frags (rows : Z) (base_row base_col : nat) (ds : list nat) : M unit :=
  let cty := bf_c_ty rows in
  let entries := [(0, 0, 0); (1, 0, 1); (2, 8, 0); (3, 8, 1)] in
  mfor 4 (fun idx_e =>
    let '(id_d, drow, dcol) := nth idx_e entries (0, 0, 0) in
    r <- imm "arith.addi" base_row drow ;;
    c <- imm "arith.addi" base_col dcol ;;
    ok <- cmp ULt idx r 3 ;;
    ci0 <- imm "arith.muli" r 8 ;;
    ci <- ib "arith.addi" ci0 c ;;
    emit (AsyncLocalIf (vreg ok)
      (AsyncPrim (mkp "memref.store" [(nth id_d ds 0, f32t); (2, cty); (ci, idx)] [] [])))).

(** ** 1. Ampere BF16 MMA composite ([rows = 16, columns = 8], 32 threads, zero SMEM) *)
Definition gen_bf_ampere : M unit :=
  tid <- gpuid "gpu.thread_id" ;;
  c0 <- kidx 0 ;;
  c16 <- kconst i32t 16 ;;
  wz <- kconst i32t 0 ;;
  fz <- kf32z ;;
  nonempty <- cmp Ne idx 3 c0 ;;
  body <- region (
    lane <- imm "arith.remui" tid 32 ;;
    group <- imm "arith.divui" tid 32 ;;
    br0 <- imm "arith.divui" lane 4 ;;
    g16 <- imm "arith.muli" group 16 ;;
    base_row <- ib "arith.addi" g16 br0 ;;
    bc0 <- imm "arith.remui" lane 4 ;;
    base_col <- imm "arith.muli" bc0 2 ;;
    kpair0 <- ret base_col ;;
    kpair8 <- imm "arith.addi" base_col 8 ;;
    r0 <- ret base_row ;;
    r8 <- imm "arith.addi" base_row 8 ;;
    aa0 <- bf_load_pack_guarded 16%Z r0 kpair0 c16 wz ;;
    aa1 <- bf_load_pack_guarded 16%Z r8 kpair0 c16 wz ;;
    aa2 <- bf_load_pack_guarded 16%Z r0 kpair8 c16 wz ;;
    aa3 <- bf_load_pack_guarded 16%Z r8 kpair8 c16 wz ;;
    bi0 <- imm "arith.muli" base_row 16 ;;
    bi_lo <- ib "arith.addi" bi0 kpair0 ;;
    bi_hi <- ib "arith.addi" bi0 kpair8 ;;
    bb0 <- bf_load_pack_pair 1 bf_b_ty bi_lo c16 ;;
    bb1 <- bf_load_pack_pair 1 bf_b_ty bi_hi c16 ;;
    ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;;
    tg <- tagq ;;
    emit (AsyncNvvm (NvvmMmaSyncU tg ds [aa0; aa1; aa2; aa3] [bb0; bb1] [fz; fz; fz; fz]
            "m = 16, n = 8, k = 16" "bf16")) ;;;
    bf_store_frags 16%Z base_row base_col ds) ;;
  emit (AsyncBranchIf (vreg nonempty) (snd body) None).

Definition bf_ampere_stmt : async_mlir_stmt := snd (fst (region gen_bf_ampere (mk_gst 4 []))).

Definition bf_ampere_rs : ring_spec :=
  mk_ring_spec [0] 1 (fun _ => 1) (fun b => b) 1 false (fun _ => false) (fun _ => 1).
Definition bf_ampere_threads : role_id -> nat := fun _ => 32.
Definition bf_ampere_plan : smem_plan := mk_smem_plan [] 0 1056.
Definition bf_ampere_sig : list (string * string) :=
  [("%v0", "memref<256xbf16>"); ("%v1", "memref<128xbf16>");
   ("%v2", "memref<128xf32>"); ("%v3", "index")]%string.

Definition bf_ampere_cfg := ring_spec_cfg bf_ampere_rs.
Definition bf_ampere_trace (bo : list nat -> bool) (tc : list nat -> nat) : list epoch_action :=
  stmt_trace bf_ampere_threads bo tc bf_ampere_cfg [0] false 0 [] (ext_flatten bf_ampere_stmt).

Theorem bf_ampere_consistent :
  async_ext_consistent bf_ampere_rs bf_ampere_threads (stmt_branch_conds bf_ampere_stmt)
    bf_ampere_sig bf_ampere_plan bf_ampere_stmt = true.
Proof. vm_compute. reflexivity. Qed.

Definition is_scalar0 (a : epoch_action) : bool :=
  match a with ActScalarRegRead 0 _ | ActScalarRegWrite 0 _ => true | _ => false end.

Fixpoint stmt_only_scalarb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSkip | AsyncPrim _
  | AsyncNvvm (NvvmMmaSync _ _ _ _ _ _) | AsyncNvvm (NvvmMmaSyncU _ _ _ _ _ _ _)
  | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _) | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _)
  | AsyncNvvm (NvvmHwExpF32 _ _) | AsyncNvvm (NvvmHwDivF32 _ _ _)
  | AsyncNvvm (NvvmShflBflyF32 _ _ _)
  | AsyncNvvm (NvvmWgmmaAccZero _ _ _) | AsyncNvvm (NvvmWgmmaAccRead _ _ _ _ _) => true
  | AsyncSeq a b => stmt_only_scalarb a && stmt_only_scalarb b
  | AsyncLocalIf _ a => stmt_only_scalarb a
  | AsyncBranchIf _ a None => stmt_only_scalarb a
  | AsyncBranchIf _ a (Some b) => stmt_only_scalarb a && stmt_only_scalarb b
  | AsyncBranchIfV _ _ a b => stmt_only_scalarb a && stmt_only_scalarb b
  | _ => false
  end.

Lemma forallb_map_scalar0 : forall A (f : A -> epoch_action) l,
  (forall x, is_scalar0 (f x) = true) ->
  forallb is_scalar0 (map f l) = true.
Proof.
  intros A f l Hf; induction l as [|x xs IH]; [reflexivity | cbn; rewrite Hf, IH; reflexivity].
Qed.

Lemma lower_prim_actions_scalar0 : forall prim,
  forallb is_scalar0 (lower_prim_actions [0] prim) = true.
Proof.
  intros prim; unfold lower_prim_actions; cbn [flat_map]; rewrite app_nil_r, forallb_app, andb_true_iff.
  split; apply forallb_map_scalar0; intro; reflexivity.
Qed.

Lemma stmt_only_scalar_trace : forall s T bo tc cfg el it p,
  stmt_only_scalarb s = true ->
  forallb is_scalar0 (stmt_trace T bo tc cfg [0] el it p s) = true.
Proof.
  fix IH 1.
  intros s T bo tc cfg el it p H; destruct s; cbn in *; try discriminate; try reflexivity.
  - apply lower_prim_actions_scalar0.
  - destruct op; try discriminate; cbn [lower_nvvm_op flat_map map]; rewrite ?app_nil_r;
      repeat rewrite forallb_app; repeat rewrite andb_true_iff; repeat split;
      try (apply forallb_map_scalar0; intro; reflexivity); reflexivity.
  - destruct else_body as [b|].
    + apply andb_prop in H as [H1 H2]. destruct (bo p); [apply IH; exact H1 | apply IH; exact H2].
    + destruct (bo p); [apply IH; exact H | reflexivity].
  - apply andb_prop in H as [H1 H2]. rewrite forallb_app, (IH _ _ _ _ _ _ _ _ H1), (IH _ _ _ _ _ _ _ _ H2). reflexivity.
  - apply IH; exact H.
  - apply andb_prop in H as [H1 H2]. destruct (bo p); rewrite forallb_app;
      [rewrite (IH _ _ _ _ _ _ _ _ H1) | rewrite (IH _ _ _ _ _ _ _ _ H2)];
      cbn [andb flat_map]; rewrite app_nil_r, forallb_app, andb_true_iff;
      split; apply forallb_map_scalar0; intro; reflexivity.
Qed.

(** Equivalence of [epoch_state]s up to [rs_wgmma_touched_regs] (and functional extensionality
    of the finite maps). *)
Definition same_mod_touched (s1 s2 : epoch_state) : Prop :=
  es_n_roles s1 = es_n_roles s2 /\
  es_n_slots s1 = es_n_slots s2 /\
  (forall r, es_role_threads s1 r = es_role_threads s2 r) /\
  (forall r,
     (forall r', rs_vc (es_roles s1 r) r' = rs_vc (es_roles s2 r) r') /\
     rs_cp_queue (es_roles s1 r) = rs_cp_queue (es_roles s2 r) /\
     rs_cp_pending (es_roles s1 r) = rs_cp_pending (es_roles s2 r) /\
     rs_wgmma_queue (es_roles s1 r) = rs_wgmma_queue (es_roles s2 r) /\
     rs_wgmma_pending_smem (es_roles s1 r) = rs_wgmma_pending_smem (es_roles s2 r) /\
     rs_wgmma_pending_regs (es_roles s1 r) = rs_wgmma_pending_regs (es_roles s2 r) /\
     rs_bulk_queue (es_roles s1 r) = rs_bulk_queue (es_roles s2 r) /\
     rs_bulk_pending (es_roles s1 r) = rs_bulk_pending (es_roles s2 r)) /\
  (forall s, es_slots s1 s = es_slots s2 s) /\
  (forall m, es_mbars s1 m = es_mbars s2 m) /\
  (forall b, es_bars s1 b = es_bars s2 b) /\
  es_syncs s1 = es_syncs s2 /\
  es_unfenced s1 = es_unfenced s2.

Lemma same_mod_touched_refl : forall s, same_mod_touched s s.
Proof.
  intros s; repeat split; intros; try reflexivity.
Qed.

Lemma same_mod_touched_trans : forall s1 s2 s3,
  same_mod_touched s1 s2 -> same_mod_touched s2 s3 -> same_mod_touched s1 s3.
Proof.
  intros s1 s2 s3
    (Hnr1 & Hns1 & Hth1 & Hro1 & Hsl1 & Hmb1 & Hba1 & Hsy1 & Hun1)
    (Hnr2 & Hns2 & Hth2 & Hro2 & Hsl2 & Hmb2 & Hba2 & Hsy2 & Hun2).
  repeat split; intros; try congruence.
  - destruct (Hro1 r) as (A & _); destruct (Hro2 r) as (B & _); rewrite A, B; reflexivity.
  - destruct (Hro1 r) as (_ & A & _); destruct (Hro2 r) as (_ & B & _); congruence.
  - destruct (Hro1 r) as (_ & _ & A & _); destruct (Hro2 r) as (_ & _ & B & _); congruence.
  - destruct (Hro1 r) as (_ & _ & _ & A & _); destruct (Hro2 r) as (_ & _ & _ & B & _); congruence.
  - destruct (Hro1 r) as (_ & _ & _ & _ & A & _); destruct (Hro2 r) as (_ & _ & _ & _ & B & _); congruence.
  - destruct (Hro1 r) as (_ & _ & _ & _ & _ & A & _); destruct (Hro2 r) as (_ & _ & _ & _ & _ & B & _); congruence.
  - destruct (Hro1 r) as (_ & _ & _ & _ & _ & _ & A & _); destruct (Hro2 r) as (_ & _ & _ & _ & _ & _ & B & _); congruence.
  - destruct (Hro1 r) as (_ & _ & _ & _ & _ & _ & _ & A); destruct (Hro2 r) as (_ & _ & _ & _ & _ & _ & _ & B); congruence.
Qed.

Lemma reg_in_flight_nil : forall rs reg,
  rs_wgmma_queue rs = [] -> rs_wgmma_pending_regs rs = [] -> reg_in_flight rs reg = false.
Proof.
  intros rs reg Hq Hp; unfold reg_in_flight; rewrite Hq, Hp; reflexivity.
Qed.

Lemma act_wf_same_mod_touched : forall s1 s2 a,
  same_mod_touched s1 s2 -> act_wf s1 a = act_wf s2 a.
Proof.
  intros s1 s2 a (Hnr & Hns & Hth & _).
  assert (Hfe : forall A (f g : A -> bool) l, (forall x, f x = g x) -> forallb f l = forallb g l).
  { intros A f g l Hfg; induction l as [|x xs IH]; [reflexivity | cbn; rewrite Hfg, IH; reflexivity]. }
  assert (Hlay : roles_layout_ok s1 = roles_layout_ok s2).
  { unfold roles_layout_ok, layout_okb; rewrite Hnr; apply Hfe; intro r; rewrite !Hth; reflexivity. }
  assert (Hsum : forall ps, role_threads_sum s1 ps = role_threads_sum s2 ps).
  { intros ps; unfold role_threads_sum; induction ps as [|p ps IH]; [reflexivity | cbn; rewrite Hth, IH; reflexivity]. }
  assert (Hro : forall r, role_ok s1 r = role_ok s2 r) by (intros r; unfold role_ok; rewrite Hnr; reflexivity).
  assert (Hsl : forall s, slot_ok s1 s = slot_ok s2 s) by (intros s; unfold slot_ok; rewrite Hns; reflexivity).
  assert (Hwg : forall r, role_wg_okb s1 r = role_wg_okb s2 r)
    by (intros r; unfold role_wg_okb, EpochStep.role_start; rewrite Hth, Hsum; reflexivity).
  unfold act_wf; rewrite Hlay; f_equal; destruct a; cbn [act_shape_ok];
    repeat rewrite Hro; repeat rewrite Hsl; repeat rewrite Hwg; repeat rewrite Hth;
    try rewrite Hsum; try rewrite Hnr;
    repeat rewrite (Hfe _ (slot_ok s1) (slot_ok s2) _ Hsl);
    repeat rewrite (Hfe _ (role_ok s1) (role_ok s2) _ Hro);
    reflexivity.
Qed.

Lemma scalar0_step : forall st a T,
  es_n_roles st = 1 ->
  (forall r, es_role_threads st r = T) ->
  layout_okb 1 (fun _ => T) = true ->
  rs_wgmma_queue (es_roles st 0) = [] ->
  rs_wgmma_pending_regs (es_roles st 0) = [] ->
  is_scalar0 a = true ->
  exists st', epoch_step st a = Some st' /\ same_mod_touched st st'.
Proof.
  intros st a T Hnr Hth Hlay Hq Hp Ha.
  assert (Hwf : act_wf st a = true).
  { unfold act_wf, roles_layout_ok, layout_okb in *; rewrite Hnr; cbn [seq forallb] in *;
      rewrite !Hth, Hlay; cbn [andb]; destruct a; try discriminate; destruct r; try discriminate;
      cbn [act_shape_ok]; unfold role_ok; rewrite Hnr; reflexivity. }
  destruct a; try discriminate; destruct r; try discriminate.
  - exists st; split; [|apply same_mod_touched_refl].
    unfold epoch_step; rewrite Hwf; cbn [epoch_step_core].
    rewrite (reg_in_flight_nil _ _ Hq Hp); reflexivity.
  - eexists; split.
    + unfold epoch_step; rewrite Hwf; cbn [epoch_step_core].
      rewrite (reg_in_flight_nil _ _ Hq Hp); reflexivity.
    + repeat split; intros; try reflexivity;
        (cbn [es_roles upd_role]; destruct (Nat.eqb_spec r 0); [subst r |]; reflexivity).
Qed.

Lemma scalar0_solo_ok_app : forall l1 l2 s0 st T,
  es_n_roles s0 = 1 ->
  (forall r, es_role_threads s0 r = T) ->
  layout_okb 1 (fun _ => T) = true ->
  (forall m, es_mbars s0 m = None) ->
  rs_wgmma_queue (es_roles s0 0) = [] ->
  rs_wgmma_pending_regs (es_roles s0 0) = [] ->
  same_mod_touched s0 st ->
  forallb is_scalar0 l1 = true ->
  (forall st', same_mod_touched s0 st' -> solo_ok st' l2) ->
  solo_ok st (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 s0 st T Hnr Hth Hlay Hmb Hq Hp Hsim Hall Hcont; cbn in *.
  - apply Hcont; exact Hsim.
  - apply andb_prop in Hall as [Ha Hl1].
    pose proof Hsim as Hsim0.
    destruct Hsim as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
    destruct (E4 0) as (_ & _ & _ & Eq & _ & Ep & _ & _).
    assert (Hnr' : es_n_roles st = 1) by congruence.
    assert (Hth' : forall r, es_role_threads st r = T) by (intro r; rewrite <- E3; apply Hth).
    assert (Hq' : rs_wgmma_queue (es_roles st 0) = []) by congruence.
    assert (Hp' : rs_wgmma_pending_regs (es_roles st 0) = []) by congruence.
    destruct (scalar0_step st a T Hnr' Hth' Hlay Hq' Hp' Ha) as (st1 & Hstep & Hsim1).
    split; [intro m; rewrite <- E6; apply Hmb|].
    split; [destruct a; try discriminate; destruct r; try discriminate; left; reflexivity|].
    exists st1; split; [exact Hstep|].
    eapply IH; [exact Hnr | exact Hth | exact Hlay | exact Hmb | exact Hq | exact Hp | | exact Hl1 | exact Hcont].
    exact (same_mod_touched_trans _ _ _ Hsim0 Hsim1).
Qed.

Lemma scalar0_settle_run : forall l t,
  forallb is_scalar0 l = true -> settle_run t l = Some t.
Proof.
  induction l as [|a l IH]; intros t H; cbn in *; [reflexivity|].
  apply andb_prop in H as [Ha Hl]; destruct a; try discriminate; destruct r; try discriminate.
  - destruct t; cbn [settle_step]; apply IH; exact Hl.
  - destruct t; cbn [settle_step]; apply IH; exact Hl.
Qed.

Definition bf_ampere_init : epoch_state := init_epoch_state 1 0 (fun _ => 32).

Lemma bf_ampere_trace_all_scalar : forall bo tc,
  forallb is_scalar0 (bf_ampere_trace bo tc) = true.
Proof.
  intros bo tc; unfold bf_ampere_trace; apply stmt_only_scalar_trace; vm_compute; reflexivity.
Qed.

Theorem bf_ampere_one_role_safe : forall bo tc,
  bridge_safe bf_ampere_init (solo (bf_ampere_trace bo tc)) /\
  thread_settled (bf_ampere_trace bo tc).
Proof.
  intros bo tc; pose proof (bf_ampere_trace_all_scalar bo tc) as Hall.
  split.
  - apply solo_safe; rewrite <- (app_nil_r (bf_ampere_trace bo tc)).
    eapply scalar0_solo_ok_app with (s0 := bf_ampere_init) (T := 32);
      try reflexivity; try (apply same_mod_touched_refl); try exact Hall.
    intros st' Hsim; split; [intro m; destruct Hsim as (_&_&_&_&_&Hmb&_); rewrite <- Hmb; reflexivity | exact I].
  - unfold thread_settled; rewrite (scalar0_settle_run _ _ Hall); discriminate.
Qed.

(** ** 2. Hopper BF16 WGMMA composite ([rows = 64, columns = 8], 128 threads, 17440B dynamic SMEM) *)
Definition bf_hopper_slot_bytes : nat := 8192.
Definition bf_hopper_rs : ring_spec :=
  mk_ring_spec [0] 1 (fun _ => 1) (fun b => b) 1 false (fun _ => false) (fun _ => 1).
Definition bf_hopper_threads : role_id -> nat := fun _ => 128.
Definition bf_hopper_plan : smem_plan :=
  mk_smem_plan [mk_smem_region 0 0 bf_hopper_slot_bytes;
                mk_smem_region 1 bf_hopper_slot_bytes bf_hopper_slot_bytes]
    (2 * bf_hopper_slot_bytes) (2 * bf_hopper_slot_bytes + 1056).
Definition bf_hopper_sig : list (string * string) :=
  [("%v0", "memref<1024xbf16>"); ("%v1", "memref<128xbf16>");
   ("%v2", "memref<512xf32>"); ("%v3", "index")]%string.

Definition bf_hopper_desc_hi : Z := (1 * 2 ^ 62 + 64 * 2 ^ 32 + 1 * 2 ^ 16)%Z.
Definition bf_hopper_desc_stride : nat := bf_hopper_slot_bytes / 16.

Definition bf_hopper_desc_lines (ind : string) : string :=
  (ind ++ "%kc_desc_mask = arith.constant 262143 : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_lo = arith.andi %kc_dsm_al, %kc_desc_mask : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_c4 = arith.constant 4 : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_addr = arith.shrui %kc_desc_lo, %kc_desc_c4 : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_hi = arith.constant " ++ nvvm_Z bf_hopper_desc_hi ++ " : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_base = arith.ori %kc_desc_hi, %kc_desc_addr : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_stride = arith.constant " ++ nvvm_nat bf_hopper_desc_stride ++ " : i64" ++ nvvm_newline)%string.

(** Swizzled byte offset of [bf16] pair [(row, col_pair)] inside an 8192-byte 128B-swizzled tile:
    [row * 128 + (((row & 7) << 2) ^ col_pair) * 4]. *)
Definition bf_swizzle_byte_off (row col_pair : nat) : M nat :=
  r7 <- imm "arith.andi" row 7 ;;
  rsh <- imm "arith.shli" r7 2 ;;
  swz <- ib "arith.xori" rsh col_pair ;;
  r128 <- imm "arith.muli" row 128 ;;
  swz4 <- imm "arith.muli" swz 4 ;;
  off_idx <- ib "arith.addi" r128 swz4 ;;
  op1 "arith.index_cast" i64t [(off_idx, idx)] [].

Definition gen_bf_hopper : M unit :=
  tid <- gpuid "gpu.thread_id" ;;
  c0 <- kidx 0 ;;
  c16 <- kconst i32t 16 ;;
  wz <- kconst i32t 0 ;;
  nonempty <- cmp Ne idx 3 c0 ;;
  (* Stage A: 512 i32 pairs across 128 threads = 4 pairs per thread (rows [0..63], k_pair [0..7]).
     Pair [p = tid + 128*s] has [row = p / 8], [col_pair = p mod 8], [k = 2*col_pair].
     Each slice [s in 0..3] writes into disjoint 2048-byte sub-range [2048*s, 2048*(s+1)). *)
  a_words <- mmap (fun s =>
    p <- imm "arith.addi" tid (128 * s) ;;
    row <- imm "arith.divui" p 8 ;;
    cp <- imm "arith.remui" p 8 ;;
    koff <- imm "arith.muli" cp 2 ;;
    w <- bf_load_pack_guarded 64%Z row koff c16 wz ;;
    (* Local offset inside the 2048-byte slice (16 rows * 128 bytes): [local_row = row - 16*s]. *)
    lrow <- imm "arith.remui" row 16 ;;
    boff <- bf_swizzle_byte_off lrow cp ;;
    ret (w, mk_cp_line (vreg boff) (2048 * s) 2048 ""%string 4 None [])) [0; 1; 2; 3] ;;
  (* Stage B: 64 i32 pairs for threads [0..63] into [0, 1024); threads [64..127] write scratch into [1024, 2048).
     Every thread writes a unique 4-byte address inside [0, 2048). *)
  c64 <- kidx 64 ;;
  b_row <- imm "arith.divui" tid 8 ;;
  b_cp <- imm "arith.remui" tid 8 ;;
  b_in <- cmp ULt idx tid c64 ;;
  b_koff <- imm "arith.muli" b_cp 2 ;;
  b_r0 <- imm "arith.remui" b_row 8 ;;
  b_base0 <- imm "arith.muli" b_r0 16 ;;
  b_base <- ib "arith.addi" b_base0 b_koff ;;
  b_th <- region (bf_load_pack_pair 1 bf_b_ty b_base c16) ;;
  b_el <- region (ret wz) ;;
  b_word <- fresh ;;
  emit (AsyncBranchIfV (vreg b_in) [mk_br_res (fst b_th) (fst b_el) b_word i32t] (snd b_th) (snd b_el)) ;;;
  b_off <- bf_swizzle_byte_off b_row b_cp ;;
  tg_a <- tagq ;; tg_b <- tagq ;;
  emit (AsyncNvvm (NvvmSmemStoreN tg_a (mk_smem_slot_ref 0 0)
          (nth 0 a_words (wz, mk_cp_line ""%string 0 2048 ""%string 4 None []))
          (tl a_words))) ;;;
  emit (AsyncNvvm (NvvmSmemStoreN tg_b (mk_smem_slot_ref 1 0)
          (b_word, mk_cp_line (vreg b_off) 0 2048 ""%string 4 None []) [])) ;;;
  emit (AsyncNvvm (NvvmFenceProxyAsync "cta"%string)) ;;;
  emit (AsyncBarrier 0%N) ;;;
  acc0 <- fresh ;; acc1 <- fresh ;;
  emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc0) 8 0)) ;;;
  emit (AsyncNvvm NvvmWgmmaFenceAligned) ;;;
  emit (AsyncNvvm (NvvmWgmmaMmaAsyncBf16 (mk_acc_reg_ref_raw (vreg acc1) (vreg acc0) 0)
          (mk_wgmma_desc_ref 0 0) (mk_wgmma_desc_ref 1 0) 64 8 16 1%Z 1%Z 1%Z)) ;;;
  emit (AsyncNvvm NvvmWgmmaCommitGroup) ;;;
  emit (AsyncNvvm (NvvmWgmmaWaitGroup 0)) ;;;
  d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
  emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc1) 8 0 d0 [d1; d2; d3])) ;;;
  store_body <- region (
    lane <- imm "arith.remui" tid 32 ;;
    group <- imm "arith.divui" tid 32 ;;
    br0 <- imm "arith.divui" lane 4 ;;
    g16 <- imm "arith.muli" group 16 ;;
    base_row <- ib "arith.addi" g16 br0 ;;
    bc0 <- imm "arith.remui" lane 4 ;;
    base_col <- imm "arith.muli" bc0 2 ;;
    bf_store_frags 64%Z base_row base_col [d0; d1; d2; d3]) ;;
  emit (AsyncBranchIf (vreg nonempty) (snd store_body) None).

Definition bf_hopper_stmt : async_mlir_stmt := snd (fst (region gen_bf_hopper (mk_gst 4 []))).

Definition bf_hopper_cfg := ring_spec_cfg bf_hopper_rs.
Definition bf_hopper_trace (bo : list nat -> bool) (tc : list nat -> nat) : list epoch_action :=
  stmt_trace bf_hopper_threads bo tc bf_hopper_cfg [0] false 0 [] (ext_flatten bf_hopper_stmt).

Theorem bf_hopper_consistent :
  async_ext_consistent bf_hopper_rs bf_hopper_threads (stmt_branch_conds bf_hopper_stmt)
    bf_hopper_sig bf_hopper_plan bf_hopper_stmt = true.
Proof. vm_compute. reflexivity. Qed.

(** Hopper trace safety and settlement via a pattern matching every branch of
    [bf_hopper_stmt] against the exact non-scalar epoch sequence. *)
Inductive pat_item : Type :=
| PatScalar : pat_item
| PatAct : epoch_action -> pat_item.

Fixpoint matches_pat (pat : list pat_item) (tr : list epoch_action) : Prop :=
  match pat with
  | [] => tr = []
  | PatScalar :: rest =>
      exists s tr', tr = s ++ tr' /\ forallb is_scalar0 s = true /\ matches_pat rest tr'
  | PatAct a :: rest =>
      exists tr', tr = a :: tr' /\ matches_pat rest tr'
  end.

Lemma matches_pat_app : forall p1 p2 t1 t2,
  matches_pat p1 t1 -> matches_pat p2 t2 -> matches_pat (p1 ++ p2) (t1 ++ t2).
Proof.
  induction p1 as [|it p1 IH]; intros p2 t1 t2 H1 H2; cbn in *.
  - subst t1; exact H2.
  - destruct it.
    + destruct H1 as (s & tr' & -> & Hs & Hrest).
      exists s, (tr' ++ t2); rewrite app_assoc; repeat split; [exact Hs | apply IH; assumption].
    + destruct H1 as (tr' & -> & Hrest).
      exists (tr' ++ t2); split; [reflexivity | apply IH; assumption].
Qed.

Fixpoint compress_pat (p : list pat_item) : list pat_item :=
  match p with
  | [] => []
  | PatScalar :: rest =>
      match compress_pat rest with
      | PatScalar :: r' => PatScalar :: r'
      | r' => PatScalar :: r'
      end
  | PatAct a :: rest => PatAct a :: compress_pat rest
  end.

Lemma matches_pat_compress : forall p tr,
  matches_pat p tr -> matches_pat (compress_pat p) tr.
Proof.
  induction p as [|it p IH]; intros tr H; [exact H|].
  destruct it; cbn [compress_pat].
  - destruct H as (s & tr' & -> & Hs & Hrest).
    specialize (IH tr' Hrest).
    destruct (compress_pat p) as [|[|a] r'].
    + exists s, tr'; auto.
    + destruct IH as (s2 & tr2 & -> & Hs2 & Hrest2).
      exists (s ++ s2), tr2; rewrite app_assoc; repeat split; [rewrite forallb_app, Hs, Hs2; reflexivity | exact Hrest2].
    + exists s, tr'; auto.
  - destruct H as (tr' & -> & Hrest); exists tr'; split; [reflexivity | exact (IH tr' Hrest)].
Qed.

Fixpoint stmt_to_pat (cfg : async_check_cfg) (s : async_mlir_stmt) : option (list pat_item) :=
  if stmt_only_scalarb s then Some [PatScalar]
  else match s with
  | AsyncSeq a b =>
      match stmt_to_pat cfg a, stmt_to_pat cfg b with
      | Some la, Some lb => Some (compress_pat (la ++ lb))
      | _, _ => None
      end
  | AsyncBarrier _ => Some [PatAct (ActBarSync 0 [0] 128)]
  | AsyncNvvm (NvvmSmemStoreN _ dst _ _) =>
      Some [PatScalar; PatAct (ActGenericWrite 0 (acc_slot_index cfg dst 0))]
  | AsyncNvvm op => Some (map PatAct (lower_nvvm_op cfg [0] false 0 op))
  | _ => None
  end.

Lemma matches_pat_exact : forall l, matches_pat (map PatAct l) l.
Proof.
  induction l as [|a l IH]; cbn; [reflexivity | exists l; split; [reflexivity | exact IH]].
Qed.

Lemma stmt_to_pat_nvvm : forall cfg op,
  stmt_only_scalarb (AsyncNvvm op) = false ->
  (exists tg dst w0 ws, op = NvvmSmemStoreN tg dst w0 ws /\
     stmt_to_pat cfg (AsyncNvvm op) = Some [PatScalar; PatAct (ActGenericWrite 0 (acc_slot_index cfg dst 0))]) \/
  stmt_to_pat cfg (AsyncNvvm op) = Some (map PatAct (lower_nvvm_op cfg [0] false 0 op)).
Proof.
  intros cfg op H; destruct op; cbn in H; try discriminate; try (right; reflexivity).
  left; repeat eexists; reflexivity.
Qed.

Lemma stmt_to_pat_sound : forall s bo tc cfg p pat,
  stmt_to_pat cfg s = Some pat ->
  matches_pat pat (stmt_trace bf_hopper_threads bo tc cfg [0] false 0 p s).
Proof.
  fix IH 1.
  intros s bo tc cfg p pat H.
  destruct (stmt_only_scalarb s) eqn:Esc.
  - assert (Hp : stmt_to_pat cfg s = Some [PatScalar]) by (destruct s; cbn [stmt_to_pat]; try rewrite Esc; reflexivity).
    rewrite Hp in H; injection H as <-; cbn [matches_pat].
    exists (stmt_trace bf_hopper_threads bo tc cfg [0] false 0 p s), []; rewrite app_nil_r; repeat split;
      apply stmt_only_scalar_trace; exact Esc.
  - destruct s; try (cbn [stmt_only_scalarb] in Esc; discriminate);
      try (unfold stmt_to_pat in H; fold stmt_to_pat in H; rewrite Esc in H; discriminate).
    + destruct (stmt_to_pat_nvvm cfg op Esc) as [(tg & dst & w0 & ws & -> & Hp) | Hp].
      * rewrite Hp in H; injection H as <-; cbn [stmt_trace lower_nvvm_op flat_map matches_pat]; rewrite app_nil_r.
        exists (map (ActScalarRegRead 0) (map fst (smem_store_words w0 ws))),
               [ActGenericWrite 0 (acc_slot_index cfg dst 0)]; repeat split.
        -- apply forallb_map_scalar0; intro; reflexivity.
        -- exists []; split; reflexivity.
      * rewrite Hp in H; injection H as <-; exact (matches_pat_exact (lower_nvvm_op cfg [0] false 0 op)).
    + cbn [stmt_to_pat] in H; injection H as <-; cbn [stmt_trace bf_hopper_threads matches_pat];
        exists []; split; [reflexivity | reflexivity].
    + unfold stmt_to_pat in H; fold stmt_to_pat in H; rewrite Esc in H.
      destruct (stmt_to_pat cfg s1) as [la|] eqn:E1; [|discriminate].
      destruct (stmt_to_pat cfg s2) as [lb|] eqn:E2; [|discriminate].
      injection H as <-; cbn [stmt_trace].
      apply matches_pat_compress, matches_pat_app; [eapply IH; exact E1 | eapply IH; exact E2].
Qed.

Definition bf_hopper_init : epoch_state := init_epoch_state 1 2 (fun _ => 128).

Definition bf_hopper_pat : list pat_item :=
  [PatScalar;
   PatAct (ActGenericWrite 0 0);
   PatScalar;
   PatAct (ActGenericWrite 0 1);
   PatAct (ActFenceProxyAsync 0 false);
   PatAct (ActBarSync 0 [0] 128);
   PatScalar;
   PatAct (ActWgmmaFence 0);
   PatAct (ActWgmmaIssue 0 [0; 1] [0]);
   PatAct (ActWgmmaCommit 0);
   PatAct (ActWgmmaWait 0 0);
   PatScalar].

Lemma bf_hopper_pat_exact :
  stmt_to_pat bf_hopper_cfg (ext_flatten bf_hopper_stmt) = Some bf_hopper_pat.
Proof. vm_compute. reflexivity. Qed.

Lemma same_mod_touched_generic_write : forall s1 s2 sl s1',
  same_mod_touched s1 s2 ->
  epoch_step s1 (ActGenericWrite 0 sl) = Some s1' ->
  exists s2', epoch_step s2 (ActGenericWrite 0 sl) = Some s2' /\ same_mod_touched s1' s2'.
Proof.
  intros s1 s2 sl s1' Hsim Hs1.
  unfold epoch_step in *; rewrite <- (act_wf_same_mod_touched _ _ _ Hsim).
  destruct (act_wf s1 (ActGenericWrite 0 sl)); [|discriminate].
  destruct Hsim as (Hnr & Hns & Hth & Hro & Hsl & Hmb & Hba & Hsy & Hun).
  destruct (Hro 0) as (Hvc & Hcq & Hcp & Hwq & Hws & Hwr & Hbq & Hbp).
  unfold epoch_step_core in *; rewrite <- Hsl.
  assert (Hwr_eq : slot_writable_by (rs_vc (es_roles s2 0)) (es_slots s1 sl) =
                   slot_writable_by (rs_vc (es_roles s1 0)) (es_slots s1 sl)).
  { unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before, vc_happens_after.
    f_equal; [f_equal|].
    - destruct (sl_writer (es_slots s1 sl)) as [[r e]|]; [rewrite Hvc |]; reflexivity.
    - induction (sl_readers (es_slots s1 sl)) as [|[r e] tl IH]; [reflexivity | cbn; rewrite Hvc, IH; reflexivity]. }
  rewrite Hwr_eq.
  destruct (slot_writable_by (rs_vc (es_roles s1 0)) (es_slots s1 sl)); [|discriminate].
  injection Hs1 as <-; eexists; split; [reflexivity|].
  repeat split; intros;
    cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_syncs es_unfenced
         upd_role upd_slot upd_bar set_unfenced set_role_vc];
    try assumption; try reflexivity; try (apply Hth); try (apply Hsl); try (apply Hmb); try (apply Hba).
  - cbn [es_roles upd_role]; destruct (Nat.eqb_spec r 0); [subst r; unfold set_role_vc, vc_inc; cbn [rs_vc]; rewrite !Hvc; reflexivity | apply Hro].
  - cbn [es_roles upd_role]; destruct (Nat.eqb_spec r 0); [subst r; exact Hcq | apply Hro].
  - cbn [es_roles upd_role]; destruct (Nat.eqb_spec r 0); [subst r; exact Hcp | apply Hro].
  - cbn [es_roles upd_role]; destruct (Nat.eqb_spec r 0); [subst r; exact Hwq | apply Hro].
  - cbn [es_roles upd_role]; destruct (Nat.eqb_spec r 0); [subst r; exact Hws | apply Hro].
  - cbn [es_roles upd_role]; destruct (Nat.eqb_spec r 0); [subst r; exact Hwr | apply Hro].
  - cbn [es_roles upd_role]; destruct (Nat.eqb_spec r 0); [subst r; exact Hbq | apply Hro].
  - cbn [es_roles upd_role]; destruct (Nat.eqb_spec r 0); [subst r; exact Hbp | apply Hro].
  - cbn [es_slots upd_slot]; destruct (Nat.eqb_spec s sl); [subst s; unfold vc_inc; rewrite !Hvc; reflexivity | apply Hsl].
Qed.

Lemma same_mod_touched_upd_slot : forall s1 s2 sl v,
  same_mod_touched s1 s2 -> same_mod_touched (upd_slot s1 sl v) (upd_slot s2 sl v).
Proof.
  intros s1 s2 sl v (Hnr & Hns & Hth & Hro & Hsl & Hmb & Hba & Hsy & Hun).
  repeat split; intros;
    cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_syncs es_unfenced upd_slot];
    try assumption; try (apply Hth); try (apply Hmb); try (apply Hba);
    try (destruct (Hro r) as (A&B&C&D&E&F&G&H'); first [apply A | exact B | exact C | exact D | exact E | exact F | exact G | exact H']).
  destruct (Nat.eqb s sl); [reflexivity | apply Hsl].
Qed.

Lemma same_mod_touched_set_unfenced : forall s1 s2 u,
  same_mod_touched s1 s2 -> same_mod_touched (set_unfenced s1 u) (set_unfenced s2 u).
Proof.
  intros s1 s2 u (Hnr & Hns & Hth & Hro & Hsl & Hmb & Hba & Hsy & Hun).
  repeat split; intros;
    cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_syncs es_unfenced set_unfenced];
    try assumption; try reflexivity; try (apply Hth); try (apply Hsl); try (apply Hmb); try (apply Hba);
    try (destruct (Hro r) as (A&B&C&D&E&F&G&H'); first [apply A | exact B | exact C | exact D | exact E | exact F | exact G | exact H']).
Qed.

Lemma same_mod_touched_fold : forall A (f g : epoch_state -> A -> epoch_state) xs s1 s2,
  (forall a b x, same_mod_touched a b -> same_mod_touched (f a x) (g b x)) ->
  same_mod_touched s1 s2 ->
  same_mod_touched (fold_left f xs s1) (fold_left g xs s2).
Proof.
  intros A f g xs; induction xs as [|x xs IH]; intros s1 s2 Hf Hsim;
    [exact Hsim | cbn; apply IH; [exact Hf | apply Hf; exact Hsim]].
Qed.

Lemma same_mod_touched_fence_proxy : forall s1 s2 s1',
  same_mod_touched s1 s2 ->
  epoch_step s1 (ActFenceProxyAsync 0 false) = Some s1' ->
  exists s2', epoch_step s2 (ActFenceProxyAsync 0 false) = Some s2' /\ same_mod_touched s1' s2'.
Proof.
  intros s1 s2 s1' Hsim Hs1.
  unfold epoch_step in *; rewrite <- (act_wf_same_mod_touched _ _ _ Hsim).
  destruct (act_wf s1 (ActFenceProxyAsync 0 false)); [|discriminate].
  pose proof Hsim as Hsim0.
  destruct Hsim as (Hnr & Hns & Hth & Hro & Hsl & Hmb & Hba & Hsy & Hun).
  destruct (Hro 0) as (Hvc & _).
  unfold epoch_step_core in *; injection Hs1 as <-; eexists; split; [reflexivity|].
  rewrite <- Hun, <- Hns; apply same_mod_touched_set_unfenced.
  apply same_mod_touched_fold; [|exact Hsim0].
  intros a b x Hab; pose proof Hab as Hab0.
  destruct Hab as (_ & _ & _ & _ & Hab_sl & _).
  rewrite <- Hab_sl.
  destruct (sl_proxy (es_slots a x)); try exact Hab0.
  destruct (sl_writer (es_slots a x)) as [[wr we]|]; try exact Hab0.
  unfold vc_happens_after; rewrite Hvc.
  destruct (Nat.eqb wr 0 && (we <=? rs_vc (es_roles s2 0) wr)); [apply same_mod_touched_upd_slot |]; exact Hab0.
Qed.

Local Ltac solve_hro Hro r :=
  destruct (Hro r) as (?A&?B&?C&?D&?E&?F&?G&?H');
  first [apply A | exact B | exact C | exact D | exact E | exact F | exact G | exact H'].

Lemma same_mod_touched_bar0 : forall s1 s2 th s1',
  same_mod_touched s1 s2 ->
  epoch_step s1 (ActBarSync 0 [0] th) = Some s1' ->
  exists s2', epoch_step s2 (ActBarSync 0 [0] th) = Some s2' /\ same_mod_touched s1' s2'.
Proof.
  intros s1 s2 th s1' Hsim Hs1.
  unfold epoch_step in *; rewrite <- (act_wf_same_mod_touched _ _ _ Hsim).
  destruct (act_wf s1 (ActBarSync 0 [0] th)); [|discriminate].
  destruct Hsim as (Hnr & Hns & Hth & Hro & Hsl & Hmb & Hba & Hsy & Hun).
  destruct (Hro 0) as (Hvc0 & _).
  unfold epoch_step_core, bar_ok in *; rewrite <- Hba.
  destruct (match es_bars s1 0 with None => true | Some br => bar_rec_matches br [0] th end); [|discriminate].
  injection Hs1 as <-; eexists; split; [reflexivity|].
  unfold bar_sync_apply, bar_bind, log_sync; rewrite <- Hba; cbn [fold_left].
  destruct (es_bars s1 0);
    repeat split; intros;
      cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_syncs es_unfenced
           upd_role upd_slot upd_bar set_unfenced set_role_vc];
      try assumption; try reflexivity; try (apply Hth); try (apply Hsl); try (apply Hmb); try (apply Hba);
      try (rewrite Hsy; reflexivity);
      try (destruct (Nat.eqb b 0); [reflexivity | apply Hba]);
      (destruct (Nat.eqb_spec r 0);
       [subst r; cbn [Nat.eqb set_role_vc rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_bulk_queue rs_bulk_pending];
        unfold vc_join, vc_inc; cbn [Nat.eqb set_role_vc rs_vc]; rewrite ?Hvc0; try reflexivity; solve_hro Hro 0
       | solve_hro Hro r]).
Qed.

Lemma same_mod_touched_wgmma_fence : forall s1 s2 s1',
  same_mod_touched s1 s2 ->
  epoch_step s1 (ActWgmmaFence 0) = Some s1' ->
  exists s2', epoch_step s2 (ActWgmmaFence 0) = Some s2' /\
              same_mod_touched s1' s2' /\
              rs_wgmma_touched_regs (es_roles s2' 0) = [].
Proof.
  intros s1 s2 s1' Hsim Hs1.
  unfold epoch_step in *; rewrite <- (act_wf_same_mod_touched _ _ _ Hsim).
  destruct (act_wf s1 (ActWgmmaFence 0)); [|discriminate].
  destruct Hsim as (Hnr & Hns & Hth & Hro & Hsl & Hmb & Hba & Hsy & Hun).
  unfold epoch_step_core in *; injection Hs1 as <-; eexists; split; [reflexivity|].
  split; [|reflexivity].
  repeat split; intros;
    cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_syncs es_unfenced
         upd_role upd_slot upd_bar set_unfenced set_role_vc];
    try assumption; try reflexivity; try (apply Hth); try (apply Hsl); try (apply Hmb); try (apply Hba);
    (destruct (Nat.eqb_spec r 0); [subst r; cbn; solve_hro Hro 0 | solve_hro Hro r]).
Qed.

Lemma same_mod_touched_wgmma_issue : forall s1 s2 sm regs s1',
  same_mod_touched s1 s2 ->
  rs_wgmma_touched_regs (es_roles s2 0) = [] ->
  epoch_step s1 (ActWgmmaIssue 0 sm regs) = Some s1' ->
  exists s2', epoch_step s2 (ActWgmmaIssue 0 sm regs) = Some s2' /\ same_mod_touched s1' s2'.
Proof.
  intros s1 s2 sm regs s1' Hsim Ht2 Hs1.
  unfold epoch_step in *; rewrite <- (act_wf_same_mod_touched _ _ _ Hsim).
  destruct (act_wf s1 (ActWgmmaIssue 0 sm regs)); [|discriminate].
  destruct Hsim as (Hnr & Hns & Hth & Hro & Hsl & Hmb & Hba & Hsy & Hun).
  destruct (Hro 0) as (Hvc & Hcq & Hcp & Hwq & Hws & Hwr & Hbq & Hbp).
  unfold epoch_step_core in *.
  assert (Hro_t : forallb (fun reg => negb (nat_in_list reg (rs_wgmma_touched_regs (es_roles s2 0)))) regs = true)
    by (clear Hs1; rewrite Ht2; induction regs as [|? ? IH]; [reflexivity | cbn; exact IH]).
  assert (Hsm_eq : forallb (fun s => proxy_async_ok (sl_proxy (es_slots s2 s)) &&
                                     slot_owner_allows_wgmma (sl_owner (es_slots s2 s)) &&
                                     slot_has_visible_writer (rs_vc (es_roles s2 0)) (es_slots s2 s)) sm =
                   forallb (fun s => proxy_async_ok (sl_proxy (es_slots s1 s)) &&
                                     slot_owner_allows_wgmma (sl_owner (es_slots s1 s)) &&
                                     slot_has_visible_writer (rs_vc (es_roles s1 0)) (es_slots s1 s)) sm).
  { clear Hs1; induction sm as [|s tl IH]; [reflexivity | cbn; rewrite <- Hsl, IH; f_equal].
    unfold slot_has_visible_writer, vc_happens_after; destruct (sl_writer (es_slots s1 s)) as [[r e]|];
      [rewrite Hvc |]; reflexivity. }
  destruct (forallb (fun reg => negb (nat_in_list reg (rs_wgmma_touched_regs (es_roles s1 0)))) regs);
    [cbn [andb] in Hs1 | discriminate].
  destruct (forallb (fun s => proxy_async_ok (sl_proxy (es_slots s1 s)) &&
                              slot_owner_allows_wgmma (sl_owner (es_slots s1 s)) &&
                              slot_has_visible_writer (rs_vc (es_roles s1 0)) (es_slots s1 s)) sm) eqn:Hsm1; [|discriminate].
  injection Hs1 as <-; eexists; split; [cbn [epoch_step_core]; cbv zeta; rewrite Hro_t, Hsm_eq; reflexivity|].
  apply same_mod_touched_fold.
  - intros a b x Hab; pose proof Hab as Hab0; destruct Hab as (_&_&_&_&Hab_sl&_).
    rewrite <- Hab_sl; apply same_mod_touched_upd_slot; exact Hab0.
  - repeat split; intros;
      cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_syncs es_unfenced
           upd_role upd_slot upd_bar set_unfenced set_role_vc];
      try assumption; try reflexivity; try (apply Hth); try (apply Hsl); try (apply Hmb); try (apply Hba);
      (destruct (Nat.eqb_spec r 0); [subst r; cbn; rewrite ?Hvc, ?Hws, ?Hwr; try reflexivity; solve_hro Hro 0 | solve_hro Hro r]).
Qed.

Lemma same_mod_touched_wgmma_commit : forall s1 s2 s1',
  same_mod_touched s1 s2 ->
  epoch_step s1 (ActWgmmaCommit 0) = Some s1' ->
  exists s2', epoch_step s2 (ActWgmmaCommit 0) = Some s2' /\ same_mod_touched s1' s2'.
Proof.
  intros s1 s2 s1' Hsim Hs1.
  unfold epoch_step in *; rewrite <- (act_wf_same_mod_touched _ _ _ Hsim).
  destruct (act_wf s1 (ActWgmmaCommit 0)); [|discriminate].
  destruct Hsim as (Hnr & Hns & Hth & Hro & Hsl & Hmb & Hba & Hsy & Hun).
  destruct (Hro 0) as (Hvc & Hcq & Hcp & Hwq & Hws & Hwr & Hbq & Hbp).
  unfold epoch_step_core in *; injection Hs1 as <-; eexists; split; [reflexivity|].
  repeat split; intros;
    cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_syncs es_unfenced
         upd_role upd_slot upd_bar set_unfenced set_role_vc];
    try assumption; try reflexivity; try (apply Hth); try (apply Hsl); try (apply Hmb); try (apply Hba);
    (destruct (Nat.eqb_spec r 0);
     [subst r; cbn; try rewrite Hwq; try rewrite Hws; try rewrite Hwr; try reflexivity; solve_hro Hro 0 | solve_hro Hro r]).
Qed.

Lemma same_mod_touched_wgmma_wait : forall s1 s2 k s1',
  same_mod_touched s1 s2 ->
  epoch_step s1 (ActWgmmaWait 0 k) = Some s1' ->
  exists s2', epoch_step s2 (ActWgmmaWait 0 k) = Some s2' /\ same_mod_touched s1' s2'.
Proof.
  intros s1 s2 k s1' Hsim Hs1.
  unfold epoch_step in *; rewrite <- (act_wf_same_mod_touched _ _ _ Hsim).
  destruct (act_wf s1 (ActWgmmaWait 0 k)); [|discriminate].
  destruct Hsim as (Hnr & Hns & Hth & Hro & Hsl & Hmb & Hba & Hsy & Hun).
  destruct (Hro 0) as (Hvc & Hcq & Hcp & Hwq & Hws & Hwr & Hbq & Hbp).
  unfold epoch_step_core in *; injection Hs1 as <-; eexists; split; [reflexivity|].
  rewrite <- Hwq; apply same_mod_touched_fold.
  - intros a b x Hab; pose proof Hab as Hab0; destruct Hab as (_&_&_&_&Hab_sl&_).
    rewrite <- Hab_sl; unfold vc_inc; rewrite !Hvc; apply same_mod_touched_upd_slot; exact Hab0.
  - repeat split; intros;
      cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_syncs es_unfenced
           upd_role upd_slot upd_bar set_unfenced set_role_vc];
      try assumption; try reflexivity; try (apply Hth); try (apply Hsl); try (apply Hmb); try (apply Hba);
      (destruct (Nat.eqb_spec r 0);
       [subst r; cbn; unfold vc_inc; rewrite ?Hvc, ?Hwq; try reflexivity; solve_hro Hro 0 | solve_hro Hro r]).
Qed.

Definition bfh_s0 : epoch_state := bf_hopper_init.
Definition bfh_s1 : epoch_state := match epoch_step bfh_s0 (ActGenericWrite 0 0) with Some s => s | None => bfh_s0 end.
Definition bfh_s2 : epoch_state := match epoch_step bfh_s1 (ActGenericWrite 0 1) with Some s => s | None => bfh_s0 end.
Definition bfh_s3 : epoch_state := match epoch_step bfh_s2 (ActFenceProxyAsync 0 false) with Some s => s | None => bfh_s0 end.
Definition bfh_s4 : epoch_state := match epoch_step bfh_s3 (ActBarSync 0 [0] 128) with Some s => s | None => bfh_s0 end.
Definition bfh_s5 : epoch_state := match epoch_step bfh_s4 (ActWgmmaFence 0) with Some s => s | None => bfh_s0 end.
Definition bfh_s6 : epoch_state := match epoch_step bfh_s5 (ActWgmmaIssue 0 [0; 1] [0]) with Some s => s | None => bfh_s0 end.
Definition bfh_s7 : epoch_state := match epoch_step bfh_s6 (ActWgmmaCommit 0) with Some s => s | None => bfh_s0 end.
Definition bfh_s8 : epoch_state := match epoch_step bfh_s7 (ActWgmmaWait 0 0) with Some s => s | None => bfh_s0 end.

Lemma bfh_step01 : epoch_step bfh_s0 (ActGenericWrite 0 0) = Some bfh_s1. Proof. vm_compute; reflexivity. Qed.
Lemma bfh_step12 : epoch_step bfh_s1 (ActGenericWrite 0 1) = Some bfh_s2. Proof. vm_compute; reflexivity. Qed.
Lemma bfh_step23 : epoch_step bfh_s2 (ActFenceProxyAsync 0 false) = Some bfh_s3. Proof. vm_compute; reflexivity. Qed.
Lemma bfh_step34 : epoch_step bfh_s3 (ActBarSync 0 [0] 128) = Some bfh_s4. Proof. vm_compute; reflexivity. Qed.
Lemma bfh_step45 : epoch_step bfh_s4 (ActWgmmaFence 0) = Some bfh_s5. Proof. vm_compute; reflexivity. Qed.
Lemma bfh_step56 : epoch_step bfh_s5 (ActWgmmaIssue 0 [0; 1] [0]) = Some bfh_s6. Proof. vm_compute; reflexivity. Qed.
Lemma bfh_step67 : epoch_step bfh_s6 (ActWgmmaCommit 0) = Some bfh_s7. Proof. vm_compute; reflexivity. Qed.
Lemma bfh_step78 : epoch_step bfh_s7 (ActWgmmaWait 0 0) = Some bfh_s8. Proof. vm_compute; reflexivity. Qed.

Lemma same_mod_touched_mbars : forall s1 s2,
  same_mod_touched s1 s2 -> (forall m, es_mbars s1 m = None) -> (forall m, es_mbars s2 m = None).
Proof. intros s1 s2 (_&_&_&_&_&Hmb&_) H m; rewrite <- Hmb; apply H. Qed.

Theorem bf_hopper_one_role_safe : forall bo tc,
  bridge_safe bf_hopper_init (solo (bf_hopper_trace bo tc)) /\
  thread_settled (bf_hopper_trace bo tc).
Proof.
  intros bo tc; unfold bf_hopper_trace.
  pose proof (stmt_to_pat_sound _ bo tc bf_hopper_cfg [] _ bf_hopper_pat_exact) as Hpat.
  cbn [matches_pat bf_hopper_pat] in Hpat.
  destruct Hpat as (s0 & tr1 & -> & Hs0 & tr2 & -> & s1 & tr3 & -> & Hs1 & tr4 & -> &
                    tr5 & -> & tr6 & -> & s2 & tr7 & -> & Hs2 & tr8 & -> &
                    tr9 & -> & tr10 & -> & tr11 & -> & s3 & tr12 & -> & Hs3 & ->).
  rewrite app_nil_r.
  split.
  - apply solo_safe.
    eapply scalar0_solo_ok_app with (s0 := bfh_s0) (T := 128); try reflexivity; try (apply same_mod_touched_refl); try exact Hs0.
    intros st0 Hsim0.
    split; [eapply same_mod_touched_mbars; [exact Hsim0 | intro; reflexivity]|].
    split; [left; reflexivity|].
    destruct (same_mod_touched_generic_write _ _ _ _ Hsim0 bfh_step01) as (st1 & -> & Hsim1).
    exists st1; split; [reflexivity|].
    eapply scalar0_solo_ok_app with (s0 := bfh_s1) (T := 128); try reflexivity; try exact Hsim1; try exact Hs1.
    intros st1' Hsim1'.
    split; [eapply same_mod_touched_mbars; [exact Hsim1' | intro; reflexivity]|].
    split; [left; reflexivity|].
    destruct (same_mod_touched_generic_write _ _ _ _ Hsim1' bfh_step12) as (st2 & -> & Hsim2).
    exists st2; split; [reflexivity|].
    split; [eapply same_mod_touched_mbars; [exact Hsim2 | intro; reflexivity]|].
    split; [left; reflexivity|].
    destruct (same_mod_touched_fence_proxy _ _ _ Hsim2 bfh_step23) as (st3 & -> & Hsim3).
    exists st3; split; [reflexivity|].
    split; [eapply same_mod_touched_mbars; [exact Hsim3 | intro; reflexivity]|].
    split; [right; exists 0, 128; reflexivity|].
    destruct (same_mod_touched_bar0 _ _ _ _ Hsim3 bfh_step34) as (st4 & -> & Hsim4).
    exists st4; split; [reflexivity|].
    eapply scalar0_solo_ok_app with (s0 := bfh_s4) (T := 128); try reflexivity; try exact Hsim4; try exact Hs2.
    intros st4' Hsim4'.
    split; [eapply same_mod_touched_mbars; [exact Hsim4' | intro; reflexivity]|].
    split; [left; reflexivity|].
    destruct (same_mod_touched_wgmma_fence _ _ _ Hsim4' bfh_step45) as (st5 & -> & Hsim5 & Ht5).
    exists st5; split; [reflexivity|].
    split; [eapply same_mod_touched_mbars; [exact Hsim5 | intro; reflexivity]|].
    split; [left; reflexivity|].
    destruct (same_mod_touched_wgmma_issue _ _ _ _ _ Hsim5 Ht5 bfh_step56) as (st6 & -> & Hsim6).
    exists st6; split; [reflexivity|].
    split; [eapply same_mod_touched_mbars; [exact Hsim6 | intro; reflexivity]|].
    split; [left; reflexivity|].
    destruct (same_mod_touched_wgmma_commit _ _ _ Hsim6 bfh_step67) as (st7 & -> & Hsim7).
    exists st7; split; [reflexivity|].
    split; [eapply same_mod_touched_mbars; [exact Hsim7 | intro; reflexivity]|].
    split; [left; reflexivity|].
    destruct (same_mod_touched_wgmma_wait _ _ _ _ Hsim7 bfh_step78) as (st8 & -> & Hsim8).
    exists st8; split; [reflexivity|].
    rewrite <- (app_nil_r s3).
    eapply scalar0_solo_ok_app with (s0 := bfh_s8) (T := 128); try reflexivity; try exact Hsim8; try exact Hs3.
    intros st8' Hsim8'; split; [eapply same_mod_touched_mbars; [exact Hsim8' | intro; reflexivity] | exact I].
  - unfold thread_settled, thread_sync0.
    rewrite settle_run_app, (scalar0_settle_run _ _ Hs0); simpl.
    rewrite settle_run_app, (scalar0_settle_run _ _ Hs1); simpl.
    rewrite settle_run_app, (scalar0_settle_run _ _ Hs2); simpl.
    rewrite (scalar0_settle_run _ _ Hs3); discriminate.
Qed.

(** ** 3. Mechanical body printers *)
Definition bf_ampere_print_body (rp : normalized_primitive -> option string)
    (rt : normalized_type -> option string) (ind : string) : string :=
  print_async_mlir_stmt_with (ext_kernel_hook rp rt bf_ampere_rs) None ind bf_ampere_stmt.

Definition bf_hopper_print_body (rp : normalized_primitive -> option string)
    (rt : normalized_type -> option string) (ind : string) : string :=
  ext_preamble bf_hopper_rs bf_hopper_threads bf_hopper_plan ind
    (ext_validator_prog bf_hopper_stmt) AsyncSkip ++
  bf_hopper_desc_lines ind ++
  ext_print_ref_defs bf_hopper_rs ind None bf_hopper_stmt ++
  print_async_mlir_stmt_with (ext_kernel_hook rp rt bf_hopper_rs) None ind bf_hopper_stmt.
