(** * Sliding-window block-tap TF32 phase-convolution composite term (#1697, #1706 Wave 2 Slice 4)

    Builds the input-ring block-tap TF32 phase-convolution kernel of
    emit/Tf32PhaseBlockTapPrinter.v as a verified sliding-window 1-operand [cp.async] ring
    kernel ([bt_kernel]) with [nt = 256] threads (8 warps) and dynamic shared memory of
    [NSLOT = WIN + 2 * MROWS] row-slots:
    - [bk_init]: halo zero-fill across all [NSLOT] slots via [NvvmSmemStoreN] + 1 CTA-level
      [gpu.barrier];
    - per persistent tile ([bid .. tiles step grid]):
      - [bk_pro0]: prologue group 0 copying [WIN] rows into slots [0 .. WIN - 1] + [commit];
      - [bk_pro1]: prologue group 1 copying [MROWS] rows into slots [WIN .. WIN + MROWS - 1]
        (when [1 < NIT]) + [commit];
      - row-band loop [%itm = %c0 to NIT * MROWS step MROWS]:
        - [bk_it_g]: prefetch group copying [MROWS] rows into slots
          [(itm + WIN + MROWS) .. (itm + NSLOT - 1)] mod [NSLOT] (when [itm + 2*MROWS < NIT*MROWS])
          + [commit];
        - [nvvm.cp.async.wait.group 2], [gpu.barrier];
        - channel loop [%kc = %c0 to KC step %c1 iter_args(64 f32s)]: reads only slots
          [(itm + 0) .. (itm + WIN - 1)] mod [NSLOT] ([NvvmSmemLoadAt]), rounds A and packed-weight
          B fragments ([tf32-rna/v1]), and issues [nvvm.mma.sync] (m16n8k8);
        - [bk_ep]: direct register-to-global epilogue stores (64-bit [vector<2xf32>] when aligned,
          else scalar [memref.store]);
        - [gpu.barrier];
      - [nvvm.cp.async.wait.group 0], [gpu.barrier].

    Part 1 proves one-role [bridge_safe /\ thread_settled] directly over [AsyncRingOneRole.arun]
    and [PtxEpochBridge.settle_run] for every [0 < mrows <= win], every branch oracle [bo],
    and every trip-count oracle [tc] ([bt_gate_one_role]).
    Part 2 builds [tbt_kernel cfg] and exports [tbt_gate_one_role]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingOps FloatingConversions
  NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref LaunchContext EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncProjection AsyncEpochBridge AsyncRingOneRole AsyncSchedBlock AsyncVxKernel
  AsyncGenMonad Tf32ConvComposite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ============================================================================ *)
(** ** Part 1: Sliding-Window 1-Operand Trail Protocol ([bt_kernel])             *)
(** ============================================================================ *)

Definition bt_rcfg (nslot : nat) : async_check_cfg :=
  mk_async_check_cfg nslot [0] (fun _ => 0)
    (fun r it => (it + ssr_stage r) mod nslot)
    (fun m it => mr_id m + it mod nslot) (fun _ _ => false).

Record bt_kernel : Type := mk_bt_kernel {
  bk_init : async_mlir_stmt;
  bk_tile_iv : string; bk_tile_lo : string; bk_tile_up : string; bk_tile_st : string;
  bk_tile_pre : async_mlir_stmt;
  bk_pro0 : async_mlir_stmt;
  bk_pro1 : async_mlir_stmt;
  bk_it_iv : string; bk_it_up : string; bk_it_st : string;
  bk_it_g : async_mlir_stmt;
  bk_kc_iv : string; bk_kc_up : string; bk_kc_args : list loop_arg; bk_kc_body : async_mlir_stmt;
  bk_ep : async_mlir_stmt }.

Section SlidingProof.
Variable mrows win nt : nat.
Hypothesis Hmrows : 0 < mrows.
Hypothesis Hwin : mrows <= win.
Hypothesis Hnt : layout_okb 1 (fun _ => nt) = true.

Let nslot : nat := win + 2 * mrows.
Local Lemma Hnslot : 0 < nslot.
Proof. unfold nslot. lia. Qed.

Local Notation tr bo tc it p s := (stmt_trace (fun _ => nt) bo tc (bt_rcfg nslot) [0] false it p s).
Local Notation rbar := (AsyncRingOneRole.rbar (nt + 0)).
Local Notation arun := (AsyncRingOneRole.arun nslot nslot (nt + 0)).

(** *** Decidable shape predicates for [bt_kernel] *)

(** Whether [s] is a halo initialization: scalar ops and [NvvmSmemStoreN] / [AsyncSmemStore]
    into buffer 0 slots, ending with [sbar], writing each slot [0 .. nslot - 1] exactly once. *)
Fixpoint bt_init_writes (s : async_mlir_stmt) : option (list nat) :=
  match s with
  | AsyncSkip | AsyncPrim _ | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _) => Some []
  | AsyncSmemStore _ _ r _ | AsyncNvvm (NvvmSmemStoreN _ r _ _) =>
      if Nat.eqb (ssr_buf r) 0 && Nat.ltb (ssr_stage r) nslot then Some [ssr_stage r] else None
  | AsyncSeq x y =>
      match bt_init_writes x, bt_init_writes y with Some a, Some b => Some (a ++ b) | _, _ => None end
  | _ => None
  end.

Definition bt_init_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq body (AsyncBarrier BinNums.N0) =>
      match bt_init_writes body with
      | Some ws => nat_list_eqb ws (seq 0 nslot)
      | None => false
      end
  | _ => false
  end.

(** Copy of a single slot [mk_smem_slot_ref 0 d]: scalar work + one [cp.async] into [(0, d)],
    or a uniform branch between two copies of the same slot [(0, d)]. *)
Fixpoint bt_copy_one_okb (d : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncNvvm (NvvmCpAsyncSharedGlobalN _ r _ _) | AsyncNvvm (NvvmCpAsyncSharedGlobal r _ _ _ _) =>
      Nat.eqb (ssr_buf r) 0 && Nat.eqb (ssr_stage r) d
  | AsyncSeq x y =>
      (sc_okb x && bt_copy_one_okb d y) || (bt_copy_one_okb d x && sc_okb y)
  | AsyncBranchIf _ x (Some y) => bt_copy_one_okb d x && bt_copy_one_okb d y
  | _ => false
  end.

(** Sequence of copies of consecutive slots [lo, lo + 1, ..., lo + cnt - 1]. *)
Fixpoint bt_copy_seq_okb (lo cnt : nat) (s : async_mlir_stmt) : bool :=
  match cnt with
  | 0 => sc_okb s
  | 1 => bt_copy_one_okb lo s
  | S cnt' =>
      match s with
      | AsyncSeq x y => bt_copy_one_okb lo x && bt_copy_seq_okb (S lo) cnt' y
      | _ => false
      end
  end.

(** A commit group over slots [[lo, lo + cnt)]: either unconditional [body; commit],
    or [pre; if c then body; commit], or [if c then body else skip; commit]. *)
Fixpoint bt_grp_okb (lo cnt : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq x (AsyncNvvm NvvmCpAsyncCommitGroup) =>
      match x with
      | AsyncBranchIf _ t None => bt_copy_seq_okb lo cnt t
      | AsyncBranchIf _ t (Some e) => bt_copy_seq_okb lo cnt t && sc_okb e
      | _ => bt_copy_seq_okb lo cnt x
      end
  | AsyncSeq x y => sc_okb x && bt_grp_okb lo cnt y
  | _ => false
  end.

(** Reads inside the channel loop: scalar ops and SMEM loads ONLY from buffer 0 stages [< win]. *)
Fixpoint bt_rd_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSkip | AsyncPrim _ | AsyncNvvm (NvvmMmaSync _ _ _ _ _ _)
  | AsyncNvvm (NvvmMmaSyncU _ _ _ _ _ _ _) | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _)
  | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _)
  | AsyncNvvm (NvvmHwExpF32 _ _) | AsyncNvvm (NvvmHwDivF32 _ _ _)
  | AsyncNvvm (NvvmShflBflyF32 _ _ _) => true
  | AsyncNvvm (NvvmLdMatrix _ r _ _) | AsyncSmemLoad _ _ r _
  | AsyncNvvm (NvvmLdMatrixAt _ _ r _ _) | AsyncNvvm (NvvmSmemLoadAt _ _ r _) =>
      Nat.eqb (ssr_buf r) 0 && Nat.ltb (ssr_stage r) win
  | AsyncSeq x y => bt_rd_okb x && bt_rd_okb y
  | AsyncBranchIf _ x eo => bt_rd_okb x && match eo with Some y => bt_rd_okb y | None => true end
  | AsyncLocalIf _ x => sc_okb x
  | AsyncBranchIfV _ _ x y => bt_rd_okb x && bt_rd_okb y
  | _ => false
  end.

Definition bt_okb (k : bt_kernel) : bool :=
  bt_init_okb (bk_init k) &&
  sc_okb (bk_tile_pre k) &&
  bt_grp_okb 0 win (bk_pro0 k) &&
  bt_grp_okb win mrows (bk_pro1 k) &&
  bt_grp_okb (win + mrows) mrows (bk_it_g k) &&
  bt_rd_okb (bk_kc_body k) &&
  sc_okb (bk_ep k).

(** *** Action trace of [bt_kernel] *)
Section Trace.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.

Definition bt_it_trace (p : list nat) (k : bt_kernel) (it : nat) : list epoch_action :=
  let pos := it * mrows in
  tr bo tc pos (p ++ [it; 0]) (bk_it_g k) ++
  [ActCpAsyncWait 0 2; rbar] ++
  concat (map (fun kc => tr bo tc pos (p ++ [it; 1; kc]) (bk_kc_body k)) (seq 0 (tc (p ++ [it; 1])))) ++
  tr bo tc pos (p ++ [it; 2]) (bk_ep k) ++
  [rbar].

Definition bt_tile_trace (p : list nat) (k : bt_kernel) (t : nat) : list epoch_action :=
  tr bo tc 0 (p ++ [t; 0]) (bk_tile_pre k) ++
  tr bo tc 0 (p ++ [t; 1]) (bk_pro0 k) ++
  tr bo tc 0 (p ++ [t; 2]) (bk_pro1 k) ++
  concat (map (bt_it_trace (p ++ [t; 3]) k) (seq 0 (tc (p ++ [t; 3])))) ++
  [ActCpAsyncWait 0 0; rbar].

Definition bt_trace (k : bt_kernel) : list epoch_action :=
  tr bo tc 0 [0] (bk_init k) ++
  concat (map (bt_tile_trace [1] k) (seq 0 (tc [1]))).

(** *** Modular arithmetic helper: distinct offsets [< nslot] map to distinct slots *)
Lemma mod_add_inj : forall pos a b, a < nslot -> b < nslot -> (pos + a) mod nslot = (pos + b) mod nslot -> a = b.
Proof.
  intros pos a b Ha Hb Heq.
  assert (Hpos : pos mod nslot < nslot) by (apply Nat.mod_upper_bound; pose proof Hnslot; lia).
  rewrite <- (Nat.Div0.add_mod_idemp_l pos a nslot) in Heq.
  rewrite <- (Nat.Div0.add_mod_idemp_l pos b nslot) in Heq.
  set (p := pos mod nslot) in *.
  destruct (Nat.lt_ge_cases (p + a) nslot) as [La|La];
  destruct (Nat.lt_ge_cases (p + b) nslot) as [Lb|Lb].
  - rewrite !Nat.mod_small in Heq by lia. lia.
  - rewrite Nat.mod_small in Heq by lia.
    replace (p + b) with (nslot + (p + b - nslot)) in Heq by lia.
    rewrite Nat.Div0.add_mod, Nat.Div0.mod_same, Nat.add_0_l, Nat.Div0.mod_mod, Nat.mod_small in Heq by lia. lia.
  - rewrite (Nat.mod_small (p + b)) in Heq by lia.
    replace (p + a) with (nslot + (p + a - nslot)) in Heq by lia.
    rewrite Nat.Div0.add_mod, Nat.Div0.mod_same, Nat.add_0_l, Nat.Div0.mod_mod, Nat.mod_small in Heq by lia. lia.
  - replace (p + a) with (nslot + (p + a - nslot)) in Heq by lia.
    replace (p + b) with (nslot + (p + b - nslot)) in Heq by lia.
    rewrite (Nat.Div0.add_mod nslot (p + a - nslot)), (Nat.Div0.add_mod nslot (p + b - nslot)) in Heq.
    rewrite !Nat.Div0.mod_same, !Nat.add_0_l, !Nat.Div0.mod_mod, !Nat.mod_small in Heq by lia. lia.
Qed.

(** Slot belongs to modular window [[pos + lo, pos + lo + cnt) mod nslot]. *)
Definition in_win (pos lo cnt : nat) (s : slot_id) : Prop :=
  exists i, i < cnt /\ s = (pos + lo + i) mod nslot.

Lemma in_win_lt : forall pos lo cnt s, in_win pos lo cnt s -> s < nslot.
Proof. intros pos lo cnt s (i & _ & ->). apply Nat.mod_upper_bound. pose proof Hnslot. lia. Qed.

Lemma in_win_disjoint : forall pos lo1 c1 lo2 c2 s,
  lo1 + c1 <= lo2 -> lo2 + c2 <= nslot -> in_win pos lo1 c1 s -> ~ in_win pos lo2 c2 s.
Proof.
  intros pos lo1 c1 lo2 c2 s H12 H2n (i & Hi & E1) (j & Hj & E2).
  rewrite E1 in E2. rewrite <- !Nat.add_assoc in E2.
  apply mod_add_inj in E2; lia.
Qed.

Lemma in_win_mono : forall pos lo1 c1 lo2 c2 s,
  lo2 <= lo1 -> lo1 + c1 <= lo2 + c2 -> in_win pos lo1 c1 s -> in_win pos lo2 c2 s.
Proof.
  intros pos lo1 c1 lo2 c2 s Hlo Hhi (i & Hi & E).
  exists (lo1 - lo2 + i). split; [lia|]. rewrite E. f_equal. lia.
Qed.

Lemma in_win_shift : forall pos lo cnt k s,
  in_win pos (lo + k) cnt s <-> in_win (pos + k) lo cnt s.
Proof.
  intros pos lo cnt k s. split; intros (i & Hi & ->); exists i; (split; [exact Hi|f_equal; lia]).
Qed.

(** *** Scalar and read statement lemmas *)
Lemma prim_sc_bt : forall pr, forallb is_sc (lower_prim_actions [0] pr) = true.
Proof.
  intros pr. unfold lower_prim_actions. cbn. rewrite app_nil_r, forallb_app.
  apply andb_true_intro. split; apply forallb_forall; intros x Hx; apply in_map_iff in Hx as (y & <- & _); reflexivity.
Qed.

Lemma bt_tr_sc : forall s it path, sc_okb s = true -> forallb is_sc (tr bo tc it path s) = true.
Proof.
  intro s. induction s as [pr|op|dst pt sl w|v pt sl w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros it path Hok; cbn [sc_okb] in Hok; try discriminate; cbn [stmt_trace].
  - apply prim_sc_bt.
  - destruct op; try discriminate; cbn [lower_nvvm_op]; try reflexivity;
      cbn [app]; rewrite ?app_nil_r, ?forallb_app; repeat apply andb_true_intro;
      try apply forallb_forall; intros x Hx;
      repeat (apply in_app_iff in Hx as [Hx|Hx]);
      try (apply in_map_iff in Hx as (y & <- & _); reflexivity);
      try (destruct Hx as [<-|[]]; reflexivity);
      try (destruct Hx as [<-|[<-|[]]]; reflexivity);
      try (cbn in Hx; contradiction).
  - apply andb_prop in Hok as [H1 H2]. destruct (bo path); [exact (IHt _ _ H1)|destruct eo as [eb|]; [exact (IHe _ _ H2)|reflexivity]].
  - apply andb_prop in Hok as [H1 H2]. rewrite forallb_app, (IHs1 _ _ H1), (IHs2 _ _ H2). reflexivity.
  - reflexivity.
  - exact (IHb _ _ Hok).
  - apply andb_prop in Hok as [H1 H2]. destruct (bo path); rewrite forallb_app, prim_sc_bt, andb_true_r;
      [exact (IHt _ _ H1)|exact (IHe _ _ H2)].
Qed.

Lemma bt_tr_rd : forall s pos path, bt_rd_okb s = true ->
  forall a, In a (tr bo tc pos path s) ->
    is_sc a = true \/ exists d, d < win /\ a = ActGenericRead 0 ((pos + d) mod nslot).
Proof.
  intro s. induction s as [pr|op|dst pt sl w|v pt sl w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros pos path Hok a Ha; cbn [bt_rd_okb] in Hok; try discriminate; cbn [stmt_trace] in Ha.
  - left. pose proof (prim_sc_bt pr) as Hp. rewrite forallb_forall in Hp. exact (Hp a Ha).
  - destruct op; try discriminate; cbn [lower_nvvm_op] in Ha; try contradiction.
    + apply andb_prop in Hok as [_ Hd]. apply Nat.ltb_lt in Hd.
      cbn [In] in Ha. destruct Ha as [<-|[]]. right. exists (ssr_stage src_slot). split; [exact Hd|reflexivity].
    + apply andb_prop in Hok as [_ Hd]. apply Nat.ltb_lt in Hd.
      cbn [flat_map app] in Ha. rewrite ?app_nil_r in Ha. destruct Ha as [<-|Ha].
      * right. exists (ssr_stage src_slot). split; [exact Hd|reflexivity].
      * left. apply in_map_iff in Ha as (y & <- & _); reflexivity.
    + left. cbn [flat_map app] in Ha. rewrite ?app_nil_r in Ha.
      apply in_app_iff in Ha as [Ha|Ha]; apply in_map_iff in Ha as (y & <- & _); reflexivity.
    + left. cbn [flat_map app] in Ha. destruct Ha as [<-|[<-|[<-|[]]]]; reflexivity.
    + left. cbn [flat_map app] in Ha. rewrite ?app_nil_r in Ha. apply in_map_iff in Ha as (y & <- & _); reflexivity.
    + apply andb_prop in Hok as [_ Hd]. apply Nat.ltb_lt in Hd.
      cbn [flat_map app] in Ha. destruct Ha as [<-|[<-|[]]]; [right; exists (ssr_stage src_slot); split; [exact Hd|reflexivity]|left; reflexivity].
    + left. cbn [flat_map app] in Ha. destruct Ha as [<-|[<-|[]]]; reflexivity.
    + left. cbn [flat_map app] in Ha. destruct Ha as [<-|[<-|[<-|[]]]]; reflexivity.
    + left. cbn [flat_map app] in Ha. destruct Ha as [<-|[<-|[]]]; reflexivity.
  - apply andb_prop in Hok as [_ Hd]. apply Nat.ltb_lt in Hd.
    destruct Ha as [<-|[]]. right. exists (ssr_stage sl). split; [exact Hd|reflexivity].
  - apply andb_prop in Hok as [H1 H2]. destruct (bo path); [exact (IHt _ _ H1 _ Ha)|].
    destruct eo as [eb|]; [exact (IHe _ _ H2 _ Ha)|contradiction].
  - apply andb_prop in Hok as [H1 H2]. apply in_app_iff in Ha as [Ha|Ha]; [exact (IHs1 _ _ H1 _ Ha)|exact (IHs2 _ _ H2 _ Ha)].
  - contradiction.
  - left. pose proof (bt_tr_sc b pos (path ++ [0]) Hok) as Hsc. rewrite forallb_forall in Hsc. exact (Hsc a Ha).
  - apply andb_prop in Hok as [H1 H2]. destruct (bo path); apply in_app_iff in Ha as [Ha|Ha].
    + exact (IHt _ _ H1 _ Ha).
    + left. pose proof (prim_sc_bt (brv_carry_prim br_then rs)) as Hp. rewrite forallb_forall in Hp. exact (Hp a Ha).
    + exact (IHe _ _ H2 _ Ha).
    + left. pose proof (prim_sc_bt (brv_carry_prim br_else rs)) as Hp. rewrite forallb_forall in Hp. exact (Hp a Ha).
Qed.

(** *** Abstract-machine lemmas over [arun nslot nslot (nt + 0)] *)
Local Lemma Hnt0 : layout_okb 1 (fun _ => nt + 0) = true.
Proof. rewrite Nat.add_0_r. exact Hnt. Qed.

Lemma arun_all_sc : forall l a, forallb is_sc l = true -> arun a l = Some a.
Proof.
  induction l as [|x l IH]; intros a H; [reflexivity|].
  cbn [forallb] in H. apply andb_prop in H as [Hx Hl].
  cbn [AsyncRingOneRole.arun].
  destruct x; try discriminate Hx; cbn [astep]; destruct r; try discriminate Hx; exact (IH a Hl).
Qed.

Lemma settle_all_sc : forall l t, forallb is_sc l = true -> settle_run t l = Some t.
Proof.
  induction l as [|x l IH]; intros t H; [reflexivity|].
  cbn [forallb] in H. apply andb_prop in H as [Hx Hl].
  cbn [settle_run]. destruct t. destruct x; try discriminate Hx; cbn [settle_step]; exact (IH _ Hl).
Qed.

Lemma arun_app_bt : forall xs ys a,
  arun a (xs ++ ys) = match arun a xs with Some a' => arun a' ys | None => None end.
Proof. exact (arun_app nslot nslot (nt + 0)). Qed.

(** After [bt_init_okb], all [nslot] slots are available, queue and pending are empty, and state is settled. *)
Lemma bt_init_writes_step : forall s p ws,
  bt_init_writes s = Some ws ->
  (forall d, In d ws -> d < nslot) /\
  (forall a, aq a = [] -> ap a = [] -> length (aav a) = nslot ->
     exists a', arun a (tr bo tc 0 p s) = Some a' /\ aq a' = [] /\ ap a' = [] /\
       length (aav a') = nslot /\
       (forall k, k < nslot -> nth k (aav a') false = true <-> nth k (aav a) false = true \/ In k ws)) /\
  (forall t, ts_l t = false -> ts_r t = [] -> (forall x, In x ws -> nat_in_list x (ts_w t) = false) -> NoDup ws ->
     exists t', settle_run t (tr bo tc 0 p s) = Some t' /\
       ts_l t' = false /\ ts_r t' = [] /\
       (forall x, nat_in_list x (ts_w t') = true <-> In x ws \/ nat_in_list x (ts_w t) = true)).
Proof.
  intro s. induction s as [pr|op|dst pt sl w|v pt sl w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros path ws Hok; cbn [bt_init_writes] in Hok; try discriminate.
  - injection Hok as <-. repeat split.
    + intros d [].
    + intros a Hq Hp Hl. exists a. cbn [stmt_trace]. rewrite (arun_all_sc _ a (prim_sc_bt pr)).
      repeat split; try reflexivity; try assumption; cbn [In]; tauto.
    + intros t Hl Hr _ _. exists t. cbn [stmt_trace].
      rewrite (settle_all_sc _ t (prim_sc_bt pr)). repeat split; try reflexivity; try assumption; cbn [In]; tauto.
  - destruct op; try discriminate.
    + injection Hok as <-. repeat split; [intros d []| |].
      * intros a Hq Hp Hl. exists a.
        rewrite (arun_all_sc _ a (bt_tr_sc (AsyncNvvm (NvvmGlobalPtr dst mref mty mtext off)) 0 path eq_refl)).
        repeat split; try reflexivity; try assumption; cbn [In]; tauto.
      * intros t Hl Hr _ _. exists t.
        rewrite (settle_all_sc _ t (bt_tr_sc (AsyncNvvm (NvvmGlobalPtr dst mref mty mtext off)) 0 path eq_refl)).
        repeat split; try reflexivity; try assumption; cbn [In]; tauto.
    + destruct (Nat.eqb (ssr_buf dst_slot) 0 && Nat.ltb (ssr_stage dst_slot) nslot) eqn:Eb; [|discriminate].
      apply andb_prop in Eb as [_ Hd]. apply Nat.ltb_lt in Hd. injection Hok as <-.
      repeat split.
      * intros d [<-|[]]; exact Hd.
      * intros a Hq Hp Hl.
        cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bt_rcfg].
        rewrite app_nil_r, Nat.add_0_l, (Nat.mod_small (ssr_stage dst_slot) nslot Hd).
        rewrite arun_app_bt.
        assert (Hfm : forallb is_sc (map (ActScalarRegRead 0) (map fst (smem_store_words w0 ws0))) = true).
        { clear. induction (map fst (smem_store_words w0 ws0)) as [|x l IH]; [reflexivity|exact IH]. }
        rewrite (arun_all_sc _ a Hfm). cbn [AsyncRingOneRole.arun]. unfold astep, ainf.
        rewrite Hq, Hp, (proj2 (Nat.ltb_lt _ _) Hd). cbn.
        exists (mk_astate [] [] (set_av (aav a) (ssr_stage dst_slot)) (av a)).
        split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [cbn; rewrite length_set_av; exact Hl|]]]].
        intros k Hk. cbn. rewrite nth_set_av. split; [intros [A|[-> _]]; [left; exact A|right; left; reflexivity]|
             intros [A|[->|[]]]; [left; exact A|right; split; [reflexivity|lia]]].
      * intros t Hl Hr Hnw _.
        cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bt_rcfg].
        rewrite app_nil_r, Nat.add_0_l, (Nat.mod_small (ssr_stage dst_slot) nslot Hd).
        rewrite settle_run_app.
        assert (Hsc : forallb is_sc (map (ActScalarRegRead 0) (map fst (smem_store_words w0 ws0))) = true).
        { clear. induction (map fst (smem_store_words w0 ws0)) as [|x l IH]; [reflexivity|exact IH]. }
        rewrite (settle_all_sc _ t Hsc).
        destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk]; cbn [ts_l ts_r ts_w] in *.
        subst tl trd. cbn [settle_run settle_step no_slot_of forallb negb].
        rewrite (Hnw _ (or_introl eq_refl)). cbn.
        eexists. split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]. intros x. cbn [nat_in_list ts_w].
        destruct (Nat.eqb_spec x (ssr_stage dst_slot)) as [->|Hne]; cbn; [split; [intros _; left; left; reflexivity|intros _; rewrite Nat.eqb_refl; reflexivity]|].
        rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn.
        split; [intros Hx; right; exact Hx|intros [[E|[]]|Hx]; [congruence|exact Hx]].
  - destruct (Nat.eqb (ssr_buf sl) 0 && Nat.ltb (ssr_stage sl) nslot) eqn:Eb; [|discriminate].
    apply andb_prop in Eb as [_ Hd]. apply Nat.ltb_lt in Hd. injection Hok as <-.
    repeat split.
    + intros d [<-|[]]; exact Hd.
    + intros a Hq Hp Hl. cbn [stmt_trace map acc_slot_index bt_rcfg AsyncRingOneRole.arun]. unfold astep, ainf.
      rewrite Nat.add_0_l, (Nat.mod_small _ _ Hd), Hq, Hp, (proj2 (Nat.ltb_lt _ _) Hd). cbn.
      exists (mk_astate [] [] (set_av (aav a) (ssr_stage sl)) (av a)).
      split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [cbn; rewrite length_set_av; exact Hl|]]]].
      intros k Hk. cbn. rewrite nth_set_av. split; [intros [A|[-> _]]; [left; exact A|right; left; reflexivity]|
          intros [A|[->|[]]]; [left; exact A|right; split; [reflexivity|lia]]].
    + intros t Hl Hr Hnw _. cbn [stmt_trace map acc_slot_index bt_rcfg]. rewrite Nat.add_0_l, (Nat.mod_small _ _ Hd).
      destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk]; cbn [ts_l ts_r ts_w] in *.
      subst tl trd. cbn [settle_run settle_step no_slot_of forallb negb].
      rewrite (Hnw _ (or_introl eq_refl)). cbn.
      eexists. split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]. intros x. cbn [nat_in_list ts_w].
      destruct (Nat.eqb_spec x (ssr_stage sl)) as [->|Hne]; cbn; [split; [intros _; left; left; reflexivity|intros _; rewrite Nat.eqb_refl; reflexivity]|].
      rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn.
      split; [intros Hx; right; exact Hx|intros [[E|[]]|Hx]; [congruence|exact Hx]].
  - destruct (bt_init_writes s1) as [w1|] eqn:E1; [|discriminate].
    destruct (bt_init_writes s2) as [w2|] eqn:E2; [|discriminate].
    injection Hok as <-.
    destruct (IHs1 (path ++ [0]) w1 eq_refl) as (Hd1 & Ha1 & Ht1).
    destruct (IHs2 (path ++ [1]) w2 eq_refl) as (Hd2 & Ha2 & Ht2).
    repeat split.
    + intros d Hin. apply in_app_iff in Hin as [Hin|Hin]; [exact (Hd1 _ Hin)|exact (Hd2 _ Hin)].
    + intros a Hq Hp Hl. cbn [stmt_trace]. rewrite arun_app_bt.
      destruct (Ha1 a Hq Hp Hl) as (a1 & Er1 & Hq1 & Hp1 & Hl1 & Hv1). rewrite Er1.
      destruct (Ha2 a1 Hq1 Hp1 Hl1) as (a2 & Er2 & Hq2 & Hp2 & Hl2 & Hv2). rewrite Er2.
      exists a2. split; [reflexivity|split; [exact Hq2|split; [exact Hp2|split; [exact Hl2|]]]].
      intros k Hk. rewrite (Hv2 k Hk), (Hv1 k Hk), in_app_iff. tauto.
    + intros t Hl Hr Hnw Hnd. cbn [stmt_trace]. rewrite settle_run_app.
      assert (Hnd1 : NoDup w1 /\ NoDup w2 /\ forall x, In x w1 -> ~ In x w2).
      { clear -Hnd. induction w1 as [|x w1 IH]; cbn in Hnd.
        - repeat split; [constructor|exact Hnd|intros ? []].
        - inversion Hnd as [|? ? Hni Hnd']; subst.
          destruct (IH Hnd') as (A & B & C). repeat split.
          + constructor; [intros H1; apply Hni, in_or_app; left; exact H1|exact A].
          + exact B.
          + intros y [<-|Hy] H2; [apply Hni, in_or_app; right; exact H2|exact (C y Hy H2)]. }
      destruct Hnd1 as (N1 & N2 & Hdisj).
      destruct (Ht1 t Hl Hr (fun x Hx => Hnw x (in_or_app _ _ _ (or_introl Hx))) N1) as (t1 & Er1 & Hl1 & Hr1 & Hw1).
      rewrite Er1.
      assert (Hnw2 : forall x, In x w2 -> nat_in_list x (ts_w t1) = false).
      { intros x Hx. destruct (nat_in_list x (ts_w t1)) eqn:Ex; [|reflexivity].
        apply Hw1 in Ex as [H1|H2].
        - exfalso. exact (Hdisj x H1 Hx).
        - rewrite (Hnw x (in_or_app _ _ _ (or_intror Hx))) in H2. discriminate. }
      destruct (Ht2 t1 Hl1 Hr1 Hnw2 N2) as (t2 & Er2 & Hl2 & Hr2 & Hw2). rewrite Er2.
      exists t2. split; [reflexivity|split; [exact Hl2|split; [exact Hr2|]]].
      intros x. rewrite Hw2, Hw1, in_app_iff. tauto.
  - injection Hok as <-. repeat split; [intros d []| |].
    + intros a Hq Hp Hl. exists a. repeat split; try reflexivity; try assumption; cbn [In]; tauto.
    + intros t Hl Hr _ _. exists t. repeat split; try reflexivity; try assumption; cbn [In]; tauto.
Qed.

Lemma bt_init_run : forall s, bt_init_okb s = true ->
  (exists a, arun (a0 nslot) (tr bo tc 0 [0] s) = Some a /\ aq a = [] /\ ap a = [] /\
     length (aav a) = nslot /\ (forall k, k < nslot -> nth k (aav a) false = true)) /\
  (exists t, settle_run thread_sync0 (tr bo tc 0 [0] s) = Some t /\ settled_at t).
Proof.
  intros s H. unfold bt_init_okb in H.
  destruct s as [| | | | | | | |body b| | |]; try discriminate.
  destruct b as [| | | |nb| | | | | | |]; try discriminate. destruct nb; [|discriminate].
  destruct (bt_init_writes body) as [ws|] eqn:Ew; [|discriminate].
  apply nat_list_eqb_eq in H. subst ws.
  destruct (bt_init_writes_step body ([0] ++ [0]) (seq 0 nslot) Ew) as (_ & Ha & Ht).
  cbn [stmt_trace]. split.
  - rewrite arun_app_bt.
    destruct (Ha (a0 nslot) eq_refl eq_refl (repeat_length false nslot)) as (a1 & E1 & Hq1 & Hp1 & Hl1 & Hv1).
    rewrite E1. cbn [AsyncRingOneRole.arun astep]. rewrite !Nat.eqb_refl. cbn.
    exists (mk_astate (aq a1) (ap a1) (aav a1) (vbar (av a1))).
    split; [reflexivity|split; [exact Hq1|split; [exact Hp1|split; [exact Hl1|]]]].
    intros k Hk. cbn. apply Hv1; [exact Hk|]. right. apply in_seq. lia.
  - rewrite settle_run_app.
    destruct (Ht thread_sync0 eq_refl eq_refl (fun _ _ => eq_refl) (seq_NoDup nslot 0)) as (t1 & E1 & _).
    rewrite E1. destruct t1; cbn [settle_run settle_step]. eexists. split; [reflexivity|repeat split].
Qed.

(** *** Copy-group lemmas *)
Lemma bt_copy_one_run : forall s pos p d a,
  bt_copy_one_okb d s = true -> d < nslot ->
  nat_in_list ((pos + d) mod nslot) (ainf a) = false ->
  arun a (tr bo tc pos p s) = Some (mk_astate (aq a) ((pos + d) mod nslot :: ap a) (aav a) (av a)).
Proof.
  intro s. induction s as [pr|op|dst pt sl w|v pt sl w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros pos path d a Hok Hd Hf; cbn [bt_copy_one_okb] in Hok; try discriminate.
  - destruct op; try discriminate; apply andb_prop in Hok as [Hb Hs]; apply Nat.eqb_eq in Hb; apply Nat.eqb_eq in Hs;
      cbn [stmt_trace lower_nvvm_op map acc_slot_index bt_rcfg AsyncRingOneRole.arun]; unfold astep; rewrite Hs;
      assert (Hlt : (pos + d) mod nslot < nslot) by (apply Nat.mod_upper_bound; pose proof Hnslot; lia);
      rewrite (proj2 (Nat.ltb_lt _ _) Hlt), Hf; reflexivity.
  - destruct eo as [eb|]; [|discriminate]. apply andb_prop in Hok as [H1 H2].
    cbn [stmt_trace]. destruct (bo path); [exact (IHt pos _ d a H1 Hd Hf)|exact (IHe pos _ d a H2 Hd Hf)].
  - apply orb_prop in Hok as [H|H]; apply andb_prop in H as [H1 H2]; cbn [stmt_trace]; rewrite arun_app_bt.
    + rewrite (arun_all_sc _ a (bt_tr_sc _ _ _ H1)). exact (IHs2 pos _ d a H2 Hd Hf).
    + rewrite (IHs1 pos _ d a H1 Hd Hf). apply arun_all_sc. exact (bt_tr_sc _ _ _ H2).
Qed.

Lemma bt_copy_one_settle : forall s pos p d t,
  bt_copy_one_okb d s = true -> settled_at t ->
  exists t', settle_run t (tr bo tc pos p s) = Some t' /\ settled_at t'.
Proof.
  intro s. induction s as [pr|op|dst pt sl w|v pt sl w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros pos path d t Hok Hs; cbn [bt_copy_one_okb] in Hok; try discriminate.
  - destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk].
    unfold settled_at in Hs; cbn in Hs. destruct Hs as (-> & -> & -> & -> & -> & -> & -> & ->).
    destruct op; try discriminate; cbn [stmt_trace lower_nvvm_op map settle_run settle_step];
      (eexists; split; [reflexivity|repeat split]).
  - destruct eo as [eb|]; [|discriminate]. apply andb_prop in Hok as [H1 H2].
    cbn [stmt_trace]. destruct (bo path); [exact (IHt pos _ d t H1 Hs)|exact (IHe pos _ d t H2 Hs)].
  - apply orb_prop in Hok as [H|H]; apply andb_prop in H as [H1 H2]; cbn [stmt_trace]; rewrite settle_run_app.
    + rewrite (settle_all_sc _ t (bt_tr_sc _ _ _ H1)). exact (IHs2 pos _ d t H2 Hs).
    + destruct (IHs1 pos (path ++ [0]) d t H1 Hs) as (t1 & E1 & Hs1). rewrite E1, (settle_all_sc _ t1 (bt_tr_sc _ _ _ H2)).
      exists t1; split; [reflexivity|exact Hs1].
Qed.

Lemma nat_in_list_false_iff : forall x l, nat_in_list x l = false <-> ~ In x l.
Proof.
  intros x l. split; intros H.
  - intros Hin. apply (proj2 (nat_in_list_true_iff x l)) in Hin. congruence.
  - destruct (nat_in_list x l) eqn:E; [exfalso; apply H, (proj1 (nat_in_list_true_iff x l) E)|reflexivity].
Qed.

Lemma bt_copy_seq_run : forall cnt lo s pos p a,
  bt_copy_seq_okb lo cnt s = true -> lo + cnt <= nslot ->
  (forall sl, in_win pos lo cnt sl -> nat_in_list sl (ainf a) = false) ->
  exists added, arun a (tr bo tc pos p s) = Some (mk_astate (aq a) (added ++ ap a) (aav a) (av a)) /\
    (forall sl, In sl added -> in_win pos lo cnt sl).
Proof.
  induction cnt as [|cnt IH]; intros lo s pos p a H Hbound Hfree.
  - cbn [bt_copy_seq_okb] in H. exists []. rewrite (arun_all_sc _ a (bt_tr_sc _ _ _ H)).
    split; [destruct a; reflexivity|intros sl []].
  - destruct cnt as [|cnt'].
    + cbn [bt_copy_seq_okb] in H.
      assert (Hf : nat_in_list ((pos + lo) mod nslot) (ainf a) = false).
      { apply Hfree. exists 0. split; [lia|rewrite Nat.add_0_r; reflexivity]. }
      exists [(pos + lo) mod nslot].
      rewrite (bt_copy_one_run s pos p lo a H ltac:(lia) Hf). split; [reflexivity|].
      intros sl [<-|[]]. exists 0. split; [lia|rewrite Nat.add_0_r; reflexivity].
    + cbn [bt_copy_seq_okb] in H. destruct s; try discriminate.
      apply andb_prop in H as [H1 H2]. cbn [stmt_trace]. rewrite arun_app_bt.
      assert (Hf0 : nat_in_list ((pos + lo) mod nslot) (ainf a) = false).
      { apply Hfree. exists 0. split; [lia|rewrite Nat.add_0_r; reflexivity]. }
      rewrite (bt_copy_one_run s1 pos (p ++ [0]) lo a H1 ltac:(lia) Hf0).
      set (a1 := mk_astate (aq a) ((pos + lo) mod nslot :: ap a) (aav a) (av a)).
      assert (Hfree1 : forall sl, in_win pos (S lo) (S cnt') sl -> nat_in_list sl (ainf a1) = false).
      { intros sl (i & Hi & Esl). apply nat_in_list_false_iff. unfold ainf, a1; cbn.
        intros Hin.
        assert (Hw0 : in_win pos lo (S (S cnt')) sl) by (exists (S i); split; [lia|rewrite Esl; f_equal; lia]).
        pose proof (Hfree sl Hw0) as Hnf. apply nat_in_list_false_iff in Hnf.
        apply in_app_iff in Hin as [H1in|[Hhd|H2in]].
        - apply Hnf, in_or_app. left; exact H1in.
        - rewrite Esl in Hhd. replace (pos + S lo + i) with (pos + (S lo + i)) in Hhd by lia.
          apply mod_add_inj in Hhd; lia.
        - apply Hnf, in_or_app. right; exact H2in. }
      destruct (IH (S lo) s2 pos (p ++ [1]) a1 H2 ltac:(lia) Hfree1) as (added & E2 & Hadd).
      rewrite E2. exists (added ++ [(pos + lo) mod nslot]). unfold a1; cbn.
      rewrite <- app_assoc. split; [reflexivity|].
      intros sl Hin. apply in_app_iff in Hin as [Hin|[<-|[]]].
      * destruct (Hadd sl Hin) as (i & Hi & Esl). exists (S i). split; [lia|rewrite Esl; f_equal; lia].
      * exists 0. split; [lia|rewrite Nat.add_0_r; reflexivity].
Qed.

Lemma bt_copy_seq_settle : forall cnt lo s pos p t,
  bt_copy_seq_okb lo cnt s = true -> settled_at t ->
  exists t', settle_run t (tr bo tc pos p s) = Some t' /\ settled_at t'.
Proof.
  induction cnt as [|cnt IH]; intros lo s pos p t H Hs.
  - cbn [bt_copy_seq_okb] in H. exists t. rewrite (settle_all_sc _ t (bt_tr_sc _ _ _ H)). split; [reflexivity|exact Hs].
  - destruct cnt as [|cnt']; [exact (bt_copy_one_settle s pos p lo t H Hs)|].
    cbn [bt_copy_seq_okb] in H. destruct s; try discriminate.
    apply andb_prop in H as [H1 H2]. cbn [stmt_trace]. rewrite settle_run_app.
    destruct (bt_copy_one_settle s1 pos (p ++ [0]) lo t H1 Hs) as (t1 & E1 & Hs1).
    rewrite E1. exact (IH (S lo) s2 pos (p ++ [1]) t1 H2 Hs1).
Qed.

Lemma bt_grp_run : forall s lo cnt pos p a,
  bt_grp_okb lo cnt s = true -> lo + cnt <= nslot -> ap a = [] ->
  (forall sl, in_win pos lo cnt sl -> nat_in_list sl (ainf a) = false) ->
  exists g, arun a (tr bo tc pos p s) = Some (mk_astate (aq a ++ [g]) [] (aav a) (av a)) /\
    (forall sl, In sl g -> in_win pos lo cnt sl).
Proof.
  intro s. induction s as [pr|op|dst pt sl w|v pt sl w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros lo0 cnt pos path a Hok Hbound Hap Hfree; cbn [bt_grp_okb] in Hok; try discriminate.
  destruct s2 as [|op2| | | | | | | | | |];
    try (apply andb_prop in Hok as [H1 H2]; cbn [stmt_trace]; rewrite arun_app_bt, (arun_all_sc _ a (bt_tr_sc _ _ _ H1));
         exact (IHs2 lo0 cnt pos (path ++ [1]) a H2 Hbound Hap Hfree)).
  destruct op2;
    try (apply andb_prop in Hok as [H1 H2]; cbn [stmt_trace]; rewrite arun_app_bt, (arun_all_sc _ a (bt_tr_sc _ _ _ H1));
         exact (IHs2 lo0 cnt pos (path ++ [1]) a H2 Hbound Hap Hfree)).
  cbn [stmt_trace]. rewrite arun_app_bt.
  destruct s1 as [| | | | | | |c tb eo| | | |];
    try (destruct (bt_copy_seq_run cnt lo0 _ pos (path ++ [0]) a Hok Hbound Hfree) as (g & Eg & Hg);
         rewrite Eg, Hap, app_nil_r; cbn [lower_nvvm_op map AsyncRingOneRole.arun astep];
         exists g; split; [reflexivity|exact Hg]).
  destruct eo as [eb|].
  - apply andb_prop in Hok as [Ht He]. cbn [stmt_trace]. destruct (bo (path ++ [0])).
    + destruct (bt_copy_seq_run cnt lo0 tb pos ((path ++ [0]) ++ [0]) a Ht Hbound Hfree) as (g & Eg & Hg).
      rewrite Eg, Hap, app_nil_r. cbn [lower_nvvm_op map AsyncRingOneRole.arun astep].
      exists g; split; [reflexivity|exact Hg].
    + rewrite (arun_all_sc _ a (bt_tr_sc _ _ _ He)). cbn [lower_nvvm_op map AsyncRingOneRole.arun astep].
      rewrite Hap. exists []. split; [reflexivity|intros sl []].
  - cbn [stmt_trace]. destruct (bo (path ++ [0])).
    + destruct (bt_copy_seq_run cnt lo0 tb pos ((path ++ [0]) ++ [0]) a Hok Hbound Hfree) as (g & Eg & Hg).
      rewrite Eg, Hap, app_nil_r. cbn [lower_nvvm_op map AsyncRingOneRole.arun astep].
      exists g; split; [reflexivity|exact Hg].
    + cbn [lower_nvvm_op map AsyncRingOneRole.arun astep].
      rewrite Hap. exists []. split; [reflexivity|intros sl []].
Qed.

Lemma bt_grp_settle : forall s lo cnt pos p t,
  bt_grp_okb lo cnt s = true -> settled_at t ->
  exists t', settle_run t (tr bo tc pos p s) = Some t' /\ settled_at t'.
Proof.
  intro s. induction s as [pr|op|dst pt sl w|v pt sl w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros lo0 cnt pos path t Hok Hs; cbn [bt_grp_okb] in Hok; try discriminate.
  destruct s2 as [|op2| | | | | | | | | |];
    try (apply andb_prop in Hok as [H1 H2]; cbn [stmt_trace]; rewrite settle_run_app, (settle_all_sc _ t (bt_tr_sc _ _ _ H1));
         exact (IHs2 lo0 cnt pos (path ++ [1]) t H2 Hs)).
  destruct op2;
    try (apply andb_prop in Hok as [H1 H2]; cbn [stmt_trace]; rewrite settle_run_app, (settle_all_sc _ t (bt_tr_sc _ _ _ H1));
         exact (IHs2 lo0 cnt pos (path ++ [1]) t H2 Hs)).
  cbn [stmt_trace]. rewrite settle_run_app.
  assert (Hcom : forall t1, settled_at t1 -> exists t2, settle_run t1 [ActCpAsyncCommit 0] = Some t2 /\ settled_at t2).
  { intros [tw trd tmb tf tfm tar tae tl tcp twg tbk] Hs1. unfold settled_at in Hs1; cbn in Hs1.
    destruct Hs1 as (-> & -> & -> & -> & -> & -> & -> & ->).
    cbn [settle_run settle_step]. eexists; split; [reflexivity|repeat split]. }
  destruct s1 as [| | | | | | |c tb eo| | | |];
    try (destruct (bt_copy_seq_settle cnt lo0 _ pos (path ++ [0]) t Hok Hs) as (t1 & E1 & Hs1);
         rewrite E1; exact (Hcom t1 Hs1)).
  destruct eo as [eb|].
  - apply andb_prop in Hok as [Ht He]. cbn [stmt_trace]. destruct (bo (path ++ [0])).
    + destruct (bt_copy_seq_settle cnt lo0 tb pos ((path ++ [0]) ++ [0]) t Ht Hs) as (t1 & E1 & Hs1).
      rewrite E1; exact (Hcom t1 Hs1).
    + rewrite (settle_all_sc _ t (bt_tr_sc _ _ _ He)). exact (Hcom t Hs).
  - cbn [stmt_trace]. destruct (bo (path ++ [0])).
    + destruct (bt_copy_seq_settle cnt lo0 tb pos ((path ++ [0]) ++ [0]) t Hok Hs) as (t1 & E1 & Hs1).
      rewrite E1; exact (Hcom t1 Hs1).
    + exact (Hcom t Hs).
Qed.

(** *** Sliding-window invariant and full theorem *)
Definition bt_all_av (a : astate) : Prop :=
  length (aav a) = nslot /\ forall k, k < nslot -> nth k (aav a) false = true.

Definition bt_win_inv (pos : nat) (a : astate) : Prop :=
  ap a = [] /\ bt_all_av a /\
  exists q0 q1, aq a = [q0; q1] /\
    (forall s, In s q0 -> in_win pos 0 win s) /\
    (forall s, In s q1 -> in_win pos win mrows s).

Lemma bt_all_av_fold : forall l av0,
  length av0 = nslot -> (forall k, k < nslot -> nth k av0 false = true) ->
  length (fold_left set_av l av0) = nslot /\ forall k, k < nslot -> nth k (fold_left set_av l av0) false = true.
Proof.
  induction l as [|x l IH]; intros av0 Hl Hav; [split; assumption|].
  cbn [fold_left]. apply IH; [rewrite length_set_av; exact Hl|].
  intros k Hk. rewrite nth_set_av. left. exact (Hav k Hk).
Qed.

Lemma bt_reads_run : forall l pos a,
  ap a = [] -> bt_all_av a ->
  (forall s, In s (concat (aq a)) -> in_win pos win (2 * mrows) s) ->
  (forall x, In x l -> is_sc x = true \/ exists d, d < win /\ x = ActGenericRead 0 ((pos + d) mod nslot)) ->
  arun a l = Some a.
Proof.
  induction l as [|x l IH]; intros pos a Hap Hav Hq Hx; [reflexivity|].
  cbn [AsyncRingOneRole.arun].
  destruct (Hx x (or_introl eq_refl)) as [Hsc|(d & Hd & ->)].
  - destruct x; try discriminate Hsc; cbn [astep]; destruct r; try discriminate Hsc; exact (IH pos a Hap Hav Hq (fun y Hy => Hx y (or_intror Hy))).
  - cbn [astep].
    assert (Hlt : (pos + d) mod nslot < nslot) by (apply Nat.mod_upper_bound; pose proof Hnslot; lia).
    assert (Hnf : nat_in_list ((pos + d) mod nslot) (ainf a) = false).
    { apply nat_in_list_false_iff. unfold ainf. rewrite Hap, app_nil_r. intros Hin.
      apply Hq in Hin. eapply in_win_disjoint with (pos := pos) (lo1 := 0) (c1 := win) (lo2 := win) (c2 := 2 * mrows).
      - lia.
      - unfold nslot; lia.
      - exists d. split; [exact Hd|rewrite Nat.add_0_r; reflexivity].
      - exact Hin. }
    rewrite (proj2 (Nat.ltb_lt _ _) Hlt), Hnf, (proj2 Hav _ Hlt). cbn.
    exact (IH pos a Hap Hav Hq (fun y Hy => Hx y (or_intror Hy))).
Qed.

Lemma bt_reads_settle : forall l pos t,
  ts_l t = false -> ts_w t = [] ->
  (forall x, In x l -> is_sc x = true \/ exists d, d < win /\ x = ActGenericRead 0 ((pos + d) mod nslot)) ->
  exists t', settle_run t l = Some t' /\ ts_l t' = false /\ ts_w t' = [].
Proof.
  induction l as [|x l IH]; intros pos t Hl Hw Hx; [exists t; repeat split; assumption|].
  cbn [settle_run].
  destruct (Hx x (or_introl eq_refl)) as [Hsc|(d & Hd & ->)].
  - destruct t; destruct x; try discriminate Hsc; cbn [settle_step]; exact (IH pos _ Hl Hw (fun y Hy => Hx y (or_intror Hy))).
  - destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk]; cbn [ts_l ts_w] in *. subst tl tw.
    cbn [settle_step no_slot_of forallb].
    exact (IH pos (mk_thread_sync [] ((pos + d) mod nslot :: trd) tmb tf tfm tar tae false tcp twg tbk) eq_refl eq_refl (fun y Hy => Hx y (or_intror Hy))).
Qed.

Lemma bt_it_step : forall p k it a t,
  bt_okb k = true -> bt_win_inv (it * mrows) a -> settled_at t ->
  exists a' t',
    arun a (bt_it_trace p k it) = Some a' /\ bt_win_inv (S it * mrows) a' /\
    settle_run t (bt_it_trace p k it) = Some t' /\ settled_at t'.
Proof.
  intros p k it a t Hok (Hap & Hav & q0 & q1 & Haq & Hq0 & Hq1) Hset.
  unfold bt_okb in Hok. rewrite !Bool.andb_true_iff in Hok.
  destruct Hok as ((((((_ & _) & _) & _) & Hg) & Hrd) & Hep).
  set (pos := it * mrows) in *.
  (* 1. Prefetch group g2 into [pos + win + mrows .. pos + nslot) *)
  assert (Hfree : forall sl, in_win pos (win + mrows) mrows sl -> nat_in_list sl (ainf a) = false).
  { intros sl Hsl. apply nat_in_list_false_iff. unfold ainf. rewrite Haq, Hap, app_nil_r. cbn [concat].
    rewrite app_nil_r. intros Hin. apply in_app_iff in Hin as [H0|H1].
    - apply Hq0 in H0. eapply in_win_disjoint; [| |exact H0|exact Hsl]; unfold nslot; lia.
    - apply Hq1 in H1. eapply in_win_disjoint; [| |exact H1|exact Hsl]; unfold nslot; lia. }
  destruct (bt_grp_run (bk_it_g k) (win + mrows) mrows pos (p ++ [it; 0]) a Hg ltac:(unfold nslot; lia) Hap Hfree)
    as (g2 & Eg2 & Hg2).
  destruct (bt_grp_settle (bk_it_g k) (win + mrows) mrows pos (p ++ [it; 0]) t Hg Hset) as (t1 & Et1 & Hs1).
  (* 2. wait_group 2 + barrier *)
  set (a1 := mk_astate (aq a ++ [g2]) [] (aav a) (av a)).
  set (a2 := abar (mk_astate [q1; g2] [] (fold_left set_av (concat [q0]) (aav a)) (av a))).
  assert (Ew : arun a1 [ActCpAsyncWait 0 2; rbar] = Some a2).
  { unfold a1, a2, AsyncRingOneRole.rbar. rewrite Haq. cbn [AsyncRingOneRole.arun astep length skipn firstn].
    rewrite !Nat.eqb_refl. reflexivity. }
  assert (Hav2 : bt_all_av a2).
  { unfold a2, bt_all_av. cbn [aav]. apply bt_all_av_fold; [exact (proj1 Hav)|exact (proj2 Hav)]. }
  assert (Hq2 : forall s, In s (concat (aq a2)) -> in_win pos win (2 * mrows) s).
  { intros s Hs. unfold a2 in Hs; cbn [aq concat] in Hs. rewrite app_nil_r in Hs.
    apply in_app_iff in Hs as [Hs|Hs].
    - apply Hq1 in Hs. eapply in_win_mono; [| |exact Hs]; lia.
    - rewrite app_nil_r in Hs. apply Hg2 in Hs. eapply in_win_mono; [| |exact Hs]; lia. }
  (* 3. Channel loop reads *)
  assert (Ekc : arun a2 (concat (map (fun kc => tr bo tc pos (p ++ [it; 1; kc]) (bk_kc_body k)) (seq 0 (tc (p ++ [it; 1]))))) = Some a2).
  { apply (bt_reads_run _ pos a2 eq_refl Hav2 Hq2).
    intros x Hx. apply in_concat in Hx as (l & Hl & Hxl).
    apply in_map_iff in Hl as (kc & <- & _). exact (bt_tr_rd _ pos _ Hrd x Hxl). }
  (* 4. Epilogue + barrier *)
  assert (Eep : arun a2 (tr bo tc pos (p ++ [it; 2]) (bk_ep k)) = Some a2)
    by (apply arun_all_sc; exact (bt_tr_sc _ _ _ Hep)).
  assert (Ebar : arun a2 [rbar] = Some (abar a2))
    by (unfold AsyncRingOneRole.rbar; cbn [AsyncRingOneRole.arun astep]; rewrite !Nat.eqb_refl; reflexivity).
  (* 5. Settle trace *)
  assert (Htw : exists t2, settle_run t1 [ActCpAsyncWait 0 2; rbar] = Some t2 /\ settled_at t2).
  { unfold AsyncRingOneRole.rbar. destruct t1; cbn [settle_run settle_step]. eexists; split; [reflexivity|repeat split]. }
  destruct Htw as (t2 & Et2 & Hs2).
  assert (Htkc : exists t3, settle_run t2 (concat (map (fun kc => tr bo tc pos (p ++ [it; 1; kc]) (bk_kc_body k)) (seq 0 (tc (p ++ [it; 1]))))) = Some t3 /\ ts_l t3 = false /\ ts_w t3 = []).
  { apply (bt_reads_settle _ pos t2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hs2))))))) (proj1 Hs2)).
    intros x Hx. apply in_concat in Hx as (l & Hl & Hxl).
    apply in_map_iff in Hl as (kc & <- & _). exact (bt_tr_rd _ pos _ Hrd x Hxl). }
  destruct Htkc as (t3 & Et3 & Hl3 & Hw3).
  assert (Htep : settle_run t3 (tr bo tc pos (p ++ [it; 2]) (bk_ep k)) = Some t3)
    by (apply settle_all_sc; exact (bt_tr_sc _ _ _ Hep)).
  destruct t3 as [tw3 trd3 tmb3 tf3 tfm3 tar3 tae3 tl3 tcp3 twg3 tbk3].
  exists (abar a2), (mk_thread_sync [] [] [] false false [] [] false tcp3 twg3 tbk3).
  repeat split.
  - unfold bt_it_trace. fold pos.
    rewrite arun_app_bt, Eg2. fold a1. rewrite arun_app_bt, Ew, arun_app_bt, Ekc, arun_app_bt, Eep, Ebar. reflexivity.
  - unfold a2; cbn [aav]; exact (proj1 Hav2).
  - unfold a2; cbn [aav]; exact (proj2 Hav2).
  - exists q1, g2. repeat split.
    + intros s Hs. apply Hq1 in Hs.
      replace (S it * mrows) with (pos + mrows) by (unfold pos; lia).
      apply (in_win_mono (pos + mrows) (win - mrows) mrows 0 win s ltac:(lia) ltac:(lia)).
      apply in_win_shift. replace (win - mrows + mrows) with win by lia. exact Hs.
    + intros s Hs. apply Hg2 in Hs.
      replace (S it * mrows) with (pos + mrows) by (unfold pos; lia).
      apply in_win_shift. exact Hs.
  - unfold bt_it_trace. fold pos.
    rewrite settle_run_app, Et1, settle_run_app, Et2, settle_run_app, Et3, settle_run_app, Htep.
    unfold AsyncRingOneRole.rbar; cbn [settle_run settle_step]. reflexivity.
Qed.

Lemma bt_its_run : forall p k n a t,
  bt_okb k = true -> bt_win_inv 0 a -> settled_at t ->
  exists a' t',
    arun a (concat (map (bt_it_trace p k) (seq 0 n))) = Some a' /\ bt_win_inv (n * mrows) a' /\
    settle_run t (concat (map (bt_it_trace p k) (seq 0 n))) = Some t' /\ settled_at t'.
Proof.
  intros p k n. induction n as [|n IH]; intros a t Hok Ha Ht.
  - exists a, t. split; [reflexivity|split; [exact Ha|split; [reflexivity|exact Ht]]].
  - destruct (IH a t Hok Ha Ht) as (a1 & t1 & Ea1 & Ha1 & Et1 & Ht1).
    destruct (bt_it_step p k n a1 t1 Hok Ha1 Ht1) as (a2 & t2 & Ea2 & Ha2 & Et2 & Ht2).
    exists a2, t2. rewrite seq_S, Nat.add_0_l, map_app, concat_app. cbn [map concat]. rewrite app_nil_r.
    rewrite arun_app_bt, Ea1, Ea2, settle_run_app, Et1, Et2.
    split; [reflexivity|split; [exact Ha2|split; [reflexivity|exact Ht2]]].
Qed.

Lemma bt_tile_run : forall p k ti a t,
  bt_okb k = true -> aq a = [] -> ap a = [] -> bt_all_av a -> settled_at t ->
  exists a' t',
    arun a (bt_tile_trace p k ti) = Some a' /\ aq a' = [] /\ ap a' = [] /\ bt_all_av a' /\
    settle_run t (bt_tile_trace p k ti) = Some t' /\ settled_at t'.
Proof.
  intros p k ti a t Hok Haq Hap Hav Hset.
  pose proof Hok as Hok0.
  unfold bt_okb in Hok. rewrite !Bool.andb_true_iff in Hok.
  destruct Hok as ((((((_ & Hpre) & Hp0) & Hp1) & _) & _) & _).
  assert (Epre : arun a (tr bo tc 0 (p ++ [ti; 0]) (bk_tile_pre k)) = Some a)
    by (apply arun_all_sc; exact (bt_tr_sc _ _ _ Hpre)).
  assert (Etpre : settle_run t (tr bo tc 0 (p ++ [ti; 0]) (bk_tile_pre k)) = Some t)
    by (apply settle_all_sc; exact (bt_tr_sc _ _ _ Hpre)).
  (* pro0 *)
  assert (Hf0 : forall sl, in_win 0 0 win sl -> nat_in_list sl (ainf a) = false)
    by (intros sl _; unfold ainf; rewrite Haq, Hap; reflexivity).
  destruct (bt_grp_run (bk_pro0 k) 0 win 0 (p ++ [ti; 1]) a Hp0 ltac:(unfold nslot; lia) Hap Hf0)
    as (g0 & Eg0 & Hg0).
  destruct (bt_grp_settle (bk_pro0 k) 0 win 0 (p ++ [ti; 1]) t Hp0 Hset) as (t1 & Et1 & Hs1).
  set (a1 := mk_astate (aq a ++ [g0]) [] (aav a) (av a)).
  (* pro1 *)
  assert (Hf1 : forall sl, in_win 0 win mrows sl -> nat_in_list sl (ainf a1) = false).
  { intros sl Hsl. apply nat_in_list_false_iff. unfold ainf, a1; cbn. rewrite Haq; cbn. rewrite !app_nil_r.
    intros Hin. apply Hg0 in Hin. eapply in_win_disjoint; [| |exact Hin|exact Hsl]; unfold nslot; lia. }
  destruct (bt_grp_run (bk_pro1 k) win mrows 0 (p ++ [ti; 2]) a1 Hp1 ltac:(unfold nslot; lia) eq_refl Hf1)
    as (g1 & Eg1 & Hg1).
  destruct (bt_grp_settle (bk_pro1 k) win mrows 0 (p ++ [ti; 2]) t1 Hp1 Hs1) as (t2 & Et2 & Hs2).
  set (a2 := mk_astate (aq a1 ++ [g1]) [] (aav a1) (av a1)).
  assert (Hinv : bt_win_inv 0 a2).
  { unfold bt_win_inv, a2, a1; cbn. rewrite Haq; cbn. repeat split; [exact (proj1 Hav)|exact (proj2 Hav)|].
    exists g0, g1; repeat split; assumption. }
  (* iterations *)
  destruct (bt_its_run (p ++ [ti; 3]) k (tc (p ++ [ti; 3])) a2 t2 Hok0 Hinv Hs2)
    as (a3 & t3 & Ea3 & (Hap3 & Hav3 & _ & _ & _ & _ & _) & Et3 & Hs3).
  (* tail wait 0 + bar *)
  set (a4 := abar (mk_astate [] [] (fold_left set_av (concat (aq a3)) (aav a3)) (av a3))).
  assert (Etail : arun a3 [ActCpAsyncWait 0 0; rbar] = Some a4).
  { unfold a4, AsyncRingOneRole.rbar. cbn [AsyncRingOneRole.arun astep].
    rewrite Nat.sub_0_r, skipn_all, firstn_all, Hap3, !Nat.eqb_refl. reflexivity. }
  destruct t3 as [tw3 trd3 tmb3 tf3 tfm3 tar3 tae3 tl3 tcp3 twg3 tbk3].
  exists a4, (mk_thread_sync [] [] [] false false [] [] false (gq_wait 0 tcp3) twg3 tbk3).
  repeat split.
  - unfold bt_tile_trace. rewrite arun_app_bt, Epre, arun_app_bt, Eg0. fold a1. rewrite arun_app_bt, Eg1. fold a2. rewrite arun_app_bt, Ea3, Etail. reflexivity.
  - unfold a4; cbn; apply (proj1 (bt_all_av_fold _ _ (proj1 Hav3) (proj2 Hav3))).
  - unfold a4; cbn; apply (proj2 (bt_all_av_fold _ _ (proj1 Hav3) (proj2 Hav3))).
  - unfold bt_tile_trace. rewrite settle_run_app, Etpre, settle_run_app, Et1, settle_run_app, Et2, settle_run_app, Et3.
    unfold AsyncRingOneRole.rbar; cbn [settle_run settle_step]. reflexivity.
Qed.

Lemma bt_tiles_run : forall p k n a t,
  bt_okb k = true -> aq a = [] -> ap a = [] -> bt_all_av a -> settled_at t ->
  exists a' t',
    arun a (concat (map (bt_tile_trace p k) (seq 0 n))) = Some a' /\ aq a' = [] /\ ap a' = [] /\ bt_all_av a' /\
    settle_run t (concat (map (bt_tile_trace p k) (seq 0 n))) = Some t' /\ settled_at t'.
Proof.
  intros p k n. induction n as [|n IH]; intros a t Hok Haq Hap Hav Hset.
  - exists a, t; split; [reflexivity|split; [exact Haq|split; [exact Hap|split; [exact Hav|split; [reflexivity|exact Hset]]]]].
  - destruct (IH a t Hok Haq Hap Hav Hset) as (a1 & t1 & Ea1 & Hq1 & Hp1 & Hav1 & Et1 & Hs1).
    destruct (bt_tile_run p k n a1 t1 Hok Hq1 Hp1 Hav1 Hs1) as (a2 & t2 & Ea2 & Hq2 & Hp2 & Hav2 & Et2 & Hs2).
    exists a2, t2. rewrite seq_S, Nat.add_0_l, map_app, concat_app. cbn [map concat]. rewrite app_nil_r.
    rewrite arun_app_bt, Ea1, Ea2, settle_run_app, Et1, Et2.
    split; [reflexivity|split; [exact Hq2|split; [exact Hp2|split; [exact Hav2|split; [reflexivity|exact Hs2]]]]].
Qed.

Theorem bt_one_role : forall k, bt_okb k = true ->
  bridge_safe (ring_st0g nslot nt) (solo (bt_trace k)) /\ thread_settled (bt_trace k).
Proof.
  intros k Hok.
  pose proof Hok as Hok0.
  unfold bt_okb in Hok. rewrite !Bool.andb_true_iff in Hok.
  destruct Hok as ((((((Hini & _) & _) & _) & _) & _) & _).
  destruct (bt_init_run (bk_init k) Hini) as ((a1 & Ea1 & Hq1 & Hp1 & Hl1 & Hv1) & (t1 & Et1 & Hs1)).
  destruct (bt_tiles_run [1] k (tc [1]) a1 t1 Hok0 Hq1 Hp1 (conj Hl1 Hv1) Hs1)
    as (a2 & t2 & Ea2 & _ & _ & _ & Et2 & _).
  split.
  - replace (ring_st0g nslot nt) with (ring_st0g nslot (nt + 0)) by (rewrite Nat.add_0_r; reflexivity).
    apply (arun_bridge_safe nslot nslot (nt + 0) Hnt0 (le_n nslot)).
    unfold bt_trace. rewrite arun_app_bt, Ea1, Ea2. discriminate.
  - unfold thread_settled, bt_trace. rewrite settle_run_app, Et1, Et2. discriminate.
Qed.
End Trace.

(** *** Validator view and gate *)
Definition bt_prog (k : bt_kernel) : async_mlir_stmt :=
  AsyncSeq (bk_init k)
    (AsyncFor (bk_tile_iv k) "%c0"%string (bk_tile_up k) "%c1"%string []
      (AsyncSeq (bk_tile_pre k)
        (AsyncSeq (bk_pro0 k)
          (AsyncSeq (bk_pro1 k)
            (AsyncSeq
              (AsyncFor (bk_it_iv k) "%c0"%string (bk_it_up k) "%c1"%string []
                (AsyncSeq (bk_it_g k)
                  (AsyncSeq (swait 2)
                    (AsyncSeq sbar
                      (AsyncSeq
                        (AsyncFor (bk_kc_iv k) "%c0"%string (bk_kc_up k) "%c1"%string (bk_kc_args k) (bk_kc_body k))
                        (AsyncSeq (bk_ep k) sbar))))))
              (AsyncSeq (swait 0) sbar)))))).

Definition bt_gate (rs : ring_spec) (uc : list string) (sig : list (string * string))
    (plan : smem_plan) (k : bt_kernel) : bool :=
  bt_okb k && layout_okb 1 (fun _ => nt) && vk_ext_okb rs (fun _ => nt) uc sig plan (bt_prog k).

Theorem bt_gate_one_role : forall rs uc sig plan k, bt_gate rs uc sig plan k = true ->
  forall bo tc,
    bridge_safe (ring_st0g nslot nt) (solo (bt_trace bo tc k)) /\
    thread_settled (bt_trace bo tc k).
Proof.
  intros rs uc sig plan k H bo tc.
  unfold bt_gate in H. apply andb_prop in H as [H _]. apply andb_prop in H as [Hok _].
  exact (bt_one_role bo tc k Hok).
Qed.
End SlidingProof.

(** *** Printer for [bt_kernel] *)
Section BtPrint.
Local Open Scope string_scope.
Variable h : async_print_hook.

Definition print_bt (ind : string) (k : bt_kernel) : string :=
  let ind1 := ind ++ "  " in
  let ind2 := ind1 ++ "  " in
  let ind3 := ind2 ++ "  " in
  print_async_mlir_stmt_with h None ind (bk_init k) ++
  ind ++ "scf.for " ++ bk_tile_iv k ++ " = " ++ bk_tile_lo k ++ " to " ++ bk_tile_up k ++
    " step " ++ bk_tile_st k ++ " {" ++ nvvm_newline ++
  print_at h ind1 "%c0" (AsyncSeq (bk_tile_pre k) (AsyncSeq (bk_pro0 k) (bk_pro1 k))) ++
  ind1 ++ "scf.for " ++ bk_it_iv k ++ " = %c0 to " ++ bk_it_up k ++ " step " ++ bk_it_st k ++ " {" ++ nvvm_newline ++
  aph_loop_pre h ind2 (bk_it_iv k) (AsyncSeq (bk_it_g k) (bk_kc_body k)) ++
  print_async_mlir_stmt_with h (Some (bk_it_iv k)) ind2 (bk_it_g k) ++
  print_async_mlir_stmt_with h None ind2 (AsyncSeq (swait 2) sbar) ++
  loop_head (aph_ty h) ind2 (bk_kc_iv k) "%c0" (bk_kc_up k) "%c1" (bk_kc_args k) ++
  print_async_mlir_stmt_with h (Some (bk_it_iv k)) ind3 (bk_kc_body k) ++
  ind3 ++ "scf.yield " ++ nvvm_join ", " (acc_yields (bk_kc_args k)) ++ " : " ++
    nvvm_join ", " (map (la_type (aph_ty h)) (bk_kc_args k)) ++ nvvm_newline ++
  ind2 ++ "}" ++ nvvm_newline ++
  print_async_mlir_stmt_with h (Some (bk_it_iv k)) ind2 (bk_ep k) ++
  print_async_mlir_stmt_with h None ind2 sbar ++
  ind1 ++ "}" ++ nvvm_newline ++
  print_async_mlir_stmt_with h None ind1 (AsyncSeq (swait 0) sbar) ++
  ind ++ "}" ++ nvvm_newline.
End BtPrint.

(** ============================================================================ *)
(** ** Part 2: [Tf32PhaseBlockTap] Composite Generator ([tbt_kernel])            *)
(** ============================================================================ *)

Record tbt : Type := mk_tbt {
  bt_x : nat; bt_w : nat; bt_o : nat; bt_rows : nat;
  bt_xty : normalized_type; bt_wty : normalized_type; bt_oty : normalized_type;
  bt_xtext : string; bt_wtext : string; bt_otext : string;
  bt_px : nat; bt_pw : nat; bt_po : nat;
  bt_first : nat;
  bt_oc : nat; bt_ic : nat;
  bt_depth : nat; bt_height : nat; bt_width : nat;
  bt_k : nat; bt_p : nat;
  bt_out_d : nat; bt_out_h : nat; bt_out_w : nat;
  bt_band : nat; bt_grid : nat }.

Definition tbt_nt : nat := 256.
Definition tbt_taps (c : tbt) : nat := bt_k c * bt_k c * bt_k c.
Definition tbt_kc (c : tbt) : nat := bt_ic c / 8.
Definition tbt_ntiles (c : tbt) : nat := bt_oc c / 8.
Definition tbt_ocb (c : tbt) : nat := bt_oc c / 64.
Definition tbt_bands (c : tbt) : nat := bt_height c / bt_band c.
Definition tbt_tpb (c : tbt) : nat := tbt_ocb c * bt_depth c * tbt_bands c.
Definition tbt_out_plane (c : tbt) : nat := bt_out_d c * bt_out_h c * bt_out_w c.

Definition tbt_low (c : tbt) : nat := bt_p c / 2.
Definition tbt_shift (c : tbt) (r k : nat) : option nat :=
  let v := r + k + 2 * tbt_low c in
  if Nat.leb (bt_p c) v && Nat.eqb ((v - bt_p c) mod 2) 0 then Some ((v - bt_p c) / 2) else None.
Definition tbt_noff (c : tbt) : nat :=
  S (fold_right Nat.max 0
       (flat_map (fun r => flat_map (fun k => match tbt_shift c r k with Some o => [o] | None => [] end)
                    (seq 0 (bt_k c))) [0; 1])).
Definition tbt_axis_tap (c : tbt) (r o : nat) : option nat :=
  let v := 2 * o + bt_p c in
  let lo := r + 2 * tbt_low c in
  if Nat.leb lo v && Nat.ltb (v - lo) (bt_k c) then Some (v - lo) else None.
Definition tbt_ng (c : tbt) : nat := tbt_noff c * tbt_noff c * tbt_noff c.
Definition tbt_gz (c : tbt) (G : nat) : nat := G / (tbt_noff c * tbt_noff c).
Definition tbt_gy (c : tbt) (G : nat) : nat := (G / tbt_noff c) mod tbt_noff c.
Definition tbt_gx (c : tbt) (G : nat) : nat := G mod tbt_noff c.
Definition tbt_phase_tap (c : tbt) (ph G : nat) : option nat :=
  match tbt_axis_tap c (ph / 4) (tbt_gz c G),
        tbt_axis_tap c ((ph / 2) mod 2) (tbt_gy c G),
        tbt_axis_tap c (ph mod 2) (tbt_gx c G) with
  | Some kd, Some kh, Some kw => Some ((kd * bt_k c + kh) * bt_k c + kw)
  | _, _, _ => None
  end.
Definition tbt_usedb (c : tbt) (G : nat) : bool :=
  existsb (fun ph => match tbt_phase_tap c ph G with Some _ => true | None => false end) (seq 0 8).
Definition tbt_used (c : tbt) : list nat := filter (tbt_usedb c) (seq 0 (tbt_ng c)).

Definition tbt_mrows (c : tbt) : nat := 32 / bt_width c.
Definition tbt_ct (c : tbt) : nat := bt_width c / 16.
Definition tbt_nit (c : tbt) : nat := bt_band c / tbt_mrows c.
Definition tbt_win (c : tbt) : nat := tbt_mrows c + tbt_noff c - 1.
Definition tbt_nslot (c : tbt) : nat := tbt_win c + 2 * tbt_mrows c.
Definition tbt_col0 (c : tbt) : nat := if Nat.eqb (tbt_low c) 0 then 0 else 4.
Definition tbt_rst (c : tbt) : nat := if Nat.eqb (bt_width c) 32 then 40 else 24.
Definition tbt_slotw (c : tbt) : nat := tbt_noff c * bt_ic c * tbt_rst c.
Definition tbt_slot_bytes (c : tbt) : nat := 4 * tbt_slotw c.
Definition tbt_ch4 (c : tbt) : nat := bt_width c / 4.
Definition tbt_cnt (c : tbt) : nat := tbt_noff c * bt_ic c * tbt_ch4 c.
Definition tbt_passes (c : tbt) : nat := tbt_cnt c / tbt_nt.
Definition tbt_hpasses (c : tbt) : nat := (tbt_noff c * bt_ic c) / 32.

(** ** Values computed once per CTA *)
Record btinit : Type := mk_btinit {
  bi_c0 : nat; bi_tid : nat; bi_bid : nat;
  bi_lane : nat; bi_warp : nat; bi_g : nat; bi_t : nat; bi_tg : nat;
  bi_wide : nat; bi_o8 : nat; bi_no8 : nat;
  bi_fz : nat; bi_whalf : nat; bi_wzero : nat; bi_cp16 : nat; bi_cp4 : nat;
  bi_cgrid : nat; bi_tiles : nat; bi_kcn : nat; bi_ub_rows : nat; bi_st_rows : nat;
  bi_cp_doff : nat; bi_cp_c4 : nat; bi_cp_w1 : nat; bi_cp_r0 : nat }.

Definition gen_btinit (c : tbt) : M btinit :=
  c0 <- kidx 0 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  lane <- imm "arith.remui" tid 32 ;; warp <- imm "arith.divui" tid 32 ;;
  g <- imm "arith.divui" lane 4 ;; t <- imm "arith.remui" lane 4 ;;
  tr <- imm "arith.muli" t (tbt_rst c) ;; tg <- ib "arith.addi" tr g ;;
  (* alignment flags: input 16-byte, output 8-byte *)
  xal <- imm "arith.andi" (bt_px c) 15 ;; wide <- cmp Eq idx xal c0 ;;
  oal <- imm "arith.andi" (bt_po c) 7 ;; o8 <- cmp Eq idx oal c0 ;;
  tru <- cmp Eq idx c0 c0 ;; no8 <- bin "arith.xori" i1t o8 tru ;;
  fz <- kf32z ;;
  whalf <- kconst i32t 4096 ;; wzero <- kconst i32t 0 ;;
  cp16 <- kconst i32t 16 ;; cp4 <- kconst i32t 4 ;;
  cgrid <- kidx (bt_grid c) ;;
  kcn <- kidx (tbt_kc c) ;;
  ub_rows <- kidx (tbt_nit c * tbt_mrows c) ;;
  st_rows <- kidx (tbt_mrows c) ;;
  rows1 <- imm "arith.addi" (bt_rows c) (bt_oc c - 1) ;;
  active <- imm "arith.divui" rows1 (bt_oc c) ;;
  tiles <- imm "arith.muli" active (tbt_tpb c) ;;
  (* copy-row thread constants: r0 = tid / CH4, c4 = tid mod CH4 *)
  cp_c4 <- imm "arith.remui" tid (tbt_ch4 c) ;;
  cp_r0 <- imm "arith.divui" tid (tbt_ch4 c) ;;
  cp_w0 <- imm "arith.muli" cp_r0 (tbt_rst c) ;;
  cp_w1 <- imm "arith.muli" cp_c4 4 ;;
  cp_w2 <- ib "arith.addi" cp_w0 cp_w1 ;;
  cp_w3 <- tg_addimm cp_w2 (tbt_col0 c) ;;
  cp_b <- imm "arith.muli" cp_w3 4 ;;
  cp_doff <- icast cp_b i64t ;;
  (* halo zero-fill across all [NSLOT] slots via [NvvmSmemStoreN] + CTA barrier *)
  hrow <- imm "arith.divui" tid 8 ;;
  hcol_i <- imm "arith.remui" tid 8 ;;
  hcol <- (if Nat.eqb (tbt_col0 c) 0 then
             imm "arith.addi" hcol_i (bt_width c)
           else
             hlt <- cmpimm ULt hcol_i (tbt_col0 c) ;;
             hhi <- imm "arith.addi" hcol_i (bt_width c) ;;
             sel idx hlt hcol_i hhi) ;;
  hr0 <- imm "arith.muli" hrow (tbt_rst c) ;;
  hr1 <- ib "arith.addi" hr0 hcol ;;
  hrb <- imm "arith.muli" hr1 4 ;;
  hdoff <- icast hrb i64t ;;
  let hspan := 32 * tbt_rst c * 4 in
  mfor (tbt_nslot c) (fun st =>
    let lines := map (fun p => (wzero, mk_cp_line (vreg hdoff) (p * hspan) hspan ""%string 4 None []))
                     (seq 0 (tbt_hpasses c)) in
    match lines with
    | w0 :: ws =>
        tg_s <- tagq ;;
        emit (AsyncNvvm (NvvmSmemStoreN tg_s (mk_smem_slot_ref 0 st) w0 ws))
    | [] =>
        emit (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 0 st) 4)
    end) ;;;
  ret (mk_btinit c0 tid bid lane warp g t tg wide o8 no8 fz whalf wzero cp16 cp4
         cgrid tiles kcn ub_rows st_rows cp_doff cp_c4 cp_w1 cp_r0).

(** ** Per-tile state *)
Record bttile : Type := mk_bttile {
  tl_qd : nat; tl_qh0 : nat;
  tl_wl : nat; tl_ntb : nat;
  tl_xb : nat; tl_ob : nat }.

Definition gen_bttile_pre (c : tbt) (iv : btinit) (tile : nat) : M bttile :=
  pg <- imm "arith.remui" tile (tbt_bands c) ;; t1 <- imm "arith.divui" tile (tbt_bands c) ;;
  qd <- imm "arith.remui" t1 (bt_depth c) ;; t2 <- imm "arith.divui" t1 (bt_depth c) ;;
  ocb <- (if Nat.eqb (tbt_ocb c) 1 then ret (bi_c0 iv) else imm "arith.remui" t2 (tbt_ocb c)) ;;
  b <- (if Nat.eqb (tbt_ocb c) 1 then ret t2 else imm "arith.divui" t2 (tbt_ocb c)) ;;
  qh0 <- imm "arith.muli" pg (bt_band c) ;;
  nt0 <- imm "arith.muli" ocb 8 ;; ntile <- ib "arith.addi" nt0 (bi_warp iv) ;;
  wl0 <- imm "arith.muli" ntile 32 ;; wl <- ib "arith.addi" wl0 (bi_lane iv) ;;
  ntb <- imm "arith.muli" ntile 8 ;;
  xb <- imm "arith.muli" b (bt_ic c) ;; ob <- imm "arith.muli" b (bt_oc c) ;;
  ret (mk_bttile qd qh0 wl ntb xb ob).

(** ** Asynchronous row copy into slot [st] *)
Definition gen_bt_load_row_arm (c : tbt) (iv : btinit) (tl : bttile) (wide : bool)
    (hok hw : nat) (st : nat) : M async_mlir_stmt :=
  let rpp := tbt_nt / tbt_ch4 c in
  let span := rpp * tbt_rst c * 4 in
  r <- region (
    lines <- mmap (fun u =>
      rr <- tg_addimm (bi_cp_r0 iv) (u * rpp) ;;
      ic <- imm "arith.remui" rr (bt_ic c) ;;
      dz <- imm "arith.divui" rr (bt_ic c) ;;
      dd <- ib "arith.addi" (tl_qd tl) dz ;;
      d1 <- tg_subimm dd (tbt_low c) ;;
      dok <- cmpimm ULt d1 (bt_depth c) ;;
      ok <- bin "arith.andi" i1t hok dok ;;
      x0 <- ib "arith.addi" (tl_xb tl) ic ;;
      x1 <- imm "arith.muli" x0 (bt_depth c) ;;
      x2 <- ib "arith.addi" x1 d1 ;;
      x3 <- imm "arith.muli" x2 (bt_height c * bt_width c) ;;
      x4 <- ib "arith.addi" x3 hw ;;
      src <- ib "arith.addi" x4 (bi_cp_w1 iv) ;;
      if wide then
        sx <- sel idx ok src (bi_c0 iv) ;;
        sz <- sel i32t ok (bi_cp16 iv) (bi_wzero iv) ;;
        p <- tg_gptr (bt_x c) (bt_xty c) (bt_xtext c) sx ;;
        ret (mk_cp_line (vreg (bi_cp_doff iv)) (u * span) span (vreg p) 16 (Some (vreg sz)) [])
      else
        ws <- mmap (fun e =>
          srce <- tg_addimm src e ;;
          sx <- sel idx ok srce (bi_c0 iv) ;;
          sz <- sel i32t ok (bi_cp4 iv) (bi_wzero iv) ;;
          p <- tg_gptr (bt_x c) (bt_xty c) (bt_xtext c) sx ;;
          ret (vreg p, Some (vreg sz))) [0; 1; 2; 3] ;;
        ret (mk_cp_line (vreg (bi_cp_doff iv)) (u * span) span ""%string 16 None ws)) (seq 0 (tbt_passes c)) ;;
    tg_c <- tagq ;;
    emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN tg_c (mk_smem_slot_ref 0 st) lines "ca"%string))) ;;
  ret (snd r).

Definition gen_bt_load_row (c : tbt) (iv : btinit) (tl : bttile) (rr_val : nat) (st : nat) : M async_mlir_stmt :=
  pre <- region (
    hh <- ib "arith.addi" (tl_qh0 tl) rr_val ;;
    h1 <- tg_subimm hh (tbt_low c) ;;
    hok <- cmpimm ULt h1 (bt_height c) ;;
    hw <- imm "arith.muli" h1 (bt_width c) ;;
    ret (hok, hw)) ;;
  let '((hok, hw), pres) := pre in
  arm_w <- gen_bt_load_row_arm c iv tl true hok hw st ;;
  arm_s <- gen_bt_load_row_arm c iv tl false hok hw st ;;
  ret (AsyncSeq pres (AsyncBranchIf (vreg (bi_wide iv)) arm_w (Some arm_s))).

Fixpoint gen_bt_load_seq (c : tbt) (iv : btinit) (tl : bttile) (base_rr : M nat) (lo cnt : nat)
    : M async_mlir_stmt :=
  match cnt with
  | 0 => ret AsyncSkip
  | 1 =>
      r <- region (b <- base_rr ;; tg_addimm b lo) ;;
      let '(rv, ps) := r in
      s <- gen_bt_load_row c iv tl rv lo ;;
      ret (AsyncSeq ps s)
  | S cnt' =>
      r <- region (b <- base_rr ;; tg_addimm b lo) ;;
      let '(rv, ps) := r in
      s1 <- gen_bt_load_row c iv tl rv lo ;;
      s2 <- gen_bt_load_seq c iv tl base_rr (S lo) cnt' ;;
      ret (AsyncSeq (AsyncSeq ps s1) s2)
  end.

Definition bt_commit : async_mlir_stmt := AsyncNvvm NvvmCpAsyncCommitGroup.

(** ** Channel loop body: A fragments from sliding ring, B fragments from packed weights, [mma.sync] *)
Definition tbt_acc_idx (ph mt r : nat) : nat := (ph * 2 + mt) * 4 + r.

Fixpoint tbt_set_nth {A : Type} (l : list A) (i : nat) (v : A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: r, 0 => v :: r
  | x :: r, S i' => x :: tbt_set_nth r i' v
  end.

Definition tbt_set_quad (accs : list nat) (ph mt : nat) (ds : list nat) : list nat :=
  let b := (ph * 2 + mt) * 4 in
  tbt_set_nth (tbt_set_nth (tbt_set_nth (tbt_set_nth accs b (nth 0 ds 0))
    (b + 1) (nth 1 ds 0)) (b + 2) (nth 2 ds 0)) (b + 3) (nth 3 ds 0).

Definition gen_bt_offset (c : tbt) (iv : btinit) (kca kcb : nat) (accs : list nat) (G : nat) : M (list nat) :=
  let gz := tbt_gz c G in
  let gy := tbt_gy c G in
  let gx := tbt_gx c G in
  let ct := tbt_ct c in
  let rst := tbt_rst c in
  let sb := tbt_slot_bytes c in
  (* load & round A fragments of both m-tiles from slots [dr + gy] *)
  afrags <- mmap (fun mt =>
    let dr := mt / ct in
    let cb := 16 * (mt mod ct) in
    let st := dr + gy in
    let base_const := gz * bt_ic c * rst + tbt_col0 c + cb + gx - tbt_low c in
    b0 <- ib "arith.addi" (bi_tg iv) kca ;;
    b <- tg_addimm b0 base_const ;;
    mmap (fun i =>
      let off := match i with 0 => 0 | 1 => 8 | 2 => 4 * rst | _ => 4 * rst + 8 end in
      wi <- tg_addimm b off ;;
      wb <- imm "arith.muli" wi 4 ;; wb64 <- icast wb i64t ;;
      d <- fresh ;; tg <- tagq ;;
      emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 0 st)
              (mk_cp_line (vreg wb64) 0 sb ""%string 4 None []))) ;;;
      bin "arith.addi" i32t d (bi_whalf iv)) [0; 1; 2; 3]) [0; 1] ;;
  (* for each phase with a tap at G: load packed B pair, round, issue 2 mma.sync *)
  let fix go_phases (phs : list nat) (cur : list nat) : M (list nat) :=
    match phs with
    | [] => ret cur
    | ph :: rest =>
        match tbt_phase_tap c ph G with
        | Some tap =>
            f <- tg_addimm kcb ((tbt_taps c - 1 - tap) * tbt_kc c * tbt_ntiles c * 32) ;;
            e0 <- imm "arith.muli" f 2 ;;
            e1 <- imm "arith.addi" e0 1 ;;
            wf0 <- op1 "memref.load" f32t [(bt_w c, bt_wty c); (e0, idx)] [] ;;
            wf1 <- op1 "memref.load" f32t [(bt_w c, bt_wty c); (e1, idx)] [] ;;
            wb0 <- op1 "arith.bitcast" i32t [(wf0, f32t)] [] ;;
            wb1 <- op1 "arith.bitcast" i32t [(wf1, f32t)] [] ;;
            b0 <- bin "arith.addi" i32t wb0 (bi_whalf iv) ;;
            b1 <- bin "arith.addi" i32t wb1 (bi_whalf iv) ;;
            ds0 <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg0 <- tagq ;;
            emit (AsyncNvvm (NvvmMmaSyncU tg0 ds0 (nth 0 afrags []) [b0; b1]
                    (map (fun r => nth (tbt_acc_idx ph 0 r) cur 0) [0; 1; 2; 3])
                    "m = 16, n = 8, k = 8" "tf32")) ;;;
            let cur1 := tbt_set_quad cur ph 0 ds0 in
            ds1 <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg1 <- tagq ;;
            emit (AsyncNvvm (NvvmMmaSyncU tg1 ds1 (nth 1 afrags []) [b0; b1]
                    (map (fun r => nth (tbt_acc_idx ph 1 r) cur1 0) [0; 1; 2; 3])
                    "m = 16, n = 8, k = 8" "tf32")) ;;;
            let cur2 := tbt_set_quad cur1 ph 1 ds1 in
            go_phases rest cur2
        | None => go_phases rest cur
        end
    end in
  go_phases (seq 0 8) accs.

Definition gen_bt_kc_body (c : tbt) (iv : btinit) (tl : bttile) (kc : nat) (in_accs : list nat)
    : M (list nat) :=
  kca <- imm "arith.muli" kc (8 * tbt_rst c) ;;
  kcb0 <- imm "arith.muli" kc (tbt_ntiles c * 32) ;;
  kcb <- ib "arith.addi" kcb0 (tl_wl tl) ;;
  let fix go (gs : list nat) (cur : list nat) : M (list nat) :=
    match gs with
    | [] => ret cur
    | G :: rest => cur' <- gen_bt_offset c iv kca kcb cur G ;; go rest cur'
    end in
  go (tbt_used c) in_accs.

(** ** Direct register-to-global epilogue stores (64-bit [vector<2xf32>] when 8B-aligned, else 2x [memref.store]) *)
Definition gen_bt_epilogue (c : tbt) (iv : btinit) (tl : bttile) (itm : nat) (accs : list nat) : M unit :=
  let ct := tbt_ct c in
  qhi <- ib "arith.addi" (tl_qh0 tl) itm ;;
  c2t <- imm "arith.muli" (bi_t iv) 2 ;;
  ch0 <- ib "arith.addi" (tl_ntb tl) c2t ;;
  ys <- mmap (fun e =>
    ch <- tg_addimm ch0 e ;;
    row <- ib "arith.addi" (tl_ob tl) ch ;;
    ok <- cmp ULt idx row (bt_rows c) ;;
    base <- imm "arith.muli" row (tbt_out_plane c) ;;
    ret (ok, base)) [0; 1] ;;
  mfor 4 (fun rdh =>
    let rd := rdh / 2 in let rh := rdh mod 2 in
    mfor 2 (fun mt =>
      let cb := 16 * (mt mod ct) in
      qh <- tg_addimm qhi (mt / ct) ;;
      oh0 <- imm "arith.muli" qh 2 ;; oh <- tg_addimm oh0 rh ;;
      p0 <- imm "arith.muli" (tl_qd tl) 2 ;; od <- tg_addimm p0 rd ;;
      p1 <- imm "arith.muli" od (bt_out_h c) ;; p2 <- ib "arith.addi" p1 oh ;;
      p3 <- imm "arith.muli" p2 (bt_out_w c) ;;
      mfor 4 (fun r =>
        let e := r mod 2 in
        let '(ok, base) := nth e ys (0, 0) in
        qw <- tg_addimm (bi_g iv) (cb + 8 * (r / 2)) ;;
        ow <- imm "arith.muli" qw 2 ;;
        pos <- ib "arith.addi" p3 ow ;;
        gi <- ib "arith.addi" base pos ;;
        let v0 := nth (tbt_acc_idx (2 * rdh) mt r) accs 0 in
        let v1 := nth (tbt_acc_idx (2 * rdh + 1) mt r) accs 0 in
        vbody <- region (
          tg_v <- tagq ;;
          emit (AsyncNvvm (NvvmGlobalVecStore tg_v [v0; v1] (bt_o c) (bt_oty c) (bt_otext c) gi 8))) ;;
        sbody <- region (
          gi1 <- imm "arith.addi" gi 1 ;;
          emit (AsyncPrim (mkp "memref.store" [(v0, f32t); (bt_o c, bt_oty c); (gi, idx)] [] [])) ;;;
          emit (AsyncPrim (mkp "memref.store" [(v1, f32t); (bt_o c, bt_oty c); (gi1, idx)] [] []))) ;;
        ok_v <- bin "arith.andi" i1t ok (bi_o8 iv) ;;
        ok_s <- bin "arith.andi" i1t ok (bi_no8 iv) ;;
        emit (AsyncLocalIf (vreg ok_v) (snd vbody)) ;;;
        emit (AsyncLocalIf (vreg ok_s) (snd sbody))))).

(** ** Kernel builder *)
Definition gen_btkernel (c : tbt) : M bt_kernel :=
  ini <- region (gen_btinit c) ;;
  let '(iv, inis) := ini in
  tile <- fresh ;;
  tpre <- region (gen_bttile_pre c iv tile) ;;
  let '(tl, tpres) := tpre in
  (* prologue group 0: rows [0 .. WIN - 1] *)
  p0_body <- gen_bt_load_seq c iv tl (ret (bi_c0 iv)) 0 (tbt_win c) ;;
  let pro0 := AsyncSeq p0_body bt_commit in
  (* prologue group 1: rows [WIN .. WIN + MROWS - 1] if 1 < NIT *)
  p1_body <- gen_bt_load_seq c iv tl (ret (bi_c0 iv)) (tbt_win c) (tbt_mrows c) ;;
  pro1 <- (if Nat.ltb 1 (tbt_nit c) then
             ret (AsyncSeq p1_body bt_commit)
           else
             fls <- region (cmp Ne idx (bi_c0 iv) (bi_c0 iv)) ;;
             ret (AsyncSeq (snd fls) (AsyncSeq (AsyncBranchIf (vreg (fst fls)) p1_body None) bt_commit))) ;;
  (* iteration loop: itm = 0 to NIT * MROWS step MROWS *)
  itm <- fresh ;;
  itg_pre <- region (
    it2 <- imm "arith.addi" itm (2 * tbt_mrows c) ;;
    cmp ULt idx it2 (bi_ub_rows iv)) ;;
  let '(pre_cond, itg_pres) := itg_pre in
  itg_body <- gen_bt_load_seq c iv tl (ret itm) (tbt_win c + tbt_mrows c) (tbt_mrows c) ;;
  let it_g := AsyncSeq itg_pres (AsyncSeq (AsyncBranchIf (vreg pre_cond) itg_body None) bt_commit) in
  (* channel loop *)
  kc <- fresh ;;
  let a0 := repeat (bi_fz iv) 64 in
  aa <- tgc_mk_accs a0 ;;
  kcb <- region (gen_bt_kc_body c iv tl kc (map fst aa)) ;;
  let kc_args := tgc_la a0 (fst kcb) aa f32t in
  (* epilogue *)
  ep <- region (gen_bt_epilogue c iv tl itm (map snd aa)) ;;
  ret (mk_bt_kernel (AsyncSeq inis sbar)
         (vreg tile) (vreg (bi_bid iv)) (vreg (bi_tiles iv)) (vreg (bi_cgrid iv))
         tpres pro0 pro1
         (vreg itm) (vreg (bi_ub_rows iv)) (vreg (bi_st_rows iv))
         it_g
         (vreg kc) (vreg (bi_kcn iv)) kc_args (snd kcb)
         (snd ep)).

Definition tbt_kernel (c : tbt) : bt_kernel := fst (gen_btkernel c (mk_gst (bt_first c) [])).

(** ** Checks and one-role soundness theorem for [tbt_kernel] *)
Definition tbt_rs (c : tbt) : ring_spec :=
  mk_ring_spec [0] (tbt_nslot c) (fun _ => tbt_nslot c) (fun _ => 0)
    1 false (fun _ => false) (fun _ => 1).

Definition tbt_threads : role_id -> nat := fun _ => tbt_nt.

Definition tbt_plan (c : tbt) : smem_plan :=
  let bytes := tbt_nslot c * tbt_slot_bytes c in
  mk_smem_plan [mk_smem_region 0 0 (tbt_slot_bytes c)] bytes (bytes + 1056).

Definition tbt_sig (c : tbt) : list (string * string) :=
  [(vreg (bt_x c), bt_xtext c); (vreg (bt_w c), bt_wtext c); (vreg (bt_o c), bt_otext c);
   (vreg (bt_rows c), "index");
   (vreg (bt_px c), "index"); (vreg (bt_pw c), "index"); (vreg (bt_po c), "index")]%string.

Definition tbt_uc (k : bt_kernel) : list string := stmt_branch_conds (bt_prog k).

Definition tbt_gate (c : tbt) (k : bt_kernel) : bool :=
  Nat.ltb 0 (tbt_mrows c) && Nat.leb (tbt_mrows c) (tbt_win c) &&
  bt_gate (tbt_mrows c) (tbt_win c) tbt_nt (tbt_rs c) (tbt_uc k) (tbt_sig c) (tbt_plan c) k.

Theorem tbt_gate_one_role : forall c k, tbt_gate c k = true ->
  forall bo tc,
    bridge_safe (ring_st0g (tbt_nslot c) tbt_nt) (solo (bt_trace (tbt_mrows c) (tbt_win c) tbt_nt bo tc k)) /\
    thread_settled (bt_trace (tbt_mrows c) (tbt_win c) tbt_nt bo tc k).
Proof.
  intros c k H bo tc.
  unfold tbt_gate in H. rewrite !Bool.andb_true_iff in H.
  destruct H as [[Hm Hw] Hg].
  apply Nat.ltb_lt in Hm. apply Nat.leb_le in Hw.
  assert (Hnt : layout_okb 1 (fun _ => tbt_nt) = true) by reflexivity.
  exact (bt_gate_one_role (tbt_mrows c) (tbt_win c) tbt_nt Hm Hw Hnt (tbt_rs c) (tbt_uc k) (tbt_sig c) (tbt_plan c) k Hg bo tc).
Qed.

Definition tbt_print_body (c : tbt) (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : bt_kernel) : string :=
  ext_preamble (tbt_rs c) tbt_threads (tbt_plan c) ind (ext_validator_prog (bt_prog k)) (bk_init k) ++
  print_bt (ext_kernel_hook_elem rp rt (tbt_rs c)) ind k.
