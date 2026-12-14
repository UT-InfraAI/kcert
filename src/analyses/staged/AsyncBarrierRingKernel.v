(** * Two-stage ping-pong barrier kernels (KCert #1706 Wave 4)

    Generalizes [AsyncBarrierKernel] to [n_ring] double-buffered (depth-2)
    shared-memory operands plus [n_static] single-stage (depth-1) operands
    under one role of [nt] threads, so a K-loop [AsyncFor] rotates slots by
    [(iv + stage) mod 2] with a SINGLE [gpu.barrier] per window (matching
    legacy's exact 4-barrier / 2-barrier SASS budget without unrolling by 2).

    - [sb2_check] is a decidable parity-aware abstract interpreter over
      [(avail, written, read)] slot sets on [N = 2 * n_ring + n_static] slots.
      For [AsyncFor] at entry parity [par], it computes an alternating 2-step
      inductive invariant [(inv0, inv1)] covering all even and odd trip counts.
    - [bk2_gate_one_role] proves [bridge_safe /\ thread_settled] for every
      branch oracle [bo] and trip-count oracle [tc], with zero [spec/] edits.
    - [bk2_print_body] prints dynamic [(iv + stage) mod 2] slot pointers inside
      declared rotating loop IVs and static preamble slot pointers elsewhere. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection
  AsyncEpochBridge AsyncRingOneRole AsyncOpConsistency AsyncPrimGuard AsyncKernelExt
  AsyncVxKernel AsyncBarrierKernel.
Import ListNotations.
Local Open Scope nat_scope.

(** ** Two-stage ping-pong configuration *)

Definition bk2_slots (n_ring n_static : nat) : nat := 2 * n_ring + n_static.

Definition bk2_rs (n_ring n_static : nat) : ring_spec :=
  mk_ring_spec [0] 2
    (fun b => if b <? n_ring then 2 else 1)
    (fun b => if b <? n_ring then 2 * b else 2 * n_ring + (b - n_ring))
    1 false (fun _ => false) (fun _ => 0).

Definition bk2_slot (n_ring : nat) (r : smem_slot_ref) (it : nat) : slot_id :=
  if r.(ssr_buf) <? n_ring then 2 * r.(ssr_buf) + (it + r.(ssr_stage)) mod 2
  else 2 * n_ring + (r.(ssr_buf) - n_ring).

Definition bk2_cfg (n_ring : nat) : async_check_cfg :=
  mk_async_check_cfg 1 [0] (fun _ => 0) (bk2_slot n_ring) (fun m _ => mr_id m) (fun _ _ => false).

Definition bk2_trace (n_ring nt : nat) (bo : list nat -> bool) (tc : list nat -> nat)
    (s : async_mlir_stmt) : list epoch_action :=
  stmt_trace (fun _ => nt) bo tc (bk2_cfg n_ring) [0] false 0 [] (ext_flatten s).

Lemma bk2_slot_mod2 : forall n_ring r it,
  bk2_slot n_ring r it = bk2_slot n_ring r (it mod 2).
Proof.
  intros n_ring r it. unfold bk2_slot.
  destruct (r.(ssr_buf) <? n_ring); [|reflexivity].
  f_equal. rewrite <- Nat.Div0.add_mod_idemp_l. reflexivity.
Qed.

(** ** Decidable parity-aware barrier checker *)

Fixpoint sb2_check (n_ring n_static : nat) (par : nat) (st : sb_state) (s : async_mlir_stmt)
    : option sb_state :=
  let n := bk2_slots n_ring n_static in
  match s with
  | AsyncSkip | AsyncPrim _ => Some st
  | AsyncBarrier _ => let '(av, _, _) := st in Some (av, [], [])
  | AsyncSmemLoad _ _ r _
  | AsyncNvvm (NvvmSmemLoadAt _ _ r _)
  | AsyncNvvm (NvvmSmemVecLoadAt _ _ r _) =>
      sb_step_read n st (bk2_slot n_ring r par)
  | AsyncSmemStore _ _ r _
  | AsyncNvvm (NvvmSmemStoreN _ r _ _)
  | AsyncNvvm (NvvmSmemVecStoreN _ r _ _) =>
      sb_step_write n st (bk2_slot n_ring r par)
  | AsyncNvvm op => if sb_nvvm_scalar op then Some st else None
  | AsyncSeq s1 s2 =>
      match sb2_check n_ring n_static par st s1 with
      | Some st1 => sb2_check n_ring n_static par st1 s2
      | None => None
      end
  | AsyncLocalIf _ body => sb2_check n_ring n_static par st body
  | AsyncBranchIf _ tb eo =>
      match sb2_check n_ring n_static par st tb,
            match eo with Some eb => sb2_check n_ring n_static par st eb | None => Some st end with
      | Some s1, Some s2 => Some (sb_join s1 s2)
      | _, _ => None
      end
  | AsyncBranchIfV _ _ tb eb =>
      match sb2_check n_ring n_static par st tb, sb2_check n_ring n_static par st eb with
      | Some s1, Some s2 => Some (sb_join s1 s2)
      | _, _ => None
      end
  | AsyncRoleIf _ _ _ _ _ => None
  | AsyncFor _ _ _ _ _ body =>
      let par1 := (1 - par) in
      match sb2_check n_ring n_static par st body with
      | None => None
      | Some s1 =>
          match sb2_check n_ring n_static par1 s1 body with
          | None => None
          | Some s2 =>
              let inv0 := sb_join st s2 in
              match sb2_check n_ring n_static par inv0 body with
              | None => None
              | Some inv1 =>
                  match sb2_check n_ring n_static par1 inv1 body with
                  | None => None
                  | Some s2' =>
                      if sb_le s2' inv0 then Some (sb_join inv0 inv1) else None
                  end
              end
          end
      end
  end.

(** ** Soundness *)

Section Soundness.
Variable n_ring n_static nt : nat.
Let n := bk2_slots n_ring n_static.
Hypothesis Hnt : layout_okb 1 (fun _ => nt) = true.

Lemma flip_par : forall i, (S i) mod 2 = 1 - (i mod 2).
Proof.
  intros i.
  assert (H : i mod 2 < 2) by (apply Nat.mod_upper_bound; lia).
  rewrite <- Nat.add_1_r, Nat.Div0.add_mod.
  destruct (i mod 2) as [|[|k]]; try lia; reflexivity.
Qed.

Lemma sb2_check_sound_aux : forall bo tc s it p st st' a t,
  sb2_check n_ring n_static (it mod 2) st s = Some st' ->
  state_rel n st a t ->
  exists a' t',
    arun n n nt a (stmt_trace (fun _ => nt) bo tc (bk2_cfg n_ring) [0] false it p s) = Some a' /\
    settle_run t (stmt_trace (fun _ => nt) bo tc (bk2_cfg n_ring) [0] false it p s) = Some t' /\
    state_rel n st' a' t'.
Proof.
  intros bo tc s.
  induction s as
    [prim
    |op
    |dst ty r w
    |val ty r w
    |bid
    |iv lo hi step iargs body IH
    |pred active el tb eo IHt IHe
    |cond tb eo IHt IHe
    |s1 s2 IH1 IH2
    |
    |cond body IH
    |cond rs tb eb IHt IHe] using stmt_ind'.
  - (* AsyncPrim *)
    intros it p st st' a t Hc Hrel. cbn [sb2_check] in Hc. injection Hc as <-.
    cbn [stmt_trace].
    destruct (scalar_actions_preserve n nt st a t _ Hrel (lower_prim_scalar0 prim)) as [Ha Hs].
    exists a, t; auto.
  - (* AsyncNvvm *)
    intros it p st st' a t Hc Hrel. cbn [sb2_check] in Hc.
    destruct op; cbn [sb_nvvm_scalar] in Hc; try discriminate.
    + (* NvvmMmaSyncU *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op (bk2_cfg n_ring) [0] false it (NvvmMmaSyncU tag dsts a0 b c shape dtype)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. rewrite app_nil_r in Ha.
        apply in_app_or in Ha as [Ha|Ha]; apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve n nt st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmGlobalPtr *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op (bk2_cfg n_ring) [0] false it (NvvmGlobalPtr dst mref mty mtext off)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. destruct Ha as [<-|[<-|[<-|[]]]]; eauto. }
      destruct (scalar_actions_preserve n nt st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmGlobalVecStore *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op (bk2_cfg n_ring) [0] false it (NvvmGlobalVecStore tag vals mref mty mtext ix align)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. rewrite app_nil_r in Ha.
        apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve n nt st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmSmemLoadAt *)
      cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bk2_cfg app].
      rewrite (bk2_slot_mod2 n_ring src_slot it).
      change [ActGenericRead 0 (bk2_slot n_ring src_slot (it mod 2)); ActScalarRegWrite 0 dst]
        with ([ActGenericRead 0 (bk2_slot n_ring src_slot (it mod 2))] ++ [ActScalarRegWrite 0 dst]).
      destruct (step_read_ok n nt st st' (bk2_slot n_ring src_slot (it mod 2)) a t Hc Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
      rewrite arun_app, settle_run_app, Ha1, Hs1.
      assert (Hsc : forall act, In act [ActScalarRegWrite 0 dst] -> exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x)
        by (intros act [<-|[]]; eauto).
      destruct (scalar_actions_preserve n nt st' a1 t1 _ Hr1 Hsc) as [Ha2 Hs2].
      exists a1, t1; auto.
    + (* NvvmSmemStoreN *)
      cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bk2_cfg]. rewrite app_nil_r.
      rewrite (bk2_slot_mod2 n_ring dst_slot it).
      assert (Hsc : forall act, In act (map (ActScalarRegRead 0) (map fst (smem_store_words w0 ws))) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve n nt st a t _ Hrel Hsc) as [Ha1 Hs1].
      rewrite arun_app, settle_run_app, Ha1, Hs1.
      exact (step_write_ok n nt st st' (bk2_slot n_ring dst_slot (it mod 2)) a t Hc Hrel).
    + (* NvvmSqrtRnF *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op (bk2_cfg n_ring) [0] false it (NvvmSqrtRnF dst src)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. destruct Ha as [<-|[<-|[]]]; eauto. }
      destruct (scalar_actions_preserve n nt st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmTrap *)
      injection Hc as <-. exists a, t; auto.
    + (* NvvmGlobalVecLoad *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op (bk2_cfg n_ring) [0] false it (NvvmGlobalVecLoad tag dsts mref mty mtext ix align)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. rewrite app_nil_r in Ha.
        destruct Ha as [<-|[<-|Ha]]; [eauto|eauto|].
        apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve n nt st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmGlobalSelectVecLoad4 *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op (bk2_cfg n_ring) [0] false it
                (NvvmGlobalSelectVecLoad4 tag dsts c_hi c_lo m0 m1 m2 m3 mty mtext ix align)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. rewrite app_nil_r in Ha.
        destruct Ha as [<-|[<-|[<-|[<-|[<-|[<-|[<-|Ha]]]]]]]; try eauto.
        apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve n nt st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmSmemVecLoadAt *)
      cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bk2_cfg]. rewrite app_nil_r.
      rewrite (bk2_slot_mod2 n_ring src_slot it).
      change (ActGenericRead 0 (bk2_slot n_ring src_slot (it mod 2)) :: map (ActScalarRegWrite 0) dsts)
        with ([ActGenericRead 0 (bk2_slot n_ring src_slot (it mod 2))] ++ map (ActScalarRegWrite 0) dsts).
      destruct (step_read_ok n nt st st' (bk2_slot n_ring src_slot (it mod 2)) a t Hc Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
      rewrite arun_app, settle_run_app, Ha1, Hs1.
      assert (Hsc : forall act, In act (map (ActScalarRegWrite 0) dsts) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve n nt st' a1 t1 _ Hr1 Hsc) as [Ha2 Hs2].
      exists a1, t1; auto.
    + (* NvvmSmemVecStoreN *)
      cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bk2_cfg]. rewrite app_nil_r.
      rewrite (bk2_slot_mod2 n_ring dst_slot it).
      assert (Hsc : forall act, In act (map (ActScalarRegRead 0) (flat_map fst (smem_vec_store_words w0 ws))) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve n nt st a t _ Hrel Hsc) as [Ha1 Hs1].
      rewrite arun_app, settle_run_app, Ha1, Hs1.
      exact (step_write_ok n nt st st' (bk2_slot n_ring dst_slot (it mod 2)) a t Hc Hrel).
    + (* NvvmGlobalAligned16 *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op (bk2_cfg n_ring) [0] false it (NvvmGlobalAligned16 tag dst mref mty mtext)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. destruct Ha as [<-|[<-|[]]]; eauto. }
      destruct (scalar_actions_preserve n nt st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
  - (* AsyncSmemLoad *)
    intros it p st st' a t Hc Hrel. cbn [sb2_check] in Hc.
    cbn [stmt_trace map bk2_cfg acc_slot_index].
    rewrite (bk2_slot_mod2 n_ring r it).
    exact (step_read_ok n nt st st' _ a t Hc Hrel).
  - (* AsyncSmemStore *)
    intros it p st st' a t Hc Hrel. cbn [sb2_check] in Hc.
    cbn [stmt_trace map bk2_cfg acc_slot_index].
    rewrite (bk2_slot_mod2 n_ring r it).
    exact (step_write_ok n nt st st' _ a t Hc Hrel).
  - (* AsyncBarrier *)
    intros it p [[av w] rd] st' a t Hc [Ha Hs]. cbn [sb2_check] in Hc. injection Hc as <-.
    destruct Ha as (Hq & Hp & Hv & Hlen & Hinv).
    destruct Hs as (Hc & _ & _).
    destruct t as [tw tr tm tf tfm ta te tl tcp twg tbk].
    unfold ts_clean in Hc; cbn [ts_w ts_r ts_m ts_f ts_fm ts_a ts_e ts_l ts_cp ts_wg ts_bulk] in Hc.
    destruct Hc as (Em & Ef & Efm & Ea & Ee & El & Ecp & Ewg & Ebk); subst.
    cbn [stmt_trace threads_sum map fold_right]. rewrite Nat.add_0_r.
    eexists (mk_astate (aq a) (ap a) (aav a) (vbar (AsyncRingOneRole.av a))),
            (mk_thread_sync [] [] [] false false [] [] false ([], []) ([], []) ([], [])).
    split; [cbn [arun astep]; rewrite !Nat.eqb_refl; reflexivity|].
    split; [reflexivity|].
    split.
    + unfold arun_ok; cbn [aq ap AsyncRingOneRole.av aav].
      rewrite Hv. split; [exact Hq|]. split; [exact Hp|]. split; [reflexivity|]. split; [exact Hlen|exact Hinv].
    + unfold settle_ok, ts_clean; cbn; repeat split; intros x [].
  - (* AsyncFor *)
    intros it p st st' a t Hc Hrel. cbn [sb2_check] in Hc.
    set (par0 := it mod 2) in *.
    set (par1 := 1 - par0) in *.
    destruct (sb2_check n_ring n_static par0 st body) as [s1|] eqn:E1; [|discriminate].
    destruct (sb2_check n_ring n_static par1 s1 body) as [s2|] eqn:E2; [|discriminate].
    set (inv0 := sb_join st s2) in *.
    destruct (sb2_check n_ring n_static par0 inv0 body) as [inv1|] eqn:Einv1; [|discriminate].
    destruct (sb2_check n_ring n_static par1 inv1 body) as [s2'|] eqn:Es2'; [|discriminate].
    destruct (sb_le s2' inv0) eqn:Ele; [|discriminate].
    injection Hc as <-.
    cbn [stmt_trace].
    assert (Hrel0 : state_rel n inv0 a t) by (eapply state_rel_le; [apply sb_le_join_l | exact Hrel]).
    assert (Hloop : forall k start a0 t0,
      (start mod 2 = par0 -> state_rel n inv0 a0 t0) ->
      (start mod 2 = par1 -> state_rel n inv1 a0 t0) ->
      exists a' t',
        arun n n nt a0 (concat (map (fun i => stmt_trace (fun _ => nt) bo tc (bk2_cfg n_ring) [0] false i (p ++ [i]) body) (seq start k))) = Some a' /\
        settle_run t0 (concat (map (fun i => stmt_trace (fun _ => nt) bo tc (bk2_cfg n_ring) [0] false i (p ++ [i]) body) (seq start k))) = Some t' /\
        state_rel n (sb_join inv0 inv1) a' t').
    { induction k as [|k IHk]; intros start a0 t0 H0 H1.
      - cbn [seq map concat arun settle_run]. exists a0, t0.
        split; [reflexivity|]. split; [reflexivity|].
        assert (Hmod : start mod 2 = par0 \/ start mod 2 = par1).
        { assert (Hs : start mod 2 < 2) by (apply Nat.mod_upper_bound; lia).
          assert (Hp : par0 < 2) by (unfold par0; apply Nat.mod_upper_bound; lia).
          unfold par1. lia. }
        destruct Hmod as [Hm|Hm].
        + eapply state_rel_le; [apply sb_le_join_l | exact (H0 Hm)].
        + eapply state_rel_le; [apply sb_le_join_r | exact (H1 Hm)].
      - cbn [seq map concat].
        assert (Hmod : start mod 2 = par0 \/ start mod 2 = par1).
        { assert (Hs : start mod 2 < 2) by (apply Nat.mod_upper_bound; lia).
          assert (Hp : par0 < 2) by (unfold par0; apply Nat.mod_upper_bound; lia).
          unfold par1. lia. }
        assert (Hflip : forall x, x < 2 -> 1 - (1 - x) = x) by lia.
        destruct Hmod as [Hm|Hm].
        + assert (Hchk : sb2_check n_ring n_static (start mod 2) inv0 body = Some inv1) by (rewrite Hm; exact Einv1).
          destruct (IH start (p ++ [start]) inv0 inv1 a0 t0 Hchk (H0 Hm)) as (a1 & t1 & Ha1 & Hs1 & Hr1).
          destruct (IHk (S start) a1 t1) as (a2 & t2 & Ha2 & Hs2 & Hr2).
          * intros Hbad. rewrite flip_par, Hm in Hbad.
            assert (Hp : par0 < 2) by (unfold par0; apply Nat.mod_upper_bound; lia). lia.
          * intros _. exact Hr1.
          * exists a2, t2. rewrite arun_app, settle_run_app, Ha1, Hs1. auto.
        + assert (Hchk : sb2_check n_ring n_static (start mod 2) inv1 body = Some s2') by (rewrite Hm; exact Es2').
          destruct (IH start (p ++ [start]) inv1 s2' a0 t0 Hchk (H1 Hm)) as (a1 & t1 & Ha1 & Hs1 & Hr1).
          assert (Hr1' : state_rel n inv0 a1 t1) by (eapply state_rel_le; [exact Ele | exact Hr1]).
          destruct (IHk (S start) a1 t1) as (a2 & t2 & Ha2 & Hs2 & Hr2).
          * intros _. exact Hr1'.
          * intros Hbad. rewrite flip_par, Hm in Hbad.
            assert (Hp : par0 < 2) by (unfold par0; apply Nat.mod_upper_bound; lia).
            unfold par1 in Hbad. lia.
          * exists a2, t2. rewrite arun_app, settle_run_app, Ha1, Hs1. auto. }
    apply (Hloop (tc p - it) it a t).
    + intros _. exact Hrel0.
    + intros Hbad.
      assert (Hp : par0 < 2) by (unfold par0; apply Nat.mod_upper_bound; lia).
      unfold par1 in Hbad. fold par0 in Hbad. lia.
  - (* AsyncRoleIf *)
    intros it p st st' a t Hc _. discriminate Hc.
  - (* AsyncBranchIf *)
    destruct eo as [eb|]; intros it p st st' a t Hc Hrel; cbn [sb2_check] in Hc;
    destruct (sb2_check n_ring n_static (it mod 2) st tb) as [s1|] eqn:E1; [|discriminate| |discriminate].
    + destruct (sb2_check n_ring n_static (it mod 2) st eb) as [s2|] eqn:E2; [|discriminate].
      injection Hc as <-. cbn [stmt_trace]. destruct (bo p).
      * destruct (IHt it (p ++ [0]) st s1 a t E1 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
        exists a1, t1. split; [exact Ha1|]. split; [exact Hs1|].
        eapply state_rel_le; [apply sb_le_join_l | exact Hr1].
      * destruct (IHe it (p ++ [1]) st s2 a t E2 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
        exists a1, t1. split; [exact Ha1|]. split; [exact Hs1|].
        eapply state_rel_le; [apply sb_le_join_r | exact Hr1].
    + injection Hc as <-. cbn [stmt_trace]. destruct (bo p).
      * destruct (IHt it (p ++ [0]) st s1 a t E1 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
        exists a1, t1. split; [exact Ha1|]. split; [exact Hs1|].
        eapply state_rel_le; [apply sb_le_join_l | exact Hr1].
      * exists a, t. split; [reflexivity|]. split; [reflexivity|].
        eapply state_rel_le; [apply sb_le_join_r | exact Hrel].
  - (* AsyncSeq *)
    intros it p st st' a t Hc Hrel. cbn [sb2_check] in Hc.
    destruct (sb2_check n_ring n_static (it mod 2) st s1) as [st1|] eqn:E1; [|discriminate].
    destruct (IH1 it (p ++ [0]) st st1 a t E1 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
    destruct (IH2 it (p ++ [1]) st1 st' a1 t1 Hc Hr1) as (a2 & t2 & Ha2 & Hs2 & Hr2).
    exists a2, t2. cbn [stmt_trace]. rewrite arun_app, settle_run_app, Ha1, Hs1. auto.
  - (* AsyncSkip *)
    intros it p st st' a t Hc Hrel. cbn [sb2_check] in Hc. injection Hc as <-. exists a, t; auto.
  - (* AsyncLocalIf *)
    intros it p st st' a t Hc Hrel. cbn [sb2_check] in Hc. cbn [stmt_trace].
    exact (IH it (p ++ [0]) st st' a t Hc Hrel).
  - (* AsyncBranchIfV *)
    intros it p st st' a t Hc Hrel. cbn [sb2_check] in Hc.
    destruct (sb2_check n_ring n_static (it mod 2) st tb) as [s1|] eqn:E1; [|discriminate].
    destruct (sb2_check n_ring n_static (it mod 2) st eb) as [s2|] eqn:E2; [|discriminate].
    injection Hc as <-. cbn [stmt_trace]. destruct (bo p).
    + destruct (IHt it ((p ++ [0]) ++ [0]) st s1 a t E1 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
      destruct (scalar_actions_preserve n nt s1 a1 t1 _ Hr1 (lower_prim_scalar0 (brv_carry_prim br_then rs))) as [Ha2 Hs2].
      exists a1, t1. rewrite arun_app, settle_run_app, Ha1, Hs1.
      split; [exact Ha2|]. split; [exact Hs2|]. eapply state_rel_le; [apply sb_le_join_l | exact Hr1].
    + destruct (IHe it ((p ++ [1]) ++ [0]) st s2 a t E2 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
      destruct (scalar_actions_preserve n nt s2 a1 t1 _ Hr1 (lower_prim_scalar0 (brv_carry_prim br_else rs))) as [Ha2 Hs2].
      exists a1, t1. rewrite arun_app, settle_run_app, Ha1, Hs1.
      split; [exact Ha2|]. split; [exact Hs2|]. eapply state_rel_le; [apply sb_le_join_r | exact Hr1].
Qed.

Theorem sb2_check_one_role : forall s st',
  sb2_check n_ring n_static 0 ([], [], []) (ext_flatten s) = Some st' ->
  forall bo tc,
    bridge_safe (ring_st0g n nt) (solo (bk2_trace n_ring nt bo tc s)) /\
    thread_settled (bk2_trace n_ring nt bo tc s).
Proof.
  intros s st' Hc bo tc.
  destruct (sb2_check_sound_aux bo tc (ext_flatten s) 0 [] ([], [], []) st' (a0 n) thread_sync0 Hc (state_rel_init n))
    as (a' & t' & Ha & Hs & _).
  split.
  - apply (arun_bridge_safe n n nt Hnt (le_n n)). unfold bk2_trace. rewrite Ha. discriminate.
  - unfold thread_settled, bk2_trace. rewrite Hs. discriminate.
Qed.

End Soundness.

(** ** Kernel gate and printer *)

Definition bk2_gate (n_ring n_static nt : nat) (uc : list string) (sig : list (string * string))
    (plan : smem_plan) (prog : async_mlir_stmt) : bool :=
  match sb2_check n_ring n_static 0 ([], [], []) (ext_flatten prog) with
  | Some _ => true
  | None => false
  end &&
  layout_okb 1 (fun _ => nt) &&
  vk_ext_okb (bk2_rs n_ring n_static) (fun _ => nt) uc sig plan prog.

Theorem bk2_gate_one_role : forall n_ring n_static nt uc sig plan prog,
  bk2_gate n_ring n_static nt uc sig plan prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g (bk2_slots n_ring n_static) nt) (solo (bk2_trace n_ring nt bo tc prog)) /\
    thread_settled (bk2_trace n_ring nt bo tc prog).
Proof.
  intros n_ring n_static nt uc sig plan prog H bo tc.
  unfold bk2_gate in H. apply andb_prop in H as [H _]. apply andb_prop in H as [Hsb Hnt].
  destruct (sb2_check n_ring n_static 0 ([], [], []) (ext_flatten prog)) as [st'|] eqn:Esb; [|discriminate].
  exact (sb2_check_one_role n_ring n_static nt Hnt prog st' Esb bo tc).
Qed.

Definition bk2_is_ring_iv (ring_ivs : list string) (iv : string) : bool :=
  existsb (String.eqb iv) ring_ivs.

Definition bk2_hook (rs : ring_spec) (ring_ivs : list string)
    (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    : async_print_hook :=
  mk_async_print_hook
    (fun ctx r => match ctx with
                  | Some iv => if bk2_is_ring_iv ring_ivs iv then kslot (Some iv) r else kslot None r
                  | None => kslot None r
                  end)
    (fun ctx r => match ctx with
                  | Some iv => if bk2_is_ring_iv ring_ivs iv then kslot_cl (Some iv) r else kslot_cl None r
                  | None => kslot_cl None r
                  end)
    (fun _ m => mr_ptr_ssa m)
    (fun _ _ _ => ""%string)
    (fun ind iv body => if bk2_is_ring_iv ring_ivs iv then ext_print_ref_defs rs ind (Some iv) body else ""%string)
    (ext_prim_line rp) (ext_ty_text rt) false.

Definition bk2_preamble_slots (n_ring n_static : nat) : list smem_slot_ref :=
  flat_map (fun b => [mk_smem_slot_ref b 0; mk_smem_slot_ref b 1]) (seq 0 n_ring) ++
  map (fun b => mk_smem_slot_ref (n_ring + b) 0) (seq 0 n_static).

Definition bk2_print_body (n_ring n_static nt : nat) (ring_ivs : list string) (plan : smem_plan)
    (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (prog : async_mlir_stmt) : string :=
  let rs := bk2_rs n_ring n_static in
  let vp := ext_validator_prog prog in
  (ind ++ "// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes plan) ++ nvvm_newline ++
   ind ++ "%kc_tid = nvvm.read.ptx.sreg.tid.x : i32" ++ nvvm_newline ++
   ext_dsm_lines plan ind ++
   String.concat "" (map (fun c => (ind ++ fst c ++ " = arith.constant " ++
                                    nvvm_nat (fst (snd c)) ++ " : " ++ snd (snd c) ++ nvvm_newline)%string)
                         (dedup_by_name [] (const_table vp))) ++
   String.concat "" (map (fun r => ext_print_slot_def rs ind None r false) (bk2_preamble_slots n_ring n_static)) ++
   print_async_mlir_stmt_with (bk2_hook rs ring_ivs rp rt) None ind prog)%string.
