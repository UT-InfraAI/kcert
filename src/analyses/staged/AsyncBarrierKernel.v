(** * One-role synchronous shared-memory barrier kernels (KCert #1706 Wave 4)

    A one-role kernel (one role of [nt] threads, [n] single-stage shared-memory
    slots [0 .. n-1]) whose actions are generic shared-memory loads and stores
    ([NvvmSmemLoadAt], [NvvmSmemStoreN]), CTA barriers ([AsyncBarrier]),
    scalar primitives ([AsyncPrim]), [NvvmMmaSyncU], [NvvmGlobalPtr],
    [NvvmGlobalVecStore], [NvvmSqrtRnF], and [NvvmTrap], under arbitrary nesting
    of [AsyncFor], [AsyncBranchIf], [AsyncBranchIfV], [AsyncLocalIf], and
    [AsyncSeq].

    - [sb_check] is a decidable abstract interpreter over [(avail, written, read)]
      slot sets that enforces simultaneously:
      1. every generic read targets an initialized slot ([avail]) not written
         since the last barrier;
      2. every generic write targets a slot neither written nor read since the
         last barrier;
      3. every loop establishes an inductive invariant covering 0, 1, 2, ...
         iterations.
    - [bk_gate] combines [sb_check] with the layout check and the printer
      extension's validator [vk_ext_okb] (AsyncVxKernel.v).
    - [bk_gate_one_role] proves [bridge_safe /\ thread_settled] for every branch
      oracle [bo] and trip-count oracle [tc], reusing [AsyncRingOneRole.arun_bridge_safe]
      and [PtxEpochBridge.thread_settled] with zero [spec/] edits. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection
  AsyncEpochBridge AsyncRingOneRole AsyncOpConsistency AsyncPrimGuard AsyncKernelExt
  AsyncVxKernel.
Import ListNotations.
Local Open Scope nat_scope.

(** ** One-role single-stage configuration *)

Definition bk_rs (n : nat) : ring_spec :=
  mk_ring_spec [0] 1 (fun _ => 1) (fun b => b) 1 false (fun _ => false) (fun _ => 0).

Definition bk_cfg : async_check_cfg :=
  mk_async_check_cfg 1 [0] (fun _ => 0) (fun r _ => ssr_buf r) (fun m _ => mr_id m) (fun _ _ => false).

Definition bk_trace (nt : nat) (bo : list nat -> bool) (tc : list nat -> nat)
    (s : async_mlir_stmt) : list epoch_action :=
  stmt_trace (fun _ => nt) bo tc bk_cfg [0] false 0 [] (ext_flatten s).

(** ** Finite-set helpers over slot indices *)

Definition nat_add (x : nat) (xs : list nat) : list nat :=
  if nat_in_list x xs then xs else x :: xs.

Definition nat_union (xs ys : list nat) : list nat :=
  fold_right nat_add ys xs.

Definition nat_inter (xs ys : list nat) : list nat :=
  filter (fun x => nat_in_list x ys) xs.

Definition nat_subset (xs ys : list nat) : bool :=
  forallb (fun x => nat_in_list x ys) xs.

Lemma nat_in_list_iff : forall x xs, nat_in_list x xs = true <-> In x xs.
Proof.
  induction xs as [|y ys IH]; cbn; [split; [discriminate|intros []]|].
  rewrite orb_true_iff, Nat.eqb_eq, IH. split; intros [H|H]; subst; auto.
Qed.

Lemma nat_in_list_false_iff : forall x xs, nat_in_list x xs = false <-> ~ In x xs.
Proof.
  intros x xs. rewrite <- not_true_iff_false, nat_in_list_iff. reflexivity.
Qed.

Lemma in_nat_add : forall x y xs, In y (nat_add x xs) <-> y = x \/ In y xs.
Proof.
  intros x y xs. unfold nat_add. destruct (nat_in_list x xs) eqn:E.
  - apply nat_in_list_iff in E. split; [right; exact H|intros [->|H]; assumption].
  - cbn. split; intros [H|H]; auto.
Qed.

Lemma in_nat_union : forall xs ys z, In z (nat_union xs ys) <-> In z xs \/ In z ys.
Proof.
  unfold nat_union. induction xs as [|x xs IH]; intros ys z; cbn; [tauto|].
  rewrite in_nat_add, IH. split; intros H; intuition congruence.
Qed.

Lemma in_nat_inter : forall xs ys z, In z (nat_inter xs ys) <-> In z xs /\ In z ys.
Proof.
  intros xs ys z. unfold nat_inter. rewrite filter_In, nat_in_list_iff. reflexivity.
Qed.

Lemma nat_subset_spec : forall xs ys, nat_subset xs ys = true <-> (forall z, In z xs -> In z ys).
Proof.
  intros xs ys. unfold nat_subset. rewrite forallb_forall.
  split; intros H z Hz; [apply nat_in_list_iff, H, Hz | apply nat_in_list_iff, H, Hz].
Qed.

(** ** Decidable barrier phase checker *)

Definition sb_state : Type := (list nat * list nat * list nat)%type.

Definition sb_nvvm_scalar (op : nvvm_op) : bool :=
  match op with
  | NvvmMmaSyncU _ _ _ _ _ _ _
  | NvvmGlobalPtr _ _ _ _ _
  | NvvmGlobalVecStore _ _ _ _ _ _ _
  | NvvmGlobalVecLoad _ _ _ _ _ _ _
  | NvvmGlobalSelectVecLoad4 _ _ _ _ _ _ _ _ _ _ _ _
  | NvvmGlobalAligned16 _ _ _ _ _
  | NvvmSqrtRnF _ _
  | NvvmTrap => true
  | _ => false
  end.

Definition sb_step_read (n : nat) (st : sb_state) (b : nat) : option sb_state :=
  let '(av, w, rd) := st in
  if (b <? n) && nat_in_list b av && negb (nat_in_list b w)
  then Some (av, w, nat_add b rd) else None.

Definition sb_step_write (n : nat) (st : sb_state) (b : nat) : option sb_state :=
  let '(av, w, rd) := st in
  if (b <? n) && negb (nat_in_list b w) && negb (nat_in_list b rd)
  then Some (nat_add b av, nat_add b w, rd) else None.

Definition sb_join (s1 s2 : sb_state) : sb_state :=
  let '(av1, w1, r1) := s1 in
  let '(av2, w2, r2) := s2 in
  (nat_inter av1 av2, nat_union w1 w2, nat_union r1 r2).

Definition sb_le (s1 s2 : sb_state) : bool :=
  let '(av1, w1, r1) := s1 in
  let '(av2, w2, r2) := s2 in
  nat_subset av2 av1 && nat_subset w1 w2 && nat_subset r1 r2.

Fixpoint sb_check (n : nat) (st : sb_state) (s : async_mlir_stmt) : option sb_state :=
  match s with
  | AsyncSkip => Some st
  | AsyncPrim _ => Some st
  | AsyncBarrier _ => let '(av, _, _) := st in Some (av, [], [])
  | AsyncSmemLoad _ _ r _ => sb_step_read n st (ssr_buf r)
  | AsyncSmemStore _ _ r _ => sb_step_write n st (ssr_buf r)
  | AsyncNvvm (NvvmSmemLoadAt _ _ r _) => sb_step_read n st (ssr_buf r)
  | AsyncNvvm (NvvmSmemVecLoadAt _ _ r _) => sb_step_read n st (ssr_buf r)
  | AsyncNvvm (NvvmSmemStoreN _ r _ _) => sb_step_write n st (ssr_buf r)
  | AsyncNvvm (NvvmSmemVecStoreN _ r _ _) => sb_step_write n st (ssr_buf r)
  | AsyncNvvm op => if sb_nvvm_scalar op then Some st else None
  | AsyncSeq s1 s2 =>
      match sb_check n st s1 with
      | Some st1 => sb_check n st1 s2
      | None => None
      end
  | AsyncLocalIf _ body => sb_check n st body
  | AsyncBranchIf _ tb eo =>
      match sb_check n st tb,
            match eo with Some eb => sb_check n st eb | None => Some st end with
      | Some s1, Some s2 => Some (sb_join s1 s2)
      | _, _ => None
      end
  | AsyncBranchIfV _ _ tb eb =>
      match sb_check n st tb, sb_check n st eb with
      | Some s1, Some s2 => Some (sb_join s1 s2)
      | _, _ => None
      end
  | AsyncRoleIf _ _ _ _ _ => None
  | AsyncFor _ _ _ _ _ body =>
      match sb_check n st body with
      | None => None
      | Some s1 =>
          let inv := sb_join st s1 in
          match sb_check n inv body with
          | None => None
          | Some s2 => if sb_le s2 inv then Some inv else None
          end
      end
  end.

(** ** Soundness: abstract invariant linking [sb_state] to [arun] and [settle_run] *)

Section Soundness.
Variable n nt : nat.
Hypothesis Hnt : layout_okb 1 (fun _ => nt) = true.

Definition arun_ok (st : sb_state) (a : astate) : Prop :=
  let '(av, _, _) := st in
  aq a = [] /\ ap a = [] /\ AsyncRingOneRole.av a = None /\
  length (aav a) = n /\
  (forall b, In b av -> b < n /\ nth b (aav a) false = true).

Definition ts_clean (t : thread_sync) : Prop :=
  ts_m t = [] /\ ts_f t = false /\ ts_fm t = false /\
  ts_a t = [] /\ ts_e t = [] /\ ts_l t = false /\
  ts_cp t = ([], []) /\ ts_wg t = ([], []) /\ ts_bulk t = ([], []).

Definition settle_ok (st : sb_state) (t : thread_sync) : Prop :=
  let '(_, w, rd) := st in
  ts_clean t /\
  (forall b, In b (ts_w t) -> In b w) /\
  (forall b, In b (ts_r t) -> In b rd).

Definition state_rel (st : sb_state) (a : astate) (t : thread_sync) : Prop :=
  arun_ok st a /\ settle_ok st t.

Lemma state_rel_init : state_rel ([], [], []) (a0 n) thread_sync0.
Proof.
  split.
  - unfold arun_ok, a0. cbn [aq ap AsyncRingOneRole.av aav].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply repeat_length|]. intros x [].
  - unfold settle_ok, ts_clean, thread_sync0. cbn.
    repeat split; intros x [].
Qed.

Lemma state_rel_le : forall s1 s2 a t,
  sb_le s1 s2 = true -> state_rel s1 a t -> state_rel s2 a t.
Proof.
  intros [[av1 w1] r1] [[av2 w2] r2] a t Hle [Ha Hs].
  unfold sb_le in Hle. rewrite !andb_true_iff, !nat_subset_spec in Hle.
  destruct Hle as [[Hav Hw] Hr].
  split.
  - destruct Ha as (Hq & Hp & Hv & Hlen & Hinv).
    split; [exact Hq|]. split; [exact Hp|]. split; [exact Hv|]. split; [exact Hlen|].
    intros z Hz. exact (Hinv z (Hav z Hz)).
  - destruct Hs as (Hc & Hsw & Hsr).
    split; [exact Hc|]. split; [intros z Hz; exact (Hw z (Hsw z Hz)) | intros z Hz; exact (Hr z (Hsr z Hz))].
Qed.

Lemma sb_le_join_l : forall s1 s2, sb_le s1 (sb_join s1 s2) = true.
Proof.
  intros [[av1 w1] r1] [[av2 w2] r2]. unfold sb_le, sb_join.
  rewrite !andb_true_iff, !nat_subset_spec. repeat split; intros z Hz.
  - apply in_nat_inter in Hz as [H _]; exact H.
  - apply in_nat_union; left; exact Hz.
  - apply in_nat_union; left; exact Hz.
Qed.

Lemma sb_le_join_r : forall s1 s2, sb_le s2 (sb_join s1 s2) = true.
Proof.
  intros [[av1 w1] r1] [[av2 w2] r2]. unfold sb_le, sb_join.
  rewrite !andb_true_iff, !nat_subset_spec. repeat split; intros z Hz.
  - apply in_nat_inter in Hz as [_ H]; exact H.
  - apply in_nat_union; right; exact Hz.
  - apply in_nat_union; right; exact Hz.
Qed.

Lemma set_av_length : forall l b, length (set_av l b) = length l.
Proof.
  induction l as [|x l IH]; intros [|b]; cbn; [reflexivity..|f_equal; apply IH].
Qed.

Lemma no_slot_of_single : forall (xs : list slot_id) (b : slot_id), ~ In b xs -> no_slot_of xs [b] = true.
Proof.
  intros xs b H. unfold no_slot_of; cbn. rewrite andb_true_r, negb_true_iff.
  apply nat_in_list_false_iff. exact H.
Qed.

Lemma arun_app : forall a l1 l2,
  arun n n nt a (l1 ++ l2) =
  match arun n n nt a l1 with Some a1 => arun n n nt a1 l2 | None => None end.
Proof.
  intros a l1; revert a; induction l1 as [|x l1 IH]; intros a l2; cbn; [reflexivity|].
  destruct (astep n n nt a x); [apply IH|reflexivity].
Qed.

Lemma scalar_actions_preserve : forall st a t acts,
  state_rel st a t ->
  (forall act, In act acts -> exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x) ->
  arun n n nt a acts = Some a /\ settle_run t acts = Some t.
Proof.
  intros st a t acts Hrel Hsc.
  induction acts as [|act rest IH]; [split; reflexivity|].
  destruct (Hsc act (or_introl eq_refl)) as [x [->| ->]].
  - cbn [arun settle_run astep settle_step]. destruct t; apply IH; intros y Hy; exact (Hsc y (or_intror Hy)).
  - cbn [arun settle_run astep settle_step]. destruct t; apply IH; intros y Hy; exact (Hsc y (or_intror Hy)).
Qed.

Lemma lower_prim_scalar0 : forall p act,
  In act (lower_prim_actions [0] p) ->
  exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x.
Proof.
  intros p act H. unfold lower_prim_actions in H; cbn in H. rewrite app_nil_r in H.
  apply in_app_or in H as [H|H]; apply in_map_iff in H as [x [<- _]]; eauto.
Qed.

Lemma step_read_ok : forall st st' (b : slot_id) a t,
  sb_step_read n st b = Some st' -> state_rel st a t ->
  exists a' t',
    arun n n nt a [ActGenericRead 0 b] = Some a' /\
    settle_run t [ActGenericRead 0 b] = Some t' /\
    state_rel st' a' t'.
Proof.
  intros [[av w] rd] st' b a t Hstep [Ha Hs].
  unfold sb_step_read in Hstep.
  destruct ((b <? n) && nat_in_list b av && negb (nat_in_list b w)) eqn:Ec; [|discriminate].
  injection Hstep as <-.
  rewrite !andb_true_iff, Nat.ltb_lt, nat_in_list_iff, negb_true_iff, nat_in_list_false_iff in Ec.
  destruct Ec as [[Hlt Hav] Hnw].
  destruct Ha as (Hq & Hp & Hv & Hlen & Hinv).
  destruct Hs as (Hc & Hsw & Hsr).
  destruct (Hinv b Hav) as [_ Hnth].
  assert (Hinf : nat_in_list b (ainf a) = false).
  { unfold ainf. rewrite Hq, Hp; reflexivity. }
  assert (Hltb : (b <? n) = true) by (apply Nat.ltb_lt; exact Hlt).
  destruct t as [tw tr tm tf tfm ta te tl tcp twg tbk].
  unfold ts_clean in Hc; cbn [ts_w ts_r ts_m ts_f ts_fm ts_a ts_e ts_l ts_cp ts_wg ts_bulk] in Hc, Hsw, Hsr.
  destruct Hc as (Em & Ef & Efm & Ea & Ee & El & Ecp & Ewg & Ebk); subst.
  assert (Hnow : no_slot_of tw [b] = true).
  { apply no_slot_of_single. intros Hin. exact (Hnw (Hsw b Hin)). }
  eexists a, (mk_thread_sync tw (b :: tr) [] false false [] [] false ([], []) ([], []) ([], [])).
  split.
  - cbn [arun astep]. rewrite Hltb, Hinf, Hnth. reflexivity.
  - split.
    + cbn [settle_run settle_step]. rewrite Hnow. reflexivity.
    + split.
      * split; [exact Hq|]. split; [exact Hp|]. split; [exact Hv|]. split; [exact Hlen|exact Hinv].
      * split; [unfold ts_clean; cbn; repeat split|].
        split; [exact Hsw|].
        intros z [<-|Hz]; apply in_nat_add; [left; reflexivity | right; exact (Hsr z Hz)].
Qed.

Lemma step_write_ok : forall st st' (b : slot_id) a t,
  sb_step_write n st b = Some st' -> state_rel st a t ->
  exists a' t',
    arun n n nt a [ActGenericWrite 0 b] = Some a' /\
    settle_run t [ActGenericWrite 0 b] = Some t' /\
    state_rel st' a' t'.
Proof.
  intros [[av w] rd] st' b a t Hstep [Ha Hs].
  unfold sb_step_write in Hstep.
  destruct ((b <? n) && negb (nat_in_list b w) && negb (nat_in_list b rd)) eqn:Ec; [|discriminate].
  injection Hstep as <-.
  rewrite !andb_true_iff, Nat.ltb_lt, !negb_true_iff, !nat_in_list_false_iff in Ec.
  destruct Ec as [[Hlt Hnw] Hnr].
  destruct Ha as (Hq & Hp & Hv & Hlen & Hinv).
  destruct Hs as (Hc & Hsw & Hsr).
  assert (Hinf : nat_in_list b (ainf a) = false).
  { unfold ainf. rewrite Hq, Hp; reflexivity. }
  assert (Hltb : (b <? n) = true) by (apply Nat.ltb_lt; exact Hlt).
  destruct t as [tw tr tm tf tfm ta te tl tcp twg tbk].
  unfold ts_clean in Hc; cbn [ts_w ts_r ts_m ts_f ts_fm ts_a ts_e ts_l ts_cp ts_wg ts_bulk] in Hc, Hsw, Hsr.
  destruct Hc as (Em & Ef & Efm & Ea & Ee & El & Ecp & Ewg & Ebk); subst.
  assert (Hnow : no_slot_of tw [b] = true).
  { apply no_slot_of_single. intros Hin. exact (Hnw (Hsw b Hin)). }
  assert (Hnor : no_slot_of tr [b] = true).
  { apply no_slot_of_single. intros Hin. exact (Hnr (Hsr b Hin)). }
  eexists (mk_astate (aq a) (ap a) (set_av (aav a) b) (AsyncRingOneRole.av a)),
          (mk_thread_sync (b :: tw) tr [] false false [] [] false ([], []) ([], []) ([], [])).
  split.
  - cbn [arun astep]. rewrite Hltb, Hinf. reflexivity.
  - split.
    + cbn [settle_run settle_step]. rewrite Hnow, Hnor. reflexivity.
    + split.
      * split; [exact Hq|]. split; [exact Hp|]. split; [exact Hv|].
        split; [cbn [aav]; rewrite set_av_length; exact Hlen|].
        intros z Hz. apply in_nat_add in Hz as [->|Hz].
        -- split; [exact Hlt|]. apply nth_set_av. right. split; [reflexivity|lia].
        -- destruct (Hinv z Hz) as [Hzlt Hznth]. split; [exact Hzlt|]. apply nth_set_av. left; exact Hznth.
      * split; [unfold ts_clean; cbn; repeat split|].
        split; [intros z [<-|Hz]; apply in_nat_add; [left; reflexivity | right; exact (Hsw z Hz)] | exact Hsr].
Qed.

Lemma sb_check_sound_aux : forall bo tc s,
  forall it p st st' a t,
  sb_check n st s = Some st' ->
  state_rel st a t ->
  exists a' t',
    arun n n nt a (stmt_trace (fun _ => nt) bo tc bk_cfg [0] false it p s) = Some a' /\
    settle_run t (stmt_trace (fun _ => nt) bo tc bk_cfg [0] false it p s) = Some t' /\
    state_rel st' a' t'.
Proof.
  intros bo tc s.
  induction s as [pr | op | d ptr slot w | v ptr slot w | site
                 | iv lo up step iargs body IH
                 | pred active el' tb eo IHt IHe
                 | cond tb eo IHt IHe
                 | s1 s2 IH1 IH2
                 |
                 | cond body IH
                 | cond rs tb eb IHt IHe] using stmt_ind'.
  - (* AsyncPrim *)
    intros it p st st' a t Hc Hrel. cbn [sb_check] in Hc. injection Hc as <-.
    destruct (scalar_actions_preserve st a t (lower_prim_actions [0] pr) Hrel (lower_prim_scalar0 pr)) as [Ha Hs].
    exists a, t; auto.
  - (* AsyncNvvm *)
    intros it p st st' a t Hc Hrel. cbn [sb_check] in Hc.
    destruct op; cbn [sb_nvvm_scalar] in Hc; try discriminate.
    + (* NvvmMmaSyncU *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op bk_cfg [0] false it (NvvmMmaSyncU tag dsts a0 b c shape dtype)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. rewrite app_nil_r in Ha.
        apply in_app_or in Ha as [Ha|Ha]; apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmGlobalPtr *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op bk_cfg [0] false it (NvvmGlobalPtr dst mref mty mtext off)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. destruct Ha as [<-|[<-|[<-|[]]]]; eauto. }
      destruct (scalar_actions_preserve st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmGlobalVecStore *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op bk_cfg [0] false it (NvvmGlobalVecStore tag vals mref mty mtext ix align)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. rewrite app_nil_r in Ha.
        apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmSmemLoadAt *)
      cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bk_cfg app].
      change [ActGenericRead 0 (ssr_buf src_slot); ActScalarRegWrite 0 dst]
        with ([ActGenericRead 0 (ssr_buf src_slot)] ++ [ActScalarRegWrite 0 dst]).
      destruct (step_read_ok st st' (ssr_buf src_slot) a t Hc Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
      rewrite arun_app, settle_run_app, Ha1, Hs1.
      assert (Hsc : forall act, In act [ActScalarRegWrite 0 dst] -> exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x)
        by (intros act [<-|[]]; eauto).
      destruct (scalar_actions_preserve st' a1 t1 _ Hr1 Hsc) as [Ha2 Hs2].
      exists a1, t1; auto.
    + (* NvvmSmemStoreN *)
      cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bk_cfg]. rewrite app_nil_r.
      assert (Hsc : forall act, In act (map (ActScalarRegRead 0) (map fst (smem_store_words w0 ws))) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve st a t _ Hrel Hsc) as [Ha1 Hs1].
      rewrite arun_app, settle_run_app, Ha1, Hs1.
      exact (step_write_ok st st' (ssr_buf dst_slot) a t Hc Hrel).
    + (* NvvmSqrtRnF *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op bk_cfg [0] false it (NvvmSqrtRnF dst src)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. destruct Ha as [<-|[<-|[]]]; eauto. }
      destruct (scalar_actions_preserve st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmTrap *)
      injection Hc as <-. exists a, t; auto.
    + (* NvvmGlobalVecLoad *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op bk_cfg [0] false it (NvvmGlobalVecLoad tag dsts mref mty mtext ix align)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. rewrite app_nil_r in Ha.
        destruct Ha as [<-|[<-|Ha]]; [eauto|eauto|].
        apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmGlobalSelectVecLoad4 *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op bk_cfg [0] false it
                (NvvmGlobalSelectVecLoad4 tag dsts c_hi c_lo m0 m1 m2 m3 mty mtext ix align)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. rewrite app_nil_r in Ha.
        destruct Ha as [<-|[<-|[<-|[<-|[<-|[<-|[<-|Ha]]]]]]]; try eauto.
        apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
    + (* NvvmSmemVecLoadAt *)
      cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bk_cfg]. rewrite app_nil_r.
      change (ActGenericRead 0 (ssr_buf src_slot) :: map (ActScalarRegWrite 0) dsts)
        with ([ActGenericRead 0 (ssr_buf src_slot)] ++ map (ActScalarRegWrite 0) dsts).
      destruct (step_read_ok st st' (ssr_buf src_slot) a t Hc Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
      rewrite arun_app, settle_run_app, Ha1, Hs1.
      assert (Hsc : forall act, In act (map (ActScalarRegWrite 0) dsts) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve st' a1 t1 _ Hr1 Hsc) as [Ha2 Hs2].
      exists a1, t1; auto.
    + (* NvvmSmemVecStoreN *)
      cbn [stmt_trace lower_nvvm_op flat_map acc_slot_index bk_cfg]. rewrite app_nil_r.
      assert (Hsc : forall act, In act (map (ActScalarRegRead 0) (flat_map fst (smem_vec_store_words w0 ws))) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. apply in_map_iff in Ha as [x [<- _]]; eauto. }
      destruct (scalar_actions_preserve st a t _ Hrel Hsc) as [Ha1 Hs1].
      rewrite arun_app, settle_run_app, Ha1, Hs1.
      exact (step_write_ok st st' (ssr_buf dst_slot) a t Hc Hrel).
    + (* NvvmGlobalAligned16 *)
      injection Hc as <-.
      assert (Hsc : forall act, In act (lower_nvvm_op bk_cfg [0] false it (NvvmGlobalAligned16 tag dst mref mty mtext)) ->
                exists x, act = ActScalarRegRead 0 x \/ act = ActScalarRegWrite 0 x).
      { intros act Ha. cbn in Ha. destruct Ha as [<-|[<-|[]]]; eauto. }
      destruct (scalar_actions_preserve st a t _ Hrel Hsc) as [Ha Hs]. exists a, t; auto.
  - (* AsyncSmemLoad *)
    intros it p st st' a t Hc Hrel. cbn [stmt_trace map].
    exact (step_read_ok st st' (ssr_buf slot) a t Hc Hrel).
  - (* AsyncSmemStore *)
    intros it p st st' a t Hc Hrel. cbn [stmt_trace map].
    exact (step_write_ok st st' (ssr_buf slot) a t Hc Hrel).
  - (* AsyncBarrier *)
    intros it p [[av w] rd] st' a t Hc [Ha Hs]. cbn [sb_check] in Hc. injection Hc as <-.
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
    + split; [exact Hq|]. split; [exact Hp|]. split; [cbn; rewrite Hv; reflexivity|].
      split; [exact Hlen | exact Hinv].
    + split; [unfold ts_clean; cbn; repeat split|].
      split; intros x [].
  - (* AsyncFor *)
    intros it p st st' a t Hc Hrel. cbn [sb_check] in Hc.
    destruct (sb_check n st body) as [s1|] eqn:E1; [|discriminate].
    set (inv := sb_join st s1) in *.
    destruct (sb_check n inv body) as [s2|] eqn:E2; [|discriminate].
    destruct (sb_le s2 inv) eqn:Ele; [|discriminate].
    injection Hc as <-.
    assert (Hrel0 : state_rel inv a t) by (eapply state_rel_le; [apply sb_le_join_l | exact Hrel]).
    clear Hrel. cbn [stmt_trace].
    generalize (seq it (tc p - it)) as ks.
    intros ks. revert a t Hrel0.
    induction ks as [|k ks IHk]; intros a0 t0 Hrel0; cbn [map concat].
    + exists a0, t0; auto.
    + destruct (IH k (p ++ [k]) inv s2 a0 t0 E2 Hrel0) as (a1 & t1 & Ha1 & Hs1 & Hr1).
      assert (Hr1' : state_rel inv a1 t1) by (eapply state_rel_le; [exact Ele | exact Hr1]).
      destruct (IHk a1 t1 Hr1') as (a2 & t2 & Ha2 & Hs2 & Hr2).
      exists a2, t2. rewrite arun_app, settle_run_app, Ha1, Hs1. auto.
  - (* AsyncRoleIf *)
    intros it p st st' a t Hc _. discriminate Hc.
  - (* AsyncBranchIf *)
    intros it p st st' a t Hc Hrel. cbn [sb_check] in Hc.
    destruct (sb_check n st tb) as [s1|] eqn:E1; [|discriminate].
    destruct eo as [eb|].
    + destruct (sb_check n st eb) as [s2|] eqn:E2; [|discriminate]. injection Hc as <-.
      cbn [stmt_trace]. destruct (bo p).
      * destruct (IHt it (p ++ [0]) st s1 a t E1 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
        exists a1, t1. split; [exact Ha1|]. split; [exact Hs1|]. eapply state_rel_le; [apply sb_le_join_l | exact Hr1].
      * destruct (IHe it (p ++ [1]) st s2 a t E2 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
        exists a1, t1. split; [exact Ha1|]. split; [exact Hs1|]. eapply state_rel_le; [apply sb_le_join_r | exact Hr1].
    + injection Hc as <-. cbn [stmt_trace]. destruct (bo p).
      * destruct (IHt it (p ++ [0]) st s1 a t E1 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
        exists a1, t1. split; [exact Ha1|]. split; [exact Hs1|]. eapply state_rel_le; [apply sb_le_join_l | exact Hr1].
      * exists a, t. split; [reflexivity|]. split; [reflexivity|]. eapply state_rel_le; [apply sb_le_join_r | exact Hrel].
  - (* AsyncSeq *)
    intros it p st st' a t Hc Hrel. cbn [sb_check] in Hc.
    destruct (sb_check n st s1) as [st1|] eqn:E1; [|discriminate].
    destruct (IH1 it (p ++ [0]) st st1 a t E1 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
    destruct (IH2 it (p ++ [1]) st1 st' a1 t1 Hc Hr1) as (a2 & t2 & Ha2 & Hs2 & Hr2).
    exists a2, t2. cbn [stmt_trace]. rewrite arun_app, settle_run_app, Ha1, Hs1. auto.
  - (* AsyncSkip *)
    intros it p st st' a t Hc Hrel. cbn [sb_check] in Hc. injection Hc as <-. exists a, t; auto.
  - (* AsyncLocalIf *)
    intros it p st st' a t Hc Hrel. cbn [sb_check] in Hc. cbn [stmt_trace].
    exact (IH it (p ++ [0]) st st' a t Hc Hrel).
  - (* AsyncBranchIfV *)
    intros it p st st' a t Hc Hrel. cbn [sb_check] in Hc.
    destruct (sb_check n st tb) as [s1|] eqn:E1; [|discriminate].
    destruct (sb_check n st eb) as [s2|] eqn:E2; [|discriminate].
    injection Hc as <-. cbn [stmt_trace]. destruct (bo p).
    + destruct (IHt it ((p ++ [0]) ++ [0]) st s1 a t E1 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
      destruct (scalar_actions_preserve s1 a1 t1 _ Hr1 (lower_prim_scalar0 (brv_carry_prim br_then rs))) as [Ha2 Hs2].
      exists a1, t1. rewrite arun_app, settle_run_app, Ha1, Hs1.
      split; [exact Ha2|]. split; [exact Hs2|]. eapply state_rel_le; [apply sb_le_join_l | exact Hr1].
    + destruct (IHe it ((p ++ [1]) ++ [0]) st s2 a t E2 Hrel) as (a1 & t1 & Ha1 & Hs1 & Hr1).
      destruct (scalar_actions_preserve s2 a1 t1 _ Hr1 (lower_prim_scalar0 (brv_carry_prim br_else rs))) as [Ha2 Hs2].
      exists a1, t1. rewrite arun_app, settle_run_app, Ha1, Hs1.
      split; [exact Ha2|]. split; [exact Hs2|]. eapply state_rel_le; [apply sb_le_join_r | exact Hr1].
Qed.

Theorem sb_check_one_role : forall s st',
  sb_check n ([], [], []) (ext_flatten s) = Some st' ->
  forall bo tc,
    bridge_safe (ring_st0g n nt) (solo (bk_trace nt bo tc s)) /\
    thread_settled (bk_trace nt bo tc s).
Proof.
  intros s st' Hc bo tc.
  destruct (sb_check_sound_aux bo tc (ext_flatten s) 0 [] ([], [], []) st' (a0 n) thread_sync0 Hc state_rel_init)
    as (a' & t' & Ha & Hs & _).
  split.
  - apply (arun_bridge_safe n n nt Hnt (le_n n)). unfold bk_trace. rewrite Ha. discriminate.
  - unfold thread_settled, bk_trace. rewrite Hs. discriminate.
Qed.

End Soundness.

(** ** Kernel gate and printer *)

Definition bk_gate (n nt : nat) (uc : list string) (sig : list (string * string))
    (plan : smem_plan) (prog : async_mlir_stmt) : bool :=
  match sb_check n ([], [], []) (ext_flatten prog) with
  | Some _ => true
  | None => false
  end &&
  layout_okb 1 (fun _ => nt) &&
  vk_ext_okb (bk_rs n) (fun _ => nt) uc sig plan prog.

Theorem bk_gate_one_role : forall n nt uc sig plan prog,
  bk_gate n nt uc sig plan prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g n nt) (solo (bk_trace nt bo tc prog)) /\
    thread_settled (bk_trace nt bo tc prog).
Proof.
  intros n nt uc sig plan prog H bo tc.
  unfold bk_gate in H. apply andb_prop in H as [H _]. apply andb_prop in H as [Hsb Hnt].
  destruct (sb_check n ([], [], []) (ext_flatten prog)) as [st'|] eqn:Esb; [|discriminate].
  exact (sb_check_one_role n nt Hnt prog st' Esb bo tc).
Qed.

Theorem bk_gate_ext : forall n nt uc sig plan prog,
  bk_gate n nt uc sig plan prog = true ->
  vk_ext_okb (bk_rs n) (fun _ => nt) uc sig plan prog = true.
Proof.
  intros n nt uc sig plan prog H. unfold bk_gate in H.
  apply andb_prop in H as [_ Hext]. exact Hext.
Qed.

(** Single-stage hook: every slot has depth 1, so its [!llvm.ptr<3>] is defined
    once in the preamble and reused across arbitrary loop nests with zero
    redefinition or shadowing. *)
Definition bk_hook (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    : async_print_hook :=
  mk_async_print_hook
    (fun _ r => ssr_ptr_ssa r)
    (fun _ r => (ssr_ptr_ssa r ++ "_cl")%string)
    (fun _ m => mr_ptr_ssa m)
    (fun _ _ _ => ""%string)
    (fun _ _ _ => ""%string)
    (ext_prim_line rp) (ext_ty_text rt) false.

(** Print the body of a barrier-checked kernel: the dynamic-SMEM marker, the
    extension preamble with all [n] single-stage slot pointers defined once,
    and the statement body. *)
Definition bk_print_body (n nt : nat) (plan : smem_plan)
    (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (prog : async_mlir_stmt) : string :=
  let rs := bk_rs n in
  let vp := ext_validator_prog prog in
  (ind ++ "// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes plan) ++ nvvm_newline ++
   ind ++ "%kc_tid = nvvm.read.ptx.sreg.tid.x : i32" ++ nvvm_newline ++
   ext_dsm_lines plan ind ++
   String.concat "" (map (fun c => (ind ++ fst c ++ " = arith.constant " ++
                                    nvvm_nat (fst (snd c)) ++ " : " ++ snd (snd c) ++ nvvm_newline)%string)
                         (dedup_by_name [] (const_table vp))) ++
   String.concat "" (map (fun b => ext_print_slot_def rs ind None (mk_smem_slot_ref b 0) false) (seq 0 n)) ++
   print_async_mlir_stmt_with (bk_hook rp rt) None ind prog)%string.

(** Print the body of a zero-SMEM, zero-barrier kernel checked by [bk_gate 0]:
    omits dynamic shared-memory boilerplate since no SMEM slot or barrier is referenced. *)
Definition bk_print_body_nosmem
    (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (prog : async_mlir_stmt) : string :=
  let vp := ext_validator_prog prog in
  (String.concat "" (map (fun c => (ind ++ fst c ++ " = arith.constant " ++
                                    nvvm_nat (fst (snd c)) ++ " : " ++ snd (snd c) ++ nvvm_newline)%string)
                         (dedup_by_name [] (const_table vp))) ++
   print_async_mlir_stmt_with (bk_hook rp rt) None ind prog)%string.
