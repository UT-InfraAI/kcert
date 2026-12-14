(** * Parameterized 2-CTA Cluster Direct-RNE WGMMA Ring Specification (KCert #1702 Part 2, #1706 Wave 3 Slice 4)

    Covers every 2-CTA cluster Direct-RNE WGMMA kernel in Wave 3:
    - [WgmmaStridedReductionFusion] ([gr_native], [fused_leaf]): 2C+1P per CTA, R=4, local TMA +
      consumer local/remote warp-lead empty arrive + consumer-private SMEM carry ([CldEpiCarry]);
    - [WgmmaTmaRnePointwise] ([gfr_native*], [wide_tma_rne]): 1C+1P or 2C+1P per CTA, R in {4, 6},
      multicast TMA across all cluster placements (row-cluster split-B, half-rows A+split-B,
      column-cluster A, narrow B) + consumer local/remote warp-lead empty arrive + optional
      consumer-private bulk store ([CldEpiBulk]).

    Provides:
    - Doubled-id 2-CTA layout [cld_layout], initial state [cld_st0], and role lists [cld_role_lists];
    - Reusable structural lemmas for [PtxClusterWf.mc_paired] and [PtxClusterWf.ro_release];
    - Complete proof [cld_program_wf : cluster_wf (cld_layout cp) (cld_role_lists cp P)].

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

(** ** Reusable Structural Helpers for [PtxClusterWf] *)

Section ClusterWfHelpers.
  Variable L : clayout.

  Lemma nth_error_app_split : forall {A} (l1 l2 : list A) i x,
    nth_error (l1 ++ l2) i = Some x ->
    (i < length l1 /\ nth_error l1 i = Some x) \/
    (length l1 <= i /\ nth_error l2 (i - length l1) = Some x).
  Proof.
    intros A l1 l2 i x H.
    destruct (Nat.lt_ge_cases i (length l1)) as [Hlt | Hge].
    - left. rewrite nth_error_app1 in H by exact Hlt. auto.
    - right. rewrite nth_error_app2 in H by exact Hge. auto.
  Qed.

  (** A list satisfies [adjacent_ro k l] if every [remote_arrive] is immediately preceded by a
      non-writing [local_release]. Any such list satisfies [ro_release]. *)
  Definition adjacent_ro (k : nat) (l : list epoch_action) : Prop :=
    forall i a, nth_error l i = Some a -> remote_arrive L k a ->
      exists j x, i = S j /\ nth_error l j = Some x /\ local_release L k x = true /\ writes x = false.

  Lemma adjacent_ro_nil : forall k, adjacent_ro k [].
  Proof. intros k [|i] a H; discriminate. Qed.

  Lemma adjacent_ro_no_ra : forall k l,
    (forall a, In a l -> ~ remote_arrive L k a) -> adjacent_ro k l.
  Proof.
    intros k l H i a Hi Hra.
    exfalso. exact (H a (nth_error_In _ _ Hi) Hra).
  Qed.

  Lemma adjacent_ro_app : forall k l1 l2,
    adjacent_ro k l1 -> adjacent_ro k l2 -> adjacent_ro k (l1 ++ l2).
  Proof.
    intros k l1 l2 H1 H2 i a Hi Hra.
    destruct (nth_error_app_split l1 l2 i a Hi) as [[Hlt Hi1] | [Hge Hi2]].
    - destruct (H1 i a Hi1 Hra) as (j & x & -> & Hj & Hrel & Hnw).
      exists j, x. rewrite nth_error_app1 by lia. auto.
    - destruct (H2 (i - length l1) a Hi2 Hra) as (j & x & Heq & Hj & Hrel & Hnw).
      exists (length l1 + j), x.
      assert (Hi_eq : i = S (length l1 + j)) by lia.
      split; [exact Hi_eq|].
      rewrite nth_error_app2 by lia.
      replace (length l1 + j - length l1) with j by lia. auto.
  Qed.

  Lemma adjacent_ro_flat_map : forall {A} k (f : A -> list epoch_action) xs,
    (forall x, In x xs -> adjacent_ro k (f x)) ->
    adjacent_ro k (flat_map f xs).
  Proof.
    intros A k f. induction xs as [|x xs IH]; intros Hf; cbn [flat_map].
    - apply adjacent_ro_nil.
    - apply adjacent_ro_app; [apply Hf; left; reflexivity | apply IH; intros y Hy; apply Hf; right; exact Hy].
  Qed.

  Lemma adjacent_ro_pair : forall k a b,
    ~ remote_arrive L k a -> local_release L k a = true -> writes a = false ->
    adjacent_ro k [a; b].
  Proof.
    intros k a b Hna Hrel Hnw [|[|i]] x Hi Hra; cbn in Hi; try (destruct i; discriminate).
    - injection Hi as <-. contradiction.
    - injection Hi as <-. exists 0, a. cbn. auto.
  Qed.

  Lemma adjacent_ro_implies_ro_release : forall ls,
    (forall r, r < 2 * cl_n L -> adjacent_ro (k_of L r) (nth r ls [])) ->
    ro_release L ls.
  Proof.
    intros ls Hadj r Hr i a Hi Hra j w Hji Hj Hw.
    destruct (Hadj r Hr i a Hi Hra) as (j' & x & Hi' & Hj' & Hrel & Hnw).
    assert (Hjj' : j < j').
    { destruct (Nat.eq_dec j j') as [Heq | Hne]; [|lia].
      subst j'. rewrite Hj' in Hj. injection Hj as ->. congruence. }
    exists j', x. repeat split; try lia; assumption.
  Qed.

  (** Per-list [mc_paired] predicate closed under [++] and [flat_map]. *)
  Definition list_mc_paired (k : nat) (l : list epoch_action) : Prop :=
    forall i a, nth_error l i = Some a -> peer_leg L k a ->
      exists j q m ss q' m' ss',
        i = S j /\ a = ActMbarTmaIssue q' m' ss' /\
        nth_error l j = Some (ActMbarTmaIssue q m ss) /\ q = q' /\
        m / cl_M L = k /\ m mod cl_M L = m' mod cl_M L /\
        Forall (fun s => s / cl_S L = k) ss /\
        map (fun s => s mod cl_S L) ss = map (fun s => s mod cl_S L) ss'.

  Lemma list_mc_paired_nil : forall k, list_mc_paired k [].
  Proof. intros k [|i] a H; discriminate. Qed.

  Lemma list_mc_paired_no_peer : forall k l,
    (forall a, In a l -> ~ peer_leg L k a) -> list_mc_paired k l.
  Proof.
    intros k l H i a Hi Hp.
    exfalso. exact (H a (nth_error_In _ _ Hi) Hp).
  Qed.

  Lemma list_mc_paired_app : forall k l1 l2,
    list_mc_paired k l1 -> list_mc_paired k l2 -> list_mc_paired k (l1 ++ l2).
  Proof.
    intros k l1 l2 H1 H2 i a Hi Hp.
    destruct (nth_error_app_split l1 l2 i a Hi) as [[Hlt Hi1] | [Hge Hi2]].
    - destruct (H1 i a Hi1 Hp) as (j & q & m & ss & q' & m' & ss' & -> & Ha & Hj & Hrest).
      exists j, q, m, ss, q', m', ss'. rewrite nth_error_app1 by lia. repeat split; try assumption; tauto.
    - destruct (H2 (i - length l1) a Hi2 Hp) as (j & q & m & ss & q' & m' & ss' & Heq & Ha & Hj & Hrest).
      exists (length l1 + j), q, m, ss, q', m', ss'.
      assert (Hi_eq : i = S (length l1 + j)) by lia.
      rewrite nth_error_app2 by lia. replace (length l1 + j - length l1) with j by lia.
      repeat split; try assumption; tauto.
  Qed.

  Lemma list_mc_paired_flat_map : forall {A} k (f : A -> list epoch_action) xs,
    (forall x, In x xs -> list_mc_paired k (f x)) ->
    list_mc_paired k (flat_map f xs).
  Proof.
    intros A k f. induction xs as [|x xs IH]; intros Hf; cbn [flat_map].
    - apply list_mc_paired_nil.
    - apply list_mc_paired_app; [apply Hf; left; reflexivity | apply IH; intros y Hy; apply Hf; right; exact Hy].
  Qed.

  Lemma list_mc_paired_pair : forall k q m s,
    0 < cl_S L -> 0 < cl_M L ->
    m < cl_M L -> s < cl_S L -> k < 2 ->
    list_mc_paired k
      [ActMbarTmaIssue q (k * cl_M L + m) [k * cl_S L + s];
       ActMbarTmaIssue q ((1 - k) * cl_M L + m) [(1 - k) * cl_S L + s]].
  Proof.
    intros k q m s HS HM Hm Hs Hk [|[|i]] a Hi Hp; cbn in Hi; try (destruct i; discriminate).
    - injection Hi as <-. cbn [peer_leg] in Hp. destruct Hp as (_ & Hdiv & _).
      rewrite div_shift in Hdiv by assumption. lia.
    - injection Hi as <-.
      exists 0, q, (k * cl_M L + m), [k * cl_S L + s], q, ((1 - k) * cl_M L + m), [(1 - k) * cl_S L + s].
      repeat split; try reflexivity.
      + apply div_shift; assumption.
      + rewrite !mod_shift by assumption. reflexivity.
      + constructor; [apply div_shift; assumption | constructor].
      + cbn [map]. rewrite !mod_shift by assumption. reflexivity.
  Qed.
End ClusterWfHelpers.

(** ** 1. Parameters and Layout of a 2-CTA Direct-RNE Cluster Ring *)

Record cld_params : Type := mk_cld_params {
  cld_n_cons : nat;                           (* consumers per CTA: 1 or 2 *)
  cld_R : nat;                                (* TMA ring stages: >= 2 *)
  cld_S : nat;                                (* SMEM slots per CTA *)
  cld_local_slots : nat -> nat -> list slot_id; (* k -> stage -> local TMA slots *)
  cld_mc_slots : nat -> nat -> list slot_id;    (* k -> stage -> multicast TMA slots issued by CTA k *)
  cld_AR : list reg_id;                       (* WGMMA accumulator register groups *)
  cld_bulk_slots : role_id -> list slot_id;   (* per-consumer private bulk store slots *)
  cld_carry_slots : role_id -> list slot_id   (* per-consumer private carry/scratch slots *)
}.

(** Total slots of stage [s] in CTA [k]: own local + CTA 0's multicast + CTA 1's multicast. *)
Definition cld_stage_slots (cp : cld_params) (k s : nat) : list slot_id :=
  cld_local_slots cp k s ++ cld_mc_slots cp 0 s ++ cld_mc_slots cp 1 s.

Definition cld_n_roles_cta (cp : cld_params) : nat := S (cld_n_cons cp).
Definition cld_n_mbars_cta (cp : cld_params) : nat := 2 * cld_R cp.
Definition cld_n_bars_cta (cp : cld_params) : nat := 2 + cld_n_cons cp.
Definition cld_cta_threads (cp : cld_params) : nat := cld_n_roles_cta cp * 128.

Definition cld_layout (cp : cld_params) : clayout :=
  mk_clayout
    (cld_n_roles_cta cp)
    (cld_S cp)
    (cld_n_mbars_cta cp)
    (cld_n_bars_cta cp)
    (2 * cld_cta_threads cp).

Definition cld_role (cp : cld_params) (k lr : nat) : role_id := k * cld_n_roles_cta cp + lr.
Definition cld_prod (cp : cld_params) (k : nat) : role_id := cld_role cp k (cld_n_cons cp).
Definition cld_slot (cp : cld_params) (k ls : nat) : slot_id := k * cld_S cp + ls.
Definition cld_mfull (cp : cld_params) (k s : nat) : mbar_id := k * cld_n_mbars_cta cp + s.
Definition cld_mempty (cp : cld_params) (k s : nat) : mbar_id := k * cld_n_mbars_cta cp + cld_R cp + s.
Definition cld_bar (cp : cld_params) (k b : nat) : bar_id := k * cld_n_bars_cta cp + b.
Definition cld_cta_roles (cp : cld_params) (k : nat) : list role_id :=
  map (cld_role cp k) (seq 0 (cld_n_roles_cta cp)).
Definition cld_bar0 (cp : cld_params) (k : nat) : epoch_action :=
  ActBarSync (cld_bar cp k 0) (cld_cta_roles cp k) (cld_cta_threads cp).
Definition cld_cons_bar (cp : cld_params) (k c : nat) : bar_id :=
  cld_bar cp k (2 + c).

Definition cld_threads (r : role_id) : nat := 128.

Definition cld_st0 (cp : cld_params) : epoch_state :=
  init_epoch_state (2 * cld_n_roles_cta cp) (2 * cld_S cp) cld_threads.

Definition cld_empty_arrivals (cp : cld_params) : nat := cld_n_cons cp * 132.

Definition cld_total_legs (cp : cld_params) (k s : nat) : nat :=
  length (cld_local_slots cp k s) + length (cld_mc_slots cp 0 s) + length (cld_mc_slots cp 1 s).

Record cld_wf (cp : cld_params) : Prop := {
  cld_Hcons_lo : 1 <= cld_n_cons cp;
  cld_Hcons_hi : cld_n_cons cp <= 2;
  cld_HR : 2 <= cld_R cp;
  cld_HS : 0 < cld_S cp;
  cld_Hstage_nonempty : forall k s, k < 2 -> s < cld_R cp -> cld_stage_slots cp k s <> [];
  cld_Hmc_nonempty : forall k s, k < 2 -> s < cld_R cp -> cld_mc_slots cp k s <> [];
  cld_Hstage_nodup : forall k s, k < 2 -> s < cld_R cp -> NoDup (cld_stage_slots cp k s);
  cld_Hstage_bound : forall k s, k < 2 -> s < cld_R cp ->
    Forall (fun x => x < cld_S cp) (cld_stage_slots cp k s);
  cld_Hstage_disj : forall k s1 s2 x, k < 2 -> s1 < cld_R cp -> s2 < cld_R cp -> s1 <> s2 ->
    In x (cld_stage_slots cp k s1) -> ~ In x (cld_stage_slots cp k s2);
  cld_Hbulk_ok : forall c, c < cld_n_cons cp ->
    NoDup (cld_bulk_slots cp c) /\
    Forall (fun x => x < cld_S cp) (cld_bulk_slots cp c) /\
    (forall x, In x (cld_bulk_slots cp c) ->
      (forall k s, k < 2 -> s < cld_R cp -> ~ In x (cld_stage_slots cp k s)) /\
      (forall c', c' < cld_n_cons cp -> c' <> c -> ~ In x (cld_bulk_slots cp c')) /\
      (forall c', c' < cld_n_cons cp -> ~ In x (cld_carry_slots cp c')));
  cld_Hcarry_ok : forall c, c < cld_n_cons cp ->
    NoDup (cld_carry_slots cp c) /\
    Forall (fun x => x < cld_S cp) (cld_carry_slots cp c) /\
    (forall x, In x (cld_carry_slots cp c) ->
      (forall k s, k < 2 -> s < cld_R cp -> ~ In x (cld_stage_slots cp k s)) /\
      (forall c', c' < cld_n_cons cp -> c' <> c -> ~ In x (cld_carry_slots cp c')))
}.

(** ** 2. Abstract 2-CTA Direct-RNE Cluster Program *)

Inductive cld_epi_item : Type :=
| CldEpiSc (acts : list epoch_action)
| CldEpiBulk (writes : list (list epoch_action * slot_id)) (post_sc : list epoch_action)
| CldEpiCarryWrite (s : slot_id) (pre_sc post_sc : list epoch_action)
| CldEpiCarryRW (s : slot_id) (pre_sc mid_sc post_sc : list epoch_action)
| CldEpiCarryRead (s : slot_id) (pre_sc post_sc : list epoch_action)
| CldEpiConsBar.

Definition cld_epi_item_acts (cp : cld_params) (k c : nat) (it : cld_epi_item) : list epoch_action :=
  let r := cld_role cp k c in
  match it with
  | CldEpiSc acts => acts
  | CldEpiBulk writes post_sc =>
      flat_map (fun p => fst p ++ [ActGenericWrite r (cld_slot cp k (snd p))]) writes ++
      [ActFenceProxyAsync r false;
       ActBarSync (cld_cons_bar cp k c) [r] 128;
       ActBulkStoreIssue r (map (fun p => cld_slot cp k (snd p)) writes);
       ActBulkCommit r;
       ActBulkWait r 0;
       ActBarSync (cld_cons_bar cp k c) [r] 128] ++
      post_sc
  | CldEpiCarryWrite s pre_sc post_sc =>
      pre_sc ++ [ActGenericWrite r (cld_slot cp k s)] ++ post_sc
  | CldEpiCarryRW s pre_sc mid_sc post_sc =>
      pre_sc ++ [ActGenericRead r (cld_slot cp k s)] ++ mid_sc ++
      [ActGenericWrite r (cld_slot cp k s)] ++ post_sc
  | CldEpiCarryRead s pre_sc post_sc =>
      pre_sc ++ [ActGenericRead r (cld_slot cp k s)] ++ post_sc
  | CldEpiConsBar =>
      [ActBarSync (cld_cons_bar cp k c) [r] 128]
  end.

Definition cld_is_iss (cp : cld_params) (k c s : nat) (a : epoch_action) : bool :=
  let r := cld_role cp k c in
  is_scx_r (cld_AR cp) r a ||
  match a with
  | ActWgmmaIssue q ss regs =>
      (q =? r) && negb (match ss with [] => true | _ => false end) && nodupb ss &&
      forallb (fun x => nat_in_list x (map (cld_slot cp k) (cld_stage_slots cp k s))) ss &&
      forallb (fun rg => nat_in_list rg (cld_AR cp)) regs
  | _ => false
  end.

Definition cld_epi_item_ok (cp : cld_params) (k c : nat) (written : slot_id -> bool) (it : cld_epi_item) : Prop :=
  let r := cld_role cp k c in
  match it with
  | CldEpiSc acts => forallb (is_sc_r r) acts = true
  | CldEpiBulk writes post_sc =>
      writes <> [] /\
      NoDup (map snd writes) /\
      Forall (fun p => forallb (is_sc_r r) (fst p) = true /\ In (snd p) (cld_bulk_slots cp c)) writes /\
      forallb (is_sc_r r) post_sc = true
  | CldEpiCarryWrite s pre_sc post_sc =>
      In s (cld_carry_slots cp c) /\
      forallb (is_sc_r r) pre_sc = true /\ forallb (is_sc_r r) post_sc = true
  | CldEpiCarryRW s pre_sc mid_sc post_sc =>
      In s (cld_carry_slots cp c) /\ written s = true /\
      forallb (is_sc_r r) pre_sc = true /\ forallb (is_sc_r r) mid_sc = true /\ forallb (is_sc_r r) post_sc = true
  | CldEpiCarryRead s pre_sc post_sc =>
      In s (cld_carry_slots cp c) /\ written s = true /\
      forallb (is_sc_r r) pre_sc = true /\ forallb (is_sc_r r) post_sc = true
  | CldEpiConsBar => True
  end.

Definition cld_epi_step_written (written : slot_id -> bool) (it : cld_epi_item) : slot_id -> bool :=
  match it with
  | CldEpiCarryWrite s _ _ | CldEpiCarryRW s _ _ _ => fun x => if x =? s then true else written x
  | _ => written
  end.

Fixpoint cld_epi_items_ok (cp : cld_params) (k c : nat) (written : slot_id -> bool) (its : list cld_epi_item) : Prop :=
  match its with
  | [] => True
  | it :: rest => cld_epi_item_ok cp k c written it /\ cld_epi_items_ok cp k c (cld_epi_step_written written it) rest
  end.

Fixpoint cld_epi_items_written (written : slot_id -> bool) (its : list cld_epi_item) : slot_id -> bool :=
  match its with
  | [] => written
  | it :: rest => cld_epi_items_written (cld_epi_step_written written it) rest
  end.

Fixpoint cld_tiles_epi_ok (cp : cld_params) (k c : nat) (written : slot_id -> bool)
    (epi : nat -> list cld_epi_item) (t n : nat) : Prop :=
  match n with
  | 0 => True
  | S n' =>
      cld_epi_items_ok cp k c written (epi t) /\
      cld_tiles_epi_ok cp k c (cld_epi_items_written written (epi t)) epi (S t) n'
  end.

Record cld_program : Type := mk_cld_program {
  cldp_T : nat;
  cldp_C : nat;
  cldp_init_sc : nat -> role_id -> list epoch_action;
  cldp_prod_pre : nat -> list epoch_action;
  cldp_prod_tile_pre : nat -> nat -> list epoch_action;
  cldp_prod_chunk_pre : nat -> nat -> nat -> list epoch_action;
  cldp_prod_chunk_mid : nat -> nat -> nat -> list epoch_action;
  cldp_prod_chunk_post : nat -> nat -> nat -> list epoch_action;
  cldp_cons_pre : nat -> role_id -> list epoch_action;
  cldp_cons_tile_pre : nat -> role_id -> nat -> list epoch_action;
  cldp_cons_chunk_pre : nat -> role_id -> nat -> nat -> list epoch_action;
  cldp_cons_chunk_iss : nat -> role_id -> nat -> nat -> list epoch_action;
  cldp_cons_chunk_mid : nat -> role_id -> nat -> nat -> list epoch_action;
  cldp_cons_tile_epi : nat -> role_id -> nat -> list cld_epi_item;
  cldp_tail_post : nat -> role_id -> list epoch_action
}.

Definition cld_mbar_init_acts (cp : cld_params) (k : nat) : list epoch_action :=
  let pr := cld_prod cp k in
  flat_map (fun s =>
    [ActMbarInit pr (cld_mfull cp k s) 1;
     ActMbarInit pr (cld_mempty cp k s) (cld_empty_arrivals cp)]) (seq 0 (cld_R cp)) ++
  [ActFenceMbarInit pr].

Definition cld_prod_tma_acts (cp : cld_params) (k s : nat) : list epoch_action :=
  let pr := cld_prod cp k in
  map (fun x => ActMbarTmaIssue pr (cld_mfull cp k s) [cld_slot cp k x]) (cld_local_slots cp k s) ++
  flat_map (fun x =>
    [ActMbarTmaIssue pr (cld_mfull cp k s) [cld_slot cp k x];
     ActMbarTmaIssue pr (cld_mfull cp (1 - k) s) [cld_slot cp (1 - k) x]]) (cld_mc_slots cp k s).

Definition cld_prod_chunk_acts (cp : cld_params) (P : cld_program) (k t ck : nat) : list epoch_action :=
  let pr := cld_prod cp k in
  let g := t * cldp_C P + ck in
  let s := g mod cld_R cp in
  let q := g / cld_R cp in
  cldp_prod_chunk_pre P k t ck ++
  [ActMbarTryWait pr (cld_mempty cp k s) (negb (Nat.odd q)) true] ++
  cldp_prod_chunk_mid P k t ck ++
  [ActMbarExpectTx pr (cld_mfull cp k s) (cld_total_legs cp k s) true] ++
  cld_prod_tma_acts cp k s ++
  cldp_prod_chunk_post P k t ck.

Definition cld_prod_body (cp : cld_params) (P : cld_program) (k : nat) : list epoch_action :=
  cldp_prod_pre P k ++
  flat_map (fun t =>
    cldp_prod_tile_pre P k t ++
    flat_map (fun ck => cld_prod_chunk_acts cp P k t ck) (seq 0 (cldp_C P))) (seq 0 (cldp_T P)).

Definition cld_cons_release_acts (cp : cld_params) (k c s : nat) : list epoch_action :=
  let r := cld_role cp k c in
  [ActMbarArrive r (cld_mempty cp k s) 1 false;
   ActMbarArriveWarps r (cld_mempty cp (1 - k) s)].

Definition cld_cons_chunk_acts (cp : cld_params) (P : cld_program) (k c t ck : nat) : list epoch_action :=
  let r := cld_role cp k c in
  let g := t * cldp_C P + ck in
  let s := g mod cld_R cp in
  let q := g / cld_R cp in
  cldp_cons_chunk_pre P k c t ck ++
  [ActMbarTryWait r (cld_mfull cp k s) (Nat.odd q) false;
   ActWgmmaFence r] ++
  cldp_cons_chunk_iss P k c t ck ++
  [ActWgmmaCommit r] ++
  cldp_cons_chunk_mid P k c t ck ++
  (if negb (ck =? 0) then
     [ActWgmmaWait r 1] ++ cld_cons_release_acts cp k c ((g - 1) mod cld_R cp)
   else []) ++
  (if ck =? cldp_C P - 1 then
     [ActWgmmaWait r 0] ++ cld_cons_release_acts cp k c s
   else []).

Definition cld_cons_body (cp : cld_params) (P : cld_program) (k c : nat) : list epoch_action :=
  cldp_cons_pre P k c ++
  flat_map (fun t =>
    cldp_cons_tile_pre P k c t ++
    flat_map (fun ck => cld_cons_chunk_acts cp P k c t ck) (seq 0 (cldp_C P)) ++
    flat_map (cld_epi_item_acts cp k c) (cldp_cons_tile_epi P k c t)) (seq 0 (cldp_T P)).

Definition cld_role_init (cp : cld_params) (P : cld_program) (k lr : nat) : list epoch_action :=
  cldp_init_sc P k lr ++
  (if lr =? cld_n_cons cp then cld_mbar_init_acts cp k else []) ++
  [cld_bar0 cp k].

Definition cld_role_body (cp : cld_params) (P : cld_program) (k lr : nat) : list epoch_action :=
  if lr <? cld_n_cons cp then cld_cons_body cp P k lr
  else cld_prod_body cp P k.

Definition cld_role_list (cp : cld_params) (P : cld_program) (k lr : nat) : list epoch_action :=
  cld_role_init cp P k lr ++
  csync (cld_layout cp) ::
  cld_role_body cp P k lr ++
  [csync (cld_layout cp)] ++
  cldp_tail_post P k lr.

Definition cld_role_lists (cp : cld_params) (P : cld_program) : list (list epoch_action) :=
  map (fun r => cld_role_list cp P (r / cld_n_roles_cta cp) (r mod cld_n_roles_cta cp))
      (seq 0 (2 * cld_n_roles_cta cp)).

Definition cld_progs (cp : cld_params) (P : cld_program) : role_progs :=
  progs_of_lists (cld_role_lists cp P).

Record cld_program_ok (cp : cld_params) (P : cld_program) : Prop := {
  cldp_HC : 1 <= cldp_C P;
  cldp_Hinit_sc : forall k lr, k < 2 -> lr < cld_n_roles_cta cp ->
    forallb (is_sc_r (cld_role cp k lr)) (cldp_init_sc P k lr) = true;
  cldp_Hprod_pre : forall k, k < 2 ->
    forallb (is_sc_r (cld_prod cp k)) (cldp_prod_pre P k) = true;
  cldp_Hprod_tile_pre : forall k t, k < 2 -> t < cldp_T P ->
    forallb (is_sc_r (cld_prod cp k)) (cldp_prod_tile_pre P k t) = true;
  cldp_Hprod_chunk_pre : forall k t ck, k < 2 -> t < cldp_T P -> ck < cldp_C P ->
    forallb (is_sc_r (cld_prod cp k)) (cldp_prod_chunk_pre P k t ck) = true;
  cldp_Hprod_chunk_mid : forall k t ck, k < 2 -> t < cldp_T P -> ck < cldp_C P ->
    forallb (is_sc_r (cld_prod cp k)) (cldp_prod_chunk_mid P k t ck) = true;
  cldp_Hprod_chunk_post : forall k t ck, k < 2 -> t < cldp_T P -> ck < cldp_C P ->
    forallb (is_sc_r (cld_prod cp k)) (cldp_prod_chunk_post P k t ck) = true;
  cldp_Hcons_pre : forall k c, k < 2 -> c < cld_n_cons cp ->
    forallb (is_sc_r (cld_role cp k c)) (cldp_cons_pre P k c) = true;
  cldp_Hcons_tile_pre : forall k c t, k < 2 -> c < cld_n_cons cp -> t < cldp_T P ->
    forallb (is_sc_r (cld_role cp k c)) (cldp_cons_tile_pre P k c t) = true;
  cldp_Hcons_chunk_pre : forall k c t ck, k < 2 -> c < cld_n_cons cp -> t < cldp_T P -> ck < cldp_C P ->
    forallb (is_scx_r (cld_AR cp) (cld_role cp k c)) (cldp_cons_chunk_pre P k c t ck) = true;
  cldp_Hcons_chunk_iss : forall k c t ck, k < 2 -> c < cld_n_cons cp -> t < cldp_T P -> ck < cldp_C P ->
    forallb (cld_is_iss cp k c ((t * cldp_C P + ck) mod cld_R cp)) (cldp_cons_chunk_iss P k c t ck) = true;
  cldp_Hcons_chunk_mid : forall k c t ck, k < 2 -> c < cld_n_cons cp -> t < cldp_T P -> ck < cldp_C P ->
    forallb (is_scx_r (cld_AR cp) (cld_role cp k c)) (cldp_cons_chunk_mid P k c t ck) = true;
  cldp_Hcons_epi : forall k c, k < 2 -> c < cld_n_cons cp ->
    cld_tiles_epi_ok cp k c (fun _ => false) (cldp_cons_tile_epi P k c) 0 (cldp_T P);
  cldp_Htail_post_nil : forall k lr, k < 2 -> lr < cld_n_roles_cta cp ->
    cldp_tail_post P k lr = []
}.

(** ** 3. Proof of [PtxClusterWf.cluster_wf] for every [cld_program] *)

Section CldWfProof.
  Variable cp : cld_params.
  Variable P : cld_program.
  Hypothesis Hwf : cld_wf cp.
  Hypothesis Hpok : cld_program_ok cp P.

  Let L := cld_layout cp.
  Let n := cld_n_roles_cta cp.
  Let S_ := cld_S cp.
  Let M_ := cld_n_mbars_cta cp.
  Let B_ := cld_n_bars_cta cp.

  Lemma cld_sizes_pos : 0 < n /\ 0 < S_ /\ 0 < M_ /\ 0 < B_.
  Proof.
    destruct Hwf; unfold n, S_, M_, B_, cld_n_roles_cta, cld_n_mbars_cta, cld_n_bars_cta; lia.
  Qed.

  Lemma cld_nth_role_lists : forall r, r < 2 * n ->
    nth r (cld_role_lists cp P) [] = cld_role_list cp P (r / n) (r mod n).
  Proof.
    intros r Hr. unfold cld_role_lists. fold n.
    rewrite nth_indep with (d' := cld_role_list cp P (0 / n) (0 mod n))
      by (rewrite length_map, length_seq; exact Hr).
    rewrite map_nth with (f := fun r0 => cld_role_list cp P (r0 / n) (r0 mod n)), seq_nth by exact Hr.
    reflexivity.
  Qed.

  Lemma is_sc_local : forall r k a, is_sc_r r a = true ->
    PtxClusterWf.local_act L k a /\ is_cs a = false /\ is_init a = false /\
    ~ cross L k a /\ ~ peer_leg L k a /\ ~ remote_arrive L k a /\ gw_slots a = [].
  Proof.
    intros r k a H. destruct a; cbn [is_sc_r] in H; try discriminate.
    all: unfold cross, peer_leg, remote_arrive; repeat split; cbn; try constructor; try reflexivity; try tauto.
  Qed.

  Lemma is_scx_is_sc : forall AR r a, is_scx_r AR r a = true -> is_sc_r r a = true.
  Proof.
    intros AR r a H. destruct a; cbn [is_scx_r is_sc_r] in *; try discriminate;
      apply andb_prop in H as [H _]; exact H.
  Qed.

  Lemma cld_stage_slot_lt : forall k s x, k < 2 -> s < cld_R cp ->
    In x (cld_stage_slots cp k s) -> x < S_.
  Proof.
    intros k s x Hk Hs Hin.
    pose proof (cld_Hstage_bound cp Hwf k s Hk Hs) as F.
    rewrite Forall_forall in F. exact (F x Hin).
  Qed.

  Lemma cld_local_slot_lt : forall k s x, k < 2 -> s < cld_R cp ->
    In x (cld_local_slots cp k s) -> x < S_.
  Proof.
    intros k s x Hk Hs Hin.
    eapply cld_stage_slot_lt; [exact Hk | exact Hs | unfold cld_stage_slots; rewrite !in_app_iff; left; exact Hin].
  Qed.

  Lemma cld_mc_slot_lt : forall k s x, k < 2 -> s < cld_R cp ->
    In x (cld_mc_slots cp k s) -> x < S_.
  Proof.
    intros k s x Hk Hs Hin.
    eapply cld_stage_slot_lt with (k := 0); [lia | exact Hs |].
    unfold cld_stage_slots; rewrite !in_app_iff.
    destruct k as [|[|?]]; [right; left; exact Hin | right; right; exact Hin | lia].
  Qed.

  Lemma cld_epi_item_local : forall k c w it a,
    k < 2 -> c < cld_n_cons cp ->
    cld_epi_item_ok cp k c w it ->
    In a (cld_epi_item_acts cp k c it) ->
    PtxClusterWf.local_act L k a /\ is_cs a = false /\ is_init a = false /\
    ~ peer_leg L k a /\ ~ remote_arrive L k a /\
    (forall s, In s (gw_slots a) ->
      exists ls, s = cld_slot cp k ls /\
        (In ls (cld_bulk_slots cp c) \/ In ls (cld_carry_slots cp c))).
  Proof.
    intros k c w it a Hk Hc Hok Hin. unfold L in *.
    destruct cld_sizes_pos as (Hn & HS & HM & HB).
    Ltac close_sc_epi kk Hsc Hin :=
      rewrite forallb_forall in Hsc;
      destruct (is_sc_local _ kk _ (Hsc _ Hin)) as (L1 & L2 & L3 & _ & L4 & L5 & L6);
      split; [exact L1 | repeat split; try assumption; intros ? Hs; rewrite L6 in Hs; destruct Hs].
    destruct it; cbn [cld_epi_item_acts cld_epi_item_ok] in *.
    - close_sc_epi k Hok Hin.
    - destruct Hok as (_ & _ & Hws & Hpost).
      rewrite !in_app_iff in Hin. destruct Hin as [Hin | [Hin | Hin]].
      + apply in_flat_map in Hin as ([sc x] & Hx & Ha).
        rewrite Forall_forall in Hws. destruct (Hws _ Hx) as [Hsc Hbx].
        cbn [fst snd] in *. apply in_app_iff in Ha as [Ha | Ha].
        * close_sc_epi k Hsc Ha.
        * destruct Ha as [<- | []].
          destruct (cld_Hbulk_ok cp Hwf c Hc) as (_ & Hbnd & _).
          rewrite Forall_forall in Hbnd. specialize (Hbnd x Hbx).
          repeat split; cbn; try apply Forall_nil; try (apply Forall_cons; [apply div_shift; assumption | apply Forall_nil]); try reflexivity; try tauto.
          intros s [<- | []]. exists x. auto.
      + cbn in Hin. destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]].
        * repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto; try (intros ? []).
        * unfold cld_cons_bar, cld_bar, cld_role; repeat split; cbn; try apply Forall_nil;
            try (apply Forall_cons; [apply div_shift; unfold cld_n_roles_cta, cld_n_bars_cta; lia | apply Forall_nil]);
            try reflexivity; try tauto; try (intros ? []).
        * repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto.
          apply Forall_forall; intros s Hs. apply in_map_iff in Hs as [[sc x] [<- Hx]].
          rewrite Forall_forall in Hws. destruct (Hws _ Hx) as [_ Hbx].
          destruct (cld_Hbulk_ok cp Hwf c Hc) as (_ & Hbnd & _).
          rewrite Forall_forall in Hbnd. apply div_shift; [exact HS | exact (Hbnd x Hbx)].
        * repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto.
        * repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto; try (intros ? []).
        * unfold cld_cons_bar, cld_bar, cld_role; repeat split; cbn; try apply Forall_nil;
            try (apply Forall_cons; [apply div_shift; unfold cld_n_roles_cta, cld_n_bars_cta; lia | apply Forall_nil]);
            try reflexivity; try tauto; try (intros ? []).
      + close_sc_epi k Hpost Hin.
    - destruct Hok as (Hcar & Hpre & Hpost).
      rewrite !in_app_iff in Hin. destruct Hin as [Hin | [[<- | []] | Hin]].
      + close_sc_epi k Hpre Hin.
      + destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & Hbnd & _).
        rewrite Forall_forall in Hbnd. specialize (Hbnd s Hcar).
        repeat split; cbn; try apply Forall_nil; try (apply Forall_cons; [apply div_shift; assumption | apply Forall_nil]); try reflexivity; try tauto.
        intros x [<- | []]. exists s. auto.
      + close_sc_epi k Hpost Hin.
    - destruct Hok as (Hcar & _ & Hpre & Hmid & Hpost).
      rewrite !in_app_iff in Hin. destruct Hin as [Hin | [[<- | []] | [Hin | [[<- | []] | Hin]]]].
      + close_sc_epi k Hpre Hin.
      + destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & Hbnd & _).
        rewrite Forall_forall in Hbnd. specialize (Hbnd s Hcar).
        repeat split; cbn; try apply Forall_nil; try (apply Forall_cons; [apply div_shift; assumption | apply Forall_nil]); try reflexivity; try tauto.
      + close_sc_epi k Hmid Hin.
      + destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & Hbnd & _).
        rewrite Forall_forall in Hbnd. specialize (Hbnd s Hcar).
        repeat split; cbn; try apply Forall_nil; try (apply Forall_cons; [apply div_shift; assumption | apply Forall_nil]); try reflexivity; try tauto.
        intros x [<- | []]. exists s. auto.
      + close_sc_epi k Hpost Hin.
    - destruct Hok as (Hcar & _ & Hpre & Hpost).
      rewrite !in_app_iff in Hin. destruct Hin as [Hin | [[<- | []] | Hin]].
      + close_sc_epi k Hpre Hin.
      + destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & Hbnd & _).
        rewrite Forall_forall in Hbnd. specialize (Hbnd s Hcar).
        repeat split; cbn; try apply Forall_nil; try (apply Forall_cons; [apply div_shift; assumption | apply Forall_nil]); try reflexivity; try tauto.
      + close_sc_epi k Hpost Hin.
    - cbn in Hin. destruct Hin as [<- | []].
      unfold cld_cons_bar, cld_bar, cld_role; repeat split; cbn; try apply Forall_nil;
        try (apply Forall_cons; [apply div_shift; unfold cld_n_roles_cta, cld_n_bars_cta; lia | apply Forall_nil]);
        try reflexivity; try tauto; try (intros ? []).
  Qed.

  Lemma cld_tiles_epi_ok_at : forall k c w epi t0 len t,
    cld_tiles_epi_ok cp k c w epi t0 len ->
    t0 <= t -> t < t0 + len ->
    exists w', cld_epi_items_ok cp k c w' (epi t).
  Proof.
    intros k c w epi t0 len. revert w t0.
    induction len as [|len IH]; intros w t0 t Hok Hlo Hhi; [lia|].
    cbn [cld_tiles_epi_ok] in Hok. destruct Hok as [Ht Hrest].
    destruct (Nat.eq_dec t t0) as [-> | Hne].
    - exists w. exact Ht.
    - eapply IH; [exact Hrest | lia | lia].
  Qed.

  Lemma cld_epi_items_ok_in : forall k c w its it,
    cld_epi_items_ok cp k c w its -> In it its ->
    exists w', cld_epi_item_ok cp k c w' it.
  Proof.
    intros k c w its. revert w.
    induction its as [|x xs IH]; intros w it Hok Hin; [destruct Hin|].
    cbn [cld_epi_items_ok] in Hok. destruct Hok as [Hx Hxs].
    destruct Hin as [<- | Hin]; [exists w; exact Hx | exact (IH _ it Hxs Hin)].
  Qed.

  Lemma cld_role_init_props : forall k lr a,
    k < 2 -> lr < n ->
    In a (cld_role_init cp P k lr) ->
    PtxClusterWf.local_act L k a /\ is_cs a = false /\ ~ cross L k a /\
    ~ peer_leg L k a /\ ~ remote_arrive L k a /\ gw_slots a = [].
  Proof.
    intros k lr a Hk Hlr Hin. unfold L in *.
    destruct cld_sizes_pos as (Hn & HS & HM & HB).
    unfold cld_role_init in Hin. rewrite !in_app_iff in Hin.
    destruct Hin as [Hin | [Hin | [<- | []]]].
    - pose proof (cldp_Hinit_sc cp P Hpok k lr Hk Hlr) as Hsc.
      rewrite forallb_forall in Hsc.
      destruct (is_sc_local _ k a (Hsc a Hin)) as (L1 & L2 & _ & L3 & L4 & L5 & L6).
      split; [exact L1 | repeat split; assumption].
    - destruct (lr =? cld_n_cons cp); [|destruct Hin].
      unfold cld_mbar_init_acts in Hin. apply in_app_iff in Hin as [Hin | [<- | []]].
      + apply in_flat_map in Hin as (s & Hs & Ha). apply in_seq in Hs.
        destruct Ha as [<- | [<- | []]].
        * unfold cld_mfull; unfold cross, peer_leg, remote_arrive; repeat split; cbn;
            try apply Forall_nil; try (apply Forall_cons; [apply div_shift; unfold M_, cld_n_mbars_cta in *; lia | apply Forall_nil]);
            try reflexivity; try tauto.
        * unfold cld_mempty; replace (k * cld_n_mbars_cta cp + cld_R cp + s) with (k * M_ + (cld_R cp + s)) by (unfold M_; lia).
          unfold cross, peer_leg, remote_arrive; repeat split; cbn;
            try apply Forall_nil; try (apply Forall_cons; [apply div_shift; unfold M_, cld_n_mbars_cta in *; lia | apply Forall_nil]);
            try reflexivity; try tauto.
      + unfold cross, peer_leg, remote_arrive; repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto.
    - unfold cld_bar0, cld_bar, cross, peer_leg, remote_arrive; repeat split; cbn;
        try apply Forall_nil; try (apply Forall_cons; [apply div_shift; unfold B_, cld_n_bars_cta in *; lia | apply Forall_nil]);
        try reflexivity; try tauto.
      apply Forall_forall; intros r Hr.
      destruct Hr as [<- | Hr].
      + unfold cld_role. apply div_shift; unfold cld_n_roles_cta; lia.
      + apply in_map_iff in Hr as (x & <- & Hx). apply in_seq in Hx.
        unfold cld_role. apply div_shift; unfold cld_n_roles_cta; lia.
  Qed.

  Lemma cld_prod_body_props : forall k a,
    k < 2 -> In a (cld_prod_body cp P k) ->
    (PtxClusterWf.local_act L k a \/ cross L k a) /\
    is_cs a = false /\ is_init a = false /\ ~ remote_arrive L k a /\ gw_slots a = [].
  Proof.
    intros k a Hk Hin. unfold L in *.
    destruct cld_sizes_pos as (Hn & HS & HM & HB).
    pose proof (cld_HR cp Hwf) as HR.
    unfold cld_prod_body in Hin. apply in_app_iff in Hin as [Hin | Hin].
    - pose proof (cldp_Hprod_pre cp P Hpok k Hk) as Hsc. rewrite forallb_forall in Hsc.
      destruct (is_sc_local _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
      split; [left; exact L1 | repeat split; assumption].
    - apply in_flat_map in Hin as (t & Ht & Hin). apply in_seq in Ht.
      apply in_app_iff in Hin as [Hin | Hin].
      + pose proof (cldp_Hprod_tile_pre cp P Hpok k t Hk ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
        destruct (is_sc_local _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
        split; [left; exact L1 | repeat split; assumption].
      + apply in_flat_map in Hin as (ck & Hck & Hin). apply in_seq in Hck.
        unfold cld_prod_chunk_acts in Hin. rewrite !in_app_iff in Hin.
        set (s := (t * cldp_C P + ck) mod cld_R cp) in *.
        assert (Hs : s < cld_R cp) by (apply Nat.mod_upper_bound; lia).
        destruct Hin as [Hin | [[<- | []] | [Hin | [[<- | []] | [Hin | Hin]]]]].
        * pose proof (cldp_Hprod_chunk_pre cp P Hpok k t ck Hk ltac:(lia) ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (is_sc_local _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
          split; [left; exact L1 | repeat split; assumption].
        * unfold cld_mempty. replace (k * cld_n_mbars_cta cp + cld_R cp + s) with (k * M_ + (cld_R cp + s)) by (unfold M_; lia).
          split; [left; repeat split; cbn; try apply Forall_nil; apply Forall_cons; [apply div_shift; unfold M_, cld_n_mbars_cta in *; lia | apply Forall_nil]
                 | repeat split; cbn; try reflexivity; tauto].
        * pose proof (cldp_Hprod_chunk_mid cp P Hpok k t ck Hk ltac:(lia) ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (is_sc_local _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
          split; [left; exact L1 | repeat split; assumption].
        * unfold cld_mfull; split; [left; repeat split; cbn; try apply Forall_nil; apply Forall_cons; [apply div_shift; unfold M_, cld_n_mbars_cta in *; lia | apply Forall_nil]
                                   | repeat split; cbn; try reflexivity; tauto].
        * unfold cld_prod_tma_acts in Hin. apply in_app_iff in Hin as [Hin | Hin].
          -- apply in_map_iff in Hin as (x & <- & Hx).
             pose proof (cld_local_slot_lt k s x Hk Hs Hx) as Hxl.
             unfold cld_mfull, cld_slot; split; [left; repeat split; cbn; try apply Forall_nil; try (apply Forall_cons; [apply div_shift; unfold S_, M_, cld_n_mbars_cta in *; lia | apply Forall_nil])
                                                | repeat split; cbn; try reflexivity; tauto].
          -- apply in_flat_map in Hin as (x & Hx & [<- | [<- | []]]).
             ++ pose proof (cld_mc_slot_lt k s x Hk Hs Hx) as Hxl.
                unfold cld_mfull, cld_slot; split; [left; repeat split; cbn; try apply Forall_nil; try (apply Forall_cons; [apply div_shift; unfold S_, M_, cld_n_mbars_cta in *; lia | apply Forall_nil])
                                                   | repeat split; cbn; try reflexivity; tauto].
             ++ pose proof (cld_mc_slot_lt k s x Hk Hs Hx) as Hxl.
                unfold cld_mfull, cld_slot; split; [right; left; cbn [peer_leg cld_layout cl_M cl_S]; repeat split; [discriminate | apply div_shift; unfold M_, cld_n_mbars_cta in *; lia | apply Forall_cons; [apply div_shift; unfold S_ in *; lia | apply Forall_nil]]
                                                   | repeat split; cbn; try reflexivity; tauto].
        * pose proof (cldp_Hprod_chunk_post cp P Hpok k t ck Hk ltac:(lia) ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (is_sc_local _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
          split; [left; exact L1 | repeat split; assumption].
  Qed.

  Lemma cld_cons_body_props : forall k c a,
    k < 2 -> c < cld_n_cons cp -> In a (cld_cons_body cp P k c) ->
    (PtxClusterWf.local_act L k a \/ cross L k a) /\
    is_cs a = false /\ is_init a = false /\ ~ peer_leg L k a /\
    (forall s, In s (gw_slots a) ->
      exists ls, s = cld_slot cp k ls /\
        (In ls (cld_bulk_slots cp c) \/ In ls (cld_carry_slots cp c))).
  Proof.
    intros k c a Hk Hc Hin. unfold L in *.
    destruct cld_sizes_pos as (Hn & HS & HM & HB).
    pose proof (cld_HR cp Hwf) as HR.
    unfold cld_cons_body in Hin. apply in_app_iff in Hin as [Hin | Hin].
    - pose proof (cldp_Hcons_pre cp P Hpok k c Hk Hc) as Hsc. rewrite forallb_forall in Hsc.
      destruct (is_sc_local _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & L4 & _ & L6).
      split; [left; exact L1 | repeat split; try assumption; intros s Hs; rewrite L6 in Hs; destruct Hs].
    - apply in_flat_map in Hin as (t & Ht & Hin). apply in_seq in Ht.
      rewrite !in_app_iff in Hin. destruct Hin as [Hin | [Hin | Hin]].
      + pose proof (cldp_Hcons_tile_pre cp P Hpok k c t Hk Hc ltac:(lia)) as Hsc.
        rewrite forallb_forall in Hsc.
        destruct (is_sc_local _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & L4 & _ & L6).
        split; [left; exact L1 | repeat split; try assumption; intros s Hs; rewrite L6 in Hs; destruct Hs].
      + apply in_flat_map in Hin as (ck & Hck & Hin). apply in_seq in Hck.
        unfold cld_cons_chunk_acts in Hin. rewrite !in_app_iff in Hin.
        set (s := (t * cldp_C P + ck) mod cld_R cp) in *.
        assert (Hs : s < cld_R cp) by (apply Nat.mod_upper_bound; lia).
        destruct Hin as [Hin | [[<- | [<- | []]] | [Hin | [[<- | []] | [Hin | [Hin | Hin]]]]]].
        * pose proof (cldp_Hcons_chunk_pre cp P Hpok k c t ck Hk Hc ltac:(lia) ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (is_sc_local _ k a (is_scx_is_sc _ _ _ (Hsc a Hin))) as (L1 & L2 & L3 & _ & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * unfold cld_mfull; split; [left; repeat split; cbn; try apply Forall_nil; apply Forall_cons; [apply div_shift; unfold M_, cld_n_mbars_cta in *; lia | apply Forall_nil]
                                   | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * split; [left; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * pose proof (cldp_Hcons_chunk_iss cp P Hpok k c t ck Hk Hc ltac:(lia) ltac:(lia)) as Hiss.
          rewrite forallb_forall in Hiss. specialize (Hiss a Hin).
          unfold cld_is_iss in Hiss. apply orb_true_iff in Hiss as [Hsc | Hwg].
          -- destruct (is_sc_local _ k a (is_scx_is_sc _ _ _ Hsc)) as (L1 & L2 & L3 & _ & L4 & _ & L6).
             split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
          -- destruct a; try discriminate Hwg.
             repeat rewrite andb_true_iff in Hwg. destruct Hwg as (((_ & _) & Hss) & _).
             rewrite forallb_forall in Hss.
             split; [| repeat split; cbn; try reflexivity; try tauto; intros ? []].
             left; repeat split; cbn; try apply Forall_nil.
             apply Forall_forall; intros x Hx.
             specialize (Hss x Hx). apply nat_in_list_true_iff in Hss.
             apply in_map_iff in Hss as (lx & <- & Hlx).
             unfold cld_slot; apply div_shift; [exact HS | exact (cld_stage_slot_lt k s lx Hk Hs Hlx)].
        * split; [left; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * pose proof (cldp_Hcons_chunk_mid cp P Hpok k c t ck Hk Hc ltac:(lia) ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (is_sc_local _ k a (is_scx_is_sc _ _ _ (Hsc a Hin))) as (L1 & L2 & L3 & _ & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * destruct (negb (ck =? 0)); [|destruct Hin].
          unfold cld_cons_release_acts in Hin. cbn [app In] in Hin.
          set (sp := (t * cldp_C P + ck - 1) mod cld_R cp) in *.
          assert (Hsp : sp < cld_R cp) by (apply Nat.mod_upper_bound; lia).
          destruct Hin as [<- | [<- | [<- | []]]].
          -- split; [left; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
          -- unfold cld_mempty. replace (k * cld_n_mbars_cta cp + cld_R cp + sp) with (k * M_ + (cld_R cp + sp)) by (unfold M_; lia).
             split; [left; repeat split; cbn; try apply Forall_nil; apply Forall_cons; [apply div_shift; unfold M_, cld_n_mbars_cta in *; lia | apply Forall_nil]
                    | repeat split; cbn; try reflexivity; try tauto; intros ? []].
          -- unfold cld_mempty. replace ((1 - k) * cld_n_mbars_cta cp + cld_R cp + sp) with ((1 - k) * M_ + (cld_R cp + sp)) by (unfold M_; lia).
             split; [right; right; cbn [remote_arrive cld_layout cl_M]; apply div_shift; unfold M_, cld_n_mbars_cta in *; lia
                    | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * destruct (ck =? cldp_C P - 1); [|destruct Hin].
          unfold cld_cons_release_acts in Hin. cbn [app In] in Hin.
          destruct Hin as [<- | [<- | [<- | []]]].
          -- split; [left; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
          -- unfold cld_mempty. replace (k * cld_n_mbars_cta cp + cld_R cp + s) with (k * M_ + (cld_R cp + s)) by (unfold M_; lia).
             split; [left; repeat split; cbn; try apply Forall_nil; apply Forall_cons; [apply div_shift; unfold M_, cld_n_mbars_cta in *; lia | apply Forall_nil]
                    | repeat split; cbn; try reflexivity; try tauto; intros ? []].
          -- unfold cld_mempty. replace ((1 - k) * cld_n_mbars_cta cp + cld_R cp + s) with ((1 - k) * M_ + (cld_R cp + s)) by (unfold M_; lia).
             split; [right; right; cbn [remote_arrive cld_layout cl_M]; apply div_shift; unfold M_, cld_n_mbars_cta in *; lia
                    | repeat split; cbn; try reflexivity; try tauto; intros ? []].
      + apply in_flat_map in Hin as (it & Hit & Ha).
        pose proof (cld_tiles_epi_ok_at k c (fun _ => false) (cldp_cons_tile_epi P k c) 0 (cldp_T P) t
          (cldp_Hcons_epi cp P Hpok k c Hk Hc) ltac:(lia) ltac:(lia)) as [w1 Hw1].
        destruct (cld_epi_items_ok_in k c w1 _ it Hw1 Hit) as [w2 Hw2].
        destruct (cld_epi_item_local k c w2 it a Hk Hc Hw2 Ha) as (L1 & L2 & L3 & L4 & _ & L6).
        split; [left; exact L1 | repeat split; assumption].
  Qed.

  Theorem cld_program_wf : cluster_wf L (cld_role_lists cp P).
  Proof.
    destruct cld_sizes_pos as (Hn & HS & HM & HB).
    pose proof (cld_HR cp Hwf) as HR.
    repeat split; try assumption.
    - unfold cld_role_lists. rewrite length_map, length_seq. reflexivity.
    - (* cluster_local *)
      intros r Hr a Hin.
      rewrite cld_nth_role_lists in Hin by exact Hr.
      set (k := r / n) in *. set (lr := r mod n) in *.
      assert (Hk : k < 2) by (unfold k; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L cld_layout] in Hr; unfold n; lia).
      assert (Hlr : lr < n) by (unfold lr; apply Nat.mod_upper_bound; lia).
      unfold k_of; cbn [cl_n L cld_layout]; fold n k.
      unfold cld_role_list in Hin. rewrite (cldp_Htail_post_nil cp P Hpok) in Hin by assumption.
      rewrite app_nil_r in Hin.
      rewrite in_app_iff in Hin. destruct Hin as [Hin | [<- | Hin]].
      + left. exact (proj1 (cld_role_init_props k lr a Hk Hlr Hin)).
      + left. repeat split; cbn; constructor.
      + rewrite in_app_iff in Hin. destruct Hin as [Hin | [<- | []]].
        * unfold cld_role_body in Hin. destruct (Nat.ltb_spec lr (cld_n_cons cp)).
          -- exact (proj1 (cld_cons_body_props k lr a Hk ltac:(lia) Hin)).
          -- exact (proj1 (cld_prod_body_props k a Hk Hin)).
        * left. repeat split; cbn; constructor.
    - (* cluster_bracketed *)
      intros r Hr.
      rewrite cld_nth_role_lists by exact Hr.
      set (k := r / n) in *. set (lr := r mod n) in *.
      assert (Hk : k < 2) by (unfold k; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L cld_layout] in Hr; unfold n; lia).
      assert (Hlr : lr < n) by (unfold lr; apply Nat.mod_upper_bound; lia).
      unfold k_of; cbn [cl_n L cld_layout]; fold n k.
      unfold list_bracketed, cld_role_list. rewrite (cldp_Htail_post_nil cp P Hpok) by assumption.
      rewrite app_nil_r.
      exists (cld_role_init cp P k lr), (cld_role_body cp P k lr).
      split; [reflexivity | split].
      + intros a Ha. destruct (cld_role_init_props k lr a Hk Hlr Ha) as (_ & Hcs & Hnc & _). auto.
      + intros a Ha. unfold cld_role_body in Ha. destruct (Nat.ltb_spec lr (cld_n_cons cp)).
        * destruct (cld_cons_body_props k lr a Hk ltac:(lia) Ha) as (_ & Hcs & Hni & _). auto.
        * destruct (cld_prod_body_props k a Hk Ha) as (_ & Hcs & Hni & _). auto.
    - (* mc_paired *)
      intros r Hr.
      rewrite cld_nth_role_lists by exact Hr.
      set (k := r / n) in *. set (lr := r mod n) in *.
      assert (Hk : k < 2) by (unfold k; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L cld_layout] in Hr; unfold n; lia).
      assert (Hlr : lr < n) by (unfold lr; apply Nat.mod_upper_bound; lia).
      unfold k_of; cbn [cl_n L cld_layout]; fold n k.
      change (list_mc_paired L k (cld_role_list cp P k lr)).
      unfold cld_role_list. rewrite (cldp_Htail_post_nil cp P Hpok) by assumption. rewrite app_nil_r.
      apply list_mc_paired_app.
      + apply list_mc_paired_no_peer. intros a Ha.
        destruct (cld_role_init_props k lr a Hk Hlr Ha) as (_ & _ & _ & Hnp & _). exact Hnp.
      + apply list_mc_paired_app with (l1 := [csync L]).
        * apply list_mc_paired_no_peer; intros a [<- | []]; cbn; tauto.
        * apply list_mc_paired_app; [| apply list_mc_paired_no_peer; intros a [<- | []]; cbn; tauto].
          unfold cld_role_body. destruct (Nat.ltb_spec lr (cld_n_cons cp)).
          -- apply list_mc_paired_no_peer; intros a Ha.
             destruct (cld_cons_body_props k lr a Hk ltac:(lia) Ha) as (_ & _ & _ & Hnp & _). exact Hnp.
          -- unfold cld_prod_body. apply list_mc_paired_app.
             ++ apply list_mc_paired_no_peer; intros a Ha.
                pose proof (cldp_Hprod_pre cp P Hpok k Hk) as Hsc. rewrite forallb_forall in Hsc.
                destruct (is_sc_local _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
             ++ apply list_mc_paired_flat_map; intros t Ht. apply in_seq in Ht.
                apply list_mc_paired_app.
                ** apply list_mc_paired_no_peer; intros a Ha.
                   pose proof (cldp_Hprod_tile_pre cp P Hpok k t Hk ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                   destruct (is_sc_local _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
                ** apply list_mc_paired_flat_map; intros ck Hck. apply in_seq in Hck.
                   unfold cld_prod_chunk_acts.
                   set (s := (t * cldp_C P + ck) mod cld_R cp).
                   assert (Hs : s < cld_R cp) by (apply Nat.mod_upper_bound; lia).
                   repeat (match goal with
                           | |- list_mc_paired _ _ (_ ++ _) => apply list_mc_paired_app
                           | |- list_mc_paired _ _ (?x :: ?r) =>
                               match r with [] => fail 1 | _ => change (x :: r) with ([x] ++ r); apply list_mc_paired_app end
                           end).
                   --- apply list_mc_paired_no_peer; intros a Ha.
                       pose proof (cldp_Hprod_chunk_pre cp P Hpok k t ck Hk ltac:(lia) ltac:(lia)) as Hsc.
                       rewrite forallb_forall in Hsc.
                       destruct (is_sc_local _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
                   --- apply list_mc_paired_no_peer; intros a [<- | []]; cbn; tauto.
                   --- apply list_mc_paired_no_peer; intros a Ha.
                       pose proof (cldp_Hprod_chunk_mid cp P Hpok k t ck Hk ltac:(lia) ltac:(lia)) as Hsc.
                       rewrite forallb_forall in Hsc.
                       destruct (is_sc_local _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
                   --- apply list_mc_paired_no_peer; intros a [<- | []]; cbn; tauto.
                   --- unfold cld_prod_tma_acts. apply list_mc_paired_app.
                       +++ apply list_mc_paired_no_peer; intros a Ha.
                           apply in_map_iff in Ha as (x & <- & Hx).
                           cbn [peer_leg cl_M L cld_layout]. unfold cld_mfull. intros (_ & Hdiv & _).
                           rewrite div_shift in Hdiv by (unfold M_, cld_n_mbars_cta in *; lia). lia.
                       +++ apply list_mc_paired_flat_map; intros x Hx.
                           apply list_mc_paired_pair; try assumption.
                           *** cbn [cl_M L cld_layout]. unfold cld_n_mbars_cta; lia.
                           *** exact (cld_mc_slot_lt k s x Hk Hs Hx).
                   --- apply list_mc_paired_no_peer; intros a Ha.
                       pose proof (cldp_Hprod_chunk_post cp P Hpok k t ck Hk ltac:(lia) ltac:(lia)) as Hsc.
                       rewrite forallb_forall in Hsc.
                       destruct (is_sc_local _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
    - (* ro_release *)
      apply adjacent_ro_implies_ro_release.
      intros r Hr.
      rewrite cld_nth_role_lists by exact Hr.
      set (k := r / n) in *. set (lr := r mod n) in *.
      assert (Hk : k < 2) by (unfold k; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L cld_layout] in Hr; unfold n; lia).
      assert (Hlr : lr < n) by (unfold lr; apply Nat.mod_upper_bound; lia).
      unfold k_of; cbn [cl_n L cld_layout]; fold n k.
      unfold cld_role_list. rewrite (cldp_Htail_post_nil cp P Hpok) by assumption. rewrite app_nil_r.
      apply adjacent_ro_app.
      + apply adjacent_ro_no_ra; intros a Ha.
        destruct (cld_role_init_props k lr a Hk Hlr Ha) as (_ & _ & _ & _ & Hnr & _). exact Hnr.
      + apply adjacent_ro_app with (l1 := [csync L]).
        * apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
        * apply adjacent_ro_app; [| apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto].
          unfold cld_role_body. destruct (Nat.ltb_spec lr (cld_n_cons cp)).
          -- unfold cld_cons_body. apply adjacent_ro_app.
             ++ apply adjacent_ro_no_ra; intros a Ha.
                pose proof (cldp_Hcons_pre cp P Hpok k lr Hk ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                destruct (is_sc_local _ k a (Hsc a Ha)) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
             ++ apply adjacent_ro_flat_map; intros t Ht. apply in_seq in Ht.
                repeat apply adjacent_ro_app.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (cldp_Hcons_tile_pre cp P Hpok k lr t Hk ltac:(lia) ltac:(lia)) as Hsc.
                   rewrite forallb_forall in Hsc.
                   destruct (is_sc_local _ k a (Hsc a Ha)) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
                ** apply adjacent_ro_flat_map; intros ck Hck. apply in_seq in Hck.
                   unfold cld_cons_chunk_acts.
                   set (s := (t * cldp_C P + ck) mod cld_R cp).
                   assert (Hs : s < cld_R cp) by (apply Nat.mod_upper_bound; lia).
                   repeat (match goal with
                           | |- adjacent_ro _ _ (_ ++ _) => apply adjacent_ro_app
                           | |- adjacent_ro _ _ (?x :: ?r) =>
                               match r with [] => fail 1 | _ => change (x :: r) with ([x] ++ r); apply adjacent_ro_app end
                           end).
                   --- apply adjacent_ro_no_ra; intros a Ha.
                       pose proof (cldp_Hcons_chunk_pre cp P Hpok k lr t ck Hk ltac:(lia) ltac:(lia) ltac:(lia)) as Hsc.
                       rewrite forallb_forall in Hsc.
                       destruct (is_sc_local _ k a (is_scx_is_sc _ _ _ (Hsc a Ha))) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
                   --- apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                   --- apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                   --- apply adjacent_ro_no_ra; intros a Ha.
                       pose proof (cldp_Hcons_chunk_iss cp P Hpok k lr t ck Hk ltac:(lia) ltac:(lia) ltac:(lia)) as Hiss.
                       rewrite forallb_forall in Hiss. specialize (Hiss a Ha).
                       unfold cld_is_iss in Hiss. apply orb_true_iff in Hiss as [Hsc | Hwg].
                       +++ destruct (is_sc_local _ k a (is_scx_is_sc _ _ _ Hsc)) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
                       +++ destruct a; try discriminate Hwg; cbn; tauto.
                   --- apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                   --- apply adjacent_ro_no_ra; intros a Ha.
                       pose proof (cldp_Hcons_chunk_mid cp P Hpok k lr t ck Hk ltac:(lia) ltac:(lia) ltac:(lia)) as Hsc.
                       rewrite forallb_forall in Hsc.
                       destruct (is_sc_local _ k a (is_scx_is_sc _ _ _ (Hsc a Ha))) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
                   --- destruct (negb (ck =? 0)); [|apply adjacent_ro_nil].
                       apply adjacent_ro_app; [apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto|].
                       set (sp := (t * cldp_C P + ck - 1) mod cld_R cp).
                       assert (Hsp : sp < cld_R cp) by (apply Nat.mod_upper_bound; lia).
                       apply adjacent_ro_pair; [cbn; tauto | | reflexivity].
                       cbn [local_release cl_M L cld_layout]. unfold cld_mempty.
                       replace (k * cld_n_mbars_cta cp + cld_R cp + sp) with (k * M_ + (cld_R cp + sp)) by (unfold M_; lia).
                       rewrite div_shift by (unfold M_, cld_n_mbars_cta in *; lia). apply Nat.eqb_refl.
                   --- destruct (ck =? cldp_C P - 1); [|apply adjacent_ro_nil].
                       apply adjacent_ro_app; [apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto|].
                       apply adjacent_ro_pair; [cbn; tauto | | reflexivity].
                       cbn [local_release cl_M L cld_layout]. unfold cld_mempty.
                       replace (k * cld_n_mbars_cta cp + cld_R cp + s) with (k * M_ + (cld_R cp + s)) by (unfold M_; lia).
                       rewrite div_shift by (unfold M_, cld_n_mbars_cta in *; lia). apply Nat.eqb_refl.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   apply in_flat_map in Ha as (it & Hit & Ha).
                   pose proof (cld_tiles_epi_ok_at k lr (fun _ => false) (cldp_cons_tile_epi P k lr) 0 (cldp_T P) t
                     (cldp_Hcons_epi cp P Hpok k lr Hk ltac:(lia)) ltac:(lia) ltac:(lia)) as [w1 Hw1].
                   destruct (cld_epi_items_ok_in k lr w1 _ it Hw1 Hit) as [w2 Hw2].
                   destruct (cld_epi_item_local k lr w2 it a Hk ltac:(lia) Hw2 Ha) as (_ & _ & _ & _ & Hnr & _). exact Hnr.
          -- apply adjacent_ro_no_ra; intros a Ha.
             destruct (cld_prod_body_props k a Hk Ha) as (_ & _ & _ & Hnr & _). exact Hnr.
    - (* tma_only_writer *)
      intros r Hr a s Ha Hp Hs q Hq b Hb Hgw.
      rewrite cld_nth_role_lists in Ha by exact Hr.
      rewrite cld_nth_role_lists in Hb by exact Hq.
      set (kr := r / n) in *. set (lrr := r mod n) in *.
      set (kq := q / n) in *. set (lrq := q mod n) in *.
      assert (Hkr : kr < 2) by (unfold kr; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L cld_layout] in Hr; unfold n; lia).
      assert (Hlrr : lrr < n) by (unfold lrr; apply Nat.mod_upper_bound; lia).
      assert (Hkq : kq < 2) by (unfold kq; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L cld_layout] in Hq; unfold n; lia).
      assert (Hlrq : lrq < n) by (unfold lrq; apply Nat.mod_upper_bound; lia).
      unfold k_of in Hp; cbn [cl_n L cld_layout] in Hp; fold n kr in Hp.
      (* Extract that [s] is a multicast stage slot in CTA [1 - kr] *)
      assert (Hs_mc : exists st lx, st < cld_R cp /\ In lx (cld_mc_slots cp kr st) /\ s = cld_slot cp (1 - kr) lx).
      { unfold cld_role_list in Ha. rewrite (cldp_Htail_post_nil cp P Hpok) in Ha by assumption.
        rewrite app_nil_r in Ha.
        rewrite in_app_iff in Ha; destruct Ha as [Ha | [<- | Ha]]; [| cbn in Hp; contradiction | rewrite in_app_iff in Ha; destruct Ha as [Ha | [<- | []]]; [| cbn in Hp; contradiction]].
        - destruct (cld_role_init_props kr lrr a Hkr Hlrr Ha) as (_ & _ & _ & Hnp & _); contradiction.
        - unfold cld_role_body in Ha. destruct (Nat.ltb_spec lrr (cld_n_cons cp)).
          + destruct (cld_cons_body_props kr lrr a Hkr ltac:(lia) Ha) as (_ & _ & _ & Hnp & _); contradiction.
          + unfold cld_prod_body in Ha. apply in_app_iff in Ha as [Ha | Ha].
            * pose proof (cldp_Hprod_pre cp P Hpok kr Hkr) as Hsc. rewrite forallb_forall in Hsc.
              destruct (is_sc_local _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
            * apply in_flat_map in Ha as (t & Ht & Ha). apply in_seq in Ht.
              apply in_app_iff in Ha as [Ha | Ha].
              -- pose proof (cldp_Hprod_tile_pre cp P Hpok kr t Hkr ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                 destruct (is_sc_local _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
              -- apply in_flat_map in Ha as (ck & Hck & Ha). apply in_seq in Hck.
                 unfold cld_prod_chunk_acts in Ha. rewrite !in_app_iff in Ha.
                 set (st := (t * cldp_C P + ck) mod cld_R cp) in *.
                 assert (Hst : st < cld_R cp) by (apply Nat.mod_upper_bound; lia).
                 destruct Ha as [Ha | [[<- | []] | [Ha | [[<- | []] | [Ha | Ha]]]]];
                   try (cbn in Hp; contradiction).
                 ++ pose proof (cldp_Hprod_chunk_pre cp P Hpok kr t ck Hkr ltac:(lia) ltac:(lia)) as Hsc.
                    rewrite forallb_forall in Hsc.
                    destruct (is_sc_local _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
                 ++ pose proof (cldp_Hprod_chunk_mid cp P Hpok kr t ck Hkr ltac:(lia) ltac:(lia)) as Hsc.
                    rewrite forallb_forall in Hsc.
                    destruct (is_sc_local _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
                 ++ unfold cld_prod_tma_acts in Ha. apply in_app_iff in Ha as [Ha | Ha].
                    ** apply in_map_iff in Ha as (x & <- & Hx). cbn [peer_leg cl_M L cld_layout] in Hp.
                       destruct Hp as (_ & Hdiv & _). unfold cld_mfull in Hdiv.
                       rewrite div_shift in Hdiv by (unfold M_, cld_n_mbars_cta in *; lia). lia.
                    ** apply in_flat_map in Ha as (x & Hx & [<- | [<- | []]]).
                       --- cbn [peer_leg cl_M L cld_layout] in Hp. destruct Hp as (_ & Hdiv & _). unfold cld_mfull in Hdiv.
                           rewrite div_shift in Hdiv by (unfold M_, cld_n_mbars_cta in *; lia). lia.
                       --- cbn [act_slots] in Hs. destruct Hs as [<- | []].
                           exists st, x. auto.
                 ++ pose proof (cldp_Hprod_chunk_post cp P Hpok kr t ck Hkr ltac:(lia) ltac:(lia)) as Hsc.
                    rewrite forallb_forall in Hsc.
                    destruct (is_sc_local _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction. }
      (* Extract that [s] is a bulk or carry slot in CTA [kq] *)
      assert (Hs_gw : exists c ls, c < cld_n_cons cp /\ s = cld_slot cp kq ls /\
        (In ls (cld_bulk_slots cp c) \/ In ls (cld_carry_slots cp c))).
      { unfold cld_role_list in Hb. rewrite (cldp_Htail_post_nil cp P Hpok) in Hb by assumption.
        rewrite app_nil_r in Hb.
        rewrite in_app_iff in Hb; destruct Hb as [Hb | [<- | Hb]]; [| cbn in Hgw; contradiction | rewrite in_app_iff in Hb; destruct Hb as [Hb | [<- | []]]; [| cbn in Hgw; contradiction]].
        - destruct (cld_role_init_props kq lrq b Hkq Hlrq Hb) as (_ & _ & _ & _ & _ & H0).
          rewrite H0 in Hgw; destruct Hgw.
        - unfold cld_role_body in Hb. destruct (Nat.ltb_spec lrq (cld_n_cons cp)).
          + destruct (cld_cons_body_props kq lrq b Hkq ltac:(lia) Hb) as (_ & _ & _ & _ & Hgw').
            destruct (Hgw' s Hgw) as (ls & Heq & Hbc). exists lrq, ls. auto.
          + destruct (cld_prod_body_props kq b Hkq Hb) as (_ & _ & _ & _ & H0).
            rewrite H0 in Hgw; destruct Hgw. }
      destruct Hs_mc as (st & lx & Hst & Hlx & Hs1).
      destruct Hs_gw as (c & ls & Hc & Hs2 & Hbc).
      assert (Hlx_lt : lx < S_) by exact (cld_mc_slot_lt kr st lx Hkr Hst Hlx).
      assert (Hls_lt : ls < S_).
      { destruct Hbc as [Hbk | Hcr].
        - destruct (cld_Hbulk_ok cp Hwf c Hc) as (_ & F & _). rewrite Forall_forall in F. exact (F ls Hbk).
        - destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & F & _). rewrite Forall_forall in F. exact (F ls Hcr). }
      assert (Hmod : lx = ls).
      { rewrite Hs1 in Hs2.
        pose proof (f_equal (fun z => z mod S_) Hs2) as Hmeq.
        unfold cld_slot in Hmeq. rewrite !mod_shift in Hmeq by assumption. exact Hmeq. }
      subst ls.
      assert (Hin_st : In lx (cld_stage_slots cp (1 - kr) st)).
      { unfold cld_stage_slots; rewrite !in_app_iff.
        destruct kr as [|[|?]]; [right; left; exact Hlx | right; right; exact Hlx | lia]. }
      destruct Hbc as [Hbk | Hcr].
      + destruct (cld_Hbulk_ok cp Hwf c Hc) as (_ & _ & Hdisj).
        exact (proj1 (Hdisj lx Hbk) (1 - kr) st ltac:(lia) Hst Hin_st).
      + destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & _ & Hdisj).
        exact (proj1 (Hdisj lx Hcr) (1 - kr) st ltac:(lia) Hst Hin_st).
  Qed.
End CldWfProof.
