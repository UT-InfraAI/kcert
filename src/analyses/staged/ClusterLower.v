(** * #1702 Part 2: 2-CTA Cluster Lowering & Validator Arms (KCert #1702 / #1706 Wave 3 Slice 4)

    Builds directly on [spec/target/PtxClusterWf.v], [spec/target/PtxClusterSched.v],
    [spec/target/PtxClusterPhases.v], [analyses/staged/ClusterShift.v], and
    [analyses/staged/AsyncOpConsistency.v] (with ZERO edits to [spec/]).

    1. Cluster lowering ([lower_cluster_op]):
       - [NvvmClusterSync] -> [PtxClusterWf.csync L] ([ActClusterSync (all_roles L) (cl_T L)]);
       - [NvvmMbarArriveRemoteWarps] (atomic [bar.warp.sync] + lane-0 [mapa] + remote arrive)
         -> [ActMbarArriveWarps (k * n + r) ((1 - k) * M + m)] on the peer CTA's mbarrier;
       - Multicast [NvvmCpAsyncBulkTensorLoad] / [NvvmCpAsyncBulkTensorLoadOff] with [Some mask]
         -> two adjacent [ActMbarTmaIssue] legs (own CTA leg followed immediately by peer CTA leg
         with matching local mbarrier id and local slot id, discharging [PtxClusterWf.mc_paired]);
       - Every local op -> [ClusterShift.sh_act] applied to [AsyncProtocolChecker.lower_nvvm_op].
    2. Cluster validator arms ([cluster_occ_okb], [cluster_cfg_consistent]):
       - Refuses bare [NvvmMbarArriveRemote] (no [bar.warp.sync]), wrong multicast masks, and
         mismatched [expect_tx] byte / token totals (negative refusal theorems proved below);
       - Accepts properly formed warp-lead remote arrives, 2-CTA multicast TMA loads with peer-leg
         byte/token accounting, and [NvvmClusterSync] barriers;
       - Connects accepted ops directly to [PtxClusterWf.local_act], [peer_leg], [remote_arrive],
         and [own_leg_ok].

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxClusterSched PtxClusterWf PtxClusterPhases.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  ClusterShift ClusterErasure.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** ** 1. 2-CTA Cluster Specification *)

Record cluster_spec : Type := mk_cluster_spec {
  cs_rs         : ring_spec;
  cs_layout     : clayout;
  cs_mask_ssa   : string;
  cs_mc_slot    : nat -> smem_slot_ref -> nat -> slot_id;
  cs_peer_legs  : mbar_id -> nat;
  cs_peer_bytes : mbar_id -> nat
}.

Definition cs_n (cs : cluster_spec) : nat := cl_n (cs_layout cs).
Definition cs_S (cs : cluster_spec) : nat := cl_S (cs_layout cs).
Definition cs_M (cs : cluster_spec) : nat := cl_M (cs_layout cs).
Definition cs_B (cs : cluster_spec) : nat := cl_B (cs_layout cs).
Definition cs_T (cs : cluster_spec) : nat := cl_T (cs_layout cs).

Definition cluster_spec_wf (cs : cluster_spec) : Prop :=
  0 < cs_n cs /\ 0 < cs_S cs /\ 0 < cs_M cs /\ 0 < cs_B cs /\
  rs_roles (cs_rs cs) = seq 0 (cs_n cs) /\
  0 < rs_mbar_depth (cs_rs cs).

(** ** 2. 2-CTA Cluster Op Lowering (to doubled-id [epoch_action]s) *)

Definition lower_cluster_op (cs : cluster_spec) (k : nat) (roles : list role_id)
    (el : bool) (it : nat) (op : nvvm_op) : list epoch_action :=
  let n := cs_n cs in let S := cs_S cs in let M := cs_M cs in let B := cs_B cs in
  let rs := cs_rs cs in
  match op with
  | NvvmClusterSync =>
      [csync (cs_layout cs)]
  | NvvmMbarArriveRemoteWarps _ mbar stage_off _ _ _ =>
      let m := rs_mbar_index rs mbar (it + stage_off) in
      map (fun r => ActMbarArriveWarps (k * n + r) ((1 - k) * M + m)) roles
  | NvvmCpAsyncBulkTensorLoad slot _ mbar _ (Some _) _
  | NvvmCpAsyncBulkTensorLoadOff _ slot _ _ mbar _ (Some _) _ =>
      let m := rs_mbar_index rs mbar it in
      let s := cs_mc_slot cs k slot it in
      flat_map (fun r =>
        [ActMbarTmaIssue (k * n + r) (k * M + m) [k * S + s];
         ActMbarTmaIssue (k * n + r) ((1 - k) * M + m) [(1 - k) * S + s]]) roles
  | _ =>
      map (sh_act n S M B k) (lower_nvvm_op (ring_spec_cfg rs) roles el it op)
  end.

(** ** 3. Lowering Correspondence Theorems against [PtxClusterWf] *)

Lemma div_shift : forall base k x, 0 < base -> x < base -> (k * base + x) / base = k.
Proof.
  intros base k x Hb Hx.
  rewrite Nat.add_comm, Nat.div_add by lia.
  rewrite Nat.div_small by exact Hx. lia.
Qed.

Lemma mod_shift : forall base k x, 0 < base -> x < base -> (k * base + x) mod base = x.
Proof.
  intros base k x Hb Hx.
  rewrite Nat.add_comm, Nat.Div0.mod_add.
  apply Nat.mod_small. exact Hx.
Qed.

Theorem lower_cluster_op_csync : forall cs k roles el it,
  lower_cluster_op cs k roles el it NvvmClusterSync = [csync (cs_layout cs)].
Proof. reflexivity. Qed.

Theorem lower_cluster_op_remote_warps : forall cs k roles el it tag mbar off wm l0 rk,
  0 < cs_M cs ->
  rs_mbar_index (cs_rs cs) mbar (it + off) < cs_M cs ->
  Forall (remote_arrive (cs_layout cs) k)
    (lower_cluster_op cs k roles el it (NvvmMbarArriveRemoteWarps tag mbar off wm l0 rk)).
Proof.
  intros cs k roles el it tag mbar off wm l0 rk HM Hm.
  cbn [lower_cluster_op]. apply Forall_map.
  apply Forall_forall; intros r _. cbn [remote_arrive].
  apply div_shift; assumption.
Qed.

Theorem lower_cluster_op_multicast_paired : forall cs k roles (el : bool) it slot (tmap : string) mbar (coords : list string) (mask : string) (bytes : nat),
  0 < cs_S cs -> 0 < cs_M cs ->
  rs_mbar_index (cs_rs cs) mbar it < cs_M cs ->
  cs_mc_slot cs k slot it < cs_S cs ->
  forall r, In r roles ->
  let m := rs_mbar_index (cs_rs cs) mbar it in
  let s := cs_mc_slot cs k slot it in
  let own := ActMbarTmaIssue (k * cs_n cs + r) (k * cs_M cs + m) [k * cs_S cs + s] in
  let peer := ActMbarTmaIssue (k * cs_n cs + r) ((1 - k) * cs_M cs + m) [(1 - k) * cs_S cs + s] in
  PtxClusterWf.local_act (cs_layout cs) k own /\
  peer_leg (cs_layout cs) k peer /\
  own_leg_ok (cs_layout cs) k own peer = true /\
  lower_cluster_op cs k [r] el it (NvvmCpAsyncBulkTensorLoad slot tmap mbar coords (Some mask) bytes) = [own; peer].
Proof.
  intros cs k roles el it slot tmap mbar coords mask bytes HS HM Hm Hs r _ m s own peer.
  unfold own, peer. repeat split.
  - constructor; [apply div_shift; assumption | constructor].
  - constructor; [apply div_shift; assumption | constructor].
  - constructor.
  - constructor.
  - discriminate.
  - apply div_shift; assumption.
  - constructor; [apply div_shift; assumption | constructor].
  - unfold own_leg_ok. cbn [cs_layout cl_n cl_S cl_M cl_B map forallb].
    rewrite Nat.eqb_refl.
    rewrite !div_shift by assumption.
    rewrite !mod_shift by assumption.
    rewrite !Nat.eqb_refl. cbn [andb].
    destruct (list_eq_dec _ _ _); [reflexivity | contradiction].
Qed.

Theorem lower_cluster_op_multicast_off_paired : forall cs k roles (el : bool) it (tag : string) slot (off tmap : string) mbar (coords : list string) (mask : string) (bytes : nat),
  0 < cs_S cs -> 0 < cs_M cs ->
  rs_mbar_index (cs_rs cs) mbar it < cs_M cs ->
  cs_mc_slot cs k slot it < cs_S cs ->
  forall r, In r roles ->
  let m := rs_mbar_index (cs_rs cs) mbar it in
  let s := cs_mc_slot cs k slot it in
  let own := ActMbarTmaIssue (k * cs_n cs + r) (k * cs_M cs + m) [k * cs_S cs + s] in
  let peer := ActMbarTmaIssue (k * cs_n cs + r) ((1 - k) * cs_M cs + m) [(1 - k) * cs_S cs + s] in
  PtxClusterWf.local_act (cs_layout cs) k own /\
  peer_leg (cs_layout cs) k peer /\
  own_leg_ok (cs_layout cs) k own peer = true /\
  lower_cluster_op cs k [r] el it (NvvmCpAsyncBulkTensorLoadOff tag slot off tmap mbar coords (Some mask) bytes) = [own; peer].
Proof.
  intros cs k roles el it tag slot off tmap mbar coords mask bytes HS HM Hm Hs r Hr.
  exact (lower_cluster_op_multicast_paired cs k roles el it slot tmap mbar coords mask bytes HS HM Hm Hs r Hr).
Qed.

Lemma sh_act_local_act : forall L k a,
  0 < cl_n L -> 0 < cl_S L -> 0 < cl_M L -> 0 < cl_B L ->
  ClusterShift.local_act (cl_n L) (cl_S L) (cl_M L) (cl_B L) a ->
  PtxClusterWf.local_act L k (sh_act (cl_n L) (cl_S L) (cl_M L) (cl_B L) k a).
Proof.
  intros L k a Hn HS HM HB Hloc.
  destruct a; cbn [ClusterShift.local_act] in Hloc; unfold in_S in Hloc; try contradiction;
    cbn [sh_act sls sr ss sm sb PtxClusterWf.local_act act_slots act_mbars act_bar_roles act_bars];
    repeat split;
    try (apply Forall_nil);
    try (apply Forall_cons; [apply div_shift; [assumption | tauto] | apply Forall_nil]);
    try (apply Forall_forall; intros ? HIn; apply in_map_iff in HIn as [? [<- HIn']];
         cbn [sr ss sm sb]; apply div_shift; [assumption|];
         repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : Forall _ _ |- _ => exact (proj1 (Forall_forall _ _) H _ HIn')
         end).
Qed.

(** ** 4. #1702 Part 2 Cluster Validator Arms *)

Definition str_nonemptyb (s : string) : bool :=
  negb (String.eqb s ""%string).

Definition cluster_occ_okb (cs : cluster_spec) (o : occ) : bool :=
  let rs := cs_rs cs in
  let '(op, ctx, blk) := o in
  forallb (fun rd => slot_ref_okb rs (snd rd) (fst rd)) (op_slot_refs op) &&
  match nvvm_op_mbar_ref op with
  | Some m => mbar_ref_okb false m
  | None => true
  end &&
  match op with
  (* Bare remote arrive without [bar.warp.sync] is STILL REFUSED (H1/H5, D2). *)
  | NvvmMbarArriveRemote _ _ => false
  (* Atomic warp-synced lane-0 remote arrive: accepted with valid ring offset and SSA args. *)
  | NvvmMbarArriveRemoteWarps _ _ stage_off wm l0 rk =>
      (stage_off <? rs_mbar_depth rs) &&
      str_nonemptyb wm && str_nonemptyb l0 && str_nonemptyb rk
  (* Atomic cluster barrier: accepted in cluster programs. *)
  | NvvmClusterSync => true
  (* 2-CTA multicast TMA load: mask must match [cs_mask_ssa] and box bytes > 0. *)
  | NvvmCpAsyncBulkTensorLoad _ _ _ _ (Some mk) bytes =>
      String.eqb mk (cs_mask_ssa cs) && (0 <? bytes)
  | NvvmCpAsyncBulkTensorLoadOff _ _ off _ _ coords mk bytes =>
      str_nonemptyb off &&
      negb (match coords with [] => true | _ => false end) &&
      (0 <? bytes) &&
      match mk with
      | Some m => String.eqb m (cs_mask_ssa cs)
      | None => true
      end
  (* Expect-tx in a 2-CTA cluster accounts for BOTH local/own legs AND peer multicast legs. *)
  | NvvmMbarArriveExpectTx m _ bytes =>
      let loads := tma_loads_on blk m in
      Nat.eqb bytes (sum_tma_box_bytes loads + cs_peer_bytes cs m.(mr_id)) &&
      forallb (fun p => Nat.eqb (rs_tokens rs (m.(mr_id) + p))
                                (List.length loads + cs_peer_legs cs m.(mr_id)))
              (ctx_positions rs ctx)
  | _ => occ_okb rs o
  end.

Definition cluster_cfg_consistent (cs : cluster_spec) (threads : role_id -> nat)
    (uc : list string) (prog : async_mlir_stmt) : bool :=
  let rs := cs_rs cs in
  let L := cs_layout cs in
  let occs := prog_occs prog in
  let tbl := const_table prog in
  let ifs := stmt_role_ifs (rs_roles rs) prog in
  let preds := map fst (role_table ifs) in
  negb (cl_n L =? 0) && negb (cl_S L =? 0) && negb (cl_M L =? 0) && negb (cl_B L =? 0) &&
  nat_list_eqb (rs_roles rs) (seq 0 (cl_n L)) &&
  (0 <? rs_mbar_depth rs) &&
  str_nonemptyb (cs_mask_ssa cs) &&
  forallb (cluster_occ_okb cs) occs &&
  forallb (fun rc => slot_ref_okb rs false (fst rc)) (stmt_smem_occs None prog) &&
  slot_layout_injectiveb rs (nat_dedup (map ssr_buf (prog_slot_refs prog))) &&
  table_functional const_val_eqb tbl &&
  forallb (role_if_okb threads) ifs &&
  table_functional role_val_eqb (role_table ifs) &&
  str_disjointb preds (map fst tbl) &&
  str_disjointb (stmt_branch_conds prog) (preds ++ warp_vote_names occs) &&
  str_nodupb (parity_names occs) &&
  str_disjointb (parity_names occs) (preds ++ map fst tbl) &&
  layout_okb (cl_n L) threads &&
  forallb (fun c => existsb (String.eqb c) uc) (stmt_branch_conds prog).

(** ** 5. Positive & Negative Soundness Theorems for the Cluster Validator Arms *)

(** Bare [NvvmMbarArriveRemote] (without [bar.warp.sync]) is always refused. *)
Theorem cluster_validator_refuses_bare_remote : forall cs m c ctx blk,
  cluster_occ_okb cs (NvvmMbarArriveRemote m c, ctx, blk) = false.
Proof.
  intros cs m c ctx blk. unfold cluster_occ_okb. cbn.
  rewrite andb_false_r. reflexivity.
Qed.

(** Multicast TMA load with a wrong mask is refused. *)
Theorem cluster_validator_refuses_wrong_mask : forall cs slot tmap m coords mk bytes ctx blk,
  mk <> cs_mask_ssa cs ->
  cluster_occ_okb cs (NvvmCpAsyncBulkTensorLoad slot tmap m coords (Some mk) bytes, ctx, blk) = false.
Proof.
  intros cs slot tmap m coords mk bytes ctx blk Hne.
  unfold cluster_occ_okb. cbn.
  destruct (String.eqb_spec mk (cs_mask_ssa cs)); [contradiction |].
  rewrite !andb_false_l, !andb_false_r. reflexivity.
Qed.

(** Mismatched [expect_tx] byte total (e.g. omitting peer multicast bytes) is refused. *)
Theorem cluster_validator_refuses_bad_tx : forall cs m tx bytes ctx blk,
  bytes <> sum_tma_box_bytes (tma_loads_on blk m) + cs_peer_bytes cs m.(mr_id) ->
  cluster_occ_okb cs (NvvmMbarArriveExpectTx m tx bytes, ctx, blk) = false.
Proof.
  intros cs m tx bytes ctx blk Hne.
  unfold cluster_occ_okb. cbn.
  destruct (Nat.eqb_spec bytes (sum_tma_box_bytes (tma_loads_on blk m) + cs_peer_bytes cs m.(mr_id)));
    [contradiction |].
  rewrite !andb_false_l, !andb_false_r. reflexivity.
Qed.

(** Positive soundness: an accepted [expect_tx] balances both own and peer TMA bytes & tokens. *)
Theorem cluster_occ_okb_expect_tx_sound : forall cs m tx bytes ctx blk,
  cluster_occ_okb cs (NvvmMbarArriveExpectTx m tx bytes, ctx, blk) = true ->
  bytes = sum_tma_box_bytes (tma_loads_on blk m) + cs_peer_bytes cs m.(mr_id) /\
  forall p, In p (ctx_positions (cs_rs cs) ctx) ->
    rs_tokens (cs_rs cs) (m.(mr_id) + p) =
    List.length (tma_loads_on blk m) + cs_peer_legs cs m.(mr_id).
Proof.
  intros cs m tx bytes ctx blk H.
  unfold cluster_occ_okb in H. cbn in H.
  apply andb_prop in H as [_ H].
  apply andb_prop in H as [Hb Ht].
  apply Nat.eqb_eq in Hb. split; [exact Hb|].
  intros p Hp. rewrite forallb_forall in Ht.
  apply Nat.eqb_eq. exact (Ht p Hp).
Qed.

(** Positive soundness: an accepted [NvvmMbarArriveRemoteWarps] has canonical mbarrier and valid offset. *)
Theorem cluster_occ_okb_remote_warps_sound : forall cs tag m off wm l0 rk ctx blk,
  cluster_occ_okb cs (NvvmMbarArriveRemoteWarps tag m off wm l0 rk, ctx, blk) = true ->
  m.(mr_ptr_ssa) = mk_mbar_ptr_ssa m.(mr_id) /\ off < rs_mbar_depth (cs_rs cs).
Proof.
  intros cs tag m off wm l0 rk ctx blk H.
  unfold cluster_occ_okb in H. cbn in H.
  apply andb_prop in H as [Hm H2].
  unfold mbar_ref_okb in Hm. cbn in Hm. rewrite orb_false_r in Hm.
  apply String.eqb_eq in Hm.
  apply andb_prop in H2 as [H2 _]. apply andb_prop in H2 as [H2 _]. apply andb_prop in H2 as [Hoff _].
  apply Nat.ltb_lt in Hoff. split; assumption.
Qed.

(** Positive soundness: an accepted multicast TMA load matches the cluster mask and has positive box bytes. *)
Theorem cluster_occ_okb_multicast_sound : forall cs slot tmap m coords mk bytes ctx blk,
  cluster_occ_okb cs (NvvmCpAsyncBulkTensorLoad slot tmap m coords (Some mk) bytes, ctx, blk) = true ->
  mk = cs_mask_ssa cs /\ 0 < bytes /\
  slot.(ssr_stage) < rs_slot_depth (cs_rs cs) slot.(ssr_buf) /\
  m.(mr_ptr_ssa) = mk_mbar_ptr_ssa m.(mr_id).
Proof.
  intros cs slot tmap m coords mk bytes ctx blk H.
  unfold cluster_occ_okb in H. cbn in H.
  apply andb_prop in H as [H1 H2].
  apply andb_prop in H1 as [Hs Hm].
  rewrite andb_true_r in Hs. unfold slot_ref_okb in Hs.
  apply andb_prop in Hs as [_ Hsd]. apply Nat.ltb_lt in Hsd.
  unfold mbar_ref_okb in Hm. cbn in Hm. rewrite orb_false_r in Hm. apply String.eqb_eq in Hm.
  apply andb_prop in H2 as [Hmk Hby]. apply String.eqb_eq in Hmk.
  destruct bytes; [discriminate |]. repeat split; try lia; assumption.
Qed.
