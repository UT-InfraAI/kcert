(** * Sub-phases 1-2 after the prologue: the environment facts that connect the runs (milestone 7, LSTM)

    The prologue ends in [prologue_env] (= [senv (rnn_value .. 0 ..) env0 pro_ids], [pro_ids] = the prologue's
    ids and the three loop-bound constants); [prologue_env_seg]: this is [senv (seg_value .. G ..) env0 pro_ids]
    for every phase [G], so [seg1_phase_run] starts from it. [pro_*]: the id hypotheses of [seg1_phase_run]
    hold for [pro_ids]; [seg1_*]: those of [seg2_phase_run] hold for the environment [seg1_phase_run] ends in
    ([pro_ids ++ id_phase :: seg1_new]). With these, sub-phases 1 and 2 of phase [G] are
    [seg1_phase_run dims .. pro_ids ..] followed (after the first block barrier) by
    [seg2_phase_run dims .. (pro_ids ++ id_phase :: seg1_new dims) ..]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeBinding StructuredIR.
From Kcert.Analyses.phases Require Import ViewAccess.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnIndex RnnEnv RnnPrologue RnnPrologue2 RnnPrologue3
  RnnSeg1 RnnSeg2.
Import ListNotations.
Open Scope Z_scope.

Section Ids.
Variable dims : rnn_dims.
Definition pro_ids := prologue_ids dims ++ [id_lo; id_hi; id_st].

Ltac expand := unfold pro_ids, prologue_ids, ids_I8, ids_I7, ids_I6, ids_I5, ids_I4, ids_I3, ids_I2, ids_I1, ids_identities,
  ids_constants, round_ids, ks_list, slice_list, lane_list, row_list, round_list, gate_list, p_block, p_dot, p_gate, p_cell, p_rows,
  i_opc, i_cmpc in *;
  rewrite ?results_of_app, ?results_of_flat_map in *; cbn [results_of flat_map instr_results app i_const i_bin i_cmp] in *.
Ltac memb_hyp Hin :=
  match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]; memb_hyp Hin
  | In _ [] => destruct Hin
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in
      apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; try apply in_seq in Hy; cbn beta in Hin; memb_hyp Hin
  | In _ (map _ _) => let x := fresh "x" in let Ex := fresh "Ex" in let Hx := fresh "Hx" in
      apply in_map_iff in Hin; destruct Hin as [x [Ex Hx]]; try apply in_seq in Hx; unfold_ids_in Ex; lia
  | In _ (_ :: _) => destruct Hin as [Hin|Hin]; [unfold_ids_in Hin; lia|memb_hyp Hin]
  end.
Ltac inl := match goal with
  | |- In ?x (?l ++ ?m) => apply in_or_app; first [left; inl|right; inl]
  | |- In ?x (_ :: _) => first [left; reflexivity|right; inl]
  | |- In ?x (map _ _) => apply in_map_iff; eexists; split; [reflexivity|apply in_seq; lia]
  | |- In ?x (flat_map _ _) => apply in_flat_map; eexists; split; cycle 1; [cbn beta; inl|apply in_seq; lia]
  end.

(** The segment's ids are not bound by the prologue. *)
Lemma pro_fresh : forall t n, (t < 128)%nat -> (seg_fresh t n \/ t = body_tag) -> ~ In (t + 128 * n)%nat pro_ids.
Proof. intros t n Lt C Hin; unfold seg_fresh, body_tag in C; expand; memb_hyp Hin. Qed.
Lemma pro_args : forall x, In x pro_ids -> (8 <= x /\ x <> id_hs /\ x <> id_part)%nat.
Proof.
  intros x Hin; expand.
  repeat match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; cbn beta in Hin
  | In _ (map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_map_iff in Hin; destruct Hin as [y [<- Hy]]
  | In _ (_ :: _) => destruct Hin as [<-|Hin]
  | In _ [] => destruct Hin
  end; unfold_names; unfold kid, kc, fam, lane; lia.
Qed.
Lemma pro_ext1 : forall x, In x [id_zero; id_tm1; id_one; id_dflag; id_pa; id_gxpart; id_pb; id_cidx; id_fzero] -> In x pro_ids.
Proof. intros x Hx; expand; repeat (destruct Hx as [<-|Hx]; [inl|]); destruct Hx. Qed.
Lemma pro_ok : forall r, (r < r_rounds dims)%nat -> In (id_ok r) pro_ids.
Proof.
  intros r Hr; unfold pro_ids, prologue_ids, ids_I8, ids_I7; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; apply in_flat_map; exists r.
  split; [unfold round_list; apply in_seq; lia|unfold round_ids; cbn beta; apply in_or_app; left; do 2 right; left; reflexivity].
Qed.
Lemma pro_lanes : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat ->
  In (id_h0i r l) pro_ids /\ In (id_ori r l) pro_ids /\ In (id_hsi r l) pro_ids.
Proof.
  intros r l Hr Hl; unfold pro_ids, prologue_ids, ids_I8, ids_I7.
  split; [|split]; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; apply in_flat_map; exists r;
    (split; [unfold round_list; apply in_seq; lia|unfold round_ids; cbn beta; apply in_or_app; right; apply in_flat_map; exists l;
      split; [apply in_seq; lia|]]).
  - left; reflexivity.
  - right; left; reflexivity.
  - right; right; left; reflexivity.
Qed.

(** The environment sub-phase 1 ends in. *)
Definition seg1_ids := pro_ids ++ id_phase :: seg1_new dims.
Lemma seg1_ext : forall x, In x [id_dot; id_fzero] -> In x seg1_ids.
Proof.
  intros x Hx; unfold seg1_ids, pro_ids, prologue_ids, ids_I8, ids_I7, ids_I6, ids_I5, ids_I4, ids_I3, ids_I2, ids_I1, ids_identities.
  destruct Hx as [<-|[<-|[]]].
  - apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; unfold p_dot, i_cmpc, i_opc; rewrite !results_of_app; cbn [results_of flat_map instr_results app i_const i_cmp i_bin].
    right; left; reflexivity.
  - apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; do 5 right; left; reflexivity.
Qed.
Lemma seg1_rows : forall b, (b < r_br dims)%nat -> In (id_hbase b) seg1_ids /\ In (id_pidx b) seg1_ids.
Proof.
  intros b Hb; unfold seg1_ids, pro_ids, prologue_ids, ids_I8, ids_I7, ids_I6.
  split; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; unfold p_rows, i_opc; rewrite !results_of_app, results_of_flat_map; apply in_or_app; right; apply in_or_app; right; apply in_flat_map; exists b;
    (split; [unfold row_list; apply in_seq; lia|cbn [results_of flat_map instr_results app i_const i_bin]]).
  - do 3 right; left; reflexivity.
  - do 7 right; left; reflexivity.
Qed.
Lemma seg1_ks : forall k, (k < r_ks dims)%nat -> In (id_kk k) seg1_ids /\ In (id_w k) seg1_ids.
Proof.
  intros k Hk; unfold seg1_ids, pro_ids, prologue_ids, ids_I8, ids_I7, ids_I6, ids_I5, ids_I4, ids_I3, ids_I2, ids_I1, ids_constants; split.
  - apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; apply in_map; unfold ks_list; apply in_seq; lia.
  - apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; apply in_map; unfold ks_list; apply in_seq; lia.
Qed.
(** The ids sub-phases 2-4 bind (chains 60-62, reduce 70-72, cell 80-81, bodies, [id_gh] .. [id_oidx]). *)
Definition seg1_after (t n : nat) : Prop := ((60 <= t < 90) \/ t = body_tag \/ (t = 8 /\ 216 <= n <= 229))%nat.
Lemma seg1_fresh_after : forall t n, (t < 128)%nat -> seg1_after t n -> ~ In (t + 128 * n)%nat seg1_ids.
Proof.
  intros t n Lt C Hin; unfold seg1_ids in Hin; apply in_app_or in Hin as [Hin|Hin].
  - revert Hin; apply pro_fresh; [exact Lt|unfold seg_fresh, seg1_after, body_tag in *; lia].
  - unfold seg1_after, body_tag in C; unfold seg1_new, time_ids, hv_ids in Hin; memb_hyp Hin.
Qed.
Lemma seg1_fresh : forall t n, (t < 128)%nat -> cls_chain t n -> ~ In (t + 128 * n)%nat seg1_ids.
Proof. intros t n Lt C; apply seg1_fresh_after; [exact Lt|unfold seg1_after, cls_chain in *; lia]. Qed.
Lemma seg1_args : forall x, In x seg1_ids -> (8 <= x /\ x <> id_hs /\ x <> id_part)%nat.
Proof.
  intros x Hin; unfold seg1_ids in Hin; apply in_app_or in Hin as [Hin|Hin]; [exact (pro_args x Hin)|].
  unfold seg1_new, time_ids, hv_ids in Hin.
  repeat match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; cbn beta in Hin
  | In _ (map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_map_iff in Hin; destruct Hin as [y [<- Hy]]
  | In _ (_ :: _) => destruct Hin as [<-|Hin]
  | In _ [] => destruct Hin
  end; unfold_names; unfold kid, kc, fam, lane; lia.
Qed.
Lemma gru_pro_ext1 : forall x, In x [id_zero; id_tm1; id_one; id_dflag; id_pa; id_gxpart; id_pb; id_bgxpart; id_fzero] -> In x pro_ids.
Proof. intros x Hx; expand; repeat (destruct Hx as [<-|Hx]; [inl|]); destruct Hx. Qed.
Definition gru_seg1_ids := pro_ids ++ id_phase :: gru_seg1_new dims.
Lemma gru_seg1_ext : forall x, In x [id_dot; id_fzero] -> In x gru_seg1_ids.
Proof.
  intros x Hx; unfold gru_seg1_ids, pro_ids, prologue_ids, ids_I8, ids_I7, ids_I6, ids_I5, ids_I4, ids_I3, ids_I2, ids_I1, ids_identities.
  destruct Hx as [<-|[<-|[]]].
  - apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; unfold p_dot, i_cmpc, i_opc; rewrite !results_of_app; cbn [results_of flat_map instr_results app i_const i_cmp i_bin].
    right; left; reflexivity.
  - apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; do 5 right; left; reflexivity.
Qed.
Lemma gru_seg1_rows : forall b, (b < r_br dims)%nat -> In (id_hbase b) gru_seg1_ids /\ In (id_pidx b) gru_seg1_ids.
Proof.
  intros b Hb; unfold gru_seg1_ids, pro_ids, prologue_ids, ids_I8, ids_I7, ids_I6.
  split; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; unfold p_rows, i_opc; rewrite !results_of_app, results_of_flat_map; apply in_or_app; right; apply in_or_app; right; apply in_flat_map; exists b;
    (split; [unfold row_list; apply in_seq; lia|cbn [results_of flat_map instr_results app i_const i_bin]]).
  - do 3 right; left; reflexivity.
  - do 7 right; left; reflexivity.
Qed.
Lemma gru_seg1_ks : forall k, (k < r_ks dims)%nat -> In (id_kk k) gru_seg1_ids /\ In (id_w k) gru_seg1_ids.
Proof.
  intros k Hk; unfold gru_seg1_ids, pro_ids, prologue_ids, ids_I8, ids_I7, ids_I6, ids_I5, ids_I4, ids_I3, ids_I2, ids_I1, ids_constants; split.
  - apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; apply in_map; unfold ks_list; apply in_seq; lia.
  - apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right; apply in_map; unfold ks_list; apply in_seq; lia.
Qed.
(** The ids sub-phases 2-4 bind (chains 60-62, reduce 70-72, cell 80-81, bodies, [id_gh] .. [id_oidx]). *)
Definition gru_seg1_after (t n : nat) : Prop := ((60 <= t < 90) \/ t = body_tag \/ (t = 8 /\ 219 <= n <= 229))%nat.
Lemma gru_seg1_fresh_after : forall t n, (t < 128)%nat -> gru_seg1_after t n -> ~ In (t + 128 * n)%nat gru_seg1_ids.
Proof.
  intros t n Lt C Hin; unfold gru_seg1_ids in Hin; apply in_app_or in Hin as [Hin|Hin].
  - revert Hin; apply pro_fresh; [exact Lt|unfold seg_fresh, gru_seg1_after, body_tag in *; lia].
  - unfold gru_seg1_after, body_tag in C; unfold gru_seg1_new, time_ids, hv_ids in Hin; memb_hyp Hin.
Qed.
Lemma gru_seg1_fresh : forall t n, (t < 128)%nat -> cls_chain t n -> ~ In (t + 128 * n)%nat gru_seg1_ids.
Proof. intros t n Lt C; apply gru_seg1_fresh_after; [exact Lt|unfold gru_seg1_after, cls_chain in *; lia]. Qed.
Lemma gru_seg1_args : forall x, In x gru_seg1_ids -> (8 <= x /\ x <> id_hs /\ x <> id_part)%nat.
Proof.
  intros x Hin; unfold gru_seg1_ids in Hin; apply in_app_or in Hin as [Hin|Hin]; [exact (pro_args x Hin)|].
  unfold gru_seg1_new, time_ids, hv_ids in Hin.
  repeat match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; cbn beta in Hin
  | In _ (map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_map_iff in Hin; destruct Hin as [y [<- Hy]]
  | In _ (_ :: _) => destruct Hin as [<-|Hin]
  | In _ [] => destruct Hin
  end; unfold_names; unfold kid, kc, fam, lane; lia.
Qed.
End Ids.

(** The prologue's environment is the segment's, on the prologue's ids. *)
Lemma prologue_env_seg : forall dims launch ld env0 G,
  prologue_env dims launch ld env0 =
  senv (seg_value dims (gpu_identity_value launch GpuThreadId AxisX) (gpu_identity_value launch GpuBlockId AxisX) G ld) env0
    (pro_ids dims).
Proof.
  intros dims launch ld env0 G; unfold prologue_env; symmetry; apply senv_ext; intros x Hx.
  apply (seg_value_pro dims _ _ G ld (pro_ids dims)); [|exact Hx].
  intros t n Lt C; apply pro_fresh; [exact Lt|left; unfold seg_out, seg_fresh in *; lia].
Qed.

(** ** What sub-phases 3-4 read from the environment sub-phase 1 ends in (unchanged by sub-phase 2) *)
Section Interface.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (tid blk : Z) (G : nat) (ld : nat -> nat -> Z -> runtime_binding) (env0 : runtime_environment).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Hypothesis HG : (G < rd_steps dims)%nat.
Hypothesis Fresh0 : launch_fresh env0.
Local Notation E1 := (senv (seg_value dims tid blk G ld) env0 (seg1_ids dims)).

Lemma seg1_env_in : forall x, In x (seg1_ids dims) -> E1 x = Some (seg_value dims tid blk G ld x).
Proof. intros x Hx; apply senv_in; exact Hx. Qed.
Lemma seg1_new_in : forall x, In x (seg1_new dims) -> E1 x = Some (seg_value dims tid blk G ld x).
Proof. intros x Hx; apply senv_in; unfold seg1_ids; apply in_or_app; right; right; exact Hx. Qed.
Lemma seg1_env_agx : E1 id_agx = Some (s_agx dims tid blk G ld).
Proof.
  rewrite seg1_new_in by (unfold seg1_new; apply in_or_app; right; left; reflexivity).
  unfold id_agx; rewrite seg_kid_seg by lia; reflexivity.
Qed.
Lemma seg1_env_cold : E1 id_cold = Some (s_cold dims tid blk G ld).
Proof.
  rewrite seg1_new_in by (unfold seg1_new; apply in_or_app; right; right; left; reflexivity).
  unfold id_cold; rewrite seg_kid_seg by lia; reflexivity.
Qed.
Lemma seg1_env_trow : E1 id_trow = Some (idx (v_trow dims blk G)) /\ 0 <= v_trow dims blk G < 2^62.
Proof.
  split; [|pose proof (sb_trow dims Ok tid blk G Tid Blk HG); lia].
  rewrite seg1_new_in by (unfold seg1_new, time_ids; apply in_or_app; left; do 10 right; left; reflexivity).
  unfold id_trow; rewrite seg_kid_seg by lia; reflexivity.
Qed.
Lemma seg1_env_last : E1 id_last = Some (flagb (v_last dims G)).
Proof.
  rewrite seg1_new_in by (unfold seg1_new, time_ids; apply in_or_app; left; right; left; reflexivity).
  unfold id_last; rewrite seg_kid_seg by lia; reflexivity.
Qed.
Lemma seg1_env_unbound : forall r, seg1_after (id_tag r) (id_index r) -> E1 r = None.
Proof.
  intros r C.
  assert (Split : r = (id_tag r + 128 * id_index r)%nat) by (unfold id_tag, id_index; pose proof (Nat.div_mod_eq r 128); lia).
  assert (Tag : (id_tag r < 128)%nat) by (unfold id_tag; apply Nat.mod_upper_bound; lia).
  rewrite senv_out; [apply Fresh0; unfold seg1_after, body_tag in C; lia|].
  rewrite Split; apply seg1_fresh_after; assumption.
Qed.
(** [Fresh3] / [Fresh4] of sub-phases 3 / 4. *)
Lemma seg1_fresh3 : forall r, (id_tag r = 70 \/ id_tag r = 71 \/ id_tag r = 72 \/ id_tag r = body_tag \/ r = id_gh \/ r = id_a)%nat ->
  E1 r = None.
Proof.
  intros r C; apply seg1_env_unbound; unfold seg1_after.
  destruct C as [C|[C|[C|[C|[ -> | -> ]]]]]; try lia;
    [unfold id_gh, kid; destruct (tagged_parts 8 219 ltac:(lia)) as [-> ->]
    |unfold id_a, kid; destruct (tagged_parts 8 220 ltac:(lia)) as [-> ->]]; lia.
Qed.
Lemma seg1_fresh4 : forall r, (id_tag r = 80 \/ id_tag r = 81 \/ id_tag r = body_tag \/ r = id_oidx)%nat -> E1 r = None.
Proof.
  intros r C; apply seg1_env_unbound; unfold seg1_after.
  destruct C as [C|[C|[C| ->]]]; try lia; unfold id_oidx, kid; destruct (tagged_parts 8 222 ltac:(lia)) as [-> ->]; lia.
Qed.
(** The loaded gx and c words are FP32 words. *)
Lemma agx_word : forall cfg bytesGX, (forall pos, ld 0%nat id_gx pos = flat_load_binding Index64 cfg (bytesGX pos)) ->
  s_agx dims tid blk G ld = wordb (bword (s_agx dims tid blk G ld)) /\ floating_raw_valid Binary32 (bword (s_agx dims tid blk G ld)).
Proof.
  intros cfg bytes Ld; destruct (word_like_bword cfg (s_agx dims tid blk G ld)) as [A [_ C]]; [|split; assumption].
  unfold s_agx, s_gld; destruct (v_pa dims tid); [left; rewrite Ld; eexists; reflexivity|right; reflexivity].
Qed.
Lemma cold_word : forall cfg bytesC0 bytesCN,
  (forall pos, ld 0%nat id_c0 pos = flat_load_binding Index64 cfg (bytesC0 pos)) ->
  (forall pos, ld 0%nat id_cn pos = flat_load_binding Index64 cfg (bytesCN pos)) ->
  s_cold dims tid blk G ld = wordb (bword (s_cold dims tid blk G ld)) /\ floating_raw_valid Binary32 (bword (s_cold dims tid blk G ld)).
Proof.
  intros cfg b0 bn L0 Ln; destruct (word_like_bword cfg (s_cold dims tid blk G ld)) as [A [_ C]]; [|split; assumption].
  unfold s_cold, s_cld; destruct (v_pb dims tid); [left; destruct (v_first G); [rewrite L0|rewrite Ln]; eexists; reflexivity|right; reflexivity].
Qed.
End Interface.

Section GruInterface.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (tid blk : Z) (G : nat) (ld : nat -> nat -> Z -> runtime_binding) (env0 : runtime_environment).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Hypothesis HG : (G < rd_steps dims)%nat.
Hypothesis Fresh0 : launch_fresh env0.
Local Notation E1 := (senv (seg_value dims tid blk G ld) env0 (gru_seg1_ids dims)).

Lemma gru_seg1_env_in : forall x, In x (gru_seg1_ids dims) -> E1 x = Some (seg_value dims tid blk G ld x).
Proof. intros x Hx; apply senv_in; exact Hx. Qed.
Lemma gru_seg1_new_in : forall x, In x (gru_seg1_new dims) -> E1 x = Some (seg_value dims tid blk G ld x).
Proof. intros x Hx; apply senv_in; unfold gru_seg1_ids; apply in_or_app; right; right; exact Hx. Qed.
Lemma gru_seg1_env_agx : E1 id_agx = Some (s_agx dims tid blk G ld).
Proof.
  rewrite gru_seg1_new_in by (unfold gru_seg1_new; apply in_or_app; right; left; reflexivity).
  unfold id_agx; rewrite seg_kid_seg by lia; reflexivity.
Qed.
Lemma gru_seg1_env_bgx : E1 id_bgx = Some (s_bgx dims tid blk G ld).
Proof.
  rewrite gru_seg1_new_in by (unfold gru_seg1_new; apply in_or_app; right; right; left; reflexivity).
  unfold id_bgx; rewrite seg_kid_seg by lia; reflexivity.
Qed.
Lemma gru_seg1_env_trow : E1 id_trow = Some (idx (v_trow dims blk G)) /\ 0 <= v_trow dims blk G < 2^62.
Proof.
  split; [|pose proof (sb_trow dims Ok tid blk G Tid Blk HG); lia].
  rewrite gru_seg1_new_in by (unfold gru_seg1_new, time_ids; apply in_or_app; left; do 10 right; left; reflexivity).
  unfold id_trow; rewrite seg_kid_seg by lia; reflexivity.
Qed.
Lemma gru_seg1_env_last : E1 id_last = Some (flagb (v_last dims G)).
Proof.
  rewrite gru_seg1_new_in by (unfold gru_seg1_new, time_ids; apply in_or_app; left; right; left; reflexivity).
  unfold id_last; rewrite seg_kid_seg by lia; reflexivity.
Qed.
Lemma gru_seg1_env_unbound : forall r, gru_seg1_after (id_tag r) (id_index r) -> E1 r = None.
Proof.
  intros r C.
  assert (Split : r = (id_tag r + 128 * id_index r)%nat) by (unfold id_tag, id_index; pose proof (Nat.div_mod_eq r 128); lia).
  assert (Tag : (id_tag r < 128)%nat) by (unfold id_tag; apply Nat.mod_upper_bound; lia).
  rewrite senv_out; [apply Fresh0; unfold gru_seg1_after, body_tag in C; lia|].
  rewrite Split; apply gru_seg1_fresh_after; assumption.
Qed.
(** [Fresh3] / [Fresh4] of sub-phases 3 / 4. *)
Lemma gru_seg1_fresh3 : forall r, (id_tag r = 70 \/ id_tag r = 71 \/ id_tag r = 72 \/ id_tag r = body_tag \/ r = id_gh \/ r = id_a)%nat ->
  E1 r = None.
Proof.
  intros r C; apply gru_seg1_env_unbound; unfold gru_seg1_after.
  destruct C as [C|[C|[C|[C|[ -> | -> ]]]]]; try lia;
    [unfold id_gh, kid; destruct (tagged_parts 8 219 ltac:(lia)) as [-> ->]
    |unfold id_a, kid; destruct (tagged_parts 8 220 ltac:(lia)) as [-> ->]]; lia.
Qed.
Lemma gru_seg1_fresh4 : forall r, (id_tag r = 80 \/ id_tag r = 81 \/ id_tag r = body_tag \/ r = id_oidx)%nat -> E1 r = None.
Proof.
  intros r C; apply gru_seg1_env_unbound; unfold gru_seg1_after.
  destruct C as [C|[C|[C| ->]]]; try lia; unfold id_oidx, kid; destruct (tagged_parts 8 222 ltac:(lia)) as [-> ->]; lia.
Qed.
Lemma gru_hidden_fresh : E1 id_hprev=None.
Proof. apply gru_seg1_env_unbound;unfold gru_seg1_after,id_hprev,kid;
  destruct (tagged_parts 8 221 ltac:(lia)) as [-> ->];lia. Qed.
Lemma bgx_word : forall cfg bytesGX, (forall pos, ld 0%nat id_gx pos = flat_load_binding Index64 cfg (bytesGX pos)) ->
  s_bgx dims tid blk G ld = wordb (bword (s_bgx dims tid blk G ld)) /\ floating_raw_valid Binary32 (bword (s_bgx dims tid blk G ld)).
Proof.
  intros cfg bytes Ld; destruct (word_like_bword cfg (s_bgx dims tid blk G ld)) as [A [_ C]]; [|split; assumption].
  unfold s_bgx, s_bgld; destruct (v_pb dims tid); [left; rewrite Ld; eexists; reflexivity|right; reflexivity].
Qed.
End GruInterface.
