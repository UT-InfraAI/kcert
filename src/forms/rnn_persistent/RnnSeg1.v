(** * Sub-phase 1 of a phase launch of the persistent RNN kernel as one thread's run (milestone 7, LSTM)

    [seg_value dims tid blk G ld]: the specified value of every id the segment of phase [G] binds before the
    gate and cell bodies (sub-phases 1 and 2): the segment singletons ([kid 200] .. [kid 230]) and the
    families of tags 50-89; every other id keeps its prologue value [rnn_value dims tid blk 0 ld]
    ([seg_value_pro]). Two values differ from [rnn_value dims tid blk G ld]: [id_orow] wraps modulo [2^64]
    (at phase 0 of direction 0 the previous step [tp] is [2^64 - 1]; the product is never used for an access
    then), and the loaded words of sub-phases 1-2 are given by [ld].

    [seg1_phase_run]: from [phase_tail3 G] with the prologue environment (any value function that agrees
    with [seg_value] on the prologue ids), the thread binds the phase constant and runs sub-phase 1 to the
    first block barrier ([step_at (length s_phase1)]), from any memory [M] in which its views are ready:
    gate role: its gx word to [id_agx]; cell role: c ([c0] at phase 0, else [cn]) to [id_cold]; every round
    with [e < B*H/4]: four h words ([h0] at phase 0, else [out[tp]]) to [id_hv r l], then stored to [hs]. Its
    events are exactly [seg1_events] (reads in program order, then the [hs] writes), its memory is
    [apply_writes M seg1_events] and its environment binds [seg1_ids]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnIndex RnnEnv RnnPrologue RnnPrologue2.
Import ListNotations.
Open Scope Z_scope.

(** ** The values of the segment's ids *)
Section SegValues.
Variable dims : rnn_dims.
Variables (tid blk : Z) (G : nat).
Variable ld : nat -> nat -> Z -> runtime_binding.
Local Notation KS := (r_ks dims).

Definition s_orow := (v_tp dims blk G * z (rd_out_t dims)) mod 2^64.
Definition s_gld := ld 0%nat id_gx (v_gidx dims tid blk G).
Definition s_bgidx := v_gxrow dims blk G + v_bgxpart dims tid blk.
Definition s_bgld := ld 0%nat id_gx s_bgidx.
Definition s_bgx := if v_pb dims tid then s_bgld else fzero.
Definition s_agx := if v_pa dims tid then s_gld else fzero.
Definition s_cld := if v_first G then ld 0%nat id_c0 (v_cidx dims tid blk) else ld 0%nat id_cn (v_cidx dims tid blk).
Definition s_cold := if v_pb dims tid then s_cld else fzero.
Definition s_lv (r l : nat) := if v_first G then ld 0%nat id_h0 (v_h0i dims tid blk r l) else ld 0%nat id_out (v_oi dims tid blk G r l).
Definition s_hv (r l : nat) := if v_ok dims tid r then s_lv r l else fzero.
Definition s_hpos (b k : nat) := v_hbase dims tid b + z k.
Definition s_hval (b k : nat) := ld 1%nat id_hs (s_hpos b k).
(** The split-K chain of dot row [b] after [n] words: [acc_{k+1} = fma(w_k, h_k, acc_k)] from +0. *)
Definition s_chain (b n : nat) : Z :=
  fold_left (fun acc k => gt_fma_word (bword (v_w dims tid blk ld k)) (bword (s_hval b k)) acc) (seq 0 n) 0.

Definition seg_single (s : nat) : runtime_binding :=
  match s with
  | 207%nat => idx s_orow | 210%nat => s_agx | 212%nat => s_gld | 213%nat => s_cold | 214%nat => s_cld | 215%nat => s_cld
  | 216%nat => s_bgx | 217%nat => idx s_bgidx | 218%nat => s_bgld
  | _ => single_value dims tid blk G ld s
  end.
Definition seg_lane (f r l : nat) : runtime_binding :=
  match f with
  | 50%nat => s_hv r l | 51%nat => s_lv r l | 52%nat => s_lv r l | 53%nat => idx (v_oi dims tid blk G r l)
  | _ => idx 0
  end.
Definition seg_row (f b k : nat) : runtime_binding :=
  match f with
  | 60%nat => idx (s_hpos b k) | 61%nat => s_hval b k | 62%nat => wordb (s_chain b k)
  | _ => idx 0
  end.
Definition seg_fam (f i : nat) : runtime_binding :=
  match f with
  | 50%nat | 51%nat | 52%nat | 53%nat => seg_lane f (i / 4) (i mod 4)
  | 60%nat | 61%nat | 62%nat => seg_row f (i / (KS + 1)) (i mod (KS + 1))
  | _ => idx 0
  end.
Definition seg_class (id : nat) : bool :=
  ((id_tag id =? 8) && (200 <=? id_index id) && (id_index id <=? 230))%nat.
Definition seg_value (id : nat) : runtime_binding :=
  if seg_class id then seg_single (id_index id)
  else if ((50 <=? id_tag id) && (id_tag id <? 90))%nat then seg_fam (id_tag id) (id_index id)
  else rnn_value dims tid blk 0 ld id.

Lemma seg_kid_seg : forall s, (200 <= s <= 230)%nat -> seg_value (kid s) = seg_single s.
Proof.
  intros s Range; unfold seg_value, seg_class; destruct (tagged_parts 8 s ltac:(lia)) as [T I]; unfold kid; rewrite T, I.
  replace (200 <=? s)%nat with true by (symmetry; apply Nat.leb_le; lia).
  replace (s <=? 230)%nat with true by (symmetry; apply Nat.leb_le; lia); reflexivity.
Qed.
Lemma seg_kid_pro : forall s, (s < 200 \/ 230 < s)%nat -> seg_value (kid s) = single_value dims tid blk 0 ld s.
Proof.
  intros s Range; unfold seg_value, seg_class; rewrite <- (value_kid dims tid blk 0 ld s).
  destruct (tagged_parts 8 s ltac:(lia)) as [T I]; unfold kid in *; rewrite T, I.
  destruct Range as [Lo|Hi].
  - replace (200 <=? s)%nat with false by (symmetry; apply Nat.leb_gt; lia); reflexivity.
  - replace (200 <=? s)%nat with true by (symmetry; apply Nat.leb_le; lia).
    replace (s <=? 230)%nat with false by (symmetry; apply Nat.leb_gt; lia); reflexivity.
Qed.
Lemma seg_kc : forall s, seg_value (kc s) = idx (const_value dims s).
Proof.
  intros s; unfold seg_value, seg_class; rewrite <- (value_kc dims tid blk 0 ld s).
  destruct (tagged_parts 9 s ltac:(lia)) as [T I]; unfold kc in *; rewrite T; reflexivity.
Qed.
Lemma seg_fam_pro : forall f i, (f < 128)%nat -> f <> 8%nat -> f <> 9%nat -> (f < 50 \/ 90 <= f)%nat ->
  seg_value (fam f i) = fam_value dims tid blk 0 ld f i.
Proof.
  intros f i Lt N8 N9 Out; unfold seg_value, seg_class; rewrite <- (value_fam dims tid blk 0 ld f i Lt N8 N9).
  destruct (tagged_parts f i Lt) as [T I]; unfold fam in *; rewrite T.
  replace (f =? 8)%nat with false by (symmetry; apply Nat.eqb_neq; exact N8); cbn [andb].
  destruct Out as [Lo|Hi].
  - replace (50 <=? f)%nat with false by (symmetry; apply Nat.leb_gt; lia); reflexivity.
  - replace (f <? 90)%nat with false by (symmetry; apply Nat.ltb_ge; lia); rewrite Bool.andb_false_r; reflexivity.
Qed.
Lemma seg_fam_seg : forall f i, (50 <= f < 90)%nat -> seg_value (fam f i) = seg_fam f i.
Proof.
  intros f i Range; unfold seg_value, seg_class; destruct (tagged_parts f i ltac:(lia)) as [T I]; unfold fam in *; rewrite T, I.
  replace (f =? 8)%nat with false by (symmetry; apply Nat.eqb_neq; lia); cbn [andb].
  replace (50 <=? f)%nat with true by (symmetry; apply Nat.leb_le; lia).
  replace (f <? 90)%nat with true by (symmetry; apply Nat.ltb_lt; lia); reflexivity.
Qed.
Lemma lane_parts : forall r l, (l < 4)%nat -> (lane r l / 4 = r /\ lane r l mod 4 = l)%nat.
Proof.
  intros r l Lt; unfold lane; split; [symmetry; apply Nat.div_unique with l; lia|symmetry; apply Nat.mod_unique with r; lia].
Qed.
Lemma seg_lane_eq : forall f r l, (l < 4)%nat -> (50 <= f <= 53)%nat -> seg_value (fam f (lane r l)) = seg_lane f r l.
Proof.
  intros f r l Lt F; rewrite seg_fam_seg by lia; destruct (lane_parts r l Lt) as [E1 E2].
  assert (C : f = 50%nat \/ f = 51%nat \/ f = 52%nat \/ f = 53%nat) by lia.
  destruct C as [->|[->|[->| ->]]]; cbn [seg_fam]; rewrite E1, E2; reflexivity.
Qed.
Lemma seg_lane_pro : forall f r l, (l < 4)%nat -> (f = 47 \/ f = 48 \/ f = 49)%nat ->
  seg_value (fam f (lane r l)) = lane_value dims tid blk 0 f r l.
Proof.
  intros f r l Lt F; rewrite seg_fam_pro by lia; destruct (lane_parts r l Lt) as [E1 E2].
  destruct F as [->|[->| ->]]; cbn [fam_value]; rewrite E1, E2; reflexivity.
Qed.
Lemma seg_row_eq : forall f b k, (k <= KS)%nat -> (60 <= f <= 62)%nat ->
  seg_value (fam f (b * (KS + 1) + k)) = seg_row f b k.
Proof.
  intros f b k Lt F; rewrite seg_fam_seg by lia.
  assert (E1 : ((b * (KS + 1) + k) / (KS + 1) = b)%nat) by (symmetry; apply Nat.div_unique with k; lia).
  assert (E2 : ((b * (KS + 1) + k) mod (KS + 1) = k)%nat) by (symmetry; apply Nat.mod_unique with b; lia).
  assert (C : f = 60%nat \/ f = 61%nat \/ f = 62%nat) by lia.
  destruct C as [->|[->| ->]]; cbn [seg_fam]; rewrite E1, E2; reflexivity.
Qed.

(** Outside the segment's ids, the prologue values. *)
Definition seg_out (t n : nat) : Prop := ((t = 8 /\ 200 <= n <= 230) \/ (50 <= t < 90))%nat.
Lemma seg_value_pro : forall ids, (forall t n, (t < 128)%nat -> seg_out t n -> ~ In (t + 128 * n)%nat ids) ->
  forall x, In x ids -> seg_value x = rnn_value dims tid blk 0 ld x.
Proof.
  intros ids Out x Inside.
  assert (Split : x = (id_tag x + 128 * id_index x)%nat) by (unfold id_tag, id_index; pose proof (Nat.div_mod_eq x 128); lia).
  assert (Tag : (id_tag x < 128)%nat) by (unfold id_tag; apply Nat.mod_upper_bound; lia).
  unfold seg_value, seg_class.
  destruct (Nat.eqb_spec (id_tag x) 8) as [T8|T8]; cbn [andb].
  - destruct (Nat.leb_spec 200 (id_index x)); destruct (Nat.leb_spec (id_index x) 230); cbn [andb];
      try (exfalso; apply (Out (id_tag x) (id_index x) Tag); [left; lia|rewrite <- Split; exact Inside]).
    all: rewrite T8; reflexivity.
  - destruct (Nat.leb_spec 50 (id_tag x)); destruct (Nat.ltb_spec (id_tag x) 90); cbn [andb];
      try (exfalso; apply (Out (id_tag x) (id_index x) Tag); [right; lia|rewrite <- Split; exact Inside]); reflexivity.
Qed.
End SegValues.

(** ** Ranges of the time values *)
Section SegBounds.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (tid blk : Z) (G : nat).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Hypothesis HG : (G < rd_steps dims)%nat.
Local Notation T := (z (rd_steps dims)).

Lemma sb_ph : 0 <= v_ph G < T.
Proof. unfold v_ph, z; lia. Qed.
Lemma sb_tsub : 0 <= v_tsub dims G < T.
Proof. unfold v_tsub, v_ph, z; lia. Qed.
Lemma sb_t : 0 <= v_t dims blk G < T.
Proof. pose proof sb_ph; pose proof sb_tsub; unfold v_t; destruct (v_dflag dims blk); lia. Qed.
Lemma sb_tnext : 0 <= v_tnext dims blk G <= T.
Proof. pose proof sb_t; unfold v_tnext; lia. Qed.
Lemma sb_tprev : 0 <= v_tprev dims blk G < 2^64.
Proof. unfold v_tprev; apply Z.mod_pos_bound; lia. Qed.
Lemma sb_tp : 0 <= v_tp dims blk G < 2^64.
Proof. pose proof sb_tnext; pose proof sb_tprev; pose proof (c_steps dims Ok tid blk Tid Blk); unfold v_tp; destruct (v_dflag dims blk); lia. Qed.
Lemma sb_orow : 0 <= s_orow dims blk G < 2^64.
Proof. unfold s_orow; apply Z.mod_pos_bound; lia. Qed.
Lemma sb_trow : 0 <= v_trow dims blk G < 2^44.
Proof. pose proof sb_t; pose proof (c_steps dims Ok tid blk Tid Blk); pose proof (c_strides dims Ok tid blk Tid Blk); unfold v_trow; nia. Qed.
Lemma sb_gxrow : 0 <= v_gxrow dims blk G < 2^44.
Proof. pose proof sb_t; pose proof (c_steps dims Ok tid blk Tid Blk); pose proof (c_strides dims Ok tid blk Tid Blk); unfold v_gxrow; nia. Qed.
Lemma sb_gidx : 0 <= v_gidx dims tid blk G < 2^45.
Proof. pose proof sb_gxrow; pose proof (b_gxpart dims Ok tid blk Tid Blk); unfold v_gidx; lia. Qed.
Lemma sb_tp_later : v_first G = false -> 0 <= v_tp dims blk G <= T.
Proof.
  intros First; unfold v_first, v_ph in First; apply Z.eqb_neq in First.
  pose proof sb_tnext; unfold v_tp, v_tprev, v_t; destruct (v_dflag dims blk); [lia|].
  pose proof (c_steps dims Ok tid blk Tid Blk); unfold v_ph; rewrite Z.mod_small by (unfold z in *; lia); unfold z in *; lia.
Qed.
Lemma sb_orow_later : v_first G = false -> s_orow dims blk G = v_orow dims blk G /\ 0 <= v_orow dims blk G < 2^45.
Proof.
  intros First; pose proof (sb_tp_later First); pose proof (c_steps dims Ok tid blk Tid Blk); pose proof (c_strides dims Ok tid blk Tid Blk).
  assert (R : 0 <= v_orow dims blk G < 2^45).
  { unfold v_orow; destruct H1 as [_ [_ [Ot _]]].
    assert (P : v_tp dims blk G * z (rd_out_t dims) <= 2^20 * 2^24) by (apply Z.mul_le_mono_nonneg; lia). nia. }
  split; [unfold s_orow; rewrite Z.mod_small; [reflexivity|unfold v_orow in R; lia]|exact R].
Qed.
Lemma sb_oi : v_first G = false -> forall r l, 0 <= z (r * rd_threads dims) < 2^25 -> (l < 4)%nat ->
  0 <= v_oi dims tid blk G r l < 2^55.
Proof.
  intros First r l Hr Hl; destruct (sb_orow_later First) as [_ R]; pose proof (f_ori dims Ok tid blk Tid Blk r Hr l Hl).
  unfold v_oi; lia.
Qed.
End SegBounds.

(** ** Sub-phase 1 *)
Section Seg1.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (cfg : byte_memory_config) (limits : launch_limits) (launch : launch_context).
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.
Local Notation tid := (gpu_identity_value launch GpuThreadId AxisX).
Local Notation blk := (gpu_identity_value launch GpuBlockId AxisX).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Variable ld : nat -> nat -> Z -> runtime_binding.
Variable env0 : runtime_environment.
Hypothesis Fresh0 : launch_fresh env0.
Variable G : nat.
Hypothesis HG : (G < rd_steps dims)%nat.
Local Notation V := (seg_value dims tid blk G ld).
Local Notation E := (senv V env0).
Local Notation owner := (execution_access_context context).
Local Notation run := (code_run Index64 cfg context).

(** The ids sub-phase 1 binds (with the phase constant): none of them is bound before the segment. *)
Definition seg1_out (t n : nat) : Prop := (((t = 8 \/ t = 9) /\ 200 <= n < 230) \/ (50 <= t < 90))%nat.
(** The ids each group of sub-phase 1 binds (its results and the ids local to its branches). *)
Definition cls_time (t n : nat) : Prop := ((t = 8 \/ t = 9) /\ 200 <= n <= 209)%nat.
Definition cls_gx (t n : nat) : Prop := (t = 8 /\ 210 <= n <= 212)%nat.
Definition cls_carry (t n : nat) : Prop := (t = 8 /\ 213 <= n <= 218)%nat.
Definition cls_round (t n : nat) : Prop := (50 <= t <= 53)%nat.
Definition hv_ids (r : nat) := flat_map (fun r' => map (id_hv r') lane_list) (seq 0 r).
Definition time_ids := [id_first; id_last; id_tsub; id_t; id_tnext; id_tprev; id_tp; kc 207; id_orow; kc 208; id_trow; kc 209; id_gxrow].
(** The ids sub-phase 1 binds in the thread's environment, after the phase constant. *)
Definition seg1_new := time_ids ++ [id_agx; id_cold] ++ hv_ids (r_rounds dims).
Definition gru_seg1_new := time_ids ++ [id_agx;id_bgx] ++ hv_ids (r_rounds dims).
Definition seg_fresh (t n : nat) : Prop := (((t = 8 \/ t = 9) /\ 200 <= n <= 230) \/ (50 <= t < 90))%nat.

Ltac caps_goal := repeat match goal with
  | |- context [rd_hidden dims] => let P := constr:(c_hidden dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_batch dims)] => let P := constr:(c_batch dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_threads dims)] => let P := constr:(c_threads dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_units dims] => let P := constr:(c_units dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_slices dims)] => let P := constr:(c_slices dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_groups dims)] => let P := constr:(c_groups dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_ks dims)] => let P := constr:(c_ks dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_pitch dims)] => let P := constr:(c_pitch dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_slab dims)] => let P := constr:(c_slab dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_br dims)] => let P := constr:(c_br dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_hidden dims / rd_units dims)] => let P := constr:(c_hu dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_units dims * rd_slices dims)] => let P := constr:(c_gus dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_units dims * rd_slices dims * rd_groups dims)] => let P := constr:(c_gusbs dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_units dims * rd_batch dims)] => let P := constr:(c_gub dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_batch dims * rd_units dims)] => let P := constr:(c_bu dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_units dims * rd_batch dims)] => let P := constr:(c_ub dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_hidden dims)] => let P := constr:(c_gh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_hidden dims * rd_hidden dims)] => let P := constr:(c_ghh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_gx_t dims] => let P := constr:(c_strides dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_gx_b dims] => let P := constr:(c_strides dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_out_t dims] => let P := constr:(c_strides dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_out_b dims] => let P := constr:(c_strides dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_steps dims)] => let P := constr:(c_steps dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_vec dims)] => let P := constr:(c_vec dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_hidden dims / 4)] => let P := constr:(c_h4 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_d dims _] => let P := constr:(b_d dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_jb dims _] => let P := constr:(b_jb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_j0 dims _] => let P := constr:(b_j0 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tmg dims _] => let P := constr:(b_tmg dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_lr dims _] => let P := constr:(b_lr dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_q dims _] => let P := constr:(b_q dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tdg dims _] => let P := constr:(b_tdg dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_b0 dims _] => let P := constr:(b_b0 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_lrg dims _] => let P := constr:(b_lrg dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_lru dims _] => let P := constr:(b_lru dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_rowg dims _] => let P := constr:(b_rowg dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_row1 dims _ _] => let P := constr:(b_row1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_row dims _ _] => let P := constr:(b_row dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_dghh dims _] => let P := constr:(b_dghh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_rowh dims _ _] => let P := constr:(b_rowh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_wb1 dims _ _] => let P := constr:(b_wb1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_qks dims _] => let P := constr:(b_qks dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_wbase dims _ _] => let P := constr:(b_wbase dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_ab dims _] => let P := constr:(b_ab dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tdb dims _] => let P := constr:(b_tdb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_au dims _] => let P := constr:(b_au dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_ag dims _] => let P := constr:(b_ag dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_aj dims _ _] => let P := constr:(b_aj dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_dgh dims _] => let P := constr:(b_dgh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_agh dims _] => let P := constr:(b_agh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bh1 dims _ _] => let P := constr:(b_bh1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bidx dims _ _] => let P := constr:(b_bidx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_abgx dims _] => let P := constr:(b_abgx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_gxc1 dims _ _] => let P := constr:(b_gxc1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_gxpart dims _ _] => let P := constr:(b_gxpart dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_agu dims _] => let P := constr:(b_agu dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_agua dims _] => let P := constr:(b_agua dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_pbb dims _] => let P := constr:(b_pbb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_pbab dims _] => let P := constr:(b_pbab dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_pbase dims _] => let P := constr:(b_pbase dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bb dims _] => let P := constr:(b_bb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bu dims _] => let P := constr:(b_bu dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bj dims _ _] => let P := constr:(b_bj dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bub dims _] => let P := constr:(b_bub dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_abase dims _] => let P := constr:(b_abase dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_db dims _] => let P := constr:(b_db dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_dbbb dims _ _] => let P := constr:(b_dbbb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_ch dims _ _] => let P := constr:(b_ch dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_cidx dims _ _] => let P := constr:(b_cidx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bbob dims _] => let P := constr:(b_bbob dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_dh dims _] => let P := constr:(b_dh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_oc1 dims _ _] => let P := constr:(b_oc1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_ocol dims _ _] => let P := constr:(b_ocol dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bbgx dims _] => let P := constr:(b_bbgx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bg1 dims _ _] => let P := constr:(b_bg1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bg2 dims _ _] => let P := constr:(b_bg2 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bgxpart dims _ _] => let P := constr:(b_bgxpart dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bbsp dims _] => let P := constr:(b_bbsp dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bjks dims _ _] => let P := constr:(b_bjks dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bjp dims _ _] => let P := constr:(b_bjp dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bjm dims _ _] => let P := constr:(b_bjm dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_hp1 dims _ _] => let P := constr:(b_hp1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_hpidx dims _ _] => let P := constr:(b_hpidx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_qp dims _] => let P := constr:(b_qp dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_lrb dims _] => let P := constr:(b_lrb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_ph G] => let P := constr:(sb_ph dims G HG) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tsub dims G] => let P := constr:(sb_tsub dims G HG) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_t dims _ G] => let P := constr:(sb_t dims blk G HG) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tnext dims _ G] => let P := constr:(sb_tnext dims blk G HG) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tprev dims _ G] => let P := constr:(sb_tprev dims blk G) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tp dims _ G] => let P := constr:(sb_tp dims Ok tid blk G Tid Blk HG) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [s_orow dims _ G] => let P := constr:(sb_orow dims blk G) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_trow dims _ G] => let P := constr:(sb_trow dims Ok tid blk G Tid Blk HG) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_gxrow dims _ G] => let P := constr:(sb_gxrow dims Ok tid blk G Tid Blk HG) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bgxpart dims _ _] => let P := constr:(b_bgxpart dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_gidx dims _ _ G] => let P := constr:(sb_gidx dims Ok tid blk G Tid Blk HG) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  end.
Ltac bnd := rewrite ?modulus_value; caps_goal; pose proof (c_hu dims Ok tid blk Tid Blk); pose proof (c_threads dims Ok tid blk Tid Blk);
  pose proof (c_hidden dims Ok tid blk Tid Blk); pose proof (c_units dims Ok tid blk Tid Blk); pose proof (c_batch dims Ok tid blk Tid Blk);
  pose proof (c_ks dims Ok tid blk Tid Blk); pose proof (c_br dims Ok tid blk Tid Blk); pose proof (c_steps dims Ok tid blk Tid Blk);
  first [lia|nia|unfold z in *; lia].

Ltac vsimpl := unfold_names; unfold r_hidx, r_hval, r_acc; cbn [Nat.eqb];
  repeat first [rewrite seg_lane_eq by lia|rewrite seg_lane_pro by lia|rewrite seg_row_eq by lia|rewrite seg_kid_seg by lia
    |rewrite seg_kid_pro by lia|rewrite seg_kc|rewrite seg_fam_pro by lia];
  cbn [seg_single seg_lane seg_row single_value const_value fam_value round_value lane_value].
Ltac inlist := first [left; reflexivity|right; inlist].
Ltac inid := match goal with
  | |- In ?x (?l ++ [?y]) => apply in_or_app; first [right; left; reflexivity|left; inid]
  | |- In ?x (?l ++ ?m) => apply in_or_app; first [left; inid|right; inid]
  | |- In ?x (_ :: _) => first [left; reflexivity|right; inid]
  | |- In ?x ?ids => first
      [ match goal with Ext : forall _, In _ _ -> In _ ids |- _ => apply Ext; inlist end
      | match goal with ExtF : forall _, (_ < _)%nat -> In _ ids |- _ => apply ExtF; lia end
      | match goal with ExtL : forall _, (_ < 4)%nat -> In _ ids /\ In _ ids |- _ =>
          first [eapply proj1; apply ExtL; lia|eapply proj2; apply ExtL; lia] end ]
  end.
Ltac notin_hyp Hin :=
  match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]; notin_hyp Hin
  | In _ [] => destruct Hin
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in
      apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; apply in_seq in Hy; cbn beta in Hin; notin_hyp Hin
  | In _ (map _ _) => let x := fresh "x" in let Ex := fresh "Ex" in let Hx := fresh "Hx" in
      apply in_map_iff in Hin; destruct Hin as [x [Ex Hx]]; try apply in_seq in Hx; unfold_ids_in Ex; lia
  | In _ (_ :: _) => destruct Hin as [Hin|Hin]; [unfold_ids_in Hin; lia|notin_hyp Hin]
  | In ?r ?ids => first
      [ match goal with Out : forall _ _, (_ < 128)%nat -> _ -> ~ In _ ids |- _ =>
          unfold_ids_in Hin; revert Hin; apply Out; [lia|unfold seg1_out, cls_time, cls_gx, cls_carry, cls_round; lia] end
      | match goal with Args : forall _, In _ ids -> _ |- _ =>
          apply Args in Hin; unfold_ids_in Hin; lia end ]
  end.
Ltac notin := let Hin := fresh "Hin" in intro Hin; notin_hyp Hin.
Ltac out_ext := let t := fresh "t" in let n := fresh "n" in let Lt := fresh "Lt" in let C := fresh "C" in
  intros t n Lt C; unfold seg1_out, cls_time, cls_gx, cls_carry, cls_round in C; unfold time_ids, hv_ids; notin.
Ltac args_hyp Hx :=
  match type of Hx with
  | In _ (_ ++ _) => apply in_app_or in Hx; destruct Hx as [Hx|Hx]; args_hyp Hx
  | In _ [] => destruct Hx
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_flat_map in Hx; destruct Hx as [y [Hy Hx]]; args_hyp Hx
  | In _ (map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_map_iff in Hx; destruct Hx as [y [<- Hy]];
      unfold_names; unfold kid, kc, fam, lane; lia
  | In _ (_ :: _) => destruct Hx as [<-|Hx]; [unfold_names; unfold kid, kc, fam, lane; lia|args_hyp Hx]
  | In _ _ => match goal with Args : forall _, In _ _ -> _ |- _ => apply Args in Hx; exact Hx end
  end.
Ltac args_ext := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; unfold time_ids, hv_ids in Hx; args_hyp Hx.
Ltac fresh0 := first [apply kid_fresh|apply kc_fresh|apply fam_fresh; [|lia]]; exact Fresh0.
Ltac evalb := match goal with
  | |- eval_scalar _ (index_binary Add) _ = _ => apply eval_index_add; bnd
  | |- eval_scalar _ (index_binary Mul) _ = _ => first [apply eval_index_multiply; bnd|apply eval_index_mul_wrap; bnd]
  | |- eval_scalar _ (index_binary DivU) _ = _ => apply eval_index_divu; bnd
  | |- eval_scalar _ (index_binary RemU) _ = _ => apply eval_index_remu; bnd
  | |- eval_scalar _ (index_binary Sub) _ = _ =>
      rewrite eval_index_sub_wrap by bnd; first [rewrite (Z.mod_small (_ - _) (2^64)) by bnd|idtac]; reflexivity
  end.
Ltac one_step := match goal with
  | |- code_run _ _ _ _ _ [ScalarInstruction _ (index_constant _) []] _ _ _ _ _ =>
      eapply run_index_const; [exact checked|bnd|vsimpl; reflexivity|notin|fresh0]
  | |- code_run _ _ _ _ _ [ScalarInstruction _ (index_binary _) [_; _]] _ _ _ _ _ =>
      eapply run_index_bin; [exact checked|inid|inid|vsimpl; reflexivity|vsimpl; reflexivity|evalb|vsimpl; reflexivity|notin|fresh0]
  | |- code_run _ _ _ _ _ [ScalarInstruction _ (index_compare _) [_; _]] _ _ _ _ _ =>
      eapply run_index_cmp; [exact checked|inid|inid|vsimpl; reflexivity|vsimpl; reflexivity|bnd|bnd|vsimpl; reflexivity|notin|fresh0]
  | |- code_run _ _ _ _ _ [ScalarInstruction _ index_select [_; _; _]] _ _ _ _ _ =>
      eapply run_index_select; [exact checked|inid|inid|inid|vsimpl; reflexivity|vsimpl; reflexivity|vsimpl; reflexivity
        |bnd|bnd|vsimpl; reflexivity|notin|fresh0]
  end.
Ltac chain := unfold i_const, i_bin, i_cmp; repeat (eapply run_cons_snoc; [one_step|]);
  match goal with |- code_run _ _ _ _ _ (?i :: _) _ _ _ _ _ => idtac "STUCK" i; fail 1 | _ => apply run_nil_end end.

Section Time.
Variables (expected : region_exit) (types : list runtime_type).
Lemma run_time : forall ids M,
  (forall x, In x [id_phase; id_zero; id_tm1; id_one; id_dflag] -> In x ids) ->
  (forall t n, (t < 128)%nat -> cls_time t n -> ~ In (t + 128 * n)%nat ids) ->
  exists steps, run expected types (s_time dims) (E ids) M steps (E (ids ++ results_of (s_time dims))) M /\ run_events steps = [].
Proof.
  intros ids M Ext Out; unfold s_time, i_opc; cbn [results_of flat_map instr_results app i_const i_bin i_cmp].
  eexists; split; [chain|reflexivity].
Qed.
End Time.

(** *** The views of sub-phase 1 in the frozen memory [M] *)
Variable M : byte_memory.
Variables (dgx dc0 dcn dh0 dout dhs : memref_descriptor) (egx ec0 ecn eh0 eout ehs : Z).
Variables (domgx domc0 domcn domh0 domout domhs : memory_domain) (basegx basec0 basecn baseh0 baseout basehs : Z).
Variables (bytesGX bytesC0 bytesCN bytesH0 bytesOUT : Z -> list Z).
Hypothesis ViewGX : env0 id_gx = Some (FloatingMemrefBinding Binary32 dgx).
Hypothesis ReadyGX : view_at Index64 cfg owner ReadAccess M dgx egx domgx basegx.
Hypothesis WordGX : forall pos, 0 <= pos < egx -> word_at M (view_allocation dgx) pos (bytesGX pos).
Hypothesis LdGX : forall pos, ld 0%nat id_gx pos = flat_load_binding Index64 cfg (bytesGX pos).
Hypothesis RangeBGX : v_pb dims tid=true -> 0<=s_bgidx dims tid blk G<egx.
Hypothesis RangeGX : v_pa dims tid = true -> 0 <= v_gidx dims tid blk G < egx.
Hypothesis ViewC0 : env0 id_c0 = Some (FloatingMemrefBinding Binary32 dc0).
Hypothesis ReadyC0 : view_at Index64 cfg owner ReadAccess M dc0 ec0 domc0 basec0.
Hypothesis WordC0 : forall pos, 0 <= pos < ec0 -> word_at M (view_allocation dc0) pos (bytesC0 pos).
Hypothesis LdC0 : forall pos, ld 0%nat id_c0 pos = flat_load_binding Index64 cfg (bytesC0 pos).
Hypothesis RangeC0 : v_pb dims tid = true -> v_first G = true -> 0 <= v_cidx dims tid blk < ec0.
Hypothesis ViewCN : env0 id_cn = Some (FloatingMemrefBinding Binary32 dcn).
Hypothesis ReadyCN : view_at Index64 cfg owner ReadAccess M dcn ecn domcn basecn.
Hypothesis WordCN : v_pb dims tid = true -> v_first G = false ->
  word_at M (view_allocation dcn) (v_cidx dims tid blk) (bytesCN (v_cidx dims tid blk)).
Hypothesis LdCN : forall pos, ld 0%nat id_cn pos = flat_load_binding Index64 cfg (bytesCN pos).
Hypothesis RangeCN : v_pb dims tid = true -> v_first G = false -> 0 <= v_cidx dims tid blk < ecn.
Hypothesis ViewH0 : env0 id_h0 = Some (FloatingMemrefBinding Binary32 dh0).
Hypothesis ReadyH0 : view_at Index64 cfg owner ReadAccess M dh0 eh0 domh0 baseh0.
Hypothesis WordH0 : forall pos, 0 <= pos < eh0 -> word_at M (view_allocation dh0) pos (bytesH0 pos).
Hypothesis LdH0 : forall pos, ld 0%nat id_h0 pos = flat_load_binding Index64 cfg (bytesH0 pos).
Hypothesis RangeH0 : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> v_ok dims tid r = true -> v_first G = true ->
  0 <= v_h0i dims tid blk r l < eh0.
Hypothesis ViewOUT : env0 id_out = Some (FloatingMemrefBinding Binary32 dout).
Hypothesis ReadyOUT : view_at Index64 cfg owner ReadAccess M dout eout domout baseout.
Hypothesis WordOUT : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> v_ok dims tid r = true -> v_first G = false ->
  word_at M (view_allocation dout) (v_oi dims tid blk G r l) (bytesOUT (v_oi dims tid blk G r l)).
Hypothesis LdOUT : forall pos, ld 0%nat id_out pos = flat_load_binding Index64 cfg (bytesOUT pos).
Hypothesis RangeOUT : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> v_ok dims tid r = true -> v_first G = false ->
  0 <= v_oi dims tid blk G r l < eout.
Hypothesis ViewHS : env0 id_hs = Some (FloatingMemrefBinding Binary32 dhs).
Hypothesis ReadyHS : view_at Index64 cfg owner WriteAccess M dhs ehs domhs basehs.
Hypothesis RangeHS : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> v_ok dims tid r = true -> 0 <= v_hsi dims tid r l < ehs.

(** *** The events of sub-phase 1 *)
Definition read_event (d : memref_descriptor) (dom : memory_domain) (base : Z) (bytes : Z -> list Z) (pos : Z) :=
  word_event owner ReadAccess (view_allocation d) dom base pos (flat_load_value Index64 cfg (bytes pos)) (bytes pos).
Definition hs_event (pos raw : Z) :=
  word_event owner WriteAccess (view_allocation dhs) domhs basehs pos (Bits (Integer W32) raw) (flat_store_bytes cfg raw).
Definition gx_events := if v_pa dims tid then [read_event dgx domgx basegx bytesGX (v_gidx dims tid blk G)] else [].
Definition bgx_events := if v_pb dims tid then [read_event dgx domgx basegx bytesGX (s_bgidx dims tid blk G)] else [].
Definition c_events := if v_pb dims tid then
  (if v_first G then [read_event dc0 domc0 basec0 bytesC0 (v_cidx dims tid blk)]
   else [read_event dcn domcn basecn bytesCN (v_cidx dims tid blk)]) else [].
Definition load_events (r : nat) := if v_ok dims tid r then
  (if v_first G then map (fun l => read_event dh0 domh0 baseh0 bytesH0 (v_h0i dims tid blk r l)) lane_list
   else map (fun l => read_event dout domout baseout bytesOUT (v_oi dims tid blk G r l)) lane_list) else [].
Definition store_events (r : nat) := if v_ok dims tid r then
  map (fun l => hs_event (v_hsi dims tid r l) (bword (s_hv dims tid blk G ld r l))) lane_list else [].
Definition seg1_events := gx_events ++ c_events ++ flat_map load_events (round_list dims) ++
  flat_map store_events (round_list dims).

Definition gru_seg1_events := gx_events ++ bgx_events ++ flat_map load_events (round_list dims) ++ flat_map store_events (round_list dims).

Lemma lv_word : forall r l, word_like cfg (s_lv dims tid blk G ld r l).
Proof. clear RangeC0 WordCN RangeCN RangeBGX. intros r l; unfold s_lv; left; destruct (v_first G); [rewrite LdH0|rewrite LdOUT]; eexists; reflexivity. Qed.
Lemma hv_word : forall r l, word_like cfg (s_hv dims tid blk G ld r l).
Proof. clear RangeC0 WordCN RangeCN RangeBGX. intros r l; unfold s_hv; destruct (v_ok dims tid r); [apply lv_word|right; reflexivity]. Qed.
Lemma word_typed : forall b, word_like cfg b -> exists w, floating_raw_validb Binary32 w = true /\ b = wordb w.
Proof. clear RangeC0 WordCN RangeCN RangeBGX.
  intros b Like; destruct (word_like_bword cfg b Like) as [E1 [_ Valid]]; exists (bword b); split; [|exact E1].
  apply floating_raw_validb_spec; exact Valid.
Qed.
Lemma fzero_typed : exists w, floating_raw_validb Binary32 w = true /\ fzero = wordb w.
Proof. clear RangeC0 WordCN RangeCN RangeBGX. exists 0; split; reflexivity. Qed.

Ltac fresh_all := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
  repeat (destruct Hx as [<-|Hx]; [split; [notin|fresh0]|]); destruct Hx.
Ltac nodup_ids := repeat constructor; let Hd := fresh "Hd" in intro Hd;
  repeat (destruct Hd as [Hd|Hd]; [unfold_ids_in Hd; lia|]); exact Hd.

Section Gx.
Variables (expected : region_exit) (types : list runtime_type).
Lemma run_gx : forall ids,
  (forall x, In x [id_pa; id_gxrow; id_gxpart; id_fzero] -> In x ids) ->
  (forall t n, (t < 128)%nat -> cls_gx t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs)%nat) ->
  exists steps, run expected types [s_gx] (E ids) M steps (E (ids ++ [id_agx])) M /\ run_events steps = gx_events.
Proof. clear RangeC0 WordCN RangeCN RangeBGX.
  intros ids Ext Out Args.
  assert (Typed : runtime_arguments_check Index64 [f32] (map V [id_agx]) = true).
  { apply (words_typed V [id_agx]); intros x [<-|[]]; vsimpl; unfold s_agx, s_gld; destruct (v_pa dims tid);
      [rewrite LdGX; apply load_binding_word|exact fzero_typed]. }
  unfold s_gx, guarded_load; cbn [app]; destruct (v_pa dims tid) eqn:Pa.
  - pose proof (RangeGX eq_refl) as Pos.
    eexists; split.
    + eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite Pa; reflexivity| | |exact Typed
        |nodup_ids|fresh_all].
      * apply block_yield_run; eapply run_cons_snoc; [unfold i_bin; one_step|].
        eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyGX|exact Pos|notin|exact ViewGX
          |inid|vsimpl; reflexivity|apply WordGX; exact Pos|vsimpl; unfold s_gld; apply LdGX|notin|fresh0]|apply run_nil_end].
      * rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_agx; rewrite Pa; reflexivity|].
        intros x [<-|[]]; inid.
    + cbn [run_events flat_map observation_list app]; unfold gx_events; rewrite Pa; reflexivity.
  - exists [None; None]; split; [|unfold gx_events; rewrite Pa; reflexivity].
    eapply run_choice with (fc := false) (steps := []); [exact checked|inid|vsimpl; rewrite Pa; reflexivity|apply segment_refl
      | |exact Typed|nodup_ids|fresh_all].
    rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_agx; rewrite Pa; reflexivity|].
    intros x [<-|[]]; inid.
Qed.
End Gx.

Hypothesis Gru:rd_lstm dims=false.
Section GruCarry.
Variables (expected : region_exit) (types : list runtime_type).
Lemma run_gru_carry : forall ids,
  (forall x, In x [id_pb; id_gxrow; id_bgxpart; id_fzero] -> In x ids) ->
  (forall t n, (t < 128)%nat -> cls_carry t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs)%nat) ->
  exists steps, run expected types [s_carry dims] (E ids) M steps (E (ids ++ [id_bgx])) M /\ run_events steps = bgx_events.
Proof. clear RangeC0 WordCN RangeCN RangeGX.
  intros ids Ext Out Args.
  assert (Typed : runtime_arguments_check Index64 [f32] (map V [id_bgx]) = true).
  { apply (words_typed V [id_bgx]); intros x [<-|[]]; vsimpl; unfold s_bgx, s_bgld; destruct (v_pb dims tid);
      [rewrite LdGX; apply load_binding_word|exact fzero_typed]. }
  unfold s_carry;rewrite Gru;unfold guarded_load; cbn [app]; destruct (v_pb dims tid) eqn:Pa.
  - pose proof (RangeBGX eq_refl) as Pos.
    eexists; split.
    + eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite Pa; reflexivity| | |exact Typed
        |nodup_ids|fresh_all].
      * apply block_yield_run; eapply run_cons_snoc; [unfold i_bin; one_step|].
        eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyGX|exact Pos|notin|exact ViewGX
          |inid|vsimpl; reflexivity|apply WordGX; exact Pos|vsimpl; unfold s_bgld; apply LdGX|notin|fresh0]|apply run_nil_end].
      * rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_bgx; rewrite Pa; reflexivity|].
        intros x [<-|[]]; inid.
    + cbn [run_events flat_map observation_list app]; unfold bgx_events; rewrite Pa; reflexivity.
  - exists [None; None]; split; [|unfold bgx_events; rewrite Pa; reflexivity].
    eapply run_choice with (fc := false) (steps := []); [exact checked|inid|vsimpl; rewrite Pa; reflexivity|apply segment_refl
      | |exact Typed|nodup_ids|fresh_all].
    rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_bgx; rewrite Pa; reflexivity|].
    intros x [<-|[]]; inid.
Qed.
End GruCarry.

Hypothesis Lstm : rd_lstm dims=true.
Section Carry.
Variables (expected : region_exit) (types : list runtime_type).
Lemma run_carry : forall ids,
  (forall x, In x [id_pb; id_first; id_cidx; id_fzero] -> In x ids) ->
  (forall t n, (t < 128)%nat -> cls_carry t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs)%nat) ->
  exists steps, run expected types [s_carry dims] (E ids) M steps (E (ids ++ [id_cold])) M /\ run_events steps = c_events.
Proof. clear RangeBGX.
  intros ids Ext Out Args.
  assert (Typed : runtime_arguments_check Index64 [f32] (map V [id_cold]) = true).
  { apply (words_typed V [id_cold]); intros x [<-|[]]; vsimpl; unfold s_cold, s_cld; destruct (v_pb dims tid);
      [destruct (v_first G); [rewrite LdC0|rewrite LdCN]; apply load_binding_word|exact fzero_typed]. }
  assert (Typed2 : runtime_arguments_check Index64 [f32] (map V [id_cin]) = true).
  { apply (words_typed V [id_cin]); intros x [<-|[]]; vsimpl; unfold s_cld;
      destruct (v_first G); [rewrite LdC0|rewrite LdCN]; apply load_binding_word. }
  unfold s_carry; rewrite Lstm; destruct (v_pb dims tid) eqn:Pb.
  - destruct (v_first G) eqn:First.
    + pose proof (RangeC0 eq_refl eq_refl) as Pos.
      eexists; split.
      * eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite Pb; reflexivity| | |exact Typed
          |nodup_ids|fresh_all].
        -- apply block_yield_run.
           eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite First; reflexivity| | |exact Typed2
             |nodup_ids|fresh_all].
           ++ apply block_yield_run; eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyC0|exact Pos|notin
                |exact ViewC0|inid|vsimpl; reflexivity|apply WordC0; exact Pos|vsimpl; unfold s_cld; rewrite First; apply LdC0
                |notin|fresh0]|apply run_nil_end].
           ++ rewrite lookup_bindings_senv; [cbn [map]; vsimpl; reflexivity|intros x [<-|[]]; inid].
        -- rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_cold; rewrite Pb; reflexivity|intros x [<-|[]]; inid].
      * cbn [run_events flat_map observation_list app]; unfold c_events; rewrite Pb, First; reflexivity.
    + pose proof (RangeCN eq_refl eq_refl) as Pos.
      eexists; split.
      * eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite Pb; reflexivity| | |exact Typed
          |nodup_ids|fresh_all].
        -- apply block_yield_run.
           eapply run_choice with (fc := false); [exact checked|inid|vsimpl; rewrite First; reflexivity| | |exact Typed2
             |nodup_ids|fresh_all].
           ++ apply block_yield_run; eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyCN|exact Pos|notin
                |exact ViewCN|inid|vsimpl; reflexivity|exact (WordCN eq_refl eq_refl)|vsimpl; unfold s_cld; rewrite First; apply LdCN
                |notin|fresh0]|apply run_nil_end].
           ++ rewrite lookup_bindings_senv; [cbn [map]; vsimpl; reflexivity|intros x [<-|[]]; inid].
        -- rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_cold; rewrite Pb; reflexivity|intros x [<-|[]]; inid].
      * cbn [run_events flat_map observation_list app]; unfold c_events; rewrite Pb, First; reflexivity.
  - exists [None; None]; split; [|unfold c_events; rewrite Pb; reflexivity].
    eapply run_choice with (fc := false) (steps := []); [exact checked|inid|vsimpl; rewrite Pb; reflexivity|apply segment_refl
      | |exact Typed|nodup_ids|fresh_all].
    rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_cold; rewrite Pb; reflexivity|intros x [<-|[]]; inid].
Qed.
End Carry.

Section Rounds.
Variables (expected : region_exit) (types : list runtime_type).
Lemma run_round_load : forall r ids, (r < r_rounds dims)%nat ->
  (forall x, In x [id_first; id_orow; id_fzero; id_ok r] -> In x ids) ->
  (forall l, (l < 4)%nat -> In (id_h0i r l) ids /\ In (id_ori r l) ids) ->
  (forall t n, (t < 128)%nat -> cls_round t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs)%nat) ->
  exists steps, run expected types [s_round_load r] (E (ids ++ hv_ids r)) M steps (E ((ids ++ hv_ids r) ++ map (id_hv r) lane_list)) M /\
    run_events steps = load_events r.
Proof. clear RangeC0 WordCN RangeCN RangeBGX.
  intros r ids Hr Ext ExtL Out Args; unfold hv_ids.
  assert (Zr : 0 <= z (r * rd_threads dims) < 2^25) by (eapply rounds_cap; try eassumption; lia).
  assert (Typed : runtime_arguments_check Index64 [f32; f32; f32; f32] (map V [id_hv r 0; id_hv r 1; id_hv r 2; id_hv r 3]) = true).
  { apply (words_typed V [id_hv r 0; id_hv r 1; id_hv r 2; id_hv r 3]); intros x Hx;
      repeat (destruct Hx as [<-|Hx]; [vsimpl; apply word_typed; apply hv_word|]); destruct Hx. }
  assert (Typed2 : runtime_arguments_check Index64 [f32; f32; f32; f32] (map V [id_iv r 0; id_iv r 1; id_iv r 2; id_iv r 3]) = true).
  { apply (words_typed V [id_iv r 0; id_iv r 1; id_iv r 2; id_iv r 3]); intros x Hx;
      repeat (destruct Hx as [<-|Hx]; [vsimpl; apply word_typed; apply lv_word|]); destruct Hx. }
  unfold s_round_load, lane_list; cbn [map seq].
  destruct (v_ok dims tid r) eqn:Okr.
  - destruct (v_first G) eqn:First.
    + eexists; split.
      * eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite Okr; reflexivity| | |exact Typed
          |nodup_ids|fresh_all].
        -- apply block_yield_run.
           eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite First; reflexivity| | |exact Typed2
             |nodup_ids|fresh_all].
           ++ apply block_yield_run.
              eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyH0
                |apply (RangeH0 r 0 Hr ltac:(lia) Okr eq_refl)|notin|exact ViewH0|inid|vsimpl; reflexivity
                |apply WordH0; apply (RangeH0 r 0 Hr ltac:(lia) Okr eq_refl)|vsimpl; unfold s_lv; rewrite First; apply LdH0
                |notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyH0
                |apply (RangeH0 r 1 Hr ltac:(lia) Okr eq_refl)|notin|exact ViewH0|inid|vsimpl; reflexivity
                |apply WordH0; apply (RangeH0 r 1 Hr ltac:(lia) Okr eq_refl)|vsimpl; unfold s_lv; rewrite First; apply LdH0
                |notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyH0
                |apply (RangeH0 r 2 Hr ltac:(lia) Okr eq_refl)|notin|exact ViewH0|inid|vsimpl; reflexivity
                |apply WordH0; apply (RangeH0 r 2 Hr ltac:(lia) Okr eq_refl)|vsimpl; unfold s_lv; rewrite First; apply LdH0
                |notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyH0
                |apply (RangeH0 r 3 Hr ltac:(lia) Okr eq_refl)|notin|exact ViewH0|inid|vsimpl; reflexivity
                |apply WordH0; apply (RangeH0 r 3 Hr ltac:(lia) Okr eq_refl)|vsimpl; unfold s_lv; rewrite First; apply LdH0
                |notin|fresh0]|].
              apply run_nil_end.
           ++ rewrite lookup_bindings_senv; [cbn [map]; vsimpl; reflexivity|intros x Hx; repeat (destruct Hx as [<-|Hx]; [inid|]); destruct Hx].
        -- rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_hv; rewrite Okr; reflexivity
             |intros x Hx; repeat (destruct Hx as [<-|Hx]; [inid|]); destruct Hx].
      * cbn [run_events flat_map observation_list app]; unfold load_events, lane_list; rewrite Okr, First; reflexivity.
    + destruct (sb_orow_later dims Ok tid blk G Tid Blk HG First) as [Orow Rorow].
      pose proof (f_ori dims Ok tid blk Tid Blk r Zr 0 ltac:(lia)); pose proof (f_ori dims Ok tid blk Tid Blk r Zr 1 ltac:(lia));
      pose proof (f_ori dims Ok tid blk Tid Blk r Zr 2 ltac:(lia)); pose proof (f_ori dims Ok tid blk Tid Blk r Zr 3 ltac:(lia)).
      eexists; split.
      * eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite Okr; reflexivity| | |exact Typed
          |nodup_ids|fresh_all].
        -- apply block_yield_run.
           eapply run_choice with (fc := false); [exact checked|inid|vsimpl; rewrite First; reflexivity| | |exact Typed2
             |nodup_ids|fresh_all].
           ++ apply block_yield_run; cbn [flat_map app]; unfold i_bin.
              eapply run_cons_snoc; [eapply run_index_bin; [exact checked|inid|inid|vsimpl; reflexivity|vsimpl; reflexivity
                  |rewrite Orow; apply eval_index_add; rewrite ?modulus_value; unfold v_orow in *; lia|vsimpl; reflexivity|notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyOUT
                |apply (RangeOUT r 0 Hr ltac:(lia) Okr eq_refl)|notin|exact ViewOUT|inid|vsimpl; reflexivity
                |apply (WordOUT r 0 Hr ltac:(lia) Okr eq_refl)|vsimpl; unfold s_lv; rewrite First; apply LdOUT
                |notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_index_bin; [exact checked|inid|inid|vsimpl; reflexivity|vsimpl; reflexivity
                  |rewrite Orow; apply eval_index_add; rewrite ?modulus_value; unfold v_orow in *; lia|vsimpl; reflexivity|notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyOUT
                |apply (RangeOUT r 1 Hr ltac:(lia) Okr eq_refl)|notin|exact ViewOUT|inid|vsimpl; reflexivity
                |apply (WordOUT r 1 Hr ltac:(lia) Okr eq_refl)|vsimpl; unfold s_lv; rewrite First; apply LdOUT
                |notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_index_bin; [exact checked|inid|inid|vsimpl; reflexivity|vsimpl; reflexivity
                  |rewrite Orow; apply eval_index_add; rewrite ?modulus_value; unfold v_orow in *; lia|vsimpl; reflexivity|notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyOUT
                |apply (RangeOUT r 2 Hr ltac:(lia) Okr eq_refl)|notin|exact ViewOUT|inid|vsimpl; reflexivity
                |apply (WordOUT r 2 Hr ltac:(lia) Okr eq_refl)|vsimpl; unfold s_lv; rewrite First; apply LdOUT
                |notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_index_bin; [exact checked|inid|inid|vsimpl; reflexivity|vsimpl; reflexivity
                  |rewrite Orow; apply eval_index_add; rewrite ?modulus_value; unfold v_orow in *; lia|vsimpl; reflexivity|notin|fresh0]|].
              eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyOUT
                |apply (RangeOUT r 3 Hr ltac:(lia) Okr eq_refl)|notin|exact ViewOUT|inid|vsimpl; reflexivity
                |apply (WordOUT r 3 Hr ltac:(lia) Okr eq_refl)|vsimpl; unfold s_lv; rewrite First; apply LdOUT
                |notin|fresh0]|].
              apply run_nil_end.
           ++ rewrite lookup_bindings_senv; [cbn [map]; vsimpl; reflexivity|intros x Hx; repeat (destruct Hx as [<-|Hx]; [inid|]); destruct Hx].
        -- rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_hv; rewrite Okr; reflexivity
             |intros x Hx; repeat (destruct Hx as [<-|Hx]; [inid|]); destruct Hx].
      * cbn [run_events flat_map observation_list app]; unfold load_events, lane_list; rewrite Okr, First; reflexivity.
  - exists [None; None]; split; [|unfold load_events; rewrite Okr; reflexivity].
    eapply run_choice with (fc := false) (steps := []); [exact checked|inid|vsimpl; rewrite Okr; reflexivity|apply segment_refl
      | |exact Typed|nodup_ids|fresh_all].
    rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold s_hv; rewrite Okr; reflexivity
      |intros x Hx; repeat (destruct Hx as [<-|Hx]; [inid|]); destruct Hx].
Qed.

Lemma run_round_loads : forall ids,
  (forall x, In x [id_first; id_orow; id_fzero] -> In x ids) ->
  (forall r, (r < r_rounds dims)%nat -> In (id_ok r) ids) ->
  (forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> In (id_h0i r l) ids /\ In (id_ori r l) ids) ->
  (forall t n, (t < 128)%nat -> cls_round t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs)%nat) ->
  exists steps, run expected types (map s_round_load (round_list dims)) (E ids) M steps (E (ids ++ hv_ids (r_rounds dims))) M /\
    run_events steps = flat_map load_events (round_list dims).
Proof. clear RangeC0 WordCN RangeCN RangeBGX.
  intros ids Ext ExtOk ExtL Out Args; rewrite map_as_flat_map; unfold round_list, hv_ids.
  apply (run_flat_seq_ev V Index64 cfg context expected types env0 (fun r => [s_round_load r]) (fun r => map (id_hv r) lane_list)
    load_events 0 (r_rounds dims) ids M).
  intros r Hr; rewrite Nat.sub_0_r; apply run_round_load; [lia| |intros l Hl; apply ExtL; lia|exact Out|exact Args].
  intros x Hx; destruct Hx as [<-|[<-|[<-|[<-|[]]]]]; [apply Ext; inlist|apply Ext; inlist|apply Ext; inlist|apply ExtOk; lia].
Qed.

Lemma run_round_store : forall r ids m, (r < r_rounds dims)%nat ->
  (forall x, In x [id_ok r] -> In x ids) -> (forall l, (l < 4)%nat -> In (id_hsi r l) ids /\ In (id_hv r l) ids) ->
  ~ In id_hs ids -> view_at Index64 cfg owner WriteAccess m dhs ehs domhs basehs ->
  exists steps, run expected types [s_round_store r] (E ids) m steps (E ids) (apply_writes m (store_events r)) /\
    run_events steps = store_events r.
Proof. clear RangeC0 WordCN RangeCN RangeBGX.
  intros r ids m Hr Ext ExtL HsOut Ready; unfold s_round_store, store_events, lane_list.
  destruct (v_ok dims tid r) eqn:Okr; cbn [map seq].
  - eexists; split.
    + eapply run_guarded with (fc := true); [exact checked|inid|vsimpl; rewrite Okr; reflexivity| |discriminate].
      intros _.
      eapply run_cons_same; [eapply run_word_store_ev; [exact checked|repeat apply apply_writes_view; exact Ready
        |apply (RangeHS r 0 Hr ltac:(lia) Okr)|exact (proj1 (proj2 (word_like_bword cfg _ (hv_word r 0))))|exact HsOut|exact ViewHS
        |inid|vsimpl; reflexivity|inid|vsimpl; exact (proj1 (word_like_bword cfg _ (hv_word r 0)))]|].
      eapply run_cons_same; [eapply run_word_store_ev; [exact checked|repeat apply apply_writes_view; exact Ready
        |apply (RangeHS r 1 Hr ltac:(lia) Okr)|exact (proj1 (proj2 (word_like_bword cfg _ (hv_word r 1))))|exact HsOut|exact ViewHS
        |inid|vsimpl; reflexivity|inid|vsimpl; exact (proj1 (word_like_bword cfg _ (hv_word r 1)))]|].
      eapply run_cons_same; [eapply run_word_store_ev; [exact checked|repeat apply apply_writes_view; exact Ready
        |apply (RangeHS r 2 Hr ltac:(lia) Okr)|exact (proj1 (proj2 (word_like_bword cfg _ (hv_word r 2))))|exact HsOut|exact ViewHS
        |inid|vsimpl; reflexivity|inid|vsimpl; exact (proj1 (word_like_bword cfg _ (hv_word r 2)))]|].
      eapply run_cons_same; [eapply run_word_store_ev; [exact checked|repeat apply apply_writes_view; exact Ready
        |apply (RangeHS r 3 Hr ltac:(lia) Okr)|exact (proj1 (proj2 (word_like_bword cfg _ (hv_word r 3))))|exact HsOut|exact ViewHS
        |inid|vsimpl; reflexivity|inid|vsimpl; exact (proj1 (word_like_bword cfg _ (hv_word r 3)))]|].
      apply run_nil_end.
    + cbn [run_events flat_map observation_list app]; reflexivity.
  - exists [None; None]; split; [|reflexivity]; cbn [apply_writes fold_left].
    eapply run_guarded with (fc := false) (steps := []) (local := E ids); [exact checked|inid|vsimpl; rewrite Okr; reflexivity|discriminate|].
    intros _; split; reflexivity.
Qed.

Lemma run_round_stores : forall ids,
  (forall r, (r < r_rounds dims)%nat -> In (id_ok r) ids) ->
  (forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> In (id_hsi r l) ids /\ In (id_hv r l) ids) ->
  ~ In id_hs ids ->
  exists steps, run expected types (map s_round_store (round_list dims)) (E ids) M steps (E ids)
    (apply_writes M (flat_map store_events (round_list dims))) /\ run_events steps = flat_map store_events (round_list dims).
Proof. clear RangeC0 WordCN RangeCN RangeBGX.
  intros ids ExtOk ExtL HsOut; rewrite map_as_flat_map; unfold round_list.
  apply (run_seq_writes V Index64 cfg context expected types env0 (fun r => [s_round_store r]) store_events 0 (r_rounds dims) ids M).
  intros r Hr; rewrite Nat.sub_0_r, apply_writes_app.
  apply run_round_store; [lia|intros x [<-|[]]; apply ExtOk; lia|intros l Hl; apply ExtL; lia|exact HsOut|apply apply_writes_view; exact ReadyHS].
Qed.

Lemma time_results : results_of (s_time dims) = time_ids.
Proof. clear RangeC0 WordCN RangeCN RangeBGX. reflexivity. Qed.

Lemma run_phase1 : forall ids,
  (forall x, In x [id_phase; id_zero; id_tm1; id_one; id_dflag; id_pa; id_gxpart; id_pb; id_cidx; id_fzero] -> In x ids) ->
  (forall r, (r < r_rounds dims)%nat -> In (id_ok r) ids) ->
  (forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> In (id_h0i r l) ids /\ In (id_ori r l) ids /\ In (id_hsi r l) ids) ->
  (forall t n, (t < 128)%nat -> seg1_out t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs)%nat) ->
  exists steps, run expected types (s_phase1 dims) (E ids) M steps (E (ids ++ seg1_new))
    (apply_writes M (flat_map store_events (round_list dims))) /\ run_events steps = seg1_events.
Proof. clear RangeBGX.
  intros ids Ext ExtOk ExtL Out Args.
  destruct (run_time expected types ids M) as [s1 [R1 E1]];
    [intros x Hx; apply Ext; repeat (destruct Hx as [<-|Hx]; [inlist|]); destruct Hx
    |intros t n Lt C; apply Out; [exact Lt|unfold seg1_out, cls_time in *; lia]|].
  rewrite time_results in R1.
  destruct (run_gx expected types (ids ++ time_ids)) as [s2 [R2 E2]];
    [intros x Hx; unfold time_ids; destruct Hx as [<-|[<-|[<-|[<-|[]]]]]; inid|out_ext|args_ext|].
  destruct (run_carry expected types ((ids ++ time_ids) ++ [id_agx])) as [s3 [R3 E3]];
    [intros x Hx; unfold time_ids; destruct Hx as [<-|[<-|[<-|[<-|[]]]]]; inid|out_ext|args_ext|].
  destruct (run_round_loads (((ids ++ time_ids) ++ [id_agx]) ++ [id_cold])) as [s4 [R4 E4]];
    [intros x Hx; unfold time_ids; destruct Hx as [<-|[<-|[<-|[]]]]; inid
    |intros r Hr; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply ExtOk; exact Hr
    |intros r l Hr Hl; split; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply (ExtL r l Hr Hl)
    |out_ext|args_ext|].
  destruct (run_round_stores ((((ids ++ time_ids) ++ [id_agx]) ++ [id_cold]) ++ hv_ids (r_rounds dims))) as [s5 [R5 E5]];
    [intros r Hr; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply ExtOk; exact Hr
    |intros r l Hr Hl; split;
      [apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply (ExtL r l Hr Hl)
      |apply in_or_app; right; unfold hv_ids; apply in_flat_map; exists r; split; [apply in_seq; lia|apply in_map; unfold lane_list; apply in_seq; lia]]
    |intro Hin; unfold time_ids, hv_ids in Hin; notin_hyp Hin|].
  exists (s1 ++ s2 ++ s3 ++ s4 ++ s5); split.
  - replace (ids ++ seg1_new) with ((((ids ++ time_ids) ++ [id_agx]) ++ [id_cold]) ++ hv_ids (r_rounds dims))
      by (unfold seg1_new; rewrite <- !app_assoc; reflexivity).
    change (s_phase1 dims) with (s_time dims ++ ([s_gx] ++ ([s_carry dims] ++ (map s_round_load (round_list dims) ++
      map s_round_store (round_list dims))))).
    eapply code_run_app; [exact R1|]. eapply code_run_app; [exact R2|]. eapply code_run_app; [exact R3|].
    eapply code_run_app; [exact R4|exact R5].
  - rewrite !run_events_app, E1, E2, E3, E4, E5; reflexivity.
Qed.
Lemma run_gru_phase1 : forall ids,
  (forall x, In x [id_phase; id_zero; id_tm1; id_one; id_dflag; id_pa; id_gxpart; id_pb; id_bgxpart; id_fzero] -> In x ids) ->
  (forall r, (r < r_rounds dims)%nat -> In (id_ok r) ids) ->
  (forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> In (id_h0i r l) ids /\ In (id_ori r l) ids /\ In (id_hsi r l) ids) ->
  (forall t n, (t < 128)%nat -> seg1_out t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs)%nat) ->
  exists steps, run expected types (s_phase1 dims) (E ids) M steps (E (ids ++ gru_seg1_new))
    (apply_writes M (flat_map store_events (round_list dims))) /\ run_events steps = gru_seg1_events.
Proof. clear RangeC0 WordCN RangeCN.
  intros ids Ext ExtOk ExtL Out Args.
  destruct (run_time expected types ids M) as [s1 [R1 E1]];
    [intros x Hx; apply Ext; repeat (destruct Hx as [<-|Hx]; [inlist|]); destruct Hx
    |intros t n Lt C; apply Out; [exact Lt|unfold seg1_out, cls_time in *; lia]|].
  rewrite time_results in R1.
  destruct (run_gx expected types (ids ++ time_ids)) as [s2 [R2 E2]];
    [intros x Hx; unfold time_ids; destruct Hx as [<-|[<-|[<-|[<-|[]]]]]; inid|out_ext|args_ext|].
  destruct (run_gru_carry expected types ((ids ++ time_ids) ++ [id_agx])) as [s3 [R3 E3]];
    [intros x Hx; unfold time_ids; destruct Hx as [<-|[<-|[<-|[<-|[]]]]]; inid|out_ext|args_ext|].
  destruct (run_round_loads (((ids ++ time_ids) ++ [id_agx]) ++ [id_bgx])) as [s4 [R4 E4]];
    [intros x Hx; unfold time_ids; destruct Hx as [<-|[<-|[<-|[]]]]; inid
    |intros r Hr; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply ExtOk; exact Hr
    |intros r l Hr Hl; split; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply (ExtL r l Hr Hl)
    |out_ext|args_ext|].
  destruct (run_round_stores ((((ids ++ time_ids) ++ [id_agx]) ++ [id_bgx]) ++ hv_ids (r_rounds dims))) as [s5 [R5 E5]];
    [intros r Hr; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply ExtOk; exact Hr
    |intros r l Hr Hl; split;
      [apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply (ExtL r l Hr Hl)
      |apply in_or_app; right; unfold hv_ids; apply in_flat_map; exists r; split; [apply in_seq; lia|apply in_map; unfold lane_list; apply in_seq; lia]]
    |intro Hin; unfold time_ids, hv_ids in Hin; notin_hyp Hin|].
  exists (s1 ++ s2 ++ s3 ++ s4 ++ s5); split.
  - replace (ids ++ gru_seg1_new) with ((((ids ++ time_ids) ++ [id_agx]) ++ [id_bgx]) ++ hv_ids (r_rounds dims))
      by (unfold gru_seg1_new; rewrite <- !app_assoc; reflexivity).
    change (s_phase1 dims) with (s_time dims ++ ([s_gx] ++ ([s_carry dims] ++ (map s_round_load (round_list dims) ++
      map s_round_store (round_list dims))))).
    eapply code_run_app; [exact R1|]. eapply code_run_app; [exact R2|]. eapply code_run_app; [exact R3|].
    eapply code_run_app; [exact R4|exact R5].
  - rewrite !run_events_app, E1, E2, E3, E4, E5; reflexivity.
Qed.
End Rounds.

Lemma seg1_memory : apply_writes M seg1_events = apply_writes M (flat_map store_events (round_list dims)).
Proof. clear RangeBGX.
  unfold seg1_events; rewrite !apply_writes_app.
  rewrite (apply_writes_reads M gx_events) by (unfold gx_events; destruct (v_pa dims tid); repeat constructor).
  rewrite (apply_writes_reads M c_events) by (unfold c_events; destruct (v_pb dims tid); [destruct (v_first G)|]; repeat constructor).
  rewrite (apply_writes_reads M (flat_map load_events (round_list dims))); [reflexivity|].
  apply Forall_forall; intros e He; apply in_flat_map in He as [r [_ He]]; unfold load_events in He.
  destruct (v_ok dims tid r); [|destruct He]; destruct (v_first G); apply in_map_iff in He as [l [<- _]]; reflexivity.
Qed.

Lemma gru_seg1_memory : apply_writes M gru_seg1_events = apply_writes M (flat_map store_events (round_list dims)).
Proof. clear RangeC0 WordCN RangeCN.
  unfold gru_seg1_events; rewrite !apply_writes_app.
  rewrite (apply_writes_reads M gx_events) by (unfold gx_events; destruct (v_pa dims tid); repeat constructor).
  rewrite (apply_writes_reads M bgx_events) by (unfold bgx_events; destruct (v_pb dims tid); repeat constructor).
  rewrite (apply_writes_reads M (flat_map load_events (round_list dims))); [reflexivity|].
  apply Forall_forall; intros e He; apply in_flat_map in He as [r [_ He]]; unfold load_events in He.
  destruct (v_ok dims tid r); [|destruct He]; destruct (v_first G); apply in_map_iff in He as [l [<- _]]; reflexivity.
Qed.

Variable phase_op : nat -> scalar_operation.
Hypothesis PhaseOp : eval_scalar Index64 (phase_op G) [] = Returned (Bits Index (z G)).

Lemma phase_tail3_split : phase_tail3 (rnn_spec dims) phase_op G =
  fold_right RegionDo (step_at (rnn_spec dims) (length (s_phase1 dims))) (ScalarInstruction id_phase (phase_op G) [] :: s_phase1 dims).
Proof.
  unfold phase_tail3, step_at, phase_instruction; rewrite !skipn_O; cbn [persistent_segment persistent_induction rnn_spec].
  unfold r_segment; rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O, fold_right_app; reflexivity.
Qed.

(** Sub-phase 1 from the phase constant to the first block barrier. *)
Theorem seg1_phase_run : forall ids,
  (forall x, In x [id_zero; id_tm1; id_one; id_dflag; id_pa; id_gxpart; id_pb; id_cidx; id_fzero] -> In x ids) ->
  (forall r, (r < r_rounds dims)%nat -> In (id_ok r) ids) ->
  (forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> In (id_h0i r l) ids /\ In (id_ori r l) ids /\ In (id_hsi r l) ids) ->
  (forall t n, (t < 128)%nat -> seg_fresh t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs)%nat) ->
  exists steps, phase_run Index64 cfg context
    (ThreadRunning ReturnExit [] (phase_tail3 (rnn_spec dims) phase_op G) (E ids) FinishThread) M steps
    (ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (length (s_phase1 dims))) (E (ids ++ id_phase :: seg1_new)) FinishThread)
    (apply_writes M seg1_events) /\ run_events steps = seg1_events.
Proof. clear RangeBGX.
  intros ids Ext ExtOk ExtL Out Args.
  assert (Phase : run ReturnExit [] [ScalarInstruction id_phase (phase_op G) []] (E ids) M [None] (E (ids ++ [id_phase])) M).
  { eapply run_scalar; [exact checked|reflexivity|exact PhaseOp|vsimpl; reflexivity| |fresh0].
    intro Hin; unfold_ids_in Hin; revert Hin; apply Out; [lia|unfold seg_fresh; lia]. }
  destruct (run_phase1 ReturnExit [] (ids ++ [id_phase])) as [steps [Run Events]].
  - intros x Hx; destruct Hx as [<-|Hx]; [apply in_or_app; right; left; reflexivity|apply in_or_app; left; apply Ext; exact Hx].
  - intros r Hr; apply in_or_app; left; apply ExtOk; exact Hr.
  - intros r l Hr Hl; destruct (ExtL r l Hr Hl) as [A [B C]]; split; [|split]; apply in_or_app; left; assumption.
  - intros t n Lt C Hin; apply in_app_or in Hin as [Hin|[Hin|[]]];
      [revert Hin; apply Out; [exact Lt|unfold seg1_out, seg_fresh in *; lia]|unfold id_phase, kid in Hin; unfold seg1_out in C; lia].
  - intros x Hx; apply in_app_or in Hx as [Hx|[<-|[]]]; [apply Args; exact Hx|unfold id_phase, id_hs, kid; lia].
  - exists (None :: steps); split; [|exact Events].
    pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Phase Run (step_at (rnn_spec dims) (length (s_phase1 dims))) FinishThread)
      as Whole.
    rewrite <- app_assoc in Whole; cbn [app] in Whole; rewrite phase_tail3_split, seg1_memory; exact Whole.
Qed.
Theorem gru_seg1_phase_run : forall ids,
  (forall x, In x [id_zero; id_tm1; id_one; id_dflag; id_pa; id_gxpart; id_pb; id_bgxpart; id_fzero] -> In x ids) ->
  (forall r, (r < r_rounds dims)%nat -> In (id_ok r) ids) ->
  (forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> In (id_h0i r l) ids /\ In (id_ori r l) ids /\ In (id_hsi r l) ids) ->
  (forall t n, (t < 128)%nat -> seg_fresh t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs)%nat) ->
  exists steps, phase_run Index64 cfg context
    (ThreadRunning ReturnExit [] (phase_tail3 (rnn_spec dims) phase_op G) (E ids) FinishThread) M steps
    (ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (length (s_phase1 dims))) (E (ids ++ id_phase :: gru_seg1_new)) FinishThread)
    (apply_writes M gru_seg1_events) /\ run_events steps = gru_seg1_events.
Proof. clear RangeC0 WordCN RangeCN.
  intros ids Ext ExtOk ExtL Out Args.
  assert (Phase : run ReturnExit [] [ScalarInstruction id_phase (phase_op G) []] (E ids) M [None] (E (ids ++ [id_phase])) M).
  { eapply run_scalar; [exact checked|reflexivity|exact PhaseOp|vsimpl; reflexivity| |fresh0].
    intro Hin; unfold_ids_in Hin; revert Hin; apply Out; [lia|unfold seg_fresh; lia]. }
  destruct (run_gru_phase1 ReturnExit [] (ids ++ [id_phase])) as [steps [Run Events]].
  - intros x Hx; destruct Hx as [<-|Hx]; [apply in_or_app; right; left; reflexivity|apply in_or_app; left; apply Ext; exact Hx].
  - intros r Hr; apply in_or_app; left; apply ExtOk; exact Hr.
  - intros r l Hr Hl; destruct (ExtL r l Hr Hl) as [A [B C]]; split; [|split]; apply in_or_app; left; assumption.
  - intros t n Lt C Hin; apply in_app_or in Hin as [Hin|[Hin|[]]];
      [revert Hin; apply Out; [exact Lt|unfold seg1_out, seg_fresh in *; lia]|unfold id_phase, kid in Hin; unfold seg1_out in C; lia].
  - intros x Hx; apply in_app_or in Hx as [Hx|[<-|[]]]; [apply Args; exact Hx|unfold id_phase, id_hs, kid; lia].
  - exists (None :: steps); split; [|exact Events].
    pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Phase Run (step_at (rnn_spec dims) (length (s_phase1 dims))) FinishThread)
      as Whole.
    rewrite <- app_assoc in Whole; cbn [app] in Whole; rewrite phase_tail3_split, gru_seg1_memory; exact Whole.
Qed.
End Seg1.
