(** * Words of one phase launch: generic facts, the writes with their words, coordinates (assembly, LSTM)

    Helpers of [RnnFinalWords]:
    - [word_mem_bytes] / [word_load_raw]: the bytes and the word a load of a word cell returns;
    - [pool_word]: a word left by a list of writes whose covering writes all store the same word;
    - [writes0] .. [writes3]: every write of block phase [p] of a thread, with the word it stores;
      [writer0v] .. [writer3v]: those writes are in the phase's events;
    - [hs_coords], [part_coords], [row_coords]: the source coordinates of an hs / part word from its position;
    - copies of the formulas of [RnnFinalWords] ([h_w], [part_w], [act_w], [hout_w], [cout_w]), convertible
      to [h_f], [part_f], [act_f], [hout_f], [cout_f]. *)

From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace Ordering OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan WordMemory WordCells ViewAccess.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop grid.RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnRun2 RnnBody RnnIndex RnnEnv RnnPrologue2
  RnnPrologue3 RnnPrologue4 RnnSeg1 RnnSeg2 RnnSeg3 RnnSeg4 RnnPhaseLayout RnnPhaseThread RnnLinkBody RnnLinkCell RnnValue
  RnnValueIndex RnnFinalCells.
Import ListNotations.
Open Scope Z_scope.

(** ** The formulas (copies of [RnnFinalWords.Formulas]) *)
Section Formulas.
Variable hw : fp32_hardware_functions.
Variable kd : RnnKernel.rnn_dims.
Variable sd : RnnStep.rnn_dims.
Variable cell : rnn_cell.
Variables w bias gx h0w c0w : nat -> Z.
Variable G : nat.
Local Notation NH := (rn_hidden sd).
Local Notation NS := (rn_slices sd).
Local Notation KS := (rn_ks sd).
Definition h_w : rn_state := fst (rn_run hw sd cell w bias gx G (rn_initial sd h0w) (rn_initial sd c0w)).
Definition c_w : rn_state := snd (rn_run hw sd cell w bias gx G (rn_initial sd h0w) (rn_initial sd c0w)).
Definition part_w (d n b q : nat) : Z :=
  fold_left (fun acc k => gt_fma_word (w (rn_w_index sd d n (q*KS+k)%nat)) (h_w d b (q*KS+k)%nat) acc) (seq 0 KS) 0%Z.
Definition act_w (d gate b j : nat) : Z :=
  bd_body_word hw (rd_act kd (Nat.eqb gate 2))
    (combine [id_gh; id_agx]
      [gt_binary_word ComputeAdd (fold_left (fun acc q => gt_binary_word ComputeAdd acc (part_w d (gate*NH+j)%nat b q)) (seq 0 NS) 0%Z)
         (bias (rn_bias_index sd d (gate*NH+j)%nat));
       gx (rn_gx_index sd (rn_time sd d G) b d (gate*NH+j)%nat)])
    (rd_act_out kd (Nat.eqb gate 2)).
Definition hout_w (d b j : nat) : Z :=
  bd_body_word hw (rd_cell kd) (combine cell_inputs (map (fun gate => act_w d gate b j) (seq 0 4) ++ [c_w d b j])) (rd_cell_h kd).
Definition cout_w (d b j : nat) : Z :=
  bd_body_word hw (rd_cell kd) (combine cell_inputs (map (fun gate => act_w d gate b j) (seq 0 4) ++ [c_w d b j])) (rd_cell_c kd).
End Formulas.

(** ** Generic facts *)
Lemma word_mem_bytes : forall F a pos bs, word_at F a pos bs -> mem_bytes F a pos = bs.
Proof. intros F a pos bs [x [Fx Rd]]; unfold mem_bytes; rewrite Fx, Rd; reflexivity. Qed.
Lemma word_load_raw : forall cfg F a pos raw, word_valid raw -> word_at F a pos (flat_store_bytes cfg raw) ->
  load_word cfg (mem_bytes F a pos) = raw.
Proof. intros cfg F a pos raw V W; rewrite (word_mem_bytes _ _ _ _ W); exact (load_store_word cfg raw V). Qed.
Lemma bword_flat : forall cfg bs, bword (flat_load_binding Index64 cfg bs) = load_word cfg bs.
Proof. reflexivity. Qed.
Lemma writes_mode : forall e a off, writes_cell e a off = true -> event_mode e = WriteAccess.
Proof.
  intros e a off W; unfold writes_cell in W; apply Bool.andb_true_iff in W as [A _]; unfold access_writes in A.
  destruct (event_mode e); [discriminate|reflexivity].
Qed.
Lemma cover_word : forall o m id dm bs p v bytes a pos index, length bytes = 4%nat -> (index < 4)%nat ->
  writes_cell (word_event o m id dm bs p v bytes) a (4 * pos + Z.of_nat index) = true -> id = a /\ p = pos.
Proof.
  intros o m id dm bs p v bytes a pos index Len Lt W.
  destruct (word_event_covers _ _ _ _ _ _ _ _ _ _ Len W) as [_ [E Rg]]; split; [exact E|lia].
Qed.
Lemma pool_word : forall cfg memory evs a pos raw, memory a <> None ->
  (exists o dm bs v, In (word_event o WriteAccess a dm bs pos v (flat_store_bytes cfg raw)) evs) ->
  (forall e index, (index < 4)%nat -> In e evs -> writes_cell e a (4 * pos + Z.of_nat index) = true ->
     event_offset e = 4 * pos /\ event_bytes e = flat_store_bytes cfg raw) ->
  word_at (apply_writes memory evs) a pos (flat_store_bytes cfg raw).
Proof.
  intros cfg memory evs a pos raw Present [o [dm [bs [v In_e]]]] Agree.
  destruct (store_bytes_shape cfg raw) as [Len Valid].
  apply word_agreed; [exact Present|exact Len|exact Valid| |exact Agree].
  intros index Below; eexists; split; [exact In_e|].
  rewrite word_writes_cell by exact Len; rewrite Nat.eqb_refl; cbn [andb].
  apply Bool.andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
Qed.
Lemma fold_fma_valid : forall (x y : nat -> Z) l acc, word_valid acc ->
  word_valid (fold_left (fun acc k => gt_fma_word (x k) (y k) acc) l acc).
Proof.
  intros x y l; induction l as [|k l IH]; intros acc V; [exact V|cbn [fold_left]; apply IH, RnnValue.fma_word_valid].
Qed.
Lemma cold_source_eq : forall sd a0 an G d b j,
  cold_source sd a0 an G d b j = (if Nat.eqb G 0 then a0 else an, rn_state_index sd d b j).
Proof. intros; destruct G; reflexivity. Qed.
Lemma hprev_source_eq : forall sd ah0 aout G d b k, hprev_source sd ah0 aout G d b k =
  if Nat.eqb G 0 then (ah0, rn_state_index sd d b k) else (aout, rn_out_index sd (rn_time sd d (G - 1)) b d k).
Proof. intros; destruct G as [|p]; [reflexivity|]; replace (S p - 1)%nat with p by lia; reflexivity. Qed.
Lemma first_eq : forall G, v_first G = Nat.eqb G 0.
Proof. intros [|G]; reflexivity. Qed.
Lemma cand_eq : forall g, (z g =? 2) = Nat.eqb g 2.
Proof. intros g; destruct (Z.eqb_spec (z g) 2), (Nat.eqb_spec g 2); unfold z in *; lia. Qed.

(** ** The writes of each block phase, with their words *)
Section Writes.
Variables (dims : rnn_dims) (G : nat) (cfg : byte_memory_config) (limits : launch_limits) (launch : launch_context).
Variables (desc : nat -> memref_descriptor) (dom : nat -> memory_domain) (base : nat -> Z) (M0 F1 F2 F3 : byte_memory).
Local Notation tid := (gpu_identity_value launch GpuThreadId AxisX).
Local Notation blk := (gpu_identity_value launch GpuBlockId AxisX).
Local Notation ld := (ld_of cfg desc M0 F1).
Local Notation context := (PhysicalContext limits launch).
Local Notation owner := (execution_access_context context).

Theorem writes0 : forall e, In e (events0 dims G cfg limits launch desc dom base M0 F1) -> event_mode e = WriteAccess ->
  exists r l, (r < r_rounds dims)%nat /\ (l < 4)%nat /\ v_ok dims tid r = true /\
    e = hs_event cfg limits launch (desc id_hs) (dom id_hs) (base id_hs) (v_hsi dims tid r l) (bword (s_hv dims tid blk G ld r l)).
Proof.
  intros e Hin Mode; unfold events0, prologue_events, weight_events, bias_events, seg1_events, gx_events, c_events, load_events,
    store_events in Hin.
  repeat (apply in_app_or in Hin; destruct Hin as [Hin|Hin]).
  - destruct (v_dot dims tid); [|destruct Hin]; apply in_map_iff in Hin; destruct Hin as [k [<- _]]; discriminate Mode.
  - destruct (v_pa dims tid); [|destruct Hin]; destruct Hin as [<-|[]]; discriminate Mode.
  - destruct (v_pa dims tid); [|destruct Hin]; destruct Hin as [<-|[]]; discriminate Mode.
  - destruct (v_pb dims tid); [|destruct Hin]; destruct (v_first G); destruct Hin as [<-|[]]; discriminate Mode.
  - apply in_flat_map in Hin; destruct Hin as [r [_ Hin]].
    destruct (v_ok dims tid r); [|destruct Hin]; destruct (v_first G); apply in_map_iff in Hin; destruct Hin as [l [<- _]];
      discriminate Mode.
  - apply in_flat_map in Hin; destruct Hin as [r [Hr Hin]]; unfold round_list in Hr; apply in_seq in Hr.
    destruct (v_ok dims tid r) eqn:Okr; [|destruct Hin].
    apply in_map_iff in Hin; destruct Hin as [l [<- Hl]]; unfold lane_list in Hl; apply in_seq in Hl.
    exists r, l; split; [lia|split; [lia|split; [exact Okr|reflexivity]]].
Qed.
Theorem writer0v : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> v_ok dims tid r = true ->
  In (hs_event cfg limits launch (desc id_hs) (dom id_hs) (base id_hs) (v_hsi dims tid r l) (bword (s_hv dims tid blk G ld r l)))
    (events0 dims G cfg limits launch desc dom base M0 F1).
Proof.
  intros r l Hr Hl Okr.
  unfold events0, seg1_events; apply in_or_app; right; do 3 (apply in_or_app; right).
  apply in_flat_map; exists r; split; [unfold round_list; apply in_seq; lia|].
  unfold store_events; rewrite Okr; apply in_map_iff; exists l; split; [reflexivity|unfold lane_list; apply in_seq; lia].
Qed.

Theorem writes1 : forall e, In e (events1 dims cfg limits launch desc dom base M0 F1) -> event_mode e = WriteAccess ->
  v_dot dims tid = true /\ exists b, (b < r_br dims)%nat /\
    e = part_write cfg limits launch (desc id_part) (dom id_part) (base id_part) (v_pidx dims tid b) (s_chain dims tid blk ld b (r_ks dims)).
Proof.
  intros e Hin Mode; unfold events1, seg2_events, chain_events, part_events in Hin.
  destruct (v_dot dims tid) eqn:Dot; [|destruct Hin].
  apply in_app_or in Hin; destruct Hin as [Hin|Hin].
  - apply in_flat_map in Hin; destruct Hin as [k [_ Hin]]; apply in_flat_map in Hin; destruct Hin as [b [_ Hin]].
    destruct Hin as [<-|[]]; discriminate Mode.
  - apply in_flat_map in Hin; destruct Hin as [b [Hb Hin]]; destruct Hin as [<-|[]]; unfold row_list in Hb; apply in_seq in Hb.
    split; [reflexivity|exists b; split; [lia|reflexivity]].
Qed.
Theorem writer1v : v_dot dims tid = true -> forall b, (b < r_br dims)%nat ->
  In (part_write cfg limits launch (desc id_part) (dom id_part) (base id_part) (v_pidx dims tid b) (s_chain dims tid blk ld b (r_ks dims)))
    (events1 dims cfg limits launch desc dom base M0 F1).
Proof.
  intros Dot b Hb; unfold events1, seg2_events; rewrite Dot; apply in_or_app; right; unfold part_events.
  apply in_flat_map; exists b; split; [unfold row_list; apply in_seq; lia|left; reflexivity].
Qed.

Theorem writes2 : forall e, In e (events2 dims G cfg limits launch desc dom base M0 F1 F2) -> event_mode e = WriteAccess ->
  v_pa dims tid = true /\ e = seg3_write dims cfg context tid (w_bias dims G cfg launch desc M0 F1) (w_gx dims G cfg launch desc M0 F1)
    (desc id_act) (dom id_act) (base id_act) (fun pos => mem_bytes F2 (view_allocation (desc id_part)) pos).
Proof.
  intros e Hin Mode; unfold events2, seg3_events in Hin.
  destruct (v_pa dims tid) eqn:Pa; [|destruct Hin].
  apply in_app_or in Hin; destruct Hin as [Hin|[<-|[]]].
  - apply in_flat_map in Hin; destruct Hin as [q [_ Hin]]; destruct Hin as [<-|[]]; discriminate Mode.
  - split; reflexivity.
Qed.
Theorem writer2v : v_pa dims tid = true ->
  In (seg3_write dims cfg context tid (w_bias dims G cfg launch desc M0 F1) (w_gx dims G cfg launch desc M0 F1)
    (desc id_act) (dom id_act) (base id_act) (fun pos => mem_bytes F2 (view_allocation (desc id_part)) pos))
    (events2 dims G cfg limits launch desc dom base M0 F1 F2).
Proof. intros Pa; unfold events2, seg3_events; rewrite Pa; apply in_or_app; right; left; reflexivity. Qed.

Local Notation bytesA := (fun pos => mem_bytes F3 (view_allocation (desc id_act)) pos).
Local Notation wc := (w_c dims G cfg launch desc M0 F1).
Theorem writes3 : forall e, In e (events3 dims G cfg limits launch desc dom base M0 F1 F3) -> event_mode e = WriteAccess ->
  v_pb dims tid = true /\ exists k pos raw,
    e = word_event owner WriteAccess (view_allocation (desc k)) (dom k) (base k) pos (Bits (Integer W32) raw) (flat_store_bytes cfg raw) /\
    ((k = id_out /\ pos = v_trow dims blk G + v_ocol dims tid blk /\ raw = seg4_h dims cfg tid wc bytesA) \/
     (k = id_cn /\ pos = v_cidx dims tid blk /\ raw = seg4_c dims cfg tid wc bytesA) \/
     (k = id_hn /\ pos = v_cidx dims tid blk /\ raw = seg4_h dims cfg tid wc bytesA)).
Proof.
  intros e Hin Mode; unfold events3, seg4_events in Hin.
  destruct (v_pb dims tid) eqn:Pb; [|destruct Hin]; split; [reflexivity|].
  apply in_app_or in Hin; destruct Hin as [Hin|Hin].
  - apply in_flat_map in Hin; destruct Hin as [g [_ Hin]]; destruct Hin as [<-|[]]; discriminate Mode.
  - destruct Hin as [<-|[<-|Hin]]; [| |destruct (v_last dims G); [destruct Hin as [<-|[]]|destruct Hin]]; do 3 eexists;
      (split; [reflexivity|]).
    + left; repeat split.
    + right; left; repeat split.
    + right; right; repeat split.
Qed.
Theorem writer3v : v_pb dims tid = true ->
  In (seg4_write cfg context (desc id_out) (dom id_out) (base id_out) (v_trow dims blk G + v_ocol dims tid blk) (seg4_h dims cfg tid wc bytesA))
    (events3 dims G cfg limits launch desc dom base M0 F1 F3) /\
  In (seg4_write cfg context (desc id_cn) (dom id_cn) (base id_cn) (v_cidx dims tid blk) (seg4_c dims cfg tid wc bytesA))
    (events3 dims G cfg limits launch desc dom base M0 F1 F3).
Proof.
  intros Pb; unfold events3, seg4_events; rewrite Pb; split; apply in_or_app; right; [left|right; left]; reflexivity.
Qed.
(** At the last step the cell lane also writes h' into hn (M11, B3). *)
Theorem writer3h : v_pb dims tid = true -> v_last dims G = true ->
  In (seg4_write cfg context (desc id_hn) (dom id_hn) (base id_hn) (v_cidx dims tid blk) (seg4_h dims cfg tid wc bytesA))
    (events3 dims G cfg limits launch desc dom base M0 F1 F3).
Proof.
  intros Pb Last; unfold events3, seg4_events; rewrite Pb, Last; apply in_or_app; right; right; right; left; reflexivity.
Qed.
End Writes.

(** ** Source coordinates of shared words *)
Section Coords.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation NT := (z (rd_threads dims)).
Local Notation KS := (z (r_ks dims)).
Local Notation P := (z (r_pitch dims)).
Local Notation SP := (z (r_slab dims)).
Local Notation BR := (z (r_br dims)).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation KS4 := (z (r_ks dims / 4)).
Local Notation D := (z dirs).
Variable blk : Z.
Hypothesis Blk : 0 <= blk < D * HU.
Let Blk2 : 0 <= blk < 2 * HU.
Proof. exact (blk_two dims _ dirs Blk Dirs). Qed.

(** [hsi_split] with the row and column of the round exposed. *)
Lemma hsi_split2 : forall tid r l, 0 <= tid < NT -> v_ok dims tid r = true -> (l < 4)%nat -> exists c w,
  v_hsi dims tid r l = v_hb dims tid r * SP + (c * P + (4 * w + z l)) /\ v_hk dims tid r = c * KS + 4 * w /\
  0 <= c < SL /\ 0 <= w < KS4.
Proof.
  intros tid r l Tid Okr Hl.
  pose proof (c_hidden dims Ok tid blk Tid Blk2); pose proof (c_batch dims Ok tid blk Tid Blk2);
  pose proof (c_threads dims Ok tid blk Tid Blk2); pose proof (c_units dims Ok tid blk Tid Blk2);
  pose proof (c_slices dims Ok tid blk Tid Blk2); pose proof (c_ks dims Ok tid blk Tid Blk2).
  pose proof (ks_four dims Ok dirs Dirs) as KSF; pose proof (h4_eq dims Ok dirs Dirs) as H4E; pose proof (pitch_ks dims dirs Dirs) as PK.
  unfold v_ok in Okr; apply Z.ltb_lt in Okr.
  assert (Pe : 0 <= v_e dims tid r) by (unfold v_e, z; lia).
  assert (K4 : 0 < KS4) by lia.
  set (e := v_e dims tid r) in *.
  pose proof (Z.div_mod e (SL * KS4) ltac:(nia)) as E1; pose proof (Z.mod_pos_bound e (SL * KS4) ltac:(nia)) as M1.
  set (hm := e mod (SL * KS4)) in *.
  pose proof (Z.div_mod hm KS4 ltac:(lia)) as E2; pose proof (Z.mod_pos_bound hm KS4 ltac:(lia)) as M2.
  set (c := hm / KS4) in *; set (w := hm mod KS4) in *.
  assert (C : 0 <= c < SL) by (unfold c; split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]).
  assert (Hk : v_hk dims tid r = c * KS + 4 * w).
  { unfold v_hk, v_hm; fold e; rewrite H4E; fold hm; rewrite E2 at 1; rewrite KSF; lia. }
  assert (Q : v_hk dims tid r / KS = c /\ v_hk dims tid r mod KS = 4 * w).
  { rewrite Hk; split; [symmetry; apply Z.div_unique with (4 * w); lia|symmetry; apply Z.mod_unique with c; lia]. }
  exists c, w; split; [|split; [exact Hk|split; [exact C|exact M2]]].
  unfold v_hsi, v_hsbase, v_hs1, v_hkm, v_hkp, v_hkks, v_hsb; destruct Q as [Q1 Q2]; rewrite Q1, Q2; ring.
Qed.

(** The hs word a dot lane reads at row [b], word [k], stored by any transfer lane: row [b0 + b], column [q*KS + k]. *)
Lemma hs_coords : forall tid' tid r l b k, 0 <= tid' < NT -> 0 <= tid < NT -> v_ok dims tid' r = true -> (l < 4)%nat ->
  v_dot dims tid = true -> (b < r_br dims)%nat -> (k < r_ks dims)%nat -> v_hsi dims tid' r l = s_hpos dims tid b k ->
  v_hb dims tid' r = v_b0 dims tid + z b /\ v_hk dims tid' r + z l = v_q dims tid * KS + z k.
Proof.
  intros tid' tid r l b k T' Tid Okr Hl Dot Hb Hk E.
  pose proof (ks_four dims Ok dirs Dirs); pose proof (pitch_ks dims dirs Dirs); pose proof (slab_sp dims dirs Dirs).
  pose proof (c_slices dims Ok tid blk Tid Blk2).
  destruct (hsi_split2 tid' r l T' Okr Hl) as [c [w [S1 [Ek [C W]]]]].
  destruct (dot_split_geometry dims Ok dirs Dirs tid blk Tid Blk Dot) as [_ [_ [_ Q]]].
  rewrite S1, hpos_eq in E.
  assert (In1 : 0 <= c * P + (4 * w + z l) < SP) by (unfold z in *; nia).
  assert (In2 : 0 <= v_q dims tid * P + z k < SP) by (unfold z in *; nia).
  rewrite <- Z.add_assoc in E.
  destruct (mix_inj _ _ _ _ _ In1 In2 E) as [Hb' Rest].
  destruct (mix_inj P c (v_q dims tid) (4 * w + z l) (z k) ltac:(unfold z in *; lia) ltac:(unfold z in *; lia) Rest) as [Cq Kk].
  split; [exact Hb'|rewrite Ek, <- Cq; lia].
Qed.

(** The part word a gate lane reads at slice [q], stored by any dot lane: that lane's slice, row and batch row. *)
Lemma part_coords : forall tid2 tid b q, 0 <= tid2 < NT -> 0 <= tid < NT -> v_dot dims tid2 = true -> (b < r_br dims)%nat ->
  (q < rd_slices dims)%nat -> v_pidx dims tid2 b = v_pbase dims tid + z q ->
  v_q dims tid2 = z q /\ v_lr dims tid2 = v_agua dims tid /\ v_b0 dims tid2 + z b = v_ab dims tid.
Proof.
  intros tid2 tid b q T2 Tid D2 Hb Hq E; pose proof (batch_groups dims Ok dirs Dirs) as BG.
  pose proof (c_batch dims Ok tid blk Tid Blk2); pose proof (c_br dims Ok tid blk Tid Blk2).
  destruct (dot_split_geometry dims Ok dirs Dirs tid2 blk T2 Blk D2) as [_ [G2 [L2 Q2]]].
  rewrite pidx_eq, b0_eq in E.
  assert (Ep : v_pbase dims tid + z q = (v_agua dims tid * B + v_ab dims tid) * SL + z q) by (unfold v_pbase, v_pbab, v_pbb; ring).
  rewrite Ep in E.
  assert (R1 : 0 <= v_tdg dims tid2 * BR + z b < B) by (unfold z in *; nia).
  assert (R2 : 0 <= v_ab dims tid < B) by (unfold v_ab; apply Z.mod_pos_bound; lia).
  assert (Zq : 0 <= z q < SL) by (unfold z in *; lia).
  destruct (mix_inj SL _ _ _ _ Q2 Zq E) as [Hi Qq].
  destruct (mix_inj B _ _ _ _ R1 R2 Hi) as [Ll Bb].
  split; [exact Qq|split; [exact Ll|rewrite b0_eq; exact Bb]].
Qed.

(** The gate row of that dot lane: [ag*H + j]. *)
Lemma row_coords : forall tid2 tid, 0 <= tid < NT -> v_lr dims tid2 = v_agua dims tid ->
  v_row dims tid2 blk = v_ag dims tid * H + v_aj dims tid blk.
Proof.
  intros tid2 tid Tid E; pose proof (c_units dims Ok tid blk Tid Blk2) as CU.
  assert (Au : 0 <= v_au dims tid < U) by (unfold v_au; apply Z.mod_pos_bound; lia).
  unfold v_row, v_row1, v_rowg, v_lrg, v_lru; rewrite E; unfold v_agua, v_agu.
  assert (Dv : (v_ag dims tid * U + v_au dims tid) / U = v_ag dims tid)
    by (symmetry; apply Z.div_unique with (v_au dims tid); [lia|ring]).
  assert (Md : (v_ag dims tid * U + v_au dims tid) mod U = v_au dims tid)
    by (symmetry; apply Z.mod_unique with (v_ag dims tid); [lia|ring]).
  rewrite Dv, Md.
  unfold v_aj; ring.
Qed.
Lemma row_nonneg : forall tid, 0 <= tid < NT -> v_dot dims tid = true -> 0 <= v_row dims tid blk.
Proof.
  intros tid Tid Dot; pose proof (c_units dims Ok tid blk Tid Blk2) as CU; pose proof (c_hidden dims Ok tid blk Tid Blk2).
  destruct (dot_split_geometry dims Ok dirs Dirs tid blk Tid Blk Dot) as [_ [_ [L _]]].
  destruct (j0_range dims Ok dirs Dirs tid blk Tid Blk) as [J0 _].
  unfold v_row, v_row1, v_rowg, v_lrg, v_lru.
  pose proof (Z.div_pos (v_lr dims tid) U ltac:(lia) ltac:(lia)); pose proof (Z.mod_pos_bound (v_lr dims tid) U ltac:(lia)); nia.
Qed.
End Coords.
