(** GRU accesses in the shared phase-slot representation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext AccessEvents Ordering.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory WordCells.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv RnnPrologue2 RnnPrologue3 RnnPrologue4
  RnnSeg1 RnnSeg2 RnnSeg3 RnnSeg4 RnnPhaseLayout RnnPhaseThread RnnFootSlots RnnGruSeg4 RnnGruPhaseThread.
Import ListNotations.
Open Scope Z_scope.

Section Slots.
Variable dims : rnn_dims.
Hypothesis Ok:rnn_geometry_ok dims.
Hypothesis Gru:rd_lstm dims=false.
Let G3:r_gates dims=3%nat. Proof. unfold r_gates;rewrite Gru;reflexivity. Qed.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation D := (z dirs).
Hypothesis GXB : z (rd_gx_b dims) = D * (z (r_gates dims) * H).
Hypothesis GXT : z (rd_gx_t dims) = B * z (rd_gx_b dims).
Hypothesis OUTB : z (rd_out_b dims) = D * H.
Hypothesis OUTT : z (rd_out_t dims) = B * z (rd_out_b dims).
Variable G : nat.
Hypothesis HG : (G < rd_steps dims)%nat.
Variables (cfg : byte_memory_config) (limits : launch_limits) (launch : launch_context).
Local Notation context := (PhysicalContext limits launch).
Local Notation owner := (execution_access_context context).
Local Notation tid := (gpu_identity_value launch GpuThreadId AxisX).
Local Notation blk := (gpu_identity_value launch GpuBlockId AxisX).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < D * z (rd_hidden dims / rd_units dims).
Variable desc : nat -> memref_descriptor.
Variables (ext : nat -> Z) (dom : nat -> memory_domain) (base : nat -> Z).
Hypothesis ExtW : D * z (r_gates dims * rd_hidden dims * rd_hidden dims) <= ext id_whh.
Hypothesis ExtB : D * z (r_gates dims * rd_hidden dims) <= ext id_bhh.
Hypothesis ExtGX : T * z (rd_gx_t dims) <= ext id_gx.
Hypothesis ExtH0 : D * B * H <= ext id_h0.
Hypothesis ExtC0 : D * B * H <= ext id_c0.
Hypothesis ExtOUT : T * z (rd_out_t dims) <= ext id_out.
Hypothesis ExtCN : D * B * H <= ext id_cn.
Hypothesis ExtHN : D * B * H <= ext id_hn.
Hypothesis ExtHS : B * z (r_slab dims) <= ext id_hs.
Hypothesis ExtPART : ext id_part = z (r_gates dims) * U * B * SL.
Hypothesis ExtACT : ext id_act = z (r_gates dims) * U * B.
Variables (M0 F1 F2 F3 : byte_memory).

Ltac inv := unfold view_ids; cbn [In]; unfold_names; lia.
Ltac rd := do 5 eexists; split; [reflexivity|split; [inv|split; [|split; [discriminate|intros _]]]].
Ltac wr := do 5 eexists; split; [reflexivity|split; [inv|split; [|split; [intros _; split; [eexists; reflexivity|]|discriminate]]]].
Ltac pieces H := repeat match type of H with
  | In _ (_ ++ _) => apply in_app_or in H; destruct H as [H|H]
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_flat_map in H; destruct H as [y [Hy H]]
  | In _ (map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_map_iff in H; destruct H as [y [<- Hy]]
  | In _ [_] => destruct H as [<-|[]]
  | In _ (_ :: _) => destruct H as [<-|H]
  | In _ [] => destruct H
  end.

Theorem slots0 : forall e, In e (events0 dims G cfg limits launch desc dom base M0 F1) -> slot dims G cfg limits launch desc ext dom base 0 e.
Proof.
  intros e Hin; unfold events0, prologue_events, weight_events, bias_events, gru_seg1_events, gx_events, bgx_events, load_events,
    store_events in Hin.
  repeat (apply in_app_or in Hin; destruct Hin as [Hin|Hin]).
  - destruct (v_dot dims tid) eqn:Dot; [|destruct Hin]; apply in_map_iff in Hin; destruct Hin as [k [<- Hk]].
    unfold ks_list in Hk; apply in_seq in Hk; unfold w_event; rd; [|left; cbn; tauto].
    exact (RnnFootSlots.range_le dims dirs Dirs G HG _ _ _ (range_w dims Ok _ _ dirs Tid Blk Dirs k ltac:(lia)) ExtW).
  - destruct (v_pa dims tid) eqn:Pa; [|destruct Hin]; destruct Hin as [<-|[]]; unfold b_event; rd; [|left; cbn; tauto].
    exact (RnnFootSlots.range_le dims dirs Dirs G HG _ _ _ (range_b dims Ok _ _ dirs Tid Blk Dirs Pa) ExtB).
  - destruct (v_pa dims tid) eqn:Pa; [|destruct Hin]; destruct Hin as [<-|[]]; unfold read_event; rd; [|left; cbn; tauto].
    exact (RnnFootSlots.range_le dims dirs Dirs G HG _ _ _ (range_gx_geometry dims Ok dirs Dirs GXB GXT G HG _ _ Tid Blk Pa) ExtGX).
  - destruct (v_pb dims tid) eqn:Pb;[|destruct Hin];destruct Hin as [<-|[]];unfold read_event;rd;[|left;cbn;tauto].
    exact (RnnFootSlots.range_le dims dirs Dirs G HG _ _ _ (range_bgx dims Ok dirs Dirs GXB GXT G HG _ _ Tid Blk Pb) ExtGX).
  - apply in_flat_map in Hin; destruct Hin as [r [Hr Hin]]; unfold round_list in Hr; apply in_seq in Hr.
    destruct (v_ok dims tid r) eqn:Okr; [|destruct Hin]; destruct (v_first G) eqn:First;
      apply in_map_iff in Hin; destruct Hin as [l [<- Hl]]; unfold lane_list in Hl; apply in_seq in Hl; unfold read_event; rd.
    + exact (RnnFootSlots.range_le dims dirs Dirs G HG _ _ _ (range_h0i dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr ltac:(lia)) ExtH0).
    + left; cbn; tauto.
    + exact (RnnFootSlots.range_le dims dirs Dirs G HG _ _ _ (range_oi dims Ok dirs Dirs OUTB OUTT G HG _ _ Tid Blk First r l Okr ltac:(lia)) ExtOUT).
    + right; right; split; [reflexivity|split; [exact First|exists r, l; repeat split; try lia; exact Okr]].
  - apply in_flat_map in Hin; destruct Hin as [r [Hr Hin]]; unfold round_list in Hr; apply in_seq in Hr.
    destruct (v_ok dims tid r) eqn:Okr; [|destruct Hin];
      apply in_map_iff in Hin; destruct Hin as [l [<- Hl]]; unfold lane_list in Hl; apply in_seq in Hl; unfold hs_event; wr.
    + exact (RnnFootSlots.range_le dims dirs Dirs G HG _ _ _ (range_hsi dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr ltac:(lia)) ExtHS).
    + split; [reflexivity|exists r, l; repeat split; try lia; exact Okr].
Qed.

Theorem slots1 : forall e, In e (events1 dims cfg limits launch desc dom base M0 F1) -> slot dims G cfg limits launch desc ext dom base 1 e.
Proof.
  intros e Hin; unfold events1, seg2_events, chain_events, part_events in Hin.
  destruct (v_dot dims tid) eqn:Dot; [|destruct Hin].
  apply in_app_or in Hin; destruct Hin as [Hin|Hin].
  - apply in_flat_map in Hin; destruct Hin as [k [Hk Hin]]; apply in_flat_map in Hin; destruct Hin as [b [Hb Hin]].
    destruct Hin as [<-|[]]; unfold ks_list, row_list in *; apply in_seq in Hk; apply in_seq in Hb; unfold hs_read; rd; [|reflexivity].
    exact (RnnFootSlots.range_le dims dirs Dirs G HG _ _ _ (range_hpos dims Ok dirs Dirs G HG _ _ Tid Blk Dot b k ltac:(lia) ltac:(lia)) ExtHS).
  - apply in_flat_map in Hin; destruct Hin as [b [Hb Hin]]; destruct Hin as [<-|[]]; unfold row_list in Hb; apply in_seq in Hb.
    unfold part_write; wr.
    + rewrite ExtPART; exact (range_pidx_geometry dims Ok dirs Dirs G HG _ _ Tid Blk Dot b ltac:(lia)).
    + split; [reflexivity|split; [exact Dot|exists b; split; [lia|reflexivity]]].
Qed.

Theorem slots2 : forall e, In e (events2 dims G cfg limits launch desc dom base M0 F1 F2) -> slot dims G cfg limits launch desc ext dom base 2 e.
Proof.
  intros e Hin; unfold events2, seg3_events in Hin.
  destruct (v_pa dims tid) eqn:Pa; [|destruct Hin].
  apply in_app_or in Hin; destruct Hin as [Hin|[<-|[]]].
  - apply in_flat_map in Hin; destruct Hin as [q [Hq Hin]]; destruct Hin as [<-|[]]; apply in_seq in Hq.
    unfold seg3_read; rd; [|reflexivity].
    rewrite ExtPART; exact (range_pbase_geometry dims Ok dirs Dirs G HG _ _ Tid Blk Pa q ltac:(lia)).
  - unfold seg3_write; wr.
    + rewrite ExtACT; eapply range_act_geometry;eauto.
    + split; [reflexivity|split; [exact Pa|reflexivity]].
Qed.

Theorem slots3 : forall e, In e (events3 dims G cfg limits launch desc dom base M0 F1 F3) -> slot dims G cfg limits launch desc ext dom base 3 e.
Proof.
  intros e Hin;unfold events3,RnnGruSeg4.seg4_events in Hin;destruct (v_pb dims tid) eqn:Pb;[|destruct Hin].
  apply in_app_or in Hin as [Hin|Hin].
  - apply in_flat_map in Hin as [g [Hg [<-|[]]]];apply in_seq in Hg;unfold RnnGruSeg4.seg4_read;rd;[|left;reflexivity].
    rewrite ExtACT;exact (range_abase_geometry dims Ok dirs Dirs G HG _ _ Tid Blk Pb g ltac:(rewrite G3;lia)).
  - destruct Hin as [<-|[<-|Hin]].
    + unfold gru_hidden_event;rd;[|right;reflexivity].
      destruct (hidden_transfer_cover dims Ok dirs Dirs G HG _ _ Tid Blk Pb) as (t & r & l & W & R & L & A & _ & _ & P).
      rewrite <-P;eapply (RnnFootSlots.range_le dims dirs Dirs G HG);[eapply range_hsi;eauto|exact ExtHS].
    + unfold RnnGruSeg4.seg4_write;wr;[|split;[exact Pb|left;split;reflexivity]].
      eapply (RnnFootSlots.range_le dims dirs Dirs G HG);[eapply range_outw;eauto|exact ExtOUT].
    + destruct (v_last dims G);[destruct Hin as [<-|[]]|destruct Hin];unfold RnnGruSeg4.seg4_write;wr.
      * eapply (RnnFootSlots.range_le dims dirs Dirs G HG);[eapply range_cidx;eauto|exact ExtHN].
      * split;[exact Pb|right;split;[right;reflexivity|reflexivity]].
Qed.

(** ** The stores that initialize the shared words *)
Theorem writer0 : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> v_ok dims tid r = true ->
  stores_at cfg limits launch desc dom base (events0 dims G cfg limits launch desc dom base M0 F1) id_hs (v_hsi dims tid r l).
Proof.
  intros r l Hr Hl Okr; do 3 eexists; split; [|reflexivity].
  unfold events0, gru_seg1_events; apply in_or_app; right; do 3 (apply in_or_app; right).
  apply in_flat_map; exists r; split; [unfold round_list; apply in_seq; lia|].
  unfold store_events; rewrite Okr; apply in_map_iff; exists l; split; [reflexivity|unfold lane_list; apply in_seq; lia].
Qed.
Theorem writer1 : v_dot dims tid = true -> forall b, (b < r_br dims)%nat ->
  stores_at cfg limits launch desc dom base (events1 dims cfg limits launch desc dom base M0 F1) id_part (v_pidx dims tid b).
Proof.
  intros Dot b Hb; do 3 eexists; split; [|reflexivity].
  unfold events1, seg2_events; rewrite Dot; apply in_or_app; right; unfold part_events.
  apply in_flat_map; exists b; split; [unfold row_list; apply in_seq; lia|left; reflexivity].
Qed.
Theorem writer2 : v_pa dims tid = true -> stores_at cfg limits launch desc dom base (events2 dims G cfg limits launch desc dom base M0 F1 F2) id_act tid.
Proof.
  intros Pa; do 3 eexists; split; [|reflexivity].
  unfold events2, seg3_events; rewrite Pa; apply in_or_app; right; left; reflexivity.
Qed.
End Slots.

(** Between transfer and the GRU cell, writes target only the partial sums
    and activations.  The launch's scratch partition separates both from hs. *)
Lemma middle_write_allocation : forall dims G cfg limits launch desc ext dom base p e,
  (p = 1%nat \/ p = 2%nat) ->
  slot dims G cfg limits launch desc ext dom base p e ->
  event_mode e = WriteAccess ->
  event_allocation e = view_allocation (desc id_part) \/
  event_allocation e = view_allocation (desc id_act).
Proof.
  intros dims G cfg limits launch desc ext dom base p e Phase
    (k & pos & mode & value & bytes & -> & _ & _ & W & _) Mode.
  cbn [word_event event_mode] in Mode;subst mode.
  destruct (W eq_refl) as [_ Slot].
  destruct Phase as [-> | ->];cbn [wslot] in Slot;destruct Slot as [-> _];auto.
Qed.

Lemma hidden_word_preserved : forall memory events id pos bytes,
  (forall e, In e events -> event_mode e=WriteAccess -> event_allocation e<>id) ->
  word_at memory id pos bytes ->
  word_at (apply_writes memory events) id pos bytes.
Proof.
  intros memory events id pos bytes Apart Word;apply word_untouched;[|exact Word].
  intros i Bound;unfold cell_writes;induction events as [|e tail IH];[reflexivity|].
  cbn [filter];unfold writes_cell,access_writes,covers_cell at 1.
  destruct (event_mode e) eqn:Mode;cbn [andb].
  - apply IH;intros x Inside;apply Apart;right;exact Inside.
  - assert (E:Nat.eqb (event_allocation e) id=false).
    { apply Nat.eqb_neq;apply Apart;[left;reflexivity|exact Mode]. }
    rewrite E;cbn [andb];apply IH;intros x Inside;apply Apart;right;exact Inside.
Qed.
