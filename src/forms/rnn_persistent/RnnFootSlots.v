(** * Footprints of one thread, block phase by block phase (milestone 8, LSTM)

    Every event of a thread's block phase [p] ([events0] .. [events3] of [RnnPhaseThread]) is a word access
    [word_event owner mode (alloc k) (dom k) (base k) pos _ _] to one of the eleven views [k], inside the view
    ([0 <= pos < ext k]), and:

    - phase 0 reads W_hh, b_hh, gx, h0, c0 anywhere, [cn] only at the thread's own cell [cidx] (from phase 1
      of the launch on) and [out] only at row [tp] of its direction; it writes only [hs], at [v_hsi r l];
    - phase 1 reads only [hs]; writes only [part], at [v_pidx b] (dot lanes);
    - phase 2 reads only [part]; writes only [act], at [tid] (gate lanes);
    - phase 3 reads only [act]; writes [out] at [trow + ocol], [cn] and [hn] at [cidx] (cell lanes).

    Every write stores [flat_store_bytes] of a word ([wslot] / [rslot], [slot], [slots0] .. [slots3]). *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext AccessEvents.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv RnnPrologue2 RnnPrologue3 RnnPrologue4
  RnnSeg1 RnnSeg2 RnnSeg3 RnnSeg4 RnnPhaseLayout RnnPhaseThread.
Import ListNotations.
Open Scope Z_scope.

Section Slots.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_dims_ok dims.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation D := (z dirs).
Hypothesis GXB : z (rd_gx_b dims) = D * (4 * H).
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
Hypothesis ExtPART : ext id_part = 4 * U * B * SL.
Hypothesis ExtACT : ext id_act = 4 * U * B.
Variables (M0 F1 F2 F3 : byte_memory).

Definition rslot (p : nat) (k : nat) (pos : Z) : Prop :=
  match p with
  | O => In k [id_whh; id_bhh; id_gx; id_h0; id_c0] \/
      (k = id_cn /\ v_pb dims tid = true /\ v_first G = false /\ pos = v_cidx dims tid blk) \/
      (k = id_out /\ v_first G = false /\ exists r l, (r < r_rounds dims)%nat /\ (l < 4)%nat /\ v_ok dims tid r = true /\
         pos = v_oi dims tid blk G r l)
  | 1%nat => k = id_hs
  | 2%nat => k = id_part
  | _ => k = id_act \/ k = id_hs
  end.
Definition wslot (p : nat) (k : nat) (pos : Z) : Prop :=
  match p with
  | O => k = id_hs /\ exists r l, (r < r_rounds dims)%nat /\ (l < 4)%nat /\ v_ok dims tid r = true /\ pos = v_hsi dims tid r l
  | 1%nat => k = id_part /\ v_dot dims tid = true /\ exists b, (b < r_br dims)%nat /\ pos = v_pidx dims tid b
  | 2%nat => k = id_act /\ v_pa dims tid = true /\ pos = tid
  | _ => v_pb dims tid = true /\ ((k = id_out /\ pos = v_trow dims blk G + v_ocol dims tid blk) \/
      ((k = id_cn \/ k = id_hn) /\ pos = v_cidx dims tid blk))
  end.
Definition slot (p : nat) (e : byte_access_event) : Prop :=
  exists k pos mode value bytes, e = word_event owner mode (view_allocation (desc k)) (dom k) (base k) pos value bytes /\
    In k view_ids /\ 0 <= pos < ext k /\
    (mode = WriteAccess -> (exists raw, bytes = flat_store_bytes cfg raw) /\ wslot p k pos) /\
    (mode = ReadAccess -> rslot p k pos).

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

Lemma range_le : forall a b c, 0 <= a < b -> b <= c -> 0 <= a < c.
Proof. lia. Qed.

Theorem slots0 : forall e, In e (events0 dims G cfg limits launch desc dom base M0 F1) -> slot 0 e.
Proof.
  intros e Hin; unfold events0, prologue_events, weight_events, bias_events, seg1_events, gx_events, c_events, load_events,
    store_events in Hin.
  repeat (apply in_app_or in Hin; destruct Hin as [Hin|Hin]).
  - destruct (v_dot dims tid) eqn:Dot; [|destruct Hin]; apply in_map_iff in Hin; destruct Hin as [k [<- Hk]].
    unfold ks_list in Hk; apply in_seq in Hk; unfold w_event; rd; [|left; cbn; tauto].
    exact (range_le _ _ _ (range_w dims Ok _ _ dirs Tid Blk Dirs k ltac:(lia)) ExtW).
  - destruct (v_pa dims tid) eqn:Pa; [|destruct Hin]; destruct Hin as [<-|[]]; unfold b_event; rd; [|left; cbn; tauto].
    exact (range_le _ _ _ (range_b dims Ok _ _ dirs Tid Blk Dirs Pa) ExtB).
  - destruct (v_pa dims tid) eqn:Pa; [|destruct Hin]; destruct Hin as [<-|[]]; unfold read_event; rd; [|left; cbn; tauto].
    exact (range_le _ _ _ (range_gx dims Ok dirs Dirs GXB GXT G HG _ _ Tid Blk Pa) ExtGX).
  - destruct (v_pb dims tid) eqn:Pb; [|destruct Hin]; destruct (v_first G) eqn:First; destruct Hin as [<-|[]]; unfold read_event; rd.
    + exact (range_le _ _ _ (range_cidx dims Ok dirs Dirs G HG _ _ Tid Blk Pb) ExtC0).
    + left; cbn; tauto.
    + exact (range_le _ _ _ (range_cidx dims Ok dirs Dirs G HG _ _ Tid Blk Pb) ExtCN).
    + right; left; repeat split; assumption.
  - apply in_flat_map in Hin; destruct Hin as [r [Hr Hin]]; unfold round_list in Hr; apply in_seq in Hr.
    destruct (v_ok dims tid r) eqn:Okr; [|destruct Hin]; destruct (v_first G) eqn:First;
      apply in_map_iff in Hin; destruct Hin as [l [<- Hl]]; unfold lane_list in Hl; apply in_seq in Hl; unfold read_event; rd.
    + exact (range_le _ _ _ (range_h0i dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr ltac:(lia)) ExtH0).
    + left; cbn; tauto.
    + exact (range_le _ _ _ (range_oi dims Ok dirs Dirs OUTB OUTT G HG _ _ Tid Blk First r l Okr ltac:(lia)) ExtOUT).
    + right; right; split; [reflexivity|split; [exact First|exists r, l; repeat split; try lia; exact Okr]].
  - apply in_flat_map in Hin; destruct Hin as [r [Hr Hin]]; unfold round_list in Hr; apply in_seq in Hr.
    destruct (v_ok dims tid r) eqn:Okr; [|destruct Hin];
      apply in_map_iff in Hin; destruct Hin as [l [<- Hl]]; unfold lane_list in Hl; apply in_seq in Hl; unfold hs_event; wr.
    + exact (range_le _ _ _ (range_hsi dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr ltac:(lia)) ExtHS).
    + split; [reflexivity|exists r, l; repeat split; try lia; exact Okr].
Qed.

Theorem slots1 : forall e, In e (events1 dims cfg limits launch desc dom base M0 F1) -> slot 1 e.
Proof.
  intros e Hin; unfold events1, seg2_events, chain_events, part_events in Hin.
  destruct (v_dot dims tid) eqn:Dot; [|destruct Hin].
  apply in_app_or in Hin; destruct Hin as [Hin|Hin].
  - apply in_flat_map in Hin; destruct Hin as [k [Hk Hin]]; apply in_flat_map in Hin; destruct Hin as [b [Hb Hin]].
    destruct Hin as [<-|[]]; unfold ks_list, row_list in *; apply in_seq in Hk; apply in_seq in Hb; unfold hs_read; rd; [|reflexivity].
    exact (range_le _ _ _ (range_hpos dims Ok dirs Dirs G HG _ _ Tid Blk Dot b k ltac:(lia) ltac:(lia)) ExtHS).
  - apply in_flat_map in Hin; destruct Hin as [b [Hb Hin]]; destruct Hin as [<-|[]]; unfold row_list in Hb; apply in_seq in Hb.
    unfold part_write; wr.
    + rewrite ExtPART; exact (range_pidx dims Ok dirs Dirs G HG _ _ Tid Blk Dot b ltac:(lia)).
    + split; [reflexivity|split; [exact Dot|exists b; split; [lia|reflexivity]]].
Qed.

Theorem slots2 : forall e, In e (events2 dims G cfg limits launch desc dom base M0 F1 F2) -> slot 2 e.
Proof.
  intros e Hin; unfold events2, seg3_events in Hin.
  destruct (v_pa dims tid) eqn:Pa; [|destruct Hin].
  apply in_app_or in Hin; destruct Hin as [Hin|[<-|[]]].
  - apply in_flat_map in Hin; destruct Hin as [q [Hq Hin]]; destruct Hin as [<-|[]]; apply in_seq in Hq.
    unfold seg3_read; rd; [|reflexivity].
    rewrite ExtPART; exact (range_pbase dims Ok dirs Dirs G HG _ _ Tid Blk Pa q ltac:(lia)).
  - unfold seg3_write; wr.
    + rewrite ExtACT; exact (range_act dims Ok dirs Dirs G HG _ _ Tid Blk Pa).
    + split; [reflexivity|split; [exact Pa|reflexivity]].
Qed.

Theorem slots3 : forall e, In e (events3 dims G cfg limits launch desc dom base M0 F1 F3) -> slot 3 e.
Proof.
  intros e Hin; unfold events3, seg4_events in Hin.
  destruct (v_pb dims tid) eqn:Pb; [|destruct Hin].
  apply in_app_or in Hin; destruct Hin as [Hin|Hin].
  - apply in_flat_map in Hin; destruct Hin as [g [Hg Hin]]; destruct Hin as [<-|[]]; apply in_seq in Hg.
    unfold seg4_read; rd; [|left;reflexivity].
    rewrite ExtACT; exact (range_abase dims Ok dirs Dirs G HG _ _ Tid Blk Pb g ltac:(lia)).
  - pose proof (range_cidx dims Ok dirs Dirs G HG _ _ Tid Blk Pb) as RC.
    destruct Hin as [<-|[<-|Hin]]; [| |destruct (v_last dims G); [destruct Hin as [<-|[]]|destruct Hin]]; unfold seg4_write; wr.
    + exact (range_le _ _ _ (range_outw dims Ok dirs Dirs OUTB OUTT G HG _ _ Tid Blk Pb) ExtOUT).
    + split; [exact Pb|left; split; reflexivity].
    + exact (range_le _ _ _ RC ExtCN).
    + split; [exact Pb|right; split; [left; reflexivity|reflexivity]].
    + exact (range_le _ _ _ RC ExtHN).
    + split; [exact Pb|right; split; [right; reflexivity|reflexivity]].
Qed.

(** ** The stores that initialize the shared words *)
Definition stores_at (events : list byte_access_event) (k : nat) (pos : Z) : Prop :=
  exists e value raw, In e events /\
    e = word_event owner WriteAccess (view_allocation (desc k)) (dom k) (base k) pos value (flat_store_bytes cfg raw).
Theorem writer0 : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> v_ok dims tid r = true ->
  stores_at (events0 dims G cfg limits launch desc dom base M0 F1) id_hs (v_hsi dims tid r l).
Proof.
  intros r l Hr Hl Okr; do 3 eexists; split; [|reflexivity].
  unfold events0, seg1_events; apply in_or_app; right; do 3 (apply in_or_app; right).
  apply in_flat_map; exists r; split; [unfold round_list; apply in_seq; lia|].
  unfold store_events; rewrite Okr; apply in_map_iff; exists l; split; [reflexivity|unfold lane_list; apply in_seq; lia].
Qed.
Theorem writer1 : v_dot dims tid = true -> forall b, (b < r_br dims)%nat ->
  stores_at (events1 dims cfg limits launch desc dom base M0 F1) id_part (v_pidx dims tid b).
Proof.
  intros Dot b Hb; do 3 eexists; split; [|reflexivity].
  unfold events1, seg2_events; rewrite Dot; apply in_or_app; right; unfold part_events.
  apply in_flat_map; exists b; split; [unfold row_list; apply in_seq; lia|left; reflexivity].
Qed.
Theorem writer2 : v_pa dims tid = true -> stores_at (events2 dims G cfg limits launch desc dom base M0 F1 F2) id_act tid.
Proof.
  intros Pa; do 3 eexists; split; [|reflexivity].
  unfold events2, seg3_events; rewrite Pa; apply in_or_app; right; left; reflexivity.
Qed.
End Slots.
