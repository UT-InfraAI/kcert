(** * [rnn_ok G -> rnn_ok (S G)] from the planned writes of a phase (milestone 9, LSTM)

    The form M8 supplies ([phase_plans_ok]): the finished memory [F] is byte-equivalent to [apply_writes M evs],
    [evs] the planned events in phase order. [rnn_ok_step_writes] is [rnn_ok_step] with its memory hypotheses
    stated over [evs], carrying M10's allocation hypotheses:
    - every write of [evs] is to one of the written allocations [written] (out, cn, hn and the scratch), and no
      input allocation (W_hh, b_hh, gx, h0, c0) is among them ([NoDup] of [written] is not needed here);
    - every write to [out] is a 4-byte word write at one of the phase's out positions
      [rn_out_index (rn_time d G) b d j];
    - the writes covering the out word and the cn word of (d, b, j) are exactly one word write each, of the
      bytes of [hout d b j] / [cout d b j], whose values [phase_chain] identifies with [rn_run (S G)]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence AddressBinding AccessEvents Ordering.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import Barrier.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory WordCells PhasePlan PhaseCertificate.
From Kcert.Analyses.grid Require Import GridStructure GridPhases GridPhasePlan.
From Kcert.Analyses.grid Require Import RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnRun RnnRun2 RnnLinkCell RnnValue.
Import ListNotations.
Open Scope nat_scope.

Lemma filter_none : forall (A : Type) (f : A -> bool) l, (forall x, In x l -> f x = false) -> filter f l = [].
Proof.
  intros A f l None; induction l as [|x l IH]; [reflexivity|]; cbn [filter].
  rewrite (None x (or_introl eq_refl)); apply IH; intros y Hy; apply None; right; exact Hy.
Qed.

Section Step.
Variable hw : fp32_hardware_functions.
Variable kd : RnnKernel.rnn_dims.
Hypothesis Checks : rnn_body_checks kd = true.
Variable sd : RnnStep.rnn_dims.
Hypothesis Gates : rn_gates sd = 4.
Variable cell : rnn_cell.
Hypothesis Link : rnn_link kd cell.
Variables w bias gx h0w c0w : nat -> Z.
Hypothesis Valid : forall i, word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0w i) /\ word_valid (c0w i).
Variable cfg : byte_memory_config.
Variables (aw ab agx ah0 ac0 aout acn : nat) (written : list nat) (M0 : byte_memory).
Local Notation ok := (rnn_ok hw sd cell w bias gx h0w c0w cfg aw ab agx ah0 ac0 aout acn M0).
Local Notation NH := (rn_hidden sd).
Local Notation NB := (rn_batch sd).
Local Notation ND := (rn_dirs sd).
Local Notation pos_out G d b j := (Z.of_nat (rn_out_index sd (rn_time sd d G) b d j)).
Local Notation pos_cn d b j := (Z.of_nat (rn_state_index sd d b j)).

Definition single_word_write (evs : list byte_access_event) (a : nat) (p : Z) (bytes : list Z) : Prop :=
  exists owner dom base value, forall index, index < 4 ->
    cell_writes a (4 * p + Z.of_nat index) evs = [word_event owner WriteAccess a dom base p value bytes].

Theorem rnn_ok_step_writes : forall G M F evs (hout cout : nat -> nat -> nat -> Z), G < rn_steps sd -> ok G M ->
  (forall d b j, d < ND -> b < NB -> j < NH ->
    hout d b j = fst (rn_run hw sd cell w bias gx (S G) (rn_initial sd h0w) (rn_initial sd c0w)) d b j /\
    cout d b j = snd (rn_run hw sd cell w bias gx (S G) (rn_initial sd h0w) (rn_initial sd c0w)) d b j) ->
  byte_memory_equiv F (apply_writes M evs) ->
  M aout <> None -> M acn <> None ->
  (forall e, In e evs -> access_writes e = true -> In (event_allocation e) written) ->
  (forall a, In a [aw; ab; agx; ah0; ac0] -> ~ In a written) ->
  (forall e, In e evs -> access_writes e = true -> event_allocation e = aout ->
    length (event_bytes e) = 4 /\ exists d b j, d < ND /\ b < NB /\ j < NH /\ event_offset e = (4 * pos_out G d b j)%Z) ->
  (forall d b j, d < ND -> b < NB -> j < NH ->
    single_word_write evs aout (pos_out G d b j) (flat_store_bytes cfg (hout d b j)) /\
    single_word_write evs acn (pos_cn d b j) (flat_store_bytes cfg (cout d b j))) ->
  ok (S G) F.
Proof.
  intros G M F evs hout cout LG OkM Chain Equiv Pout Pcn OnlyWritten Inputs OutPos Single.
  apply (rnn_ok_step hw sd Gates cell w bias gx h0w c0w cfg aw ab agx ah0 ac0 aout acn M0 G M F hout cout LG OkM Chain).
  - intros d b j Ld Lb Lj; destruct (Single d b j Ld Lb Lj) as [[o1 [m1 [b1 [v1 S1]]]] [o2 [m2 [b2 [v2 S2]]]]].
    destruct (store_bytes_shape cfg (hout d b j)) as [Lh Vh]; destruct (store_bytes_shape cfg (cout d b j)) as [Lc Vc].
    split; apply (word_at_equiv _ F _ _ _ Equiv); eapply word_written; eassumption.
  - intros p bs NotPhase Word; apply (word_at_equiv _ F _ _ _ Equiv); apply word_untouched; [|exact Word].
    intros index Lt; unfold cell_writes; apply filter_none; intros e He.
    destruct (writes_cell e aout (4 * Z.of_nat p + Z.of_nat index)) eqn:Wc; [|reflexivity]; exfalso.
    unfold writes_cell, covers_cell in Wc; apply andb_true_iff in Wc as [Wr Cov].
    apply andb_true_iff in Cov as [Cov Hi]; apply andb_true_iff in Cov as [Ea Lo].
    apply Nat.eqb_eq in Ea; apply Z.leb_le in Lo; apply Z.ltb_lt in Hi.
    destruct (OutPos e He Wr Ea) as [Len [d [b [j [Ld [Lb [Lj Off]]]]]]].
    rewrite Len, Off in *; apply (NotPhase d b j Ld Lb Lj); lia.
  - intros a p bs Input Word; apply (word_at_equiv _ F _ _ _ Equiv); apply word_untouched; [|exact Word].
    intros index Lt; unfold cell_writes; apply filter_none; intros e He.
    destruct (writes_cell e a (4 * p + Z.of_nat index)) eqn:Wc; [|reflexivity]; exfalso.
    unfold writes_cell, covers_cell in Wc; apply andb_true_iff in Wc as [Wr Cov].
    apply andb_true_iff in Cov as [Cov _]; apply andb_true_iff in Cov as [Ea _]; apply Nat.eqb_eq in Ea.
    apply (Inputs a Input); rewrite <- Ea; exact (OnlyWritten e He Wr).
  - exact (memory_headers_equal_trans' _ _ _ (apply_writes_headers evs M) (headers_equiv _ _ Equiv)).
Qed.

(** The write facts of one phase's planned events [evs] (what M8's plans give), with the out / cn words [hout] /
    [cout] of the composed sub-phases ([phase_chain]). *)
Definition phase_writes_ok (G : nat) (M : byte_memory) (evs : list byte_access_event) : Prop :=
  exists hout cout : nat -> nat -> nat -> Z,
  (forall d b j, d < ND -> b < NB -> j < NH ->
    hout d b j = fst (rn_run hw sd cell w bias gx (S G) (rn_initial sd h0w) (rn_initial sd c0w)) d b j /\
    cout d b j = snd (rn_run hw sd cell w bias gx (S G) (rn_initial sd h0w) (rn_initial sd c0w)) d b j) /\
  M aout <> None /\ M acn <> None /\
  (forall e, In e evs -> access_writes e = true -> In (event_allocation e) written) /\
  (forall e, In e evs -> access_writes e = true -> event_allocation e = aout ->
    length (event_bytes e) = 4 /\ exists d b j, d < ND /\ b < NB /\ j < NH /\ event_offset e = (4 * pos_out G d b j)%Z) /\
  (forall d b j, d < ND -> b < NB -> j < NH ->
    single_word_write evs aout (pos_out G d b j) (flat_store_bytes cfg (hout d b j)) /\
    single_word_write evs acn (pos_cn d b j) (flat_store_bytes cfg (cout d b j))).

(** [phase_plans_ok] (GridPhasePlan) for the invariant [rnn_ok], from a valid plan per phase whose planned
    sequence has the write facts. *)
Theorem rnn_phase_plans_ok : forall spec settings capabilities participants phase_op,
  (forall a, In a [aw; ab; agx; ah0; ac0] -> ~ In a written) ->
  (forall G M c0, G < rn_steps sd -> ok G M ->
    initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0 ->
    exists plan, phase_plan_valid (collective_settings c0) (collective_threads c0) (collective_memory c0) plan /\
      phase_writes_ok G M (plan_sequence c0 plan)) ->
  phase_plans_ok spec settings capabilities participants phase_op (rn_steps sd) ok.
Proof.
  intros spec settings capabilities participants phase_op Inputs Plans G M c0 LG OkM Init.
  destruct (Plans G M c0 LG OkM Init) as [plan [PValid [hout [cout [Chain [Pout [Pcn [Only [OutPos Single]]]]]]]]].
  exists plan; split; [exact PValid|]; intros final Equiv.
  exact (rnn_ok_step_writes G M final _ hout cout LG OkM Chain Equiv Pout Pcn Only Inputs OutPos Single).
Qed.
End Step.
