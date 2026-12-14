(** * Values of one phase and the invariant [Ok G] (milestone 9, LSTM)

    [rnn_ok G M] is the invariant of the M10 interface ([analyses/grid/RnnStep.v], "What M9 consumes"), over the
    allocation ids of the kernel's views: for [g < G] the out words at time [rn_time d g] are
    [fst (rn_run (S g))]; for [G > 0] the cn words are [snd (rn_run G)] (at [G = 0] the kernel reads [c0], not
    [cn], so the launch memory need not hold anything in [cn]: this is the only difference to the interface's
    wording); the five inputs hold the caller words; the headers are the launch memory's (so every view fact
    of the launch carries to each phase, [view_at_headers]).

    - [rnn_ok_start]: [rnn_ok 0] of the launch memory.
    - The words a phase reads, under [rnn_ok G M]: [ok_input_word] (W_hh, b_hh, gx words = the caller's),
      [ok_hprev_word] (h_{t-1}: [h0] at phase 0, else [out[rn_time d (G-1)]], = [fst (rn_run G)]),
      [ok_cold_word] (c: [c0] at phase 0, else [cn], = [snd (rn_run G)]).
    - [phase_chain]: the words the sub-phases write, composed. If the hs words the dot threads read are
      [h = fst (rn_run G)], the part words are the [s_chain] form over them ([seg2]), the act words are the
      [seg3_act] form (slice sum, [+ b_hh], gate body [rd_act (g =? 2)] on gh and the gx word), and the out / cn
      words are the [seg4_h] / [seg4_c] form (cell body on the four act words and [c = snd (rn_run G)]), then
      the out / cn words are [fst] / [snd] of [rn_step G (rn_run G)] = [rn_run (S G)].
    - [rnn_ok_step]: [rnn_ok G M -> rnn_ok (S G) F] for any memory [F] holding those out / cn words at the
      phase's positions, keeping every other out word and every input word, with the headers of [M]: the
      abstract form of "the finished memory is the ordered application of the planned writes, which write
      only out[t], cn, hn and the scratch" (M8). [word_at_equiv] / [headers_equiv] transfer word facts and
      headers through [byte_memory_equiv] (the form [phase_plans_ok] gives the finished memory in).
    - [rn_run_valid]: every word of [rn_run] is a valid FP32 word (for valid caller words, the link and the
      kernel-side body checks), which is what makes the stored bytes load back as the same words. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingCompute FloatingOps RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence AddressBinding OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory WordCells.
From Kcert.Analyses.grid Require Import RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun2 RnnBody RnnLinkBody RnnLinkCell.
Import ListNotations.
Open Scope nat_scope.

(** ** Words and memory *)
Lemma load_store_word : forall cfg x, word_valid x -> load_word cfg (flat_store_bytes cfg x) = x.
Proof.
  intros cfg x V; destruct (load_stored_raw cfg x V) as [E _]; rewrite flat_load_word in E; unfold wordb in E.
  injection E as E; exact E.
Qed.
Lemma word_at_functional : forall M a p b1 b2, word_at M a p b1 -> word_at M a p b2 -> b1 = b2.
Proof. intros M a p b1 b2 [x [F1 R1]] [y [F2 R2]]; rewrite F1 in F2; injection F2 as <-; congruence. Qed.
Lemma word_at_load : forall cfg M a p x bs, word_valid x -> word_at M a p (flat_store_bytes cfg x) -> word_at M a p bs ->
  load_word cfg bs = x.
Proof. intros cfg M a p x bs V W1 W2; rewrite <- (word_at_functional _ _ _ _ _ W1 W2); exact (load_store_word cfg x V). Qed.

Lemma word_at_equiv : forall M F a p bs, byte_memory_equiv F M -> word_at M a p bs -> word_at F a p bs.
Proof.
  intros M F a p bs E W; apply word_at_cells in W as [Present [Len [Valid Cells]]]; apply cells_word_at; unfold word_cells.
  specialize (E a); unfold phase_cell in *; destruct (F a) as [x|], (M a) as [y|]; try contradiction; try (exfalso; apply Present; reflexivity).
  split; [discriminate|split; [exact Len|split; [exact Valid|]]].
  intros index Below; rewrite <- (Cells index Below); exact (proj2 E _).
Qed.
Lemma headers_equiv : forall M F, byte_memory_equiv F M -> memory_headers_equal M F.
Proof.
  intros M F E id; specialize (E id); destruct (F id) as [x|], (M id) as [y|]; try contradiction; [|reflexivity].
  cbn [option_map]; f_equal; symmetry; exact (proj1 E).
Qed.

Lemma fold_left_ext_seq : forall (f g : Z -> nat -> Z) n a, (forall acc k, k < n -> f acc k = g acc k) ->
  fold_left f (seq 0 n) a = fold_left g (seq 0 n) a.
Proof.
  intros f g n a Same; revert a; induction n as [|n IH]; intros a; [reflexivity|].
  rewrite !seq_S, !fold_left_app; cbn [fold_left]; rewrite IH by (intros; apply Same; lia); apply Same; lia.
Qed.

Lemma fma_word_valid : forall a b c, word_valid (gt_fma_word a b c).
Proof.
  intros a b c; unfold word_valid, gt_fma_word.
  destruct (floating_compute_fma Binary32 NearestEven a b c) eqn:E; [|lia].
  apply floating_compute_fma_valid in E; unfold floating_raw_valid in E; change (floating_capacity Binary32) with (2^32)%Z in E; lia.
Qed.

Section Value.
Variable hw : fp32_hardware_functions.
Variable kd : RnnKernel.rnn_dims.
Hypothesis Checks : rnn_body_checks kd = true.
Variable sd : RnnStep.rnn_dims.
Hypothesis Gates : rn_gates sd = 4.
Variable cell : rnn_cell.
Hypothesis Link : rnn_link kd cell.
Variables w bias gx h0w c0w : nat -> Z.
Hypothesis Valid : forall i, word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0w i) /\ word_valid (c0w i).
Local Notation NH := (rn_hidden sd).
Local Notation NB := (rn_batch sd).
Local Notation ND := (rn_dirs sd).
Local Notation NS := (rn_slices sd).
Local Notation KS := (rn_ks sd).
Local Notation h0s := (rn_initial sd h0w).
Local Notation c0s := (rn_initial sd c0w).
Local Notation run := (rn_run hw sd cell w bias gx).
Definition cell_inputs := map id_aval (seq 0 4) ++ [id_cold].

Lemma gate_valid : forall g gh gx', word_valid (bd_body_word hw (rd_act kd g) (combine [id_gh; id_agx] [gh; gx']) (rd_act_out kd g)) \/
  ~ (word_valid gh /\ word_valid gx').
Proof.
  intros g gh gx'; destruct (Z.le_gt_cases 0 gh), (Z.le_gt_cases 0 gx'); try (right; unfold word_valid; lia).
  destruct (Z.lt_ge_cases gh (2^32)), (Z.lt_ge_cases gx' (2^32)); try (right; unfold word_valid; lia).
  left; destruct (body_act_ok hw kd Checks g) as [_ [_ [_ [_ [_ Evals]]]]].
  destruct (Evals [gh; gx'] eq_refl ltac:(intros x [<-|[<-|[]]]; unfold word_valid; lia)) as [penv [E Outs]].
  destruct (Outs (rd_act_out kd g) ltac:(left; reflexivity)) as [x [Ex Vx]].
  unfold bd_body_word; rewrite E; unfold bd_word; rewrite Ex; exact Vx.
Qed.
Lemma act_valid : forall g gh gx', word_valid gh -> word_valid gx' ->
  word_valid (bd_body_word hw (rd_act kd g) (combine [id_gh; id_agx] [gh; gx']) (rd_act_out kd g)).
Proof. intros g gh gx' A B; destruct (gate_valid g gh gx') as [V|N]; [exact V|exfalso; exact (N (conj A B))]. Qed.
Lemma cell_valid : forall acts c o, length acts = 4 -> (forall a, In a acts -> word_valid a) -> word_valid c ->
  In o [rd_cell_h kd; rd_cell_c kd] -> word_valid (bd_body_word hw (rd_cell kd) (combine cell_inputs (acts ++ [c])) o).
Proof.
  intros acts c o Len Va Vc Out; destruct (body_c_ok hw kd Checks) as [_ [_ [_ [_ [_ Evals]]]]].
  destruct (Evals (acts ++ [c]) ltac:(rewrite length_app, Len; reflexivity)
    ltac:(intros x Hx; apply in_app_or in Hx as [Hx|[<-|[]]]; [exact (Va x Hx)|exact Vc])) as [penv [E Outs]].
  destruct (Outs o Out) as [x [Ex Vx]]; unfold bd_body_word, cell_inputs; rewrite E; unfold bd_word; rewrite Ex; exact Vx.
Qed.

Lemma acts_link : forall (h : rn_state) g d b j,
  rn_acts hw sd cell w bias gx h g d b j = map (fun gate => bd_body_word hw (rd_act kd (Nat.eqb gate 2))
    (combine [id_gh; id_agx] [rn_gh sd w bias h d (gate*NH+j) b; rn_gx sd gx g d b j gate]) (rd_act_out kd (Nat.eqb gate 2))) (seq 0 4).
Proof.
  intros h g d b j; unfold rn_acts; rewrite Gates; apply map_ext_in; intros gate Inside; apply in_seq in Inside.
  unfold rn_act; apply (gate_word_link hw kd Checks cell Link); [lia|apply add_word_valid|unfold rn_gx; apply Valid].
Qed.
Lemma acts_valid : forall h g d b j a, In a (rn_acts hw sd cell w bias gx h g d b j) -> word_valid a.
Proof.
  intros h g d b j a Inside; rewrite acts_link in Inside; apply in_map_iff in Inside as [gate [<- _]].
  apply act_valid; [apply add_word_valid|unfold rn_gx; apply Valid].
Qed.
Lemma acts_length : forall h g d b j, length (rn_acts hw sd cell w bias gx h g d b j) = 4.
Proof. intros; unfold rn_acts; rewrite length_map, length_seq; exact Gates. Qed.

Lemma step_h : forall g (h c : rn_state) d b j, fst (rn_step hw sd cell w bias gx g h c) d b j =
  bd_body_word hw (rd_cell kd) (combine cell_inputs (rn_acts hw sd cell w bias gx h g d b j ++ [c d b j])) (rd_cell_h kd).
Proof. intros; cbn [rn_step fst]; apply (cell_h_link hw kd cell Link); apply acts_length. Qed.
Lemma step_c : forall g (h c : rn_state) d b j, snd (rn_step hw sd cell w bias gx g h c) d b j =
  bd_body_word hw (rd_cell kd) (combine cell_inputs (rn_acts hw sd cell w bias gx h g d b j ++ [c d b j])) (rd_cell_c kd).
Proof. intros; cbn [rn_step snd]; apply (cell_c_link hw kd cell Link); apply acts_length. Qed.

(** Every word of the serial run is a valid FP32 word. *)
Theorem rn_run_valid : forall G d b j, word_valid (fst (run G h0s c0s) d b j) /\ word_valid (snd (run G h0s c0s) d b j).
Proof.
  induction G as [|G IH]; intros d b j; [cbn; unfold rn_initial; split; apply Valid|].
  cbn [rn_run]; destruct (run G h0s c0s) as [h c] eqn:E.
  rewrite step_h, step_c; split; apply cell_valid; try apply acts_length; try apply acts_valid;
    try exact (proj2 (IH d b j)); try (left; reflexivity); right; left; reflexivity.
Qed.
Lemma run_succ : forall G, run (S G) h0s c0s = rn_step hw sd cell w bias gx G (fst (run G h0s c0s)) (snd (run G h0s c0s)).
Proof. intros G; cbn [rn_run]; destruct (run G h0s c0s); reflexivity. Qed.

(** ** The words of one phase, composed *)
Section Chain.
Variable G : nat.
Local Notation h := (fst (run G h0s c0s)).
Local Notation c := (snd (run G h0s c0s)).
(** The words each sub-phase leaves in shared or global memory, by source coordinates: [hsw d b k] the hs word
    of (direction, batch row, column) the dot threads read; [partw d n b q] the partial of gate row [n],
    slice [q]; [actw d gate b j] the activation; [hout] / [cout] the out / cn words. *)
Variables (hsw : nat -> nat -> nat -> Z) (partw : nat -> nat -> nat -> nat -> Z) (actw : nat -> nat -> nat -> nat -> Z)
  (hout cout : nat -> nat -> nat -> Z).
Hypothesis Slices : NS * KS = NH.
Hypothesis HS : forall d b k, d < ND -> b < NB -> k < NH -> hsw d b k = h d b k.
Hypothesis PART : forall d n b q, d < ND -> b < NB -> n < 4 * NH -> q < NS ->
  partw d n b q = fold_left (fun acc k => gt_fma_word (w (rn_w_index sd d n (q*KS+k))) (hsw d b (q*KS+k)) acc) (seq 0 KS) 0%Z.
Hypothesis ACT : forall d gate b j, d < ND -> b < NB -> gate < 4 -> j < NH ->
  actw d gate b j = bd_body_word hw (rd_act kd (Nat.eqb gate 2))
    (combine [id_gh; id_agx]
      [gt_binary_word ComputeAdd (fold_left (fun acc q => gt_binary_word ComputeAdd acc (partw d (gate*NH+j) b q)) (seq 0 NS) 0%Z)
         (bias (rn_bias_index sd d (gate*NH+j)));
       gx (rn_gx_index sd (rn_time sd d G) b d (gate*NH+j))])
    (rd_act_out kd (Nat.eqb gate 2)).
Hypothesis OUT : forall d b j, d < ND -> b < NB -> j < NH ->
  hout d b j = bd_body_word hw (rd_cell kd) (combine cell_inputs (map (fun gate => actw d gate b j) (seq 0 4) ++ [c d b j])) (rd_cell_h kd).
Hypothesis CN : forall d b j, d < ND -> b < NB -> j < NH ->
  cout d b j = bd_body_word hw (rd_cell kd) (combine cell_inputs (map (fun gate => actw d gate b j) (seq 0 4) ++ [c d b j])) (rd_cell_c kd).

Lemma chain_acts : forall d b j, d < ND -> b < NB -> j < NH ->
  map (fun gate => actw d gate b j) (seq 0 4) = rn_acts hw sd cell w bias gx h G d b j.
Proof.
  intros d b j Ld Lb Lj; rewrite acts_link; apply map_ext_in; intros gate Inside; apply in_seq in Inside.
  rewrite ACT by lia; unfold rn_gh, rn_gx; f_equal; f_equal; f_equal; f_equal.
  apply fold_left_ext_seq; intros acc q Lq; f_equal; rewrite PART by nia; unfold rn_partial.
  apply fold_left_ext_seq; intros acc' k Lk; rewrite HS by nia; reflexivity.
Qed.

Theorem phase_chain : forall d b j, d < ND -> b < NB -> j < NH ->
  hout d b j = fst (run (S G) h0s c0s) d b j /\ cout d b j = snd (run (S G) h0s c0s) d b j.
Proof.
  intros d b j Ld Lb Lj; rewrite run_succ, step_h, step_c, OUT, CN, chain_acts by assumption; split; reflexivity.
Qed.
End Chain.

(** ** The invariant *)
Variable cfg : byte_memory_config.
Hypothesis HW : config_hardware cfg = hw.
Variables (aw ab agx ah0 ac0 aout acn : nat).
Variable M0 : byte_memory.
Local Notation N := (rn_rows sd).
Local Notation T := (rn_steps sd).
Definition words_at (M : byte_memory) (a extent : nat) (x : nat -> Z) :=
  forall i, i < extent -> word_at M a (Z.of_nat i) (flat_store_bytes cfg (x i)).

Definition rnn_ok (G : nat) (M : byte_memory) : Prop :=
  (forall g d b j, g < G -> d < ND -> b < NB -> j < NH ->
    word_at M aout (Z.of_nat (rn_out_index sd (rn_time sd d g) b d j)) (flat_store_bytes cfg (fst (run (S g) h0s c0s) d b j))) /\
  (0 < G -> forall d b j, d < ND -> b < NB -> j < NH ->
    word_at M acn (Z.of_nat (rn_state_index sd d b j)) (flat_store_bytes cfg (snd (run G h0s c0s) d b j))) /\
  words_at M aw (ND*N*NH) w /\ words_at M ab (ND*N) bias /\ words_at M agx (T*NB*ND*N) gx /\
  words_at M ah0 (ND*NB*NH) h0w /\ words_at M ac0 (ND*NB*NH) c0w /\
  memory_headers_equal M0 M.

Theorem rnn_ok_start :
  words_at M0 aw (ND*N*NH) w -> words_at M0 ab (ND*N) bias -> words_at M0 agx (T*NB*ND*N) gx ->
  words_at M0 ah0 (ND*NB*NH) h0w -> words_at M0 ac0 (ND*NB*NH) c0w -> rnn_ok 0 M0.
Proof.
  intros Ww Wb Wg Wh Wc; split; [intros; lia|split; [intros; lia|]].
  repeat (split; [assumption|]); intros id; reflexivity.
Qed.

(** *** The words a phase reads *)
Lemma words_load : forall M a extent x i bs, words_at M a extent x -> i < extent -> word_valid (x i) ->
  word_at M a (Z.of_nat i) bs -> load_word cfg bs = x i.
Proof. intros M a extent x i bs W L V B; exact (word_at_load cfg M a _ (x i) bs V (W i L) B). Qed.

Theorem ok_input_word : forall G M, rnn_ok G M -> forall bs,
  (forall i, i < ND*N*NH -> word_at M aw (Z.of_nat i) bs -> load_word cfg bs = w i) /\
  (forall i, i < ND*N -> word_at M ab (Z.of_nat i) bs -> load_word cfg bs = bias i) /\
  (forall i, i < T*NB*ND*N -> word_at M agx (Z.of_nat i) bs -> load_word cfg bs = gx i).
Proof.
  intros G M [_ [_ [Ww [Wb [Wg _]]]]] bs; split; [|split]; intros i L B.
  - exact (words_load M aw _ w i bs Ww L (proj1 (Valid i)) B).
  - exact (words_load M ab _ bias i bs Wb L (proj1 (proj2 (Valid i))) B).
  - exact (words_load M agx _ gx i bs Wg L (proj1 (proj2 (proj2 (Valid i)))) B).
Qed.

Definition hprev_source (G : nat) (d b k : nat) : nat * nat :=
  match G with O => (ah0, rn_state_index sd d b k) | S p => (aout, rn_out_index sd (rn_time sd d p) b d k) end.
Definition cold_source (G : nat) (d b j : nat) : nat * nat :=
  match G with O => (ac0, rn_state_index sd d b j) | S _ => (acn, rn_state_index sd d b j) end.

Lemma state_index_lt : forall d b j, d < ND -> b < NB -> j < NH -> rn_state_index sd d b j < ND*NB*NH.
Proof.
  intros d b j Ld Lb Lj; unfold rn_state_index.
  assert (A : d * NB + b < ND * NB) by nia.
  assert (Bd : (d * NB + b) * NH + j < (d * NB + b + 1) * NH) by nia.
  assert (C : (d * NB + b + 1) * NH <= ND * NB * NH) by nia.
  lia.
Qed.

Theorem ok_hprev_word : forall G M d b k bs, rnn_ok G M -> d < ND -> b < NB -> k < NH ->
  word_at M (fst (hprev_source G d b k)) (Z.of_nat (snd (hprev_source G d b k))) bs ->
  load_word cfg bs = fst (run G h0s c0s) d b k.
Proof.
  intros G M d b k bs [Out [_ [_ [_ [_ [Wh _]]]]]] Ld Lb Lk B; destruct G as [|p]; cbn [hprev_source fst snd] in B.
  - cbn [rn_run fst]; unfold rn_initial; exact (words_load M ah0 _ h0w _ bs Wh (state_index_lt d b k Ld Lb Lk) (proj1 (proj2 (proj2 (proj2 (Valid _))))) B).
  - exact (word_at_load cfg M _ _ _ bs (proj1 (rn_run_valid (S p) d b k)) (Out p d b k ltac:(lia) Ld Lb Lk) B).
Qed.
Theorem ok_cold_word : forall G M d b j bs, rnn_ok G M -> d < ND -> b < NB -> j < NH ->
  word_at M (fst (cold_source G d b j)) (Z.of_nat (snd (cold_source G d b j))) bs ->
  load_word cfg bs = snd (run G h0s c0s) d b j.
Proof.
  intros G M d b j bs [_ [Cn [_ [_ [_ [_ [Wc _]]]]]]] Ld Lb Lj B; destruct G as [|p]; cbn [cold_source fst snd] in B.
  - cbn [rn_run snd]; unfold rn_initial; exact (words_load M ac0 _ c0w _ bs Wc (state_index_lt d b j Ld Lb Lj) (proj2 (proj2 (proj2 (proj2 (Valid _))))) B).
  - exact (word_at_load cfg M _ _ _ bs (proj2 (rn_run_valid (S p) d b j)) (Cn ltac:(lia) d b j Ld Lb Lj) B).
Qed.

(** *** Out positions of different steps are different *)
Lemma radix_inj : forall a b a' b' n, b < n -> b' < n -> a * n + b = a' * n + b' -> a = a' /\ b = b'.
Proof.
  intros a b a' b' n Lb Lb' E; destruct (Nat.lt_total a a') as [Lt|[Eq|Gt]].
  - assert ((a + 1) * n <= a' * n) by (apply Nat.mul_le_mono_r; lia); nia.
  - subst; lia.
  - assert ((a' + 1) * n <= a * n) by (apply Nat.mul_le_mono_r; lia); nia.
Qed.
Lemma out_index_inj : forall t b d j t' b' d' j', b < NB -> d < ND -> j < NH -> b' < NB -> d' < ND -> j' < NH ->
  rn_out_index sd t b d j = rn_out_index sd t' b' d' j' -> t = t' /\ b = b' /\ d = d' /\ j = j'.
Proof.
  intros t b d j t' b' d' j' Lb Ld Lj Lb' Ld' Lj' E; unfold rn_out_index in E.
  apply radix_inj in E as [E ->]; [|lia|lia]; apply radix_inj in E as [E ->]; [|lia|lia];
    apply radix_inj in E as [-> ->]; [|lia|lia]; auto.
Qed.
Lemma time_inj : forall d g g', g < T -> g' < T -> rn_time sd d g = rn_time sd d g' -> g = g'.
Proof. intros d g g' L L' E; unfold rn_time in E; destruct (Nat.eqb d 0); lia. Qed.

(** *** One phase *)
Theorem rnn_ok_step : forall G M F (hout cout : nat -> nat -> nat -> Z), G < T -> rnn_ok G M ->
  (forall d b j, d < ND -> b < NB -> j < NH -> hout d b j = fst (run (S G) h0s c0s) d b j /\ cout d b j = snd (run (S G) h0s c0s) d b j) ->
  (forall d b j, d < ND -> b < NB -> j < NH ->
    word_at F aout (Z.of_nat (rn_out_index sd (rn_time sd d G) b d j)) (flat_store_bytes cfg (hout d b j)) /\
    word_at F acn (Z.of_nat (rn_state_index sd d b j)) (flat_store_bytes cfg (cout d b j))) ->
  (forall p bs, (forall d b j, d < ND -> b < NB -> j < NH -> p <> rn_out_index sd (rn_time sd d G) b d j) ->
    word_at M aout (Z.of_nat p) bs -> word_at F aout (Z.of_nat p) bs) ->
  (forall a p bs, In a [aw; ab; agx; ah0; ac0] -> word_at M a p bs -> word_at F a p bs) ->
  memory_headers_equal M F ->
  rnn_ok (S G) F.
Proof.
  intros G M F hout cout LG [Out [_ [Ww [Wb [Wg [Wh [Wc Hd]]]]]]] Chain Written FrameOut FrameIn Hdr.
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - intros g d b j Lg Ld Lb Lj; destruct (Nat.eq_dec g G) as [->|Ne].
    + destruct (Chain d b j Ld Lb Lj) as [Eh _]; rewrite <- Eh; exact (proj1 (Written d b j Ld Lb Lj)).
    + apply FrameOut; [|exact (Out g d b j ltac:(lia) Ld Lb Lj)].
      intros d' b' j' Ld' Lb' Lj' E; apply out_index_inj in E as [Et [_ [<- _]]]; try assumption.
      apply Ne, (time_inj d); [lia|exact LG|exact Et].
  - intros _ d b j Ld Lb Lj; destruct (Chain d b j Ld Lb Lj) as [_ Ec]; rewrite <- Ec; exact (proj2 (Written d b j Ld Lb Lj)).
  - intros i L; apply FrameIn; [left; reflexivity|exact (Ww i L)].
  - intros i L; apply FrameIn; [right; left; reflexivity|exact (Wb i L)].
  - intros i L; apply FrameIn; [right; right; left; reflexivity|exact (Wg i L)].
  - intros i L; apply FrameIn; [right; right; right; left; reflexivity|exact (Wh i L)].
  - intros i L; apply FrameIn; [right; right; right; right; left; reflexivity|exact (Wc i L)].
  - intros id; rewrite (Hd id); exact (Hdr id).
Qed.

(** After [T] phases: the M10 words of every step and the final c. *)
Theorem rnn_ok_final : forall M, rnn_ok T M ->
  (forall g d b j, g < T -> d < ND -> b < NB -> j < NH ->
    word_at M aout (Z.of_nat (rn_out_index sd (rn_time sd d g) b d j)) (flat_store_bytes cfg (fst (run (S g) h0s c0s) d b j))) /\
  (0 < T -> forall d b j, d < ND -> b < NB -> j < NH ->
    word_at M acn (Z.of_nat (rn_state_index sd d b j)) (flat_store_bytes cfg (snd (run T h0s c0s) d b j))).
Proof. intros M [Out [Cn _]]; split; assumption. Qed.
End Value.
