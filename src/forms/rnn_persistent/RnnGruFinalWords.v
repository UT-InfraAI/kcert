(** Exact GRU phase writes, including the value stored in each output. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace Ordering OrderedTileGemm AddressBinding.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan WordMemory WordCells ViewAccess.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop grid.RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnRun2 RnnBody RnnIndex RnnEnv RnnPrologue2
  RnnPrologue3 RnnPrologue4 RnnSeg1 RnnSeg2 RnnSeg3 RnnSeg4 RnnPhaseLayout RnnPhaseThread RnnLinkBody RnnLinkCell RnnValue
  RnnValueIndex RnnFinalCells.
From Kcert.Forms.rnn_persistent Require Import RnnPass RnnFinalWords1 RnnGruLink RnnGruPhaseThread RnnGruSeg4.
Import ListNotations.
Open Scope Z_scope.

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
  intros e Hin Mode; unfold events0, prologue_events, weight_events, bias_events, gru_seg1_events, gx_events, bgx_events, load_events,
    store_events in Hin.
  repeat (apply in_app_or in Hin; destruct Hin as [Hin|Hin]).
  - destruct (v_dot dims tid); [|destruct Hin]; apply in_map_iff in Hin; destruct Hin as [k [<- _]]; discriminate Mode.
  - destruct (v_pa dims tid); [|destruct Hin]; destruct Hin as [<-|[]]; discriminate Mode.
  - destruct (v_pa dims tid); [|destruct Hin]; destruct Hin as [<-|[]]; discriminate Mode.
  - destruct (v_pb dims tid); [|destruct Hin]; destruct Hin as [<-|[]]; discriminate Mode.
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
  unfold events0, gru_seg1_events; apply in_or_app; right; do 3 (apply in_or_app; right).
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
Local Notation result := (seg4_h dims cfg tid (w_bgx dims G cfg launch desc M0 F1) bytesA
  (mem_bytes F3 (view_allocation (desc id_hs)) (v_hpidx dims tid blk))).
Local Notation output := (seg4_write cfg context (desc id_out) (dom id_out) (base id_out)
  (v_trow dims blk G+v_ocol dims tid blk) result).
Local Notation hidden := (seg4_write cfg context (desc id_hn) (dom id_hn) (base id_hn)
  (v_cidx dims tid blk) result).
Theorem writes3 : forall e, In e (events3 dims G cfg limits launch desc dom base M0 F1 F3) ->
  event_mode e=WriteAccess -> v_pb dims tid=true /\ (e=output \/ (v_last dims G=true /\ e=hidden)).
Proof.
  intros e Hin Mode;unfold events3,seg4_events in Hin;destruct (v_pb dims tid);[|destruct Hin].
  split;[reflexivity|]. apply in_app_or in Hin as [Hin|Hin].
  - apply in_flat_map in Hin as [g [_ [<-|[]]]];discriminate Mode.
  - destruct Hin as [<-|[<-|Hin]];[discriminate Mode|left;reflexivity|].
    destruct (v_last dims G);[destruct Hin as [<-|[]]|destruct Hin];auto.
Qed.
Theorem writer3v : v_pb dims tid=true -> In output (events3 dims G cfg limits launch desc dom base M0 F1 F3).
Proof. intros P;unfold events3,seg4_events;rewrite P;apply in_or_app;right;right;left;reflexivity. Qed.
Theorem writer3h : v_pb dims tid=true -> v_last dims G=true -> In hidden (events3 dims G cfg limits launch desc dom base M0 F1 F3).
Proof. intros P L;unfold events3,seg4_events;rewrite P,L;apply in_or_app;right;right;right;left;reflexivity. Qed.
End Writes.

(** The output word of a cell lane implements the B3 step using the actual
    activation, candidate-input and previous-hidden loads. *)
Section CellValue.
Variables (kd:RnnKernel.rnn_dims) (sd:RnnStep.rnn_dims) (cell:rnn_cell)
  (cfg:byte_memory_config) (tid:Z) (step dir batch j:nat)
  (w bias gx:nat->Z) (h c:rn_state).
Local Notation hw := (config_hardware cfg).
Variables (activation:Z->list Z) (candidate:Z) (previous:list Z).
Theorem cell_step_word : gru_linkb kd cell=true -> rn_gates sd=3%nat ->
  (forall g, (g<3)%nat -> seg4_act kd cfg tid activation g =
    rn_act hw sd cell w bias gx h step dir batch j g) ->
  candidate=rn_gx sd gx step dir batch j 2 ->
  load_word cfg previous=h dir batch j ->
  seg4_h kd cfg tid candidate activation previous =
    fst (rn_step hw sd cell w bias gx step h c) dir batch j /\
  snd (rn_step hw sd cell w bias gx step h c) dir batch j = c dir batch j.
Proof.
  intros Link Gates Acts Candidate Hidden.
  assert (Eq:map (seg4_act kd cfg tid activation) (seq 0 3) =
    rn_acts hw sd cell w bias gx h step dir batch j).
  { unfold rn_acts;rewrite Gates;apply map_ext_in;intros g Inside;
    apply Acts;apply in_seq in Inside;lia. }
  assert (Len:length (rn_acts hw sd cell w bias gx h step dir batch j)=3%nat).
  { unfold rn_acts;rewrite length_map,length_seq;exact Gates. }
  destruct (gru_cell_word_link hw kd cell _ (rn_gx sd gx step dir batch j)
    (c dir batch j) (h dir batch j) Link Len) as [H C].
  cbn [rn_step fst snd];split;[|exact C].
  unfold seg4_h,seg4_inputs;rewrite Eq,Candidate,Hidden;exact (eq_sym H).
Qed.
End CellValue.

Section Validity.
Variable hw : fp32_hardware_functions.
Variables (kd:RnnKernel.rnn_dims) (sd:RnnStep.rnn_dims) (cell:rnn_cell).
Hypothesis Link : gru_linkb kd cell=true.
Hypothesis Checks : gru_body_checks kd=true.
Hypothesis Gates : rn_gates sd=3%nat.
Variables w bias gx h0 c0 : nat->Z.
Hypothesis Valid : forall i, word_valid (gx i) /\ word_valid (h0 i) /\ word_valid (c0 i).

Lemma checked_output_valid : forall body ins out words,
  body_ok hw body ins [out] -> length words=length ins ->
  (forall v, In v words -> word_valid v) ->
  word_valid (bd_body_word hw body (combine ins words) out).
Proof.
  intros body ins out words [_ [_ [_ [_ [_ Evals]]]]] Len Values.
  destruct (Evals _ Len Values) as [env [Ev Outputs]].
  destruct (Outputs out (or_introl eq_refl)) as [v [Bind V]].
  unfold bd_body_word;rewrite Ev;unfold bd_word;rewrite Bind;exact V.
Qed.

Lemma gru_activation_valid : forall h step dir b j g, (g<3)%nat ->
  word_valid (rn_act hw sd cell w bias gx h step dir b j g).
Proof.
  intros h step dir b j g Bound;unfold rn_act.
  rewrite (gru_gate_word_link hw kd cell g (rn_gh sd w bias h dir (g*rn_hidden sd+j) b)
    (rn_gx sd gx step dir b j g) Link Checks Bound ltac:(apply add_word_valid)
    ltac:(unfold rn_gx;apply (proj1 (Valid _)))).
  destruct (Nat.eqb g 2) eqn:Candidate.
  - destruct (gru_link_fields _ _ Link) as (r & u & n & _ & _ & _ & _ & _ & A & O & _).
    rewrite A,O;cbn [bd_body_word bd_eval bd_bind fold_left combine bd_word];apply add_word_valid.
  - unfold gru_body_checks in Checks;apply andb_true_iff in Checks as [Gate _].
    eapply checked_output_valid;[apply body_checkb_ok;exact Gate|reflexivity|].
    intros v [<-|[<-|[]]];[apply add_word_valid|unfold rn_gx;apply (proj1 (Valid _))].
Qed.

Theorem gru_run_valid : forall G d b j,
  let state:=rn_run hw sd cell w bias gx G (rn_initial sd h0) (rn_initial sd c0) in
  word_valid (fst state d b j) /\ word_valid (snd state d b j).
Proof.
  induction G as [|G IH];intros d b j;[cbn;unfold rn_initial;split;solve [apply (proj1 (proj2 (Valid _)))|apply (proj2 (proj2 (Valid _)))]|].
  cbn [rn_run];destruct (rn_run hw sd cell w bias gx G (rn_initial sd h0) (rn_initial sd c0)) as [h c].
  cbn [rn_step fst snd];specialize (IH d b j);cbn [fst snd] in IH.
  assert (Len:length (rn_acts hw sd cell w bias gx h G d b j)=3%nat).
  { unfold rn_acts;rewrite length_map,length_seq;exact Gates. }
  destruct (gru_cell_word_link hw kd cell _ (rn_gx sd gx G d b j) (c d b j) (h d b j) Link Len) as [H C].
  rewrite H,C;split;[|exact (proj2 IH)].
  pose proof Checks as Both;unfold gru_body_checks in Both;apply andb_true_iff in Both as [_ Body].
  eapply checked_output_valid;[apply body_checkb_ok;exact Body|rewrite length_app,Len;reflexivity|].
  intros v Inside;apply in_app_or in Inside as [A|[<-|[<-|[]]]].
  - unfold rn_acts in A;apply in_map_iff in A as [g [<- InG]];apply gru_activation_valid;apply in_seq in InG;lia.
  - unfold rn_gx;apply (proj1 (Valid _)).
  - exact (proj1 IH).
Qed.
End Validity.

(** Prior output rows plus the four immutable GRU inputs determine every read
    of a later step.  The two unused LSTM views carry no word obligations. *)
Section Memory.
Variables (hw:fp32_hardware_functions) (sd:RnnStep.rnn_dims) (cell:rnn_cell)
  (w bias gx h0 c0:nat->Z) (cfg:byte_memory_config) (aw ab ax ah ao:nat)
  (initial:byte_memory).
Local Notation run := (rn_run hw sd cell w bias gx).
Local Notation hinit := (rn_initial sd h0).
Local Notation cinit := (rn_initial sd c0).
Local Notation D := (rn_dirs sd).
Local Notation H := (rn_hidden sd).
Local Notation B := (rn_batch sd).
Local Notation N := (rn_rows sd).
Definition gru_memory_ok G M :=
  (forall g d b j, (g<G)%nat -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
    word_at M ao (Z.of_nat (rn_out_index sd (rn_time sd d g) b d j))
      (flat_store_bytes cfg (fst (run (S g) hinit cinit) d b j))) /\
  words_at cfg M aw (D*N*H) w /\ words_at cfg M ab (D*N) bias /\
  words_at cfg M ax (rn_steps sd*B*D*N) gx /\ words_at cfg M ah (D*B*H) h0 /\
  memory_headers_equal initial M.
Lemma gru_memory_start :
  words_at cfg initial aw (D*N*H) w -> words_at cfg initial ab (D*N) bias ->
  words_at cfg initial ax (rn_steps sd*B*D*N) gx -> words_at cfg initial ah (D*B*H) h0 ->
  gru_memory_ok 0 initial.
Proof. intros;unfold gru_memory_ok;split;[intros;lia|];repeat (split;[assumption|]);intros id;reflexivity. Qed.
Hypothesis Valid : forall i,word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0 i) /\ word_valid (c0 i).
Lemma gru_input_word : forall G M, gru_memory_ok G M -> forall bytes,
  (forall i,(i<D*N*H)%nat -> word_at M aw (Z.of_nat i) bytes -> load_word cfg bytes=w i) /\
  (forall i,(i<D*N)%nat -> word_at M ab (Z.of_nat i) bytes -> load_word cfg bytes=bias i) /\
  (forall i,(i<rn_steps sd*B*D*N)%nat -> word_at M ax (Z.of_nat i) bytes -> load_word cfg bytes=gx i).
Proof.
  intros G M [_ [W [Bias [X _]]]] bytes;split;[|split];intros i Bound Word.
  - exact (words_load cfg M aw _ w i bytes W Bound (proj1 (Valid i)) Word).
  - exact (words_load cfg M ab _ bias i bytes Bias Bound (proj1 (proj2 (Valid i))) Word).
  - exact (words_load cfg M ax _ gx i bytes X Bound (proj1 (proj2 (proj2 (Valid i)))) Word).
Qed.
Lemma gru_previous_word : forall kd,gru_linkb kd cell=true -> gru_body_checks kd=true -> rn_gates sd=3%nat ->
  forall G M d b k bytes, gru_memory_ok G M -> (d<D)%nat -> (b<B)%nat -> (k<H)%nat ->
  word_at M (fst (hprev_source sd ah ao G d b k)) (Z.of_nat (snd (hprev_source sd ah ao G d b k))) bytes ->
  load_word cfg bytes = fst (run G hinit cinit) d b k.
Proof.
  intros kd Link Checks Gates G M d b k bytes [Out [_ [_ [_ [Init _]]]]] Ld Lb Lk Word.
  destruct G as [|g];cbn [hprev_source fst snd] in Word.
  - assert (Ix:(rn_state_index sd d b k<D*B*H)%nat).
    { unfold rn_state_index;assert (d*B+b<D*B)%nat by nia;nia. }
    cbn [rn_run fst];unfold rn_initial;exact (words_load cfg M ah _ h0 _ bytes Init Ix (proj1 (proj2 (proj2 (proj2 (Valid _))))) Word).
  - eapply word_at_load;[apply (proj1 (gru_run_valid hw kd sd cell Link Checks Gates w bias gx h0 c0
      (fun i=>proj2 (proj2 (Valid i))) (S g) d b k))|exact (Out g d b k ltac:(lia) Ld Lb Lk)|exact Word].
Qed.
End Memory.
