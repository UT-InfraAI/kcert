(** * Words of memories built by applying recorded writes.
    A word is unchanged when no recorded write covers its bytes, and it holds a
    write's bytes when that write is the only one covering them. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence AddressBinding AccessEvents Ordering.
From Kcert.Analyses.phases Require Import PhaseRun WordMemory.
Import ListNotations.
Open Scope Z_scope.

Lemma read_bytes_cells : forall count cells offset bytes,length bytes=count -> Forall byte_valid bytes ->
  (forall index,(index<count)%nat -> cells (offset+Z.of_nat index)=nth_error bytes index) ->
  read_bytes cells offset count=Returned bytes.
Proof.
  induction count as [|count IH];intros cells offset bytes Length Valid Cells.
  - destruct bytes;[reflexivity|discriminate].
  - destruct bytes as [|byte bytes];[discriminate|];inversion Valid as [|? ? Byte Rest];subst.
    cbn [read_bytes];specialize (Cells 0%nat ltac:(lia)) as Head;rewrite Z.add_0_r in Head;cbn in Head;rewrite Head.
    replace (byte_validb byte) with true by (symmetry;unfold byte_validb,byte_valid in *;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;lia).
    rewrite (IH cells (offset+1) bytes ltac:(cbn in Length;lia) Rest);[reflexivity|].
    intros index Below;specialize (Cells (S index) ltac:(lia));replace (offset+1+Z.of_nat index) with (offset+Z.of_nat (S index)) by lia.
    exact Cells.
Qed.
Lemma cells_read_bytes : forall count cells offset bytes,read_bytes cells offset count=Returned bytes ->
  forall index,(index<count)%nat -> cells (offset+Z.of_nat index)=nth_error bytes index.
Proof.
  induction count as [|count IH];intros cells offset bytes Read index Below;[lia|].
  cbn [read_bytes] in Read;destruct (cells offset) as [byte|] eqn:Cell;[|discriminate].
  destruct (byte_validb byte);[|discriminate].
  destruct (read_bytes cells (offset+1) count) as [rest|r| |r|r] eqn:Rest;cbn [bind_execution] in Read;try discriminate.
  injection Read as <-;destruct index as [|index];[rewrite Z.add_0_r;exact Cell|].
  cbn [nth_error];rewrite <-(IH cells (offset+1) rest Rest index ltac:(lia));f_equal;lia.
Qed.

Definition word_cells (memory:byte_memory) id position bytes :=
  memory id<>None /\ length bytes=4%nat /\ Forall byte_valid bytes /\
  forall index,(index<4)%nat -> phase_cell memory id (4*position+Z.of_nat index)=nth_error bytes index.

Lemma word_at_cells : forall memory id position bytes,word_at memory id position bytes -> word_cells memory id position bytes.
Proof.
  intros memory id position bytes [allocation [Found Read]];pose proof (read_bytes_valid _ _ _ _ Read) as [Length Valid].
  split;[rewrite Found;discriminate|split;[exact Length|split;[exact Valid|]]].
  intros index Below;unfold phase_cell;rewrite Found;exact (cells_read_bytes _ _ _ _ Read index Below).
Qed.
Lemma cells_word_at : forall memory id position bytes,word_cells memory id position bytes -> word_at memory id position bytes.
Proof.
  intros memory id position bytes [Present [Length [Valid Cells]]];unfold word_at.
  destruct (memory id) as [allocation|] eqn:Found;[|contradiction].
  exists allocation;split;[reflexivity|apply read_bytes_cells;[exact Length|exact Valid|]].
  intros index Below;specialize (Cells index Below);unfold phase_cell in Cells;rewrite Found in Cells;exact Cells.
Qed.

Lemma apply_writes_present : forall events memory id,memory id<>None -> apply_writes memory events id<>None.
Proof.
  induction events as [|event events IH];intros memory id Present;[exact Present|].
  cbn [apply_writes fold_left];fold (apply_writes (write_event memory event) events);apply IH.
  intros Missing;apply Present;apply (proj2 (write_event_presence memory event id));exact Missing.
Qed.

Theorem apply_writes_untouched : forall memory events id offset,cell_writes id offset events=[] ->
  phase_cell (apply_writes memory events) id offset=phase_cell memory id offset.
Proof.
  intros memory events id offset Empty;rewrite (apply_writes_cell_filter events memory memory id offset (conj (fun x=>x) (fun x=>x)) eq_refl).
  rewrite Empty;reflexivity.
Qed.
Theorem apply_writes_single : forall memory events id offset event,cell_writes id offset events=[event] -> memory id<>None ->
  phase_cell (apply_writes memory events) id offset=nth_error (event_bytes event) (Z.to_nat (offset-event_offset event)).
Proof.
  intros memory events id offset event Single Present.
  rewrite (apply_writes_cell_filter events memory memory id offset (conj (fun x=>x) (fun x=>x)) eq_refl),Single.
  cbn [apply_writes fold_left];rewrite write_event_cell.
  assert (Writes:writes_cell event id offset=true).
  { assert (In event (cell_writes id offset events)) by (rewrite Single;left;reflexivity).
    unfold cell_writes in H;apply filter_In in H;exact (proj2 H). }
  rewrite Writes;destruct (memory id);[reflexivity|contradiction].
Qed.

Theorem word_untouched : forall memory events id position bytes,
  (forall index,(index<4)%nat -> cell_writes id (4*position+Z.of_nat index) events=[]) ->
  word_at memory id position bytes -> word_at (apply_writes memory events) id position bytes.
Proof.
  intros memory events id position bytes Empty Word;apply word_at_cells in Word as [Present [Length [Valid Cells]]].
  apply cells_word_at;split;[apply apply_writes_present,Present|split;[exact Length|split;[exact Valid|]]].
  intros index Below;rewrite apply_writes_untouched by (apply Empty;exact Below);apply Cells,Below.
Qed.

Theorem word_written : forall memory events id position owner domain base value bytes,
  memory id<>None -> length bytes=4%nat -> Forall byte_valid bytes ->
  (forall index,(index<4)%nat -> cell_writes id (4*position+Z.of_nat index) events=
    [word_event owner WriteAccess id domain base position value bytes]) ->
  word_at (apply_writes memory events) id position bytes.
Proof.
  intros memory events id position owner domain base value bytes Present Length Valid Single.
  apply cells_word_at;split;[apply apply_writes_present,Present|split;[exact Length|split;[exact Valid|]]].
  intros index Below;rewrite (apply_writes_single _ _ _ _ _ (Single index Below) Present);unfold word_event;cbn [event_bytes event_offset].
  replace (4*position+Z.of_nat index-4*position) with (Z.of_nat index) by lia;rewrite Nat2Z.id;reflexivity.
Qed.

(** Which bytes a word access covers. *)
Lemma word_writes_cell : forall owner mode id domain base position value bytes other offset,length bytes=4%nat ->
  writes_cell (word_event owner mode id domain base position value bytes) other offset=
  (match mode with ReadAccess=>false | WriteAccess=>true end) && Nat.eqb id other && (4*position<=?offset) && (offset<?4*position+4).
Proof.
  intros owner mode id domain base position value bytes other offset Length;unfold writes_cell,covers_cell,access_writes.
  unfold word_event;cbn [event_mode event_allocation event_offset event_bytes];rewrite Length;destruct mode;cbn [andb];[reflexivity|].
  f_equal;f_equal;f_equal;apply Nat.eqb_sym.
Qed.
