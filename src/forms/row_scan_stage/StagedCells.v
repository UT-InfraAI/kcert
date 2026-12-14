(** * Which tile words a staged thread writes in each phase.
    Copying writes the cell of each active member row and chunk at the thread's
    lane, and for a masked scan the word-tile cell of each word chunk; the owner's
    scan writes its own row; prefetches and copy-out only read the tiles. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits ExecutionOutcome RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents Ordering.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory WordCells.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedThread StagedValues StagedPrefix StagedTile
  StagedScan StagedNext StagedOut.
Import ListNotations.
Open Scope Z_scope.

Lemma cell_writes_flat_map : forall (A:Type) (f:A->list byte_access_event) items id offset,
  cell_writes id offset (flat_map f items)=flat_map (fun item=>cell_writes id offset (f item)) items.
Proof. intros A f items id offset;induction items as [|item items IH];[reflexivity|cbn [flat_map];rewrite cell_writes_app,IH;reflexivity]. Qed.
Lemma flat_map_none : forall (X Y:Type) (g:X->list Y) items,(forall item,In item items -> g item=[]) -> flat_map g items=[].
Proof.
  intros X Y g items Empty;induction items as [|item items IH];[reflexivity|].
  cbn [flat_map];rewrite (Empty item (or_introl eq_refl)),IH;[reflexivity|intros other Inside;apply Empty;right;exact Inside].
Qed.
Lemma flat_map_seq_single : forall (X:Type) (g:nat->list X) count item,(item<count)%nat ->
  (forall other,(other<count)%nat -> other<>item -> g other=[]) -> flat_map g (seq 0 count)=g item.
Proof.
  intros X g count item Below Others.
  assert (Split:seq 0 count=seq 0 item++item::seq (S item) (count-S item)).
  { replace (seq 0 count) with (seq 0 (item+S (count-S item))) by (f_equal;lia);rewrite seq_app;reflexivity. }
  rewrite Split,flat_map_app;cbn [flat_map].
  rewrite (flat_map_none _ _ g (seq 0 item)),(flat_map_none _ _ g (seq (S item) (count-S item))).
  - rewrite app_nil_r;reflexivity.
  - intros other Inside;apply in_seq in Inside;apply Others;lia.
  - intros other Inside;apply in_seq in Inside;apply Others;lia.
Qed.
Lemma reads_no_writes : forall events id offset,Forall (fun event=>event_mode event=ReadAccess) events -> cell_writes id offset events=[].
Proof.
  intros events id offset Reads;induction Reads as [|event events Read Rest IH];[reflexivity|].
  unfold cell_writes in *;cbn [filter];unfold writes_cell,access_writes;rewrite Read;cbn [andb];exact IH.
Qed.

(** Where each phase writes. *)
Definition writes_into (id:nat) (events:list byte_access_event) :=
  forall event,In event events -> event_mode event=WriteAccess -> event_allocation event=id.
Definition writes_within (first second:nat) (events:list byte_access_event) :=
  forall event,In event events -> event_mode event=WriteAccess -> event_allocation event=first \/ event_allocation event=second.
Lemma no_writes_elsewhere : forall id events other offset,writes_into id events -> other<>id -> cell_writes other offset events=[].
Proof.
  intros id events other offset Into Other;induction events as [|event events IH];[reflexivity|].
  unfold cell_writes in *;cbn [filter].
  destruct (writes_cell event other offset) eqn:Writes.
  - exfalso;unfold writes_cell,covers_cell,access_writes in Writes.
    destruct (event_mode event) eqn:Mode;cbn [andb] in Writes;[discriminate|].
    apply Bool.andb_true_iff in Writes as [[Same _]%Bool.andb_true_iff _];apply Nat.eqb_eq in Same.
    apply Other;rewrite <-Same;apply Into;[left;reflexivity|exact Mode].
  - apply IH;intros e Inside;apply Into;right;exact Inside.
Qed.
Lemma no_writes_outside : forall first second events other offset,writes_within first second events -> other<>first -> other<>second ->
  cell_writes other offset events=[].
Proof.
  intros first second events other offset Into Other Other';induction events as [|event events IH];[reflexivity|].
  unfold cell_writes in *;cbn [filter].
  destruct (writes_cell event other offset) eqn:Writes.
  - exfalso;unfold writes_cell,covers_cell,access_writes in Writes.
    destruct (event_mode event) eqn:Mode;cbn [andb] in Writes;[discriminate|].
    apply Bool.andb_true_iff in Writes as [[Same _]%Bool.andb_true_iff _];apply Nat.eqb_eq in Same.
    destruct (Into event (or_introl eq_refl) Mode) as [E|E];congruence.
  - apply IH;intros e Inside;apply Into;right;exact Inside.
Qed.
Lemma writes_into_within : forall id other events,writes_into id events -> writes_within id other events.
Proof. intros id other events Into event Inside Mode;left;exact (Into event Inside Mode). Qed.
Lemma writes_into_app : forall id first second,writes_into id first -> writes_into id second -> writes_into id (first++second).
Proof. intros id first second A B event Inside;apply in_app_or in Inside as [I|I];[apply A|apply B];exact I. Qed.
Lemma writes_into_flat_map : forall (A:Type) id (f:A->list byte_access_event) items,
  (forall item,In item items -> writes_into id (f item)) -> writes_into id (flat_map f items).
Proof. intros A id f items All event Inside;apply in_flat_map in Inside as [item [I E]];exact (All item I event E). Qed.
Lemma writes_within_flat_map : forall (A:Type) first second (f:A->list byte_access_event) items,
  (forall item,In item items -> writes_within first second (f item)) -> writes_within first second (flat_map f items).
Proof. intros A first second f items All event Inside;apply in_flat_map in Inside as [item [I E]];exact (All item I event E). Qed.

Section Cells.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Local Notation C:=(shape_columns shape).
Local Notation W:=(s_width shape).
Local Notation P:=(s_pitch shape).
Local Notation MP:=(s_mpitch shape).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable rows block lane:Z.
Hypothesis lane_range:0<=lane<32.
Variables (input_raw mask_raw:Z->Z).
Variables (tile:memref_descriptor) (tile_domain:memory_domain) (tile_base:Z).
Variables (mtile:memref_descriptor) (mtile_domain:memory_domain) (mtile_base:Z).
Local Notation store:=(tile_store cfg context tile tile_domain tile_base).
Local Notation mstore:=(mtile_word cfg context mtile mtile_domain mtile_base WriteAccess).
Local Notation tile_id:=(view_allocation tile).
Local Notation mtile_id:=(view_allocation mtile).
Local Notation copy_at t:=(copy_events shape cfg context rows block lane input_raw tile tile_domain tile_base mtile mtile_domain mtile_base
  mask_raw t).

Lemma store_covers : forall position raw byte cell,0<=byte<4 ->
  writes_cell (store position raw) tile_id (4*cell+byte)=Z.eqb position cell.
Proof.
  intros position raw byte cell Byte;unfold tile_store,tile_word.
  rewrite word_writes_cell by apply store_bytes_shape;rewrite Nat.eqb_refl;cbn [andb].
  destruct (Z.eqb_spec position cell) as [->|Different].
  - rewrite (proj2 (Z.leb_le _ _)),(proj2 (Z.ltb_lt _ _)) by lia;reflexivity.
  - destruct (Z.leb_spec (4*position) (4*cell+byte));[|reflexivity].
    destruct (Z.ltb_spec (4*cell+byte) (4*position+4));[lia|reflexivity].
Qed.
Lemma mstore_covers : forall position raw byte cell,0<=byte<4 ->
  writes_cell (mstore position raw) mtile_id (4*cell+byte)=Z.eqb position cell.
Proof.
  intros position raw byte cell Byte;unfold mtile_word.
  rewrite word_writes_cell by apply store_bytes_shape;rewrite Nat.eqb_refl;cbn [andb].
  destruct (Z.eqb_spec position cell) as [->|Different].
  - rewrite (proj2 (Z.leb_le _ _)),(proj2 (Z.ltb_lt _ _)) by lia;reflexivity.
  - destruct (Z.leb_spec (4*position) (4*cell+byte));[|reflexivity].
    destruct (Z.ltb_spec (4*cell+byte) (4*position+4));[lia|reflexivity].
Qed.
Lemma store_other_tile : forall position raw id offset,id<>tile_id -> writes_cell (store position raw) id offset=false.
Proof.
  intros position raw id offset Other;unfold tile_store,tile_word;rewrite word_writes_cell by apply store_bytes_shape.
  apply Nat.eqb_neq in Other;rewrite Nat.eqb_sym,Other;reflexivity.
Qed.
Lemma mstore_other_tile : forall position raw id offset,id<>mtile_id -> writes_cell (mstore position raw) id offset=false.
Proof.
  intros position raw id offset Other;unfold mtile_word;rewrite word_writes_cell by apply store_bytes_shape.
  apply Nat.eqb_neq in Other;rewrite Nat.eqb_sym,Other;reflexivity.
Qed.

Lemma cell_injective : forall member chunk other_lane other_member other_chunk,(member<R)%nat -> (chunk<K)%nat ->
  (other_member<R)%nat -> (other_chunk<K)%nat -> 0<=other_lane<32 ->
  v_cell shape lane member chunk=v_cell shape other_lane other_member other_chunk ->
  member=other_member /\ chunk=other_chunk /\ lane=other_lane.
Proof.
  intros member chunk other_lane other_member other_chunk Member Chunk Other_member Other_chunk Other_lane Same.
  unfold v_cell,v_cell_offset,s_pitch,s_width in Same.
  assert (Rows:Z.of_nat member=Z.of_nat other_member).
  { destruct (Z.lt_total (Z.of_nat member) (Z.of_nat other_member)) as [Less|[Equal|Greater]];[|exact Equal|];exfalso.
    - assert ((Z.of_nat member+1)*(32*Z.of_nat K+1)<=Z.of_nat other_member*(32*Z.of_nat K+1)) by (apply Z.mul_le_mono_nonneg_r;lia).
      lia.
    - assert ((Z.of_nat other_member+1)*(32*Z.of_nat K+1)<=Z.of_nat member*(32*Z.of_nat K+1)) by (apply Z.mul_le_mono_nonneg_r;lia).
      lia. }
  assert (member=other_member) by lia;subst other_member.
  assert (Columns:32*Z.of_nat chunk+lane=32*Z.of_nat other_chunk+other_lane) by lia.
  assert (chunk=other_chunk) by lia;subst other_chunk;split;[reflexivity|split;[reflexivity|lia]].
Qed.
Lemma wcell_injective : forall member chunk other_lane other_member other_chunk,(member<R)%nat -> (chunk<K/4)%nat ->
  (other_member<R)%nat -> (other_chunk<K/4)%nat -> 0<=other_lane<32 ->
  v_wcell shape lane member chunk=v_wcell shape other_lane other_member other_chunk ->
  member=other_member /\ chunk=other_chunk /\ lane=other_lane.
Proof.
  intros member chunk other_lane other_member other_chunk Member Chunk Other_member Other_chunk Other_lane Same.
  unfold v_wcell,v_wcell_offset,s_mpitch in Same.
  assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
  assert (Rows:Z.of_nat member=Z.of_nat other_member).
  { destruct (Z.lt_total (Z.of_nat member) (Z.of_nat other_member)) as [Less|[Equal|Greater]];[|exact Equal|];exfalso.
    - assert ((Z.of_nat member+1)*(8*Z.of_nat K+1)<=Z.of_nat other_member*(8*Z.of_nat K+1)) by (apply Z.mul_le_mono_nonneg_r;lia).
      lia.
    - assert ((Z.of_nat other_member+1)*(8*Z.of_nat K+1)<=Z.of_nat member*(8*Z.of_nat K+1)) by (apply Z.mul_le_mono_nonneg_r;lia).
      lia. }
  assert (member=other_member) by lia;subst other_member.
  assert (Columns:32*Z.of_nat chunk+lane=32*Z.of_nat other_chunk+other_lane) by lia.
  assert (chunk=other_chunk) by lia;subst other_chunk;split;[reflexivity|split;[reflexivity|lia]].
Qed.

(** A masked copy's word stores never touch the input tile, and its input stores never touch the word tile. *)
Section Apart.
Hypothesis tiles_apart:shape_masked shape=true -> mtile_id<>tile_id.
Lemma copy_words_quiet : forall t member offset,
  cell_writes tile_id offset (s_masked shape (copy_word_events shape cfg context rows block lane mtile mtile_domain mtile_base mask_raw t member))=[].
Proof.
  intros t member offset;unfold s_masked;destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked].
  - rewrite Masked;unfold copy_word_events;rewrite map_as_flat_map,cell_writes_flat_map;apply flat_map_none;intros chunk _.
    unfold cell_writes;cbn [filter];rewrite mstore_other_tile by (intros E;apply (tiles_apart Masked);symmetry;exact E);reflexivity.
  - apply Bool.not_true_is_false in Unmasked;rewrite Unmasked;reflexivity.
Qed.

Theorem copy_cell_writes : forall t member chunk cell_lane byte,(member<R)%nat -> (chunk<K)%nat -> 0<=cell_lane<32 -> 0<=byte<4 ->
  cell_writes tile_id (4*v_cell shape cell_lane member chunk+byte) (copy_at t)=
  if v_active shape rows block member && Z.eqb lane cell_lane then
    [store (v_cell shape lane member chunk) (carried_raw shape rows block lane input_raw t (member,chunk))] else [].
Proof.
  intros t member chunk cell_lane byte Member Chunk Lane Byte;unfold copy_events,s_members;rewrite cell_writes_flat_map.
  rewrite (flat_map_seq_single _ _ R member Member).
  - unfold copy_member_events;destruct (v_active shape rows block member);cbn [andb];[|reflexivity].
    rewrite cell_writes_app,copy_words_quiet,app_nil_r.
    unfold s_chunks;rewrite map_as_flat_map.
    rewrite cell_writes_flat_map.
    destruct (Z.eqb_spec lane cell_lane) as [<-|Different].
    + rewrite (flat_map_seq_single _ _ K chunk Chunk).
      * unfold cell_writes;cbn [filter];rewrite store_covers,Z.eqb_refl by exact Byte;reflexivity.
      * intros other Other Different;unfold cell_writes;cbn [filter];rewrite store_covers by exact Byte.
        destruct (Z.eqb_spec (v_cell shape lane member other) (v_cell shape lane member chunk)) as [Same|];[|reflexivity].
        exfalso;destruct (cell_injective member other lane member chunk Member Other Member Chunk lane_range Same) as [_ [E _]];lia.
    + apply flat_map_none;intros other Inside;apply in_seq in Inside;unfold cell_writes;cbn [filter];rewrite store_covers by exact Byte.
      destruct (Z.eqb_spec (v_cell shape lane member other) (v_cell shape cell_lane member chunk)) as [Same|];[|reflexivity].
      exfalso;destruct (cell_injective member other cell_lane member chunk Member ltac:(lia) Member Chunk Lane Same) as [_ [_ E]];lia.
  - intros other Other Different;unfold copy_member_events;destruct (v_active shape rows block other);[|reflexivity].
    rewrite cell_writes_app,copy_words_quiet,app_nil_r,map_as_flat_map.
    rewrite cell_writes_flat_map;apply flat_map_none;intros k Inside;unfold s_chunks in Inside;apply in_seq in Inside.
    unfold cell_writes;cbn [filter];rewrite store_covers by exact Byte.
    destruct (Z.eqb_spec (v_cell shape lane other k) (v_cell shape cell_lane member chunk)) as [Same|];[|reflexivity].
    exfalso;destruct (cell_injective other k cell_lane member chunk Other ltac:(lia) Member Chunk Lane Same) as [E _];lia.
Qed.

(** The word-tile cells a masked copy writes. *)
Theorem copy_wcell_writes : forall t member chunk cell_lane byte,shape_masked shape=true ->
  (member<R)%nat -> (chunk<K/4)%nat -> 0<=cell_lane<32 -> 0<=byte<4 ->
  cell_writes mtile_id (4*v_wcell shape cell_lane member chunk+byte) (copy_at t)=
  if v_active shape rows block member && Z.eqb lane cell_lane then
    [mstore (v_wcell shape lane member chunk) (wcarried_raw shape rows block lane mask_raw t (member,chunk))] else [].
Proof.
  intros t member chunk cell_lane byte Masked Member Chunk Lane Byte;unfold copy_events,s_members;rewrite cell_writes_flat_map.
  assert (Quiet:forall m,cell_writes mtile_id (4*v_wcell shape cell_lane member chunk+byte)
      (map (fun k=>store (v_cell shape lane m k) (carried_raw shape rows block lane input_raw t (m,k))) (s_chunks shape))=[]).
  { intros m;rewrite map_as_flat_map,cell_writes_flat_map;apply flat_map_none;intros k _.
    unfold cell_writes;cbn [filter];rewrite store_other_tile by exact (tiles_apart Masked);reflexivity. }
  rewrite (flat_map_seq_single _ _ R member Member).
  - unfold copy_member_events;destruct (v_active shape rows block member);cbn [andb];[|reflexivity].
    rewrite cell_writes_app,Quiet;cbn [app];unfold s_masked;rewrite Masked;unfold copy_word_events,s_wchunks;rewrite map_as_flat_map.
    rewrite cell_writes_flat_map.
    destruct (Z.eqb_spec lane cell_lane) as [<-|Different].
    + rewrite (flat_map_seq_single _ _ (K/4) chunk Chunk).
      * unfold cell_writes;cbn [filter];rewrite mstore_covers,Z.eqb_refl by exact Byte;reflexivity.
      * intros other Other Different;unfold cell_writes;cbn [filter];rewrite mstore_covers by exact Byte.
        destruct (Z.eqb_spec (v_wcell shape lane member other) (v_wcell shape lane member chunk)) as [Same|];[|reflexivity].
        exfalso;destruct (wcell_injective member other lane member chunk Member Other Member Chunk lane_range Same) as [_ [E _]];lia.
    + apply flat_map_none;intros other Inside;apply in_seq in Inside;unfold cell_writes;cbn [filter];rewrite mstore_covers by exact Byte.
      destruct (Z.eqb_spec (v_wcell shape lane member other) (v_wcell shape cell_lane member chunk)) as [Same|];[|reflexivity].
      exfalso;destruct (wcell_injective member other cell_lane member chunk Member ltac:(lia) Member Chunk Lane Same) as [_ [_ E]];lia.
  - intros other Other Different;unfold copy_member_events;destruct (v_active shape rows block other);[|reflexivity].
    rewrite cell_writes_app,Quiet;cbn [app];unfold s_masked;rewrite Masked;unfold copy_word_events;rewrite map_as_flat_map.
    rewrite cell_writes_flat_map;apply flat_map_none;intros k Inside;unfold s_wchunks in Inside;apply in_seq in Inside.
    unfold cell_writes;cbn [filter];rewrite mstore_covers by exact Byte.
    destruct (Z.eqb_spec (v_wcell shape lane other k) (v_wcell shape cell_lane member chunk)) as [Same|];[|reflexivity].
    exfalso;destruct (wcell_injective other k cell_lane member chunk Other ltac:(lia) Member Chunk Lane Same) as [E _];lia.
Qed.

End Apart.

(** The owner's scan writes only its own tile row. *)
Variables (input_bytes mask_bytes:Z->list Z).
Local Notation scan_at t:=(owner_scan_events shape cfg context rows block lane input_bytes mask_bytes tile tile_domain tile_base
  mtile mtile_domain mtile_base t).
Lemma row_cell_injective : forall row column other_row other_column,0<=row -> 0<=other_row ->
  (column<Z.to_nat W)%nat -> (other_column<Z.to_nat W)%nat ->
  row*P+Z.of_nat column=other_row*P+Z.of_nat other_column -> row=other_row /\ column=other_column.
Proof.
  intros row column other_row other_column Row Other_row Column Other_column Same;unfold s_pitch,s_width in *.
  assert (row=other_row).
  { destruct (Z.lt_total row other_row) as [Less|[Equal|Greater]];[|exact Equal|];exfalso.
    - assert ((row+1)*(32*Z.of_nat K+1)<=other_row*(32*Z.of_nat K+1)) by (apply Z.mul_le_mono_nonneg_r;lia);lia.
    - assert ((other_row+1)*(32*Z.of_nat K+1)<=row*(32*Z.of_nat K+1)) by (apply Z.mul_le_mono_nonneg_r;lia);lia. }
  subst other_row;split;[reflexivity|lia].
Qed.

Lemma tile_load_quiet : forall position raw id offset,
  writes_cell (tile_load cfg context tile tile_domain tile_base position raw) id offset=false.
Proof. intros;unfold tile_load,tile_word;rewrite word_writes_cell by apply store_bytes_shape;reflexivity. Qed.
Lemma mtile_load_quiet : forall position raw id offset,
  writes_cell (mtile_word cfg context mtile mtile_domain mtile_base ReadAccess position raw) id offset=false.
Proof. intros;unfold mtile_word;rewrite word_writes_cell by apply store_bytes_shape;reflexivity. Qed.
Lemma masked_reads_quiet : forall position raw id offset,
  cell_writes id offset (s_masked shape [mtile_word cfg context mtile mtile_domain mtile_base ReadAccess position raw])=[].
Proof.
  intros;unfold s_masked;destruct (shape_masked shape);[|reflexivity].
  unfold cell_writes;cbn [filter];rewrite mtile_load_quiet;reflexivity.
Qed.

Theorem scan_cell_writes : forall t member column byte,(column<Z.to_nat W)%nat -> 0<=byte<4 ->
  cell_writes tile_id (4*(Z.of_nat member*P+Z.of_nat column)+byte) (scan_at t)=
  if v_owner shape rows block lane && Z.eqb lane (Z.of_nat member) then
    [store (lane*P+Z.of_nat column) (scan_raw shape (scan_input shape (fun g=>word_raw cfg (input_bytes g)) (fun q=>word_raw cfg (mask_bytes q)))
      (owner_row_base shape block lane) (stored_count shape (t*Z.to_nat W+column)))] else [].
Proof.
  intros t member column byte Column Byte;unfold owner_scan_events.
  destruct (v_owner shape rows block lane);cbn [andb];[|reflexivity].
  rewrite cell_writes_flat_map.
  assert (Cell:forall other,cell_writes tile_id (4*(Z.of_nat member*P+Z.of_nat column)+byte)
      (scan_cell_events shape cfg context lane (fun g=>word_raw cfg (input_bytes g)) (fun q=>word_raw cfg (mask_bytes q))
        tile tile_domain tile_base mtile mtile_domain mtile_base (owner_row_base shape block lane) (t*Z.to_nat W) other)=
      if Z.eqb (lane*P+Z.of_nat other) (Z.of_nat member*P+Z.of_nat column) then
      [store (lane*P+Z.of_nat other) (scan_raw shape (scan_input shape (fun g=>word_raw cfg (input_bytes g)) (fun q=>word_raw cfg (mask_bytes q)))
        (owner_row_base shape block lane) (stored_count shape (t*Z.to_nat W+other)))] else []).
  { intros other;unfold scan_cell_events;rewrite !cell_writes_app,masked_reads_quiet.
    unfold cell_writes at 1;cbn [filter];rewrite tile_load_quiet;cbn [app].
    unfold cell_writes;cbn [filter];rewrite store_covers by exact Byte.
    destruct (Z.eqb _ _);reflexivity. }
  destruct (Z.eqb_spec lane (Z.of_nat member)) as [Same|Different].
  - rewrite (flat_map_seq_single _ _ (Z.to_nat W) column Column).
    + rewrite Cell,Same,Z.eqb_refl;reflexivity.
    + intros other Other Different;rewrite Cell.
      destruct (Z.eqb_spec (lane*P+Z.of_nat other) (Z.of_nat member*P+Z.of_nat column)) as [E|];[|reflexivity].
      exfalso;destruct (row_cell_injective lane other (Z.of_nat member) column ltac:(lia) ltac:(lia) Other Column E);lia.
  - apply flat_map_none;intros other Inside;apply in_seq in Inside;rewrite Cell.
    destruct (Z.eqb_spec (lane*P+Z.of_nat other) (Z.of_nat member*P+Z.of_nat column)) as [E|];[|reflexivity].
    exfalso;destruct (row_cell_injective lane other (Z.of_nat member) column ltac:(lia) ltac:(lia) ltac:(lia) Column E);lia.
Qed.

Lemma copy_writes_tiles : forall t,writes_within tile_id mtile_id (copy_at t).
Proof.
  intros t;apply writes_within_flat_map;intros member _;unfold copy_member_events.
  destruct (v_active _ _ _ _);[|intros e []].
  intros event Inside _;apply in_app_or in Inside as [Inside|Inside].
  - apply in_map_iff in Inside as [chunk [<- _]];left;reflexivity.
  - unfold s_masked in Inside;destruct (shape_masked shape);[|contradiction].
    unfold copy_word_events in Inside;apply in_map_iff in Inside as [chunk [<- _]];right;reflexivity.
Qed.
Lemma scan_writes_tile : forall t,writes_into tile_id (scan_at t).
Proof.
  intros t;unfold owner_scan_events;destruct (v_owner _ _ _ _);[|intros e []].
  apply writes_into_flat_map;intros column _ event Inside Mode;unfold scan_cell_events in Inside.
  apply in_app_or in Inside as [[<-|[]]|Inside];[discriminate|].
  apply in_app_or in Inside as [Inside|[<-|[]]];[|reflexivity].
  unfold s_masked in Inside;destruct (shape_masked shape);[destruct Inside as [<-|[]];discriminate|contradiction].
Qed.
Lemma next_reads : forall t (input:memref_descriptor) domain base (mask:memref_descriptor) mask_domain mask_base id,
  writes_into id (next_events shape cfg context rows block lane input_bytes mask_bytes input domain base mask mask_domain mask_base t).
Proof.
  intros t input domain base mask mask_domain mask_base id;unfold next_events;apply writes_into_app.
  - apply writes_into_flat_map;intros pair _.
    destruct (fetch_flag _ _ _ _ _);[intros event [<-|[]] Mode;discriminate|intros e []].
  - unfold s_masked;destruct (shape_masked shape);[|intros e []].
    apply writes_into_flat_map;intros pair _.
    destruct (fetch_flag _ _ _ _ _);[intros event [<-|[]] Mode;discriminate|intros e []].
Qed.
Variables (output:memref_descriptor) (output_domain:memory_domain) (output_base:Z).
Lemma out_writes_output : forall start value,
  writes_into (view_allocation output) (out_events shape cfg context rows block lane tile tile_domain tile_base output output_domain
    output_base start value).
Proof.
  intros start value;apply writes_into_flat_map;intros member _;unfold out_member_events.
  destruct (v_active _ _ _ _);[|intros e []].
  apply writes_into_flat_map;intros chunk _ event [<-|[<-|[]]] Mode;[discriminate|reflexivity].
Qed.

(** Which output words the copy-out writes. *)
Local Notation output_id:=(view_allocation output).
Lemma output_store_covers : forall position raw byte g,0<=byte<4 ->
  writes_cell (output_store cfg context output output_domain output_base position raw) output_id (4*g+byte)=Z.eqb position g.
Proof.
  intros position raw byte g Byte;unfold output_store.
  rewrite word_writes_cell by apply store_bytes_shape;rewrite Nat.eqb_refl;cbn [andb].
  destruct (Z.eqb_spec position g) as [->|Different].
  - rewrite (proj2 (Z.leb_le _ _)),(proj2 (Z.ltb_lt _ _)) by lia;reflexivity.
  - destruct (Z.leb_spec (4*position) (4*g+byte));[|reflexivity].
    destruct (Z.ltb_spec (4*g+byte) (4*position+4));[lia|reflexivity].
Qed.
Theorem out_cell_writes : forall start value g byte,0<=byte<4 ->
  cell_writes output_id (4*g+byte) (out_events shape cfg context rows block lane tile tile_domain tile_base output output_domain
    output_base start value)=
  flat_map (fun member=>if v_active shape rows block member then flat_map (fun chunk=>
    if Z.eqb (v_at shape block lane member chunk start) g then
      [output_store cfg context output output_domain output_base g (value member chunk)] else []) (s_chunks shape) else [])
    (s_members shape).
Proof.
  intros start value g byte Byte;unfold out_events;rewrite cell_writes_flat_map;apply flat_map_ext;intros member.
  unfold out_member_events;destruct (v_active _ _ _ _);[|reflexivity].
  rewrite cell_writes_flat_map;apply flat_map_ext;intros chunk.
  unfold out_chunk_events,cell_writes;cbn [filter].
  replace (writes_cell (tile_load cfg context tile tile_domain tile_base _ _) _ _) with false
    by (unfold tile_load,tile_word;rewrite word_writes_cell by apply store_bytes_shape;reflexivity).
  rewrite output_store_covers by exact Byte.
  destruct (Z.eqb_spec (v_at shape block lane member chunk start) g) as [->|];reflexivity.
Qed.
End Cells.
