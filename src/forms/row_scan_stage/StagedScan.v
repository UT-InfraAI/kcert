(** * The owner's scan of one staged tile row.
    The owner lane of a member row reads the row's tile cells in order, folds
    the source operation into its carry and writes every partial result back.
    A masked scan's element is the cell's input word times the converted byte of
    its mask word, read from the word tile. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps FloatingMode FloatingCompute
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps StagedThread StagedControl StagedValues
  StagedPrefix StagedTile StagedWords.
Import ListNotations.
Open Scope Z_scope.

Lemma signed_index_small : forall z,0<=z<2^62 -> signed_bits Index64 Index z=z.
Proof.
  intros z Range;unfold signed_bits,normalize_bits;change (scalar_modulus Index64 Index) with (2^64);
    change (scalar_half Index64 Index) with (2^63);rewrite Z.mod_small by lia.
  destruct (Z.geb_spec (z) (2^63));lia.
Qed.
Lemma make_index_small : forall z,0<=z<2^62 -> make_bits Index64 Index z=Bits Index z.
Proof. intros z Range;unfold make_bits,normalize_bits;change (scalar_modulus Index64 Index) with (2^64);rewrite Z.mod_small by lia;reflexivity. Qed.
Lemma f32_check : forall raw,raw_ok raw -> runtime_binding_check Index64 f32_type (fb raw)=true.
Proof. intros raw Raw;apply floating_check_bits,raw_ok_validb,Raw. Qed.
Lemma signed_range_small : forall z,0<=z<2^62 -> signed_index_rangeb Index64 z=true.
Proof.
  intros z Range;unfold signed_index_rangeb;change (scalar_half Index64 Index) with (2^63).
  rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;lia.
Qed.
(** A forward scan's positions are its elements' own. *)
Lemma mirror_forward : forall shape g,shape_reverse shape=false -> mirror shape g=g.
Proof.
  intros shape g Forward;unfold mirror,s_flip;rewrite Forward.
  destruct (Z.eq_dec (shape_columns shape) 0) as [Zero|Nonzero].
  - rewrite Zero,Z.mod_0_r;lia.
  - rewrite Z.mul_comm;symmetry;apply Z.div_mod;exact Nonzero.
Qed.

Section Scan.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Local Notation C:=(shape_columns shape).
Local Notation W:=(s_width shape).
Local Notation P:=(s_pitch shape).
Local Notation MP:=(s_mpitch shape).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Local Notation owner:=(execution_access_context context).
Variable lane:Z.
Hypothesis lane_range:0<=lane<Z.of_nat R.
Hypothesis members_range:(1<=R<=16)%nat.
Hypothesis chunks_range:(1<=K<=8)%nat.
Hypothesis masked_forward:shape_masked shape=true -> shape_reverse shape=false.
(** The input words, at their own positions, and the mask words. *)
Variables (word mask_word:Z->Z).
Hypothesis words_ok:forall g,raw_ok (word g).
Hypothesis masks_ok:forall q,raw_ok (mask_word q).
Local Notation input_raw:=(scan_input shape word mask_word).
Local Notation x_raw:=(fun g=>word (mirror shape g)).
Variables (mode:floating_rounding) (code:floating_compute_binary_operation).
Hypothesis operation:shape_operation shape=FloatBinary Binary32 mode code.
Hypothesis initial_ok:raw_ok (shape_initial_bits shape).
Variables (tile:memref_descriptor) (tile_domain:memory_domain) (tile_base:Z).
Variables (mtile:memref_descriptor) (mtile_domain:memory_domain) (mtile_base:Z).
Variable row_base:Z.

Local Notation scan:=(scan_raw shape input_raw row_base).
Definition scan_cell_events (start:nat) (column:nat) :=
  let g:=row_base+Z.of_nat (start+column) in
  [tile_load cfg context tile tile_domain tile_base (lane*P+Z.of_nat column) (x_raw g)]++
  s_masked shape [mtile_word cfg context mtile mtile_domain mtile_base ReadAccess (lane*MP+Z.of_nat column/4) (mask_word (g/4))]++
  [tile_store cfg context tile tile_domain tile_base (lane*P+Z.of_nat column) (scan (stored_count shape (start+column)))].

Definition scan_parent expected types rest penv := {|resume_exit:=expected;resume_types:=types;resume_results:=[id_next];
  resume_region:=rest;resume_environment:=penv|}.

(** The identifiers a masked element binds. *)
Definition element_key id :=
  id=id_jq \/ id=id_jr \/ id=id_mc \/ id=id_wf \/ id=id_word \/ id=id_shift_index \/ id=id_shift \/ id=id_shifted \/
  id=id_byte \/ id=id_weight \/ id=id_product.

Record scan_env (penv:runtime_environment) : Prop := {
  scan_own_base:penv id_own_base=index_value (lane*P);
  scan_tile:penv id_tile=Some (FloatingMemrefBinding Binary32 tile);
  scan_fresh:forall id,(id=id_j \/ id=id_acc \/ id=id_cell \/ id=id_x \/ id=id_sum \/ element_key id) -> penv id=None;
  scan_four:shape_masked shape=true -> penv id_four=index_value 4;
  scan_eight:shape_masked shape=true -> penv id_eight=index_value 8;
  scan_byte_mask:shape_masked shape=true -> penv id_byte_mask=Some (ScalarBinding (Bits (Integer W32) 255));
  scan_own_mbase:shape_masked shape=true -> penv id_own_mbase=index_value (lane*MP);
  scan_mtile:shape_masked shape=true -> penv id_mtile=Some (FloatingMemrefBinding Binary32 mtile);
}.
Definition scan_words (start:nat) (from:nat) memory := forall column,(from<=column<Z.to_nat W)%nat ->
  word_at memory (view_allocation tile) (lane*P+Z.of_nat column) (flat_store_bytes cfg (x_raw (row_base+Z.of_nat (start+column)))).
Definition mask_words (start:nat) memory := shape_masked shape=true -> forall column,(column<Z.to_nat W)%nat ->
  word_at memory (view_allocation mtile) (lane*MP+Z.of_nat column/4) (flat_store_bytes cfg (mask_word ((row_base+Z.of_nat (start+column))/4))).
Definition mask_view memory := shape_masked shape=true ->
  view_at Index64 cfg owner ReadAccess memory mtile (Z.of_nat R*MP) mtile_domain mtile_base /\ view_allocation mtile<>view_allocation tile.

Lemma width_nat : Z.of_nat (Z.to_nat W)=W.
Proof. unfold s_width;lia. Qed.
Lemma own_cell_range : forall column,(column<Z.to_nat W)%nat -> 0<=lane*P+Z.of_nat column<Z.of_nat R*P.
Proof.
  intros column Below;pose proof width_nat;unfold s_pitch in *.
  assert (Z.of_nat column<W) by lia;assert (lane+1<=Z.of_nat R) by lia;nia.
Qed.
Lemma own_wcell_range : forall column,(column<Z.to_nat W)%nat -> 0<=lane*MP+Z.of_nat column/4<Z.of_nat R*MP.
Proof.
  intros column Below;pose proof width_nat;unfold s_mpitch,s_width in *.
  assert (Q:0<=Z.of_nat column/4<8*Z.of_nat K) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (lane+1<=Z.of_nat R) by lia;nia.
Qed.
Lemma scan_ok : forall count,raw_ok (scan count).
Proof. exact (scan_raw_ok shape input_raw mode code operation (scan_input_ok shape word mask_word words_ok) initial_ok row_base). Qed.

Ltac ids := unfold id_j,id_acc,id_cell,id_x,id_sum,id_own_base,id_tile,element_key,id_jq,id_jr,id_mc,id_wf,id_word,id_shift_index,
  id_shift,id_shifted,id_byte,id_weight,id_product,id_four,id_eight,id_byte_mask,id_own_mbase,id_mtile in *.

Lemma operands_lookup : forall env acc x value,env id_acc=Some (fb acc) -> env value=Some (fb x) ->
  lookup_bindings env (if shape_acc_first shape then [id_acc;value] else [value;id_acc])=Returned (op_arguments shape acc x).
Proof.
  intros env acc x value Acc X;unfold op_arguments;destruct (shape_acc_first shape);cbn [lookup_bindings];rewrite Acc,X;reflexivity.
Qed.

(** The masked element of scan position [column]: one word-tile read, then the byte, its conversion and the product. *)
Theorem element_run : forall env memory column x mw expected types rest,shape_masked shape=true -> (column<Z.to_nat W)%nat ->
  env id_j=index_value (Z.of_nat column) -> env id_x=Some (fb x) -> raw_ok x -> raw_ok mw ->
  env id_four=index_value 4 -> env id_eight=index_value 8 -> env id_byte_mask=Some (ScalarBinding (Bits (Integer W32) 255)) ->
  env id_own_mbase=index_value (lane*MP) -> env id_mtile=Some (FloatingMemrefBinding Binary32 mtile) ->
  (forall id,element_key id -> env id=None) ->
  view_at Index64 cfg owner ReadAccess memory mtile (Z.of_nat R*MP) mtile_domain mtile_base ->
  word_at memory (view_allocation mtile) (lane*MP+Z.of_nat column/4) (flat_store_bytes cfg mw) ->
  exists steps local,segment_run Index64 cfg context expected types (s_block (s_element shape) rest) env memory steps rest local memory /\
    run_events steps=[mtile_word cfg context mtile mtile_domain mtile_base ReadAccess (lane*MP+Z.of_nat column/4) mw] /\
    (length steps=11)%nat /\ local id_product=Some (fb (masked_raw shape x mw (Z.of_nat column mod 4))) /\
    (forall id,~element_key id -> local id=env id).
Proof.
  intros env memory column x mw expected types rest Masked Column J X Xok Mw Four Eight Byte_mask Own_mbase Mtile Fresh Read Wordat.
  pose proof width_nat as Width.
  set (c:=Z.of_nat column) in *.
  assert (Cr:0<=c<W) by lia.
  assert (Wb:W<2^20) by (unfold s_width;lia).
  pose proof (own_wcell_range column Column) as Cell_range.
  set (q:=c/4);set (r:=c mod 4).
  assert (Qr:0<=q<=c) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;lia]).
  assert (Rr:0<=r<4) by (apply Z.mod_pos_bound;lia).
  assert (MPr:0<MP<2^20) by (unfold s_mpitch;lia).
  set (shifted:=Z.shiftr mw (r*8)).
  assert (Sh:0<=shifted<2^32).
  { unfold shifted;rewrite Z.shiftr_div_pow2 by lia;split;[apply Z.div_pos;[unfold raw_ok in Mw;lia|apply Z.pow_pos_nonneg;lia]|].
    apply (Z.le_lt_trans _ mw);[apply Z.div_le_upper_bound;[apply Z.pow_pos_nonneg;lia|];
      assert (1<=2^(r*8)) by (apply Z.pow_le_mono_r with (a:=2) (b:=0) (c:=r*8);lia||(change 1 with (2^0);apply Z.pow_le_mono_r;lia));
      unfold raw_ok in Mw;nia|unfold raw_ok in Mw;lia]. }
  set (byte:=Z.land shifted 255).
  assert (By:0<=byte<256) by (apply land_byte_range;lia).
  assert (ByW:0<=byte<2^32) by lia.
  set (weight:=weight_raw shape byte).
  set (e1:=extend env id_jq (ScalarBinding (Bits Index q))).
  set (e2:=extend e1 id_jr (ScalarBinding (Bits Index r))).
  set (e3:=extend e2 id_mc (ScalarBinding (Bits Index (lane*MP+q)))).
  set (e4:=extend e3 id_wf (fb mw)).
  set (e5:=extend e4 id_word (ScalarBinding (Bits (Integer W32) mw))).
  set (e6:=extend e5 id_shift_index (ScalarBinding (Bits Index (r*8)))).
  set (e7:=extend e6 id_shift (ScalarBinding (Bits (Integer W32) (r*8)))).
  set (e8:=extend e7 id_shifted (ScalarBinding (Bits (Integer W32) shifted))).
  set (e9:=extend e8 id_byte (ScalarBinding (Bits (Integer W32) byte))).
  set (e10:=extend e9 id_weight (fb weight)).
  set (e11:=extend e10 id_product (fb (product_raw shape x weight))).
  destruct (load_stored_raw cfg mw Mw) as [Loaded Loaded_value].
  set (ev:=word_event owner ReadAccess (view_allocation mtile) mtile_domain mtile_base (lane*MP+q) (flat_load_value Index64 cfg (flat_store_bytes cfg mw)) (flat_store_bytes cfg mw)).
  exists [None;None;None;Some ev;None;None;None;None;None;None;None],e11.
  split;[|split;[cbn [run_events observation_list app];unfold ev,mtile_word;rewrite Loaded_value;reflexivity|split;[reflexivity|split]]].
  - unfold s_element,s_masked;rewrite Masked;unfold s_block,s_add;cbn [fold_right].
    change [None;None;None;Some ev;None;None;None;None;None;None;None]
      with ([@None byte_access_event]++[None]++[None]++[Some ev]++
        [None]++[None]++[None]++[None]++[None]++[None]++[None]).
    eapply segment_trans;[eapply (segment_scalar cfg context checked);[apply lookup_scalars_two;[exact J|exact Four]|
      apply eval_index_quotient;change (scalar_modulus Index64 Index) with (2^64);lia|apply bind_fresh_extend;apply Fresh;ids;tauto]|].
    eapply segment_trans;[eapply (segment_scalar cfg context checked);[apply lookup_scalars_two;[unfold e1;rewrite extend_other by (ids;lia);exact J|
      unfold e1;rewrite extend_other by (ids;lia);exact Four]|
      apply eval_index_remainder;change (scalar_modulus Index64 Index) with (2^64);lia|
      apply bind_fresh_extend;unfold e1;rewrite extend_other by (ids;lia);apply Fresh;ids;tauto]|].
    eapply segment_trans;[eapply (segment_scalar cfg context checked);[apply lookup_scalars_two;[unfold e2,e1;rewrite !extend_other by (ids;lia);exact Own_mbase|
      unfold e2;rewrite extend_other by (ids;lia);unfold e1;apply extend_same]|
      apply eval_index_add;change (scalar_modulus Index64 Index) with (2^64);nia|
      apply bind_fresh_extend;unfold e2,e1;rewrite !extend_other by (ids;lia);apply Fresh;ids;tauto]|].
    eapply segment_trans;[eapply (segment_word_load cfg context checked);[exact Read|exact Cell_range|
      unfold e3,e2,e1;rewrite !extend_other by (ids;lia);exact Mtile|unfold e3;apply extend_same|exact Wordat|]|].
    { rewrite Loaded;apply bind_fresh_extend;unfold e3,e2,e1;rewrite !extend_other by (ids;lia);apply Fresh;ids;tauto. }
    fold e4.
    eapply segment_trans;[eapply (segment_floating_step cfg context checked);[cbn [lookup_bindings];unfold e4;rewrite extend_same;reflexivity|
      apply eval_float_word;exact Mw|apply bind_fresh_extend;unfold e4,e3,e2,e1;rewrite !extend_other by (ids;lia);apply Fresh;ids;tauto]|].
    fold e5.
    eapply segment_trans;[eapply (segment_scalar cfg context checked);[apply lookup_scalars_two;[unfold e5,e4,e3;rewrite !extend_other by (ids;lia);
      unfold e2;apply extend_same|unfold e5,e4,e3,e2,e1;rewrite !extend_other by (ids;lia);exact Eight]|
      apply eval_index_multiply;change (scalar_modulus Index64 Index) with (2^64);lia|
      apply bind_fresh_extend;unfold e5,e4,e3,e2,e1;rewrite !extend_other by (ids;lia);apply Fresh;ids;tauto]|].
    fold e6.
    eapply segment_trans;[eapply (segment_scalar cfg context checked);[cbn [lookup_scalars];unfold e6;rewrite extend_same;reflexivity|
      apply eval_index_to_word;lia|apply bind_fresh_extend;unfold e6,e5,e4,e3,e2,e1;rewrite !extend_other by (ids;lia);apply Fresh;ids;tauto]|].
    fold e7.
    eapply segment_trans;[eapply (segment_scalar cfg context checked);[apply lookup_scalars_two;[unfold e7,e6;rewrite !extend_other by (ids;lia);
      unfold e5;apply extend_same|unfold e7;apply extend_same]|
      apply eval_word_shift_right;[unfold raw_ok in Mw;lia|lia]|
      apply bind_fresh_extend;unfold e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (ids;lia);apply Fresh;ids;tauto]|].
    fold shifted e8.
    eapply segment_trans;[eapply (segment_scalar cfg context checked);[apply lookup_scalars_two;[unfold e8;apply extend_same|
      unfold e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (ids;lia);exact Byte_mask]|
      apply eval_word_and;exact Sh|
      apply bind_fresh_extend;unfold e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (ids;lia);apply Fresh;ids;tauto]|].
    fold byte e9.
    eapply segment_trans;[eapply (segment_floating_step cfg context checked);[cbn [lookup_bindings];unfold e9;rewrite extend_same;reflexivity|
      apply eval_weight;exact ByW|apply bind_fresh_extend;unfold e9,e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (ids;lia);apply Fresh;ids;tauto]|].
    fold weight e10.
    eapply (segment_floating_step cfg context checked);[cbn [lookup_bindings];unfold e10,e9,e8,e7,e6,e5,e4,e3,e2,e1;
      rewrite extend_same,!extend_other,X by (ids;lia);reflexivity|
      apply eval_product;[exact Xok|apply weight_raw_ok]|
      apply bind_fresh_extend;unfold e10,e9,e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (ids;lia);apply Fresh;ids;tauto].
  - unfold e11;rewrite extend_same;unfold masked_raw,word_byte,weight,byte,shifted;rewrite (Z.mul_comm r 8);reflexivity.
  - intros id Out;unfold e11,e10,e9,e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (intros ->;apply Out;ids;tauto);reflexivity.
Qed.

Theorem scan_iterations : forall penv start count column memory,(column+count=Z.to_nat W)%nat -> scan_env penv ->
  (shape_masked shape=true -> (row_base+Z.of_nat start) mod 4=0) ->
  view_at Index64 cfg owner ReadAccess memory tile (Z.of_nat R*P) tile_domain tile_base ->
  view_at Index64 cfg owner WriteAccess memory tile (Z.of_nat R*P) tile_domain tile_base ->
  mask_view memory -> scan_words start column memory -> mask_words start memory ->
  exists steps final_memory,(forall expected types after,loop_iterations Index64 cfg context (scan_parent expected types after penv) id_j [id_acc]
    [f32_type] (s_scan_body shape) W 1 (Z.of_nat column) [fb (scan (start+column))] memory steps [fb (scan (start+Z.to_nat W))] final_memory) /\
    run_events steps=flat_map (scan_cell_events start) (seq column count) /\ memory_headers_equal memory final_memory /\
    (length steps<=16*count)%nat.
Proof.
  intros penv start count;induction count as [|count IH];intros column memory Total Env Aligned Read Write Mview Words Masks.
  - replace (start+column)%nat with (start+Z.to_nat W)%nat by lia.
    exists [],memory;split;[intros expected types after;apply LoopExit;[pose proof width_nat;lia|cbn [runtime_arguments_check];rewrite f32_check;[reflexivity|apply scan_ok]]|].
    split;[reflexivity|split;[apply headers_refl|cbn;lia]].
  - assert (Below:(column<Z.to_nat W)%nat) by lia.
    pose proof (own_cell_range column Below) as Cell_range.
    pose proof width_nat as Width.
    set (g:=row_base+Z.of_nat (start+column)).
    set (acc:=scan (start+column)) in *.
    set (x:=x_raw g) in *.
    set (y:=input_raw g).
    set (position:=lane*P+Z.of_nat column) in *.
    set (sum:=op_raw shape acc y).
    set (stored:=if shape_exclusive shape then acc else sum).
    set (e1:=extend (extend penv id_j (ScalarBinding (Bits Index (Z.of_nat column)))) id_acc (fb acc)).
    set (e2:=extend e1 id_cell (ScalarBinding (Bits Index position))).
    set (e3:=extend e2 id_x (fb x)).
    set (next_memory:=store_word memory (view_allocation tile) position (flat_store_bytes cfg stored)).
    pose proof (Words column (conj (le_n _) Below)) as Word.
    destruct (load_stored_raw cfg x (words_ok _)) as [Loaded Loaded_value].
    destruct (op_raw_exact shape mode code operation acc y (scan_ok _) (scan_input_ok shape word mask_word words_ok _)) as [Eval Sum_ok].
    fold sum in Eval,Sum_ok.
    assert (Stored_ok:raw_ok stored) by (unfold stored;destruct (shape_exclusive shape);[apply scan_ok|exact Sum_ok]).
    assert (Head:segment_run Index64 cfg context YieldExit [f32_type] (s_scan_body shape) e1 memory
      ([None]++[Some (tile_load cfg context tile tile_domain tile_base position x)])
      (s_block (s_element shape++[s_operation shape id_sum id_acc (s_value shape);
        StoreInstruction id_tile (if shape_exclusive shape then id_acc else id_sum) [id_cell]]) (RegionEnd YieldExit [id_sum])) e3 memory).
    { unfold s_scan_body,s_block at 1;rewrite fold_right_app;cbn [fold_right];unfold s_add.
      eapply segment_trans;[eapply (segment_scalar cfg context checked);[|apply eval_index_add|apply bind_fresh_extend]|].
      { apply lookup_scalars_two;[unfold e1;rewrite !extend_other by (ids;lia);exact (scan_own_base _ Env)|
          unfold e1;rewrite extend_other by (ids;lia);apply extend_same]. }
      1-3:unfold position,s_pitch,s_width in *;change (scalar_modulus Index64 Index) with (2^64);nia.
      { unfold e1;rewrite !extend_other by (ids;lia);apply (scan_fresh _ Env);tauto. }
      fold position e2.
      assert (Tile2:e2 id_tile=Some (FloatingMemrefBinding Binary32 tile))
        by (unfold e2,e1;rewrite !extend_other by (ids;lia);exact (scan_tile _ Env)).
      assert (Fresh2:e2 id_x=None) by (unfold e2,e1;rewrite !extend_other by (ids;lia);apply (scan_fresh _ Env);tauto).
      pose proof (segment_word_load cfg context checked YieldExit [f32_type] id_x id_tile id_cell
        (s_block (s_element shape++[s_operation shape id_sum id_acc (s_value shape);
          StoreInstruction id_tile (if shape_exclusive shape then id_acc else id_sum) [id_cell]]) (RegionEnd YieldExit [id_sum]))
        e2 memory tile (Z.of_nat R*P) tile_domain tile_base position (flat_store_bytes cfg x)
        (extend e2 id_x (flat_load_binding Index64 cfg (flat_store_bytes cfg x))) Read Cell_range Tile2 (extend_same _ _ _) Word
        (bind_fresh_extend _ _ _ Fresh2)) as Load.
      rewrite Loaded,Loaded_value in Load;fold e3 in Load;exact Load. }
    (** The element: the loaded word, or its masked product. *)
    assert (Element:exists steps_e e4,segment_run Index64 cfg context YieldExit [f32_type]
        (s_block (s_element shape++[s_operation shape id_sum id_acc (s_value shape);
          StoreInstruction id_tile (if shape_exclusive shape then id_acc else id_sum) [id_cell]]) (RegionEnd YieldExit [id_sum])) e3 memory
        steps_e (s_block [s_operation shape id_sum id_acc (s_value shape);
          StoreInstruction id_tile (if shape_exclusive shape then id_acc else id_sum) [id_cell]] (RegionEnd YieldExit [id_sum])) e4 memory /\
        run_events steps_e=s_masked shape [mtile_word cfg context mtile mtile_domain mtile_base ReadAccess (lane*MP+Z.of_nat column/4)
          (mask_word (g/4))] /\ (length steps_e<=11)%nat /\
        e4 (s_value shape)=Some (fb y) /\ (forall id,~element_key id -> e4 id=e3 id)).
    { unfold s_value,s_masked;destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked];[rewrite Masked|apply Bool.not_true_is_false in Unmasked;rewrite Unmasked].
      - destruct (Mview Masked) as [Mread Apart].
        assert (Aligned':(row_base+Z.of_nat start) mod 4=0) by exact (Aligned Masked).
        destruct (element_run e3 memory column x (mask_word (g/4)) YieldExit [f32_type]
          (s_block [s_operation shape id_sum id_acc id_product;
            StoreInstruction id_tile (if shape_exclusive shape then id_acc else id_sum) [id_cell]] (RegionEnd YieldExit [id_sum]))
          Masked Below) as [steps_e [e4 [Seg [Ev [Len [Product Frame]]]]]].
        + unfold e3,e2,e1;rewrite !extend_other by (ids;lia);apply extend_same.
        + unfold e3;apply extend_same.
        + apply words_ok.
        + apply masks_ok.
        + unfold e3,e2,e1;rewrite !extend_other by (ids;lia);exact (scan_four _ Env Masked).
        + unfold e3,e2,e1;rewrite !extend_other by (ids;lia);exact (scan_eight _ Env Masked).
        + unfold e3,e2,e1;rewrite !extend_other by (ids;lia);exact (scan_byte_mask _ Env Masked).
        + unfold e3,e2,e1;rewrite !extend_other by (ids;lia);exact (scan_own_mbase _ Env Masked).
        + unfold e3,e2,e1;rewrite !extend_other by (ids;lia);exact (scan_mtile _ Env Masked).
        + intros id Key;unfold e3,e2,e1;rewrite !extend_other by (ids;destruct Key as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]];lia).
          apply (scan_fresh _ Env);tauto.
        + exact Mread.
        + exact (Masks Masked column Below).
        + exists steps_e,e4;split;[unfold s_block in Seg|];
            [unfold s_block;rewrite fold_right_app;exact Seg|split;[exact Ev|split;[lia|split;[|exact Frame]]]].
          rewrite Product;unfold y,scan_input;rewrite Masked.
          unfold x;rewrite mirror_forward by exact (masked_forward Masked).
          f_equal;f_equal;f_equal.
          unfold g;rewrite Nat2Z.inj_add,Z.add_assoc.
          rewrite Z.add_mod by lia;rewrite Aligned',Z.add_0_l,Z.mod_mod by lia;reflexivity.
      - exists [],e3;split;[unfold s_element,s_masked;rewrite Unmasked;cbn [app];apply segment_refl|split;[reflexivity|split;[cbn;lia|split;[|reflexivity]]]].
        unfold e3;rewrite extend_same;unfold y;rewrite scan_input_unmasked by exact Unmasked;reflexivity. }
    destruct Element as [steps_e [e4 [Seg_e [Events_e [Length_e [Value Frame]]]]]].
    set (e5:=extend e4 id_sum (fb sum)).
    assert (Tail:segment_run Index64 cfg context YieldExit [f32_type]
        (s_block [s_operation shape id_sum id_acc (s_value shape);
          StoreInstruction id_tile (if shape_exclusive shape then id_acc else id_sum) [id_cell]] (RegionEnd YieldExit [id_sum])) e4 memory
        ([None]++[Some (tile_store cfg context tile tile_domain tile_base position stored)]) (RegionEnd YieldExit [id_sum]) e5 next_memory).
    { unfold s_block,s_operation;cbn [fold_right].
      assert (Acc4:e4 id_acc=Some (fb acc)) by (rewrite Frame by (ids;lia);unfold e3,e2;rewrite !extend_other by (ids;lia);unfold e1;apply extend_same).
      eapply segment_trans;[eapply (segment_floating_step cfg context checked);
        [apply operands_lookup;[exact Acc4|exact Value]|exact Eval|apply bind_fresh_extend]|].
      { rewrite Frame by (ids;lia);unfold e3,e2,e1;rewrite !extend_other by (ids;lia);apply (scan_fresh _ Env);tauto. }
      fold e5;eapply segment_word_store;[exact checked| |exact Cell_range|exact Stored_ok| | |].
      { exact Write. }
      { unfold e5;rewrite extend_other by (ids;lia);rewrite Frame by (ids;lia);unfold e3,e2,e1;rewrite !extend_other by (ids;lia);exact (scan_tile _ Env). }
      { unfold e5;rewrite extend_other by (ids;lia);rewrite Frame by (ids;lia);unfold e3;rewrite extend_other by (ids;lia);unfold e2;apply extend_same. }
      { unfold stored;destruct (shape_exclusive shape).
        - unfold e5;rewrite extend_other by (ids;lia);exact Acc4.
        - unfold e5;apply extend_same. } }
    assert (Body:segment_run Index64 cfg context YieldExit [f32_type] (s_scan_body shape) e1 memory
      (([None]++[Some (tile_load cfg context tile tile_domain tile_base position x)])++steps_e++
        ([None]++[Some (tile_store cfg context tile tile_domain tile_base position stored)])) (RegionEnd YieldExit [id_sum]) e5 next_memory).
    { eapply segment_trans;[exact Head|eapply segment_trans;[exact Seg_e|exact Tail]]. }
    assert (Mword_other:forall mem,mask_view mem -> mask_words start mem ->
        mask_words start (store_word mem (view_allocation tile) position (flat_store_bytes cfg stored))).
    { intros mem Mv Mw Masked other Other;apply word_at_store_other;[apply store_bytes_shape|left;exact (proj2 (Mv Masked))|exact (Mw Masked other Other)]. }
    assert (Next_words:scan_words start (S column) next_memory).
    { intros other Range;apply word_at_store_other;[apply store_bytes_shape|right;unfold position;lia|apply Words;lia]. }
    assert (Headers:memory_headers_equal memory next_memory) by apply store_word_headers.
    assert (Next_view:mask_view next_memory).
    { intros Masked;destruct (Mview Masked) as [Mread Apart];split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Mread Headers)|exact Apart]. }
    destruct (IH (S column) next_memory ltac:(lia) Env Aligned (view_at_headers _ _ _ _ _ _ _ _ _ _ Read Headers)
      (view_at_headers _ _ _ _ _ _ _ _ _ _ Write Headers) Next_view Next_words (Mword_other memory Mview Masks))
      as [rest [final [Later [Events [Final Length]]]]].
    replace (start+S column)%nat with (S (start+column)) in Later by lia.
    rewrite scan_raw_succ in Later.
    replace (input_raw (row_base+Z.of_nat (start+column))) with y in Later by reflexivity.
    fold acc sum in Later.
    exists ((([None]++[Some (tile_load cfg context tile tile_domain tile_base position x)])++steps_e++
        ([None]++[Some (tile_store cfg context tile tile_domain tile_base position stored)]))++None::rest),final.
    split;[|split;[|split;[eapply headers_trans;eassumption|rewrite !length_app;cbn [length app];lia]]].
    + intros expected types after;eapply LoopIteration with (yielded:=[fb sum]);[lia|cbn [runtime_arguments_check];rewrite f32_check;[reflexivity|apply scan_ok]|
        apply signed_range_small;unfold s_width in *;lia| |exact Body| | |].
      * rewrite make_index_small by (unfold s_width in *;lia);cbn [bind_runtime_values scan_parent resume_environment].
        rewrite bind_fresh_extend by (apply (scan_fresh _ Env);tauto);cbn [bind_execution].
        rewrite bind_fresh_extend by (rewrite extend_other by (ids;lia);apply (scan_fresh _ Env);tauto);reflexivity.
      * cbn [lookup_bindings];unfold e5;rewrite extend_same;reflexivity.
      * cbn [runtime_arguments_check];rewrite f32_check by exact Sum_ok;reflexivity.
      * replace (Z.of_nat column+1) with (Z.of_nat (S column)) by lia;exact (Later expected types after).
    + rewrite run_events_app;cbn [run_events flat_map observation_list app];fold (run_events rest);rewrite Events.
      rewrite !run_events_app,Events_e;cbn [run_events flat_map observation_list app].
      assert (Cell_events:scan_cell_events start column=[tile_load cfg context tile tile_domain tile_base position x]++
        s_masked shape [mtile_word cfg context mtile mtile_domain mtile_base ReadAccess (lane*MP+Z.of_nat column/4) (mask_word (g/4))]++
        [tile_store cfg context tile tile_domain tile_base position stored]).
      { unfold scan_cell_events;fold g;replace (scan (stored_count shape (start+column))) with stored;[reflexivity|].
        unfold stored,stored_count;destruct (shape_exclusive shape);[reflexivity|rewrite scan_raw_succ;reflexivity]. }
      cbn [seq flat_map];rewrite Cell_events,<-!app_assoc;reflexivity.
Qed.

Record scan_controls (penv:runtime_environment) (bound:Z) : Prop := {
  controls_zero:penv id_zero=index_value 0;
  controls_bound:penv id_scan_bound=index_value bound;
  controls_one:penv id_one=index_value 1;
}.

(** The owner's whole scan: the loop runs every column and its last partial result is the next carry. *)
Theorem owner_scan_run : forall penv start memory,
  scan_env penv -> scan_controls penv W -> penv id_carry=Some (fb (scan start)) -> penv id_next=None ->
  (shape_masked shape=true -> (row_base+Z.of_nat start) mod 4=0) ->
  view_at Index64 cfg owner ReadAccess memory tile (Z.of_nat R*P) tile_domain tile_base ->
  view_at Index64 cfg owner WriteAccess memory tile (Z.of_nat R*P) tile_domain tile_base ->
  mask_view memory -> scan_words start 0 memory -> mask_words start memory ->
  exists steps final_memory,(forall expected types rest,segment_run Index64 cfg context expected types (RegionDo (s_scan shape) rest) penv
    memory steps rest (extend penv id_next (fb (scan (start+Z.to_nat W)))) final_memory) /\
    run_events steps=flat_map (scan_cell_events start) (seq 0 (Z.to_nat W)) /\ memory_headers_equal memory final_memory /\
    (length steps<=16*Z.to_nat W+3)%nat.
Proof.
  intros penv start memory Env Controls Carry Next Aligned Read Write Mview Words Masks.
  pose proof width_nat as Width.
  destruct (scan_iterations penv start (Z.to_nat W) 0 memory ltac:(lia) Env Aligned Read Write Mview Words Masks)
    as [steps [final [Loop [Events [Headers Length]]]]].
  rewrite Nat.add_0_r in Loop.
  exists (None::steps),final;split;[|split;[|split;[exact Headers|cbn [length];lia]]].
  - intros expected types rest;unfold s_scan;eapply segment_for with (lo:=0) (hi:=W) (delta:=1) (values:=[fb (scan start)]);[exact checked| | | | |reflexivity| | | | |].
    + unfold lookup_scalar;rewrite (controls_zero _ _ Controls);reflexivity.
    + unfold lookup_scalar;rewrite (controls_bound _ _ Controls);reflexivity.
    + unfold lookup_scalar;rewrite (controls_one _ _ Controls);reflexivity.
    + cbn [lookup_bindings];rewrite Carry;reflexivity.
    + cbn [scalar_arguments_check];rewrite !value_wfb_index by (change (scalar_modulus Index64 Index) with (2^64);unfold s_width;lia);reflexivity.
    + cbn [runtime_arguments_check];rewrite f32_check by apply scan_ok;reflexivity.
    + rewrite signed_index_small by lia;lia.
    + rewrite !signed_index_small by (unfold s_width;lia).
      change (Z.of_nat 0) with 0 in Loop;exact (Loop _ _ _).
    + cbn [bind_runtime_values];rewrite bind_fresh_extend by exact Next;reflexivity.
  - cbn [run_events observation_list];exact Events.
Qed.

(** A lane that owns no row runs the scan loop zero times and keeps its carry. *)
Theorem idle_scan_run : forall expected types rest penv memory raw,
  scan_controls penv 0 -> penv id_carry=Some (fb raw) -> raw_ok raw -> penv id_next=None ->
  segment_run Index64 cfg context expected types (RegionDo (s_scan shape) rest) penv memory [None] rest
    (extend penv id_next (fb raw)) memory.
Proof.
  intros expected types rest penv memory raw Controls Carry Raw Next.
  unfold s_scan;eapply segment_for with (lo:=0) (hi:=0) (delta:=1) (values:=[fb raw]) (steps:=[]);[exact checked| | | | |reflexivity| | | | |].
  - unfold lookup_scalar;rewrite (controls_zero _ _ Controls);reflexivity.
  - unfold lookup_scalar;rewrite (controls_bound _ _ Controls);reflexivity.
  - unfold lookup_scalar;rewrite (controls_one _ _ Controls);reflexivity.
  - cbn [lookup_bindings];rewrite Carry;reflexivity.
  - reflexivity.
  - cbn [runtime_arguments_check];rewrite f32_check by exact Raw;reflexivity.
  - rewrite signed_index_small by lia;lia.
  - rewrite !signed_index_small by lia;apply LoopExit;[lia|cbn [runtime_arguments_check];rewrite f32_check by exact Raw;reflexivity].
  - cbn [bind_runtime_values];rewrite bind_fresh_extend by exact Next;reflexivity.
Qed.
End Scan.
