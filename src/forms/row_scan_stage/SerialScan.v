(** * The serial row-scan source and its complete run.
    The source loops over rows and, within a row, over columns with an FP32
    carry. Each column loads one input element, applies the source operation to
    the carry and stores the result (or, for an exclusive scan, the carry before
    it) to the same output element. A reverse scan visits column [C-1-c] at its
    step [c]. A masked scan multiplies each element by the converted byte of a
    32-bit mask word, read from a fourth parameter. Its single thread runs to its
    finish and its events are, row by row and step by step, the element's reads
    and one output write. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps FloatingMode FloatingCompute
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR FloatingConversionTotality FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory WordCells.
From Kcert.Forms.row_scan_stage Require Import StagedStructured StagedThread StagedControl StagedValues StagedSteps StagedScan StagedNext
  StagedOut StagedCells StagedWords.
Import ListNotations.
Open Scope Z_scope.

(** The serial source's identifiers, as the normalizer numbers them. A masked source has a fourth
    parameter; a reverse scan's column body first computes its mirrored column in four more
    instructions, and a masked scan's computes the masked element in twelve more. *)
Definition sr_input:=0%nat. Definition sr_output:=1%nat. Definition sr_rows:=2%nat. Definition sr_mask:=3%nat.
Definition sr_param (shape:staged_shape):=if shape_masked shape then 1%nat else 0%nat.
Definition sr_shift (shape:staged_shape):=if shape_reverse shape then 4%nat else 0%nat.
Definition sr_element (shape:staged_shape):=if shape_masked shape then 12%nat else 0%nat.
Definition sr_zero_of shape:=(3+sr_param shape)%nat. Definition sr_one_of shape:=(4+sr_param shape)%nat.
Definition sr_columns_of shape:=(5+sr_param shape)%nat. Definition sr_initial_of shape:=(6+sr_param shape)%nat.
Definition sr_row_of shape:=(7+sr_param shape)%nat. Definition sr_base_of shape:=(8+sr_param shape)%nat.
Definition sr_column_of shape:=(9+sr_param shape)%nat. Definition sr_acc_of shape:=(10+sr_param shape)%nat.
Definition sr_final_of shape:=(11+sr_param shape)%nat. Definition sr_succ_of shape:=(12+sr_param shape)%nat.
Definition sr_scaled_of shape:=(13+sr_param shape)%nat. Definition sr_flipped_of shape:=(14+sr_param shape)%nat.
Definition sr_index_of shape:=(11+sr_param shape+sr_shift shape)%nat. Definition sr_x_of shape:=(12+sr_param shape+sr_shift shape)%nat.
Definition sr_four_of shape:=(13+sr_param shape+sr_shift shape)%nat. Definition sr_word_index_of shape:=(14+sr_param shape+sr_shift shape)%nat.
Definition sr_lane_of shape:=(15+sr_param shape+sr_shift shape)%nat. Definition sr_word_of shape:=(16+sr_param shape+sr_shift shape)%nat.
Definition sr_eight_of shape:=(17+sr_param shape+sr_shift shape)%nat. Definition sr_shift_index_of shape:=(18+sr_param shape+sr_shift shape)%nat.
Definition sr_shift_amount_of shape:=(19+sr_param shape+sr_shift shape)%nat. Definition sr_shifted_of shape:=(20+sr_param shape+sr_shift shape)%nat.
Definition sr_byte_mask_of shape:=(21+sr_param shape+sr_shift shape)%nat. Definition sr_byte_of shape:=(22+sr_param shape+sr_shift shape)%nat.
Definition sr_weight_of shape:=(23+sr_param shape+sr_shift shape)%nat. Definition sr_product_of shape:=(24+sr_param shape+sr_shift shape)%nat.
Definition sr_value_of shape:=(12+sr_param shape+sr_shift shape+sr_element shape)%nat.
Definition sr_next_of shape:=(13+sr_param shape+sr_shift shape+sr_element shape)%nat.
Definition sr_last_of shape:=(14+sr_param shape+sr_shift shape+sr_element shape)%nat.

Lemma divmod_unique_serial : forall first second left right divisor,0<divisor -> 0<=left<divisor -> 0<=right<divisor ->
  first*divisor+left=second*divisor+right -> first=second /\ left=right.
Proof.
  intros first second left right divisor Positive Left Right Same.
  assert (first=second).
  { destruct (Z.lt_total first second) as [Less|[Equal|Greater]];[|exact Equal|];exfalso.
    - assert ((first+1)*divisor<=second*divisor) by (apply Z.mul_le_mono_nonneg_r;lia);lia.
    - assert ((second+1)*divisor<=first*divisor) by (apply Z.mul_le_mono_nonneg_r;lia);lia. }
  subst;split;[reflexivity|lia].
Qed.

Definition flagged opcode := {|scalar_instruction:=Binary opcode;scalar_operands:=[Index;Index];scalar_result:=Index;
  scalar_properties:=[OverflowFlags false false]|}.

Section Form.
Variable shape:staged_shape.
Local Notation sr_zero:=(sr_zero_of shape). Local Notation sr_one:=(sr_one_of shape).
Local Notation sr_columns:=(sr_columns_of shape). Local Notation sr_initial:=(sr_initial_of shape).
Local Notation sr_row:=(sr_row_of shape). Local Notation sr_base:=(sr_base_of shape).
Local Notation sr_column:=(sr_column_of shape). Local Notation sr_acc:=(sr_acc_of shape).
Local Notation sr_final:=(sr_final_of shape). Local Notation sr_succ:=(sr_succ_of shape).
Local Notation sr_scaled:=(sr_scaled_of shape). Local Notation sr_flipped:=(sr_flipped_of shape).
Local Notation sr_index:=(sr_index_of shape). Local Notation sr_x:=(sr_x_of shape).
Local Notation sr_value:=(sr_value_of shape).
Local Notation sr_next:=(sr_next_of shape). Local Notation sr_last:=(sr_last_of shape).
Definition serial_operation := FloatingInstruction sr_next (shape_operation shape)
  (if shape_acc_first shape then [sr_acc;sr_value] else [sr_value;sr_acc]).
(** The inclusive scan stores each result after the operation; the exclusive scan stores the
    carry before it. *)
Definition serial_update :=
  if shape_exclusive shape then
    RegionDo (StoreInstruction sr_output sr_acc [sr_index])
    (RegionDo serial_operation
    (RegionEnd YieldExit [sr_next]))
  else
    RegionDo serial_operation
    (RegionDo (StoreInstruction sr_output sr_next [sr_index])
    (RegionEnd YieldExit [sr_next])).
(** The element's index: [base+column], or [base+((column+1)*(C-1)) mod C], which is [base+C-1-column]. *)
Definition serial_index_code :=
  if shape_reverse shape then
    [ScalarInstruction sr_final (index_constant (shape_columns shape-1)) [];
     ScalarInstruction sr_succ (flagged Add) [sr_column;sr_one];
     ScalarInstruction sr_scaled (flagged Mul) [sr_succ;sr_final];
     ScalarInstruction sr_flipped (index_binary RemU) [sr_scaled;sr_columns];
     ScalarInstruction sr_index (flagged Add) [sr_base;sr_flipped]]
  else [ScalarInstruction sr_index (flagged Add) [sr_base;sr_column]].
(** The masked element: byte [index mod 4] of mask word [index / 4], converted, times the input element. *)
Definition serial_element_code :=
  if shape_masked shape then
    [ScalarInstruction (sr_four_of shape) (index_constant 4) [];
     ScalarInstruction (sr_word_index_of shape) (index_binary DivU) [sr_index;sr_four_of shape];
     ScalarInstruction (sr_lane_of shape) (index_binary RemU) [sr_index;sr_four_of shape];
     LoadInstruction (sr_word_of shape) sr_mask [sr_word_index_of shape];
     ScalarInstruction (sr_eight_of shape) (index_constant 8) [];
     ScalarInstruction (sr_shift_index_of shape) (flagged Mul) [sr_lane_of shape;sr_eight_of shape];
     ScalarInstruction (sr_shift_amount_of shape) index_to_word [sr_shift_index_of shape];
     ScalarInstruction (sr_shifted_of shape) (word_binary ShiftRightU) [sr_word_of shape;sr_shift_amount_of shape];
     ScalarInstruction (sr_byte_mask_of shape) (word_constant 255) [];
     ScalarInstruction (sr_byte_of shape) (word_binary And) [sr_shifted_of shape;sr_byte_mask_of shape];
     FloatingInstruction (sr_weight_of shape) (shape_weight shape) [sr_byte_of shape];
     FloatingInstruction (sr_product_of shape) (shape_product shape) [sr_x;sr_weight_of shape]]
  else [].
Definition serial_column_body :=
  fold_right RegionDo (RegionDo (LoadInstruction sr_x sr_input [sr_index]) (fold_right RegionDo serial_update serial_element_code))
    serial_index_code.
Definition serial_row_body :=
  RegionDo (ScalarInstruction sr_base (flagged Mul) [sr_row;sr_columns])
  (RegionDo (ForInstruction sr_zero sr_columns sr_one sr_column [sr_acc] [sr_initial] [sr_last] [FloatingType Binary32] serial_column_body)
  (RegionEnd YieldExit [])).
Definition serial_body :=
  RegionDo (ScalarInstruction sr_zero (index_constant 0) [])
  (RegionDo (ScalarInstruction sr_one (index_constant 1) [])
  (RegionDo (ScalarInstruction sr_columns (index_constant (shape_columns shape)) [])
  (RegionDo (FloatingInstruction sr_initial (FloatConstant Binary32 (shape_initial_bits shape)) [])
  (RegionDo (ForInstruction sr_zero sr_rows sr_one sr_row [] [] [] [] serial_row_body)
  (RegionEnd ReturnExit []))))).
End Form.

Section Flagged.
Local Notation modulus:=(scalar_modulus Index64 Index).
Lemma eval_flagged_add : forall left right,0<=left -> 0<=right -> left+right<modulus ->
  eval_scalar Index64 (flagged Add) [Bits Index left;Bits Index right]=Returned (Bits Index (left+right)).
Proof.
  intros left right Left Right Sum;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check flagged
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left),(value_wfb_index right) by lia.
  cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by lia;reflexivity.
Qed.
Lemma eval_flagged_multiply : forall left right,0<=left<modulus -> 0<=right<modulus -> left*right<modulus ->
  eval_scalar Index64 (flagged Mul) [Bits Index left;Bits Index right]=Returned (Bits Index (left*right)).
Proof.
  intros left right Left Right Product;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check flagged
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left),(value_wfb_index right) by lia.
  cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by nia;reflexivity.
Qed.
End Flagged.

(** The mirrored column the reverse source computes. *)
Lemma flip_remainder : forall columns column,0<=column<columns -> ((column+1)*(columns-1)) mod columns=columns-1-column.
Proof.
  intros columns column Range;symmetry;apply (Z.mod_unique _ _ column);[left;lia|ring].
Qed.

Section Run.
Variable shape:staged_shape.
Local Notation C:=(shape_columns shape).
Local Notation sr_zero:=(sr_zero_of shape). Local Notation sr_one:=(sr_one_of shape).
Local Notation sr_columns:=(sr_columns_of shape). Local Notation sr_initial:=(sr_initial_of shape).
Local Notation sr_row:=(sr_row_of shape). Local Notation sr_base:=(sr_base_of shape).
Local Notation sr_column:=(sr_column_of shape). Local Notation sr_acc:=(sr_acc_of shape).
Local Notation sr_final:=(sr_final_of shape). Local Notation sr_succ:=(sr_succ_of shape).
Local Notation sr_scaled:=(sr_scaled_of shape). Local Notation sr_flipped:=(sr_flipped_of shape).
Local Notation sr_index:=(sr_index_of shape). Local Notation sr_x:=(sr_x_of shape).
Local Notation sr_four:=(sr_four_of shape). Local Notation sr_word_index:=(sr_word_index_of shape).
Local Notation sr_lane:=(sr_lane_of shape). Local Notation sr_word:=(sr_word_of shape).
Local Notation sr_eight:=(sr_eight_of shape). Local Notation sr_shift_index:=(sr_shift_index_of shape).
Local Notation sr_shift_amount:=(sr_shift_amount_of shape). Local Notation sr_shifted:=(sr_shifted_of shape).
Local Notation sr_byte_mask:=(sr_byte_mask_of shape). Local Notation sr_byte:=(sr_byte_of shape).
Local Notation sr_weight:=(sr_weight_of shape). Local Notation sr_product:=(sr_product_of shape).
Local Notation sr_value:=(sr_value_of shape).
Local Notation sr_next:=(sr_next_of shape). Local Notation sr_last:=(sr_last_of shape).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Local Notation owner:=(execution_access_context context).
Variable rows:Z.
Hypothesis rows_range:0<=rows.
Hypothesis columns_range:0<C.
Hypothesis size_bound:rows*C+C<2^62.
Hypothesis square_bound:C*C<2^62.
Variables (mode:floating_rounding) (code:floating_compute_binary_operation).
Hypothesis operation:shape_operation shape=FloatBinary Binary32 mode code.
Hypothesis initial_ok:raw_ok (shape_initial_bits shape).
Hypothesis masked_forward:shape_masked shape=true -> shape_reverse shape=false.
Variables (input_bytes mask_bytes:Z->list Z).
(** The scan folds the elements in scan order: [input_raw (row*C+c)] is the element of step [c]. *)
Local Notation word:=(fun g=>word_raw cfg (input_bytes g)).
Local Notation mask_word:=(fun q=>word_raw cfg (mask_bytes q)).
Local Notation input_raw:=(scan_input shape word mask_word).
Variables (input:memref_descriptor) (input_domain:memory_domain) (input_base:Z).
Variables (output:memref_descriptor) (output_domain:memory_domain) (output_base:Z).
Variables (mask:memref_descriptor) (mask_domain:memory_domain) (mask_base:Z).
Variable capacity:Z.
Hypothesis capacity_range:rows*C<=capacity.
Hypothesis input_not_output:view_allocation input<>view_allocation output.
Hypothesis mask_not_output:shape_masked shape=true -> view_allocation mask<>view_allocation output.
Variable mask_extent:Z.
Hypothesis mask_extent_range:shape_masked shape=true -> 4*mask_extent=capacity.
Local Notation scan:=(scan_raw shape input_raw).

Definition serial_position row (column:nat) := row*C+s_flip shape (Z.of_nat column).
Definition serial_read g:=input_read cfg context input_bytes input input_domain input_base g.
Definition serial_mask_read q:=word_event owner ReadAccess (view_allocation mask) mask_domain mask_base q
  (flat_load_value Index64 cfg (mask_bytes q)) (mask_bytes q).
Definition serial_write g raw:=output_store cfg context output output_domain output_base g raw.
Definition element_events g := if shape_masked shape then [serial_mask_read (g/4)] else [].
Definition column_events row (column:nat) :=
  [serial_read (serial_position row column)]++element_events (serial_position row column)++
  [serial_write (serial_position row column) (scan (row*C) (stored_count shape column))].
Definition row_events row := flat_map (column_events row) (seq 0 (Z.to_nat C)).
Definition serial_events := flat_map (fun row=>row_events (Z.of_nat row)) (seq 0 (Z.to_nat rows)).

Definition mask_memory memory :=
  view_at Index64 cfg owner ReadAccess memory mask mask_extent mask_domain mask_base /\
  forall q,0<=q<mask_extent -> word_at memory (view_allocation mask) q (mask_bytes q).
Definition serial_memory memory :=
  view_at Index64 cfg owner ReadAccess memory input capacity input_domain input_base /\
  view_at Index64 cfg owner WriteAccess memory output capacity output_domain output_base /\
  (forall g,0<=g<rows*C -> word_at memory (view_allocation input) g (input_bytes g)) /\
  (shape_masked shape=true -> mask_memory memory).
Lemma serial_memory_store : forall memory position raw,serial_memory memory ->
  serial_memory (store_word memory (view_allocation output) position (flat_store_bytes cfg raw)).
Proof.
  intros memory position raw [Read [Write [Words Masks]]];pose proof (store_word_headers memory (view_allocation output) position (flat_store_bytes cfg raw)) as H.
  split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Read H)|split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Write H)|split]].
  - intros g Range;apply word_at_store_other;[apply store_bytes_shape|left;exact input_not_output|exact (Words g Range)].
  - intros Masked;destruct (Masks Masked) as [Mask_view Mask_words];split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Mask_view H)|].
    intros q Range;apply word_at_store_other;[apply store_bytes_shape|left;exact (mask_not_output Masked)|exact (Mask_words q Range)].
Qed.

Record column_env row (env:runtime_environment) : Prop := {
  ce_input:env sr_input=Some (FloatingMemrefBinding Binary32 input);
  ce_output:env sr_output=Some (FloatingMemrefBinding Binary32 output);
  ce_mask:shape_masked shape=true -> env sr_mask=Some (MemrefBinding mask);
  ce_one:env sr_one=index_value 1;
  ce_columns:env sr_columns=index_value C;
  ce_base:env sr_base=index_value (row*C);
  ce_fresh:forall id,(id=sr_column \/ id=sr_acc \/ (sr_final<=id<=sr_next))%nat -> env id=None;
}.
Definition column_parent penv := {|resume_exit:=YieldExit;resume_types:=[];resume_results:=[sr_last];
  resume_region:=RegionEnd YieldExit [];resume_environment:=penv|}.

Ltac sr := unfold sr_input,sr_output,sr_rows,sr_mask,sr_zero_of,sr_one_of,sr_columns_of,sr_initial_of,sr_row_of,sr_base_of,
  sr_column_of,sr_acc_of,sr_final_of,sr_succ_of,sr_scaled_of,sr_flipped_of,sr_index_of,sr_x_of,sr_four_of,sr_word_index_of,
  sr_lane_of,sr_word_of,sr_eight_of,sr_shift_index_of,sr_shift_amount_of,sr_shifted_of,sr_byte_mask_of,sr_byte_of,sr_weight_of,
  sr_product_of,sr_value_of,sr_next_of,sr_last_of in *.

Lemma scan_good : forall base count,raw_ok (scan base count).
Proof.
  exact (scan_raw_ok shape input_raw mode code operation (scan_input_ok shape word mask_word (fun g=>word_raw_ok cfg (input_bytes g)))
    initial_ok).
Qed.

Lemma position_range : forall row column,0<=row<rows -> (column<Z.to_nat C)%nat -> 0<=serial_position row column<rows*C.
Proof.
  intros row column Row Column;unfold serial_position.
  pose proof (s_flip_range shape (Z.of_nat column) ltac:(lia)) as Flip.
  assert ((row+1)*C<=rows*C) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (0<=row*C) by (apply Z.mul_nonneg_nonneg;lia);lia.
Qed.

(** The element index the column body computes, with no memory access. *)
Theorem index_run : forall row column env memory,0<=row<rows -> (column<Z.to_nat C)%nat ->
  env sr_one=index_value 1 -> env sr_columns=index_value C -> env sr_base=index_value (row*C) ->
  env sr_column=index_value (Z.of_nat column) -> (forall id,(sr_final<=id<=sr_index)%nat -> env id=None) ->
  exists steps local,code_run Index64 cfg context YieldExit [FloatingType Binary32] (serial_index_code shape) env memory steps local memory /\
    run_events steps=[] /\ (length steps<=5)%nat /\ local sr_index=index_value (serial_position row column) /\
    (forall id,(id<sr_final \/ sr_index<id)%nat -> local id=env id).
Proof.
  intros row column env memory Row Column One Columns Base_value Column_value Fresh.
  pose proof (position_range row column Row Column) as Position.
  assert (Base:0<=row*C) by (apply Z.mul_nonneg_nonneg;lia).
  unfold serial_index_code,serial_position in *;unfold s_flip in Position|-*;destruct (shape_reverse shape) eqn:Reverse.
  - assert (Shift:sr_shift shape=4%nat) by (unfold sr_shift;rewrite Reverse;reflexivity).
    set (e1:=extend env sr_final (ScalarBinding (Bits Index (C-1)))).
    set (e2:=extend e1 sr_succ (ScalarBinding (Bits Index (Z.of_nat column+1)))).
    set (e3:=extend e2 sr_scaled (ScalarBinding (Bits Index ((Z.of_nat column+1)*(C-1))))).
    set (e4:=extend e3 sr_flipped (ScalarBinding (Bits Index (C-1-Z.of_nat column)))).
    set (e5:=extend e4 sr_index (ScalarBinding (Bits Index (row*C+(C-1-Z.of_nat column))))).
    assert (Rem:eval_scalar Index64 (index_binary RemU) [Bits Index ((Z.of_nat column+1)*(C-1));Bits Index C]=
      Returned (Bits Index (C-1-Z.of_nat column))).
    { rewrite <-flip_remainder by lia;apply eval_index_remainder;change (scalar_modulus Index64 Index) with (2^64);nia. }
    exists [None;None;None;None;None],e5;split;[|split;[reflexivity|split;[cbn;lia|split]]].
    + change [@None byte_access_event;None;None;None;None] with ([@None byte_access_event]++[None]++[None]++[None]++[None]).
      eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[reflexivity|apply eval_index_constant|apply bind_fresh_extend]|].
      { change (scalar_modulus Index64 Index) with (2^64);lia. }
      { apply Fresh;sr;rewrite Shift;lia. }
      eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[|apply eval_flagged_add|apply bind_fresh_extend]|].
      { apply lookup_scalars_two;[unfold e1;rewrite extend_other by (sr;lia);exact Column_value|
          unfold e1;rewrite extend_other by (sr;lia);exact One]. }
      1-3:change (scalar_modulus Index64 Index) with (2^64);lia.
      { unfold e1;rewrite extend_other by (sr;lia);apply Fresh;sr;rewrite Shift;lia. }
      eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[|apply eval_flagged_multiply|apply bind_fresh_extend]|].
      { apply lookup_scalars_two;[unfold e2;apply extend_same|unfold e2;rewrite extend_other by (sr;lia);unfold e1;apply extend_same]. }
      1-3:change (scalar_modulus Index64 Index) with (2^64);nia.
      { unfold e2,e1;rewrite !extend_other by (sr;lia);apply Fresh;sr;rewrite Shift;lia. }
      eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[|exact Rem|apply bind_fresh_extend]|].
      { apply lookup_scalars_two;[unfold e3;apply extend_same|unfold e3,e2,e1;rewrite !extend_other by (sr;lia);exact Columns]. }
      { unfold e3,e2,e1;rewrite !extend_other by (sr;lia);apply Fresh;sr;rewrite Shift;lia. }
      apply code_run_single;intros rest;eapply (segment_scalar cfg context checked);[|apply eval_flagged_add|apply bind_fresh_extend].
      { apply lookup_scalars_two;[unfold e4,e3,e2,e1;rewrite !extend_other by (sr;lia);exact Base_value|
          unfold e4;apply extend_same]. }
      1-3:change (scalar_modulus Index64 Index) with (2^64);lia.
      { unfold e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite Shift;lia);apply Fresh;sr;rewrite Shift;lia. }
    + unfold e5;apply extend_same.
    + intros id Range;unfold e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite Shift in *;lia);reflexivity.
  - assert (Shift:sr_shift shape=0%nat) by (unfold sr_shift;rewrite Reverse;reflexivity).
    exists [None],(extend env sr_index (ScalarBinding (Bits Index (row*C+Z.of_nat column))));split;[|split;[reflexivity|split;[cbn;lia|split]]].
    + apply code_run_single;intros rest;eapply (segment_scalar cfg context checked);[|apply eval_flagged_add|apply bind_fresh_extend].
      { apply lookup_scalars_two;[exact Base_value|exact Column_value]. }
      1-3:change (scalar_modulus Index64 Index) with (2^64);lia.
      { apply Fresh;sr;rewrite Shift;lia. }
    + apply extend_same.
    + intros id Range;apply extend_other;sr;rewrite Shift in *;lia.
Qed.


(** The masked element: one mask-word read, then byte extraction, conversion and product. *)
Theorem element_run : forall g xr env memory,shape_masked shape=true -> 0<=g<rows*C -> raw_ok xr ->
  env sr_index=index_value g -> env sr_x=Some (fb xr) -> env sr_mask=Some (MemrefBinding mask) ->
  (forall id,(sr_four<=id<=sr_product)%nat -> env id=None) -> mask_memory memory ->
  exists steps local,code_run Index64 cfg context YieldExit [FloatingType Binary32] (serial_element_code shape) env memory steps local memory /\
    run_events steps=[serial_mask_read (g/4)] /\ (length steps<=12)%nat /\
    local sr_product=Some (fb (masked_raw shape xr (word_raw cfg (mask_bytes (g/4))) (g mod 4))) /\
    (forall id,(id<sr_four \/ sr_product<id)%nat -> local id=env id).
Proof.
  intros g xr env memory Masked G X Index_g Xv Mask Fresh [Mask_view Mask_words].
  assert (P:sr_param shape=1%nat) by (unfold sr_param;rewrite Masked;reflexivity).
  assert (S:sr_shift shape=0%nat) by (unfold sr_shift;rewrite (masked_forward Masked);reflexivity).
  pose proof (mask_extent_range Masked) as Extent.
  assert (Q:0<=g/4<mask_extent) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  set (q:=g/4) in *;set (r:=g mod 4).
  assert (R:0<=r<4) by (apply Z.mod_pos_bound;lia).
  set (wd:=word_raw cfg (mask_bytes q)).
  assert (Wd:0<=wd<2^32) by (apply word_raw_ok).
  set (shifted:=Z.shiftr wd (r*8)).
  assert (Shifted:0<=shifted<2^32).
  { unfold shifted;rewrite Z.shiftr_div_pow2 by lia;split;[apply Z.div_pos;lia|].
    apply (Z.le_lt_trans _ wd);[apply Z.div_le_upper_bound;[lia|];pose proof (Z.pow_pos_nonneg 2 (r*8));nia|lia]. }
  set (byte:=Z.land shifted 255).
  assert (Byte:0<=byte<2^32) by (unfold byte;pose proof (land_byte_range shifted ltac:(lia));lia).
  assert (Byte_word:byte=word_byte wd r) by (unfold byte,shifted,word_byte;rewrite Z.mul_comm;reflexivity).
  set (wt:=weight_raw shape byte).
  set (y:=product_raw shape xr wt).
  set (e1:=extend env sr_four (ScalarBinding (Bits Index 4))).
  set (e2:=extend e1 sr_word_index (ScalarBinding (Bits Index q))).
  set (e3:=extend e2 sr_lane (ScalarBinding (Bits Index r))).
  set (e4:=extend e3 sr_word (ScalarBinding (flat_load_value Index64 cfg (mask_bytes q)))).
  set (e5:=extend e4 sr_eight (ScalarBinding (Bits Index 8))).
  set (e6:=extend e5 sr_shift_index (ScalarBinding (Bits Index (r*8)))).
  set (e7:=extend e6 sr_shift_amount (ScalarBinding (Bits (Integer W32) (r*8)))).
  set (e8:=extend e7 sr_shifted (ScalarBinding (Bits (Integer W32) shifted))).
  set (e9:=extend e8 sr_byte_mask (ScalarBinding (Bits (Integer W32) 255))).
  set (e10:=extend e9 sr_byte (ScalarBinding (Bits (Integer W32) byte))).
  set (e11:=extend e10 sr_weight (fb wt)).
  set (e12:=extend e11 sr_product (fb y)).
  assert (Word_value:flat_load_value Index64 cfg (mask_bytes q)=Bits (Integer W32) wd) by reflexivity.
  assert (Mod:scalar_modulus Index64 Index=2^64) by reflexivity.
  exists ([None]++[None]++[None]++[Some (serial_mask_read q)]++[None]++[None]++[None]++[None]++[None]++[None]++[None]++[None]),e12.
  split;[|split;[reflexivity|split;[cbn;lia|split]]].
  - unfold serial_element_code;rewrite Masked.
    eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[reflexivity|apply eval_index_constant;lia|apply bind_fresh_extend]|].
    { apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[|apply eval_index_quotient|apply bind_fresh_extend]|].
    { apply lookup_scalars_two;[unfold e1;rewrite extend_other by (sr;rewrite P,S;lia);exact Index_g|unfold e1;apply extend_same]. }
    1-2:lia.
    { unfold e1;rewrite extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[|apply eval_index_remainder|apply bind_fresh_extend]|].
    { apply lookup_scalars_two;[unfold e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);exact Index_g|
        unfold e2,e1;rewrite extend_other by (sr;rewrite P,S;lia);apply extend_same]. }
    1-2:lia.
    { unfold e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_int_word_load cfg context checked);
      [exact Mask_view|exact Q| | |exact (Mask_words q Q)|apply bind_fresh_extend]|].
    { unfold e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);exact Mask. }
    { unfold e3;rewrite extend_other by (sr;rewrite P,S;lia);unfold e2;apply extend_same. }
    { unfold e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[reflexivity|apply eval_index_constant;lia|apply bind_fresh_extend]|].
    { unfold e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[|apply eval_flagged_multiply|apply bind_fresh_extend]|].
    { apply lookup_scalars_two;[unfold e5,e4;rewrite !extend_other by (sr;rewrite P,S;lia);unfold e3;apply extend_same|unfold e5;apply extend_same]. }
    1-3:lia.
    { unfold e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[|apply eval_index_to_word|apply bind_fresh_extend]|].
    { cbn [lookup_scalars];unfold e6;rewrite extend_same;reflexivity. }
    { lia. }
    { unfold e6,e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[|apply eval_word_shift_right|apply bind_fresh_extend]|].
    { apply lookup_scalars_two;[unfold e7,e6,e5;rewrite !extend_other by (sr;rewrite P,S;lia);unfold e4;rewrite extend_same,Word_value;reflexivity|
        unfold e7;apply extend_same]. }
    1-2:lia.
    { unfold e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[reflexivity|apply eval_word_constant;lia|apply bind_fresh_extend]|].
    { unfold e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_scalar cfg context checked);[|apply eval_word_and|apply bind_fresh_extend]|].
    { apply lookup_scalars_two;[unfold e9;rewrite extend_other by (sr;rewrite P,S;lia);unfold e8;apply extend_same|unfold e9;apply extend_same]. }
    { exact Shifted. }
    { unfold e9,e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    eapply code_run_cons;[intros rest;eapply (segment_floating_step cfg context checked);[|apply eval_weight;exact Byte|apply bind_fresh_extend]|].
    { cbn [lookup_bindings];unfold e10;rewrite extend_same;reflexivity. }
    { unfold e10,e9,e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
    apply code_run_single;intros rest;eapply (segment_floating_step cfg context checked);
      [|apply eval_product;[exact X|apply weight_raw_ok]|apply bind_fresh_extend].
    { cbn [lookup_bindings];unfold e11;rewrite extend_same,extend_other by (sr;rewrite P,S;lia).
      unfold e10,e9,e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);rewrite Xv;reflexivity. }
    { unfold e11,e10,e9,e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S;lia);apply Fresh;sr;rewrite P,S;lia. }
  - unfold e12;rewrite extend_same;unfold y,wt,masked_raw;rewrite Byte_word;reflexivity.
  - intros id Range;unfold e12,e11,e10,e9,e8,e7,e6,e5,e4,e3,e2,e1;rewrite !extend_other by (sr;rewrite P,S in *;lia);reflexivity.
Qed.

Theorem column_iterations : forall penv row count column memory,0<=row<rows -> (column+count=Z.to_nat C)%nat ->
  column_env row penv -> serial_memory memory ->
  exists steps final_memory,loop_iterations Index64 cfg context (column_parent penv) sr_column [sr_acc] [FloatingType Binary32]
    (serial_column_body shape) C 1 (Z.of_nat column) [fb (scan (row*C) column)] memory steps [fb (scan (row*C) (Z.to_nat C))] final_memory /\
    run_events steps=flat_map (column_events row) (seq column count) /\ serial_memory final_memory /\ (length steps<=21*count)%nat.
Proof.
  intros penv row count;induction count as [|count IH];intros column memory Row Total Env Memory.
  - replace column with (Z.to_nat C) by lia.
    exists [],memory;split;[apply LoopExit;[lia|cbn [runtime_arguments_check];rewrite f32_check;[reflexivity|apply scan_good]]|].
    split;[reflexivity|split;[exact Memory|cbn;lia]].
  - assert (Below:(column<Z.to_nat C)%nat) by lia.
    pose proof Memory as Memory_kept;destruct Memory as [Read [Write [Words Masks]]].
    set (g:=serial_position row column).
    assert (G:0<=g<rows*C) by (apply position_range;assumption).
    set (acc:=scan (row*C) column).
    set (x:=word_raw cfg (input_bytes g)).
    set (v:=input_raw (row*C+Z.of_nat column)).
    assert (V:v=if shape_masked shape then masked_raw shape x (word_raw cfg (mask_bytes (g/4))) (g mod 4) else x).
    { unfold v,scan_input;destruct (shape_masked shape) eqn:Masked.
      - assert (Same:row*C+Z.of_nat column=g) by (unfold g,serial_position,s_flip;rewrite (masked_forward eq_refl);reflexivity).
        rewrite Same;reflexivity.
      - rewrite mirror_row by lia;reflexivity. }
    assert (V_ok:raw_ok v) by (apply (scan_input_ok shape word mask_word (fun g=>word_raw_ok cfg (input_bytes g)))).
    set (sum:=op_raw shape acc v).
    set (e1:=extend (extend penv sr_column (ScalarBinding (Bits Index (Z.of_nat column)))) sr_acc (fb acc)).
    destruct (index_run row column e1 memory Row Below
      ltac:(unfold e1;rewrite !extend_other by (sr;lia);exact (ce_one _ _ Env))
      ltac:(unfold e1;rewrite !extend_other by (sr;lia);exact (ce_columns _ _ Env))
      ltac:(unfold e1;rewrite !extend_other by (sr;lia);exact (ce_base _ _ Env))
      ltac:(unfold e1;rewrite extend_other by (sr;lia);apply extend_same)
      ltac:(intros id Range;unfold e1;rewrite !extend_other by (sr;lia);apply (ce_fresh _ _ Env);sr;lia))
      as [isteps [e2 [Index_code [Index_events [Index_length [Index_value Index_frame]]]]]].
    set (e3:=extend e2 sr_x (fb x)).
    destruct (op_raw_exact shape mode code operation acc v (scan_good _ _) V_ok) as [Eval Sum_ok].
    fold sum in Eval,Sum_ok.
    set (stored:=if shape_exclusive shape then acc else sum).
    assert (Stored_ok:raw_ok stored) by (unfold stored;destruct (shape_exclusive shape);[apply scan_good|exact Sum_ok]).
    assert (Element:exists esteps e4,code_run Index64 cfg context YieldExit [FloatingType Binary32] (serial_element_code shape) e3 memory
        esteps e4 memory /\ run_events esteps=element_events g /\ (length esteps<=12)%nat /\ e4 sr_value=Some (fb v) /\
        (forall id,((id<sr_four \/ sr_product<id)%nat \/ shape_masked shape=false) -> e4 id=e3 id)).
    { destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked].
      - assert (Value:sr_value=sr_product) by (sr;unfold sr_element;rewrite Masked;lia).
        destruct (element_run g x e3 memory Masked G (word_raw_ok _ _)
          ltac:(unfold e3;rewrite extend_other by (sr;lia);exact Index_value) ltac:(unfold e3;apply extend_same)
          ltac:(unfold e3;rewrite extend_other by (sr;lia);rewrite Index_frame by (sr;lia);unfold e1;rewrite !extend_other by (sr;lia);
            exact (ce_mask _ _ Env Masked))
          ltac:(intros id Range;unfold e3;rewrite extend_other by (sr;lia);rewrite Index_frame by (sr;lia);unfold e1;
            rewrite !extend_other by (sr;lia);apply (ce_fresh _ _ Env);sr;unfold sr_element;rewrite Masked;lia)
          (Masks Masked)) as [esteps [e4 [Run [Events [Length [Product Frame]]]]]].
        exists esteps,e4;split;[exact Run|split;[unfold element_events;rewrite Masked;exact Events|split;[exact Length|split]]].
        + rewrite Value,Product,V,Masked;reflexivity.
        + intros id [Range|Absurd];[exact (Frame id Range)|rewrite Masked in Absurd;discriminate].
      - apply Bool.not_true_is_false in Unmasked;rename Unmasked into Masked.
        exists [],e3;split;[unfold serial_element_code;rewrite Masked;apply code_run_nil|].
        split;[unfold element_events;rewrite Masked;reflexivity|split;[cbn;lia|split;[|intros;reflexivity]]].
        assert (Value:sr_value=sr_x) by (sr;unfold sr_element;rewrite Masked;lia).
        rewrite Value,V,Masked;unfold e3;apply extend_same. }
    destruct Element as [esteps [e4 [Element_run [Element_events [Element_length [Element_value Element_frame]]]]]].
    set (e5:=extend e4 sr_next (fb sum)).
    assert (Body:exists body,segment_run Index64 cfg context YieldExit [FloatingType Binary32] (serial_column_body shape) e1 memory
      body (RegionEnd YieldExit [sr_next]) e5 (store_word memory (view_allocation output) g (flat_store_bytes cfg stored)) /\
      run_events body=[serial_read g]++element_events g++[serial_write g stored] /\ (length body<=20)%nat).
    { assert (Load:forall rest,segment_run Index64 cfg context YieldExit [FloatingType Binary32]
        (RegionDo (LoadInstruction sr_x sr_input [sr_index]) rest) e2 memory [Some (serial_read g)] rest e3 memory).
      { intros rest;eapply segment_word_load;[exact checked|exact Read|lia| |exact Index_value|exact (Words g G)|apply bind_fresh_extend].
        { rewrite Index_frame by (sr;lia);unfold e1;rewrite !extend_other by (sr;lia);exact (ce_input _ _ Env). }
        { rewrite Index_frame by (sr;lia);unfold e1;rewrite !extend_other by (sr;lia);apply (ce_fresh _ _ Env);sr;lia. } }
      assert (Operation:forall rest local memory',local sr_acc=Some (fb acc) -> local sr_value=Some (fb v) -> local sr_next=None ->
        segment_run Index64 cfg context YieldExit [FloatingType Binary32] (RegionDo (serial_operation shape) rest) local memory' [None]
          rest (extend local sr_next (fb sum)) memory').
      { intros rest local memory' A X' Fresh;eapply (segment_floating_step cfg context checked);[|exact Eval|apply bind_fresh_extend;exact Fresh].
        unfold op_arguments;destruct (shape_acc_first shape);cbn [lookup_bindings];rewrite A,X';reflexivity. }
      assert (Back:forall id,(id<sr_final)%nat -> e4 id=e1 id).
      { intros id Small;rewrite Element_frame by (left;left;sr;lia);unfold e3;rewrite extend_other by (sr;lia).
        apply Index_frame;left;exact Small. }
      assert (A4:e4 sr_acc=Some (fb acc)) by (rewrite Back by (sr;lia);unfold e1;apply extend_same).
      assert (N4:e4 sr_next=None).
      { rewrite Element_frame.
        - unfold e3;rewrite extend_other by (sr;unfold sr_element;destruct (shape_masked shape);lia).
          rewrite Index_frame by (sr;unfold sr_element;destruct (shape_masked shape);lia);unfold e1.
          rewrite !extend_other by (sr;unfold sr_element;destruct (shape_masked shape);lia).
          apply (ce_fresh _ _ Env);sr;unfold sr_element;destruct (shape_masked shape);lia.
        - destruct (shape_masked shape) eqn:Masked;[left;right;sr;unfold sr_element;rewrite Masked;lia|right;reflexivity]. }
      assert (O4:e4 sr_output=Some (FloatingMemrefBinding Binary32 output))
        by (rewrite Back by (sr;lia);unfold e1;rewrite !extend_other by (sr;lia);exact (ce_output _ _ Env)).
      assert (I4:e4 sr_index=Some (ScalarBinding (Bits Index g))).
      { rewrite Element_frame by (left;left;sr;lia);unfold e3;rewrite extend_other by (sr;lia);exact Index_value. }
      unfold serial_column_body.
      unfold stored,serial_update;destruct (shape_exclusive shape) eqn:Exclusive.
      - exists (isteps++[Some (serial_read g)]++esteps++[Some (serial_write g acc)]++[None]);split;
          [|split;[rewrite !run_events_app,Index_events,Element_events;reflexivity|rewrite !length_app;cbn [length];lia]].
        eapply segment_trans;[apply Index_code|].
        eapply segment_trans;[apply Load|].
        eapply segment_trans;[apply Element_run|].
        eapply segment_trans;[eapply segment_word_store;[exact checked|exact Write|lia|apply scan_good|exact O4|exact I4|exact A4]|].
        apply Operation;assumption.
      - exists (isteps++[Some (serial_read g)]++esteps++[None]++[Some (serial_write g sum)]);split;
          [|split;[rewrite !run_events_app,Index_events,Element_events;reflexivity|rewrite !length_app;cbn [length];lia]].
        eapply segment_trans;[apply Index_code|].
        eapply segment_trans;[apply Load|].
        eapply segment_trans;[apply Element_run|].
        eapply segment_trans;[apply Operation;assumption|].
        fold e5;eapply segment_word_store;[exact checked|exact Write|lia|exact Sum_ok| | |].
        { unfold e5;rewrite extend_other by (sr;unfold sr_element;destruct (shape_masked shape);lia);exact O4. }
        { unfold e5;rewrite extend_other by (sr;unfold sr_element;destruct (shape_masked shape);lia);exact I4. }
        { unfold e5;apply extend_same. } }
    destruct Body as [body [Body [Body_events Body_length]]].
    destruct (IH (S column) (store_word memory (view_allocation output) g (flat_store_bytes cfg stored)) Row ltac:(lia) Env
      (serial_memory_store memory g stored Memory_kept)) as [rest [final [Later [Events [Final Length]]]]].
    rewrite scan_raw_succ in Later;fold acc v sum in Later.
    exists (body++None::rest),final.
    split;[|split;[|split;[exact Final|rewrite length_app;cbn [length app];lia]]].
    + eapply LoopIteration with (yielded:=[fb sum]);[lia|cbn [runtime_arguments_check];rewrite f32_check;[reflexivity|apply scan_good]|
        apply signed_range_small;lia| |exact Body| | |].
      * rewrite make_index_small by lia;cbn [bind_runtime_values column_parent resume_environment].
        rewrite bind_fresh_extend by (apply (ce_fresh _ _ Env);tauto);cbn [bind_execution].
        rewrite bind_fresh_extend by (rewrite extend_other by (sr;lia);apply (ce_fresh _ _ Env);tauto);reflexivity.
      * cbn [lookup_bindings];unfold e5;rewrite extend_same;reflexivity.
      * cbn [runtime_arguments_check];rewrite f32_check by exact Sum_ok;reflexivity.
      * replace (Z.of_nat column+1) with (Z.of_nat (S column)) by lia;exact Later.
    + rewrite run_events_app,Body_events;cbn [run_events flat_map observation_list app];fold (run_events rest);rewrite Events.
      cbn [seq flat_map];replace (column_events row column) with ([serial_read g]++element_events g++[serial_write g stored]);
        [rewrite <-!app_assoc;reflexivity|].
      unfold column_events,stored_count,stored;fold g;destruct (shape_exclusive shape);[reflexivity|].
      rewrite scan_raw_succ;fold acc v sum;reflexivity.
Qed.

(** The environment after the four constants. *)
Record top_env (env:runtime_environment) : Prop := {
  te_input:env sr_input=Some (FloatingMemrefBinding Binary32 input);
  te_output:env sr_output=Some (FloatingMemrefBinding Binary32 output);
  te_mask:shape_masked shape=true -> env sr_mask=Some (MemrefBinding mask);
  te_rows:env sr_rows=index_value rows;
  te_zero:env sr_zero=index_value 0;
  te_one:env sr_one=index_value 1;
  te_columns:env sr_columns=index_value C;
  te_initial:env sr_initial=Some (fb (shape_initial_bits shape));
  te_fresh:forall id,(7+sr_param shape<=id<=sr_last)%nat -> env id=None;
}.
Definition row_parent penv := {|resume_exit:=ReturnExit;resume_types:=[];resume_results:=[];
  resume_region:=RegionEnd ReturnExit [];resume_environment:=penv|}.

Theorem row_body_run : forall penv row memory,0<=row<rows -> top_env penv -> serial_memory memory ->
  exists steps final_memory,segment_run Index64 cfg context YieldExit [] (serial_row_body shape)
    (extend penv sr_row (ScalarBinding (Bits Index row))) memory steps (RegionEnd YieldExit [])
    (extend (extend (extend penv sr_row (ScalarBinding (Bits Index row))) sr_base (ScalarBinding (Bits Index (row*C)))) sr_last
      (fb (scan (row*C) (Z.to_nat C)))) final_memory /\
    run_events steps=row_events row /\ serial_memory final_memory /\ (length steps<=2+21*Z.to_nat C)%nat.
Proof.
  intros penv row memory Row Env Memory.
  set (e1:=extend penv sr_row (ScalarBinding (Bits Index row))).
  set (e2:=extend e1 sr_base (ScalarBinding (Bits Index (row*C)))).
  assert (Column_env:column_env row e2).
  { split.
    - unfold e2,e1;rewrite !extend_other by (sr;lia);exact (te_input _ Env).
    - unfold e2,e1;rewrite !extend_other by (sr;lia);exact (te_output _ Env).
    - intros Masked;assert (P:sr_param shape=1%nat) by (unfold sr_param;rewrite Masked;reflexivity).
      unfold e2,e1;rewrite !extend_other by (sr;rewrite P;lia);exact (te_mask _ Env Masked).
    - unfold e2,e1;rewrite !extend_other by (sr;lia);exact (te_one _ Env).
    - unfold e2,e1;rewrite !extend_other by (sr;lia);exact (te_columns _ Env).
    - unfold e2;apply extend_same.
    - intros id Which;unfold e2,e1;rewrite !extend_other by (sr;lia);apply (te_fresh _ Env);sr;lia. }
  destruct (column_iterations e2 row (Z.to_nat C) 0 memory Row ltac:(lia) Column_env Memory) as [steps [final [Loop [Events [Final Length]]]]].
  exists ([None]++None::steps),final;split;[|split;[|split;[exact Final|cbn [length app];lia]]].
  - unfold serial_row_body.
    eapply segment_trans;[eapply (segment_scalar cfg context checked);[|apply eval_flagged_multiply|apply bind_fresh_extend]|].
    { apply lookup_scalars_two;[unfold e1;apply extend_same|unfold e1;rewrite extend_other by (sr;lia);exact (te_columns _ Env)]. }
    1-3:change (scalar_modulus Index64 Index) with (2^64);assert (0<=row*C) by (apply Z.mul_nonneg_nonneg;lia);
      assert (row*C<=rows*C) by (apply Z.mul_le_mono_nonneg_r;lia);lia.
    { unfold e1;rewrite extend_other by (sr;lia);apply (te_fresh _ Env);sr;lia. }
    fold e2.
    eapply segment_for with (lo:=0) (hi:=C) (delta:=1) (values:=[fb (shape_initial_bits shape)]);[exact checked| | | | |reflexivity| | | | |].
    + unfold lookup_scalar,e2,e1;rewrite !extend_other by (sr;lia);rewrite (te_zero _ Env);reflexivity.
    + unfold lookup_scalar,e2,e1;rewrite !extend_other by (sr;lia);rewrite (te_columns _ Env);reflexivity.
    + unfold lookup_scalar,e2,e1;rewrite !extend_other by (sr;lia);rewrite (te_one _ Env);reflexivity.
    + cbn [lookup_bindings];unfold e2,e1;rewrite !extend_other by (sr;lia);rewrite (te_initial _ Env);reflexivity.
    + cbn [scalar_arguments_check];rewrite !value_wfb_index by (change (scalar_modulus Index64 Index) with (2^64);lia);reflexivity.
    + cbn [runtime_arguments_check];rewrite f32_check by exact initial_ok;reflexivity.
    + rewrite signed_index_small by lia;lia.
    + rewrite !signed_index_small by lia;change (Z.of_nat 0) with 0 in Loop;exact Loop.
    + cbn [bind_runtime_values];rewrite bind_fresh_extend by (unfold e2,e1;rewrite !extend_other by (sr;lia);apply (te_fresh _ Env);sr;lia).
      reflexivity.
  - cbn [run_events flat_map observation_list app];fold (run_events steps);rewrite Events.
    unfold row_events;reflexivity.
Qed.

Theorem row_iterations : forall penv count row memory,(row+count=Z.to_nat rows)%nat -> top_env penv -> serial_memory memory ->
  exists steps final_memory,loop_iterations Index64 cfg context (row_parent penv) sr_row [] [] (serial_row_body shape) rows 1
    (Z.of_nat row) [] memory steps [] final_memory /\
    run_events steps=flat_map (fun r=>row_events (Z.of_nat r)) (seq row count) /\ serial_memory final_memory.
Proof.
  assert (Rows:rows<2^62) by nia.
  intros penv count;induction count as [|count IH];intros row memory Total Env Memory.
  - exists [],memory;split;[apply LoopExit;[lia|reflexivity]|split;[reflexivity|exact Memory]].
  - destruct (row_body_run penv (Z.of_nat row) memory ltac:(lia) Env Memory) as [steps [middle [Body [Events [Middle _]]]]].
    destruct (IH (S row) middle ltac:(lia) Env Middle) as [rest [final [Later [More Final]]]].
    exists (steps++None::rest),final;split;[|split;[|exact Final]].
    + eapply LoopIteration with (yielded:=[]);[lia|reflexivity|apply signed_range_small;assert (rows<=rows*C) by nia;lia| |exact Body|reflexivity|reflexivity|].
      * rewrite make_index_small by lia;cbn [bind_runtime_values row_parent resume_environment].
        rewrite bind_fresh_extend by (apply (te_fresh _ Env);sr;lia);reflexivity.
      * replace (Z.of_nat row+1) with (Z.of_nat (S row)) by lia;exact Later.
    + rewrite run_events_app;cbn [run_events flat_map observation_list app];fold (run_events rest);rewrite Events,More;reflexivity.
Qed.

Record seed (env:runtime_environment) : Prop := {
  seed_input:env sr_input=Some (FloatingMemrefBinding Binary32 input);
  seed_output:env sr_output=Some (FloatingMemrefBinding Binary32 output);
  seed_mask:shape_masked shape=true -> env sr_mask=Some (MemrefBinding mask);
  seed_rows:env sr_rows=index_value rows;
  seed_fresh:forall id,(3+sr_param shape<=id<=sr_last)%nat -> env id=None;
}.

Theorem serial_run : forall env memory,seed env -> serial_memory memory ->
  exists steps final_memory,phase_run Index64 cfg context (ThreadRunning ReturnExit [] (serial_body shape) env FinishThread) memory
    steps ThreadFinished final_memory /\ run_events steps=serial_events.
Proof.
  intros env memory Seed Memory.
  assert (Initial:floating_raw_validb Binary32 (shape_initial_bits shape)=true) by (apply raw_ok_validb,initial_ok).
  assert (Range:0<=C<2^62) by nia.
  set (e1:=extend env sr_zero (ScalarBinding (Bits Index 0))).
  set (e2:=extend e1 sr_one (ScalarBinding (Bits Index 1))).
  set (e3:=extend e2 sr_columns (ScalarBinding (Bits Index C))).
  set (e4:=extend e3 sr_initial (FloatingBinding (FloatBits Binary32 (shape_initial_bits shape)))).
  assert (Env:top_env e4).
  { split;unfold e4,e3,e2,e1.
    - rewrite !extend_other by (sr;lia);exact (seed_input _ Seed).
    - rewrite !extend_other by (sr;lia);exact (seed_output _ Seed).
    - intros Masked;assert (P:sr_param shape=1%nat) by (unfold sr_param;rewrite Masked;reflexivity).
      rewrite !extend_other by (sr;rewrite P;lia);exact (seed_mask _ Seed Masked).
    - rewrite !extend_other by (sr;lia);exact (seed_rows _ Seed).
    - rewrite !extend_other by (sr;lia);apply extend_same.
    - rewrite !extend_other by (sr;lia);apply extend_same.
    - rewrite !extend_other by (sr;lia);apply extend_same.
    - apply extend_same.
    - intros id Range';rewrite !extend_other by (sr;lia);apply (seed_fresh _ Seed);sr;lia. }
  destruct (row_iterations e4 (Z.to_nat rows) 0 memory ltac:(lia) Env Memory) as [steps [final [Loop [Events _]]]].
  exists ([None]++[None]++[None]++[None]++(None::steps)++[None]),final;split.
  - apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split.
    + eapply (segment_scalar cfg context checked);[reflexivity|apply eval_index_constant;change (scalar_modulus Index64 Index) with (2^64);lia|
        apply bind_fresh_extend;apply (seed_fresh _ Seed);sr;lia].
    + apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split.
      { eapply (segment_scalar cfg context checked);[reflexivity|apply eval_index_constant;change (scalar_modulus Index64 Index) with (2^64);lia|
          apply bind_fresh_extend;fold e1;unfold e1;rewrite extend_other by (sr;lia);apply (seed_fresh _ Seed);sr;lia]. }
      apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split.
      { eapply (segment_scalar cfg context checked);[reflexivity|apply eval_index_constant;change (scalar_modulus Index64 Index) with (2^64);lia|
          apply bind_fresh_extend;fold e1 e2;unfold e2,e1;rewrite !extend_other by (sr;lia);apply (seed_fresh _ Seed);sr;lia]. }
      apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split.
      { eapply (segment_floating_step cfg context checked);[reflexivity|apply eval_float_constant,Initial|
          apply bind_fresh_extend;fold e1 e2 e3;unfold e3,e2,e1;rewrite !extend_other by (sr;lia);apply (seed_fresh _ Seed);sr;lia]. }
      apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split.
      { fold e1 e2 e3 e4;eapply segment_for with (lo:=0) (hi:=rows) (delta:=1) (values:=[]);[exact checked| | | | |reflexivity| | | | |].
        - unfold lookup_scalar;rewrite (te_zero _ Env);reflexivity.
        - unfold lookup_scalar;rewrite (te_rows _ Env);reflexivity.
        - unfold lookup_scalar;rewrite (te_one _ Env);reflexivity.
        - reflexivity.
        - cbn [scalar_arguments_check];rewrite !value_wfb_index by (change (scalar_modulus Index64 Index) with (2^64);
            assert (rows<=rows*C) by nia;lia);reflexivity.
        - reflexivity.
        - rewrite signed_index_small by lia;lia.
        - rewrite !signed_index_small by (assert (rows<=rows*C) by nia;lia);change (Z.of_nat 0) with 0 in Loop;exact Loop.
        - reflexivity. }
      econstructor;[unfold step_thread;rewrite checked;reflexivity|reflexivity|constructor].
  - rewrite !run_events_app;cbn [run_events flat_map observation_list app];fold (run_events steps);rewrite Events,app_nil_r;reflexivity.
Qed.

(** ** The serial final memory *)
Local Notation output_id:=(view_allocation output).
Lemma read_quiet : forall g id offset,cell_writes id offset [serial_read g]=[].
Proof. intros;reflexivity. Qed.
Lemma element_quiet : forall g id offset,cell_writes id offset (element_events g)=[].
Proof. intros;unfold element_events;destruct (shape_masked shape);reflexivity. Qed.

Lemma serial_cell_writes : forall id offset,cell_writes id offset serial_events=
  flat_map (fun r=>flat_map (fun c=>cell_writes id offset [serial_write (serial_position (Z.of_nat r) c) (scan (Z.of_nat r*C) (stored_count shape c))])
    (seq 0 (Z.to_nat C))) (seq 0 (Z.to_nat rows)).
Proof.
  intros id offset;unfold serial_events;rewrite cell_writes_flat_map;apply flat_map_ext;intros r.
  unfold row_events;rewrite cell_writes_flat_map;apply flat_map_ext;intros c.
  unfold column_events;rewrite !cell_writes_app,read_quiet,element_quiet;reflexivity.
Qed.

Theorem serial_untouched : forall memory id offset,id<>output_id ->
  phase_cell (apply_writes memory serial_events) id offset=phase_cell memory id offset.
Proof.
  intros memory id offset Other;apply apply_writes_untouched;rewrite serial_cell_writes.
  apply flat_map_none;intros r _;apply flat_map_none;intros c _.
  unfold cell_writes;cbn [filter];unfold serial_write,output_store.
  rewrite word_writes_cell by apply store_bytes_shape;apply Nat.eqb_neq in Other;rewrite Nat.eqb_sym,Other;reflexivity.
Qed.

Theorem serial_output_word : forall memory g,0<=g<rows*C -> memory output_id<>None ->
  word_at (apply_writes memory serial_events) output_id g
    (flat_store_bytes cfg (scan ((g/C)*C) (stored_count shape (Z.to_nat (s_flip shape (g mod C)))))).
Proof.
  intros memory g Range Present.
  set (row:=g/C);set (col:=g mod C).
  assert (G:g=row*C+col) by (unfold row,col;rewrite Z.mul_comm;apply Z.div_mod;lia).
  assert (Col:0<=col<C) by (unfold col;apply Z.mod_pos_bound;lia).
  assert (Row:0<=row<rows) by (unfold row;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  set (step:=s_flip shape col).
  assert (Step:0<=step<C) by (apply s_flip_range;exact Col).
  assert (Position:serial_position row (Z.to_nat step)=g) by (unfold serial_position;rewrite Z2Nat.id by lia;unfold step;
    rewrite s_flip_involutive;symmetry;exact G).
  apply (word_written _ _ _ _ owner output_domain output_base (Bits (Integer W32) (scan (row*C) (stored_count shape (Z.to_nat step)))));
    [exact Present|apply store_bytes_shape|apply store_bytes_shape|].
  intros byte Byte;rewrite serial_cell_writes.
  rewrite (flat_map_seq_single _ _ (Z.to_nat rows) (Z.to_nat row) ltac:(lia)).
  - rewrite (flat_map_seq_single _ _ (Z.to_nat C) (Z.to_nat step) ltac:(lia)).
    + unfold cell_writes;cbn [filter];unfold serial_write.
      rewrite output_store_covers by lia;rewrite Z2Nat.id by lia;rewrite Position,Z.eqb_refl;reflexivity.
    + intros other Other Different;unfold cell_writes;cbn [filter];unfold serial_write;rewrite output_store_covers by lia.
      destruct (Z.eqb_spec (serial_position (Z.of_nat (Z.to_nat row)) other) g) as [E|];[|reflexivity].
      exfalso;rewrite Z2Nat.id in E by lia;rewrite <-Position in E;unfold serial_position in E.
      assert (Same:s_flip shape (Z.of_nat other)=s_flip shape (Z.of_nat (Z.to_nat step))) by lia.
      unfold s_flip in Same;destruct (shape_reverse shape);lia.
  - intros other Other Different;apply flat_map_none;intros c Inside;apply in_seq in Inside.
    unfold cell_writes;cbn [filter];unfold serial_write;rewrite output_store_covers by lia.
    destruct (Z.eqb_spec (serial_position (Z.of_nat other) c) g) as [E|];[|reflexivity].
    exfalso;rewrite G in E;unfold serial_position in E.
    pose proof (s_flip_range shape (Z.of_nat c) ltac:(lia)) as Flip.
    destruct (divmod_unique_serial (Z.of_nat other) row (s_flip shape (Z.of_nat c)) col C columns_range Flip Col E);lia.
Qed.

Theorem serial_output_outside : forall memory offset,offset<0 \/ 4*(rows*C)<=offset ->
  phase_cell (apply_writes memory serial_events) output_id offset=phase_cell memory output_id offset.
Proof.
  intros memory off Outside;apply apply_writes_untouched;rewrite serial_cell_writes.
  apply flat_map_none;intros r Inside;apply in_seq in Inside;apply flat_map_none;intros c Inside_c;apply in_seq in Inside_c.
  unfold cell_writes;cbn [filter];unfold serial_write,output_store.
  rewrite word_writes_cell by apply store_bytes_shape;rewrite Nat.eqb_refl;cbn [andb].
  pose proof (position_range (Z.of_nat r) c ltac:(lia) ltac:(lia)) as Position.
  destruct (Z.leb_spec (4*serial_position (Z.of_nat r) c) off);destruct (Z.ltb_spec off (4*serial_position (Z.of_nat r) c+4));
    try reflexivity;lia.
Qed.
End Run.
