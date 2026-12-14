(** * 32-bit integer word loads and the masked element.
    A masked row scan reads its mask as little-endian 32-bit words through a flat
    integer view. Each load returns the stored word, with one exact access event.
    The element of a scan position is the input word times the converted byte of
    its mask word, computed by the source's own conversion and product. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps FloatingMode FloatingCompute
  ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory Structured StructuredIR FloatingConversionTotality FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref LaunchContext ThreadStep
  AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
From Kcert.Forms.row_scan_stage Require Import StagedStructured StagedSteps StagedValues.
Import ListNotations.
Open Scope Z_scope.

(** ** Bit-pattern moves between 32-bit words and FP32 values *)
Lemma eval_word_float : forall raw,0<=raw<2^32 ->
  eval_floating Index64 (FloatBitcast true Binary32) [ScalarBinding (Bits (Integer W32) raw)]=Returned (fb raw).
Proof. intros raw Range;exact (eval_floating_from_word_bits Index64 Binary32 raw (raw_ok_valid raw Range)). Qed.
Lemma eval_float_word : forall raw,raw_ok raw ->
  eval_floating Index64 (FloatBitcast false Binary32) [fb raw]=Returned (ScalarBinding (Bits (Integer W32) raw)).
Proof. intros raw Range;exact (eval_floating_to_word_bits Index64 Binary32 raw (raw_ok_valid raw Range)). Qed.

(** ** Integer word loads *)
Theorem int_traced_load : forall iw cfg owner memory descriptor extent allocation index bytes,
  view_ready iw cfg owner ReadAccess memory descriptor extent allocation -> 0<=index<extent ->
  read_bytes (allocation_cells allocation) (4*index) 4=Returned bytes ->
  traced_runtime_memref_load iw cfg owner memory (MemrefBinding descriptor) [Bits Index index]=
    Returned (ScalarBinding (flat_load_value iw cfg bytes),
      access_event owner ReadAccess (view_allocation descriptor) allocation (4*index) Store32 (flat_load_value iw cfg bytes) bytes).
Proof.
  intros iw cfg owner memory descriptor extent allocation index bytes Ready Range Bytes.
  pose proof (ready_flat _ _ _ _ _ _ _ _ Ready) as Flat;destruct Flat as [Element [Offset [Extents Strides]]].
  pose proof (flat_resolve iw descriptor extent index (ready_flat _ _ _ _ _ _ _ _ Ready) Range (ready_extent _ _ _ _ _ _ _ _ Ready)) as Resolve.
  unfold traced_runtime_memref_load;cbn [runtime_view_check runtime_view_layout].
  unfold traced_memref_load,eval_memref_load;rewrite (ready_admitted _ _ _ _ _ _ _ _ Ready);cbn [bind_execution];rewrite Resolve;cbn [bind_execution].
  unfold eval_byte_load;rewrite (ready_found _ _ _ _ _ _ _ _ Ready),(ready_valid _ _ _ _ _ _ _ _ Ready),Element.
  rewrite (ready_access_check _ _ _ _ _ _ _ _ index Ready Range);cbn [storage_bytes];rewrite Bytes;cbn [bind_execution].
  unfold record_load;rewrite (ready_found _ _ _ _ _ _ _ _ Ready);cbn [storage_bytes];rewrite Bytes;cbn [bind_execution].
  unfold runtime_load_value,flat_load_value;reflexivity.
Qed.

Section Segments.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Local Notation owner:=(execution_access_context context).

Theorem segment_int_word_load : forall expected types result view index rest env memory descriptor extent domain base position bytes local,
  view_at Index64 cfg owner ReadAccess memory descriptor extent domain base -> 0<=position<extent ->
  env view=Some (MemrefBinding descriptor) -> env index=Some (ScalarBinding (Bits Index position)) ->
  word_at memory (view_allocation descriptor) position bytes ->
  bind_fresh env result (ScalarBinding (flat_load_value Index64 cfg bytes))=Returned local ->
  segment_run Index64 cfg context expected types (RegionDo (LoadInstruction result view [index]) rest) env memory
    [Some (word_event owner ReadAccess (view_allocation descriptor) domain base position (flat_load_value Index64 cfg bytes) bytes)]
    rest local memory.
Proof.
  intros expected types result view index rest env memory descriptor extent domain base position bytes local
    [allocation [Ready [Domain Base]]] Range View Index [actual [Found Read]] Bind.
  rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Found;injection Found as <-.
  rewrite <-Domain,<-Base,<-access_event_word.
  pose proof (int_traced_load _ _ _ _ _ _ _ _ _ Ready Range Read) as Load.
  apply segment_primitive;[reflexivity|exact checked| |].
  - unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution].
    unfold lookup_runtime_view;rewrite View;cbn [bind_execution lookup_scalars];rewrite Index;cbn [bind_execution].
    unfold eval_runtime_memref_load,erase_access;rewrite Load;cbn [bind_execution];rewrite Bind;reflexivity.
  - intros continuation;cbn [thread_access];unfold lookup_runtime_view;rewrite View;cbn [bind_execution lookup_scalars].
    rewrite Index;cbn [bind_execution];rewrite Load;reflexivity.
Qed.
End Segments.

Lemma flat_load_word : forall cfg bytes,flat_load_value Index64 cfg bytes=Bits (Integer W32) (normalize_bits Index64 (Integer W32)
  (decode_integer (config_byte_order cfg) bytes)).
Proof. reflexivity. Qed.

(** ** The masked element's conversion and product *)
Lemma eval_weight : forall shape byte,0<=byte<2^32 ->
  eval_floating Index64 (shape_weight shape) [ScalarBinding (Bits (Integer W32) byte)]=Returned (fb (weight_raw shape byte)).
Proof.
  intros shape byte Range.
  destruct (floating_from_integer_total Index64 (shape_weight_signed shape) W32 Binary32 (shape_weight_mode shape)
    [ScalarBinding (Bits (Integer W32) byte)]) as [value [Eval Defined]].
  { constructor;[split;[reflexivity|cbn;lia]|constructor]. }
  destruct value as [|view|[actual raw|actual]|actual view];cbn in Defined;try contradiction.
  destruct Defined as [-> _].
  change (FloatFromInteger _ _ _ _) with (shape_weight shape) in Eval.
  unfold weight_raw;rewrite Eval;reflexivity.
Qed.
Lemma eval_product : forall shape x weight,raw_ok x -> raw_ok weight ->
  eval_floating Index64 (shape_product shape) [fb x;fb weight]=Returned (fb (product_raw shape x weight)).
Proof.
  intros shape x weight X Weight.
  destruct (binary_result_exact (shape_product_mode shape) (shape_product_code shape) x weight (raw_ok_valid _ X) (raw_ok_valid _ Weight))
    as [raw [Valid [Eval Result]]].
  change (FloatBinary _ _ _) with (shape_product shape) in Eval,Result.
  unfold product_raw,fb in *;rewrite Result;exact Eval.
Qed.

(** ** Index and 32-bit word arithmetic of the masked element *)
Section Arithmetic.
Local Notation modulus:=(scalar_modulus Index64 Index).
Lemma eval_index_remainder : forall left right,0<=left<modulus -> 0<right<modulus ->
  eval_scalar Index64 (index_binary RemU) [Bits Index left;Bits Index right]=Returned (Bits Index (left mod right)).
Proof.
  intros left right Left Right;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left),(value_wfb_index right) by lia.
  cbn;destruct (Z.eqb_spec right 0);[lia|];cbn [bind_execution pack_scalar].
  unfold make_bits,normalize_bits;do 2 f_equal;apply Z.mod_small;pose proof (Z.mod_pos_bound left right);
    change (scalar_modulus Index64 Index) with (2^64) in *;lia.
Qed.
Lemma eval_index_quotient : forall left right,0<=left<modulus -> 0<right<modulus ->
  eval_scalar Index64 (index_binary DivU) [Bits Index left;Bits Index right]=Returned (Bits Index (left/right)).
Proof.
  intros left right Left Right;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left),(value_wfb_index right) by lia.
  cbn;destruct (Z.eqb_spec right 0);[lia|];cbn [bind_execution pack_scalar].
  unfold make_bits,normalize_bits;do 2 f_equal;apply Z.mod_small;split;[apply Z.div_pos;lia|].
  change (scalar_modulus Index64 Index) with (2^64) in *;apply (Z.le_lt_trans _ left);[apply Z.div_le_upper_bound;nia|lia].
Qed.
Lemma eval_index_to_word : forall value,0<=value<2^32 ->
  eval_scalar Index64 index_to_word [Bits Index value]=Returned (Bits (Integer W32) value).
Proof.
  intros value Range;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check index_to_word
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index value) by (change (scalar_modulus Index64 Index) with (2^64);lia).
  cbn;unfold make_bits,normalize_bits;change (scalar_modulus Index64 (Integer W32)) with (2^32);rewrite Z.mod_small by lia;reflexivity.
Qed.
Lemma land_byte_range : forall value,0<=value -> 0<=Z.land value 255<256.
Proof.
  intros value Value;replace 255 with (Z.ones 8) by reflexivity;rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound value (2^8) ltac:(lia));lia.
Qed.
Lemma value_wfb_word : forall value,0<=value<2^32 -> value_wfb Index64 (Bits (Integer W32) value)=true.
Proof. intros value Range;unfold value_wfb;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];cbn;lia. Qed.
Lemma eval_word_shift_right : forall word amount,0<=word<2^32 -> 0<=amount<32 ->
  eval_scalar Index64 (word_binary ShiftRightU) [Bits (Integer W32) word;Bits (Integer W32) amount]=
    Returned (Bits (Integer W32) (Z.shiftr word amount)).
Proof.
  intros word amount Word Amount;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check word_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_word word),(value_wfb_word amount) by lia.
  cbn;destruct (Z.ltb_spec amount 32);[|lia];cbn [bind_execution pack_scalar].
  unfold make_bits,normalize_bits;change (scalar_modulus Index64 (Integer W32)) with (2^32);do 2 f_equal;apply Z.mod_small;
    rewrite Z.shiftr_div_pow2 by lia;split;[apply Z.div_pos;lia|].
  apply (Z.le_lt_trans _ word);[apply Z.div_le_upper_bound;[lia|];pose proof (Z.pow_pos_nonneg 2 amount);nia|exact (proj2 Word)].
Qed.
Lemma eval_word_and : forall left,0<=left<2^32 ->
  eval_scalar Index64 (word_binary And) [Bits (Integer W32) left;Bits (Integer W32) 255]=Returned (Bits (Integer W32) (Z.land left 255)).
Proof.
  intros left Left;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check word_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_word left),(value_wfb_word 255) by lia.
  cbn;unfold make_bits,normalize_bits;change (scalar_modulus Index64 (Integer W32)) with (2^32);do 2 f_equal;apply Z.mod_small.
  pose proof (land_byte_range left ltac:(lia));lia.
Qed.
Lemma eval_word_constant : forall value,0<=value<2^31 -> eval_scalar Index64 (word_constant value) []=Returned (Bits (Integer W32) value).
Proof.
  intros value Range;unfold eval_scalar,validate_scalar_operation,literal_check,word_constant;cbn [scalar_instruction scalar_operands scalar_result scalar_properties].
  cbn;unfold make_bits,normalize_bits;destruct (_ && _) eqn:Check.
  - cbn;change (scalar_modulus Index64 (Integer W32)) with (2^32);rewrite Z.mod_small by lia;reflexivity.
  - exfalso;revert Check;cbn;rewrite (proj2 (Z.leb_le _ _)),(proj2 (Z.ltb_lt _ _)) by lia;discriminate.
Qed.
End Arithmetic.

Lemma word_byte_range : forall word r,0<=word<2^32 -> 0<=r -> 0<=word_byte word r<256.
Proof.
  intros word r Word R;unfold word_byte;apply land_byte_range;apply Z.shiftr_nonneg;lia.
Qed.

