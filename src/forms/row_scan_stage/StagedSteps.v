(** * Exact steps for the remaining staged-candidate instruction kinds.
    Launch identity queries, FP32 constants and the source's binary FP32 operation
    each take one silent step and bind one fresh result. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps FloatingCompute
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR FloatingArithmeticTotality FloatingTransportTotality.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun ScalarSteps.
Import ListNotations.
Open Scope Z_scope.

Section Steps.
Variable cfg:byte_memory_config.
Variable limits:launch_limits.
Variable launch:launch_context.
Local Notation context:=(PhysicalContext limits launch).
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Hypothesis width:launch_index_width limits=Index64.

Lemma checked_launch : check_launch_context limits launch=Returned tt.
Proof.
  pose proof checked as Check;unfold check_execution_context in Check.
  destruct (index_width_eqb Index64 (launch_index_width limits));[exact Check|discriminate].
Qed.

Lemma segment_query : forall expected types result kind rest env memory local,
  bind_fresh env result (ScalarBinding (Bits Index (gpu_identity_value launch kind AxisX)))=Returned local ->
  segment_run Index64 cfg context expected types
    (RegionDo (GpuIdentityInstruction result {|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;
      identity_operands:=[];identity_properties:=[]|} []) rest) env memory [None] rest local memory.
Proof.
  intros expected types result kind rest env memory local Bind.
  apply segment_primitive;[reflexivity|exact checked| |intros;reflexivity].
  unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution lookup_scalars].
  unfold eval_gpu_identity;cbn [identity_declaration_check identity_result identity_operands identity_properties
    scalar_type_eqb andb].
  rewrite width;cbn [index_width_eqb andb];rewrite checked_launch;cbn [bind_execution identity_kind identity_axis].
  rewrite Bind;reflexivity.
Qed.

Lemma eval_index_subtract : forall left right,0<=right<=left -> left<2^64 ->
  eval_scalar Index64 (index_binary Sub) [Bits Index left;Bits Index right]=Returned (Bits Index (left-right)).
Proof.
  intros left right Range Bound;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left),(value_wfb_index right) by (change (scalar_modulus Index64 Index) with (2^64);lia).
  cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by (change (scalar_modulus Index64 Index) with (2^64);lia);reflexivity.
Qed.

Lemma eval_index_step : forall (reverse:bool) left right,0<=left -> 0<=right -> left+right<2^64 -> (reverse=true -> right<=left) ->
  eval_scalar Index64 (index_binary (if reverse then Sub else Add)) [Bits Index left;Bits Index right]=
    Returned (Bits Index (if reverse then left-right else left+right)).
Proof.
  intros [|] left right Left Right Sum Order;[apply eval_index_subtract;[specialize (Order eq_refl);lia|lia]|].
  apply eval_index_add;[lia|lia|change (scalar_modulus Index64 Index) with (2^64);lia].
Qed.

Lemma eval_index_step_wrap : forall (reverse:bool) left right,0<=left<2^64 -> 0<=right<2^64 ->
  eval_scalar Index64 (index_binary (if reverse then Sub else Add)) [Bits Index left;Bits Index right]=
    Returned (Bits Index ((if reverse then left-right else left+right) mod 2^64)).
Proof.
  intros reverse left right Left Right;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left),(value_wfb_index right) by (change (scalar_modulus Index64 Index) with (2^64);lia).
  destruct reverse;cbn;unfold make_bits,normalize_bits;reflexivity.
Qed.

Lemma eval_float_constant : forall raw,floating_raw_validb Binary32 raw=true ->
  eval_floating Index64 (FloatConstant Binary32 raw) []=Returned (FloatingBinding (FloatBits Binary32 raw)).
Proof.
  intros raw Raw;apply eval_floating_checked_payload;[exact Raw|reflexivity|reflexivity|].
  apply defined_runtime_value_checked;split;[reflexivity|apply floating_raw_validb_spec;exact Raw].
Qed.

Lemma segment_query_value : forall expected types result kind value rest env memory local,
  gpu_identity_value launch kind AxisX=value ->
  bind_fresh env result (ScalarBinding (Bits Index value))=Returned local ->
  segment_run Index64 cfg context expected types
    (RegionDo (GpuIdentityInstruction result {|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;
      identity_operands:=[];identity_properties:=[]|} []) rest) env memory [None] rest local memory.
Proof. intros expected types result kind value rest env memory local Value Bind;subst value;apply segment_query;exact Bind. Qed.

Lemma segment_float_constant : forall expected types result raw rest env memory local,
  floating_raw_validb Binary32 raw=true ->
  bind_fresh env result (FloatingBinding (FloatBits Binary32 raw))=Returned local ->
  segment_run Index64 cfg context expected types (RegionDo (FloatingInstruction result (FloatConstant Binary32 raw) []) rest)
    env memory [None] rest local memory.
Proof.
  intros expected types result raw rest env memory local Raw Bind.
  apply segment_primitive;[reflexivity|exact checked| |intros;reflexivity].
  unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution lookup_bindings].
  floating_in_reduce;rewrite (eval_float_constant raw Raw);cbn [bind_execution];rewrite Bind;reflexivity.
Qed.

Lemma segment_floating : forall expected types result operation operands rest env memory arguments value local,
  lookup_bindings env operands=Returned arguments -> eval_floating Index64 operation arguments=Returned value ->
  bind_fresh env result value=Returned local ->
  segment_run Index64 cfg context expected types (RegionDo (FloatingInstruction result operation operands) rest)
    env memory [None] rest local memory.
Proof.
  intros expected types result operation operands rest env memory arguments value local Lookup Eval Bind.
  apply segment_primitive;[reflexivity|exact checked| |intros;reflexivity].
  unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution];rewrite Lookup;cbn [bind_execution];
    rewrite (eval_floating_in_reference _ _ _ _ _ Eval);cbn [bind_execution];rewrite Bind;reflexivity.
Qed.
End Steps.

(** The source's binary FP32 operation as a total function of two defined values. *)
Definition binary_result operation (arguments:list runtime_binding) :=
  match eval_floating Index64 operation arguments with Returned value=>value | _=>FloatingBinding (FloatPoison Binary32) end.

Lemma binary_result_exact : forall mode code first second,
  floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
  exists raw,floating_raw_valid Binary32 raw /\
    eval_floating Index64 (FloatBinary Binary32 mode code) [FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second)]=
      Returned (FloatingBinding (FloatBits Binary32 raw)) /\
    binary_result (FloatBinary Binary32 mode code) [FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second)]=
      FloatingBinding (FloatBits Binary32 raw).
Proof.
  intros mode code first second First Second.
  destruct (floating_binary_total Index64 Binary32 mode code
    [FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second)]) as [value [Eval Defined]].
  { cbn [floating_operation_operands];constructor;[cbn;split;[reflexivity|exact First]|constructor;[cbn;split;[reflexivity|exact Second]|constructor]]. }
  destruct value as [integer|view|[actual raw|actual]|actual view];cbn in Defined;try contradiction.
  destruct Defined as [-> Raw];exists raw;split;[exact Raw|];split;[exact Eval|unfold binary_result;rewrite Eval;reflexivity].
Qed.
