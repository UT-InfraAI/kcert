(** Actual execution of the canonical guarded half-dot tail.
    Raw operands may include every FP16 exceptional encoding. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR
  RuntimeStructured RuntimeBinding RuntimeTypes ExecutionOutcome FloatingOps FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFmaExecution prefix.PrefixExecution readonly.ReadonlyRegion.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotSyntax.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
Import ListNotations.
Open Scope Z_scope.

Inductive mixed_scalar_floating_sequence iw : list structured_instruction ->runtime_environment ->runtime_environment ->Prop :=
  | MixedSequenceEnd : forall env,mixed_scalar_floating_sequence iw [] env env
  | MixedSequenceFloat : forall result operation operands following env local final args value,
      lookup_bindings env operands=Returned args ->
      eval_floating iw operation args=Returned value ->
      bind_fresh env result value=Returned local ->
      mixed_scalar_floating_sequence iw following local final ->
      mixed_scalar_floating_sequence iw (FloatingInstruction result operation operands::following) env final
  | MixedSequenceScalar : forall result operation operands following env local final args value,
      lookup_scalars env operands=Returned args ->
      eval_scalar iw operation args=Returned value ->
      bind_fresh env result (ScalarBinding value)=Returned local ->
      mixed_scalar_floating_sequence iw following local final ->
      mixed_scalar_floating_sequence iw (ScalarInstruction result operation operands::following) env final.
(** Declared hardware arithmetic is excluded: the sequence has no hardware model (#370). *)
Definition mixed_scalar_floating_instructionb instruction := match instruction with
  | FloatingInstruction _ operation _=>negb (floating_operation_hardware operation)
  | ScalarInstruction _ _ _=>true | _=>false end.

Lemma scalar_instruction_execution_result : forall iw cfg context fuel run id operation operands env memory local final,
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction id operation operands) env memory=Returned (local,final) ->
  final=memory /\exists args value,lookup_scalars env operands=Returned args /\
    eval_scalar iw operation args=Returned value /\bind_fresh env id (ScalarBinding value)=Returned local.
Proof.
  intros iw cfg context fuel run id operation operands env memory local final Execute.
  unfold eval_instruction_in_context in Execute.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in Execute;try discriminate.
  destruct (lookup_scalars env operands) as [args|reason| |reason|reason] eqn:Lookup;cbn [bind_execution] in Execute;try discriminate.
  destruct (eval_scalar iw operation args) as [value|reason| |reason|reason] eqn:Evaluate;cbn [bind_execution] in Execute;try discriminate.
  destruct (bind_fresh env id (ScalarBinding value)) as [next|reason| |reason|reason] eqn:Bind;cbn [bind_execution] in Execute;try discriminate.
  inversion Execute;subst;split;[reflexivity|exists args,value;repeat split;assumption].
Qed.

Theorem mixed_scalar_floating_prefix_sequence : forall instructions fuel iw cfg context env memory remaining local final,
  forallb mixed_scalar_floating_instructionb instructions=true ->
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  mixed_scalar_floating_sequence iw instructions env local /\final=memory.
Proof.
  induction instructions as [|instruction following IH];intros fuel iw cfg context env memory remaining local final Checked Execute.
  - cbn [eval_instruction_prefix] in Execute;inversion Execute;split;[constructor|reflexivity].
  - apply Bool.andb_true_iff in Checked as [Head Rest].
    cbn [eval_instruction_prefix] in Execute.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in Execute;try discriminate.
    destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      instruction env memory) as [[next state]|reason| |reason|reason] eqn:Step;cbn [bind_execution] in Execute;try discriminate.
    destruct instruction;cbn [mixed_scalar_floating_instructionb] in Head;try discriminate.
    + destruct (scalar_instruction_execution_result _ _ _ _ _ _ _ _ _ _ _ _ Step) as [-> [args [value [Lookup [Evaluate Bind]]]]].
      destruct (IH _ _ _ _ _ _ _ _ _ Rest Execute) as [Sequence Memory];split;[econstructor;eassumption|exact Memory].
    + destruct (floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Step) as [-> [args [value [Lookup [Evaluate [Bind _]]]]]].
      rewrite (eval_floating_in_non_hardware _ _ _ _ (proj1 (Bool.negb_true_iff _) Head)) in Evaluate.
      destruct (IH _ _ _ _ _ _ _ _ _ Rest Execute) as [Sequence Memory];split;[econstructor;eassumption|exact Memory].
Qed.
Theorem mixed_sequence_preserves_existing : forall iw instructions env local,
  mixed_scalar_floating_sequence iw instructions env local ->
  forall id value,env id=Some value ->local id=Some value.
Proof.
  intros iw instructions env local Sequence;induction Sequence;intros id held Known;[exact Known| |].
  all:apply IHSequence;eapply bind_fresh_preserves_known;eassumption.
Qed.

Lemma yield_two_returned : forall fuel iw cfg context types first second env memory values final,
  eval_region_in_context fuel iw cfg context YieldExit types (RegionEnd YieldExit [first;second]) env memory=Returned (values,final) ->
  exists one two,env first=Some one /\env second=Some two /\values=[one;two] /\final=memory.
Proof.
  intros fuel iw cfg context types first second env memory values final Execute.
  destruct fuel;cbn [eval_region_in_context] in Execute;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in Execute;try discriminate.
  cbn [exit_eqb lookup_bindings] in Execute.
  destruct (env first) as [one|] eqn:First;[|discriminate].
  destruct (env second) as [two|] eqn:Second;cbn [bind_execution] in Execute;[|discriminate].
  unfold check_runtime_region_result,check_typed_region_result in Execute;cbn [bind_execution] in Execute.
  destruct (runtime_arguments_check iw types [one;two]);[|discriminate].
  inversion Execute;subst;exists one,two;repeat split;try assumption;reflexivity.
Qed.

Lemma lookup_two_known : forall env first second one two args,
  env first=Some one ->env second=Some two ->lookup_bindings env [first;second]=Returned args ->args=[one;two].
Proof. intros;cbn [lookup_bindings] in H1;rewrite H,H0 in H1;cbn [bind_execution] in H1;inversion H1;reflexivity. Qed.
Lemma lookup_three_known : forall env first second third one two three args,
  env first=Some one ->env second=Some two ->env third=Some three ->
  lookup_bindings env [first;second;third]=Returned args ->args=[one;two;three].
Proof. intros;cbn [lookup_bindings] in H2;rewrite H,H0,H1 in H2;cbn [bind_execution] in H2;inversion H2;reflexivity. Qed.
Lemma lookup_two_scalars_known : forall env first second one two args,
  env first=Some (ScalarBinding one) ->env second=Some (ScalarBinding two) ->
  lookup_scalars env [first;second]=Returned args ->args=[one;two].
Proof. intros;cbn [lookup_scalars lookup_scalar] in H1;rewrite H,H0 in H1;cbn [bind_execution] in H1;inversion H1;reflexivity. Qed.

Lemma eval_float_compare_bits_flag : forall iw format predicate first second result,
  eval_floating iw (FloatCompare format predicate)
    [FloatingBinding (FloatBits format first);FloatingBinding (FloatBits format second)]=Returned result ->
  exists flag,result=guarded_dot_flag_binding flag.
Proof.
  intros iw format predicate first second result Execute;apply eval_floating_payload_returned in Execute.
  cbn [eval_floating_payload] in Execute.
  destruct (floating_compute_compare format predicate first second) as [flag|] eqn:Compute;[|discriminate].
  inversion Execute;subst;exists flag;destruct iw,flag;reflexivity.
Qed.

Lemma eval_binary32_pair_product_bits : forall iw left right args result,
  half_dot_value_pair args (FloatingBinding (FloatBits Binary32 left)) (FloatingBinding (FloatBits Binary32 right)) ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) args=Returned result ->
  exists raw,result=FloatingBinding (FloatBits Binary32 raw).
Proof.
  intros iw left right args result [-> | ->] Execute;
    destruct (eval_float_binary_bits _ _ _ _ _ _ _ Execute) as [raw [Result _]];exists raw;exact Result.
Qed.

Theorem guarded_half_dot_tail_sequence : forall tail ids fuel iw cfg context env memory values final,
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary16;ScalarType (Integer W1)]
    (guarded_half_dot_tail_region tail ids) env memory=Returned (values,final) ->
  exists local result flag,mixed_scalar_floating_sequence iw (guarded_half_dot_tail_instructions tail ids) env local /\
    local (half_dot_next tail)=Some result /\local (guarded_dot_next_ok ids)=Some flag /\
    values=[result;flag] /\final=memory.
Proof.
  intros tail ids fuel iw cfg context env memory values final Execute;unfold guarded_half_dot_tail_region in Execute.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Execute) as (remaining&local&state&Prefix&Yield).
  destruct (mixed_scalar_floating_prefix_sequence (guarded_half_dot_tail_instructions tail ids)
    _ _ _ _ _ _ _ _ _ ltac:(reflexivity) Prefix) as [Sequence ->].
  destruct (yield_two_returned _ _ _ _ _ _ _ _ _ _ _ Yield) as (result&flag&Result&Flag&Values&Memory).
  exists local,result,flag;repeat split;assumption.
Qed.

Lemma guarded_half_dot_half_bindings : forall tail env left right carry args,
  half_dot_tail_check tail=true ->
  env (half_dot_left tail)=Some left ->env (half_dot_right tail)=Some right ->env (half_dot_carry tail)=Some carry ->
  lookup_bindings env (guarded_half_dot_half_operands tail++[half_dot_carry tail])=Returned args ->
  exists half_args,half_dot_value_pair half_args left right /\args=half_args++[carry].
Proof.
  intros tail env left right carry args Checked Left Right Carry Lookup.
  destruct (guarded_half_dot_operand_order tail Checked) as [[_ Order]|[_ Order]];
    rewrite Order in Lookup;cbn [app] in Lookup.
  - pose proof (lookup_three_known env (half_dot_left tail) (half_dot_right tail) (half_dot_carry tail)
      left right carry args Left Right Carry Lookup) as Args;subst args.
    exists [left;right];split;[left;reflexivity|reflexivity].
  - pose proof (lookup_three_known env (half_dot_right tail) (half_dot_left tail) (half_dot_carry tail)
      right left carry args Right Left Carry Lookup) as Args;subst args.
    exists [right;left];split;[right;reflexivity|reflexivity].
Qed.

Ltac guard_known := eauto 12 using bind_fresh_preserves_known,bind_fresh_lookup.
Theorem guarded_half_dot_sequence_step : forall iw tail ids env local left right carry valid result flag,
  half_dot_tail_check tail=true ->
  env (half_dot_left tail)=Some (FloatingBinding (FloatBits Binary16 left)) ->
  env (half_dot_right tail)=Some (FloatingBinding (FloatBits Binary16 right)) ->
  env (half_dot_carry tail)=Some (FloatingBinding (FloatBits Binary16 carry)) ->
  env (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid) ->
  env (guarded_dot_negative_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits)) ->
  env (guarded_dot_positive_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)) ->
  mixed_scalar_floating_sequence iw (guarded_half_dot_tail_instructions tail ids) env local ->
  local (half_dot_next tail)=Some result ->local (guarded_dot_next_ok ids)=Some flag ->
  exists next_valid,flag=guarded_dot_flag_binding next_valid /\
    guarded_half_dot_step_trace iw (FloatingBinding (FloatBits Binary16 carry)) valid
      (FloatingBinding (FloatBits Binary16 left)) (FloatingBinding (FloatBits Binary16 right)) result next_valid.
Proof.
  intros iw tail ids env local left right carry valid result flag Checked Left Right Carry Valid Negative Positive Sequence Result Flag.
  pose proof Checked as SourceChecked.
  unfold half_dot_tail_check in Checked;repeat rewrite Bool.andb_true_iff in Checked;
    destruct Checked as [[ProductPair _] _].
  unfold guarded_half_dot_tail_instructions,half_dot_fma_common,guarded_half_dot_guard_instructions in Sequence;cbn [app] in Sequence.
  inversion Sequence as [|? ? ? ? ? e1 ? a1 v1 L1 V1 B1 S1|];subst.
  inversion S1 as [|? ? ? ? ? e2 ? a2 v2 L2 V2 B2 S2|];subst.
  inversion S2 as [|? ? ? ? ? e3 ? a3 v3 L3 V3 B3 S3|];subst.
  inversion S3 as [|? ? ? ? ? e4 ? a4 v4 L4 V4 B4 S4|];subst.
  inversion S4 as [|? ? ? ? ? e5 ? a5 v5 L5 V5 B5 S5|];subst.
  inversion S5 as [| |? ? ? ? ? e6 ? a6 v6 L6 V6 B6 S6];subst.
  inversion S6 as [| |? ? ? ? ? e7 ? a7 v7 L7 V7 B7 S7];subst.
  inversion S7 as [|? ? ? ? ? e8 ? a8 v8 L8 V8 B8 S8|];subst.
  inversion S8;subst.
  destruct (lookup_one_binding _ _ _ L1) as [lhs [LeftLookup E1]].
  rewrite Left in LeftLookup;inversion LeftLookup;subst lhs a1.
  assert (RightKnown:e1 (half_dot_right tail)=Some (FloatingBinding (FloatBits Binary16 right))) by guard_known.
  destruct (lookup_one_binding _ _ _ L2) as [rhs [RightLookup E2]].
  rewrite RightKnown in RightLookup;inversion RightLookup;subst rhs a2.
  destruct (eval_float_extend_bits _ _ _ V1) as [el [Eleft _]];subst v1.
  destruct (eval_float_extend_bits _ _ _ V2) as [er [Eright _]];subst v2.
  assert (ExtendedLeft:e2 (half_dot_left_extended tail)=Some (FloatingBinding (FloatBits Binary32 el))) by guard_known.
  pose proof (bind_fresh_lookup _ _ _ _ B2) as ExtendedRight.
  pose proof (checked_pair_bindings _ _ _ _ _ _ _ ProductPair ExtendedLeft ExtendedRight L3) as MultBindings.
  pose proof (half_dot_checked_value_pair _ _ _ _ _ _ MultBindings) as MultPair.
  destruct (eval_binary32_pair_product_bits _ _ _ _ _ MultPair V3) as [product Eproduct];subst v3.
  assert (NegativeKnown:e3 (guarded_dot_negative_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits))) by guard_known.
  pose proof (bind_fresh_lookup _ _ _ _ B3) as ProductKnown.
  pose proof (lookup_two_known _ _ _ _ _ _ NegativeKnown ProductKnown L4) as E4;subst a4.
  destruct (eval_float_compare_bits_flag _ _ _ _ _ _ V4) as [lower Elower];subst v4.
  assert (ProductLater:e4 (half_dot_product tail)=Some (FloatingBinding (FloatBits Binary32 product))) by guard_known.
  assert (PositiveKnown:e4 (guarded_dot_positive_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits))) by guard_known.
  pose proof (lookup_two_known _ _ _ _ _ _ ProductLater PositiveKnown L5) as E5;subst a5.
  destruct (eval_float_compare_bits_flag _ _ _ _ _ _ V5) as [upper Eupper];subst v5.
  assert (LowerKnown:e5 (guarded_dot_lower_ok ids)=Some (guarded_dot_flag_binding lower)) by guard_known.
  pose proof (bind_fresh_lookup _ _ _ _ B5) as UpperKnown.
  pose proof (lookup_two_scalars_known _ _ _ _ _ _ LowerKnown UpperKnown L6) as E6;subst a6.
  change (eval_scalar iw guarded_dot_and_operation [guarded_dot_flag_value lower;guarded_dot_flag_value upper]=Returned v6) in V6.
  rewrite guarded_dot_and_evaluates in V6;inversion V6;subst v6.
  assert (ValidKnown:e6 (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid)) by guard_known.
  pose proof (bind_fresh_lookup _ _ _ _ B6) as PairKnown.
  pose proof (lookup_two_scalars_known _ _ _ _ _ _ ValidKnown PairKnown L7) as E7;subst a7.
  change (eval_scalar iw guarded_dot_and_operation [guarded_dot_flag_value valid;guarded_dot_flag_value (lower&&upper)]=Returned v7) in V7.
  rewrite guarded_dot_and_evaluates in V7;inversion V7;subst v7.
  assert (HalfLeft:e7 (half_dot_left tail)=Some (FloatingBinding (FloatBits Binary16 left))) by guard_known.
  assert (HalfRight:e7 (half_dot_right tail)=Some (FloatingBinding (FloatBits Binary16 right))) by guard_known.
  assert (HalfCarry:e7 (half_dot_carry tail)=Some (FloatingBinding (FloatBits Binary16 carry))) by guard_known.
  destruct (guarded_half_dot_half_bindings _ _ _ _ _ _ SourceChecked HalfLeft HalfRight HalfCarry L8)
    as [half_args [HalfPair Args]];rewrite Args in V8.
  pose proof (bind_fresh_lookup _ _ _ _ B8) as NextKnown;rewrite NextKnown in Result;inversion Result;subst result.
  assert (FlagKnown:local (guarded_dot_next_ok ids)=Some (guarded_dot_flag_binding (valid&&(lower&&upper)))) by guard_known.
  rewrite FlagKnown in Flag;inversion Flag;subst flag.
  exists (valid&&(lower&&upper));split;[reflexivity|].
  unfold guarded_half_dot_step_trace.
  exists (FloatingBinding (FloatBits Binary32 el)),(FloatingBinding (FloatBits Binary32 er)),
    (FloatingBinding (FloatBits Binary32 product)),a3,lower,upper,(lower&&upper),half_args.
  repeat split;try assumption;apply guarded_dot_and_evaluates.
Qed.

Theorem guarded_half_dot_tail_execution_step : forall iw tail ids fuel cfg context env memory values final left right carry valid,
  half_dot_tail_check tail=true ->
  env (half_dot_left tail)=Some (FloatingBinding (FloatBits Binary16 left)) ->
  env (half_dot_right tail)=Some (FloatingBinding (FloatBits Binary16 right)) ->
  env (half_dot_carry tail)=Some (FloatingBinding (FloatBits Binary16 carry)) ->
  env (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid) ->
  env (guarded_dot_negative_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits)) ->
  env (guarded_dot_positive_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)) ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary16;ScalarType (Integer W1)]
    (guarded_half_dot_tail_region tail ids) env memory=Returned (values,final) ->
  exists result next_valid,values=[result;guarded_dot_flag_binding next_valid] /\final=memory /\
    guarded_half_dot_step_trace iw (FloatingBinding (FloatBits Binary16 carry)) valid
      (FloatingBinding (FloatBits Binary16 left)) (FloatingBinding (FloatBits Binary16 right)) result next_valid.
Proof.
  intros iw tail ids fuel cfg context env memory values final left right carry valid Checked Left Right Carry Valid Negative Positive Execute.
  destruct (guarded_half_dot_tail_sequence _ _ _ _ _ _ _ _ _ _ Execute) as
    (local&result&flag&Sequence&Result&Flag&Values&Memory).
  destruct (guarded_half_dot_sequence_step _ _ _ _ _ _ _ _ _ _ _ Checked Left Right Carry Valid Negative Positive Sequence Result Flag)
    as [next_valid [FlagValue Trace]].
  subst flag;exists result,next_valid;repeat split;assumption.
Qed.

(** The prefix endpoint can be supplied by the shared original/candidate read-set
    transport. It contains defined raw values, without a finite-value condition. *)
Theorem guarded_half_dot_form_execution_step : forall iw form ids fuel cfg context env memory values final left right carry valid,
  half_dot_tail_check (half_dot_suffix form)=true ->
  forallb readonly_primitiveb (half_dot_prefix form)=true ->
  env (half_dot_carry (half_dot_suffix form))=Some (FloatingBinding (FloatBits Binary16 carry)) ->
  env (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid) ->
  env (guarded_dot_negative_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits)) ->
  env (guarded_dot_positive_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)) ->
  (forall remaining operands state,
    eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) env memory=Returned (remaining,(operands,state)) ->
    operands (half_dot_left (half_dot_suffix form))=Some (FloatingBinding (FloatBits Binary16 left)) /\
    operands (half_dot_right (half_dot_suffix form))=Some (FloatingBinding (FloatBits Binary16 right))) ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary16;ScalarType (Integer W1)]
    (guarded_half_dot_form_region form ids) env memory=Returned (values,final) ->
  exists remaining operands result next_valid,
    eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) env memory=Returned (remaining,(operands,memory)) /\
    values=[result;guarded_dot_flag_binding next_valid] /\final=memory /\
    guarded_half_dot_step_trace iw (FloatingBinding (FloatBits Binary16 carry)) valid
      (FloatingBinding (FloatBits Binary16 left)) (FloatingBinding (FloatBits Binary16 right)) result next_valid.
Proof.
  intros iw form ids fuel cfg context env memory values final left right carry valid Checked Readonly Carry Valid Negative Positive Defined Execute.
  unfold guarded_half_dot_form_region in Execute.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Execute) as (remaining&operands&state&Prefix&Tail).
  destruct (Defined _ _ _ Prefix) as [Left Right].
  pose proof (readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ Readonly Prefix) as ->.
  assert (Carried:operands (half_dot_carry (half_dot_suffix form))=Some (FloatingBinding (FloatBits Binary16 carry))).
  { eapply instruction_prefix_preserves_existing;eassumption. }
  assert (Validity:operands (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid)).
  { eapply instruction_prefix_preserves_existing;eassumption. }
  assert (LowConstant:operands (guarded_dot_negative_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits))).
  { eapply instruction_prefix_preserves_existing;eassumption. }
  assert (HighConstant:operands (guarded_dot_positive_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits))).
  { eapply instruction_prefix_preserves_existing;eassumption. }
  destruct (guarded_half_dot_tail_execution_step _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Checked Left Right Carried Validity LowConstant HighConstant Tail) as [result [next_valid [Values [Memory Trace]]]].
  exists remaining,operands,result,next_valid;repeat split;assumption.
Qed.
