(** * Straight typed SSA execution with existing arithmetic outcomes.
    Scalar instructions and floating transport execute exactly. Only FP32
    nearest-even binary/FMA instructions use the supplied per-site target
    choices. This interpreter has no memory operations or memory parameter. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
 FloatingBits FloatingCompute FloatingOps FloatingScalarChoices StructuredIR.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution SoftwareRegionSteps.
Import ListNotations.
Open Scope string_scope.
Definition software_fp32_raw binding : option Z := match binding with
 | FloatingBinding (FloatBits Binary32 raw)=>Some raw | _=>None end.
Definition software_fp32_binary_inputs args := match args with
 | [first;second]=>match software_fp32_raw first,software_fp32_raw second with
   | Some a,Some b=>Some(a,b) | _,_=>None end
 | _=>None end.
Definition software_fp32_fma_inputs args := match args with
 | [first;second;third]=>match software_fp32_raw first,software_fp32_raw second,software_fp32_raw third with
   | Some a,Some b,Some c=>Some(a,b,c) | _,_,_=>None end
 | _=>None end.
Theorem software_fp32_raw_exact : forall binding raw,
 software_fp32_raw binding=Some raw -> binding=FloatingBinding (FloatBits Binary32 raw).
Proof. intros [value|descriptor|[format word|format]|format descriptor] raw;
 try discriminate;destruct format;try discriminate;intros Equal;injection Equal as <-;reflexivity. Qed.
Theorem software_fp32_binary_inputs_exact : forall args first second,
 software_fp32_binary_inputs args=Some(first,second) ->
 args=[FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second)].
Proof.
 intros [|a [|b [|extra rest]]] first second;try discriminate.
 cbn [software_fp32_binary_inputs].
 destruct (software_fp32_raw a) as [x|] eqn:A;[|discriminate].
 destruct (software_fp32_raw b) as [y|] eqn:B;[|discriminate].
 intros Equal;injection Equal as <- <-;rewrite (software_fp32_raw_exact _ _ A),(software_fp32_raw_exact _ _ B);reflexivity.
Qed.
Theorem software_fp32_fma_inputs_exact : forall args first second third,
 software_fp32_fma_inputs args=Some(first,second,third) ->
 args=[FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second);FloatingBinding (FloatBits Binary32 third)].
Proof.
 intros [|a [|b [|c [|extra rest]]]] first second third;try discriminate.
 cbn [software_fp32_fma_inputs].
 destruct (software_fp32_raw a) as [x|] eqn:A;[|discriminate].
 destruct (software_fp32_raw b) as [y|] eqn:B;[|discriminate].
 destruct (software_fp32_raw c) as [z|] eqn:C;[|discriminate].
 intros Equal;injection Equal as <- <- <-.
 rewrite (software_fp32_raw_exact _ _ A),(software_fp32_raw_exact _ _ B),(software_fp32_raw_exact _ _ C);reflexivity.
Qed.
Definition software_choice_floating choices iw site operation args : execution_outcome runtime_binding :=
 match operation with
 | FloatBinary Binary32 NearestEven code=>match software_fp32_binary_inputs args with
   | Some(first,second)=>if floating_raw_validb Binary32 first && floating_raw_validb Binary32 second then
    Returned (FloatingBinding (FloatBits Binary32 (fp32_choice_binary choices site code first second)))
    else Unsupported "software binary operands"
   | None=>eval_floating iw operation args end
 | FloatFMA Binary32 NearestEven=>match software_fp32_fma_inputs args with
   | Some(first,second,third)=>if floating_raw_validb Binary32 first && floating_raw_validb Binary32 second && floating_raw_validb Binary32 third then
    Returned (FloatingBinding (FloatBits Binary32 (fp32_choice_fma choices site first second third)))
    else Unsupported "software FMA operands"
   | None=>eval_floating iw operation args end
 | _=>eval_floating iw operation args end.
Theorem software_choice_binary : forall choices iw site code first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 software_choice_floating choices iw site (FloatBinary Binary32 NearestEven code)
 [FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second)]=
 Returned (FloatingBinding (FloatBits Binary32 (fp32_choice_binary choices site code first second))).
Proof.
 intros;unfold software_choice_floating;cbn [software_fp32_binary_inputs software_fp32_fma_inputs software_fp32_raw].
 rewrite (proj2 (floating_raw_validb_spec _ _) H),(proj2 (floating_raw_validb_spec _ _) H0);reflexivity.
Qed.
Theorem software_choice_fma : forall choices iw site first second third,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second -> floating_raw_valid Binary32 third ->
 software_choice_floating choices iw site (FloatFMA Binary32 NearestEven)
 [FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second);FloatingBinding (FloatBits Binary32 third)]=
 Returned (FloatingBinding (FloatBits Binary32 (fp32_choice_fma choices site first second third))).
Proof.
 intros;unfold software_choice_floating;cbn [software_fp32_binary_inputs software_fp32_fma_inputs software_fp32_raw].
 rewrite (proj2 (floating_raw_validb_spec _ _) H),(proj2 (floating_raw_validb_spec _ _) H0),
 (proj2 (floating_raw_validb_spec _ _) H1);reflexivity.
Qed.
Theorem software_choice_transport : forall choices iw site operation args,
 floating_operation_arithmetic operation=false ->
 software_choice_floating choices iw site operation args=eval_floating iw operation args.
Proof. intros choices iw site operation args NonArithmetic;destruct operation;try discriminate;reflexivity. Qed.
Theorem software_choice_transport_returned : forall choices iw site operation args value,
 floating_operation_arithmetic operation=false -> eval_floating iw operation args=Returned value ->
 software_choice_floating choices iw site operation args=Returned value.
Proof. intros;rewrite software_choice_transport;assumption. Qed.
Theorem software_choice_binary_outcome : forall choices iw site code first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 floating_operation_outcome iw (FloatBinary Binary32 NearestEven code)
 [FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second)]
 (FloatingBinding (FloatBits Binary32 (fp32_choice_binary choices site code first second))).
Proof.
 intros choices iw site code first second First Second.
 destruct (floating_compute_binary_total Binary32 NearestEven code first second First Second) as [reference Computed].
 exists (FloatingBinding (FloatBits Binary32 reference));split.
 - apply eval_floating_binary_bits;assumption.
 - split;[reflexivity|apply fp32_choice_binary_coupled;assumption].
Qed.
Theorem software_choice_fma_outcome : forall choices iw site first second third,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second -> floating_raw_valid Binary32 third ->
 floating_operation_outcome iw (FloatFMA Binary32 NearestEven)
 [FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second);FloatingBinding (FloatBits Binary32 third)]
 (FloatingBinding (FloatBits Binary32 (fp32_choice_fma choices site first second third))).
Proof.
 intros choices iw site first second third First Second Third.
 destruct (floating_compute_fma_total Binary32 NearestEven first second third First Second Third) as [reference Computed].
 exists (FloatingBinding (FloatBits Binary32 reference));split.
 - apply eval_floating_fma_bits;assumption.
 - split;[reflexivity|apply fp32_choice_fma_coupled;assumption].
Qed.
Definition software_choice_instruction choices iw instruction env : execution_outcome runtime_environment :=
 match instruction with
 | ScalarInstruction id operation operands=>
   bind_execution (lookup_scalars env operands) (fun args=>
   bind_execution (eval_scalar iw operation args) (fun value=>bind_fresh env id (ScalarBinding value)))
 | FloatingInstruction id operation operands=>
   bind_execution (lookup_bindings env operands) (fun args=>
   bind_execution (software_choice_floating choices iw id operation args) (fun value=>bind_fresh env id value))
 | _=>Unsupported "software expansion instruction" end.
Fixpoint software_choice_sequence choices iw instructions env : execution_outcome runtime_environment :=
 match instructions with
 | []=>Returned env
 | instruction::next=>bind_execution (software_choice_instruction choices iw instruction env)
   (fun local=>software_choice_sequence choices iw next local) end.
Definition software_choice_results choices iw instructions results env :=
 bind_execution (software_choice_sequence choices iw instructions env) (fun local=>lookup_bindings local results).
Theorem software_choice_scalar_step : forall choices iw result operation operands next env args value,
 lookup_scalars env operands=Returned args -> eval_scalar iw operation args=Returned value -> env result=None ->
 software_choice_results choices iw (ScalarInstruction result operation operands::next) [1%nat] env=
 software_choice_results choices iw next [1%nat] (software_bind env result (ScalarBinding value)).
Proof.
 intros;unfold software_choice_results;cbn [software_choice_sequence software_choice_instruction].
 rewrite H;cbn [bind_execution];rewrite H0;cbn [bind_execution];unfold bind_fresh;rewrite H1;reflexivity.
Qed.
Theorem software_choice_floating_step : forall choices iw result operation operands next env args value,
 lookup_bindings env operands=Returned args -> software_choice_floating choices iw result operation args=Returned value ->
 env result=None ->
 software_choice_results choices iw (FloatingInstruction result operation operands::next) [1%nat] env=
 software_choice_results choices iw next [1%nat] (software_bind env result value).
Proof.
 intros;unfold software_choice_results;cbn [software_choice_sequence software_choice_instruction].
 rewrite H;cbn [bind_execution];rewrite H0;cbn [bind_execution];unfold bind_fresh;rewrite H1;reflexivity.
Qed.
(** Every returned floating callback step respects the existing operation
    outcome relation. Ill-formed shapes delegate to the reference checker. *)
Theorem software_choice_floating_outcome : forall choices iw site operation args actual,
 software_choice_floating choices iw site operation args=Returned actual ->
 floating_operation_outcome iw operation args actual.
Proof.
 intros choices iw site operation args actual.
 destruct operation;try (intros;apply floating_operation_reference_outcome;exact H).
 - destruct format,rounding;try (intros;apply floating_operation_reference_outcome;exact H).
   cbn [software_choice_floating].
   destruct (software_fp32_binary_inputs args) as [[first second]|] eqn:Inputs;
    [|intros;apply floating_operation_reference_outcome;exact H].
   destruct (floating_raw_validb Binary32 first && floating_raw_validb Binary32 second) eqn:Valid;[|discriminate].
   intros Equal;injection Equal as <-.
   apply software_fp32_binary_inputs_exact in Inputs;subst args.
   apply Bool.andb_true_iff in Valid as [First Second].
   apply floating_raw_validb_spec in First,Second;apply software_choice_binary_outcome;assumption.
 - destruct format,rounding;try (intros;apply floating_operation_reference_outcome;exact H).
   cbn [software_choice_floating].
   destruct (software_fp32_fma_inputs args) as [[[first second] third]|] eqn:Inputs;
    [|intros;apply floating_operation_reference_outcome;exact H].
   destruct (floating_raw_validb Binary32 first && floating_raw_validb Binary32 second &&
    floating_raw_validb Binary32 third) eqn:Valid;[|discriminate].
   intros Equal;injection Equal as <-.
   apply software_fp32_fma_inputs_exact in Inputs;subst args.
   repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as [[First Second] Third].
   apply floating_raw_validb_spec in First,Second,Third;apply software_choice_fma_outcome;assumption.
Qed.

Inductive software_permitted_sequence iw : list structured_instruction->runtime_environment->runtime_environment->Prop :=
 | SoftwarePermittedEnd : forall env,software_permitted_sequence iw [] env env
 | SoftwarePermittedScalar : forall result operation operands next env args value local final,
   lookup_scalars env operands=Returned args -> eval_scalar iw operation args=Returned value ->
   bind_fresh env result (ScalarBinding value)=Returned local ->
   software_permitted_sequence iw next local final ->
   software_permitted_sequence iw (ScalarInstruction result operation operands::next) env final
 | SoftwarePermittedFloating : forall result operation operands next env args value local final,
   lookup_bindings env operands=Returned args -> floating_operation_outcome iw operation args value ->
   bind_fresh env result value=Returned local -> software_permitted_sequence iw next local final ->
   software_permitted_sequence iw (FloatingInstruction result operation operands::next) env final.
Theorem software_choice_sequence_permitted : forall choices iw instructions env final,
 software_choice_sequence choices iw instructions env=Returned final ->
 software_permitted_sequence iw instructions env final.
Proof.
 intros choices iw instructions;induction instructions as [|instruction next IH];intros env final Computed.
 - cbn in Computed;injection Computed as <-;constructor.
 - destruct instruction;try discriminate.
   + cbn [software_choice_sequence software_choice_instruction] in Computed.
     destruct (lookup_scalars env operands) as [args| | | |] eqn:Lookup;cbn [bind_execution] in Computed;try discriminate.
     destruct (eval_scalar iw operation args) as [value| | | |] eqn:Eval;cbn [bind_execution] in Computed;try discriminate.
     destruct (bind_fresh env result (ScalarBinding value)) as [local| | | |] eqn:Bind;cbn [bind_execution] in Computed;try discriminate.
     eapply SoftwarePermittedScalar;eauto.
   + cbn [software_choice_sequence software_choice_instruction] in Computed.
     destruct (lookup_bindings env operands) as [args| | | |] eqn:Lookup;cbn [bind_execution] in Computed;try discriminate.
     destruct (software_choice_floating choices iw result operation args) as [value| | | |] eqn:Eval;
      cbn [bind_execution] in Computed;try discriminate.
     destruct (bind_fresh env result value) as [local| | | |] eqn:Bind;cbn [bind_execution] in Computed;try discriminate.
     eapply SoftwarePermittedFloating;[exact Lookup|eapply software_choice_floating_outcome;exact Eval|exact Bind|apply IH;exact Computed].
Qed.
