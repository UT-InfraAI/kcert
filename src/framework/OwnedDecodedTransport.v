(** Exact execution transport for compiler-owned stages.
    Finite checks compare every decoded field used by preparation and execution.
    The decoder's proof-only type environment is omitted. The actual body,
    launch assertions, entry types, and static attributions remain equal. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import Barrier Progress AttributedInvocation NormalizedInvocation SourceInitialization.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses Require Import execution.StructuredEquality.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass.

Definition decoded_kernel_runtime kernel :=
 (decoded_function_symbol kernel,decoded_function_role kernel,
  decoded_function_parameters kernel,decoded_function_returns kernel,
  decoded_function_attributions kernel,decoded_function_properties kernel,
  decoded_argument_ids(decoded_function_region kernel),
  decoded_argument_types(decoded_function_region kernel),
  decoded_body(decoded_function_region kernel)).
Definition decoded_kernel_runtime_eq_dec first second :
 {decoded_kernel_runtime first=decoded_kernel_runtime second}+
 {decoded_kernel_runtime first<>decoded_kernel_runtime second}.
Proof. pose proof structured_region_eq_dec as region_dec;kdec. Defined.

Definition prepared_initial_outcome result :=
 bind_execution result(fun invocation=>Returned(prepared_initial invocation)).

Theorem decoded_kernel_prepares_same_initial : forall target first second selector input
 first_module second_module first_kernel second_kernel,
 decode_normalized_module(source_contract_index target)first=Some first_module ->
 decode_normalized_module(source_contract_index target)second=Some second_module ->
 select_decoded_kernel first_module selector=Some first_kernel ->
 select_decoded_kernel second_module selector=Some second_kernel ->
 decoded_kernel_runtime first_kernel=decoded_kernel_runtime second_kernel ->
 prepared_initial_outcome(prepare_source_invocation target first selector input)=
 prepared_initial_outcome(prepare_source_invocation target second selector input).
Proof.
 intros target first second selector input first_module second_module
 [symbol role parameters returns attributions properties [ids types environment body]]
 [next_symbol next_role next_parameters next_returns next_attributions next_properties
  [next_ids next_types next_environment next_body]] First Second Selected Next Equal.
 unfold decoded_kernel_runtime in Equal;cbn in Equal;injection Equal;intros;subst.
 unfold prepared_initial_outcome,prepare_source_invocation.
 fold(source_contract_index target);rewrite First,Second,Selected,Next.
 cbn[decoded_function_region decoded_body decoded_function_parameters decoded_function_attributions
 decoded_function_properties decoded_argument_ids decoded_argument_types].
 unfold function_launch_check;cbn[decoded_function_properties].
 destruct(check_target_program _ _ _ _ && _);[|reflexivity].
 destruct(initialize_attributed_invocation _ _ _ _ _ _ _ _ _)as[initial|r| |r|r];
 cbn[bind_execution];try reflexivity.
 unfold initial_bindings_check,initial_thread_binding_check;cbn[decoded_function_region decoded_argument_ids decoded_argument_types].
 destruct(forallb _ _);reflexivity.
Qed.

Section Transport.
Context target original original_selector schema
 (previous:checked_source_stage target original original_selector schema)
 first selector shape
 (before:admitted_owned_source_stage target original original_selector schema previous first selector shape)
 second (after:owned_source_preparation target second selector shape).
Let old:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Hypothesis Equal:decoded_kernel_runtime(owned_preparation_kernel _ _ _ _ old)=
 decoded_kernel_runtime(owned_preparation_kernel _ _ _ _ after).

Lemma owned_decoded_parameters :
 decoded_function_parameters(owned_preparation_kernel _ _ _ _ old)=
 decoded_function_parameters(owned_preparation_kernel _ _ _ _ after).
Proof. unfold decoded_kernel_runtime in Equal;injection Equal;intros;assumption. Qed.
Lemma owned_decoded_attributions :
 decoded_function_attributions(owned_preparation_kernel _ _ _ _ old)=
 decoded_function_attributions(owned_preparation_kernel _ _ _ _ after).
Proof. unfold decoded_kernel_runtime in Equal;injection Equal;intros;assumption. Qed.
Lemma owned_decoded_inputs : forall input,
 owned_source_input _ _ _ _ old input=owned_source_input _ _ _ _ after input.
Proof. intros;unfold owned_source_input;rewrite owned_decoded_attributions;reflexivity. Qed.
Lemma owned_decoded_initials : forall input,
 prepared_initial_outcome(owned_stage_prepare _ _ _ _ _ _ _ _ before input)=
 prepared_initial_outcome(owned_source_prepare _ _ _ _ after input).
Proof.
 intros;unfold owned_stage_prepare,owned_source_prepare;fold old;rewrite owned_decoded_inputs.
 eapply decoded_kernel_prepares_same_initial;
 [exact(owned_candidate_decode _ _ _(owned_preparation_candidate _ _ _ _ old))|
 exact(owned_candidate_decode _ _ _(owned_preparation_candidate _ _ _ _ after))|
 exact(owned_candidate_selected _ _ _(owned_preparation_candidate _ _ _ _ old))|
 exact(owned_candidate_selected _ _ _(owned_preparation_candidate _ _ _ _ after))|exact Equal].
Qed.

Definition transport_owned_decoded_stage :
 admitted_owned_source_stage target original original_selector schema previous second selector shape.
Proof.
 refine {|owned_stage_preparation:=after;owned_stage_parameter_preservation:=
  eq_trans(eq_sym owned_decoded_parameters)(owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before);
  owned_stage_phase_producer:=_|}.
 intros input invocation Caller Initialized.
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[prior Prepared].
 pose proof(owned_decoded_initials input)as Same;rewrite Prepared,Initialized in Same.
 cbn[prepared_initial_outcome bind_execution]in Same;injection Same as Initial.
 rewrite <-Initial;exact(owned_stage_certificate _ _ _ _ _ _ _ _ before input prior Caller Prepared).
Defined.

Theorem transport_owned_decoded_outcome : forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input ->
 owned_stage_outcome _ _ _ _ _ _ _ _ transport_owned_decoded_stage input memory ->
 owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 intros input memory Caller[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[prior Prepared].
 pose proof(owned_decoded_initials input)as Same.
 change(owned_source_prepare _ _ _ _ after input=Returned invocation)in Initialized.
 rewrite Prepared,Initialized in Same;cbn[prepared_initial_outcome bind_execution]in Same;injection Same as Initial.
 exists prior,schedule,final,events;split;[exact Prepared|];split;[rewrite Initial;exact Run|];split;[exact Finished|].
 unfold owned_stage_result_memory,owned_stage_input in *.
 change(Kcert.Spec.machine.MemoryEquivalence.byte_memory_equiv
 (caller_result input(collective_memory(retire_invocation final(input_instances(owned_source_input _ _ _ _ after input)))))memory)in Result.
 fold old;rewrite owned_decoded_inputs;exact Result.
Qed.
End Transport.
