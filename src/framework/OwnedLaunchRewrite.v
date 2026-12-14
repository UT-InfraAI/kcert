(** Shared compiler assembly for exact complete-launch rewrites.
    Pass modules construct the launch law internally; kernel requests contain no proof callback. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Barrier Trace Progress PhaseAdmission OperationalConfluence
 AttributedInvocation NormalizedInvocation Invocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Framework Require Import SourceInputContract SourceLaunch SourceFamily OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
Import ListNotations.
Definition complete_launch_certificate_from_evidence initial(Evidence:exists certificate:phase_source_certificate initial,True):phase_source_certificate initial.
Proof.
 constructor.
 - constructor.
   + destruct Evidence as[Certificate _];exact(source_positive _(phase_operational _ Certificate)).
   + destruct Evidence as[Certificate _];exact(source_valid _(phase_operational _ Certificate)).
   + intros state Reach;destruct Evidence as[Certificate _];exact(source_local_safety _(phase_operational _ Certificate)state Reach).
   + intros state Reach;destruct Evidence as[Certificate _];exact(source_uniform _(phase_operational _ Certificate)state Reach).
   + intros state Reach;destruct Evidence as[Certificate _];exact(source_independent_frontier _(phase_operational _ Certificate)state Reach).
 - intros state Reach;destruct Evidence as[Certificate _];exact(phase_source_layouts _ Certificate state Reach).
 - intros schedule state events Run;destruct Evidence as[Certificate _];exact(phase_source_order _ Certificate schedule state events Run).
Defined.
Section Stage.
Variable target:baseline_target.
Variable original:normalized_module.
Variable original_selector:kernel_selector.
Variable schema:input_contract_schema.
Variable previous:checked_source_stage target original original_selector schema.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:admitted_owned_source_stage target original original_selector schema previous source selector shape.
Let before_preparation:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Theorem owned_launch_rewrite_caller_contract:forall input,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 input_contract_valid(source_contract_index target)(source_contract_memory target)
 (map snd(decoded_function_parameters(owned_preparation_kernel _ _ _ _ before_preparation)))schema(input_values input)(input_caller input).
Proof.
 intros input Caller.
 pose proof(proj1(owned_source_domain_transport _ _ _ _ previous source selector shape before_preparation
 (owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before)input)Caller)as Domain.
 destruct Domain as[values[entries[Input[Contract Globals]]]];subst input;exact Contract.
Qed.
Variable next:normalized_module.
Variable after:owned_source_preparation target next selector shape.
Hypothesis Signature:decoded_function_parameters(owned_preparation_kernel _ _ _ _ after)=
 decoded_function_parameters(owned_preparation_kernel _ _ _ _ before_preparation).
Hypothesis LaunchLaw:forall input prior candidate,
 input_contract_valid(source_contract_index target)(source_contract_memory target)
 (map snd(decoded_function_parameters(owned_preparation_kernel _ _ _ _ before_preparation)))schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ before_preparation input=Returned prior->owned_source_prepare _ _ _ _ after input=Returned candidate->
 phase_source_certificate(prepared_initial prior)->
 (exists evidence:phase_source_certificate(prepared_initial candidate),True)/\
 (forall schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events)->collective_finished final->
 exists source_schedule source_final source_events,run_trace source_schedule(prepared_initial prior)=Returned(source_final,source_events)/\
 collective_finished source_final/\byte_memory_equiv(collective_memory final)(collective_memory source_final)).
Definition complete_launch_rewrite_owned_stage:admitted_owned_source_stage target original original_selector schema previous next selector shape.
Proof.
 refine{|owned_stage_preparation:=after;owned_stage_parameter_preservation:=eq_trans Signature(owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before)|}.
 intros input invocation Caller Initialized.
 apply complete_launch_certificate_from_evidence.
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[old_invocation Original].
 exact(proj1(LaunchLaw _ _ _(owned_launch_rewrite_caller_contract _ Caller)Original Initialized
 (owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Original))).
Defined.
Theorem complete_launch_rewrite_owned_refines:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_stage_outcome _ _ _ _ _ _ _ _ complete_launch_rewrite_owned_stage input memory->
 owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 intros input memory Caller[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[old_invocation Original].
 destruct(proj2(LaunchLaw _ _ _(owned_launch_rewrite_caller_contract _ Caller)Original Initialized
 (owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Original)) _ _ _ Run Finished)
 as[old_schedule[old_final[old_events[OldRun[OldFinished Equal]]]]].
 exists old_invocation,old_schedule,old_final,old_events;split;[exact Original|split;[exact OldRun|split;[exact OldFinished|]]].
 eapply byte_memory_equiv_trans;[|exact Result].
 unfold owned_stage_result_memory;cbn[retire_invocation collective_memory with_collective];intro id.
 rewrite(owned_source_retirement_caller_projection _ _ _ _ _ _ _ _ _ Original),
 (owned_source_retirement_caller_projection _ _ _ _ _ _ _ _ _ Initialized).
 unfold caller_result;destruct(existsb _ _);[apply(byte_memory_equiv_sym _ _ Equal id)|exact I].
Qed.
End Stage.
