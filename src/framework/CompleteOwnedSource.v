(** * Exact ownership admission for an already checked complete launch.
    The source, decoded program, participants, caller domain and initial memory
    remain identical. This bridge adds no scratch or numerical assumption. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence CompactParticipants
 NormalizedInvocation Invocation AttributedInvocation.
From Kcert.Spec.problem Require Import SourceRefinement.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch
 OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass.
Import ListNotations.

Lemma same_source_owned_kernel : forall target source selector schema
 (before:checked_source_stage target source selector schema)shape
 (prepared:owned_source_preparation target source selector shape),
 owned_preparation_kernel _ _ _ _ prepared=source_stage_kernel _ _ _ _ before.
Proof.
 intros target source selector schema before shape prepared.
 pose proof(contract_module_decoded _ _ _ _(source_stage_contract_record _ _ _ _ before))as First.
 pose proof(owned_candidate_decode _ _ _(owned_preparation_candidate _ _ _ _ prepared))as Second.
 change(decode_normalized_module(source_contract_index target)source=Some
  (owned_candidate_module _ _ _(owned_preparation_candidate _ _ _ _ prepared)))in Second.
 rewrite First in Second;injection Second as Modules.
 pose proof(contract_kernel_selected _ _ _ _(source_stage_contract_record _ _ _ _ before))as Selected.
 pose proof(owned_candidate_selected _ _ _(owned_preparation_candidate _ _ _ _ prepared))as Next.
 rewrite<-Modules in Next;rewrite Selected in Next;injection Next;auto.
Qed.

Section Complete.
Context target source selector schema(before:checked_source_stage target source selector schema).
Let plan:=source_stage_launch _ _ _ _ before.
Let shape:=source_plan_shape plan.
Variable prepared:owned_source_preparation target source selector shape.
Hypothesis Participants:source_plan_participants plan=CompleteLaunchParticipants.
Hypothesis Attributions:decoded_function_attributions(source_stage_kernel _ _ _ _ before)=[].

Lemma complete_owned_input_same : forall input,
 source_stage_callers _ _ _ _ before input->
 owned_source_input _ _ _ _ prepared input=source_launch_input plan input.
Proof.
 intros input[values[entries[->[Contract Global]]]].
 unfold owned_source_input,source_launch_input,source_plan_contexts.
 rewrite Participants,(same_source_owned_kernel _ _ _ _ before _ prepared),Attributions,owned_workgroup_empty.
 reflexivity.
Qed.
Lemma complete_owned_preparation_same : forall input,
 source_stage_callers _ _ _ _ before input->
 owned_source_prepare _ _ _ _ prepared input=source_stage_prepare _ _ _ _ before input.
Proof.
 intros input Caller;unfold owned_source_prepare,source_stage_prepare.
 rewrite complete_owned_input_same by exact Caller;reflexivity.
Qed.
Definition complete_owned_source_stage:
 admitted_owned_source_stage target source selector schema before source selector shape.
Proof.
 refine {|owned_stage_preparation:=prepared;
  owned_stage_parameter_preservation:=f_equal decoded_function_parameters(same_source_owned_kernel _ _ _ _ before _ prepared);
  owned_stage_phase_producer:=_|}.
 intros input invocation Caller Initialized.
 rewrite complete_owned_preparation_same in Initialized by exact Caller.
 exact(source_stage_certificate _ _ _ _ before input invocation Caller Initialized).
Defined.
Lemma complete_owned_result_same : forall input final,
 source_stage_callers _ _ _ _ before input->
 owned_stage_result_memory _ _ _ _ _ _ _ _ complete_owned_source_stage input final=program_result_memory input final.
Proof.
 intros input final Caller.
 unfold owned_stage_result_memory,owned_stage_input;cbn[owned_stage_preparation].
 rewrite complete_owned_input_same by exact Caller.
 destruct Caller as[values[entries[->[Contract Global]]]].
 unfold program_result_memory;reflexivity.
Qed.
Theorem complete_owned_stage_refines:
 execution_stage_refines _ _ _ _ _(ExistingExecutionStage before)
  (OwnedExecutionStage source selector before shape complete_owned_source_stage).
Proof.
 intros input memory Caller[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
 exists invocation,schedule,final,events;split;[|split;[exact Run|split;[exact Finished|]]].
 - change(owned_source_prepare _ _ _ _ prepared input=Returned invocation)in Initialized.
   rewrite complete_owned_preparation_same in Initialized by exact Caller;exact Initialized.
 - rewrite complete_owned_result_same in Result by exact Caller;exact Result.
Qed.
End Complete.
