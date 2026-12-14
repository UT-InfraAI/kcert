(** The actual initializer derives local facts for each physical thread. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding SequenceAdmission NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier StaticAttributions AttributedInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.ArgumentAdmission admission.OwnedArgumentAdmission admission.OwnedAttributionAdmission coalesce.CoalescedPoolInitialization collective.CollectivePostReplay.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import FusedPreparedInitialization CoarsenedPreparedMemory.
Import ListNotations.
Theorem owned_prepared_initial_admission_facts:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)schema parameterfacts facts input invocation,
 derive_parameter_facts(source_contract_index target)(source_contract_memory target)schema 0
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ preparation))=Some parameterfacts->
 derive_owned_attribution_facts(source_contract_memory target)
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ preparation))parameterfacts=Some facts->
 input_contract_valid(source_contract_index target)(source_contract_memory target)
 (map snd(decoded_function_parameters(owned_preparation_kernel _ _ _ _ preparation)))schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->forall thread,
 In thread(collective_threads(prepared_initial invocation))->
 admission_environment_models(source_contract_index target)(source_contract_memory target)
 (physical_access_context(thread_context(collective_thread thread)))(collective_memory(prepared_initial invocation))facts
 (coalesced_entry_environment thread).
Proof.
 intros target source selector shape preparation schema parameterfacts facts input invocation Derived Extended Contract Prepared thread Member.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Prepared)as Attributed.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Attributed)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 assert(SeedMember:In(start_collective(start_thread{|seed_context:=thread_context(collective_thread thread);
 seed_body:=decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ preparation));
 seed_environment:=coalesced_entry_environment thread|}))(collective_threads(prepared_initial invocation))).
 { pose proof(owned_prepared_initial_entry _ _ _ _ _ _ _ _ Prepared Member)as Entry.
   rewrite Entry in Member;exact Member. }
 exact(proj1(initialized_owned_candidate_member_models(baseline_settings target shape)source selector
 (owned_preparation_candidate _ _ _ _ preparation)(input_caller input)Finite Global
 (baseline_barriers(selected_contract target))(input_values input)schema arguments parameterfacts facts(prepared_initial invocation)
 (thread_context(collective_thread thread))(coalesced_entry_environment thread)
 Contract Attached Derived Extended Actual SeedMember)).
Qed.
