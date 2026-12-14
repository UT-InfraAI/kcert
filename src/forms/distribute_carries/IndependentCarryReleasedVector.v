(** The complete retained word pool, in physical lane order, contains the
    actual source column's full vector of FP32 carries, one per lane, after release. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext StaticAttributions StaticScratch AttributedInvocation Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.admission Require Import PrimitivePrefixAdmissionControl.
From Kcert.Analyses.correspondence Require Import OwnedScratchConstruction.
From Kcert.Analyses.execution Require Import StructuredControlFrame.
From Kcert.Analyses.admission Require Import MappedCollectiveAdmission OwnedAttributionAdmission.
From Kcert.Analyses.mapping Require Import RectangularLaneOwners.
From Kcert.Analyses.publication Require Import WaitingPublishedWords BlockWordPublication PublicationBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarryActualCapacity IndependentCarryPublishedReads IndependentCarrySetupOrigin.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep CanonicalBooleanCapacity CanonicalCapacityWords.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic.
From Kcert.Analyses.boolean Require Import RetainedCanonicalCapacity OwnedBooleanInitialContext OwnedBooleanInitialEnvironment OwnedBooleanEntryFactory.
From Kcert.Analyses.publication Require Import ActualSetupPublicationBindings.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ReleasedVector.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let coordinates:=independent_front_coordinates _ _ _ _ _ _ _ front.
Let shape:=readonly_output_shape coordinates.
Let settings:=baseline_settings target shape.
Let preparation:=readonly_phase_preparation _ _ _ _ phase.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let initial_facts:=readonly_phase_initial_facts _ _ _ _ phase.
Let checked:=readonly_phase_protocol _ _ _ _ phase.
Let entry:=readonly_phase_entry _ _ _ _ phase.
Let extent:=readonly_output_extent coordinates.
Let lanes:=carry_site_lanes _ _ _ _ _ site.
Variable input:normalized_invocation_input.
Variable focus:independent_source_focus target session bound rows columns site input.
Variable invocation:prepared_invocation.
Variable call:independent_actual_call target session bound rows columns site source candidate input focus invocation.
Let Finite:=independent_call_finite _ _ _ _ _ _ _ _ _ _ _ call.
Let Global:=independent_call_globals _ _ _ _ _ _ _ _ _ _ _ call.
Let realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global.
Let origin:=owned_boolean_origin(independent_source_arguments _ _ _ _ _ _ _ focus)declarations(realized_owned_instances _ _ _ realization).
Variable fuel:nat.
Let evidence:=independent_retained_evidence target session bound rows columns site source candidate input focus invocation call fuel.
Theorem actual_independent_released_block_words:forall row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)
 results ordered state partial flag,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 Forall evidence results->
 let block:=Z.to_N(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)in
 capacity_lane_order results block lanes ordered->
 exact_waiting_word_pool(source_contract_memory target)(flat_map(canonical_capacity_claim_group partial flag)results)state->
 let tail_count:=length(proposed_carry_tail_results(decoded_carry_column_proposal _ _ _(carry_site_column _ _ _ _ _ site)))in
 let source_values:=independent_observation_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation++
   skipn tail_count(independent_observation_full _ _ _ _ _ _ _ _ _ _ _ _ _ observation)in
 exists raws,length raws=lanes%nat/\independent_fp32_bindings raws=source_values/\
 (forall lane raw,nth_error raws lane=Some raw->
   initialized_word(source_contract_memory target)(collective_memory state)(view_allocation(partial block))(4*Z.of_nat lane)raw/\
   value_well_formed(source_contract_index target)(Bits(Integer W32)raw))/\
 (forall lane,(lane<lanes)%nat->initialized_word(source_contract_memory target)(collective_memory state)
   (view_allocation(flag block))(4*Z.of_nat lane)1).
Proof.
 intros row column_entry observation results ordered state partial flag Caller Prepared Row Column Evidence block Order Claims tail_count source_values.
 assert(OrderedCount:length ordered=lanes%nat).
 { pose proof(Forall2_length Order)as Count;rewrite length_seq in Count;symmetry;exact Count. }
 assert(Find:forall lane,(lane<lanes)%nat->exists result,nth_error ordered lane=Some result/\In result results/\
   capacity_result_owner result={|context_block:=block;context_thread:=N.of_nat lane|}).
 { intros lane Range.
   assert(Index:nth_error(seq 0 lanes)lane=Some lane).
   { rewrite nth_error_seq;assert(Bound:Nat.ltb lane lanes=true)by(apply Nat.ltb_lt;exact Range);rewrite Bound;reflexivity. }
   destruct(actual_paired_nth_left _ _ _ _ _ _ _ Order Index)as[result[At[Member Owner]]];exists result;repeat split;assumption. }
 assert(Known:forall lane result,nth_error ordered lane=Some result->
   nth_error source_values lane=Some(FloatingBinding(FloatBits Binary32(capacity_result_raw result)))/\
   initialized_word(source_contract_memory target)(collective_memory state)(view_allocation(partial block))(4*Z.of_nat lane)(capacity_result_raw result)/\
   initialized_word(source_contract_memory target)(collective_memory state)(view_allocation(flag block))(4*Z.of_nat lane)1/\
   value_well_formed(source_contract_index target)(Bits(Integer W32)(capacity_result_raw result))).
 { intros lane result At.
   assert(Range:(lane<lanes)%nat)by(rewrite <-OrderedCount;apply nth_error_Some;rewrite At;discriminate).
   destruct(Find lane Range)as[found[Found[Member Owner]]];rewrite At in Found;injection Found as Same;subst found.
   pose proof(proj1(Forall_forall _ _)Evidence result Member)as Retained.
   destruct(actual_independent_retained_block_result target session bound rows columns site source candidate names input focus invocation call fuel
     row column_entry observation result Caller Prepared Row Column Retained ltac:(change(context_block(capacity_result_owner result)=block);rewrite Owner;reflexivity))
     as[SourceAt Flag].
   change(nth_error source_values(Z.to_nat(Z.of_N(context_thread(capacity_result_owner result))))=
     Some(FloatingBinding(FloatBits Binary32(capacity_result_raw result))))in SourceAt.
   rewrite Owner in SourceAt;cbn[context_thread]in SourceAt;rewrite nat_N_Z,Nat2Z.id in SourceAt.
   destruct(actual_capacity_claim_group_has_exact_words _ _ _ _ _ _ Claims Member)as[PartialWord FlagWord].
   change(initialized_word(source_contract_memory target)(collective_memory state)
     (view_allocation(partial(context_block(capacity_result_owner result))))(4*Z.of_N(context_thread(capacity_result_owner result)))(capacity_result_raw result))in PartialWord.
   change(initialized_word(source_contract_memory target)(collective_memory state)
     (view_allocation(flag(context_block(capacity_result_owner result))))(4*Z.of_N(context_thread(capacity_result_owner result)))(capacity_result_flag result))in FlagWord.
   rewrite Owner in PartialWord,FlagWord;cbn[context_block context_thread]in PartialWord,FlagWord;rewrite nat_N_Z in PartialWord,FlagWord.
   rewrite Flag in FlagWord.
   destruct Retained as(_&_&_&_&_&_&_&_&_&_&Raw&Boolean&_).
   split;[exact SourceAt|];split;[exact PartialWord|];split;[exact FlagWord|].
   exact(proj2(floating_container_valid(source_contract_index target)Binary32(capacity_result_raw result))Raw). }
 assert(SourceCount:length source_values=lanes%nat).
 { pose proof(runtime_arguments_length _ _ _(independent_observation_full_types _ _ _ _ _ _ _ _ _ _ _ _ _ observation))as FullCount.
   pose proof(runtime_arguments_length _ _ _(independent_observation_tail_types _ _ _ _ _ _ _ _ _ _ _ _ _ observation))as TailCount.
   rewrite repeat_length in FullCount,TailCount.
   pose proof(decoded_carry_tail_short _ _ _(carry_site_column _ _ _ _ _ site))as Short.
   unfold source_values;rewrite length_app,length_skipn;unfold tail_count;lia. }
 set(raws:=map capacity_result_raw ordered).
 exists raws;split;[unfold raws;rewrite length_map;exact OrderedCount|];split.
 - apply nth_error_ext;intro lane;unfold independent_fp32_bindings,raws;rewrite !nth_error_map.
   destruct(lt_dec lane lanes)as[Range|Outside].
   + destruct(Find lane Range)as[result[At[Member Owner]]];rewrite At;cbn[option_map].
     symmetry;exact(proj1(Known lane result At)).
   + assert(OrderedNone:nth_error ordered lane=None)by(apply nth_error_None;rewrite OrderedCount;lia).
     assert(SourceNone:nth_error source_values lane=None)by(apply nth_error_None;rewrite SourceCount;lia).
     rewrite OrderedNone,SourceNone;reflexivity.
 - split.
   + intros lane raw At;unfold raws in At;rewrite nth_error_map in At.
     destruct(nth_error ordered lane)as[result|]eqn:Result;cbn[option_map]in At;[|discriminate].
     injection At as Same;subst raw;destruct(Known lane result Result)as[SourceAt[PartialWord[FlagWord Wellformed]]];split;assumption.
   + intros lane Range;destruct(Find lane Range)as[result[At[Member Owner]]];exact(proj1(proj2(proj2(Known lane result At)))).
Qed.
End ReleasedVector.

End OutputProfile.
