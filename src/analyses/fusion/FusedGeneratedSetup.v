(** The generated setup completes from the two original pure setup chains. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupExportExecution fusion.FusedSetupExports prefix.PurePrefix base.BoundedEnvironment execution.BoundedStructured execution.StructuredInstructionChain execution.StructuredBindingFrame readonly.ReadonlyControlGuard readonly.ReadonlyGuardTotality execution.RuntimeResultReadFrames execution.StructuredFuelMonotonicity execution.ScopedReadonlyLoopFusion execution.TerminalValueLoopExecution execution.StructuredBindingFrame rewrite.ScalarReplayFacts execution.ScopedPairedRegion execution.IterationFootprints.
From Kcert.Analyses Require Import fusion.FusedSetupFrames fusion.FusedControlTypes fusion.FusedExportLookup.
Import ListNotations.
Open Scope nat_scope.
Definition fusion_setup_head bound phase:=let ids:=fusion_phase_ids bound phase in
 [fusion_source_truth(fusion_ids_truth ids);
 fusion_setup_export(fusion_phase_truth phase)(fusion_phase_first phase)(fusion_ids_first_exports ids);
 fusion_setup_export(fusion_phase_truth phase)(fusion_phase_second phase)(fusion_ids_second_exports ids)].
Definition fusion_reserved_ids bound phase:=let ids:=fusion_phase_ids bound phase in
 fusion_ids_induction ids::fusion_ids_first_arguments ids++fusion_ids_second_arguments ids++
 fusion_ids_first_results ids++fusion_ids_second_results ids++fusion_ids_first_yields ids++fusion_ids_second_yields ids.
Lemma fusion_guard_pure:forall pairs previous base,
 forallb pure_prefix_instruction(fst(index_control_guard_program previous base pairs))=true.
Proof. induction pairs as[|[a b]tail IH];intros previous base;[reflexivity|];cbn[index_control_guard_program].
 destruct(index_control_guard_program(S base)(S(S base))tail)as[rest output]eqn:Rest.
 specialize(IH(S base)(S(S base)));rewrite Rest in IH;exact IH. Qed.
Lemma fusion_export_lengths:forall bound phase,
 length(fusion_ids_first_exports(fusion_phase_ids bound phase))=length(fusion_member_captures(fusion_phase_first phase))/\
 length(fusion_ids_second_exports(fusion_phase_ids bound phase))=length(fusion_member_captures(fusion_phase_second phase)).
Proof. intros;unfold fusion_phase_ids,allocate_fusion_program_ids;cbn;rewrite !length_seq;auto. Qed.

Theorem generated_fusion_setup:forall bound phase first_fuel second_fuel iw cfg context parent first_memory second_memory memory first_local second_local,
 let ids:=fusion_phase_ids bound phase in
 check_execution_context iw context=Returned tt->
 lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)->
 fusion_environment_bounded bound parent->
 forallb pure_prefix_instruction(fusion_member_setup(fusion_phase_first phase))=true->
 forallb pure_prefix_instruction(fusion_member_setup(fusion_phase_second phase))=true->
 completed_instruction_chain first_fuel iw cfg context(fusion_member_setup(fusion_phase_first phase))parent first_memory first_local first_memory->
 completed_instruction_chain second_fuel iw cfg context(fusion_member_setup(fusion_phase_second phase))parent second_memory second_local second_memory->
 structured_identity_bound_check bound(fold_right RegionDo(RegionEnd YieldExit(fusion_member_capture_ids(fusion_phase_first phase)))
 (fusion_member_setup(fusion_phase_first phase)))=true->
 structured_identity_bound_check bound(fold_right RegionDo(RegionEnd YieldExit(fusion_member_capture_ids(fusion_phase_second phase)))
 (fusion_member_setup(fusion_phase_second phase)))=true->
 (fusion_phase_truth phase<bound)%nat->
 Forall(fun id=>(bound<=id)%nat)(fusion_ids_first_exports ids)->
 Forall(fun id=>(bound<=id)%nat)(fusion_ids_second_exports ids)->
 result_ids_disjointb(fusion_ids_first_exports ids)[fusion_ids_truth ids]=true->
 result_ids_disjointb(fusion_ids_second_exports ids)(fusion_ids_truth ids::fusion_ids_first_exports ids)=true->
 identities_below(fusion_ids_guard_base ids)(runtime_prefix_result_ids(fusion_setup_head bound phase))->
 (bound<=fusion_ids_guard_base ids)%nat->(fusion_ids_truth ids<fusion_ids_guard_base ids)%nat->
 Forall(fun pair=>(fst pair<fusion_ids_guard_base ids/\snd pair<fusion_ids_guard_base ids)%nat)(fusion_phase_control_pairs bound phase)->
 identities_below bound(fusion_member_controls(fusion_phase_first phase))->
 identities_below bound(fusion_member_controls(fusion_phase_second phase))->
 Forall(fusion_canonical_control iw first_local)(fusion_member_controls(fusion_phase_first phase))->
 Forall(fusion_canonical_control iw second_local)(fusion_member_controls(fusion_phase_second phase))->
 Forall(fun id=>(bound<=id)%nat)(runtime_prefix_result_ids(fusion_phase_setup bound phase))->
 Forall(fun id=>(bound<=id)%nat)(fusion_reserved_ids bound phase)->
 result_ids_disjointb(fusion_reserved_ids bound phase)(runtime_prefix_result_ids(fusion_phase_setup bound phase))=true->
 exists fuel prepared first_static second_static selected,
 completed_instruction_chain fuel iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory/\
 bind_runtime_values parent(fusion_member_capture_ids(fusion_phase_first phase))first_static=Returned first_local/\
 bind_runtime_values parent(fusion_member_capture_ids(fusion_phase_second phase))second_static=Returned second_local/\
 runtime_arguments_check iw(fusion_member_capture_types(fusion_phase_first phase))first_static=true/\
 runtime_arguments_check iw(fusion_member_capture_types(fusion_phase_second phase))second_static=true/\
 lookup_bindings prepared(fusion_ids_first_exports ids)=Returned first_static/\
 lookup_bindings prepared(fusion_ids_second_exports ids)=Returned second_static/\
 environments_agree_below bound parent prepared/\
 (forall id,In id(fusion_reserved_ids bound phase)->prepared id=None)/\
 lookup_scalar prepared(fusion_ids_truth ids)=Returned(Bits(Integer W1)1%Z)/\
 lookup_scalar prepared(snd(fusion_phase_guard bound phase))=Returned(guard_boolean_bits selected).
Proof.
 intros bound phase first_fuel second_fuel iw cfg context parent first_memory second_memory memory first_local second_local ids
 Context Truth Bounded FirstPure SecondPure FirstSetup SecondSetup FirstBound SecondBound OldTruth FirstAbove SecondAbove
 FirstSeparate SecondSeparate BeforeGuard GuardAbove GuardSeed GuardBounds FirstControlBounds SecondControlBounds
 FirstControls SecondControls SetupAbove ReservedAbove ReservedSeparate.
 destruct(fusion_export_lengths bound phase)as[FirstLength SecondLength];fold ids in FirstLength,SecondLength.
 assert(FirstUnique:NoDup(fusion_ids_first_exports ids))by(unfold ids,fusion_phase_ids,allocate_fusion_program_ids;apply seq_NoDup).
 assert(SecondUnique:NoDup(fusion_ids_second_exports ids))by(unfold ids,fusion_phase_ids,allocate_fusion_program_ids;apply seq_NoDup).
 assert(FirstIdsLength:length(fusion_member_capture_ids(fusion_phase_first phase))=length(fusion_ids_first_exports ids)).
 { rewrite FirstLength;unfold fusion_member_capture_ids;apply length_map. }
 assert(SecondIdsLength:length(fusion_member_capture_ids(fusion_phase_second phase))=length(fusion_ids_second_exports ids)).
 { rewrite SecondLength;unfold fusion_member_capture_ids;apply length_map. }
 destruct(fusion_truth_completed iw cfg context(fusion_ids_truth ids)parent memory Context(Bounded _ ltac:(unfold ids,fusion_phase_ids,allocate_fusion_program_ids;reflexivity)))
 as[seed[Seed SeedTruth]].
 assert(SeedChain:completed_instruction_chain 0 iw cfg context[fusion_source_truth(fusion_ids_truth ids)]parent memory seed memory).
 { econstructor;[exact Seed|constructor]. }
 assert(SeedAgree:environments_agree_below bound parent seed).
 { eapply fusion_chain_below;[exact Context|exact SeedChain|];cbn[runtime_prefix_result_ids instruction_result_ids];
   constructor;[unfold ids,fusion_phase_ids,allocate_fusion_program_ids;reflexivity|constructor]. }
 assert(SeedOld:lookup_scalar seed(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)).
 { rewrite<-(bounded_lookup_scalar _ _ _ _ SeedAgree OldTruth);exact Truth. }
 assert(FirstFresh:forall id,In id(fusion_ids_first_exports ids)->seed id=None).
 { eapply fusion_chain_fresh;[exact Context|exact SeedChain|exact Bounded|exact FirstAbove|exact FirstSeparate]. }
 assert(FirstHere:completed_instruction_chain first_fuel iw cfg context(fusion_member_setup(fusion_phase_first phase))parent memory first_local memory).
 { eapply fusion_pure_chain_memory_transport;[exact FirstPure|exact FirstSetup]. }
 destruct(fusion_setup_export_from_source bound(fusion_phase_truth phase)(fusion_phase_first phase)(fusion_ids_first_exports ids)
 first_fuel iw cfg context parent seed memory first_local Context FirstPure FirstHere FirstBound SeedAgree SeedOld
 FirstUnique FirstAbove FirstFresh FirstLength)
 as[first_static[first_export[FirstBind[FirstTyped[FirstExport[FirstExportBind[FirstLookup FirstAgree]]]]]]].
 set(first_budget:=S first_fuel+length(fusion_member_setup(fusion_phase_first phase))).
 assert(FirstChain:completed_instruction_chain first_budget iw cfg context
 [fusion_source_truth(fusion_ids_truth ids);fusion_setup_export(fusion_phase_truth phase)(fusion_phase_first phase)(fusion_ids_first_exports ids)]
 parent memory first_export memory).
 { econstructor;[eapply instruction_complete_more_fuel with(first_fuel:=0);[lia| |exact Seed];
   unfold completed_region_runner_refinement;intros expected types body env state values final Run;eapply region_complete_more_fuel with(first_fuel:=0);[lia|exact Run]|];econstructor;[exact FirstExport|constructor]. }
 assert(SecondAgree:environments_agree_below bound parent first_export).
 { eapply environments_agree_below_trans;[exact SeedAgree|exact FirstAgree]. }
 assert(SecondOld:lookup_scalar first_export(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)).
 { rewrite<-(bounded_lookup_scalar _ _ _ _ SecondAgree OldTruth);exact Truth. }
 assert(SecondFresh:forall id,In id(fusion_ids_second_exports ids)->first_export id=None).
 { eapply fusion_chain_fresh;[exact Context|exact FirstChain|exact Bounded|exact SecondAbove|].
   cbn[runtime_prefix_result_ids flat_map instruction_result_ids fusion_source_truth fusion_setup_export];rewrite app_nil_r;exact SecondSeparate. }
 assert(SecondHere:completed_instruction_chain second_fuel iw cfg context(fusion_member_setup(fusion_phase_second phase))parent memory second_local memory).
 { eapply fusion_pure_chain_memory_transport;[exact SecondPure|exact SecondSetup]. }
 destruct(fusion_setup_export_from_source bound(fusion_phase_truth phase)(fusion_phase_second phase)(fusion_ids_second_exports ids)
 second_fuel iw cfg context parent first_export memory second_local Context SecondPure SecondHere SecondBound SecondAgree SecondOld
 SecondUnique SecondAbove SecondFresh SecondLength)
 as[second_static[exports[SecondBind[SecondTyped[SecondExport[SecondExportBind[SecondLookup ExportsAgree]]]]]]].
 set(second_budget:=S second_fuel+length(fusion_member_setup(fusion_phase_second phase))).
 set(budget:=Nat.max first_budget second_budget).
 assert(Exports:completed_instruction_chain budget iw cfg context(fusion_setup_head bound phase)parent memory exports memory).
 { unfold fusion_setup_head;change(completed_instruction_chain budget iw cfg context
 ([fusion_source_truth(fusion_ids_truth ids);fusion_setup_export(fusion_phase_truth phase)(fusion_phase_first phase)(fusion_ids_first_exports ids)]++
 [fusion_setup_export(fusion_phase_truth phase)(fusion_phase_second phase)(fusion_ids_second_exports ids)])parent memory exports memory).
 eapply completed_instruction_chain_append;[eapply completed_instruction_chain_more_fuel;[exact FirstChain|unfold budget;lia]|].
 econstructor;[eapply instruction_complete_more_fuel with(first_fuel:=second_budget);[unfold budget;lia| |exact SecondExport];
 unfold completed_region_runner_refinement;intros expected types body env state values final Run;eapply region_complete_more_fuel with(first_fuel:=second_budget);[unfold budget;lia|exact Run]|constructor]. }
 assert(ParentAgree:environments_agree_below bound parent exports).
 { eapply environments_agree_below_trans;[exact SecondAgree|exact ExportsAgree]. }
 assert(ExportsFirst:lookup_bindings exports(fusion_ids_first_exports ids)=Returned first_static).
 { eapply runtime_lookup_existing_frame;[eapply bind_runtime_values_preserves_existing;exact SecondExportBind|exact FirstLookup]. }
 assert(GuardFresh:fusion_environment_bounded(fusion_ids_guard_base ids)exports).
 { eapply fusion_chain_bounded;[exact Context|exact Exports|exact Bounded|exact GuardAbove|exact BeforeGuard]. }
 assert(ExportsTruth:lookup_scalar exports(fusion_ids_truth ids)=Returned(Bits(Integer W1)1%Z)).
 { unfold lookup_scalar in SeedTruth|-*;destruct(seed(fusion_ids_truth ids))as[value|]eqn:Known;[|discriminate].
   assert(Keep:existing_bindings_preserved seed exports).
   { intros id value' Binding;eapply bind_runtime_values_preserves_existing;[exact SecondExportBind|];
     eapply bind_runtime_values_preserves_existing;[exact FirstExportBind|exact Binding]. }
   rewrite(Keep _ _ Known);exact SeedTruth. }
 assert(GuardControls:guard_control_values iw exports(fusion_phase_control_pairs bound phase)).
 { unfold fusion_phase_control_pairs;fold ids;apply fusion_guard_values_from_controls.
   - unfold fusion_exported_ids,fusion_member_controls;rewrite !length_map;reflexivity.
   - eapply fusion_exported_canonical_controls;[exact FirstIdsLength|exact FirstBind|exact ExportsFirst|exact ParentAgree|exact FirstControlBounds|exact FirstControls].
   - eapply fusion_exported_canonical_controls;[exact SecondIdsLength|exact SecondBind|exact SecondLookup|exact ParentAgree|exact SecondControlBounds|exact SecondControls]. }
 assert(GuardKnown:exports(fusion_ids_truth ids)=Some(ScalarBinding(guard_boolean_bits true))).
 { unfold lookup_scalar in ExportsTruth;destruct(exports(fusion_ids_truth ids))as[value|]eqn:Known;[|discriminate];
 destruct value;try discriminate;injection ExportsTruth as Equal;subst;reflexivity. }
 destruct(generated_index_guard_total(fusion_phase_control_pairs bound phase)(fusion_ids_truth ids)(fusion_ids_guard_base ids)iw context exports true
 Context GuardSeed GuardKnown GuardFresh GuardBounds GuardControls(fst(fusion_phase_guard bound phase))(snd(fusion_phase_guard bound phase))
 ltac:(unfold fusion_phase_guard;destruct(index_control_guard_program _ _ _);reflexivity))as[prepared[Guard GuardResult]].
 assert(Whole:completed_instruction_chain budget iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory).
 { unfold fusion_phase_setup;change(completed_instruction_chain budget iw cfg context
 (fusion_setup_head bound phase++fst(fusion_phase_guard bound phase))parent memory prepared memory).
 eapply completed_instruction_chain_append;[exact Exports|eapply fusion_pure_completed_chain;
 [unfold fusion_phase_guard;apply fusion_guard_pure|exact Guard]]. }
 assert(Keep:existing_bindings_preserved exports prepared)by(eapply pure_prefix_preserves_existing;exact Guard).
 exists budget,prepared,first_static,second_static,(forallb(guard_pair_matches exports)(fusion_phase_control_pairs bound phase));
 split;[exact Whole|];split;[exact FirstBind|];split;[exact SecondBind|];split;[exact FirstTyped|];split;[exact SecondTyped|];split.
 - eapply runtime_lookup_existing_frame;[exact Keep|exact ExportsFirst].
 - split;[eapply runtime_lookup_existing_frame;[exact Keep|exact SecondLookup]|];split.
   + eapply fusion_chain_below;[exact Context|exact Whole|exact SetupAbove].
   + split;[eapply fusion_chain_fresh;[exact Context|exact Whole|exact Bounded|exact ReservedAbove|exact ReservedSeparate]|];split.
     * unfold lookup_scalar in ExportsTruth|-*;destruct(exports(fusion_ids_truth ids))as[value|]eqn:Known;[|discriminate];rewrite(Keep _ _ Known);exact ExportsTruth.
     * cbn[andb]in GuardResult;exact GuardResult.
Qed.
