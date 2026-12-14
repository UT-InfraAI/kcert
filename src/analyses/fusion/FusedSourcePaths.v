(** Source completion gives complete member paths and finite layout facts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedSourceCompletion fusion.FusedPhaseProgram fusion.FusedProgramObserved base.BoundedEnvironment execution.BoundedStructured execution.StructuredInstructionChain fusion.FusedSetupFrames readonly.ReadonlyRegion prefix.InferredPrefixTrail scheduling.ScopedObservedPaths scheduling.WorkgroupScopedThread coalesce.CoalescedControlTransport scheduling.WorkgroupMemoryContext scheduling.ThreadFragmentContext readonly.ReadonlyFixedViews execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import fusion.FusedMemberObserved fusion.FusedMemberReplay.
Import ListNotations.
Lemma fusion_bounded_fold : forall instructions tail bound,
 bounded_structured_region bound(fold_right RegionDo tail instructions)->
 Forall(bounded_structured_instruction bound)instructions /\ bounded_structured_region bound tail.
Proof.
 induction instructions as[|head tail IH];intros last bound Bounds;[split;[constructor|exact Bounds]|].
 apply bounded_structured_do in Bounds as[Head Rest].
 destruct(IH _ _ Rest)as[Others End];split;[constructor;assumption|exact End].
Qed.
Lemma fusion_member_identity_bounds : forall bound truth member,
 bounded_structured_instruction bound(fusion_member_instruction truth member)->
 Forall(bounded_structured_instruction bound)(fusion_member_outer_setup member) /\
 Forall(bounded_structured_instruction bound)(fusion_member_inner_setup member) /\
 bounded_structured_instruction bound(fusion_member_loop member).
Proof.
 intros bound truth member Bounds.
 unfold fusion_member_instruction,private_void_scope,bounded_structured_instruction in Bounds.
 cbn[structured_instruction_identities]in Bounds.
 inversion Bounds as[|? ? Truth Rest];subst.
 apply Forall_app in Rest as[Body End].
 change(bounded_structured_region bound(fusion_member_outer_region truth member))in Body.
 unfold fusion_member_outer_region in Body.
 destruct(fusion_bounded_fold _ _ _ Body)as[Outer Inner].
 apply bounded_structured_do in Inner as[Scope Last].
 unfold private_void_scope,bounded_structured_instruction in Scope.
 cbn[structured_instruction_identities]in Scope.
 inversion Scope as[|? ? InnerTruth Rest];subst.
 apply Forall_app in Rest as[InnerBody Void].
 change(bounded_structured_region bound(fusion_member_inner_region member))in InnerBody.
 unfold fusion_member_inner_region in InnerBody.
 destruct(fusion_bounded_fold _ _ _ InnerBody)as[Setup Loop].
 apply bounded_structured_do in Loop as[For Suffix];auto.
Qed.
Lemma fusion_member_readonly_facts : forall bound member,
 fusion_member_checkb bound member=true->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])(fusion_member_outer_setup member))=true /\
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])(fusion_member_inner_setup member))=true /\
 readonly_instructionb(fusion_member_loop member)=true /\ fragment_void_rootb YieldExit(fusion_member_suffix member)=true.
Proof.
 intros bound member Check;unfold fusion_member_checkb in Check;repeat rewrite Bool.andb_true_iff in Check.
 repeat split.
 - apply fusion_readonly_fold;[apply fusion_pure_setup_readonly;tauto|reflexivity].
 - apply fusion_readonly_primitive_prefix;tauto.
 - unfold fusion_member_loop;cbn[readonly_instructionb];tauto.
 - tauto.
Qed.
Lemma fusion_fixed_views_chain : forall fuel iw cfg context instructions parent memory local final views first second,
 check_execution_context iw context=Returned tt->
 completed_instruction_chain fuel iw cfg context instructions parent memory local final->
 result_ids_disjointb views(runtime_prefix_result_ids instructions)=true->
 fixed_views_memory_agree views parent first second->fixed_views_memory_agree views local first second.
Proof.
 intros fuel iw cfg context instructions parent memory local final views first second Context Chain Separate Agree id binding view Member Known Layout.
 apply(Agree id binding view Member);[|exact Layout].
 rewrite<-(fusion_chain_outside _ _ _ _ _ _ _ _ _ Context Chain id
 (result_ids_disjointb_sound _ _ Separate id Member));exact Known.
Qed.
Lemma fusion_void_path_domains : forall bound iw cfg context body parent memory final events,
 workgroup_scoped_checkb bound(seq 0 bound)body=true->
 check_execution_context iw context=Returned tt->memory_nonprivate_domains memory->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[]body parent FinishThread)memory ThreadFinished final events->
 memory_nonprivate_domains final.
Proof.
 intros bound iw cfg context body parent memory final events Scoped Context Domains Path.
 assert(Related:workgroup_scoped_controls bound(seq 0 bound)
 (ThreadRunning YieldExit[]body parent FinishThread)(ThreadRunning YieldExit[]body parent FinishThread)).
 { constructor;[apply workgroup_scoped_check_sound;exact Scoped|intros id Member;reflexivity|constructor]. }
 destruct(scoped_observed_path_transport _ _ _ _ _ _ _ _ _ _ Path Context _ Domains Related)as[after[Run[Finished Safe]]];exact Safe.
Qed.
