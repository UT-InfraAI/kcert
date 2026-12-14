(** The original owned initializer supplies both the deferred writer pool and
    its source-parent boundary for each actual physical participant. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep KernelArguments StaticAttributions Interleaving Barrier.
From Kcert.Analyses Require Import prefix.PurePrefix execution.StructuredControlFrame execution.IterationControl correspondence.OwnedScratchConstruction correspondence.OwnedOriginalEntryAgreement admission.MappedCollectiveAdmission.
From Kcert.Domains.halfdot Require Import DeferredIndexWriterControl DeferredIndexWriterPool.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanInitialContext.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup.
Import ListNotations.
Theorem attributed_owned_origin_has_parameters:forall parameters values arguments declarations instances physical first,
 NoDup(map fst parameters)->attach_arguments parameters values=Returned arguments->
 bind_attributions(argument_environment arguments)declarations instances(physical_access_context physical)=Returned first->
 parameter_environment parameters values(owned_boolean_origin arguments declarations instances physical).
Proof.
 intros parameters values arguments declarations instances physical first Unique Attached Bound.
 rewrite(actual_owned_boolean_origin _ _ _ _ _ Bound).
 eapply parameter_environment_preserved;
 [intros id value Present;eapply bind_attributions_keeps_existing;eassumption|eapply attached_parameter_environment;eassumption].
Qed.
Theorem actual_owned_deferred_writer_contexts:forall settings declarations caller(realization:owned_scratch_realization settings declarations caller)
 capabilities source parameters values arguments initial setup following source_root row row_setup column dot extra index left right pitch
 (checked:checked_owned_parallel_writer_setup declarations parameters setup following source_root row row_setup column dot extra index left right pitch),
 NoDup(map fst parameters)->attach_arguments parameters values=Returned arguments->
 initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial->
 let origin:=owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)in
 Forall(fun thread=>
 check_bound_launch_context(settings_limits settings)(settings_shape settings)(thread_context(collective_thread thread))=Returned tt /\
 deferred_writer_boundary_for settings setup following origin index left right pitch(fold_right RegionDo following extra)(thread_context(collective_thread thread)) /\
 parameter_environment parameters values(origin(thread_context(collective_thread thread))))(collective_threads initial).
Proof.
 intros settings declarations caller realization capabilities source parameters values arguments initial setup following source_root row row_setup column dot extra index left right pitch checked
 Unique Attached Initialized origin.
 apply Forall_forall;intros thread Member.
 destruct(actual_owned_member_context_and_binding _ _ _ _ _ _ _ _ _ _ _ Attached Initialized Member)as[participant[Thread[Owner[Bound Binding]]]].
 subst thread;cbn[start_collective start_thread collective_thread thread_context];split;[exact Bound|];split.
 - intros env History.
   eapply(owned_writer_setup_actual_boundary declarations parameters setup following source_root row row_setup column dot extra index left right pitch checked
   (launch_index_width(settings_limits settings))(settings_memory settings)(settings_limits settings)(participant_context participant)values arguments
   (realized_owned_instances _ _ _ realization)(origin(participant_context participant))env(collective_memory initial));
   [exact Attached| |exact(bound_context_execution _ _ _ Bound)|exact History].
   unfold origin;rewrite(actual_owned_boolean_origin _ _ _ _ _ Binding);exact Binding.
 - unfold origin;eapply attributed_owned_origin_has_parameters;eassumption.
Qed.
Theorem actual_owned_deferred_writer_pool:forall settings declarations caller(realization:owned_scratch_realization settings declarations caller)
 capabilities source parameters values arguments initial setup following source_root row row_setup column dot extra index left right pitch
 (checked:checked_owned_parallel_writer_setup declarations parameters setup following source_root row row_setup column dot extra index left right pitch),
 source=fold_right RegionDo following setup->attach_arguments parameters values=Returned arguments->
 initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial->
 deferred_writer_pool settings setup following(owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization))index left right pitch
 (fold_right RegionDo following extra)initial.
Proof.
 intros settings declarations caller realization capabilities source parameters values arguments initial setup following source_root row row_setup column dot extra index left right pitch checked
 Syntax Attached Initialized.
 apply Forall_forall;intros thread Member.
 destruct(actual_owned_member_context_and_binding _ _ _ _ _ _ _ _ _ _ _ Attached Initialized Member)as[participant[Thread[Owner[Bound Binding]]]].
 subst thread;cbn[start_collective start_thread collective_thread thread_context thread_state seed_context seed_body seed_environment].
 unfold deferred_writer_for;rewrite(actual_owned_boolean_origin _ _ _ _ _ Binding),Syntax.
 eapply deferred_index_writer_initial;exact(owned_writer_setup_pure _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked).
Qed.
