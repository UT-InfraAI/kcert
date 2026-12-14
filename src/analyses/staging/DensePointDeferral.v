(** * Deferred source points use their actual A/B reads and retained C stores.
    The shared relation observes the caller's original readonly views. Each
    captured point environment preserves those original pointer bindings. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints readonly.ReadonlySetup readonly.ReadonlyFixedViews
 staging.DenseOutputSource staging.DensePointEvaluation staging.DensePointPublication staging.DeferredMemberStores.
Import ListNotations.
Definition source_point_member fuel iw cfg context reduction environment:deferred_member:=
 {|deferred_read:=dense_point_read fuel iw cfg context reduction environment;
 deferred_store:=dense_point_store fuel iw cfg context reduction environment|}.
Definition readonly_point_agreement views parent first second:=fixed_views_memory_agree views parent second first.
Theorem source_point_read_replays_actual_inputs : forall fuel views iw cfg context reduction parent environment,
 existing_bindings_preserved parent environment->
 (forall id,In id views->exists binding,parent id=Some binding)->
 fixed_views_instructionb views(dense_source_dot_instruction reduction)=true->
 deferred_member_read_replay(readonly_point_agreement views parent)(source_point_member fuel iw cfg context reduction environment).
Proof.
 intros fuel views iw cfg context reduction parent environment Frame Known Readonly first second value Agree Read.
 eapply actual_dense_point_read_replay;[exact Readonly| |exact Read].
 intros id binding layout Member Local Layout.
 destruct(Known id Member)as[original Root].
 rewrite(Frame _ _ Root)in Local;injection Local as <-.
 eapply Agree;[exact Member|exact Root|exact Layout].
Qed.
Theorem source_point_store_preserves_actual_inputs : forall fuel views iw cfg context reduction parent environment stored,
 check_execution_context iw context=Returned tt->
 existing_bindings_preserved parent environment->
 forallb readonly_setup_instructionb(dense_store_prefix(dense_inner_store reduction))=true->
 lookup_runtime_view parent(dense_store_view(dense_inner_store reduction))=Returned stored->
 fixed_views_store_separateb views parent stored=true->
 deferred_member_store_frame(readonly_point_agreement views parent)(source_point_member fuel iw cfg context reduction environment).
Proof.
 intros fuel views iw cfg context reduction parent environment stored Context Frame Prefix Stored Separate value memory written Execute.
 pose proof(actual_dense_point_store_frame views fuel iw cfg context reduction environment value memory written stored Context Prefix
  (existing_lookup_runtime_view _ _ _ _ Frame Stored)(fixed_view_store_separation_preserved _ _ _ _ Frame Separate)Execute)as Preserved.
 intros id binding layout Member Root Layout;eapply Preserved;[exact Member|apply Frame;exact Root|exact Layout].
Qed.
Theorem actual_source_point_sequence_defers_publication : forall environments fuel views iw cfg context reduction parent stored memory final,
 check_execution_context iw context=Returned tt->
 Forall(existing_bindings_preserved parent)environments->
 (forall id,In id views->exists binding,parent id=Some binding)->
 fixed_views_instructionb views(dense_source_dot_instruction reduction)=true->
 forallb readonly_setup_instructionb(dense_store_prefix(dense_inner_store reduction))=true->
 lookup_runtime_view parent(dense_store_view(dense_inner_store reduction))=Returned stored->
 fixed_views_store_separateb views parent stored=true->
 source_member_sequence(map(source_point_member fuel iw cfg context reduction)environments)memory=Returned final->
 exists values,
 read_member_values(map(source_point_member fuel iw cfg context reduction)environments)memory=Returned values/\
 store_member_values(map(source_point_member fuel iw cfg context reduction)environments)values memory=Returned final.
Proof.
 intros environments fuel views iw cfg context reduction parent stored memory final Context Frames Known Readonly Prefix Stored Separate Source.
 eapply successful_source_members_defer_stores with(agrees:=readonly_point_agreement views parent);[| |exact Source].
 - clear Source;induction Frames;[constructor|].
   cbn[map];constructor;[eapply source_point_read_replays_actual_inputs;try eassumption|exact IHFrames].
 - clear Source;induction Frames;[constructor|].
   cbn[map];constructor;[eapply source_point_store_preserves_actual_inputs;try eassumption|exact IHFrames].
Qed.
