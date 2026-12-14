(** * Actual scalar access events survive lane renaming and index aliases.
    View descriptors, stored values, and computed indices stay exact.
    Transport does not add an atomic memory event. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence vector.VectorScalarRenaming vector.VectorIndexAliases.
Import ListNotations.

Theorem vector_alias_thread_access : forall pairs iw cfg context instruction env memory
    expected types following continuation,
  vector_index_alias_agreement pairs env ->
  thread_access iw cfg context
    (ThreadRunning expected types (RegionDo (vector_alias_memory_instruction pairs instruction) following) env continuation) memory=
  thread_access iw cfg context
    (ThreadRunning expected types (RegionDo instruction following) env continuation) memory.
Proof.
  intros pairs iw cfg context instruction env memory expected types following continuation H;
    destruct instruction;try reflexivity;
    cbn [vector_alias_memory_instruction thread_access];rewrite (vector_index_alias_lookup indices pairs env H);reflexivity.
Qed.

Theorem vector_renamed_thread_access : forall bound rename iw cfg context instruction renamed first second memory
    expected types following continuation,
  vector_renamed_environment bound rename first second -> bounded_elementwise_instruction bound instruction ->
  vector_rename_instruction rename instruction=Some renamed ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo renamed following) second continuation) memory=
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) first continuation) memory.
Proof.
  intros bound rename iw cfg context instruction renamed first second memory expected types following continuation
    Hagree [ids [Eids Hids]] Erename.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;injection Eids as <-;
    cbn [vector_rename_instruction] in Erename;inversion Erename;subst renamed;try reflexivity.
  - inversion Hids as [|head tail Hresult Htail];subst;inversion Htail as [|head tail Hview Hindices];subst.
    cbn [thread_access].
    change (lookup_runtime_view second (rename view)) with (lookup_runtime_view (fun id=>second (rename id)) view).
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hview),vector_lookup_scalars_renamed,
      <-(bounded_lookup_scalars _ _ _ _ Hagree Hindices);reflexivity.
  - inversion Hids as [|head tail Hview Htail];subst;inversion Htail as [|head tail Hvalue Hindices];subst.
    cbn [thread_access].
    change (lookup_runtime_view second (rename view)) with (lookup_runtime_view (fun id=>second (rename id)) view).
    change (lookup_binding second (rename value)) with (lookup_binding (fun id=>second (rename id)) value).
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hview),<-(bounded_lookup_binding _ _ _ _ Hagree Hvalue),
      vector_lookup_scalars_renamed,<-(bounded_lookup_scalars _ _ _ _ Hagree Hindices);reflexivity.
Qed.

Theorem vector_expanded_thread_access : forall pairs bound rename iw cfg context instruction renamed first second memory
    expected types following continuation,
  vector_index_alias_agreement pairs second ->
  vector_renamed_environment bound rename first second -> bounded_elementwise_instruction bound instruction ->
  vector_rename_instruction rename instruction=Some renamed ->
  thread_access iw cfg context
    (ThreadRunning expected types (RegionDo (vector_alias_memory_instruction pairs renamed) following) second continuation) memory=
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) first continuation) memory.
Proof.
  intros;rewrite vector_alias_thread_access by assumption;eapply vector_renamed_thread_access;eassumption.
Qed.
