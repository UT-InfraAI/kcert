(** * Scalar lane projections and memory-index aliases.
    One lane can use a shared environment without changing another lane.
    Equal computed index values preserve actual scalar memory operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding
  StructuredIR RuntimeMemory StaticStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence vector.VectorScalarRenaming.
Import ListNotations.

Theorem vector_lane_result_disjoint : forall bound fresh current other local_ids result id,
  (bound<=fresh)%nat -> (result<bound)%nat -> (id<bound)%nat ->
  In result local_ids -> current<>other ->
  vector_lane_rename bound fresh other local_ids id<>
    vector_lane_rename bound fresh current local_ids result.
Proof.
  intros bound fresh current other local_ids result id Hfresh Hresult Hid Hlocal Hlanes.
  destruct (in_dec Nat.eq_dec id local_ids) as [Hin|Hout].
  - apply vector_lane_names_disjoint;assumption || congruence.
  - rewrite vector_lane_rename_free by exact Hout.
    pose proof (vector_lane_name_above_source bound fresh current local_ids result Hfresh Hlocal);lia.
Qed.

Theorem vector_lane_binding_preserves_other : forall bound fresh current other local_ids result value
    source before after,
  (bound<=fresh)%nat -> (result<bound)%nat -> In result local_ids -> current<>other ->
  vector_renamed_environment bound (vector_lane_rename bound fresh other local_ids) source before ->
  bind_fresh before (vector_lane_rename bound fresh current local_ids result) value=Returned after ->
  vector_renamed_environment bound (vector_lane_rename bound fresh other local_ids) source after.
Proof.
  intros bound fresh current other local_ids result value source before after Hfresh Hresult Hlocal Hlanes Hagree E id Hid.
  rewrite (bind_fresh_frame _ _ _ _ _ E).
  - apply Hagree;exact Hid.
  - eapply vector_lane_result_disjoint;eassumption.
Qed.

Theorem vector_primitive_execution_scope : forall iw cfg context fuel run instruction before memory after final id,
  (exists ids,elementwise_instruction_ids instruction=Some ids) ->
  eval_instruction_in_context iw cfg context fuel run instruction before memory=Returned (after,final) ->
  ~In id (instruction_result_ids instruction) -> after id=before id.
Proof.
  intros iw cfg context fuel run instruction before memory after final id [ids Eids] E Houtside.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate.
  all:cbn [instruction_result_ids] in Houtside.
  all:unfold eval_instruction_in_context in E.
  all:destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  all:repeat match type of E with
    | context[bind_execution ?outcome ?callback]=>
      let payload:=fresh "payload" in let reason:=fresh "reason" in let equation:=fresh "Estep" in
      destruct outcome as [payload|reason| |reason|reason] eqn:equation;cbn [bind_execution] in E;try discriminate
    end.
  all:inversion E;subst after final.
  all:try reflexivity.
  all:eapply bind_fresh_frame;[eassumption|intros Heq;subst;apply Houtside;left;reflexivity].
Qed.

Theorem vector_primitive_preserves_other_projection : forall bound fresh current other local_ids source
    iw cfg context fuel run instruction before memory after final,
  (bound<=fresh)%nat -> current<>other ->
  bounded_elementwise_instruction bound instruction ->
  (forall result,In result (instruction_result_ids instruction) -> In result local_ids) ->
  vector_renamed_environment bound (vector_lane_rename bound fresh other local_ids) source before ->
  forall renamed,vector_rename_instruction (vector_lane_rename bound fresh current local_ids) instruction=Some renamed ->
  eval_instruction_in_context iw cfg context fuel run renamed before memory=Returned (after,final) ->
  vector_renamed_environment bound (vector_lane_rename bound fresh other local_ids) source after.
Proof.
  intros bound fresh current other local_ids source iw cfg context fuel run instruction before memory after final
    Hfresh Hlanes [ids [Eids Hids]] Hlocals Hagree renamed Erename E id Hid.
  assert (Houtside:~In (vector_lane_rename bound fresh other local_ids id) (instruction_result_ids renamed)).
  { destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;
      cbn [vector_rename_instruction] in Erename;inversion Erename;subst renamed;
      cbn [instruction_result_ids];try (intros H;contradiction).
    all:intros [Heq|H];[|contradiction].
    all:injection Eids as <-;inversion Hids;subst.
    all:apply (vector_lane_result_disjoint bound fresh current other local_ids result id Hfresh
      ltac:(eassumption) Hid ltac:(apply Hlocals;left;reflexivity) Hlanes);congruence. }
  rewrite (vector_primitive_execution_scope iw cfg context fuel run renamed before memory after final
    (vector_lane_rename bound fresh other local_ids id));[apply Hagree;exact Hid| |exact E|exact Houtside].
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;
    cbn [vector_rename_instruction] in Erename;inversion Erename;subst renamed;
    eexists;reflexivity.
Qed.

Definition vector_replace_memory_indices indices instruction := match instruction with
  | LoadInstruction result view _=>Some (LoadInstruction result view indices)
  | StoreInstruction view value _=>Some (StoreInstruction view value indices)
  | _=>None end.

Theorem vector_memory_index_alias_execution : forall iw cfg context fuel run before memory instruction original aliases replaced,
  (match instruction with LoadInstruction _ _ indices | StoreInstruction _ _ indices=>indices=original | _=>False end) ->
  vector_replace_memory_indices aliases instruction=Some replaced ->
  lookup_scalars before original=lookup_scalars before aliases ->
  eval_instruction_in_context iw cfg context fuel run instruction before memory=
    eval_instruction_in_context iw cfg context fuel run replaced before memory.
Proof.
  intros iw cfg context fuel run before memory instruction original aliases replaced Hindices Ereplace Evalues.
  destruct instruction;try contradiction;subst original;
    cbn [vector_replace_memory_indices] in Ereplace;inversion Ereplace;subst replaced;
    unfold eval_instruction_in_context;rewrite Evalues;reflexivity.
Qed.

Theorem vector_single_index_alias : forall before first second value,
  before first=Some (ScalarBinding value) -> before second=Some (ScalarBinding value) ->
  lookup_scalars before [first]=lookup_scalars before [second].
Proof. intros;cbn [lookup_scalars];rewrite H,H0;reflexivity. Qed.
