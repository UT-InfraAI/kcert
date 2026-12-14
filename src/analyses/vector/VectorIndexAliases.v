(** * Computed macro indices preserve complete scalar memory execution.
    Alias identifiers can differ from the original lane induction identifiers.
    Equal runtime values and fresh results retain the complete byte effects. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence vector.VectorLaneProjection.
Import ListNotations.

Definition vector_index_alias pairs id :=
  match find (fun entry=>Nat.eqb id (fst entry)) pairs with Some entry=>snd entry | None=>id end.
Definition vector_index_alias_agreement pairs (environment:runtime_environment) :=
  forall original alias,In (original,alias) pairs -> environment original=environment alias.
Definition vector_index_alias_ids (pairs:list (nat*nat)) := flat_map (fun pair=>[fst pair;snd pair]) pairs.

Theorem vector_index_alias_binding : forall pairs environment id,
  vector_index_alias_agreement pairs environment -> environment (vector_index_alias pairs id)=environment id.
Proof.
  intros pairs environment id H;unfold vector_index_alias.
  destruct (find (fun pair=>Nat.eqb id (fst pair)) pairs) as [[original alias]|] eqn:E;[|reflexivity].
  apply find_some in E as [Hin Heq];cbn in Heq;apply Nat.eqb_eq in Heq;subst original;symmetry;apply H;exact Hin.
Qed.

Theorem vector_index_alias_lookup : forall ids pairs environment,
  vector_index_alias_agreement pairs environment ->
  lookup_scalars environment (map (vector_index_alias pairs) ids)=lookup_scalars environment ids.
Proof.
  induction ids as [|id rest IH];intros pairs environment H;cbn [map lookup_scalars];[reflexivity|].
  rewrite (vector_index_alias_binding pairs environment id H),(IH pairs environment H);reflexivity.
Qed.

Definition vector_alias_memory_instruction pairs instruction := match instruction with
  | LoadInstruction result view indices=>LoadInstruction result view (map (vector_index_alias pairs) indices)
  | StoreInstruction view value indices=>StoreInstruction view value (map (vector_index_alias pairs) indices)
  | _=>instruction end.
Fixpoint vector_alias_memory_region pairs body := match body with
  | RegionEnd kind ids=>RegionEnd kind ids
  | RegionDo instruction following=>RegionDo (vector_alias_memory_instruction pairs instruction)
      (vector_alias_memory_region pairs following) end.

Theorem vector_alias_memory_instruction_execution : forall pairs iw cfg context fuel run instruction environment memory,
  vector_index_alias_agreement pairs environment ->
  eval_instruction_in_context iw cfg context fuel run (vector_alias_memory_instruction pairs instruction) environment memory=
    eval_instruction_in_context iw cfg context fuel run instruction environment memory.
Proof.
  intros pairs iw cfg context fuel run instruction environment memory H.
  destruct instruction;try reflexivity;
    cbn [vector_alias_memory_instruction];unfold eval_instruction_in_context;
    rewrite (vector_index_alias_lookup indices pairs environment H);reflexivity.
Qed.

Theorem vector_index_alias_preserved : forall pairs iw cfg context fuel run instruction environment memory after final,
  (exists ids,elementwise_instruction_ids instruction=Some ids) ->
  (forall result,In result (instruction_result_ids instruction) -> ~In result (vector_index_alias_ids pairs)) ->
  vector_index_alias_agreement pairs environment ->
  eval_instruction_in_context iw cfg context fuel run instruction environment memory=Returned (after,final) ->
  vector_index_alias_agreement pairs after.
Proof.
  intros pairs iw cfg context fuel run instruction environment memory after final Hsupported Hfresh Hagree E original alias Hin.
  assert (Horiginal:~In original (instruction_result_ids instruction)).
  { intros Hresult;apply (Hfresh original Hresult);unfold vector_index_alias_ids;apply in_flat_map.
    exists (original,alias);split;[exact Hin|left;reflexivity]. }
  assert (Halias:~In alias (instruction_result_ids instruction)).
  { intros Hresult;apply (Hfresh alias Hresult);unfold vector_index_alias_ids;apply in_flat_map.
    exists (original,alias);split;[exact Hin|right;left;reflexivity]. }
  rewrite (vector_primitive_execution_scope _ _ _ _ _ _ _ _ _ _ original Hsupported E Horiginal),
    (vector_primitive_execution_scope _ _ _ _ _ _ _ _ _ _ alias Hsupported E Halias);apply Hagree;exact Hin.
Qed.

Fixpoint vector_alias_region_fresh pairs body := match body with
  | RegionEnd YieldExit []=>True
  | RegionDo instruction following=>
      (exists ids,elementwise_instruction_ids instruction=Some ids) /\
      (forall result,In result (instruction_result_ids instruction) -> ~In result (vector_index_alias_ids pairs)) /\
      vector_alias_region_fresh pairs following
  | _=>False end.

Theorem vector_alias_memory_region_execution : forall fuel pairs iw cfg context body environment memory values final,
  vector_alias_region_fresh pairs body -> vector_index_alias_agreement pairs environment ->
  eval_region_in_context fuel iw cfg context YieldExit [] body environment memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg context YieldExit [] (vector_alias_memory_region pairs body) environment memory=
    Returned (values,final).
Proof.
  induction fuel as [|fuel IH];intros pairs iw cfg context body environment memory values final Hfresh Hagree E.
  - cbn [eval_region_in_context] in E|-*.
    destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in E;discriminate.
  - destruct body as [kind ids|instruction following].
    + exact E.
    + cbn [vector_alias_region_fresh] in Hfresh;destruct Hfresh as [Hsupported [Hresults Htail]].
      cbn [vector_alias_memory_region eval_region_in_context] in E|-*.
      destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Econtext;cbn [bind_execution] in E|-*;try discriminate.
      rewrite (vector_alias_memory_instruction_execution pairs iw cfg context fuel
        (eval_region_in_context fuel iw cfg context) instruction environment memory Hagree).
      destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
        instruction environment memory) as [[after middle]|r| |r|r] eqn:Estep;cbn [bind_execution] in E|-*;try discriminate.
      eapply IH;[exact Htail|eapply vector_index_alias_preserved;eassumption|exact E].
Qed.
