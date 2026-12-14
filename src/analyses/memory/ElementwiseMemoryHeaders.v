(** * Existing elementwise execution preserves allocation headers.
    Scalar computation and loads retain the same memory.
    Typed stores change cells without changing allocation metadata.
    Existing runtime loops compose these effects over their actual outcomes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence MemoryTotality AddressBinding.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence collective.IterationCollective.
Import ListNotations.
Open Scope Z_scope.

Lemma memory_headers_equal_trans : forall first middle final,
  memory_headers_equal first middle -> memory_headers_equal middle final -> memory_headers_equal first final.
Proof.
  intros first middle final Hfirst Hfinal id;rewrite (Hfirst id);apply Hfinal.
Qed.

Theorem runtime_store_headers : forall iw cfg context memory source args value final,
  eval_runtime_memref_store iw cfg context memory source args value=Returned final ->
  memory_headers_equal memory final.
Proof.
  intros iw cfg context memory source args value final E;rewrite runtime_store_erasure_equation in E.
  destruct (runtime_view_check source);[|discriminate].
  destruct (runtime_view_layout source) as [view|];[|discriminate].
  destruct (runtime_store_value source value) as [container|r| |r|r];cbn [bind_execution] in E;try discriminate.
  apply initialized_extension_headers_equal;eapply memref_store_initialized_extension;exact E.
Qed.

Theorem bounded_elementwise_instruction_headers : forall bound iw cfg context fuel run instruction before memory after final,
  check_execution_context iw context=Returned tt -> bounded_elementwise_instruction bound instruction ->
  eval_instruction_in_context iw cfg context fuel run instruction before memory=Returned (after,final) ->
  memory_headers_equal memory final.
Proof.
  intros bound iw cfg context fuel run instruction before memory after final Hcontext [ids [Eids Hids]] E.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate.
  all:unfold eval_instruction_in_context in E;rewrite Hcontext in E;cbn [bind_execution] in E.
  - destruct (lookup_scalars before operands) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E;try discriminate.
    destruct (eval_scalar iw operation args) as [value|r| |r|r] eqn:Evalue;cbn [bind_execution] in E;try discriminate.
    destruct (bind_fresh before result (ScalarBinding value)) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst;intros id;reflexivity.
  - destruct (lookup_runtime_view before view) as [source|r| |r|r] eqn:Eview;cbn [bind_execution] in E;try discriminate.
    destruct (lookup_scalars before indices) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E;try discriminate.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) memory source args) as [value|r| |r|r] eqn:Evalue;
      cbn [bind_execution] in E;try discriminate.
    destruct (bind_fresh before result value) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst;intros id;reflexivity.
  - destruct (lookup_runtime_view before view) as [source|r| |r|r] eqn:Eview;cbn [bind_execution] in E;try discriminate.
    destruct (lookup_binding before value) as [binding|r| |r|r] eqn:Evalue;cbn [bind_execution] in E;try discriminate.
    destruct (lookup_scalars before indices) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E;try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) memory source args binding) as [written|r| |r|r]
      eqn:Estore;cbn [bind_execution] in E;try discriminate.
    inversion E;subst;apply runtime_store_headers in Estore;exact Estore.
  - destruct (lookup_bindings before operands) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E;try discriminate.
    destruct (eval_floating_in _ iw operation args) as [value|r| |r|r] eqn:Evalue;cbn [bind_execution] in E;try discriminate.
    destruct (bind_fresh before result value) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst;intros id;reflexivity.
Qed.

Theorem bounded_elementwise_region_headers : forall fuel bound iw cfg context body before memory final,
  check_execution_context iw context=Returned tt -> bounded_elementwise_region bound body ->
  eval_region_in_context fuel iw cfg context YieldExit [] body before memory=Returned ([],final) ->
  memory_headers_equal memory final.
Proof.
  induction fuel as [|fuel IH];intros bound iw cfg context body before memory final Hcontext Hbody E;
    cbn [eval_region_in_context] in E;rewrite Hcontext in E;cbn [bind_execution] in E;[discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct kind,ids;cbn in Hbody;try contradiction;cbn in E;inversion E;subst;intros id;reflexivity.
  - destruct Hbody as [Hhead Htail].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction before memory)
      as [[local middle]|r| |r|r] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    pose proof (bounded_elementwise_instruction_headers _ _ _ _ _ _ _ _ _ _ _ Hcontext Hhead Ehead) as Hmiddle.
    pose proof (IH bound iw cfg context following local middle final Hcontext Htail E) as Hfinal.
    intros id;rewrite (Hmiddle id);apply Hfinal.
Qed.

Definition runtime_empty_body_headers (body:runtime_loop_body) :=
  forall index memory final,body index [] memory=Returned ([],final) -> memory_headers_equal memory final.

Theorem scalar_loop_body_headers : forall bound fuel iw cfg context parent induction body,
  check_execution_context iw context=Returned tt -> bounded_elementwise_region bound body ->
  runtime_empty_body_headers
    (loop_region_body iw parent induction [] [] body (eval_region_in_context fuel iw cfg context)).
Proof.
  intros bound fuel iw cfg context parent induction body Hcontext Hbody index memory final E.
  unfold loop_region_body in E;cbn [bind_runtime_values] in E.
  destruct (bind_fresh (resume_environment parent) induction (ScalarBinding (make_bits iw Index index))) as [local|r| |r|r]
    eqn:Ebind;cbn [bind_execution bind_runtime_values] in E;try discriminate.
  eapply bounded_elementwise_region_headers;eassumption.
Qed.

Theorem run_runtime_for_empty_headers : forall iterations iw body index upper stride memory final,
  runtime_empty_body_headers body ->
  run_runtime_for iterations iw [] body index upper stride [] memory=Returned ([],final) ->
  memory_headers_equal memory final.
Proof.
  induction iterations as [|iterations IH];intros iw body index upper stride memory final Hbody E;
    cbn [run_runtime_for run_typed_for] in E;destruct (index <? upper) eqn:Eactive.
  - discriminate.
  - inversion E;subst;intros id;reflexivity.
  - destruct (signed_index_rangeb iw (index+stride));[|discriminate].
    unfold check_typed_region_result in E.
    destruct (body index [] memory) as [[values middle]|r| |r|r] eqn:Ebody;cbn [bind_execution] in E;try discriminate.
    destruct values as [|value values];[|discriminate];cbn [runtime_arguments_check bind_execution] in E.
    pose proof (Hbody index memory middle Ebody) as Hmiddle.
    pose proof (IH iw body (index+stride) upper stride middle final Hbody E) as Hfinal.
    intros id;rewrite (Hmiddle id);apply Hfinal.
  - inversion E;subst;intros id;reflexivity.
Qed.

Theorem runtime_for_body_headers : forall iterations iw body lower upper stride,
  runtime_empty_body_headers body ->
  runtime_empty_body_headers
    (fun index values memory=>run_runtime_for iterations iw [] body (lower index) (upper index) stride values memory).
Proof.
  intros iterations iw body lower upper stride Hbody index memory final E;eapply run_runtime_for_empty_headers;eassumption.
Qed.
