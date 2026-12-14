(** * Original scalar bodies use the parent-aware canonical scheduler.
    The saved parent predicate is unchanged between actual iterations.
    Original scalar execution retains caller allocation headers. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving
  AddressBinding MemoryEquivalence.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence execution.IterationControl correspondence.CanonicalIterationExecutor correspondence.CanonicalIterationParent memory.ElementwiseMemoryHeaders.
Import ListNotations.

Theorem canonical_scalar_parent_executor : forall bound settings P Q first following rest induction body owner upper stride
    serial_context fuel original,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  (induction<bound)%nat -> bounded_elementwise_region bound body ->
  canonical_parent_executor_equiv bound settings P Q (memory_headers_equal original) first following rest induction body owner upper stride
    (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) induction [] [] body
      (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context)).
Proof.
  intros bound settings P Q first following rest induction body owner upper stride serial_context fuel original Hserial Hinduction Hbody
    context parent control memory index final Hstride Hlast Hindex Hcontext Howner Hparent HQ Hviews Hglobal Hheaders Eenter Ebody.
  pose proof (canonical_scalar_iteration_executor bound settings P first following rest induction body owner upper stride
    serial_context fuel Hserial Hinduction Hbody) as Hexecute.
  destruct (Hexecute context parent control memory index final Hstride Hlast Hindex Hcontext Howner Hparent Hviews Hglobal Eenter Ebody)
    as [active [Eactive [Hrun Hfinal]]].
  exists active,final;split;[exact Eactive|];split;[exact Hrun|];split;[apply byte_memory_equiv_refl|];split;[exact Hfinal|].
  eapply memory_headers_equal_trans;[exact Hheaders|].
  eapply scalar_loop_body_headers;[exact Hserial|exact Hbody|exact Ebody].
Qed.
