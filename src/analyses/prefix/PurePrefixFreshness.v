(** * Fresh generated identities after an original scalar prefix.
    A successful instruction changes only its result identity. Checked source
    identities below a bound leave every generated identity above it absent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints prefix.PurePrefix prefix.PurePrefixCorrespondence rewrite.BodyCorrespondence.
Import ListNotations.
Theorem pure_instruction_frames_identity : forall iw context instruction first second id,
  pure_instruction_result instruction<>Some id ->
  eval_pure_instruction iw context instruction first=Returned second -> second id=first id.
Proof.
  intros iw context instruction first second id Hresult E.
  destruct instruction;cbn [pure_instruction_result] in Hresult;
    unfold eval_pure_instruction in E;
    destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  all:try (destruct context;[discriminate|]).
  all:repeat match type of E with
    | context[bind_execution ?outcome ?callback]=>let value:=fresh "value" in let reason:=fresh "reason" in
        destruct outcome as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate
    end.
  all:eapply bind_fresh_frame;[exact E|intros Hequal;apply Hresult;now subst].
Qed.
Theorem pure_prefix_frames_identity : forall prefix iw context first second id,
  Forall (fun instruction=>pure_instruction_result instruction<>Some id) prefix ->
  eval_pure_prefix iw context prefix first=Returned second -> second id=first id.
Proof.
  induction prefix as [|instruction following IH];intros iw context first second id Hframe E;cbn [eval_pure_prefix] in E.
  - inversion E;reflexivity.
  - inversion Hframe;subst;destruct (eval_pure_instruction _ _ _ _) as [local|r| |r|r] eqn:Elocal;
      cbn [bind_execution] in E;try discriminate.
    rewrite (IH _ _ _ _ _ H2 E);eapply pure_instruction_frames_identity;[exact H1|exact Elocal].
Qed.
Theorem bounded_scalar_prefix_frames_above : forall prefix bound iw context first second id,
  forallb (bounded_scalar_prefix_instructionb bound) prefix=true -> (bound<=id)%nat ->
  eval_pure_prefix iw context prefix first=Returned second -> second id=first id.
Proof.
  intros prefix bound iw context first second id Hbounded Hid E;apply pure_prefix_frames_identity with (prefix:=prefix) (iw:=iw) (context:=context);[|exact E].
  apply Forall_forall;intros instruction Hin;apply forallb_forall with (x:=instruction) in Hbounded;[|exact Hin].
  destruct instruction;cbn [bounded_scalar_prefix_instructionb] in Hbounded;try discriminate.
  2:apply Bool.andb_true_iff in Hbounded as [_ Hbounded].
  all:unfold bounded_elementwise_instructionb in Hbounded;cbn [elementwise_instruction_ids forallb] in Hbounded;
    apply Bool.andb_true_iff in Hbounded as [Hresult Hoperands];apply Nat.ltb_lt in Hresult;
    cbn [pure_instruction_result];intros Hequal;inversion Hequal;lia.
Qed.
