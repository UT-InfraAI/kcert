(** * Successful pure prefixes retain exact checked index constants. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationFootprints.
Import ListNotations.

Lemma zero_unit_index_bits : forall iw,
  make_bits iw Index 0=Bits Index 0 /\ make_bits iw Index 1=Bits Index 1.
Proof. intros [];split;vm_compute;reflexivity. Qed.

Definition index_constant_binding instruction := match instruction with
  | ScalarInstruction id operation []=>match scalar_instruction operation,scalar_result operation with
      | Constant value,Index=>Some (id,value) | _,_=>None end
  | _=>None end.
Fixpoint index_prefix_constants prefix := match prefix with
  | []=>[]
  | instruction::rest=>match index_constant_binding instruction with
      | Some binding=>binding::index_prefix_constants rest | None=>index_prefix_constants rest end end.
Definition prefix_has_index_constant prefix id value :=
  existsb (fun pair=>Nat.eqb id (fst pair) && Z.eqb value (snd pair)) (index_prefix_constants prefix).
Lemma index_constant_binding_runtime : forall iw context instruction first second id value,
  index_constant_binding instruction=Some (id,value) -> eval_pure_instruction iw context instruction first=Returned second ->
  second id=Some (ScalarBinding (make_bits iw Index value)).
Proof.
  intros iw context instruction first second id value Hconstant E;destruct instruction;try discriminate.
  destruct operands;[|discriminate].
  unfold index_constant_binding in Hconstant.
  destruct (scalar_instruction operation) eqn:Eop;try discriminate;destruct (scalar_result operation) eqn:Ety;try discriminate.
  inversion Hconstant;subst id value.
  unfold eval_pure_instruction in E;destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution lookup_scalars] in E;try discriminate.
  unfold eval_scalar in E;destruct (validate_scalar_operation iw operation);[|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands operation) []);[|discriminate].
  unfold eval_scalar_payload in E;rewrite Eop,Ety in E;cbn [bind_execution pack_scalar] in E.
  eapply bind_fresh_lookup;exact E.
Qed.
Theorem index_prefix_constant_runtime : forall prefix iw context first second id value,
  In (id,value) (index_prefix_constants prefix) -> eval_pure_prefix iw context prefix first=Returned second ->
  second id=Some (ScalarBinding (make_bits iw Index value)).
Proof.
  induction prefix as [|instruction rest IH];intros iw context first second id value Hin E;[contradiction|].
  cbn [eval_pure_prefix] in E;destruct (eval_pure_instruction iw context instruction first) as [local|r| |r|r] eqn:Elocal;
    cbn [bind_execution] in E;try discriminate.
  cbn [index_prefix_constants] in Hin;destruct (index_constant_binding instruction) as [[result bits]|] eqn:Econstant.
  - destruct Hin as [Epair|Hin].
    + inversion Epair;subst result bits.
      eapply pure_prefix_preserves_existing;[exact E|eapply index_constant_binding_runtime;[exact Econstant|exact Elocal]].
    + eapply IH;[exact Hin|exact E].
  - eapply IH;[exact Hin|exact E].
Qed.
Theorem checked_prefix_constant_runtime : forall prefix iw context first second id value,
  prefix_has_index_constant prefix id value=true -> eval_pure_prefix iw context prefix first=Returned second ->
  second id=Some (ScalarBinding (make_bits iw Index value)).
Proof.
  intros prefix iw context first second id value H E;unfold prefix_has_index_constant in H.
  apply existsb_exists in H as [[result bits] [Hin Hpair]];cbn in Hpair.
  apply Bool.andb_true_iff in Hpair as [Hid Hvalue];apply Nat.eqb_eq in Hid;apply Z.eqb_eq in Hvalue;subst.
  eapply index_prefix_constant_runtime;[exact Hin|exact E].
Qed.
