(** * Execution of straight-line floating prefixes.
    SSA floating instructions evaluate to a binding sequence without touching
    memory, and a one-value yield returns its environment binding. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import prefix.PrefixExecution.
Import ListNotations.

Inductive floating_ssa_sequence iw : list structured_instruction -> runtime_environment -> runtime_environment -> Prop :=
  | FloatingSequenceEnd : forall env,floating_ssa_sequence iw [] env env
  | FloatingSequenceStep : forall result operation operands following env local final args value,
      lookup_bindings env operands=Returned args ->
      eval_floating iw operation args=Returned value ->
      bind_fresh env result value=Returned local ->
      floating_ssa_sequence iw following local final ->
      floating_ssa_sequence iw (FloatingInstruction result operation operands::following) env final.
(** Declared hardware arithmetic is excluded: the sequence has no hardware model (#370). *)
Definition floating_instructionb instruction := match instruction with
  | FloatingInstruction _ operation _=>negb (floating_operation_hardware operation) | _=>false end.
Theorem floating_prefix_sequence : forall instructions fuel iw cfg context env memory remaining local final,
  forallb floating_instructionb instructions=true ->
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  floating_ssa_sequence iw instructions env local /\ final=memory.
Proof.
  induction instructions as [|instruction following IH];intros fuel iw cfg context env memory remaining local final Hf E.
  - cbn [eval_instruction_prefix] in E;inversion E;split;[constructor|reflexivity].
  - apply Bool.andb_true_iff in Hf as [Hhead Htail].
    destruct instruction;cbn [floating_instructionb] in Hhead;try discriminate.
    cbn [eval_instruction_prefix] in E.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    destruct fuel as [|rest];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context)
      (FloatingInstruction result operation operands) env memory) as [[next state]|reason| |reason|reason] eqn:Estep;
      cbn [bind_execution] in E;try discriminate.
    destruct (floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Estep)
      as [Es [args [value [Ha [Hv [Hb _]]]]]];subst state.
    rewrite (eval_floating_in_non_hardware _ _ _ _ (proj1 (Bool.negb_true_iff _) Hhead)) in Hv.
    destruct (IH _ _ _ _ _ _ _ _ _ Htail E) as [Hsequence Ememory];split;[|exact Ememory].
    econstructor;eassumption.
Qed.


Theorem yield_one_returned : forall fuel iw cfg context types id env memory values final,
  eval_region_in_context fuel iw cfg context YieldExit types (RegionEnd YieldExit [id]) env memory=Returned (values,final) ->
  exists value,env id=Some value /\ values=[value] /\ final=memory.
Proof.
  intros fuel iw cfg context types id env memory values final H.
  destruct fuel;cbn [eval_region_in_context] in H;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in H;try discriminate.
  cbn [exit_eqb lookup_bindings] in H.
  destruct (env id) as [value|] eqn:Ev;[|discriminate].
  unfold check_runtime_region_result,check_typed_region_result in H;cbn [bind_execution] in H.
  destruct (runtime_arguments_check iw types [value]);[|discriminate].
  inversion H;exists value;auto.
Qed.
Lemma lookup_one_binding : forall env id args,
  lookup_bindings env [id]=Returned args -> exists value,env id=Some value /\ args=[value].
Proof.
  intros env id args H;cbn [lookup_bindings] in H;destruct (env id) as [value|] eqn:E;[|discriminate].
  inversion H;exists value;auto.
Qed.
Lemma bind_fresh_preserves_known : forall env result value local id known,
  bind_fresh env result value=Returned local -> env id=Some known -> local id=Some known.
Proof.
  intros env result value local id known Hb Hi;unfold bind_fresh in Hb.
  destruct (env result) as [old|] eqn:Er;[|];try discriminate;inversion Hb;subst local;cbn.
  destruct (Nat.eqb id result) eqn:E;[apply Nat.eqb_eq in E;subst;rewrite Er in Hi;discriminate|exact Hi].
Qed.
