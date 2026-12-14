(** * Replicate a checked readonly setup across execution contexts.
    Scalar, floating, and load instructions retain the complete memory.
    The source identity bound keeps generated SSA bindings outside its scope. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationFootprints mapping.NestedOwnership.
Import ListNotations.
Definition readonly_setup_instructionb instruction := match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _=>true
  | _=>false end.
Fixpoint eval_readonly_setup iw cfg context instructions env memory := match instructions with
  | []=>Returned (env,memory)
  | instruction::following=>bind_execution (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
      (fun '(local,next)=>eval_readonly_setup iw cfg context following local next) end.
Lemma readonly_setup_primitive : forall instruction,
  readonly_setup_instructionb instruction=true -> primitive_instruction instruction=true.
Proof. intros instruction H;destruct instruction;cbn in H |- *;try discriminate;reflexivity. Qed.
Theorem readonly_setup_instruction_memory : forall iw cfg context fuel run instruction env memory local final,
  check_execution_context iw context=Returned tt -> readonly_setup_instructionb instruction=true ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) -> final=memory.
Proof.
  intros iw cfg context fuel run instruction env memory local final Hcontext Hread E.
  destruct instruction;cbn in Hread;try discriminate;
    unfold eval_instruction_in_context in E;rewrite Hcontext in E;cbn [bind_execution] in E.
  all:repeat match type of E with
    | context [bind_execution ?outcome _]=>let value:=fresh "value" in let reason:=fresh "reason" in let equation:=fresh "Epart" in
      destruct outcome as [value|reason| |reason|reason] eqn:equation;cbn [bind_execution] in E;try discriminate end.
  all:inversion E;reflexivity.
Qed.
Theorem readonly_setup_memory : forall instructions iw cfg context env memory local final,
  check_execution_context iw context=Returned tt -> forallb readonly_setup_instructionb instructions=true ->
  eval_readonly_setup iw cfg context instructions env memory=Returned (local,final) -> final=memory.
Proof.
  induction instructions as [|instruction following IH];intros iw cfg context env memory local final Hcontext Hread E;
    cbn [eval_readonly_setup] in E;[inversion E;reflexivity|].
  cbn in Hread;apply Bool.andb_true_iff in Hread as [Hhead Htail].
  destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
    as [[middle next]|r| |r|r] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
  rewrite (readonly_setup_instruction_memory _ _ _ _ _ _ _ _ _ _ Hcontext Hhead Ehead) in E.
  eapply IH;eassumption.
Qed.
Theorem bounded_readonly_setup_correspondence : forall instructions bound iw cfg first_context second_context first second memory local,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb bound) instructions=true ->
  eval_readonly_setup iw cfg first_context instructions first memory=Returned (local,memory) ->
  exists mapped,eval_readonly_setup iw cfg second_context instructions second memory=Returned (mapped,memory) /\
    environments_agree_below bound local mapped.
Proof.
  induction instructions as [|instruction following IH];intros bound iw cfg first_context second_context first second memory local
    Hfirst Hsecond Hglobal Hagree Hread Hbounded E;cbn [eval_readonly_setup] in E |- *.
  - inversion E;subst local;exists second;auto.
  - cbn in Hread,Hbounded;apply Bool.andb_true_iff in Hread as [Hreadhead Hreadtail];
      apply Bool.andb_true_iff in Hbounded as [Hboundhead Hboundtail].
    destruct (eval_instruction_in_context iw cfg first_context 0 no_nested_runner instruction first memory)
      as [[middle next]|r| |r|r] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    pose proof (readonly_setup_instruction_memory _ _ _ _ _ _ _ _ _ _ Hfirst Hreadhead Ehead) as Ememory;subst next.
    destruct (bounded_elementwise_instruction_correspondence bound iw cfg first_context second_context 0 0 no_nested_runner no_nested_runner
      instruction first second memory middle memory Hfirst Hsecond Hglobal Hagree
      (bounded_elementwise_instructionb_sound _ _ Hboundhead) Ehead) as [mapped [Emapped [Hmapped Hnext]]].
    rewrite Emapped;cbn [bind_execution].
    exact (IH bound iw cfg first_context second_context middle mapped memory local
      Hfirst Hsecond Hglobal Hmapped Hreadtail Hboundtail E).
Qed.
Theorem readonly_setup_thread_execution : forall instructions iw cfg context expected types following rest env memory local,
  check_execution_context iw context=Returned tt -> forallb readonly_setup_instructionb instructions=true ->
  eval_readonly_setup iw cfg context instructions env memory=Returned (local,memory) ->
  thread_execution iw cfg context (ThreadRunning expected types (fold_right RegionDo following instructions) env rest)
    memory (ThreadRunning expected types following local rest) memory.
Proof.
  induction instructions as [|instruction instructions IH];intros iw cfg context expected types following rest env memory local Hcontext Hread E.
  - cbn [eval_readonly_setup] in E;inversion E;subst local;constructor.
  - cbn [eval_readonly_setup] in E;cbn in Hread;apply Bool.andb_true_iff in Hread as [Hhead Htail].
    destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
      as [[middle next]|r| |r|r] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    pose proof (readonly_setup_instruction_memory _ _ _ _ _ _ _ _ _ _ Hcontext Hhead Ehead) as Ememory;subst next.
    eapply thread_execution_step.
    + cbn [fold_right];rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner
        (readonly_setup_primitive _ Hhead) Hcontext),Ehead;reflexivity.
    + eapply IH;eassumption.
Qed.

Theorem readonly_setup_instruction_runner_independent : forall instruction iw cfg context first_fuel second_fuel first_run second_run env memory,
  readonly_setup_instructionb instruction=true ->
  eval_instruction_in_context iw cfg context first_fuel first_run instruction env memory=
    eval_instruction_in_context iw cfg context second_fuel second_run instruction env memory.
Proof. intros instruction iw cfg context first_fuel second_fuel first_run second_run env memory H;
  destruct instruction;cbn in H;try discriminate;reflexivity. Qed.

(** Extract setup evidence from a successful source-region evaluation. *)
Theorem readonly_setup_source_prefix : forall instructions iw cfg context fuel expected types following env memory out final,
  check_execution_context iw context=Returned tt -> forallb readonly_setup_instructionb instructions=true ->
  eval_region_in_context fuel iw cfg context expected types (fold_right RegionDo following instructions) env memory=Returned (out,final) ->
  exists local remaining,eval_readonly_setup iw cfg context instructions env memory=Returned (local,memory) /\
    eval_region_in_context remaining iw cfg context expected types following local memory=Returned (out,final).
Proof.
  induction instructions as [|instruction instructions IH];intros iw cfg context fuel expected types following env memory out final Hcontext Hread E.
  - exists env,fuel;split;[reflexivity|exact E].
  - cbn in Hread;apply Bool.andb_true_iff in Hread as [Hhead Htail].
    destruct fuel as [|fuel];cbn [fold_right eval_region_in_context] in E;rewrite Hcontext in E;cbn [bind_execution] in E;try discriminate.
    rewrite (readonly_setup_instruction_runner_independent instruction iw cfg context fuel 0
      (eval_region_in_context fuel iw cfg context) no_nested_runner env memory Hhead) in E.
    destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
      as [[middle next]|r| |r|r] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    pose proof (readonly_setup_instruction_memory _ _ _ _ _ _ _ _ _ _ Hcontext Hhead Ehead) as Ememory;subst next.
    destruct (IH iw cfg context fuel expected types following middle memory out final Hcontext Htail E)
      as [local [remaining [Esetup Etail]]].
    exists local,remaining;split;[cbn [eval_readonly_setup];rewrite Ehead;cbn [bind_execution];exact Esetup|exact Etail].
Qed.

Theorem readonly_setup_instruction_preserves_existing : forall instruction iw cfg context fuel run env memory local final,
  readonly_setup_instructionb instruction=true ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  existing_bindings_preserved env local.
Proof.
  intros instruction iw cfg context fuel run env memory local final Hread E.
  eapply nested_leaf_preserves_existing;[|exact E].
  destruct instruction;cbn in Hread |- *;try discriminate;reflexivity.
Qed.
Theorem readonly_setup_preserves_existing : forall instructions iw cfg context env memory local final,
  forallb readonly_setup_instructionb instructions=true ->
  eval_readonly_setup iw cfg context instructions env memory=Returned (local,final) ->
  existing_bindings_preserved env local.
Proof.
  induction instructions as [|instruction instructions IH];intros iw cfg context env memory local final Hread E.
  - cbn [eval_readonly_setup] in E;inversion E;subst local;intros id value H;exact H.
  - cbn in Hread;apply Bool.andb_true_iff in Hread as [Hhead Htail].
    cbn [eval_readonly_setup] in E.
    destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
      as [[middle next]|r| |r|r] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    intros id value H;apply (IH iw cfg context middle next local final Htail E id value).
    eapply readonly_setup_instruction_preserves_existing;[exact Hhead|exact Ehead|exact H].
Qed.

Definition readonly_setup_frames_id id instruction := match instruction with
  | ScalarInstruction result _ _ | FloatingInstruction result _ _ | LoadInstruction result _ _=>negb (Nat.eqb id result)
  | _=>false end.
Theorem readonly_setup_instruction_frame : forall instruction id iw cfg context fuel run env memory local final,
  readonly_setup_frames_id id instruction=true ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) -> local id=env id.
Proof.
  intros instruction id iw cfg context fuel run env memory local final Hframe E.
  destruct instruction;cbn in Hframe;try discriminate;apply Bool.negb_true_iff in Hframe;apply Nat.eqb_neq in Hframe;
    unfold eval_instruction_in_context in E;
    destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  all:repeat match type of E with
    | context [bind_execution ?outcome _]=>let value:=fresh "value" in let reason:=fresh "reason" in let equation:=fresh "Epart" in
      destruct outcome as [value|reason| |reason|reason] eqn:equation;cbn [bind_execution] in E;try discriminate end.
  all:inversion E;subst;eapply bind_fresh_frame;eassumption.
Qed.
Theorem readonly_setup_frame : forall instructions id iw cfg context env memory local final,
  forallb (readonly_setup_frames_id id) instructions=true ->
  eval_readonly_setup iw cfg context instructions env memory=Returned (local,final) -> local id=env id.
Proof.
  induction instructions as [|instruction instructions IH];intros id iw cfg context env memory local final Hframe E.
  - cbn [eval_readonly_setup] in E;inversion E;reflexivity.
  - cbn in Hframe;apply Bool.andb_true_iff in Hframe as [Hhead Htail].
    cbn [eval_readonly_setup] in E.
    destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
      as [[middle next]|r| |r|r] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    rewrite (IH id iw cfg context middle next local final Htail E).
    eapply readonly_setup_instruction_frame;[exact Hhead|exact Ehead].
Qed.
