(** * Carry-independent source prefixes.
    A checked prefix reads and binds identifiers other than the carry. It can
    execute with a different carry type or value and computes the same operands
    with the same memory and fuel. The relation is pointwise. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR RuntimeStructured RuntimeMemory
  ScalarSemantics FloatingOps ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import halfdot.HalfDotForm prefix.PrefixExecution.
Import ListNotations.

Definition environments_agree_except carry (first second:runtime_environment) :=
  forall id,id<>carry -> first id=second id.

Lemma except_lookup_scalars : forall ids carry first second,
  ~In carry ids -> environments_agree_except carry first second ->
  lookup_scalars first ids=lookup_scalars second ids.
Proof.
  induction ids as [|id ids IH];intros carry first second Excluded Agree;
    cbn [lookup_scalars];[reflexivity|].
  rewrite (Agree id ltac:(intro E;subst;apply Excluded;cbn;auto)).
  rewrite (IH carry first second ltac:(intro H;apply Excluded;cbn;auto) Agree).
  reflexivity.
Qed.

Lemma except_lookup_bindings : forall ids carry first second,
  ~In carry ids -> environments_agree_except carry first second ->
  lookup_bindings first ids=lookup_bindings second ids.
Proof.
  induction ids as [|id ids IH];intros carry first second Excluded Agree;
    cbn [lookup_bindings];[reflexivity|].
  rewrite (Agree id ltac:(intro E;subst;apply Excluded;cbn;auto)).
  rewrite (IH carry first second ltac:(intro H;apply Excluded;cbn;auto) Agree).
  reflexivity.
Qed.

Lemma except_lookup_view : forall carry first second id,
  id<>carry -> environments_agree_except carry first second ->
  lookup_runtime_view first id=lookup_runtime_view second id.
Proof. intros;unfold lookup_runtime_view;rewrite H0 by exact H;reflexivity. Qed.

Theorem except_bind_fresh : forall carry first second id value local,
  id<>carry -> environments_agree_except carry first second ->
  bind_fresh first id value=Returned local ->
  exists after,bind_fresh second id value=Returned after /\
    environments_agree_except carry local after /\
    local carry=first carry /\ after carry=second carry.
Proof.
  intros carry first second id value local Different Agree Bind.
  unfold bind_fresh in Bind.
  destruct (first id) eqn:Known;[discriminate|].
  inversion Bind;subst local.
  exists (fun other=>if Nat.eqb other id then Some value else second other).
  assert (Other:Nat.eqb carry id=false) by (apply Nat.eqb_neq;auto).
  split.
  - unfold bind_fresh;rewrite <-(Agree id Different),Known;reflexivity.
  - split.
    + intros other Excluded;destruct (Nat.eqb other id);[reflexivity|apply Agree;exact Excluded].
    + rewrite Other;auto.
Qed.

Theorem half_dot_prefix_instruction_transport : forall carry instruction iw cfg context fuel run
    first second memory local final,
  half_dot_prefix_instructionb carry instruction=true ->
  environments_agree_except carry first second ->
  eval_instruction_in_context iw cfg context fuel run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg context fuel run instruction second memory=Returned (after,final) /\
    environments_agree_except carry local after /\
    local carry=first carry /\ after carry=second carry.
Proof.
  intros carry instruction iw cfg context fuel run first second memory local final Checked Agree Execute.
  destruct instruction;try (cbn [half_dot_prefix_instructionb half_dot_prefix_ids] in Checked;discriminate).
  all:assert (Excluded:~In carry _) by (eapply half_dot_prefix_excludes_carry;[exact Checked|reflexivity]).
  all:assert (Different:result<>carry) by (intro E;subst;apply Excluded;cbn;auto).
  all:unfold eval_instruction_in_context in Execute|-*.
  all:destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
    cbn [bind_execution] in Execute|-*;try discriminate.
  - rewrite <-(except_lookup_scalars operands carry first second ltac:(intro H;apply Excluded;cbn;auto) Agree).
    destruct (lookup_scalars first operands) as [args|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (eval_scalar iw operation args) as [value|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (bind_fresh first result (ScalarBinding value)) as [next|reason| |reason|reason] eqn:Bind;
      cbn [bind_execution] in Execute;try discriminate.
    inversion Execute;subst local final.
    destruct (except_bind_fresh _ _ _ _ _ _ Different Agree Bind) as [after [Ea Ha]].
    exists after;rewrite Ea;auto.
  - rewrite <-(except_lookup_view carry first second view ltac:(intro E;subst;apply Excluded;cbn;auto) Agree).
    rewrite <-(except_lookup_scalars indices carry first second ltac:(intro H;apply Excluded;cbn;auto) Agree).
    destruct (lookup_runtime_view first view) as [descriptor|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) memory descriptor args)
      as [value|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|reason| |reason|reason] eqn:Bind;
      cbn [bind_execution] in Execute;try discriminate.
    inversion Execute;subst local final.
    destruct (except_bind_fresh _ _ _ _ _ _ Different Agree Bind) as [after [Ea Ha]].
    exists after;rewrite Ea;auto.
  - rewrite <-(except_lookup_bindings operands carry first second ltac:(intro H;apply Excluded;cbn;auto) Agree).
    destruct (lookup_bindings first operands) as [args|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (eval_floating_in _ iw operation args) as [value|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|reason| |reason|reason] eqn:Bind;
      cbn [bind_execution] in Execute;try discriminate.
    inversion Execute;subst local final.
    destruct (except_bind_fresh _ _ _ _ _ _ Different Agree Bind) as [after [Ea Ha]].
    exists after;rewrite Ea;auto.
Qed.

Theorem half_dot_prefix_transport : forall instructions carry fuel iw cfg context first second memory remaining local final,
  forallb (half_dot_prefix_instructionb carry) instructions=true ->
  environments_agree_except carry first second ->
  eval_instruction_prefix fuel iw cfg context instructions first memory=Returned (remaining,(local,final)) ->
  exists after,eval_instruction_prefix fuel iw cfg context instructions second memory=Returned (remaining,(after,final)) /\
    environments_agree_except carry local after /\
    local carry=first carry /\ after carry=second carry.
Proof.
  induction instructions as [|instruction following IH];intros carry fuel iw cfg context first second memory remaining local final Checked Agree Execute.
  - cbn [eval_instruction_prefix] in Execute;inversion Execute;subst.
    exists second;repeat split;auto.
  - apply Bool.andb_true_iff in Checked as [Head Tail].
    cbn [eval_instruction_prefix] in Execute|-*.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct fuel as [|rest];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context)
      instruction first memory) as [[next state]|reason| |reason|reason] eqn:Step;
      cbn [bind_execution] in Execute;try discriminate.
    destruct (half_dot_prefix_instruction_transport _ _ _ _ _ _ _ _ _ _ _ _ Head Agree Step)
      as [mapped [Mapped [Agreed [CarryFirst CarrySecond]]]].
    rewrite Mapped;cbn [bind_execution].
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ Tail Agreed Execute)
      as [after [Executed [Agreement [PreserveFirst PreserveSecond]]]].
    exists after;repeat split;try assumption;congruence.
Qed.

Theorem described_half_dot_prefix_transport : forall body carry form fuel iw cfg context first second
    memory remaining local final,
  describe_half_dot_body carry body=Some form ->
  environments_agree_except carry first second ->
  eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) first memory=Returned (remaining,(local,final)) ->
  exists after,eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) second memory=Returned (remaining,(after,final)) /\
    environments_agree_except carry local after /\
    local carry=first carry /\ after carry=second carry.
Proof.
  intros body carry form fuel iw cfg context first second memory remaining local final Described Agree Execute.
  destruct (describe_half_dot_body_checked _ _ _ Described) as [_ [_ [_ Checked]]].
  eapply half_dot_prefix_transport; eassumption.
Qed.

Theorem described_half_dot_operand_transport : forall body carry form fuel iw cfg context first second
    memory remaining local lhs rhs,
  describe_half_dot_body carry body=Some form ->
  half_dot_left (half_dot_suffix form)<>carry -> half_dot_right (half_dot_suffix form)<>carry ->
  environments_agree_except carry first second ->
  eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) first memory=Returned (remaining,(local,memory)) ->
  local (half_dot_left (half_dot_suffix form))=Some lhs ->
  local (half_dot_right (half_dot_suffix form))=Some rhs ->
  exists after,eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) second memory=Returned (remaining,(after,memory)) /\
    after (half_dot_left (half_dot_suffix form))=Some lhs /\
    after (half_dot_right (half_dot_suffix form))=Some rhs /\
    local carry=first carry /\ after carry=second carry.
Proof.
  intros body carry form fuel iw cfg context first second memory remaining local lhs rhs
    Described Left Right Agree Execute Lhs Rhs.
  destruct (described_half_dot_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ Described Agree Execute)
    as [after [Executed [Agreement [CarryFirst CarrySecond]]]].
  exists after;repeat split;try assumption.
  - rewrite <-(Agreement _ Left);exact Lhs.
  - rewrite <-(Agreement _ Right);exact Rhs.
Qed.
