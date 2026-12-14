(** * The operand observer is the same in environments that agree on a
    scope and memories that differ only in an allocation no observed load
    reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame ScopedStructuredRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer MemoryTransport ScopedPrefix Chains.
Import ListNotations.

Lemma prefix_preserves_existing : forall instructions fuel iw cfg context env memory remaining local final,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  existing_bindings_preserved env local.
Proof.
  induction instructions as [|instruction following IH];intros fuel iw cfg context env memory remaining local final Run;
    cbn [eval_instruction_prefix] in Run.
  - inversion Run;subst;intros id value Bound;exact Bound.
  - destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run;try discriminate.
    destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[next state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
    intros id value Bound;eapply IH;[exact Run|].
    eapply structured_instruction_preserves_existing;[exact Step|exact Bound].
Qed.
(** One prefix: switch the memory first, then the environment. *)
Lemma prefix_transport : forall instructions fuel iw cfg context scope excluded views first second first_memory second_memory remaining local final,
  check_execution_context iw context=Returned tt ->
  scoped_prefix scope (fun id=>id) instructions instructions ->
  scoped_renamed_environment scope (fun id=>id) first second ->
  forallb (transport_instructionb views) instructions=true ->
  memories_agree_except excluded first_memory second_memory -> views_avoid excluded views first ->
  eval_instruction_prefix fuel iw cfg context instructions first first_memory=Returned (remaining,(local,final)) ->
  final=first_memory /\ views_avoid excluded views local /\ exists after,
    eval_instruction_prefix fuel iw cfg context instructions second second_memory=Returned (remaining,(after,second_memory)) /\
    scoped_renamed_environment scope (fun id=>id) local after.
Proof.
  intros instructions fuel iw cfg context scope excluded views first second first_memory second_memory remaining local final
    Context Related Agree Checked Memory Avoid Run.
  pose proof (prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Run) as Frame.
  destruct (transport_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Memory Avoid Run) as [-> Moved].
  destruct (scoped_prefix_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context (identity_injective scope) Agree Related Moved)
    as [after [Second Updated]].
  split;[reflexivity|split;[eapply views_avoid_extend;eassumption|exists after;split;assumption]].
Qed.
Lemma bind_transport : forall scope ids values first second local,
  Forall scope ids -> scoped_renamed_environment scope (fun id=>id) first second ->
  bind_runtime_values first ids values=Returned local ->
  exists after,bind_runtime_values second ids values=Returned after /\ scoped_renamed_environment scope (fun id=>id) local after.
Proof.
  intros scope ids values first second local Ids Agree Bind.
  destruct (scoped_renamed_bind_values _ _ _ _ _ _ _ Ids (identity_injective scope) Agree Bind) as [after [Second Updated]].
  rewrite map_id in Second;exists after;split;assumption.
Qed.
Lemma loop_bounds_transport : forall iw scope header first second,
  scoped_renamed_environment scope (fun id=>id) first second ->
  scope (loop_lower header) -> scope (loop_upper header) -> scope (loop_step header) ->
  fma_loop_bounds iw first header=fma_loop_bounds iw second header.
Proof.
  intros iw scope header first second Agree Lower Upper Step.
  unfold fma_loop_bounds,lookup_scalar;rewrite (Agree _ Lower),(Agree _ Upper),(Agree _ Step);reflexivity.
Qed.
Lemma collect_transport : forall A fuel (first_body second_body:Z->execution_outcome (list A)) index upper step out,
  (forall index terms,first_body index=Returned terms -> second_body index=Returned terms) ->
  fma_collect fuel first_body index upper step=Returned out -> fma_collect fuel second_body index upper step=Returned out.
Proof.
  intros A;induction fuel as [|fuel IH];intros first_body second_body index upper step out Body Run;cbn [fma_collect] in Run|-*;
    destruct (index<?upper)%Z;try exact Run;try discriminate.
  destruct (first_body index) as [head| | | |] eqn:Head;cbn [bind_execution] in Run;try discriminate.
  rewrite (Body _ _ Head);cbn [bind_execution].
  destruct (fma_collect fuel first_body (index+step)%Z upper step) as [tail| | | |] eqn:Tail;cbn [bind_execution] in Run;try discriminate.
  rewrite (IH _ _ _ _ _ _ Body Tail);exact Run.
Qed.

Lemma fma_chain_bindings_transport : forall scope first second fmas,
  Forall (fun '(_,l,r)=>scope l /\ scope r) fmas ->
  scoped_renamed_environment scope (fun id=>id) first second ->
  fma_chain_bindings first fmas=fma_chain_bindings second fmas.
Proof.
  intros scope first second fmas Scoped Agree;induction Scoped as [|[[next l] r] rest [SL SR] Rest IH];cbn [fma_chain_bindings];[reflexivity|].
  unfold fma_term_bindings;rewrite <-(Agree _ SL),<-(Agree _ SR),IH;reflexivity.
Qed.

Theorem observe_sub_transport : forall iw cfg context fuel shape scope excluded views first second first_memory second_memory sub terms,
  check_execution_context iw context=Returned tt ->
  scoped_prefix scope (fun id=>id) (shape_term_prefix shape) (shape_term_prefix shape) ->
  scope (loop_induction (shape_sub shape)) -> scope (shape_sub_carry shape) ->
  Forall (fun '(_,l,r)=>scope l /\ scope r) (shape_term_fmas shape) ->
  (forall id,scope id -> first id=second id) ->
  forallb (transport_instructionb views) (shape_term_prefix shape)=true ->
  memories_agree_except excluded first_memory second_memory -> views_avoid excluded views first ->
  fma_observe_sub iw cfg context fuel shape first first_memory sub=Returned terms ->
  fma_observe_sub iw cfg context fuel shape second second_memory sub=Returned terms.
Proof.
  intros iw cfg context fuel shape scope excluded views first second first_memory second_memory sub terms
    Context Related Induction Carry Fmas Agree Checked Memory Avoid Run.
  unfold fma_observe_sub in Run|-*.
  destruct (bind_runtime_values first _ _) as [local| | | |] eqn:Bind;cbn [bind_execution] in Run;try discriminate.
  destruct (bind_transport scope _ _ _ _ _ (Forall_cons _ Induction (Forall_cons _ Carry (Forall_nil _))) Agree Bind)
    as [peer [PeerBind PeerAgree]].
  rewrite PeerBind;cbn [bind_execution].
  destruct (eval_instruction_prefix fuel iw cfg context (shape_term_prefix shape) local first_memory)
    as [[remaining [after final]]| | | |] eqn:Prefix;cbn [bind_execution] in Run;try discriminate.
  destruct (prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Related PeerAgree Checked Memory
    (views_avoid_bind _ _ _ _ _ _ Bind Avoid) Prefix) as [_ [_ [moved [Moved Updated]]]].
  rewrite Moved;cbn [bind_execution].
  rewrite <-(fma_chain_bindings_transport scope after moved _ Fmas Updated);exact Run.
Qed.
Theorem observe_block_transport : forall iw cfg context fuel shape scope excluded views first second first_memory second_memory b terms,
  check_execution_context iw context=Returned tt ->
  scoped_prefix scope (fun id=>id) (shape_block_prefix shape) (shape_block_prefix shape) ->
  scoped_prefix scope (fun id=>id) (shape_term_prefix shape) (shape_term_prefix shape) ->
  scope (loop_induction (shape_fold shape)) -> scope (shape_fold_carry shape) ->
  scope (loop_induction (shape_sub shape)) -> scope (shape_sub_carry shape) ->
  scope (loop_lower (shape_sub shape)) -> scope (loop_upper (shape_sub shape)) -> scope (loop_step (shape_sub shape)) ->
  Forall (fun '(_,l,r)=>scope l /\ scope r) (shape_term_fmas shape) ->
  (forall id,scope id -> first id=second id) ->
  forallb (transport_instructionb views) (shape_block_prefix shape++shape_term_prefix shape)=true ->
  (forall id,In id views -> scope id) ->
  memories_agree_except excluded first_memory second_memory -> views_avoid excluded views first ->
  fma_observe_block iw cfg context fuel shape first first_memory b=Returned terms ->
  fma_observe_block iw cfg context fuel shape second second_memory b=Returned terms.
Proof.
  intros iw cfg context fuel shape scope excluded views first second first_memory second_memory b terms
    Context BlockRelated TermRelated FoldInduction FoldCarry SubInduction SubCarry Lower Upper Step Fmas
    Agree Checked _ Memory Avoid Run.
  rewrite forallb_app in Checked;apply andb_true_iff in Checked as [BlockChecked TermChecked].
  unfold fma_observe_block in Run|-*.
  destruct (bind_runtime_values first _ _) as [local| | | |] eqn:Bind;cbn [bind_execution] in Run;try discriminate.
  destruct (bind_transport scope _ _ _ _ _ (Forall_cons _ FoldInduction (Forall_cons _ FoldCarry (Forall_nil _))) Agree Bind)
    as [peer [PeerBind PeerAgree]].
  rewrite PeerBind;cbn [bind_execution].
  destruct (eval_instruction_prefix fuel iw cfg context (shape_block_prefix shape) local first_memory)
    as [[remaining [after final]]| | | |] eqn:Prefix;cbn [bind_execution] in Run;try discriminate.
  destruct (prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context BlockRelated PeerAgree BlockChecked Memory
    (views_avoid_bind _ _ _ _ _ _ Bind Avoid) Prefix) as [_ [AfterAvoid [moved [Moved Updated]]]].
  rewrite Moved;cbn [bind_execution].
  rewrite <-(loop_bounds_transport iw scope _ _ _ Updated Lower Upper Step).
  destruct (fma_loop_bounds iw after (shape_sub shape)) as [[[lower upper] delta]| | | |];cbn [bind_execution] in Run|-*;try discriminate.
  eapply collect_transport;[|exact Run].
  intros index found Sub;eapply observe_sub_transport;eassumption.
Qed.
Theorem observe_fold_transport : forall iw cfg context fuel shape scope excluded views first second first_memory second_memory terms,
  check_execution_context iw context=Returned tt ->
  scoped_prefix scope (fun id=>id) (shape_block_prefix shape) (shape_block_prefix shape) ->
  scoped_prefix scope (fun id=>id) (shape_term_prefix shape) (shape_term_prefix shape) ->
  scope (loop_lower (shape_fold shape)) -> scope (loop_upper (shape_fold shape)) -> scope (loop_step (shape_fold shape)) ->
  scope (loop_induction (shape_fold shape)) -> scope (shape_fold_carry shape) ->
  scope (loop_induction (shape_sub shape)) -> scope (shape_sub_carry shape) ->
  scope (loop_lower (shape_sub shape)) -> scope (loop_upper (shape_sub shape)) -> scope (loop_step (shape_sub shape)) ->
  Forall (fun '(_,l,r)=>scope l /\ scope r) (shape_term_fmas shape) ->
  (forall id,scope id -> first id=second id) ->
  forallb (transport_instructionb views) (shape_block_prefix shape++shape_term_prefix shape)=true ->
  (forall id,In id views -> scope id) ->
  memories_agree_except excluded first_memory second_memory -> views_avoid excluded views first ->
  fma_observe_fold iw cfg context fuel shape first first_memory=Returned terms ->
  fma_observe_fold iw cfg context fuel shape second second_memory=Returned terms.
Proof.
  intros iw cfg context fuel shape scope excluded views first second first_memory second_memory terms
    Context BlockRelated TermRelated FoldLower FoldUpper FoldStep FoldInduction FoldCarry SubInduction SubCarry Lower Upper Step
    Fmas Agree Checked Views Memory Avoid Run.
  unfold fma_observe_fold in Run|-*.
  rewrite <-(loop_bounds_transport iw scope _ _ _ Agree FoldLower FoldUpper FoldStep).
  destruct (fma_loop_bounds iw first (shape_fold shape)) as [[[lower upper] delta]| | | |];cbn [bind_execution] in Run|-*;try discriminate.
  eapply collect_transport;[|exact Run].
  intros index found Block;eapply observe_block_transport;eassumption.
Qed.
