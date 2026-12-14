(** * Complete outcome equivalence for the shared ordered-max suffix.
    The unchanged two-comparison prefix establishes checked inputs. The four
    replacement instructions retain the same fuel and fresh identifier order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured FloatingOps
  FloatingConversions FloatingCompute ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import ordered.OrderedMaxForm ordered.OrderedMaxRuntime prefix.PrefixExecution prefix.FloatingPrefixExecution.
Import ListNotations.

Ltac max_separate :=
  match goal with H:max_tail_check ?tail=true |- ?left<>?right=>
    solve [apply (proj2 (max_tail_check_spec tail H) left right);cbn [max_outputs In];tauto
          |apply (max_pair_distinct tail left right H);cbn [max_ordered_pairs In];tauto
          |apply not_eq_sym;apply (max_pair_distinct tail right left H);cbn [max_ordered_pairs In];tauto
          |apply not_eq_sym;apply (proj2 (max_tail_check_spec tail H) right left);cbn [max_outputs In];tauto]
  end.

Lemma max_common_values : forall iw tail env local,max_tail_check tail=true ->
  floating_ssa_sequence iw (max_common tail) env local ->
  exists acc x,max_word_valid acc /\ max_word_valid x /\
    local (max_acc tail)=Some (max_word_binding acc) /\ local (max_x tail)=Some (max_word_binding x) /\
    local (max_aord tail)=Some (max_flag_binding (max_compare FloatOrderedLessEqual acc acc)) /\
    local (max_keep tail)=Some (max_flag_binding (max_compare FloatOrderedLessEqual x acc)).
Proof.
  intros iw tail env local Checked Sequence;unfold max_common in Sequence.
  inversion Sequence as [|? ? ? ? ? first ? args_aord aord LookupAord EvalAord BindAord RestAord];subst.
  inversion RestAord as [|? ? ? ? ? second ? args_keep keep LookupKeep EvalKeep BindKeep RestKeep];subst.
  inversion RestKeep;subst.
  cbn [lookup_bindings] in LookupAord;destruct (env (max_acc tail)) as [a|] eqn:Acc;
    cbn [bind_execution] in LookupAord;try discriminate;inversion LookupAord;subst args_aord.
  destruct (eval_floating_requires_checked_inputs _ _ _ _ EvalAord) as [_ TypesAord].
  inversion TypesAord as [|? ? ? ? TypeAcc TypesAcc];subst.
  destruct (max_word_from_checked _ _ TypeAcc) as [acc [-> ValidAcc]].
  rewrite (max_compare_eval _ _ _ _ ValidAcc ValidAcc) in EvalAord;inversion EvalAord;subst aord.
  assert (FirstAcc:first (max_acc tail)=Some (max_word_binding acc)).
  { rewrite (bind_fresh_frame _ _ _ _ (max_acc tail) BindAord ltac:(max_separate));exact Acc. }
  cbn [lookup_bindings] in LookupKeep;rewrite FirstAcc in LookupKeep.
  destruct (first (max_x tail)) as [v|] eqn:X;cbn [bind_execution] in LookupKeep;try discriminate;
    inversion LookupKeep;subst args_keep.
  destruct (eval_floating_requires_checked_inputs _ _ _ _ EvalKeep) as [_ TypesKeep].
  inversion TypesKeep as [|? ? ? ? TypeX TypesX];subst.
  destruct (max_word_from_checked _ _ TypeX) as [x [-> ValidX]].
  rewrite (max_compare_eval _ _ _ _ ValidX ValidAcc) in EvalKeep;inversion EvalKeep;subst keep.
  exists acc,x;repeat split;try assumption.
  - rewrite (bind_fresh_frame _ _ _ _ (max_acc tail) BindKeep ltac:(max_separate));exact FirstAcc.
  - rewrite (bind_fresh_frame _ _ _ _ (max_x tail) BindKeep ltac:(max_separate));exact X.
  - rewrite (bind_fresh_frame _ _ _ _ (max_aord tail) BindKeep ltac:(max_separate));eapply bind_fresh_lookup;exact BindAord.
  - eapply bind_fresh_lookup;exact BindKeep.
Qed.

Ltac max_eqbs :=
  floating_in_reduce;
  repeat rewrite Nat.eqb_refl;
  repeat match goal with |-context [Nat.eqb ?left ?right]=>
    let H:=fresh "Different" in
    assert (H:Nat.eqb left right=false) by (apply Nat.eqb_neq;max_separate);rewrite H
  end.

Lemma max_last_outcomes : forall iw tail fuel cfg context env memory acc x,
  max_tail_check tail=true -> max_word_valid acc -> max_word_valid x ->
  env (max_acc tail)=Some (max_word_binding acc) -> env (max_x tail)=Some (max_word_binding x) ->
  env (max_aord tail)=Some (max_flag_binding (max_compare FloatOrderedLessEqual acc acc)) ->
  env (max_keep tail)=Some (max_flag_binding (max_compare FloatOrderedLessEqual x acc)) ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (fold_right RegionDo (max_end tail) (max_source_last tail)) env memory=
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (fold_right RegionDo (max_end tail) (max_compact_last tail)) env memory.
Proof.
  intros iw tail fuel cfg context env memory acc x Checked Ha Hx Acc X Aord Keep.
  unfold max_source_last,max_compact_last;cbn [fold_right].
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Context;
    destruct fuel as [|fuel];cbn [eval_region_in_context];try rewrite Context;cbn [bind_execution];try reflexivity.
  unfold eval_instruction_in_context;try rewrite Context;cbn [bind_execution lookup_bindings];rewrite Acc,X,Keep;
    cbn [bind_execution];floating_in_reduce;rewrite (max_select_eval _ _ _ _ Ha Hx),(max_compare_eval _ _ _ _ Hx Ha);
    cbn [bind_execution];unfold bind_fresh.
  destruct (env (max_picked tail));cbn [bind_execution];try reflexivity.
  destruct fuel as [|fuel];cbn [eval_region_in_context];try rewrite Context;cbn [bind_execution];try reflexivity.
  unfold eval_instruction_in_context;try rewrite Context;cbn [bind_execution lookup_bindings];max_eqbs.
  rewrite Acc,X,Aord;cbn [bind_execution];floating_in_reduce.
  rewrite (max_select_eval _ _ _ _ (max_select_valid _ _ _ Ha Hx) Ha),(max_compare_eval _ _ _ _ Hx Hx);
    cbn [bind_execution];unfold bind_fresh;max_eqbs.
  destruct (env (max_retain tail));cbn [bind_execution];try reflexivity.
  destruct fuel as [|fuel];cbn [eval_region_in_context];try rewrite Context;cbn [bind_execution];try reflexivity.
  unfold eval_instruction_in_context;try rewrite Context;cbn [bind_execution lookup_bindings lookup_scalars];max_eqbs.
  rewrite X;cbn [bind_execution max_flag_binding].
  rewrite (max_compare_eval _ _ _ _ Hx Hx),max_choose_eval;
    cbn [bind_execution];unfold bind_fresh;max_eqbs.
  destruct (env (max_xord tail));cbn [bind_execution];try reflexivity.
  destruct fuel as [|fuel];cbn [eval_region_in_context];try rewrite Context;cbn [bind_execution];try reflexivity.
  unfold eval_instruction_in_context;try rewrite Context;cbn [bind_execution lookup_bindings];max_eqbs.
  rewrite Acc,X;cbn [bind_execution].
  fold (max_flag_binding (max_choose (max_compare FloatUnordered x x)
    (max_compare FloatOrderedGreater x acc))).
  rewrite (max_select_eval _ _ _ _ (max_select_valid _ _ _ (max_select_valid _ _ _ Ha Hx) Ha) Hx),
    (max_select_eval iw (max_choose (max_compare FloatUnordered x x)
      (max_compare FloatOrderedGreater x acc)) x acc Hx Ha);
    cbn [bind_execution];unfold bind_fresh;max_eqbs.
  destruct (env (max_next tail));cbn [bind_execution];try reflexivity.
  unfold max_end;destruct fuel as [|fuel];cbn [eval_region_in_context];try rewrite Context;
    cbn [bind_execution exit_eqb lookup_bindings];try rewrite Nat.eqb_refl;cbn [bind_execution];try reflexivity.
  change (check_runtime_region_result iw [FloatingType Binary32]
    (Returned ([max_word_binding (max_source_result acc x)],memory))=
    check_runtime_region_result iw [FloatingType Binary32]
    (Returned ([max_word_binding (max_compact_result acc x)],memory))).
  rewrite max_runtime_identical;reflexivity.
Qed.

Theorem max_tail_outcomes : forall tail iw fuel cfg context env memory,
  max_tail_check tail=true ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] (max_source_tail tail) env memory=
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] (max_compact_tail tail) env memory.
Proof.
  intros tail iw fuel cfg context env memory Checked.
  unfold max_source_tail,max_compact_tail;rewrite !fold_right_app,!region_prefix_execution.
  destruct (eval_instruction_prefix fuel iw cfg context (max_common tail) env memory)
    as [[remaining [local state]]|reason| |reason|reason] eqn:Prefix;
    cbn [bind_execution];try reflexivity.
  destruct (floating_prefix_sequence (max_common tail) _ _ _ _ _ _ _ _ _
    ltac:(reflexivity) Prefix) as [Sequence State];subst state.
  destruct (max_common_values _ _ _ _ Checked Sequence)
    as [acc [x [Ha [Hx [Acc [X [Aord Keep]]]]]]].
  exact (max_last_outcomes iw tail remaining cfg context local memory acc x Checked Ha Hx Acc X Aord Keep).
Qed.
Theorem max_form_outcomes : forall form iw fuel cfg context env memory,
  max_tail_check (max_suffix form)=true ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] (max_source_form form) env memory=
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] (max_compact_form form) env memory.
Proof.
  intros form iw fuel cfg context env memory Checked.
  unfold max_source_form,max_compact_form;rewrite !region_prefix_execution.
  destruct (eval_instruction_prefix fuel iw cfg context (max_prefix form) env memory)
    as [[remaining [local state]]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  apply max_tail_outcomes;exact Checked.
Qed.

