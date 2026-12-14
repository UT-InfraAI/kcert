(** Guard agreement and row framing prevent inactive rows from participating
    in the value of any active output. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup.
From Kcert.Analyses.reduction Require Import OrderedUniformity OrderedSubgroupTree OrderedSubgroupExecution.
Import ListNotations.
Open Scope nat_scope.
Theorem ordered_peer_guard_agrees : forall layout expression uniform stage physical,
 In layout ordered_layouts ->stage<ordered_shuffle_levels layout ->physical<32 ->
 ordered_root_uniformb layout expression=true ->
 ordered_root_eval uniform physical expression=
 ordered_root_eval uniform(subgroup_peer stage physical)expression.
Proof.
 intros layout expression uniform stage physical Layout Stage Lane Checked.
 assert(Stages:ordered_shuffle_levels layout<=5).
 { cbn in Layout;repeat destruct Layout as[<-|Layout];cbn;lia. }
 pose proof(subgroup_peer_in_range stage physical ltac:(lia) Lane)as Peer.
 rewrite(ordered_root_uniform_sound _ _ _ _ Lane Checked).
 rewrite(ordered_root_uniform_sound _ _ _ _ Peer Checked).
 rewrite(ordered_exchange_keeps_output_row _ _ _ Layout Stage Lane);reflexivity.
Qed.
Theorem ordered_values_row_frame : forall layout stage physical operation first second,
 In layout ordered_layouts ->stage<=ordered_shuffle_levels layout ->physical<32 ->
 (forall lane,lane<32 ->lane mod ordered_output_groups layout=physical mod ordered_output_groups layout ->first lane=second lane) ->
 ordered_values operation first stage physical=ordered_values operation second stage physical.
Proof.
 intros layout stage;induction stage as[|stage IH];intros physical operation first second Layout Stage Lane Equal.
 - cbn[ordered_values];apply Equal;[exact Lane|reflexivity].
 - assert(Stages:ordered_shuffle_levels layout<=5).
   { cbn in Layout;repeat destruct Layout as[<-|Layout];cbn;lia. }
   assert(Peer:subgroup_peer stage physical<32)by(apply subgroup_peer_in_range;lia).
   cbn[ordered_values];f_equal.
   + eapply IH;[exact Layout|lia|exact Lane|exact Equal].
   + eapply IH;[exact Layout|lia|exact Peer|].
     intros lane Bound Row;apply Equal;[exact Bound|].
     rewrite Row;apply ordered_exchange_keeps_output_row;[exact Layout|lia|exact Lane].
Qed.
Theorem ordered_inactive_partials_do_not_change_active_output : forall layout input partials operation leader,
 In layout ordered_layouts ->leader<ordered_output_groups layout ->
 (forall physical,physical<32 ->physical mod ordered_output_groups layout=leader ->
 partials physical=ordered_word_tree_eval operation input(ordered_native_tree layout 0 physical)) ->
 ordered_values operation partials(ordered_shuffle_levels layout)leader=
 ordered_word_tree_eval operation input(ordered_source_tree 5 leader 0).
Proof.
 intros layout input partials operation leader Layout Leader Active.
 assert(Groups:0<ordered_output_groups layout<=32).
 { cbn in Layout;repeat destruct Layout as[<-|Layout];cbn;lia. }
 assert(Row:leader mod ordered_output_groups layout=leader)by(apply Nat.mod_small;lia).
 rewrite(ordered_values_row_frame layout(ordered_shuffle_levels layout)leader operation partials
  (fun physical=>ordered_word_tree_eval operation input(ordered_native_tree layout 0 physical))
  Layout ltac:(lia) ltac:(lia)).
 - rewrite ordered_values_evaluate_native_tree;rewrite ordered_native_leader_tree;[reflexivity|exact Layout|exact Leader].
 - intros;apply Active;[assumption|congruence].
Qed.
Print Assumptions ordered_peer_guard_agrees.
Print Assumptions ordered_values_row_frame.
Print Assumptions ordered_inactive_partials_do_not_change_active_output.
