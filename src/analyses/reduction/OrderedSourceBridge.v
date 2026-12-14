(** Complete active-output correspondence, including arbitrary inactive
    partials and the actual decoded source execution and memory snapshot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding ExecutionOutcome
 NormalizedPrimitive NormalizedVector NormalizedOrderedTree.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.reduction Require Import OrderedFp32 OrderedSourceTree
 OrderedSubgroupExecution OrderedParticipation ReadonlyFloatingFacts.
Import ListNotations.
Open Scope nat_scope.
Theorem ordered_actual_guarded_source_matches_publication : forall cfg context body types instructions decoded nodes
 ids root env memory final last layout input partials leader config state value,
 In layout ordered_layouts ->leader<ordered_output_groups layout ->
 (forall row lane,floating_raw_valid Binary32(input row lane)) ->
 Forall(ordered_tree_binding env(fun _ lane=>input leader lane))(ordered_tree_leaves ids) ->
 decode_normalized_primitive_sequence Index64 types body=Some(instructions,decoded) ->
 ordered_nodes_of_primitives body=Some nodes ->ordered_tree_rootb ids nodes root=true ->
 run_executes Index64 cfg context instructions env memory final last ->
 (forall physical,physical<32 ->physical mod ordered_output_groups layout=leader ->
 partials physical=ordered_word_tree_eval ordered_fp32_add input(ordered_native_tree layout 0 physical)) ->
 ordered_reachable(ordered_shuffle_levels layout)ordered_fp32_add leader config
 (ordered_initial(ordered_shuffle_levels layout)partials)state ->
 subgroup_published state=Some value ->
 last=memory /\final root=Some(FloatingBinding(FloatBits Binary32 value)).
Proof.
 intros cfg context body types instructions decoded nodes ids root env memory final last layout input partials leader config state value
 Layout Leader Inputs Leaves Decode Nodes Checked Run Active Reach Published.
 assert(Bounds:ordered_shuffle_levels layout<=5 /\ordered_output_groups layout<=32).
 { cbn in Layout;repeat destruct Layout as[<-|Layout];cbn;lia. }
 pose proof(proj2 Bounds)as Groups;assert(Leader32:leader<32)by lia.
 pose proof(ordered_completed_publication _ _ _ _ _ _ _ (proj1 Bounds)Leader32 Reach Published)as Value.
 rewrite(ordered_inactive_partials_do_not_change_active_output _ _ _ _ _ Layout Leader Active)in Value.
 destruct(ordered_actual_node_run_facts _ _ _ _ _ _ _ _ _ _ _ Decode Nodes Run)as[Memory[Preserved Facts]].
 split;[exact Memory|];rewrite Value.
 rewrite<-(ordered_tree_row_relabel Z ordered_fp32_add input leader 5 0 0).
 eapply ordered_checked_root_binding;[intros;apply Inputs| |exact Facts|exact Checked].
 eapply Forall_impl;[|exact Leaves];intros fact Fact;eapply ordered_tree_binding_kept;eassumption.
Qed.
Print Assumptions ordered_actual_guarded_source_matches_publication.
