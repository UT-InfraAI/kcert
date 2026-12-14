(** The checked geometry admits complete physical subgroup execution.
    Dynamic caller bounds fit all active outputs into the emitted grid. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import I32Subgroup I32SubgroupLaunch.
From Kcert.Analyses Require Import integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe
 integer.I32SubgroupLaunch integer.I32SubgroupRefinement integer.SubgroupRootCaptures.
Import ListNotations.
Open Scope Z_scope.
Theorem subgroup_checked_physical_capacity:forall plan groups,
 subgroup_native_dimensions_checkb plan=true ->0<=groups ->
 groups*subgroup_column_count plan<=subgroup_output_count plan ->
 (Z.to_nat groups*Z.to_nat(subgroup_column_count plan)<=4*Z.to_nat(subgroup_output_count plan/4))%nat.
Proof.
 intros plan groups Dimensions Groups Limit.
 pose proof(subgroup_dimensions_source_bounds _ Dimensions)as[Columns[Outputs[Size Rest]]].
 unfold subgroup_native_dimensions_checkb in Dimensions;repeat rewrite Bool.andb_true_iff in Dimensions.
 destruct Dimensions as[[[[[[C O]N]ModColumns]ModBlock]Words]Bound];apply Z.eqb_eq in ModBlock.
 assert(Grid:0<=subgroup_output_count plan/4)by(apply Z.div_pos;lia).
 pose proof(Z.div_mod(subgroup_output_count plan)4 ltac:(lia))as Divide;rewrite ModBlock in Divide.
 apply Nat2Z.inj_le;rewrite !Nat2Z.inj_mul;cbn[Z.of_nat];rewrite !Z2Nat.id by lia;nia.
Qed.
Theorem subgroup_checked_physical_complete:forall plan groups terms,
 subgroup_native_dimensions_checkb plan=true ->0<=groups ->
 groups*subgroup_column_count plan<=subgroup_output_count plan ->
 exists actions state,
 subgroup_physical_run(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))(Z.to_nat(subgroup_output_count plan/4))terms actions
  (subgroup_launch_initial(fun _=>subgroup_source_indices(Z.to_nat(subgroup_word_count plan))))=Some state /\
 subgroup_launch_finished(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))state /\
 subgroup_launch_reachable(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))terms
  (subgroup_launch_initial(fun _=>subgroup_source_indices(Z.to_nat(subgroup_word_count plan))))state.
Proof.
 intros plan groups terms Dimensions Groups Limit.
 destruct(subgroup_physical_valid_completes(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))(Z.to_nat(subgroup_output_count plan/4))
  (fun _=>Z.to_nat(subgroup_word_count plan))terms _ (subgroup_checked_physical_capacity _ _ Dimensions Groups Limit)
  (subgroup_launch_initial_valid _ _ _))as[actions[state[Run Finished]]].
 exists actions,state;split;[exact Run|split;[exact Finished|]].
 eapply subgroup_physical_run_reachable;[constructor|exact Run].
Qed.
Theorem subgroup_checked_physical_maximal_finished:forall plan groups terms actions state,
 subgroup_native_dimensions_checkb plan=true ->0<=groups ->groups*subgroup_column_count plan<=subgroup_output_count plan ->
 subgroup_physical_run(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))(Z.to_nat(subgroup_output_count plan/4))terms actions
  (subgroup_launch_initial(fun _=>subgroup_source_indices(Z.to_nat(subgroup_word_count plan))))=Some state ->
 (forall action next,subgroup_physical_step(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))(Z.to_nat(subgroup_output_count plan/4))terms action state<>Some next) ->
 subgroup_launch_finished(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))state.
Proof.
 intros plan groups terms actions state Dimensions Groups Limit Run Maximal.
 eapply subgroup_physical_every_maximal_execution_finishes with(counts:=fun _=>Z.to_nat(subgroup_word_count plan))
 (terms:=terms);[eapply subgroup_checked_physical_capacity;eassumption| |exact Maximal].
 eapply subgroup_physical_run_reachable;[constructor|exact Run].
Qed.
