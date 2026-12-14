(** A bit-preserving FP32 instantiation. No real-number algebra or reassociation
    is required; every internal node uses the original rounded addition. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingCompute FloatingOps RuntimeBinding RuntimeTypes ExecutionOutcome.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup.
From Kcert.Analyses.reduction Require Import OrderedSubgroupTree OrderedSubgroupExecution OrderedSubgroupCompletion.
Import ListNotations.
Open Scope Z_scope.
Definition ordered_fp32_add x y :=
 match floating_compute_binary Binary32 NearestEven ComputeAdd x y with
 |Some raw=>raw|None=>0 end.
Lemma ordered_fp32_add_valid : forall x y,floating_raw_valid Binary32 (ordered_fp32_add x y).
Proof.
 intros;unfold ordered_fp32_add.
 destruct(floating_compute_binary Binary32 NearestEven ComputeAdd x y)eqn:Computed.
 - eapply floating_compute_binary_valid;exact Computed.
 - unfold floating_raw_valid;cbn;lia.
Qed.
Lemma ordered_fp32_add_compute : forall x y,
 floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 floating_compute_binary Binary32 NearestEven ComputeAdd x y=Some(ordered_fp32_add x y).
Proof.
 intros x y X Y;unfold ordered_fp32_add.
 destruct(floating_compute_binary Binary32 NearestEven ComputeAdd x y)eqn:Computed;[reflexivity|].
 destruct(floating_compute_binary_total Binary32 NearestEven ComputeAdd x y X Y)as[raw Defined];congruence.
Qed.
Theorem ordered_fp32_add_actual_operation : forall iw x y,
 floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd)
  [FloatingBinding(FloatBits Binary32 x);FloatingBinding(FloatBits Binary32 y)]=
 Returned(FloatingBinding(FloatBits Binary32(ordered_fp32_add x y))).
Proof.
 intros iw x y X Y;pose proof(ordered_fp32_add_compute x y X Y)as Computed.
 pose proof(ordered_fp32_add_valid x y)as Result.
 apply floating_raw_validb_spec in X,Y,Result.
 apply eval_floating_checked_payload.
 - reflexivity.
 - cbn[floating_operation_operands repeat runtime_arguments_check runtime_binding_check
    floating_value_format floating_value_validb];rewrite X,Y;reflexivity.
 - cbn[eval_floating_payload];unfold floating_raw_outcome;rewrite Computed;reflexivity.
 - cbn[floating_operation_result runtime_binding_check floating_value_format floating_value_validb];
   rewrite Result;reflexivity.
Qed.
Theorem ordered_fp32_tree_valid : forall input tree,
 (forall row lane,floating_raw_valid Binary32(input row lane)) ->
 floating_raw_valid Binary32(ordered_word_tree_eval ordered_fp32_add input tree).
Proof. intros input tree Inputs;destruct tree;cbn[ordered_word_tree_eval];[apply Inputs|apply ordered_fp32_add_valid]. Qed.
Theorem ordered_fp32_complete_exact : forall layout input leader,
 In layout ordered_layouts -> (leader<ordered_output_groups layout)%nat ->
 exists actions final result,
 ordered_run (ordered_shuffle_levels layout) ordered_fp32_add leader
 (ordered_configuration(ordered_shuffle_levels layout)) actions
 (ordered_initial (ordered_shuffle_levels layout)
  (fun physical=>ordered_word_tree_eval ordered_fp32_add input(ordered_native_tree layout 0 physical)))=Some final /\
 subgroup_finished final /\ subgroup_published final=Some result /\
 result=ordered_word_tree_eval ordered_fp32_add input(ordered_source_tree 5 leader 0) /\
 (length actions<=481)%nat.
Proof. intros;apply ordered_initial_complete_source_tree;assumption. Qed.
Print Assumptions ordered_fp32_complete_exact.
