(** The emitted lane-strided SCF reference loop has exactly the modeled
    lane partial, including empty lanes and K remainders. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory I32Subgroup I32SubgroupLaunch.
From Kcert.Analyses Require Import execution.StridedReductionIteration integer.SourceI32Fold
 integer.SubgroupSourceExecution integer.SubgroupSourceOutput integer.SubgroupNativeRecipe
 integer.SubgroupObservedTerm integer.I32SubgroupArithmetic integer.I32SubgroupExecution integer.I32SubgroupRefinement integer.I32SubgroupOwnership.
Import ListNotations.
Open Scope Z_scope.
Theorem subgroup_native_lane_actual_value:forall syntax word fuel cfg context parent count memory snapshot lane values final,
 subgroup_native_word_valid syntax word ->subgroup_word_captures word parent count ->
 readonly.ReadonlyPrefixReadSetTransport.readonly_prefix_checkb(subgroup_native_word_prefix syntax word)=true ->
 subgroup_observer_input_frame syntax word parent memory snapshot ->subgroup_activation_input_frame word parent memory snapshot ->
 (lane<32)%nat ->
 run_runtime_for fuel Index64[ScalarType(Integer W32)](subgroup_source_fold_body syntax fuel cfg context parent)
  (Z.of_nat lane)(Z.of_nat count)32[source_i32_binding 0]memory=Returned(values,final) ->
 values=[source_i32_binding(subgroup_partials(subgroup_source_indices count)
  (subgroup_observed_term syntax word cfg context parent snapshot)lane)] /\final=memory.
Proof.
 intros syntax word fuel cfg context parent count memory snapshot lane values final Valid Captures Checked Prefix Activation Lane Run.
 pose proof(subgroup_observed_snapshot_summary syntax word fuel cfg context parent count memory snapshot Valid Captures Checked Prefix Activation)as Summary.
 pose proof(source_i32_run_budget fuel(subgroup_source_fold_body syntax fuel cfg context parent)[ScalarType(Integer W32)]
  lane count 32[source_i32_binding 0]memory values final ltac:(lia)Run)as Budget.
 destruct(source_i32_run_summary fuel(subgroup_source_fold_body syntax fuel cfg context parent)
  (subgroup_observed_term syntax word cfg context parent snapshot)memory lane count 32 0 values final
  ltac:(unfold subgroup_i32_modulus;lia)Summary Run)as[Values Memory].
 rewrite(strided_runtime_indices_are_source_lane fuel 32 count lane ltac:(lia)Lane Budget)in Values.
 split;assumption.
Qed.
Theorem subgroup_native_emitted_coordinates:forall block thread,
 4*Z.of_nat block+Z.of_nat thread/32=Z.of_nat(subgroup_output block thread) /\
 Z.of_nat thread mod 32=Z.of_nat(subgroup_lane_id thread).
Proof.
 intros block thread;unfold subgroup_output,subgroup_lane_id;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_div,Nat2Z.inj_mod;split;reflexivity.
Qed.
Theorem subgroup_native_guard_uniform:forall active block warp first second,
 (warp<4)%nat ->(first<32)%nat ->(second<32)%nat ->
 (4*Z.of_nat block+Z.of_nat(32*warp+first)/32<?Z.of_nat active)=
 (4*Z.of_nat block+Z.of_nat(32*warp+second)/32<?Z.of_nat active).
Proof.
 intros active block warp first second Warp First Second.
 rewrite(proj1(subgroup_native_emitted_coordinates block(32*warp+first))),
 (proj1(subgroup_native_emitted_coordinates block(32*warp+second))).
 rewrite(proj1(subgroup_warp_output_uniform _ _ _ Warp First)),(proj1(subgroup_warp_output_uniform _ _ _ Warp Second));reflexivity.
Qed.
