(** Parameterized generated leader loop. All operations use existing modeled instructions. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding FloatingOps FloatingCompute.
From Kcert.Analyses Require Import readonly.ReadonlyRegion.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
Import ListNotations.
Record leader_region_ids := {
 leader_partial_view_id:nat; leader_flag_view_id:nat; leader_index_id:nat;
 leader_sum_carry_id:nat; leader_valid_carry_id:nat;
 leader_loaded_partial_id:nat; leader_loaded_flag_id:nat;
 leader_next_valid_id:nat; leader_next_sum_id:nat
}.
Definition leader_region_types := [FloatingType Binary32;ScalarType(Integer W32)].
Definition leader_region_instructions ids :=
 [LoadInstruction(leader_loaded_partial_id ids)(leader_partial_view_id ids)[leader_index_id ids];
  LoadInstruction(leader_loaded_flag_id ids)(leader_flag_view_id ids)[leader_index_id ids];
  ScalarInstruction(leader_next_valid_id ids)leader_flag_and_operation[leader_valid_carry_id ids;leader_loaded_flag_id ids];
  FloatingInstruction(leader_next_sum_id ids)(FloatBinary Binary32 NearestEven ComputeAdd)
   [leader_sum_carry_id ids;leader_loaded_partial_id ids]].
Definition leader_decoded_region ids :=
 fold_right RegionDo(RegionEnd YieldExit[leader_next_sum_id ids;leader_next_valid_id ids])(leader_region_instructions ids).
Definition leader_decoded_for lower upper stride zero_id true_word_id result_id flag_id ids :=
 ForInstruction lower upper stride(leader_index_id ids)[leader_sum_carry_id ids;leader_valid_carry_id ids]
 [zero_id;true_word_id][result_id;flag_id]leader_region_types(leader_decoded_region ids).
Theorem leader_decoded_region_readonly : forall ids,readonly_regionb(leader_decoded_region ids)=true.
Proof. intros;reflexivity. Qed.
Theorem leader_decoded_for_readonly : forall lower upper stride zero_id true_word_id result_id flag_id ids,
 readonly_instructionb(leader_decoded_for lower upper stride zero_id true_word_id result_id flag_id ids)=true.
Proof. intros;reflexivity. Qed.
