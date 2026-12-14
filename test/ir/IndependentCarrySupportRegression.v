(** Ordered full-tile/tail execution, actual carry bindings, and rechecked
    inference. These are proof-support regressions, not a registered pass. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.affine Require Import AffineCarryTail.
From Kcert.Analyses.memory Require Import BoundedIndexArithmetic.
From Kcert.Analyses.coalesce Require Import CoalescedBlockLayout.
From Kcert.Forms.distribute_carries Require Import CarryEntryBindings.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.memory Require Import ScopedReadonlyTransport.
From Kcert.Test.ir Require Import CarryComponentRegression.
Import ListNotations.
Open Scope Z_scope.

Definition tile_update tile(values:list Z)(memory:byte_memory):=
 Returned(map(fun value=>value+tile+1)values,memory).
Definition flat_update flat(values:list Z)(memory:byte_memory):=tile_update(flat/32)values memory.
Lemma actual_flat_updates_couple:forall lane,
 0<=lane<32->forall tile values first second source_next source_final worker_next worker_final,
 (fun _ :list Z=>true)values=true->first=second->
 tile_update tile values first=Returned(source_next,source_final)->
 flat_update(32*tile+lane)values second=Returned(worker_next,worker_final)->
 worker_next=source_next/\source_final=worker_final.
Proof.
 intros lane Lane tile values first second source_next source_final worker_next worker_final Types Related Source Worker.
 destruct(coalesced_quotient_remainder_unique(32*tile+lane)32 tile lane ltac:(lia)Lane ltac:(ring))as[Division Remainder].
 unfold flat_update in Worker;rewrite Division in Worker;rewrite Related in Source;rewrite Source in Worker.
 injection Worker as <- <-;auto.
Qed.
Example full_tiles_and_active_tail_execute_in_the_original_order:
 run_typed_for 4 Index64(fun _:list Z=>true)flat_update 15 112 32[7](fun _=>None)=Returned([17],fun _=>None).
Proof. vm_compute;reflexivity. Qed.
Example the_first_inactive_tail_lane_has_no_extra_update:
 run_typed_for 4 Index64(fun _:list Z=>true)flat_update 16 112 32[7](fun _=>None)=Returned([13],fun _=>None).
Proof. vm_compute;reflexivity. Qed.
Example an_empty_full_prefix_keeps_the_first_tail_update:
 run_typed_for 1 Index64(fun _:list Z=>true)flat_update 15 16 32[7](fun _=>None)=Returned([8],fun _=>None).
Proof. vm_compute;reflexivity. Qed.
Example an_empty_full_prefix_and_inactive_tail_keep_the_seed:
 run_typed_for 1 Index64(fun _:list Z=>true)flat_update 16 16 32[7](fun _=>None)=Returned([7],fun _=>None).
Proof. vm_compute;reflexivity. Qed.
Example the_actual_completed_runs_have_a_projected_full_prefix:
 exists remaining current,
 (fun _=>None)=current/\
 run_typed_for remaining Index64(fun _:list Z=>true)flat_update 111 112 32[13]current=Returned([17],fun _=>None).
Proof.
 eapply(completed_affine_carry_full_prefix Z Z 3 4 Index64(fun _:list Z=>true)(fun _:list Z=>true)
   (fun values=>values)tile_update flat_update eq 32 15 16 ltac:(lia)ltac:(lia)ltac:(lia)
   (actual_flat_updates_couple 15 ltac:(lia))0 3[7](fun _=>None)(fun _=>None)[13](fun _=>None)[17](fun _=>None));
   try reflexivity;try lia;vm_compute;reflexivity.
Qed.

Definition selected_source:=fold_right RegionDo(RegionEnd YieldExit[16%nat])second_component.
Example actual_nested_component_names_are_inferred_and_rechecked:
 match prepare_inferred_readonly_transport 100%nat[]selected_source worker with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrong_worker:=RegionDo(ScalarInstruction 104(unsigned_index_binary_operation Mul)[100%nat;101%nat])
 (RegionEnd YieldExit[104%nat]).
Example changing_the_actual_computation_is_refused:
 match prepare_inferred_readonly_transport 100%nat[]selected_source wrong_worker with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example a_stale_shared_capture_partition_is_refused:
 carry_entry_partitionb[4%nat](fun id=>(id+100)%nat)[4%nat][][][]=false.
Proof. vm_compute;reflexivity. Qed.
Example the_generated_local_capture_may_be_absent_on_both_sides:
 carry_entry_partitionb[4%nat](fun id=>(id+100)%nat)[][4%nat][104%nat][]=true.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions completed_affine_carry_full_prefix.
Print Assumptions actual_projected_carry_prefix_binding.
