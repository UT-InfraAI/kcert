From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured StridedOrderedChunks StridedLaneChunks.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope Z_scope.
Definition visited_rows (index:Z) (values:list(list Z)) (memory:byte_memory) :=match values with
 |[visited]=>Returned([List.app visited [index]],memory)
 |_=>Unsupported "trace carry arity"%string end.
Definition trace_check(values:list(list Z)):=Nat.eqb(List.length values)1.
Definition trace_memory:byte_memory:=fun _=>None.
Example nonunit_stride_full_and_partial :
 run_strided_tiled_for 4 Index64 trace_check visited_rows 3 41 4[[]]trace_memory=
 Returned([[3;7;11;15;19;23;27;31;35;39]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
Example empty_stride_preserves_initial_trace :
 run_strided_tiled_for 4 Index64 trace_check visited_rows 3 0 4[[99]]trace_memory=
 Returned([[99]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
Example exact_full_chunk :
 run_strided_tiled_for 4 Index32 trace_check visited_rows 0 16 4[[]]trace_memory=
 Returned([[0;4;8;12]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
Example source_tail_can_have_full_width :
 run_strided_tiled_for 4 Index32 trace_check visited_rows 3 16 4[[]]trace_memory=
 Returned([[3;7;11;15]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
Example one_element_partial_tile :
 run_strided_tiled_for 4 Index64 trace_check visited_rows 31 32 32[[]]trace_memory=
 Returned([[31]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
Example one_width_retains_source_order :
 run_strided_tiled_for 1 Index64 trace_check visited_rows 1 10 3[[]]trace_memory=
 Returned([[1;4;7]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
Definition trapping_rows index values memory :=if index=?7 then Undefined "chosen callback failure"%string else visited_rows index values memory.
Example first_callback_failure_retained :
 run_strided_tiled_for 4 Index64 trace_check trapping_rows 3 41 4[[]]trace_memory=
 Undefined "chosen callback failure"%string.
Proof. vm_compute;reflexivity. Qed.
Example zero_width_cannot_be_admitted :
 run_strided_tiled_for 0 Index64 trace_check visited_rows 0 16 4[[]]trace_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example width_four_quantization_group :
 (31+4*32*31+3*32)/(4*32)=31.
Proof. apply strided_group_metadata_index;lia. Qed.

Example lane_aligned_tile_retains_last_active_row :
 run_lane_counter_tiled_for 4 Index64 trace_check visited_rows 3 16 4[[]]trace_memory=
 Returned([[3;7;11;15]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
Example lane_counter_full_tiles_and_tail :
 run_lane_counter_tiled_for 4 Index64 trace_check visited_rows 3 41 4[[]]trace_memory=
 Returned([[3;7;11;15;19;23;27;31;35;39]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
Example lane_with_empty_source_has_no_callback :
 run_lane_counter_tiled_for 4 Index64 trace_check trapping_rows 3 0 4[[99]]trace_memory=
 Returned([[99]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
Example scoped_stride_wrapper_runs_once :
 run_typed_for 1 Index64 trace_check visited_rows 31 32 32[[]]trace_memory=Returned([[31]],trace_memory).
Proof. vm_compute;reflexivity. Qed.
