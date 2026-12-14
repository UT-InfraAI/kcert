(** Generic carried-loop chunk laws, including tails and undefined updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured OrderedLoopChunks.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope Z_scope.
Definition chunk_test_memory : byte_memory := fun _=>None.
Definition append_iteration : typed_loop_body Z := fun index carried memory=>Returned (carried++[index],memory).
Example chunks_visit_each_row_in_order : run_ordered_chunks 2 4 Index64 (fun _=>true) append_iteration
  0 7 1 [] chunk_test_memory=Returned ([0;1;2;3;4;5;6],chunk_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example chunks_keep_empty_fold : run_ordered_chunks 2 128 Index64 (fun _=>true) append_iteration
  0 0 1 [42] chunk_test_memory=Returned ([42],chunk_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example chunks_do_not_run_extra_tail : run_ordered_chunks 2 128 Index64 (fun _=>true) append_iteration
  0 129 1 [] chunk_test_memory=run_typed_for 256 Index64 (fun _=>true) append_iteration
  0 129 1 [] chunk_test_memory.
Proof. apply ordered_chunks_execute_identically. Qed.
Example chunks_retain_exhaustion : run_ordered_chunks 1 4 Index64 (fun _=>true) append_iteration
  0 5 1 [] chunk_test_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example zero_width_does_not_complete_active_loop : run_ordered_chunks 8 0 Index64 (fun _=>true) append_iteration
  0 1 1 [] chunk_test_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example zero_width_completes_empty_loop : run_ordered_chunks 8 0 Index64 (fun _=>true) append_iteration
  0 0 1 [] chunk_test_memory=Returned ([],chunk_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example chunks_retain_update_overflow : run_ordered_chunks 1 4 Index64 (fun _=>true) append_iteration
  9223372036854775807 9223372036854775808 1 [] chunk_test_memory=
  run_typed_for 4 Index64 (fun _=>true) append_iteration
  9223372036854775807 9223372036854775808 1 [] chunk_test_memory.
Proof. apply ordered_chunks_execute_identically. Qed.
