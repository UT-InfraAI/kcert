(** Extract the printed MLIR kernels of the async composites (KCert #1649).
    Every kernel is printed through the emit-time gate [print_async_composite]
    (emit/AsyncCompositePrinter.v), which returns [None] unless the instance
    is one of the nine with proved protocol theorems.
    Each [Redirect] writes [<name>.out] holding the [vm_compute]d
    [Some "<kernel text>"]; [run.sh] decodes them and runs the pinned
    [mlir-opt] on each. *)
From Stdlib Require Import Lists.List Strings.String.
Import ListNotations.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker AsyncWgmmaTwoRingBase AsyncOpConsistency AsyncWgmmaEpilogue AsyncOpExamples AsyncKernelExt.
From Kcert.Emit Require Import AsyncCompositePrinter AsyncKernelExtPrinter.
Open Scope string_scope.

(* The gate's soundness / refusal / completeness, and the regression that the
   validator alone accepts a fence-less epilogue, which errs. *)
Check print_async_composite_sound.
Check print_async_composite_refuses.
Check print_async_composite_complete.
Check wgmma_epi_nofence_consistent.
Check wgmma_epi_nofence_errs.
Check wgmma_epi_nofence_refused.

(* Instances outside the nine print nothing. *)
Example refused_instances :
  map print_async_composite
    [CpAsyncRing 2; CpAsyncRing 6; WgmmaTwoRing 1; WgmmaTwoRing 5; WgmmaTwoRingEpilogue 1; WgmmaTwoRingEpilogue 5] =
  repeat None 6.
Proof. vm_compute. reflexivity. Qed.

Redirect "wgmma_two_ring_r2" Eval vm_compute in print_async_composite (WgmmaTwoRing 2).
Redirect "wgmma_two_ring_r3" Eval vm_compute in print_async_composite (WgmmaTwoRing 3).
Redirect "wgmma_two_ring_r4" Eval vm_compute in print_async_composite (WgmmaTwoRing 4).
Redirect "cp_async_ring_s3" Eval vm_compute in print_async_composite (CpAsyncRing 3).
Redirect "cp_async_ring_s4" Eval vm_compute in print_async_composite (CpAsyncRing 4).
Redirect "cp_async_ring_s5" Eval vm_compute in print_async_composite (CpAsyncRing 5).
Redirect "wgmma_epilogue_r2" Eval vm_compute in print_async_composite (WgmmaTwoRingEpilogue 2).
Redirect "wgmma_epilogue_r3" Eval vm_compute in print_async_composite (WgmmaTwoRingEpilogue 3).
Redirect "wgmma_epilogue_r4" Eval vm_compute in print_async_composite (WgmmaTwoRingEpilogue 4).

(* The typed ops no composite uses yet (#1702). These are examples, not certified instances. *)
Redirect "vote_example" Eval vm_compute in Some VoteExample.text.
Redirect "im2col_example" Eval vm_compute in Some Im2colExample.text.

(* The printer extension (#1697): primitives, a counter nest and dynamic shared memory. An example, not a certified instance. *)
Check print_async_ext_sound.
Check print_async_ext_refuses.
Redirect "async_ext_example" Eval vm_compute in ext_example_text.
(* Accumulator iter_args (#1697): a per-tile sum in the nest, and over a flat ring loop. Examples. *)
Redirect "async_ext_acc_example" Eval vm_compute in ext_acc_example_text.
Redirect "async_ext_acc_flat_example" Eval vm_compute in ext_acc_flat_example_text.
(* Per-buffer regions and a multi-copy cp.async (#1697, reviews 026 Q2 and 029). An example. *)
Redirect "async_ext_cp_lines_example" Eval vm_compute in
  print_async_ext "async_ext_cp_lines_example" ExtExample.spec ExtExample.threads [] ExtExample.sig_n
    ExtExample.plan2 (ExtExample.prog_n ExtExample.lines2 "cg").
(* The Group 8 ops, the review 031 primitives and the two new branches (#1697, review 031). An example. *)
Redirect "async_ext_g8_example" Eval vm_compute in ext_g8_example_text.
