(** * Verified composite printer for [cta.stable_row/serial_residual] (KCert #1706 Wave 4) *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole
  AsyncBarrierKernel SerialRowComposite.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter.
Import ListNotations.
Open Scope string_scope.

Inductive osrpc_label : Type :=
| OsrpcAsyncSyncProved
| OsrpcLegacy.

Definition osrpc_gateb (rows width leaves threads : nat) (views : list osrpc_view_desc)
    (prog : async_mlir_stmt) : bool :=
  osrpc_gate rows width leaves threads views prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition osrpc_print_body (leaves threads : nat) (prog : async_mlir_stmt) : string :=
  bk_print_body osrpc_slots threads (osrpc_plan leaves) async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition osrpc_try_body (rows width leaves steps threads : nat) (views : list osrpc_view_desc)
    (leaf_root leaf_instrs : list structured_instruction) (dot_id : nat) (col_id : option nat) (val_id : nat)
    (final_root final_epilogue : list structured_instruction) (final_sum_id final_val_id : nat)
    : option string :=
  match osrpc_prog_opt rows width leaves steps threads views
          leaf_root leaf_instrs dot_id col_id val_id
          final_root final_epilogue final_sum_id final_val_id with
  | Some prog =>
      if osrpc_gateb rows width leaves threads views prog
      then Some (osrpc_print_body leaves threads prog)
      else None
  | None => None
  end.

Theorem osrpc_try_body_proved :
  forall rows width leaves steps threads views leaf_root leaf_instrs dot_id col_id val_id
         final_root final_epilogue final_sum_id final_val_id text,
  osrpc_try_body rows width leaves steps threads views leaf_root leaf_instrs dot_id col_id val_id
    final_root final_epilogue final_sum_id final_val_id = Some text ->
  exists prog,
    osrpc_prog_opt rows width leaves steps threads views leaf_root leaf_instrs dot_id col_id val_id
      final_root final_epilogue final_sum_id final_val_id = Some prog /\
    text = osrpc_print_body leaves threads prog /\
    forall bo tc,
      bridge_safe (ring_st0g osrpc_slots threads) (solo (bk_trace threads bo tc prog)) /\
      thread_settled (bk_trace threads bo tc prog).
Proof.
  intros rows width leaves steps threads views leaf_root leaf_instrs dot_id col_id val_id
         final_root final_epilogue final_sum_id final_val_id text H.
  unfold osrpc_try_body in H.
  set (po := osrpc_prog_opt rows width leaves steps threads views leaf_root leaf_instrs dot_id col_id val_id
              final_root final_epilogue final_sum_id final_val_id) in *.
  destruct po as [prog|] eqn:Ep; [|discriminate].
  destruct (osrpc_gateb rows width leaves threads views prog) eqn:Eg; [|discriminate].
  injection H as <-. exists prog. split; [reflexivity|]. split; [reflexivity|].
  unfold osrpc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (osrpc_gate_one_role rows width leaves threads views prog Eg).
Qed.
