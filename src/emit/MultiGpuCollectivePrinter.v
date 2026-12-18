(** * Printing multi-GPU NVLink collective primitives (Layer 2 — Kcert.Emit)

    Structured PTX instruction sequences and MLIR [llvm.inline_asm] printers for
    the coarse sync-point operations in [Kcert.Spec.machine.CollectiveSyncModel]:
    - [.sys] scoped signal release ([st.release.sys.global.u32]) and monotonic
      epoch acquire spin-wait ([ld.acquire.sys.global.u32] + [setp.lt.u32] +
      branch loop, handling shifted [launch_gen * E + ep])
    - System-scope fence ([fence.acq_rel.sys])
    - Hopper TMA async drain ([cp.async.bulk.commit_group] +
      [cp.async.bulk.wait_group 0] + [fence.proxy.async]) fixing the Hopper
      TMA GMEM store visibility trap
    - Intra-GPU settlement: [SettleCta] -> [bar.sync 0;] and
      [SettleGrid] -> directly reusing [GridBarrierPrinter.grid_barrier_asm] /
      [GridBarrierPrinter.grid_barrier_text]
    - NVLink P2P symmetric peer load / add / push store helpers
    - Checked op-level printers refusing any non-[ScopeSys] cross-GPU sync

    Untrusted printer (Layer 2), mirroring [GridBarrierPrinter.v], with
    zero-axiom hygiene and correspondence theorems proved below.
    Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Emit Require Import NormalizedPrinter GridBarrierPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Structured PTX Instruction Model for Multi-GPU Collectives *)

Inductive mgpu_u32_reg : Type :=
| MgpuSigReg
| MgpuValReg
| MgpuPeerReg
| MgpuLocReg
| MgpuSumReg.

Inductive mgpu_pred_reg : Type :=
| MgpuPredReg.

Inductive mgpu_label : Type :=
| MgpuWaitLabel.

Inductive mgpu_ptx_instr : Type :=
| MgpuStReleaseSys (ptr_op val_op : string)
| MgpuLdAcquireSys (dst : mgpu_u32_reg) (ptr_op : string)
| MgpuSetpLtU32 (pred : mgpu_pred_reg) (lhs : mgpu_u32_reg) (rhs_op : string)
| MgpuBraIf (pred : mgpu_pred_reg) (lbl : mgpu_label)
| MgpuFenceAcqRelSys
| MgpuCpAsyncBulkCommitGroup
| MgpuCpAsyncBulkWaitGroup (n : nat)
| MgpuFenceProxyAsync
| MgpuFenceProxyAsyncShared
| MgpuBarSync (id : nat)
| MgpuLdGlobalU32 (dst : mgpu_u32_reg) (ptr_op : string)
| MgpuStGlobalU32 (ptr_op : string) (src : mgpu_u32_reg)
| MgpuAddU32 (dst lhs rhs : mgpu_u32_reg)
| MgpuExit.

Definition mgpu_ptx_line : Type := option mgpu_label * mgpu_ptx_instr.

Definition mgpu_u32_reg_text (r : mgpu_u32_reg) : string :=
  match r with
  | MgpuSigReg => "%ksig"
  | MgpuValReg => "%kval"
  | MgpuPeerReg => "%kpeer"
  | MgpuLocReg => "%kloc"
  | MgpuSumReg => "%ksum"
  end.

Definition mgpu_pred_reg_text (p : mgpu_pred_reg) : string :=
  match p with
  | MgpuPredReg => "%kp"
  end.

Definition mgpu_label_text (l : mgpu_label) : string :=
  match l with
  | MgpuWaitLabel => "KMGPU_WAIT"
  end.

Definition mgpu_scope_suffix (sc : sync_scope) : string :=
  match sc with
  | ScopeCta => "cta"
  | ScopeCluster => "cluster"
  | ScopeGpu => "gpu"
  | ScopeSys => "sys"
  end.

Definition mgpu_nat_text (n : nat) : string :=
  normalized_decimal (Z.of_nat n).

Definition mgpu_instr_text (i : mgpu_ptx_instr) : string :=
  match i with
  | MgpuStReleaseSys ptr_op val_op =>
      "st.release." ++ mgpu_scope_suffix ScopeSys ++ ".global.u32 [" ++ ptr_op ++ "], " ++ val_op
  | MgpuLdAcquireSys dst ptr_op =>
      "ld.acquire." ++ mgpu_scope_suffix ScopeSys ++ ".global.u32 " ++ mgpu_u32_reg_text dst ++ ", [" ++ ptr_op ++ "]"
  | MgpuSetpLtU32 pred lhs rhs_op =>
      "setp.lt.u32 " ++ mgpu_pred_reg_text pred ++ ", " ++
      mgpu_u32_reg_text lhs ++ ", " ++ rhs_op
  | MgpuBraIf pred lbl =>
      "@" ++ mgpu_pred_reg_text pred ++ " bra " ++ mgpu_label_text lbl
  | MgpuFenceAcqRelSys =>
      "fence.acq_rel." ++ mgpu_scope_suffix ScopeSys
  | MgpuCpAsyncBulkCommitGroup =>
      "cp.async.bulk.commit_group"
  | MgpuCpAsyncBulkWaitGroup n =>
      "cp.async.bulk.wait_group " ++ mgpu_nat_text n
  | MgpuFenceProxyAsync =>
      "fence.proxy.async.global"
  | MgpuFenceProxyAsyncShared =>
      "fence.proxy.async.shared::cta"
  | MgpuBarSync id =>
      "bar.sync " ++ mgpu_nat_text id
  | MgpuLdGlobalU32 dst ptr_op =>
      "ld.global.u32 " ++ mgpu_u32_reg_text dst ++ ", [" ++ ptr_op ++ "]"
  | MgpuStGlobalU32 ptr_op src =>
      "st.global.u32 [" ++ ptr_op ++ "], " ++ mgpu_u32_reg_text src
  | MgpuAddU32 dst lhs rhs =>
      "add.u32 " ++ mgpu_u32_reg_text dst ++ ", " ++
      mgpu_u32_reg_text lhs ++ ", " ++ mgpu_u32_reg_text rhs
  | MgpuExit =>
      "exit"
  end.

Definition mgpu_line_text (line : mgpu_ptx_line) : string :=
  match fst line with
  | Some l => mgpu_label_text l ++ ": "
  | None => ""
  end ++ mgpu_instr_text (snd line) ++ ";".

Definition mgpu_join_lines (lines : list mgpu_ptx_line) : string :=
  normalized_join " " (map mgpu_line_text lines).

Definition mgpu_block_text (preds : list mgpu_pred_reg) (u32s : list mgpu_u32_reg)
    (lines : list mgpu_ptx_line) : string :=
  let pred_decl :=
    match preds with
    | [] => ""
    | _ => ".reg .pred " ++ normalized_join ", " (map mgpu_pred_reg_text preds) ++ "; "
    end in
  let u32_decl :=
    match u32s with
    | [] => ""
    | _ => ".reg .u32 " ++ normalized_join ", " (map mgpu_u32_reg_text u32s) ++ "; "
    end in
  "{ " ++ pred_decl ++ u32_decl ++ mgpu_join_lines lines ++ " }".

(** ** 2. Canonical PTX Sequences and MLIR [llvm.inline_asm] Snippets *)

(** *** 2a. [.sys] Signal Release *)

Definition mgpu_sys_release_prog : list mgpu_ptx_line :=
  [(None, MgpuStReleaseSys "$0" "$1")].

Definition mgpu_sys_release_asm : string :=
  mgpu_join_lines mgpu_sys_release_prog.

Definition mgpu_sys_release_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_sys_release_asm ++
  """, ""l,r,~{memory}"" %kmgpu_sig_ptr, %kmgpu_epoch : (!llvm.ptr<1>, i32) -> ()" ++
  normalized_newline.

(** *** 2b. [.sys] Signal Acquire Spin-Wait (handles monotonic & shifted epochs) *)

Definition mgpu_sys_acquire_prog : list mgpu_ptx_line :=
  [(Some MgpuWaitLabel, MgpuLdAcquireSys MgpuSigReg "$0");
   (None, MgpuSetpLtU32 MgpuPredReg MgpuSigReg "$1");
   (None, MgpuBraIf MgpuPredReg MgpuWaitLabel)].

Definition mgpu_sys_acquire_asm : string :=
  mgpu_block_text [MgpuPredReg] [MgpuSigReg] mgpu_sys_acquire_prog.

Definition mgpu_sys_acquire_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_sys_acquire_asm ++
  """, ""l,r,~{memory}"" %kmgpu_peer_sig_ptr, %kmgpu_epoch : (!llvm.ptr<1>, i32) -> ()" ++
  normalized_newline.

(** Shifted cross-launch epoch formatting helper (links to [PtxMultiGpuPremises.shifted_epoch]). *)
Definition mgpu_shifted_epoch_text (launch_gen max_ep ep : nat) : string :=
  mgpu_nat_text (shifted_epoch launch_gen max_ep ep).

(** *** 2c. System Fence *)

Definition mgpu_sys_fence_prog : list mgpu_ptx_line :=
  [(None, MgpuFenceAcqRelSys)].

Definition mgpu_sys_fence_asm : string :=
  mgpu_join_lines mgpu_sys_fence_prog.

Definition mgpu_sys_fence_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_sys_fence_asm ++
  """, ""~{memory}"" : () -> ()" ++
  normalized_newline.

(** *** 2d. Hopper TMA Async Drain (commit + wait_group 0 + fence.proxy.async) *)

Definition mgpu_tma_async_drain_prog : list mgpu_ptx_line :=
  [(None, MgpuCpAsyncBulkCommitGroup);
   (None, MgpuCpAsyncBulkWaitGroup 0);
   (None, MgpuFenceProxyAsync)].

Definition mgpu_tma_async_drain_asm : string :=
  mgpu_join_lines mgpu_tma_async_drain_prog.

Definition mgpu_tma_async_drain_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_tma_async_drain_asm ++
  """, ""~{memory}"" : () -> ()" ++
  normalized_newline.

Definition mgpu_tma_smem_proxy_fence_prog : list mgpu_ptx_line :=
  [(None, MgpuFenceProxyAsyncShared)].

Definition mgpu_tma_smem_proxy_fence_asm : string :=
  mgpu_join_lines mgpu_tma_smem_proxy_fence_prog.

Definition mgpu_tma_smem_proxy_fence_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_tma_smem_proxy_fence_asm ++
  """, ""~{memory}"" : () -> ()" ++
  normalized_newline.

(** *** 2e. Intra-GPU Settlement (CTA barrier vs. cooperative grid barrier) *)

Definition mgpu_cta_settle_prog : list mgpu_ptx_line :=
  [(None, MgpuBarSync 0)].

Definition mgpu_cta_settle_asm : string :=
  mgpu_join_lines mgpu_cta_settle_prog.

Definition mgpu_cta_settle_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_cta_settle_asm ++
  """, ""~{memory}"" : () -> ()" ++
  normalized_newline.

Definition mgpu_settle_asm (kind : settle_scope) : string :=
  match kind with
  | SettleCta => mgpu_cta_settle_asm
  | SettleGrid => grid_barrier_asm
  end.

Definition mgpu_settle_text (kind : settle_scope) : string :=
  match kind with
  | SettleCta => mgpu_cta_settle_text
  | SettleGrid => grid_barrier_text
  end.

(** *** 2f. NVLink P2P Symmetric Peer Load / Add / Push Store Helpers *)

Definition mgpu_remote_copy_prog : list mgpu_ptx_line :=
  [(None, MgpuLdGlobalU32 MgpuValReg "$0");
   (None, MgpuStGlobalU32 "$1" MgpuValReg)].

Definition mgpu_remote_copy_asm : string :=
  mgpu_block_text [] [MgpuValReg] mgpu_remote_copy_prog.

Definition mgpu_remote_copy_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_remote_copy_asm ++
  """, ""l,l,~{memory}"" %kmgpu_peer_ptr, %kmgpu_dst_ptr : (!llvm.ptr<1>, !llvm.ptr<1>) -> ()" ++
  normalized_newline.

Definition mgpu_remote_add_prog : list mgpu_ptx_line :=
  [(None, MgpuLdGlobalU32 MgpuPeerReg "$0");
   (None, MgpuLdGlobalU32 MgpuLocReg "$1");
   (None, MgpuAddU32 MgpuSumReg MgpuLocReg MgpuPeerReg);
   (None, MgpuStGlobalU32 "$2" MgpuSumReg)].

Definition mgpu_remote_add_asm : string :=
  mgpu_block_text [] [MgpuPeerReg; MgpuLocReg; MgpuSumReg] mgpu_remote_add_prog.

Definition mgpu_remote_add_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_remote_add_asm ++
  """, ""l,l,l,~{memory}"" %kmgpu_peer_ptr, %kmgpu_local_ptr, %kmgpu_dst_ptr : (!llvm.ptr<1>, !llvm.ptr<1>, !llvm.ptr<1>) -> ()" ++
  normalized_newline.

Definition mgpu_remote_write_prog : list mgpu_ptx_line :=
  [(None, MgpuLdGlobalU32 MgpuValReg "$0");
   (None, MgpuStGlobalU32 "$1" MgpuValReg)].

Definition mgpu_remote_write_asm : string :=
  mgpu_block_text [] [MgpuValReg] mgpu_remote_write_prog.

Definition mgpu_remote_write_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_remote_write_asm ++
  """, ""l,l,~{memory}"" %kmgpu_local_ptr, %kmgpu_peer_dst_ptr : (!llvm.ptr<1>, !llvm.ptr<1>) -> ()" ++
  normalized_newline.

Definition mgpu_exit_asm : string :=
  mgpu_join_lines [(None, MgpuExit)].

Definition mgpu_exit_text : string :=
  "      llvm.inline_asm has_side_effects """ ++ mgpu_exit_asm ++
  """, ""~{memory}"" : () -> ()" ++
  normalized_newline.

(** ** 3. Scope-Checked Guards and Coarse-Op Printers *)

Definition print_sys_release_checked (sc : sync_scope) : option string :=
  match sc with
  | ScopeSys => Some mgpu_sys_release_asm
  | _ => None
  end.

Definition print_sys_acquire_checked (sc : sync_scope) : option string :=
  match sc with
  | ScopeSys => Some mgpu_sys_acquire_asm
  | _ => None
  end.

Definition print_sys_fence_checked (sc : sync_scope) : option string :=
  match sc with
  | ScopeSys => Some mgpu_sys_fence_asm
  | _ => None
  end.

Definition print_sys_sync_checked (sc : sync_scope) : option (string * string) :=
  match sc with
  | ScopeSys => Some (mgpu_sys_release_asm, mgpu_sys_acquire_asm)
  | _ => None
  end.

Definition print_coarse_op_ptx (op : coarse_op) : string :=
  match op with
  | CLocalPhase _ _ _ true =>
      "// local async phase (Hopper TMA bulk stores; drain with CAsyncDrain)"
  | CLocalPhase _ _ _ false =>
      "// local generic phase"
  | CAsyncDrain =>
      mgpu_tma_async_drain_asm
  | CGpuSettle kind _ _ =>
      mgpu_settle_asm kind
  | CSysRelease sc _ _ =>
      match print_sys_release_checked sc with
      | Some asm => asm
      | None => "// REJECTED: non-sys scope release"
      end
  | CSysAcquire sc _ _ _ =>
      match print_sys_acquire_checked sc with
      | Some asm => asm
      | None => "// REJECTED: non-sys scope acquire"
      end
  | CRemoteCopy _ _ _ =>
      mgpu_remote_copy_asm
  | CRemoteAdd _ _ _ _ =>
      mgpu_remote_add_asm
  | CRemoteWrite _ _ _ =>
      mgpu_remote_write_asm
  | CExit =>
      mgpu_exit_asm
  end.

Definition print_coarse_op_ptx_checked (op : coarse_op) : option string :=
  match op with
  | CLocalPhase _ _ _ _ => Some (print_coarse_op_ptx op)
  | CAsyncDrain => Some mgpu_tma_async_drain_asm
  | CGpuSettle kind _ _ => Some (mgpu_settle_asm kind)
  | CSysRelease sc _ _ => print_sys_release_checked sc
  | CSysAcquire sc _ _ _ => print_sys_acquire_checked sc
  | CRemoteCopy _ _ _ => Some mgpu_remote_copy_asm
  | CRemoteAdd _ _ _ _ => Some mgpu_remote_add_asm
  | CRemoteWrite _ _ _ => Some mgpu_remote_write_asm
  | CExit => Some mgpu_exit_asm
  end.

Definition print_coarse_op_mlir_checked (op : coarse_op) : option string :=
  match op with
  | CLocalPhase _ _ _ true =>
      Some ("      // local async phase (Hopper TMA bulk stores)" ++ normalized_newline)
  | CLocalPhase _ _ _ false =>
      Some ("      // local generic phase" ++ normalized_newline)
  | CAsyncDrain => Some mgpu_tma_async_drain_text
  | CGpuSettle kind _ _ => Some (mgpu_settle_text kind)
  | CSysRelease sc _ _ =>
      match sc with ScopeSys => Some mgpu_sys_release_text | _ => None end
  | CSysAcquire sc _ _ _ =>
      match sc with ScopeSys => Some mgpu_sys_acquire_text | _ => None end
  | CRemoteCopy _ _ _ => Some mgpu_remote_copy_text
  | CRemoteAdd _ _ _ _ => Some mgpu_remote_add_text
  | CRemoteWrite _ _ _ => Some mgpu_remote_write_text
  | CExit => Some mgpu_exit_text
  end.

(** ** 4. Zero-Axiom Hygiene and Correspondence Theorems *)

Theorem print_sys_sync_rejects_non_sys : forall sc,
  sc <> ScopeSys ->
  print_sys_release_checked sc = None /\ print_sys_acquire_checked sc = None.
Proof.
  intros sc Hneq.
  destruct sc; try (split; reflexivity).
  exfalso. apply Hneq. reflexivity.
Qed.

Theorem print_sys_sync_checked_rejects_non_sys : forall sc,
  sc <> ScopeSys ->
  print_sys_sync_checked sc = None.
Proof.
  intros sc Hneq.
  destruct sc; try reflexivity.
  exfalso. apply Hneq. reflexivity.
Qed.

Theorem print_sys_fence_rejects_non_sys : forall sc,
  sc <> ScopeSys ->
  print_sys_fence_checked sc = None.
Proof.
  intros sc Hneq.
  destruct sc; try reflexivity.
  exfalso. apply Hneq. reflexivity.
Qed.

Theorem sys_release_asm_exact :
  mgpu_sys_release_asm = "st.release.sys.global.u32 [$0], $1;".
Proof.
  reflexivity.
Qed.

Theorem sys_acquire_asm_exact :
  mgpu_sys_acquire_asm =
  "{ .reg .pred %kp; .reg .u32 %ksig; KMGPU_WAIT: ld.acquire.sys.global.u32 %ksig, [$0]; setp.lt.u32 %kp, %ksig, $1; @%kp bra KMGPU_WAIT; }".
Proof.
  reflexivity.
Qed.

Theorem sys_fence_asm_exact :
  mgpu_sys_fence_asm = "fence.acq_rel.sys;".
Proof.
  reflexivity.
Qed.

Theorem tma_async_drain_exact :
  mgpu_tma_async_drain_asm =
  "cp.async.bulk.commit_group; cp.async.bulk.wait_group 0; fence.proxy.async.global;".
Proof.
  reflexivity.
Qed.

Theorem tma_smem_proxy_fence_exact :
  mgpu_tma_smem_proxy_fence_asm = "fence.proxy.async.shared::cta;".
Proof.
  reflexivity.
Qed.

Theorem tma_async_drain_contains_commit_wait_fence :
  exists p1 p2 p3 p4 : string,
    mgpu_tma_async_drain_asm =
      p1 ++ "cp.async.bulk.commit_group" ++ p2 ++
      "cp.async.bulk.wait_group 0" ++ p3 ++
      "fence.proxy.async" ++ p4.
Proof.
  exists "", "; ", "; ", ".global;".
  reflexivity.
Qed.

Theorem settle_grid_reuses_grid_barrier :
  mgpu_settle_asm SettleGrid = grid_barrier_asm.
Proof.
  reflexivity.
Qed.

Theorem settle_grid_text_reuses_grid_barrier :
  mgpu_settle_text SettleGrid = grid_barrier_text.
Proof.
  reflexivity.
Qed.

Theorem settle_cta_is_bar_sync_0 :
  mgpu_settle_asm SettleCta = "bar.sync 0;".
Proof.
  reflexivity.
Qed.

Theorem print_coarse_op_checked_succeeds_for_sys_scoped : forall ops,
  ops_sys_scoped ops ->
  Forall (fun op => exists asm, print_coarse_op_ptx_checked op = Some asm) ops.
Proof.
  intros ops Hsys.
  induction Hsys as [| op rest Hop Hrest IH].
  - constructor.
  - constructor; [| exact IH].
    destruct op; cbn in Hop |- *; try (eexists; reflexivity);
      subst; eexists; reflexivity.
Qed.
