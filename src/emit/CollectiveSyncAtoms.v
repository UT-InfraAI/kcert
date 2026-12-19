(** * Minimal-TCB Structured Sync Atom Serializer & AST Sync Manifest (Layer 2 — Kcert.Emit)

    Tiny, single-source-of-truth trusted serializer (~90 LOC core) for ALL
    multi-GPU synchronization, intra-GPU settlement, Hopper async-proxy fence,
    and collective exit-bracket MLIR instructions:
    - Structured MLIR statement AST ([mlir_stmt]) cleanly separating
      synchronization atoms ([MsSyncAtom]) and control flow ([MsFor], [MsIf])
      from non-sync local compute / address arithmetic ([MsRawLocal]).
    - Direct structural manifest extraction ([extract_sync_manifest]) over the
      ACTUAL emitted [list mlir_stmt] (non-tautological!) plus JSON serializer
      ([sync_manifest_to_json]) for independent PTX/SASS translation validation.
    - [render_sync_atom] dispatches EXCLUSIVELY through
      [MultiGpuCollectivePrinter], guaranteeing [.sys] release/acquire,
      [bar.sync 0], [GridBarrier], [fence.proxy.async.global], and
      [fence.proxy.async.shared::cta].

    Zero custom axioms. Zero [Admitted]. Strict Layer 2 ([Kcert.Emit]) compliance. *)

From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.machine Require Import CollectiveSyncModel.
From Kcert.Emit Require Import NormalizedPrinter MultiGpuCollectivePrinter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Structured Sync Atoms & MLIR Statement AST *)

Inductive sync_atom : Type :=
| SaAsyncProxyFence (is_hopper_tma : bool)
| SaAsyncProxyFenceShared
| SaGpuSettle (scope : settle_scope)
| SaSysRelease (sig_ssa ep_ssa : string)
| SaSysAcquire (sig_ssa ep_ssa : string)
| SaExitRelease (sig_ssa ep_ssa : string)
| SaExitAcquire (sig_ssa ep_ssa : string)
| SaIbgdaPutNbi (dst_ptr src_ptr nbytes_val pe_val : string)
| SaIbgdaQuiet
| SaIbgdaSignal (sig_ptr epoch_val sig_op_val pe_val : string)
| SaIbgdaSysAcquire (sig_ptr epoch_val : string).

Inductive mlir_stmt : Type :=
| MsSyncAtom (a : sync_atom)
| MsFor (loop_header : string) (body : list mlir_stmt)
| MsIf (cond_header : string) (then_body else_body : list mlir_stmt)
| MsRawLocal (code : string).

(** ** 2. Tiny Trusted Atomic Serializer (Dispatches Exclusively via [MultiGpuCollectivePrinter]) *)

(** Native 64-bit [.sys] acquire spin-wait PTX for multi-node IBGDA ([P_M4]). *)
Definition ibgda_sys_acquire_u64_asm : string :=
  "{ .reg .pred %kp; .reg .u64 %ksig; KIBGDA_WAIT: ld.acquire.sys.global.u64 %ksig, [$0]; setp.lt.u64 %kp, %ksig, $1; @%kp bra KIBGDA_WAIT; }".

Definition render_sync_atom (a : sync_atom) : string :=
  match a with
  | SaAsyncProxyFence true =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_tma_async_drain_asm ++
      """, ""~{memory}"" : () -> ()"
  | SaAsyncProxyFence false => ""
  | SaAsyncProxyFenceShared =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_tma_smem_proxy_fence_asm ++
      """, ""~{memory}"" : () -> ()"
  | SaGpuSettle SettleCta =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_settle_asm SettleCta ++
      """, ""~{memory}"" : () -> ()"
  | SaGpuSettle SettleGrid =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_settle_asm SettleGrid ++
      """, ""l,~{memory}"" %kgrid_p : (!llvm.ptr<1>) -> ()"
  | SaSysRelease sig_ssa ep_ssa
  | SaExitRelease sig_ssa ep_ssa =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_sys_release_asm ++
      """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()"
  | SaSysAcquire sig_ssa ep_ssa
  | SaExitAcquire sig_ssa ep_ssa =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_sys_acquire_asm ++
      """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()"
  | SaIbgdaPutNbi dst_ptr src_ptr nbytes_val pe_val =>
      "llvm.call @kcert_ibgda_putmem_nbi_block(" ++ dst_ptr ++ ", " ++ src_ptr ++ ", " ++
      nbytes_val ++ ", " ++ pe_val ++ ") : (!llvm.ptr, !llvm.ptr, i64, i32) -> ()"
  | SaIbgdaQuiet =>
      "llvm.call @kcert_ibgda_quiet() : () -> ()"
  | SaIbgdaSignal sig_ptr epoch_val sig_op_val pe_val =>
      "llvm.call @kcert_ibgda_signal_op(" ++ sig_ptr ++ ", " ++ epoch_val ++ ", " ++
      sig_op_val ++ ", " ++ pe_val ++ ") : (!llvm.ptr, i64, i32, i32) -> ()"
  | SaIbgdaSysAcquire sig_ptr epoch_val =>
      "llvm.inline_asm has_side_effects """ ++ ibgda_sys_acquire_u64_asm ++
      """, ""l,l,~{memory}"" " ++ sig_ptr ++ ", " ++ epoch_val ++ " : (!llvm.ptr<1>, i64) -> ()"
  end.

Definition render_sync_atom_line (indent : string) (a : sync_atom) : string :=
  let s := render_sync_atom a in
  match s with
  | EmptyString => ""
  | _ => indent ++ s ++ normalized_newline
  end.

Fixpoint render_mlir_stmt_indented (indent : string) (st : mlir_stmt) {struct st} : string :=
  let fix go (ind : string) (xs : list mlir_stmt) {struct xs} : string :=
    match xs with
    | [] => ""
    | s :: rest => render_mlir_stmt_indented ind s ++ go ind rest
    end in
  let ind2 := indent ++ "  " in
  match st with
  | MsSyncAtom a => render_sync_atom_line indent a
  | MsFor hdr body =>
      indent ++ hdr ++ " {" ++ normalized_newline ++
      go ind2 body ++
      indent ++ "}" ++ normalized_newline
  | MsIf hdr tb eb =>
      match eb with
      | [] =>
          indent ++ hdr ++ " {" ++ normalized_newline ++
          go ind2 tb ++
          indent ++ "}" ++ normalized_newline
      | _ =>
          indent ++ hdr ++ " {" ++ normalized_newline ++
          go ind2 tb ++
          indent ++ "} else {" ++ normalized_newline ++
          go ind2 eb ++
          indent ++ "}" ++ normalized_newline
      end
  | MsRawLocal code => code
  end.

Fixpoint render_mlir_stmts_indented (indent : string) (stmts : list mlir_stmt) : string :=
  match stmts with
  | [] => ""
  | s :: rest => render_mlir_stmt_indented indent s ++ render_mlir_stmts_indented indent rest
  end.

Definition render_mlir_stmts (stmts : list mlir_stmt) : string :=
  render_mlir_stmts_indented "      " stmts.

(** ** 3. Non-Tautological Sync Manifest Extraction Over the Emitted AST *)

Inductive sync_manifest_entry : Type :=
| SmAsyncFence
| SmAsyncFenceShared
| SmGpuSettle (scope : settle_scope)
| SmSysRelease
| SmSysAcquire
| SmExitRelease
| SmExitAcquire
| SmeIbgdaPutNbi
| SmeIbgdaQuiet
| SmeIbgdaSignal
| SmeIbgdaSysAcquire
| SmLoop (entries : list sync_manifest_entry)
| SmBranch (then_e else_e : list sync_manifest_entry).

Definition sync_atom_to_manifest (a : sync_atom) : list sync_manifest_entry :=
  match a with
  | SaAsyncProxyFence true => [SmAsyncFence]
  | SaAsyncProxyFence false => []
  | SaAsyncProxyFenceShared => [SmAsyncFenceShared]
  | SaGpuSettle sc => [SmGpuSettle sc]
  | SaSysRelease _ _ => [SmSysRelease]
  | SaSysAcquire _ _ => [SmSysAcquire]
  | SaExitRelease _ _ => [SmExitRelease]
  | SaExitAcquire _ _ => [SmExitAcquire]
  | SaIbgdaPutNbi _ _ _ _ => [SmeIbgdaPutNbi]
  | SaIbgdaQuiet => [SmeIbgdaQuiet]
  | SaIbgdaSignal _ _ _ _ => [SmeIbgdaSignal]
  | SaIbgdaSysAcquire _ _ => [SmeIbgdaSysAcquire]
  end.

Fixpoint extract_sync_manifest_stmt (st : mlir_stmt) {struct st} : list sync_manifest_entry :=
  let fix go (xs : list mlir_stmt) {struct xs} : list sync_manifest_entry :=
    match xs with
    | [] => []
    | s :: rest => app (extract_sync_manifest_stmt s) (go rest)
    end in
  match st with
  | MsSyncAtom a => sync_atom_to_manifest a
  | MsFor _ body =>
      match go body with
      | [] => []
      | es => [SmLoop es]
      end
  | MsIf _ tb eb =>
      let te := go tb in
      let ee := go eb in
      match te, ee with
      | [], [] => []
      | _, _ => [SmBranch te ee]
      end
  | MsRawLocal _ => []
  end.

Fixpoint extract_sync_manifest (stmts : list mlir_stmt) : list sync_manifest_entry :=
  match stmts with
  | [] => []
  | s :: rest => app (extract_sync_manifest_stmt s) (extract_sync_manifest rest)
  end.

Lemma extract_sync_manifest_app : forall s1 s2,
  extract_sync_manifest (app s1 s2) =
  app (extract_sync_manifest s1) (extract_sync_manifest s2).
Proof.
  induction s1 as [|s rest IH]; intros s2; cbn; [reflexivity |].
  rewrite IH, app_assoc. reflexivity.
Qed.

Lemma extract_sync_manifest_concat : forall ss,
  extract_sync_manifest (List.concat ss) =
  List.concat (map extract_sync_manifest ss).
Proof.
  induction ss as [|s rest IH]; cbn; [reflexivity |].
  rewrite extract_sync_manifest_app, IH. reflexivity.
Qed.

Lemma extract_sync_manifest_raw_local : forall code,
  extract_sync_manifest [MsRawLocal code] = [].
Proof. reflexivity. Qed.

Lemma extract_sync_manifest_atom : forall a,
  extract_sync_manifest [MsSyncAtom a] = sync_atom_to_manifest a.
Proof. intro a. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma extract_sync_manifest_stmt_go_eq : forall xs,
  (fix go (l : list mlir_stmt) : list sync_manifest_entry :=
     match l with
     | [] => []
     | s :: rest => app (extract_sync_manifest_stmt s) (go rest)
     end) xs = extract_sync_manifest xs.
Proof.
  induction xs as [|s rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma extract_sync_manifest_for : forall hdr body,
  extract_sync_manifest [MsFor hdr body] =
  match extract_sync_manifest body with
  | [] => []
  | es => [SmLoop es]
  end.
Proof.
  intros hdr body. cbn [extract_sync_manifest extract_sync_manifest_stmt].
  rewrite extract_sync_manifest_stmt_go_eq, app_nil_r. reflexivity.
Qed.

Lemma extract_sync_manifest_if : forall hdr tb eb,
  extract_sync_manifest [MsIf hdr tb eb] =
  match extract_sync_manifest tb, extract_sync_manifest eb with
  | [], [] => []
  | te, ee => [SmBranch te ee]
  end.
Proof.
  intros hdr tb eb. cbn [extract_sync_manifest extract_sync_manifest_stmt].
  rewrite app_nil_r.
  replace ((fix go (xs : list mlir_stmt) : list sync_manifest_entry :=
             match xs with
             | [] => []
             | s :: rest => app (extract_sync_manifest_stmt s) (go rest)
             end) tb) with (extract_sync_manifest tb)
    by (symmetry; apply extract_sync_manifest_stmt_go_eq).
  replace ((fix go (xs : list mlir_stmt) : list sync_manifest_entry :=
             match xs with
             | [] => []
             | s :: rest => app (extract_sync_manifest_stmt s) (go rest)
             end) eb) with (extract_sync_manifest eb)
    by (symmetry; apply extract_sync_manifest_stmt_go_eq).
  destruct (extract_sync_manifest tb); destruct (extract_sync_manifest eb); reflexivity.
Qed.

(** ** 4. Clean JSON Serialization of [list sync_manifest_entry] *)

Definition qstr (s : string) : string := """" ++ s ++ """".

Fixpoint sync_manifest_entry_to_json (e : sync_manifest_entry) {struct e} : string :=
  let fix go_list (xs : list sync_manifest_entry) {struct xs} : list string :=
    match xs with
    | [] => []
    | x :: rest => sync_manifest_entry_to_json x :: go_list rest
    end in
  let arr (xs : list sync_manifest_entry) : string :=
    "[" ++ normalized_join "," (go_list xs) ++ "]" in
  match e with
  | SmAsyncFence =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "async_fence" ++ "}"
  | SmAsyncFenceShared =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "async_fence_shared" ++ "}"
  | SmGpuSettle SettleCta =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "gpu_settle_cta" ++ "}"
  | SmGpuSettle SettleGrid =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "gpu_settle_grid" ++ "}"
  | SmSysRelease =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "sys_release" ++ "}"
  | SmSysAcquire =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "sys_acquire" ++ "}"
  | SmExitRelease =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "exit_release" ++ "}"
  | SmExitAcquire =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "exit_acquire" ++ "}"
  | SmeIbgdaPutNbi =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_put_nbi" ++ "}"
  | SmeIbgdaQuiet =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_quiet" ++ "}"
  | SmeIbgdaSignal =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_signal" ++ "}"
  | SmeIbgdaSysAcquire =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_sys_acquire" ++ "}"
  | SmLoop entries =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "loop" ++ "," ++ qstr "entries" ++ ":" ++ arr entries ++ "}"
  | SmBranch te ee =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "branch" ++ "," ++
             qstr "then" ++ ":" ++ arr te ++ "," ++
             qstr "else" ++ ":" ++ arr ee ++ "}"
  end.

Definition sync_manifest_to_json (entries : list sync_manifest_entry) : string :=
  "[" ++ normalized_join "," (map sync_manifest_entry_to_json entries) ++ "]".

(** ** 5. Atomic Serializer Correspondence Theorems (Closed Under Global Context) *)

Theorem render_sync_atom_sys_release_uses_sys : forall sig_ssa ep_ssa,
  exists p1 p2 : string,
    render_sync_atom (SaSysRelease sig_ssa ep_ssa) =
    p1 ++ "st.release.sys.global.u32" ++ p2.
Proof.
  intros sig_ssa ep_ssa.
  exists "llvm.inline_asm has_side_effects """,
         (" [$0], $1;" ++ """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()").
  reflexivity.
Qed.

Theorem render_sync_atom_exit_release_uses_sys : forall sig_ssa ep_ssa,
  exists p1 p2 : string,
    render_sync_atom (SaExitRelease sig_ssa ep_ssa) =
    p1 ++ "st.release.sys.global.u32" ++ p2.
Proof.
  intros sig_ssa ep_ssa.
  exists "llvm.inline_asm has_side_effects """,
         (" [$0], $1;" ++ """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()").
  reflexivity.
Qed.

Theorem render_sync_atom_sys_acquire_uses_sys : forall sig_ssa ep_ssa,
  exists p1 p2 : string,
    render_sync_atom (SaSysAcquire sig_ssa ep_ssa) =
    p1 ++ "ld.acquire.sys.global.u32" ++ p2.
Proof.
  intros sig_ssa ep_ssa.
  exists "llvm.inline_asm has_side_effects ""{ .reg .pred %kp; .reg .u32 %ksig; KMGPU_WAIT: ",
         (" %ksig, [$0]; setp.lt.u32 %kp, %ksig, $1; @%kp bra KMGPU_WAIT; }" ++
          """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()").
  reflexivity.
Qed.

Theorem render_sync_atom_exit_acquire_uses_sys : forall sig_ssa ep_ssa,
  exists p1 p2 : string,
    render_sync_atom (SaExitAcquire sig_ssa ep_ssa) =
    p1 ++ "ld.acquire.sys.global.u32" ++ p2.
Proof.
  intros sig_ssa ep_ssa.
  exists "llvm.inline_asm has_side_effects ""{ .reg .pred %kp; .reg .u32 %ksig; KMGPU_WAIT: ",
         (" %ksig, [$0]; setp.lt.u32 %kp, %ksig, $1; @%kp bra KMGPU_WAIT; }" ++
          """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()").
  reflexivity.
Qed.

Theorem render_sync_atom_tma_fence_uses_global :
  exists p1 p2 : string,
    render_sync_atom (SaAsyncProxyFence true) =
    p1 ++ "fence.proxy.async.global;" ++ p2.
Proof.
  exists "llvm.inline_asm has_side_effects ""cp.async.bulk.commit_group; cp.async.bulk.wait_group 0; ",
         """, ""~{memory}"" : () -> ()".
  reflexivity.
Qed.

Theorem render_sync_atom_smem_fence_uses_shared_cta :
  exists p1 p2 : string,
    render_sync_atom SaAsyncProxyFenceShared =
    p1 ++ "fence.proxy.async.shared::cta;" ++ p2.
Proof.
  exists "llvm.inline_asm has_side_effects """,
         """, ""~{memory}"" : () -> ()".
  reflexivity.
Qed.

Theorem render_sync_atom_settle_cta_uses_bar0 :
  exists p1 p2 : string,
    render_sync_atom (SaGpuSettle SettleCta) =
    p1 ++ "bar.sync 0;" ++ p2.
Proof.
  exists "llvm.inline_asm has_side_effects """,
         """, ""~{memory}"" : () -> ()".
  reflexivity.
Qed.

Theorem render_sync_atom_ibgda_quiet_calls_quiet :
  render_sync_atom SaIbgdaQuiet = "llvm.call @kcert_ibgda_quiet() : () -> ()".
Proof. reflexivity. Qed.

Theorem render_sync_atom_ibgda_acquire_uses_sys_u64 : forall sig_ptr epoch_val,
  exists p1 p2 : string,
    render_sync_atom (SaIbgdaSysAcquire sig_ptr epoch_val) =
    p1 ++ "ld.acquire.sys.global.u64" ++ p2.
Proof.
  intros sig_ptr epoch_val.
  exists "llvm.inline_asm has_side_effects ""{ .reg .pred %kp; .reg .u64 %ksig; KIBGDA_WAIT: ",
         (" %ksig, [$0]; setp.lt.u64 %kp, %ksig, $1; @%kp bra KIBGDA_WAIT; }" ++
          """, ""l,l,~{memory}"" " ++ sig_ptr ++ ", " ++ epoch_val ++ " : (!llvm.ptr<1>, i64) -> ()").
  reflexivity.
Qed.
