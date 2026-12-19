(** * Generic Verified Collective IR Printer & General MLIR 22 Collective Emitters
      (Layer 2 — Kcert.Emit)

    Provides:
    1. Structural lowering [lower_ckir_to_stmts : ckir_program -> list mlir_stmt]
       and [expected_sync_manifest : ckir_program -> list sync_manifest_entry]
       together with the non-tautological correspondence theorem
       [extract_sync_manifest_lower_ckir_exact], proved by structural induction
       over [ckir_op] (Closed under the global context).
    2. Protocol-gated ([ckir_ok K = true]) general MLIR 22 emitters returning
       [(mgpu_compile_label * string * string)] = [(label, mlir_text, sync_manifest_json)]
       covering 100% of all 14 standard collective operations:
       - Dtype-agnostic byte-copy collectives ([vector<4xi32>] 128-bit main loop
         + [i8] byte tail loop + [N = 0] certified no-op):
         * [ckir_allgather_bytes_labelled]   -> [@kcert_allgather_bytes]
         * [ckir_alltoall_bytes_labelled]    -> [@kcert_alltoall_bytes]
         * [ckir_alltoall_varlen_bytes_labelled] -> [@kcert_alltoall_varlen_bytes]
         * [ckir_broadcast_bytes_labelled]   -> [@kcert_broadcast_bytes]
         * [ckir_scatter_bytes_labelled]     -> [@kcert_scatter_bytes]
         * [ckir_gather_bytes_labelled]      -> [@kcert_gather_bytes]
         * [ckir_p2p_exchange_bytes_labelled]-> [@kcert_p2p_exchange_bytes]
       - Typed reductions ([f32 | bf16 | f16 | i32 | i64] x [sum | max | min],
         arbitrary [N >= 0] including [N = 0] no-op and [N = 1] scalars):
         * [ckir_allreduce_typed_labelled]    -> [@kcert_allreduce_typed]
         * [ckir_reducescatter_typed_labelled]-> [@kcert_reducescatter_typed]
         * [ckir_reduce_typed_labelled]       -> [@kcert_reduce_typed]

    Every sync, settle, proxy-fence, and exit bracket in this module is emitted
    exclusively via [CollectiveSyncAtoms] and its [sync_manifest_json] is
    extracted directly from the emitted [list mlir_stmt].

    Zero custom axioms. Zero [Admitted]. Strict Layer 2 ([Kcert.Emit]) compliance. *)

From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Analyses.collective Require Import
  MultiGpuProtocolChecker CollectiveEmitterRefinement CollectiveKernelIR.
From Kcert.Emit Require Import
  NormalizedPrinter GridBarrierPrinter MultiGpuCollectivePrinter
  CollectiveSyncAtoms MultiGpuKernelEmitter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Generic Structural Lowering of [ckir_program] & Non-Tautological Correspondence *)

Fixpoint lower_ckir_op_to_stmts (W : nat) (op : ckir_op) {struct op} : list mlir_stmt :=
  let lower_list :=
    fix lower_list (ops : list ckir_op) {struct ops} : list mlir_stmt :=
      match ops with
      | [] => []
      | o :: rest => app (lower_ckir_op_to_stmts W o) (lower_list rest)
      end in
  match op with
  | CkLocalCompute _ _ _ =>
      [MsRawLocal (kmgpu_l6 "// ckir: local compute")]
  | CkAsyncProxyFence is_tma =>
      [MsSyncAtom (SaAsyncProxyFence is_tma)]
  | CkGpuSettle sc =>
      [MsSyncAtom (SaGpuSettle sc)]
  | CkSysRelease _ ch ep =>
      [MsIf "scf.if %is_leader"
         [MsSyncAtom (SaSysRelease ("%self_sig_" ++ kmgpu_nat ch) ("%ep_" ++ kmgpu_nat ep))] []]
  | CkSysAcquire peer ch ep =>
      [MsIf "scf.if %is_tid0"
         [MsSyncAtom (SaSysAcquire ("%sig_ptr_" ++ kmgpu_nat peer ++ "_" ++ kmgpu_nat ch)
                                   ("%ep_" ++ kmgpu_nat ep))] []]
  | CkScopedRelease _ _ _ _ => []
  | CkScopedAcquire _ _ _ _ => []
  | CkRemoteCopy _ _ _ _ =>
      [MsRawLocal (kmgpu_l6 "// ckir: remote copy")]
  | CkRemoteAdd _ _ _ _ _ =>
      [MsRawLocal (kmgpu_l6 "// ckir: remote add")]
  | CkRemoteWrite _ _ _ _ =>
      [MsRawLocal (kmgpu_l6 "// ckir: remote write")]
  | CkIbgdaPutNbi _ _ _ _ =>
      [MsRawLocal (kmgpu_l6 "// ckir: ibgda_put_nbi")]
  | CkIbgdaQuiet =>
      [MsRawLocal (kmgpu_l6 "// ckir: ibgda_quiet")]
  | CkIbgdaSignal _ _ _ =>
      [MsRawLocal (kmgpu_l6 "// ckir: ibgda_signal")]
  | CkIbgdaSysAcquire peer ch ep =>
      [MsIf "scf.if %is_tid0"
         [MsSyncAtom (SaSysAcquire ("%sig_ptr_" ++ kmgpu_nat peer ++ "_" ++ kmgpu_nat ch)
                                   ("%ep_" ++ kmgpu_nat ep))] []]
  | CkExit _ =>
      [MsSyncAtom (SaGpuSettle SettleCta)]
  | CkTileLoop _ owner_ops non_owner_ops =>
      [MsFor "scf.for %t = %bid to %cTotalTiles step %gdim"
         [MsIf "scf.if %is_owner" (lower_list owner_ops) (lower_list non_owner_ops)]]
  | CkRoundLoop rounds round_ops =>
      (fix go (rs : list nat) : list mlir_stmt :=
         match rs with
         | [] => []
         | r :: rs' => app (lower_list (round_ops r)) (go rs')
         end) (seq 0 rounds)
  | CkPeerDispatch peer_ops =>
      (fix go (ps : list nat) : list mlir_stmt :=
         match ps with
         | [] => []
         | p :: ps' => app (lower_list (peer_ops p)) (go ps')
         end) (seq 0 W)
  end.

Fixpoint lower_ckir_ops_to_stmts (W : nat) (ops : list ckir_op) : list mlir_stmt :=
  match ops with
  | [] => []
  | op :: rest => app (lower_ckir_op_to_stmts W op) (lower_ckir_ops_to_stmts W rest)
  end.

Definition lower_ckir_to_stmts (K : ckir_program) : list mlir_stmt :=
  lower_ckir_ops_to_stmts (ck_world_size (ck_spec K)) (ck_rank_ops K 0).

Fixpoint expected_sync_op_manifest (W : nat) (op : ckir_op) {struct op}
    : list sync_manifest_entry :=
  let exp_list :=
    fix exp_list (ops : list ckir_op) {struct ops} : list sync_manifest_entry :=
      match ops with
      | [] => []
      | o :: rest => app (expected_sync_op_manifest W o) (exp_list rest)
      end in
  match op with
  | CkLocalCompute _ _ _ => []
  | CkAsyncProxyFence is_tma =>
      if is_tma then [SmAsyncFence] else []
  | CkGpuSettle sc => [SmGpuSettle sc]
  | CkSysRelease _ _ _ => [SmBranch [SmSysRelease] []]
  | CkSysAcquire _ _ _ => [SmBranch [SmSysAcquire] []]
  | CkScopedRelease _ _ _ _ => []
  | CkScopedAcquire _ _ _ _ => []
  | CkRemoteCopy _ _ _ _ => []
  | CkRemoteAdd _ _ _ _ _ => []
  | CkRemoteWrite _ _ _ _ => []
  | CkIbgdaPutNbi _ _ _ _ => []
  | CkIbgdaQuiet => []
  | CkIbgdaSignal _ _ _ => []
  | CkIbgdaSysAcquire _ _ _ => [SmBranch [SmSysAcquire] []]
  | CkExit _ => [SmGpuSettle SettleCta]
  | CkTileLoop _ owner_ops non_owner_ops =>
      let oe := exp_list owner_ops in
      let ne := exp_list non_owner_ops in
      match oe, ne with
      | [], [] => []
      | _, _ => [SmLoop [SmBranch oe ne]]
      end
  | CkRoundLoop rounds round_ops =>
      (fix go (rs : list nat) : list sync_manifest_entry :=
         match rs with
         | [] => []
         | r :: rs' => app (exp_list (round_ops r)) (go rs')
         end) (seq 0 rounds)
  | CkPeerDispatch peer_ops =>
      (fix go (ps : list nat) : list sync_manifest_entry :=
         match ps with
         | [] => []
         | p :: ps' => app (exp_list (peer_ops p)) (go ps')
         end) (seq 0 W)
  end.

Fixpoint expected_sync_ops_manifest (W : nat) (ops : list ckir_op) : list sync_manifest_entry :=
  match ops with
  | [] => []
  | op :: rest => app (expected_sync_op_manifest W op) (expected_sync_ops_manifest W rest)
  end.

Definition expected_sync_manifest (K : ckir_program) : list sync_manifest_entry :=
  expected_sync_ops_manifest (ck_world_size (ck_spec K)) (ck_rank_ops K 0).

(** Non-tautological structural correspondence theorem:
    extracting the sync manifest directly from the emitted [list mlir_stmt]
    of [lower_ckir_to_stmts K] equals [expected_sync_manifest K] for EVERY
    [ckir_program K] (including arbitrary nested [CkTileLoop], [CkRoundLoop],
    and [CkPeerDispatch]). *)
Lemma extract_sync_manifest_lower_ckir_op_exact : forall W op,
  extract_sync_manifest (lower_ckir_op_to_stmts W op) =
  expected_sync_op_manifest W op.
Proof.
  intros W.
  fix IH 1.
  intro op.
  assert (Hlist : forall ops,
    extract_sync_manifest
      ((fix lower_list (l : list ckir_op) : list mlir_stmt :=
          match l with
          | [] => []
          | o :: rest => app (lower_ckir_op_to_stmts W o) (lower_list rest)
          end) ops) =
    (fix exp_list (l : list ckir_op) : list sync_manifest_entry :=
       match l with
       | [] => []
       | o :: rest => app (expected_sync_op_manifest W o) (exp_list rest)
       end) ops).
  { induction ops as [|o rest IHl]; [reflexivity |].
    rewrite extract_sync_manifest_app, IH, IHl. reflexivity. }
  destruct op; try reflexivity.
  - (* CkAsyncProxyFence *)
    destruct is_hopper_tma; reflexivity.
  - (* CkTileLoop *)
    cbn [lower_ckir_op_to_stmts expected_sync_op_manifest].
    rewrite extract_sync_manifest_for, extract_sync_manifest_if.
    rewrite !Hlist.
    destruct ((fix exp_list (l : list ckir_op) : list sync_manifest_entry :=
                 match l with
                 | [] => []
                 | o :: rest => app (expected_sync_op_manifest W o) (exp_list rest)
                 end) owner_ops);
      destruct ((fix exp_list (l : list ckir_op) : list sync_manifest_entry :=
                   match l with
                   | [] => []
                   | o :: rest => app (expected_sync_op_manifest W o) (exp_list rest)
                   end) non_owner_ops); reflexivity.
  - (* CkRoundLoop *)
    cbn [lower_ckir_op_to_stmts expected_sync_op_manifest].
    generalize (seq 0 rounds). intro rs.
    induction rs as [|r rs' IHr]; [reflexivity |].
    rewrite extract_sync_manifest_app, Hlist, IHr. reflexivity.
  - (* CkPeerDispatch *)
    cbn [lower_ckir_op_to_stmts expected_sync_op_manifest].
    generalize (seq 0 W). intro ps.
    induction ps as [|p ps' IHp]; [reflexivity |].
    rewrite extract_sync_manifest_app, Hlist, IHp. reflexivity.
Qed.

Lemma extract_sync_manifest_lower_ckir_ops_exact : forall W ops,
  extract_sync_manifest (lower_ckir_ops_to_stmts W ops) =
  expected_sync_ops_manifest W ops.
Proof.
  intros W ops.
  induction ops as [|op rest IH]; [reflexivity |].
  cbn [lower_ckir_ops_to_stmts expected_sync_ops_manifest].
  rewrite extract_sync_manifest_app, extract_sync_manifest_lower_ckir_op_exact, IH.
  reflexivity.
Qed.

Theorem extract_sync_manifest_lower_ckir_exact : forall K,
  extract_sync_manifest (lower_ckir_to_stmts K) = expected_sync_manifest K.
Proof.
  intro K. apply extract_sync_manifest_lower_ckir_ops_exact.
Qed.

(** ** 2. Shared MLIR 22 Code-Generation Helpers (Byte-Copy & Typed Reductions) *)

Definition ckir_is_raw_bytes (dt : ckir_dtype) : bool :=
  match dt with CkRawBytes => true | _ => false end.

Definition ckir_mlir_elem_type (dt : ckir_dtype) : string :=
  match dt with
  | CkRawBytes => "i8"
  | CkF32 => "f32"
  | CkBF16 => "bf16"
  | CkF16 => "f16"
  | CkI32 => "i32"
  | CkI64 => "i64"
  end.

Definition ckir_elem_align (dt : ckir_dtype) : string :=
  match dt with
  | CkRawBytes => "1"
  | CkF32 => "4"
  | CkBF16 => "2"
  | CkF16 => "2"
  | CkI32 => "4"
  | CkI64 => "8"
  end.

Definition ckir_dtype_tag (dt : ckir_dtype) : string :=
  match dt with
  | CkRawBytes => "bytes"
  | CkF32 => "f32"
  | CkBF16 => "bf16"
  | CkF16 => "f16"
  | CkI32 => "i32"
  | CkI64 => "i64"
  end.

Definition ckir_rop_tag (rop : ckir_reduce_op) : string :=
  match rop with
  | CkSum => "sum"
  | CkMax => "max"
  | CkMin => "min"
  end.

(** Emit an exact IEEE/integer binary reduction [dst = op(lhs, rhs)] in MLIR 22
    with zero [.ftz] and zero unrequested [fma]. *)
Definition ckir_emit_scalar_reduce_op (dt : ckir_dtype) (rop : ckir_reduce_op)
    (indent dst lhs rhs tag : string) : string :=
  match dt with
  | CkF32 =>
      let op_str :=
        match rop with
        | CkSum => "arith.addf"
        | CkMax => "arith.maximumf"
        | CkMin => "arith.minimumf"
        end in
      kmgpu_line indent (dst ++ " = " ++ op_str ++ " " ++ lhs ++ ", " ++ rhs ++ " : f32")
  | CkBF16 =>
      match rop with
      | CkSum =>
          kmgpu_line indent ("%" ++ tag ++ "_ba = arith.bitcast " ++ lhs ++ " : bf16 to i16") ++
          kmgpu_line indent ("%" ++ tag ++ "_bb = arith.bitcast " ++ rhs ++ " : bf16 to i16") ++
          kmgpu_line indent ("%" ++ tag ++ "_br = llvm.inline_asm ""{ .reg .b16 c; mov.b16 c, 0x3f80; fma.rn.bf16 $0, $1, c, $2; }"", ""=h,h,h"" %" ++ tag ++ "_ba, %" ++ tag ++ "_bb : (i16, i16) -> i16") ++
          kmgpu_line indent (dst ++ " = arith.bitcast %" ++ tag ++ "_br : i16 to bf16")
      | CkMax =>
          kmgpu_line indent ("%" ++ tag ++ "_fa = arith.extf " ++ lhs ++ " : bf16 to f32") ++
          kmgpu_line indent ("%" ++ tag ++ "_fb = arith.extf " ++ rhs ++ " : bf16 to f32") ++
          kmgpu_line indent ("%" ++ tag ++ "_fr = arith.maximumf %" ++ tag ++ "_fa, %" ++ tag ++ "_fb : f32") ++
          kmgpu_line indent (dst ++ " = arith.truncf %" ++ tag ++ "_fr : f32 to bf16")
      | CkMin =>
          kmgpu_line indent ("%" ++ tag ++ "_fa = arith.extf " ++ lhs ++ " : bf16 to f32") ++
          kmgpu_line indent ("%" ++ tag ++ "_fb = arith.extf " ++ rhs ++ " : bf16 to f32") ++
          kmgpu_line indent ("%" ++ tag ++ "_fr = arith.minimumf %" ++ tag ++ "_fa, %" ++ tag ++ "_fb : f32") ++
          kmgpu_line indent (dst ++ " = arith.truncf %" ++ tag ++ "_fr : f32 to bf16")
      end
  | CkF16 =>
      match rop with
      | CkSum =>
          kmgpu_line indent (dst ++ " = arith.addf " ++ lhs ++ ", " ++ rhs ++ " : f16")
      | CkMax =>
          kmgpu_line indent ("%" ++ tag ++ "_fa = arith.extf " ++ lhs ++ " : f16 to f32") ++
          kmgpu_line indent ("%" ++ tag ++ "_fb = arith.extf " ++ rhs ++ " : f16 to f32") ++
          kmgpu_line indent ("%" ++ tag ++ "_fr = arith.maximumf %" ++ tag ++ "_fa, %" ++ tag ++ "_fb : f32") ++
          kmgpu_line indent (dst ++ " = arith.truncf %" ++ tag ++ "_fr : f32 to f16")
      | CkMin =>
          kmgpu_line indent ("%" ++ tag ++ "_fa = arith.extf " ++ lhs ++ " : f16 to f32") ++
          kmgpu_line indent ("%" ++ tag ++ "_fb = arith.extf " ++ rhs ++ " : f16 to f32") ++
          kmgpu_line indent ("%" ++ tag ++ "_fr = arith.minimumf %" ++ tag ++ "_fa, %" ++ tag ++ "_fb : f32") ++
          kmgpu_line indent (dst ++ " = arith.truncf %" ++ tag ++ "_fr : f32 to f16")
      end
  | CkI32 =>
      let op_str :=
        match rop with
        | CkSum => "arith.addi"
        | CkMax => "arith.maxsi"
        | CkMin => "arith.minsi"
        end in
      kmgpu_line indent (dst ++ " = " ++ op_str ++ " " ++ lhs ++ ", " ++ rhs ++ " : i32")
  | CkI64 =>
      let op_str :=
        match rop with
        | CkSum => "arith.addi"
        | CkMax => "arith.maxsi"
        | CkMin => "arith.minsi"
        end in
      kmgpu_line indent (dst ++ " = " ++ op_str ++ " " ++ lhs ++ ", " ++ rhs ++ " : i64")
  | CkRawBytes =>
      kmgpu_line indent (dst ++ " = arith.addi " ++ lhs ++ ", " ++ rhs ++ " : i8")
  end.

(** Exact native IEEE RNE BF16 pair addition ([fma.rn.bf16x2], zero [.ftz]). *)
Definition ckir_bf16x2_add_asm : string :=
  "{ .reg .b32 c; mov.b32 c, 0x3f803f80; fma.rn.bf16x2 $0, $1, c, $2; }".

(** Emit 128-bit ([vector<4xi32>] = 8 BF16 elements) packed BF16 vector addition
    using pre-defined lane indices [%vbf_c0_i32 .. %vbf_c3_i32]. *)
Definition ckir_emit_bf16_vec4_add (indent dst_ssa lhs_ssa rhs_ssa tag : string) : string :=
  let lane_add (idx : nat) : string :=
    let is := kmgpu_nat idx in
    kmgpu_line indent ("%" ++ tag ++ "_a" ++ is ++ " = llvm.extractelement " ++ lhs_ssa ++ "[%vbf_c" ++ is ++ "_i32 : i32] : vector<4xi32>") ++
    kmgpu_line indent ("%" ++ tag ++ "_b" ++ is ++ " = llvm.extractelement " ++ rhs_ssa ++ "[%vbf_c" ++ is ++ "_i32 : i32] : vector<4xi32>") ++
    kmgpu_line indent ("%" ++ tag ++ "_s" ++ is ++ " = llvm.inline_asm """ ++ ckir_bf16x2_add_asm ++ """, ""=r,r,r"" %" ++ tag ++ "_a" ++ is ++ ", %" ++ tag ++ "_b" ++ is ++ " : (i32, i32) -> i32") in
  lane_add 0 ++ lane_add 1 ++ lane_add 2 ++ lane_add 3 ++
  kmgpu_line indent ("%" ++ tag ++ "_u = llvm.mlir.poison : vector<4xi32>") ++
  kmgpu_line indent ("%" ++ tag ++ "_v0 = llvm.insertelement %" ++ tag ++ "_s0, %" ++ tag ++ "_u[%vbf_c0_i32 : i32] : vector<4xi32>") ++
  kmgpu_line indent ("%" ++ tag ++ "_v1 = llvm.insertelement %" ++ tag ++ "_s1, %" ++ tag ++ "_v0[%vbf_c1_i32 : i32] : vector<4xi32>") ++
  kmgpu_line indent ("%" ++ tag ++ "_v2 = llvm.insertelement %" ++ tag ++ "_s2, %" ++ tag ++ "_v1[%vbf_c2_i32 : i32] : vector<4xi32>") ++
  kmgpu_line indent (dst_ssa ++ " = llvm.insertelement %" ++ tag ++ "_s3, %" ++ tag ++ "_v2[%vbf_c3_i32 : i32] : vector<4xi32>").

Definition ckir_emit_vec_sum_op (is_bf16 : bool) (indent dst_ssa lhs_ssa rhs_ssa tag : string)
    : string :=
  if is_bf16 then
    ckir_emit_bf16_vec4_add indent dst_ssa lhs_ssa rhs_ssa tag
  else
    kmgpu_line indent (dst_ssa ++ " = arith.addf " ++ lhs_ssa ++ ", " ++ rhs_ssa ++ " : vector<4xf32>").

(** Determine whether a typed reduction of [len] elements can use a 128-bit
    vectorized loop: returns [Some (is_bf16, vec_ty, vec_len)] for
    [(CkF32, CkSum)] with [len > 0 /\ len mod 4 = 0] and [(CkBF16, CkSum)]
    with [len > 0 /\ len mod 8 = 0], else [None]. *)
Definition ckir_vec128_sum_mode (dt : ckir_dtype) (rop : ckir_reduce_op) (len : nat)
    : option (bool * string * nat) :=
  match dt, rop with
  | CkF32, CkSum =>
      if ((0 <? len) && (len mod 4 =? 0))%nat then Some (false, "vector<4xf32>", (len / 4)%nat)
      else None
  | CkBF16, CkSum =>
      if ((0 <? len) && (len mod 8 =? 0))%nat then Some (true, "vector<4xi32>", (len / 8)%nat)
      else None
  | _, _ => None
  end.

(** Common thread/grid/leader/grid-counter prologue string for general collective kernels. *)
Definition ckir_common_prologue (W blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  let is_single := Nat.eqb blocks 1 in
  let kgrid_extract :=
    if is_single then ""
    else
      kmgpu_l6 ("%kgrid_i = memref.extract_aligned_pointer_as_index " ++ grid_counter_name ++ " : " ++ grid_counter_type ++ " -> index") ++
      kmgpu_l6 "%kgrid_q = arith.index_cast %kgrid_i : index to i64" ++
      kmgpu_l6 "%kgrid_p = llvm.inttoptr %kgrid_q : i64 to !llvm.ptr<1>" in
  kmgpu_l6 "%bid = gpu.block_id  x" ++
  kmgpu_l6 "%tid = gpu.thread_id  x" ++
  kmgpu_l6 "%bdim = gpu.block_dim  x" ++
  kmgpu_l6 "%gdim = gpu.grid_dim  x" ++
  kmgpu_l6 "%bid_bdim = arith.muli %bid, %bdim : index" ++
  kmgpu_l6 "%gid = arith.addi %bid_bdim, %tid : index" ++
  kmgpu_l6 "%total_threads = arith.muli %gdim, %bdim : index" ++
  kmgpu_l6 "%c0_idx = arith.constant 0 : index" ++
  kmgpu_l6 "%c16_idx = arith.constant 16 : index" ++
  kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
  kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
  kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
  kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
  kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0_idx : index" ++
  kmgpu_l6 "%is_bid0 = arith.cmpi eq, %bid, %c0_idx : index" ++
  kmgpu_l6 "%is_leader = arith.andi %is_bid0, %is_tid0 : i1" ++
  kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
  kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
  kgrid_extract ++
  kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
  kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" ++
  (if Nat.eqb W 2 then
     kmgpu_l6 "%other_i32 = arith.xori %rank, %c1_i32 : i32" ++
     kmgpu_l6 "%other_idx = arith.index_cast %other_i32 : i32 to index" ++
     kmgpu_l6 "%other_sig_raw = memref.load %sig_bufs[%other_idx] : memref<2xi64>" ++
     kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>"
   else
     kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr").

(** Reusable sync-boundary statements via [CollectiveSyncAtoms]. *)
Definition ckir_sync_stmts (W blocks : nat) (is_exit : bool) (tag ep_ssa : string)
    : list mlir_stmt :=
  if Nat.eqb W 2 then
    twoshot_sync_w2_stmts blocks is_exit ep_ssa
  else
    twoshot_sync_gen_stmts W blocks is_exit tag ep_ssa.

(** Emit a safe byte-copy loop copying [byte_len] bytes from [src_ptr] to [dst_ptr].
    When [aligned16 = true], runs a 128-bit [vector<4xi32>] main loop followed by
    an [i8] tail loop; otherwise runs an [i8] byte loop (safe for arbitrary offsets).
    When [byte_len = 0], emits empty string (certified zero-cost no-op!). *)
Definition ckir_emit_static_byte_copy (byte_len : nat) (aligned16 : bool)
    (indent src_ptr dst_ptr tag : string) : string :=
  if Nat.eqb byte_len 0 then ""
  else
    let ind2 := indent ++ "  " in
    if aligned16 then
      let n_vec16 := (byte_len / 16)%nat in
      let tail_off := (n_vec16 * 16)%nat in
      (if Nat.eqb n_vec16 0 then ""
       else
         kmgpu_line indent ("%" ++ tag ++ "_nv = arith.constant " ++ kmgpu_nat n_vec16 ++ " : index") ++
         kmgpu_line indent ("scf.for %" ++ tag ++ "_vi = %gid to %" ++ tag ++ "_nv step %total_threads {") ++
         kmgpu_line ind2 ("%" ++ tag ++ "_vi64 = arith.index_cast %" ++ tag ++ "_vi : index to i64") ++
         kmgpu_line ind2 ("%" ++ tag ++ "_vsp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_vi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
         kmgpu_line ind2 ("%" ++ tag ++ "_vdp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_vi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
         kmgpu_line ind2 ("%" ++ tag ++ "_vv = llvm.load %" ++ tag ++ "_vsp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>") ++
         kmgpu_line ind2 ("llvm.store %" ++ tag ++ "_vv, %" ++ tag ++ "_vdp {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>") ++
         kmgpu_line indent "}") ++
      (if Nat.eqb tail_off byte_len then ""
       else
         kmgpu_line indent ("%" ++ tag ++ "_t0 = arith.constant " ++ kmgpu_nat tail_off ++ " : index") ++
         kmgpu_line indent ("%" ++ tag ++ "_tb = arith.addi %" ++ tag ++ "_t0, %gid : index") ++
         kmgpu_line indent ("%" ++ tag ++ "_tn = arith.constant " ++ kmgpu_nat byte_len ++ " : index") ++
         kmgpu_line indent ("scf.for %" ++ tag ++ "_bi = %" ++ tag ++ "_tb to %" ++ tag ++ "_tn step %total_threads {") ++
         kmgpu_line ind2 ("%" ++ tag ++ "_bi64 = arith.index_cast %" ++ tag ++ "_bi : index to i64") ++
         kmgpu_line ind2 ("%" ++ tag ++ "_bsp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_bi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
         kmgpu_line ind2 ("%" ++ tag ++ "_bdp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_bi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
         kmgpu_line ind2 ("%" ++ tag ++ "_bv = llvm.load %" ++ tag ++ "_bsp {alignment = 1 : i64} : !llvm.ptr<1> -> i8") ++
         kmgpu_line ind2 ("llvm.store %" ++ tag ++ "_bv, %" ++ tag ++ "_bdp {alignment = 1 : i64} : i8, !llvm.ptr<1>") ++
         kmgpu_line indent "}")
    else
      kmgpu_line indent ("%" ++ tag ++ "_bn = arith.constant " ++ kmgpu_nat byte_len ++ " : index") ++
      kmgpu_line indent ("scf.for %" ++ tag ++ "_bi = %gid to %" ++ tag ++ "_bn step %total_threads {") ++
      kmgpu_line ind2 ("%" ++ tag ++ "_bi64 = arith.index_cast %" ++ tag ++ "_bi : index to i64") ++
      kmgpu_line ind2 ("%" ++ tag ++ "_bsp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_bi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
      kmgpu_line ind2 ("%" ++ tag ++ "_bdp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_bi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
      kmgpu_line ind2 ("%" ++ tag ++ "_bv = llvm.load %" ++ tag ++ "_bsp {alignment = 1 : i64} : !llvm.ptr<1> -> i8") ++
      kmgpu_line ind2 ("llvm.store %" ++ tag ++ "_bv, %" ++ tag ++ "_bdp {alignment = 1 : i64} : i8, !llvm.ptr<1>") ++
      kmgpu_line indent "}".

(** Emit a runtime-length byte copy with dynamic 16-byte alignment check:
    if [((src_off_i32 | dst_off_i32) & 15) == 0], uses [vector<4xi32>] + [i8] tail;
    otherwise uses [i8] loop. Safe for [cnt_idx = 0] and arbitrary alignment. *)
Definition ckir_emit_dynamic_byte_copy (indent src_ptr dst_ptr cnt_idx align_i32 tag : string)
    : string :=
  let ind2 := indent ++ "  " in
  let ind4 := indent ++ "    " in
  kmgpu_line indent ("%" ++ tag ++ "_c15 = arith.constant 15 : i32") ++
  kmgpu_line indent ("%" ++ tag ++ "_c0_i32 = arith.constant 0 : i32") ++
  kmgpu_line indent ("%" ++ tag ++ "_rem16 = arith.andi " ++ align_i32 ++ ", %" ++ tag ++ "_c15 : i32") ++
  kmgpu_line indent ("%" ++ tag ++ "_is_a16 = arith.cmpi eq, %" ++ tag ++ "_rem16, %" ++ tag ++ "_c0_i32 : i32") ++
  kmgpu_line indent ("scf.if %" ++ tag ++ "_is_a16 {") ++
  kmgpu_line ind2 ("%" ++ tag ++ "_nv = arith.divui " ++ cnt_idx ++ ", %c16_idx : index") ++
  kmgpu_line ind2 ("%" ++ tag ++ "_tail0 = arith.muli %" ++ tag ++ "_nv, %c16_idx : index") ++
  kmgpu_line ind2 ("%" ++ tag ++ "_tail_s = arith.addi %" ++ tag ++ "_tail0, %gid : index") ++
  kmgpu_line ind2 ("scf.for %" ++ tag ++ "_vi = %gid to %" ++ tag ++ "_nv step %total_threads {") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_vi64 = arith.index_cast %" ++ tag ++ "_vi : index to i64") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_vsp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_vi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_vdp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_vi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_vv = llvm.load %" ++ tag ++ "_vsp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>") ++
  kmgpu_line ind4 ("llvm.store %" ++ tag ++ "_vv, %" ++ tag ++ "_vdp {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>") ++
  kmgpu_line ind2 "}" ++
  kmgpu_line ind2 ("scf.for %" ++ tag ++ "_ti = %" ++ tag ++ "_tail_s to " ++ cnt_idx ++ " step %total_threads {") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_ti64 = arith.index_cast %" ++ tag ++ "_ti : index to i64") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_tsp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_ti64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_tdp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_ti64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_tv = llvm.load %" ++ tag ++ "_tsp {alignment = 1 : i64} : !llvm.ptr<1> -> i8") ++
  kmgpu_line ind4 ("llvm.store %" ++ tag ++ "_tv, %" ++ tag ++ "_tdp {alignment = 1 : i64} : i8, !llvm.ptr<1>") ++
  kmgpu_line ind2 "}" ++
  kmgpu_line indent "} else {" ++
  kmgpu_line ind2 ("scf.for %" ++ tag ++ "_bi = %gid to " ++ cnt_idx ++ " step %total_threads {") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_bi64 = arith.index_cast %" ++ tag ++ "_bi : index to i64") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_bsp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_bi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_bdp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_bi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_bv = llvm.load %" ++ tag ++ "_bsp {alignment = 1 : i64} : !llvm.ptr<1> -> i8") ++
  kmgpu_line ind4 ("llvm.store %" ++ tag ++ "_bv, %" ++ tag ++ "_bdp {alignment = 1 : i64} : i8, !llvm.ptr<1>") ++
  kmgpu_line ind2 "}" ++
  kmgpu_line indent "}".

(** ** 3. Byte-Copy Collective Emitters (6 Families) *)

(** *** 3.1 AllGather Bytes ([@kcert_allgather_bytes]) *)

Definition ckir_allgather_bytes_stmts (W total_bytes blocks : nat) : list mlir_stmt :=
  let shard_bytes := (total_bytes / W)%nat in
  let m_shard := Nat.max 1 shard_bytes in
  let aligned16 := Nat.eqb (shard_bytes mod 16) 0 in
  let w_s := kmgpu_nat W in
  let setup :=
    kmgpu_l6 ("// kcert.collective = allgather_bytes (W=" ++ w_s ++ ", total_bytes=" ++ kmgpu_nat total_bytes ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in_shard : memref<" ++ kmgpu_nat m_shard ++ "xi8> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%cShardB_i64 = arith.constant " ++ kmgpu_nat shard_bytes ++ " : i64") ++
    kmgpu_l6 "%rank_boff = arith.muli %rank_i64, %cShardB_i64 : i64" ++
    kmgpu_preload_ptrs W "%peer_outs" "peer_out" in
  let push_all :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_l6 ("%ag_dst_" ++ ps ++ " = llvm.getelementptr inbounds %peer_out_" ++ ps ++ "[%rank_boff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
         ckir_emit_static_byte_copy shard_bytes aligned16 "      " "%in_ptr" ("%ag_dst_" ++ ps) ("ag" ++ ps))
       (seq 0 W)) in
  MsRawLocal (setup ++ push_all) :: ckir_sync_stmts W blocks true "ag" "%ep1".

Definition ckir_allgather_bytes_labelled (W total_bytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_allgather_bytes W total_bytes blocks threads in
  if ckir_ok K && (W <=? 8)%nat && (total_bytes mod W =? 0)%nat then
    let shard_bytes := (total_bytes / W)%nat in
    let m_shard := Nat.max 1 shard_bytes in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_allgather_bytes(" ++
      "%in_shard: memref<" ++ kmgpu_nat m_shard ++ "xi8>, " ++
      "%peer_outs: memref<" ++ kmgpu_nat W ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ kmgpu_nat W ++ "xi64>, " ++
      "%rank: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_allgather_bytes_stmts W total_bytes blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 3.2 AllToAll Bytes — Fixed & Variable-Length Prefix-Sum ([@kcert_alltoall_bytes]) *)

Definition ckir_alltoall_bytes_stmts (W max_bytes blocks : nat) : list mlir_stmt :=
  let m_buf := Nat.max 1 max_bytes in
  let w_s := kmgpu_nat W in
  let setup :=
    kmgpu_l6 ("// kcert.collective = alltoall_bytes (W=" ++ w_s ++ ", max_bytes=" ++ kmgpu_nat max_bytes ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%send_i = memref.extract_aligned_pointer_as_index %send_buf : memref<" ++ kmgpu_nat m_buf ++ "xi8> -> index") ++
    kmgpu_l6 "%send_q = arith.index_cast %send_i : index to i64" ++
    kmgpu_l6 "%send_ptr = llvm.inttoptr %send_q : i64 to !llvm.ptr<1>" ++
    kmgpu_preload_ptrs W "%peer_recvs" "peer_recv" in
  let push_all :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_l6 ("%a2a_idx_" ++ ps ++ " = arith.constant " ++ ps ++ " : index") ++
         kmgpu_l6 ("%a2a_so32_" ++ ps ++ " = memref.load %src_offsets[%a2a_idx_" ++ ps ++ "] : memref<" ++ w_s ++ "xi32>") ++
         kmgpu_l6 ("%a2a_do32_" ++ ps ++ " = memref.load %dst_offsets[%a2a_idx_" ++ ps ++ "] : memref<" ++ w_s ++ "xi32>") ++
         kmgpu_l6 ("%a2a_bc32_" ++ ps ++ " = memref.load %byte_counts[%a2a_idx_" ++ ps ++ "] : memref<" ++ w_s ++ "xi32>") ++
         kmgpu_l6 ("%a2a_so64_" ++ ps ++ " = arith.extui %a2a_so32_" ++ ps ++ " : i32 to i64") ++
         kmgpu_l6 ("%a2a_do64_" ++ ps ++ " = arith.extui %a2a_do32_" ++ ps ++ " : i32 to i64") ++
         kmgpu_l6 ("%a2a_cnt_" ++ ps ++ " = arith.index_cast %a2a_bc32_" ++ ps ++ " : i32 to index") ++
         kmgpu_l6 ("%a2a_al_" ++ ps ++ " = arith.ori %a2a_so32_" ++ ps ++ ", %a2a_do32_" ++ ps ++ " : i32") ++
         kmgpu_l6 ("%a2a_sp_" ++ ps ++ " = llvm.getelementptr inbounds %send_ptr[%a2a_so64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
         kmgpu_l6 ("%a2a_dp_" ++ ps ++ " = llvm.getelementptr inbounds %peer_recv_" ++ ps ++ "[%a2a_do64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
         ckir_emit_dynamic_byte_copy "      " ("%a2a_sp_" ++ ps) ("%a2a_dp_" ++ ps) ("%a2a_cnt_" ++ ps) ("%a2a_al_" ++ ps) ("a2a" ++ ps))
       (seq 0 W)) in
  MsRawLocal (setup ++ push_all) :: ckir_sync_stmts W blocks true "a2a" "%ep1".

Definition ckir_alltoall_bytes_labelled (W max_bytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_alltoall_bytes W max_bytes blocks threads in
  if ckir_ok K && (W <=? 8)%nat then
    let m_buf := Nat.max 1 max_bytes in
    let w_s := kmgpu_nat W in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_alltoall_bytes(" ++
      "%send_buf: memref<" ++ kmgpu_nat m_buf ++ "xi8>, " ++
      "%peer_recvs: memref<" ++ w_s ++ "xi64>, " ++
      "%src_offsets: memref<" ++ w_s ++ "xi32>, " ++
      "%dst_offsets: memref<" ++ w_s ++ "xi32>, " ++
      "%byte_counts: memref<" ++ w_s ++ "xi32>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%rank: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_alltoall_bytes_stmts W max_bytes blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 3.2b Variable-Length In-Kernel AllToAll Bytes ([@kcert_alltoall_varlen_bytes]) *)

Definition ckir_alltoall_varlen_bytes_stmts (W max_bytes blocks : nat) : list mlir_stmt :=
  let m_buf := Nat.max 1 max_bytes in
  let w_s := kmgpu_nat W in
  let setup :=
    kmgpu_l6 ("// kcert.collective = alltoall_varlen_bytes (W=" ++ w_s ++ ", max_bytes=" ++ kmgpu_nat max_bytes ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%send_i = memref.extract_aligned_pointer_as_index %send_buf : memref<" ++ kmgpu_nat m_buf ++ "xi8> -> index") ++
    kmgpu_l6 "%send_q = arith.index_cast %send_i : index to i64" ++
    kmgpu_l6 "%send_ptr = llvm.inttoptr %send_q : i64 to !llvm.ptr<1>" ++
    kmgpu_preload_ptrs W "%peer_recvs" "peer_recv" ++
    kmgpu_preload_ptrs W "%peer_metas" "peer_meta" ++
    kmgpu_l6 ("%my_meta_raw = memref.load %peer_metas[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%my_meta_ptr = llvm.inttoptr %my_meta_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%a2av_cW_i64 = arith.constant " ++ w_s ++ " : i64") ++
    kmgpu_l6 "%a2av_rank_row = arith.muli %rank_i64, %a2av_cW_i64 : i64" ++
    kmgpu_l6 "%a2av_c0_i32 = arith.constant 0 : i32" in
  let phase0_loads :=
    kmgpu_concat
      (map (fun k =>
         let ks := kmgpu_nat k in
         kmgpu_l8 ("%a2av_kidx_" ++ ks ++ " = arith.constant " ++ ks ++ " : index") ++
         kmgpu_l8 ("%a2av_k64_" ++ ks ++ " = arith.constant " ++ ks ++ " : i64") ++
         kmgpu_l8 ("%a2av_sc_" ++ ks ++ " = memref.load %send_counts[%a2av_kidx_" ++ ks ++ "] : memref<" ++ w_s ++ "xi32>"))
       (seq 0 W)) in
  let phase0_stores :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_l8 ("%a2av_mp_" ++ ps ++ " = llvm.getelementptr inbounds %peer_meta_" ++ ps ++ "[%a2av_rank_row] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32") ++
         kmgpu_concat
           (map (fun k =>
              let ks := kmgpu_nat k in
              kmgpu_l8 ("%a2av_mdp_" ++ ps ++ "_" ++ ks ++ " = llvm.getelementptr inbounds %a2av_mp_" ++ ps ++ "[%a2av_k64_" ++ ks ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32") ++
              kmgpu_l8 ("llvm.store %a2av_sc_" ++ ks ++ ", %a2av_mdp_" ++ ps ++ "_" ++ ks ++ " {alignment = 4 : i64} : i32, !llvm.ptr<1>"))
            (seq 0 W)))
       (seq 0 W)) in
  let phase0 :=
    kmgpu_l6 "scf.if %is_leader {" ++
    phase0_loads ++
    phase0_stores ++
    kmgpu_l6 "}" ++
    kmgpu_l6 "gpu.barrier" in
  let emit_dst_off (p : nat) : string * string :=
    let ps := kmgpu_nat p in
    (fix go_dst (first : bool) (prev : string) (qs : list nat) : string * string :=
       match qs with
       | [] => ("", prev)
       | q :: rest =>
           let qs_s := kmgpu_nat q in
           let flat_off := (q * W + p)%nat in
           let sel_ssa := "%a2av_qsel_" ++ ps ++ "_" ++ qs_s in
           let next_ssa := if first then sel_ssa else "%a2av_do_" ++ ps ++ "_" ++ qs_s in
           let step_s :=
             kmgpu_l6 ("%a2av_qoff_" ++ ps ++ "_" ++ qs_s ++ " = arith.constant " ++ kmgpu_nat flat_off ++ " : i64") ++
             kmgpu_l6 ("%a2av_qp_" ++ ps ++ "_" ++ qs_s ++ " = llvm.getelementptr inbounds %my_meta_ptr[%a2av_qoff_" ++ ps ++ "_" ++ qs_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32") ++
             kmgpu_l6 ("%a2av_qv_" ++ ps ++ "_" ++ qs_s ++ " = llvm.load %a2av_qp_" ++ ps ++ "_" ++ qs_s ++ " {alignment = 4 : i64} : !llvm.ptr<1> -> i32") ++
             kmgpu_l6 ("%a2av_qc_" ++ ps ++ "_" ++ qs_s ++ " = arith.constant " ++ qs_s ++ " : i32") ++
             kmgpu_l6 ("%a2av_qlt_" ++ ps ++ "_" ++ qs_s ++ " = arith.cmpi slt, %a2av_qc_" ++ ps ++ "_" ++ qs_s ++ ", %rank : i32") ++
             kmgpu_l6 (sel_ssa ++ " = arith.select %a2av_qlt_" ++ ps ++ "_" ++ qs_s ++ ", %a2av_qv_" ++ ps ++ "_" ++ qs_s ++ ", %a2av_c0_i32 : i32") ++
             (if first then ""
              else kmgpu_l6 (next_ssa ++ " = arith.addi " ++ prev ++ ", " ++ sel_ssa ++ " : i32")) in
           let '(tail_s, final_v) := go_dst false next_ssa rest in
           (step_s ++ tail_s, final_v)
       end) true "%a2av_c0_i32" (seq 0 (W - 1)) in
  let phase1_peers :=
    (fix go_peers (src_off_ssa : string) (ps : list nat) : string :=
       match ps with
       | [] => ""
       | p :: rest =>
           let ps_s := kmgpu_nat p in
           let '(dst_code, dst_off_ssa) := emit_dst_off p in
           let next_src_ssa := "%a2av_so32_" ++ kmgpu_nat (p + 1) in
           let adv_src :=
             match rest with
             | [] => ""
             | _ :: _ => kmgpu_l6 (next_src_ssa ++ " = arith.addi " ++ src_off_ssa ++ ", %a2av_bc32_" ++ ps_s ++ " : i32")
             end in
           kmgpu_l6 ("%a2av_p64_" ++ ps_s ++ " = arith.constant " ++ ps_s ++ " : i64") ++
           kmgpu_l6 ("%a2av_cntp_" ++ ps_s ++ " = llvm.getelementptr inbounds %a2av_my_row_ptr[%a2av_p64_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32") ++
           kmgpu_l6 ("%a2av_bc32_" ++ ps_s ++ " = llvm.load %a2av_cntp_" ++ ps_s ++ " {alignment = 4 : i64} : !llvm.ptr<1> -> i32") ++
           dst_code ++
           kmgpu_l6 ("%a2av_so64_" ++ ps_s ++ " = arith.extui " ++ src_off_ssa ++ " : i32 to i64") ++
           kmgpu_l6 ("%a2av_do64_" ++ ps_s ++ " = arith.extui " ++ dst_off_ssa ++ " : i32 to i64") ++
           kmgpu_l6 ("%a2av_bc64_" ++ ps_s ++ " = arith.extui %a2av_bc32_" ++ ps_s ++ " : i32 to i64") ++
           kmgpu_l6 ("%a2av_cnt_" ++ ps_s ++ " = arith.index_cast %a2av_bc64_" ++ ps_s ++ " : i64 to index") ++
           kmgpu_l6 ("%a2av_al_" ++ ps_s ++ " = arith.ori " ++ src_off_ssa ++ ", " ++ dst_off_ssa ++ " : i32") ++
           kmgpu_l6 ("%a2av_sp_" ++ ps_s ++ " = llvm.getelementptr inbounds %send_ptr[%a2av_so64_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
           kmgpu_l6 ("%a2av_dp_" ++ ps_s ++ " = llvm.getelementptr inbounds %peer_recv_" ++ ps_s ++ "[%a2av_do64_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
           ckir_emit_dynamic_byte_copy "      " ("%a2av_sp_" ++ ps_s) ("%a2av_dp_" ++ ps_s) ("%a2av_cnt_" ++ ps_s) ("%a2av_al_" ++ ps_s) ("a2av" ++ ps_s) ++
           adv_src ++
           go_peers next_src_ssa rest
       end) "%a2av_c0_i32" (seq 0 W) in
  let phase1 :=
    kmgpu_l6 "%a2av_my_row_ptr = llvm.getelementptr inbounds %my_meta_ptr[%a2av_rank_row] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32" ++
    phase1_peers in
  app [MsRawLocal (setup ++ phase0)]
      (app (ckir_sync_stmts W blocks false "a2av1" "%ep1")
           (MsRawLocal phase1 :: ckir_sync_stmts W blocks true "a2av2" "%ep2")).

Definition ckir_alltoall_varlen_bytes_labelled (W max_bytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_alltoall_varlen_bytes W max_bytes blocks threads in
  if ckir_ok K && (W <=? 8)%nat then
    let m_buf := Nat.max 1 max_bytes in
    let w_s := kmgpu_nat W in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_alltoall_varlen_bytes(" ++
      "%send_buf: memref<" ++ kmgpu_nat m_buf ++ "xi8>, " ++
      "%peer_recvs: memref<" ++ w_s ++ "xi64>, " ++
      "%peer_metas: memref<" ++ w_s ++ "xi64>, " ++
      "%send_counts: memref<" ++ w_s ++ "xi32>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%rank: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_alltoall_varlen_bytes_stmts W max_bytes blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 3.3 Broadcast Bytes ([@kcert_broadcast_bytes]) *)

Definition ckir_broadcast_bytes_stmts (W total_bytes root blocks : nat) : list mlir_stmt :=
  let m_buf := Nat.max 1 total_bytes in
  let w_s := kmgpu_nat W in
  let setup :=
    kmgpu_l6 ("// kcert.collective = broadcast_bytes (W=" ++ w_s ++ ", root=" ++ kmgpu_nat root ++ ", total_bytes=" ++ kmgpu_nat total_bytes ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in_buf : memref<" ++ kmgpu_nat m_buf ++ "xi8> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_preload_ptrs W "%peer_outs" "peer_out" ++
    kmgpu_l6 ("%cRoot_i32 = arith.constant " ++ kmgpu_nat root ++ " : i32") ++
    kmgpu_l6 "%is_root = arith.cmpi eq, %rank, %cRoot_i32 : i32" in
  let root_push :=
    kmgpu_l6 "scf.if %is_root {" ++
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         ckir_emit_static_byte_copy total_bytes true "        " "%in_ptr" ("%peer_out_" ++ ps) ("bc" ++ ps))
       (seq 0 W)) ++
    kmgpu_l6 "}" in
  MsRawLocal (setup ++ root_push) :: ckir_sync_stmts W blocks true "bc" "%ep1".

Definition ckir_broadcast_bytes_labelled (W total_bytes root blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_broadcast_bytes W total_bytes root blocks threads in
  if ckir_ok K && (W <=? 8)%nat && (root <? W)%nat then
    let m_buf := Nat.max 1 total_bytes in
    let w_s := kmgpu_nat W in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_broadcast_bytes(" ++
      "%in_buf: memref<" ++ kmgpu_nat m_buf ++ "xi8>, " ++
      "%peer_outs: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%rank: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_broadcast_bytes_stmts W total_bytes root blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 3.4 Scatter Bytes ([@kcert_scatter_bytes]) *)

Definition ckir_scatter_bytes_stmts (W shard_bytes root blocks : nat) : list mlir_stmt :=
  let m_in := Nat.max 1 (W * shard_bytes) in
  let aligned16 := Nat.eqb (shard_bytes mod 16) 0 in
  let w_s := kmgpu_nat W in
  let setup :=
    kmgpu_l6 ("// kcert.collective = scatter_bytes (W=" ++ w_s ++ ", root=" ++ kmgpu_nat root ++ ", shard_bytes=" ++ kmgpu_nat shard_bytes ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in_buf : memref<" ++ kmgpu_nat m_in ++ "xi8> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_preload_ptrs W "%peer_outs" "peer_out" ++
    kmgpu_l6 ("%cRoot_i32 = arith.constant " ++ kmgpu_nat root ++ " : i32") ++
    kmgpu_l6 "%is_root = arith.cmpi eq, %rank, %cRoot_i32 : i32" in
  let root_push :=
    kmgpu_l6 "scf.if %is_root {" ++
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let off_s := kmgpu_nat (p * shard_bytes) in
         kmgpu_l8 ("%sc_off_" ++ ps ++ " = arith.constant " ++ off_s ++ " : i64") ++
         kmgpu_l8 ("%sc_src_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%sc_off_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
         ckir_emit_static_byte_copy shard_bytes aligned16 "        " ("%sc_src_" ++ ps) ("%peer_out_" ++ ps) ("sc" ++ ps))
       (seq 0 W)) ++
    kmgpu_l6 "}" in
  MsRawLocal (setup ++ root_push) :: ckir_sync_stmts W blocks true "sc" "%ep1".

Definition ckir_scatter_bytes_labelled (W shard_bytes root blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_scatter_bytes W shard_bytes root blocks threads in
  if ckir_ok K && (W <=? 8)%nat && (root <? W)%nat then
    let m_in := Nat.max 1 (W * shard_bytes) in
    let w_s := kmgpu_nat W in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_scatter_bytes(" ++
      "%in_buf: memref<" ++ kmgpu_nat m_in ++ "xi8>, " ++
      "%peer_outs: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%rank: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_scatter_bytes_stmts W shard_bytes root blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 3.5 Gather Bytes ([@kcert_gather_bytes]) *)

Definition ckir_gather_bytes_stmts (W shard_bytes root blocks : nat) : list mlir_stmt :=
  let m_shard := Nat.max 1 shard_bytes in
  let aligned16 := Nat.eqb (shard_bytes mod 16) 0 in
  let w_s := kmgpu_nat W in
  let setup :=
    kmgpu_l6 ("// kcert.collective = gather_bytes (W=" ++ w_s ++ ", root=" ++ kmgpu_nat root ++ ", shard_bytes=" ++ kmgpu_nat shard_bytes ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in_shard : memref<" ++ kmgpu_nat m_shard ++ "xi8> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%cRoot_idx = arith.constant " ++ kmgpu_nat root ++ " : index") ++
    kmgpu_l6 ("%root_out_raw = memref.load %peer_outs[%cRoot_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%root_out_ptr = llvm.inttoptr %root_out_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%cShardB_i64 = arith.constant " ++ kmgpu_nat shard_bytes ++ " : i64") ++
    kmgpu_l6 "%rank_boff = arith.muli %rank_i64, %cShardB_i64 : i64" ++
    kmgpu_l6 "%ga_dst_ptr = llvm.getelementptr inbounds %root_out_ptr[%rank_boff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8" ++
    ckir_emit_static_byte_copy shard_bytes aligned16 "      " "%in_ptr" "%ga_dst_ptr" "ga" in
  MsRawLocal setup :: ckir_sync_stmts W blocks true "ga" "%ep1".

Definition ckir_gather_bytes_labelled (W shard_bytes root blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_gather_bytes W shard_bytes root blocks threads in
  if ckir_ok K && (W <=? 8)%nat && (root <? W)%nat then
    let m_shard := Nat.max 1 shard_bytes in
    let w_s := kmgpu_nat W in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_gather_bytes(" ++
      "%in_shard: memref<" ++ kmgpu_nat m_shard ++ "xi8>, " ++
      "%peer_outs: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%rank: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_gather_bytes_stmts W shard_bytes root blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 3.6 General Pairwise / Ring P2P Exchange Bytes ([@kcert_p2p_exchange_bytes]) *)

Definition ckir_p2p_exchange_bytes_stmts (W max_bytes blocks : nat) : list mlir_stmt :=
  let m_buf := Nat.max 1 max_bytes in
  let w_s := kmgpu_nat W in
  let setup :=
    kmgpu_l6 ("// kcert.collective = p2p_exchange_bytes (W=" ++ w_s ++ ", max_bytes=" ++ kmgpu_nat max_bytes ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%send_i = memref.extract_aligned_pointer_as_index %send_buf : memref<" ++ kmgpu_nat m_buf ++ "xi8> -> index") ++
    kmgpu_l6 "%send_q = arith.index_cast %send_i : index to i64" ++
    kmgpu_l6 "%send_ptr = llvm.inttoptr %send_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 ("%cW_i32 = arith.constant " ++ w_s ++ " : i32") ++
    kmgpu_l6 "%sp_ge0 = arith.cmpi sge, %send_peer, %c0_i32 : i32" ++
    kmgpu_l6 "%sp_ltW = arith.cmpi slt, %send_peer, %cW_i32 : i32" ++
    kmgpu_l6 "%sb_gt0 = arith.cmpi sgt, %send_bytes, %c0_i32 : i32" ++
    kmgpu_l6 "%sp_ok = arith.andi %sp_ge0, %sp_ltW : i1" ++
    kmgpu_l6 "%do_send = arith.andi %sp_ok, %sb_gt0 : i1" ++
    kmgpu_l6 "scf.if %do_send {" ++
    kmgpu_l8 "%sp_idx = arith.index_cast %send_peer : i32 to index" ++
    kmgpu_l8 ("%p2p_dst_raw = memref.load %peer_recvs[%sp_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l8 "%p2p_dst_ptr = llvm.inttoptr %p2p_dst_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l8 "%sb_idx = arith.index_cast %send_bytes : i32 to index" ++
    ckir_emit_dynamic_byte_copy "        " "%send_ptr" "%p2p_dst_ptr" "%sb_idx" "%c0_i32" "p2p" ++
    kmgpu_l6 "}" in
  MsRawLocal setup :: ckir_sync_stmts W blocks true "p2p" "%ep1".

Definition ckir_p2p_exchange_bytes_labelled (W max_bytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_p2p_exchange_bytes W max_bytes blocks threads (fun g => (g + 1) mod W) in
  if ckir_ok K && (W <=? 8)%nat then
    let m_buf := Nat.max 1 max_bytes in
    let w_s := kmgpu_nat W in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_p2p_exchange_bytes(" ++
      "%send_buf: memref<" ++ kmgpu_nat m_buf ++ "xi8>, " ++
      "%peer_recvs: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%rank: i32, " ++
      "%send_peer: i32, " ++
      "%recv_peer: i32, " ++
      "%send_bytes: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_p2p_exchange_bytes_stmts W max_bytes blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** ** 4. Typed Reduction Emitters ([f32 | bf16 | f16 | i32 | i64] x [sum | max | min]) *)

(** Shard start and length for arbitrary [N >= 0] across [W >= 2] ranks:
    rank [p] owns [[start(p), start(p) + len(p))) where
    [start(p) = p * (N / W) + min(p, N mod W)],
    [len(p) = (N / W) + (if p < N mod W then 1 else 0)]. *)
Definition ckir_shard_start (W N p : nat) : nat :=
  (p * (N / W) + Nat.min p (N mod W))%nat.

Definition ckir_shard_len (W N p : nat) : nat :=
  ((N / W) + if (p <? N mod W)%nat then 1 else 0)%nat.

Definition ckir_max_shard (W N : nat) : nat :=
  ((N + W - 1) / W)%nat.

(** *** 4.1 Typed AllReduce ([@kcert_allreduce_typed], arbitrary [N >= 0], including [N = 1]) *)

Definition ckir_allreduce_typed_stmts (W N blocks : nat) (dt : ckir_dtype) (rop : ckir_reduce_op)
    : list mlir_stmt :=
  let m_n := Nat.max 1 N in
  let max_sh := ckir_max_shard W N in
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let w_s := kmgpu_nat W in
  let w2_s := kmgpu_nat (2 * W) in
  let setup :=
    kmgpu_l6 ("// kcert.collective = allreduce_typed (W=" ++ w_s ++ ", N=" ++ kmgpu_nat N ++
              ", dt=" ++ ckir_dtype_tag dt ++ ", op=" ++ ckir_rop_tag rop ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in : memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ "> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%out_i = memref.extract_aligned_pointer_as_index %out : memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ "> -> index") ++
    kmgpu_l6 "%out_q = arith.index_cast %out_i : index to i64" ++
    kmgpu_l6 "%out_ptr = llvm.inttoptr %out_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_stg_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w2_s ++ "xi64>") ++
    kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%cMaxSh_i64 = arith.constant " ++ kmgpu_nat max_sh ++ " : i64") ++
    kmgpu_l6 "%rank_stg_off = arith.muli %rank_i64, %cMaxSh_i64 : i64" ++
    kmgpu_preload_ptrs_off (2 * W) 0 W "%peer_bufs" "peer_stg" ++
    kmgpu_preload_ptrs_off (2 * W) W W "%peer_bufs" "peer_out" in
  let phase0 :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let st := ckir_shard_start W N p in
         let ln := ckir_shard_len W N p in
         if Nat.eqb ln 0 then ""
         else
           kmgpu_l6 ("%p0_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
           kmgpu_l6 ("%p0_ne_" ++ ps ++ " = arith.cmpi ne, %p0_cp_" ++ ps ++ ", %rank : i32") ++
           kmgpu_l6 ("scf.if %p0_ne_" ++ ps ++ " {") ++
           kmgpu_l8 ("%p0_st_" ++ ps ++ " = arith.constant " ++ kmgpu_nat st ++ " : i64") ++
           kmgpu_l8 ("%p0_ln_" ++ ps ++ " = arith.constant " ++ kmgpu_nat ln ++ " : index") ++
           kmgpu_l8 ("%p0_sb_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%p0_st_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_l8 ("%p0_db_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%rank_stg_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_l8 ("scf.for %p0_i_" ++ ps ++ " = %gid to %p0_ln_" ++ ps ++ " step %total_threads {") ++
           kmgpu_l10 ("%p0_i64_" ++ ps ++ " = arith.index_cast %p0_i_" ++ ps ++ " : index to i64") ++
           kmgpu_l10 ("%p0_sp_" ++ ps ++ " = llvm.getelementptr inbounds %p0_sb_" ++ ps ++ "[%p0_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_l10 ("%p0_dp_" ++ ps ++ " = llvm.getelementptr inbounds %p0_db_" ++ ps ++ "[%p0_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_l10 ("%p0_v_" ++ ps ++ " = llvm.load %p0_sp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
           kmgpu_l10 ("llvm.store %p0_v_" ++ ps ++ ", %p0_dp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>") ++
           kmgpu_l8 "}" ++
           kmgpu_l6 "}")
       (seq 0 W)) in
  let phase1 :=
    kmgpu_concat
      (map (fun r =>
         let rs := kmgpu_nat r in
         let st := ckir_shard_start W N r in
         let ln := ckir_shard_len W N r in
         if Nat.eqb ln 0 then ""
         else
           let peers_other := filter (fun p => negb (Nat.eqb p r)) (seq 0 W) in
           let red_chain :=
             (fix go_red (idx : nat) (prev : string) (ps : list nat) : string * string :=
                match ps with
                | [] => ("", prev)
                | p :: rest =>
                    let ps_s := kmgpu_nat p in
                    let nxt := "%r" ++ rs ++ "_acc_" ++ kmgpu_nat idx in
                    let step_s :=
                      kmgpu_l10 ("%r" ++ rs ++ "_so_" ++ ps_s ++ " = arith.constant " ++ kmgpu_nat (p * max_sh) ++ " : i64") ++
                      kmgpu_l10 ("%r" ++ rs ++ "_si_" ++ ps_s ++ " = arith.addi %r" ++ rs ++ "_so_" ++ ps_s ++ ", %r" ++ rs ++ "_i64 : i64") ++
                      kmgpu_l10 ("%r" ++ rs ++ "_sp_" ++ ps_s ++ " = llvm.getelementptr inbounds %self_stg_ptr[%r" ++ rs ++ "_si_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
                      kmgpu_l10 ("%r" ++ rs ++ "_sv_" ++ ps_s ++ " = llvm.load %r" ++ rs ++ "_sp_" ++ ps_s ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
                      ckir_emit_scalar_reduce_op dt rop "          " nxt prev ("%r" ++ rs ++ "_sv_" ++ ps_s) ("r" ++ rs ++ "_p" ++ ps_s) in
                    let '(tail_s, final_v) := go_red (idx + 1)%nat nxt rest in
                    (step_s ++ tail_s, final_v)
                end) 0 ("%r" ++ rs ++ "_v0") peers_other in
           let '(red_code, final_ssa) := red_chain in
           let push_outs :=
             kmgpu_concat
               (map (fun p =>
                  let ps_s := kmgpu_nat p in
                  kmgpu_l10 ("%r" ++ rs ++ "_po_" ++ ps_s ++ " = llvm.getelementptr inbounds %peer_out_" ++ ps_s ++ "[%r" ++ rs ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
                  kmgpu_l10 ("llvm.store " ++ final_ssa ++ ", %r" ++ rs ++ "_po_" ++ ps_s ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>"))
                peers_other) in
           kmgpu_l6 ("%p1_cr_" ++ rs ++ " = arith.constant " ++ rs ++ " : i32") ++
           kmgpu_l6 ("%p1_eq_" ++ rs ++ " = arith.cmpi eq, %rank, %p1_cr_" ++ rs ++ " : i32") ++
           kmgpu_l6 ("scf.if %p1_eq_" ++ rs ++ " {") ++
           kmgpu_l8 ("%p1_st_" ++ rs ++ " = arith.constant " ++ kmgpu_nat st ++ " : i64") ++
           kmgpu_l8 ("%p1_ln_" ++ rs ++ " = arith.constant " ++ kmgpu_nat ln ++ " : index") ++
           kmgpu_l8 ("scf.for %r" ++ rs ++ "_i = %gid to %p1_ln_" ++ rs ++ " step %total_threads {") ++
           kmgpu_l10 ("%r" ++ rs ++ "_i64 = arith.index_cast %r" ++ rs ++ "_i : index to i64") ++
           kmgpu_l10 ("%r" ++ rs ++ "_gi = arith.addi %p1_st_" ++ rs ++ ", %r" ++ rs ++ "_i64 : i64") ++
           kmgpu_l10 ("%r" ++ rs ++ "_ip = llvm.getelementptr inbounds %in_ptr[%r" ++ rs ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_l10 ("%r" ++ rs ++ "_v0 = llvm.load %r" ++ rs ++ "_ip {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
           red_code ++
           kmgpu_l10 ("%r" ++ rs ++ "_op = llvm.getelementptr inbounds %out_ptr[%r" ++ rs ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_l10 ("llvm.store " ++ final_ssa ++ ", %r" ++ rs ++ "_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>") ++
           push_outs ++
           kmgpu_l8 "}" ++
           kmgpu_l6 "}")
       (seq 0 W)) in
  app [MsRawLocal (setup ++ phase0)]
      (app (ckir_sync_stmts W blocks false "ar1" "%ep1")
           (MsRawLocal phase1 :: ckir_sync_stmts W blocks true "ar2" "%ep2")).

Definition ckir_allreduce_typed_labelled (W N blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max_abs : Z)
    : mgpu_compile_label * string * string :=
  let K := ckir_allreduce W N blocks threads dt rop fp16_max_abs in
  if ckir_ok K && (W <=? 8)%nat && negb (ckir_is_raw_bytes dt) then
    let m_n := Nat.max 1 N in
    let ty := ckir_mlir_elem_type dt in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_allreduce_typed(" ++
      "%in: memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ ">, " ++
      "%out: memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ ">, " ++
      "%peer_bufs: memref<" ++ kmgpu_nat (2 * W) ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ kmgpu_nat W ++ "xi64>, " ++
      "%rank: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_allreduce_typed_stmts W N blocks dt rop in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 4.2 Typed ReduceScatter ([@kcert_reducescatter_typed]) *)

Definition ckir_reducescatter_typed_stmts (W N blocks : nat) (dt : ckir_dtype) (rop : ckir_reduce_op)
    : list mlir_stmt :=
  let shard := (N / W)%nat in
  let m_n := Nat.max 1 N in
  let m_sh := Nat.max 1 shard in
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let w_s := kmgpu_nat W in
  let vec_mode := ckir_vec128_sum_mode dt rop shard in
  let vec_align_setup :=
    match vec_mode with
    | None => ""
    | Some _ =>
        kmgpu_l6 "%vec_c15_i64 = arith.constant 15 : i64" ++
        kmgpu_l6 "%vec_c0_i64 = arith.constant 0 : i64" ++
        kmgpu_l6 "%vec_in_rem = arith.andi %in_q, %vec_c15_i64 : i64" ++
        kmgpu_l6 "%vec_in_a16 = arith.cmpi eq, %vec_in_rem, %vec_c0_i64 : i64" ++
        kmgpu_l6 "%vec_io_or = arith.ori %in_q, %out_q : i64" ++
        kmgpu_l6 "%vec_io_rem = arith.andi %vec_io_or, %vec_c15_i64 : i64" ++
        kmgpu_l6 "%vec_io_a16 = arith.cmpi eq, %vec_io_rem, %vec_c0_i64 : i64"
    end in
  let setup :=
    kmgpu_l6 ("// kcert.collective = reducescatter_typed (W=" ++ w_s ++ ", N=" ++ kmgpu_nat N ++
              ", dt=" ++ ckir_dtype_tag dt ++ ", op=" ++ ckir_rop_tag rop ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in : memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ "> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%out_i = memref.extract_aligned_pointer_as_index %out : memref<" ++ kmgpu_nat m_sh ++ "x" ++ ty ++ "> -> index") ++
    kmgpu_l6 "%out_q = arith.index_cast %out_i : index to i64" ++
    kmgpu_l6 "%out_ptr = llvm.inttoptr %out_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_stg_raw = memref.load %peer_stg_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%cSh_idx = arith.constant " ++ kmgpu_nat shard ++ " : index") ++
    kmgpu_l6 ("%cSh_i64 = arith.constant " ++ kmgpu_nat shard ++ " : i64") ++
    kmgpu_l6 "%rank_sh_off = arith.muli %rank_i64, %cSh_i64 : i64" ++
    kmgpu_preload_ptrs W "%peer_stg_bufs" "peer_stg" ++
    vec_align_setup in
  let scalar_phase0 (ind : string) : string :=
    let ind2 := ind ++ "  " in
    let ind4 := ind ++ "    " in
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let soff := (p * shard)%nat in
         kmgpu_line ind ("%rs0_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
         kmgpu_line ind ("%rs0_ne_" ++ ps ++ " = arith.cmpi ne, %rs0_cp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_line ind ("scf.if %rs0_ne_" ++ ps ++ " {") ++
         kmgpu_line ind2 ("%rs0_so_" ++ ps ++ " = arith.constant " ++ kmgpu_nat soff ++ " : i64") ++
         kmgpu_line ind2 ("%rs0_sb_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%rs0_so_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
         kmgpu_line ind2 ("%rs0_db_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%rank_sh_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
         kmgpu_line ind2 ("scf.for %rs0_i_" ++ ps ++ " = %gid to %cSh_idx step %total_threads {") ++
         kmgpu_line ind4 ("%rs0_i64_" ++ ps ++ " = arith.index_cast %rs0_i_" ++ ps ++ " : index to i64") ++
         kmgpu_line ind4 ("%rs0_sp_" ++ ps ++ " = llvm.getelementptr inbounds %rs0_sb_" ++ ps ++ "[%rs0_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
         kmgpu_line ind4 ("%rs0_dp_" ++ ps ++ " = llvm.getelementptr inbounds %rs0_db_" ++ ps ++ "[%rs0_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
         kmgpu_line ind4 ("%rs0_v_" ++ ps ++ " = llvm.load %rs0_sp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
         kmgpu_line ind4 ("llvm.store %rs0_v_" ++ ps ++ ", %rs0_dp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>") ++
         kmgpu_line ind2 "}" ++
         kmgpu_line ind "}")
       (seq 0 W)) in
  let phase0 :=
    if Nat.eqb shard 0 then ""
    else
      match vec_mode with
      | None => scalar_phase0 "      "
      | Some (_, vty, sh_vec) =>
          let vec_push :=
            kmgpu_l8 ("%rs0v_cSh_idx = arith.constant " ++ kmgpu_nat sh_vec ++ " : index") ++
            kmgpu_l8 ("%rs0v_cSh_i64 = arith.constant " ++ kmgpu_nat sh_vec ++ " : i64") ++
            kmgpu_l8 "%rs0v_rank_off = arith.muli %rank_i64, %rs0v_cSh_i64 : i64" ++
            kmgpu_concat
              (map (fun p =>
                 let ps := kmgpu_nat p in
                 let soff := (p * sh_vec)%nat in
                 kmgpu_l8 ("%rs0v_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
                 kmgpu_l8 ("%rs0v_ne_" ++ ps ++ " = arith.cmpi ne, %rs0v_cp_" ++ ps ++ ", %rank : i32") ++
                 kmgpu_l8 ("scf.if %rs0v_ne_" ++ ps ++ " {") ++
                 kmgpu_l10 ("%rs0v_so_" ++ ps ++ " = arith.constant " ++ kmgpu_nat soff ++ " : i64") ++
                 kmgpu_l10 ("%rs0v_sb_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%rs0v_so_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
                 kmgpu_l10 ("%rs0v_db_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%rs0v_rank_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
                 kmgpu_l10 ("scf.for %rs0v_i_" ++ ps ++ " = %gid to %rs0v_cSh_idx step %total_threads {") ++
                 kmgpu_l12 ("%rs0v_i64_" ++ ps ++ " = arith.index_cast %rs0v_i_" ++ ps ++ " : index to i64") ++
                 kmgpu_l12 ("%rs0v_sp_" ++ ps ++ " = llvm.getelementptr inbounds %rs0v_sb_" ++ ps ++ "[%rs0v_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
                 kmgpu_l12 ("%rs0v_dp_" ++ ps ++ " = llvm.getelementptr inbounds %rs0v_db_" ++ ps ++ "[%rs0v_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
                 kmgpu_l12 ("%rs0v_v_" ++ ps ++ " = llvm.load %rs0v_sp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty) ++
                 kmgpu_l12 ("llvm.store %rs0v_v_" ++ ps ++ ", %rs0v_dp_" ++ ps ++ " {alignment = 16 : i64} : " ++ vty ++ ", !llvm.ptr<1>") ++
                 kmgpu_l10 "}" ++
                 kmgpu_l8 "}")
               (seq 0 W)) in
          kmgpu_l6 "scf.if %vec_in_a16 {" ++
          vec_push ++
          kmgpu_l6 "} else {" ++
          scalar_phase0 "        " ++
          kmgpu_l6 "}"
      end in
  let scalar_phase1 (ind : string) : string :=
    let ind2 := ind ++ "  " in
    let ind4 := ind ++ "    " in
    let last_acc := "%rs1_acc_" ++ kmgpu_nat (W - 1) in
    let red_steps :=
      kmgpu_concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           let prev := if Nat.eqb p 0 then "%rs1_v0" else "%rs1_acc_" ++ kmgpu_nat (p - 1) in
           kmgpu_line ind2 ("%rs1_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
           kmgpu_line ind2 ("%rs1_ne_" ++ ps ++ " = arith.cmpi ne, %rs1_cp_" ++ ps ++ ", %rank : i32") ++
           kmgpu_line ind2 ("%rs1_acc_" ++ ps ++ " = scf.if %rs1_ne_" ++ ps ++ " -> (" ++ ty ++ ") {") ++
           kmgpu_line ind4 ("%rs1_so_" ++ ps ++ " = arith.constant " ++ kmgpu_nat (p * shard) ++ " : i64") ++
           kmgpu_line ind4 ("%rs1_si_" ++ ps ++ " = arith.addi %rs1_so_" ++ ps ++ ", %rs1_i64 : i64") ++
           kmgpu_line ind4 ("%rs1_sp_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%rs1_si_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_line ind4 ("%rs1_sv_" ++ ps ++ " = llvm.load %rs1_sp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
           ckir_emit_scalar_reduce_op dt rop ind4 ("%rs1_r_" ++ ps) prev ("%rs1_sv_" ++ ps) ("rs1_p" ++ ps) ++
           kmgpu_line ind4 ("scf.yield %rs1_r_" ++ ps ++ " : " ++ ty) ++
           kmgpu_line ind2 "} else {" ++
           kmgpu_line ind4 ("scf.yield " ++ prev ++ " : " ++ ty) ++
           kmgpu_line ind2 "}")
         (seq 0 W)) in
    kmgpu_line ind ("%rs1_in_base = llvm.getelementptr inbounds %in_ptr[%rank_sh_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
    kmgpu_line ind "scf.for %rs1_i = %gid to %cSh_idx step %total_threads {" ++
    kmgpu_line ind2 "%rs1_i64 = arith.index_cast %rs1_i : index to i64" ++
    kmgpu_line ind2 ("%rs1_ip = llvm.getelementptr inbounds %rs1_in_base[%rs1_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
    kmgpu_line ind2 ("%rs1_v0 = llvm.load %rs1_ip {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
    red_steps ++
    kmgpu_line ind2 ("%rs1_op = llvm.getelementptr inbounds %out_ptr[%rs1_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
    kmgpu_line ind2 ("llvm.store " ++ last_acc ++ ", %rs1_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>") ++
    kmgpu_line ind "}" in
  let phase1 :=
    if Nat.eqb shard 0 then ""
    else
      match vec_mode with
      | None => scalar_phase1 "      "
      | Some (is_bf16, vty, sh_vec) =>
          let bf_consts :=
            if is_bf16 then
              kmgpu_l8 "%vbf_c0_i32 = arith.constant 0 : i32" ++
              kmgpu_l8 "%vbf_c1_i32 = arith.constant 1 : i32" ++
              kmgpu_l8 "%vbf_c2_i32 = arith.constant 2 : i32" ++
              kmgpu_l8 "%vbf_c3_i32 = arith.constant 3 : i32"
            else "" in
          let hoist_peers :=
            kmgpu_concat
              (map (fun p =>
                 let ps := kmgpu_nat p in
                 kmgpu_l8 ("%rs1v_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
                 kmgpu_l8 ("%rs1v_ne_" ++ ps ++ " = arith.cmpi ne, %rs1v_cp_" ++ ps ++ ", %rank : i32") ++
                 kmgpu_l8 ("%rs1v_so_" ++ ps ++ " = arith.constant " ++ kmgpu_nat (p * sh_vec) ++ " : i64") ++
                 kmgpu_l8 ("%rs1v_stg_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%rs1v_so_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty))
               (seq 0 W)) in
          let last_acc := "%rs1v_acc_" ++ kmgpu_nat (W - 1) in
          let red_steps :=
            kmgpu_concat
              (map (fun p =>
                 let ps := kmgpu_nat p in
                 let prev := if Nat.eqb p 0 then "%rs1v_v0" else "%rs1v_acc_" ++ kmgpu_nat (p - 1) in
                 kmgpu_l10 ("%rs1v_acc_" ++ ps ++ " = scf.if %rs1v_ne_" ++ ps ++ " -> (" ++ vty ++ ") {") ++
                 kmgpu_l12 ("%rs1v_sp_" ++ ps ++ " = llvm.getelementptr inbounds %rs1v_stg_" ++ ps ++ "[%rs1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
                 kmgpu_l12 ("%rs1v_sv_" ++ ps ++ " = llvm.load %rs1v_sp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty) ++
                 ckir_emit_vec_sum_op is_bf16 "            " ("%rs1v_r_" ++ ps) prev ("%rs1v_sv_" ++ ps) ("rs1v_p" ++ ps) ++
                 kmgpu_l12 ("scf.yield %rs1v_r_" ++ ps ++ " : " ++ vty) ++
                 kmgpu_l10 "} else {" ++
                 kmgpu_l12 ("scf.yield " ++ prev ++ " : " ++ vty) ++
                 kmgpu_l10 "}")
               (seq 0 W)) in
          kmgpu_l6 "scf.if %vec_io_a16 {" ++
          bf_consts ++
          kmgpu_l8 ("%rs1v_cSh_idx = arith.constant " ++ kmgpu_nat sh_vec ++ " : index") ++
          kmgpu_l8 ("%rs1v_cSh_i64 = arith.constant " ++ kmgpu_nat sh_vec ++ " : i64") ++
          kmgpu_l8 "%rs1v_rank_off = arith.muli %rank_i64, %rs1v_cSh_i64 : i64" ++
          kmgpu_l8 ("%rs1v_in_base = llvm.getelementptr inbounds %in_ptr[%rs1v_rank_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
          hoist_peers ++
          kmgpu_l8 "scf.for %rs1v_i = %gid to %rs1v_cSh_idx step %total_threads {" ++
          kmgpu_l10 "%rs1v_i64 = arith.index_cast %rs1v_i : index to i64" ++
          kmgpu_l10 ("%rs1v_ip = llvm.getelementptr inbounds %rs1v_in_base[%rs1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
          kmgpu_l10 ("%rs1v_v0 = llvm.load %rs1v_ip {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty) ++
          red_steps ++
          kmgpu_l10 ("%rs1v_op = llvm.getelementptr inbounds %out_ptr[%rs1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
          kmgpu_l10 ("llvm.store " ++ last_acc ++ ", %rs1v_op {alignment = 16 : i64} : " ++ vty ++ ", !llvm.ptr<1>") ++
          kmgpu_l8 "}" ++
          kmgpu_l6 "} else {" ++
          scalar_phase1 "        " ++
          kmgpu_l6 "}"
      end in
  app [MsRawLocal (setup ++ phase0)]
      (app (ckir_sync_stmts W blocks false "rs1" "%ep1")
           (MsRawLocal phase1 :: ckir_sync_stmts W blocks true "rs2" "%ep2")).

Definition ckir_reducescatter_typed_labelled (W N blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max_abs : Z)
    : mgpu_compile_label * string * string :=
  let K := ckir_reducescatter W N blocks threads dt rop fp16_max_abs in
  if ckir_ok K && (W <=? 8)%nat && (N mod W =? 0)%nat && negb (ckir_is_raw_bytes dt) then
    let shard := (N / W)%nat in
    let m_n := Nat.max 1 N in
    let m_sh := Nat.max 1 shard in
    let ty := ckir_mlir_elem_type dt in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_reducescatter_typed(" ++
      "%in: memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ ">, " ++
      "%out: memref<" ++ kmgpu_nat m_sh ++ "x" ++ ty ++ ">, " ++
      "%peer_stg_bufs: memref<" ++ kmgpu_nat W ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ kmgpu_nat W ++ "xi64>, " ++
      "%rank: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_reducescatter_typed_stmts W N blocks dt rop in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 4.3 Typed Root-Only Reduce ([@kcert_reduce_typed]) *)

Definition ckir_reduce_typed_stmts (W N root blocks : nat) (dt : ckir_dtype) (rop : ckir_reduce_op)
    : list mlir_stmt :=
  let m_n := Nat.max 1 N in
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let w_s := kmgpu_nat W in
  let vec_mode := ckir_vec128_sum_mode dt rop N in
  let vec_align_setup :=
    match vec_mode with
    | None => ""
    | Some _ =>
        kmgpu_l6 "%vec_c15_i64 = arith.constant 15 : i64" ++
        kmgpu_l6 "%vec_c0_i64 = arith.constant 0 : i64" ++
        kmgpu_l6 "%vec_in_rem = arith.andi %in_q, %vec_c15_i64 : i64" ++
        kmgpu_l6 "%vec_in_a16 = arith.cmpi eq, %vec_in_rem, %vec_c0_i64 : i64" ++
        kmgpu_l6 "%vec_io_or = arith.ori %in_q, %out_q : i64" ++
        kmgpu_l6 "%vec_io_rem = arith.andi %vec_io_or, %vec_c15_i64 : i64" ++
        kmgpu_l6 "%vec_io_a16 = arith.cmpi eq, %vec_io_rem, %vec_c0_i64 : i64"
    end in
  let setup :=
    kmgpu_l6 ("// kcert.collective = reduce_typed (W=" ++ w_s ++ ", root=" ++ kmgpu_nat root ++
              ", N=" ++ kmgpu_nat N ++ ", dt=" ++ ckir_dtype_tag dt ++ ", op=" ++ ckir_rop_tag rop ++ ")") ++
    ckir_common_prologue W blocks ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in : memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ "> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%out_i = memref.extract_aligned_pointer_as_index %out : memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ "> -> index") ++
    kmgpu_l6 "%out_q = arith.index_cast %out_i : index to i64" ++
    kmgpu_l6 "%out_ptr = llvm.inttoptr %out_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%cRoot_i32 = arith.constant " ++ kmgpu_nat root ++ " : i32") ++
    kmgpu_l6 ("%cRoot_idx = arith.constant " ++ kmgpu_nat root ++ " : index") ++
    kmgpu_l6 "%is_root = arith.cmpi eq, %rank, %cRoot_i32 : i32" ++
    kmgpu_l6 "%not_root = arith.cmpi ne, %rank, %cRoot_i32 : i32" ++
    kmgpu_l6 ("%root_stg_raw = memref.load %peer_stg_bufs[%cRoot_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%root_stg_ptr = llvm.inttoptr %root_stg_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%cN_idx = arith.constant " ++ kmgpu_nat N ++ " : index") ++
    kmgpu_l6 ("%cN_i64 = arith.constant " ++ kmgpu_nat N ++ " : i64") ++
    vec_align_setup in
  let scalar_phase0_body (ind : string) : string :=
    let ind2 := ind ++ "  " in
    kmgpu_line ind "%rd0_off = arith.muli %rank_i64, %cN_i64 : i64" ++
    kmgpu_line ind ("%rd0_db = llvm.getelementptr inbounds %root_stg_ptr[%rd0_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
    kmgpu_line ind "scf.for %rd0_i = %gid to %cN_idx step %total_threads {" ++
    kmgpu_line ind2 "%rd0_i64 = arith.index_cast %rd0_i : index to i64" ++
    kmgpu_line ind2 ("%rd0_sp = llvm.getelementptr inbounds %in_ptr[%rd0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
    kmgpu_line ind2 ("%rd0_dp = llvm.getelementptr inbounds %rd0_db[%rd0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
    kmgpu_line ind2 ("%rd0_v = llvm.load %rd0_sp {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
    kmgpu_line ind2 ("llvm.store %rd0_v, %rd0_dp {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>") ++
    kmgpu_line ind "}" in
  let phase0 :=
    if Nat.eqb N 0 then ""
    else
      match vec_mode with
      | None =>
          kmgpu_l6 "scf.if %not_root {" ++
          scalar_phase0_body "        " ++
          kmgpu_l6 "}"
      | Some (_, vty, n_vec) =>
          kmgpu_l6 "scf.if %not_root {" ++
          kmgpu_l8 "scf.if %vec_in_a16 {" ++
          kmgpu_l10 ("%rd0v_cN_idx = arith.constant " ++ kmgpu_nat n_vec ++ " : index") ++
          kmgpu_l10 ("%rd0v_cN_i64 = arith.constant " ++ kmgpu_nat n_vec ++ " : i64") ++
          kmgpu_l10 "%rd0v_off = arith.muli %rank_i64, %rd0v_cN_i64 : i64" ++
          kmgpu_l10 ("%rd0v_db = llvm.getelementptr inbounds %root_stg_ptr[%rd0v_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
          kmgpu_l10 "scf.for %rd0v_i = %gid to %rd0v_cN_idx step %total_threads {" ++
          kmgpu_l12 "%rd0v_i64 = arith.index_cast %rd0v_i : index to i64" ++
          kmgpu_l12 ("%rd0v_sp = llvm.getelementptr inbounds %in_ptr[%rd0v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
          kmgpu_l12 ("%rd0v_dp = llvm.getelementptr inbounds %rd0v_db[%rd0v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
          kmgpu_l12 ("%rd0v_v = llvm.load %rd0v_sp {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty) ++
          kmgpu_l12 ("llvm.store %rd0v_v, %rd0v_dp {alignment = 16 : i64} : " ++ vty ++ ", !llvm.ptr<1>") ++
          kmgpu_l10 "}" ++
          kmgpu_l8 "} else {" ++
          scalar_phase0_body "          " ++
          kmgpu_l8 "}" ++
          kmgpu_l6 "}"
      end in
  let peers_other := filter (fun p => negb (Nat.eqb p root)) (seq 0 W) in
  let scalar_phase1_body (ind : string) : string :=
    let ind2 := ind ++ "  " in
    let '(red_code, final_ssa) :=
      (fix go_red (idx : nat) (prev : string) (ps : list nat) : string * string :=
         match ps with
         | [] => ("", prev)
         | p :: rest =>
             let ps_s := kmgpu_nat p in
             let nxt := "%rd1_acc_" ++ kmgpu_nat idx in
             let step_s :=
               kmgpu_line ind2 ("%rd1_so_" ++ ps_s ++ " = arith.constant " ++ kmgpu_nat (p * N) ++ " : i64") ++
               kmgpu_line ind2 ("%rd1_si_" ++ ps_s ++ " = arith.addi %rd1_so_" ++ ps_s ++ ", %rd1_i64 : i64") ++
               kmgpu_line ind2 ("%rd1_sp_" ++ ps_s ++ " = llvm.getelementptr inbounds %root_stg_ptr[%rd1_si_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
               kmgpu_line ind2 ("%rd1_sv_" ++ ps_s ++ " = llvm.load %rd1_sp_" ++ ps_s ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
               ckir_emit_scalar_reduce_op dt rop ind2 nxt prev ("%rd1_sv_" ++ ps_s) ("rd1_p" ++ ps_s) in
             let '(tail_s, final_v) := go_red (idx + 1)%nat nxt rest in
             (step_s ++ tail_s, final_v)
         end) 0 "%rd1_v0" peers_other in
    kmgpu_line ind "scf.for %rd1_i = %gid to %cN_idx step %total_threads {" ++
    kmgpu_line ind2 "%rd1_i64 = arith.index_cast %rd1_i : index to i64" ++
    kmgpu_line ind2 ("%rd1_ip = llvm.getelementptr inbounds %in_ptr[%rd1_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
    kmgpu_line ind2 ("%rd1_v0 = llvm.load %rd1_ip {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
    red_code ++
    kmgpu_line ind2 ("%rd1_op = llvm.getelementptr inbounds %out_ptr[%rd1_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
    kmgpu_line ind2 ("llvm.store " ++ final_ssa ++ ", %rd1_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>") ++
    kmgpu_line ind "}" in
  let phase1 :=
    if Nat.eqb N 0 then ""
    else
      match vec_mode with
      | None =>
          kmgpu_l6 "scf.if %is_root {" ++
          scalar_phase1_body "        " ++
          kmgpu_l6 "}"
      | Some (is_bf16, vty, n_vec) =>
          let bf_consts :=
            if is_bf16 then
              kmgpu_l10 "%vbf_c0_i32 = arith.constant 0 : i32" ++
              kmgpu_l10 "%vbf_c1_i32 = arith.constant 1 : i32" ++
              kmgpu_l10 "%vbf_c2_i32 = arith.constant 2 : i32" ++
              kmgpu_l10 "%vbf_c3_i32 = arith.constant 3 : i32"
            else "" in
          let hoist_peers :=
            kmgpu_concat
              (map (fun p =>
                 let ps_s := kmgpu_nat p in
                 kmgpu_l10 ("%rd1v_so_" ++ ps_s ++ " = arith.constant " ++ kmgpu_nat (p * n_vec) ++ " : i64") ++
                 kmgpu_l10 ("%rd1v_stg_" ++ ps_s ++ " = llvm.getelementptr inbounds %root_stg_ptr[%rd1v_so_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty))
               peers_other) in
          let '(red_code, final_ssa) :=
            (fix go_red (idx : nat) (prev : string) (ps : list nat) : string * string :=
               match ps with
               | [] => ("", prev)
               | p :: rest =>
                   let ps_s := kmgpu_nat p in
                   let nxt := "%rd1v_acc_" ++ kmgpu_nat idx in
                   let step_s :=
                     kmgpu_l12 ("%rd1v_sp_" ++ ps_s ++ " = llvm.getelementptr inbounds %rd1v_stg_" ++ ps_s ++ "[%rd1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
                     kmgpu_l12 ("%rd1v_sv_" ++ ps_s ++ " = llvm.load %rd1v_sp_" ++ ps_s ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty) ++
                     ckir_emit_vec_sum_op is_bf16 "            " nxt prev ("%rd1v_sv_" ++ ps_s) ("rd1v_p" ++ ps_s) in
                   let '(tail_s, final_v) := go_red (idx + 1)%nat nxt rest in
                   (step_s ++ tail_s, final_v)
               end) 0 "%rd1v_v0" peers_other in
          kmgpu_l6 "scf.if %is_root {" ++
          kmgpu_l8 "scf.if %vec_io_a16 {" ++
          bf_consts ++
          kmgpu_l10 ("%rd1v_cN_idx = arith.constant " ++ kmgpu_nat n_vec ++ " : index") ++
          hoist_peers ++
          kmgpu_l10 "scf.for %rd1v_i = %gid to %rd1v_cN_idx step %total_threads {" ++
          kmgpu_l12 "%rd1v_i64 = arith.index_cast %rd1v_i : index to i64" ++
          kmgpu_l12 ("%rd1v_ip = llvm.getelementptr inbounds %in_ptr[%rd1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
          kmgpu_l12 ("%rd1v_v0 = llvm.load %rd1v_ip {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty) ++
          red_code ++
          kmgpu_l12 ("%rd1v_op = llvm.getelementptr inbounds %out_ptr[%rd1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
          kmgpu_l12 ("llvm.store " ++ final_ssa ++ ", %rd1v_op {alignment = 16 : i64} : " ++ vty ++ ", !llvm.ptr<1>") ++
          kmgpu_l10 "}" ++
          kmgpu_l8 "} else {" ++
          scalar_phase1_body "          " ++
          kmgpu_l8 "}" ++
          kmgpu_l6 "}"
      end in
  app [MsRawLocal (setup ++ phase0)]
      (app (ckir_sync_stmts W blocks false "rd1" "%ep1")
           (MsRawLocal phase1 :: ckir_sync_stmts W blocks true "rd2" "%ep2")).

Definition ckir_reduce_typed_labelled (W N root blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max_abs : Z)
    : mgpu_compile_label * string * string :=
  let K := ckir_reduce W N root blocks threads dt rop fp16_max_abs in
  if ckir_ok K && (W <=? 8)%nat && (root <? W)%nat && negb (ckir_is_raw_bytes dt) then
    let m_n := Nat.max 1 N in
    let ty := ckir_mlir_elem_type dt in
    let is_single := Nat.eqb blocks 1 in
    let header :=
      "gpu.func @kcert_reduce_typed(" ++
      "%in: memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ ">, " ++
      "%out: memref<" ++ kmgpu_nat m_n ++ "x" ++ ty ++ ">, " ++
      "%peer_stg_bufs: memref<" ++ kmgpu_nat W ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ kmgpu_nat W ++ "xi64>, " ++
      "%rank: i32, " ++
      "%epoch_base: i32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_reduce_typed_stmts W N root blocks dt rop in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** ** 5. Unified [compile_ckir_program] Entry & Certification Theorems *)

Definition compile_ckir_program (K : ckir_program) : mgpu_compile_label * string * string :=
  if ckir_ok K then
    let stmts := lower_ckir_to_stmts K in
    (MgpuProtocolCertified,
     render_mlir_stmts stmts,
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

Theorem compile_ckir_program_certified_sound : forall K mlir mjson,
  compile_ckir_program K = (MgpuProtocolCertified, mlir, mjson) ->
  ckir_ok K = true /\
  protocol_semantic_ok (project_emitted_to_cprog (ckir_to_emitted_program K)) /\
  mjson = sync_manifest_to_json (expected_sync_manifest K).
Proof.
  intros K mlir mjson Hc.
  unfold compile_ckir_program in Hc.
  destruct (ckir_ok K) eqn:Hok; [| discriminate].
  inversion Hc; subst mlir mjson.
  split; [reflexivity |].
  split.
  - exact (proj1 (ckir_ok_implies_certified_drf_ra K Hok)).
  - rewrite extract_sync_manifest_lower_ckir_exact. reflexivity.
Qed.

Theorem ckir_allgather_bytes_labelled_certified : forall W total_bytes blocks threads mlir mjson,
  ckir_allgather_bytes_labelled W total_bytes blocks threads = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog (ckir_to_emitted_program (ckir_allgather_bytes W total_bytes blocks threads))).
Proof.
  intros W total_bytes blocks threads mlir mjson H.
  unfold ckir_allgather_bytes_labelled in H.
  destruct (ckir_ok (ckir_allgather_bytes W total_bytes blocks threads)) eqn:Hok; cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_alltoall_bytes_labelled_certified : forall W max_bytes blocks threads mlir mjson,
  ckir_alltoall_bytes_labelled W max_bytes blocks threads = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog (ckir_to_emitted_program (ckir_alltoall_bytes W max_bytes blocks threads))).
Proof.
  intros W max_bytes blocks threads mlir mjson H.
  unfold ckir_alltoall_bytes_labelled in H.
  destruct (ckir_ok (ckir_alltoall_bytes W max_bytes blocks threads)) eqn:Hok; cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_alltoall_varlen_bytes_labelled_certified : forall W max_bytes blocks threads mlir mjson,
  ckir_alltoall_varlen_bytes_labelled W max_bytes blocks threads = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog (ckir_to_emitted_program (ckir_alltoall_varlen_bytes W max_bytes blocks threads))).
Proof.
  intros W max_bytes blocks threads mlir mjson H.
  unfold ckir_alltoall_varlen_bytes_labelled in H.
  destruct (ckir_ok (ckir_alltoall_varlen_bytes W max_bytes blocks threads)) eqn:Hok; cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_broadcast_bytes_labelled_certified : forall W total_bytes root blocks threads mlir mjson,
  ckir_broadcast_bytes_labelled W total_bytes root blocks threads = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog (ckir_to_emitted_program (ckir_broadcast_bytes W total_bytes root blocks threads))).
Proof.
  intros W total_bytes root blocks threads mlir mjson H.
  unfold ckir_broadcast_bytes_labelled in H.
  destruct (ckir_ok (ckir_broadcast_bytes W total_bytes root blocks threads)) eqn:Hok; cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_scatter_bytes_labelled_certified : forall W shard_bytes root blocks threads mlir mjson,
  ckir_scatter_bytes_labelled W shard_bytes root blocks threads = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog (ckir_to_emitted_program (ckir_scatter_bytes W shard_bytes root blocks threads))).
Proof.
  intros W shard_bytes root blocks threads mlir mjson H.
  unfold ckir_scatter_bytes_labelled in H.
  destruct (ckir_ok (ckir_scatter_bytes W shard_bytes root blocks threads)) eqn:Hok; cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_gather_bytes_labelled_certified : forall W shard_bytes root blocks threads mlir mjson,
  ckir_gather_bytes_labelled W shard_bytes root blocks threads = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog (ckir_to_emitted_program (ckir_gather_bytes W shard_bytes root blocks threads))).
Proof.
  intros W shard_bytes root blocks threads mlir mjson H.
  unfold ckir_gather_bytes_labelled in H.
  destruct (ckir_ok (ckir_gather_bytes W shard_bytes root blocks threads)) eqn:Hok; cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_p2p_exchange_bytes_labelled_certified : forall W max_bytes blocks threads mlir mjson,
  ckir_p2p_exchange_bytes_labelled W max_bytes blocks threads = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog
       (ckir_to_emitted_program (ckir_p2p_exchange_bytes W max_bytes blocks threads (fun g => (g + 1) mod W)))).
Proof.
  intros W max_bytes blocks threads mlir mjson H.
  unfold ckir_p2p_exchange_bytes_labelled in H.
  destruct (ckir_ok (ckir_p2p_exchange_bytes W max_bytes blocks threads (fun g => (g + 1) mod W))) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_allreduce_typed_labelled_certified : forall W N blocks threads dt rop max_abs mlir mjson,
  ckir_allreduce_typed_labelled W N blocks threads dt rop max_abs = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog (ckir_to_emitted_program (ckir_allreduce W N blocks threads dt rop max_abs))).
Proof.
  intros W N blocks threads dt rop max_abs mlir mjson H.
  unfold ckir_allreduce_typed_labelled in H.
  destruct (ckir_ok (ckir_allreduce W N blocks threads dt rop max_abs)) eqn:Hok; cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_reducescatter_typed_labelled_certified : forall W N blocks threads dt rop max_abs mlir mjson,
  ckir_reducescatter_typed_labelled W N blocks threads dt rop max_abs = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog (ckir_to_emitted_program (ckir_reducescatter W N blocks threads dt rop max_abs))).
Proof.
  intros W N blocks threads dt rop max_abs mlir mjson H.
  unfold ckir_reducescatter_typed_labelled in H.
  destruct (ckir_ok (ckir_reducescatter W N blocks threads dt rop max_abs)) eqn:Hok; cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_reduce_typed_labelled_certified : forall W N root blocks threads dt rop max_abs mlir mjson,
  ckir_reduce_typed_labelled W N root blocks threads dt rop max_abs = (MgpuProtocolCertified, mlir, mjson) ->
  protocol_semantic_ok
    (project_emitted_to_cprog (ckir_to_emitted_program (ckir_reduce W N root blocks threads dt rop max_abs))).
Proof.
  intros W N root blocks threads dt rop max_abs mlir mjson H.
  unfold ckir_reduce_typed_labelled in H.
  destruct (ckir_ok (ckir_reduce W N root blocks threads dt rop max_abs)) eqn:Hok; cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

(** ** 6. Multi-Node InfiniBand IBGDA ([ProxyRdma] / [P_M4]) Structural Printer & Emitters *)

(** JSON serializer for [ckir_sync_manifest_item] covering all [ProxyRdma] IBGDA items
    ([SmIbgdaPutNbi], [SmIbgdaQuiet], [SmIbgdaSignal], [SmIbgdaSysAcquire]) as well as
    standard NVLink sync items. *)
Fixpoint ckir_sync_manifest_item_to_json (e : ckir_sync_manifest_item) {struct e} : string :=
  let fix go_list (xs : list ckir_sync_manifest_item) {struct xs} : list string :=
    match xs with
    | [] => []
    | x :: rest => ckir_sync_manifest_item_to_json x :: go_list rest
    end in
  let arr (xs : list ckir_sync_manifest_item) : string :=
    "[" ++ normalized_join "," (go_list xs) ++ "]" in
  match e with
  | CsmAsyncFence =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "async_fence" ++ "}"
  | CsmGpuSettle SettleCta =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "gpu_settle_cta" ++ "}"
  | CsmGpuSettle SettleGrid =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "gpu_settle_grid" ++ "}"
  | CsmSysRelease =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "sys_release" ++ "}"
  | CsmSysAcquire =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "sys_acquire" ++ "}"
  | SmIbgdaPutNbi =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_put_nbi" ++ "}"
  | SmIbgdaQuiet =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_quiet" ++ "}"
  | SmIbgdaSignal =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_signal" ++ "}"
  | SmIbgdaSysAcquire =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_sys_acquire" ++ "}"
  | CsmLoop entries =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "loop" ++ "," ++ qstr "entries" ++ ":" ++ arr entries ++ "}"
  | CsmBranch te ee =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "branch" ++ "," ++
             qstr "then" ++ ":" ++ arr te ++ "," ++
             qstr "else" ++ ":" ++ arr ee ++ "}"
  end.

Definition ckir_sync_manifest_to_json (entries : list ckir_sync_manifest_item) : string :=
  "[" ++ normalized_join "," (map ckir_sync_manifest_item_to_json entries) ++ "]".

(** Minimal-TCB single-source-of-truth atomic serializer for IBGDA RDMA operations
    and native 64-bit [.sys] acquire spin-wait ([ld.acquire.sys.global.u64]). *)
Inductive ibgda_sync_atom : Type :=
| IsaPutNbi (dst_ssa src_ssa nbytes_ssa peer_ssa : string)
| IsaQuiet
| IsaSignal (sig_ssa ep_ssa op_ssa peer_ssa : string)
| IsaSysAcquire64 (sig_g_ssa ep_ssa : string)
| IsaCtaBarrier.

Inductive ibgda_mlir_stmt : Type :=
| ImsSyncAtom (a : ibgda_sync_atom)
| ImsFor (loop_header : string) (body : list ibgda_mlir_stmt)
| ImsIf (cond_header : string) (then_body else_body : list ibgda_mlir_stmt)
| ImsRawLocal (code : string).

Definition ibgda_sys_acquire_u64_asm : string :=
  "{ .reg .pred %kp; .reg .u64 %ksig; KIBGDA_WAIT: ld.acquire.sys.global.u64 %ksig, [$0]; setp.lt.u64 %kp, %ksig, $1; @%kp bra KIBGDA_WAIT; }".

Definition render_ibgda_sync_atom (a : ibgda_sync_atom) : string :=
  match a with
  | IsaPutNbi dst_ssa src_ssa nbytes_ssa peer_ssa =>
      "llvm.call @kcert_ibgda_putmem_nbi_block(" ++ dst_ssa ++ ", " ++ src_ssa ++ ", " ++
      nbytes_ssa ++ ", " ++ peer_ssa ++ ") : (!llvm.ptr, !llvm.ptr, i64, i32) -> ()"
  | IsaQuiet =>
      "llvm.call @kcert_ibgda_quiet() : () -> ()"
  | IsaSignal sig_ssa ep_ssa op_ssa peer_ssa =>
      "llvm.call @kcert_ibgda_signal_op(" ++ sig_ssa ++ ", " ++ ep_ssa ++ ", " ++
      op_ssa ++ ", " ++ peer_ssa ++ ") : (!llvm.ptr, i64, i32, i32) -> ()"
  | IsaSysAcquire64 sig_g_ssa ep_ssa =>
      "llvm.inline_asm has_side_effects """ ++ ibgda_sys_acquire_u64_asm ++
      """, ""l,l,~{memory}"" " ++ sig_g_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i64) -> ()"
  | IsaCtaBarrier =>
      "gpu.barrier"
  end.

Fixpoint render_ibgda_mlir_stmt_indented (indent : string) (st : ibgda_mlir_stmt) {struct st}
    : string :=
  let fix go (ind : string) (xs : list ibgda_mlir_stmt) {struct xs} : string :=
    match xs with
    | [] => ""
    | s :: rest => render_ibgda_mlir_stmt_indented ind s ++ go ind rest
    end in
  let ind2 := indent ++ "  " in
  match st with
  | ImsSyncAtom a => indent ++ render_ibgda_sync_atom a ++ kmgpu_nl
  | ImsFor hdr body =>
      indent ++ hdr ++ " {" ++ kmgpu_nl ++
      go ind2 body ++
      indent ++ "}" ++ kmgpu_nl
  | ImsIf hdr tb eb =>
      match eb with
      | [] =>
          indent ++ hdr ++ " {" ++ kmgpu_nl ++
          go ind2 tb ++
          indent ++ "}" ++ kmgpu_nl
      | _ =>
          indent ++ hdr ++ " {" ++ kmgpu_nl ++
          go ind2 tb ++
          indent ++ "} else {" ++ kmgpu_nl ++
          go ind2 eb ++
          indent ++ "}" ++ kmgpu_nl
      end
  | ImsRawLocal code => code
  end.

Fixpoint render_ibgda_mlir_stmts_indented (indent : string) (stmts : list ibgda_mlir_stmt)
    : string :=
  match stmts with
  | [] => ""
  | s :: rest =>
      render_ibgda_mlir_stmt_indented indent s ++ render_ibgda_mlir_stmts_indented indent rest
  end.

Definition render_ibgda_mlir_stmts (stmts : list ibgda_mlir_stmt) : string :=
  render_ibgda_mlir_stmts_indented "      " stmts.

Definition ibgda_sync_atom_to_manifest (a : ibgda_sync_atom) : list ckir_sync_manifest_item :=
  match a with
  | IsaPutNbi _ _ _ _ => [SmIbgdaPutNbi]
  | IsaQuiet => [SmIbgdaQuiet]
  | IsaSignal _ _ _ _ => [SmIbgdaSignal]
  | IsaSysAcquire64 _ _ => [SmIbgdaSysAcquire]
  | IsaCtaBarrier => [CsmGpuSettle SettleCta]
  end.

Fixpoint extract_ibgda_sync_manifest_stmt (st : ibgda_mlir_stmt) {struct st}
    : list ckir_sync_manifest_item :=
  let fix go (xs : list ibgda_mlir_stmt) {struct xs} : list ckir_sync_manifest_item :=
    match xs with
    | [] => []
    | s :: rest => app (extract_ibgda_sync_manifest_stmt s) (go rest)
    end in
  match st with
  | ImsSyncAtom a => ibgda_sync_atom_to_manifest a
  | ImsFor _ body =>
      match go body with
      | [] => []
      | es => [CsmLoop es]
      end
  | ImsIf _ tb eb =>
      let te := go tb in
      let ee := go eb in
      match te, ee with
      | [], [] => []
      | _, _ => [CsmBranch te ee]
      end
  | ImsRawLocal _ => []
  end.

Fixpoint extract_ibgda_sync_manifest (stmts : list ibgda_mlir_stmt)
    : list ckir_sync_manifest_item :=
  match stmts with
  | [] => []
  | s :: rest => app (extract_ibgda_sync_manifest_stmt s) (extract_ibgda_sync_manifest rest)
  end.

(** Zero-axiom atomic serializer hygiene theorems for IBGDA [P_M4] primitives. *)
Theorem render_ibgda_atom_quiet_calls_quiet :
  render_ibgda_sync_atom IsaQuiet = "llvm.call @kcert_ibgda_quiet() : () -> ()".
Proof. reflexivity. Qed.

Theorem render_ibgda_atom_acquire_uses_sys_u64 : forall sig_g ep,
  exists p1 p2 : string,
    render_ibgda_sync_atom (IsaSysAcquire64 sig_g ep) =
    p1 ++ "ld.acquire.sys.global.u64" ++ p2.
Proof.
  intros sig_g ep.
  exists "llvm.inline_asm has_side_effects ""{ .reg .pred %kp; .reg .u64 %ksig; KIBGDA_WAIT: ",
         (" %ksig, [$0]; setp.lt.u64 %kp, %ksig, $1; @%kp bra KIBGDA_WAIT; }" ++
          """, ""l,l,~{memory}"" " ++ sig_g ++ ", " ++ ep ++ " : (!llvm.ptr<1>, i64) -> ()").
  reflexivity.
Qed.

(** Wrap an IBGDA [gpu.func] inside [gpu.module @device] with the 3 external NVSHMEM
    IBGDA device function declarations. *)
Definition kmgpu_wrap_ibgda_module (func_header body : string) : string :=
  "module attributes {gpu.container_module} {" ++ kmgpu_nl ++
  "  gpu.module @device {" ++ kmgpu_nl ++
  "    llvm.func @kcert_ibgda_putmem_nbi_block(!llvm.ptr, !llvm.ptr, i64, i32)" ++ kmgpu_nl ++
  "    llvm.func @kcert_ibgda_quiet()" ++ kmgpu_nl ++
  "    llvm.func @kcert_ibgda_signal_op(!llvm.ptr, i64, i32, i32)" ++ kmgpu_nl ++
  "    " ++ func_header ++ " {" ++ kmgpu_nl ++
  body ++
  "      gpu.return" ++ kmgpu_nl ++
  "    }" ++ kmgpu_nl ++
  "  }" ++ kmgpu_nl ++
  "}" ++ kmgpu_nl.

Definition ckir_elem_bytes (dt : ckir_dtype) : nat :=
  match dt with
  | CkRawBytes => 1
  | CkF32 => 4
  | CkBF16 => 2
  | CkF16 => 2
  | CkI32 => 4
  | CkI64 => 8
  end.

Definition ckir_ibgda_common_prologue : string :=
  kmgpu_l6 "%bid = gpu.block_id  x" ++
  kmgpu_l6 "%tid = gpu.thread_id  x" ++
  kmgpu_l6 "%bdim = gpu.block_dim  x" ++
  kmgpu_l6 "%gdim = gpu.grid_dim  x" ++
  kmgpu_l6 "%bid_bdim = arith.muli %bid, %bdim : index" ++
  kmgpu_l6 "%gid = arith.addi %bid_bdim, %tid : index" ++
  kmgpu_l6 "%total_threads = arith.muli %gdim, %bdim : index" ++
  kmgpu_l6 "%c0_idx = arith.constant 0 : index" ++
  kmgpu_l6 "%c1_idx = arith.constant 1 : index" ++
  kmgpu_l6 "%c16_idx = arith.constant 16 : index" ++
  kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
  kmgpu_l6 "%c0_i64 = arith.constant 0 : i64" ++
  kmgpu_l6 "%c15_i64 = arith.constant 15 : i64" ++
  kmgpu_l6 "%is_bid0 = arith.cmpi eq, %bid, %c0_idx : index" ++
  kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0_idx : index" ++
  kmgpu_l6 "%rank_i64 = arith.extsi %rank : i32 to i64" ++
  kmgpu_l6 "%w_idx = arith.index_cast %world_size : i32 to index" ++
  kmgpu_l6 "%my_sig_slot = llvm.getelementptr inbounds %sym_sig[%rank_i64] : (!llvm.ptr, i64) -> !llvm.ptr, i64".

(** Generic-pointer dynamic byte copy with 16-byte [vector<4xi32>] fast path + [i8] tail. *)
Definition ckir_ibgda_emit_byte_copy (indent src_ptr dst_ptr nbytes_i64 tag : string)
    : string :=
  let ind2 := indent ++ "  " in
  let ind4 := indent ++ "    " in
  kmgpu_line indent ("%" ++ tag ++ "_src_i = llvm.ptrtoint " ++ src_ptr ++ " : !llvm.ptr to i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_dst_i = llvm.ptrtoint " ++ dst_ptr ++ " : !llvm.ptr to i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_or = arith.ori %" ++ tag ++ "_src_i, %" ++ tag ++ "_dst_i : i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_rem16 = arith.andi %" ++ tag ++ "_or, %c15_i64 : i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_is_a16 = arith.cmpi eq, %" ++ tag ++ "_rem16, %c0_i64 : i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_cnt = arith.index_cast " ++ nbytes_i64 ++ " : i64 to index") ++
  kmgpu_line indent ("scf.if %" ++ tag ++ "_is_a16 {") ++
  kmgpu_line ind2 ("%" ++ tag ++ "_nv = arith.divui %" ++ tag ++ "_cnt, %c16_idx : index") ++
  kmgpu_line ind2 ("%" ++ tag ++ "_tail0 = arith.muli %" ++ tag ++ "_nv, %c16_idx : index") ++
  kmgpu_line ind2 ("%" ++ tag ++ "_tail_s = arith.addi %" ++ tag ++ "_tail0, %gid : index") ++
  kmgpu_line ind2 ("scf.for %" ++ tag ++ "_vi = %gid to %" ++ tag ++ "_nv step %total_threads {") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_vi64 = arith.index_cast %" ++ tag ++ "_vi : index to i64") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_vsp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_vi64] : (!llvm.ptr, i64) -> !llvm.ptr, vector<4xi32>") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_vdp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_vi64] : (!llvm.ptr, i64) -> !llvm.ptr, vector<4xi32>") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_vv = llvm.load %" ++ tag ++ "_vsp {alignment = 16 : i64} : !llvm.ptr -> vector<4xi32>") ++
  kmgpu_line ind4 ("llvm.store %" ++ tag ++ "_vv, %" ++ tag ++ "_vdp {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr") ++
  kmgpu_line ind2 "}" ++
  kmgpu_line ind2 ("scf.for %" ++ tag ++ "_ti = %" ++ tag ++ "_tail_s to %" ++ tag ++ "_cnt step %total_threads {") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_ti64 = arith.index_cast %" ++ tag ++ "_ti : index to i64") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_tsp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_ti64] : (!llvm.ptr, i64) -> !llvm.ptr, i8") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_tdp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_ti64] : (!llvm.ptr, i64) -> !llvm.ptr, i8") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_tv = llvm.load %" ++ tag ++ "_tsp {alignment = 1 : i64} : !llvm.ptr -> i8") ++
  kmgpu_line ind4 ("llvm.store %" ++ tag ++ "_tv, %" ++ tag ++ "_tdp {alignment = 1 : i64} : i8, !llvm.ptr") ++
  kmgpu_line ind2 "}" ++
  kmgpu_line indent "} else {" ++
  kmgpu_line ind2 ("scf.for %" ++ tag ++ "_bi = %gid to %" ++ tag ++ "_cnt step %total_threads {") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_bi64 = arith.index_cast %" ++ tag ++ "_bi : index to i64") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_bsp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_bi64] : (!llvm.ptr, i64) -> !llvm.ptr, i8") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_bdp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_bi64] : (!llvm.ptr, i64) -> !llvm.ptr, i8") ++
  kmgpu_line ind4 ("%" ++ tag ++ "_bv = llvm.load %" ++ tag ++ "_bsp {alignment = 1 : i64} : !llvm.ptr -> i8") ++
  kmgpu_line ind4 ("llvm.store %" ++ tag ++ "_bv, %" ++ tag ++ "_bdp {alignment = 1 : i64} : i8, !llvm.ptr") ++
  kmgpu_line ind2 "}" ++
  kmgpu_line indent "}".

(** Shared IBGDA Quiet + Signal phase (CTA 0, thread 0):
    strictly orders [kcert_ibgda_quiet] BEFORE all [kcert_ibgda_signal_op] calls. *)
Definition ckir_ibgda_quiet_and_signal_stmts : list ibgda_mlir_stmt :=
  [ImsSyncAtom IsaCtaBarrier;
   ImsIf "scf.if %is_tid0"
     [ImsSyncAtom IsaQuiet;
      ImsFor "scf.for %ps = %c0_idx to %w_idx step %c1_idx"
        [ImsRawLocal
           (kmgpu_l12 "%ps_i32 = arith.index_cast %ps : index to i32" ++
            kmgpu_l12 "%ps_ne = arith.cmpi ne, %ps_i32, %rank : i32");
         ImsIf "scf.if %ps_ne"
           [ImsSyncAtom (IsaSignal "%my_sig_slot" "%epoch" "%c0_i32" "%ps_i32")] []]]
     []].

(** Shared IBGDA [.sys] Acquire phase (every CTA thread 0 spins on native
    [ld.acquire.sys.global.u64] for every peer [p != rank], followed by CTA barrier). *)
Definition ckir_ibgda_acquire_all_stmts : list ibgda_mlir_stmt :=
  [ImsIf "scf.if %is_tid0"
     [ImsFor "scf.for %pa = %c0_idx to %w_idx step %c1_idx"
        [ImsRawLocal
           (kmgpu_l10 "%pa_i32 = arith.index_cast %pa : index to i32" ++
            kmgpu_l10 "%pa_ne = arith.cmpi ne, %pa_i32, %rank : i32");
         ImsIf "scf.if %pa_ne"
           [ImsRawLocal
              (kmgpu_l12 "%pa_i64 = arith.index_cast %pa : index to i64" ++
               kmgpu_l12 "%peer_sig_p = llvm.getelementptr inbounds %sym_sig[%pa_i64] : (!llvm.ptr, i64) -> !llvm.ptr, i64" ++
               kmgpu_l12 "%peer_sig_g = llvm.addrspacecast %peer_sig_p : !llvm.ptr to !llvm.ptr<1>");
            ImsSyncAtom (IsaSysAcquire64 "%peer_sig_g" "%epoch")] []]]
     [];
   ImsSyncAtom IsaCtaBarrier].

(** *** 6.1 Multi-Node IBGDA AllGather Bytes ([@kcert_ibgda_allgather_bytes]) *)

Definition ckir_ibgda_allgather_bytes_stmts (W nbytes : nat) : list ibgda_mlir_stmt :=
  let setup :=
    kmgpu_l6 ("// kcert.collective = ibgda_allgather_bytes (W=" ++ kmgpu_nat W ++ ", nbytes=" ++ kmgpu_nat nbytes ++ ")") ++
    ckir_ibgda_common_prologue ++
    kmgpu_l6 "%rank_boff = arith.muli %rank_i64, %nbytes_per_rank : i64" ++
    kmgpu_l6 "%stg_slot_ptr = llvm.getelementptr inbounds %sym_stg[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%dst_self_ptr = llvm.getelementptr inbounds %local_dst[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%has_bytes = arith.cmpi sgt, %nbytes_per_rank, %c0_i64 : i64" in
  let push_phase :=
    ImsIf "scf.if %is_bid0"
      (app
         [ImsIf "scf.if %has_bytes"
            [ImsFor "scf.for %p = %c0_idx to %w_idx step %c1_idx"
               [ImsRawLocal
                  (kmgpu_l12 "%p_i32 = arith.index_cast %p : index to i32" ++
                   kmgpu_l12 "%p_ne = arith.cmpi ne, %p_i32, %rank : i32");
                ImsIf "scf.if %p_ne"
                  [ImsSyncAtom (IsaPutNbi "%stg_slot_ptr" "%local_src" "%nbytes_per_rank" "%p_i32")]
                  []]]
            []]
         ckir_ibgda_quiet_and_signal_stmts)
      [] in
  let self_copy :=
    ImsRawLocal
      (ckir_ibgda_emit_byte_copy "      " "%local_src" "%dst_self_ptr" "%nbytes_per_rank" "ag_self") in
  let copy_remote :=
    ImsRawLocal
      (kmgpu_l6 "%dst_i64 = llvm.ptrtoint %local_dst : !llvm.ptr to i64" ++
       kmgpu_l6 "%stg_i64 = llvm.ptrtoint %sym_stg : !llvm.ptr to i64" ++
       kmgpu_l6 "%dst_ne_stg = arith.cmpi ne, %dst_i64, %stg_i64 : i64" ++
       kmgpu_l6 "scf.if %dst_ne_stg {" ++
       kmgpu_l8 "scf.for %pr = %c0_idx to %w_idx step %c1_idx {" ++
       kmgpu_l10 "%pr_i32 = arith.index_cast %pr : index to i32" ++
       kmgpu_l10 "%pr_ne = arith.cmpi ne, %pr_i32, %rank : i32" ++
       kmgpu_l10 "scf.if %pr_ne {" ++
       kmgpu_l12 "%pr_i64 = arith.index_cast %pr : index to i64" ++
       kmgpu_l12 "%pr_off = arith.muli %pr_i64, %nbytes_per_rank : i64" ++
       kmgpu_l12 "%stg_src = llvm.getelementptr inbounds %sym_stg[%pr_off] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
       kmgpu_l12 "%dst_out = llvm.getelementptr inbounds %local_dst[%pr_off] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
       ckir_ibgda_emit_byte_copy "            " "%stg_src" "%dst_out" "%nbytes_per_rank" "ag_rem" ++
       kmgpu_l10 "}" ++
       kmgpu_l8 "}" ++
       kmgpu_l6 "}") in
  app [ImsRawLocal setup; push_phase; self_copy]
      (app ckir_ibgda_acquire_all_stmts [copy_remote]).

Definition ckir_ibgda_allgather_bytes_labelled (W nbytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_ibgda_allgather_bytes W nbytes blocks threads in
  if ckir_ok K then
    let header :=
      "gpu.func @kcert_ibgda_allgather_bytes(" ++
      "%sym_stg: !llvm.ptr, %sym_sig: !llvm.ptr, %local_src: !llvm.ptr, %local_dst: !llvm.ptr, " ++
      "%nbytes_per_rank: i64, %rank: i32, %world_size: i32, %epoch: i64) kernel" in
    let stmts := ckir_ibgda_allgather_bytes_stmts W nbytes in
    (MgpuProtocolCertified,
     kmgpu_wrap_ibgda_module header (render_ibgda_mlir_stmts stmts),
     ckir_sync_manifest_to_json (extract_ibgda_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 6.2 Multi-Node IBGDA AllToAll Bytes ([@kcert_ibgda_alltoall_bytes]) *)

Definition ckir_ibgda_alltoall_bytes_stmts (W nbytes : nat) : list ibgda_mlir_stmt :=
  let setup :=
    kmgpu_l6 ("// kcert.collective = ibgda_alltoall_bytes (W=" ++ kmgpu_nat W ++ ", nbytes=" ++ kmgpu_nat nbytes ++ ")") ++
    ckir_ibgda_common_prologue ++
    kmgpu_l6 "%rank_boff = arith.muli %rank_i64, %slice_bytes : i64" ++
    kmgpu_l6 "%stg_slot_ptr = llvm.getelementptr inbounds %sym_stg[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%src_self_ptr = llvm.getelementptr inbounds %local_src[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%dst_self_ptr = llvm.getelementptr inbounds %local_dst[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%has_bytes = arith.cmpi sgt, %slice_bytes, %c0_i64 : i64" in
  let push_phase :=
    ImsIf "scf.if %is_bid0"
      (app
         [ImsIf "scf.if %has_bytes"
            [ImsFor "scf.for %p = %c0_idx to %w_idx step %c1_idx"
               [ImsRawLocal
                  (kmgpu_l12 "%p_i32 = arith.index_cast %p : index to i32" ++
                   kmgpu_l12 "%p_ne = arith.cmpi ne, %p_i32, %rank : i32");
                ImsIf "scf.if %p_ne"
                  [ImsRawLocal
                     (kmgpu_l14 "%p_i64 = arith.index_cast %p : index to i64" ++
                      kmgpu_l14 "%p_soff = arith.muli %p_i64, %slice_bytes : i64" ++
                      kmgpu_l14 "%p_src_ptr = llvm.getelementptr inbounds %local_src[%p_soff] : (!llvm.ptr, i64) -> !llvm.ptr, i8");
                   ImsSyncAtom (IsaPutNbi "%stg_slot_ptr" "%p_src_ptr" "%slice_bytes" "%p_i32")]
                  []]]
            []]
         ckir_ibgda_quiet_and_signal_stmts)
      [] in
  let self_copy :=
    ImsRawLocal
      (ckir_ibgda_emit_byte_copy "      " "%src_self_ptr" "%dst_self_ptr" "%slice_bytes" "a2a_self") in
  let copy_remote :=
    ImsRawLocal
      (kmgpu_l6 "%dst_i64 = llvm.ptrtoint %local_dst : !llvm.ptr to i64" ++
       kmgpu_l6 "%stg_i64 = llvm.ptrtoint %sym_stg : !llvm.ptr to i64" ++
       kmgpu_l6 "%dst_ne_stg = arith.cmpi ne, %dst_i64, %stg_i64 : i64" ++
       kmgpu_l6 "scf.if %dst_ne_stg {" ++
       kmgpu_l8 "scf.for %pr = %c0_idx to %w_idx step %c1_idx {" ++
       kmgpu_l10 "%pr_i32 = arith.index_cast %pr : index to i32" ++
       kmgpu_l10 "%pr_ne = arith.cmpi ne, %pr_i32, %rank : i32" ++
       kmgpu_l10 "scf.if %pr_ne {" ++
       kmgpu_l12 "%pr_i64 = arith.index_cast %pr : index to i64" ++
       kmgpu_l12 "%pr_off = arith.muli %pr_i64, %slice_bytes : i64" ++
       kmgpu_l12 "%stg_src = llvm.getelementptr inbounds %sym_stg[%pr_off] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
       kmgpu_l12 "%dst_out = llvm.getelementptr inbounds %local_dst[%pr_off] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
       ckir_ibgda_emit_byte_copy "            " "%stg_src" "%dst_out" "%slice_bytes" "a2a_rem" ++
       kmgpu_l10 "}" ++
       kmgpu_l8 "}" ++
       kmgpu_l6 "}") in
  app [ImsRawLocal setup; push_phase; self_copy]
      (app ckir_ibgda_acquire_all_stmts [copy_remote]).

Definition ckir_ibgda_alltoall_bytes_labelled (W nbytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_ibgda_alltoall_bytes W nbytes blocks threads in
  if ckir_ok K then
    let header :=
      "gpu.func @kcert_ibgda_alltoall_bytes(" ++
      "%sym_stg: !llvm.ptr, %sym_sig: !llvm.ptr, %local_src: !llvm.ptr, %local_dst: !llvm.ptr, " ++
      "%slice_bytes: i64, %rank: i32, %world_size: i32, %epoch: i64) kernel" in
    let stmts := ckir_ibgda_alltoall_bytes_stmts W nbytes in
    (MgpuProtocolCertified,
     kmgpu_wrap_ibgda_module header (render_ibgda_mlir_stmts stmts),
     ckir_sync_manifest_to_json (extract_ibgda_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 6.3 Multi-Node IBGDA Typed AllReduce ([@kcert_ibgda_allreduce_<dt>_<rop>]) *)

Definition ckir_ibgda_allreduce_typed_stmts (W nelems : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) : list ibgda_mlir_stmt :=
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let eb := ckir_elem_bytes dt in
  let setup :=
    kmgpu_l6 ("// kcert.collective = ibgda_allreduce (W=" ++ kmgpu_nat W ++ ", nelems=" ++ kmgpu_nat nelems ++
              ", dt=" ++ ckir_dtype_tag dt ++ ", op=" ++ ckir_rop_tag rop ++ ")") ++
    ckir_ibgda_common_prologue ++
    kmgpu_l6 ("%cElemB_i64 = arith.constant " ++ kmgpu_nat eb ++ " : i64") ++
    kmgpu_l6 "%nbytes = arith.muli %nelems, %cElemB_i64 : i64" ++
    kmgpu_l6 "%rank_boff = arith.muli %rank_i64, %nbytes : i64" ++
    kmgpu_l6 "%stg_slot_ptr = llvm.getelementptr inbounds %sym_stg[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%has_bytes = arith.cmpi sgt, %nbytes, %c0_i64 : i64" in
  let push_phase :=
    ImsIf "scf.if %is_bid0"
      (app
         [ImsIf "scf.if %has_bytes"
            [ImsFor "scf.for %p = %c0_idx to %w_idx step %c1_idx"
               [ImsRawLocal
                  (kmgpu_l12 "%p_i32 = arith.index_cast %p : index to i32" ++
                   kmgpu_l12 "%p_ne = arith.cmpi ne, %p_i32, %rank : i32");
                ImsIf "scf.if %p_ne"
                  [ImsSyncAtom (IsaPutNbi "%stg_slot_ptr" "%local_src" "%nbytes" "%p_i32")]
                  []]]
            []]
         ckir_ibgda_quiet_and_signal_stmts)
      [] in
  let reduce_phase :=
    ImsRawLocal
      (kmgpu_l6 "%ar_nelems_idx = arith.index_cast %nelems : i64 to index" ++
       kmgpu_l6 "scf.for %ar_i = %gid to %ar_nelems_idx step %total_threads {" ++
       kmgpu_l8 "%ar_i64 = arith.index_cast %ar_i : index to i64" ++
       kmgpu_l8 ("%ar_ip = llvm.getelementptr inbounds %local_src[%ar_i64] : (!llvm.ptr, i64) -> !llvm.ptr, " ++ ty) ++
       kmgpu_l8 ("%ar_v0 = llvm.load %ar_ip {alignment = " ++ al ++ " : i64} : !llvm.ptr -> " ++ ty) ++
       kmgpu_l8 ("%ar_final = scf.for %ar_p = %c0_idx to %w_idx step %c1_idx iter_args(%ar_acc = %ar_v0) -> (" ++ ty ++ ") {") ++
       kmgpu_l10 "%ar_p32 = arith.index_cast %ar_p : index to i32" ++
       kmgpu_l10 "%ar_ne = arith.cmpi ne, %ar_p32, %rank : i32" ++
       kmgpu_l10 ("%ar_nxt = scf.if %ar_ne -> (" ++ ty ++ ") {") ++
       kmgpu_l12 "%ar_p64 = arith.index_cast %ar_p : index to i64" ++
       kmgpu_l12 "%ar_so = arith.muli %ar_p64, %nelems : i64" ++
       kmgpu_l12 "%ar_si = arith.addi %ar_so, %ar_i64 : i64" ++
       kmgpu_l12 ("%ar_sp = llvm.getelementptr inbounds %sym_stg[%ar_si] : (!llvm.ptr, i64) -> !llvm.ptr, " ++ ty) ++
       kmgpu_l12 ("%ar_sv = llvm.load %ar_sp {alignment = " ++ al ++ " : i64} : !llvm.ptr -> " ++ ty) ++
       ckir_emit_scalar_reduce_op dt rop "            " "%ar_r" "%ar_acc" "%ar_sv" "ibgda_ar" ++
       kmgpu_l12 ("scf.yield %ar_r : " ++ ty) ++
       kmgpu_l10 "} else {" ++
       kmgpu_l12 ("scf.yield %ar_acc : " ++ ty) ++
       kmgpu_l10 "}" ++
       kmgpu_l10 ("scf.yield %ar_nxt : " ++ ty) ++
       kmgpu_l8 "}" ++
       kmgpu_l8 ("%ar_op = llvm.getelementptr inbounds %local_dst[%ar_i64] : (!llvm.ptr, i64) -> !llvm.ptr, " ++ ty) ++
       kmgpu_l8 ("llvm.store %ar_final, %ar_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr") ++
       kmgpu_l6 "}") in
  app [ImsRawLocal setup; push_phase]
      (app ckir_ibgda_acquire_all_stmts [reduce_phase]).

Definition ckir_ibgda_allreduce_typed_labelled (W nelems : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max : Z)
    (blocks threads : nat) : mgpu_compile_label * string * string :=
  let K := ckir_ibgda_allreduce_typed W nelems dt rop fp16_max blocks threads in
  if ckir_ok K && negb (ckir_is_raw_bytes dt) then
    let entry := "@kcert_ibgda_allreduce_" ++ ckir_dtype_tag dt ++ "_" ++ ckir_rop_tag rop in
    let header :=
      "gpu.func " ++ entry ++ "(" ++
      "%sym_stg: !llvm.ptr, %sym_sig: !llvm.ptr, %local_src: !llvm.ptr, %local_dst: !llvm.ptr, " ++
      "%nelems: i64, %rank: i32, %world_size: i32, %epoch: i64) kernel" in
    let stmts := ckir_ibgda_allreduce_typed_stmts W nelems dt rop in
    (MgpuProtocolCertified,
     kmgpu_wrap_ibgda_module header (render_ibgda_mlir_stmts stmts),
     ckir_sync_manifest_to_json (extract_ibgda_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 6.4 IBGDA Certification Theorems (Protocol Soundness + [P_M4] Ordering) *)

Theorem ckir_ibgda_allgather_bytes_labelled_certified :
  forall W nbytes blocks threads mlir mjson,
    ckir_ibgda_allgather_bytes_labelled W nbytes blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    let K := ckir_ibgda_allgather_bytes W nbytes blocks threads in
    protocol_semantic_ok (project_emitted_to_cprog (ckir_to_emitted_program K)) /\
    ckir_ibgda_p_m4_ok K = true.
Proof.
  intros W nbytes blocks threads mlir mjson H K.
  unfold ckir_ibgda_allgather_bytes_labelled in H.
  destruct (ckir_ok (ckir_ibgda_allgather_bytes W nbytes blocks threads)) eqn:Hok;
    cbn in H; [| discriminate].
  split.
  - exact (proj1 (ckir_ok_implies_certified_drf_ra K Hok)).
  - exact (ckir_ok_implies_ibgda_p_m4_ok K Hok).
Qed.

Theorem ckir_ibgda_alltoall_bytes_labelled_certified :
  forall W nbytes blocks threads mlir mjson,
    ckir_ibgda_alltoall_bytes_labelled W nbytes blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    let K := ckir_ibgda_alltoall_bytes W nbytes blocks threads in
    protocol_semantic_ok (project_emitted_to_cprog (ckir_to_emitted_program K)) /\
    ckir_ibgda_p_m4_ok K = true.
Proof.
  intros W nbytes blocks threads mlir mjson H K.
  unfold ckir_ibgda_alltoall_bytes_labelled in H.
  destruct (ckir_ok (ckir_ibgda_alltoall_bytes W nbytes blocks threads)) eqn:Hok;
    cbn in H; [| discriminate].
  split.
  - exact (proj1 (ckir_ok_implies_certified_drf_ra K Hok)).
  - exact (ckir_ok_implies_ibgda_p_m4_ok K Hok).
Qed.

Theorem ckir_ibgda_allreduce_typed_labelled_certified :
  forall W nelems dt rop fp16_max blocks threads mlir mjson,
    ckir_ibgda_allreduce_typed_labelled W nelems dt rop fp16_max blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    let K := ckir_ibgda_allreduce_typed W nelems dt rop fp16_max blocks threads in
    protocol_semantic_ok (project_emitted_to_cprog (ckir_to_emitted_program K)) /\
    ckir_ibgda_p_m4_ok K = true.
Proof.
  intros W nelems dt rop fp16_max blocks threads mlir mjson H K.
  unfold ckir_ibgda_allreduce_typed_labelled in H.
  destruct (ckir_ok (ckir_ibgda_allreduce_typed W nelems dt rop fp16_max blocks threads)) eqn:Hok;
    cbn in H; [| discriminate].
  split.
  - exact (proj1 (ckir_ok_implies_certified_drf_ra K Hok)).
  - exact (ckir_ok_implies_ibgda_p_m4_ok K Hok).
Qed.
