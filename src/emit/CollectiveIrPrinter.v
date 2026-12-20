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
  CollectiveSyncAtoms MultiGpuKernelEmitter MultiGpuHopperKernels.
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
  | CkIbgdaPutNbi peer buf slot _ =>
      [MsSyncAtom (SaIbgdaPutNbi ("%dst_" ++ kmgpu_nat buf ++ "_" ++ kmgpu_nat slot)
                                 "%src" "%nbytes" ("%p_" ++ kmgpu_nat peer))]
  | CkIbgdaQuiet =>
      [MsSyncAtom SaIbgdaQuiet]
  | CkIbgdaSignal peer ch ep =>
      [MsIf "scf.if %is_tid0"
         [MsSyncAtom (SaIbgdaSignal ("%sig_" ++ kmgpu_nat ch) ("%ep_" ++ kmgpu_nat ep)
                                    "%c0_i32" ("%p_" ++ kmgpu_nat peer))] []]
  | CkIbgdaSysAcquire peer ch ep =>
      [MsIf "scf.if %is_tid0"
         [MsSyncAtom (SaIbgdaSysAcquire ("%sig_ptr_" ++ kmgpu_nat peer ++ "_" ++ kmgpu_nat ch)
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
  | CkIbgdaPutNbi _ _ _ _ => [SmeIbgdaPutNbi]
  | CkIbgdaQuiet => [SmeIbgdaQuiet]
  | CkIbgdaSignal _ _ _ => [SmBranch [SmeIbgdaSignal] []]
  | CkIbgdaSysAcquire _ _ _ => [SmBranch [SmeIbgdaSysAcquire] []]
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
  | CkF64 => "f64"
  | CkBF16 => "bf16"
  | CkF16 => "f16"
  | CkI32 => "i32"
  | CkI64 => "i64"
  end.

Definition ckir_elem_align (dt : ckir_dtype) : string :=
  match dt with
  | CkRawBytes => "1"
  | CkF32 => "4"
  | CkF64 => "8"
  | CkBF16 => "2"
  | CkF16 => "2"
  | CkI32 => "4"
  | CkI64 => "8"
  end.

Definition ckir_dtype_tag (dt : ckir_dtype) : string :=
  match dt with
  | CkRawBytes => "bytes"
  | CkF32 => "f32"
  | CkF64 => "f64"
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
  | CkF64 =>
      let op_str :=
        match rop with
        | CkSum => "arith.addf"
        | CkMax => "arith.maximumf"
        | CkMin => "arith.minimumf"
        end in
      kmgpu_line indent (dst ++ " = " ++ op_str ++ " " ++ lhs ++ ", " ++ rhs ++ " : f64")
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

(** 128-bit vector reduction modes: [f32] ([vector<4xf32>]), [bf16] ([vector<4xi32>]
    via [fma.rn.bf16x2]), and [f16] ([vector<4xi32>] via [add.rn.f16x2]). *)
Inductive ckir_vec128_kind : Type :=
| CkVecF32
| CkVecBF16
| CkVecF16.

Definition ckir_vec128_is_packed16 (vk : ckir_vec128_kind) : bool :=
  match vk with
  | CkVecF32 => false
  | CkVecBF16 | CkVecF16 => true
  end.

Definition ckir_emit_vec128_packed16_consts (vk : ckir_vec128_kind) (indent : string) : string :=
  if ckir_vec128_is_packed16 vk then
    kmgpu_line indent "%v16_c0_i32 = arith.constant 0 : i32" ++
    kmgpu_line indent "%v16_c1_i32 = arith.constant 1 : i32" ++
    kmgpu_line indent "%v16_c2_i32 = arith.constant 2 : i32" ++
    kmgpu_line indent "%v16_c3_i32 = arith.constant 3 : i32"
  else "".

Definition ckir_emit_vec128_sum_op (vk : ckir_vec128_kind)
    (indent dst_ssa lhs_ssa rhs_ssa tag : string) : string :=
  match vk with
  | CkVecF32 =>
      kmgpu_line indent (dst_ssa ++ " = arith.addf " ++ lhs_ssa ++ ", " ++ rhs_ssa ++ " : vector<4xf32>")
  | CkVecBF16 =>
      kmgpu_emit_packed16_vec4_add_pref true "%v16_c" indent dst_ssa lhs_ssa rhs_ssa tag
  | CkVecF16 =>
      kmgpu_emit_packed16_vec4_add_pref false "%v16_c" indent dst_ssa lhs_ssa rhs_ssa tag
  end.

(** Determine whether a typed reduction of [len] elements can use a 128-bit
    vectorized loop: returns [Some (vk, vec_ty, vec_len)] for
    [(CkF32, CkSum)] with [len > 0 /\ len mod 4 = 0] and
    [(CkBF16 | CkF16, CkSum)] with [len > 0 /\ len mod 8 = 0], else [None]. *)
Definition ckir_vec128_sum_mode (dt : ckir_dtype) (rop : ckir_reduce_op) (len : nat)
    : option (ckir_vec128_kind * string * nat) :=
  match dt, rop with
  | CkF32, CkSum =>
      if ((0 <? len) && (len mod 4 =? 0))%nat then Some (CkVecF32, "vector<4xf32>", (len / 4)%nat)
      else None
  | CkBF16, CkSum =>
      if ((0 <? len) && (len mod 8 =? 0))%nat then Some (CkVecBF16, "vector<4xi32>", (len / 8)%nat)
      else None
  | CkF16, CkSum =>
      if ((0 <? len) && (len mod 8 =? 0))%nat then Some (CkVecF16, "vector<4xi32>", (len / 8)%nat)
      else None
  | _, _ => None
  end.

(** Runtime 16-byte pointer alignment check setup for typed 128-bit vector loops:
    defines [%vec_in_a16] (input 16B aligned) and [%vec_io_a16] (input, output, and
    any [extra_i64_ssas] such as peer output pointers all 16B aligned). *)
Definition ckir_emit_vec_align_setup (extra_i64_ssas : list string) : string :=
  let '(extra_code, final_or) :=
    (fix go (idx : nat) (prev : string) (xs : list string) : string * string :=
       match xs with
       | [] => ("", prev)
       | x :: rest =>
           let nxt := "%vec_io_or_" ++ kmgpu_nat idx in
           let step := kmgpu_l6 (nxt ++ " = arith.ori " ++ prev ++ ", " ++ x ++ " : i64") in
           let '(tail, res) := go (idx + 1)%nat nxt rest in
           (step ++ tail, res)
       end) 0 "%vec_io_or" extra_i64_ssas in
  kmgpu_l6 "%vec_c15_i64 = arith.constant 15 : i64" ++
  kmgpu_l6 "%vec_c0_i64 = arith.constant 0 : i64" ++
  kmgpu_l6 "%vec_in_rem = arith.andi %in_q, %vec_c15_i64 : i64" ++
  kmgpu_l6 "%vec_in_a16 = arith.cmpi eq, %vec_in_rem, %vec_c0_i64 : i64" ++
  kmgpu_l6 "%vec_io_or = arith.ori %in_q, %out_q : i64" ++
  extra_code ++
  kmgpu_l6 ("%vec_io_rem = arith.andi " ++ final_or ++ ", %vec_c15_i64 : i64") ++
  kmgpu_l6 "%vec_io_a16 = arith.cmpi eq, %vec_io_rem, %vec_c0_i64 : i64".

(** Shared 128-bit phase-0 shard push for [allreduce_typed] and [reducescatter_typed]. *)
Definition ckir_emit_vec128_shard_push (W sh_vec : nat) (vty pref : string) : string :=
  kmgpu_l8 ("%" ++ pref ++ "_cSh_idx = arith.constant " ++ kmgpu_nat sh_vec ++ " : index") ++
  kmgpu_l8 ("%" ++ pref ++ "_cSh_i64 = arith.constant " ++ kmgpu_nat sh_vec ++ " : i64") ++
  kmgpu_l8 ("%" ++ pref ++ "_rank_off = arith.muli %rank_i64, %" ++ pref ++ "_cSh_i64 : i64") ++
  kmgpu_concat
    (map (fun p =>
       let ps := kmgpu_nat p in
       let soff := (p * sh_vec)%nat in
       kmgpu_l8 ("%" ++ pref ++ "_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
       kmgpu_l8 ("%" ++ pref ++ "_ne_" ++ ps ++ " = arith.cmpi ne, %" ++ pref ++ "_cp_" ++ ps ++ ", %rank : i32") ++
       kmgpu_l8 ("scf.if %" ++ pref ++ "_ne_" ++ ps ++ " {") ++
       kmgpu_l10 ("%" ++ pref ++ "_so_" ++ ps ++ " = arith.constant " ++ kmgpu_nat soff ++ " : i64") ++
       kmgpu_l10 ("%" ++ pref ++ "_sb_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%" ++ pref ++ "_so_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
       kmgpu_l10 ("%" ++ pref ++ "_db_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%" ++ pref ++ "_rank_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
       kmgpu_l10 ("scf.for %" ++ pref ++ "_i_" ++ ps ++ " = %gid to %" ++ pref ++ "_cSh_idx step %total_threads {") ++
       kmgpu_l12 ("%" ++ pref ++ "_i64_" ++ ps ++ " = arith.index_cast %" ++ pref ++ "_i_" ++ ps ++ " : index to i64") ++
       kmgpu_l12 ("%" ++ pref ++ "_sp_" ++ ps ++ " = llvm.getelementptr inbounds %" ++ pref ++ "_sb_" ++ ps ++ "[%" ++ pref ++ "_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
       kmgpu_l12 ("%" ++ pref ++ "_dp_" ++ ps ++ " = llvm.getelementptr inbounds %" ++ pref ++ "_db_" ++ ps ++ "[%" ++ pref ++ "_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
       kmgpu_l12 ("%" ++ pref ++ "_v_" ++ ps ++ " = llvm.load %" ++ pref ++ "_sp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty) ++
       kmgpu_l12 ("llvm.store %" ++ pref ++ "_v_" ++ ps ++ ", %" ++ pref ++ "_dp_" ++ ps ++ " {alignment = 16 : i64} : " ++ vty ++ ", !llvm.ptr<1>") ++
       kmgpu_l10 "}" ++
       kmgpu_l8 "}")
     (seq 0 W)).

(** Shared thread/grid/constant prologue factored across NVLink & IBGDA kernels. *)
Definition ckir_thread_grid_prologue : string :=
  kmgpu_l6 "%bid = gpu.block_id  x" ++
  kmgpu_l6 "%tid = gpu.thread_id  x" ++
  kmgpu_l6 "%bdim = gpu.block_dim  x" ++
  kmgpu_l6 "%gdim = gpu.grid_dim  x" ++
  kmgpu_l6 "%bid_bdim = arith.muli %bid, %bdim : index" ++
  kmgpu_l6 "%gid = arith.addi %bid_bdim, %tid : index" ++
  kmgpu_l6 "%total_threads = arith.muli %gdim, %bdim : index" ++
  kmgpu_l6 "%c0_idx = arith.constant 0 : index" ++
  kmgpu_l6 "%c16_idx = arith.constant 16 : index" ++
  kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0_idx : index" ++
  kmgpu_l6 "%is_bid0 = arith.cmpi eq, %bid, %c0_idx : index".

(** Common thread/grid/leader/grid-counter prologue string for NVLink collective kernels. *)
Definition ckir_common_prologue (W blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  let is_single := Nat.eqb blocks 1 in
  let kgrid_extract :=
    if is_single then ""
    else
      kmgpu_l6 ("%kgrid_i = memref.extract_aligned_pointer_as_index " ++ grid_counter_name ++ " : " ++ grid_counter_type ++ " -> index") ++
      kmgpu_l6 "%kgrid_q = arith.index_cast %kgrid_i : index to i64" ++
      kmgpu_l6 "%kgrid_p = llvm.inttoptr %kgrid_q : i64 to !llvm.ptr<1>" in
  ckir_thread_grid_prologue ++
  kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
  kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
  kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
  kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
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

(** Unified grid-stride copy loop over pointer type [ptr_ty] ([!llvm.ptr<1>] or [!llvm.ptr])
    and element type [elem_ty] ([vector<4xi32>] align 16 or [i8] align 1). *)
Definition ckir_emit_copy_loop (ptr_ty elem_ty align_s indent src_ptr dst_ptr start_ssa end_ssa iv_tag : string)
    : string :=
  let ind2 := indent ++ "  " in
  kmgpu_line indent ("scf.for %" ++ iv_tag ++ " = " ++ start_ssa ++ " to " ++ end_ssa ++ " step %total_threads {") ++
  kmgpu_line ind2 ("%" ++ iv_tag ++ "_i64 = arith.index_cast %" ++ iv_tag ++ " : index to i64") ++
  kmgpu_line ind2 ("%" ++ iv_tag ++ "_sp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ iv_tag ++ "_i64] : (" ++ ptr_ty ++ ", i64) -> " ++ ptr_ty ++ ", " ++ elem_ty) ++
  kmgpu_line ind2 ("%" ++ iv_tag ++ "_dp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ iv_tag ++ "_i64] : (" ++ ptr_ty ++ ", i64) -> " ++ ptr_ty ++ ", " ++ elem_ty) ++
  kmgpu_line ind2 ("%" ++ iv_tag ++ "_v = llvm.load %" ++ iv_tag ++ "_sp {alignment = " ++ align_s ++ " : i64} : " ++ ptr_ty ++ " -> " ++ elem_ty) ++
  kmgpu_line ind2 ("llvm.store %" ++ iv_tag ++ "_v, %" ++ iv_tag ++ "_dp {alignment = " ++ align_s ++ " : i64} : " ++ elem_ty ++ ", " ++ ptr_ty) ++
  kmgpu_line indent "}".

Inductive ckir_byte_copy_mode : Type :=
| CkCopyStatic (byte_len : nat)
| CkCopyDynamicIdx (cnt_idx : string)
| CkCopyDynamicI64 (nbytes_i64 : string).

(** Unified 128-bit [vector<4xi32>] + [i8] tail byte-copy emitter parameterized over
    pointer type ([!llvm.ptr<1>] vs [!llvm.ptr]) and static vs dynamic length.
    ALWAYS guards 16-byte aligned [vector<4xi32>] accesses with a runtime
    [(ptrtoint(src) | ptrtoint(dst)) & 15 == 0] check, falling back cleanly to
    an [i8] byte loop when either effective pointer is unaligned. *)
Definition ckir_emit_byte_copy (ptr_ty : string) (mode : ckir_byte_copy_mode)
    (indent src_ptr dst_ptr tag : string) : string :=
  let ind2 := indent ++ "  " in
  let emit_ptr_a16 : string :=
    kmgpu_line indent ("%" ++ tag ++ "_c15_i64 = arith.constant 15 : i64") ++
    kmgpu_line indent ("%" ++ tag ++ "_c0_i64 = arith.constant 0 : i64") ++
    kmgpu_line indent ("%" ++ tag ++ "_src_i = llvm.ptrtoint " ++ src_ptr ++ " : " ++ ptr_ty ++ " to i64") ++
    kmgpu_line indent ("%" ++ tag ++ "_dst_i = llvm.ptrtoint " ++ dst_ptr ++ " : " ++ ptr_ty ++ " to i64") ++
    kmgpu_line indent ("%" ++ tag ++ "_or = arith.ori %" ++ tag ++ "_src_i, %" ++ tag ++ "_dst_i : i64") ++
    kmgpu_line indent ("%" ++ tag ++ "_rem16 = arith.andi %" ++ tag ++ "_or, %" ++ tag ++ "_c15_i64 : i64") ++
    kmgpu_line indent ("%" ++ tag ++ "_is_a16 = arith.cmpi eq, %" ++ tag ++ "_rem16, %" ++ tag ++ "_c0_i64 : i64") in
  let emit_dyn (pre_code cnt_ssa : string) : string :=
    emit_ptr_a16 ++
    pre_code ++
    kmgpu_line indent ("scf.if %" ++ tag ++ "_is_a16 {") ++
    kmgpu_line ind2 ("%" ++ tag ++ "_nv = arith.divui " ++ cnt_ssa ++ ", %c16_idx : index") ++
    kmgpu_line ind2 ("%" ++ tag ++ "_tail0 = arith.muli %" ++ tag ++ "_nv, %c16_idx : index") ++
    kmgpu_line ind2 ("%" ++ tag ++ "_tail_s = arith.addi %" ++ tag ++ "_tail0, %gid : index") ++
    ckir_emit_copy_loop ptr_ty "vector<4xi32>" "16" ind2 src_ptr dst_ptr "%gid" ("%" ++ tag ++ "_nv") (tag ++ "_vi") ++
    ckir_emit_copy_loop ptr_ty "i8" "1" ind2 src_ptr dst_ptr ("%" ++ tag ++ "_tail_s") cnt_ssa (tag ++ "_ti") ++
    kmgpu_line indent "} else {" ++
    ckir_emit_copy_loop ptr_ty "i8" "1" ind2 src_ptr dst_ptr "%gid" cnt_ssa (tag ++ "_bi") ++
    kmgpu_line indent "}" in
  match mode with
  | CkCopyStatic byte_len =>
      if Nat.eqb byte_len 0 then ""
      else
        let n_vec16 := (byte_len / 16)%nat in
        let tail_off := (n_vec16 * 16)%nat in
        if Nat.eqb n_vec16 0 then
          kmgpu_line indent ("%" ++ tag ++ "_bn = arith.constant " ++ kmgpu_nat byte_len ++ " : index") ++
          ckir_emit_copy_loop ptr_ty "i8" "1" indent src_ptr dst_ptr "%gid" ("%" ++ tag ++ "_bn") (tag ++ "_bi")
        else
          emit_ptr_a16 ++
          kmgpu_line indent ("scf.if %" ++ tag ++ "_is_a16 {") ++
          kmgpu_line ind2 ("%" ++ tag ++ "_nv = arith.constant " ++ kmgpu_nat n_vec16 ++ " : index") ++
          ckir_emit_copy_loop ptr_ty "vector<4xi32>" "16" ind2 src_ptr dst_ptr "%gid" ("%" ++ tag ++ "_nv") (tag ++ "_vi") ++
          (if Nat.eqb tail_off byte_len then ""
           else
             kmgpu_line ind2 ("%" ++ tag ++ "_t0 = arith.constant " ++ kmgpu_nat tail_off ++ " : index") ++
             kmgpu_line ind2 ("%" ++ tag ++ "_tb = arith.addi %" ++ tag ++ "_t0, %gid : index") ++
             kmgpu_line ind2 ("%" ++ tag ++ "_tn = arith.constant " ++ kmgpu_nat byte_len ++ " : index") ++
             ckir_emit_copy_loop ptr_ty "i8" "1" ind2 src_ptr dst_ptr ("%" ++ tag ++ "_tb") ("%" ++ tag ++ "_tn") (tag ++ "_ti")) ++
          kmgpu_line indent "} else {" ++
          kmgpu_line ind2 ("%" ++ tag ++ "_bn = arith.constant " ++ kmgpu_nat byte_len ++ " : index") ++
          ckir_emit_copy_loop ptr_ty "i8" "1" ind2 src_ptr dst_ptr "%gid" ("%" ++ tag ++ "_bn") (tag ++ "_bi") ++
          kmgpu_line indent "}"
  | CkCopyDynamicIdx cnt_idx =>
      emit_dyn "" cnt_idx
  | CkCopyDynamicI64 nbytes_i64 =>
      let pre :=
        kmgpu_line indent ("%" ++ tag ++ "_cnt = arith.index_cast " ++ nbytes_i64 ++ " : i64 to index") in
      emit_dyn pre ("%" ++ tag ++ "_cnt")
  end.

(** ** 3. Byte-Copy Collective Emitters (6 Families) *)

(** *** 3.1 AllGather Bytes ([@kcert_allgather_bytes]) *)

Definition ckir_allgather_bytes_stmts (W total_bytes blocks : nat) : list mlir_stmt :=
  let shard_bytes := (total_bytes / W)%nat in
  let m_shard := Nat.max 1 shard_bytes in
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
         ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyStatic shard_bytes) "      " "%in_ptr" ("%ag_dst_" ++ ps) ("ag" ++ ps))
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
         kmgpu_l6 ("%a2a_sp_" ++ ps ++ " = llvm.getelementptr inbounds %send_ptr[%a2a_so64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
         kmgpu_l6 ("%a2a_dp_" ++ ps ++ " = llvm.getelementptr inbounds %peer_recv_" ++ ps ++ "[%a2a_do64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
         ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx ("%a2a_cnt_" ++ ps)) "      " ("%a2a_sp_" ++ ps) ("%a2a_dp_" ++ ps) ("a2a" ++ ps))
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
    kmgpu_l6 "}" in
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
           kmgpu_l6 ("%a2av_sp_" ++ ps_s ++ " = llvm.getelementptr inbounds %send_ptr[%a2av_so64_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
           kmgpu_l6 ("%a2av_dp_" ++ ps_s ++ " = llvm.getelementptr inbounds %peer_recv_" ++ ps_s ++ "[%a2av_do64_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
           ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx ("%a2av_cnt_" ++ ps_s)) "      " ("%a2av_sp_" ++ ps_s) ("%a2av_dp_" ++ ps_s) ("a2av" ++ ps_s) ++
           adv_src ++
           go_peers next_src_ssa rest
       end) "%a2av_c0_i32" (seq 0 W) in
  let phase1 :=
    kmgpu_l6 "%a2av_my_row_ptr = llvm.getelementptr inbounds %my_meta_ptr[%a2av_rank_row] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32" ++
    phase1_peers in
  app [MsRawLocal (setup ++ phase0); MsSyncAtom (SaGpuSettle SettleCta)]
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
         ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyStatic total_bytes) "        " "%in_ptr" ("%peer_out_" ++ ps) ("bc" ++ ps))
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
         ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyStatic shard_bytes) "        " ("%sc_src_" ++ ps) ("%peer_out_" ++ ps) ("sc" ++ ps))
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
    ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyStatic shard_bytes) "      " "%in_ptr" "%ga_dst_ptr" "ga" in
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
    ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx "%sb_idx") "        " "%send_ptr" "%p2p_dst_ptr" "p2p" ++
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
  let vec_mode :=
    if Nat.eqb (N mod W) 0 then ckir_vec128_sum_mode dt rop (N / W)%nat else None in
  let vec_align_setup :=
    match vec_mode with
    | None => ""
    | Some _ =>
        ckir_emit_vec_align_setup
          (map (fun p => "%peer_out_raw_" ++ kmgpu_nat p) (seq 0 W))
    end in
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
    kmgpu_preload_ptrs_off (2 * W) W W "%peer_bufs" "peer_out" ++
    vec_align_setup in
  let scalar_phase0 (ind : string) : string :=
    let ind2 := ind ++ "  " in
    let ind4 := ind ++ "    " in
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let st := ckir_shard_start W N p in
         let ln := ckir_shard_len W N p in
         if Nat.eqb ln 0 then ""
         else
           kmgpu_line ind ("%p0_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
           kmgpu_line ind ("%p0_ne_" ++ ps ++ " = arith.cmpi ne, %p0_cp_" ++ ps ++ ", %rank : i32") ++
           kmgpu_line ind ("scf.if %p0_ne_" ++ ps ++ " {") ++
           kmgpu_line ind2 ("%p0_st_" ++ ps ++ " = arith.constant " ++ kmgpu_nat st ++ " : i64") ++
           kmgpu_line ind2 ("%p0_ln_" ++ ps ++ " = arith.constant " ++ kmgpu_nat ln ++ " : index") ++
           kmgpu_line ind2 ("%p0_sb_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%p0_st_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_line ind2 ("%p0_db_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%rank_stg_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_line ind2 ("scf.for %p0_i_" ++ ps ++ " = %gid to %p0_ln_" ++ ps ++ " step %total_threads {") ++
           kmgpu_line ind4 ("%p0_i64_" ++ ps ++ " = arith.index_cast %p0_i_" ++ ps ++ " : index to i64") ++
           kmgpu_line ind4 ("%p0_sp_" ++ ps ++ " = llvm.getelementptr inbounds %p0_sb_" ++ ps ++ "[%p0_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_line ind4 ("%p0_dp_" ++ ps ++ " = llvm.getelementptr inbounds %p0_db_" ++ ps ++ "[%p0_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_line ind4 ("%p0_v_" ++ ps ++ " = llvm.load %p0_sp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
           kmgpu_line ind4 ("llvm.store %p0_v_" ++ ps ++ ", %p0_dp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>") ++
           kmgpu_line ind2 "}" ++
           kmgpu_line ind "}")
       (seq 0 W)) in
  let phase0 :=
    match vec_mode with
    | None => scalar_phase0 "      "
    | Some (_, vty, sh_vec) =>
        kmgpu_l6 "scf.if %vec_in_a16 {" ++
        ckir_emit_vec128_shard_push W sh_vec vty "ar0v" ++
        kmgpu_l6 "} else {" ++
        scalar_phase0 "        " ++
        kmgpu_l6 "}"
    end in
  let scalar_phase1 (ind : string) : string :=
    let ind2 := ind ++ "  " in
    let ind4 := ind ++ "    " in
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
                      kmgpu_line ind4 ("%r" ++ rs ++ "_so_" ++ ps_s ++ " = arith.constant " ++ kmgpu_nat (p * max_sh) ++ " : i64") ++
                      kmgpu_line ind4 ("%r" ++ rs ++ "_si_" ++ ps_s ++ " = arith.addi %r" ++ rs ++ "_so_" ++ ps_s ++ ", %r" ++ rs ++ "_i64 : i64") ++
                      kmgpu_line ind4 ("%r" ++ rs ++ "_sp_" ++ ps_s ++ " = llvm.getelementptr inbounds %self_stg_ptr[%r" ++ rs ++ "_si_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
                      kmgpu_line ind4 ("%r" ++ rs ++ "_sv_" ++ ps_s ++ " = llvm.load %r" ++ rs ++ "_sp_" ++ ps_s ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
                      ckir_emit_scalar_reduce_op dt rop ind4 nxt prev ("%r" ++ rs ++ "_sv_" ++ ps_s) ("r" ++ rs ++ "_p" ++ ps_s) in
                    let '(tail_s, final_v) := go_red (idx + 1)%nat nxt rest in
                    (step_s ++ tail_s, final_v)
                end) 0 ("%r" ++ rs ++ "_v0") peers_other in
           let '(red_code, final_ssa) := red_chain in
           let push_outs :=
             kmgpu_concat
               (map (fun p =>
                  let ps_s := kmgpu_nat p in
                  kmgpu_line ind4 ("%r" ++ rs ++ "_po_" ++ ps_s ++ " = llvm.getelementptr inbounds %peer_out_" ++ ps_s ++ "[%r" ++ rs ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
                  kmgpu_line ind4 ("llvm.store " ++ final_ssa ++ ", %r" ++ rs ++ "_po_" ++ ps_s ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>"))
                peers_other) in
           kmgpu_line ind ("%p1_cr_" ++ rs ++ " = arith.constant " ++ rs ++ " : i32") ++
           kmgpu_line ind ("%p1_eq_" ++ rs ++ " = arith.cmpi eq, %rank, %p1_cr_" ++ rs ++ " : i32") ++
           kmgpu_line ind ("scf.if %p1_eq_" ++ rs ++ " {") ++
           kmgpu_line ind2 ("%p1_st_" ++ rs ++ " = arith.constant " ++ kmgpu_nat st ++ " : i64") ++
           kmgpu_line ind2 ("%p1_ln_" ++ rs ++ " = arith.constant " ++ kmgpu_nat ln ++ " : index") ++
           kmgpu_line ind2 ("scf.for %r" ++ rs ++ "_i = %gid to %p1_ln_" ++ rs ++ " step %total_threads {") ++
           kmgpu_line ind4 ("%r" ++ rs ++ "_i64 = arith.index_cast %r" ++ rs ++ "_i : index to i64") ++
           kmgpu_line ind4 ("%r" ++ rs ++ "_gi = arith.addi %p1_st_" ++ rs ++ ", %r" ++ rs ++ "_i64 : i64") ++
           kmgpu_line ind4 ("%r" ++ rs ++ "_ip = llvm.getelementptr inbounds %in_ptr[%r" ++ rs ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_line ind4 ("%r" ++ rs ++ "_v0 = llvm.load %r" ++ rs ++ "_ip {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty) ++
           red_code ++
           kmgpu_line ind4 ("%r" ++ rs ++ "_op = llvm.getelementptr inbounds %out_ptr[%r" ++ rs ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
           kmgpu_line ind4 ("llvm.store " ++ final_ssa ++ ", %r" ++ rs ++ "_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>") ++
           push_outs ++
           kmgpu_line ind2 "}" ++
           kmgpu_line ind "}")
       (seq 0 W)) in
  let phase1 :=
    match vec_mode with
    | None => scalar_phase1 "      "
    | Some (vk, vty, sh_vec) =>
        let hoist_peers :=
          kmgpu_concat
            (map (fun p =>
               let ps := kmgpu_nat p in
               kmgpu_l8 ("%ar1v_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
               kmgpu_l8 ("%ar1v_ne_" ++ ps ++ " = arith.cmpi ne, %ar1v_cp_" ++ ps ++ ", %rank : i32") ++
               kmgpu_l8 ("%ar1v_so_" ++ ps ++ " = arith.constant " ++ kmgpu_nat (p * sh_vec) ++ " : i64") ++
               kmgpu_l8 ("%ar1v_stg_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%ar1v_so_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty))
             (seq 0 W)) in
        let last_acc := "%ar1v_acc_" ++ kmgpu_nat (W - 1) in
        let red_steps :=
          kmgpu_concat
            (map (fun p =>
               let ps := kmgpu_nat p in
               let prev := if Nat.eqb p 0 then "%ar1v_v0" else "%ar1v_acc_" ++ kmgpu_nat (p - 1) in
               kmgpu_l10 ("%ar1v_acc_" ++ ps ++ " = scf.if %ar1v_ne_" ++ ps ++ " -> (" ++ vty ++ ") {") ++
               kmgpu_l12 ("%ar1v_sp_" ++ ps ++ " = llvm.getelementptr inbounds %ar1v_stg_" ++ ps ++ "[%ar1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
               kmgpu_l12 ("%ar1v_sv_" ++ ps ++ " = llvm.load %ar1v_sp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty) ++
               ckir_emit_vec128_sum_op vk "            " ("%ar1v_r_" ++ ps) prev ("%ar1v_sv_" ++ ps) ("ar1v_p" ++ ps) ++
               kmgpu_l12 ("scf.yield %ar1v_r_" ++ ps ++ " : " ++ vty) ++
               kmgpu_l10 "} else {" ++
               kmgpu_l12 ("scf.yield " ++ prev ++ " : " ++ vty) ++
               kmgpu_l10 "}")
             (seq 0 W)) in
        let push_outs :=
          kmgpu_concat
            (map (fun p =>
               let ps := kmgpu_nat p in
               kmgpu_l10 ("scf.if %ar1v_ne_" ++ ps ++ " {") ++
               kmgpu_l12 ("%ar1v_po_" ++ ps ++ " = llvm.getelementptr inbounds %peer_out_" ++ ps ++ "[%ar1v_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
               kmgpu_l12 ("llvm.store " ++ last_acc ++ ", %ar1v_po_" ++ ps ++ " {alignment = 16 : i64} : " ++ vty ++ ", !llvm.ptr<1>") ++
               kmgpu_l10 "}")
             (seq 0 W)) in
        kmgpu_l6 "scf.if %vec_io_a16 {" ++
        ckir_emit_vec128_packed16_consts vk "        " ++
        kmgpu_l8 ("%ar1v_cSh_idx = arith.constant " ++ kmgpu_nat sh_vec ++ " : index") ++
        kmgpu_l8 ("%ar1v_cSh_i64 = arith.constant " ++ kmgpu_nat sh_vec ++ " : i64") ++
        kmgpu_l8 "%ar1v_rank_off = arith.muli %rank_i64, %ar1v_cSh_i64 : i64" ++
        hoist_peers ++
        kmgpu_l8 "scf.for %ar1v_i = %gid to %ar1v_cSh_idx step %total_threads {" ++
        kmgpu_l10 "%ar1v_i64 = arith.index_cast %ar1v_i : index to i64" ++
        kmgpu_l10 "%ar1v_gi = arith.addi %ar1v_rank_off, %ar1v_i64 : i64" ++
        kmgpu_l10 ("%ar1v_ip = llvm.getelementptr inbounds %in_ptr[%ar1v_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
        kmgpu_l10 ("%ar1v_v0 = llvm.load %ar1v_ip {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty) ++
        red_steps ++
        kmgpu_l10 ("%ar1v_op = llvm.getelementptr inbounds %out_ptr[%ar1v_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty) ++
        kmgpu_l10 ("llvm.store " ++ last_acc ++ ", %ar1v_op {alignment = 16 : i64} : " ++ vty ++ ", !llvm.ptr<1>") ++
        push_outs ++
        kmgpu_l8 "}" ++
        kmgpu_l6 "} else {" ++
        scalar_phase1 "        " ++
        kmgpu_l6 "}"
    end in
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
    | Some _ => ckir_emit_vec_align_setup []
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
          kmgpu_l6 "scf.if %vec_in_a16 {" ++
          ckir_emit_vec128_shard_push W sh_vec vty "rs0v" ++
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
      | Some (vk, vty, sh_vec) =>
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
                 ckir_emit_vec128_sum_op vk "            " ("%rs1v_r_" ++ ps) prev ("%rs1v_sv_" ++ ps) ("rs1v_p" ++ ps) ++
                 kmgpu_l12 ("scf.yield %rs1v_r_" ++ ps ++ " : " ++ vty) ++
                 kmgpu_l10 "} else {" ++
                 kmgpu_l12 ("scf.yield " ++ prev ++ " : " ++ vty) ++
                 kmgpu_l10 "}")
               (seq 0 W)) in
          kmgpu_l6 "scf.if %vec_io_a16 {" ++
          ckir_emit_vec128_packed16_consts vk "        " ++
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
    | Some _ => ckir_emit_vec_align_setup []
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
      | Some (vk, vty, n_vec) =>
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
                     ckir_emit_vec128_sum_op vk "            " nxt prev ("%rd1v_sv_" ++ ps_s) ("rd1v_p" ++ ps_s) in
                   let '(tail_s, final_v) := go_red (idx + 1)%nat nxt rest in
                   (step_s ++ tail_s, final_v)
               end) 0 "%rd1v_v0" peers_other in
          kmgpu_l6 "scf.if %is_root {" ++
          kmgpu_l8 "scf.if %vec_io_a16 {" ++
          ckir_emit_vec128_packed16_consts vk "          " ++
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

(** ** 6. Multi-Node InfiniBand IBGDA ([ProxyRdma] / [P_M4]) Structural Printer & Emitters

    Routes ALL IBGDA MLIR emission and sync-manifest extraction directly through
    [CollectiveSyncAtoms] ([mlir_stmt], [SaIbgdaPutNbi], [SaIbgdaQuiet],
    [SaIbgdaSignal], [SaIbgdaSysAcquire], [SaGpuSettle SettleCta],
    [render_mlir_stmts], [extract_sync_manifest], [sync_manifest_to_json]). *)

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
  | CkF64 => 8
  | CkBF16 => 2
  | CkF16 => 2
  | CkI32 => 4
  | CkI64 => 8
  end.

Definition ckir_ibgda_common_prologue : string :=
  ckir_thread_grid_prologue ++
  kmgpu_l6 "%c1_idx = arith.constant 1 : index" ++
  kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
  kmgpu_l6 "%c0_i64 = arith.constant 0 : i64" ++
  kmgpu_l6 "%c15_i64 = arith.constant 15 : i64" ++
  kmgpu_l6 "%rank_i64 = arith.extsi %rank : i32 to i64" ++
  kmgpu_l6 "%w_idx = arith.index_cast %world_size : i32 to index" ++
  kmgpu_l6 "%my_sig_slot = llvm.getelementptr inbounds %sym_sig[%rank_i64] : (!llvm.ptr, i64) -> !llvm.ptr, i64".

(** Shared IBGDA Quiet + Signal phase (CTA 0, thread 0):
    strictly orders [kcert_ibgda_quiet] BEFORE all [kcert_ibgda_signal_op] calls. *)
Definition ckir_ibgda_quiet_and_signal_stmts : list mlir_stmt :=
  [MsSyncAtom (SaGpuSettle SettleCta);
   MsIf "scf.if %is_tid0"
     [MsSyncAtom SaIbgdaQuiet;
      MsFor "scf.for %ps = %c0_idx to %w_idx step %c1_idx"
        [MsRawLocal
           (kmgpu_l12 "%ps_i32 = arith.index_cast %ps : index to i32" ++
            kmgpu_l12 "%ps_ne = arith.cmpi ne, %ps_i32, %rank : i32");
         MsIf "scf.if %ps_ne"
           [MsSyncAtom (SaIbgdaSignal "%my_sig_slot" "%epoch" "%c0_i32" "%ps_i32")] []]]
     []].

(** Shared IBGDA [.sys] Acquire phase (every CTA thread 0 spins on native
    [ld.acquire.sys.global.u64] for every peer [p != rank], followed by CTA barrier). *)
Definition ckir_ibgda_acquire_all_stmts : list mlir_stmt :=
  [MsIf "scf.if %is_tid0"
     [MsFor "scf.for %pa = %c0_idx to %w_idx step %c1_idx"
        [MsRawLocal
           (kmgpu_l10 "%pa_i32 = arith.index_cast %pa : index to i32" ++
            kmgpu_l10 "%pa_ne = arith.cmpi ne, %pa_i32, %rank : i32");
         MsIf "scf.if %pa_ne"
           [MsRawLocal
              (kmgpu_l12 "%pa_i64 = arith.index_cast %pa : index to i64" ++
               kmgpu_l12 "%peer_sig_p = llvm.getelementptr inbounds %sym_sig[%pa_i64] : (!llvm.ptr, i64) -> !llvm.ptr, i64" ++
               kmgpu_l12 "%peer_sig_g = llvm.addrspacecast %peer_sig_p : !llvm.ptr to !llvm.ptr<1>");
            MsSyncAtom (SaIbgdaSysAcquire "%peer_sig_g" "%epoch")] []]]
     [];
   MsSyncAtom (SaGpuSettle SettleCta)].

(** Shared IBGDA remote staging-to-local-dst copy phase (for AllGather & AllToAll). *)
Definition ckir_ibgda_copy_remote_stmt (size_ssa tag : string) : mlir_stmt :=
  MsRawLocal
    (kmgpu_l6 "%dst_i64 = llvm.ptrtoint %local_dst : !llvm.ptr to i64" ++
     kmgpu_l6 "%stg_i64 = llvm.ptrtoint %sym_stg : !llvm.ptr to i64" ++
     kmgpu_l6 "%dst_ne_stg = arith.cmpi ne, %dst_i64, %stg_i64 : i64" ++
     kmgpu_l6 "scf.if %dst_ne_stg {" ++
     kmgpu_l8 "scf.for %pr = %c0_idx to %w_idx step %c1_idx {" ++
     kmgpu_l10 "%pr_i32 = arith.index_cast %pr : index to i32" ++
     kmgpu_l10 "%pr_ne = arith.cmpi ne, %pr_i32, %rank : i32" ++
     kmgpu_l10 "scf.if %pr_ne {" ++
     kmgpu_l12 "%pr_i64 = arith.index_cast %pr : index to i64" ++
     kmgpu_l12 ("%pr_off = arith.muli %pr_i64, " ++ size_ssa ++ " : i64") ++
     kmgpu_l12 "%stg_src = llvm.getelementptr inbounds %sym_stg[%pr_off] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
     kmgpu_l12 "%dst_out = llvm.getelementptr inbounds %local_dst[%pr_off] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
     ckir_emit_byte_copy "!llvm.ptr" (CkCopyDynamicI64 size_ssa) "            " "%stg_src" "%dst_out" tag ++
     kmgpu_l10 "}" ++
     kmgpu_l8 "}" ++
     kmgpu_l6 "}").

(** *** 6.1 Multi-Node IBGDA AllGather Bytes ([@kcert_ibgda_allgather_bytes]) *)

Definition ckir_ibgda_allgather_bytes_stmts (W nbytes : nat) : list mlir_stmt :=
  let setup :=
    kmgpu_l6 ("// kcert.collective = ibgda_allgather_bytes (W=" ++ kmgpu_nat W ++ ", nbytes=" ++ kmgpu_nat nbytes ++ ")") ++
    ckir_ibgda_common_prologue ++
    kmgpu_l6 "%rank_boff = arith.muli %rank_i64, %nbytes_per_rank : i64" ++
    kmgpu_l6 "%stg_slot_ptr = llvm.getelementptr inbounds %sym_stg[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%dst_self_ptr = llvm.getelementptr inbounds %local_dst[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%has_bytes = arith.cmpi sgt, %nbytes_per_rank, %c0_i64 : i64" in
  let push_phase :=
    MsIf "scf.if %is_bid0"
      (app
         [MsIf "scf.if %has_bytes"
            [MsFor "scf.for %p = %c0_idx to %w_idx step %c1_idx"
               [MsRawLocal
                  (kmgpu_l12 "%p_i32 = arith.index_cast %p : index to i32" ++
                   kmgpu_l12 "%p_ne = arith.cmpi ne, %p_i32, %rank : i32");
                MsIf "scf.if %p_ne"
                  [MsSyncAtom (SaIbgdaPutNbi "%stg_slot_ptr" "%local_src" "%nbytes_per_rank" "%p_i32")]
                  []]]
            []]
         ckir_ibgda_quiet_and_signal_stmts)
      [] in
  let self_copy :=
    MsRawLocal
      (ckir_emit_byte_copy "!llvm.ptr" (CkCopyDynamicI64 "%nbytes_per_rank") "      " "%local_src" "%dst_self_ptr" "ag_self") in
  app [MsRawLocal setup; push_phase; self_copy]
      (app ckir_ibgda_acquire_all_stmts [ckir_ibgda_copy_remote_stmt "%nbytes_per_rank" "ag_rem"]).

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
     kmgpu_wrap_ibgda_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 6.2 Multi-Node IBGDA AllToAll Bytes ([@kcert_ibgda_alltoall_bytes]) *)

Definition ckir_ibgda_alltoall_bytes_stmts (W nbytes : nat) : list mlir_stmt :=
  let setup :=
    kmgpu_l6 ("// kcert.collective = ibgda_alltoall_bytes (W=" ++ kmgpu_nat W ++ ", nbytes=" ++ kmgpu_nat nbytes ++ ")") ++
    ckir_ibgda_common_prologue ++
    kmgpu_l6 "%rank_boff = arith.muli %rank_i64, %slice_bytes : i64" ++
    kmgpu_l6 "%stg_slot_ptr = llvm.getelementptr inbounds %sym_stg[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%src_self_ptr = llvm.getelementptr inbounds %local_src[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%dst_self_ptr = llvm.getelementptr inbounds %local_dst[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%has_bytes = arith.cmpi sgt, %slice_bytes, %c0_i64 : i64" in
  let push_phase :=
    MsIf "scf.if %is_bid0"
      (app
         [MsIf "scf.if %has_bytes"
            [MsFor "scf.for %p = %c0_idx to %w_idx step %c1_idx"
               [MsRawLocal
                  (kmgpu_l12 "%p_i32 = arith.index_cast %p : index to i32" ++
                   kmgpu_l12 "%p_ne = arith.cmpi ne, %p_i32, %rank : i32");
                MsIf "scf.if %p_ne"
                  [MsRawLocal
                     (kmgpu_l14 "%p_i64 = arith.index_cast %p : index to i64" ++
                      kmgpu_l14 "%p_soff = arith.muli %p_i64, %slice_bytes : i64" ++
                      kmgpu_l14 "%p_src_ptr = llvm.getelementptr inbounds %local_src[%p_soff] : (!llvm.ptr, i64) -> !llvm.ptr, i8");
                   MsSyncAtom (SaIbgdaPutNbi "%stg_slot_ptr" "%p_src_ptr" "%slice_bytes" "%p_i32")]
                  []]]
            []]
         ckir_ibgda_quiet_and_signal_stmts)
      [] in
  let self_copy :=
    MsRawLocal
      (ckir_emit_byte_copy "!llvm.ptr" (CkCopyDynamicI64 "%slice_bytes") "      " "%src_self_ptr" "%dst_self_ptr" "a2a_self") in
  app [MsRawLocal setup; push_phase; self_copy]
      (app ckir_ibgda_acquire_all_stmts [ckir_ibgda_copy_remote_stmt "%slice_bytes" "a2a_rem"]).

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
     kmgpu_wrap_ibgda_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 6.3 Multi-Node IBGDA Typed AllReduce ([@kcert_ibgda_allreduce_<dt>_<rop>]) *)

Definition ckir_ibgda_allreduce_typed_stmts (W nelems : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) : list mlir_stmt :=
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
    MsIf "scf.if %is_bid0"
      (app
         [MsIf "scf.if %has_bytes"
            [MsFor "scf.for %p = %c0_idx to %w_idx step %c1_idx"
               [MsRawLocal
                  (kmgpu_l12 "%p_i32 = arith.index_cast %p : index to i32" ++
                   kmgpu_l12 "%p_ne = arith.cmpi ne, %p_i32, %rank : i32");
                MsIf "scf.if %p_ne"
                  [MsSyncAtom (SaIbgdaPutNbi "%stg_slot_ptr" "%local_src" "%nbytes" "%p_i32")]
                  []]]
            []]
         ckir_ibgda_quiet_and_signal_stmts)
      [] in
  let reduce_phase :=
    MsRawLocal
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
  app [MsRawLocal setup; push_phase]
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
     kmgpu_wrap_ibgda_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 6.4 Multi-Node IBGDA Typed ReduceScatter ([@kcert_ibgda_reducescatter_<dt>_<rop>]) *)

Definition ckir_ibgda_reducescatter_typed_stmts (W nelems : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) : list mlir_stmt :=
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let eb := ckir_elem_bytes dt in
  let setup :=
    kmgpu_l6 ("// kcert.collective = ibgda_reducescatter (W=" ++ kmgpu_nat W ++ ", nelems=" ++ kmgpu_nat nelems ++
              ", dt=" ++ ckir_dtype_tag dt ++ ", op=" ++ ckir_rop_tag rop ++ ")") ++
    ckir_ibgda_common_prologue ++
    kmgpu_l6 ("%cElemB_i64 = arith.constant " ++ kmgpu_nat eb ++ " : i64") ++
    kmgpu_l6 "%shard_bytes = arith.muli %shard_elems, %cElemB_i64 : i64" ++
    kmgpu_l6 "%rank_boff = arith.muli %rank_i64, %shard_bytes : i64" ++
    kmgpu_l6 "%stg_slot_ptr = llvm.getelementptr inbounds %sym_stg[%rank_boff] : (!llvm.ptr, i64) -> !llvm.ptr, i8" ++
    kmgpu_l6 "%has_bytes = arith.cmpi sgt, %shard_bytes, %c0_i64 : i64" in
  let push_phase :=
    MsIf "scf.if %is_bid0"
      (app
         [MsIf "scf.if %has_bytes"
            [MsFor "scf.for %p = %c0_idx to %w_idx step %c1_idx"
               [MsRawLocal
                  (kmgpu_l12 "%p_i32 = arith.index_cast %p : index to i32" ++
                   kmgpu_l12 "%p_ne = arith.cmpi ne, %p_i32, %rank : i32");
                MsIf "scf.if %p_ne"
                  [MsRawLocal
                     (kmgpu_l14 "%p_i64 = arith.index_cast %p : index to i64" ++
                      kmgpu_l14 "%p_soff = arith.muli %p_i64, %shard_bytes : i64" ++
                      kmgpu_l14 "%p_src_ptr = llvm.getelementptr inbounds %local_src[%p_soff] : (!llvm.ptr, i64) -> !llvm.ptr, i8");
                   MsSyncAtom (SaIbgdaPutNbi "%stg_slot_ptr" "%p_src_ptr" "%shard_bytes" "%p_i32")]
                  []]]
            []]
         ckir_ibgda_quiet_and_signal_stmts)
      [] in
  let reduce_phase :=
    MsRawLocal
      (kmgpu_l6 "%rs_sh_idx = arith.index_cast %shard_elems : i64 to index" ++
       kmgpu_l6 "%rs_rank_eoff = arith.muli %rank_i64, %shard_elems : i64" ++
       kmgpu_l6 ("%rs_self_base = llvm.getelementptr inbounds %local_src[%rs_rank_eoff] : (!llvm.ptr, i64) -> !llvm.ptr, " ++ ty) ++
       kmgpu_l6 "scf.for %rs_i = %gid to %rs_sh_idx step %total_threads {" ++
       kmgpu_l8 "%rs_i64 = arith.index_cast %rs_i : index to i64" ++
       kmgpu_l8 ("%rs_ip = llvm.getelementptr inbounds %rs_self_base[%rs_i64] : (!llvm.ptr, i64) -> !llvm.ptr, " ++ ty) ++
       kmgpu_l8 ("%rs_v0 = llvm.load %rs_ip {alignment = " ++ al ++ " : i64} : !llvm.ptr -> " ++ ty) ++
       kmgpu_l8 ("%rs_final = scf.for %rs_p = %c0_idx to %w_idx step %c1_idx iter_args(%rs_acc = %rs_v0) -> (" ++ ty ++ ") {") ++
       kmgpu_l10 "%rs_p32 = arith.index_cast %rs_p : index to i32" ++
       kmgpu_l10 "%rs_ne = arith.cmpi ne, %rs_p32, %rank : i32" ++
       kmgpu_l10 ("%rs_nxt = scf.if %rs_ne -> (" ++ ty ++ ") {") ++
       kmgpu_l12 "%rs_p64 = arith.index_cast %rs_p : index to i64" ++
       kmgpu_l12 "%rs_so = arith.muli %rs_p64, %shard_elems : i64" ++
       kmgpu_l12 "%rs_si = arith.addi %rs_so, %rs_i64 : i64" ++
       kmgpu_l12 ("%rs_sp = llvm.getelementptr inbounds %sym_stg[%rs_si] : (!llvm.ptr, i64) -> !llvm.ptr, " ++ ty) ++
       kmgpu_l12 ("%rs_sv = llvm.load %rs_sp {alignment = " ++ al ++ " : i64} : !llvm.ptr -> " ++ ty) ++
       ckir_emit_scalar_reduce_op dt rop "            " "%rs_r" "%rs_acc" "%rs_sv" "ibgda_rs" ++
       kmgpu_l12 ("scf.yield %rs_r : " ++ ty) ++
       kmgpu_l10 "} else {" ++
       kmgpu_l12 ("scf.yield %rs_acc : " ++ ty) ++
       kmgpu_l10 "}" ++
       kmgpu_l10 ("scf.yield %rs_nxt : " ++ ty) ++
       kmgpu_l8 "}" ++
       kmgpu_l8 ("%rs_op = llvm.getelementptr inbounds %local_dst[%rs_i64] : (!llvm.ptr, i64) -> !llvm.ptr, " ++ ty) ++
       kmgpu_l8 ("llvm.store %rs_final, %rs_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr") ++
       kmgpu_l6 "}") in
  app [MsRawLocal setup; push_phase]
      (app ckir_ibgda_acquire_all_stmts [reduce_phase]).

Definition ckir_ibgda_reducescatter_typed_labelled (W nelems : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max : Z)
    (blocks threads : nat) : mgpu_compile_label * string * string :=
  let K := ckir_ibgda_reducescatter_typed W nelems dt rop fp16_max blocks threads in
  if ckir_ok K && negb (ckir_is_raw_bytes dt) then
    let entry := "@kcert_ibgda_reducescatter_" ++ ckir_dtype_tag dt ++ "_" ++ ckir_rop_tag rop in
    let header :=
      "gpu.func " ++ entry ++ "(" ++
      "%sym_stg: !llvm.ptr, %sym_sig: !llvm.ptr, %local_src: !llvm.ptr, %local_dst: !llvm.ptr, " ++
      "%shard_elems: i64, %rank: i32, %world_size: i32, %epoch: i64) kernel" in
    let stmts := ckir_ibgda_reducescatter_typed_stmts W nelems dt rop in
    (MgpuProtocolCertified,
     kmgpu_wrap_ibgda_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 6.5 Multi-Node IBGDA P2P Exchange Bytes ([@kcert_ibgda_p2p_exchange_bytes]) *)

Definition ckir_ibgda_p2p_exchange_bytes_stmts (W max_bytes : nat) : list mlir_stmt :=
  let setup :=
    kmgpu_l6 ("// kcert.collective = ibgda_p2p_exchange_bytes (W=" ++ kmgpu_nat W ++ ", max_bytes=" ++ kmgpu_nat max_bytes ++ ")") ++
    ckir_ibgda_common_prologue ++
    kmgpu_l6 "%sp_ge0 = arith.cmpi sge, %send_peer, %c0_i32 : i32" ++
    kmgpu_l6 "%sp_ltW = arith.cmpi slt, %send_peer, %world_size : i32" ++
    kmgpu_l6 "%sp_ne_self = arith.cmpi ne, %send_peer, %rank : i32" ++
    kmgpu_l6 "%sb_gt0 = arith.cmpi sgt, %send_bytes, %c0_i64 : i64" ++
    kmgpu_l6 "%sp_valid = arith.andi %sp_ge0, %sp_ltW : i1" ++
    kmgpu_l6 "%sp_rem = arith.andi %sp_valid, %sp_ne_self : i1" ++
    kmgpu_l6 "%do_remote_send = arith.andi %sp_rem, %sb_gt0 : i1" ++
    kmgpu_l6 "%sp_is_self = arith.cmpi eq, %send_peer, %rank : i32" ++
    kmgpu_l6 "%rp_is_self = arith.cmpi eq, %recv_peer, %rank : i32" ++
    kmgpu_l6 "%both_self = arith.andi %sp_is_self, %rp_is_self : i1" ++
    kmgpu_l6 "%do_self_copy = arith.andi %both_self, %sb_gt0 : i1" in
  let push_phase :=
    MsIf "scf.if %is_bid0"
      (app
         [MsIf "scf.if %do_remote_send"
            [MsSyncAtom (SaIbgdaPutNbi "%sym_stg" "%local_src" "%send_bytes" "%send_peer")]
            []]
         ckir_ibgda_quiet_and_signal_stmts)
      [] in
  let self_copy :=
    MsRawLocal
      (kmgpu_l6 "scf.if %do_self_copy {" ++
       ckir_emit_byte_copy "!llvm.ptr" (CkCopyDynamicI64 "%send_bytes") "        " "%local_src" "%local_dst" "ip2p_self" ++
       kmgpu_l6 "}") in
  let recv_phase :=
    MsRawLocal
      (kmgpu_l6 "%rp_ge0 = arith.cmpi sge, %recv_peer, %c0_i32 : i32" ++
       kmgpu_l6 "%rp_ltW = arith.cmpi slt, %recv_peer, %world_size : i32" ++
       kmgpu_l6 "%rp_ne_self = arith.cmpi ne, %recv_peer, %rank : i32" ++
       kmgpu_l6 "%rb_gt0 = arith.cmpi sgt, %recv_bytes, %c0_i64 : i64" ++
       kmgpu_l6 "%dst_i64 = llvm.ptrtoint %local_dst : !llvm.ptr to i64" ++
       kmgpu_l6 "%stg_i64 = llvm.ptrtoint %sym_stg : !llvm.ptr to i64" ++
       kmgpu_l6 "%dst_ne_stg = arith.cmpi ne, %dst_i64, %stg_i64 : i64" ++
       kmgpu_l6 "%rp_ok0 = arith.andi %rp_ge0, %rp_ltW : i1" ++
       kmgpu_l6 "%rp_ok1 = arith.andi %rp_ne_self, %rb_gt0 : i1" ++
       kmgpu_l6 "%rp_ok01 = arith.andi %rp_ok0, %rp_ok1 : i1" ++
       kmgpu_l6 "%do_remote_recv = arith.andi %rp_ok01, %dst_ne_stg : i1" ++
       kmgpu_l6 "scf.if %do_remote_recv {" ++
       ckir_emit_byte_copy "!llvm.ptr" (CkCopyDynamicI64 "%recv_bytes") "        " "%sym_stg" "%local_dst" "ip2p_recv" ++
       kmgpu_l6 "}") in
  app [MsRawLocal setup; push_phase; self_copy]
      (app ckir_ibgda_acquire_all_stmts [recv_phase]).

Definition ckir_ibgda_p2p_exchange_bytes_labelled (W max_bytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_ibgda_p2p_exchange_bytes W max_bytes blocks threads in
  if ckir_ok K then
    let header :=
      "gpu.func @kcert_ibgda_p2p_exchange_bytes(" ++
      "%sym_stg: !llvm.ptr, %sym_sig: !llvm.ptr, %local_src: !llvm.ptr, %local_dst: !llvm.ptr, " ++
      "%send_bytes: i64, %recv_bytes: i64, %send_peer: i32, %recv_peer: i32, " ++
      "%rank: i32, %world_size: i32, %epoch: i64) kernel" in
    let stmts := ckir_ibgda_p2p_exchange_bytes_stmts W max_bytes in
    (MgpuProtocolCertified,
     kmgpu_wrap_ibgda_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 6.6 IBGDA Certification Theorems (Protocol Soundness + [P_M4] Ordering) *)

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

Theorem ckir_ibgda_reducescatter_typed_labelled_certified :
  forall W nelems dt rop fp16_max blocks threads mlir mjson,
    ckir_ibgda_reducescatter_typed_labelled W nelems dt rop fp16_max blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    let K := ckir_ibgda_reducescatter_typed W nelems dt rop fp16_max blocks threads in
    protocol_semantic_ok (project_emitted_to_cprog (ckir_to_emitted_program K)) /\
    ckir_ibgda_p_m4_ok K = true.
Proof.
  intros W nelems dt rop fp16_max blocks threads mlir mjson H K.
  unfold ckir_ibgda_reducescatter_typed_labelled in H.
  destruct (ckir_ok (ckir_ibgda_reducescatter_typed W nelems dt rop fp16_max blocks threads)) eqn:Hok;
    cbn in H; [| discriminate].
  split.
  - exact (proj1 (ckir_ok_implies_certified_drf_ra K Hok)).
  - exact (ckir_ok_implies_ibgda_p_m4_ok K Hok).
Qed.

Theorem ckir_ibgda_p2p_exchange_bytes_labelled_certified :
  forall W max_bytes blocks threads mlir mjson,
    ckir_ibgda_p2p_exchange_bytes_labelled W max_bytes blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    let K := ckir_ibgda_p2p_exchange_bytes W max_bytes blocks threads in
    protocol_semantic_ok (project_emitted_to_cprog (ckir_to_emitted_program K)) /\
    ckir_ibgda_p_m4_ok K = true.
Proof.
  intros W max_bytes blocks threads mlir mjson H K.
  unfold ckir_ibgda_p2p_exchange_bytes_labelled in H.
  destruct (ckir_ok (ckir_ibgda_p2p_exchange_bytes W max_bytes blocks threads)) eqn:Hok;
    cbn in H; [| discriminate].
  split.
  - exact (proj1 (ckir_ok_implies_certified_drf_ra K Hok)).
  - exact (ckir_ok_implies_ibgda_p_m4_ok K Hok).
Qed.

(** ** 7. Mode 1 Generic In-Kernel Region Combinators & Fused Collective Emitters

    Defines a closed typed AST ([ckir_unary_act], [ckir_region_op]) for local
    in-register prologue/epilogue math fused directly inside the [MsRawLocal]
    phases of NVLink collectives (AllGather, AllToAll, AllReduce), touching ZERO
    synchronization atoms so the [CollectiveSyncAtoms] sync skeleton and extracted
    [sync_manifest] remain provably invariant across all region combinators.

    PTX numerical hygiene:
    - Zero [math.exp], zero [math.tanh], zero undeclared [.approx] / [.ftz].
    - Strict IEEE [sqrt.rn.f32], [arith.divf] ([div.rn.f32]), [arith.maximumf],
      and exact branchless bit-level software FP8 [e4m3fn -> f32] decode
      compatible with both [sm_80] and [sm_90a]. *)

Inductive ckir_unary_act : Type :=
| CkActRelu
| CkActSquare
| CkActAbs.

Inductive ckir_region_op : Type :=
| CkRegIdentity
| CkRegAffineScaleBias
| CkRegUnaryAct (act : ckir_unary_act)
| CkRegRoPEPair
| CkRegBlockFp8Dequant
| CkRegFusedAdamStep.

Definition ckir_is_float_dtype (dt : ckir_dtype) : bool :=
  match dt with
  | CkF32 | CkBF16 | CkF16 => true
  | _ => false
  end.

Definition ckir_unary_act_tag (act : ckir_unary_act) : string :=
  match act with
  | CkActRelu => "relu"
  | CkActSquare => "square"
  | CkActAbs => "abs"
  end.

Definition ckir_region_op_tag (reg : ckir_region_op) : string :=
  match reg with
  | CkRegIdentity => "id"
  | CkRegAffineScaleBias => "affine"
  | CkRegUnaryAct act => ckir_unary_act_tag act
  | CkRegRoPEPair => "rope"
  | CkRegBlockFp8Dequant => "fp8_dequant"
  | CkRegFusedAdamStep => "adam"
  end.

Definition ckir_ar_pro_supported (reg : ckir_region_op) : bool :=
  match reg with
  | CkRegIdentity
  | CkRegUnaryAct CkActSquare
  | CkRegUnaryAct CkActAbs => true
  | _ => false
  end.

Definition ckir_ar_epi_supported (reg : ckir_region_op) : bool :=
  match reg with
  | CkRegIdentity
  | CkRegAffineScaleBias
  | CkRegUnaryAct CkActRelu => true
  | _ => false
  end.

Definition ckir_a2a_region_supported (reg : ckir_region_op) : bool :=
  match reg with
  | CkRegIdentity
  | CkRegAffineScaleBias
  | CkRegUnaryAct _
  | CkRegBlockFp8Dequant => true
  | CkRegRoPEPair
  | CkRegFusedAdamStep => false
  end.

(** Convert a generic [!llvm.ptr] kernel parameter to global [!llvm.ptr<1>] with zero
    runtime [cvta] overhead (identical bare-pointer PTX [.param .u64 .ptr .align 1]). *)
Definition ckir_emit_ptr_to_global (indent raw_ssa dst_base : string) : string :=
  kmgpu_line indent ("%" ++ dst_base ++ "_q = llvm.ptrtoint " ++ raw_ssa ++ " : !llvm.ptr to i64") ++
  kmgpu_line indent ("%" ++ dst_base ++ "_ptr = llvm.inttoptr %" ++ dst_base ++ "_q : i64 to !llvm.ptr<1>").

(** Convert [<ty>] SSA [src] to [f32] (no-op for [CkF32]). *)
Definition ckir_emit_to_f32 (dt : ckir_dtype) (indent dst src : string) : string * string :=
  match dt with
  | CkF32 => ("", src)
  | CkBF16 => (kmgpu_line indent (dst ++ " = arith.extf " ++ src ++ " : bf16 to f32"), dst)
  | CkF16 => (kmgpu_line indent (dst ++ " = arith.extf " ++ src ++ " : f16 to f32"), dst)
  | _ => ("", src)
  end.

(** Convert [f32] SSA [src] to [<ty>] (no-op for [CkF32]). *)
Definition ckir_emit_from_f32 (dt : ckir_dtype) (indent dst src : string) : string * string :=
  match dt with
  | CkF32 => ("", src)
  | CkBF16 => (kmgpu_line indent (dst ++ " = arith.truncf " ++ src ++ " : f32 to bf16"), dst)
  | CkF16 => (kmgpu_line indent (dst ++ " = arith.truncf " ++ src ++ " : f32 to f16"), dst)
  | _ => ("", src)
  end.

(** Round an intermediate [f32] value through [dt] ([bf16]/[f16]) and re-extend
    to [f32] using pure IEEE [cvt.rn] (zero [.ftz]/[.approx]) so compound formulas
    such as RoPE achieve 0-ULP bit-exact parity with PyTorch BF16/FP16 ops. *)
Definition ckir_emit_round_intermediate_f32 (dt : ckir_dtype)
    (indent tmp_ty dst_f32 src_f32 : string) : string * string :=
  match dt with
  | CkBF16 =>
      (kmgpu_line indent (dst_f32 ++ " = llvm.inline_asm ""{ .reg .b16 h, z; mov.b16 z, 0; cvt.rn.bf16.f32 h, $1; mov.b32 $0, {z, h}; }"", ""=f,f"" " ++ src_f32 ++ " : (f32) -> f32"),
       dst_f32)
  | CkF16 =>
      (kmgpu_line indent (tmp_ty ++ " = arith.truncf " ++ src_f32 ++ " : f32 to f16") ++
       kmgpu_line indent (dst_f32 ++ " = arith.extf " ++ tmp_ty ++ " : f16 to f32"),
       dst_f32)
  | _ => ("", src_f32)
  end.

(** Emit IEEE-clean unary activation on [f32] ([relu | square | abs]). *)
Definition ckir_emit_unary_act_f32 (act : ckir_unary_act)
    (indent dst src tag : string) : string :=
  match act with
  | CkActRelu =>
      kmgpu_line indent ("%" ++ tag ++ "_z = arith.constant 0.0 : f32") ++
      kmgpu_line indent (dst ++ " = arith.maximumf " ++ src ++ ", %" ++ tag ++ "_z : f32")
  | CkActSquare =>
      kmgpu_line indent (dst ++ " = arith.mulf " ++ src ++ ", " ++ src ++ " : f32")
  | CkActAbs =>
      kmgpu_line indent ("%" ++ tag ++ "_bi = arith.bitcast " ++ src ++ " : f32 to i32") ++
      kmgpu_line indent ("%" ++ tag ++ "_mask = arith.constant 2147483647 : i32") ++
      kmgpu_line indent ("%" ++ tag ++ "_ai = arith.andi %" ++ tag ++ "_bi, %" ++ tag ++ "_mask : i32") ++
      kmgpu_line indent (dst ++ " = arith.bitcast %" ++ tag ++ "_ai : i32 to f32")
  end.

(** Apply a scalar elementwise region op ([Identity | AffineScaleBias | UnaryAct])
    on an SSA value [src] of dtype [dt], returning [(code, out_ssa)]. *)
Definition ckir_emit_scalar_region (dt : ckir_dtype) (reg : ckir_region_op)
    (indent src scale_ssa bias_ssa tag : string) : string * string :=
  match reg with
  | CkRegIdentity => ("", src)
  | CkRegAffineScaleBias =>
      let '(c_ext, xf) := ckir_emit_to_f32 dt indent ("%" ++ tag ++ "_xf") src in
      let c_math :=
        kmgpu_line indent ("%" ++ tag ++ "_mul = arith.mulf " ++ xf ++ ", " ++ scale_ssa ++ " : f32") ++
        kmgpu_line indent ("%" ++ tag ++ "_yf = arith.addf %" ++ tag ++ "_mul, " ++ bias_ssa ++ " : f32") in
      let '(c_tr, y) := ckir_emit_from_f32 dt indent ("%" ++ tag ++ "_y") ("%" ++ tag ++ "_yf") in
      (c_ext ++ c_math ++ c_tr, y)
  | CkRegUnaryAct act =>
      let '(c_ext, xf) := ckir_emit_to_f32 dt indent ("%" ++ tag ++ "_xf") src in
      let c_math := ckir_emit_unary_act_f32 act indent ("%" ++ tag ++ "_yf") xf tag in
      let '(c_tr, y) := ckir_emit_from_f32 dt indent ("%" ++ tag ++ "_y") ("%" ++ tag ++ "_yf") in
      (c_ext ++ c_math ++ c_tr, y)
  | _ => ("", src)
  end.

(** Exact branchless software OCP FP8 [e4m3fn] ([i8]) -> [f32] bit-decode.
    Bit-exact across all 256 byte values [0..255]:
    - [exp == 0]: subnormal/zero [(-1)^sign * mant * 2^-9] (handles [+0.0], [-0.0], [1..7]*2^-9)
    - [exp in 1..15, !(exp==15 && mant==7)]: normal [(sign << 31) | ((exp + 120) << 23) | (mant << 20)]
    - [exp == 15 && mant == 7] ([0x7F | 0xFF]): quiet NaN [0x7FC00000]. *)
Definition ckir_emit_fp8_e4m3fn_decode_f32 (indent dst byte_ssa tag : string) : string :=
  kmgpu_concat
    [kmgpu_line indent ("%" ++ tag ++ "_u = arith.extui " ++ byte_ssa ++ " : i8 to i32");
     kmgpu_line indent ("%" ++ tag ++ "_c127 = arith.constant 127 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c128 = arith.constant 128 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c24 = arith.constant 24 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c3 = arith.constant 3 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c7 = arith.constant 7 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c120 = arith.constant 120 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c23 = arith.constant 23 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c20 = arith.constant 20 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c0 = arith.constant 0 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_cqnan = arith.constant 2143289344 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c2m9i = arith.constant 989855744 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_c2m9 = arith.bitcast %" ++ tag ++ "_c2m9i : i32 to f32");
     kmgpu_line indent ("%" ++ tag ++ "_abs = arith.andi %" ++ tag ++ "_u, %" ++ tag ++ "_c127 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_sbit = arith.andi %" ++ tag ++ "_u, %" ++ tag ++ "_c128 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_sign = arith.shli %" ++ tag ++ "_sbit, %" ++ tag ++ "_c24 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_exp = arith.shrui %" ++ tag ++ "_abs, %" ++ tag ++ "_c3 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_mant = arith.andi %" ++ tag ++ "_u, %" ++ tag ++ "_c7 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_ef32 = arith.addi %" ++ tag ++ "_exp, %" ++ tag ++ "_c120 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_esh = arith.shli %" ++ tag ++ "_ef32, %" ++ tag ++ "_c23 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_msh = arith.shli %" ++ tag ++ "_mant, %" ++ tag ++ "_c20 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_nmag = arith.ori %" ++ tag ++ "_esh, %" ++ tag ++ "_msh : i32");
     kmgpu_line indent ("%" ++ tag ++ "_nbits = arith.ori %" ++ tag ++ "_sign, %" ++ tag ++ "_nmag : i32");
     kmgpu_line indent ("%" ++ tag ++ "_mf = arith.uitofp %" ++ tag ++ "_mant : i32 to f32");
     kmgpu_line indent ("%" ++ tag ++ "_sf = arith.mulf %" ++ tag ++ "_mf, %" ++ tag ++ "_c2m9 : f32");
     kmgpu_line indent ("%" ++ tag ++ "_si = arith.bitcast %" ++ tag ++ "_sf : f32 to i32");
     kmgpu_line indent ("%" ++ tag ++ "_sbits = arith.ori %" ++ tag ++ "_sign, %" ++ tag ++ "_si : i32");
     kmgpu_line indent ("%" ++ tag ++ "_is0 = arith.cmpi eq, %" ++ tag ++ "_exp, %" ++ tag ++ "_c0 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_isnan = arith.cmpi eq, %" ++ tag ++ "_abs, %" ++ tag ++ "_c127 : i32");
     kmgpu_line indent ("%" ++ tag ++ "_sel1 = arith.select %" ++ tag ++ "_is0, %" ++ tag ++ "_sbits, %" ++ tag ++ "_nbits : i32");
     kmgpu_line indent ("%" ++ tag ++ "_fbits = arith.select %" ++ tag ++ "_isnan, %" ++ tag ++ "_cqnan, %" ++ tag ++ "_sel1 : i32");
     kmgpu_line indent (dst ++ " = arith.bitcast %" ++ tag ++ "_fbits : i32 to f32")].

(** Emit a block-FP8 dequant loop over [len_idx] elements reading [u8] bytes from
    [fp8_ptr], [f32] block scales from [scale_ptr] (indexed by [i / block_size]),
    and writing dtype [dt] results to [out_ptr]. *)
Definition ckir_emit_fp8_dequant_loop (dt : ckir_dtype)
    (indent fp8_ptr scale_ptr out_ptr len_idx block_size_i64 tag : string) : string :=
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let ind2 := indent ++ "  " in
  let '(c_tr, y_ssa) := ckir_emit_from_f32 dt ind2 ("%" ++ tag ++ "_y") ("%" ++ tag ++ "_scaled") in
  kmgpu_concat
    [kmgpu_line indent ("scf.for %" ++ tag ++ "_i = %gid to " ++ len_idx ++ " step %total_threads {");
     kmgpu_line ind2 ("%" ++ tag ++ "_i64 = arith.index_cast %" ++ tag ++ "_i : index to i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_bp = llvm.getelementptr inbounds " ++ fp8_ptr ++ "[%" ++ tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
     kmgpu_line ind2 ("%" ++ tag ++ "_b = llvm.load %" ++ tag ++ "_bp {alignment = 1 : i64} : !llvm.ptr<1> -> i8");
     ckir_emit_fp8_e4m3fn_decode_f32 ind2 ("%" ++ tag ++ "_dec") ("%" ++ tag ++ "_b") (tag ++ "_d");
     kmgpu_line ind2 ("%" ++ tag ++ "_blk = arith.divui %" ++ tag ++ "_i64, " ++ block_size_i64 ++ " : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_scp = llvm.getelementptr inbounds " ++ scale_ptr ++ "[%" ++ tag ++ "_blk] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, f32");
     kmgpu_line ind2 ("%" ++ tag ++ "_sc = llvm.load %" ++ tag ++ "_scp {alignment = 4 : i64} : !llvm.ptr<1> -> f32");
     kmgpu_line ind2 ("%" ++ tag ++ "_scaled = arith.mulf %" ++ tag ++ "_dec, %" ++ tag ++ "_sc : f32");
     c_tr;
     kmgpu_line ind2 ("%" ++ tag ++ "_op = llvm.getelementptr inbounds " ++ out_ptr ++ "[%" ++ tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_line ind2 ("llvm.store " ++ y_ssa ++ ", %" ++ tag ++ "_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
     kmgpu_line indent "}"].

(** *** 7.1 Mode 1 Region-Fused AllGather ([ckir_region_allgather_labelled]) *)

Definition ckir_region_allgather_entry (dt : ckir_dtype) (reg : ckir_region_op) : string :=
  let dts := ckir_dtype_tag dt in
  match reg with
  | CkRegRoPEPair => "@kcert_fused_rope_allgather_" ++ dts
  | CkRegFusedAdamStep => "@kcert_fused_adam_allgather_" ++ dts
  | CkRegBlockFp8Dequant => "@kcert_fused_allgather_fp8_dequant_" ++ dts
  | _ => "@kcert_fused_allgather_" ++ ckir_region_op_tag reg ++ "_" ++ dts
  end.

Definition ckir_rag_common_setup (W nbytes blocks : nat)
    (dt : ckir_dtype) (reg : ckir_region_op) : string :=
  let eb := ckir_elem_bytes dt in
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [kmgpu_l6 ("// kcert.collective = region_allgather (W=" ++ w_s ++ ", nbytes=" ++ kmgpu_nat nbytes ++
               ", dt=" ++ ckir_dtype_tag dt ++ ", reg=" ++ ckir_region_op_tag reg ++ ")");
     ckir_common_prologue W blocks;
     ckir_emit_ptr_to_global "      " "%out_raw" "out";
     kmgpu_l6 ("%self_stg_raw = memref.load %stg_ptrs[%rank_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>";
     kmgpu_preload_ptrs W "%stg_ptrs" "peer_stg";
     kmgpu_l6 "%c0_i64 = arith.constant 0 : i64";
     kmgpu_l6 ("%cEb_i64 = arith.constant " ++ kmgpu_nat eb ++ " : i64")].

Definition ckir_rag_hoist_peer_bases (W : nat) (ty off_ssa : string) : string :=
  kmgpu_concat
    (map (fun p =>
       let ps := kmgpu_nat p in
       kmgpu_l6 ("%rag_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
       kmgpu_l6 ("%rag_ne_" ++ ps ++ " = arith.cmpi ne, %rag_cp_" ++ ps ++ ", %rank : i32") ++
       kmgpu_l6 ("%rag_pbase_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[" ++ off_ssa ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty))
     (seq 0 W)).

Definition ckir_rag_peer_elem_stores (W : nat) (ty al indent val_ssa idx_ssa : string) : string :=
  let ind2 := indent ++ "  " in
  kmgpu_concat
    (map (fun p =>
       let ps := kmgpu_nat p in
       kmgpu_line indent ("scf.if %rag_ne_" ++ ps ++ " {") ++
       kmgpu_line ind2 ("%rag_dp_" ++ ps ++ " = llvm.getelementptr inbounds %rag_pbase_" ++ ps ++ "[" ++ idx_ssa ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
       kmgpu_line ind2 ("llvm.store " ++ val_ssa ++ ", %rag_dp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>") ++
       kmgpu_line indent "}")
     (seq 0 W)).

Definition ckir_rag_copy_remote_shards (W : nat) (shard_elems_ssa : string) : string :=
  kmgpu_concat
    [kmgpu_l6 ("%rag1_has = arith.cmpi sgt, " ++ shard_elems_ssa ++ ", %c0_i64 : i64");
     kmgpu_l6 "scf.if %rag1_has {";
     kmgpu_l8 ("%rag1_sbytes = arith.muli " ++ shard_elems_ssa ++ ", %cEb_i64 : i64");
     kmgpu_l8 "%rag1_sbytes_idx = arith.index_cast %rag1_sbytes : i64 to index";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_l8 ("scf.if %rag_ne_" ++ ps ++ " {") ++
          kmgpu_l10 ("%rag1_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64") ++
          kmgpu_l10 ("%rag1_boff_" ++ ps ++ " = arith.muli %rag1_p64_" ++ ps ++ ", %rag1_sbytes : i64") ++
          kmgpu_l10 ("%rag1_sp_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%rag1_boff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
          kmgpu_l10 ("%rag1_dp_" ++ ps ++ " = llvm.getelementptr inbounds %out_ptr[%rag1_boff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8") ++
          ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx "%rag1_sbytes_idx") "          " ("%rag1_sp_" ++ ps) ("%rag1_dp_" ++ ps) ("rag1_" ++ ps) ++
          kmgpu_l8 "}")
        (seq 0 W));
     kmgpu_l6 "}"].

Definition ckir_rag_elemwise_phases (W : nat) (dt : ckir_dtype) (reg : ckir_region_op)
    : string * string :=
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let '(reg_code, y_ssa) :=
    ckir_emit_scalar_region dt reg "          " "%rag0_x" "%scale" "%bias" "rag0_r" in
  let p0 :=
    kmgpu_concat
      [ckir_emit_ptr_to_global "      " "%in_raw" "in";
       kmgpu_l6 "%rag_rank_off = arith.muli %rank_i64, %nelems : i64";
       ckir_rag_hoist_peer_bases W ty "%rag_rank_off";
       kmgpu_l6 "%rag0_has = arith.cmpi sgt, %nelems, %c0_i64 : i64";
       kmgpu_l6 "scf.if %rag0_has {";
       kmgpu_l8 "%rag0_nidx = arith.index_cast %nelems : i64 to index";
       kmgpu_l8 ("%rag0_out_self = llvm.getelementptr inbounds %out_ptr[%rag_rank_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
       kmgpu_l8 "scf.for %rag0_i = %gid to %rag0_nidx step %total_threads {";
       kmgpu_l10 "%rag0_i64 = arith.index_cast %rag0_i : index to i64";
       kmgpu_l10 ("%rag0_ip = llvm.getelementptr inbounds %in_ptr[%rag0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
       kmgpu_l10 ("%rag0_x = llvm.load %rag0_ip {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
       reg_code;
       kmgpu_l10 ("%rag0_op = llvm.getelementptr inbounds %rag0_out_self[%rag0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
       kmgpu_l10 ("llvm.store " ++ y_ssa ++ ", %rag0_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
       ckir_rag_peer_elem_stores W ty al "          " y_ssa "%rag0_i64";
       kmgpu_l8 "}";
       kmgpu_l6 "}"] in
  (p0, ckir_rag_copy_remote_shards W "%nelems").

Definition ckir_rag_rope_p0 (W : nat) (dt : ckir_dtype) : string :=
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let w_s := kmgpu_nat W in
  let '(c_x0, x0f) := ckir_emit_to_f32 dt "          " "%rp_x0f" "%rp_x0" in
  let '(c_x1, x1f) := ckir_emit_to_f32 dt "          " "%rp_x1f" "%rp_x1" in
  let '(c_c0, c0f) := ckir_emit_to_f32 dt "          " "%rp_c0f" "%rp_c0" in
  let '(c_s0, s0f) := ckir_emit_to_f32 dt "          " "%rp_s0f" "%rp_s0" in
  let '(c_c1, c1f) := ckir_emit_to_f32 dt "          " "%rp_c1f" "%rp_c1" in
  let '(c_s1, s1f) := ckir_emit_to_f32 dt "          " "%rp_s1f" "%rp_s1" in
  let '(c_r0, t0r) := ckir_emit_round_intermediate_f32 dt "          " "%rp_t0_q" "%rp_t0_r" "%rp_t0" in
  let '(c_r1, t1r) := ckir_emit_round_intermediate_f32 dt "          " "%rp_t1_q" "%rp_t1_r" "%rp_t1" in
  let '(c_r2, t2r) := ckir_emit_round_intermediate_f32 dt "          " "%rp_t2_q" "%rp_t2_r" "%rp_t2" in
  let '(c_r3, t3r) := ckir_emit_round_intermediate_f32 dt "          " "%rp_t3_q" "%rp_t3_r" "%rp_t3" in
  let '(c_y0, y0s) := ckir_emit_from_f32 dt "          " "%rp_y0" "%rp_y0f" in
  let '(c_y1, y1s) := ckir_emit_from_f32 dt "          " "%rp_y1" "%rp_y1f" in
  let peer_pair_stores :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_concat
           [kmgpu_l10 ("scf.if %rag_ne_" ++ ps ++ " {");
            kmgpu_l12 ("%rp_dp0_" ++ ps ++ " = llvm.getelementptr inbounds %rag_pbase_" ++ ps ++ "[%rp_idx0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l12 ("%rp_dp1_" ++ ps ++ " = llvm.getelementptr inbounds %rag_pbase_" ++ ps ++ "[%rp_idx1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l12 ("llvm.store " ++ y0s ++ ", %rp_dp0_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
            kmgpu_l12 ("llvm.store " ++ y1s ++ ", %rp_dp1_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
            kmgpu_l10 "}"])
       (seq 0 W)) in
  kmgpu_concat
    [ckir_emit_ptr_to_global "      " "%in_raw" "in";
     ckir_emit_ptr_to_global "      " "%cos_raw" "cos";
     ckir_emit_ptr_to_global "      " "%sin_raw" "sin";
     kmgpu_l6 "%rag_rank_off = arith.muli %rank_i64, %total_elems : i64";
     ckir_rag_hoist_peer_bases W ty "%rag_rank_off";
     kmgpu_l6 "%rp_c2_i64 = arith.constant 2 : i64";
     kmgpu_l6 ("%rp_cW_i64 = arith.constant " ++ w_s ++ " : i64");
     kmgpu_l6 "%rp_H64 = arith.extsi %num_heads : i32 to i64";
     kmgpu_l6 "%rp_D64 = arith.extsi %head_dim : i32 to i64";
     kmgpu_l6 "%rp_B64 = arith.extsi %outer_batch : i32 to i64";
     kmgpu_l6 "%rp_ok0 = arith.cmpi sgt, %total_elems, %c0_i64 : i64";
     kmgpu_l6 "%rp_d_ge2 = arith.cmpi sge, %rp_D64, %rp_c2_i64 : i64";
     kmgpu_l6 "%rp_d_rem = arith.remui %rp_D64, %rp_c2_i64 : i64";
     kmgpu_l6 "%rp_d_even = arith.cmpi eq, %rp_d_rem, %c0_i64 : i64";
     kmgpu_l6 "%rp_ok1 = arith.andi %rp_d_ge2, %rp_d_even : i1";
     kmgpu_l6 "%rp_ok2 = arith.cmpi sgt, %rp_H64, %c0_i64 : i64";
     kmgpu_l6 "%rp_ok3 = arith.cmpi sgt, %inner_shard_elems, %c0_i64 : i64";
     kmgpu_l6 "%rp_ok4 = arith.cmpi sgt, %rp_B64, %c0_i64 : i64";
     kmgpu_l6 "%rp_ok01 = arith.andi %rp_ok0, %rp_ok1 : i1";
     kmgpu_l6 "%rp_ok23 = arith.andi %rp_ok2, %rp_ok3 : i1";
     kmgpu_l6 "%rp_ok0123 = arith.andi %rp_ok01, %rp_ok23 : i1";
     kmgpu_l6 "%rp_has = arith.andi %rp_ok0123, %rp_ok4 : i1";
     kmgpu_l6 "scf.if %rp_has {";
     kmgpu_l8 "%rp_half_d = arith.divui %rp_D64, %rp_c2_i64 : i64";
     kmgpu_l8 "%rp_npairs64 = arith.divui %total_elems, %rp_c2_i64 : i64";
     kmgpu_l8 "%rp_npairs = arith.index_cast %rp_npairs64 : i64 to index";
     kmgpu_l8 "scf.for %rp_pi = %gid to %rp_npairs step %total_threads {";
     kmgpu_l10 "%rp_p64 = arith.index_cast %rp_pi : index to i64";
     kmgpu_l10 "%rp_d0 = arith.remui %rp_p64, %rp_half_d : i64";
     kmgpu_l10 "%rp_hrow = arith.divui %rp_p64, %rp_half_d : i64";
     kmgpu_l10 "%rp_bs = arith.divui %rp_hrow, %rp_H64 : i64";
     kmgpu_l10 "%rp_row_off = arith.muli %rp_hrow, %rp_D64 : i64";
     kmgpu_l10 "%rp_idx0 = arith.addi %rp_row_off, %rp_d0 : i64";
     kmgpu_l10 "%rp_idx1 = arith.addi %rp_idx0, %rp_half_d : i64";
     kmgpu_l10 "%rp_cs_row = arith.muli %rp_bs, %rp_D64 : i64";
     kmgpu_l10 "%rp_cs0 = arith.addi %rp_cs_row, %rp_d0 : i64";
     kmgpu_l10 "%rp_cs1 = arith.addi %rp_cs0, %rp_half_d : i64";
     kmgpu_l10 ("%rp_xp0 = llvm.getelementptr inbounds %in_ptr[%rp_idx0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%rp_xp1 = llvm.getelementptr inbounds %in_ptr[%rp_idx1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%rp_cp0 = llvm.getelementptr inbounds %cos_ptr[%rp_cs0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%rp_sp0 = llvm.getelementptr inbounds %sin_ptr[%rp_cs0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%rp_cp1 = llvm.getelementptr inbounds %cos_ptr[%rp_cs1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%rp_sp1 = llvm.getelementptr inbounds %sin_ptr[%rp_cs1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%rp_x0 = llvm.load %rp_xp0 {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     kmgpu_l10 ("%rp_x1 = llvm.load %rp_xp1 {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     kmgpu_l10 ("%rp_c0 = llvm.load %rp_cp0 {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     kmgpu_l10 ("%rp_s0 = llvm.load %rp_sp0 {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     kmgpu_l10 ("%rp_c1 = llvm.load %rp_cp1 {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     kmgpu_l10 ("%rp_s1 = llvm.load %rp_sp1 {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     c_x0; c_x1; c_c0; c_s0; c_c1; c_s1;
     kmgpu_l10 ("%rp_t0 = arith.mulf " ++ x0f ++ ", " ++ c0f ++ " : f32");
     c_r0;
     kmgpu_l10 ("%rp_t1 = arith.mulf " ++ x1f ++ ", " ++ s0f ++ " : f32");
     c_r1;
     kmgpu_l10 ("%rp_y0f = arith.subf " ++ t0r ++ ", " ++ t1r ++ " : f32");
     kmgpu_l10 ("%rp_t2 = arith.mulf " ++ x1f ++ ", " ++ c1f ++ " : f32");
     c_r2;
     kmgpu_l10 ("%rp_t3 = arith.mulf " ++ x0f ++ ", " ++ s1f ++ " : f32");
     c_r3;
     kmgpu_l10 ("%rp_y1f = arith.addf " ++ t2r ++ ", " ++ t3r ++ " : f32");
     c_y0; c_y1;
     kmgpu_l10 "%rp_b = arith.divui %rp_idx0, %inner_shard_elems : i64";
     kmgpu_l10 "%rp_in0 = arith.remui %rp_idx0, %inner_shard_elems : i64";
     kmgpu_l10 "%rp_in1 = arith.addi %rp_in0, %rp_half_d : i64";
     kmgpu_l10 "%rp_bW = arith.muli %rp_b, %rp_cW_i64 : i64";
     kmgpu_l10 "%rp_bWr = arith.addi %rp_bW, %rank_i64 : i64";
     kmgpu_l10 "%rp_obase = arith.muli %rp_bWr, %inner_shard_elems : i64";
     kmgpu_l10 "%rp_oidx0 = arith.addi %rp_obase, %rp_in0 : i64";
     kmgpu_l10 "%rp_oidx1 = arith.addi %rp_obase, %rp_in1 : i64";
     kmgpu_l10 ("%rp_op0 = llvm.getelementptr inbounds %out_ptr[%rp_oidx0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%rp_op1 = llvm.getelementptr inbounds %out_ptr[%rp_oidx1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("llvm.store " ++ y0s ++ ", %rp_op0 {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
     kmgpu_l10 ("llvm.store " ++ y1s ++ ", %rp_op1 {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
     peer_pair_stores;
     kmgpu_l8 "}";
     kmgpu_l6 "}"].

Definition ckir_rag_rope_p1 (W : nat) : string :=
  kmgpu_concat
    [kmgpu_l6 "scf.if %rp_has {";
     kmgpu_l8 "%rp1_c1_idx = arith.constant 1 : index";
     kmgpu_l8 "%rp1_B_idx = arith.index_cast %rp_B64 : i64 to index";
     kmgpu_l8 "%rp1_tot_bytes = arith.muli %total_elems, %cEb_i64 : i64";
     kmgpu_l8 "%rp1_in_bytes = arith.muli %inner_shard_elems, %cEb_i64 : i64";
     kmgpu_l8 "%rp1_in_bidx = arith.index_cast %rp1_in_bytes : i64 to index";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_concat
            [kmgpu_l8 ("scf.if %rag_ne_" ++ ps ++ " {");
             kmgpu_l10 ("%rp1_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
             kmgpu_l10 ("%rp1_sbase_" ++ ps ++ " = arith.muli %rp1_p64_" ++ ps ++ ", %rp1_tot_bytes : i64");
             kmgpu_l10 ("scf.for %rp1_bi_" ++ ps ++ " = %c0_idx to %rp1_B_idx step %rp1_c1_idx {");
             kmgpu_l12 ("%rp1_b64_" ++ ps ++ " = arith.index_cast %rp1_bi_" ++ ps ++ " : index to i64");
             kmgpu_l12 ("%rp1_boff_" ++ ps ++ " = arith.muli %rp1_b64_" ++ ps ++ ", %rp1_in_bytes : i64");
             kmgpu_l12 ("%rp1_soff_" ++ ps ++ " = arith.addi %rp1_sbase_" ++ ps ++ ", %rp1_boff_" ++ ps ++ " : i64");
             kmgpu_l12 ("%rp1_bW_" ++ ps ++ " = arith.muli %rp1_b64_" ++ ps ++ ", %rp_cW_i64 : i64");
             kmgpu_l12 ("%rp1_bWp_" ++ ps ++ " = arith.addi %rp1_bW_" ++ ps ++ ", %rp1_p64_" ++ ps ++ " : i64");
             kmgpu_l12 ("%rp1_doff_" ++ ps ++ " = arith.muli %rp1_bWp_" ++ ps ++ ", %rp1_in_bytes : i64");
             kmgpu_l12 ("%rp1_sp_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%rp1_soff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             kmgpu_l12 ("%rp1_dp_" ++ ps ++ " = llvm.getelementptr inbounds %out_ptr[%rp1_doff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx "%rp1_in_bidx") "            " ("%rp1_sp_" ++ ps) ("%rp1_dp_" ++ ps) ("rp1_" ++ ps);
             kmgpu_l10 "}";
             kmgpu_l8 "}"])
        (seq 0 W));
     kmgpu_l6 "}"].

Definition ckir_rag_adam_p0 (W : nat) (dt : ckir_dtype) : string :=
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let '(c_g, gf) := ckir_emit_to_f32 dt "          " "%ad_gf" "%ad_g" in
  let '(c_m, mf) := ckir_emit_to_f32 dt "          " "%ad_mf" "%ad_m" in
  let '(c_v, vf) := ckir_emit_to_f32 dt "          " "%ad_vf" "%ad_v" in
  let '(c_w, wf) := ckir_emit_to_f32 dt "          " "%ad_wf" "%ad_w" in
  let '(c_mn, mns) := ckir_emit_from_f32 dt "          " "%ad_mn" "%ad_mnf" in
  let '(c_vn, vns) := ckir_emit_from_f32 dt "          " "%ad_vn" "%ad_vnf" in
  let '(c_wn, wns) := ckir_emit_from_f32 dt "          " "%ad_wn" "%ad_wnf" in
  kmgpu_concat
    [ckir_emit_ptr_to_global "      " "%grad_raw" "grad";
     ckir_emit_ptr_to_global "      " "%m_raw" "m";
     ckir_emit_ptr_to_global "      " "%v_raw" "v";
     ckir_emit_ptr_to_global "      " "%w_raw" "w";
     kmgpu_l6 "%rag_rank_off = arith.muli %rank_i64, %nelems : i64";
     ckir_rag_hoist_peer_bases W ty "%rag_rank_off";
     kmgpu_l6 "%ad_c1f = arith.constant 1.0 : f32";
     kmgpu_l6 "%ad_1mb1 = arith.subf %ad_c1f, %beta1 : f32";
     kmgpu_l6 "%ad_1mb2 = arith.subf %ad_c1f, %beta2 : f32";
     kmgpu_l6 "%ad_has = arith.cmpi sgt, %nelems, %c0_i64 : i64";
     kmgpu_l6 "scf.if %ad_has {";
     kmgpu_l8 "%ad_nidx = arith.index_cast %nelems : i64 to index";
     kmgpu_l8 ("%ad_out_self = llvm.getelementptr inbounds %out_ptr[%rag_rank_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l8 "scf.for %ad_i = %gid to %ad_nidx step %total_threads {";
     kmgpu_l10 "%ad_i64 = arith.index_cast %ad_i : index to i64";
     kmgpu_l10 ("%ad_gp = llvm.getelementptr inbounds %grad_ptr[%ad_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%ad_mp = llvm.getelementptr inbounds %m_ptr[%ad_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%ad_vp = llvm.getelementptr inbounds %v_ptr[%ad_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%ad_wp = llvm.getelementptr inbounds %w_ptr[%ad_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("%ad_g = llvm.load %ad_gp {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     kmgpu_l10 ("%ad_m = llvm.load %ad_mp {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     kmgpu_l10 ("%ad_v = llvm.load %ad_vp {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     kmgpu_l10 ("%ad_w = llvm.load %ad_wp {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
     c_g; c_m; c_v; c_w;
     kmgpu_l10 ("%ad_bm = arith.mulf %beta1, " ++ mf ++ " : f32");
     kmgpu_l10 ("%ad_bg = arith.mulf %ad_1mb1, " ++ gf ++ " : f32");
     kmgpu_l10 "%ad_mnf = arith.addf %ad_bm, %ad_bg : f32";
     kmgpu_l10 ("%ad_g2 = arith.mulf " ++ gf ++ ", " ++ gf ++ " : f32");
     kmgpu_l10 ("%ad_bv = arith.mulf %beta2, " ++ vf ++ " : f32");
     kmgpu_l10 "%ad_bg2 = arith.mulf %ad_1mb2, %ad_g2 : f32";
     kmgpu_l10 "%ad_vnf = arith.addf %ad_bv, %ad_bg2 : f32";
     kmgpu_l10 "%ad_mhat = arith.mulf %ad_mnf, %bc1_inv : f32";
     kmgpu_l10 "%ad_vhat = arith.mulf %ad_vnf, %bc2_inv : f32";
     kmgpu_l10 "%ad_sv = llvm.inline_asm ""sqrt.rn.f32 $0, $1;"", ""=f,f"" %ad_vhat : (f32) -> f32";
     kmgpu_l10 "%ad_den = arith.addf %ad_sv, %eps : f32";
     kmgpu_l10 "%ad_step = arith.divf %ad_mhat, %ad_den : f32";
     kmgpu_l10 "%ad_upd = arith.mulf %lr, %ad_step : f32";
     kmgpu_l10 ("%ad_wnf = arith.subf " ++ wf ++ ", %ad_upd : f32");
     c_mn; c_vn; c_wn;
     kmgpu_l10 ("llvm.store " ++ mns ++ ", %ad_mp {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
     kmgpu_l10 ("llvm.store " ++ vns ++ ", %ad_vp {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
     kmgpu_l10 ("llvm.store " ++ wns ++ ", %ad_wp {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
     kmgpu_l10 ("%ad_op = llvm.getelementptr inbounds %ad_out_self[%ad_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l10 ("llvm.store " ++ wns ++ ", %ad_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
     ckir_rag_peer_elem_stores W ty al "          " wns "%ad_i64";
     kmgpu_l8 "}";
     kmgpu_l6 "}"].

Definition ckir_rag_fp8_p0 (W : nat) (dt : ckir_dtype) : string :=
  let ty := ckir_mlir_elem_type dt in
  let peer_fp8_pushes :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_concat
           [kmgpu_l8 ("%fp8_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
            kmgpu_l8 ("%fp8_ne_" ++ ps ++ " = arith.cmpi ne, %fp8_cp_" ++ ps ++ ", %rank : i32");
            kmgpu_l8 ("scf.if %fp8_ne_" ++ ps ++ " {");
            kmgpu_l10 ("%fp8_dst_d_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%fp8_rank_soff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
            kmgpu_l10 ("%fp8_dst_s_" ++ ps ++ " = llvm.getelementptr inbounds %fp8_dst_d_" ++ ps ++ "[%fp8_ne_al] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
            ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx "%fp8_ne_idx") "          " "%in_fp8_ptr" ("%fp8_dst_d_" ++ ps) ("agfp8_d" ++ ps);
            ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx "%fp8_sb_idx") "          " "%in_scale_ptr" ("%fp8_dst_s_" ++ ps) ("agfp8_s" ++ ps);
            kmgpu_l8 "}"])
       (seq 0 W)) in
  kmgpu_concat
    [ckir_emit_ptr_to_global "      " "%in_fp8_raw" "in_fp8";
     ckir_emit_ptr_to_global "      " "%in_scale_raw" "in_scale";
     kmgpu_l6 "%fp8_c1_i64 = arith.constant 1 : i64";
     kmgpu_l6 "%fp8_c4_i64 = arith.constant 4 : i64";
     kmgpu_l6 "%fp8_c15_i64 = arith.constant 15 : i64";
     kmgpu_l6 "%fp8_c16_i64 = arith.constant 16 : i64";
     kmgpu_l6 "%fp8_ok0 = arith.cmpi sgt, %nelems, %c0_i64 : i64";
     kmgpu_l6 "%fp8_ok1 = arith.cmpi sgt, %block_size, %c0_i64 : i64";
     kmgpu_l6 "%fp8_has = arith.andi %fp8_ok0, %fp8_ok1 : i1";
     kmgpu_l6 "scf.if %fp8_has {";
     kmgpu_l8 "%fp8_ne_idx = arith.index_cast %nelems : i64 to index";
     kmgpu_l8 "%fp8_bsm1 = arith.subi %block_size, %fp8_c1_i64 : i64";
     kmgpu_l8 "%fp8_nsc_num = arith.addi %nelems, %fp8_bsm1 : i64";
     kmgpu_l8 "%fp8_nsc = arith.divui %fp8_nsc_num, %block_size : i64";
     kmgpu_l8 "%fp8_sb = arith.muli %fp8_nsc, %fp8_c4_i64 : i64";
     kmgpu_l8 "%fp8_sb_idx = arith.index_cast %fp8_sb : i64 to index";
     kmgpu_l8 "%fp8_ne15 = arith.addi %nelems, %fp8_c15_i64 : i64";
     kmgpu_l8 "%fp8_neq = arith.divui %fp8_ne15, %fp8_c16_i64 : i64";
     kmgpu_l8 "%fp8_ne_al = arith.muli %fp8_neq, %fp8_c16_i64 : i64";
     kmgpu_l8 "%fp8_sb15 = arith.addi %fp8_sb, %fp8_c15_i64 : i64";
     kmgpu_l8 "%fp8_sbq = arith.divui %fp8_sb15, %fp8_c16_i64 : i64";
     kmgpu_l8 "%fp8_sb_al = arith.muli %fp8_sbq, %fp8_c16_i64 : i64";
     kmgpu_l8 "%fp8_slot_b = arith.addi %fp8_ne_al, %fp8_sb_al : i64";
     kmgpu_l8 "%fp8_rank_soff = arith.muli %rank_i64, %fp8_slot_b : i64";
     peer_fp8_pushes;
     kmgpu_l8 "%fp8_self_eoff = arith.muli %rank_i64, %nelems : i64";
     kmgpu_l8 ("%fp8_out_self = llvm.getelementptr inbounds %out_ptr[%fp8_self_eoff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     ckir_emit_fp8_dequant_loop dt "        " "%in_fp8_ptr" "%in_scale_ptr" "%fp8_out_self" "%fp8_ne_idx" "%block_size" "agfp8_self";
     kmgpu_l6 "}"].

Definition ckir_rag_fp8_p1 (W : nat) (dt : ckir_dtype) : string :=
  let ty := ckir_mlir_elem_type dt in
  kmgpu_concat
    [kmgpu_l6 "scf.if %fp8_has {";
     kmgpu_l8 "%fp8_1_ne_idx = arith.index_cast %nelems : i64 to index";
     kmgpu_l8 "%fp8_1_bsm1 = arith.subi %block_size, %fp8_c1_i64 : i64";
     kmgpu_l8 "%fp8_1_nsc_num = arith.addi %nelems, %fp8_1_bsm1 : i64";
     kmgpu_l8 "%fp8_1_nsc = arith.divui %fp8_1_nsc_num, %block_size : i64";
     kmgpu_l8 "%fp8_1_sb = arith.muli %fp8_1_nsc, %fp8_c4_i64 : i64";
     kmgpu_l8 "%fp8_1_ne15 = arith.addi %nelems, %fp8_c15_i64 : i64";
     kmgpu_l8 "%fp8_1_neq = arith.divui %fp8_1_ne15, %fp8_c16_i64 : i64";
     kmgpu_l8 "%fp8_1_ne_al = arith.muli %fp8_1_neq, %fp8_c16_i64 : i64";
     kmgpu_l8 "%fp8_1_sb15 = arith.addi %fp8_1_sb, %fp8_c15_i64 : i64";
     kmgpu_l8 "%fp8_1_sbq = arith.divui %fp8_1_sb15, %fp8_c16_i64 : i64";
     kmgpu_l8 "%fp8_1_sb_al = arith.muli %fp8_1_sbq, %fp8_c16_i64 : i64";
     kmgpu_l8 "%fp8_1_slot_b = arith.addi %fp8_1_ne_al, %fp8_1_sb_al : i64";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_concat
            [kmgpu_l8 ("%fp8_1_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
             kmgpu_l8 ("%fp8_1_ne_" ++ ps ++ " = arith.cmpi ne, %fp8_1_cp_" ++ ps ++ ", %rank : i32");
             kmgpu_l8 ("scf.if %fp8_1_ne_" ++ ps ++ " {");
             kmgpu_l10 ("%fp8_1_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
             kmgpu_l10 ("%fp8_1_soff_" ++ ps ++ " = arith.muli %fp8_1_p64_" ++ ps ++ ", %fp8_1_slot_b : i64");
             kmgpu_l10 ("%fp8_1_src_d_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%fp8_1_soff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             kmgpu_l10 ("%fp8_1_src_s_" ++ ps ++ " = llvm.getelementptr inbounds %fp8_1_src_d_" ++ ps ++ "[%fp8_1_ne_al] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             kmgpu_l10 ("%fp8_1_eoff_" ++ ps ++ " = arith.muli %fp8_1_p64_" ++ ps ++ ", %nelems : i64");
             kmgpu_l10 ("%fp8_1_out_p_" ++ ps ++ " = llvm.getelementptr inbounds %out_ptr[%fp8_1_eoff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
             ckir_emit_fp8_dequant_loop dt "          " ("%fp8_1_src_d_" ++ ps) ("%fp8_1_src_s_" ++ ps) ("%fp8_1_out_p_" ++ ps) "%fp8_1_ne_idx" "%block_size" ("agfp8_r" ++ ps);
             kmgpu_l8 "}"])
        (seq 0 W));
     kmgpu_l6 "}"].

Definition ckir_rag_phases (W nbytes blocks : nat) (dt : ckir_dtype) (reg : ckir_region_op)
    : string * string :=
  let setup := ckir_rag_common_setup W nbytes blocks dt reg in
  let '(p0, p1) :=
    match reg with
    | CkRegIdentity | CkRegAffineScaleBias | CkRegUnaryAct _ =>
        ckir_rag_elemwise_phases W dt reg
    | CkRegRoPEPair =>
        (ckir_rag_rope_p0 W dt, ckir_rag_rope_p1 W)
    | CkRegFusedAdamStep =>
        (ckir_rag_adam_p0 W dt, ckir_rag_copy_remote_shards W "%nelems")
    | CkRegBlockFp8Dequant =>
        (ckir_rag_fp8_p0 W dt, ckir_rag_fp8_p1 W dt)
    end in
  (setup ++ p0, p1).

Definition ckir_region_allgather_stmts (W nbytes blocks : nat)
    (dt : ckir_dtype) (reg : ckir_region_op) : list mlir_stmt :=
  let phases := ckir_rag_phases W nbytes blocks dt reg in
  app [MsRawLocal (fst phases)]
      (app (ckir_sync_stmts W blocks false "rag1" "%ep1")
           (MsRawLocal (snd phases) :: ckir_sync_stmts W blocks true "rag2" "%ep2")).

Definition ckir_region_allgather_labelled (W nbytes blocks threads : nat)
    (dt : ckir_dtype) (reg : ckir_region_op)
    : mgpu_compile_label * string * string :=
  let K := ckir_alltoall_varlen_bytes W nbytes blocks threads in
  if ckir_ok K && (W <=? 8)%nat && ckir_is_float_dtype dt then
    let w_s := kmgpu_nat W in
    let is_single := Nat.eqb blocks 1 in
    let tail_grid :=
      if is_single then ") kernel"
      else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel" in
    let entry := ckir_region_allgather_entry dt reg in
    let header :=
      match reg with
      | CkRegIdentity | CkRegAffineScaleBias | CkRegUnaryAct _ =>
          "gpu.func " ++ entry ++ "(" ++
          "%in_raw: !llvm.ptr, " ++
          "%stg_ptrs: memref<" ++ w_s ++ "xi64>, " ++
          "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
          "%out_raw: !llvm.ptr, " ++
          "%rank: i32, %epoch_base: i32, %nelems: i64, %scale: f32, %bias: f32" ++
          tail_grid
      | CkRegRoPEPair =>
          "gpu.func " ++ entry ++ "(" ++
          "%in_raw: !llvm.ptr, %cos_raw: !llvm.ptr, %sin_raw: !llvm.ptr, " ++
          "%stg_ptrs: memref<" ++ w_s ++ "xi64>, " ++
          "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
          "%out_raw: !llvm.ptr, " ++
          "%rank: i32, %epoch_base: i32, %total_elems: i64, " ++
          "%num_heads: i32, %head_dim: i32, %outer_batch: i32, %inner_shard_elems: i64" ++
          tail_grid
      | CkRegFusedAdamStep =>
          "gpu.func " ++ entry ++ "(" ++
          "%grad_raw: !llvm.ptr, %m_raw: !llvm.ptr, %v_raw: !llvm.ptr, %w_raw: !llvm.ptr, " ++
          "%stg_ptrs: memref<" ++ w_s ++ "xi64>, " ++
          "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
          "%out_raw: !llvm.ptr, " ++
          "%rank: i32, %epoch_base: i32, %nelems: i64, " ++
          "%beta1: f32, %beta2: f32, %bc1_inv: f32, %bc2_inv: f32, %lr: f32, %eps: f32" ++
          tail_grid
      | CkRegBlockFp8Dequant =>
          "gpu.func " ++ entry ++ "(" ++
          "%in_fp8_raw: !llvm.ptr, %in_scale_raw: !llvm.ptr, " ++
          "%stg_ptrs: memref<" ++ w_s ++ "xi64>, " ++
          "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
          "%out_raw: !llvm.ptr, " ++
          "%rank: i32, %epoch_base: i32, %nelems: i64, %block_size: i64" ++
          tail_grid
      end in
    let stmts := ckir_region_allgather_stmts W nbytes blocks dt reg in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 7.2 Mode 1 Region-Fused AllToAll ([ckir_region_alltoall_labelled]) *)

Definition ckir_region_alltoall_entry (dt : ckir_dtype) (reg : ckir_region_op) : string :=
  let dts := ckir_dtype_tag dt in
  match reg with
  | CkRegBlockFp8Dequant => "@kcert_fused_alltoall_fp8_dequant_" ++ dts
  | _ => "@kcert_fused_alltoall_" ++ ckir_region_op_tag reg ++ "_" ++ dts
  end.

Definition ckir_ra2a_common_setup (W nbytes blocks : nat)
    (dt : ckir_dtype) (reg : ckir_region_op) : string :=
  let eb := ckir_elem_bytes dt in
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [kmgpu_l6 ("// kcert.collective = region_alltoall (W=" ++ w_s ++ ", nbytes=" ++ kmgpu_nat nbytes ++
               ", dt=" ++ ckir_dtype_tag dt ++ ", reg=" ++ ckir_region_op_tag reg ++ ")");
     ckir_common_prologue W blocks;
     ckir_emit_ptr_to_global "      " "%out_raw" "out";
     kmgpu_l6 ("%self_stg_raw = memref.load %stg_ptrs[%rank_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>";
     kmgpu_preload_ptrs W "%stg_ptrs" "peer_stg";
     kmgpu_l6 "%c0_i64 = arith.constant 0 : i64";
     kmgpu_l6 ("%cEb_i64 = arith.constant " ++ kmgpu_nat eb ++ " : i64")].

Definition ckir_ra2a_fp8_p0 (W : nat) (dt : ckir_dtype) : string :=
  let ty := ckir_mlir_elem_type dt in
  let peer_pushes :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_concat
           [kmgpu_l8 ("%a2af_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
            kmgpu_l8 ("%a2af_ne_" ++ ps ++ " = arith.cmpi ne, %a2af_cp_" ++ ps ++ ", %rank : i32");
            kmgpu_l8 ("scf.if %a2af_ne_" ++ ps ++ " {");
            kmgpu_l10 ("%a2af_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
            kmgpu_l10 ("%a2af_doff_" ++ ps ++ " = arith.muli %a2af_p64_" ++ ps ++ ", %chunk_elems : i64");
            kmgpu_l10 ("%a2af_soff_" ++ ps ++ " = arith.muli %a2af_p64_" ++ ps ++ ", %a2af_sb : i64");
            kmgpu_l10 ("%a2af_src_d_" ++ ps ++ " = llvm.getelementptr inbounds %in_fp8_ptr[%a2af_doff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
            kmgpu_l10 ("%a2af_src_s_" ++ ps ++ " = llvm.getelementptr inbounds %in_scale_ptr[%a2af_soff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
            kmgpu_l10 ("%a2af_dst_d_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%a2af_rank_slot] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
            kmgpu_l10 ("%a2af_dst_s_" ++ ps ++ " = llvm.getelementptr inbounds %a2af_dst_d_" ++ ps ++ "[%a2af_ch_al] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
            ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx "%a2af_ch_idx") "          " ("%a2af_src_d_" ++ ps) ("%a2af_dst_d_" ++ ps) ("a2af_d" ++ ps);
            ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx "%a2af_sb_idx") "          " ("%a2af_src_s_" ++ ps) ("%a2af_dst_s_" ++ ps) ("a2af_s" ++ ps);
            kmgpu_l8 "}"])
       (seq 0 W)) in
  kmgpu_concat
    [ckir_emit_ptr_to_global "      " "%in_fp8_raw" "in_fp8";
     ckir_emit_ptr_to_global "      " "%in_scale_raw" "in_scale";
     kmgpu_l6 "%a2af_c1_i64 = arith.constant 1 : i64";
     kmgpu_l6 "%a2af_c4_i64 = arith.constant 4 : i64";
     kmgpu_l6 "%a2af_c15_i64 = arith.constant 15 : i64";
     kmgpu_l6 "%a2af_c16_i64 = arith.constant 16 : i64";
     kmgpu_l6 "%a2af_ok0 = arith.cmpi sgt, %chunk_elems, %c0_i64 : i64";
     kmgpu_l6 "%a2af_ok1 = arith.cmpi sgt, %block_size, %c0_i64 : i64";
     kmgpu_l6 "%a2af_has = arith.andi %a2af_ok0, %a2af_ok1 : i1";
     kmgpu_l6 "scf.if %a2af_has {";
     kmgpu_l8 "%a2af_ch_idx = arith.index_cast %chunk_elems : i64 to index";
     kmgpu_l8 "%a2af_bsm1 = arith.subi %block_size, %a2af_c1_i64 : i64";
     kmgpu_l8 "%a2af_nsc_num = arith.addi %chunk_elems, %a2af_bsm1 : i64";
     kmgpu_l8 "%a2af_nsc = arith.divui %a2af_nsc_num, %block_size : i64";
     kmgpu_l8 "%a2af_sb = arith.muli %a2af_nsc, %a2af_c4_i64 : i64";
     kmgpu_l8 "%a2af_sb_idx = arith.index_cast %a2af_sb : i64 to index";
     kmgpu_l8 "%a2af_ch15 = arith.addi %chunk_elems, %a2af_c15_i64 : i64";
     kmgpu_l8 "%a2af_chq = arith.divui %a2af_ch15, %a2af_c16_i64 : i64";
     kmgpu_l8 "%a2af_ch_al = arith.muli %a2af_chq, %a2af_c16_i64 : i64";
     kmgpu_l8 "%a2af_sb15 = arith.addi %a2af_sb, %a2af_c15_i64 : i64";
     kmgpu_l8 "%a2af_sbq = arith.divui %a2af_sb15, %a2af_c16_i64 : i64";
     kmgpu_l8 "%a2af_sb_al = arith.muli %a2af_sbq, %a2af_c16_i64 : i64";
     kmgpu_l8 "%a2af_slot_b = arith.addi %a2af_ch_al, %a2af_sb_al : i64";
     kmgpu_l8 "%a2af_rank_slot = arith.muli %rank_i64, %a2af_slot_b : i64";
     peer_pushes;
     kmgpu_l8 "%a2af_self_eoff = arith.muli %rank_i64, %chunk_elems : i64";
     kmgpu_l8 "%a2af_self_sboff = arith.muli %rank_i64, %a2af_sb : i64";
     kmgpu_l8 "%a2af_self_d = llvm.getelementptr inbounds %in_fp8_ptr[%a2af_self_eoff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8";
     kmgpu_l8 "%a2af_self_s = llvm.getelementptr inbounds %in_scale_ptr[%a2af_self_sboff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8";
     kmgpu_l8 ("%a2af_self_o = llvm.getelementptr inbounds %out_ptr[%a2af_self_eoff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     ckir_emit_fp8_dequant_loop dt "        " "%a2af_self_d" "%a2af_self_s" "%a2af_self_o" "%a2af_ch_idx" "%block_size" "a2af_self";
     kmgpu_l6 "}"].

Definition ckir_ra2a_fp8_p1 (W : nat) (dt : ckir_dtype) : string :=
  let ty := ckir_mlir_elem_type dt in
  kmgpu_concat
    [kmgpu_l6 "scf.if %a2af_has {";
     kmgpu_l8 "%a2af1_ch_idx = arith.index_cast %chunk_elems : i64 to index";
     kmgpu_l8 "%a2af1_bsm1 = arith.subi %block_size, %a2af_c1_i64 : i64";
     kmgpu_l8 "%a2af1_nsc_num = arith.addi %chunk_elems, %a2af1_bsm1 : i64";
     kmgpu_l8 "%a2af1_nsc = arith.divui %a2af1_nsc_num, %block_size : i64";
     kmgpu_l8 "%a2af1_sb = arith.muli %a2af1_nsc, %a2af_c4_i64 : i64";
     kmgpu_l8 "%a2af1_ch15 = arith.addi %chunk_elems, %a2af_c15_i64 : i64";
     kmgpu_l8 "%a2af1_chq = arith.divui %a2af1_ch15, %a2af_c16_i64 : i64";
     kmgpu_l8 "%a2af1_ch_al = arith.muli %a2af1_chq, %a2af_c16_i64 : i64";
     kmgpu_l8 "%a2af1_sb15 = arith.addi %a2af1_sb, %a2af_c15_i64 : i64";
     kmgpu_l8 "%a2af1_sbq = arith.divui %a2af1_sb15, %a2af_c16_i64 : i64";
     kmgpu_l8 "%a2af1_sb_al = arith.muli %a2af1_sbq, %a2af_c16_i64 : i64";
     kmgpu_l8 "%a2af1_slot_b = arith.addi %a2af1_ch_al, %a2af1_sb_al : i64";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_concat
            [kmgpu_l8 ("%a2af1_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
             kmgpu_l8 ("%a2af1_ne_" ++ ps ++ " = arith.cmpi ne, %a2af1_cp_" ++ ps ++ ", %rank : i32");
             kmgpu_l8 ("scf.if %a2af1_ne_" ++ ps ++ " {");
             kmgpu_l10 ("%a2af1_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
             kmgpu_l10 ("%a2af1_soff_" ++ ps ++ " = arith.muli %a2af1_p64_" ++ ps ++ ", %a2af1_slot_b : i64");
             kmgpu_l10 ("%a2af1_src_d_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%a2af1_soff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             kmgpu_l10 ("%a2af1_src_s_" ++ ps ++ " = llvm.getelementptr inbounds %a2af1_src_d_" ++ ps ++ "[%a2af1_ch_al] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             kmgpu_l10 ("%a2af1_eoff_" ++ ps ++ " = arith.muli %a2af1_p64_" ++ ps ++ ", %chunk_elems : i64");
             kmgpu_l10 ("%a2af1_out_p_" ++ ps ++ " = llvm.getelementptr inbounds %out_ptr[%a2af1_eoff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
             ckir_emit_fp8_dequant_loop dt "          " ("%a2af1_src_d_" ++ ps) ("%a2af1_src_s_" ++ ps) ("%a2af1_out_p_" ++ ps) "%a2af1_ch_idx" "%block_size" ("a2af_r" ++ ps);
             kmgpu_l8 "}"])
        (seq 0 W));
     kmgpu_l6 "}"].

Definition ckir_ra2a_elemwise_phases (W : nat) (dt : ckir_dtype) (reg : ckir_region_op)
    : string * string :=
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let p0_peers :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let '(rc_rem, y_rem) :=
           ckir_emit_scalar_region dt reg "            " ("%a2ar_x_" ++ ps) "%scale" "%bias" ("a2ar_r" ++ ps) in
         let '(rc_self, y_self) :=
           ckir_emit_scalar_region dt reg "            " ("%a2ar_sx_" ++ ps) "%scale" "%bias" ("a2ar_s" ++ ps) in
         kmgpu_concat
           [kmgpu_l8 ("%a2ar_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
            kmgpu_l8 ("%a2ar_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
            kmgpu_l8 ("%a2ar_peoff_" ++ ps ++ " = arith.muli %a2ar_p64_" ++ ps ++ ", %chunk_elems : i64");
            kmgpu_l8 ("%a2ar_sb_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%a2ar_peoff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l8 ("%a2ar_ne_" ++ ps ++ " = arith.cmpi ne, %a2ar_cp_" ++ ps ++ ", %rank : i32");
            kmgpu_l8 ("scf.if %a2ar_ne_" ++ ps ++ " {");
            kmgpu_l10 ("%a2ar_db_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%a2ar_rank_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l10 ("scf.for %a2ar_i_" ++ ps ++ " = %gid to %a2ar_ch_idx step %total_threads {");
            kmgpu_l12 ("%a2ar_i64_" ++ ps ++ " = arith.index_cast %a2ar_i_" ++ ps ++ " : index to i64");
            kmgpu_l12 ("%a2ar_sp_" ++ ps ++ " = llvm.getelementptr inbounds %a2ar_sb_" ++ ps ++ "[%a2ar_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l12 ("%a2ar_x_" ++ ps ++ " = llvm.load %a2ar_sp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
            rc_rem;
            kmgpu_l12 ("%a2ar_dp_" ++ ps ++ " = llvm.getelementptr inbounds %a2ar_db_" ++ ps ++ "[%a2ar_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l12 ("llvm.store " ++ y_rem ++ ", %a2ar_dp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
            kmgpu_l10 "}";
            kmgpu_l8 "} else {";
            kmgpu_l10 ("%a2ar_ob_" ++ ps ++ " = llvm.getelementptr inbounds %out_ptr[%a2ar_peoff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l10 ("scf.for %a2ar_si_" ++ ps ++ " = %gid to %a2ar_ch_idx step %total_threads {");
            kmgpu_l12 ("%a2ar_si64_" ++ ps ++ " = arith.index_cast %a2ar_si_" ++ ps ++ " : index to i64");
            kmgpu_l12 ("%a2ar_ssp_" ++ ps ++ " = llvm.getelementptr inbounds %a2ar_sb_" ++ ps ++ "[%a2ar_si64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l12 ("%a2ar_sx_" ++ ps ++ " = llvm.load %a2ar_ssp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
            rc_self;
            kmgpu_l12 ("%a2ar_sop_" ++ ps ++ " = llvm.getelementptr inbounds %a2ar_ob_" ++ ps ++ "[%a2ar_si64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l12 ("llvm.store " ++ y_self ++ ", %a2ar_sop_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
            kmgpu_l10 "}";
            kmgpu_l8 "}"])
       (seq 0 W)) in
  let p0 :=
    kmgpu_concat
      [ckir_emit_ptr_to_global "      " "%in_raw" "in";
       kmgpu_l6 "%a2ar_rank_off = arith.muli %rank_i64, %chunk_elems : i64";
       kmgpu_l6 "%a2ar_has = arith.cmpi sgt, %chunk_elems, %c0_i64 : i64";
       kmgpu_l6 "scf.if %a2ar_has {";
       kmgpu_l8 "%a2ar_ch_idx = arith.index_cast %chunk_elems : i64 to index";
       p0_peers;
       kmgpu_l6 "}"] in
  let p1 :=
    kmgpu_concat
      [kmgpu_l6 "scf.if %a2ar_has {";
       kmgpu_l8 "%a2ar1_sb = arith.muli %chunk_elems, %cEb_i64 : i64";
       kmgpu_l8 "%a2ar1_sb_idx = arith.index_cast %a2ar1_sb : i64 to index";
       kmgpu_concat
         (map (fun p =>
            let ps := kmgpu_nat p in
            kmgpu_concat
              [kmgpu_l8 ("%a2ar1_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
               kmgpu_l8 ("%a2ar1_ne_" ++ ps ++ " = arith.cmpi ne, %a2ar1_cp_" ++ ps ++ ", %rank : i32");
               kmgpu_l8 ("scf.if %a2ar1_ne_" ++ ps ++ " {");
               kmgpu_l10 ("%a2ar1_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
               kmgpu_l10 ("%a2ar1_boff_" ++ ps ++ " = arith.muli %a2ar1_p64_" ++ ps ++ ", %a2ar1_sb : i64");
               kmgpu_l10 ("%a2ar1_sp_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%a2ar1_boff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
               kmgpu_l10 ("%a2ar1_dp_" ++ ps ++ " = llvm.getelementptr inbounds %out_ptr[%a2ar1_boff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
               ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyDynamicIdx "%a2ar1_sb_idx") "          " ("%a2ar1_sp_" ++ ps) ("%a2ar1_dp_" ++ ps) ("a2ar1_" ++ ps);
               kmgpu_l8 "}"])
          (seq 0 W));
       kmgpu_l6 "}"] in
  (p0, p1).

Definition ckir_ra2a_phases (W nbytes blocks : nat) (dt : ckir_dtype) (reg : ckir_region_op)
    : string * string :=
  let setup := ckir_ra2a_common_setup W nbytes blocks dt reg in
  let '(p0, p1) :=
    match reg with
    | CkRegBlockFp8Dequant => (ckir_ra2a_fp8_p0 W dt, ckir_ra2a_fp8_p1 W dt)
    | _ => ckir_ra2a_elemwise_phases W dt reg
    end in
  (setup ++ p0, p1).

Definition ckir_region_alltoall_stmts (W nbytes blocks : nat)
    (dt : ckir_dtype) (reg : ckir_region_op) : list mlir_stmt :=
  let phases := ckir_ra2a_phases W nbytes blocks dt reg in
  app [MsRawLocal (fst phases)]
      (app (ckir_sync_stmts W blocks false "ra2a1" "%ep1")
           (MsRawLocal (snd phases) :: ckir_sync_stmts W blocks true "ra2a2" "%ep2")).

Definition ckir_region_alltoall_labelled (W nbytes blocks threads : nat)
    (dt : ckir_dtype) (reg : ckir_region_op)
    : mgpu_compile_label * string * string :=
  let K := ckir_alltoall_varlen_bytes W nbytes blocks threads in
  if ckir_ok K && (W <=? 8)%nat && ckir_is_float_dtype dt && ckir_a2a_region_supported reg then
    let w_s := kmgpu_nat W in
    let is_single := Nat.eqb blocks 1 in
    let tail_grid :=
      if is_single then ") kernel"
      else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel" in
    let entry := ckir_region_alltoall_entry dt reg in
    let header :=
      match reg with
      | CkRegBlockFp8Dequant =>
          "gpu.func " ++ entry ++ "(" ++
          "%in_fp8_raw: !llvm.ptr, %in_scale_raw: !llvm.ptr, " ++
          "%stg_ptrs: memref<" ++ w_s ++ "xi64>, " ++
          "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
          "%out_raw: !llvm.ptr, " ++
          "%rank: i32, %epoch_base: i32, %chunk_elems: i64, %block_size: i64" ++
          tail_grid
      | _ =>
          "gpu.func " ++ entry ++ "(" ++
          "%in_raw: !llvm.ptr, " ++
          "%stg_ptrs: memref<" ++ w_s ++ "xi64>, " ++
          "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
          "%out_raw: !llvm.ptr, " ++
          "%rank: i32, %epoch_base: i32, %chunk_elems: i64, %scale: f32, %bias: f32" ++
          tail_grid
      end in
    let stmts := ckir_region_alltoall_stmts W nbytes blocks dt reg in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 7.3 Mode 1 Region-Fused Two-Shot AllReduce ([ckir_region_allreduce_labelled]) *)

Definition ckir_region_allreduce_entry (dt : ckir_dtype) (rop : ckir_reduce_op)
    (pro_reg epi_reg : ckir_region_op) : string :=
  "@kcert_fused_allreduce_" ++ ckir_region_op_tag pro_reg ++ "_" ++
  ckir_region_op_tag epi_reg ++ "_" ++ ckir_dtype_tag dt ++ "_" ++ ckir_rop_tag rop.

Definition ckir_rar_phase0 (W nelems blocks : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (pro_reg epi_reg : ckir_region_op) : string :=
  let max_sh := ckir_max_shard W nelems in
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let w_s := kmgpu_nat W in
  let w2_s := kmgpu_nat (2 * W) in
  let setup :=
    kmgpu_concat
      [kmgpu_l6 ("// kcert.collective = region_allreduce (W=" ++ w_s ++ ", nelems=" ++ kmgpu_nat nelems ++
                 ", dt=" ++ ckir_dtype_tag dt ++ ", op=" ++ ckir_rop_tag rop ++
                 ", pro=" ++ ckir_region_op_tag pro_reg ++ ", epi=" ++ ckir_region_op_tag epi_reg ++ ")");
       ckir_common_prologue W blocks;
       ckir_emit_ptr_to_global "      " "%in_raw" "in";
       ckir_emit_ptr_to_global "      " "%out_raw" "out";
       kmgpu_l6 ("%self_stg_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w2_s ++ "xi64>");
       kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>";
       kmgpu_l6 ("%cMaxSh_i64 = arith.constant " ++ kmgpu_nat max_sh ++ " : i64");
       kmgpu_l6 "%rank_stg_off = arith.muli %rank_i64, %cMaxSh_i64 : i64";
       kmgpu_preload_ptrs_off (2 * W) 0 W "%peer_bufs" "peer_stg";
       kmgpu_preload_ptrs_off (2 * W) W W "%peer_bufs" "peer_out"] in
  let p0 :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let st := ckir_shard_start W nelems p in
         let ln := ckir_shard_len W nelems p in
         if Nat.eqb ln 0 then ""
         else
           let '(pro_code, pro_ssa) :=
             ckir_emit_scalar_region dt pro_reg "          " ("%rar0_v_" ++ ps) "%scale" "%bias" ("rar0_pro_" ++ ps) in
           kmgpu_concat
             [kmgpu_l6 ("%rar0_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
              kmgpu_l6 ("%rar0_ne_" ++ ps ++ " = arith.cmpi ne, %rar0_cp_" ++ ps ++ ", %rank : i32");
              kmgpu_l6 ("scf.if %rar0_ne_" ++ ps ++ " {");
              kmgpu_l8 ("%rar0_st_" ++ ps ++ " = arith.constant " ++ kmgpu_nat st ++ " : i64");
              kmgpu_l8 ("%rar0_ln_" ++ ps ++ " = arith.constant " ++ kmgpu_nat ln ++ " : index");
              kmgpu_l8 ("%rar0_sb_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%rar0_st_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
              kmgpu_l8 ("%rar0_db_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%rank_stg_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
              kmgpu_l8 ("scf.for %rar0_i_" ++ ps ++ " = %gid to %rar0_ln_" ++ ps ++ " step %total_threads {");
              kmgpu_l10 ("%rar0_i64_" ++ ps ++ " = arith.index_cast %rar0_i_" ++ ps ++ " : index to i64");
              kmgpu_l10 ("%rar0_sp_" ++ ps ++ " = llvm.getelementptr inbounds %rar0_sb_" ++ ps ++ "[%rar0_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
              kmgpu_l10 ("%rar0_dp_" ++ ps ++ " = llvm.getelementptr inbounds %rar0_db_" ++ ps ++ "[%rar0_i64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
              kmgpu_l10 ("%rar0_v_" ++ ps ++ " = llvm.load %rar0_sp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
              pro_code;
              kmgpu_l10 ("llvm.store " ++ pro_ssa ++ ", %rar0_dp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
              kmgpu_l8 "}";
              kmgpu_l6 "}"])
       (seq 0 W)) in
  setup ++ p0.

Definition ckir_rar_phase1 (W nelems : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (pro_reg epi_reg : ckir_region_op) : string :=
  let max_sh := ckir_max_shard W nelems in
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  kmgpu_concat
    (map (fun r =>
       let rs := kmgpu_nat r in
       let st := ckir_shard_start W nelems r in
       let ln := ckir_shard_len W nelems r in
       if Nat.eqb ln 0 then ""
       else
         let peers_other := filter (fun p => negb (Nat.eqb p r)) (seq 0 W) in
         let '(pro_self_code, pro_self_ssa) :=
           ckir_emit_scalar_region dt pro_reg "          " ("%rar1_raw_" ++ rs) "%scale" "%bias" ("rar1_pro_" ++ rs) in
         let '(red_code, red_ssa) :=
           (fix go_red (idx : nat) (prev : string) (ps : list nat) : string * string :=
              match ps with
              | [] => ("", prev)
              | p :: rest =>
                  let ps_s := kmgpu_nat p in
                  let nxt := "%rar1_r" ++ rs ++ "_acc_" ++ kmgpu_nat idx in
                  let step_s :=
                    kmgpu_concat
                      [kmgpu_l10 ("%rar1_r" ++ rs ++ "_so_" ++ ps_s ++ " = arith.constant " ++ kmgpu_nat (p * max_sh) ++ " : i64");
                       kmgpu_l10 ("%rar1_r" ++ rs ++ "_si_" ++ ps_s ++ " = arith.addi %rar1_r" ++ rs ++ "_so_" ++ ps_s ++ ", %rar1_r" ++ rs ++ "_i64 : i64");
                       kmgpu_l10 ("%rar1_r" ++ rs ++ "_sp_" ++ ps_s ++ " = llvm.getelementptr inbounds %self_stg_ptr[%rar1_r" ++ rs ++ "_si_" ++ ps_s ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
                       kmgpu_l10 ("%rar1_r" ++ rs ++ "_sv_" ++ ps_s ++ " = llvm.load %rar1_r" ++ rs ++ "_sp_" ++ ps_s ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
                       ckir_emit_scalar_reduce_op dt rop "          " nxt prev ("%rar1_r" ++ rs ++ "_sv_" ++ ps_s) ("rar1_r" ++ rs ++ "_p" ++ ps_s)] in
                  let '(tail_s, final_v) := go_red (idx + 1)%nat nxt rest in
                  (step_s ++ tail_s, final_v)
              end) 0 pro_self_ssa peers_other in
         let '(epi_code, final_ssa) :=
           ckir_emit_scalar_region dt epi_reg "          " red_ssa "%scale" "%bias" ("rar1_epi_" ++ rs) in
         let push_outs :=
           kmgpu_concat
             (map (fun p =>
                let ps_s := kmgpu_nat p in
                kmgpu_l10 ("%rar1_r" ++ rs ++ "_po_" ++ ps_s ++ " = llvm.getelementptr inbounds %peer_out_" ++ ps_s ++ "[%rar1_r" ++ rs ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty) ++
                kmgpu_l10 ("llvm.store " ++ final_ssa ++ ", %rar1_r" ++ rs ++ "_po_" ++ ps_s ++ " {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>"))
              peers_other) in
         kmgpu_concat
           [kmgpu_l6 ("%rar1_cr_" ++ rs ++ " = arith.constant " ++ rs ++ " : i32");
            kmgpu_l6 ("%rar1_eq_" ++ rs ++ " = arith.cmpi eq, %rank, %rar1_cr_" ++ rs ++ " : i32");
            kmgpu_l6 ("scf.if %rar1_eq_" ++ rs ++ " {");
            kmgpu_l8 ("%rar1_st_" ++ rs ++ " = arith.constant " ++ kmgpu_nat st ++ " : i64");
            kmgpu_l8 ("%rar1_ln_" ++ rs ++ " = arith.constant " ++ kmgpu_nat ln ++ " : index");
            kmgpu_l8 ("scf.for %rar1_r" ++ rs ++ "_i = %gid to %rar1_ln_" ++ rs ++ " step %total_threads {");
            kmgpu_l10 ("%rar1_r" ++ rs ++ "_i64 = arith.index_cast %rar1_r" ++ rs ++ "_i : index to i64");
            kmgpu_l10 ("%rar1_r" ++ rs ++ "_gi = arith.addi %rar1_st_" ++ rs ++ ", %rar1_r" ++ rs ++ "_i64 : i64");
            kmgpu_l10 ("%rar1_r" ++ rs ++ "_ip = llvm.getelementptr inbounds %in_ptr[%rar1_r" ++ rs ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l10 ("%rar1_raw_" ++ rs ++ " = llvm.load %rar1_r" ++ rs ++ "_ip {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
            pro_self_code;
            red_code;
            epi_code;
            kmgpu_l10 ("%rar1_r" ++ rs ++ "_op = llvm.getelementptr inbounds %out_ptr[%rar1_r" ++ rs ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
            kmgpu_l10 ("llvm.store " ++ final_ssa ++ ", %rar1_r" ++ rs ++ "_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
            push_outs;
            kmgpu_l8 "}";
            kmgpu_l6 "}"])
     (seq 0 W)).

Definition ckir_region_allreduce_stmts (W nelems blocks : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (pro_reg epi_reg : ckir_region_op)
    : list mlir_stmt :=
  app [MsRawLocal (ckir_rar_phase0 W nelems blocks dt rop pro_reg epi_reg)]
      (app (ckir_sync_stmts W blocks false "rar1" "%ep1")
           (MsRawLocal (ckir_rar_phase1 W nelems dt rop pro_reg epi_reg) ::
            ckir_sync_stmts W blocks true "rar2" "%ep2")).

Definition ckir_region_allreduce_eff_fp16_max (dt : ckir_dtype)
    (pro_reg : ckir_region_op) (fp16_max : Z) : Z :=
  match dt, pro_reg with
  | CkF16, CkRegUnaryAct CkActSquare =>
      if Z.ltb fp16_max 0%Z then (-1)%Z else (fp16_max * fp16_max)%Z
  | _, _ => fp16_max
  end.

Definition ckir_region_allreduce_labelled (W nelems blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max : Z)
    (pro_reg epi_reg : ckir_region_op)
    : mgpu_compile_label * string * string :=
  let eff_fp16_max := ckir_region_allreduce_eff_fp16_max dt pro_reg fp16_max in
  let K := ckir_allreduce W nelems blocks threads dt rop eff_fp16_max in
  let dt_ok :=
    match pro_reg, epi_reg with
    | CkRegIdentity, CkRegIdentity => negb (ckir_is_raw_bytes dt)
    | _, _ => ckir_is_float_dtype dt
    end in
  if ckir_ok K && (W <=? 8)%nat && dt_ok &&
     ckir_ar_pro_supported pro_reg && ckir_ar_epi_supported epi_reg then
    let is_single := Nat.eqb blocks 1 in
    let entry := ckir_region_allreduce_entry dt rop pro_reg epi_reg in
    let header :=
      "gpu.func " ++ entry ++ "(" ++
      "%in_raw: !llvm.ptr, " ++
      "%out_raw: !llvm.ptr, " ++
      "%peer_bufs: memref<" ++ kmgpu_nat (2 * W) ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ kmgpu_nat W ++ "xi64>, " ++
      "%rank: i32, %epoch_base: i32, %scale: f32, %bias: f32" ++
      (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_region_allreduce_stmts W nelems blocks dt rop pro_reg epi_reg in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** ** 8. Mode 2 Non-Cooperative Per-CTA Striped Comm-Stream Collective Emitters

    Zero [SettleGrid], zero cooperative launch, zero [_internal_grid_counter]:
    each CTA [bid in 0..blocks-1] independently owns a disjoint 16B-aligned
    contiguous byte slice of every peer transfer and synchronizes solely on its
    own dedicated 128B-strided signal channels:
    - [ch_push = bid]            ([i32] base offset [bid * 32])
    - [ch_exit = blocks + bid]   ([i32] base offset [(blocks + bid) * 32])
    using ONLY [SaGpuSettle SettleCta] ([gpu.barrier]) and 100%-local [.sys]
    acquire spin-waits ([num_channels = 2 * blocks], [cooperative = false],
    [requires_coresidency = false], plain [cuLaunchKernel]). *)

Definition ckir_async_common_prologue (W blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [ckir_thread_grid_prologue;
     kmgpu_l6 "%c1_i32 = arith.constant 1 : i32";
     kmgpu_l6 "%c2_i32 = arith.constant 2 : i32";
     kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32";
     kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32";
     kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index";
     kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64";
     kmgpu_l6 "%bid_i64 = arith.index_cast %bid : index to i64";
     kmgpu_l6 "%c0_i64 = arith.constant 0 : i64";
     kmgpu_l6 "%c32_i64 = arith.constant 32 : i64";
     kmgpu_l6 ("%cBlocks_i64 = arith.constant " ++ kmgpu_nat blocks ++ " : i64");
     kmgpu_l6 "%ch_push_off = arith.muli %bid_i64, %c32_i64 : i64";
     kmgpu_l6 "%ch_exit_ch = arith.addi %cBlocks_i64, %bid_i64 : i64";
     kmgpu_l6 "%ch_exit_off = arith.muli %ch_exit_ch, %c32_i64 : i64";
     kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>";
     if Nat.eqb W 2 then
       kmgpu_concat
         [kmgpu_l6 "%other_i32 = arith.xori %rank, %c1_i32 : i32";
          kmgpu_l6 "%other_idx = arith.index_cast %other_i32 : i32 to index";
          kmgpu_l6 "%other_sig_raw = memref.load %sig_bufs[%other_idx] : memref<2xi64>";
          kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>"]
     else
       kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr"].

(** Per-CTA independent [.sys] release/acquire barrier using ONLY [SettleCta]
    (ZERO [SettleGrid]) and 100% local spin-waits on 128B-strided channels
    ([W <= 8 < 32] slots per channel). *)
Definition ckir_async_cta_sync_stmts (W : nat) (is_exit : bool)
    (ch_base_ssa tag ep_ssa : string) : list mlir_stmt :=
  if Nat.eqb W 2 then
    let rel_atom :=
      if is_exit then SaExitRelease ("%async_rsig_" ++ tag) ep_ssa
      else SaSysRelease ("%async_rsig_" ++ tag) ep_ssa in
    let acq_atom :=
      if is_exit then SaExitAcquire ("%async_asig_" ++ tag) ep_ssa
      else SaSysAcquire ("%async_asig_" ++ tag) ep_ssa in
    [MsSyncAtom (SaGpuSettle SettleCta);
     MsIf "scf.if %is_tid0"
       [MsRawLocal
          (kmgpu_l8 ("%async_rsig_" ++ tag ++ " = llvm.getelementptr inbounds %other_sig_ptr[" ++ ch_base_ssa ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
        MsSyncAtom rel_atom;
        MsRawLocal
          (kmgpu_l8 ("%async_asig_" ++ tag ++ " = llvm.getelementptr inbounds %self_sig_ptr[" ++ ch_base_ssa ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
        MsSyncAtom acq_atom]
       [];
     MsSyncAtom (SaGpuSettle SettleCta)]
  else
    let peer_rels :=
      List.concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           let rel_atom :=
             if is_exit then SaExitRelease ("%async_rsig_" ++ tag ++ "_" ++ ps) ep_ssa
             else SaSysRelease ("%async_rsig_" ++ tag ++ "_" ++ ps) ep_ssa in
           [MsRawLocal
              (kmgpu_l8 ("%async_rcp_" ++ tag ++ "_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
               kmgpu_l8 ("%async_rne_" ++ tag ++ "_" ++ ps ++ " = arith.cmpi ne, %async_rcp_" ++ tag ++ "_" ++ ps ++ ", %rank : i32"));
            MsIf ("scf.if %async_rne_" ++ tag ++ "_" ++ ps)
              [MsRawLocal
                 (kmgpu_l10 ("%async_roff_" ++ tag ++ "_" ++ ps ++ " = arith.addi " ++ ch_base_ssa ++ ", %rank_i64 : i64") ++
                  kmgpu_l10 ("%async_rsig_" ++ tag ++ "_" ++ ps ++ " = llvm.getelementptr inbounds %sig_ptr_" ++ ps ++ "[%async_roff_" ++ tag ++ "_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
               MsSyncAtom rel_atom]
              []])
         (seq 0 W)) in
    let peer_acqs :=
      List.concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           let acq_atom :=
             if is_exit then SaExitAcquire ("%async_asig_" ++ tag ++ "_" ++ ps) ep_ssa
             else SaSysAcquire ("%async_asig_" ++ tag ++ "_" ++ ps) ep_ssa in
           [MsRawLocal
              (kmgpu_l8 ("%async_acp_" ++ tag ++ "_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
               kmgpu_l8 ("%async_ane_" ++ tag ++ "_" ++ ps ++ " = arith.cmpi ne, %async_acp_" ++ tag ++ "_" ++ ps ++ ", %rank : i32"));
            MsIf ("scf.if %async_ane_" ++ tag ++ "_" ++ ps)
              [MsRawLocal
                 (kmgpu_l10 ("%async_ap64_" ++ tag ++ "_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64") ++
                  kmgpu_l10 ("%async_aoff_" ++ tag ++ "_" ++ ps ++ " = arith.addi " ++ ch_base_ssa ++ ", %async_ap64_" ++ tag ++ "_" ++ ps ++ " : i64") ++
                  kmgpu_l10 ("%async_asig_" ++ tag ++ "_" ++ ps ++ " = llvm.getelementptr inbounds %self_sig_ptr[%async_aoff_" ++ tag ++ "_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
               MsSyncAtom acq_atom]
              []])
         (seq 0 W)) in
    [MsSyncAtom (SaGpuSettle SettleCta);
     MsIf "scf.if %is_tid0" (app peer_rels peer_acqs) [];
     MsSyncAtom (SaGpuSettle SettleCta)].

(** CTA-local strided copy loop ([%tid .. end step %bdim]). *)
Definition ckir_emit_cta_copy_loop (elem_ty align_s indent src_ptr dst_ptr start_ssa end_ssa iv_tag : string)
    : string :=
  let ind2 := indent ++ "  " in
  kmgpu_concat
    [kmgpu_line indent ("scf.for %" ++ iv_tag ++ " = " ++ start_ssa ++ " to " ++ end_ssa ++ " step %bdim {");
     kmgpu_line ind2 ("%" ++ iv_tag ++ "_i64 = arith.index_cast %" ++ iv_tag ++ " : index to i64");
     kmgpu_line ind2 ("%" ++ iv_tag ++ "_sp = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ iv_tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ elem_ty);
     kmgpu_line ind2 ("%" ++ iv_tag ++ "_dp = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ iv_tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ elem_ty);
     kmgpu_line ind2 ("%" ++ iv_tag ++ "_v = llvm.load %" ++ iv_tag ++ "_sp {alignment = " ++ align_s ++ " : i64} : !llvm.ptr<1> -> " ++ elem_ty);
     kmgpu_line ind2 ("llvm.store %" ++ iv_tag ++ "_v, %" ++ iv_tag ++ "_dp {alignment = " ++ align_s ++ " : i64} : " ++ elem_ty ++ ", !llvm.ptr<1>");
     kmgpu_line indent "}"].

(** Partition [[0 .. len_i64)] into [blocks] disjoint 16B-aligned contiguous CTA
    slices and copy ONLY CTA [%bid]'s slice from [src_ptr] to [dst_ptr] using
    CTA-local threads ([%tid] step [%bdim]) with runtime 16B alignment guard. *)
Definition ckir_emit_cta_byte_copy (indent src_ptr dst_ptr len_i64 tag : string) : string :=
  let ind2 := indent ++ "  " in
  let ind4 := indent ++ "    " in
  let ind6 := indent ++ "      " in
  kmgpu_concat
    [kmgpu_line indent ("%" ++ tag ++ "_has = arith.cmpi sgt, " ++ len_i64 ++ ", %c0_i64 : i64");
     kmgpu_line indent ("scf.if %" ++ tag ++ "_has {");
     kmgpu_line ind2 ("%" ++ tag ++ "_c1 = arith.constant 1 : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_c15 = arith.constant 15 : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_c16 = arith.constant 16 : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_bm1 = arith.subi %cBlocks_i64, %" ++ tag ++ "_c1 : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_num = arith.addi " ++ len_i64 ++ ", %" ++ tag ++ "_bm1 : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_raw = arith.divui %" ++ tag ++ "_num, %cBlocks_i64 : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_r15 = arith.addi %" ++ tag ++ "_raw, %" ++ tag ++ "_c15 : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_q16 = arith.divui %" ++ tag ++ "_r15, %" ++ tag ++ "_c16 : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_chunk = arith.muli %" ++ tag ++ "_q16, %" ++ tag ++ "_c16 : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_start = arith.muli %bid_i64, %" ++ tag ++ "_chunk : i64");
     kmgpu_line ind2 ("%" ++ tag ++ "_lt = arith.cmpi ult, %" ++ tag ++ "_start, " ++ len_i64 ++ " : i64");
     kmgpu_line ind2 ("scf.if %" ++ tag ++ "_lt {");
     kmgpu_line ind4 ("%" ++ tag ++ "_end0 = arith.addi %" ++ tag ++ "_start, %" ++ tag ++ "_chunk : i64");
     kmgpu_line ind4 ("%" ++ tag ++ "_end = arith.minui %" ++ tag ++ "_end0, " ++ len_i64 ++ " : i64");
     kmgpu_line ind4 ("%" ++ tag ++ "_slen64 = arith.subi %" ++ tag ++ "_end, %" ++ tag ++ "_start : i64");
     kmgpu_line ind4 ("%" ++ tag ++ "_slen = arith.index_cast %" ++ tag ++ "_slen64 : i64 to index");
     kmgpu_line ind4 ("%" ++ tag ++ "_sp0 = llvm.getelementptr inbounds " ++ src_ptr ++ "[%" ++ tag ++ "_start] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
     kmgpu_line ind4 ("%" ++ tag ++ "_dp0 = llvm.getelementptr inbounds " ++ dst_ptr ++ "[%" ++ tag ++ "_start] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
     kmgpu_line ind4 ("%" ++ tag ++ "_si = llvm.ptrtoint %" ++ tag ++ "_sp0 : !llvm.ptr<1> to i64");
     kmgpu_line ind4 ("%" ++ tag ++ "_di = llvm.ptrtoint %" ++ tag ++ "_dp0 : !llvm.ptr<1> to i64");
     kmgpu_line ind4 ("%" ++ tag ++ "_or = arith.ori %" ++ tag ++ "_si, %" ++ tag ++ "_di : i64");
     kmgpu_line ind4 ("%" ++ tag ++ "_rem = arith.andi %" ++ tag ++ "_or, %" ++ tag ++ "_c15 : i64");
     kmgpu_line ind4 ("%" ++ tag ++ "_a16 = arith.cmpi eq, %" ++ tag ++ "_rem, %c0_i64 : i64");
     kmgpu_line ind4 ("scf.if %" ++ tag ++ "_a16 {");
     kmgpu_line ind6 ("%" ++ tag ++ "_nv = arith.divui %" ++ tag ++ "_slen, %c16_idx : index");
     kmgpu_line ind6 ("%" ++ tag ++ "_t0 = arith.muli %" ++ tag ++ "_nv, %c16_idx : index");
     kmgpu_line ind6 ("%" ++ tag ++ "_ts = arith.addi %" ++ tag ++ "_t0, %tid : index");
     ckir_emit_cta_copy_loop "vector<4xi32>" "16" ind6 ("%" ++ tag ++ "_sp0") ("%" ++ tag ++ "_dp0") "%tid" ("%" ++ tag ++ "_nv") (tag ++ "_vi");
     ckir_emit_cta_copy_loop "i8" "1" ind6 ("%" ++ tag ++ "_sp0") ("%" ++ tag ++ "_dp0") ("%" ++ tag ++ "_ts") ("%" ++ tag ++ "_slen") (tag ++ "_ti");
     kmgpu_line ind4 "} else {";
     ckir_emit_cta_copy_loop "i8" "1" ind6 ("%" ++ tag ++ "_sp0") ("%" ++ tag ++ "_dp0") "%tid" ("%" ++ tag ++ "_slen") (tag ++ "_bi");
     kmgpu_line ind4 "}";
     kmgpu_line ind2 "}";
     kmgpu_line indent "}"].

(** *** 8.1 Non-Cooperative Per-CTA Async P2P Exchange Bytes ([@kcert_async_p2p_exchange_bytes]) *)

Definition ckir_ap2p_phase0 (W max_bytes blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [kmgpu_l6 ("// kcert.collective = async_p2p_exchange_bytes (W=" ++ w_s ++
               ", max_bytes=" ++ kmgpu_nat max_bytes ++ ", blocks=" ++ kmgpu_nat blocks ++ ", non_coop=true)");
     ckir_async_common_prologue W blocks;
     ckir_emit_ptr_to_global "      " "%send_raw" "send";
     ckir_emit_ptr_to_global "      " "%recv_raw" "recv";
     kmgpu_l6 ("%self_stg_raw = memref.load %stg_ptrs[%rank_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>";
     kmgpu_l6 "%c0_i32 = arith.constant 0 : i32";
     kmgpu_l6 ("%cW_i32 = arith.constant " ++ w_s ++ " : i32");
     kmgpu_l6 "%sp_ge0 = arith.cmpi sge, %send_peer, %c0_i32 : i32";
     kmgpu_l6 "%sp_ltW = arith.cmpi slt, %send_peer, %cW_i32 : i32";
     kmgpu_l6 "%sb_gt0 = arith.cmpi sgt, %send_bytes, %c0_i64 : i64";
     kmgpu_l6 "%sp_ok = arith.andi %sp_ge0, %sp_ltW : i1";
     kmgpu_l6 "%do_send = arith.andi %sp_ok, %sb_gt0 : i1";
     kmgpu_l6 "scf.if %do_send {";
     kmgpu_l8 "%sp_is_self = arith.cmpi eq, %send_peer, %rank : i32";
     kmgpu_l8 "scf.if %sp_is_self {";
     kmgpu_l10 "%rp_is_self = arith.cmpi eq, %recv_peer, %rank : i32";
     kmgpu_l10 "%rb_gt0_self = arith.cmpi sgt, %recv_bytes, %c0_i64 : i64";
     kmgpu_l10 "%do_self_copy = arith.andi %rp_is_self, %rb_gt0_self : i1";
     kmgpu_l10 "scf.if %do_self_copy {";
     ckir_emit_cta_byte_copy "            " "%send_ptr" "%recv_ptr" "%send_bytes" "ap2p_self";
     kmgpu_l10 "}";
     kmgpu_l8 "} else {";
     kmgpu_l10 "%sp_idx = arith.index_cast %send_peer : i32 to index";
     kmgpu_l10 ("%ap2p_dst_raw = memref.load %stg_ptrs[%sp_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l10 "%ap2p_dst_ptr = llvm.inttoptr %ap2p_dst_raw : i64 to !llvm.ptr<1>";
     ckir_emit_cta_byte_copy "          " "%send_ptr" "%ap2p_dst_ptr" "%send_bytes" "ap2p_push";
     kmgpu_l8 "}";
     kmgpu_l6 "}"].

Definition ckir_ap2p_phase1 : string :=
  kmgpu_concat
    [kmgpu_l6 "%rp_ge0 = arith.cmpi sge, %recv_peer, %c0_i32 : i32";
     kmgpu_l6 "%rp_ltW = arith.cmpi slt, %recv_peer, %cW_i32 : i32";
     kmgpu_l6 "%rp_ne_self = arith.cmpi ne, %recv_peer, %rank : i32";
     kmgpu_l6 "%rb_gt0 = arith.cmpi sgt, %recv_bytes, %c0_i64 : i64";
     kmgpu_l6 "%recv_ne_stg = arith.cmpi ne, %recv_q, %self_stg_raw : i64";
     kmgpu_l6 "%rp_ok0 = arith.andi %rp_ge0, %rp_ltW : i1";
     kmgpu_l6 "%rp_ok1 = arith.andi %rp_ne_self, %rb_gt0 : i1";
     kmgpu_l6 "%rp_ok01 = arith.andi %rp_ok0, %rp_ok1 : i1";
     kmgpu_l6 "%do_recv = arith.andi %rp_ok01, %recv_ne_stg : i1";
     kmgpu_l6 "scf.if %do_recv {";
     ckir_emit_cta_byte_copy "        " "%self_stg_ptr" "%recv_ptr" "%recv_bytes" "ap2p_pull";
     kmgpu_l6 "}"].

Definition ckir_async_p2p_exchange_bytes_stmts (W max_bytes blocks : nat) : list mlir_stmt :=
  app [MsRawLocal (ckir_ap2p_phase0 W max_bytes blocks)]
      (app (ckir_async_cta_sync_stmts W false "%ch_push_off" "ap2p1" "%ep1")
           (MsRawLocal ckir_ap2p_phase1 :: ckir_async_cta_sync_stmts W true "%ch_exit_off" "ap2p2" "%ep2")).

Definition ckir_async_p2p_exchange_bytes_labelled (W max_bytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_alltoall_varlen_bytes W max_bytes 1 threads in
  if ckir_ok K && (W <=? 8)%nat && (1 <=? blocks)%nat && (blocks <=? 64)%nat then
    let w_s := kmgpu_nat W in
    let header :=
      "gpu.func @kcert_async_p2p_exchange_bytes(" ++
      "%send_raw: !llvm.ptr, " ++
      "%stg_ptrs: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%recv_raw: !llvm.ptr, " ++
      "%rank: i32, %send_peer: i32, %recv_peer: i32, " ++
      "%send_bytes: i64, %recv_bytes: i64, %epoch_base: i32) kernel" in
    let stmts := ckir_async_p2p_exchange_bytes_stmts W max_bytes blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 8.2 Non-Cooperative Per-CTA Async AllGather Bytes ([@kcert_async_allgather_bytes]) *)

Definition ckir_aag_phase0 (W nbytes blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [kmgpu_l6 ("// kcert.collective = async_allgather_bytes (W=" ++ w_s ++
               ", nbytes=" ++ kmgpu_nat nbytes ++ ", blocks=" ++ kmgpu_nat blocks ++ ", non_coop=true)");
     ckir_async_common_prologue W blocks;
     ckir_emit_ptr_to_global "      " "%in_raw" "in";
     ckir_emit_ptr_to_global "      " "%out_raw" "out";
     kmgpu_l6 ("%self_stg_raw = memref.load %stg_ptrs[%rank_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>";
     kmgpu_preload_ptrs W "%stg_ptrs" "peer_stg";
     kmgpu_l6 "%aag_rank_boff = arith.muli %rank_i64, %shard_bytes : i64";
     kmgpu_l6 "%aag_out_self = llvm.getelementptr inbounds %out_ptr[%aag_rank_boff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8";
     ckir_emit_cta_byte_copy "      " "%in_ptr" "%aag_out_self" "%shard_bytes" "aag_self";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_concat
            [kmgpu_l6 ("%aag_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
             kmgpu_l6 ("%aag_ne_" ++ ps ++ " = arith.cmpi ne, %aag_cp_" ++ ps ++ ", %rank : i32");
             kmgpu_l6 ("scf.if %aag_ne_" ++ ps ++ " {");
             kmgpu_l8 ("%aag_dp_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%aag_rank_boff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             ckir_emit_cta_byte_copy "        " "%in_ptr" ("%aag_dp_" ++ ps) "%shard_bytes" ("aag0_" ++ ps);
             kmgpu_l6 "}"])
        (seq 0 W))].

Definition ckir_aag_phase1 (W : nat) : string :=
  kmgpu_concat
    [kmgpu_l6 "%aag_out_ne_stg = arith.cmpi ne, %out_q, %self_stg_raw : i64";
     kmgpu_l6 "scf.if %aag_out_ne_stg {";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_concat
            [kmgpu_l8 ("scf.if %aag_ne_" ++ ps ++ " {");
             kmgpu_l10 ("%aag1_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
             kmgpu_l10 ("%aag1_boff_" ++ ps ++ " = arith.muli %aag1_p64_" ++ ps ++ ", %shard_bytes : i64");
             kmgpu_l10 ("%aag1_sp_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%aag1_boff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             kmgpu_l10 ("%aag1_dp_" ++ ps ++ " = llvm.getelementptr inbounds %out_ptr[%aag1_boff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             ckir_emit_cta_byte_copy "          " ("%aag1_sp_" ++ ps) ("%aag1_dp_" ++ ps) "%shard_bytes" ("aag1_" ++ ps);
             kmgpu_l8 "}"])
        (seq 0 W));
     kmgpu_l6 "}"].

Definition ckir_async_allgather_bytes_stmts (W nbytes blocks : nat) : list mlir_stmt :=
  app [MsRawLocal (ckir_aag_phase0 W nbytes blocks)]
      (app (ckir_async_cta_sync_stmts W false "%ch_push_off" "aag1" "%ep1")
           (MsRawLocal (ckir_aag_phase1 W) :: ckir_async_cta_sync_stmts W true "%ch_exit_off" "aag2" "%ep2")).

Definition ckir_async_allgather_bytes_labelled (W nbytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_alltoall_varlen_bytes W nbytes 1 threads in
  if ckir_ok K && (W <=? 8)%nat && (1 <=? blocks)%nat && (blocks <=? 64)%nat then
    let w_s := kmgpu_nat W in
    let header :=
      "gpu.func @kcert_async_allgather_bytes(" ++
      "%in_raw: !llvm.ptr, " ++
      "%stg_ptrs: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%out_raw: !llvm.ptr, " ++
      "%rank: i32, %epoch_base: i32, %shard_bytes: i64) kernel" in
    let stmts := ckir_async_allgather_bytes_stmts W nbytes blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 8.3 Non-Cooperative Per-CTA Async AllToAll Bytes ([@kcert_async_alltoall_bytes]) *)

Definition ckir_aa2a_phase0 (W nbytes blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [kmgpu_l6 ("// kcert.collective = async_alltoall_bytes (W=" ++ w_s ++
               ", nbytes=" ++ kmgpu_nat nbytes ++ ", blocks=" ++ kmgpu_nat blocks ++ ", non_coop=true)");
     ckir_async_common_prologue W blocks;
     ckir_emit_ptr_to_global "      " "%in_raw" "in";
     ckir_emit_ptr_to_global "      " "%out_raw" "out";
     kmgpu_l6 ("%self_stg_raw = memref.load %stg_ptrs[%rank_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>";
     kmgpu_preload_ptrs W "%stg_ptrs" "peer_stg";
     kmgpu_l6 "%aa2a_rank_boff = arith.muli %rank_i64, %slice_bytes : i64";
     kmgpu_l6 "%aa2a_in_self = llvm.getelementptr inbounds %in_ptr[%aa2a_rank_boff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8";
     kmgpu_l6 "%aa2a_out_self = llvm.getelementptr inbounds %out_ptr[%aa2a_rank_boff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8";
     ckir_emit_cta_byte_copy "      " "%aa2a_in_self" "%aa2a_out_self" "%slice_bytes" "aa2a_self";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_concat
            [kmgpu_l6 ("%aa2a_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
             kmgpu_l6 ("%aa2a_ne_" ++ ps ++ " = arith.cmpi ne, %aa2a_cp_" ++ ps ++ ", %rank : i32");
             kmgpu_l6 ("scf.if %aa2a_ne_" ++ ps ++ " {");
             kmgpu_l8 ("%aa2a_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
             kmgpu_l8 ("%aa2a_soff_" ++ ps ++ " = arith.muli %aa2a_p64_" ++ ps ++ ", %slice_bytes : i64");
             kmgpu_l8 ("%aa2a_sp_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%aa2a_soff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             kmgpu_l8 ("%aa2a_dp_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%aa2a_rank_boff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             ckir_emit_cta_byte_copy "        " ("%aa2a_sp_" ++ ps) ("%aa2a_dp_" ++ ps) "%slice_bytes" ("aa2a0_" ++ ps);
             kmgpu_l6 "}"])
        (seq 0 W))].

Definition ckir_aa2a_phase1 (W : nat) : string :=
  kmgpu_concat
    [kmgpu_l6 "%aa2a_out_ne_stg = arith.cmpi ne, %out_q, %self_stg_raw : i64";
     kmgpu_l6 "scf.if %aa2a_out_ne_stg {";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_concat
            [kmgpu_l8 ("scf.if %aa2a_ne_" ++ ps ++ " {");
             kmgpu_l10 ("%aa2a1_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
             kmgpu_l10 ("%aa2a1_boff_" ++ ps ++ " = arith.muli %aa2a1_p64_" ++ ps ++ ", %slice_bytes : i64");
             kmgpu_l10 ("%aa2a1_sp_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%aa2a1_boff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             kmgpu_l10 ("%aa2a1_dp_" ++ ps ++ " = llvm.getelementptr inbounds %out_ptr[%aa2a1_boff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             ckir_emit_cta_byte_copy "          " ("%aa2a1_sp_" ++ ps) ("%aa2a1_dp_" ++ ps) "%slice_bytes" ("aa2a1_" ++ ps);
             kmgpu_l8 "}"])
        (seq 0 W));
     kmgpu_l6 "}"].

Definition ckir_async_alltoall_bytes_stmts (W nbytes blocks : nat) : list mlir_stmt :=
  app [MsRawLocal (ckir_aa2a_phase0 W nbytes blocks)]
      (app (ckir_async_cta_sync_stmts W false "%ch_push_off" "aa2a1" "%ep1")
           (MsRawLocal (ckir_aa2a_phase1 W) :: ckir_async_cta_sync_stmts W true "%ch_exit_off" "aa2a2" "%ep2")).

Definition ckir_async_alltoall_bytes_labelled (W nbytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_alltoall_varlen_bytes W nbytes 1 threads in
  if ckir_ok K && (W <=? 8)%nat && (1 <=? blocks)%nat && (blocks <=? 64)%nat then
    let w_s := kmgpu_nat W in
    let header :=
      "gpu.func @kcert_async_alltoall_bytes(" ++
      "%in_raw: !llvm.ptr, " ++
      "%stg_ptrs: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%out_raw: !llvm.ptr, " ++
      "%rank: i32, %epoch_base: i32, %slice_bytes: i64) kernel" in
    let stmts := ckir_async_alltoall_bytes_stmts W nbytes blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 8.4 Hopper [sm_90a] NVSwitch Hardware [multimem] AllReduce ([@kcert_multimem_allreduce_<dt>], [P_M3]) *)

Definition ckir_multimem_allreduce_stmts (W nelems blocks : nat) (dt : ckir_dtype)
    : list mlir_stmt :=
  let eb := ckir_elem_bytes dt in
  let total_bytes := (nelems * eb)%nat in
  let w_s := kmgpu_nat W in
  let setup :=
    kmgpu_concat
      [kmgpu_l6 ("// kcert.collective = multimem_allreduce (W=" ++ w_s ++ ", nelems=" ++ kmgpu_nat nelems ++
                 ", dt=" ++ ckir_dtype_tag dt ++ ", arch=sm_90a)");
       ckir_common_prologue W blocks;
       ckir_emit_ptr_to_global "      " "%in_raw" "in";
       ckir_emit_ptr_to_global "      " "%out_raw" "out";
       ckir_emit_ptr_to_global "      " "%local_uc_ptr_raw" "local_uc";
       ckir_emit_ptr_to_global "      " "%mc_va_ptr_raw" "mc_va";
       ckir_emit_byte_copy "!llvm.ptr<1>" (CkCopyStatic total_bytes) "      " "%in_ptr" "%local_uc_ptr" "mm0"] in
  let emit_f32_scalar (ind start_s end_s tag : string) : string :=
    let ind2 := ind ++ "  " in
    kmgpu_concat
      [kmgpu_line ind ("scf.for %" ++ tag ++ "_i = " ++ start_s ++ " to " ++ end_s ++ " step %total_threads {");
       kmgpu_line ind2 ("%" ++ tag ++ "_i64 = arith.index_cast %" ++ tag ++ "_i : index to i64");
       kmgpu_line ind2 ("%" ++ tag ++ "_mp = llvm.getelementptr inbounds %mc_va_ptr[%" ++ tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, f32");
       kmgpu_line ind2 ("%" ++ tag ++ "_v = llvm.inline_asm has_side_effects ""multimem.ld_reduce.relaxed.sys.global.add.f32 $0, [$1];"", ""=f,l"" %" ++ tag ++ "_mp : (!llvm.ptr<1>) -> f32");
       kmgpu_line ind2 ("%" ++ tag ++ "_op = llvm.getelementptr inbounds %out_ptr[%" ++ tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, f32");
       kmgpu_line ind2 ("llvm.store %" ++ tag ++ "_v, %" ++ tag ++ "_op {alignment = 4 : i64} : f32, !llvm.ptr<1>");
       kmgpu_line ind "}"] in
  let emit_packed16_pair (ptx_ty ind start_s end_s tag : string) : string :=
    let ind2 := ind ++ "  " in
    kmgpu_concat
      [kmgpu_line ind ("%" ++ tag ++ "_c16_i32 = arith.constant 16 : i32");
       kmgpu_line ind ("%" ++ tag ++ "_c1_i64 = arith.constant 1 : i64");
       kmgpu_line ind ("scf.for %" ++ tag ++ "_i = " ++ start_s ++ " to " ++ end_s ++ " step %total_threads {");
       kmgpu_line ind2 ("%" ++ tag ++ "_i64 = arith.index_cast %" ++ tag ++ "_i : index to i64");
       kmgpu_line ind2 ("%" ++ tag ++ "_mp = llvm.getelementptr inbounds %mc_va_ptr[%" ++ tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
       kmgpu_line ind2 ("%" ++ tag ++ "_v = llvm.inline_asm has_side_effects ""multimem.ld_reduce.relaxed.sys.global.add." ++ ptx_ty ++ " $0, [$1];"", ""=r,l"" %" ++ tag ++ "_mp : (!llvm.ptr<1>) -> i32");
       kmgpu_line ind2 ("%" ++ tag ++ "_lo = arith.trunci %" ++ tag ++ "_v : i32 to i16");
       kmgpu_line ind2 ("%" ++ tag ++ "_hi32 = arith.shrui %" ++ tag ++ "_v, %" ++ tag ++ "_c16_i32 : i32");
       kmgpu_line ind2 ("%" ++ tag ++ "_hi = arith.trunci %" ++ tag ++ "_hi32 : i32 to i16");
       kmgpu_line ind2 ("%" ++ tag ++ "_idx0 = arith.shli %" ++ tag ++ "_i64, %" ++ tag ++ "_c1_i64 : i64");
       kmgpu_line ind2 ("%" ++ tag ++ "_idx1 = arith.ori %" ++ tag ++ "_idx0, %" ++ tag ++ "_c1_i64 : i64");
       kmgpu_line ind2 ("%" ++ tag ++ "_op0 = llvm.getelementptr inbounds %out_ptr[%" ++ tag ++ "_idx0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i16");
       kmgpu_line ind2 ("%" ++ tag ++ "_op1 = llvm.getelementptr inbounds %out_ptr[%" ++ tag ++ "_idx1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i16");
       kmgpu_line ind2 ("llvm.store %" ++ tag ++ "_lo, %" ++ tag ++ "_op0 {alignment = 2 : i64} : i16, !llvm.ptr<1>");
       kmgpu_line ind2 ("llvm.store %" ++ tag ++ "_hi, %" ++ tag ++ "_op1 {alignment = 2 : i64} : i16, !llvm.ptr<1>");
       kmgpu_line ind "}"] in
  let phase1 :=
    if Nat.eqb nelems 0 then ""
    else
      match dt with
      | CkF32 =>
          let n_v4 := (nelems / 4)%nat in
          let tail0 := (n_v4 * 4)%nat in
          if Nat.eqb n_v4 0 then
            kmgpu_l6 ("%mm1_cN = arith.constant " ++ kmgpu_nat nelems ++ " : index") ++
            emit_f32_scalar "      " "%gid" "%mm1_cN" "mm1s"
          else
            kmgpu_concat
              [kmgpu_l6 "%mm1_c15_i64 = arith.constant 15 : i64";
               kmgpu_l6 "%mm1_c0_i64 = arith.constant 0 : i64";
               kmgpu_l6 "%mm1_or = arith.ori %mc_va_q, %out_q : i64";
               kmgpu_l6 "%mm1_rem = arith.andi %mm1_or, %mm1_c15_i64 : i64";
               kmgpu_l6 "%mm1_a16 = arith.cmpi eq, %mm1_rem, %mm1_c0_i64 : i64";
               kmgpu_l6 "scf.if %mm1_a16 {";
               kmgpu_l8 "%mm1_c0_i32 = arith.constant 0 : i32";
               kmgpu_l8 "%mm1_c1_i32 = arith.constant 1 : i32";
               kmgpu_l8 "%mm1_c2_i32 = arith.constant 2 : i32";
               kmgpu_l8 "%mm1_c3_i32 = arith.constant 3 : i32";
               kmgpu_l8 ("%mm1_cNv4 = arith.constant " ++ kmgpu_nat n_v4 ++ " : index");
               kmgpu_l8 "scf.for %mm1_vi = %gid to %mm1_cNv4 step %total_threads {";
               kmgpu_l10 "%mm1_vi64 = arith.index_cast %mm1_vi : index to i64";
               kmgpu_l10 "%mm1_mp = llvm.getelementptr inbounds %mc_va_ptr[%mm1_vi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>";
               kmgpu_l10 "%mm1_st = llvm.inline_asm has_side_effects ""multimem.ld_reduce.relaxed.sys.global.add.v4.f32 {$0, $1, $2, $3}, [$4];"", ""=f,=f,=f,=f,l"" %mm1_mp : (!llvm.ptr<1>) -> !llvm.struct<(f32, f32, f32, f32)>";
               kmgpu_l10 "%mm1_e0 = llvm.extractvalue %mm1_st[0] : !llvm.struct<(f32, f32, f32, f32)>";
               kmgpu_l10 "%mm1_e1 = llvm.extractvalue %mm1_st[1] : !llvm.struct<(f32, f32, f32, f32)>";
               kmgpu_l10 "%mm1_e2 = llvm.extractvalue %mm1_st[2] : !llvm.struct<(f32, f32, f32, f32)>";
               kmgpu_l10 "%mm1_e3 = llvm.extractvalue %mm1_st[3] : !llvm.struct<(f32, f32, f32, f32)>";
               kmgpu_l10 "%mm1_vu = llvm.mlir.poison : vector<4xf32>";
               kmgpu_l10 "%mm1_v0 = llvm.insertelement %mm1_e0, %mm1_vu[%mm1_c0_i32 : i32] : vector<4xf32>";
               kmgpu_l10 "%mm1_v1 = llvm.insertelement %mm1_e1, %mm1_v0[%mm1_c1_i32 : i32] : vector<4xf32>";
               kmgpu_l10 "%mm1_v2 = llvm.insertelement %mm1_e2, %mm1_v1[%mm1_c2_i32 : i32] : vector<4xf32>";
               kmgpu_l10 "%mm1_v3 = llvm.insertelement %mm1_e3, %mm1_v2[%mm1_c3_i32 : i32] : vector<4xf32>";
               kmgpu_l10 "%mm1_op = llvm.getelementptr inbounds %out_ptr[%mm1_vi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>";
               kmgpu_l10 "llvm.store %mm1_v3, %mm1_op {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>";
               kmgpu_l8 "}";
               (if Nat.eqb tail0 nelems then ""
                else
                  kmgpu_l8 ("%mm1_t0 = arith.constant " ++ kmgpu_nat tail0 ++ " : index") ++
                  kmgpu_l8 "%mm1_ts = arith.addi %mm1_t0, %gid : index" ++
                  kmgpu_l8 ("%mm1_tn = arith.constant " ++ kmgpu_nat nelems ++ " : index") ++
                  emit_f32_scalar "        " "%mm1_ts" "%mm1_tn" "mm1t");
               kmgpu_l6 "} else {";
               kmgpu_l8 ("%mm1_cNf = arith.constant " ++ kmgpu_nat nelems ++ " : index");
               emit_f32_scalar "        " "%gid" "%mm1_cNf" "mm1u";
               kmgpu_l6 "}"]
      | CkBF16 | CkF16 =>
          let ptx_ty := match dt with CkBF16 => "bf16x2" | _ => "f16x2" end in
          let npairs := (nelems / 2)%nat in
          let n_v4 := (npairs / 4)%nat in
          let tail0 := (n_v4 * 4)%nat in
          if Nat.eqb n_v4 0 then
            kmgpu_l6 ("%mm1_cNp = arith.constant " ++ kmgpu_nat npairs ++ " : index") ++
            emit_packed16_pair ptx_ty "      " "%gid" "%mm1_cNp" "mm1p"
          else
            kmgpu_concat
              [kmgpu_l6 "%mm1_c15_i64 = arith.constant 15 : i64";
               kmgpu_l6 "%mm1_c0_i64 = arith.constant 0 : i64";
               kmgpu_l6 "%mm1_or = arith.ori %mc_va_q, %out_q : i64";
               kmgpu_l6 "%mm1_rem = arith.andi %mm1_or, %mm1_c15_i64 : i64";
               kmgpu_l6 "%mm1_a16 = arith.cmpi eq, %mm1_rem, %mm1_c0_i64 : i64";
               kmgpu_l6 "scf.if %mm1_a16 {";
               kmgpu_l8 "%mm1_c0_i32 = arith.constant 0 : i32";
               kmgpu_l8 "%mm1_c1_i32 = arith.constant 1 : i32";
               kmgpu_l8 "%mm1_c2_i32 = arith.constant 2 : i32";
               kmgpu_l8 "%mm1_c3_i32 = arith.constant 3 : i32";
               kmgpu_l8 ("%mm1_cNv4 = arith.constant " ++ kmgpu_nat n_v4 ++ " : index");
               kmgpu_l8 "scf.for %mm1_vi = %gid to %mm1_cNv4 step %total_threads {";
               kmgpu_l10 "%mm1_vi64 = arith.index_cast %mm1_vi : index to i64";
               kmgpu_l10 "%mm1_mp = llvm.getelementptr inbounds %mc_va_ptr[%mm1_vi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>";
               kmgpu_l10 ("%mm1_st = llvm.inline_asm has_side_effects ""multimem.ld_reduce.relaxed.sys.global.add.v4." ++ ptx_ty ++ " {$0, $1, $2, $3}, [$4];"", ""=r,=r,=r,=r,l"" %mm1_mp : (!llvm.ptr<1>) -> !llvm.struct<(i32, i32, i32, i32)>");
               kmgpu_l10 "%mm1_e0 = llvm.extractvalue %mm1_st[0] : !llvm.struct<(i32, i32, i32, i32)>";
               kmgpu_l10 "%mm1_e1 = llvm.extractvalue %mm1_st[1] : !llvm.struct<(i32, i32, i32, i32)>";
               kmgpu_l10 "%mm1_e2 = llvm.extractvalue %mm1_st[2] : !llvm.struct<(i32, i32, i32, i32)>";
               kmgpu_l10 "%mm1_e3 = llvm.extractvalue %mm1_st[3] : !llvm.struct<(i32, i32, i32, i32)>";
               kmgpu_l10 "%mm1_vu = llvm.mlir.poison : vector<4xi32>";
               kmgpu_l10 "%mm1_v0 = llvm.insertelement %mm1_e0, %mm1_vu[%mm1_c0_i32 : i32] : vector<4xi32>";
               kmgpu_l10 "%mm1_v1 = llvm.insertelement %mm1_e1, %mm1_v0[%mm1_c1_i32 : i32] : vector<4xi32>";
               kmgpu_l10 "%mm1_v2 = llvm.insertelement %mm1_e2, %mm1_v1[%mm1_c2_i32 : i32] : vector<4xi32>";
               kmgpu_l10 "%mm1_v3 = llvm.insertelement %mm1_e3, %mm1_v2[%mm1_c3_i32 : i32] : vector<4xi32>";
               kmgpu_l10 "%mm1_op = llvm.getelementptr inbounds %out_ptr[%mm1_vi64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>";
               kmgpu_l10 "llvm.store %mm1_v3, %mm1_op {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>";
               kmgpu_l8 "}";
               (if Nat.eqb tail0 npairs then ""
                else
                  kmgpu_l8 ("%mm1_t0 = arith.constant " ++ kmgpu_nat tail0 ++ " : index") ++
                  kmgpu_l8 "%mm1_ts = arith.addi %mm1_t0, %gid : index" ++
                  kmgpu_l8 ("%mm1_tn = arith.constant " ++ kmgpu_nat npairs ++ " : index") ++
                  emit_packed16_pair ptx_ty "        " "%mm1_ts" "%mm1_tn" "mm1t");
               kmgpu_l6 "} else {";
               kmgpu_l8 ("%mm1_cNpf = arith.constant " ++ kmgpu_nat npairs ++ " : index");
               emit_packed16_pair ptx_ty "        " "%gid" "%mm1_cNpf" "mm1u";
               kmgpu_l6 "}"]
      | _ => ""
      end in
  app [MsRawLocal setup]
      (app (ckir_sync_stmts W blocks false "mm1" "%ep1")
           (MsRawLocal phase1 :: ckir_sync_stmts W blocks true "mm2" "%ep2")).

Definition ckir_multimem_allreduce_labelled (W nelems blocks threads : nat)
    (dt : ckir_dtype) (fp16_max : Z)
    : mgpu_compile_label * string * string :=
  let K := ckir_allreduce W nelems blocks threads dt CkSum fp16_max in
  let pair_ok :=
    match dt with
    | CkF32 => true
    | CkBF16 | CkF16 => (nelems mod 2 =? 0)%nat
    | _ => false
    end in
  if ckir_ok K && (W <=? 8)%nat && ckir_is_float_dtype dt && pair_ok then
    let w_s := kmgpu_nat W in
    let is_single := Nat.eqb blocks 1 in
    let entry := "@kcert_multimem_allreduce_" ++ ckir_dtype_tag dt in
    let header :=
      "gpu.func " ++ entry ++ "(" ++
      "%in_raw: !llvm.ptr, " ++
      "%out_raw: !llvm.ptr, " ++
      "%local_uc_ptr_raw: !llvm.ptr, " ++
      "%mc_va_ptr_raw: !llvm.ptr, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%rank: i32, %epoch_base: i32" ++
      (if is_single then ") kernel"
       else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel") in
    let stmts := ckir_multimem_allreduce_stmts W nelems blocks dt in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** *** 8.5 CUDA-Graph Per-CTA Device-Epoch Collective Emitters ([DeviceEpochGraphReuse] Option A)

    Non-cooperative per-CTA striped ([SettleCta] ONLY, ZERO [SettleGrid],
    ZERO [%kgrid_counter], [num_channels = 2 * blocks]):
    each CTA [bid] loads its own monotonic [%ep_base = dev_epochs[bid]], selects
    active bank [(%ep_base / 2) & 1] between [%stg_b0] and [%stg_b1], runs
    Phase 0 -> Sync 1 ([%ep1]) -> Phase 1 -> Sync 2 ([%ep2]), and AFTER Sync 2's
    closing [gpu.barrier] stores [%ep2] back into [dev_epochs[bid]] on [tid == 0].
    Since Sync 1 begins with [gpu.barrier], every thread in CTA [bid] has already
    read [dev_epochs[bid]] before [tid == 0] updates it after Sync 2. *)

Definition ckir_graph_common_prologue (W blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [ckir_thread_grid_prologue;
     kmgpu_l6 "%c0_i32 = arith.constant 0 : i32";
     kmgpu_l6 "%c1_i32 = arith.constant 1 : i32";
     kmgpu_l6 "%c2_i32 = arith.constant 2 : i32";
     kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index";
     kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64";
     kmgpu_l6 "%bid_i64 = arith.index_cast %bid : index to i64";
     kmgpu_l6 "%c0_i64 = arith.constant 0 : i64";
     kmgpu_l6 "%c32_i64 = arith.constant 32 : i64";
     kmgpu_l6 ("%cBlocks_i64 = arith.constant " ++ kmgpu_nat blocks ++ " : i64");
     kmgpu_l6 "%ch_push_off = arith.muli %bid_i64, %c32_i64 : i64";
     kmgpu_l6 "%ch_exit_ch = arith.addi %cBlocks_i64, %bid_i64 : i64";
     kmgpu_l6 "%ch_exit_off = arith.muli %ch_exit_ch, %c32_i64 : i64";
     kmgpu_l6 "%dev_ep_q = llvm.ptrtoint %dev_epochs_raw : !llvm.ptr to i64";
     kmgpu_l6 "%dev_ep_base = llvm.inttoptr %dev_ep_q : i64 to !llvm.ptr<1>";
     kmgpu_l6 "%my_epoch_ptr = llvm.getelementptr inbounds %dev_ep_base[%bid_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32";
     kmgpu_l6 "%ep_base = llvm.load %my_epoch_ptr {alignment = 4 : i64} : !llvm.ptr<1> -> i32";
     kmgpu_l6 "%ep1 = arith.addi %ep_base, %c1_i32 : i32";
     kmgpu_l6 "%ep2 = arith.addi %ep_base, %c2_i32 : i32";
     kmgpu_l6 "%ep_half = arith.divui %ep_base, %c2_i32 : i32";
     kmgpu_l6 "%bank_i32 = arith.andi %ep_half, %c1_i32 : i32";
     kmgpu_l6 "%is_bank1 = arith.cmpi ne, %bank_i32, %c0_i32 : i32";
     kmgpu_l6 ("%self_b0_raw = memref.load %stg_b0[%rank_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l6 ("%self_b1_raw = memref.load %stg_b1[%rank_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l6 "%self_stg_raw = arith.select %is_bank1, %self_b1_raw, %self_b0_raw : i64";
     kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>";
     kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>";
     if Nat.eqb W 2 then
       kmgpu_concat
         [kmgpu_l6 "%other_i32 = arith.xori %rank, %c1_i32 : i32";
          kmgpu_l6 "%other_idx = arith.index_cast %other_i32 : i32 to index";
          kmgpu_l6 "%other_sig_raw = memref.load %sig_bufs[%other_idx] : memref<2xi64>";
          kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>"]
     else
       kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr"].

Definition ckir_graph_preload_peer_stg (W : nat) : string :=
  let w_s := kmgpu_nat W in
  kmgpu_concat
    (map (fun p =>
       let ps := kmgpu_nat p in
       kmgpu_concat
         [kmgpu_l6 ("%gb_idx_" ++ ps ++ " = arith.constant " ++ ps ++ " : index");
          kmgpu_l6 ("%gb0_" ++ ps ++ " = memref.load %stg_b0[%gb_idx_" ++ ps ++ "] : memref<" ++ w_s ++ "xi64>");
          kmgpu_l6 ("%gb1_" ++ ps ++ " = memref.load %stg_b1[%gb_idx_" ++ ps ++ "] : memref<" ++ w_s ++ "xi64>");
          kmgpu_l6 ("%peer_stg_raw_" ++ ps ++ " = arith.select %is_bank1, %gb1_" ++ ps ++ ", %gb0_" ++ ps ++ " : i64");
          kmgpu_l6 ("%peer_stg_" ++ ps ++ " = llvm.inttoptr %peer_stg_raw_" ++ ps ++ " : i64 to !llvm.ptr<1>")])
     (seq 0 W)).

Definition ckir_graph_store_epoch : string :=
  kmgpu_concat
    [kmgpu_l6 "scf.if %is_tid0 {";
     kmgpu_l8 "llvm.store %ep2, %my_epoch_ptr {alignment = 4 : i64} : i32, !llvm.ptr<1>";
     kmgpu_l6 "}"].

(** Copy an already-partitioned CTA byte slice [[0 .. slen64_ssa)] from [src_ptr]
    to [dst_ptr] using CTA-local threads ([%tid] step [%bdim]) with runtime 16B
    alignment guard. *)
Definition ckir_emit_cta_slice_copy (indent src_ptr dst_ptr slen64_ssa tag : string) : string :=
  let ind2 := indent ++ "  " in
  kmgpu_concat
    [kmgpu_line indent ("%" ++ tag ++ "_c15 = arith.constant 15 : i64");
     kmgpu_line indent ("%" ++ tag ++ "_slen = arith.index_cast " ++ slen64_ssa ++ " : i64 to index");
     kmgpu_line indent ("%" ++ tag ++ "_si = llvm.ptrtoint " ++ src_ptr ++ " : !llvm.ptr<1> to i64");
     kmgpu_line indent ("%" ++ tag ++ "_di = llvm.ptrtoint " ++ dst_ptr ++ " : !llvm.ptr<1> to i64");
     kmgpu_line indent ("%" ++ tag ++ "_or = arith.ori %" ++ tag ++ "_si, %" ++ tag ++ "_di : i64");
     kmgpu_line indent ("%" ++ tag ++ "_rem = arith.andi %" ++ tag ++ "_or, %" ++ tag ++ "_c15 : i64");
     kmgpu_line indent ("%" ++ tag ++ "_a16 = arith.cmpi eq, %" ++ tag ++ "_rem, %c0_i64 : i64");
     kmgpu_line indent ("scf.if %" ++ tag ++ "_a16 {");
     kmgpu_line ind2 ("%" ++ tag ++ "_nv = arith.divui %" ++ tag ++ "_slen, %c16_idx : index");
     kmgpu_line ind2 ("%" ++ tag ++ "_t0 = arith.muli %" ++ tag ++ "_nv, %c16_idx : index");
     kmgpu_line ind2 ("%" ++ tag ++ "_ts = arith.addi %" ++ tag ++ "_t0, %tid : index");
     ckir_emit_cta_copy_loop "vector<4xi32>" "16" ind2 src_ptr dst_ptr "%tid" ("%" ++ tag ++ "_nv") (tag ++ "_vi");
     ckir_emit_cta_copy_loop "i8" "1" ind2 src_ptr dst_ptr ("%" ++ tag ++ "_ts") ("%" ++ tag ++ "_slen") (tag ++ "_ti");
     kmgpu_line indent "} else {";
     ckir_emit_cta_copy_loop "i8" "1" ind2 src_ptr dst_ptr "%tid" ("%" ++ tag ++ "_slen") (tag ++ "_bi");
     kmgpu_line indent "}"].

(** **** 8.5.1 CUDA-Graph Device-Epoch AllGather Bytes ([@kcert_graph_allgather_bytes]) *)

Definition ckir_gag_phase0 (W nbytes blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [kmgpu_l6 ("// kcert.collective = graph_allgather_bytes (W=" ++ w_s ++
               ", nbytes=" ++ kmgpu_nat nbytes ++ ", blocks=" ++ kmgpu_nat blocks ++ ", device_epoch=true)");
     ckir_graph_common_prologue W blocks;
     ckir_emit_ptr_to_global "      " "%in_raw" "in";
     ckir_emit_ptr_to_global "      " "%out_raw" "out";
     ckir_graph_preload_peer_stg W;
     kmgpu_l6 "%aag_rank_boff = arith.muli %rank_i64, %shard_bytes : i64";
     kmgpu_l6 "%aag_out_self = llvm.getelementptr inbounds %out_ptr[%aag_rank_boff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8";
     ckir_emit_cta_byte_copy "      " "%in_ptr" "%aag_out_self" "%shard_bytes" "gag_self";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_concat
            [kmgpu_l6 ("%aag_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32");
             kmgpu_l6 ("%aag_ne_" ++ ps ++ " = arith.cmpi ne, %aag_cp_" ++ ps ++ ", %rank : i32");
             kmgpu_l6 ("scf.if %aag_ne_" ++ ps ++ " {");
             kmgpu_l8 ("%aag_dp_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%aag_rank_boff] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             ckir_emit_cta_byte_copy "        " "%in_ptr" ("%aag_dp_" ++ ps) "%shard_bytes" ("gag0_" ++ ps);
             kmgpu_l6 "}"])
        (seq 0 W))].

Definition ckir_graph_allgather_bytes_stmts (W nbytes blocks : nat) : list mlir_stmt :=
  app [MsRawLocal (ckir_gag_phase0 W nbytes blocks)]
      (app (ckir_async_cta_sync_stmts W false "%ch_push_off" "gag1" "%ep1")
           (app (MsRawLocal (ckir_aag_phase1 W) :: ckir_async_cta_sync_stmts W true "%ch_exit_off" "gag2" "%ep2")
                [MsRawLocal ckir_graph_store_epoch])).

Definition ckir_graph_allgather_bytes_labelled (W nbytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_alltoall_varlen_bytes W nbytes 1 threads in
  if ckir_ok K && (W <=? 8)%nat && (1 <=? blocks)%nat && (blocks <=? 64)%nat then
    let w_s := kmgpu_nat W in
    let header :=
      "gpu.func @kcert_graph_allgather_bytes(" ++
      "%in_raw: !llvm.ptr, " ++
      "%stg_b0: memref<" ++ w_s ++ "xi64>, " ++
      "%stg_b1: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%out_raw: !llvm.ptr, " ++
      "%dev_epochs_raw: !llvm.ptr, " ++
      "%rank: i32, %shard_bytes: i64) kernel" in
    let stmts := ckir_graph_allgather_bytes_stmts W nbytes blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** **** 8.5.2 CUDA-Graph Device-Epoch P2P Exchange Bytes ([@kcert_graph_p2p_exchange_bytes]) *)

Definition ckir_gp2p_phase0 (W max_bytes blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [kmgpu_l6 ("// kcert.collective = graph_p2p_exchange_bytes (W=" ++ w_s ++
               ", max_bytes=" ++ kmgpu_nat max_bytes ++ ", blocks=" ++ kmgpu_nat blocks ++ ", device_epoch=true)");
     ckir_graph_common_prologue W blocks;
     ckir_emit_ptr_to_global "      " "%send_raw" "send";
     ckir_emit_ptr_to_global "      " "%recv_raw" "recv";
     kmgpu_l6 ("%cW_i32 = arith.constant " ++ w_s ++ " : i32");
     kmgpu_l6 "%sp_ge0 = arith.cmpi sge, %send_peer, %c0_i32 : i32";
     kmgpu_l6 "%sp_ltW = arith.cmpi slt, %send_peer, %cW_i32 : i32";
     kmgpu_l6 "%sb_gt0 = arith.cmpi sgt, %send_bytes, %c0_i64 : i64";
     kmgpu_l6 "%sp_ok = arith.andi %sp_ge0, %sp_ltW : i1";
     kmgpu_l6 "%do_send = arith.andi %sp_ok, %sb_gt0 : i1";
     kmgpu_l6 "scf.if %do_send {";
     kmgpu_l8 "%sp_is_self = arith.cmpi eq, %send_peer, %rank : i32";
     kmgpu_l8 "scf.if %sp_is_self {";
     kmgpu_l10 "%rp_is_self = arith.cmpi eq, %recv_peer, %rank : i32";
     kmgpu_l10 "%rb_gt0_self = arith.cmpi sgt, %recv_bytes, %c0_i64 : i64";
     kmgpu_l10 "%do_self_copy = arith.andi %rp_is_self, %rb_gt0_self : i1";
     kmgpu_l10 "scf.if %do_self_copy {";
     ckir_emit_cta_byte_copy "            " "%send_ptr" "%recv_ptr" "%send_bytes" "gp2p_self";
     kmgpu_l10 "}";
     kmgpu_l8 "} else {";
     kmgpu_l10 "%sp_idx = arith.index_cast %send_peer : i32 to index";
     kmgpu_l10 ("%gp2p_b0 = memref.load %stg_b0[%sp_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l10 ("%gp2p_b1 = memref.load %stg_b1[%sp_idx] : memref<" ++ w_s ++ "xi64>");
     kmgpu_l10 "%gp2p_dst_raw = arith.select %is_bank1, %gp2p_b1, %gp2p_b0 : i64";
     kmgpu_l10 "%gp2p_dst_ptr = llvm.inttoptr %gp2p_dst_raw : i64 to !llvm.ptr<1>";
     ckir_emit_cta_byte_copy "          " "%send_ptr" "%gp2p_dst_ptr" "%send_bytes" "gp2p_push";
     kmgpu_l8 "}";
     kmgpu_l6 "}"].

Definition ckir_graph_p2p_exchange_bytes_stmts (W max_bytes blocks : nat) : list mlir_stmt :=
  app [MsRawLocal (ckir_gp2p_phase0 W max_bytes blocks)]
      (app (ckir_async_cta_sync_stmts W false "%ch_push_off" "gp2p1" "%ep1")
           (app (MsRawLocal ckir_ap2p_phase1 :: ckir_async_cta_sync_stmts W true "%ch_exit_off" "gp2p2" "%ep2")
                [MsRawLocal ckir_graph_store_epoch])).

Definition ckir_graph_p2p_exchange_bytes_labelled (W max_bytes blocks threads : nat)
    : mgpu_compile_label * string * string :=
  let K := ckir_alltoall_varlen_bytes W max_bytes 1 threads in
  if ckir_ok K && (W <=? 8)%nat && (1 <=? blocks)%nat && (blocks <=? 64)%nat then
    let w_s := kmgpu_nat W in
    let header :=
      "gpu.func @kcert_graph_p2p_exchange_bytes(" ++
      "%send_raw: !llvm.ptr, " ++
      "%stg_b0: memref<" ++ w_s ++ "xi64>, " ++
      "%stg_b1: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%recv_raw: !llvm.ptr, " ++
      "%dev_epochs_raw: !llvm.ptr, " ++
      "%rank: i32, %send_peer: i32, %recv_peer: i32, " ++
      "%send_bytes: i64, %recv_bytes: i64) kernel" in
    let stmts := ckir_graph_p2p_exchange_bytes_stmts W max_bytes blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** **** 8.5.3 CUDA-Graph Device-Epoch Typed AllReduce ([@kcert_graph_allreduce_<dt>_<rop>]) *)

Definition ckir_gar_phase0 (W nelems blocks : nat) (dt : ckir_dtype) (rop : ckir_reduce_op) : string :=
  let eb := ckir_elem_bytes dt in
  let align_e := (16 / eb)%nat in
  let w_s := kmgpu_nat W in
  kmgpu_concat
    [kmgpu_l6 ("// kcert.collective = graph_allreduce (W=" ++ w_s ++ ", nelems=" ++ kmgpu_nat nelems ++
               ", blocks=" ++ kmgpu_nat blocks ++ ", dt=" ++ ckir_dtype_tag dt ++
               ", op=" ++ ckir_rop_tag rop ++ ", device_epoch=true)");
     ckir_graph_common_prologue W blocks;
     ckir_emit_ptr_to_global "      " "%in_raw" "in";
     ckir_emit_ptr_to_global "      " "%out_raw" "out";
     ckir_graph_preload_peer_stg W;
     kmgpu_l6 ("%gar_cEb = arith.constant " ++ kmgpu_nat eb ++ " : i64");
     kmgpu_l6 ("%gar_cAl = arith.constant " ++ kmgpu_nat align_e ++ " : i64");
     kmgpu_l6 ("%gar_cAlm1 = arith.constant " ++ kmgpu_nat (align_e - 1) ++ " : i64");
     kmgpu_l6 "%gar_c1 = arith.constant 1 : i64";
     kmgpu_l6 "%gar_has = arith.cmpi sgt, %nelems, %c0_i64 : i64";
     kmgpu_l6 "%gar_bm1 = arith.subi %cBlocks_i64, %gar_c1 : i64";
     kmgpu_l6 "%gar_num = arith.addi %nelems, %gar_bm1 : i64";
     kmgpu_l6 "%gar_raw = arith.divui %gar_num, %cBlocks_i64 : i64";
     kmgpu_l6 "%gar_ra = arith.addi %gar_raw, %gar_cAlm1 : i64";
     kmgpu_l6 "%gar_qa = arith.divui %gar_ra, %gar_cAl : i64";
     kmgpu_l6 "%gar_chunk = arith.muli %gar_qa, %gar_cAl : i64";
     kmgpu_l6 "%gar_start = arith.muli %bid_i64, %gar_chunk : i64";
     kmgpu_l6 "%gar_in_rng = arith.cmpi ult, %gar_start, %nelems : i64";
     kmgpu_l6 "%gar_active = arith.andi %gar_has, %gar_in_rng : i1";
     kmgpu_l6 "%gar_end0 = arith.addi %gar_start, %gar_chunk : i64";
     kmgpu_l6 "%gar_end = arith.minui %gar_end0, %nelems : i64";
     kmgpu_l6 "%gar_slen_raw = arith.subi %gar_end, %gar_start : i64";
     kmgpu_l6 "%gar_slen = arith.select %gar_active, %gar_slen_raw, %c0_i64 : i64";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_l6 ("%gar_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
          kmgpu_l6 ("%gar_ne_" ++ ps ++ " = arith.cmpi ne, %gar_cp_" ++ ps ++ ", %rank : i32"))
        (seq 0 W));
     kmgpu_l6 "scf.if %gar_active {";
     kmgpu_l8 "%gar_start_b = arith.muli %gar_start, %gar_cEb : i64";
     kmgpu_l8 "%gar_slen_b = arith.muli %gar_slen, %gar_cEb : i64";
     kmgpu_l8 "%gar_rank_e = arith.muli %rank_i64, %nelems : i64";
     kmgpu_l8 "%gar_dst_e = arith.addi %gar_rank_e, %gar_start : i64";
     kmgpu_l8 "%gar_dst_b = arith.muli %gar_dst_e, %gar_cEb : i64";
     kmgpu_l8 "%gar_src_bp = llvm.getelementptr inbounds %in_ptr[%gar_start_b] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8";
     kmgpu_concat
       (map (fun p =>
          let ps := kmgpu_nat p in
          kmgpu_concat
            [kmgpu_l8 ("scf.if %gar_ne_" ++ ps ++ " {");
             kmgpu_l10 ("%gar_dp_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%gar_dst_b] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i8");
             ckir_emit_cta_slice_copy "          " "%gar_src_bp" ("%gar_dp_" ++ ps) "%gar_slen_b" ("gar0_" ++ ps);
             kmgpu_l8 "}"])
        (seq 0 W));
     kmgpu_l6 "}"].

Definition ckir_gar_phase1 (W : nat) (dt : ckir_dtype) (rop : ckir_reduce_op) : string :=
  let ty := ckir_mlir_elem_type dt in
  let al := ckir_elem_align dt in
  let eb := ckir_elem_bytes dt in
  let scalar_body (ind start_idx end_idx tag : string) : string :=
    let ind2 := ind ++ "  " in
    let ind4 := ind ++ "    " in
    let last_acc := "%" ++ tag ++ "_acc_" ++ kmgpu_nat (W - 1) in
    let red_steps :=
      kmgpu_concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           let prev := if Nat.eqb p 0 then "%" ++ tag ++ "_v0"
                       else "%" ++ tag ++ "_acc_" ++ kmgpu_nat (p - 1) in
           kmgpu_concat
             [kmgpu_line ind2 ("%" ++ tag ++ "_acc_" ++ ps ++ " = scf.if %gar_ne_" ++ ps ++ " -> (" ++ ty ++ ") {");
              kmgpu_line ind4 ("%" ++ tag ++ "_sp_" ++ ps ++ " = llvm.getelementptr inbounds %gar1_stg_" ++ ps ++ "[%" ++ tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
              kmgpu_line ind4 ("%" ++ tag ++ "_sv_" ++ ps ++ " = llvm.load %" ++ tag ++ "_sp_" ++ ps ++ " {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
              ckir_emit_scalar_reduce_op dt rop ind4 ("%" ++ tag ++ "_r_" ++ ps) prev ("%" ++ tag ++ "_sv_" ++ ps) (tag ++ "_p" ++ ps);
              kmgpu_line ind4 ("scf.yield %" ++ tag ++ "_r_" ++ ps ++ " : " ++ ty);
              kmgpu_line ind2 "} else {";
              kmgpu_line ind4 ("scf.yield " ++ prev ++ " : " ++ ty);
              kmgpu_line ind2 "}"])
         (seq 0 W)) in
    kmgpu_concat
      [kmgpu_line ind ("scf.for %" ++ tag ++ "_i = " ++ start_idx ++ " to " ++ end_idx ++ " step %bdim {");
       kmgpu_line ind2 ("%" ++ tag ++ "_i64 = arith.index_cast %" ++ tag ++ "_i : index to i64");
       kmgpu_line ind2 ("%" ++ tag ++ "_ip = llvm.getelementptr inbounds %gar1_in_base[%" ++ tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
       kmgpu_line ind2 ("%" ++ tag ++ "_v0 = llvm.load %" ++ tag ++ "_ip {alignment = " ++ al ++ " : i64} : !llvm.ptr<1> -> " ++ ty);
       red_steps;
       kmgpu_line ind2 ("%" ++ tag ++ "_op = llvm.getelementptr inbounds %gar1_out_base[%" ++ tag ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
       kmgpu_line ind2 ("llvm.store " ++ last_acc ++ ", %" ++ tag ++ "_op {alignment = " ++ al ++ " : i64} : " ++ ty ++ ", !llvm.ptr<1>");
       kmgpu_line ind "}"] in
  let vec_opt : option (ckir_vec128_kind * string * nat) :=
    match dt, rop with
    | CkF32, CkSum => Some (CkVecF32, "vector<4xf32>", 4%nat)
    | CkBF16, CkSum => Some (CkVecBF16, "vector<4xi32>", 8%nat)
    | CkF16, CkSum => Some (CkVecF16, "vector<4xi32>", 8%nat)
    | _, _ => None
    end in
  let hoist_scalar_peers :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_concat
           [kmgpu_l8 ("%gar1_p64_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64");
            kmgpu_l8 ("%gar1_pe_" ++ ps ++ " = arith.muli %gar1_p64_" ++ ps ++ ", %nelems : i64");
            kmgpu_l8 ("%gar1_so_" ++ ps ++ " = arith.addi %gar1_pe_" ++ ps ++ ", %gar_start : i64");
            kmgpu_l8 ("%gar1_stg_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%gar1_so_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty)])
       (seq 0 W)) in
  let body :=
    match vec_opt with
    | None =>
        scalar_body "        " "%tid" "%gar1_len_idx" "gar1s"
    | Some (vk, vty, v_elems) =>
        let last_v := "%gar1v_acc_" ++ kmgpu_nat (W - 1) in
        let red_v :=
          kmgpu_concat
            (map (fun p =>
               let ps := kmgpu_nat p in
               let prev := if Nat.eqb p 0 then "%gar1v_v0" else "%gar1v_acc_" ++ kmgpu_nat (p - 1) in
               kmgpu_concat
                 [kmgpu_l12 ("%gar1v_acc_" ++ ps ++ " = scf.if %gar_ne_" ++ ps ++ " -> (" ++ vty ++ ") {");
                  kmgpu_l14 ("%gar1v_sp_" ++ ps ++ " = llvm.getelementptr inbounds %gar1_stg_" ++ ps ++ "[%gar1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty);
                  kmgpu_l14 ("%gar1v_sv_" ++ ps ++ " = llvm.load %gar1v_sp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty);
                  ckir_emit_vec128_sum_op vk "              " ("%gar1v_r_" ++ ps) prev ("%gar1v_sv_" ++ ps) ("gar1v_p" ++ ps);
                  kmgpu_l14 ("scf.yield %gar1v_r_" ++ ps ++ " : " ++ vty);
                  kmgpu_l12 "} else {";
                  kmgpu_l14 ("scf.yield " ++ prev ++ " : " ++ vty);
                  kmgpu_l12 "}"])
             (seq 0 W)) in
        kmgpu_concat
          [kmgpu_l8 "%gar1_c15 = arith.constant 15 : i64";
           kmgpu_l8 "%gar1_tot_b = arith.muli %nelems, %gar_cEb : i64";
           kmgpu_l8 "%gar1_or0 = arith.ori %in_q, %out_q : i64";
           kmgpu_l8 "%gar1_or1 = arith.ori %gar1_or0, %self_stg_raw : i64";
           kmgpu_l8 "%gar1_or2 = arith.ori %gar1_or1, %gar1_tot_b : i64";
           kmgpu_l8 "%gar1_rem = arith.andi %gar1_or2, %gar1_c15 : i64";
           kmgpu_l8 "%gar1_a16 = arith.cmpi eq, %gar1_rem, %c0_i64 : i64";
           kmgpu_l8 "scf.if %gar1_a16 {";
           ckir_emit_vec128_packed16_consts vk "          ";
           kmgpu_l10 ("%gar1_cVe = arith.constant " ++ kmgpu_nat v_elems ++ " : index");
           kmgpu_l10 "%gar1_nv = arith.divui %gar1_len_idx, %gar1_cVe : index";
           kmgpu_l10 "%gar1_t0 = arith.muli %gar1_nv, %gar1_cVe : index";
           kmgpu_l10 "%gar1_ts = arith.addi %gar1_t0, %tid : index";
           kmgpu_l10 "scf.for %gar1v_i = %tid to %gar1_nv step %bdim {";
           kmgpu_l12 "%gar1v_i64 = arith.index_cast %gar1v_i : index to i64";
           kmgpu_l12 ("%gar1v_ip = llvm.getelementptr inbounds %gar1_in_base[%gar1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty);
           kmgpu_l12 ("%gar1v_v0 = llvm.load %gar1v_ip {alignment = 16 : i64} : !llvm.ptr<1> -> " ++ vty);
           red_v;
           kmgpu_l12 ("%gar1v_op = llvm.getelementptr inbounds %gar1_out_base[%gar1v_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ vty);
           kmgpu_l12 ("llvm.store " ++ last_v ++ ", %gar1v_op {alignment = 16 : i64} : " ++ vty ++ ", !llvm.ptr<1>");
           kmgpu_l10 "}";
           scalar_body "          " "%gar1_ts" "%gar1_len_idx" "gar1t";
           kmgpu_l8 "} else {";
           scalar_body "          " "%tid" "%gar1_len_idx" "gar1u";
           kmgpu_l8 "}"]
    end in
  kmgpu_concat
    [kmgpu_l6 "scf.if %gar_active {";
     kmgpu_l8 "%gar1_len_idx = arith.index_cast %gar_slen : i64 to index";
     kmgpu_l8 ("%gar1_in_base = llvm.getelementptr inbounds %in_ptr[%gar_start] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     kmgpu_l8 ("%gar1_out_base = llvm.getelementptr inbounds %out_ptr[%gar_start] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ty);
     hoist_scalar_peers;
     body;
     kmgpu_l6 "}"].

Definition ckir_graph_allreduce_typed_stmts (W nelems blocks : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) : list mlir_stmt :=
  app [MsRawLocal (ckir_gar_phase0 W nelems blocks dt rop)]
      (app (ckir_async_cta_sync_stmts W false "%ch_push_off" "gar1" "%ep1")
           (app (MsRawLocal (ckir_gar_phase1 W dt rop) :: ckir_async_cta_sync_stmts W true "%ch_exit_off" "gar2" "%ep2")
                [MsRawLocal ckir_graph_store_epoch])).

Definition ckir_graph_allreduce_typed_labelled (W nelems blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max : Z)
    : mgpu_compile_label * string * string :=
  let K := ckir_allreduce W nelems 1 threads dt rop fp16_max in
  if ckir_ok K && (W <=? 8)%nat && (1 <=? blocks)%nat && (blocks <=? 64)%nat &&
     negb (ckir_is_raw_bytes dt) then
    let w_s := kmgpu_nat W in
    let entry := "@kcert_graph_allreduce_" ++ ckir_dtype_tag dt ++ "_" ++ ckir_rop_tag rop in
    let header :=
      "gpu.func " ++ entry ++ "(" ++
      "%in_raw: !llvm.ptr, " ++
      "%out_raw: !llvm.ptr, " ++
      "%stg_b0: memref<" ++ w_s ++ "xi64>, " ++
      "%stg_b1: memref<" ++ w_s ++ "xi64>, " ++
      "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
      "%dev_epochs_raw: !llvm.ptr, " ++
      "%rank: i32, %nelems: i64) kernel" in
    let stmts := ckir_graph_allreduce_typed_stmts W nelems blocks dt rop in
    (MgpuProtocolCertified,
     kmgpu_wrap_module header (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "[]").

(** ** 9. Certification, Sync-Manifest Invariance & Zero-Grid-Barrier Theorems *)

Theorem ckir_region_allgather_labelled_certified :
  forall W nbytes blocks threads dt reg mlir mjson,
    ckir_region_allgather_labelled W nbytes blocks threads dt reg =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program (ckir_alltoall_varlen_bytes W nbytes blocks threads))).
Proof.
  intros W nbytes blocks threads dt reg mlir mjson H.
  unfold ckir_region_allgather_labelled in H.
  destruct (ckir_ok (ckir_alltoall_varlen_bytes W nbytes blocks threads)) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_region_alltoall_labelled_certified :
  forall W nbytes blocks threads dt reg mlir mjson,
    ckir_region_alltoall_labelled W nbytes blocks threads dt reg =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program (ckir_alltoall_varlen_bytes W nbytes blocks threads))).
Proof.
  intros W nbytes blocks threads dt reg mlir mjson H.
  unfold ckir_region_alltoall_labelled in H.
  destruct (ckir_ok (ckir_alltoall_varlen_bytes W nbytes blocks threads)) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_region_allreduce_labelled_certified :
  forall W nelems blocks threads dt rop fp16_max pro_reg epi_reg mlir mjson,
    ckir_region_allreduce_labelled W nelems blocks threads dt rop fp16_max pro_reg epi_reg =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program
            (ckir_allreduce W nelems blocks threads dt rop
               (ckir_region_allreduce_eff_fp16_max dt pro_reg fp16_max)))).
Proof.
  intros W nelems blocks threads dt rop fp16_max pro_reg epi_reg mlir mjson H.
  unfold ckir_region_allreduce_labelled in H.
  destruct (ckir_ok (ckir_allreduce W nelems blocks threads dt rop
              (ckir_region_allreduce_eff_fp16_max dt pro_reg fp16_max))) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_async_p2p_exchange_bytes_labelled_certified :
  forall W max_bytes blocks threads mlir mjson,
    ckir_async_p2p_exchange_bytes_labelled W max_bytes blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program (ckir_alltoall_varlen_bytes W max_bytes 1 threads))).
Proof.
  intros W max_bytes blocks threads mlir mjson H.
  unfold ckir_async_p2p_exchange_bytes_labelled in H.
  destruct (ckir_ok (ckir_alltoall_varlen_bytes W max_bytes 1 threads)) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_async_allgather_bytes_labelled_certified :
  forall W nbytes blocks threads mlir mjson,
    ckir_async_allgather_bytes_labelled W nbytes blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program (ckir_alltoall_varlen_bytes W nbytes 1 threads))).
Proof.
  intros W nbytes blocks threads mlir mjson H.
  unfold ckir_async_allgather_bytes_labelled in H.
  destruct (ckir_ok (ckir_alltoall_varlen_bytes W nbytes 1 threads)) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_async_alltoall_bytes_labelled_certified :
  forall W nbytes blocks threads mlir mjson,
    ckir_async_alltoall_bytes_labelled W nbytes blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program (ckir_alltoall_varlen_bytes W nbytes 1 threads))).
Proof.
  intros W nbytes blocks threads mlir mjson H.
  unfold ckir_async_alltoall_bytes_labelled in H.
  destruct (ckir_ok (ckir_alltoall_varlen_bytes W nbytes 1 threads)) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

(** *** Sync-Manifest Invariance Across All Region Combinators *)

Local Lemma extract_sync_manifest_2sync_raw : forall s0 s1 sync1 sync2,
  extract_sync_manifest (app [MsRawLocal s0] (app sync1 (MsRawLocal s1 :: sync2))) =
  app (extract_sync_manifest sync1) (extract_sync_manifest sync2).
Proof.
  intros s0 s1 sync1 sync2.
  rewrite !extract_sync_manifest_app.
  cbn [extract_sync_manifest extract_sync_manifest_stmt app].
  reflexivity.
Qed.

Theorem ckir_region_allgather_manifest_invariant :
  forall W nbytes blocks dt reg1 reg2,
    extract_sync_manifest (ckir_region_allgather_stmts W nbytes blocks dt reg1) =
    extract_sync_manifest (ckir_region_allgather_stmts W nbytes blocks dt reg2).
Proof.
  intros W nbytes blocks dt reg1 reg2.
  unfold ckir_region_allgather_stmts.
  rewrite !extract_sync_manifest_2sync_raw.
  reflexivity.
Qed.

Theorem ckir_region_alltoall_manifest_invariant :
  forall W nbytes blocks dt reg1 reg2,
    extract_sync_manifest (ckir_region_alltoall_stmts W nbytes blocks dt reg1) =
    extract_sync_manifest (ckir_region_alltoall_stmts W nbytes blocks dt reg2).
Proof.
  intros W nbytes blocks dt reg1 reg2.
  unfold ckir_region_alltoall_stmts.
  rewrite !extract_sync_manifest_2sync_raw.
  reflexivity.
Qed.

Theorem ckir_region_allreduce_manifest_invariant :
  forall W nelems blocks dt rop pro1 epi1 pro2 epi2,
    extract_sync_manifest (ckir_region_allreduce_stmts W nelems blocks dt rop pro1 epi1) =
    extract_sync_manifest (ckir_region_allreduce_stmts W nelems blocks dt rop pro2 epi2).
Proof.
  intros W nelems blocks dt rop pro1 epi1 pro2 epi2.
  unfold ckir_region_allreduce_stmts.
  rewrite !extract_sync_manifest_2sync_raw.
  reflexivity.
Qed.

(** *** Non-Cooperative Comm-Stream Zero-[SettleGrid] Guarantee *)

Fixpoint manifest_entry_no_grid_settle (e : sync_manifest_entry) : bool :=
  match e with
  | SmGpuSettle SettleGrid => false
  | SmLoop es => forallb manifest_entry_no_grid_settle es
  | SmBranch te ee =>
      forallb manifest_entry_no_grid_settle te &&
      forallb manifest_entry_no_grid_settle ee
  | _ => true
  end.

Definition manifest_no_grid_settle (es : list sync_manifest_entry) : bool :=
  forallb manifest_entry_no_grid_settle es.

Local Lemma manifest_no_grid_settle_app : forall l1 l2,
  manifest_no_grid_settle (app l1 l2) =
  manifest_no_grid_settle l1 && manifest_no_grid_settle l2.
Proof.
  intros l1 l2. unfold manifest_no_grid_settle. apply forallb_app.
Qed.

Local Lemma manifest_no_grid_settle_concat_map : forall (A : Type) (f : A -> list mlir_stmt) (xs : list A),
  (forall x, manifest_no_grid_settle (extract_sync_manifest (f x)) = true) ->
  manifest_no_grid_settle (extract_sync_manifest (List.concat (map f xs))) = true.
Proof.
  intros A f xs Hf.
  induction xs as [|x rest IH]; [reflexivity |].
  cbn [map List.concat].
  rewrite extract_sync_manifest_app, manifest_no_grid_settle_app, Hf, IH.
  reflexivity.
Qed.

Local Lemma manifest_no_grid_settle_if_nil : forall hdr body,
  manifest_no_grid_settle (extract_sync_manifest body) = true ->
  manifest_no_grid_settle (extract_sync_manifest [MsIf hdr body []]) = true.
Proof.
  intros hdr body H.
  rewrite extract_sync_manifest_if.
  cbn [extract_sync_manifest].
  destruct (extract_sync_manifest body) as [|e es]; [reflexivity |].
  unfold manifest_no_grid_settle in *.
  cbn [forallb manifest_entry_no_grid_settle].
  rewrite !Bool.andb_true_r. exact H.
Qed.

Lemma ckir_async_cta_sync_no_grid_settle : forall W is_exit ch_base tag ep,
  manifest_no_grid_settle
    (extract_sync_manifest (ckir_async_cta_sync_stmts W is_exit ch_base tag ep)) = true.
Proof.
  intros W is_exit ch_base tag ep.
  unfold ckir_async_cta_sync_stmts.
  destruct (Nat.eqb W 2).
  - destruct is_exit; reflexivity.
  - match goal with
    | |- manifest_no_grid_settle (extract_sync_manifest [?a; ?b; ?c]) = true =>
        change ([a; b; c]) with (app [a] (app [b] [c]))
    end.
    rewrite !extract_sync_manifest_app, !manifest_no_grid_settle_app.
    rewrite !extract_sync_manifest_atom.
    cbn [sync_atom_to_manifest manifest_no_grid_settle forallb manifest_entry_no_grid_settle andb].
    rewrite !Bool.andb_true_r.
    apply manifest_no_grid_settle_if_nil.
    rewrite extract_sync_manifest_app, manifest_no_grid_settle_app.
    apply Bool.andb_true_iff; split;
      apply (manifest_no_grid_settle_concat_map nat _ (seq 0 W));
      intro p; destruct is_exit; reflexivity.
Qed.

Theorem ckir_async_p2p_exchange_bytes_no_grid_settle : forall W max_bytes blocks,
  manifest_no_grid_settle
    (extract_sync_manifest (ckir_async_p2p_exchange_bytes_stmts W max_bytes blocks)) = true.
Proof.
  intros W max_bytes blocks.
  unfold ckir_async_p2p_exchange_bytes_stmts.
  rewrite extract_sync_manifest_2sync_raw, manifest_no_grid_settle_app.
  rewrite !ckir_async_cta_sync_no_grid_settle. reflexivity.
Qed.

Theorem ckir_async_allgather_bytes_no_grid_settle : forall W nbytes blocks,
  manifest_no_grid_settle
    (extract_sync_manifest (ckir_async_allgather_bytes_stmts W nbytes blocks)) = true.
Proof.
  intros W nbytes blocks.
  unfold ckir_async_allgather_bytes_stmts.
  rewrite extract_sync_manifest_2sync_raw, manifest_no_grid_settle_app.
  rewrite !ckir_async_cta_sync_no_grid_settle. reflexivity.
Qed.

Theorem ckir_async_alltoall_bytes_no_grid_settle : forall W nbytes blocks,
  manifest_no_grid_settle
    (extract_sync_manifest (ckir_async_alltoall_bytes_stmts W nbytes blocks)) = true.
Proof.
  intros W nbytes blocks.
  unfold ckir_async_alltoall_bytes_stmts.
  rewrite extract_sync_manifest_2sync_raw, manifest_no_grid_settle_app.
  rewrite !ckir_async_cta_sync_no_grid_settle. reflexivity.
Qed.

(** *** Hopper [multimem] & CUDA-Graph Device-Epoch Certification + Zero-[SettleGrid] Theorems *)

Theorem ckir_multimem_allreduce_labelled_certified :
  forall W nelems blocks threads dt fp16_max mlir mjson,
    ckir_multimem_allreduce_labelled W nelems blocks threads dt fp16_max =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program (ckir_allreduce W nelems blocks threads dt CkSum fp16_max))).
Proof.
  intros W nelems blocks threads dt fp16_max mlir mjson H.
  unfold ckir_multimem_allreduce_labelled in H.
  destruct (ckir_ok (ckir_allreduce W nelems blocks threads dt CkSum fp16_max)) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_graph_allgather_bytes_labelled_certified :
  forall W nbytes blocks threads mlir mjson,
    ckir_graph_allgather_bytes_labelled W nbytes blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program (ckir_alltoall_varlen_bytes W nbytes 1 threads))).
Proof.
  intros W nbytes blocks threads mlir mjson H.
  unfold ckir_graph_allgather_bytes_labelled in H.
  destruct (ckir_ok (ckir_alltoall_varlen_bytes W nbytes 1 threads)) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_graph_p2p_exchange_bytes_labelled_certified :
  forall W max_bytes blocks threads mlir mjson,
    ckir_graph_p2p_exchange_bytes_labelled W max_bytes blocks threads =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program (ckir_alltoall_varlen_bytes W max_bytes 1 threads))).
Proof.
  intros W max_bytes blocks threads mlir mjson H.
  unfold ckir_graph_p2p_exchange_bytes_labelled in H.
  destruct (ckir_ok (ckir_alltoall_varlen_bytes W max_bytes 1 threads)) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Theorem ckir_graph_allreduce_typed_labelled_certified :
  forall W nelems blocks threads dt rop fp16_max mlir mjson,
    ckir_graph_allreduce_typed_labelled W nelems blocks threads dt rop fp16_max =
      (MgpuProtocolCertified, mlir, mjson) ->
    protocol_semantic_ok
      (project_emitted_to_cprog
         (ckir_to_emitted_program (ckir_allreduce W nelems 1 threads dt rop fp16_max))).
Proof.
  intros W nelems blocks threads dt rop fp16_max mlir mjson H.
  unfold ckir_graph_allreduce_typed_labelled in H.
  destruct (ckir_ok (ckir_allreduce W nelems 1 threads dt rop fp16_max)) eqn:Hok;
    cbn in H; [| discriminate].
  exact (proj1 (ckir_ok_implies_certified_drf_ra _ Hok)).
Qed.

Local Lemma extract_sync_manifest_2sync_graph_raw : forall s0 s1 s2 sync1 sync2,
  extract_sync_manifest
    (app [MsRawLocal s0] (app sync1 (app (MsRawLocal s1 :: sync2) [MsRawLocal s2]))) =
  app (extract_sync_manifest sync1) (extract_sync_manifest sync2).
Proof.
  intros s0 s1 s2 sync1 sync2.
  rewrite !extract_sync_manifest_app.
  cbn [extract_sync_manifest extract_sync_manifest_stmt app].
  rewrite app_nil_r. reflexivity.
Qed.

Theorem ckir_graph_allgather_bytes_no_grid_settle : forall W nbytes blocks,
  manifest_no_grid_settle
    (extract_sync_manifest (ckir_graph_allgather_bytes_stmts W nbytes blocks)) = true.
Proof.
  intros W nbytes blocks.
  unfold ckir_graph_allgather_bytes_stmts.
  rewrite extract_sync_manifest_2sync_graph_raw, manifest_no_grid_settle_app.
  rewrite !ckir_async_cta_sync_no_grid_settle. reflexivity.
Qed.

Theorem ckir_graph_p2p_exchange_bytes_no_grid_settle : forall W max_bytes blocks,
  manifest_no_grid_settle
    (extract_sync_manifest (ckir_graph_p2p_exchange_bytes_stmts W max_bytes blocks)) = true.
Proof.
  intros W max_bytes blocks.
  unfold ckir_graph_p2p_exchange_bytes_stmts.
  rewrite extract_sync_manifest_2sync_graph_raw, manifest_no_grid_settle_app.
  rewrite !ckir_async_cta_sync_no_grid_settle. reflexivity.
Qed.

Theorem ckir_graph_allreduce_typed_no_grid_settle : forall W nelems blocks dt rop,
  manifest_no_grid_settle
    (extract_sync_manifest (ckir_graph_allreduce_typed_stmts W nelems blocks dt rop)) = true.
Proof.
  intros W nelems blocks dt rop.
  unfold ckir_graph_allreduce_typed_stmts.
  rewrite extract_sync_manifest_2sync_graph_raw, manifest_no_grid_settle_app.
  rewrite !ckir_async_cta_sync_no_grid_settle. reflexivity.
Qed.
