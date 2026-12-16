(** * Typed MLIR [nvvm.*] dialect operations, mechanical printer, and structured async AST (v2).
    Covers the Ampere ([cp.async], [ldmatrix], [mma.sync], [vote.sync]) and Hopper
    ([wgmma], TMA bulk tensor copies, [mbarrier], named barriers, [setmaxnreg],
    async proxy fences, cluster ops, dynamic shared memory, and first-class shared-memory
    loads/stores) operations used by the fast GEMM kernels.

    Source-of-truth design:
    - Shared-memory slots ([smem_slot_ref]), mbarriers ([mbar_ref]), and WGMMA
      accumulator register groups ([acc_reg_ref]) tie their printed SSA names directly
      to their typed protocol indices, eliminating unprinted ghost fields.
    - All [nvvm.mbarrier.*], [nvvm.barrier], [nvvm.cp.async.bulk.*], and [nvvm.wgmma.*]
      forms match KCert's pinned LLVM 22.1.8 [mlir-opt] syntax.
    - [async_mlir_stmt] separates role-partitioning conditionals ([AsyncRoleIf]) from
      uniform/data-dependent conditionals ([AsyncBranchIf]) and includes first-class
      [AsyncSmemLoad] / [AsyncSmemStore] so rounding-pass shared-memory accesses are
      directly visible to protocol checkers. *)

From Stdlib Require Import Lists.List Strings.String Strings.Ascii ZArith.ZArith
  NArith.NArith Arith.PeanoNat Bool.Bool Numbers.DecimalString Numbers.DecimalZ
  Numbers.DecimalNat
  Numbers.DecimalN Numbers.DecimalPos Lia.
From Kcert.Spec.ir Require Import NormalizedFloating NormalizedTypes NormalizedPrimitive NormalizedStructured.
Import ListNotations.
Open Scope string_scope.

(** ** Decimal & string formatting helpers *)

(** [Nat.to_uint] walks the unary natural, so printing [n] costs O(n)
    steps. [nvvm_bin] halves instead (natural division and modulo are
    machine operations after extraction), and [nvvm_nat_spec] shows the
    printed text is unchanged. *)
Fixpoint nvvm_bin (fuel v : nat) : N :=
  match fuel with
  | O => 0%N
  | S f => match v with
           | O => 0%N
           | S _ => (2 * nvvm_bin f (v / 2) + N.of_nat (v mod 2))%N
           end
  end.

Definition nvvm_nat (n : nat) : string :=
  DecimalString.NilZero.string_of_uint (N.to_uint (nvvm_bin n n)).

Lemma nvvm_bin_ok : forall fuel v, v <= fuel -> nvvm_bin fuel v = N.of_nat v.
Proof.
  induction fuel as [|f IH]; intros v Hv.
  - assert (v = 0) by lia. subst. reflexivity.
  - destruct v as [|v']; [reflexivity|]. cbn [nvvm_bin].
    rewrite IH by (pose proof (Nat.div_lt (S v') 2 ltac:(lia) ltac:(lia)); lia).
    apply N2Nat.inj. rewrite N2Nat.inj_add, N2Nat.inj_mul, !Nat2N.id.
    pose proof (Nat.div_mod (S v') 2 ltac:(lia)). cbn [N.to_nat Pos.to_nat Pos.iter_op]. lia.
Qed.

Lemma nvvm_lu_ok : forall d,
  N.to_nat (DecimalPos.Unsigned.of_lu d) = DecimalNat.Unsigned.of_lu d.
Proof.
  induction d; cbn [DecimalPos.Unsigned.of_lu DecimalNat.Unsigned.of_lu];
    try reflexivity; rewrite ?N2Nat.inj_add, ?N2Nat.inj_mul, IHd; cbn; lia.
Qed.

Lemma nvvm_to_uint_N : forall n, N.to_uint (N.of_nat n) = Nat.to_uint n.
Proof.
  intros n.
  assert (A : Nat.to_uint n = Decimal.unorm (Nat.to_uint n)).
  { rewrite <- DecimalNat.Unsigned.to_of, DecimalNat.Unsigned.of_to. reflexivity. }
  assert (B : N.of_uint (Nat.to_uint n) = N.of_nat n).
  { apply N2Nat.inj.
    assert (C : Nat.of_uint (Nat.to_uint n) = N.to_nat (N.of_uint (Nat.to_uint n))).
    { rewrite DecimalNat.Unsigned.of_uint_alt. unfold N.of_uint.
      rewrite DecimalPos.Unsigned.of_uint_alt, nvvm_lu_ok. reflexivity. }
    rewrite <- C, DecimalNat.Unsigned.of_to, Nat2N.id. reflexivity. }
  rewrite <- B, DecimalN.Unsigned.to_of, <- A. reflexivity.
Qed.

Lemma nvvm_nat_spec : forall n,
  nvvm_nat n = DecimalString.NilZero.string_of_uint (Nat.to_uint n).
Proof.
  intros n. unfold nvvm_nat. rewrite nvvm_bin_ok by lia.
  rewrite nvvm_to_uint_N. reflexivity.
Qed.

Definition nvvm_Z (z : Z) : string :=
  DecimalString.NilZero.string_of_int (Z.to_int z).

Definition nvvm_newline : string := String (ascii_of_nat 10) EmptyString.

Fixpoint nvvm_join (sep : string) (items : list string) : string :=
  match items with
  | [] => ""
  | [x] => x
  | x :: rest => x ++ sep ++ nvvm_join sep rest
  end.

Definition nvvm_repeat_type (ty : string) (n : nat) : string :=
  match n with
  | O => "()"
  | S O => ty
  | _ => "!llvm.struct<(" ++ nvvm_join ", " (repeat ty n) ++ ")>"
  end.

Definition nvvm_wgmma_scale_out (s : Z) : string :=
  if Z.eqb s 0 then "zero" else "one".

Definition nvvm_wgmma_scale_in (s : Z) : string :=
  if Z.ltb s 0 then "neg" else "one".

(** ** Source-of-truth reference records & canonical SSA naming *)

Record smem_slot_ref : Type := mk_smem_slot_ref_raw {
  ssr_ptr_ssa : string;
  ssr_buf     : nat;
  ssr_stage   : nat
}.

Record mbar_ref : Type := mk_mbar_ref_raw {
  mr_ptr_ssa : string;
  mr_id      : nat
}.

Record acc_reg_ref : Type := mk_acc_reg_ref_raw {
  arr_dst_ssa   : string;
  arr_acc_ssa   : string;
  arr_reg_group : nat
}.

Definition mk_slot_ptr_ssa (buf stage : nat) : string :=
  "%smem_b" ++ nvvm_nat buf ++ "_s" ++ nvvm_nat stage.

Definition mk_wgmma_desc_ssa (buf stage : nat) : string :=
  "%desc_b" ++ nvvm_nat buf ++ "_s" ++ nvvm_nat stage.

Definition mk_mbar_ptr_ssa (m : nat) : string :=
  "%mbar_" ++ nvvm_nat m.

Definition mk_mbar_peer_ssa (m : nat) : string :=
  "%mbar_peer_" ++ nvvm_nat m.

Definition mk_acc_reg_ssa (reg_group step : nat) : string :=
  "%acc_g" ++ nvvm_nat reg_group ++ "_s" ++ nvvm_nat step.

Definition mk_const_i32_ssa (v : nat) : string :=
  "%c" ++ nvvm_nat v ++ "_i32".

Definition print_i32_const (ssa : string) (v : nat) : string :=
  ssa ++ " = arith.constant " ++ nvvm_nat v ++ " : i32".

Definition mk_smem_slot_ref (buf stage : nat) : smem_slot_ref :=
  {| ssr_ptr_ssa := mk_slot_ptr_ssa buf stage;
     ssr_buf := buf;
     ssr_stage := stage |}.

Definition mk_wgmma_desc_ref (buf stage : nat) : smem_slot_ref :=
  {| ssr_ptr_ssa := mk_wgmma_desc_ssa buf stage;
     ssr_buf := buf;
     ssr_stage := stage |}.

Definition mk_mbar_ref (m : nat) : mbar_ref :=
  {| mr_ptr_ssa := mk_mbar_ptr_ssa m;
     mr_id := m |}.

Definition mk_mbar_peer_ref (m : nat) : mbar_ref :=
  {| mr_ptr_ssa := mk_mbar_peer_ssa m;
     mr_id := m |}.

Definition mk_acc_reg_ref (reg_group dst_step acc_step : nat) : acc_reg_ref :=
  {| arr_dst_ssa := mk_acc_reg_ssa reg_group dst_step;
     arr_acc_ssa := mk_acc_reg_ssa reg_group acc_step;
     arr_reg_group := reg_group |}.

Definition smem_slot_id (num_stages : nat) (r : smem_slot_ref) : nat :=
  (r.(ssr_buf) * num_stages + r.(ssr_stage))%nat.

Definition smem_slot_ref_canonical (r : smem_slot_ref) : Prop :=
  r.(ssr_ptr_ssa) = mk_slot_ptr_ssa r.(ssr_buf) r.(ssr_stage) \/
  r.(ssr_ptr_ssa) = mk_wgmma_desc_ssa r.(ssr_buf) r.(ssr_stage).

Definition mbar_ref_canonical (r : mbar_ref) : Prop :=
  r.(mr_ptr_ssa) = mk_mbar_ptr_ssa r.(mr_id) \/
  r.(mr_ptr_ssa) = mk_mbar_peer_ssa r.(mr_id).

(** One line of a multi-copy [cp.async] (#1697, review 029): the per-thread
    byte offset [cl_off] (an [i64] value) is clamped into the line's own
    constant sub-range [[cl_base, cl_base + cl_span)] of the slot as
    [cl_base + (minui(cl_off, cl_span - cl_bytes) & -cl_bytes)], and
    [cl_bytes] bytes are copied there from [cl_src] (with the optional
    zero-fill size [cl_pred]).

    A split line (review 034) has [cl_words] nonempty: it is clamped once as a
    16-byte line, then copied as one 4-byte [.ca] copy per word, word [u] from
    its own source (and optional zero-fill size) to the clamped pointer plus
    [4 u]; [cl_src] and [cl_pred] are then unused.  The validator admits a split
    line only with [cl_bytes = 16], four words, [.ca] and no [cl_pred]
    ([cp_words_okb], AsyncOpConsistency.v). *)
Record cp_line : Type := mk_cp_line_raw {
  cl_off : string;
  cl_base : nat;
  cl_span : nat;
  cl_src : string;
  cl_bytes : nat;
  cl_pred : option string;
  cl_words : list (string * option string);
  cl_guard : option string
}.

Definition mk_cp_line (off : string) (base span : nat) (src : string) (bytes : nat)
    (pred : option string) (words : list (string * option string)) : cp_line :=
  mk_cp_line_raw off base span src bytes pred words None.

Definition mk_cp_line_g (off : string) (base span : nat) (src : string) (bytes : nat)
    (pred : option string) (words : list (string * option string)) (guard : option string) : cp_line :=
  mk_cp_line_raw off base span src bytes pred words guard.

(** ** Typed MLIR [nvvm.*] & GPU async/smem operation ADT *)

Inductive nvvm_op : Type :=
(* Group 1: Ampere cp.async & mma.sync *)
| NvvmCpAsyncSharedGlobal
    (dst_slot : smem_slot_ref) (src_ptr : string) (bytes : nat) (cache : string)
    (pred_bytes : option string)
(* N copies of one thread into one operand-stage slot, all in the same
   commit group: one [ActCpAsyncIssue] on the slot (#1697, review 029). *)
| NvvmCpAsyncSharedGlobalN
    (tag : string) (dst_slot : smem_slot_ref) (lines : list cp_line) (cache : string)
| NvvmCpAsyncCommitGroup
| NvvmCpAsyncWaitGroup (keep : nat)
| NvvmLdMatrix
    (dst : string) (src_slot : smem_slot_ref) (num : nat) (trans : bool)
| NvvmMmaSync
    (dst : string) (a b c : list string) (shape : string) (dtype : string)
| NvvmVoteSync (dst : string) (mode : string) (mask pred : string)

(* Group 2: Hopper wgmma *)
| NvvmWgmmaFenceAligned
| NvvmWgmmaMmaAsync
    (acc : acc_reg_ref) (desc_a desc_b : smem_slot_ref)
    (m n k : nat) (scale_d scale_a scale_b : Z)
| NvvmWgmmaCommitGroup
| NvvmWgmmaWaitGroup (keep : nat)

(* Group 3: Hopper TMA & mbarrier *)
| NvvmMbarInit
    (mbar : mbar_ref) (count_ssa : string) (expected_count : nat)
| NvvmMbarArrive
    (dst_tok : string) (mbar : mbar_ref) (count_ssa : option string)
| NvvmMbarArriveRemote
    (mbar : mbar_ref) (count_ssa : option string)
| NvvmMbarArriveExpectTx
    (mbar : mbar_ref) (tx_ssa : string) (tx_bytes : nat)
| NvvmMbarTryWaitParity
    (mbar : mbar_ref) (parity_ssa ticks_ssa : string)
| NvvmFenceMbarInit
| NvvmCpAsyncBulkTensorLoad
    (smem_slot : smem_slot_ref) (tmap_ptr : string) (mbar : mbar_ref)
    (coords : list string) (multicast_mask : option string)
    (tma_box_bytes : nat)
| NvvmCpAsyncBulkTensorStore
    (tmap_ptr : string) (smem_slot : smem_slot_ref) (coords : list string)
| NvvmCpAsyncBulkCommitGroup
| NvvmCpAsyncBulkWaitGroup (keep : nat) (read_only : bool)

(* Group 4 & 5: Warp specialization, fences, cluster, & dynamic smem plumbing *)
| NvvmFenceProxyAsync (space : string)
| NvvmNamedBarrier (id_ssa count_ssa : string) (bar_id count : nat)
| NvvmBarWarpSync (mask : string)
| NvvmSetMaxRegister (action : string) (count : nat)
| NvvmDynamicSharedMemory (dst : string)
| NvvmInlineAsmStoreCs (ptr : string) (vals : list string)
| NvvmClusterArrive
| NvvmClusterWait
| NvvmMapa (dst ptr rank : string)
| NvvmClusterCtaRank (dst : string)

(* Group 6: the warp vote through shared flag words (#1702).  Each prints a
   fixed op sequence, so the stored word is the vote and the decision is the
   conjunction of the loaded words by construction. *)
| NvvmVoteStore (name : string) (bank : smem_slot_ref) (warps : nat) (pred : string)
| NvvmVoteRead (dst : string) (banks : list (smem_slot_ref * nat))

(* Group 7: the im2col form of the TMA load (#1702), [coords] = (c, w, h, n) with
   [offsets] = (w, h), or (c, w, h, d, n) with (w, h, d).  Its box is [pixels]
   rows of 32 FP32 channels, so its byte count is derived, not declared. *)
| NvvmTmaIm2colLoad
    (smem_slot : smem_slot_ref) (tmap_ptr : string) (mbar : mbar_ref)
    (coords offsets : list string) (pixels : nat)

(* Group 8: the Tf32MmaGemm composite (#1697).  Results and register operands are
   primitive values [%v<n>] (by number), so each op lowers to the register reads and
   writes of its values ([lower_nvvm_op]) and the [wgmma] register checks cover them.
   - [NvvmLdMatrixAt tag dsts slot line trans] (G1 + G4, reviews 022, 029): an
     [ldmatrix.x4] at the per-thread offset [cl_off line] of [slot], clamped into the
     line's constant sub-range like a [cp.async] line, and its four [i32] results
     unpacked into [%v<d>] by [llvm.extractvalue].
   - [NvvmMmaSyncU tag dsts a b c shape dtype] (G4, review 022 (c)): an [mma.sync]
     whose four [f32] results are unpacked into [%v<d>].
   - [NvvmGlobalPtr dst mref mty mtext off] (review 031 Q3): the [!llvm.ptr<1>]
     address [off] elements (for [Binary32] memrefs, printed as [f32] GEP) or bytes
     (otherwise, printed as [i8] GEP) past the aligned base of the global memref
     [%v<mref>] of type [mty] (printed [mtext]); the validator refuses any memref
     that is not a [GlobalSpace] identity-layout memref.
   - [NvvmGlobalVecStore tag vals mref mty mtext ix align] (review 031 Q2): the
     values [%v<vals>] as one [vector<N x f32>] stored at element [%v<ix>] of the
     global FP32 memref [%v<mref>], with the same check. *)
| NvvmLdMatrixAt (tag : string) (dsts : list nat) (src_slot : smem_slot_ref) (line : cp_line) (trans : bool)
| NvvmMmaSyncU (tag : string) (dsts a b c : list nat) (shape dtype : string)
| NvvmGlobalPtr (dst mref : nat) (mty : normalized_type) (mtext : string) (off : nat)
| NvvmGlobalVecStore (tag : string) (vals : list nat) (mref : nat) (mty : normalized_type) (mtext : string)
    (ix align : nat)
(* G1(a) for the 32-bit shared loads of row-major B fragments: [%v<dst>] is the [i32] word at the
   clamped line of [slot]. *)
| NvvmSmemLoadAt (tag : string) (dst : nat) (src_slot : smem_slot_ref) (line : cp_line)
(* #1697, S1 (Hopper staging): the [i32] words [%v<v>] of a thread, each stored at its clamped line of
   [slot] (line [j] named [<tag>_<j>]).  Like [NvvmCpAsyncSharedGlobalN], the stores of one thread to one slot
   are one op, one slot write for the monitor; the first word is separate so the op is never empty. *)
| NvvmSmemStoreN (tag : string) (dst_slot : smem_slot_ref) (w0 : nat * cp_line) (ws : list (nat * cp_line))
(* #1697, S1 (review 041 D1): the [wgmma] accumulator of [n / 2] [f32] values in register group [group].
   [NvvmWgmmaAccZero dst n group] defines [dst] as the zero struct (a write of the group);
   [NvvmWgmmaAccRead src n group d0 ds] unpacks [src] into [%v<d0>, %v<ds>] (a read of the group, which the
   monitor refuses while a [wgmma] on it is in flight); the first value is separate so the op is never empty. *)
| NvvmWgmmaAccZero (dst : string) (n group : nat)
| NvvmWgmmaAccRead (src : string) (n group : nat) (d0 : nat) (ds : list nat)
(* #1706 Wave 2: hardware FP32 approx exp/div inline asm sequences matching
   emit/NormalizedPrinter.v (HardwareFP32ExpV1 / HardwareFP32DivV1): pure
   register-to-register scalar FP32 arithmetic, no memory or sync traffic. *)
| NvvmHwExpF32 (dst src : nat)
| NvvmHwDivF32 (dst num den : nat)
(* #1701 Wave 5: full-warp butterfly shuffle on f32 (mask = -1, delta in {1,2,4,8,16},
   clamp = 31): pure warp-register exchange under ptx_shfl_sync_bfly, no SMEM or CTA barrier traffic. *)
| NvvmShflBflyF32 (dst src delta : nat)
(* #1701 / #1697 Wave 5: Hopper BF16 WGMMA instruction (same epoch semantics as NvvmWgmmaMmaAsync,
   printing <bf16> A/B element types). *)
| NvvmWgmmaMmaAsyncBf16
    (acc : acc_reg_ref) (desc_a desc_b : smem_slot_ref)
    (m n k : nat) (scale_d scale_a scale_b : Z)
(* #1706 Wave 4: rounded FP32 square root (llvm.nvvm.sqrt.rn.f), device trap (llvm.intr.trap),
   global FP32 vector load (symmetric to NvvmGlobalVecStore), 16-byte SMEM FP32 vector load
   (LDS.128), and global 16-byte pointer alignment test. *)
| NvvmSqrtRnF (dst src : nat)
| NvvmTrap
| NvvmGlobalVecLoad (tag : string) (dsts : list nat) (mref : nat) (mty : normalized_type) (mtext : string)
    (ix align : nat)
| NvvmGlobalSelectVecLoad4 (tag : string) (dsts : list nat) (c_hi c_lo m0 m1 m2 m3 : nat)
    (mty : normalized_type) (mtext : string) (ix align : nat)
| NvvmSmemVecLoadAt (tag : string) (dsts : list nat) (src_slot : smem_slot_ref) (line : cp_line)
| NvvmSmemVecStoreN (tag : string) (dst_slot : smem_slot_ref) (w0 : list nat * cp_line) (ws : list (list nat * cp_line))
| NvvmGlobalAligned16 (tag : string) (dst mref : nat) (mty : normalized_type) (mtext : string)
(* #1706 Wave 3: tensor-map global pointer, constant-parity mbarrier wait, and E4M3 wgmma. *)
| NvvmTmapPtr (dst mref : nat)
| NvvmMbarTryWaitParityConst (mbar : mbar_ref) (parity_ssa ticks_ssa : string) (parity : bool)
| NvvmWgmmaMmaAsyncFp8
    (acc : acc_reg_ref) (desc_a desc_b : smem_slot_ref)
    (m n k : nat) (scale_d scale_a scale_b : Z)
(* #1706 Wave 3 Slice 2 (Hopper S3 producer/consumer): stage-offset mbarrier arrive,
   multi-sub-box TMA load into one contiguous slot, SW128 descriptor builder,
   descriptor-register SS/RS TF32 wgmma, and 64-bit vector<2xi32> shared load. *)
| NvvmMbarArriveStage
    (dst_tok : string) (mbar : mbar_ref) (stage_off : nat) (count_ssa : option string)
| NvvmCpAsyncBulkTensorLoadN
    (tag : string) (smem_slot : smem_slot_ref) (tmap_ptr : string) (mbar : mbar_ref)
    (sub0 : nat * list string * nat) (subs : list (nat * list string * nat))
| NvvmSmemDescSw128
    (dst : nat) (slot : smem_slot_ref) (byte_off : nat) (slice_const : Z)
| NvvmWgmmaMmaAsyncDesc
    (acc : acc_reg_ref) (da_reg db_reg : nat) (sa sb : smem_slot_ref)
    (m n k : nat) (scale_d scale_a scale_b : Z)
| NvvmWgmmaMmaAsyncRs
    (tag : string) (acc : acc_reg_ref) (a0 a1 a2 a3 db_reg one_reg : nat)
    (sb : smem_slot_ref) (m n k : nat)
| NvvmSmemLoadVec2At
    (tag : string) (d0 d1 : nat) (src_slot : smem_slot_ref) (line : cp_line)
(* #1706 Wave 3 Slice 3 (Hopper S3 conv + presplit): warp butterfly shuffle,
   declared FP32 hardware approximations, 128-bit shared load/store, and 64-bit f32 shared store. *)
| NvvmShflSyncBfly (dst mask val offset clamp : nat)
| NvvmShflSyncIdx (dst mask val lane clamp : nat)
| NvvmHwEx2Approx (dst src : nat)
| NvvmHwRcpApprox (dst src : nat)
| NvvmHwTanhApprox (dst src : nat)
| NvvmHwRsqrtApprox (dst src : nat)
| NvvmSmemLoadVec4At
    (tag : string) (d0 d1 d2 d3 : nat) (src_slot : smem_slot_ref) (line : cp_line)
| NvvmSmemStoreVec2At
    (tag : string) (v0 v1 : nat) (dst_slot : smem_slot_ref) (line : cp_line)
| NvvmSmemStoreVec4At
    (tag : string) (v0 v1 v2 v3 : nat) (dst_slot : smem_slot_ref) (line : cp_line)
| NvvmSmemStoreVec2N
    (tag : string) (dst_slot : smem_slot_ref)
    (w0 : nat * nat * cp_line) (ws : list (nat * nat * cp_line))
| NvvmSmemStoreVec4N
    (tag : string) (dst_slot : smem_slot_ref)
    (w0 : (nat * nat * nat * nat) * cp_line) (ws : list ((nat * nat * nat * nat) * cp_line))
| NvvmSmemStoreCondN
    (tag : string) (cond : nat) (dst_slot : smem_slot_ref)
    (w0 : nat * cp_line) (ws : list (nat * cp_line))
(* #1702 Part 2 / #1706 Wave 3 Slice 4: 2-CTA cluster ops — atomic cluster barrier,
   warp-synced lane-0 remote mbarrier arrive, offset multicast TMA load, and typed cluster rank. *)
| NvvmClusterSync
| NvvmMbarArriveRemoteWarps
    (tag : string) (mbar : mbar_ref) (stage_off : nat)
    (warp_mask lane0_cond other_rank : string)
| NvvmCpAsyncBulkTensorLoadOff
    (tag : string) (smem_slot : smem_slot_ref) (byte_off_ssa tmap_ptr : string)
    (mbar : mbar_ref) (coords : list string) (multicast_mask : option string)
    (tma_box_bytes : nat)
| NvvmClusterCtaRankReg (dst : nat)
(* Phase 2B: Hopper stmatrix, warp redux.sync, FP16 WGMMA, generalized FP8 WGMMA,
   and hardware FP32 approx sin/cos. *)
| NvvmStMatrixAt
    (tag : string) (srcs : list nat) (dst_slot : smem_slot_ref) (line : cp_line) (trans : bool)
| NvvmReduxSync (dst src : nat) (op_kind : string)
| NvvmWgmmaMmaAsyncFp16
    (acc : acc_reg_ref) (desc_a desc_b : smem_slot_ref)
    (m n k : nat) (scale_d scale_a scale_b : Z)
| NvvmWgmmaMmaAsyncFp8Fmt
    (a_fmt b_fmt : string)
    (acc : acc_reg_ref) (desc_a desc_b : smem_slot_ref)
    (m n k : nat) (scale_d scale_a scale_b : Z)
| NvvmHwSinF32 (dst src : nat)
| NvvmHwCosF32 (dst src : nat).

Definition tma_sub_list (sub0 : nat * list string * nat) (subs : list (nat * list string * nat))
  : list (nat * list string * nat) := sub0 :: subs.

Definition tma_subs_bytes (subs : list (nat * list string * nat)) : nat :=
  fold_right (fun x acc => (snd x + acc)%nat) 0%nat subs.

Definition smem_store_words (w0 : nat * cp_line) (ws : list (nat * cp_line)) : list (nat * cp_line) := w0 :: ws.
Definition smem_vec_store_words (w0 : list nat * cp_line) (ws : list (list nat * cp_line)) : list (list nat * cp_line) := w0 :: ws.

Definition im2col_box_bytes (pixels : nat) : nat := (128 * pixels)%nat.

(** ** Protocol field projections
    Protocol checkers read these exact projections from [nvvm_op], matching
    the source-of-truth references rendered by [print_nvvm_op]. *)

Definition nvvm_op_wait_depth (op : nvvm_op) : option nat :=
  match op with
  | NvvmCpAsyncWaitGroup keep => Some keep
  | NvvmWgmmaWaitGroup keep => Some keep
  | NvvmCpAsyncBulkWaitGroup keep _ => Some keep
  | _ => None
  end.

Definition nvvm_op_bulk_wait_read_only (op : nvvm_op) : option bool :=
  match op with
  | NvvmCpAsyncBulkWaitGroup _ read_only => Some read_only
  | _ => None
  end.

Definition nvvm_op_mbar_ref (op : nvvm_op) : option mbar_ref :=
  match op with
  | NvvmMbarInit mbar _ _ => Some mbar
  | NvvmMbarArrive _ mbar _ => Some mbar
  | NvvmMbarArriveStage _ mbar _ _ => Some mbar
  | NvvmMbarArriveRemote mbar _ => Some mbar
  | NvvmMbarArriveRemoteWarps _ mbar _ _ _ _ => Some mbar
  | NvvmMbarArriveExpectTx mbar _ _ => Some mbar
  | NvvmMbarTryWaitParity mbar _ _ => Some mbar
  | NvvmMbarTryWaitParityConst mbar _ _ _ => Some mbar
  | NvvmCpAsyncBulkTensorLoad _ _ mbar _ _ _ => Some mbar
  | NvvmCpAsyncBulkTensorLoadOff _ _ _ _ mbar _ _ _ => Some mbar
  | NvvmCpAsyncBulkTensorLoadN _ _ _ mbar _ _ => Some mbar
  | NvvmTmaIm2colLoad _ _ mbar _ _ _ => Some mbar
  | _ => None
  end.

Definition nvvm_op_mbar_id (op : nvvm_op) : option nat :=
  option_map mr_id (nvvm_op_mbar_ref op).

Definition nvvm_op_mbar_init_count (op : nvvm_op) : option nat :=
  match op with
  | NvvmMbarInit _ _ expected_count => Some expected_count
  | _ => None
  end.

Definition nvvm_op_wgmma_acc (op : nvvm_op) : option acc_reg_ref :=
  match op with
  | NvvmWgmmaMmaAsync acc _ _ _ _ _ _ _ _ => Some acc
  | NvvmWgmmaMmaAsyncBf16 acc _ _ _ _ _ _ _ _ => Some acc
  | NvvmWgmmaMmaAsyncFp8 acc _ _ _ _ _ _ _ _ => Some acc
  | NvvmWgmmaMmaAsyncFp16 acc _ _ _ _ _ _ _ _ => Some acc
  | NvvmWgmmaMmaAsyncFp8Fmt _ _ acc _ _ _ _ _ _ _ _ => Some acc
  | NvvmWgmmaMmaAsyncDesc acc _ _ _ _ _ _ _ _ _ _ => Some acc
  | NvvmWgmmaMmaAsyncRs _ acc _ _ _ _ _ _ _ _ _ _ => Some acc
  | _ => None
  end.

Definition nvvm_op_wgmma_reg_group (op : nvvm_op) : option nat :=
  option_map arr_reg_group (nvvm_op_wgmma_acc op).

Definition nvvm_op_smem_slots (op : nvvm_op) : list smem_slot_ref :=
  match op with
  | NvvmCpAsyncSharedGlobal dst_slot _ _ _ _ => [dst_slot]
  | NvvmCpAsyncSharedGlobalN _ dst_slot _ _ => [dst_slot]
  | NvvmLdMatrix _ src_slot _ _ => [src_slot]
  | NvvmLdMatrixAt _ _ src_slot _ _ | NvvmSmemLoadAt _ _ src_slot _ | NvvmSmemVecLoadAt _ _ src_slot _
  | NvvmSmemLoadVec2At _ _ _ src_slot _ | NvvmSmemLoadVec4At _ _ _ _ _ src_slot _ => [src_slot]
  | NvvmSmemStoreN _ dst_slot _ _ | NvvmSmemVecStoreN _ dst_slot _ _ | NvvmSmemStoreVec2N _ dst_slot _ _
  | NvvmSmemStoreVec4N _ dst_slot _ _ | NvvmSmemStoreCondN _ _ dst_slot _ _
  | NvvmSmemStoreVec2At _ _ _ dst_slot _ | NvvmSmemStoreVec4At _ _ _ _ _ dst_slot _
  | NvvmStMatrixAt _ _ dst_slot _ _ => [dst_slot]
  | NvvmWgmmaMmaAsync _ desc_a desc_b _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncBf16 _ desc_a desc_b _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp8 _ desc_a desc_b _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp16 _ desc_a desc_b _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp8Fmt _ _ _ desc_a desc_b _ _ _ _ _ _ => [desc_a; desc_b]
  | NvvmWgmmaMmaAsyncDesc _ _ _ sa sb _ _ _ _ _ _ => [sa; sb]
  | NvvmWgmmaMmaAsyncRs _ _ _ _ _ _ _ _ sb _ _ _ => [sb]
  | NvvmSmemDescSw128 _ slot _ _ => [slot]
  | NvvmCpAsyncBulkTensorLoad smem_slot _ _ _ _ _ => [smem_slot]
  | NvvmCpAsyncBulkTensorLoadOff _ smem_slot _ _ _ _ _ _ => [smem_slot]
  | NvvmCpAsyncBulkTensorLoadN _ smem_slot _ _ _ _ => [smem_slot]
  | NvvmTmaIm2colLoad smem_slot _ _ _ _ _ => [smem_slot]
  | NvvmCpAsyncBulkTensorStore _ smem_slot _ => [smem_slot]
  | NvvmVoteStore _ bank _ _ => [bank]
  | NvvmVoteRead _ banks => map fst banks
  | _ => []
  end.

Definition nvvm_op_tx_bytes (op : nvvm_op) : option nat :=
  match op with
  | NvvmMbarArriveExpectTx _ _ tx_bytes => Some tx_bytes
  | NvvmCpAsyncBulkTensorLoad _ _ _ _ _ tma_box_bytes => Some tma_box_bytes
  | NvvmCpAsyncBulkTensorLoadOff _ _ _ _ _ _ _ tma_box_bytes => Some tma_box_bytes
  | NvvmCpAsyncBulkTensorLoadN _ _ _ _ s0 ss => Some (tma_subs_bytes (tma_sub_list s0 ss))
  | NvvmTmaIm2colLoad _ _ _ _ _ pixels => Some (im2col_box_bytes pixels)
  | _ => None
  end.

Definition nvvm_op_tma_box_bytes (op : nvvm_op) : nat :=
  match op with
  | NvvmCpAsyncBulkTensorLoad _ _ _ _ _ tma_box_bytes => tma_box_bytes
  | NvvmCpAsyncBulkTensorLoadOff _ _ _ _ _ _ _ tma_box_bytes => tma_box_bytes
  | NvvmCpAsyncBulkTensorLoadN _ _ _ _ s0 ss => tma_subs_bytes (tma_sub_list s0 ss)
  | NvvmTmaIm2colLoad _ _ _ _ _ pixels => im2col_box_bytes pixels
  | _ => 0%nat
  end.

Definition sum_tma_box_bytes (ops : list nvvm_op) : nat :=
  fold_right (fun op acc => (nvvm_op_tma_box_bytes op + acc)%nat) 0%nat ops.

Definition nvvm_op_named_barrier (op : nvvm_op) : option (nat * nat) :=
  match op with
  | NvvmNamedBarrier _ _ bar_id count => Some (bar_id, count)
  | _ => None
  end.

(** ** Mechanical MLIR pretty-printer (checked against the pinned LLVM 22.1.8
    [mlir-opt] by [test/nvvm_print_mlir_opt/run.sh])

    [print_nvvm_op_at sp spc mp op] prints [op] with every shared-memory slot
    operand rendered by [sp] (a [!llvm.ptr<3>] pointer, or an [i64] wgmma
    descriptor), every TMA cluster-space destination by [spc]
    ([!llvm.ptr<7>]), and every mbarrier operand by [mp].  The plain printer
    [print_nvvm_op] uses the refs' own SSA names; the kernel printer of
    [AsyncOpConsistency] passes the names of the address computations it
    prints for the loop iteration.  TMA loads carry their box byte count as a
    printed [kcert.box_bytes] attribute, so the expect-tx byte sum is checkable
    against the printed text. *)

Definition nvvm_box_bytes_attr (bytes : nat) : string :=
  " {kcert.box_bytes = " ++ nvvm_nat bytes ++ " : i64}".

(** The warp vote.  [NvvmVoteStore n bank warps pred], run by every thread of a
    role of [warps] warps: each warp takes [vote.sync all] of [pred] over all
    32 lanes, and its lane 0 stores the result, as 0 or 1, in word
    [(tid / 32) mod warps] of [bank].  A role is a run of consecutive warps,
    so its warps get distinct words whatever its first thread is. *)
Definition print_vote_store (n bank pred : string) (warps : nat) : string :=
  nvvm_join nvvm_newline
    [n ++ "_tid = nvvm.read.ptx.sreg.tid.x : i32";
     n ++ "_c0 = arith.constant 0 : i32";
     n ++ "_c5 = arith.constant 5 : i32";
     n ++ "_c31 = arith.constant 31 : i32";
     n ++ "_cw = arith.constant " ++ nvvm_nat warps ++ " : i32";
     n ++ "_full = arith.constant -1 : i32";
     n ++ "_lane = arith.andi " ++ n ++ "_tid, " ++ n ++ "_c31 : i32";
     n ++ "_warp = arith.shrui " ++ n ++ "_tid, " ++ n ++ "_c5 : i32";
     n ++ "_word = arith.remui " ++ n ++ "_warp, " ++ n ++ "_cw : i32";
     n ++ "_v = nvvm.vote.sync all " ++ n ++ "_full, " ++ pred ++ " -> i1";
     n ++ "_e = arith.extui " ++ n ++ "_v : i1 to i32";
     n ++ "_l0 = arith.cmpi eq, " ++ n ++ "_lane, " ++ n ++ "_c0 : i32";
     "scf.if " ++ n ++ "_l0 {";
     n ++ "_p = llvm.getelementptr " ++ bank ++ "[" ++ n ++ "_word] : (!llvm.ptr<3>, i32) -> !llvm.ptr<3>, i32";
     "llvm.store " ++ n ++ "_e, " ++ n ++ "_p : i32, !llvm.ptr<3>";
     "}"].

(** [NvvmVoteRead d banks]: [d] is the conjunction of the first [warps] words of
    every [(bank, warps)]. *)
Definition vote_read_words (banks : list (string * nat)) : list (string * nat) :=
  flat_map (fun b => map (fun w => (fst b, w)) (seq 0 (snd b))) banks.

Fixpoint print_vote_words (d acc : string) (k : nat) (words : list (string * nat)) : string :=
  match words with
  | [] => d ++ " = arith.cmpi ne, " ++ acc ++ ", " ++ d ++ "_zero : i32"
  | (bank, w) :: rest =>
      let q := d ++ "_" ++ nvvm_nat k in
      q ++ "_p = llvm.getelementptr " ++ bank ++ "[" ++ nvvm_nat w ++
        "] : (!llvm.ptr<3>) -> !llvm.ptr<3>, i32" ++ nvvm_newline ++
      q ++ "_f = llvm.load " ++ q ++ "_p : !llvm.ptr<3> -> i32" ++ nvvm_newline ++
      q ++ "_a = arith.andi " ++ acc ++ ", " ++ q ++ "_f : i32" ++ nvvm_newline ++
      print_vote_words d (q ++ "_a") (S k) rest
  end.

Definition print_vote_read (d : string) (banks : list (string * nat)) : string :=
  d ++ "_zero = arith.constant 0 : i32" ++ nvvm_newline ++
  d ++ "_one = arith.constant 1 : i32" ++ nvvm_newline ++
  print_vote_words d (d ++ "_one") 0 (vote_read_words banks).

(** One printed copy line [j] of [NvvmCpAsyncSharedGlobalN tag dst lines cache]:
    the clamp constants, the clamped offset and the line's pointer
    ([print_cp_clamp]), then the copy itself ([print_cp_copy]). *)
Definition cp_line_name (tag : string) (j : nat) : string := tag ++ "_" ++ nvvm_nat j.

Definition print_cp_clamp (tag dst : string) (j : nat) (l : cp_line) : string :=
  let q := cp_line_name tag j in
  nvvm_join nvvm_newline
    [q ++ "_cap = arith.constant " ++ nvvm_nat (l.(cl_span) - l.(cl_bytes)) ++ " : i64";
     q ++ "_msk = arith.constant -" ++ nvvm_nat l.(cl_bytes) ++ " : i64";
     q ++ "_cb = arith.constant " ++ nvvm_nat l.(cl_base) ++ " : i64";
     q ++ "_m = arith.minui " ++ l.(cl_off) ++ ", " ++ q ++ "_cap : i64";
     q ++ "_a = arith.andi " ++ q ++ "_m, " ++ q ++ "_msk : i64";
     q ++ "_o = arith.addi " ++ q ++ "_a, " ++ q ++ "_cb : i64";
     q ++ "_p = llvm.getelementptr " ++ dst ++ "[" ++ q ++ "_o] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8"].

Definition print_cp_one (p src : string) (bytes : nat) (cache : string) (pred : option string) : string :=
  match pred with
  | Some sz =>
      "nvvm.cp.async.shared.global " ++ p ++ ", " ++ src ++ ", " ++ nvvm_nat bytes ++
      ", cache = " ++ cache ++ ", " ++ sz ++ " : !llvm.ptr<3>, !llvm.ptr<1>, i32"
  | None =>
      "nvvm.cp.async.shared.global " ++ p ++ ", " ++ src ++ ", " ++ nvvm_nat bytes ++
      ", cache = " ++ cache ++ " : !llvm.ptr<3>, !llvm.ptr<1>"
  end.

(** Word [u] of a split line: the pointer [4 u] bytes past the clamped pointer, and
    the 4-byte copy of the word's source there. *)
Definition cp_word_name (q : string) (u : nat) : string := q ++ "_w" ++ nvvm_nat u ++ "_p".

Definition print_cp_word (q cache : string) (u : nat) (w : string * option string) : string :=
  cp_word_name q u ++ " = llvm.getelementptr " ++ q ++ "_p[" ++ nvvm_nat (4 * u) ++
  "] : (!llvm.ptr<3>) -> !llvm.ptr<3>, i8" ++ nvvm_newline ++
  print_cp_one (cp_word_name q u) (fst w) 4 cache (snd w).

Definition print_cp_words (q cache : string) (ws : list (string * option string)) : string :=
  nvvm_join nvvm_newline (map (fun uw => print_cp_word q cache (fst uw) (snd uw)) (combine (seq 0 (List.length ws)) ws)).

Definition print_cp_copy (tag cache : string) (j : nat) (l : cp_line) : string :=
  let q := cp_line_name tag j in
  match l.(cl_words) with
  | [] => print_cp_one (q ++ "_p") l.(cl_src) l.(cl_bytes) cache l.(cl_pred)
  | ws => print_cp_words q cache ws
  end.

Definition print_cp_line_body (tag dst cache : string) (j : nat) (l : cp_line) : string :=
  print_cp_clamp tag dst j l ++ nvvm_newline ++ print_cp_copy tag cache j l.

Definition print_cp_line (tag dst cache : string) (j : nat) (l : cp_line) : string :=
  let body := print_cp_line_body tag dst cache j l in
  match l.(cl_guard) with
  | Some g => "scf.if " ++ g ++ " {" ++ nvvm_newline ++ body ++ nvvm_newline ++ "}"
  | None => body
  end.

Definition print_cp_lines (tag dst cache : string) (lines : list cp_line) : string :=
  nvvm_join nvvm_newline
    (map (fun jl => print_cp_line tag dst cache (fst jl) (snd jl)) (combine (seq 0 (List.length lines)) lines)).

(** Review 029 Q3: the printed copies are a map over the line list, one per
    line, in order: line [j] of the list is printed as piece [j], which ends
    with the [cp.async] of that line's source, size and zero-fill size into
    the line's own clamped pointer (optionally wrapped in [scf.if] when
    [cl_guard] is set). *)
Theorem print_cp_lines_map : forall tag dst cache lines,
  let pieces := map (fun jl => print_cp_line tag dst cache (fst jl) (snd jl)) (combine (seq 0 (List.length lines)) lines) in
  print_cp_lines tag dst cache lines = nvvm_join nvvm_newline pieces /\
  List.length pieces = List.length lines /\
  forall j l, nth_error lines j = Some l ->
    nth_error pieces j = Some (print_cp_line tag dst cache j l).
Proof.
  intros tag dst cache lines pieces. split; [reflexivity|]. split.
  - unfold pieces. rewrite length_map, length_combine, length_seq. apply Nat.min_id.
  - intros j l H. unfold pieces. rewrite nth_error_map.
    assert (E : forall k ls, nth_error ls j = Some l -> nth_error (combine (seq k (List.length ls)) ls) j = Some (k + j, l)).
    { clear. induction j as [|j IH]; intros k [|x ls] H; cbn in H; try discriminate.
      - injection H as ->. cbn. rewrite Nat.add_0_r. reflexivity.
      - cbn. rewrite (IH (S k) ls H). f_equal. f_equal. lia. }
    rewrite (E 0 lines H). reflexivity.
Qed.

Lemma nth_error_combine_seq : forall (A : Type) j (l : A) k ls, nth_error ls j = Some l ->
  nth_error (combine (seq k (List.length ls)) ls) j = Some (k + j, l).
Proof.
  intros A j l. induction j as [|j IH]; intros k [|x ls] H; cbn in H; try discriminate.
  - injection H as ->. cbn. rewrite Nat.add_0_r. reflexivity.
  - cbn. rewrite (IH (S k) ls H). f_equal. f_equal. lia.
Qed.

(** Review 034 Q2: a split line prints its 16-byte clamp once, then one piece per
    word, in order: word [u] of [cl_words] is printed as piece [u], the pointer
    [4 u] bytes past the clamped pointer and the 4-byte copy of that word's
    source and zero-fill size there. *)
Theorem print_cp_split_line : forall tag dst cache j l, cl_words l <> [] ->
  let q := cp_line_name tag j in
  let pieces := map (fun uw => print_cp_word q cache (fst uw) (snd uw))
                    (combine (seq 0 (List.length (cl_words l))) (cl_words l)) in
  print_cp_line_body tag dst cache j l = print_cp_clamp tag dst j l ++ nvvm_newline ++ nvvm_join nvvm_newline pieces /\
  List.length pieces = List.length (cl_words l) /\
  forall u w, nth_error (cl_words l) u = Some w ->
    nth_error pieces u = Some
      (cp_word_name q u ++ " = llvm.getelementptr " ++ q ++ "_p[" ++ nvvm_nat (4 * u) ++
       "] : (!llvm.ptr<3>) -> !llvm.ptr<3>, i8" ++ nvvm_newline ++
       print_cp_one (cp_word_name q u) (fst w) 4 cache (snd w))%string.
Proof.
  intros tag dst cache j l Hw q pieces. split; [|split].
  - unfold print_cp_line_body, print_cp_copy. destruct (cl_words l) as [|w ws] eqn:E; [contradiction|]. reflexivity.
  - unfold pieces. rewrite length_map, length_combine, length_seq. apply Nat.min_id.
  - intros u w H. unfold pieces. rewrite nth_error_map, (nth_error_combine_seq _ u w 0 _ H). reflexivity.
Qed.

(** Group 8 printing helpers.  [vreg n] is the primitive value [%v<n>] ([loop_val]). *)
Definition vreg (n : nat) : string := "%v" ++ nvvm_nat n.

(** Word [j] of a staging store: the clamp of its line, then the [i32] store there. *)
Definition print_store_word (tag dst : string) (j : nat) (w : nat * cp_line) : string :=
  print_cp_clamp tag dst j (snd w) ++ nvvm_newline ++
  "llvm.store " ++ vreg (fst w) ++ ", " ++ cp_line_name tag j ++ "_p : i32, !llvm.ptr<3>".

(** The [wgmma] accumulator type: [n / 2] [f32] values, the type [NvvmWgmmaMmaAsync] prints. *)
Definition wg_acc_type (n : nat) : string := nvvm_repeat_type "f32" (n / 2).

(** Value [j] of an [NvvmWgmmaAccRead]. *)
Definition print_acc_value (src : string) (n : nat) (jd : nat * nat) : string :=
  vreg (snd jd) ++ " = llvm.extractvalue " ++ src ++ "[" ++ nvvm_nat (fst jd) ++ "] : " ++ wg_acc_type n.
Definition print_acc_read (src : string) (n : nat) (dsts : list nat) : string :=
  nvvm_join nvvm_newline (map (print_acc_value src n) (combine (seq 0 (List.length dsts)) dsts)).

(** The stores of an [NvvmSmemStoreN]: word [j] of the entry list printed as piece [j]. *)
Definition print_store_words (tag dst : string) (words : list (nat * cp_line)) : string :=
  nvvm_join nvvm_newline
    (map (fun jw => print_store_word tag dst (fst jw) (snd jw)) (combine (seq 0 (List.length words)) words)).

(** As [print_cp_lines_map] for [NvvmCpAsyncSharedGlobalN] (review 029 Q3): the printed stores are a map over
    the entry list, one per entry, in order: entry [j] is printed as piece [j], the clamp of its line and the
    [i32] store of its value into the line's own clamped pointer. *)
Theorem print_store_words_map : forall tag dst words,
  let pieces := map (fun jw => print_store_word tag dst (fst jw) (snd jw)) (combine (seq 0 (List.length words)) words) in
  print_store_words tag dst words = nvvm_join nvvm_newline pieces /\
  List.length pieces = List.length words /\
  forall j w, nth_error words j = Some w ->
    nth_error pieces j = Some (print_store_word tag dst j w).
Proof.
  intros tag dst words pieces. split; [reflexivity|]. split.
  - unfold pieces. rewrite length_map, length_combine, length_seq. apply Nat.min_id.
  - intros j w H. unfold pieces. rewrite nth_error_map, (nth_error_combine_seq _ j w 0 words H). reflexivity.
Qed.


Definition print_unpack (tag ty : string) (dsts : list nat) : string :=
  String.concat "" (map (fun jd => nvvm_newline ++ vreg (snd jd) ++ " = llvm.extractvalue " ++ tag ++ "[" ++
                                   nvvm_nat (fst jd) ++ "] : " ++ nvvm_repeat_type ty (List.length dsts))
                        (combine (seq 0 (List.length dsts)) dsts)).

Definition ldm_attrs (trans : bool) : string :=
  " {eltType = #nvvm.ld_st_matrix_elt_type<b16>, layout = #nvvm.mma_layout<" ++
  (if trans then "col" else "row") ++
  ">, num = 4 : i32, shape = #nvvm.ld_st_matrix_shape<m = 8, n = 8>} : (!llvm.ptr<3>) -> " ++
  nvvm_repeat_type "i32" 4.

Definition mma_attrs (shape dtype : string) : string :=
  " {layoutA = #nvvm.mma_layout<row>, layoutB = #nvvm.mma_layout<col>, " ++
  "multiplicandAPtxType = #nvvm.mma_type<" ++ dtype ++
  ">, multiplicandBPtxType = #nvvm.mma_type<" ++ dtype ++
  ">, shape = #nvvm.shape<" ++ shape ++
  ">} : (i32, i32, f32) -> !llvm.struct<(f32, f32, f32, f32)>".

Definition global_ptr_elem_type (mty : normalized_type) : string :=
  match mty with
  | NormalizedFloatingMemref Binary32 _ _ _ => "f32"
  | _ => "i8"
  end.

Definition print_global_ptr (elem_gep : bool) (dst mref : nat) (mty : normalized_type) (mtext : string) (off : nat) : string :=
  let q := vreg dst in
  let ety := if elem_gep then global_ptr_elem_type mty else "i8" in
  q ++ "_x = memref.extract_aligned_pointer_as_index " ++ vreg mref ++ " : " ++ mtext ++ " -> index" ++ nvvm_newline ++
  q ++ "_i = arith.index_cast " ++ q ++ "_x : index to i64" ++ nvvm_newline ++
  q ++ "_b = llvm.inttoptr " ++ q ++ "_i : i64 to !llvm.ptr<1>" ++ nvvm_newline ++
  q ++ " = llvm.getelementptr " ++ q ++ "_b[" ++ vreg off ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, " ++ ety.

Definition vec_type (n : nat) : string := "vector<" ++ nvvm_nat n ++ "xf32>".

Definition print_global_vec_store (tag : string) (vals : list nat) (mref : nat) (mtext : string) (ix align : nat) : string :=
  tag ++ " = vector.from_elements " ++ nvvm_join ", " (map vreg vals) ++ " : " ++ vec_type (List.length vals) ++
  nvvm_newline ++
  "vector.store " ++ tag ++ ", " ++ vreg mref ++ "[" ++ vreg ix ++ "] {alignment = " ++ nvvm_nat align ++
  "} : " ++ mtext ++ ", " ++ vec_type (List.length vals).

Definition print_global_vec_load (tag : string) (dsts : list nat) (mref : nat) (mtext : string) (ix align : nat) : string :=
  let vty := vec_type (List.length dsts) in
  tag ++ " = vector.load " ++ vreg mref ++ "[" ++ vreg ix ++ "] {alignment = " ++ nvvm_nat align ++
  "} : " ++ mtext ++ ", " ++ vty ++
  String.concat "" (map (fun jd => nvvm_newline ++ vreg (snd jd) ++ " = vector.extract " ++ tag ++ "[" ++
                                   nvvm_nat (fst jd) ++ "] : f32 from " ++ vty)
                        (combine (seq 0 (List.length dsts)) dsts)).

Definition print_global_select_vec_load4 (tag : string) (dsts : list nat)
    (c_hi c_lo m0 m1 m2 m3 : nat) (mtext : string) (ix align : nat) : string :=
  let vty := vec_type (List.length dsts) in
  let ext_ptr (k : string) (m : nat) : string :=
    tag ++ "_i" ++ k ++ " = memref.extract_aligned_pointer_as_index " ++ vreg m ++ " : " ++ mtext ++ " -> index" ++ nvvm_newline ++
    tag ++ "_a" ++ k ++ " = arith.index_cast " ++ tag ++ "_i" ++ k ++ " : index to i64" ++ nvvm_newline ++
    tag ++ "_p" ++ k ++ " = llvm.inttoptr " ++ tag ++ "_a" ++ k ++ " : i64 to !llvm.ptr<1>" in
  ext_ptr "0" m0 ++ nvvm_newline ++
  ext_ptr "1" m1 ++ nvvm_newline ++
  ext_ptr "2" m2 ++ nvvm_newline ++
  ext_ptr "3" m3 ++ nvvm_newline ++
  tag ++ "_pe = llvm.select " ++ vreg c_lo ++ ", " ++ tag ++ "_p0, " ++ tag ++ "_p1 : i1, !llvm.ptr<1>" ++ nvvm_newline ++
  tag ++ "_po = llvm.select " ++ vreg c_lo ++ ", " ++ tag ++ "_p2, " ++ tag ++ "_p3 : i1, !llvm.ptr<1>" ++ nvvm_newline ++
  tag ++ "_ps = llvm.select " ++ vreg c_hi ++ ", " ++ tag ++ "_pe, " ++ tag ++ "_po : i1, !llvm.ptr<1>" ++ nvvm_newline ++
  tag ++ "_ix = arith.index_cast " ++ vreg ix ++ " : index to i64" ++ nvvm_newline ++
  tag ++ "_gp = llvm.getelementptr " ++ tag ++ "_ps[" ++ tag ++ "_ix] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, f32" ++ nvvm_newline ++
  tag ++ "_v = llvm.load " ++ tag ++ "_gp {alignment = " ++ nvvm_nat align ++ " : i64} : !llvm.ptr<1> -> " ++ vty ++
  String.concat "" (map (fun jd => nvvm_newline ++ vreg (snd jd) ++ " = vector.extract " ++ tag ++ "_v[" ++
                                   nvvm_nat (fst jd) ++ "] : f32 from " ++ vty)
                        (combine (seq 0 (List.length dsts)) dsts)).

Definition print_smem_vec_load (tag dst_ptr : string) (dsts : list nat) (l : cp_line) : string :=
  let vty := vec_type (List.length dsts) in
  print_cp_clamp tag dst_ptr 0 l ++ nvvm_newline ++
  tag ++ "_v = llvm.load " ++ cp_line_name tag 0 ++ "_p {alignment = 16 : i64} : !llvm.ptr<3> -> " ++ vty ++
  String.concat "" (map (fun jd => nvvm_newline ++ vreg (snd jd) ++ " = vector.extract " ++ tag ++ "_v[" ++
                                   nvvm_nat (fst jd) ++ "] : f32 from " ++ vty)
                        (combine (seq 0 (List.length dsts)) dsts)).

Definition print_store_vec4 (tag dst : string) (j : nat) (w : list nat * cp_line) : string :=
  let q := cp_line_name tag j in
  let vty := vec_type (List.length (fst w)) in
  print_cp_clamp tag dst j (snd w) ++ nvvm_newline ++
  q ++ "_v = vector.from_elements " ++ nvvm_join ", " (map vreg (fst w)) ++ " : " ++ vty ++ nvvm_newline ++
  "llvm.store " ++ q ++ "_v, " ++ q ++ "_p {alignment = 16 : i64} : " ++ vty ++ ", !llvm.ptr<3>".

Definition print_store_vecs (tag dst : string) (words : list (list nat * cp_line)) : string :=
  nvvm_join nvvm_newline
    (map (fun jw => print_store_vec4 tag dst (fst jw) (snd jw)) (combine (seq 0 (List.length words)) words)).

Definition print_global_aligned16 (tag : string) (dst mref : nat) (mtext : string) : string :=
  tag ++ "_x = memref.extract_aligned_pointer_as_index " ++ vreg mref ++ " : " ++ mtext ++ " -> index" ++ nvvm_newline ++
  tag ++ "_m = arith.constant 15 : index" ++ nvvm_newline ++
  tag ++ "_z = arith.constant 0 : index" ++ nvvm_newline ++
  tag ++ "_r = arith.andi " ++ tag ++ "_x, " ++ tag ++ "_m : index" ++ nvvm_newline ++
  vreg dst ++ " = arith.cmpi eq, " ++ tag ++ "_r, " ++ tag ++ "_z : index".

Definition print_tma_sub_load (tag sp_slot tmap_ptr mp_mbar : string) (j : nat) (sub : nat * list string * nat) : string :=
  let '(off, coords, bytes) := sub in
  let q := tag ++ "_" ++ nvvm_nat j in
  q ++ "_p = llvm.getelementptr " ++ sp_slot ++ "[" ++ nvvm_nat off ++ "] : (!llvm.ptr<3>) -> !llvm.ptr<3>, i8" ++ nvvm_newline ++
  q ++ "_c = llvm.addrspacecast " ++ q ++ "_p : !llvm.ptr<3> to !llvm.ptr<7>" ++ nvvm_newline ++
  "nvvm.cp.async.bulk.tensor.shared.cluster.global " ++ q ++ "_c, " ++ tmap_ptr ++ ", " ++
  mp_mbar ++ ", box[" ++ nvvm_join ", " coords ++ "]" ++ nvvm_box_bytes_attr bytes ++ " : !llvm.ptr<7>, !llvm.ptr".

Definition print_wgmma_rs (tag : string) (acc : acc_reg_ref) (a0 a1 a2 a3 db_reg one_reg m n k : nat) : string :=
  let nr := (n / 2)%nat in
  let dtype := nvvm_repeat_type "f32" nr in
  let e i := tag ++ "_e" ++ nvvm_nat i in
  nvvm_join nvvm_newline
    (map (fun i => e i ++ " = llvm.extractvalue " ++ acc.(arr_acc_ssa) ++ "[" ++ nvvm_nat i ++ "] : " ++ dtype)
         (seq 0 nr)) ++ nvvm_newline ++
  acc.(arr_dst_ssa) ++ " = llvm.inline_asm has_side_effects ""{ .reg .pred p; setp.ne.b32 p, $" ++
  nvvm_nat (2 * nr + 5) ++ ", 0; wgmma.mma_async.sync.aligned.m" ++ nvvm_nat m ++ "n" ++ nvvm_nat n ++
  "k" ++ nvvm_nat k ++ ".f32.tf32.tf32 {" ++
  nvvm_join ", " (map (fun i => "$" ++ nvvm_nat i) (seq 0 nr)) ++ "}, {$" ++
  nvvm_nat (2 * nr) ++ ", $" ++ nvvm_nat (2 * nr + 1) ++ ", $" ++ nvvm_nat (2 * nr + 2) ++ ", $" ++
  nvvm_nat (2 * nr + 3) ++ "}, $" ++ nvvm_nat (2 * nr + 4) ++ ", p, 1, 1; }"", """ ++
  nvvm_join "," (repeat "=f" nr ++ map nvvm_nat (seq 0 nr) ++ ["r"; "r"; "r"; "r"; "l"; "r"]) ++ """ " ++
  nvvm_join ", " (map e (seq 0 nr) ++ [vreg a0; vreg a1; vreg a2; vreg a3; vreg db_reg; vreg one_reg]) ++
  " : (" ++ nvvm_join ", " (repeat "f32" nr ++ ["i32"; "i32"; "i32"; "i32"; "i64"; "i32"]) ++ ") -> " ++ dtype.

Definition print_stmatrix_at (tag dst : string) (srcs : list nat) (l : cp_line) (trans : bool) : string :=
  let q := cp_line_name tag 0 in
  let n := List.length srcs in
  let tr := if trans then ".trans" else "" in
  let regs := nvvm_join ", " (map (fun i => "$" ++ nvvm_nat (S i)) (seq 0 n)) in
  let cons := nvvm_join "," ("r" :: repeat "r" n ++ ["~{memory}"]) in
  let args := nvvm_join ", " ((q ++ "_a32") :: map vreg srcs) in
  let tys := nvvm_join ", " ("i32" :: repeat "i32" n) in
  print_cp_clamp tag dst 0 l ++ nvvm_newline ++
  q ++ "_a32 = llvm.ptrtoint " ++ q ++ "_p : !llvm.ptr<3> to i32" ++ nvvm_newline ++
  "llvm.inline_asm has_side_effects ""stmatrix.sync.aligned.m8n8.x" ++ nvvm_nat n ++ tr ++
  ".shared.b16 [$0], {" ++ regs ++ "};"", """ ++ cons ++ """ " ++ args ++ " : (" ++ tys ++ ") -> ()".

Definition print_nvvm_op_at_gep (elem_gep : bool) (sp spc : smem_slot_ref -> string)
    (mp : mbar_ref -> string) (op : nvvm_op) : string :=
  match op with
  | NvvmCpAsyncSharedGlobal dst_slot src_ptr bytes cache pred_bytes =>
      match pred_bytes with
      | Some sz =>
          "nvvm.cp.async.shared.global " ++ sp dst_slot ++ ", " ++
          src_ptr ++ ", " ++ nvvm_nat bytes ++ ", cache = " ++ cache ++ ", " ++
          sz ++ " : !llvm.ptr<3>, !llvm.ptr<1>, i32"
      | None =>
          "nvvm.cp.async.shared.global " ++ sp dst_slot ++ ", " ++
          src_ptr ++ ", " ++ nvvm_nat bytes ++ ", cache = " ++ cache ++
          " : !llvm.ptr<3>, !llvm.ptr<1>"
      end
  | NvvmCpAsyncSharedGlobalN tag dst_slot lines cache =>
      print_cp_lines tag (sp dst_slot) cache lines
  | NvvmCpAsyncCommitGroup =>
      "nvvm.cp.async.commit.group"
  | NvvmCpAsyncWaitGroup keep =>
      "nvvm.cp.async.wait.group " ++ nvvm_nat keep
  | NvvmLdMatrix dst src_slot num trans =>
      let layout := if trans then "col" else "row" in
      dst ++ " = nvvm.ldmatrix " ++ sp src_slot ++
      " {eltType = #nvvm.ld_st_matrix_elt_type<b16>, layout = #nvvm.mma_layout<" ++
      layout ++ ">, num = " ++ nvvm_nat num ++
      " : i32, shape = #nvvm.ld_st_matrix_shape<m = 8, n = 8>} : (!llvm.ptr<3>) -> " ++
      nvvm_repeat_type "i32" num
  | NvvmMmaSync dst a b c shape dtype =>
      dst ++ " = nvvm.mma.sync A[" ++ nvvm_join ", " a ++
      "] B[" ++ nvvm_join ", " b ++ "] C[" ++ nvvm_join ", " c ++
      "] {layoutA = #nvvm.mma_layout<row>, layoutB = #nvvm.mma_layout<col>, " ++
      "multiplicandAPtxType = #nvvm.mma_type<" ++ dtype ++
      ">, multiplicandBPtxType = #nvvm.mma_type<" ++ dtype ++
      ">, shape = #nvvm.shape<" ++ shape ++
      ">} : (i32, i32, f32) -> !llvm.struct<(f32, f32, f32, f32)>"
  | NvvmVoteSync dst mode mask pred =>
      dst ++ " = nvvm.vote.sync " ++ mode ++ " " ++ mask ++ ", " ++ pred ++ " -> i1"
  | NvvmWgmmaFenceAligned =>
      "nvvm.wgmma.fence.aligned"
  | NvvmWgmmaMmaAsync acc desc_a desc_b m n k scale_d scale_a scale_b =>
      let st := nvvm_repeat_type "f32" (n / 2)%nat in
      acc.(arr_dst_ssa) ++ " = nvvm.wgmma.mma_async " ++
      sp desc_a ++ ", " ++ sp desc_b ++ ", " ++
      acc.(arr_acc_ssa) ++ ", #nvvm.shape<m = " ++ nvvm_nat m ++ ", n = " ++
      nvvm_nat n ++ ", k = " ++ nvvm_nat k ++ ">, D [<f32>, #nvvm.wgmma_scale_out<" ++
      nvvm_wgmma_scale_out scale_d ++ ">], A [<tf32>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_a ++ ">, <row>], B [<tf32>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_b ++ ">, <col>] : " ++ st ++ " -> " ++ st
  | NvvmWgmmaCommitGroup =>
      "nvvm.wgmma.commit.group.sync.aligned"
  | NvvmWgmmaWaitGroup keep =>
      "nvvm.wgmma.wait.group.sync.aligned " ++ nvvm_nat keep
  | NvvmMbarInit mbar count_ssa _ =>
      "nvvm.mbarrier.init " ++ mp mbar ++ ", " ++ count_ssa ++
      " : !llvm.ptr<3>, i32"
  | NvvmMbarArrive dst_tok mbar count_ssa =>
      match count_ssa with
      | None =>
          dst_tok ++ " = nvvm.mbarrier.arrive " ++ mp mbar ++
          " : !llvm.ptr<3> -> i64"
      | Some cnt =>
          dst_tok ++ " = nvvm.mbarrier.arrive " ++ mp mbar ++ ", " ++
          cnt ++ " : !llvm.ptr<3> -> i64"
      end
  | NvvmMbarArriveRemote mbar count_ssa =>
      match count_ssa with
      | None =>
          "nvvm.mbarrier.arrive " ++ mp mbar ++ " : !llvm.ptr<7>"
      | Some cnt =>
          "nvvm.mbarrier.arrive " ++ mp mbar ++ ", " ++ cnt ++
          " : !llvm.ptr<7>"
      end
  | NvvmMbarArriveExpectTx mbar tx_ssa _ =>
      "nvvm.mbarrier.arrive.expect_tx " ++ mp mbar ++ ", " ++
      tx_ssa ++ " : !llvm.ptr<3>, i32"
  | NvvmMbarTryWaitParity mbar parity_ssa ticks_ssa =>
      "nvvm.mbarrier.try_wait.parity " ++ mp mbar ++ ", " ++
      parity_ssa ++ ", " ++ ticks_ssa ++ " : !llvm.ptr<3>, i32, i32"
  | NvvmFenceMbarInit =>
      "nvvm.fence.mbarrier.init"
  | NvvmCpAsyncBulkTensorLoad smem_slot tmap_ptr mbar coords multicast_mask tma_box_bytes =>
      "nvvm.cp.async.bulk.tensor.shared.cluster.global " ++
      spc smem_slot ++ ", " ++ tmap_ptr ++ ", " ++
      mp mbar ++ ", box[" ++ nvvm_join ", " coords ++ "]" ++
      (match multicast_mask with
       | Some m => " multicast_mask = " ++ m
       | None => ""
       end) ++ nvvm_box_bytes_attr tma_box_bytes ++ " : !llvm.ptr<7>, !llvm.ptr"
  | NvvmCpAsyncBulkTensorStore tmap_ptr smem_slot coords =>
      "nvvm.cp.async.bulk.tensor.global.shared.cta " ++ tmap_ptr ++ ", " ++
      sp smem_slot ++ ", box[" ++ nvvm_join ", " coords ++
      "] : !llvm.ptr, !llvm.ptr<3>"
  | NvvmCpAsyncBulkCommitGroup =>
      "nvvm.cp.async.bulk.commit.group"
  | NvvmCpAsyncBulkWaitGroup keep read_only =>
      "nvvm.cp.async.bulk.wait_group " ++ nvvm_nat keep ++
      (if read_only then " {read}" else "")
  | NvvmFenceProxyAsync space =>
      "nvvm.fence.proxy {kind = #nvvm.proxy_kind<async.shared>, space = #nvvm.shared_space<" ++
      space ++ ">}"
  | NvvmNamedBarrier id_ssa count_ssa _ _ =>
      "nvvm.barrier id = " ++ id_ssa ++ " number_of_threads = " ++ count_ssa
  | NvvmBarWarpSync mask =>
      "nvvm.bar.warp.sync " ++ mask ++ " : i32"
  | NvvmSetMaxRegister action count =>
      "nvvm.setmaxregister " ++ action ++ " " ++ nvvm_nat count
  | NvvmDynamicSharedMemory dst =>
      dst ++ " = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>"
  | NvvmInlineAsmStoreCs ptr vals =>
      "llvm.inline_asm has_side_effects ""st.global.cs.v4.b32 [$0], {$1, $2, $3, $4};"", " ++
      """l,r,r,r,r,~{memory}"" " ++ ptr ++ ", " ++ nvvm_join ", " vals ++
      " : (!llvm.ptr<1>, i32, i32, i32, i32) -> ()"
  | NvvmClusterArrive =>
      "nvvm.cluster.arrive"
  | NvvmClusterWait =>
      "nvvm.cluster.wait"
  | NvvmMapa dst ptr rank =>
      dst ++ " = nvvm.mapa " ++ ptr ++ ", " ++ rank ++ " : !llvm.ptr<3> -> !llvm.ptr<7>"
  | NvvmClusterCtaRank dst =>
      dst ++ " = nvvm.read.ptx.sreg.cluster.ctarank : i32"
  | NvvmVoteStore n bank warps pred => print_vote_store n (sp bank) pred warps
  | NvvmVoteRead dst banks => print_vote_read dst (map (fun b => (sp (fst b), snd b)) banks)
  | NvvmTmaIm2colLoad smem_slot tmap_ptr mbar coords offsets pixels =>
      "nvvm.cp.async.bulk.tensor.shared.cluster.global " ++
      spc smem_slot ++ ", " ++ tmap_ptr ++ ", " ++
      mp mbar ++ ", box[" ++ nvvm_join ", " coords ++ "] im2col[" ++ nvvm_join ", " offsets ++
      "] {mode = #nvvm.tma_load_mode<im2col>, kcert.box_bytes = " ++ nvvm_nat (im2col_box_bytes pixels) ++
      " : i64} : !llvm.ptr<7>, !llvm.ptr"
  | NvvmLdMatrixAt tag dsts src_slot l trans =>
      print_cp_clamp tag (sp src_slot) 0 l ++ nvvm_newline ++
      tag ++ "_s = nvvm.ldmatrix " ++ cp_line_name tag 0 ++ "_p" ++ ldm_attrs trans ++
      print_unpack (tag ++ "_s") "i32" dsts
  | NvvmMmaSyncU tag dsts a b c shape dtype =>
      tag ++ "_s = nvvm.mma.sync A[" ++ nvvm_join ", " (map vreg a) ++
      "] B[" ++ nvvm_join ", " (map vreg b) ++ "] C[" ++ nvvm_join ", " (map vreg c) ++ "]" ++
      mma_attrs shape dtype ++ print_unpack (tag ++ "_s") "f32" dsts
  | NvvmGlobalPtr dst mref mty mtext off => print_global_ptr elem_gep dst mref mty mtext off
  | NvvmSmemLoadAt tag dst src_slot l =>
      print_cp_clamp tag (sp src_slot) 0 l ++ nvvm_newline ++
      vreg dst ++ " = llvm.load " ++ cp_line_name tag 0 ++ "_p : !llvm.ptr<3> -> i32"
  | NvvmSmemStoreN tag dst_slot w0 ws =>
      print_store_words tag (sp dst_slot) (smem_store_words w0 ws)
  | NvvmWgmmaAccZero dst n _ => dst ++ " = llvm.mlir.zero : " ++ wg_acc_type n
  | NvvmWgmmaAccRead src n _ d0 ds => print_acc_read src n (d0 :: ds)
  | NvvmGlobalVecStore tag vals mref _ mtext ix align => print_global_vec_store tag vals mref mtext ix align
  | NvvmHwExpF32 dst src =>
      vreg dst ++ "_hwl = ""arith.constant""() <{value = 0x3FB8AA3B : f32}> : () -> (f32)" ++ nvvm_newline ++
      vreg dst ++ "_hwt = ""arith.mulf""(" ++ vreg src ++ ", " ++ vreg dst ++ "_hwl) : (f32, f32) -> (f32)" ++ nvvm_newline ++
      vreg dst ++ " = llvm.inline_asm ""ex2.approx.f32 $0, $1;"", ""=f,f"" " ++ vreg dst ++ "_hwt : (f32) -> f32"
  | NvvmHwDivF32 dst num den =>
      vreg dst ++ "_hwr = llvm.inline_asm ""rcp.approx.f32 $0, $1;"", ""=f,f"" " ++ vreg den ++ " : (f32) -> f32" ++ nvvm_newline ++
      vreg dst ++ " = ""arith.mulf""(" ++ vreg num ++ ", " ++ vreg dst ++ "_hwr) : (f32, f32) -> (f32)"
  | NvvmShflBflyF32 dst src delta =>
      vreg dst ++ "_sm = ""arith.constant""() <{value = -1 : i32}> : () -> (i32)" ++ nvvm_newline ++
      vreg dst ++ "_sd = ""arith.constant""() <{value = " ++ nvvm_nat delta ++ " : i32}> : () -> (i32)" ++ nvvm_newline ++
      vreg dst ++ "_sc = ""arith.constant""() <{value = 31 : i32}> : () -> (i32)" ++ nvvm_newline ++
      vreg dst ++ " = nvvm.shfl.sync bfly " ++ vreg dst ++ "_sm, " ++ vreg src ++ ", " ++
      vreg dst ++ "_sd, " ++ vreg dst ++ "_sc : f32 -> f32"
  | NvvmWgmmaMmaAsyncBf16 acc desc_a desc_b m n k scale_d scale_a scale_b =>
      let st := nvvm_repeat_type "f32" (n / 2)%nat in
      acc.(arr_dst_ssa) ++ " = nvvm.wgmma.mma_async " ++
      sp desc_a ++ ", " ++ sp desc_b ++ ", " ++
      acc.(arr_acc_ssa) ++ ", #nvvm.shape<m = " ++ nvvm_nat m ++ ", n = " ++
      nvvm_nat n ++ ", k = " ++ nvvm_nat k ++ ">, D [<f32>, #nvvm.wgmma_scale_out<" ++
      nvvm_wgmma_scale_out scale_d ++ ">], A [<bf16>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_a ++ ">, <row>], B [<bf16>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_b ++ ">, <col>] : " ++ st ++ " -> " ++ st
  | NvvmSqrtRnF dst src =>
      vreg dst ++ " = llvm.call_intrinsic ""llvm.nvvm.sqrt.rn.f""(" ++ vreg src ++ ") : (f32) -> f32"
  | NvvmTrap => "llvm.intr.trap"
  | NvvmGlobalVecLoad tag dsts mref _ mtext ix align => print_global_vec_load tag dsts mref mtext ix align
  | NvvmGlobalSelectVecLoad4 tag dsts c_hi c_lo m0 m1 m2 m3 _ mtext ix align =>
      print_global_select_vec_load4 tag dsts c_hi c_lo m0 m1 m2 m3 mtext ix align
  | NvvmSmemVecLoadAt tag dsts src_slot l => print_smem_vec_load tag (sp src_slot) dsts l
  | NvvmSmemVecStoreN tag dst_slot w0 ws => print_store_vecs tag (sp dst_slot) (smem_vec_store_words w0 ws)
  | NvvmGlobalAligned16 tag dst mref _ mtext => print_global_aligned16 tag dst mref mtext
  | NvvmTmapPtr dst mref =>
      let q := vreg dst in
      q ++ "_x = memref.extract_aligned_pointer_as_index " ++ vreg mref ++ " : memref<32xi32> -> index" ++ nvvm_newline ++
      q ++ "_i = arith.index_cast " ++ q ++ "_x : index to i64" ++ nvvm_newline ++
      q ++ " = llvm.inttoptr " ++ q ++ "_i : i64 to !llvm.ptr"
  | NvvmMbarTryWaitParityConst mbar parity_ssa ticks_ssa _ =>
      "nvvm.mbarrier.try_wait.parity " ++ mp mbar ++ ", " ++
      parity_ssa ++ ", " ++ ticks_ssa ++ " : !llvm.ptr<3>, i32, i32"
  | NvvmWgmmaMmaAsyncFp8 acc desc_a desc_b m n k scale_d scale_a scale_b =>
      let st := nvvm_repeat_type "f32" (n / 2)%nat in
      acc.(arr_dst_ssa) ++ " = nvvm.wgmma.mma_async " ++
      sp desc_a ++ ", " ++ sp desc_b ++ ", " ++
      acc.(arr_acc_ssa) ++ ", #nvvm.shape<m = " ++ nvvm_nat m ++ ", n = " ++
      nvvm_nat n ++ ", k = " ++ nvvm_nat k ++ ">, D [<f32>, #nvvm.wgmma_scale_out<" ++
      nvvm_wgmma_scale_out scale_d ++ ">], A [<e4m3>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_a ++ ">, <row>], B [<e4m3>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_b ++ ">, <col>] : " ++ st ++ " -> " ++ st
  | NvvmMbarArriveStage dst_tok _ _ count_ssa =>
      match count_ssa with
      | None => dst_tok ++ " = nvvm.mbarrier.arrive " ++ dst_tok ++ "_mp : !llvm.ptr<3> -> i64"
      | Some cnt => dst_tok ++ " = nvvm.mbarrier.arrive " ++ dst_tok ++ "_mp, " ++ cnt ++ " : !llvm.ptr<3> -> i64"
      end
  | NvvmCpAsyncBulkTensorLoadN tag smem_slot tmap_ptr mbar s0 ss =>
      let subs := tma_sub_list s0 ss in
      nvvm_join nvvm_newline
        (map (fun js => print_tma_sub_load tag (sp smem_slot) tmap_ptr (mp mbar) (fst js) (snd js))
             (combine (seq 0 (List.length subs)) subs))
  | NvvmSmemDescSw128 dst slot byte_off slice_const =>
      let q := vreg dst in
      q ++ "_p = llvm.ptrtoint " ++ sp slot ++ " : !llvm.ptr<3> to i64" ++ nvvm_newline ++
      q ++ "_a = arith.addi " ++ q ++ "_p, " ++ vreg byte_off ++ " : i64" ++ nvvm_newline ++
      q ++ "_m = arith.constant 262143 : i64" ++ nvvm_newline ++
      q ++ "_lo = arith.andi " ++ q ++ "_a, " ++ q ++ "_m : i64" ++ nvvm_newline ++
      q ++ "_c4 = arith.constant 4 : i64" ++ nvvm_newline ++
      q ++ "_sh = arith.shrui " ++ q ++ "_lo, " ++ q ++ "_c4 : i64" ++ nvvm_newline ++
      q ++ "_hi = arith.constant " ++ nvvm_Z slice_const ++ " : i64" ++ nvvm_newline ++
      q ++ " = arith.addi " ++ q ++ "_sh, " ++ q ++ "_hi : i64"
  | NvvmWgmmaMmaAsyncDesc acc da_reg db_reg _ _ m n k scale_d scale_a scale_b =>
      let st := nvvm_repeat_type "f32" (n / 2)%nat in
      acc.(arr_dst_ssa) ++ " = nvvm.wgmma.mma_async " ++
      vreg da_reg ++ ", " ++ vreg db_reg ++ ", " ++
      acc.(arr_acc_ssa) ++ ", #nvvm.shape<m = " ++ nvvm_nat m ++ ", n = " ++
      nvvm_nat n ++ ", k = " ++ nvvm_nat k ++ ">, D [<f32>, #nvvm.wgmma_scale_out<" ++
      nvvm_wgmma_scale_out scale_d ++ ">], A [<tf32>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_a ++ ">, <row>], B [<tf32>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_b ++ ">, <col>] : " ++ st ++ " -> " ++ st
  | NvvmWgmmaMmaAsyncRs tag acc a0 a1 a2 a3 db_reg one_reg _ m n k =>
      print_wgmma_rs tag acc a0 a1 a2 a3 db_reg one_reg m n k
  | NvvmSmemLoadVec2At tag d0 d1 src_slot l =>
      print_cp_clamp tag (sp src_slot) 0 l ++ nvvm_newline ++
      tag ++ "_v = llvm.load " ++ cp_line_name tag 0 ++ "_p {alignment = 8 : i64} : !llvm.ptr<3> -> vector<2xi32>" ++ nvvm_newline ++
      vreg d0 ++ " = vector.extract " ++ tag ++ "_v[0] : i32 from vector<2xi32>" ++ nvvm_newline ++
      vreg d1 ++ " = vector.extract " ++ tag ++ "_v[1] : i32 from vector<2xi32>"
  | NvvmShflSyncBfly dst mask val offset clamp =>
      vreg dst ++ " = nvvm.shfl.sync bfly " ++ vreg mask ++ ", " ++ vreg val ++ ", " ++
      vreg offset ++ ", " ++ vreg clamp ++ " : i32 -> i32"
  | NvvmShflSyncIdx dst mask val lane clamp =>
      vreg dst ++ " = nvvm.shfl.sync idx " ++ vreg mask ++ ", " ++ vreg val ++ ", " ++
      vreg lane ++ ", " ++ vreg clamp ++ " : i32 -> i32"
  | NvvmHwEx2Approx dst src =>
      vreg dst ++ " = llvm.inline_asm ""ex2.approx.f32 $0, $1;"", ""=f,f"" " ++ vreg src ++ " : (f32) -> f32"
  | NvvmHwRcpApprox dst src =>
      vreg dst ++ " = llvm.inline_asm ""rcp.approx.f32 $0, $1;"", ""=f,f"" " ++ vreg src ++ " : (f32) -> f32"
  | NvvmHwTanhApprox dst src =>
      vreg dst ++ " = llvm.inline_asm ""tanh.approx.f32 $0, $1;"", ""=f,f"" " ++ vreg src ++ " : (f32) -> f32"
  | NvvmHwRsqrtApprox dst src =>
      vreg dst ++ " = llvm.inline_asm ""rsqrt.approx.f32 $0, $1;"", ""=f,f"" " ++ vreg src ++ " : (f32) -> f32"
  | NvvmSmemLoadVec4At tag d0 d1 d2 d3 src_slot l =>
      print_cp_clamp tag (sp src_slot) 0 l ++ nvvm_newline ++
      tag ++ "_v = llvm.load " ++ cp_line_name tag 0 ++ "_p {alignment = 16 : i64} : !llvm.ptr<3> -> vector<4xi32>" ++ nvvm_newline ++
      vreg d0 ++ " = vector.extract " ++ tag ++ "_v[0] : i32 from vector<4xi32>" ++ nvvm_newline ++
      vreg d1 ++ " = vector.extract " ++ tag ++ "_v[1] : i32 from vector<4xi32>" ++ nvvm_newline ++
      vreg d2 ++ " = vector.extract " ++ tag ++ "_v[2] : i32 from vector<4xi32>" ++ nvvm_newline ++
      vreg d3 ++ " = vector.extract " ++ tag ++ "_v[3] : i32 from vector<4xi32>"
  | NvvmSmemStoreVec2At tag v0 v1 dst_slot l =>
      print_cp_clamp tag (sp dst_slot) 0 l ++ nvvm_newline ++
      tag ++ "_v = vector.from_elements " ++ vreg v0 ++ ", " ++ vreg v1 ++ " : vector<2xf32>" ++ nvvm_newline ++
      "llvm.store " ++ tag ++ "_v, " ++ cp_line_name tag 0 ++ "_p {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<3>"
  | NvvmSmemStoreVec4At tag v0 v1 v2 v3 dst_slot l =>
      print_cp_clamp tag (sp dst_slot) 0 l ++ nvvm_newline ++
      tag ++ "_v = vector.from_elements " ++ vreg v0 ++ ", " ++ vreg v1 ++ ", " ++
      vreg v2 ++ ", " ++ vreg v3 ++ " : vector<4xi32>" ++ nvvm_newline ++
      "llvm.store " ++ tag ++ "_v, " ++ cp_line_name tag 0 ++ "_p {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<3>"
  | NvvmSmemStoreVec2N tag dst_slot w0 ws =>
      let item := fun jw : nat * (nat * nat * cp_line) =>
        let '(j, (v0, v1, l)) := jw in
        print_cp_clamp tag (sp dst_slot) j l ++ nvvm_newline ++
        cp_line_name tag j ++ "_v = vector.from_elements " ++ vreg v0 ++ ", " ++ vreg v1 ++ " : vector<2xf32>" ++ nvvm_newline ++
        "llvm.store " ++ cp_line_name tag j ++ "_v, " ++ cp_line_name tag j ++ "_p {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<3>" in
      nvvm_join nvvm_newline (map item (combine (seq 0 (S (List.length ws))) (w0 :: ws)))
  | NvvmSmemStoreVec4N tag dst_slot w0 ws =>
      let item := fun jw : nat * ((nat * nat * nat * nat) * cp_line) =>
        let '(j, ((v0, v1, v2, v3), l)) := jw in
        print_cp_clamp tag (sp dst_slot) j l ++ nvvm_newline ++
        cp_line_name tag j ++ "_v = vector.from_elements " ++ vreg v0 ++ ", " ++ vreg v1 ++ ", " ++
        vreg v2 ++ ", " ++ vreg v3 ++ " : vector<4xi32>" ++ nvvm_newline ++
        "llvm.store " ++ cp_line_name tag j ++ "_v, " ++ cp_line_name tag j ++ "_p {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<3>" in
      nvvm_join nvvm_newline (map item (combine (seq 0 (S (List.length ws))) (w0 :: ws)))
  | NvvmSmemStoreCondN tag cond dst_slot w0 ws =>
      "scf.if " ++ vreg cond ++ " {" ++ nvvm_newline ++
      print_store_words tag (sp dst_slot) (smem_store_words w0 ws) ++ nvvm_newline ++ "}"
  | NvvmClusterSync =>
      "nvvm.cluster.arrive" ++ nvvm_newline ++ "nvvm.cluster.wait"
  | NvvmMbarArriveRemoteWarps tag _ _ warp_mask lane0_cond other_rank =>
      "nvvm.bar.warp.sync " ++ warp_mask ++ " : i32" ++ nvvm_newline ++
      "scf.if " ++ lane0_cond ++ " {" ++ nvvm_newline ++
      tag ++ "_peer = nvvm.mapa " ++ tag ++ "_mp, " ++ other_rank ++ " : !llvm.ptr<3> -> !llvm.ptr<7>" ++ nvvm_newline ++
      "nvvm.mbarrier.arrive " ++ tag ++ "_peer : !llvm.ptr<7>" ++ nvvm_newline ++
      "}"
  | NvvmCpAsyncBulkTensorLoadOff tag smem_slot byte_off_ssa tmap_ptr mbar coords multicast_mask tma_box_bytes =>
      tag ++ "_p = llvm.getelementptr " ++ sp smem_slot ++ "[" ++ byte_off_ssa ++ "] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ nvvm_newline ++
      tag ++ "_c = llvm.addrspacecast " ++ tag ++ "_p : !llvm.ptr<3> to !llvm.ptr<7>" ++ nvvm_newline ++
      "nvvm.cp.async.bulk.tensor.shared.cluster.global " ++ tag ++ "_c, " ++ tmap_ptr ++ ", " ++
      mp mbar ++ ", box[" ++ nvvm_join ", " coords ++ "]" ++
      (match multicast_mask with Some m => " multicast_mask = " ++ m | None => "" end) ++
      nvvm_box_bytes_attr tma_box_bytes ++ " : !llvm.ptr<7>, !llvm.ptr"
  | NvvmClusterCtaRankReg dst =>
      vreg dst ++ " = nvvm.read.ptx.sreg.cluster.ctarank : i32"
  | NvvmStMatrixAt tag srcs dst_slot l trans =>
      print_stmatrix_at tag (sp dst_slot) srcs l trans
  | NvvmReduxSync dst src op_kind =>
      vreg dst ++ " = llvm.inline_asm has_side_effects ""redux.sync." ++ op_kind ++
      " $0, $1, 0xffffffff;"", ""=r,r"" " ++ vreg src ++ " : (i32) -> i32"
  | NvvmWgmmaMmaAsyncFp16 acc desc_a desc_b m n k scale_d scale_a scale_b =>
      let st := nvvm_repeat_type "f32" (n / 2)%nat in
      acc.(arr_dst_ssa) ++ " = nvvm.wgmma.mma_async " ++
      sp desc_a ++ ", " ++ sp desc_b ++ ", " ++
      acc.(arr_acc_ssa) ++ ", #nvvm.shape<m = " ++ nvvm_nat m ++ ", n = " ++
      nvvm_nat n ++ ", k = " ++ nvvm_nat k ++ ">, D [<f32>, #nvvm.wgmma_scale_out<" ++
      nvvm_wgmma_scale_out scale_d ++ ">], A [<f16>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_a ++ ">, <row>], B [<f16>, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_b ++ ">, <col>] : " ++ st ++ " -> " ++ st
  | NvvmWgmmaMmaAsyncFp8Fmt a_fmt b_fmt acc desc_a desc_b m n k scale_d scale_a scale_b =>
      let st := nvvm_repeat_type "f32" (n / 2)%nat in
      acc.(arr_dst_ssa) ++ " = nvvm.wgmma.mma_async " ++
      sp desc_a ++ ", " ++ sp desc_b ++ ", " ++
      acc.(arr_acc_ssa) ++ ", #nvvm.shape<m = " ++ nvvm_nat m ++ ", n = " ++
      nvvm_nat n ++ ", k = " ++ nvvm_nat k ++ ">, D [<f32>, #nvvm.wgmma_scale_out<" ++
      nvvm_wgmma_scale_out scale_d ++ ">], A [<" ++ a_fmt ++ ">, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_a ++ ">, <row>], B [<" ++ b_fmt ++ ">, #nvvm.wgmma_scale_in<" ++
      nvvm_wgmma_scale_in scale_b ++ ">, <col>] : " ++ st ++ " -> " ++ st
  | NvvmHwSinF32 dst src =>
      vreg dst ++ " = llvm.inline_asm ""sin.approx.f32 $0, $1;"", ""=f,f"" " ++ vreg src ++ " : (f32) -> f32"
  | NvvmHwCosF32 dst src =>
      vreg dst ++ " = llvm.inline_asm ""cos.approx.f32 $0, $1;"", ""=f,f"" " ++ vreg src ++ " : (f32) -> f32"
  end.

Definition print_nvvm_op_at (sp spc : smem_slot_ref -> string)
    (mp : mbar_ref -> string) (op : nvvm_op) : string :=
  print_nvvm_op_at_gep false sp spc mp op.

Definition print_nvvm_op (op : nvvm_op) : string :=
  print_nvvm_op_at ssr_ptr_ssa ssr_ptr_ssa mr_ptr_ssa op.

(** ** First-class shared-memory load/store formatting helpers *)

Definition smem_access_type (width_bytes : nat) : string :=
  match width_bytes with
  | 16%nat => "vector<4xi32>"
  | 8%nat => "vector<2xi32>"
  | _ => "i32"
  end.

Definition smem_access_align (width_bytes : nat) : string :=
  match width_bytes with
  | 16%nat => " {alignment = 16 : i64}"
  | 8%nat => " {alignment = 8 : i64}"
  | _ => ""
  end.

(** ** Structured async MLIR region AST (v2)
    Wraps [normalized_primitive], [nvvm_op], and first-class shared-memory
    loads/stores ([AsyncSmemLoad], [AsyncSmemStore]) with structured control flow
    ([AsyncFor], [AsyncRoleIf], [AsyncBranchIf], [AsyncBarrier], [AsyncSeq]) so
    Phase 2 composites ([CpAsyncRing], [WgmmaRing], [TmaMbarrierPipe]) can
    construct MLIR regions and check their protocol traces directly against
    [EpochMachine]. *)

(** A loop-carried value (KCert #1697).  [LaCounter k init]: the linear
    counter of review 017 (option B), of type [index], advanced by the printer.
    [LaAcc arg init next out ty]: an accumulator of type [ty] whose block
    argument is the primitive value [%v<arg>], which starts at [%v<init>], is
    yielded as [%v<next>] (a primitive value the loop body defines) and leaves
    the loop as [%v<out>]. *)
Inductive loop_arg : Type :=
| LaCounter (k init : string)
| LaAcc (arg init next out : nat) (ty : normalized_type)
(* #1697, S1 (review 041 D1): a [wgmma] accumulator of [n / 2] [f32] values in register group [group], typed
   [wg_acc_type n] by construction; its names are the [wgmma] accumulator names. *)
| LaWgAcc (arg init next out : string) (n group : nat).

(** A result of a value-yielding uniform branch (#1697, review 031 Q5): the
    branch defines [%v<out>] of type [ty], yielded as [%v<then>] by the then arm and
    as [%v<else>] by the else arm. *)
Record br_res : Type := mk_br_res { br_then : nat; br_else : nat; br_out : nat; br_ty : normalized_type }.

Inductive async_mlir_stmt : Type :=
| AsyncPrim (prim : normalized_primitive)
| AsyncNvvm (op : nvvm_op)
| AsyncSmemLoad (dst ptr : string) (slot : smem_slot_ref) (width : nat)
| AsyncSmemStore (val ptr : string) (slot : smem_slot_ref) (width : nat)
| AsyncBarrier (site : N)
| AsyncFor
    (iv lower upper step : string)
    (iter_args : list loop_arg)
    (body : async_mlir_stmt)
| AsyncRoleIf
    (role_pred : string)
    (active_roles : list nat)
    (elected : bool)
    (then_body : async_mlir_stmt)
    (else_body : option async_mlir_stmt)
| AsyncBranchIf
    (cond : string)
    (then_body : async_mlir_stmt)
    (else_body : option async_mlir_stmt)
| AsyncSeq (first second : async_mlir_stmt)
| AsyncSkip
(* #1697, review 031 Q4: a per-thread branch whose body is register work and
   global stores only ([local_body_ok], AsyncPrimGuard.v). *)
| AsyncLocalIf (cond : string) (body : async_mlir_stmt)
(* #1697, review 031 Q5: a uniform branch with results; both arms always present. *)
| AsyncBranchIfV (cond : string) (res : list br_res) (then_body else_body : async_mlir_stmt).

Definition async_seq (stmts : list async_mlir_stmt) : async_mlir_stmt :=
  fold_right AsyncSeq AsyncSkip stmts.

(** Collect all [nvvm_op]s in syntactic order from an [async_mlir_stmt]. *)
Fixpoint async_mlir_nvvm_ops (s : async_mlir_stmt) : list nvvm_op :=
  match s with
  | AsyncPrim _ => []
  | AsyncNvvm op => [op]
  | AsyncSmemLoad _ _ _ _ => []
  | AsyncSmemStore _ _ _ _ => []
  | AsyncBarrier _ => []
  | AsyncFor _ _ _ _ _ body => async_mlir_nvvm_ops body
  | AsyncRoleIf _ _ _ then_body None => async_mlir_nvvm_ops then_body
  | AsyncRoleIf _ _ _ then_body (Some else_body) =>
      async_mlir_nvvm_ops then_body ++ async_mlir_nvvm_ops else_body
  | AsyncBranchIf _ then_body None => async_mlir_nvvm_ops then_body
  | AsyncBranchIf _ then_body (Some else_body) =>
      async_mlir_nvvm_ops then_body ++ async_mlir_nvvm_ops else_body
  | AsyncSeq first second =>
      async_mlir_nvvm_ops first ++ async_mlir_nvvm_ops second
  | AsyncSkip => []
  | AsyncLocalIf _ body => async_mlir_nvvm_ops body
  | AsyncBranchIfV _ _ t e => async_mlir_nvvm_ops t ++ async_mlir_nvvm_ops e
  end.

(** Collect all shared-memory slot references accessed in syntactic order,
    including both [nvvm_op]s and first-class [AsyncSmemLoad]/[AsyncSmemStore]. *)
Fixpoint async_mlir_smem_slots (s : async_mlir_stmt) : list smem_slot_ref :=
  match s with
  | AsyncPrim _ => []
  | AsyncNvvm op => nvvm_op_smem_slots op
  | AsyncSmemLoad _ _ slot _ => [slot]
  | AsyncSmemStore _ _ slot _ => [slot]
  | AsyncBarrier _ => []
  | AsyncFor _ _ _ _ _ body => async_mlir_smem_slots body
  | AsyncRoleIf _ _ _ then_body None => async_mlir_smem_slots then_body
  | AsyncRoleIf _ _ _ then_body (Some else_body) =>
      async_mlir_smem_slots then_body ++ async_mlir_smem_slots else_body
  | AsyncBranchIf _ then_body None => async_mlir_smem_slots then_body
  | AsyncBranchIf _ then_body (Some else_body) =>
      async_mlir_smem_slots then_body ++ async_mlir_smem_slots else_body
  | AsyncSeq first second =>
      async_mlir_smem_slots first ++ async_mlir_smem_slots second
  | AsyncSkip => []
  | AsyncLocalIf _ body => async_mlir_smem_slots body
  | AsyncBranchIfV _ _ t e => async_mlir_smem_slots t ++ async_mlir_smem_slots e
  end.

(** Print an [async_mlir_stmt] with indentation (using [print_nvvm_op_at] for
    [nvvm.*] ops).

    The statement printer is parameterized by an [async_print_hook]: the name
    of each slot / mbarrier operand in the current loop context ([None] outside
    loops, [Some iv] inside the body of the loop with induction variable [iv]),
    lines printed before an op (e.g. the parity computation of a
    [try_wait.parity]) and lines printed at the head of a loop body (e.g. the
    per-iteration address computations).  [plain_print_hook] prints refs by
    their own SSA names and no extra lines.

    [AsyncRoleIf] and [AsyncBranchIf] print differently: a role conditional
    carries its active role set and its [elected] flag as the printed
    attributes [kcert.active_roles] / [kcert.elected] of its [scf.if]
    ([print_role_if_neq_branch_if]); the kernel printer additionally defines
    its predicate from the thread id ranges of the active roles.  Shared-memory
    loads / stores print the pointer of their slot. *)
Record async_print_hook : Type := mk_async_print_hook {
  aph_slot : option string -> smem_slot_ref -> string;
  aph_slot_cl : option string -> smem_slot_ref -> string;
  aph_mbar : option string -> mbar_ref -> string;
  aph_op_pre : string -> option string -> nvvm_op -> string;
  aph_loop_pre : string -> string -> async_mlir_stmt -> string;
  aph_prim : string -> normalized_primitive -> string;
  aph_ty : normalized_type -> string;
  aph_elem_gep : bool
}.

(** The placeholder rendering of an [AsyncPrim]: its name only.  The kernel
    printers that accept primitives (analyses/staged/AsyncKernelExt.v) install
    a real renderer through [aph_prim]. *)
Definition prim_name_line (indent : string) (prim : normalized_primitive) : string :=
  indent ++ primitive_name prim ++ nvvm_newline.

(** The type text of an accumulator in a printer that accepts none. *)
Definition no_type_text (_ : normalized_type) : string := "none".

Definition plain_print_hook : async_print_hook :=
  mk_async_print_hook
    (fun _ r => r.(ssr_ptr_ssa)) (fun _ r => r.(ssr_ptr_ssa))
    (fun _ m => m.(mr_ptr_ssa)) (fun _ _ _ => "") (fun _ _ _ => "") prim_name_line no_type_text false.

(** A loop with [iter_args] carries one linear counter (KCert #1697, review
    017, option B): [iter_args(%k = init) -> (index)].  The innermost counter
    loop of a nest ends its body with [%k_next = arith.addi %k, step] and
    [scf.yield %k_next], printed by the printer itself, so the increment is
    unconditional and nothing else can overwrite it.  An outer counter loop
    yields the result [%kin_out] of the counter loop in its body. *)
Fixpoint async_inner_counter (s : async_mlir_stmt) : option string :=
  match s with
  | AsyncFor _ _ _ _ (LaCounter k _ :: _) _ => Some k
  | AsyncSeq a b =>
      match async_inner_counter a with Some k => Some k | None => async_inner_counter b end
  | _ => None
  end.

(** Accumulators (KCert #1697) print after the counter: their block
    arguments, initial values, types and yielded values are [%v<n>] names of
    the [LaAcc] fields, so the arity of [iter_args], of the result list, of
    the type list and of [scf.yield] is the length of [iter_args] by
    construction. *)
Definition loop_val (n : nat) : string := "%v" ++ nvvm_nat n.

Definition la_arg (a : loop_arg) : string :=
  match a with LaCounter k _ => k | LaAcc arg _ _ _ _ => loop_val arg | LaWgAcc arg _ _ _ _ _ => arg end.
Definition la_init (a : loop_arg) : string :=
  match a with LaCounter _ i => i | LaAcc _ i _ _ _ => loop_val i | LaWgAcc _ i _ _ _ _ => i end.
Definition la_result (a : loop_arg) : string :=
  match a with LaCounter k _ => k ++ "_out" | LaAcc _ _ _ out _ => loop_val out | LaWgAcc _ _ _ out _ _ => out end.
Definition la_type (tyr : normalized_type -> string) (a : loop_arg) : string :=
  match a with LaCounter _ _ => "index" | LaAcc _ _ _ _ ty => tyr ty | LaWgAcc _ _ _ _ n _ => wg_acc_type n end.
Definition acc_yields (accs : list loop_arg) : list string :=
  flat_map (fun a => match a with LaAcc _ _ nx _ _ => [loop_val nx] | LaWgAcc _ _ nx _ _ _ => [nx]
                                 | LaCounter _ _ => [] end) accs.

Definition counter_yield (tyr : normalized_type -> string) (indent k step : string)
    (accs : list loop_arg) (body : async_mlir_stmt) : string :=
  let tys := String.concat "" (map (fun a => ", " ++ la_type tyr a) accs) in
  let ys := String.concat "" (map (fun y => ", " ++ y) (acc_yields accs)) in
  match async_inner_counter body with
  | Some kin => indent ++ "scf.yield " ++ kin ++ "_out" ++ ys ++ " : index" ++ tys ++ nvvm_newline
  | None =>
      indent ++ k ++ "_next = arith.addi " ++ k ++ ", " ++ step ++ " : index" ++ nvvm_newline ++
      indent ++ "scf.yield " ++ k ++ "_next" ++ ys ++ " : index" ++ tys ++ nvvm_newline
  end.

(** The head of a loop with [iter_args]: [r1, r2 = scf.for ... iter_args(a1 = i1, a2 = i2) -> (t1, t2) {]. *)
Definition loop_head (tyr : normalized_type -> string) (indent iv lower upper step : string)
    (ia : list loop_arg) : string :=
  indent ++ nvvm_join ", " (map la_result ia) ++ " = scf.for " ++ iv ++ " = " ++ lower ++ " to " ++ upper ++
  " step " ++ step ++ " iter_args(" ++ nvvm_join ", " (map (fun a => la_arg a ++ " = " ++ la_init a) ia) ++
  ") -> (" ++ nvvm_join ", " (map (la_type tyr) ia) ++ ") {" ++ nvvm_newline.

Definition nvvm_role_list_attr (roles : list nat) : string :=
  match roles with
  | [] => "array<i64>"
  | _ => "array<i64: " ++ nvvm_join ", " (map nvvm_nat roles) ++ ">"
  end.

Definition nvvm_role_if_attr (active : list nat) (elected : bool) : string :=
  " {kcert.active_roles = " ++ nvvm_role_list_attr active ++
  ", kcert.elected = " ++ (if elected then "true" else "false") ++ "}".

Fixpoint print_async_mlir_stmt_with_la (la : string -> string) (h : async_print_hook) (ctx : option string)
    (indent : string) (s : async_mlir_stmt) : string :=
  match s with
  | AsyncPrim prim => aph_prim h indent prim
  | AsyncNvvm op =>
      aph_op_pre h indent ctx op ++
      indent ++ print_nvvm_op_at_gep (aph_elem_gep h) (aph_slot h ctx) (aph_slot_cl h ctx) (aph_mbar h ctx) op ++
      nvvm_newline
  | AsyncSmemLoad dst _ slot width =>
      indent ++ dst ++ " = llvm.load " ++ aph_slot h ctx slot ++ smem_access_align width ++
      " : !llvm.ptr<3> -> " ++ smem_access_type width ++ nvvm_newline
  | AsyncSmemStore val _ slot width =>
      indent ++ "llvm.store " ++ val ++ ", " ++ aph_slot h ctx slot ++ smem_access_align width ++
      " : " ++ smem_access_type width ++ ", !llvm.ptr<3>" ++ nvvm_newline
  | AsyncBarrier _ =>
      indent ++ "gpu.barrier" ++ nvvm_newline
  | AsyncFor iv lower upper step [] body =>
      indent ++ "scf.for " ++ iv ++ " = " ++ lower ++ " to " ++ upper ++
      " step " ++ step ++ " {" ++ nvvm_newline ++
      aph_loop_pre h (indent ++ "  ") iv body ++
      print_async_mlir_stmt_with_la la h (Some iv) (indent ++ "  ") body ++
      indent ++ "}" ++ la iv ++ nvvm_newline
  | AsyncFor iv lower upper step ((LaCounter k init :: accs) as ia) body =>
      loop_head (aph_ty h) indent iv lower upper step ia ++
      aph_loop_pre h (indent ++ "  ") k body ++
      print_async_mlir_stmt_with_la la h (Some k) (indent ++ "  ") body ++
      counter_yield (aph_ty h) (indent ++ "  ") k step accs body ++
      indent ++ "}" ++ la iv ++ nvvm_newline
  | AsyncFor iv lower upper step ((LaAcc _ _ _ _ _ :: _) as ia) body =>
      loop_head (aph_ty h) indent iv lower upper step ia ++
      aph_loop_pre h (indent ++ "  ") iv body ++
      print_async_mlir_stmt_with_la la h (Some iv) (indent ++ "  ") body ++
      indent ++ "  scf.yield " ++ nvvm_join ", " (acc_yields ia) ++ " : " ++
        nvvm_join ", " (map (la_type (aph_ty h)) ia) ++ nvvm_newline ++
      indent ++ "}" ++ la iv ++ nvvm_newline
  | AsyncFor iv lower upper step ((LaWgAcc _ _ _ _ _ _ :: _) as ia) body =>
      loop_head (aph_ty h) indent iv lower upper step ia ++
      aph_loop_pre h (indent ++ "  ") iv body ++
      print_async_mlir_stmt_with_la la h (Some iv) (indent ++ "  ") body ++
      indent ++ "  scf.yield " ++ nvvm_join ", " (acc_yields ia) ++ " : " ++
        nvvm_join ", " (map (la_type (aph_ty h)) ia) ++ nvvm_newline ++
      indent ++ "}" ++ la iv ++ nvvm_newline
  | AsyncRoleIf role_pred active elected then_body None =>
      indent ++ "scf.if " ++ role_pred ++ " {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") then_body ++
      indent ++ "}" ++ nvvm_role_if_attr active elected ++ nvvm_newline
  | AsyncRoleIf role_pred active elected then_body (Some else_body) =>
      indent ++ "scf.if " ++ role_pred ++ " {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") then_body ++
      indent ++ "} else {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") else_body ++
      indent ++ "}" ++ nvvm_role_if_attr active elected ++ nvvm_newline
  | AsyncBranchIf cond then_body None =>
      indent ++ "scf.if " ++ cond ++ " {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") then_body ++
      indent ++ "}" ++ nvvm_newline
  | AsyncBranchIf cond then_body (Some else_body) =>
      indent ++ "scf.if " ++ cond ++ " {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") then_body ++
      indent ++ "} else {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") else_body ++
      indent ++ "}" ++ nvvm_newline
  | AsyncSeq first second =>
      print_async_mlir_stmt_with_la la h ctx indent first ++
      print_async_mlir_stmt_with_la la h ctx indent second
  | AsyncSkip => ""
  | AsyncLocalIf cond body =>
      indent ++ "scf.if " ++ cond ++ " {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") body ++
      indent ++ "}" ++ nvvm_newline
  | AsyncBranchIfV cond [] then_body else_body =>
      indent ++ "scf.if " ++ cond ++ " {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") then_body ++
      indent ++ "} else {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") else_body ++
      indent ++ "}" ++ nvvm_newline
  | AsyncBranchIfV cond ((_ :: _) as rs) then_body else_body =>
      let tys := nvvm_join ", " (map (fun r => aph_ty h (br_ty r)) rs) in
      indent ++ nvvm_join ", " (map (fun r => vreg (br_out r)) rs) ++ " = scf.if " ++ cond ++
        " -> (" ++ tys ++ ") {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") then_body ++
      indent ++ "  scf.yield " ++ nvvm_join ", " (map (fun r => vreg (br_then r)) rs) ++ " : " ++ tys ++ nvvm_newline ++
      indent ++ "} else {" ++ nvvm_newline ++
      print_async_mlir_stmt_with_la la h ctx (indent ++ "  ") else_body ++
      indent ++ "  scf.yield " ++ nvvm_join ", " (map (fun r => vreg (br_else r)) rs) ++ " : " ++ tys ++ nvvm_newline ++
      indent ++ "}" ++ nvvm_newline
  end.

Definition print_async_mlir_stmt_with (h : async_print_hook) (ctx : option string)
    (indent : string) (s : async_mlir_stmt) : string :=
  print_async_mlir_stmt_with_la (fun _ => "") h ctx indent s.

Definition print_async_mlir_stmt (indent : string) (s : async_mlir_stmt) : string :=
  print_async_mlir_stmt_with plain_print_hook None indent s.

(** ** Sanity, canonical naming, & parameter-preservation lemmas *)

Lemma nvvm_append_nonempty_r : forall s1 s2 : string,
  s2 <> "" -> (s1 ++ s2)%string <> "".
Proof.
  intros s1 s2 H2. destruct s1 as [|c s1'].
  - exact H2.
  - discriminate.
Qed.

Lemma nvvm_append_nonempty_l : forall s1 s2 : string,
  s1 <> "" -> (s1 ++ s2)%string <> "".
Proof.
  intros s1 s2 H1. destruct s1 as [|c s1'].
  - contradiction.
  - discriminate.
Qed.

Lemma print_cp_line_nonempty : forall tag dst cache j l, print_cp_line tag dst cache j l <> "".
Proof. intros tag dst cache j l. unfold print_cp_line, print_cp_line_body, print_cp_clamp, cp_line_name. destruct (cl_guard l); [cbn; discriminate|]. cbn [nvvm_join]. destruct tag; cbn; discriminate. Qed.

Lemma print_cp_lines_nonempty : forall tag dst cache lines, lines <> [] -> print_cp_lines tag dst cache lines <> "".
Proof.
  intros tag dst cache [|l [|l2 ls]] H; [contradiction|..]; unfold print_cp_lines; cbn [List.length seq combine map nvvm_join];
    [apply print_cp_line_nonempty|apply nvvm_append_nonempty_l; apply print_cp_line_nonempty].
Qed.

Lemma print_store_word_nonempty : forall tag dst j w, print_store_word tag dst j w <> "".
Proof.
  intros. unfold print_store_word. apply nvvm_append_nonempty_r, nvvm_append_nonempty_r. cbn. discriminate.
Qed.

Lemma print_store_words_nonempty : forall tag dst words, words <> [] -> print_store_words tag dst words <> "".
Proof.
  intros tag dst [|w [|w2 ws]] H; [contradiction|..]; unfold print_store_words; cbn [List.length seq combine map nvvm_join];
    [apply print_store_word_nonempty|apply nvvm_append_nonempty_l; apply print_store_word_nonempty].
Qed.

Lemma print_store_vec4_nonempty : forall tag dst j w, print_store_vec4 tag dst j w <> "".
Proof.
  intros. unfold print_store_vec4.
  repeat apply nvvm_append_nonempty_r. discriminate.
Qed.

Lemma print_store_vecs_nonempty : forall tag dst words, words <> [] -> print_store_vecs tag dst words <> "".
Proof.
  intros tag dst [|w [|w2 ws]] H; [contradiction|..]; unfold print_store_vecs; cbn [List.length seq combine map nvvm_join];
    [apply print_store_vec4_nonempty|apply nvvm_append_nonempty_l; apply print_store_vec4_nonempty].
Qed.

Lemma print_acc_read_nonempty : forall src n d0 ds, print_acc_read src n (d0 :: ds) <> "".
Proof.
  intros src n d0 [|d1 ds]; unfold print_acc_read; cbn [List.length seq combine map nvvm_join];
    [|apply nvvm_append_nonempty_l]; unfold print_acc_value; destruct d0; cbn; discriminate.
Qed.

Lemma print_tma_sub_load_nonempty : forall tag sp_slot tmap_ptr mp_mbar j sub,
  print_tma_sub_load tag sp_slot tmap_ptr mp_mbar j sub <> "".
Proof.
  intros tag sp_slot tmap_ptr mp_mbar j [[off coords] bytes].
  unfold print_tma_sub_load. repeat apply nvvm_append_nonempty_r. discriminate.
Qed.

Lemma print_tma_sub_loads_nonempty : forall tag sp_slot tmap_ptr mp_mbar s0 ss,
  nvvm_join nvvm_newline
    (map (fun js => print_tma_sub_load tag sp_slot tmap_ptr mp_mbar (fst js) (snd js))
         (combine (seq 0 (List.length (tma_sub_list s0 ss))) (tma_sub_list s0 ss))) <> "".
Proof.
  intros tag sp_slot tmap_ptr mp_mbar s0 [|s1 ss]; unfold tma_sub_list; cbn [List.length seq combine map nvvm_join];
    [apply print_tma_sub_load_nonempty|apply nvvm_append_nonempty_l; apply print_tma_sub_load_nonempty].
Qed.

Lemma print_wgmma_rs_nonempty : forall tag acc a0 a1 a2 a3 db one m n k,
  print_wgmma_rs tag acc a0 a1 a2 a3 db one m n k <> "".
Proof.
  intros. unfold print_wgmma_rs. repeat apply nvvm_append_nonempty_r.
  unfold nvvm_repeat_type. destruct (n / 2)%nat as [|[|k']]; cbn; discriminate.
Qed.

Lemma print_stmatrix_at_nonempty : forall tag dst srcs l trans,
  print_stmatrix_at tag dst srcs l trans <> "".
Proof.
  intros. unfold print_stmatrix_at. repeat apply nvvm_append_nonempty_r. discriminate.
Qed.

(** A multi-copy [cp.async] with no line prints nothing; the validator refuses it. *)
Theorem print_nvvm_op_nonempty : forall op : nvvm_op,
  (forall t d c, op <> NvvmCpAsyncSharedGlobalN t d [] c) ->
  print_nvvm_op op <> "".
Proof.
  intros op Hn. unfold print_nvvm_op, print_nvvm_op_at, print_nvvm_op_at_gep.
  destruct op;
    try (apply print_store_words_nonempty; discriminate);
    try (apply print_store_vecs_nonempty; discriminate);
    try (apply print_acc_read_nonempty);
    try (apply print_tma_sub_loads_nonempty);
    try (apply print_wgmma_rs_nonempty);
    try (apply print_stmatrix_at_nonempty);
    try (cbv zeta; destruct w0 as [[? ?] ?]; destruct ws as [|[[? ?] ?] ?];
         cbn [seq combine map nvvm_join];
         [|apply nvvm_append_nonempty_l]; repeat apply nvvm_append_nonempty_r; discriminate);
    try (cbv zeta; destruct w0 as [[[[? ?] ?] ?] ?]; destruct ws as [|[[[[? ?] ?] ?] ?] ?];
         cbn [seq combine map nvvm_join];
         [|apply nvvm_append_nonempty_l]; repeat apply nvvm_append_nonempty_r; discriminate);
    try (apply nvvm_append_nonempty_l; discriminate);
    try (match goal with |- print_cp_lines _ _ _ ?ls <> "" =>
           apply print_cp_lines_nonempty; intros E; subst ls; eapply Hn; reflexivity end);
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
    first [ discriminate
          | apply nvvm_append_nonempty_r; discriminate
          | repeat apply nvvm_append_nonempty_r;
            first [ discriminate | unfold nvvm_repeat_type; destruct (_ / 2)%nat as [|[|?]]; discriminate ] ].
Qed.

Lemma mk_smem_slot_ref_canonical : forall buf stage,
  smem_slot_ref_canonical (mk_smem_slot_ref buf stage).
Proof.
  intros buf stage. left. reflexivity.
Qed.

Lemma mk_wgmma_desc_ref_canonical : forall buf stage,
  smem_slot_ref_canonical (mk_wgmma_desc_ref buf stage).
Proof.
  intros buf stage. right. reflexivity.
Qed.

Lemma mk_mbar_ref_canonical : forall m,
  mbar_ref_canonical (mk_mbar_ref m).
Proof.
  intros m. left. reflexivity.
Qed.

Lemma mk_mbar_peer_ref_canonical : forall m,
  mbar_ref_canonical (mk_mbar_peer_ref m).
Proof.
  intros m. right. reflexivity.
Qed.

Lemma nvvm_op_wait_depth_cp_async : forall keep,
  nvvm_op_wait_depth (NvvmCpAsyncWaitGroup keep) = Some keep.
Proof. reflexivity. Qed.

Lemma nvvm_op_wait_depth_wgmma : forall keep,
  nvvm_op_wait_depth (NvvmWgmmaWaitGroup keep) = Some keep.
Proof. reflexivity. Qed.

Lemma nvvm_op_wait_depth_bulk : forall keep ro,
  nvvm_op_wait_depth (NvvmCpAsyncBulkWaitGroup keep ro) = Some keep.
Proof. reflexivity. Qed.

Lemma print_cp_async_wait_preserves_depth : forall keep,
  nvvm_op_wait_depth (NvvmCpAsyncWaitGroup keep) = Some keep /\
  print_nvvm_op (NvvmCpAsyncWaitGroup keep) =
    "nvvm.cp.async.wait.group " ++ nvvm_nat keep.
Proof. intros keep; split; reflexivity. Qed.

Lemma print_wgmma_wait_preserves_depth : forall keep,
  nvvm_op_wait_depth (NvvmWgmmaWaitGroup keep) = Some keep /\
  print_nvvm_op (NvvmWgmmaWaitGroup keep) =
    "nvvm.wgmma.wait.group.sync.aligned " ++ nvvm_nat keep.
Proof. intros keep; split; reflexivity. Qed.

Lemma print_bulk_wait_preserves_depth : forall keep read_only,
  nvvm_op_wait_depth (NvvmCpAsyncBulkWaitGroup keep read_only) = Some keep /\
  nvvm_op_bulk_wait_read_only (NvvmCpAsyncBulkWaitGroup keep read_only) = Some read_only /\
  print_nvvm_op (NvvmCpAsyncBulkWaitGroup keep read_only) =
    "nvvm.cp.async.bulk.wait_group " ++ nvvm_nat keep ++
    (if read_only then " {read}" else "").
Proof. intros keep read_only; repeat split; reflexivity. Qed.

Lemma print_mbar_init_preserves_fields : forall mbar count_ssa expected_count,
  nvvm_op_mbar_id (NvvmMbarInit mbar count_ssa expected_count) = Some mbar.(mr_id) /\
  nvvm_op_mbar_init_count (NvvmMbarInit mbar count_ssa expected_count) = Some expected_count /\
  print_nvvm_op (NvvmMbarInit mbar count_ssa expected_count) =
    "nvvm.mbarrier.init " ++ mbar.(mr_ptr_ssa) ++ ", " ++ count_ssa ++
    " : !llvm.ptr<3>, i32".
Proof. intros; repeat split; reflexivity. Qed.

Lemma print_mbar_arrive_preserves_fields : forall dst_tok mbar count_ssa,
  nvvm_op_mbar_id (NvvmMbarArrive dst_tok mbar count_ssa) = Some mbar.(mr_id) /\
  print_nvvm_op (NvvmMbarArrive dst_tok mbar count_ssa) =
    match count_ssa with
    | None => dst_tok ++ " = nvvm.mbarrier.arrive " ++ mbar.(mr_ptr_ssa) ++ " : !llvm.ptr<3> -> i64"
    | Some cnt => dst_tok ++ " = nvvm.mbarrier.arrive " ++ mbar.(mr_ptr_ssa) ++ ", " ++ cnt ++ " : !llvm.ptr<3> -> i64"
    end.
Proof. intros; split; reflexivity. Qed.

Lemma print_mbar_arrive_remote_preserves_fields : forall mbar count_ssa,
  nvvm_op_mbar_id (NvvmMbarArriveRemote mbar count_ssa) = Some mbar.(mr_id) /\
  print_nvvm_op (NvvmMbarArriveRemote mbar count_ssa) =
    match count_ssa with
    | None => "nvvm.mbarrier.arrive " ++ mbar.(mr_ptr_ssa) ++ " : !llvm.ptr<7>"
    | Some cnt => "nvvm.mbarrier.arrive " ++ mbar.(mr_ptr_ssa) ++ ", " ++ cnt ++ " : !llvm.ptr<7>"
    end.
Proof. intros; split; reflexivity. Qed.

Lemma print_mbar_expect_tx_preserves_fields : forall mbar tx_ssa tx_bytes,
  nvvm_op_mbar_id (NvvmMbarArriveExpectTx mbar tx_ssa tx_bytes) = Some mbar.(mr_id) /\
  nvvm_op_tx_bytes (NvvmMbarArriveExpectTx mbar tx_ssa tx_bytes) = Some tx_bytes /\
  print_nvvm_op (NvvmMbarArriveExpectTx mbar tx_ssa tx_bytes) =
    "nvvm.mbarrier.arrive.expect_tx " ++ mbar.(mr_ptr_ssa) ++ ", " ++ tx_ssa ++
    " : !llvm.ptr<3>, i32".
Proof. intros; repeat split; reflexivity. Qed.

Lemma print_named_barrier_preserves_fields : forall id_ssa count_ssa bar_id count,
  nvvm_op_named_barrier (NvvmNamedBarrier id_ssa count_ssa bar_id count) = Some (bar_id, count) /\
  print_nvvm_op (NvvmNamedBarrier id_ssa count_ssa bar_id count) =
    "nvvm.barrier id = " ++ id_ssa ++ " number_of_threads = " ++ count_ssa.
Proof. intros; split; reflexivity. Qed.

Lemma nvvm_op_wgmma_fields_spec :
  forall acc da db m n k sd sa sb,
    nvvm_op_wgmma_acc (NvvmWgmmaMmaAsync acc da db m n k sd sa sb) = Some acc /\
    nvvm_op_wgmma_reg_group (NvvmWgmmaMmaAsync acc da db m n k sd sa sb) = Some acc.(arr_reg_group) /\
    nvvm_op_smem_slots (NvvmWgmmaMmaAsync acc da db m n k sd sa sb) = [da; db].
Proof. intros; repeat split; reflexivity. Qed.

Lemma sum_tma_box_bytes_app : forall xs ys,
  sum_tma_box_bytes (xs ++ ys)%list =
  (sum_tma_box_bytes xs + sum_tma_box_bytes ys)%nat.
Proof.
  induction xs as [|x rest IH]; intros ys.
  - reflexivity.
  - simpl. rewrite IH. lia.
Qed.

Lemma sum_tma_box_bytes_cons_tma :
  forall slot tmap mbar coords mask bytes rest,
    sum_tma_box_bytes (NvvmCpAsyncBulkTensorLoad slot tmap mbar coords mask bytes :: rest) =
    (bytes + sum_tma_box_bytes rest)%nat.
Proof. reflexivity. Qed.

Lemma async_mlir_nvvm_ops_seq : forall stmts,
  async_mlir_nvvm_ops (async_seq stmts) = flat_map async_mlir_nvvm_ops stmts.
Proof.
  induction stmts as [|s rest IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma async_mlir_nvvm_ops_app : forall xs ys,
  async_mlir_nvvm_ops (async_seq (xs ++ ys)%list) =
  (async_mlir_nvvm_ops (async_seq xs) ++ async_mlir_nvvm_ops (async_seq ys))%list.
Proof.
  intros xs ys.
  rewrite !async_mlir_nvvm_ops_seq, flat_map_app.
  reflexivity.
Qed.

Lemma async_mlir_smem_slots_seq : forall stmts,
  async_mlir_smem_slots (async_seq stmts) = flat_map async_mlir_smem_slots stmts.
Proof.
  induction stmts as [|s rest IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma async_mlir_smem_slots_app : forall xs ys,
  async_mlir_smem_slots (async_seq (xs ++ ys)%list) =
  (async_mlir_smem_slots (async_seq xs) ++ async_mlir_smem_slots (async_seq ys))%list.
Proof.
  intros xs ys.
  rewrite !async_mlir_smem_slots_seq, flat_map_app.
  reflexivity.
Qed.

(** ** Role vs. branch conditionals print differently *)

Lemma nvvm_append_cancel_l : forall p s1 s2 : string,
  (p ++ s1)%string = (p ++ s2)%string -> s1 = s2.
Proof.
  induction p as [|c p IH]; intros s1 s2 H; [exact H|].
  simpl in H. inversion H. apply IH. assumption.
Qed.

Lemma nvvm_append_assoc : forall a b c : string,
  ((a ++ b) ++ c)%string = (a ++ (b ++ c))%string.
Proof.
  induction a as [|x a IH]; intros b c; [reflexivity|]. simpl. rewrite IH. reflexivity.
Qed.

Lemma nvvm_role_if_attr_tail_neq : forall active elected,
  (nvvm_role_if_attr active elected ++ nvvm_newline)%string <> nvvm_newline.
Proof. intros active elected H. unfold nvvm_role_if_attr in H. discriminate H. Qed.

(** For every hook, context, predicate/condition name and bodies, the printed
    [AsyncRoleIf] differs from the printed [AsyncBranchIf]; the difference is
    exactly the role attribute carrying [active] and [elected]. *)
Theorem print_role_if_neq_branch_if :
  forall h ctx indent pred active elected tb eo,
    print_async_mlir_stmt_with h ctx indent (AsyncRoleIf pred active elected tb eo) <>
    print_async_mlir_stmt_with h ctx indent (AsyncBranchIf pred tb eo).
Proof.
  intros h ctx indent pred active elected tb eo H.
  destruct eo as [eb|]; cbn [print_async_mlir_stmt_with] in H;
    repeat (apply nvvm_append_cancel_l in H || rewrite ?nvvm_append_assoc in H);
    simpl in H; inversion H; eapply nvvm_role_if_attr_tail_neq; eassumption.
Qed.

Lemma print_role_if_attr_spec :
  forall h ctx indent pred active elected tb,
    print_async_mlir_stmt_with h ctx indent (AsyncRoleIf pred active elected tb None) =
    (indent ++ "scf.if " ++ pred ++ " {" ++ nvvm_newline ++
     print_async_mlir_stmt_with h ctx (indent ++ "  ") tb ++
     indent ++ "}" ++ nvvm_role_if_attr active elected ++ nvvm_newline)%string.
Proof. reflexivity. Qed.

Lemma print_tma_load_box_bytes :
  forall sp spc mp slot tmap mbar coords mask bytes,
    print_nvvm_op_at sp spc mp (NvvmCpAsyncBulkTensorLoad slot tmap mbar coords mask bytes) =
    ("nvvm.cp.async.bulk.tensor.shared.cluster.global " ++
     spc slot ++ ", " ++ tmap ++ ", " ++ mp mbar ++ ", box[" ++ nvvm_join ", " coords ++ "]" ++
     (match mask with Some m => " multicast_mask = " ++ m | None => "" end) ++
     nvvm_box_bytes_attr bytes ++ " : !llvm.ptr<7>, !llvm.ptr")%string.
Proof. reflexivity. Qed.
