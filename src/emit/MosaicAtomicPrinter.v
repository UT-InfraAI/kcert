(** * Minimal-TCB Atomic Mosaic MLIR AST Printer & DMA Manifest (Layer 2 — Kcert.Emit)

    Single-source-of-truth trusted serializer for Google TPU v5e ([tpu_v5e@v0])
    and TPU v6e / Trillium ([tpu_v6e@v0]) deterministic Mosaic MLIR kernels:
    - Closed typed statement AST ([mosaic_stmt]) matching the exact whitelisted
      Mosaic MLIR ops in [runtime/backend/mosaic_tpu.py], with ZERO raw-string
      escape constructors and ZERO workload-specific identifiers.
    - Every SSA / function identifier is validated by [mosaic_valid_identb];
      no [fastmath<...>] flag other than absent can ever be emitted.
    - Direct non-tautological DMA & VMEM lifecycle extraction
      ([extract_mosaic_dma]) and MXU geometry checking ([mosaic_stmts_geom_okb])
      directly over the emitted [list mosaic_stmt].
    - Deterministic JSON manifest ([render_mosaic_manifest_json], schema
      [kcert.tpu-dma-manifest/v1]) for independent MLIR AST translation
      validation in [runtime/backend/mosaic_tpu.py].

    Zero custom axioms. Zero [Admitted]. Strict Layer 2 ([Kcert.Emit]) compliance. *)

From Stdlib Require Import Strings.String Strings.Ascii Lists.List ZArith.ZArith
  Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Baseline TpuScratchpad TpuDmaLifecycle.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Baseline.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Closed Typed Mosaic MLIR Primitives & Statement AST *)

Inductive mosaic_dtype : Type :=
| MosBf16
| MosF32
| MosI32
| MosU32.

Inductive mosaic_idx : Type :=
| MidxConst (z : Z)
| MidxVar (iv : string)
| MidxVarAdd (iv : string) (delta : Z)
| MidxVarSub (iv : string) (delta : Z).

Inductive mosaic_accum_mode : Type :=
| MaccFalse
| MaccTrue
| MaccGtZero (iv : string).

Inductive mosaic_reduce_op : Type :=
| MredMax
| MredAdd.

Inductive mosaic_unary_op : Type :=
| MunExp
| MunTanh
| MunRsqrt
| MunReciprocal
| MunNeg
| MunAbs
| MunSqrt
| MunCastBf16
| MunCastF32
| MunCopy.

Inductive mosaic_binary_op : Type :=
| MbinAdd
| MbinSub
| MbinMul
| MbinDiv
| MbinMax
| MbinMin.

Inductive mosaic_scalar_op : Type :=
| MscAdd
| MscSub
| MscMul
| MscDiv
| MscMax
| MscMin
| MscFill.

Inductive mosaic_float : Type :=
| MfltInt (z : Z)
| MfltSci (mantissa exp10 : Z).

Record mosaic_hbm_arg : Type := mk_mosaic_hbm_arg {
  mha_var : string;
  mha_shape : list nat;
  mha_dtype : mosaic_dtype
}.

Inductive mosaic_stmt : Type :=
| MsVmemAlloc (buf_id : nat) (var : string) (shape : list nat) (dt : mosaic_dtype)
    (buf : tpu_vmem_buf) (zeroed : bool)
| MsVmemZero (buf_id : nat) (var : string)
| MsVmemUse (buf_id : nat) (require_zeroed : bool)
| MsVmemFree (buf_id : nat)
| MsEnqueueDma (sem : Z) (vmem_buf_id : nat) (bytes : Z)
    (src_var : string) (src_idx : list mosaic_idx)
    (dst_var : string) (dst_idx : list mosaic_idx)
    (rows cols : nat)
| MsWaitDma (sem : Z)
| MsMatmul (lhs_id rhs_id acc_id : nat) (lhs_var rhs_var acc_var : string)
    (m n k : nat) (acc_mode : mosaic_accum_mode)
| MsXluTranspose (src_id dst_id : nat) (src_var dst_var : string) (rows cols : nat)
| MsVpuReduce (src_id dst_id : nat) (src_var dst_var : string)
    (op : mosaic_reduce_op) (axis rows cols : nat)
| MsVpuUnary (src_id dst_id : nat) (src_var dst_var : string)
    (op : mosaic_unary_op) (domain_opt : option (mosaic_float * mosaic_float))
    (dims_opt : option (nat * nat))
| MsVpuBinary (lhs_id rhs_id dst_id : nat) (lhs_var rhs_var dst_var : string)
    (op : mosaic_binary_op) (dims_opt : option (nat * nat))
| MsVpuScalar (src_opt : option (nat * string)) (dst_id : nat) (dst_var : string)
    (op : mosaic_scalar_op) (val : mosaic_float) (dims_opt : option (nat * nat))
| MsFor (iv : string) (start stop step : Z) (body : list mosaic_stmt).

Record mosaic_kernel : Type := mk_mosaic_kernel {
  mk_name : string;
  mk_args : list mosaic_hbm_arg;
  mk_body : list mosaic_stmt
}.

(** ** 2. Strict Identifier, Shape, MXU Geometry & Fastmath-None Validators *)

Definition mosaic_ident_startb (c : ascii) : bool :=
  let n := nat_of_ascii c in
  ((65 <=? n) && (n <=? 90))%nat || ((97 <=? n) && (n <=? 122))%nat || (n =? 95)%nat.

Definition mosaic_ident_contb (c : ascii) : bool :=
  let n := nat_of_ascii c in
  mosaic_ident_startb c || ((48 <=? n) && (n <=? 57))%nat.

Fixpoint mosaic_ident_tailb (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c rest => mosaic_ident_contb c && mosaic_ident_tailb rest
  end.

Definition mosaic_valid_identb (s : string) : bool :=
  match s with
  | EmptyString => false
  | String c rest => mosaic_ident_startb c && mosaic_ident_tailb rest
  end.

Definition mosaic_dtype_bytes (dt : mosaic_dtype) : Z :=
  match dt with MosBf16 => 2%Z | MosF32 | MosI32 | MosU32 => 4%Z end.

Definition mosaic_target_gen (target : baseline_target) : option tpu_gen :=
  let arch := selection_architecture (selected_identity target) in
  if String.eqb arch "tpu_v5e" then Some TpuV5e
  else if String.eqb arch "tpu_v6e" then Some TpuV6e
  else None.

Definition mosaic_arch_name (gen : tpu_gen) : string :=
  match gen with TpuV5e => "tpu_v5e" | TpuV6e => "tpu_v6e" end.

Fixpoint mosaic_shape_elems (sh : list nat) : nat :=
  match sh with [] => 1%nat | d :: rest => (d * mosaic_shape_elems rest)%nat end.

Definition mosaic_shape_validb (sh : list nat) : bool :=
  ((Nat.eqb (length sh) 1) || (Nat.eqb (length sh) 2)) && forallb (Nat.ltb 0) sh.

Definition mosaic_idx_validb (idx : mosaic_idx) : bool :=
  match idx with
  | MidxConst _ => true
  | MidxVar iv => mosaic_valid_identb iv
  | MidxVarAdd iv d | MidxVarSub iv d => mosaic_valid_identb iv && (0 <=? d)%Z
  end.

Definition mosaic_idx_list_validb (xs : list mosaic_idx) : bool :=
  (Nat.leb (length xs) 2) && forallb mosaic_idx_validb xs.

Definition mosaic_accum_validb (am : mosaic_accum_mode) : bool :=
  match am with MaccFalse | MaccTrue => true | MaccGtZero iv => mosaic_valid_identb iv end.

Definition mosaic_hbm_arg_validb (a : mosaic_hbm_arg) : bool :=
  mosaic_valid_identb (mha_var a) && mosaic_shape_validb (mha_shape a).

(** MXU geometry + positive-bounds + top-level alloc check directly over [mosaic_stmt]. *)
Fixpoint mosaic_stmt_geom_okb (gen : tpu_gen) (top_level : bool) (st : mosaic_stmt) {struct st} : bool :=
  let fix go (tl : bool) (xs : list mosaic_stmt) {struct xs} : bool :=
    match xs with [] => true | s :: rest => mosaic_stmt_geom_okb gen tl s && go tl rest end in
  let mxu := tpu_mxu_dim gen in
  match st with
  | MsVmemAlloc _ var sh dt buf _ =>
      top_level && mosaic_valid_identb var && mosaic_shape_validb sh &&
      (Z.of_nat (mosaic_shape_elems sh) * mosaic_dtype_bytes dt <=? tvb_byte_len buf)%Z
  | MsVmemZero _ var => mosaic_valid_identb var
  | MsVmemUse _ _ | MsVmemFree _ => true
  | MsEnqueueDma sem _ _ sv si dv di rows _ =>
      tpu_dma_sem_validb sem && mosaic_valid_identb sv && mosaic_valid_identb dv &&
      mosaic_idx_list_validb si && mosaic_idx_list_validb di && Nat.ltb 0 rows
  | MsWaitDma sem => tpu_dma_sem_validb sem
  | MsMatmul _ _ _ lv rv av m n k am =>
      mosaic_valid_identb lv && mosaic_valid_identb rv && mosaic_valid_identb av &&
      mosaic_accum_validb am &&
      (1 <=? Z.of_nat m)%Z && (Z.of_nat m <=? mxu)%Z &&
      (1 <=? Z.of_nat n)%Z && (Z.of_nat n <=? mxu)%Z &&
      (1 <=? Z.of_nat k)%Z && (Z.of_nat k <=? mxu)%Z
  | MsXluTranspose _ _ sv dv rows cols =>
      mosaic_valid_identb sv && mosaic_valid_identb dv && Nat.ltb 0 rows && Nat.ltb 0 cols
  | MsVpuReduce _ _ sv dv _ axis rows cols =>
      mosaic_valid_identb sv && mosaic_valid_identb dv &&
      (Nat.eqb axis 0 || Nat.eqb axis 1) && Nat.ltb 0 rows && Nat.ltb 0 cols
  | MsVpuUnary _ _ sv dv _ _ dims_opt =>
      mosaic_valid_identb sv && mosaic_valid_identb dv &&
      match dims_opt with Some (r, c) => Nat.ltb 0 r && Nat.ltb 0 c | None => true end
  | MsVpuBinary _ _ _ lv rv dv _ dims_opt =>
      mosaic_valid_identb lv && mosaic_valid_identb rv && mosaic_valid_identb dv &&
      match dims_opt with Some (r, c) => Nat.ltb 0 r && Nat.ltb 0 c | None => true end
  | MsVpuScalar src_opt _ dv op _ dims_opt =>
      mosaic_valid_identb dv &&
      match op, src_opt with
      | MscFill, None => true
      | MscFill, Some _ => false
      | _, Some (_, sv) => mosaic_valid_identb sv
      | _, None => false
      end &&
      match dims_opt with Some (r, c) => Nat.ltb 0 r && Nat.ltb 0 c | None => true end
  | MsFor iv start stop step body =>
      mosaic_valid_identb iv && (0 <? step)%Z && (start <=? stop)%Z &&
      negb (Nat.eqb (length body) 0) && go false body
  end.

Fixpoint mosaic_stmts_geom_okb (gen : tpu_gen) (stmts : list mosaic_stmt) : bool :=
  match stmts with
  | [] => true
  | s :: rest => mosaic_stmt_geom_okb gen true s && mosaic_stmts_geom_okb gen rest
  end.

(** ** 3. Minimal-TCB Atomic Mosaic MLIR Serializer *)

Definition render_mosaic_dtype (dt : mosaic_dtype) : string :=
  match dt with MosBf16 => "bf16" | MosF32 => "f32" | MosI32 => "i32" | MosU32 => "u32" end.

Definition render_mosaic_memref (sh : list nat) (dt : mosaic_dtype) (vmem : bool) : string :=
  let dims := normalized_join "x" (map normalized_natural sh) in
  let sp := if vmem then ", #tpu.vmem" else "" in
  "memref<" ++ dims ++ "x" ++ render_mosaic_dtype dt ++ sp ++ ">".

Definition render_mosaic_idx (idx : mosaic_idx) : string :=
  match idx with
  | MidxConst z => normalized_decimal z
  | MidxVar iv => "%" ++ iv
  | MidxVarAdd iv d => "%" ++ iv ++ " + " ++ normalized_decimal d
  | MidxVarSub iv d => "%" ++ iv ++ " - " ++ normalized_decimal d
  end.

Definition render_mosaic_idx_opt (xs : list mosaic_idx) : string :=
  match xs with
  | [] => ""
  | _ => "[" ++ normalized_join ", " (map render_mosaic_idx xs) ++ "]"
  end.

Definition render_mosaic_accum (am : mosaic_accum_mode) : string :=
  match am with
  | MaccFalse => "false"
  | MaccTrue => "true"
  | MaccGtZero iv => "(%" ++ iv ++ " > 0)"
  end.

Definition render_mosaic_float (f : mosaic_float) : string :=
  match f with
  | MfltInt z => normalized_decimal z
  | MfltSci m e => normalized_decimal m ++ "e" ++ normalized_decimal e
  end.

Definition render_mosaic_reduce (op : mosaic_reduce_op) : string :=
  match op with MredMax => "max" | MredAdd => "add" end.

Definition render_mosaic_unary (op : mosaic_unary_op) : string :=
  match op with
  | MunExp => "exp" | MunTanh => "tanh" | MunRsqrt => "rsqrt"
  | MunReciprocal => "reciprocal" | MunNeg => "neg" | MunAbs => "abs"
  | MunSqrt => "sqrt" | MunCastBf16 => "cast_bf16" | MunCastF32 => "cast_f32" | MunCopy => "copy"
  end.

Definition render_mosaic_binary (op : mosaic_binary_op) : string :=
  match op with
  | MbinAdd => "add" | MbinSub => "sub" | MbinMul => "mul"
  | MbinDiv => "div" | MbinMax => "max" | MbinMin => "min"
  end.

Definition render_mosaic_scalar (op : mosaic_scalar_op) : string :=
  match op with
  | MscAdd => "add" | MscSub => "sub" | MscMul => "mul" | MscDiv => "div"
  | MscMax => "max" | MscMin => "min" | MscFill => "fill"
  end.

Definition render_mosaic_dims_tail (dims_opt : option (nat * nat)) : string :=
  match dims_opt with
  | Some (r, c) => ", rows = " ++ normalized_natural r ++ ", cols = " ++ normalized_natural c
  | None => ""
  end.

Fixpoint render_mosaic_stmt_ind (ind : string) (st : mosaic_stmt) {struct st} : string :=
  let fix go (i : string) (xs : list mosaic_stmt) {struct xs} : string :=
    match xs with [] => "" | s :: rest => render_mosaic_stmt_ind i s ++ go i rest end in
  let nl_s := normalized_newline in
  match st with
  | MsVmemAlloc _ var sh dt buf zeroed =>
      let alloc :=
        ind ++ "%" ++ var ++ " = tpu.vmem_alloc {byte_offset = " ++
        normalized_decimal (tvb_byte_start buf) ++ ", byte_len = " ++
        normalized_decimal (tvb_byte_len buf) ++ "} : " ++
        render_mosaic_memref sh dt true ++ nl_s in
      if zeroed then alloc ++ ind ++ "tpu.vmem_zero %" ++ var ++ nl_s else alloc
  | MsVmemZero _ var => ind ++ "tpu.vmem_zero %" ++ var ++ nl_s
  | MsVmemUse _ _ | MsVmemFree _ => ""
  | MsEnqueueDma sem _ _ sv si dv di rows cols =>
      let cols_s := if Nat.eqb cols 0 then "" else ", cols = " ++ normalized_natural cols in
      ind ++ "tpu.enqueue_dma %" ++ sv ++ render_mosaic_idx_opt si ++
      ", %" ++ dv ++ render_mosaic_idx_opt di ++
      " {rows = " ++ normalized_natural rows ++ cols_s ++
      ", sem = " ++ normalized_decimal sem ++ "}" ++ nl_s
  | MsWaitDma sem => ind ++ "tpu.wait_dma {sem = " ++ normalized_decimal sem ++ "}" ++ nl_s
  | MsMatmul _ _ _ lv rv av m n k am =>
      ind ++ "tpu.matmul %" ++ lv ++ ", %" ++ rv ++ ", %" ++ av ++
      " {m = " ++ normalized_natural m ++ ", n = " ++ normalized_natural n ++
      ", k = " ++ normalized_natural k ++ ", accumulate = " ++ render_mosaic_accum am ++ "}" ++ nl_s
  | MsXluTranspose _ _ sv dv rows cols =>
      ind ++ "tpu.xlu_transpose %" ++ sv ++ ", %" ++ dv ++
      " {rows = " ++ normalized_natural rows ++ ", cols = " ++ normalized_natural cols ++ "}" ++ nl_s
  | MsVpuReduce _ _ sv dv op axis rows cols =>
      ind ++ "tpu.vpu_reduce %" ++ sv ++ ", %" ++ dv ++
      " {op = """ ++ render_mosaic_reduce op ++ """, axis = " ++ normalized_natural axis ++
      ", rows = " ++ normalized_natural rows ++ ", cols = " ++ normalized_natural cols ++ "}" ++ nl_s
  | MsVpuUnary _ _ sv dv op dom_opt dims_opt =>
      let dom := match dom_opt with
        | Some (lo, hi) => ", domain_lo = " ++ render_mosaic_float lo ++ ", domain_hi = " ++ render_mosaic_float hi
        | None => "" end in
      ind ++ "tpu.vpu_unary %" ++ sv ++ ", %" ++ dv ++
      " {op = """ ++ render_mosaic_unary op ++ """" ++ dom ++ render_mosaic_dims_tail dims_opt ++ "}" ++ nl_s
  | MsVpuBinary _ _ _ lv rv dv op dims_opt =>
      ind ++ "tpu.vpu_binary %" ++ lv ++ ", %" ++ rv ++ ", %" ++ dv ++
      " {op = """ ++ render_mosaic_binary op ++ """" ++ render_mosaic_dims_tail dims_opt ++ "}" ++ nl_s
  | MsVpuScalar src_opt _ dv op val dims_opt =>
      let ops := match src_opt with Some (_, sv) => "%" ++ sv ++ ", %" ++ dv | None => "%" ++ dv end in
      ind ++ "tpu.vpu_scalar " ++ ops ++
      " {op = """ ++ render_mosaic_scalar op ++ """, value = " ++ render_mosaic_float val ++
      render_mosaic_dims_tail dims_opt ++ "}" ++ nl_s
  | MsFor iv start stop step body =>
      ind ++ "scf.for %" ++ iv ++ " = " ++ normalized_decimal start ++ " to " ++
      normalized_decimal stop ++ " step " ++ normalized_decimal step ++ " {" ++ nl_s ++
      go (ind ++ "  ") body ++
      ind ++ "}" ++ nl_s
  end.

Fixpoint render_mosaic_stmts (ind : string) (stmts : list mosaic_stmt) : string :=
  match stmts with
  | [] => ""
  | s :: rest => render_mosaic_stmt_ind ind s ++ render_mosaic_stmts ind rest
  end.

Definition render_mosaic_hbm_arg (a : mosaic_hbm_arg) : string :=
  "%" ++ mha_var a ++ ": " ++ render_mosaic_memref (mha_shape a) (mha_dtype a) false.

Definition render_mosaic_kernel (k : mosaic_kernel) : string :=
  let nl_s := normalized_newline in
  "module {" ++ nl_s ++
  "  func.func @" ++ mk_name k ++ "(" ++
  normalized_join ", " (map render_mosaic_hbm_arg (mk_args k)) ++ ") {" ++ nl_s ++
  render_mosaic_stmts "    " (mk_body k) ++
  "    return" ++ nl_s ++
  "  }" ++ nl_s ++
  "}" ++ nl_s.

(** ** 4. Non-Tautological DMA & VMEM Lifecycle Extraction Over [list mosaic_stmt] *)

Fixpoint extract_mosaic_dma_stmt (st : mosaic_stmt) {struct st} : list tpu_dma_op :=
  let fix go (xs : list mosaic_stmt) {struct xs} : list tpu_dma_op :=
    match xs with [] => [] | s :: r => app (extract_mosaic_dma_stmt s) (go r) end in
  match st with
  | MsVmemAlloc bid _ _ _ buf z => [OpVmemAlloc bid buf z]
  | MsVmemZero bid _ => [OpVmemZero bid]
  | MsVmemUse bid req => [OpVmemUse bid req]
  | MsVmemFree bid => [OpVmemFree bid]
  | MsEnqueueDma sem bid bytes _ _ _ _ _ _ => [OpDmaStart sem bid bytes]
  | MsWaitDma sem => [OpDmaWait sem]
  | MsMatmul lid rid aid _ _ _ _ _ _ _ => [OpVmemUse lid false; OpVmemUse rid false; OpVmemUse aid false]
  | MsXluTranspose sid did _ _ _ _ => [OpVmemUse sid false; OpVmemUse did false]
  | MsVpuReduce sid did _ _ _ _ _ _ => [OpVmemUse sid false; OpVmemUse did false]
  | MsVpuUnary sid did _ _ _ _ _ => [OpVmemUse sid false; OpVmemUse did false]
  | MsVpuBinary lid rid did _ _ _ _ _ => [OpVmemUse lid false; OpVmemUse rid false; OpVmemUse did false]
  | MsVpuScalar (Some (sid, _)) did _ _ _ _ => [OpVmemUse sid false; OpVmemUse did false]
  | MsVpuScalar None did _ _ _ _ => [OpVmemUse did false]
  | MsFor _ _ _ _ body => go body
  end.

Fixpoint extract_mosaic_dma (stmts : list mosaic_stmt) : list tpu_dma_op :=
  match stmts with
  | [] => []
  | s :: rest => app (extract_mosaic_dma_stmt s) (extract_mosaic_dma rest)
  end.

(** ** 5. JSON DMA Manifest Serializer ([kcert.tpu-dma-manifest/v1]) *)

Definition mos_qstr (s : string) : string := """" ++ s ++ """".

Fixpoint mosaic_collect_vmem_allocs (st : mosaic_stmt) {struct st} : list string :=
  let fix go (xs : list mosaic_stmt) {struct xs} : list string :=
    match xs with [] => [] | s :: r => app (mosaic_collect_vmem_allocs s) (go r) end in
  match st with
  | MsVmemAlloc bid var sh dt buf _ =>
      ["{" ++
       mos_qstr "buf_id" ++ ":" ++ normalized_natural bid ++ "," ++
       mos_qstr "name" ++ ":" ++ mos_qstr ("%" ++ var) ++ "," ++
       mos_qstr "byte_offset" ++ ":" ++ normalized_decimal (tvb_byte_start buf) ++ "," ++
       mos_qstr "byte_len" ++ ":" ++ normalized_decimal (tvb_byte_len buf) ++ "," ++
       mos_qstr "shape" ++ ":[" ++ normalized_join "," (map normalized_natural sh) ++ "]," ++
       mos_qstr "dtype" ++ ":" ++ mos_qstr (render_mosaic_dtype dt) ++ "}"]
  | MsFor _ _ _ _ body => go body
  | _ => []
  end.

Definition mosaic_accum_json (am : mosaic_accum_mode) : string :=
  match am with
  | MaccFalse => "false"
  | MaccTrue => "true"
  | MaccGtZero iv => mos_qstr ("(%" ++ iv ++ " > 0)")
  end.

Fixpoint mosaic_collect_ops (st : mosaic_stmt) {struct st} : list string :=
  let fix go (xs : list mosaic_stmt) {struct xs} : list string :=
    match xs with [] => [] | s :: r => app (mosaic_collect_ops s) (go r) end in
  match st with
  | MsVmemAlloc _ var _ _ _ true | MsVmemZero _ var =>
      ["{" ++ mos_qstr "kind" ++ ":" ++ mos_qstr "vmem_zero" ++ "," ++
       mos_qstr "buf" ++ ":" ++ mos_qstr ("%" ++ var) ++ "}"]
  | MsEnqueueDma sem _ _ sv _ dv _ rows cols =>
      let cols_j := if Nat.eqb cols 0 then "null" else normalized_natural cols in
      ["{" ++ mos_qstr "kind" ++ ":" ++ mos_qstr "enqueue_dma" ++ "," ++
       mos_qstr "sem" ++ ":" ++ normalized_decimal sem ++ "," ++
       mos_qstr "src" ++ ":" ++ mos_qstr ("%" ++ sv) ++ "," ++
       mos_qstr "dst" ++ ":" ++ mos_qstr ("%" ++ dv) ++ "," ++
       mos_qstr "rows" ++ ":" ++ normalized_natural rows ++ "," ++
       mos_qstr "cols" ++ ":" ++ cols_j ++ "}"]
  | MsWaitDma sem =>
      ["{" ++ mos_qstr "kind" ++ ":" ++ mos_qstr "wait_dma" ++ "," ++
       mos_qstr "sem" ++ ":" ++ normalized_decimal sem ++ "}"]
  | MsMatmul _ _ _ lv rv av m n k am =>
      ["{" ++ mos_qstr "kind" ++ ":" ++ mos_qstr "matmul" ++ "," ++
       mos_qstr "lhs" ++ ":" ++ mos_qstr ("%" ++ lv) ++ "," ++
       mos_qstr "rhs" ++ ":" ++ mos_qstr ("%" ++ rv) ++ "," ++
       mos_qstr "acc" ++ ":" ++ mos_qstr ("%" ++ av) ++ "," ++
       mos_qstr "m" ++ ":" ++ normalized_natural m ++ "," ++
       mos_qstr "n" ++ ":" ++ normalized_natural n ++ "," ++
       mos_qstr "k" ++ ":" ++ normalized_natural k ++ "," ++
       mos_qstr "accumulate" ++ ":" ++ mosaic_accum_json am ++ "}"]
  | MsFor _ _ _ _ body => go body
  | _ => []
  end.

Definition render_mosaic_manifest_json (gen : tpu_gen) (k : mosaic_kernel) : string :=
  let allocs := List.concat (map mosaic_collect_vmem_allocs (mk_body k)) in
  let ops    := List.concat (map mosaic_collect_ops (mk_body k)) in
  "{" ++
  mos_qstr "schema" ++ ":" ++ mos_qstr "kcert.tpu-dma-manifest/v1" ++ "," ++
  mos_qstr "kernel_name" ++ ":" ++ mos_qstr (mk_name k) ++ "," ++
  mos_qstr "tpu_arch" ++ ":" ++ mos_qstr (mosaic_arch_name gen) ++ "," ++
  mos_qstr "mxu_dim" ++ ":" ++ normalized_decimal (tpu_mxu_dim gen) ++ "," ++
  mos_qstr "vmem_bytes_limit" ++ ":" ++ normalized_decimal (tpu_vmem_bytes_limit gen) ++ "," ++
  mos_qstr "vmem_allocs" ++ ":[" ++ normalized_join "," allocs ++ "]," ++
  mos_qstr "ops" ++ ":[" ++ normalized_join "," ops ++ "]}".

(** ** 6. Verified Emitter & Closed Soundness Theorems *)

Definition mosaic_kernel_validb (gen : tpu_gen) (k : mosaic_kernel) : bool :=
  mosaic_valid_identb (mk_name k) &&
  forallb mosaic_hbm_arg_validb (mk_args k) &&
  mosaic_stmts_geom_okb gen (mk_body k) &&
  tpu_dma_checkb (tpu_vmem_bytes_limit gen) tpu_dma_init
    (extract_mosaic_dma (mk_body k)).

Definition emit_verified_mosaic_kernel (target : baseline_target) (k : mosaic_kernel)
    : option (string * string) :=
  match mosaic_target_gen target with
  | None => None
  | Some gen =>
      if mosaic_kernel_validb gen k then
        Some (render_mosaic_kernel k, render_mosaic_manifest_json gen k)
      else None
  end.

Theorem emit_verified_mosaic_rejects_non_tpu : forall target k,
  mosaic_target_gen target = None ->
  emit_verified_mosaic_kernel target k = None.
Proof.
  intros target k Hnone.
  unfold emit_verified_mosaic_kernel. rewrite Hnone. reflexivity.
Qed.

Theorem emit_verified_mosaic_rejects_cuda_and_trn : forall dev k,
  emit_verified_mosaic_kernel (a100_default_target dev) k = None /\
  emit_verified_mosaic_kernel (h100_default_target dev) k = None /\
  emit_verified_mosaic_kernel (trn1_default_target dev) k = None /\
  emit_verified_mosaic_kernel (trn2_default_target dev) k = None.
Proof.
  intros dev k.
  repeat split; apply emit_verified_mosaic_rejects_non_tpu; reflexivity.
Qed.

Lemma mosaic_kernel_validb_parts : forall gen k,
  mosaic_kernel_validb gen k = true ->
  mosaic_stmts_geom_okb gen (mk_body k) = true /\
  tpu_dma_checkb (tpu_vmem_bytes_limit gen) tpu_dma_init
    (extract_mosaic_dma (mk_body k)) = true.
Proof.
  intros gen k Hv.
  unfold mosaic_kernel_validb in Hv.
  repeat rewrite Bool.andb_true_iff in Hv.
  destruct Hv as [[[_ _] Hgeom] Hdma].
  auto.
Qed.

Theorem emit_verified_mosaic_dma_sound : forall target k code manifest,
  emit_verified_mosaic_kernel target k = Some (code, manifest) ->
  exists gen st',
    mosaic_target_gen target = Some gen /\
    tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
      (extract_mosaic_dma (mk_body k)) = Some st' /\
    tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
    (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle).
Proof.
  intros target k code manifest Hemit.
  unfold emit_verified_mosaic_kernel in Hemit.
  destruct (mosaic_target_gen target) as [gen|] eqn:Hgen; [|discriminate].
  destruct (mosaic_kernel_validb gen k) eqn:Hv; [|discriminate].
  apply mosaic_kernel_validb_parts in Hv as [_ Hdma].
  destruct (tpu_dma_checkb_sound _ _ Hdma) as [st' [Hrun [Hinv Hidle]]].
  exists gen, st'. split; [reflexivity | split; [exact Hrun | split; [exact Hinv | exact Hidle]]].
Qed.

Lemma mosaic_stmts_geom_okb_forall : forall gen stmts,
  mosaic_stmts_geom_okb gen stmts = true ->
  forall st, In st stmts -> mosaic_stmt_geom_okb gen true st = true.
Proof.
  intros gen stmts.
  induction stmts as [|s rest IH]; intros Hall st Hin; [inversion Hin|].
  cbn [mosaic_stmts_geom_okb] in Hall.
  apply Bool.andb_true_iff in Hall as [Hs Hrest].
  destruct Hin as [<- | Hin]; [exact Hs | exact (IH Hrest st Hin)].
Qed.

Fixpoint mosaic_stmt_has_mxu_over (lim : nat) (st : mosaic_stmt) {struct st} : Prop :=
  let fix any (xs : list mosaic_stmt) {struct xs} : Prop :=
    match xs with [] => False | s :: r => mosaic_stmt_has_mxu_over lim s \/ any r end in
  match st with
  | MsMatmul _ _ _ _ _ _ m n k _ => (lim < m \/ lim < n \/ lim < k)%nat
  | MsFor _ _ _ _ body => any body
  | _ => False
  end.

Lemma mosaic_stmt_geom_okb_no_over : forall gen st tl,
  mosaic_stmt_geom_okb gen tl st = true ->
  ~ mosaic_stmt_has_mxu_over (Z.to_nat (tpu_mxu_dim gen)) st.
Proof.
  intros gen.
  fix IH 1.
  intros st tl Hok Hover.
  destruct st; cbn in Hover; try exact Hover.
  - clear IH. cbn [mosaic_stmt_geom_okb] in Hok.
    repeat rewrite Bool.andb_true_iff in Hok.
    destruct Hok as [[[[[[[[[_ _] _] _] _] Hm] _] Hn] _] Hk].
    apply Z.leb_le in Hm, Hn, Hk.
    destruct gen; cbn in *; lia.
  - cbn [mosaic_stmt_geom_okb] in Hok.
    apply Bool.andb_true_iff in Hok as [_ Hbody].
    revert body Hbody Hover.
    fix IHb 1. intros [|b bs] Hbody Hover; [exact Hover|].
    cbn in Hbody. apply Bool.andb_true_iff in Hbody as [Hb Hbs].
    destruct Hover as [H0 | H0]; [exact (IH b false Hb H0) | exact (IHb bs Hbs H0)].
Qed.

Theorem emit_verified_mosaic_v5e_rejects_256_mxu : forall dev k,
  Exists (mosaic_stmt_has_mxu_over 128%nat) (mk_body k) ->
  emit_verified_mosaic_kernel (tpu_v5e_default_target dev) k = None.
Proof.
  intros dev k Hover.
  unfold emit_verified_mosaic_kernel.
  change (mosaic_target_gen (tpu_v5e_default_target dev)) with (Some TpuV5e).
  cbn iota.
  destruct (mosaic_kernel_validb TpuV5e k) eqn:Hv; [|reflexivity].
  exfalso.
  apply mosaic_kernel_validb_parts in Hv as [Hgeom _].
  apply Exists_exists in Hover as [st [Hin Hst]].
  pose proof (mosaic_stmts_geom_okb_forall _ _ Hgeom _ Hin) as Hok.
  exact (mosaic_stmt_geom_okb_no_over TpuV5e st true Hok Hst).
Qed.
