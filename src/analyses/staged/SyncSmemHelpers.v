(** * Shared generator helpers for Wave 4 sync-SMEM composites (KCert #1706)

    Reusable typed MLIR builders over [AsyncGenMonad] and [AsyncBarrierKernel]:
    - batched [NvvmSmemStoreN] stores (disjoint sub-ranges in one slot write,
      zero extra barriers);
    - [NvvmGlobalVecLoad] / [NvvmGlobalVecStore] 16-byte global vector access;
    - inline strict-primitive expansions for all five declared software unary
      profiles ([ExpV2], [ExpApproxV1], [LogApproxV1], [Log1pApproxV1],
      [ErfApproxV1]);
    - typed evaluator for [floating_operation] and [stable_program];
    - 32-bit hex string parser for FP32 literal words. *)

From Stdlib Require Import Strings.String Strings.Ascii Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR FloatingBits FloatingConversions FloatingCompute
  FloatingOps FloatingSoftware FloatingValue NormalizedFloating NormalizedTypes NormalizedPrimitive
  NormalizedSoftware NormalizedSoftwareApprox NormalizedSoftwareLog NormalizedSoftwareErf.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncGenMonad AsyncBarrierKernel.
Import ListNotations.
Local Open Scope nat_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition ssh_alloc_n (k : nat) : M nat := fun s => (g_nx s, mk_gst (g_nx s + k) (g_out s)).

(** Chunked balanced [AsyncSeq] builder over a reversed statement list:
    keeps AST depth [<= 32 + log2(N/32)] so recursive passes stay well within
    the 1 MiB bytecode stack while keeping leaf printing linear. *)
Fixpoint ssh_take_rev (n : nat) (l acc : list async_mlir_stmt)
    : list async_mlir_stmt * list async_mlir_stmt :=
  match n, l with
  | S n', x :: rest => ssh_take_rev n' rest (x :: acc)
  | _, _ => (acc, l)
  end.

Definition ssh_seq_fwd (l : list async_mlir_stmt) : async_mlir_stmt :=
  match l with
  | [] => AsyncSkip
  | x :: r => fold_left (fun acc y => AsyncSeq acc y) r x
  end.

Fixpoint ssh_chunk_rev (fuel : nat) (l : list async_mlir_stmt) (acc : list async_mlir_stmt)
    : list async_mlir_stmt :=
  match fuel, l with
  | 0, _ | _, [] => acc
  | S fuel', _ =>
      let '(fwd_chunk, rest) := ssh_take_rev 32 l [] in
      ssh_chunk_rev fuel' rest (ssh_seq_fwd fwd_chunk :: acc)
  end.

Fixpoint ssh_pair_pass (l acc : list async_mlir_stmt) : list async_mlir_stmt :=
  match l with
  | a :: b :: rest => ssh_pair_pass rest (AsyncSeq a b :: acc)
  | [a] => rev_append acc [a]
  | [] => rev_append acc []
  end.

Fixpoint ssh_merge_bal (fuel : nat) (l : list async_mlir_stmt) : async_mlir_stmt :=
  match fuel, l with
  | _, [] => AsyncSkip
  | _, [x] => x
  | 0, x :: r => fold_left (fun acc y => AsyncSeq acc y) r x
  | S fuel', _ => ssh_merge_bal fuel' (ssh_pair_pass l [])
  end.

Definition ssh_seq_rev (l : list async_mlir_stmt) : async_mlir_stmt :=
  let chunks := ssh_chunk_rev (List.length l) l [] in
  ssh_merge_bal 32 chunks.

Definition ssh_region {A : Type} (m : M A) : M (A * async_mlir_stmt) := fun s =>
  let (a, s') := m (mk_gst (g_nx s) []) in ((a, ssh_seq_rev (g_out s')), mk_gst (g_nx s') (g_out s)).

Definition ssh_kf32w (w : Z) : M nat :=
  op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral w f32t))].

Definition ssh_fload (mref : nat) (mty : normalized_type) (ix : nat) : M nat :=
  op1 "memref.load" f32t [(mref, mty); (ix, idx)] [].

Definition ssh_fstore (val mref : nat) (mty : normalized_type) (ix : nat) : M unit :=
  emit (AsyncPrim (mkp "memref.store" [(val, f32t); (mref, mty); (ix, idx)] [] [])).

Definition ssh_f32_to_i32 (x : nat) : M nat := op1 "arith.bitcast" i32t [(x, f32t)] [].
Definition ssh_i32_to_f32 (x : nat) : M nat := op1 "arith.bitcast" f32t [(x, i32t)] [].

Definition ssh_fma (a b c : nat) : M nat :=
  op1 "math.fma" f32t [(a, f32t); (b, f32t); (c, f32t)] [].

Definition ssh_cmpf (pred : floating_predicate) (a b : nat) : M nat :=
  op1 "arith.cmpf" i1t [(a, f32t); (b, f32t)]
      [("predicate"%string, FloatingAttribute (FloatingPredicate pred))].

Definition ssh_idx_to_boff64 (c4 ix : nat) : M nat :=
  b <- ib "arith.muli" ix c4 ;;
  icast b i64t.

Definition ssh_f32_memref_ty (words : Z) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some words] NormalizedIdentity.

Definition ssh_f32_memref_text (words : Z) : string :=
  ("memref<" ++ nvvm_Z words ++ "xf32>")%string.

Definition ssh_smem_load_f32_at (buf base span off_i64 : nat) : M nat :=
  raw <- fresh ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) base span "" 4 None [] in
  emit (AsyncNvvm (NvvmSmemLoadAt t raw (mk_smem_slot_ref buf 0) l)) ;;;
  ssh_i32_to_f32 raw.

Definition ssh_smem_load_f32 (buf span off_i64 : nat) : M nat :=
  ssh_smem_load_f32_at buf 0 span off_i64.

Definition ssh_smem_store_f32 (buf span off_i64 val_f32 : nat) : M unit :=
  bits <- ssh_f32_to_i32 val_f32 ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) 0 span "" 4 None [] in
  emit (AsyncNvvm (NvvmSmemStoreN t (mk_smem_slot_ref buf 0) (bits, l) [])).

(** Store a non-empty batch of [(val_f32, base, span, off_i64)] words to one SMEM
    slot in a SINGLE [NvvmSmemStoreN] (one slot write for the epoch monitor,
    zero extra barriers; sub-ranges [[base, base+span)] must be pairwise disjoint). *)
Definition ssh_smem_store_f32_batch (buf : nat)
    (items : list (nat * nat * nat * nat)) : M unit :=
  converted <- mmap (fun '(val_f32, base, span, off_i64) =>
    bits <- ssh_f32_to_i32 val_f32 ;;
    ret (bits, mk_cp_line (async_ssa off_i64) base span "" 4 None [])) items ;;
  match converted with
  | [] => ret tt
  | w0 :: ws =>
      t <- tagq ;;
      emit (AsyncNvvm (NvvmSmemStoreN t (mk_smem_slot_ref buf 0) w0 ws))
  end.

(** 16-byte aligned 4-wide global FP32 vector load into 4 fresh scalar [f32] SSA regs. *)
Definition ssh_gvec_load4 (mref : nat) (words : Z) (ix : nat) : M (nat * nat * nat * nat) :=
  d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
  t <- tagq ;;
  emit (AsyncNvvm (NvvmGlobalVecLoad t [d0; d1; d2; d3] mref
                     (ssh_f32_memref_ty words) (ssh_f32_memref_text words) ix 16)) ;;;
  ret (d0, d1, d2, d3).

(** 4-way pointer-selected 16-byte aligned global FP32 vector load (1 load instead of 4). *)
Definition ssh_gvec_select_load4 (c_hi c_lo m0 m1 m2 m3 : nat) (words : Z) (ix : nat)
    : M (nat * nat * nat * nat) :=
  d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
  t <- tagq ;;
  emit (AsyncNvvm (NvvmGlobalSelectVecLoad4 t [d0; d1; d2; d3] c_hi c_lo m0 m1 m2 m3
                     (ssh_f32_memref_ty words) (ssh_f32_memref_text words) ix 16)) ;;;
  ret (d0, d1, d2, d3).

(** Store a non-empty batch of [(vals4, base, span, off_i64)] 16-byte [vector<4xf32>] quads
    to one SMEM slot in a single [NvvmSmemVecStoreN] ([STS.128], pairwise disjoint sub-ranges). *)
Definition ssh_smem_vec_store4_batch (buf : nat)
    (items : list (list nat * nat * nat * nat)) : M unit :=
  let converted := map (fun '(vals, base, span, off_i64) =>
    (vals, mk_cp_line (async_ssa off_i64) base span "" 16 None [])) items in
  match converted with
  | [] => ret tt
  | w0 :: ws =>
      t <- tagq ;;
      emit (AsyncNvvm (NvvmSmemVecStoreN t (mk_smem_slot_ref buf 0) w0 ws))
  end.

(** 16-byte aligned 4-wide global FP32 vector store from 4 scalar [f32] SSA regs. *)
Definition ssh_gvec_store4 (vals : list nat) (mref : nat) (words : Z) (ix : nat) : M unit :=
  t <- tagq ;;
  emit (AsyncNvvm (NvvmGlobalVecStore t vals mref
                     (ssh_f32_memref_ty words) (ssh_f32_memref_text words) ix 16)).

(** Raw [i32] load from SMEM slot [buf] at clamped [[base, base+span)] byte offset [off_i64]. *)
Definition ssh_smem_load_i32_at (buf base span off_i64 : nat) : M nat :=
  raw <- fresh ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) base span "" 4 None [] in
  emit (AsyncNvvm (NvvmSmemLoadAt t raw (mk_smem_slot_ref buf 0) l)) ;;;
  ret raw.

(** Store a non-empty batch of [(val_i32, base, span, off_i64)] [i32] words to one SMEM slot
    in a single [NvvmSmemStoreN] (pairwise disjoint sub-ranges, zero extra barriers). *)
Definition ssh_smem_store_i32_batch (buf : nat)
    (items : list (nat * nat * nat * nat)) : M unit :=
  let converted := map (fun '(val_i32, base, span, off_i64) =>
    (val_i32, mk_cp_line (async_ssa off_i64) base span "" 4 None [])) items in
  match converted with
  | [] => ret tt
  | w0 :: ws =>
      t <- tagq ;;
      emit (AsyncNvvm (NvvmSmemStoreN t (mk_smem_slot_ref buf 0) w0 ws))
  end.

(** 16-byte aligned 4-wide [f32] SMEM vector load ([LDS.128]) into 4 fresh scalar [f32] SSA regs. *)
Definition ssh_smem_vecload4_at (buf base span off_i64 : nat) : M (nat * nat * nat * nat) :=
  d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) base span "" 16 None [] in
  emit (AsyncNvvm (NvvmSmemVecLoadAt t [d0; d1; d2; d3] (mk_smem_slot_ref buf 0) l)) ;;;
  ret (d0, d1, d2, d3).

(** Test whether global FP32 memref [mref] is 16-byte aligned (returns fresh [i1] SSA reg). *)
Definition ssh_global_aligned16 (mref : nat) (words : Z) : M nat :=
  d <- fresh ;;
  t <- tagq ;;
  emit (AsyncNvvm (NvvmGlobalAligned16 t d mref
                     (ssh_f32_memref_ty words) (ssh_f32_memref_text words))) ;;;
  ret d.

(** Look up an SSA mapping in an association list [(orig_id, ssa_id)]. *)
Fixpoint ssh_assoc_nat (k : nat) (xs : list (nat * nat)) : option nat :=
  match xs with
  | [] => None
  | (a, b) :: rest => if Nat.eqb k a then Some b else ssh_assoc_nat k rest
  end.

Fixpoint ssh_assoc_z (k : nat) (xs : list (nat * Z)) : option Z :=
  match xs with
  | [] => None
  | (a, b) :: rest => if Nat.eqb k a then Some b else ssh_assoc_z k rest
  end.

(** ** Declared software unary expansions *)

Definition ssh_remap_id (inp base id : nat) : nat :=
  match id with 0 => inp | S k => base + k end.

Definition ssh_remap_prim (inp base : nat) (p : normalized_primitive) : normalized_primitive :=
  {| primitive_name := primitive_name p;
     primitive_operands := map (fun b => (ssh_remap_id inp base (fst b), snd b)) (primitive_operands p);
     primitive_results := map (fun b => (ssh_remap_id inp base (fst b), snd b)) (primitive_results p);
     primitive_attributes := primitive_attributes p;
     primitive_region_count := primitive_region_count p;
     primitive_static_site := primitive_static_site p |}.

Definition ssh_erf_flat_expansion : list normalized_primitive :=
  software_erf_prefix ++
  software_erf_small_body ++
  software_erf_large_body ++
  [software_exp_select 1 software_erf_flag software_erf_small_output software_erf_large_output].

Definition ssh_emit_software_unary (alg : floating_software_algorithm) (inp : nat) : M nat :=
  let '(n, exps) :=
    match alg with
    | SoftwareFP32ExpV2 => (55, software_exp_canonical_expansion)
    | SoftwareFP32ExpApproxV1 => (40, software_exp_approx_expansion)
    | SoftwareFP32LogApproxV1 => (55, software_log_approx_expansion)
    | SoftwareFP32Log1pApproxV1 => (58, software_log1p_approx_expansion)
    | SoftwareFP32ErfApproxV1 => (67, ssh_erf_flat_expansion)
    end in
  base <- ssh_alloc_n n ;;
  _ <- mmap (fun p => emit (AsyncPrim (ssh_remap_prim inp base p))) exps ;;
  ret base.

(** ** Typed [floating_operation] and [stable_program] emitter *)

Definition ssh_emit_float_op (op : floating_operation) (args : list nat) : M (option nat) :=
  match op, args with
  | FloatBinary Binary32 NearestEven ComputeAdd, [a; b] =>
      r <- bin "arith.addf" f32t a b ;; ret (Some r)
  | FloatBinary Binary32 NearestEven ComputeSubtract, [a; b] =>
      r <- bin "arith.subf" f32t a b ;; ret (Some r)
  | FloatBinary Binary32 NearestEven ComputeMultiply, [a; b] =>
      r <- bin "arith.mulf" f32t a b ;; ret (Some r)
  | FloatBinary Binary32 NearestEven ComputeDivide, [a; b] =>
      r <- bin "arith.divf" f32t a b ;; ret (Some r)
  | FloatFMA Binary32 NearestEven, [a; b; c] =>
      r <- ssh_fma a b c ;; ret (Some r)
  | FloatCompare Binary32 pred, [a; b] =>
      r <- ssh_cmpf pred a b ;; ret (Some r)
  | FloatSelect Binary32, [k; a; b] =>
      r <- sel f32t k a b ;; ret (Some r)
  | FloatSoftwareUnary alg, [a] =>
      r <- ssh_emit_software_unary alg a ;; ret (Some r)
  | _, _ => ret None
  end.

Definition ssh_eval_stable_ref (locals : list nat) (carry : option nat) (r : stable_ref) : M (option nat) :=
  match r with
  | StableLocal i => ret (nth_error locals i)
  | StableLiteral w => v <- ssh_kf32w w ;; ret (Some v)
  | StableCarry => ret carry
  end.

Fixpoint ssh_eval_stable_refs (locals : list nat) (carry : option nat) (rs : list stable_ref)
    : M (option (list nat)) :=
  match rs with
  | [] => ret (Some [])
  | r :: rest =>
      mo <- ssh_eval_stable_ref locals carry r ;;
      match mo with
      | Some v =>
          mvs <- ssh_eval_stable_refs locals carry rest ;;
          match mvs with Some vs => ret (Some (v :: vs)) | None => ret None end
      | None => ret None
      end
  end.

Fixpoint ssh_eval_stable_body (read : nat -> stable_index -> M (option nat))
    (carry : option nat) (locals_rev : list nat) (body : list stable_instruction)
    : M (option (list nat)) :=
  match body with
  | [] => ret (Some (rev locals_rev))
  | instr :: rest =>
      let locals := rev locals_rev in
      mo <- match instr with
            | StableLoad arg coord => read arg coord
            | StableApply op refs =>
                mvs <- ssh_eval_stable_refs locals carry refs ;;
                match mvs with
                | Some vs => ssh_emit_float_op op vs
                | None => ret None
                end
            end ;;
      match mo with
      | Some v => ssh_eval_stable_body read carry (v :: locals_rev) rest
      | None => ret None
      end
  end.

Definition ssh_emit_stable_program (read : nat -> stable_index -> M (option nat))
    (carry : option nat) (prog : stable_program) : M (option nat) :=
  ml <- ssh_eval_stable_body read carry [] (stable_body prog) ;;
  match ml with
  | Some locals => ssh_eval_stable_ref locals carry (stable_result prog)
  | None => ret None
  end.

(** Ordered FP32 combine matching [srb_combine] (StableSum / StableMax). *)
Definition ssh_stable_combine (op : stable_fold_operator) (carry val : nat) : M nat :=
  match op with
  | StableSum => bin "arith.addf" f32t carry val
  | StableMax =>
      keep <- ssh_cmpf FloatOrderedLessEqual val carry ;;
      sel f32t keep carry val
  end.

(** Lockstep broadcast fold over [count] [f32] entries in SMEM slot [buf] (size [span]). *)
Definition ssh_lockstep_fold (op : stable_fold_operator) (buf span c_count c4 seed : nat) : M nat :=
  iv <- fresh ;;
  acc <- fresh ;;
  out <- fresh ;;
  rb <- region (
    boff64 <- ssh_idx_to_boff64 c4 iv ;;
    w <- ssh_smem_load_f32 buf span boff64 ;;
    ssh_stable_combine op acc w
  ) ;;
  let '(next_acc, body) := rb in
  emit (AsyncFor (async_ssa iv) "%c0"%string (async_ssa c_count) "%c1"%string
                 [LaAcc acc seed next_acc out f32t] body) ;;;
  ret out.

(** ** 32-bit hex literal parser (for [nhwc_bn_stats] hex parameters) *)

Definition ssh_hex_nibble (ch : ascii) : Z :=
  let n := nat_of_ascii ch in
  if (48 <=? n) && (n <=? 57) then Z.of_nat (n - 48)
  else if (65 <=? n) && (n <=? 70) then Z.of_nat (n - 55)
  else if (97 <=? n) && (n <=? 102) then Z.of_nat (n - 87)
  else 0%Z.

Fixpoint ssh_parse_hex_aux (acc : Z) (s : string) : Z :=
  match s with
  | EmptyString => acc
  | String ch rest => ssh_parse_hex_aux (16 * acc + ssh_hex_nibble ch)%Z rest
  end.

Definition ssh_parse_hex32 (s : string) : Z :=
  match s with
  | String _ (String _ rest) => ssh_parse_hex_aux 0%Z rest
  | _ => 0%Z
  end.

(** ** Structured scalar epilogue evaluator (for ActivatedTranspose, GemmEpilogue, ConvTail) *)

Definition ssh_scalar_op_name (op : scalar_operation) : option string :=
  match scalar_instruction op with
  | Binary Add => Some "arith.addi"%string
  | Binary Mul => Some "arith.muli"%string
  | Binary DivU => Some "arith.divui"%string
  | Binary RemU => Some "arith.remui"%string
  | _ => None
  end.

Fixpoint ssh_lookup_all (env : list (nat * nat)) (ids : list nat) : option (list nat) :=
  match ids with
  | [] => Some []
  | i :: rest =>
      match ssh_assoc_nat i env, ssh_lookup_all env rest with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

Definition ssh_emit_struct_instr (views : list (nat * Z)) (env : list (nat * nat))
    (instr : structured_instruction) : M (option (list (nat * nat))) :=
  match instr with
  | ScalarInstruction id op ops =>
      match ssh_assoc_nat id env with
      | Some _ => ret (Some env)
      | None =>
          match ops with
          | [a; b] =>
              match ssh_scalar_op_name op, ssh_assoc_nat a env, ssh_assoc_nat b env with
              | Some mnem, Some va, Some vb =>
                  r <- ib mnem va vb ;;
                  ret (Some ((id, r) :: env))
              | _, _, _ => ret None
              end
          | _ => ret None
          end
      end
  | LoadInstruction id view [ix] =>
      match ssh_assoc_z view views, ssh_assoc_nat ix env with
      | Some ext, Some vix =>
          r <- ssh_fload view (ssh_f32_memref_ty ext) vix ;;
          ret (Some ((id, r) :: env))
      | _, _ => ret None
      end
  | FloatingInstruction id op ops =>
      match ssh_lookup_all env ops with
      | Some vs =>
          mo <- ssh_emit_float_op op vs ;;
          match mo with
          | Some r => ret (Some ((id, r) :: env))
          | None => ret None
          end
      | None => ret None
      end
  | _ => ret None
  end.

Fixpoint ssh_emit_struct_instrs (views : list (nat * Z)) (env : list (nat * nat))
    (instrs : list structured_instruction) : M (option (list (nat * nat))) :=
  match instrs with
  | [] => ret (Some env)
  | instr :: rest =>
      mo <- ssh_emit_struct_instr views env instr ;;
      match mo with
      | Some env' => ssh_emit_struct_instrs views env' rest
      | None => ret None
      end
  end.
