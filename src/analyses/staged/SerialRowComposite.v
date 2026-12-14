(** * The async-sync-proved composite for [cta.stable_row/serial_residual] (KCert #1706 Wave 4)

    One CTA of [threads] threads per row for the ordered serial row reduction
    and 16-byte vectorized residual ([core/WgmmaSerialRowPipeline.v]).

    Shared-memory layout ([osrpc_plan leaves], 1 single-stage slot):
    - buffer 0 (4 * leaves B): [leaves] partial leaf sums written in one
      batched [NvvmSmemStoreN] across [k = leaves / threads] disjoint
      [4 * threads]-byte bands (zero extra barriers).

    Synchronization: ONE CTA barrier ([AsyncBarrier 0]), cutting legacy's 2
    barriers in half via lockstep serial fold + epilogue evaluation before the
    16-byte vectorized residual loop. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR FloatingBits FloatingConversions
  FloatingValue FloatingOps NormalizedFloating NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate StableRowSyntax.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad
  AsyncBarrierKernel SyncSmemHelpers.
Import ListNotations.
Local Open Scope nat_scope.

Definition osrpc_slots : nat := 1.

Definition osrpc_nat_z (n : nat) : Z := Z.of_N (nvvm_bin n n).

(** Each extra readonly column view carries [(source_view_id, arg_slot, extent_words)]. *)
Definition osrpc_view_desc : Type := (nat * nat * nat)%type.

Definition osrpc_sig (rows width : nat) (views : list osrpc_view_desc) : list (string * string) :=
  let mat := ("memref<" ++ nvvm_nat (rows * width) ++ "xf32>")%string in
  [("%v0"%string, mat); ("%v1"%string, mat); ("%v2"%string, mat); ("%v3"%string, "index"%string)] ++
  map (fun '(_, arg, words) =>
         (async_ssa arg, ("memref<" ++ nvvm_nat words ++ "xf32>")%string)) views.

Definition osrpc_plan (leaves : nat) : smem_plan :=
  let bytes := 4 * leaves in
  mk_smem_plan [mk_smem_region 0 0 bytes] bytes (bytes + 1024).

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Fixpoint osrpc_lookup_nat (env : list (nat * nat)) (k : nat) : option nat :=
  match env with
  | [] => None
  | (a, b) :: rest => if Nat.eqb a k then Some b else osrpc_lookup_nat rest k
  end.

Definition osrpc_eval_operand (root : list structured_instruction) (env : list (nat * nat)) (id : nat)
    : M (option nat) :=
  match osrpc_lookup_nat env id with
  | Some v => ret (Some v)
  | None =>
      match ge_root_literal root id with
      | Some w => v <- ssh_kf32w w ;; ret (Some v)
      | None => ret None
      end
  end.

Fixpoint osrpc_eval_operands (root : list structured_instruction) (env : list (nat * nat)) (ids : list nat)
    : M (option (list nat)) :=
  match ids with
  | [] => ret (Some [])
  | id :: rest =>
      mo <- osrpc_eval_operand root env id ;;
      match mo with
      | Some v =>
          mvs <- osrpc_eval_operands root env rest ;;
          match mvs with Some vs => ret (Some (v :: vs)) | None => ret None end
      | None => ret None
      end
  end.

Definition osrpc_find_view (views : list osrpc_view_desc) (vid : nat) : option (nat * nat) :=
  match find (fun '(v, _, _) => Nat.eqb v vid) views with
  | Some (_, arg, words) => Some (arg, words)
  | None => None
  end.

Fixpoint osrpc_emit_instrs (root : list structured_instruction) (views : list osrpc_view_desc)
    (env : list (nat * nat)) (instrs : list structured_instruction) : M (option (list (nat * nat))) :=
  match instrs with
  | [] => ret (Some env)
  | instr :: rest =>
      match instr with
      | FloatingInstruction id op operands =>
          mvs <- osrpc_eval_operands root env operands ;;
          match mvs with
          | Some vs =>
              mr <- ssh_emit_float_op op vs ;;
              match mr with
              | Some r => osrpc_emit_instrs root views ((id, r) :: env) rest
              | None => ret None
              end
          | None => ret None
          end
      | LoadInstruction id vid [pos_id] =>
          match osrpc_find_view views vid, osrpc_lookup_nat env pos_id with
          | Some (arg, words), Some pos_ssa =>
              r <- ssh_fload arg (ssh_f32_memref_ty (osrpc_nat_z words)) pos_ssa ;;
              osrpc_emit_instrs root views ((id, r) :: env) rest
          | _, _ => ret None
          end
      | ScalarInstruction _ _ _ =>
          osrpc_emit_instrs root views env rest
      | _ => ret None
      end
  end.

Definition osrpc_emit_body (root : list structured_instruction) (views : list osrpc_view_desc)
    (init_env : list (nat * nat)) (instrs : list structured_instruction) (res_id : nat) : M (option nat) :=
  menv <- osrpc_emit_instrs root views init_env instrs ;;
  match menv with
  | Some env => osrpc_eval_operand root env res_id
  | None => ret None
  end.

Definition osrpc_gen_one_leaf (mat_ty : normalized_type)
    (leaf_root : list structured_instruction) (views : list osrpc_view_desc)
    (leaf_instrs : list structured_instruction) (dot_id : nat) (col_id : option nat) (val_id : nat)
    (row_base tid c_leaves c_steps zf threads step : nat) : M (option nat) :=
  sh <- kidx (step * threads) ;;
  leaf_idx <- ib "arith.addi" tid sh ;;
  si <- fresh ;;
  acc <- fresh ;;
  out <- fresh ;;
  rb <- region (
    off <- ib "arith.muli" si c_leaves ;;
    col <- ib "arith.addi" leaf_idx off ;;
    addr <- ib "arith.addi" row_base col ;;
    dot <- ssh_fload 0 mat_ty addr ;;
    let init_env := (dot_id, dot) :: match col_id with Some cid => [(cid, col)] | None => [] end in
    mv <- osrpc_emit_body leaf_root views init_env leaf_instrs val_id ;;
    match mv with
    | Some v =>
        nxt <- bin "arith.addf" f32t acc v ;;
        ret (Some nxt)
    | None => ret None
    end
  ) ;;
  let '(mnext, body) := rb in
  match mnext with
  | Some next_acc =>
      emit (AsyncFor (async_ssa si) "%c0"%string (async_ssa c_steps) "%c1"%string
                     [LaAcc acc zf next_acc out f32t] body) ;;;
      ret (Some out)
  | None => ret None
  end.

Fixpoint osrpc_gen_leaves (mat_ty : normalized_type)
    (leaf_root : list structured_instruction) (views : list osrpc_view_desc)
    (leaf_instrs : list structured_instruction) (dot_id : nat) (col_id : option nat) (val_id : nat)
    (row_base tid c_leaves c_steps zf toff64 threads step rem : nat)
    : M (option (list (nat * nat * nat * nat))) :=
  match rem with
  | 0 => ret (Some [])
  | S rem' =>
      mo <- osrpc_gen_one_leaf mat_ty leaf_root views leaf_instrs dot_id col_id val_id
              row_base tid c_leaves c_steps zf threads step ;;
      match mo with
      | Some lv =>
          mrest <- osrpc_gen_leaves mat_ty leaf_root views leaf_instrs dot_id col_id val_id
                     row_base tid c_leaves c_steps zf toff64 threads (S step) rem' ;;
          match mrest with
          | Some rest =>
              let band := 4 * threads in
              ret (Some ((lv, step * band, band, toff64) :: rest))
          | None => ret None
          end
      | None => ret None
      end
  end.

Definition osrpc_gen (rows width leaves steps threads : nat) (views : list osrpc_view_desc)
    (leaf_root : list structured_instruction) (leaf_instrs : list structured_instruction)
    (dot_id : nat) (col_id : option nat) (val_id : nat)
    (final_root : list structured_instruction) (final_epilogue : list structured_instruction)
    (final_sum_id final_val_id : nat) : M bool :=
  let mat_words := osrpc_nat_z (rows * width) in
  let mat_ty := ssh_f32_memref_ty mat_words in
  let k := leaves / threads in
  let smem_bytes := 4 * leaves in
  let vstep := 4 * threads in
  let exact_v := Nat.eqb (width mod vstep) 0 in
  let vchunks := if exact_v then width / vstep else (width + vstep - 1) / vstep in
  row <- gpuid "gpu.block_id" ;;
  live <- cmp ULt idx row 3 ;;
  rb <- region (
    c4 <- kidx 4 ;;
    c_leaves <- kidx leaves ;;
    c_steps <- kidx steps ;;
    c_width <- kidx width ;;
    c_vstep <- kidx vstep ;;
    c_vchunks <- kidx vchunks ;;
    zf <- kf32z ;;
    tid <- gpuid "gpu.thread_id" ;;
    row_base <- ib "arith.muli" row c_width ;;
    toff64 <- ssh_idx_to_boff64 c4 tid ;;
    (* Phase 1: k = leaves / threads leaf loops, batched into ONE NvvmSmemStoreN *)
    mlvs <- osrpc_gen_leaves mat_ty leaf_root views leaf_instrs dot_id col_id val_id
              row_base tid c_leaves c_steps zf toff64 threads 0 k ;;
    match mlvs with
    | None => ret false
    | Some leaf_items =>
        ssh_smem_store_f32_batch 0 leaf_items ;;;
        emit (AsyncBarrier 0%N) ;;;
        (* Phase 2: lockstep serial fold over 0..leaves-1 + scalar epilogue (zero 2nd barrier) *)
        final_sum <- ssh_lockstep_fold StableSum 0 smem_bytes c_leaves c4 zf ;;
        mpost <- osrpc_emit_body final_root [] [(final_sum_id, final_sum)] final_epilogue final_val_id ;;
        match mpost with
        | None => ret false
        | Some post =>
            (* Phase 3: 16-byte vectorized residual output = input + post *)
            first_col <- ib "arith.muli" tid c4 ;;
            vi <- fresh ;;
            rb_res <- region (
              voff <- ib "arith.muli" vi c_vstep ;;
              col <- ib "arith.addi" first_col voff ;;
              let do_vec :=
                addr <- ib "arith.addi" row_base col ;;
                xs <- ssh_gvec_load4 1 mat_words addr ;;
                let '(((x0, x1), x2), x3) := xs in
                y0 <- bin "arith.addf" f32t x0 post ;;
                y1 <- bin "arith.addf" f32t x1 post ;;
                y2 <- bin "arith.addf" f32t x2 post ;;
                y3 <- bin "arith.addf" f32t x3 post ;;
                ssh_gvec_store4 [y0; y1; y2; y3] 2 mat_words addr in
              if exact_v then do_vec
              else
                inb <- cmp ULt idx col c_width ;;
                rbi <- region do_vec ;;
                let '(_, ibody) := rbi in
                emit (AsyncLocalIf (async_ssa inb) ibody)
            ) ;;
            let '(_, body_res) := rb_res in
            emit (AsyncFor (async_ssa vi) "%c0"%string (async_ssa c_vchunks) "%c1"%string [] body_res) ;;;
            ret true
        end
    end
  ) ;;
  let '(ok, body) := rb in
  emit (AsyncBranchIf (async_ssa live) body None) ;;;
  ret ok.

Definition osrpc_prog_opt (rows width leaves steps threads : nat) (views : list osrpc_view_desc)
    (leaf_root leaf_instrs : list structured_instruction) (dot_id : nat) (col_id : option nat) (val_id : nat)
    (final_root final_epilogue : list structured_instruction) (final_sum_id final_val_id : nat)
    : option async_mlir_stmt :=
  if negb ((0 <? rows) && (0 <? threads)) then None
  else
    let start_nx := 4 + List.length views in
    let '(ok, st) := osrpc_gen rows width leaves steps threads views
                       leaf_root leaf_instrs dot_id col_id val_id
                       final_root final_epilogue final_sum_id final_val_id
                       (mk_gst start_nx []) in
    if ok then Some (seq_rev (g_out st)) else None.

Definition osrpc_uc (views : list osrpc_view_desc) : list string :=
  [async_ssa (5 + List.length views)].

Definition osrpc_gate (rows width leaves threads : nat) (views : list osrpc_view_desc)
    (prog : async_mlir_stmt) : bool :=
  (0 <? rows) && (0 <? width) && (0 <? threads) && (0 <? leaves) &&
  Nat.eqb (leaves mod threads) 0 && Nat.eqb (width mod 4) 0 &&
  bk_gate osrpc_slots threads (osrpc_uc views) (osrpc_sig rows width views) (osrpc_plan leaves) prog.

Theorem osrpc_gate_one_role : forall rows width leaves threads views prog,
  osrpc_gate rows width leaves threads views prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g osrpc_slots threads) (solo (bk_trace threads bo tc prog)) /\
    thread_settled (bk_trace threads bo tc prog).
Proof.
  intros rows width leaves threads views prog H bo tc.
  unfold osrpc_gate in H.
  repeat (apply andb_prop in H as [H ?]).
  exact (bk_gate_one_role osrpc_slots threads (osrpc_uc views) (osrpc_sig rows width views) (osrpc_plan leaves) prog H0 bo tc).
Qed.
