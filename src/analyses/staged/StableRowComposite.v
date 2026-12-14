(** * The async-sync-proved composite for [cta.stable_row/{tail,pipeline}] (KCert #1706 Wave 4)

    Covers BOTH the scalar schedule ([vw = 1], Normalize and LogSumExp) and the
    16-byte vectorized schedule ([vw = 4], Normalize) of [core/WgmmaStableRowEmission.v]:
    - Scalar ([vw = 1], [trips = width / leaves <= 32]):
      retains each thread's [trips] transformed and exponentiated words in SSA
      registers, using only 2 small SMEM reduction buffers ([buf 0 = max_buf],
      [buf 1 = sum_buf], [4 * leaves] B each) and **2 CTA barriers** (down from
      4 for Normalize / 3 for LogSumExp in legacy).
    - Vector ([vw = 4], Normalize, [width mod 4 = 0], [trips <= 32]):
      16-byte [NvvmGlobalVecLoad] + lane-striped [NvvmSmemStoreN] into [buf 0],
      retains [z[0..trips-1]] in registers during [max_phase] so [exp_phase]
      reuses [buf 0] with zero WAR conflict and zero SMEM doubling, and finishes
      with 16-byte [NvvmGlobalVecStore] — cutting CTA barriers from **5 -> 3**! *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingValue FloatingOps
  FloatingSoftware NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad
  AsyncBarrierKernel SyncSmemHelpers.
Import ListNotations.
Local Open Scope nat_scope.

Definition srbc_neg_inf : Z := 4286578688%Z. (* 0xFF800000 = -inf *)
Definition srbc_nat_z (n : nat) : Z := Z.of_N (nvvm_bin n n).

(** Readonly view descriptor: [(source_arg_id, kernel_arg_slot, extent_words)]. *)
Definition srbc_ro_desc : Type := (nat * nat * nat)%type.

Definition srbc_sig (rows width out_words : nat) (ro : list srbc_ro_desc) : list (string * string) :=
  let mat := ("memref<" ++ nvvm_nat (rows * width) ++ "xf32>")%string in
  let out := ("memref<" ++ nvvm_nat out_words ++ "xf32>")%string in
  [("%v0"%string, mat); ("%v1"%string, out); ("%v2"%string, "index"%string)] ++
  map (fun '(_, slot, words) =>
         (async_ssa slot, ("memref<" ++ nvvm_nat words ++ "xf32>")%string)) ro.

Definition srbc_slots (is_vec : bool) : nat := if is_vec then 3 else 2.

Definition srbc_vtrips (width leaves : nat) : nat :=
  let vstep := 4 * leaves in
  if Nat.eqb (width mod vstep) 0 then width / vstep else (width + vstep - 1) / vstep.

Definition srbc_plane_bytes (width leaves : nat) : nat :=
  srbc_vtrips width leaves * (4 * leaves).

Definition srbc_plan (is_vec : bool) (width leaves : nat) : smem_plan :=
  let lbytes := 4 * leaves in
  if is_vec then
    let b0 := 4 * srbc_plane_bytes width leaves in
    mk_smem_plan
      [mk_smem_region 0 0 b0;
       mk_smem_region 1 b0 lbytes;
       mk_smem_region 2 (b0 + lbytes) lbytes]
      (b0 + 2 * lbytes)
      (b0 + 2 * lbytes + 1024)
  else
    mk_smem_plan
      [mk_smem_region 0 0 lbytes;
       mk_smem_region 1 lbytes lbytes]
      (2 * lbytes)
      (2 * lbytes + 1024).

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition srbc_find_ro (ro : list srbc_ro_desc) (arg extent : nat) : option nat :=
  match find (fun '(a, _, w) => Nat.eqb a arg && Nat.eqb w extent) ro with
  | Some (_, slot, _) => Some slot
  | None => None
  end.

Definition srbc_scalar_read (mat_id width : nat) (mat_ty : normalized_type)
    (ro : list srbc_ro_desc) (elem col c0 : nat)
    (arg : nat) (coord : stable_index) : M (option nat) :=
  match coord with
  | StableElement =>
      if Nat.eqb arg mat_id then v <- ssh_fload 0 mat_ty elem ;; ret (Some v) else ret None
  | StableColumn =>
      match srbc_find_ro ro arg width with
      | Some slot => v <- ssh_fload slot (ssh_f32_memref_ty (srbc_nat_z width)) col ;; ret (Some v)
      | None => ret None
      end
  | StableSingleton =>
      match srbc_find_ro ro arg 1 with
      | Some slot => v <- ssh_fload slot (ssh_f32_memref_ty 1%Z) c0 ;; ret (Some v)
      | None => ret None
      end
  | StableRow => ret None
  end.

Definition srbc_finish_read (max_arg maxword : nat) (arg : nat) (coord : stable_index) : M (option nat) :=
  match coord with
  | StableRow => if Nat.eqb arg max_arg then ret (Some maxword) else ret None
  | _ => ret None
  end.

Fixpoint srbc_scalar_max_steps (mat_id width leaves : nat) (mat_ty : normalized_type)
    (ro : list srbc_ro_desc) (transform : stable_program)
    (rowbase thread c0 step rem acc_max : nat)
    : M (option (nat * list (nat * nat))) :=
  match rem with
  | 0 => ret (Some (acc_max, []))
  | S rem' =>
      off <- kidx (step * leaves) ;;
      col <- ib "arith.addi" thread off ;;
      elem <- ib "arith.addi" rowbase col ;;
      mv <- ssh_emit_stable_program (srbc_scalar_read mat_id width mat_ty ro elem col c0) None transform ;;
      match mv with
      | None => ret None
      | Some z =>
          nxt_max <- ssh_stable_combine StableMax acc_max z ;;
          mr <- srbc_scalar_max_steps mat_id width leaves mat_ty ro transform
                  rowbase thread c0 (S step) rem' nxt_max ;;
          match mr with
          | Some (final_max, rest) => ret (Some (final_max, (col, z) :: rest))
          | None => ret None
          end
      end
  end.

Fixpoint srbc_scalar_exp_steps (exp_alg : floating_software_algorithm)
    (maxword : nat) (zs : list (nat * nat)) (acc_sum : nat)
    : M (nat * list (nat * nat)) :=
  match zs with
  | [] => ret (acc_sum, [])
  | (col, z) :: rest =>
      shift <- bin "arith.subf" f32t z maxword ;;
      ev <- ssh_emit_software_unary exp_alg shift ;;
      nxt_sum <- bin "arith.addf" f32t acc_sum ev ;;
      rr <- srbc_scalar_exp_steps exp_alg maxword rest nxt_sum ;;
      let '(final_sum, rest_e) := rr in
      ret (final_sum, (col, ev) :: rest_e)
  end.

Fixpoint srbc_scalar_norm_steps (out_ty : normalized_type) (rowbase denom : nat)
    (es : list (nat * nat)) : M unit :=
  match es with
  | [] => ret tt
  | (col, ev) :: rest =>
      norm <- bin "arith.divf" f32t ev denom ;;
      out_ix <- ib "arith.addi" rowbase col ;;
      ssh_fstore norm 1 out_ty out_ix ;;;
      srbc_scalar_norm_steps out_ty rowbase denom rest
  end.

Definition srbc_gen_scalar (rows width leaves out_words mat_id max_arg : nat)
    (ro : list srbc_ro_desc) (transform : stable_program)
    (exp_alg : floating_software_algorithm) (lse_post : option stable_program) : M bool :=
  let mat_ty := ssh_f32_memref_ty (srbc_nat_z (rows * width)) in
  let out_ty := ssh_f32_memref_ty (srbc_nat_z out_words) in
  let trips := width / leaves in
  let lbytes := 4 * leaves in
  row <- gpuid "gpu.block_id" ;;
  active <- cmp ULt idx row 2 ;;
  rb <- region (
    c0 <- kidx 0 ;;
    c4 <- kidx 4 ;;
    c_width <- kidx width ;;
    c_leaves <- kidx leaves ;;
    zf <- kf32z ;;
    neg_inf <- ssh_kf32w srbc_neg_inf ;;
    thread <- gpuid "gpu.thread_id" ;;
    rowbase <- ib "arith.muli" row c_width ;;
    toff64 <- ssh_idx_to_boff64 c4 thread ;;
    (* Phase 1: transform + leaf max in registers *)
    mm <- srbc_scalar_max_steps mat_id width leaves mat_ty ro transform rowbase thread c0 0 trips neg_inf ;;
    match mm with
    | None => ret false
    | Some (max_leaf, zs) =>
        ssh_smem_store_f32 0 lbytes toff64 max_leaf ;;;
        emit (AsyncBarrier 0%N) ;;;
        maxword <- ssh_lockstep_fold StableMax 0 lbytes c_leaves c4 neg_inf ;;
        (* Phase 2: exp(z - maxword) + leaf sum in registers *)
        re <- srbc_scalar_exp_steps exp_alg maxword zs zf ;;
        let '(sum_leaf, es) := re in
        ssh_smem_store_f32 1 lbytes toff64 sum_leaf ;;;
        emit (AsyncBarrier 1%N) ;;;
        sum_total <- ssh_lockstep_fold StableSum 1 lbytes c_leaves c4 zf ;;
        (* Phase 3: normalize or LSE finish *)
        match lse_post with
        | None =>
            srbc_scalar_norm_steps out_ty rowbase sum_total es ;;;
            ret true
        | Some post =>
            leader <- cmp Eq idx thread c0 ;;
            rbl <- region (
              mr <- ssh_emit_stable_program (srbc_finish_read max_arg maxword) (Some sum_total) post ;;
              match mr with
              | Some res => ssh_fstore res 1 out_ty row ;;; ret true
              | None => ret false
              end
            ) ;;
            let '(ok_l, body_l) := rbl in
            emit (AsyncLocalIf (async_ssa leader) body_l) ;;;
            ret ok_l
        end
    end
  ) ;;
  let '(ok, body) := rb in
  emit (AsyncBranchIf (async_ssa active) body None) ;;;
  ret ok.

(** ** Vector schedule ([vw = 4], Normalize only) *)

Fixpoint srbc_vec_load_ro_cols (width : nat) (vcol : nat) (ro : list srbc_ro_desc)
    : M (list (nat * (nat * nat * nat * nat))) :=
  match ro with
  | [] => ret []
  | (arg, slot, extent) :: rest =>
      rest_loaded <- srbc_vec_load_ro_cols width vcol rest ;;
      if Nat.eqb extent width then
        vals <- ssh_gvec_load4 slot (srbc_nat_z extent) vcol ;;
        ret ((arg, vals) :: rest_loaded)
      else ret rest_loaded
  end.

Definition srbc_pick_lane (lane : nat) (q : nat * nat * nat * nat) : nat :=
  let '(((v0, v1), v2), v3) := q in
  match lane with 0 => v0 | 1 => v1 | 2 => v2 | _ => v3 end.

Fixpoint srbc_find_vec_col (cols : list (nat * (nat * nat * nat * nat))) (arg : nat)
    : option (nat * nat * nat * nat) :=
  match cols with
  | [] => None
  | (a, q) :: rest => if Nat.eqb a arg then Some q else srbc_find_vec_col rest arg
  end.

Definition srbc_vec_lane_read (mat_id : nat) (vmat : nat * nat * nat * nat)
    (vcols : list (nat * (nat * nat * nat * nat))) (ro : list srbc_ro_desc)
    (c0 lane : nat) (arg : nat) (coord : stable_index) : M (option nat) :=
  match coord with
  | StableElement =>
      if Nat.eqb arg mat_id then ret (Some (srbc_pick_lane lane vmat)) else ret None
  | StableColumn =>
      match srbc_find_vec_col vcols arg with
      | Some q => ret (Some (srbc_pick_lane lane q))
      | None => ret None
      end
  | StableSingleton =>
      match srbc_find_ro ro arg 1 with
      | Some slot => v <- ssh_fload slot (ssh_f32_memref_ty 1%Z) c0 ;; ret (Some v)
      | None => ret None
      end
  | StableRow => ret None
  end.

Fixpoint srbc_vec_transform_chunks (rows width leaves mat_id : nat)
    (ro : list srbc_ro_desc) (transform : stable_program)
    (exact_v : bool) (plane_bytes : nat)
    (rowbase vthread c0 c_width toff64 step rem : nat)
    : M (option (list (nat * nat * nat * nat))) :=
  match rem with
  | 0 => ret (Some [])
  | S rem' =>
      let vstep := 4 * leaves in
      let lbytes := 4 * leaves in
      voff <- kidx (step * vstep) ;;
      raw_vcol <- ib "arith.addi" vthread voff ;;
      vcol <- (if exact_v then ret raw_vcol
               else inb <- cmp ULt idx raw_vcol c_width ;; sel idx inb raw_vcol c0) ;;
      velem <- ib "arith.addi" rowbase vcol ;;
      vmat <- ssh_gvec_load4 0 (srbc_nat_z (rows * width)) velem ;;
      vcols <- srbc_vec_load_ro_cols width vcol ro ;;
      my0 <- ssh_emit_stable_program (srbc_vec_lane_read mat_id vmat vcols ro c0 0) None transform ;;
      my1 <- ssh_emit_stable_program (srbc_vec_lane_read mat_id vmat vcols ro c0 1) None transform ;;
      my2 <- ssh_emit_stable_program (srbc_vec_lane_read mat_id vmat vcols ro c0 2) None transform ;;
      my3 <- ssh_emit_stable_program (srbc_vec_lane_read mat_id vmat vcols ro c0 3) None transform ;;
      match my0, my1, my2, my3 with
      | Some y0, Some y1, Some y2, Some y3 =>
          mrest <- srbc_vec_transform_chunks rows width leaves mat_id ro transform
                     exact_v plane_bytes rowbase vthread c0 c_width toff64 (S step) rem' ;;
          match mrest with
          | Some rest =>
              let s_off := step * lbytes in
              ret (Some ([(y0, s_off, lbytes, toff64);
                          (y1, plane_bytes + s_off, lbytes, toff64);
                          (y2, 2 * plane_bytes + s_off, lbytes, toff64);
                          (y3, 3 * plane_bytes + s_off, lbytes, toff64)] ++ rest))
          | None => ret None
          end
      | _, _, _, _ => ret None
      end
  end.

Fixpoint srbc_vec_max_reads (leaves plane_bytes b0_bytes : nat)
    (thread c4 c_plane step rem acc_max : nat)
    : M (nat * list nat) :=
  match rem with
  | 0 => ret (acc_max, [])
  | S rem' =>
      off <- kidx (step * leaves) ;;
      col <- ib "arith.addi" thread off ;;
      lane <- ib "arith.remui" col c4 ;;
      q <- ib "arith.divui" col c4 ;;
      lp <- ib "arith.muli" lane c_plane ;;
      q4 <- ib "arith.muli" q c4 ;;
      boff <- ib "arith.addi" lp q4 ;;
      boff64 <- icast boff i64t ;;
      z <- ssh_smem_load_f32 0 b0_bytes boff64 ;;
      nxt_max <- ssh_stable_combine StableMax acc_max z ;;
      rr <- srbc_vec_max_reads leaves plane_bytes b0_bytes thread c4 c_plane (S step) rem' nxt_max ;;
      let '(final_max, rest) := rr in
      ret (final_max, z :: rest)
  end.

Fixpoint srbc_vec_exp_steps (exp_alg : floating_software_algorithm)
    (lbytes maxword toff64 step : nat) (zs : list nat) (acc_sum : nat)
    : M (nat * list (nat * nat * nat * nat)) :=
  match zs with
  | [] => ret (acc_sum, [])
  | z :: rest =>
      shift <- bin "arith.subf" f32t z maxword ;;
      ev <- ssh_emit_software_unary exp_alg shift ;;
      nxt_sum <- bin "arith.addf" f32t acc_sum ev ;;
      rr <- srbc_vec_exp_steps exp_alg lbytes maxword toff64 (S step) rest nxt_sum ;;
      let '(final_sum, items) := rr in
      ret (final_sum, (ev, step * lbytes, lbytes, toff64) :: items)
  end.

Fixpoint srbc_vec_finish_chunks (rows width leaves b0_bytes : nat) (exact_v : bool)
    (rowbase vthread c1 c4 c_width denom step rem : nat) : M unit :=
  match rem with
  | 0 => ret tt
  | S rem' =>
      let vstep := 4 * leaves in
      let out_words := srbc_nat_z (rows * width) in
      voff <- kidx (step * vstep) ;;
      ncol <- ib "arith.addi" vthread voff ;;
      n1 <- ib "arith.addi" ncol c1 ;;
      n2 <- ib "arith.addi" n1 c1 ;;
      n3 <- ib "arith.addi" n2 c1 ;;
      o0 <- ssh_idx_to_boff64 c4 ncol ;;
      o1 <- ssh_idx_to_boff64 c4 n1 ;;
      o2 <- ssh_idx_to_boff64 c4 n2 ;;
      o3 <- ssh_idx_to_boff64 c4 n3 ;;
      e0 <- ssh_smem_load_f32 0 b0_bytes o0 ;;
      e1 <- ssh_smem_load_f32 0 b0_bytes o1 ;;
      e2 <- ssh_smem_load_f32 0 b0_bytes o2 ;;
      e3 <- ssh_smem_load_f32 0 b0_bytes o3 ;;
      q0 <- bin "arith.divf" f32t e0 denom ;;
      q1 <- bin "arith.divf" f32t e1 denom ;;
      q2 <- bin "arith.divf" f32t e2 denom ;;
      q3 <- bin "arith.divf" f32t e3 denom ;;
      out_ix <- ib "arith.addi" rowbase ncol ;;
      (if exact_v then
         ssh_gvec_store4 [q0; q1; q2; q3] 1 out_words out_ix
       else
         inb <- cmp ULt idx ncol c_width ;;
         rbs <- region (ssh_gvec_store4 [q0; q1; q2; q3] 1 out_words out_ix) ;;
         let '(_, sbody) := rbs in
         emit (AsyncLocalIf (async_ssa inb) sbody)) ;;;
      srbc_vec_finish_chunks rows width leaves b0_bytes exact_v
        rowbase vthread c1 c4 c_width denom (S step) rem'
  end.

Definition srbc_gen_vector (rows width leaves mat_id : nat)
    (ro : list srbc_ro_desc) (transform : stable_program)
    (exp_alg : floating_software_algorithm) : M bool :=
  let vstep := 4 * leaves in
  let exact_v := Nat.eqb (width mod vstep) 0 in
  let vtrips := srbc_vtrips width leaves in
  let plane_bytes := srbc_plane_bytes width leaves in
  let b0_bytes := 4 * plane_bytes in
  let lbytes := 4 * leaves in
  let trips := width / leaves in
  row <- gpuid "gpu.block_id" ;;
  active <- cmp ULt idx row 2 ;;
  rb <- region (
    c0 <- kidx 0 ;;
    c1 <- kidx 1 ;;
    c4 <- kidx 4 ;;
    c_width <- kidx width ;;
    c_leaves <- kidx leaves ;;
    c_plane <- kidx plane_bytes ;;
    zf <- kf32z ;;
    neg_inf <- ssh_kf32w srbc_neg_inf ;;
    thread <- gpuid "gpu.thread_id" ;;
    vthread <- ib "arith.muli" thread c4 ;;
    rowbase <- ib "arith.muli" row c_width ;;
    toff64 <- ssh_idx_to_boff64 c4 thread ;;
    (* Phase 1: 16-byte vectorized transform -> lane-striped buf 0 *)
    mitems <- srbc_vec_transform_chunks rows width leaves mat_id ro transform
                exact_v plane_bytes rowbase vthread c0 c_width toff64 0 vtrips ;;
    match mitems with
    | None => ret false
    | Some items =>
        ssh_smem_store_f32_batch 0 items ;;;
        emit (AsyncBarrier 0%N) ;;;
        (* Phase 2: read z[0..trips-1] from lane-striped buf 0 into regs + leaf max *)
        rm <- srbc_vec_max_reads leaves plane_bytes b0_bytes thread c4 c_plane 0 trips neg_inf ;;
        let '(max_leaf, zs) := rm in
        ssh_smem_store_f32 1 lbytes toff64 max_leaf ;;;
        emit (AsyncBarrier 1%N) ;;;
        maxword <- ssh_lockstep_fold StableMax 1 lbytes c_leaves c4 neg_inf ;;
        (* Phase 3: exp(z - maxword) from regs -> flat buf 0 + leaf sum -> buf 2 *)
        re <- srbc_vec_exp_steps exp_alg lbytes maxword toff64 0 zs zf ;;
        let '(sum_leaf, e_items) := re in
        ssh_smem_store_f32_batch 0 e_items ;;;
        ssh_smem_store_f32 2 lbytes toff64 sum_leaf ;;;
        emit (AsyncBarrier 2%N) ;;;
        denom <- ssh_lockstep_fold StableSum 2 lbytes c_leaves c4 zf ;;
        (* Phase 4: 16-byte vectorized normalize from flat buf 0 -> global output *)
        srbc_vec_finish_chunks rows width leaves b0_bytes exact_v
          rowbase vthread c1 c4 c_width denom 0 vtrips ;;;
        ret true
    end
  ) ;;
  let '(ok, body) := rb in
  emit (AsyncBranchIf (async_ssa active) body None) ;;;
  ret ok.

Definition srbc_prog_opt (is_vec : bool) (rows width leaves out_words mat_id max_arg : nat)
    (ro : list srbc_ro_desc) (transform : stable_program)
    (exp_alg : floating_software_algorithm) (lse_post : option stable_program)
    : option async_mlir_stmt :=
  let trips := width / leaves in
  if negb ((0 <? rows) && (0 <? leaves) && (0 <? trips) && (trips <=? 32) &&
           Nat.eqb (width mod leaves) 0) then None
  else
    let start_nx := 3 + List.length ro in
    if is_vec then
      match lse_post with
      | Some _ => None
      | None =>
          if negb (Nat.eqb (width mod 4) 0 && Nat.eqb out_words (rows * width)) then None
          else
            let '(ok, st) := srbc_gen_vector rows width leaves mat_id ro transform exp_alg
                               (mk_gst start_nx []) in
            if ok then Some (seq_rev (g_out st)) else None
      end
    else
      let '(ok, st) := srbc_gen_scalar rows width leaves out_words mat_id max_arg ro transform
                         exp_alg lse_post (mk_gst start_nx []) in
      if ok then Some (seq_rev (g_out st)) else None.

Definition srbc_uc (ro : list srbc_ro_desc) : list string :=
  [async_ssa (4 + List.length ro)].

Definition srbc_gate (is_vec : bool) (rows width leaves out_words : nat)
    (ro : list srbc_ro_desc) (prog : async_mlir_stmt) : bool :=
  bk_gate (srbc_slots is_vec) leaves (srbc_uc ro)
    (srbc_sig rows width out_words ro) (srbc_plan is_vec width leaves) prog.

Theorem srbc_gate_one_role : forall is_vec rows width leaves out_words ro prog,
  srbc_gate is_vec rows width leaves out_words ro prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g (srbc_slots is_vec) leaves) (solo (bk_trace leaves bo tc prog)) /\
    thread_settled (bk_trace leaves bo tc prog).
Proof.
  intros is_vec rows width leaves out_words ro prog H bo tc.
  exact (bk_gate_one_role (srbc_slots is_vec) leaves (srbc_uc ro)
           (srbc_sig rows width out_words ro) (srbc_plan is_vec width leaves) prog H bo tc).
Qed.
