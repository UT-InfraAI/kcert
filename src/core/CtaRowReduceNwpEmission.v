(** * Verified [NestedWarpProgram] emission of [reduction.cta_row_reduce] (#1701 G1/G3/G6)

    Migrates the block-cooperative row reduction of [core/CtaRowReducePlan.v]
    onto checked [nested_warp_program] IR and [emit/NestedWarpProgramPrinter.v]:
    - G1 + G6: full-warp [WpxFull] [WpxF32] oriented butterfly shuffles inside
      [scf.if %active] (including after the single-phase [scf.for] loop).
    - G3: checked [single_dynamic_smem_arena] of [4 * rr_shared_words plan] bytes
      with Form (b) [kcert.dynamic_smem_bytes] when [warps > 1]; empty arena
      when [warps = 1].
    - Checked 4-lane [NormalizedVectorDo] transport when [vector_width = 4] and
      the access index is 4-aligned ([rr_quadb]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingConversions FloatingMode
  FloatingUnary FloatingOps FloatingSoftware NormalizedTypes NormalizedPrimitive NormalizedStructured
  NormalizedDeclarations WarpProgram DynamicSmem NestedWarpProgram.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.warpexchange Require Import NestedWarpBuilder.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter NestedWarpProgramPrinter.
From Kcert.Core Require Import CtaRowReduceSyntax CtaRowReducePlan.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Section Build.
Variable plan : rr_plan.

Definition rr_nwp_layout := rr_layout plan.
Definition rr_nwp_nbufs := List.length rr_nwp_layout.
Definition rr_nwp_count_id := rr_nwp_nbufs.
Definition rr_nwp_shared_id := S rr_nwp_nbufs.
Definition rr_nwp_first_id := S (S rr_nwp_nbufs).
Definition rr_nwp_req := rrl_request plan.
Definition rr_nwp_warps := rrq_warps rr_nwp_req.
Definition rr_nwp_single := Nat.eqb rr_nwp_warps 1.
Definition rr_nwp_vec := rr_vector plan.
Definition rr_nwp_shared_ty := nwb_smem_f32 (Z.of_nat (rr_shared_words plan)).

Definition rr_nwp_arena : dynamic_smem_arena :=
  if rr_nwp_single then nwb_empty_arena
  else single_dynamic_smem_arena rr_nwp_shared_id Store32 (Some Binary32) (Z.of_nat (rr_shared_words plan)).

Local Notation layout := rr_nwp_layout.
Local Notation nbufs := rr_nwp_nbufs.
Local Notation count_id := rr_nwp_count_id.
Local Notation shared_id := rr_nwp_shared_id.
Local Notation first_id := rr_nwp_first_id.
Local Notation req := rr_nwp_req.
Local Notation warps := rr_nwp_warps.
Local Notation single := rr_nwp_single.
Local Notation vec := rr_nwp_vec.
Local Notation shared_ty := rr_nwp_shared_ty.

Definition rr_nwp_params : list (nat * normalized_type) :=
  map (fun '(slot, (_, words)) => (slot, nwb_mem_f32 words)) (combine (seq 0 nbufs) layout) ++
  [(count_id, nwb_idx)].

Definition rr_nwp_read_slot (buf : nat * Z) : option (nat * normalized_type) :=
  option_map (fun pos => (pos, nwb_mem_f32 (snd buf)))
    (rr_position (fun other => if rr_buffer_eq_dec buf other then true else false) (rr_read_layout plan)).

Definition rr_nwp_write_slot (buf : nat * Z) : option (nat * normalized_type) :=
  option_map (fun pos => (List.length (rr_read_layout plan) + pos, nwb_mem_f32 (snd buf)))
    (rr_position (fun other => if rr_buffer_eq_dec buf other then true else false) (rr_write_layout plan)).

Fixpoint rr_nwp_index (row col : nat) (e : rr_index) : NWB nat :=
  let bin op a k :=
    va <- rr_nwp_index row col a ;;
    vk <- nwb_const_idx k ;;
    nwb_idx_bin op va vk in
  match e with
  | RrLinear g _ c k =>
      vg <- nwb_const_idx g ;;
      vr <- nwb_idx_bin "arith.muli" row vg ;;
      vc <- nwb_const_idx c ;;
      vs <- nwb_idx_bin "arith.muli" col vc ;;
      vt <- nwb_idx_bin "arith.addi" vr vs ;;
      vk <- nwb_const_idx k ;;
      nwb_idx_bin "arith.addi" vt vk
  | RrPlus a b =>
      va <- rr_nwp_index row col a ;;
      vb <- rr_nwp_index row col b ;;
      nwb_idx_bin "arith.addi" va vb
  | RrTimes a m => bin "arith.muli" a m
  | RrQuotient a d => bin "arith.divui" a d
  | RrRemainder a d => bin "arith.remui" a d
  end.

Definition rr_nwp_apply_op (op : floating_operation) (args : list nat) : option (NWB nat) :=
  match op, args with
  | FloatUnary Binary32 NearestEven ComputeSqrt, [a] => Some (nwb_sqrt_f32 a)
  | FloatBinary Binary32 NearestEven ComputeAdd, [a; b] => Some (nwb_f32_bin "arith.addf" a b)
  | FloatBinary Binary32 NearestEven ComputeSubtract, [a; b] => Some (nwb_f32_bin "arith.subf" a b)
  | FloatBinary Binary32 NearestEven ComputeMultiply, [a; b] => Some (nwb_f32_bin "arith.mulf" a b)
  | FloatBinary Binary32 NearestEven ComputeDivide, [a; b] => Some (nwb_f32_bin "arith.divf" a b)
  | FloatFMA Binary32 NearestEven, [a; b; c] => Some (nwb_fma_f32 a b c)
  | FloatCompare Binary32 pred, [a; b] => Some (nwb_cmpf pred a b)
  | FloatSelect Binary32, [k; a; b] => Some (nwb_select nwb_f32 k a b)
  | FloatSoftwareUnary SoftwareFP32ExpV2, [a] => Some (nwb_sw_unary "math.exp" SoftwareFP32ExpV2 a)
  | FloatSoftwareUnary SoftwareFP32ExpApproxV1, [a] => Some (nwb_sw_unary "math.exp" SoftwareFP32ExpApproxV1 a)
  | FloatSoftwareUnary SoftwareFP32LogApproxV1, [a] => Some (nwb_sw_unary "math.log" SoftwareFP32LogApproxV1 a)
  | FloatSoftwareUnary SoftwareFP32Log1pApproxV1, [a] => Some (nwb_sw_unary "math.log1p" SoftwareFP32Log1pApproxV1 a)
  | FloatSoftwareUnary SoftwareFP32ErfApproxV1, [a] => Some (nwb_sw_unary "math.erf" SoftwareFP32ErfApproxV1 a)
  | FloatSoftwareBinary SoftwareFP32DivApproxV1, [a; b] => Some (nwb_sw_diva a b)
  | _, _ => None
  end.

Definition rr_nwp_step (op : rr_fold_op) (acc : nat) (terms : list nat) : option (NWB nat) :=
  match op, terms with
  | RrAdd false, [v] => Some (nwb_f32_bin "arith.addf" acc v)
  | RrAdd true, [v] => Some (nwb_f32_bin "arith.addf" v acc)
  | RrFma, [a; b] => Some (nwb_fma_f32 a b acc)
  | RrPick pred value_first value_on_true, [v] =>
      Some (w <- (if value_first then nwb_cmpf pred v acc else nwb_cmpf pred acc v) ;;
            if value_on_true then nwb_select nwb_f32 w v acc else nwb_select nwb_f32 w acc v)
  | _, _ => None
  end.

(** Runtime lookup tables maintained during monadic IR construction. *)
Record rr_env := {
  rre_row_loads : list (nat * nat);        (* load_pos -> ssa *)
  rre_col_loads : list (nat * nat * nat);  (* (load_pos, cell) -> ssa *)
  rre_stats : list (nat * nat);            (* phase -> ssa *)
  rre_cells : list (nat * nat * nat);      (* (phase, cell) -> ssa *)
}.

Definition rr_env_empty : rr_env :=
  {| rre_row_loads := []; rre_col_loads := []; rre_stats := []; rre_cells := [] |}.

Definition rr_find1 (k : nat) (xs : list (nat * nat)) : option nat :=
  option_map snd (find (fun p => Nat.eqb (fst p) k) xs).

Definition rr_find2 (k1 k2 : nat) (xs : list (nat * nat * nat)) : option nat :=
  option_map snd (find (fun p => Nat.eqb (fst (fst p)) k1 && Nat.eqb (snd (fst p)) k2) xs).

Definition rr_nwp_load_row (env : rr_env) (row c0 : nat) (load : nat * Z * rr_index)
    : NWB (option rr_env) :=
  match rr_load_position plan load, rr_nwp_read_slot (fst load) with
  | Some j, Some (view, vty) =>
      ix <- rr_nwp_index row c0 (snd load) ;;
      v <- nwb_load view vty nwb_f32 ix ;;
      nwb_ret (Some {| rre_row_loads := (j, v) :: rre_row_loads env;
                       rre_col_loads := rre_col_loads env;
                       rre_stats := rre_stats env;
                       rre_cells := rre_cells env |})
  | _, _ => nwb_ret None
  end.

Definition rr_nwp_load_chunk (env : rr_env) (row : nat) (col_of : nat -> nat)
    (load : nat * Z * rr_index) (chunk : nat) : NWB (option rr_env) :=
  let first := chunk * vec in
  match rr_load_position plan load, rr_nwp_read_slot (fst load) with
  | Some j, Some (view, vty) =>
      if Nat.eqb vec 4 && rr_quadb (snd load) then
        ix <- rr_nwp_index row (col_of first) (snd load) ;;
        vs <- nwb_vec_load4 view vty ix ;;
        let '(v0, v1, v2, v3) := vs in
        let added := [(j, first, v0); (j, first + 1, v1); (j, first + 2, v2); (j, first + 3, v3)] in
        nwb_ret (Some {| rre_row_loads := rre_row_loads env;
                         rre_col_loads := added ++ rre_col_loads env;
                         rre_stats := rre_stats env;
                         rre_cells := rre_cells env |})
      else
        nwb_foldM (fun oenv lane =>
          match oenv with
          | None => nwb_ret None
          | Some e =>
              let cell := first + lane in
              ix <- rr_nwp_index row (col_of cell) (snd load) ;;
              v <- nwb_load view vty nwb_f32 ix ;;
              nwb_ret (Some {| rre_row_loads := rre_row_loads e;
                               rre_col_loads := (j, cell, v) :: rre_col_loads e;
                               rre_stats := rre_stats e;
                               rre_cells := rre_cells e |})
          end) (Some env) (seq 0 vec)
  | _, _ => nwb_ret None
  end.

Definition rr_nwp_load_cells (env : rr_env) (row : nat) (col_of : nat -> nat) (cells : nat)
    (loads : list (nat * Z * rr_index)) : NWB (option rr_env) :=
  nwb_foldM (fun oenv load =>
    match oenv with
    | None => nwb_ret None
    | Some e =>
        nwb_foldM (fun oenv2 chunk =>
          match oenv2 with
          | None => nwb_ret None
          | Some e2 => rr_nwp_load_chunk e2 row col_of load chunk
          end) (Some e) (rr_chunks plan cells)
    end) (Some env) loads.

Definition rr_nwp_load_rows (env : rr_env) (row c0 : nat) (phase : nat) : NWB (option rr_env) :=
  let rloads := filter (fun load => negb (rr_index_uses_column (snd load))) (rr_new_loads plan phase) in
  nwb_foldM (fun oenv load =>
    match oenv with
    | None => nwb_ret None
    | Some e => rr_nwp_load_row e row c0 load
    end) (Some env) rloads.

Definition rr_nwp_operand (slots : list (nat * nat)) (carry : option nat) (ref : stable_ref)
    : NWB (option nat) :=
  match ref with
  | StableLocal s => nwb_ret (rr_find1 s slots)
  | StableLiteral word => v <- nwb_const_f32 word ;; nwb_ret (Some v)
  | StableCarry => nwb_ret carry
  end.

Definition rr_nwp_operands (slots : list (nat * nat)) (carry : option nat) (refs : list stable_ref)
    : NWB (option (list nat)) :=
  nwb_foldM (fun oacc ref =>
    match oacc with
    | None => nwb_ret None
    | Some xs =>
        ov <- rr_nwp_operand slots carry ref ;;
        match ov with
        | Some v => nwb_ret (Some (app xs [v]))
        | None => nwb_ret None
        end
    end) (Some []) refs.

Definition rr_nwp_resolve_inst (env : rr_env) (cell : nat) (inst : rr_instruction)
    : option nat :=
  match inst with
  | RrLoad buffer words index =>
      match rr_load_position plan (buffer, words, index) with
      | Some j =>
          if rr_index_uses_column index then rr_find2 j cell (rre_col_loads env)
          else rr_find1 j (rre_row_loads env)
      | None => None
      end
  | RrCell src => rr_find2 src cell (rre_cells env)
  | RrStat src => rr_find1 src (rre_stats env)
  | RrApply _ _ => None
  end.

Definition rr_nwp_code (env : rr_env) (base_slots : list (nat * nat)) (start_slot : nat)
    (code : list rr_instruction) (cell : nat) (carry : option nat)
    : NWB (option (list (nat * nat))) :=
  nwb_foldM (fun oslots '(slot, inst) =>
    match oslots with
    | None => nwb_ret None
    | Some slots =>
        match inst with
        | RrApply op operands =>
            oargs <- rr_nwp_operands slots carry operands ;;
            match oargs with
            | Some args =>
                match rr_nwp_apply_op op args with
                | Some m => r <- m ;; nwb_ret (Some ((slot, r) :: slots))
                | None => nwb_ret None
                end
            | None => nwb_ret None
            end
        | _ =>
            match rr_nwp_resolve_inst env cell inst with
            | Some v => nwb_ret (Some ((slot, v) :: slots))
            | None => nwb_ret None
            end
        end
    end) (Some base_slots) (combine (seq start_slot (List.length code)) code).

Definition rr_nwp_shuffle (sc : nwb_shfl_consts) (uppers : list (nat * nat))
    (op : rr_fold_op) (own : nat) (offset : nat) : NWB (option nat) :=
  match rr_find1 offset uppers with
  | None => nwb_ret None
  | Some upper =>
      peer <- nwb_shfl_bfly sc WpxF32 own offset ;;
      left <- nwb_select nwb_f32 upper peer own ;;
      right <- nwb_select nwb_f32 upper own peer ;;
      match rr_nwp_step (rr_merge_op op) left [right] with
      | Some m => r <- m ;; nwb_ret (Some r)
      | None => nwb_ret None
      end
  end.

Definition rr_nwp_collect (sc : nwb_shfl_consts) (uppers : list (nat * nat))
    (warp_leader warp : nat) (phase : nat) (op : rr_fold_op) (partial : nat) : NWB (option nat) :=
  oroot <- nwb_foldM (fun oacc off =>
    match oacc with
    | None => nwb_ret None
    | Some acc => rr_nwp_shuffle sc uppers op acc off
    end) (Some partial) rr_shuffle_offsets ;;
  match oroot with
  | None => nwb_ret None
  | Some root =>
      if single then nwb_ret (Some root)
      else
        let base := warps * rr_folds_before plan phase in
        nwb_if_void warp_leader (
          cbase <- nwb_const_idx (Z.of_nat base) ;;
          slot <- nwb_idx_bin "arith.addi" cbase warp ;;
          nwb_store root nwb_f32 shared_id shared_ty slot
        ) (nwb_ret tt) ;;;
        nwb_barrier ;;;
        cbase0 <- nwb_const_idx (Z.of_nat base) ;;
        s0 <- nwb_load shared_id shared_ty nwb_f32 cbase0 ;;
        nwb_foldM (fun oacc w =>
          match oacc with
          | None => nwb_ret None
          | Some acc =>
              cw <- nwb_const_idx (Z.of_nat (base + w)) ;;
              sw <- nwb_load shared_id shared_ty nwb_f32 cw ;;
              match rr_nwp_step (rr_merge_op op) acc [sw] with
              | Some m => r <- m ;; nwb_ret (Some r)
              | None => nwb_ret None
              end
          end) (Some s0) (seq 1 (warps - 1))
  end.

Definition rr_nwp_finish (env : rr_env) (row row_leader : nat) (phase : nat)
    (p : rr_phase) (stored : bool) (prefix_slots : list (nat * nat)) (total : nat)
    : NWB (option rr_env) :=
  opost <- rr_nwp_code env prefix_slots (List.length (rrp_prefix p)) (rrp_post p) 0 (Some total) ;;
  match opost with
  | None => nwb_ret None
  | Some post_slots =>
      ores <- rr_nwp_operand post_slots (Some total) (rrp_result p) ;;
      match ores with
      | None => nwb_ret None
      | Some stat =>
          ok <- (if stored then
                   match rr_nwp_write_slot (rrp_output p, rrp_extent p) with
                   | Some (view, vty) =>
                       nwb_if_void row_leader (nwb_store stat nwb_f32 view vty row) (nwb_ret tt) ;;;
                       nwb_ret true
                   | None => nwb_ret false
                   end
                 else nwb_ret true) ;;
          if ok then
            nwb_ret (Some {| rre_row_loads := rre_row_loads env;
                             rre_col_loads := rre_col_loads env;
                             rre_stats := (phase, stat) :: rre_stats env;
                             rre_cells := rre_cells env |})
          else nwb_ret None
      end
  end.

Definition rr_nwp_cell_step (env : rr_env) (p : rr_phase) (prefix_slots : list (nat * nat))
    (op : rr_fold_op) (acc cell : nat) : NWB (option nat) :=
  obody <- rr_nwp_code env prefix_slots (List.length (rrp_prefix p)) (rrp_body p) cell None ;;
  match obody with
  | None => nwb_ret None
  | Some slots =>
      oterms <- rr_nwp_operands slots None (rrp_terms p) ;;
      match oterms with
      | None => nwb_ret None
      | Some terms =>
          match rr_nwp_step op acc terms with
          | Some m => r <- m ;; nwb_ret (Some r)
          | None => nwb_ret None
          end
      end
  end.

Definition rr_nwp_map_store (env : rr_env) (row : nat) (col_of : nat -> nat)
    (phase : nat) (p : rr_phase) (cells : nat) : NWB bool :=
  match rr_nwp_write_slot (rrp_output p, rrp_extent p) with
  | None => nwb_ret false
  | Some (view, vty) =>
      let element := rr_element_index (Z.of_nat (rrl_columns plan)) in
      if Nat.eqb vec 4 && rr_quadb element then
        nwb_foldM (fun ok chunk =>
          if negb ok then nwb_ret false else
          let first := chunk * 4 in
          match rr_find2 phase first (rre_cells env),
                rr_find2 phase (first + 1) (rre_cells env),
                rr_find2 phase (first + 2) (rre_cells env),
                rr_find2 phase (first + 3) (rre_cells env) with
          | Some v0, Some v1, Some v2, Some v3 =>
              ix <- rr_nwp_index row (col_of first) element ;;
              nwb_vec_store4 view vty ix v0 v1 v2 v3 ;;;
              nwb_ret true
          | _, _, _, _ => nwb_ret false
          end) true (rr_chunks plan cells)
      else
        nwb_foldM (fun ok cell =>
          if negb ok then nwb_ret false else
          match rr_find2 phase cell (rre_cells env) with
          | Some v =>
              ix <- rr_nwp_index row (col_of cell) element ;;
              nwb_store v nwb_f32 view vty ix ;;;
              nwb_ret true
          | None => nwb_ret false
          end) true (seq 0 cells)
  end.

Definition rr_nwp_unrolled_phase (sc : nwb_shfl_consts) (uppers : list (nat * nat))
    (row c0 warp_leader row_leader warp : nat) (col_of : nat -> nat)
    (env : rr_env) (phase : nat) : NWB (option rr_env) :=
  let cells := rr_cells plan in
  match nth_error (rrl_phases plan) phase with
  | None => nwb_ret None
  | Some (p, stored) =>
      oenv1 <- rr_nwp_load_rows env row c0 phase ;;
      match oenv1 with
      | None => nwb_ret None
      | Some env1 =>
          oenv2 <- rr_nwp_load_cells env1 row col_of cells (rr_column_loads plan phase) ;;
          match oenv2 with
          | None => nwb_ret None
          | Some env2 =>
              match rrp_kind p with
              | RrMap =>
                  oenv3 <- nwb_foldM (fun oe cell =>
                    match oe with
                    | None => nwb_ret None
                    | Some e =>
                        oslots <- rr_nwp_code e [] 0 (rrp_body p) cell None ;;
                        match oslots with
                        | None => nwb_ret None
                        | Some slots =>
                            ores <- rr_nwp_operand slots None (rrp_result p) ;;
                            match ores with
                            | None => nwb_ret None
                            | Some res =>
                                nwb_ret (Some {| rre_row_loads := rre_row_loads e;
                                                 rre_col_loads := rre_col_loads e;
                                                 rre_stats := rre_stats e;
                                                 rre_cells := (phase, cell, res) :: rre_cells e |})
                            end
                        end
                    end) (Some env2) (seq 0 cells) ;;
                  match oenv3 with
                  | None => nwb_ret None
                  | Some env3 =>
                      if stored then
                        ok <- rr_nwp_map_store env3 row col_of phase p cells ;;
                        nwb_ret (if ok then Some env3 else None)
                      else nwb_ret (Some env3)
                  end
              | RrFold op seed =>
                  opref <- rr_nwp_code env2 [] 0 (rrp_prefix p) 0 None ;;
                  match opref with
                  | None => nwb_ret None
                  | Some prefix_slots =>
                      seed_id <- nwb_const_f32 seed ;;
                      opart <- nwb_foldM (fun oacc cell =>
                        match oacc with
                        | None => nwb_ret None
                        | Some acc => rr_nwp_cell_step env2 p prefix_slots op acc cell
                        end) (Some seed_id) (seq 0 cells) ;;
                      match opart with
                      | None => nwb_ret None
                      | Some partial =>
                          otot <- rr_nwp_collect sc uppers warp_leader warp phase op partial ;;
                          match otot with
                          | None => nwb_ret None
                          | Some total => rr_nwp_finish env2 row row_leader phase p stored prefix_slots total
                          end
                      end
                  end
              end
          end
      end
  end.

Definition rr_nwp_loop_phase (sc : nwb_shfl_consts) (uppers : list (nat * nat))
    (row c0 c_columns c_stride first warp_leader row_leader warp : nat) : NWB bool :=
  match rrl_phases plan with
  | [(p, stored)] =>
      match rrp_kind p with
      | RrFold op seed =>
          oenv1 <- rr_nwp_load_rows rr_env_empty row c0 0 ;;
          match oenv1 with
          | None => nwb_ret false
          | Some env1 =>
              opref <- rr_nwp_code env1 [] 0 (rrp_prefix p) 0 None ;;
              match opref with
              | None => nwb_ret false
              | Some prefix_slots =>
                  seed_id <- nwb_const_f32 seed ;;
                  iv <- nwb_fresh ;; carry <- nwb_fresh ;; partial <- nwb_fresh ;;
                  p_loop <- nwb_subregion (
                    rest_cols <- nwb_mapM (fun lane =>
                      cl <- nwb_const_idx (Z.of_nat lane) ;;
                      nwb_idx_bin "arith.addi" iv cl) (seq 1 (vec - 1)) ;;
                    let cols := iv :: rest_cols in
                    let col_of c := nth c cols iv in
                    oenv2 <- rr_nwp_load_cells env1 row col_of vec (rr_column_loads plan 0) ;;
                    match oenv2 with
                    | None => nwb_ret (false, carry)
                    | Some env2 =>
                        olast <- nwb_foldM (fun oacc cell =>
                          match oacc with
                          | None => nwb_ret None
                          | Some a => rr_nwp_cell_step env2 p prefix_slots op a cell
                          end) (Some carry) (seq 0 vec) ;;
                        match olast with
                        | Some last => nwb_ret (true, last)
                        | None => nwb_ret (false, carry)
                        end
                    end)
                    (fun q => nwb_prim "scf.yield" [(snd q, nwb_f32)] [] [] 0)
                    [(iv, nwb_idx); (carry, nwb_f32)] ;;
                  nwb_emit_instr (NormalizedForInstruction
                    (nwb_prim "scf.for" [(first, nwb_idx); (c_columns, nwb_idx); (c_stride, nwb_idx); (seed_id, nwb_f32)]
                      [(partial, nwb_f32)] [] 1) (snd p_loop)) ;;;
                  let ok_body := fst (fst p_loop) in
                  otot <- rr_nwp_collect sc uppers warp_leader warp 0 op partial ;;
                  match otot with
                  | None => nwb_ret false
                  | Some total =>
                      ofin <- rr_nwp_finish env1 row row_leader 0 p stored prefix_slots total ;;
                      nwb_ret (ok_body && match ofin with Some _ => true | None => false end)
                  end
              end
          end
      | RrMap => nwb_ret false
      end
  | _ => nwb_ret false
  end.

Definition rr_nwp_build_body : NWB bool :=
  sc <- nwb_init_shfl_consts WpxFull rr_shuffle_offsets ;;
  c0 <- nwb_const_idx 0%Z ;;
  c32 <- nwb_const_idx 32%Z ;;
  c_columns <- nwb_const_idx (Z.of_nat (rrl_columns plan)) ;;
  c_stride <- nwb_const_idx (Z.of_nat (vec * rr_threads plan)) ;;
  c_vector <- nwb_const_idx (Z.of_nat vec) ;;
  c_rpb <- nwb_const_idx (Z.of_nat (rrq_rows_per_block req)) ;;
  c_rscale <- nwb_const_idx (snd (rrl_rows plan)) ;;
  rows <- nwb_idx_bin "arith.muli" count_id c_rscale ;;
  block <- nwb_block_id ;;
  thread <- nwb_thread_id ;;
  warp <- nwb_idx_bin "arith.divui" thread c32 ;;
  lane <- nwb_idx_bin "arith.remui" thread c32 ;;
  row <- (if single then
            rb <- nwb_idx_bin "arith.muli" block c_rpb ;;
            nwb_idx_bin "arith.addi" rb warp
          else nwb_idx_bin "arith.addi" block c0) ;;
  first <- nwb_idx_bin "arith.muli" (if single then lane else thread) c_vector ;;
  warp_leader <- nwb_cmpi Eq nwb_idx lane c0 ;;
  row_leader <- nwb_cmpi Eq nwb_idx first c0 ;;
  uppers <- nwb_mapM (fun off =>
    cbit <- nwb_const_idx (Z.of_nat off) ;;
    has <- nwb_idx_bin "arith.andi" lane cbit ;;
    up <- nwb_cmpi Ne nwb_idx has c0 ;;
    nwb_ret (off, up)) rr_shuffle_offsets ;;
  active <- nwb_cmpi ULt nwb_idx row rows ;;
  p1 <- nwb_subregion (
    if rr_fused plan then
      cols <- nwb_mapM (fun cell =>
        coff <- nwb_const_idx (Z.of_nat ((cell / vec) * (vec * rr_threads plan) + cell mod vec)) ;;
        nwb_idx_bin "arith.addi" first coff) (seq 0 (rr_cells plan)) ;;
      let col_of c := nth c cols first in
      oenv <- nwb_foldM (fun oe ph =>
        match oe with
        | None => nwb_ret None
        | Some e => rr_nwp_unrolled_phase sc uppers row c0 warp_leader row_leader warp col_of e ph
        end) (Some rr_env_empty) (seq 0 (List.length (rrl_phases plan))) ;;
      nwb_ret (match oenv with Some _ => true | None => false end)
    else
      rr_nwp_loop_phase sc uppers row c0 c_columns c_stride first warp_leader row_leader warp
  ) (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
  p2 <- nwb_subregion (nwb_ret tt) (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
  nwb_emit_instr (NormalizedIfInstruction (nwb_prim "scf.if" [(active, nwb_i1)] [] [] 2) (snd p1) (snd p2)) ;;;
  nwb_ret (fst p1).

Definition rr_nwp_program_opt : option nested_warp_program :=
  let '(ok, st) := rr_nwp_build_body (nwb_init first_id) in
  if ok then
    let body := nwb_finalize (nwb_rev_items st) (nwb_prim "gpu.return" [] [] [] 0) in
    let params := rr_nwp_params in
    let fn := {| function_operation := "gpu.func";
                 function_symbol := rr_entry;
                 function_parameters := params;
                 function_returns := [];
                 function_workgroup := [];
                 function_private := [];
                 function_attributes := [("gpu.kernel", UnitDeclaration);
                                         ("known_block_size", I32DimensionsDeclaration [Z.of_nat (rr_block plan); 1%Z; 1%Z]);
                                         ("known_grid_size", I32DimensionsDeclaration [Z.of_nat (rr_grid plan); 1%Z; 1%Z])];
                 function_region_count := 1;
                 function_extra_fields := [];
                 function_operands := [];
                 function_results := [];
                 function_body := NormalizedRegion
                   {| normalized_block_count := 1;
                      normalized_block_arguments := params;
                      normalized_region_attributes := [] |} body |} in
    let modu := {| module_header := nwb_env_hdr "builtin.module";
                   module_symbol := None;
                   module_attributes := [("gpu.container_module", UnitDeclaration)];
                   module_items := [GpuModuleItem
                     {| gpu_module_header := nwb_env_hdr "gpu.module";
                        gpu_module_symbol := "device";
                        gpu_module_attributes := [];
                        gpu_module_functions := [fn] |}] |} in
    Some {| nwp_shell := modu;
            nwp_exchanges := rev (nwb_rev_exchanges st);
            nwp_dynamic_smem := rr_nwp_arena |}
  else None.

End Build.

Definition rr_nwp_shared_bytes (plan : rr_plan) : nat :=
  if Nat.eqb (rrq_warps (rrl_request plan)) 1 then 0 else rr_shared_bytes plan.

Definition rr_nwp_flags (plan : rr_plan) : list bool :=
  map (fun _ => false) (rr_read_layout plan) ++
  map (fun _ => true) (rr_write_layout plan) ++ [false].

Local Strategy opaque [rr_nwp_program_opt].

Definition rr_nwp_align_prefix (plan : rr_plan) : string :=
  if Nat.eqb (rrq_vector (rrl_request plan)) 4 then
    let ps := rr_nwp_params plan in
    match native_alignment_plan 0 ps
            (map (fun p => match snd p with NormalizedFloatingMemref _ _ _ _ => Some 16%Z | _ => None end) ps) with
    | Some sites => native_alignment_plan_text sites
    | None => ""
    end
  else "".

Definition rr_nwp_emit_from (target : baseline_target) (plan : rr_plan)
    (oprog : option nested_warp_program) : option string :=
  match oprog with
  | Some prog =>
      nwp_print_module 64%Z
        (baseline_vector_transport (selected_contract target))
        true (rr_nwp_flags plan) (rr_nwp_align_prefix plan) prog
  | None => None
  end.

Definition rr_nwp_emit (target : baseline_target) (plan : rr_plan) : option string :=
  rr_nwp_emit_from target plan (rr_nwp_program_opt plan).

Lemma rr_nwp_emit_from_sound : forall target plan oprog text,
  rr_nwp_emit_from target plan oprog = Some text ->
  exists prog,
    oprog = Some prog /\
    nwp_checkb prog = true /\
    exists typed decoded,
      nwp_typing_module prog = Some typed /\
      decode_normalized_module Index64 typed = Some decoded /\
      normalized_module_corresponds Index64 typed decoded /\
      NoDup (normalized_macro_module_bases typed) /\
      normalized_int4_module_checkedb Index64 typed = true.
Proof.
  intros target plan [prog|] text H; [|discriminate].
  exists prog; split; [reflexivity | eapply nwp_print_module_sound; exact H].
Qed.

Theorem rr_nwp_emit_sound : forall target plan text,
  rr_nwp_emit target plan = Some text ->
  exists prog,
    rr_nwp_program_opt plan = Some prog /\
    nwp_checkb prog = true /\
    exists typed decoded,
      nwp_typing_module prog = Some typed /\
      decode_normalized_module Index64 typed = Some decoded /\
      normalized_module_corresponds Index64 typed decoded /\
      NoDup (normalized_macro_module_bases typed) /\
      normalized_int4_module_checkedb Index64 typed = true.
Proof.
  intros target plan text H.
  exact (rr_nwp_emit_from_sound target plan (rr_nwp_program_opt plan) text H).
Qed.
