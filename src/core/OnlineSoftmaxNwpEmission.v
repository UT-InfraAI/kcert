(** * Verified [NestedWarpProgram] emission of [attention.online_softmax] (#1701 G1/G2/G3)

    Migrates the warp-shuffle kernel of [core/OnlineSoftmaxPlan.v] onto the
    checked [nested_warp_program] IR and [emit/NestedWarpProgramPrinter.v]:
    - G1: nested [WpxF32] butterfly shuffles inside [scf.if %active] (and after
      the [T > 1] [scf.for] loop).
    - G2: partial-warp [WpxPartial k] ([1 <= k <= 4], mask [2^(2^k) - 1]) when
      [R = 1, k < 5]; full-warp [WpxFull] (mask [-1]) when [k = 5]; zero
      shuffles when [k = 0].
    - G3: checked [single_dynamic_smem_arena] of [8 * R] bytes ([2 * R] [f32]
      words) with Form (b) [kcert.dynamic_smem_bytes] when [R > 1]; empty arena
      when [R = 1].
    - Strict FP32 operations, declared [SoftwareFP32ExpApproxV1] /
      [SoftwareFP32LogApproxV1], and checked 4-lane [NormalizedVectorDo]
      transport when [L mod 4 = 0]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingConversions FloatingSoftware
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations WarpProgram
  DynamicSmem NestedWarpProgram.
From Kcert.Spec.target Require Import Launch Baseline PtxShflSync.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.warpexchange Require Import NestedWarpBuilder.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter NestedWarpProgramPrinter.
From Kcert.Core Require Import OnlineSoftmaxSource OnlineSoftmaxPlan.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Section Build.
Variables (plan : os_plan) (s : os_schedule).

Let input_ty := nwb_mem_f32 (Z.of_nat (os_rows plan) * Z.of_nat (os_width plan))%Z.
Let output_ty := nwb_mem_f32 (Z.of_nat (os_output_words plan)).
Let shared_id := 3%nat.
Let shared_ty := nwb_smem_f32 (Z.of_nat (2 * os_warps s)).

Let os_nwp_arena : dynamic_smem_arena :=
  if Nat.eqb (os_warps s) 1 then nwb_empty_arena
  else single_dynamic_smem_arena shared_id Store32 (Some Binary32) (Z.of_nat (2 * os_warps s)).

Definition os_nwp_max (acc v : nat) : NWB nat :=
  nan <- nwb_cmpf FloatUnordered v v ;;
  gt <- nwb_cmpf FloatOrderedGreater v acc ;;
  sel0 <- nwb_select nwb_f32 gt v acc ;;
  nwb_select nwb_f32 nan v sel0.

Definition os_nwp_combine (maximum : bool) (acc v : nat) : NWB nat :=
  if maximum then os_nwp_max acc v else nwb_f32_bin "arith.addf" acc v.

Definition os_nwp_fold (maximum : bool) (init : nat) (vals : list nat) : NWB nat :=
  nwb_foldM (os_nwp_combine maximum) init vals.

Definition os_nwp_shift_exp (x y : nat) : NWB nat :=
  d <- nwb_f32_bin "arith.subf" x y ;;
  nwb_sw_unary "math.exp" SoftwareFP32ExpApproxV1 d.

Definition os_nwp_packet_load (base : nat) : NWB (list nat * list nat) :=
  if Nat.eqb (os_lanes s mod 4) 0 then
    quads <- nwb_mapM (fun q =>
      off <- nwb_const_idx (Z.of_nat (4 * q)) ;;
      ix <- nwb_idx_bin "arith.addi" base off ;;
      vs <- nwb_vec_load4 0 input_ty ix ;;
      let '(v0, v1, v2, v3) := vs in
      nwb_ret (ix, [v0; v1; v2; v3])) (seq 0 (os_lanes s / 4)) ;;
    nwb_ret (List.concat (map snd quads), map fst quads)
  else
    items <- nwb_mapM (fun l =>
      off <- nwb_const_idx (Z.of_nat l) ;;
      ix <- nwb_idx_bin "arith.addi" base off ;;
      v <- nwb_load 0 input_ty nwb_f32 ix ;;
      nwb_ret (v, ix)) (seq 0 (os_lanes s)) ;;
    nwb_ret (map fst items, map snd items).

Fixpoint os_nwp_take4 (xs : list nat) : list (nat * nat * nat * nat) :=
  match xs with
  | a :: b :: c :: d :: rest => (a, b, c, d) :: os_nwp_take4 rest
  | _ => []
  end.

Definition os_nwp_packet_store (idxs vals : list nat) : NWB unit :=
  if Nat.eqb (os_lanes s mod 4) 0 then
    nwb_forM_ (combine idxs (os_nwp_take4 vals)) (fun p =>
      let '(ix, (v0, v1, v2, v3)) := p in
      nwb_vec_store4 1 output_ty ix v0 v1 v2 v3)
  else
    nwb_forM_ (combine idxs vals) (fun p =>
      nwb_store (snd p) nwb_f32 1 output_ty (fst p)).

Definition os_nwp_online_step (neg_inf zero one : nat) (vals : list nat) (m sum : nat)
    : NWB (nat * nat) :=
  next <- os_nwp_fold true m vals ;;
  same <- nwb_cmpf FloatOrderedLessEqual next m ;;
  decay <- os_nwp_shift_exp m next ;;
  rescale <- nwb_select nwb_f32 same one decay ;;
  part0 <- nwb_f32_bin "arith.mulf" sum rescale ;;
  terms <- nwb_mapM (fun v =>
    e <- os_nwp_shift_exp v next ;;
    low <- nwb_cmpf FloatOrderedLessEqual v neg_inf ;;
    nwb_select nwb_f32 low zero e) vals ;;
  part_n <- os_nwp_fold false part0 terms ;;
  nwb_ret (next, part_n).

Definition os_nwp_bfly (osc : option nwb_shfl_consts) (maximum : bool) (val : nat) : NWB nat :=
  match osc with
  | None => nwb_ret val
  | Some sc =>
      nwb_foldM (fun acc b =>
        peer <- nwb_shfl_bfly sc WpxF32 acc (Nat.pow 2 b) ;;
        os_nwp_combine maximum acc peer) val (seq 0 (os_rounds s))
  end.

Definition os_nwp_warps_fold (leader warp : nat) (maximum : bool) (seed val : nat) (offset : nat)
    : NWB nat :=
  if Nat.eqb (os_warps s) 1 then
    os_nwp_combine maximum seed val
  else
    nwb_if_void leader (
      coff <- nwb_const_idx (Z.of_nat offset) ;;
      slot <- nwb_idx_bin "arith.addi" warp coff ;;
      nwb_store val nwb_f32 shared_id shared_ty slot
    ) (nwb_ret tt) ;;;
    nwb_barrier ;;;
    gs <- nwb_mapM (fun r =>
      cslot <- nwb_const_idx (Z.of_nat (offset + r)) ;;
      nwb_load shared_id shared_ty nwb_f32 cslot) (seq 0 (os_warps s)) ;;
    os_nwp_fold maximum seed gs.

Definition os_nwp_result_elements (one m aux : nat) (vals idxs : list nat) : NWB unit :=
  outs <- nwb_mapM (fun v =>
    match os_tail_form plan with
    | OsQuotient _ | OsReciprocal _ _ =>
        e <- os_nwp_shift_exp v m ;;
        nwb_f32_bin "arith.mulf" e aux
    | OsLogShifted =>
        d <- nwb_f32_bin "arith.subf" v m ;;
        nwb_f32_bin "arith.subf" d aux
    | OsLogTotal _ | OsLogSumExp _ =>
        nwb_f32_bin "arith.subf" v aux
    end) vals ;;
  os_nwp_packet_store idxs outs.

Definition os_nwp_body : NWB unit :=
  let k := os_rounds s in
  let scope := if Nat.eqb k 5 then WpxFull else WpxPartial k in
  let deltas := map (fun b => Nat.pow 2 b) (seq 0 k) in
  osc <- (if Nat.eqb k 0 then nwb_ret None
          else sc <- nwb_init_shfl_consts scope deltas ;; nwb_ret (Some sc)) ;;
  c0 <- nwb_const_idx 0%Z ;;
  c1 <- nwb_const_idx 1%Z ;;
  c_width <- nwb_const_idx (Z.of_nat (os_width plan)) ;;
  c_inner <- nwb_const_idx (os_inner plan) ;;
  c_lanes <- nwb_const_idx (Z.of_nat (os_lanes s)) ;;
  c_steps <- nwb_const_idx (Z.of_nat (os_steps s)) ;;
  c_stride <- nwb_const_idx (Z.of_nat (os_columns s)) ;;
  c_warp <- nwb_const_idx 32%Z ;;
  neg_inf <- nwb_const_f32 4286578688%Z ;;
  seed <- nwb_const_f32 (if Z.eqb (os_seed plan) os_lowest then 4286578687%Z else 4286578688%Z) ;;
  zero <- nwb_const_f32 0%Z ;;
  one <- nwb_const_f32 1065353216%Z ;;
  row <- nwb_block_id ;;
  rows <- nwb_idx_bin "arith.muli" 2 c_inner ;;
  active <- nwb_cmpi ULt nwb_idx row rows ;;
  nwb_if_void active (
    thread <- nwb_thread_id ;;
    wl <- (if Nat.eqb (os_warps s) 1 then nwb_ret (c0, c0)
           else lane <- nwb_idx_bin "arith.remui" thread c_warp ;;
                warp <- nwb_idx_bin "arith.divui" thread c_warp ;;
                leader <- nwb_cmpi Eq nwb_idx lane c0 ;;
                nwb_ret (leader, warp)) ;;
    let '(leader, warp) := wl in
    rowbase <- nwb_idx_bin "arith.muli" row c_width ;;
    packet <- nwb_idx_bin "arith.muli" thread c_lanes ;;
    first <- nwb_idx_bin "arith.addi" rowbase packet ;;
    part <- (if Nat.eqb (os_steps s) 1 then
               ld <- os_nwp_packet_load first ;;
               let '(vals, idxs) := ld in
               ms <- os_nwp_online_step neg_inf zero one vals neg_inf zero ;;
               nwb_ret (fst ms, snd ms, Some (vals, idxs))
             else
               ms <- nwb_for_2 c0 c_steps c1 neg_inf zero nwb_f32 nwb_f32 (fun j cm cs =>
                 jump <- nwb_idx_bin "arith.muli" j c_stride ;;
                 base <- nwb_idx_bin "arith.addi" first jump ;;
                 ld <- os_nwp_packet_load base ;;
                 os_nwp_online_step neg_inf zero one (fst ld) cm cs) ;;
               nwb_ret (fst ms, snd ms, None)) ;;
    let '(pm, ps, saved) := part in
    max_warp <- os_nwp_bfly osc true pm ;;
    m <- os_nwp_warps_fold leader warp true seed max_warp 0 ;;
    catchup <- os_nwp_shift_exp pm m ;;
    scaled <- nwb_f32_bin "arith.mulf" ps catchup ;;
    sum_warp <- os_nwp_bfly osc false scaled ;;
    sum <- os_nwp_warps_fold leader warp false zero sum_warp (os_warps s) ;;
    aux <- (match os_tail_form plan with
            | OsQuotient _ | OsReciprocal _ _ => nwb_f32_bin "arith.divf" one sum
            | OsLogShifted => nwb_sw_unary "math.log" SoftwareFP32LogApproxV1 sum
            | OsLogSumExp _ | OsLogTotal _ =>
                ls <- nwb_sw_unary "math.log" SoftwareFP32LogApproxV1 sum ;;
                nwb_f32_bin "arith.addf" ls m
            end) ;;
    match os_tail_kind (os_tail_form plan) with
    | OsLse =>
        writer <- nwb_cmpi Eq nwb_idx thread c0 ;;
        nwb_if_void writer (nwb_store aux nwb_f32 1 output_ty row) (nwb_ret tt)
    | _ =>
        match saved with
        | Some (vals, idxs) => os_nwp_result_elements one m aux vals idxs
        | None =>
            nwb_for_void c0 c_steps c1 (fun n =>
              njump <- nwb_idx_bin "arith.muli" n c_stride ;;
              nbase <- nwb_idx_bin "arith.addi" first njump ;;
              ld <- os_nwp_packet_load nbase ;;
              os_nwp_result_elements one m aux (fst ld) (snd ld))
        end
    end
  ) (nwb_ret tt).

Definition os_nwp_program : nested_warp_program :=
  nwb_build_program (os_entry plan)
    [(0, input_ty); (1, output_ty); (2, nwb_idx)]
    (Z.of_nat (os_rows plan)) (Z.of_nat (os_block s))
    os_nwp_arena 4 os_nwp_body.

End Build.

Definition os_nwp_align_prefix (plan : os_plan) (s : os_schedule) : string :=
  if Nat.eqb (os_lanes s mod 4) 0 then
    let input_ty := nwb_mem_f32 (Z.of_nat (os_rows plan) * Z.of_nat (os_width plan))%Z in
    let output_ty := nwb_mem_f32 (Z.of_nat (os_output_words plan)) in
    let ps := [(0, input_ty); (1, output_ty); (2, nwb_idx)] in
    match native_alignment_plan 0 ps [Some 16%Z; Some 16%Z; None] with
    | Some sites => native_alignment_plan_text sites
    | None => ""
    end
  else "".

Definition os_nwp_emit (target : baseline_target) (header : string) (plan : os_plan) (s : os_schedule)
    : option string :=
  nwp_print_module 64%Z
    (baseline_vector_transport (selected_contract target))
    true [false; false; false] (os_nwp_align_prefix plan s ++ header) (os_nwp_program plan s).

Theorem os_nwp_emit_sound : forall target header plan s text,
  os_nwp_emit target header plan s = Some text ->
  nwp_checkb (os_nwp_program plan s) = true /\
  exists typed decoded,
    nwp_typing_module (os_nwp_program plan s) = Some typed /\
    decode_normalized_module Index64 typed = Some decoded /\
    normalized_module_corresponds Index64 typed decoded /\
    NoDup (normalized_macro_module_bases typed) /\
    normalized_int4_module_checkedb Index64 typed = true.
Proof.
  intros target header plan s text H.
  eapply nwp_print_module_sound; exact H.
Qed.
