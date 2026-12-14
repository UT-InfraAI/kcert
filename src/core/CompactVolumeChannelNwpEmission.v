(** * Verified [NestedWarpProgram] emission of the #49 compact volume channel finish (#1701 G1/G3/G4)

    Migrates [emit/CompactVolumeChannelGate.v] + [emit/CompactVolumeChannelGate.v]
    onto checked [nested_warp_program] IR and [emit/NestedWarpProgramPrinter.v]:
    - G1: full-warp [WpxFull] [WpxF32] butterfly shuffles (`[16; 8; 4; 2; 1]`)
      inside [scf.if %active] across 8 positions per warp (256 threads = 8 warps).
    - G3: checked [single_dynamic_smem_arena] of [16640] bytes ([4160 x f32])
      with Form (b) [kcert.dynamic_smem_bytes = 16640 : i64].
    - G4 (Review 048): typed [HardwareFP32ExpV1] (`ex2.approx.f32`) and
      [HardwareFP32DivV1] (`rcp.approx.f32`) through [NormalizedPrinter.v], and
      warp-uniform typed [scf.if] memref selection over [%v0..%v7] instead of
      raw [inttoptr]/[llvm.load]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingConversions
  RuntimeTypes NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
  WarpProgram DynamicSmem NestedWarpProgram.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.cache Require Import ReadonlyCacheChecks.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource.
From Kcert.Analyses.warpexchange Require Import NestedWarpBuilder.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter NestedWarpProgramPrinter
  CompactVolumeChannelGate.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition vcc_nwp_phase_ty : normalized_type := nwb_mem_f32 16777216%Z.
Definition vcc_nwp_bias_ty : normalized_type := nwb_mem_f32 64%Z.
Definition vcc_nwp_words_ty : normalized_type := nwb_mem_f32 134217728%Z.
Definition vcc_nwp_tile_ty : normalized_type := nwb_smem_f32 4160%Z.
Definition vcc_nwp_tile_id : nat := 11.
Definition vcc_nwp_first_id : nat := 12.

Definition vcc_nwp_arena : dynamic_smem_arena :=
  single_dynamic_smem_arena vcc_nwp_tile_id Store32 (Some Binary32) 4160%Z.

Definition vcc_nwp_params : list (nat * normalized_type) :=
  map (fun p => (p, vcc_nwp_phase_ty)) (seq 0 8) ++
  [(8, vcc_nwp_bias_ty); (9, vcc_nwp_words_ty); (10, nwb_idx)].

Definition vcc_nwp_deltas : list nat := [16; 8; 4; 2; 1].

Definition vcc_nwp_max (a b : nat) : NWB nat :=
  gt <- nwb_cmpf FloatOrderedGreater b a ;;
  nwb_select nwb_f32 gt b a.

Definition vcc_nwp_xor_combine (sc : nwb_shfl_consts) (init : nat)
    (combine : nat -> nat -> NWB nat) : NWB nat :=
  nwb_foldM (fun acc d =>
    peer <- nwb_shfl_bfly sc WpxF32 acc d ;;
    combine acc peer) init vcc_nwp_deltas.

Definition vcc_nwp_neg (sign_mask x : nat) : NWB nat :=
  xb <- nwb_cast "arith.bitcast" nwb_f32 nwb_i32 x ;;
  nb <- nwb_i32_bin "arith.xori" xb sign_mask ;;
  nwb_cast "arith.bitcast" nwb_i32 nwb_f32 nb.

Definition vcc_nwp_load_pair (phase : nat) (ix0 ix1 : nat) : NWB (nat * nat) :=
  a0 <- nwb_load phase vcc_nwp_phase_ty nwb_f32 ix0 ;;
  a1 <- nwb_load phase vcc_nwp_phase_ty nwb_f32 ix1 ;;
  nwb_ret (a0, a1).

Definition vcc_nwp_load_phase (pd ph pw ix0 ix1 : nat) : NWB (nat * nat) :=
  nwb_if_val2 pd nwb_f32 nwb_f32
    (nwb_if_val2 ph nwb_f32 nwb_f32
      (nwb_if_val2 pw nwb_f32 nwb_f32 (vcc_nwp_load_pair 7 ix0 ix1) (vcc_nwp_load_pair 6 ix0 ix1))
      (nwb_if_val2 pw nwb_f32 nwb_f32 (vcc_nwp_load_pair 5 ix0 ix1) (vcc_nwp_load_pair 4 ix0 ix1)))
    (nwb_if_val2 ph nwb_f32 nwb_f32
      (nwb_if_val2 pw nwb_f32 nwb_f32 (vcc_nwp_load_pair 3 ix0 ix1) (vcc_nwp_load_pair 2 ix0 ix1))
      (nwb_if_val2 pw nwb_f32 nwb_f32 (vcc_nwp_load_pair 1 ix0 ix1) (vcc_nwp_load_pair 0 ix0 ix1))).

Definition vcc_nwp_activate (one sign_mask c65 x inverse channel row : nat) : NWB unit :=
  q <- nwb_f32_bin "arith.mulf" x inverse ;;
  nq <- vcc_nwp_neg sign_mask q ;;
  ex <- nwb_hw_exp nq ;;
  denom <- nwb_f32_bin "arith.addf" one ex ;;
  word <- nwb_hw_div one denom ;;
  ch <- nwb_i32_bin "arith.muli" channel c65 ;;
  s32 <- nwb_i32_bin "arith.addi" ch row ;;
  slot <- nwb_cast "arith.index_castui" nwb_i32 nwb_idx s32 ;;
  nwb_store word nwb_f32 vcc_nwp_tile_id vcc_nwp_tile_ty slot.

Definition vcc_nwp_compute (sc : nwb_shfl_consts)
    (c1 c5 c6 c10 c12 c31 c63 c65 one sign_mask : nat)
    (pd ph pw start warp lane lane_high batch_phase bias0 bias1 : nat)
    (position : nat) : NWB unit :=
  c_pos <- nwb_const_i32 (Z.of_nat (8 * position)) ;;
  row <- nwb_i32_bin "arith.addi" warp c_pos ;;
  pixel <- nwb_i32_bin "arith.addi" start row ;;
  dw <- nwb_i32_bin "arith.shrui" pixel c12 ;;
  hh <- nwb_i32_bin "arith.shrui" pixel c6 ;;
  d <- nwb_i32_bin "arith.andi" dw c31 ;;
  h <- nwb_i32_bin "arith.andi" hh c63 ;;
  w <- nwb_i32_bin "arith.andi" pixel c63 ;;
  half_d <- nwb_i32_bin "arith.shrui" d c1 ;;
  half_h <- nwb_i32_bin "arith.shrui" h c1 ;;
  half_w <- nwb_i32_bin "arith.shrui" w c1 ;;
  inside_d <- nwb_i32_bin "arith.shli" half_d c10 ;;
  inside_h <- nwb_i32_bin "arith.shli" half_h c5 ;;
  inside_dh <- nwb_i32_bin "arith.ori" inside_d inside_h ;;
  inside_dhw <- nwb_i32_bin "arith.ori" inside_dh half_w ;;
  phase_pos <- nwb_i32_bin "arith.ori" batch_phase inside_dhw ;;
  phase_word <- nwb_i32_bin "arith.shli" phase_pos c6 ;;
  at0 <- nwb_i32_bin "arith.addi" phase_word lane ;;
  at1 <- nwb_i32_bin "arith.addi" phase_word lane_high ;;
  ix0 <- nwb_cast "arith.index_castui" nwb_i32 nwb_idx at0 ;;
  ix1 <- nwb_cast "arith.index_castui" nwb_i32 nwb_idx at1 ;;
  ab <- vcc_nwp_load_phase pd ph pw ix0 ix1 ;;
  x0 <- nwb_f32_bin "arith.addf" (fst ab) bias0 ;;
  x1 <- nwb_f32_bin "arith.addf" (snd ab) bias1 ;;
  pairmax <- vcc_nwp_max x0 x1 ;;
  maxword <- vcc_nwp_xor_combine sc pairmax vcc_nwp_max ;;
  s0 <- nwb_f32_bin "arith.subf" x0 maxword ;;
  s1 <- nwb_f32_bin "arith.subf" x1 maxword ;;
  e0 <- nwb_hw_exp s0 ;;
  e1 <- nwb_hw_exp s1 ;;
  pairsum <- nwb_f32_bin "arith.addf" e0 e1 ;;
  sumword <- vcc_nwp_xor_combine sc pairsum (nwb_f32_bin "arith.addf") ;;
  inverse <- nwb_hw_div one sumword ;;
  vcc_nwp_activate one sign_mask c65 e0 inverse lane row ;;;
  vcc_nwp_activate one sign_mask c65 e1 inverse lane_high row.

Definition vcc_nwp_write (c17 c65 warp lane batch_output : nat) (iteration segment : nat) : NWB unit :=
  c_it <- nwb_const_i32 (Z.of_nat (8 * iteration)) ;;
  c_seg <- nwb_const_i32 (Z.of_nat (32 * segment)) ;;
  ch <- nwb_i32_bin "arith.addi" warp c_it ;;
  pos <- nwb_i32_bin "arith.addi" lane c_seg ;;
  ch_tile <- nwb_i32_bin "arith.muli" ch c65 ;;
  off_tile <- nwb_i32_bin "arith.addi" ch_tile pos ;;
  tile_ix <- nwb_cast "arith.index_castui" nwb_i32 nwb_idx off_tile ;;
  val <- nwb_load vcc_nwp_tile_id vcc_nwp_tile_ty nwb_f32 tile_ix ;;
  ch_out <- nwb_i32_bin "arith.shli" ch c17 ;;
  pos_out <- nwb_i32_bin "arith.addi" batch_output pos ;;
  off_out <- nwb_i32_bin "arith.addi" ch_out pos_out ;;
  out_ix <- nwb_cast "arith.index_castui" nwb_i32 nwb_idx off_out ;;
  nwb_store val nwb_f32 9 vcc_nwp_words_ty out_ix.

Definition vcc_nwp_body : NWB unit :=
  sc <- nwb_init_shfl_consts WpxFull vcc_nwp_deltas ;;
  c0 <- nwb_const_i32 0%Z ;;
  c1 <- nwb_const_i32 1%Z ;;
  c5 <- nwb_const_i32 5%Z ;;
  c6 <- nwb_const_i32 6%Z ;;
  c10 <- nwb_const_i32 10%Z ;;
  c12 <- nwb_const_i32 12%Z ;;
  c14 <- nwb_const_i32 14%Z ;;
  c17 <- nwb_const_i32 17%Z ;;
  c23 <- nwb_const_i32 23%Z ;;
  c31 <- nwb_const_i32 31%Z ;;
  c32 <- nwb_const_i32 32%Z ;;
  c63 <- nwb_const_i32 63%Z ;;
  c65 <- nwb_const_i32 65%Z ;;
  c131071 <- nwb_const_i32 131071%Z ;;
  one <- nwb_const_f32 1065353216%Z ;;
  sign_mask <- nwb_const_i32 (-2147483648)%Z ;;
  block_ix <- nwb_block_id ;;
  thread_ix <- nwb_thread_id ;;
  block <- nwb_cast "arith.index_castui" nwb_idx nwb_i32 block_ix ;;
  thread <- nwb_cast "arith.index_castui" nwb_idx nwb_i32 thread_ix ;;
  lane <- nwb_i32_bin "arith.andi" thread c31 ;;
  warp <- nwb_i32_bin "arith.shrui" thread c5 ;;
  lane_high <- nwb_i32_bin "arith.addi" lane c32 ;;
  start <- nwb_i32_bin "arith.shli" block c6 ;;
  batch <- nwb_i32_bin "arith.shrui" start c17 ;;
  batch_ix <- nwb_cast "arith.index_castui" nwb_i32 nwb_idx batch ;;
  active <- nwb_cmpi ULt nwb_idx batch_ix 10 ;;
  nwb_if_void active (
    pd_sh <- nwb_i32_bin "arith.shrui" start c12 ;;
    pd_bit <- nwb_i32_bin "arith.andi" pd_sh c1 ;;
    pd <- nwb_cmpi Ne nwb_i32 pd_bit c0 ;;
    ph_sh <- nwb_i32_bin "arith.shrui" start c6 ;;
    ph_bit <- nwb_i32_bin "arith.andi" ph_sh c1 ;;
    ph <- nwb_cmpi Ne nwb_i32 ph_bit c0 ;;
    pw_bit <- nwb_i32_bin "arith.andi" warp c1 ;;
    pw <- nwb_cmpi Ne nwb_i32 pw_bit c0 ;;
    batch_phase <- nwb_i32_bin "arith.shli" batch c14 ;;
    bix0 <- nwb_cast "arith.index_castui" nwb_i32 nwb_idx lane ;;
    bix1 <- nwb_cast "arith.index_castui" nwb_i32 nwb_idx lane_high ;;
    bias0 <- nwb_load 8 vcc_nwp_bias_ty nwb_f32 bix0 ;;
    bias1 <- nwb_load 8 vcc_nwp_bias_ty nwb_f32 bix1 ;;
    nwb_forM_ (seq 0 8) (vcc_nwp_compute sc c1 c5 c6 c10 c12 c31 c63 c65 one sign_mask
      pd ph pw start warp lane lane_high batch_phase bias0 bias1) ;;;
    nwb_barrier ;;;
    out_pos <- nwb_i32_bin "arith.andi" start c131071 ;;
    out_vol <- nwb_i32_bin "arith.shli" batch c23 ;;
    batch_out <- nwb_i32_bin "arith.addi" out_pos out_vol ;;
    nwb_forM_ (seq 0 8) (fun it =>
      vcc_nwp_write c17 c65 warp lane batch_out it 0 ;;;
      vcc_nwp_write c17 c65 warp lane batch_out it 1)
  ) (nwb_ret tt).

Definition vcc_nwp_program (symbol : string) : nested_warp_program :=
  nwb_build_program symbol vcc_nwp_params 32768%Z 256%Z vcc_nwp_arena vcc_nwp_first_id vcc_nwp_body.

Definition vcc_nwp_flags (include_noalias : bool) : list bool :=
  app (repeat false 9) [include_noalias; false].

Definition vcc_single_function (source : normalized_module) : option normalized_function :=
  match module_items source with
  | [GpuModuleItem gpu] => match gpu_module_functions gpu with [f] => Some f | _ => None end
  | _ => None
  end.

Definition vcc_nwp_emit_separate_module (bits : Z) (width : index_width) (include_noalias : bool)
    parameters (schema : input_contract_schema) (source : normalized_module)
    : option string :=
  if cache_module_contract_checkedb schema source &&
     normalized_distinct_naturalsb (normalized_macro_module_bases source) &&
     normalized_int4_module_checkedb Index64 source then
    match vcc_single_function source,
          contract_native_bound_plan width parameters schema source with
    | Some function, Some sites =>
        let flags := native_noalias_mask (map snd parameters) schema in
        if vcc_source_gateb bits flags sites function then
          nwp_print_module 64%Z None true (vcc_nwp_flags include_noalias) ""
            (vcc_nwp_program (function_symbol function))
        else None
    | _, _ => None
    end
  else None.

Theorem vcc_nwp_emit_separate_sound : forall bits width include_noalias parameters schema source text,
  vcc_nwp_emit_separate_module bits width include_noalias parameters schema source = Some text ->
  exists function sites,
    vcc_single_function source = Some function /\
    contract_native_bound_plan width parameters schema source = Some sites /\
    vcc_source_gateb bits (native_noalias_mask (map snd parameters) schema) sites function = true /\
    nwp_checkb (vcc_nwp_program (function_symbol function)) = true /\
    exists typed decoded,
      nwp_typing_module (vcc_nwp_program (function_symbol function)) = Some typed /\
      decode_normalized_module Index64 typed = Some decoded /\
      normalized_module_corresponds Index64 typed decoded /\
      NoDup (normalized_macro_module_bases typed) /\
      normalized_int4_module_checkedb Index64 typed = true.
Proof.
  intros bits width include_noalias parameters schema source text H.
  unfold vcc_nwp_emit_separate_module in H.
  destruct (cache_module_contract_checkedb schema source &&
            normalized_distinct_naturalsb (normalized_macro_module_bases source) &&
            normalized_int4_module_checkedb Index64 source); [|discriminate].
  destruct (vcc_single_function source) as [function|] eqn:Efn; [|discriminate].
  destruct (contract_native_bound_plan width parameters schema source) as [sites|] eqn:Esites; [|discriminate].
  destruct (vcc_source_gateb bits (native_noalias_mask (map snd parameters) schema) sites function) eqn:Egate; [|discriminate].
  destruct (nwp_print_module_sound _ _ _ _ _ _ _ H) as [Hchk Hty]; clear H.
  exists function, sites; split; [reflexivity | split; [reflexivity | split; [exact Egate | split; [exact Hchk | exact Hty]]]].
Qed.
