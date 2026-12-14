(** * Decoded StructuredIR form of the synchronous double-buffered ordered FP32
    tiled GEMM candidate (KCert #1649 Phase 1).

    Mirrors [OtsNormalized] instruction by instruction and proves that
    [decode_normalized_function Index64 (ots_candidate_function plan)] succeeds
    and produces [ots_structured_body plan] with workgroup attributions
    [[ots_as_declaration t; ots_bs_declaration (ots_btr plan) t]]. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith NArith.NArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingMode FloatingCompute FloatingConversions FloatingOps
  RuntimeBinding RuntimeTypes StructuredIR StaticTypes StaticOperations StaticStructured
  NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Barrier Launch.
From Kcert.Spec.machine Require Import ByteEncoding Memref RankedLayout TypedStorage LaunchContext
  StaticAttributions OrderedTileGemm OrderedTileConv.
From Kcert.Analyses Require Import base.ContractArguments.
From Kcert.Analyses.phases Require Import ScalarSteps.
From Kcert.Analyses.staged Require Import SyncDoubleBuffer.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.ordered_tile_sync Require Import OtsEpGraph OtsNormalized OtsLayout.
Import ListNotations.
Open Scope list_scope.
Open Scope Z_scope.

(** ** Convenience projections on [decoded_function] *)
Definition decoded_function_body (d : decoded_function) : structured_region :=
  decoded_body (decoded_function_region d).

Definition decoded_function_workgroup (d : decoded_function) : list static_attribution :=
  decoded_function_attributions d.

(** ** Static workgroup attributions *)
Definition ots_as_declaration (t : gt_tile) : static_attribution :=
  {| attribution_identity := id_as;
     attribution_kind_id := WorkgroupAttribution;
     attribution_element := Store32;
     attribution_format := Some Binary32;
     attribution_offset := 0;
     attribution_extents := [Z.of_nat (gt_a_scratch t)];
     attribution_strides := [1] |}.

Definition ots_bs_declaration (bt : bool) (t : gt_tile) : static_attribution :=
  {| attribution_identity := id_bs;
     attribution_kind_id := WorkgroupAttribution;
     attribution_element := Store32;
     attribution_format := Some Binary32;
     attribution_offset := 0;
     attribution_extents := [Z.of_nat (ots_b_scratch bt t)];
     attribution_strides := [1] |}.

(** ** Caller signature
    The caller parameters of the candidate, in source order, as
    [decode_normalized_function] reports them ([decoded_function_parameters])
    and as invocation attaches the caller's arguments. *)
Definition ots_signature (plan : ots_plan) : list (nat * runtime_type) :=
  match ots_conv plan with
  | Some _ =>
    match ots_ep_on plan with
    | Some _ =>
  [ (id_a, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_b_extent plan)));
    (id_b, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_a_extent plan)));
    (id_d, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_d_extent plan)));
    (id_c_ep, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_c_extent plan)));
    (id_rows_ep, ScalarType Index) ]
    | None =>
  [ (id_a, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_b_extent plan)));
    (id_b, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_a_extent plan)));
    (id_c, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_c_extent plan)));
    (id_rows, ScalarType Index) ]
    end
  | None =>
  if ots_wide plan then
  [ (id_a, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_a_extent plan)));
    (id_b, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_b_extent plan)));
    (id_c, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_c_extent plan)));
    (id_rows, ScalarType Index);
    (id_spare, ScalarType Index);
    (5%nat, ScalarType Index) ]
  else
  [ (id_a, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_a_extent plan)));
    (id_b, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_b_extent plan)));
    (id_c, FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_c_extent plan)));
    (id_rows, ScalarType Index);
    (4%nat, ScalarType Index) ]
  end.

(** The caller's argument values in the plan's layout: the three views (and
    the view [vd] of an epilogue), the row count, (in the wide layout) the unread index [spare], and the
    reduction count. *)
Definition ots_values (plan : ots_plan) (va vb vc vd : memref_descriptor) (rows kact : nat) (spare : Z) : list runtime_binding :=
  match ots_conv plan with
  | Some _ =>
    match ots_ep_on plan with
    | Some _ =>
  [ FloatingMemrefBinding Binary32 vb; FloatingMemrefBinding Binary32 va; FloatingMemrefBinding Binary32 vd;
    FloatingMemrefBinding Binary32 vc; ScalarBinding (Bits Index (Z.of_nat rows)) ]
    | None =>
  [ FloatingMemrefBinding Binary32 vb; FloatingMemrefBinding Binary32 va; FloatingMemrefBinding Binary32 vc;
    ScalarBinding (Bits Index (Z.of_nat rows)) ]
    end
  | None =>
  if ots_wide plan then
  [ FloatingMemrefBinding Binary32 va; FloatingMemrefBinding Binary32 vb; FloatingMemrefBinding Binary32 vc;
    ScalarBinding (Bits Index (Z.of_nat rows)); ScalarBinding (Bits Index spare);
    ScalarBinding (Bits Index (Z.of_nat kact)) ]
  else
  [ FloatingMemrefBinding Binary32 va; FloatingMemrefBinding Binary32 vb; FloatingMemrefBinding Binary32 vc;
    ScalarBinding (Bits Index (Z.of_nat rows)); ScalarBinding (Bits Index (Z.of_nat kact)) ]
  end.

(** ** StructuredIR builder helpers *)
Definition ots_f32_rt : runtime_type := FloatingType Binary32.
Definition ots_ix_rt : runtime_type := ScalarType Index.
Definition ots_i1_rt : runtime_type := ScalarType (Integer W1).

Definition ots_s_block (instructions : list structured_instruction) (ending : structured_region) : structured_region :=
  fold_right RegionDo ending instructions.

Definition ots_s_const_idx (id : nat) (v : Z) : structured_instruction :=
  ScalarInstruction id (index_constant v) [].

Definition ots_s_const_f32 (id : nat) (bits : Z) : structured_instruction :=
  FloatingInstruction id (FloatConstant Binary32 bits) [].

Definition ots_s_binop (id : nat) (op : binary_opcode) (l r : nat) : structured_instruction :=
  ScalarInstruction id (index_binary op) [l; r].

Definition ots_s_andi (id l r : nat) : structured_instruction :=
  ScalarInstruction id flag_both [l; r].

Definition ots_s_cmpi (id : nat) (pred : integer_predicate) (l r : nat) : structured_instruction :=
  ScalarInstruction id
    {| scalar_instruction := Compare pred;
       scalar_operands := [Index; Index];
       scalar_result := Integer W1;
       scalar_properties := [] |}
    [l; r].

Definition ots_s_select_idx (id c y n : nat) : structured_instruction :=
  ScalarInstruction id index_select [c; y; n].

Definition ots_s_minui (id_cmp id_res l r : nat) : list structured_instruction :=
  [ ots_s_cmpi id_cmp ULt l r;
    ots_s_select_idx id_res id_cmp l r ].

Definition ots_s_query (id : nat) (kind : gpu_identity_kind) : structured_instruction :=
  GpuIdentityInstruction id
    {| identity_kind := kind;
       identity_axis := AxisX;
       identity_result := Index;
       identity_operands := [];
       identity_properties := [] |}
    [].

Definition ots_s_barrier (site : N) : structured_instruction :=
  BarrierInstruction
    {| barrier_site := site;
       barrier_operand_types := [];
       barrier_result_types := [];
       barrier_properties := [] |}
    [].

Definition ots_s_arith_step (arith : gt_arithmetic) (id_mul id_acc a b acc_in : nat) : list structured_instruction :=
  match arith with
  | GtFma => [FloatingInstruction id_acc (FloatFMA Binary32 NearestEven) [a; b; acc_in]]
  | GtMulAdd =>
      [ FloatingInstruction id_mul (FloatBinary Binary32 NearestEven ComputeMultiply) [a; b];
        FloatingInstruction id_acc (FloatBinary Binary32 NearestEven ComputeAdd) [acc_in; id_mul] ]
  | _ => []
  end.

(** ** StructuredIR body mirroring [OtsNormalized] *)
Section Structured.
Variable plan : ots_plan.
Let s := ots_shape plan.
Let t := ots_tile plan.
Let BM := gt_bm t.
Let BN := gt_bn t.
Let BK := gt_bk t.
Let WM := gt_wm t.
Let WN := gt_wn t.
Let LM := gt_lm t.
Let LN := gt_ln t.
Let TM := gt_tm t.
Let TN := gt_tn t.
Let M := gt_rows_cap s.
Let N := gt_columns s.
Let P := gt_pitch s.
Let AP := gt_a_pitch t.
Let AKW := gt_akw t.
Let APR := gt_a_rows_per_pass t.
Let BW := gt_b_width t.
Let BQ := gt_b_rows_per_pass t.
Let ACOUNT := gt_a_count t.
Let NL := ots_nl t.
Let NA := ots_na t.
Let BT := ots_btr plan.
Let BP := ots_bp BT t.
Let Q := gt_b_pitch (gt_operands s).

(** The reduction count: a copy of the caller's, or the constant of a convolution. *)
Definition ots_s_count_setup : structured_instruction :=
  match ots_conv plan with
  | None => ots_s_binop id_count Add (ots_count_param plan) id_zero
  | Some cs => ots_s_const_idx id_count (tc_fast_z (oc_terms cs))
  end.

(** The first staged row of [A]. A convolution tile lies inside one batch, so
    its weight rows start at [rowb mod OC] ([oc_tile_weight_row]); the rest is
    the batch base of the input and the constants of the address code. *)
Definition ots_s_row_setup : list structured_instruction :=
  match ots_conv plan with
  | None =>
    match gt_batch_rows (gt_operands s) with
    | O => [ ots_s_binop id_arow Add id_rowb id_ar ]
    | S _ =>
      [ ots_s_const_idx id_c_rb (tc_fast_z (gt_batch_rows (gt_operands s)));
        ots_s_const_idx id_c_sb (tc_fast_z (gt_batch_stride (gt_operands s)));
        ots_s_binop id_bbq DivU id_rowb id_c_rb;
        ots_s_binop id_bbat Mul id_bbq id_c_sb;
        ots_s_binop id_arow Add id_rowb id_ar ]
    end
  | Some cs =>
    [ ots_s_const_idx id_c_oc (tc_fast_z (oc_out_channels cs));
      ots_s_const_idx id_c_cxb (tc_fast_z (oc_in_channels cs * oc_plane cs));
      ots_s_const_idx id_c_ow (tc_fast_z (oc_out_w cs));
      ots_s_const_idx id_c_dw (tc_fast_z (oc_width cs - oc_out_w cs));
      ots_s_const_idx id_c_owh (tc_fast_z (oc_out_w cs * oc_out_h cs));
      ots_s_const_idx id_c_dh (tc_fast_z (oc_height cs * oc_width cs - oc_out_h cs * oc_width cs));
      ots_s_const_idx id_c_kw (tc_fast_z (oc_kernel_w cs));
      ots_s_const_idx id_c_kdw (tc_fast_z (oc_width cs - oc_kernel_w cs));
      ots_s_const_idx id_c_kwh (tc_fast_z (oc_kernel_w cs * oc_kernel_h cs));
      ots_s_const_idx id_c_kdh (tc_fast_z (oc_height cs * oc_width cs - oc_kernel_h cs * oc_width cs));
      ots_s_const_idx id_c_taps (tc_fast_z (oc_taps cs));
      ots_s_const_idx id_c_kdd (tc_fast_z (oc_plane cs - oc_kernel_d cs * (oc_height cs * oc_width cs)));
      ots_s_binop id_wrow RemU id_rowb id_c_oc;
      ots_s_binop id_batch DivU id_rowb id_c_oc;
      ots_s_binop id_cxb Mul id_batch id_c_cxb;
      ots_s_binop id_arow Add id_wrow id_ar ]
  end.

(** The split of the thread over [B], the transposed constants, and the column setup ([ots_b_split_rem] etc.). *)
Definition ots_s_b_split_rem : structured_instruction :=
  if BT then ots_s_binop id_bk RemU id_tid id_c_akw else ots_s_binop id_bn RemU id_tid id_c_bw.
Definition ots_s_b_split_div : structured_instruction :=
  if BT then ots_s_binop id_bn DivU id_tid id_c_akw else ots_s_binop id_bk DivU id_tid id_c_bw.
Definition ots_s_bt_consts : list structured_instruction :=
  if BT then [ ots_s_const_idx id_c_q (tc_fast_z Q); ots_s_const_idx id_c_bp (Z.of_nat BP) ] else [].
Definition ots_s_b_column_setup : list structured_instruction :=
  if BT then [ ots_s_binop id_bcol Add id_colb id_bn; ots_s_binop id_bkn_off Mul id_bcol id_c_q ]
  else [ ots_s_binop id_bkn_off Mul id_bk id_c_n; ots_s_binop id_bcol Add id_colb id_bn ].

(** The first staged word of [B], with the batch base of a batched GEMM. *)
Definition ots_s_bidx_setup : list structured_instruction :=
  match ots_conv plan with
  | None =>
    match gt_batch_rows (gt_operands s) with
    | O => [ ots_s_binop id_bidx Add id_bkn_off (ots_b_inner_id plan) ]
    | S _ => [ ots_s_binop id_bin Add id_bkn_off (ots_b_inner_id plan); ots_s_binop id_bidx Add id_bbat id_bin ]
    end
  | Some _ => [ ots_s_binop id_bidx Add id_bkn_off id_bcol ]
  end.

(** The address [(b + 1)] of a staged word of [B]. GEMM: the linear index,
    before the guard. Convolution: after the guard, from the term [(b + 3)] and
    the column [bcol + coff] ([oc_input_index_split]). *)
Definition ots_s_b_linear (b base : nat) (goff : Z) : list structured_instruction :=
  match ots_conv plan with
  | None => [ ots_s_const_idx b goff; ots_s_binop (b + 1)%nat Add base b ]
  | Some _ => []
  end.
Definition ots_s_b_term (b : nat) (koff : Z) : list structured_instruction :=
  match ots_conv plan with
  | None => []
  | Some _ => [ ots_s_const_idx (b + 2)%nat koff; ots_s_binop (b + 3)%nat Add id_m_next_bk (b + 2)%nat ]
  end.
Definition ots_s_b_gather (b : nat) (coff : Z) : list structured_instruction :=
  match ots_conv plan with
  | None => []
  | Some _ =>
    [ ots_s_const_idx (b + 9)%nat coff;
      ots_s_binop (b + 10)%nat Add id_bcol (b + 9)%nat;
      ots_s_binop (b + 11)%nat DivU (b + 10)%nat id_c_ow;
      ots_s_binop (b + 12)%nat Mul (b + 11)%nat id_c_dw;
      ots_s_binop (b + 13)%nat DivU (b + 10)%nat id_c_owh;
      ots_s_binop (b + 14)%nat Mul (b + 13)%nat id_c_dh;
      ots_s_binop (b + 15)%nat Add (b + 10)%nat (b + 12)%nat;
      ots_s_binop (b + 16)%nat Add (b + 15)%nat (b + 14)%nat;
      ots_s_binop (b + 17)%nat Add id_cxb (b + 16)%nat;
      ots_s_binop (b + 18)%nat DivU (b + 3)%nat id_c_kw;
      ots_s_binop (b + 19)%nat Mul (b + 18)%nat id_c_kdw;
      ots_s_binop (b + 20)%nat DivU (b + 3)%nat id_c_kwh;
      ots_s_binop (b + 21)%nat Mul (b + 20)%nat id_c_kdh;
      ots_s_binop (b + 22)%nat DivU (b + 3)%nat id_c_taps;
      ots_s_binop (b + 23)%nat Mul (b + 22)%nat id_c_kdd;
      ots_s_binop (b + 24)%nat Add (b + 3)%nat (b + 19)%nat;
      ots_s_binop (b + 25)%nat Add (b + 24)%nat (b + 21)%nat;
      ots_s_binop (b + 26)%nat Add (b + 25)%nat (b + 23)%nat;
      ots_s_binop (b + 1)%nat Add (b + 17)%nat (b + 26)%nat ]
  end.

(** The whole address code around the term and guard code [middle]. *)
Definition ots_s_b_address (b base : nat) (goff : Z) (middle : list structured_instruction) (coff : Z) : list structured_instruction :=
  ots_s_b_linear b base goff ++ middle ++ ots_s_b_gather b coff.

Definition ots_s_setup : list structured_instruction :=
  [ ots_s_const_idx id_zero 0;
    ots_s_count_setup;
    ots_s_const_idx id_one 1;
    ots_s_const_idx id_two 2;
    ots_s_const_f32 id_fz 0;
    ots_s_const_idx id_c32 32;
    ots_s_const_idx id_c4 4;
    ots_s_const_idx id_c_tiles_n (tc_fast_z (gt_tiles_n s t));
    ots_s_const_idx id_c_bm (Z.of_nat BM);
    ots_s_const_idx id_c_bn (Z.of_nat BN);
    ots_s_const_idx id_c_bk (Z.of_nat BK);
    ots_s_const_idx id_c_m_sub_bm (tc_fast_z (M - BM));
    ots_s_const_idx id_c_n_sub_bn (tc_fast_z (N - BN));
    ots_s_const_idx id_c_warps_n (Z.of_nat (gt_warps_n t));
    ots_s_const_idx id_c_wm (Z.of_nat WM);
    ots_s_const_idx id_c_wn (Z.of_nat WN);
    ots_s_const_idx id_c_ln (Z.of_nat LN);
    ots_s_const_idx id_c_akw (Z.of_nat AKW);
    ots_s_const_idx id_c_bw (Z.of_nat BW);
    ots_s_const_idx id_c_p (tc_fast_z P);
    ots_s_const_idx id_c_n (tc_fast_z N);
    ots_s_const_idx id_c_ap (Z.of_nat AP);
    ots_s_const_idx id_c_bkap (Z.of_nat (BK * AP));
    ots_s_const_idx id_c_bkbn (Z.of_nat (BK * BP));
    ots_s_const_idx id_c_bkn (tc_fast_z (ots_kstep BT t N)) ] ++
  ots_s_bt_consts ++
  [ ots_s_query id_tid GpuThreadId;
    ots_s_query id_tile GpuBlockId;
    ots_s_binop id_trow DivU id_tile id_c_tiles_n;
    ots_s_binop id_tcol RemU id_tile id_c_tiles_n;
    ots_s_binop id_row0 Mul id_trow id_c_bm;
    ots_s_binop id_col0 Mul id_tcol id_c_bn ] ++
  ots_s_minui id_rowb_cmp id_rowb id_row0 id_c_m_sub_bm ++
  ots_s_minui id_colb_cmp id_colb id_col0 id_c_n_sub_bn ++
  [ ots_s_binop id_warp DivU id_tid id_c32;
    ots_s_binop id_lane RemU id_tid id_c32;
    ots_s_binop id_wq DivU id_warp id_c_warps_n;
    ots_s_binop id_wr RemU id_warp id_c_warps_n;
    ots_s_binop id_wm Mul id_wq id_c_wm;
    ots_s_binop id_wn Mul id_wr id_c_wn;
    ots_s_binop id_lm DivU id_lane id_c_ln;
    ots_s_binop id_ln RemU id_lane id_c_ln;
    ots_s_binop id_ak RemU id_tid id_c_akw;
    ots_s_binop id_ar DivU id_tid id_c_akw;
    ots_s_b_split_rem; ots_s_b_split_div ] ++
  ots_s_row_setup ++
  [ ots_s_binop id_arowp Mul id_arow id_c_p;
    ots_s_binop id_aidx Add id_arowp id_ak ] ++
  ots_s_b_column_setup ++
  ots_s_bidx_setup ++
  [ ots_s_binop id_asak Mul id_ak id_c_ap;
    ots_s_binop id_as0 Add id_asak id_ar;
    ots_s_binop id_bsbk Mul id_bk (ots_id_bp plan);
    ots_s_binop id_bs0 Add id_bsbk id_bn;
    ots_s_binop id_lm4 Mul id_lm id_c4;
    ots_s_binop id_fa0 Add id_wm id_lm4;
    ots_s_binop id_ln4 Mul id_ln id_c4;
    ots_s_binop id_fb0 Add id_wn id_ln4;
    ots_s_binop id_full DivU id_count id_c_bk;
    ots_s_binop id_rem RemU id_count id_c_bk;
    ots_s_cmpi id_nm_cmp UGe id_full id_two;
    ots_s_binop id_nm_sub Sub id_full id_two;
    ots_s_select_idx id_nm id_nm_cmp id_nm_sub id_zero ].

Definition ots_s_pro0_item (q : nat) : list structured_instruction :=
  let b := id_pro0_base q in
  if Nat.ltb q ACOUNT then
    let goff := tc_fast_z (ots_a_row t q * APR * P + ots_a_group t q * AKW) in
    let koff := Z.of_nat (ots_a_group t q * AKW) in
    let soff := Z.of_nat (ots_a_row t q * APR + ots_a_group t q * AKW * AP) in
    [ ots_s_const_idx b goff;
      ots_s_binop (b + 1)%nat Add id_aidx b;
      ots_s_const_idx (b + 2)%nat koff;
      ots_s_binop (b + 3)%nat Add id_ak (b + 2)%nat;
      ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
      IfInstruction (b + 4)%nat [(b + 5)%nat] [ots_f32_rt]
        (RegionDo (LoadInstruction (b + 6)%nat (ots_view_a plan) [(b + 1)%nat]) (RegionEnd YieldExit [(b + 6)%nat]))
        (RegionEnd YieldExit [id_fz]);
      ots_s_const_idx (b + 7)%nat soff;
      ots_s_binop (b + 8)%nat Add id_as0 (b + 7)%nat;
      StoreInstruction id_as (b + 5)%nat [(b + 8)%nat] ]
  else
    let j := (q - ACOUNT)%nat in
    let goff := tc_fast_z (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) in
    let koff := Z.of_nat (ots_b_koff BT t j) in
    let soff := Z.of_nat (ots_b_koff BT t j * BP + ots_b_coff BT t j) in
    ots_s_b_address b id_bidx goff
    [ ots_s_const_idx (b + 2)%nat koff;
      ots_s_binop (b + 3)%nat Add id_bk (b + 2)%nat;
      ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count ]
    (Z.of_nat (ots_b_coff BT t j)) ++
    [ IfInstruction (b + 4)%nat [(b + 5)%nat] [ots_f32_rt]
        (RegionDo (LoadInstruction (b + 6)%nat (ots_view_b plan) [(b + 1)%nat]) (RegionEnd YieldExit [(b + 6)%nat]))
        (RegionEnd YieldExit [id_fz]);
      ots_s_const_idx (b + 7)%nat soff;
      ots_s_binop (b + 8)%nat Add id_bs0 (b + 7)%nat;
      StoreInstruction id_bs (b + 5)%nat [(b + 8)%nat] ].

Definition ots_s_pro1_item (q : nat) : list structured_instruction :=
  let b := id_pro1_base q in
  if Nat.ltb q ACOUNT then
    let goff := tc_fast_z (BK + ots_a_row t q * APR * P + ots_a_group t q * AKW) in
    let koff := Z.of_nat (BK + ots_a_group t q * AKW) in
    [ ots_s_const_idx b goff;
      ots_s_binop (b + 1)%nat Add id_aidx b;
      ots_s_const_idx (b + 2)%nat koff;
      ots_s_binop (b + 3)%nat Add id_ak (b + 2)%nat;
      ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
      IfInstruction (b + 4)%nat [(b + 5)%nat] [ots_f32_rt]
        (RegionDo (LoadInstruction (b + 6)%nat (ots_view_a plan) [(b + 1)%nat]) (RegionEnd YieldExit [(b + 6)%nat]))
        (RegionEnd YieldExit [id_fz]) ]
  else
    let j := (q - ACOUNT)%nat in
    let goff := tc_fast_z (ots_kstep BT t N + ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) in
    let koff := Z.of_nat (BK + ots_b_koff BT t j) in
    ots_s_b_address b id_bidx goff
    [ ots_s_const_idx (b + 2)%nat koff;
      ots_s_binop (b + 3)%nat Add id_bk (b + 2)%nat;
      ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count ]
    (Z.of_nat (ots_b_coff BT t j)) ++
    [ IfInstruction (b + 4)%nat [(b + 5)%nat] [ots_f32_rt]
        (RegionDo (LoadInstruction (b + 6)%nat (ots_view_b plan) [(b + 1)%nat]) (RegionEnd YieldExit [(b + 6)%nat]))
        (RegionEnd YieldExit [id_fz]) ].

Definition ots_s_prologue_stage : list structured_instruction :=
  flat_map ots_s_pro0_item (seq 0 NL) ++ flat_map ots_s_pro1_item (seq 0 NL).

Definition ots_s_load_a_elem (k fa_id : nat) (base_fn : nat -> nat) (g lane_el : nat) : list structured_instruction :=
  let e := (4 * g + lane_el)%nat in
  let b := base_fn e in
  let off := Z.of_nat (k * AP + g * LM * 4 + lane_el) in
  [ ots_s_const_idx b off;
    ots_s_binop (b + 1)%nat Add fa_id b;
    LoadInstruction (b + 2)%nat id_as [(b + 1)%nat] ].

Definition ots_s_load_b_elem (k fb_id : nat) (base_fn : nat -> nat) (g lane_el : nat) : list structured_instruction :=
  let e := (4 * g + lane_el)%nat in
  let b := base_fn e in
  let off := Z.of_nat (k * BP + g * LN * 4 + lane_el) in
  [ ots_s_const_idx b off;
    ots_s_binop (b + 1)%nat Add fb_id b;
    LoadInstruction (b + 2)%nat id_bs [(b + 1)%nat] ].

Definition ots_s_main_k_step (k : nat) : list structured_instruction :=
  flat_map (fun g => flat_map (ots_s_load_a_elem k id_m_fa (id_m_a_base k) g) (seq 0 4)) (seq 0 (TM / 4)) ++
  flat_map (fun g => flat_map (ots_s_load_b_elem k id_m_fb (id_m_b_base k) g) (seq 0 4)) (seq 0 (TN / 4)) ++
  flat_map (fun q =>
    let acc_in := match k with O => id_main_carry_acc q | S k' => id_m_acc_step k' q end in
    ots_s_arith_step (gt_arith s) (id_m_mul k q) (id_m_acc_step k q) (id_m_ael k (q / TN)) (id_m_bel k (q mod TN)) acc_in)
    (seq 0 NA).

Definition ots_s_main_control : list structured_instruction :=
  [ ots_s_binop id_m_par RemU id_main_t id_two;
    ots_s_binop id_m_ao Mul id_m_par id_c_bkap;
    ots_s_binop id_m_bo Mul id_m_par id_c_bkbn;
    ots_s_binop id_m_nao Sub id_c_bkap id_m_ao;
    ots_s_binop id_m_nbo Sub id_c_bkbn id_m_bo;
    ots_s_binop id_m_next Add id_main_t id_two;
    ots_s_cmpi id_m_next_ok ULe id_m_next id_full;
    ots_s_binop id_m_fa Add id_fa0 id_m_ao;
    ots_s_binop id_m_fb Add id_fb0 id_m_bo ].

Definition ots_s_main_compute : list structured_instruction := ots_s_main_control ++ flat_map ots_s_main_k_step (seq 0 BK).
Definition ots_s_loop_first : list structured_instruction := if ots_late plan then ots_s_main_control else ots_s_main_compute.
Definition ots_s_loop_last : list structured_instruction := if ots_late plan then flat_map ots_s_main_k_step (seq 0 BK) else [].

Definition ots_s_main_store_item (q : nat) : list structured_instruction :=
  let b := id_m_store_base q in
  if Nat.ltb q ACOUNT then
    let soff := Z.of_nat (ots_a_row t q * APR + ots_a_group t q * AKW * AP) in
    [ ots_s_const_idx b soff;
      ots_s_binop (b + 1)%nat Add id_as0 b;
      ots_s_binop (b + 2)%nat Add (b + 1)%nat id_m_nao;
      StoreInstruction id_as (id_main_carry_held q) [(b + 2)%nat] ]
  else
    let j := (q - ACOUNT)%nat in
    let soff := Z.of_nat (ots_b_koff BT t j * BP + ots_b_coff BT t j) in
    [ ots_s_const_idx b soff;
      ots_s_binop (b + 1)%nat Add id_bs0 b;
      ots_s_binop (b + 2)%nat Add (b + 1)%nat id_m_nbo;
      StoreInstruction id_bs (id_main_carry_held q) [(b + 2)%nat] ].

Definition ots_s_main_store_held : list structured_instruction :=
  flat_map ots_s_main_store_item (seq 0 NL).

Definition ots_s_main_fetch_item (q : nat) : list structured_instruction :=
  let b := id_m_fetch_base q in
  if Nat.ltb q ACOUNT then
    let goff := tc_fast_z (ots_a_row t q * APR * P + ots_a_group t q * AKW) in
    let koff := Z.of_nat (ots_a_group t q * AKW) in
    [ ots_s_const_idx b goff;
      ots_s_binop (b + 1)%nat Add id_m_next_aidx b;
      ots_s_const_idx (b + 2)%nat koff;
      ots_s_binop (b + 3)%nat Add id_m_next_ak (b + 2)%nat;
      ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
      ots_s_andi (b + 5)%nat id_m_next_ok (b + 4)%nat;
      IfInstruction (b + 5)%nat [(b + 6)%nat] [ots_f32_rt]
        (RegionDo (LoadInstruction (b + 7)%nat (ots_view_a plan) [(b + 1)%nat]) (RegionEnd YieldExit [(b + 7)%nat]))
        (RegionEnd YieldExit [id_fz]) ]
  else
    let j := (q - ACOUNT)%nat in
    let goff := tc_fast_z (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) in
    let koff := Z.of_nat (ots_b_koff BT t j) in
    ots_s_b_address b id_m_next_bidx goff
    [ ots_s_const_idx (b + 2)%nat koff;
      ots_s_binop (b + 3)%nat Add id_m_next_bk (b + 2)%nat;
      ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
      ots_s_andi (b + 5)%nat id_m_next_ok (b + 4)%nat ]
    (Z.of_nat (ots_b_coff BT t j)) ++
    [ IfInstruction (b + 5)%nat [(b + 6)%nat] [ots_f32_rt]
        (RegionDo (LoadInstruction (b + 7)%nat (ots_view_b plan) [(b + 1)%nat]) (RegionEnd YieldExit [(b + 7)%nat]))
        (RegionEnd YieldExit [id_fz]) ].

Definition ots_s_main_fetch_next : list structured_instruction :=
  [ ots_s_binop id_m_next_k Mul id_m_next id_c_bk;
    ots_s_binop id_m_next_kn Mul id_m_next id_c_bkn;
    ots_s_binop id_m_next_aidx Add id_aidx id_m_next_k;
    ots_s_binop id_m_next_bidx Add id_bidx id_m_next_kn;
    ots_s_binop id_m_next_ak Add id_m_next_k id_ak;
    ots_s_binop id_m_next_bk Add id_m_next_k id_bk ] ++
  flat_map ots_s_main_fetch_item (seq 0 NL).

Definition ots_s_main_fetch_plain_item (q : nat) : list structured_instruction :=
  let b := id_m_fetch_base q in
  if Nat.ltb q ACOUNT then
    let goff := tc_fast_z (ots_a_row t q * APR * P + ots_a_group t q * AKW) in
    [ ots_s_const_idx b goff;
      ots_s_binop (b + 1)%nat Add id_m_next_aidx b;
      LoadInstruction (b + 6)%nat (ots_view_a plan) [(b + 1)%nat] ]
  else
    let j := (q - ACOUNT)%nat in
    let goff := tc_fast_z (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) in
    let koff := Z.of_nat (ots_b_koff BT t j) in
    ots_s_b_address b id_m_next_bidx goff (ots_s_b_term b koff) (Z.of_nat (ots_b_coff BT t j)) ++
    [ LoadInstruction (b + 6)%nat (ots_view_b plan) [(b + 1)%nat] ].

Definition ots_s_main_fetch_next_plain : list structured_instruction :=
  [ ots_s_binop id_m_next_k Mul id_m_next id_c_bk;
    ots_s_binop id_m_next_kn Mul id_m_next id_c_bkn;
    ots_s_binop id_m_next_aidx Add id_aidx id_m_next_k;
    ots_s_binop id_m_next_bidx Add id_bidx id_m_next_kn;
    ots_s_binop id_m_next_ak Add id_m_next_k id_ak;
    ots_s_binop id_m_next_bk Add id_m_next_k id_bk ] ++
  flat_map ots_s_main_fetch_plain_item (seq 0 NL).

Definition ots_s_steady_loop : structured_instruction :=
  ForInstruction id_zero id_nm id_one id_main_t
    (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
    (repeat id_fz NA ++ map id_pro1_val (seq 0 NL))
    (map id_steady_res_acc (seq 0 NA) ++ map id_steady_res_held (seq 0 NL))
    (repeat ots_f32_rt (NA + NL))
    (ots_s_block
      (ots_s_loop_first ++ ots_s_main_store_held ++ (ots_s_main_fetch_next_plain ++ ots_s_loop_last) ++ [ots_s_barrier site_steady])
      (RegionEnd YieldExit (map (id_m_acc_step (BK - 1)) (seq 0 NA) ++ map id_m_fetch_val (seq 0 NL)))).

Definition ots_s_main_loop : structured_instruction :=
  ForInstruction id_nm id_full id_one id_main_t
    (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
    (map id_steady_res_acc (seq 0 NA) ++ map id_steady_res_held (seq 0 NL))
    (map id_main_res_acc (seq 0 NA) ++ map id_main_res_held (seq 0 NL))
    (repeat ots_f32_rt (NA + NL))
    (ots_s_block
      (ots_s_loop_first ++ ots_s_main_store_held ++ (ots_s_main_fetch_next ++ ots_s_loop_last) ++ [ots_s_barrier site_loop])
      (RegionEnd YieldExit (map (id_m_acc_step (BK - 1)) (seq 0 NA) ++ map id_m_fetch_val (seq 0 NL)))).

Definition ots_s_tail_setup : list structured_instruction :=
  [ ots_s_binop id_t_par RemU id_full id_two;
    ots_s_binop id_t_ao Mul id_t_par id_c_bkap;
    ots_s_binop id_t_bo Mul id_t_par id_c_bkbn;
    ots_s_binop id_t_fa Add id_fa0 id_t_ao;
    ots_s_binop id_t_fb Add id_fb0 id_t_bo ].

Definition ots_s_tail_body : list structured_instruction :=
  [ ots_s_binop id_t_ka Mul id_tail_k id_c_ap;
    ots_s_binop id_t_kb Mul id_tail_k (ots_id_bp plan);
    ots_s_binop id_t_fka Add id_t_fa id_t_ka;
    ots_s_binop id_t_fkb Add id_t_fb id_t_kb ] ++
  flat_map (fun g => flat_map (ots_s_load_a_elem 0 id_t_fka id_t_a_base g) (seq 0 4)) (seq 0 (TM / 4)) ++
  flat_map (fun g => flat_map (ots_s_load_b_elem 0 id_t_fkb id_t_b_base g) (seq 0 4)) (seq 0 (TN / 4)) ++
  flat_map (fun q =>
    ots_s_arith_step (gt_arith s) (id_t_mul q) (id_t_acc q) (id_t_ael (q / TN)) (id_t_bel (q mod TN)) (id_tail_carry_acc q))
    (seq 0 NA).

Definition ots_s_tail_loop : structured_instruction :=
  ForInstruction id_zero id_rem id_one id_tail_k
    (map id_tail_carry_acc (seq 0 NA))
    (map id_main_res_acc (seq 0 NA))
    (map id_tail_res_acc (seq 0 NA))
    (repeat ots_f32_rt NA)
    (ots_s_block ots_s_tail_body (RegionEnd YieldExit (map id_t_acc (seq 0 NA)))).

Definition ots_s_ep_instruction (i j k : nat) (op : ote_op) : structured_instruction :=
  let res := id_e_ep i j k in
  match op with
  | OteBinary code a b => FloatingInstruction res (FloatBinary Binary32 NearestEven code) [ots_ep_arg plan i j a; ots_ep_arg plan i j b]
  | OteFma a b c => FloatingInstruction res (FloatFMA Binary32 NearestEven) [ots_ep_arg plan i j a; ots_ep_arg plan i j b; ots_ep_arg plan i j c]
  | OteCompare predicate a b => FloatingInstruction res (FloatCompare Binary32 predicate) [ots_ep_arg plan i j a; ots_ep_arg plan i j b]
  | OteSelect condition a b => FloatingInstruction res (FloatSelect Binary32) [id_e_ep i j condition; ots_ep_arg plan i j a; ots_ep_arg plan i j b]
  end.

Fixpoint ots_s_ep_code (i j k : nat) (ops : list ote_op) : list structured_instruction :=
  match ops with
  | [] => []
  | op :: rest => ots_s_ep_instruction i j k op :: ots_s_ep_code i j (S k) rest
  end.

Definition ots_s_epilogue_publish (i j idx : nat) : list structured_instruction :=
  match ots_ep_on plan with
  | None => []
  | Some (ep, _) => ots_s_ep_code i j 0 (ote_graph ep)
  end ++ [ StoreInstruction (ots_id_c plan) (ots_ep_value plan i j) [idx] ].

Definition ots_s_epilogue_col (i rb j : nat) : list structured_instruction :=
  let b := id_e_col_base i j in
  let coff := Z.of_nat ((j / 4) * (LN * 4) + j mod 4) in
  [ ots_s_const_idx b coff;
    ots_s_binop (b + 1)%nat Add id_e_scl b;
    ots_s_cmpi (b + 2)%nat UGe (b + 1)%nat id_col0;
    IfInstruction (b + 2)%nat [] []
      (ots_s_block
        (ots_s_binop (b + 3)%nat Add rb (b + 1)%nat :: ots_s_epilogue_publish i j (b + 3)%nat)
        (RegionEnd YieldExit []))
      (RegionEnd YieldExit []) ].

Definition ots_s_epilogue_row_setup (i : nat) : list structured_instruction :=
  let b := id_e_row_base i in
  match ots_ep_on plan with
  | None => []
  | Some _ => [ ots_s_binop (b + 6)%nat RemU (b + 1)%nat id_c_oc; LoadInstruction (b + 7)%nat id_d [(b + 6)%nat] ]
  end.

Definition ots_s_epilogue_lits : list structured_instruction :=
  match ots_ep_on plan with
  | None => []
  | Some (ep, _) => map (fun k => ots_s_const_f32 (id_e_lit k) (nth k (ote_lits ep) 0)) (seq 0 (List.length (ote_lits ep)))
  end.

Definition ots_s_epilogue_row (i : nat) : list structured_instruction :=
  let b := id_e_row_base i in
  let roff := Z.of_nat ((i / 4) * (LM * 4) + i mod 4) in
  [ ots_s_const_idx b roff;
    ots_s_binop (b + 1)%nat Add id_e_srl b;
    ots_s_cmpi (b + 2)%nat UGe (b + 1)%nat id_row0;
    ots_s_cmpi (b + 3)%nat ULt (b + 1)%nat (ots_id_rows plan);
    ots_s_andi (b + 4)%nat (b + 2)%nat (b + 3)%nat;
    IfInstruction (b + 4)%nat [] []
      (ots_s_block
        (ots_s_binop (b + 5)%nat Mul (b + 1)%nat id_c_n ::
         ots_s_epilogue_row_setup i ++
         flat_map (ots_s_epilogue_col i (b + 5)%nat) (seq 0 TN))
        (RegionEnd YieldExit []))
      (RegionEnd YieldExit []) ].

Definition ots_s_epilogue : list structured_instruction :=
  [ ots_s_binop id_e_sr0 Add id_rowb id_wm;
    ots_s_binop id_e_srl Add id_e_sr0 id_lm4;
    ots_s_binop id_e_sc0 Add id_colb id_wn;
    ots_s_binop id_e_scl Add id_e_sc0 id_ln4 ] ++
  ots_s_epilogue_lits ++
  flat_map ots_s_epilogue_row (seq 0 TM).

Definition ots_structured_body : structured_region :=
  ots_s_block
    (ots_s_setup ++
     ots_s_prologue_stage ++
     [ ots_s_barrier site_prologue;
       ots_s_steady_loop;
       ots_s_main_loop ] ++
     ots_s_tail_setup ++
     [ ots_s_tail_loop ] ++
     ots_s_epilogue)
    (RegionEnd ReturnExit []).

End Structured.

(** ** Generic compositional decoding & static-checking framework *)
Section DecodingFramework.

Lemma decode_instruction_checks : forall iw env ni si env2,
  decode_normalized_instruction iw env ni = Some (si, env2) ->
  check_instruction iw env si = Some env2.
Proof.
  intros iw env ni si env2 H.
  destruct ni as [op | op yes no | op body | name]; cbn in H; try discriminate.
  - unfold decode_normalized_primitive in H.
    destruct (Nat.eqb _ 0); [|discriminate].
    destruct (lookup_named _ _); [|discriminate].
    destruct (decode_annotations _ (primitive_operands _)); [|discriminate].
    destruct (decode_annotations _ (primitive_results _)); [|discriminate].
    destruct (operand_typesb _ _ _); [|discriminate].
    destruct (construct_code _ _ _ _ _ _ _ _) as [s|]; [|discriminate].
    destruct (check_instruction iw env s) as [fin|] eqn:Echk; [|discriminate].
    destruct (operand_typesb fin _ _); [|discriminate].
    inversion H; subst; exact Echk.
  - destruct (decode_structured_header _ _ _ _ _) as [[ins outs]|]; [|discriminate].
    destruct (map fst (primitive_operands _)) as [|cond [|]]; try discriminate.
    destruct (decode_normalized_region _ _ _ _ yes) as [dy|]; [|discriminate].
    destruct (decode_normalized_region _ _ _ _ no) as [dn|]; [|discriminate].
    destruct (decoded_argument_ids dy), (decoded_argument_ids dn); try discriminate.
    destruct (guarded_software_decoded _ _ _ _ _) as [g|];
      unfold finish_decoded_instruction in H;
      destruct (check_instruction iw env _) as [fin|] eqn:Echk; try discriminate;
      destruct (decode_annotations _ _); try discriminate;
      destruct (operand_typesb _ _ _); try discriminate;
      inversion H; subst; exact Echk.
  - destruct (decode_structured_header _ _ _ _ _) as [[ins outs]|]; [|discriminate].
    destruct (map fst (primitive_operands _)) as [|lo [|hi [|st init]]]; try discriminate.
    destruct (decode_normalized_region _ _ _ _ body) as [db|]; [|discriminate].
    destruct (decoded_argument_ids db) as [|iv args]; try discriminate.
    destruct (list_equalb runtime_type_eqb _ _); [|discriminate].
    unfold finish_decoded_instruction in H.
    destruct (check_instruction iw env _) as [fin|] eqn:Echk; [|discriminate].
    destruct (decode_annotations _ _); [|discriminate].
    destruct (operand_typesb _ _ _); [|discriminate].
    inversion H; subst; exact Echk.
Qed.

Inductive decodes_seq (n_ins : list normalized_instruction) (s_ins : list structured_instruction)
    (env1 env2 : type_environment) : Prop :=
| DecodesSeq :
    (forall expected returns n_tail s_tail,
       decode_normalized_body Index64 env2 expected returns n_tail = Some s_tail ->
       decode_normalized_body Index64 env1 expected returns (sb_seq n_ins n_tail) =
         Some (ots_s_block s_ins s_tail)) ->
    (forall expected returns s_tail,
       check_region Index64 env2 expected returns s_tail = true ->
       check_region Index64 env1 expected returns (ots_s_block s_ins s_tail) = true) ->
    decodes_seq n_ins s_ins env1 env2.

Ltac split_and := repeat (match goal with |- _ /\ _ => split end).

Lemma decodes_seq_nil : forall env, decodes_seq [] [] env env.
Proof. intros env; split; intros; exact H. Qed.

Lemma decodes_seq_app : forall n1 s1 n2 s2 env1 env2 env3,
  decodes_seq n1 s1 env1 env2 ->
  decodes_seq n2 s2 env2 env3 ->
  decodes_seq (n1 ++ n2) (s1 ++ s2) env1 env3.
Proof.
  intros n1 s1 n2 s2 env1 env2 env3 [D1 C1] [D2 C2].
  split.
  - intros expected returns n_tail s_tail Htail.
    rewrite sb_seq_app; unfold ots_s_block; rewrite fold_right_app.
    apply D1, D2, Htail.
  - intros expected returns s_tail Htail.
    unfold ots_s_block; rewrite fold_right_app.
    apply C1, C2, Htail.
Qed.

Lemma decodes_seq_single : forall ni si env1 env2,
  decode_normalized_instruction Index64 env1 ni = Some (si, env2) ->
  decodes_seq [ni] [si] env1 env2.
Proof.
  intros ni si env1 env2 Hdec.
  pose proof (decode_instruction_checks _ _ _ _ _ Hdec) as Hchk.
  split.
  - intros expected returns n_tail s_tail Htail.
    cbn [sb_seq fold_right decode_normalized_body ots_s_block].
    rewrite Hdec, Htail. reflexivity.
  - intros expected returns s_tail Htail.
    cbn [ots_s_block fold_right check_region].
    rewrite Hchk. exact Htail.
Qed.

Lemma decodes_seq_cons : forall ni si n_rest s_rest env1 env2 env3,
  decode_normalized_instruction Index64 env1 ni = Some (si, env2) ->
  decodes_seq n_rest s_rest env2 env3 ->
  decodes_seq (ni :: n_rest) (si :: s_rest) env1 env3.
Proof.
  intros ni si n_rest s_rest env1 env2 env3 H1 H2.
  change (ni :: n_rest) with ([ni] ++ n_rest).
  change (si :: s_rest) with ([si] ++ s_rest).
  eapply decodes_seq_app; [apply decodes_seq_single; exact H1 | exact H2].
Qed.

Lemma decodes_seq_flat_map : forall {A : Type}
    (n_item : A -> list normalized_instruction)
    (s_item : A -> list structured_instruction)
    (P : list A -> type_environment -> Prop) (items : list A) (env : type_environment),
  (forall done x after e,
     items = done ++ x :: after -> P done e ->
     exists e', decodes_seq (n_item x) (s_item x) e e' /\ P (done ++ [x]) e') ->
  P [] env ->
  exists env', decodes_seq (flat_map n_item items) (flat_map s_item items) env env' /\ P items env'.
Proof.
  intros A n_item s_item P items env Hstep HP.
  assert (Hgen : forall after done e,
    items = done ++ after -> P done e ->
    exists e', decodes_seq (flat_map n_item after) (flat_map s_item after) e e' /\ P items e').
  { induction after as [|x after IH]; intros done e Hsplit HPe.
    - exists e; split; [apply decodes_seq_nil | rewrite Hsplit, app_nil_r; exact HPe].
    - destruct (Hstep done x after e Hsplit HPe) as [e1 [H1 HP1]].
      destruct (IH (done ++ [x]) e1 ltac:(rewrite Hsplit, <- app_assoc; reflexivity) HP1)
        as [e2 [H2 HP2]].
      exists e2; split; [cbn [flat_map]; eapply decodes_seq_app; eassumption | exact HP2]. }
  exact (Hgen items [] env eq_refl HP).
Qed.

Lemma seq_split : forall start len done x after,
  seq start len = done ++ x :: after ->
  x = (start + length done)%nat /\ (length done < len)%nat /\ done = seq start (length done).
Proof.
  intros start len; revert start; induction len as [|len IH]; intros start done x after H.
  - destruct done; discriminate.
  - cbn [seq] in H. destruct done as [|d done].
    + cbn in H; injection H as <- <-. cbn; repeat split; lia.
    + cbn in H; injection H as <- Hrest.
      destruct (IH (S start) done x after Hrest) as [Hx [Hlen Hdone]].
      cbn; repeat split; [lia | lia | f_equal; exact Hdone].
Qed.

(** ** Helper lemmas on [extend_type], [bind_types], [operand_typesb], [memref_type_validb] *)
Lemma extend_type_same : forall env id ty, extend_type env id ty id = Some ty.
Proof. intros env id ty; unfold extend_type; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma extend_type_neq : forall env id ty other,
  other <> id -> extend_type env id ty other = env other.
Proof. intros env id ty other H; unfold extend_type; destruct (Nat.eqb_spec other id); [lia | reflexivity]. Qed.

Lemma runtime_type_eqb_refl : forall ty, runtime_type_eqb ty ty = true.
Proof. intros ty; apply runtime_type_eqb_spec; reflexivity. Qed.

Lemma list_equalb_refl : forall A (eqb : A -> A -> bool),
  (forall x, eqb x x = true) -> forall xs, list_equalb eqb xs xs = true.
Proof. intros A eqb Hr xs; induction xs; cbn; [reflexivity | rewrite Hr, IHxs; reflexivity]. Qed.

Lemma operand_typesb_f32_list : forall env ids,
  Forall (fun id => env id = Some ots_f32_rt) ids ->
  operand_typesb env ids (repeat ots_f32_rt (length ids)) = true.
Proof.
  intros env ids H; induction H; cbn; [reflexivity | rewrite H; cbn; exact IHForall].
Qed.

Lemma decode_annotations_f32 : forall ids,
  decode_annotations Index64 (sb_f32_bindings ids) = Some (repeat ots_f32_rt (length ids)).
Proof.
  induction ids as [|id ids IH]; unfold sb_f32_bindings in *; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma map_fst_f32_bindings : forall ids, map fst (sb_f32_bindings ids) = ids.
Proof. induction ids; unfold sb_f32_bindings in *; cbn; [reflexivity | f_equal; exact IHids]. Qed.

Lemma forallb_f32_valid : forall n, forallb (runtime_type_validb Index64) (repeat ots_f32_rt n) = true.
Proof. induction n; cbn; [reflexivity | exact IHn]. Qed.

Lemma memref_1d_f32_validb : forall space extent,
  0 <= extent < 2^63 ->
  memref_type_validb Index64
    {| constraint_element := Store32;
       constraint_space := space;
       constraint_extents := [Some extent];
       constraint_offset := Some 0;
       constraint_strides := [Some 1];
       constraint_identity := true |} = true.
Proof.
  intros space extent Hext.
  unfold memref_type_validb, identity_type_constraintsb; cbn.
  unfold nonnegative_indexb, positive_indexb, scalar_half; cbn.
  repeat rewrite Bool.andb_true_iff; repeat split; try reflexivity;
    try (apply Z.leb_le; lia); try (apply Z.ltb_lt; lia).
Qed.

Definition ots_memref_constraints (space : address_space) (extent : Z) : memref_constraints :=
  {| constraint_element := Store32;
     constraint_space := space;
     constraint_extents := [Some extent];
     constraint_offset := Some 0;
     constraint_strides := [Some 1];
     constraint_identity := true |}.

Lemma decode_ots_memref_type : forall space extent,
  0 <= extent < 2^63 ->
  decode_normalized_type Index64
    (NormalizedFloatingMemref Binary32 space [Some extent] NormalizedIdentity) =
    Some (FloatingMemrefType Binary32 (ots_memref_constraints space extent)).
Proof.
  intros space extent Hext.
  cbn [decode_normalized_type layout_constraints storage_representation partial_row_major_strides].
  unfold ots_memref_constraints; rewrite memref_1d_f32_validb by exact Hext; reflexivity.
Qed.

(** ** Per-instruction decoding lemmas *)
Lemma decode_sb_const_idx : forall env id v,
  0 <= v < 2^64 -> env id = None ->
  decode_normalized_instruction Index64 env (sb_const_idx id v) =
    Some (ots_s_const_idx id v, extend_type env id ots_ix_rt).
Proof.
  intros env id v Hv Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_const_idx, sb_op, sb_prim, sb_ix.
  cbn -[normalize_bits value_wfb].
  replace (normalize_bits Index64 Index v) with v
    by (unfold normalize_bits; rewrite modulus_value, Z.mod_small by lia; reflexivity).
  unfold check_primitive_instruction; cbn -[value_wfb].
  rewrite value_wfb_index by (rewrite modulus_value; exact Hv).
  cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_const_f32_zero : forall env id,
  env id = None ->
  decode_normalized_instruction Index64 env (sb_const_f32 id 0) =
    Some (ots_s_const_f32 id 0, extend_type env id ots_f32_rt).
Proof.
  intros env id Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_const_f32, sb_op, sb_prim, sb_f32, check_primitive_instruction.
  cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_idx_binop : forall env id name op l r,
  lookup_named name primitive_codes = Some (CodeBinary op) ->
  env l = Some ots_ix_rt -> env r = Some ots_ix_rt -> env id = None ->
  decode_normalized_instruction Index64 env (sb_binop id name sb_ix l r) =
    Some (ots_s_binop id op l r, extend_type env id ots_ix_rt).
Proof.
  intros env id name op l r Hcode Hl Hr Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_binop, sb_op, sb_prim, sb_ix, check_primitive_instruction.
  cbn [primitive_region_count primitive_name primitive_operands primitive_results primitive_attributes
       primitive_static_site Nat.eqb].
  rewrite Hcode; cbn; rewrite Hl, Hr; cbn; unfold check_primitive_instruction; cbn; rewrite Hl, Hr; cbn; unfold bind_type; rewrite Hfresh; cbn.
  rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_andi : forall env id l r,
  env l = Some ots_i1_rt -> env r = Some ots_i1_rt -> env id = None ->
  decode_normalized_instruction Index64 env (sb_andi id l r) =
    Some (ots_s_andi id l r, extend_type env id ots_i1_rt).
Proof.
  intros env id l r Hl Hr Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_andi, sb_binop, sb_op, sb_prim, sb_i1.
  cbn; rewrite Hl, Hr; cbn; unfold check_primitive_instruction; cbn; rewrite Hl, Hr; cbn; unfold bind_type; rewrite Hfresh; cbn.
  rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_cmpi : forall env id pred l r,
  env l = Some ots_ix_rt -> env r = Some ots_ix_rt -> env id = None ->
  decode_normalized_instruction Index64 env (sb_cmpi id pred l r) =
    Some (ots_s_cmpi id pred l r, extend_type env id ots_i1_rt).
Proof.
  intros env id pred l r Hl Hr Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_cmpi, sb_op, sb_prim, sb_ix, sb_i1.
  cbn; rewrite Hl, Hr; cbn; unfold check_primitive_instruction; cbn; rewrite Hl, Hr; cbn; unfold bind_type; rewrite Hfresh; cbn.
  rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_select_idx : forall env id c y n,
  env c = Some ots_i1_rt -> env y = Some ots_ix_rt -> env n = Some ots_ix_rt -> env id = None ->
  decode_normalized_instruction Index64 env (sb_select id sb_ix c y n) =
    Some (ots_s_select_idx id c y n, extend_type env id ots_ix_rt).
Proof.
  intros env id c y n Hc Hy Hn Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_select, sb_op, sb_prim, sb_ix, sb_i1.
  cbn; rewrite Hc, Hy, Hn; cbn; unfold check_primitive_instruction; cbn; rewrite Hc, Hy, Hn; cbn; unfold bind_type; rewrite Hfresh; cbn.
  rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_query : forall env id name kind,
  lookup_named name primitive_codes = Some (CodeIdentity kind) ->
  env id = None ->
  decode_normalized_instruction Index64 env (sb_query id name) =
    Some (ots_s_query id kind, extend_type env id ots_ix_rt).
Proof.
  intros env id name kind Hcode Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_query, sb_op, sb_prim, sb_ix.
  cbn [primitive_region_count primitive_name primitive_operands primitive_results primitive_attributes
       primitive_static_site Nat.eqb].
  rewrite Hcode; cbn; unfold check_primitive_instruction; cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_load_f32 : forall env id view space extent ix,
  0 <= extent < 2^63 ->
  env view = Some (FloatingMemrefType Binary32 (ots_memref_constraints space extent)) ->
  env ix = Some ots_ix_rt ->
  env id = None ->
  decode_normalized_instruction Index64 env
    (sb_load id view (NormalizedFloatingMemref Binary32 space [Some extent] NormalizedIdentity) ix) =
    Some (LoadInstruction id view [ix], extend_type env id ots_f32_rt).
Proof.
  intros env id view space extent ix Hext Hview Hix Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_load, sb_op, sb_prim, sb_ix, sb_f32.
  cbn [primitive_region_count primitive_name primitive_operands primitive_results primitive_attributes
       primitive_static_site Nat.eqb lookup_named String.eqb decode_annotations].
  rewrite decode_ots_memref_type by exact Hext.
  cbn; rewrite Hview, Hix, runtime_type_eqb_refl; cbn; unfold check_primitive_instruction; cbn.
  rewrite Hview; cbn [runtime_type_validb].
  unfold ots_memref_constraints; rewrite memref_1d_f32_validb by exact Hext.
  cbn; rewrite Hix; cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_store_f32 : forall env val view space extent ix,
  0 <= extent < 2^63 ->
  env view = Some (FloatingMemrefType Binary32 (ots_memref_constraints space extent)) ->
  env val = Some ots_f32_rt ->
  env ix = Some ots_ix_rt ->
  decode_normalized_instruction Index64 env
    (sb_store val view (NormalizedFloatingMemref Binary32 space [Some extent] NormalizedIdentity) ix) =
    Some (StoreInstruction view val [ix], env).
Proof.
  intros env val view space extent ix Hext Hview Hval Hix.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_store, sb_op, sb_prim, sb_ix, sb_f32.
  cbn [primitive_region_count primitive_name primitive_operands primitive_results primitive_attributes
       primitive_static_site Nat.eqb lookup_named String.eqb decode_annotations].
  rewrite decode_ots_memref_type by exact Hext.
  cbn; rewrite Hval, Hview, Hix; cbn [runtime_type_eqb floating_format_eqb]; rewrite (proj2 (memref_type_eqb_spec _ _) eq_refl); cbn; unfold check_primitive_instruction; cbn.
  rewrite Hview; cbn [runtime_type_validb].
  unfold ots_memref_constraints; rewrite memref_1d_f32_validb by exact Hext.
  cbn; rewrite Hval, Hix; cbn; reflexivity.
Qed.

Lemma decode_sb_barrier : forall env site,
  decode_normalized_instruction Index64 env (sb_barrier site) =
    Some (ots_s_barrier site, env).
Proof.
  intros env site.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_barrier, sb_prim.
  cbn; reflexivity.
Qed.

Lemma decode_sb_fma : forall env id a b c,
  env a = Some ots_f32_rt -> env b = Some ots_f32_rt -> env c = Some ots_f32_rt -> env id = None ->
  decode_normalized_instruction Index64 env (sb_fma id a b c) =
    Some (FloatingInstruction id (FloatFMA Binary32 NearestEven) [a; b; c], extend_type env id ots_f32_rt).
Proof.
  intros env id a b c Ha Hb Hc Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_fma, sb_op, sb_prim, sb_f32.
  cbn; rewrite Ha, Hb, Hc; cbn; unfold check_primitive_instruction; cbn; rewrite Ha, Hb, Hc; cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_mulf : forall env id a b,
  env a = Some ots_f32_rt -> env b = Some ots_f32_rt -> env id = None ->
  decode_normalized_instruction Index64 env (sb_mulf id a b) =
    Some (FloatingInstruction id (FloatBinary Binary32 NearestEven ComputeMultiply) [a; b], extend_type env id ots_f32_rt).
Proof.
  intros env id a b Ha Hb Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_mulf, sb_binop, sb_op, sb_prim, sb_f32.
  cbn; rewrite Ha, Hb; cbn; unfold check_primitive_instruction; cbn; rewrite Ha, Hb; cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_addf : forall env id a b,
  env a = Some ots_f32_rt -> env b = Some ots_f32_rt -> env id = None ->
  decode_normalized_instruction Index64 env (sb_addf id a b) =
    Some (FloatingInstruction id (FloatBinary Binary32 NearestEven ComputeAdd) [a; b], extend_type env id ots_f32_rt).
Proof.
  intros env id a b Ha Hb Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_addf, sb_binop, sb_op, sb_prim, sb_f32.
  cbn; rewrite Ha, Hb; cbn; unfold check_primitive_instruction; cbn; rewrite Ha, Hb; cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_yield_f32 : forall env ids,
  Forall (fun id => env id = Some ots_f32_rt) ids ->
  decode_normalized_body Index64 env YieldTerminator (repeat ots_f32_rt (length ids))
    (sb_yield (sb_f32_bindings ids)) =
    Some (RegionEnd YieldExit ids) /\
  check_region Index64 env YieldExit (repeat ots_f32_rt (length ids)) (RegionEnd YieldExit ids) = true.
Proof.
  intros env ids Hall.
  split.
  - unfold decode_normalized_body, decode_normalized_terminator, decode_structured_header, sb_yield, sb_prim.
    cbn [primitive_name primitive_region_count primitive_attributes primitive_operands primitive_results
         terminator_name terminator_exit String.eqb Nat.eqb structured_attributes_validb].
    rewrite decode_annotations_f32, map_fst_f32_bindings, operand_typesb_f32_list by exact Hall.
    cbn; rewrite list_equalb_refl by apply runtime_type_eqb_refl.
    reflexivity.
  - cbn [check_region exit_eqb]. apply operand_typesb_f32_list; exact Hall.
Qed.

Lemma decode_sb_yield_void : forall env,
  decode_normalized_body Index64 env YieldTerminator [] (sb_yield []) = Some (RegionEnd YieldExit []) /\
  check_region Index64 env YieldExit [] (RegionEnd YieldExit []) = true.
Proof. intros env; split; reflexivity. Qed.

Lemma decode_sb_return : forall env,
  decode_normalized_body Index64 env KernelTerminator [] sb_return = Some (RegionEnd ReturnExit []) /\
  check_region Index64 env ReturnExit [] (RegionEnd ReturnExit []) = true.
Proof. intros env; split; reflexivity. Qed.

Lemma decode_sb_if_guarded_load : forall env cond res l view space extent ix fz,
  0 <= extent < 2^63 ->
  env cond = Some ots_i1_rt ->
  env view = Some (FloatingMemrefType Binary32 (ots_memref_constraints space extent)) ->
  env ix = Some ots_ix_rt ->
  env fz = Some ots_f32_rt ->
  env res = None ->
  env l = None ->
  decode_normalized_instruction Index64 env
    (sb_if cond [(res, sb_f32)]
      (sb_region [] (sb_seq [sb_load l view (NormalizedFloatingMemref Binary32 space [Some extent] NormalizedIdentity) ix]
                            (sb_yield [(l, sb_f32)])))
      (sb_region [] (sb_yield [(fz, sb_f32)]))) =
    Some (IfInstruction cond [res] [ots_f32_rt]
            (RegionDo (LoadInstruction l view [ix]) (RegionEnd YieldExit [l]))
            (RegionEnd YieldExit [fz]),
          extend_type env res ots_f32_rt).
Proof.
  intros env cond res l view space extent ix fz Hext Hcond Hview Hix Hfz Hres Hl.
  pose proof (decode_sb_load_f32 env l view space extent ix Hext Hview Hix Hl) as Hld.
  pose proof (decode_instruction_checks _ _ _ _ _ Hld) as Hld_chk.
  unfold sb_if, sb_prim, sb_i1, sb_f32; cbn [decode_normalized_instruction].
  unfold decode_structured_header.
  cbn -[decode_normalized_instruction sb_load sb_yield check_instruction].
  rewrite Hcond; cbn -[decode_normalized_instruction sb_load sb_yield check_instruction].
  rewrite Hld.
  unfold sb_yield, sb_prim; cbn [decode_normalized_body]; unfold decode_normalized_terminator, decode_structured_header.
  cbn -[check_instruction extend_type].
  rewrite extend_type_same; cbn -[check_instruction extend_type].
  rewrite Hld_chk; cbn -[check_instruction extend_type].
  rewrite extend_type_same; cbn -[check_instruction extend_type].
  rewrite Hfz; cbn -[check_instruction extend_type].
  rewrite Hfz; cbn -[check_instruction extend_type].
  unfold finish_decoded_instruction; cbn [check_instruction operand_typesb forallb runtime_type_validb check_region exit_eqb].
  rewrite Hcond; cbn [andb runtime_type_eqb scalar_type_eqb integer_width_eqb].
  change (check_primitive_instruction Index64 env (LoadInstruction l view [ix]))
    with (check_instruction Index64 env (LoadInstruction l view [ix])).
  rewrite Hld_chk; cbn -[extend_type].
  rewrite extend_type_same, Hfz; cbn -[extend_type].
  unfold bind_type; rewrite Hres; cbn -[extend_type].
  rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_if_void : forall env cond n_yes s_yes env_yes,
  env cond = Some ots_i1_rt ->
  decodes_seq n_yes s_yes env env_yes ->
  decode_normalized_instruction Index64 env
    (sb_if cond [] (sb_region [] (sb_seq n_yes (sb_yield []))) (sb_region [] (sb_yield []))) =
    Some (IfInstruction cond [] [] (ots_s_block s_yes (RegionEnd YieldExit [])) (RegionEnd YieldExit []), env).
Proof.
  intros env cond n_yes s_yes env_yes Hcond [Dyes Cyes].
  unfold sb_if, sb_prim, sb_i1; cbn [decode_normalized_instruction].
  unfold decode_structured_header.
  cbn -[decode_normalized_body sb_seq sb_yield check_region].
  rewrite Hcond; cbn -[decode_normalized_body sb_seq sb_yield check_region].
  destruct (decode_sb_yield_void env_yes) as [Dy Cy].
  rewrite (Dyes YieldTerminator [] _ _ Dy), (Cyes YieldExit [] _ Cy).
  destruct (decode_sb_yield_void env) as [Dn Cn].
  rewrite Dn, Cn.
  unfold finish_decoded_instruction; cbn [decoded_argument_ids decoded_body guarded_software_decoded
    check_instruction operand_typesb forallb runtime_type_validb].
  rewrite Hcond, (Cyes YieldExit [] _ Cy), Cn.
  cbn; reflexivity.
Qed.

Lemma decode_sb_for_f32 : forall env lo hi st iv carries init results yields n_body s_body local body_end final,
  env lo = Some ots_ix_rt ->
  env hi = Some ots_ix_rt ->
  env st = Some ots_ix_rt ->
  Forall (fun id => env id = Some ots_f32_rt) init ->
  length init = length carries ->
  length results = length carries ->
  length yields = length carries ->
  bind_types env (iv :: carries) (ots_ix_rt :: repeat ots_f32_rt (length carries)) = Some local ->
  decodes_seq n_body s_body local body_end ->
  Forall (fun id => body_end id = Some ots_f32_rt) yields ->
  bind_types env results (repeat ots_f32_rt (length results)) = Some final ->
  decode_normalized_instruction Index64 env
    (sb_for (sb_f32_bindings results) lo hi st (sb_f32_bindings init)
      (sb_region ((iv, sb_ix) :: sb_f32_bindings carries) (sb_seq n_body (sb_yield (sb_f32_bindings yields))))) =
    Some (ForInstruction lo hi st iv carries init results (repeat ots_f32_rt (length results))
            (ots_s_block s_body (RegionEnd YieldExit yields)), final).
Proof.
  intros env lo hi st iv carries init results yields n_body s_body local body_end final
    Hlo Hhi Hst Hinit Hli Hlr Hly Hbind_local [Dbody Cbody] Hyields Hbind_final.
  unfold sb_for, sb_prim, sb_ix; cbn [decode_normalized_instruction].
  unfold decode_structured_header.
  cbn [primitive_name primitive_region_count primitive_attributes primitive_operands primitive_results
       String.eqb Nat.eqb structured_attributes_validb app decode_annotations decode_normalized_type map fst].
  rewrite !decode_annotations_f32, !map_fst_f32_bindings.
  cbn [operand_typesb].
  rewrite Hlo, Hhi, Hst; cbn [andb runtime_type_eqb scalar_type_eqb].
  rewrite operand_typesb_f32_list by exact Hinit.
  cbn -[decode_normalized_body sb_seq sb_yield sb_f32_bindings check_region bind_types].
  rewrite decode_annotations_f32, map_fst_f32_bindings.
  unfold ots_ix_rt in Hbind_local; rewrite Hbind_local.
  destruct (decode_sb_yield_f32 body_end yields Hyields) as [Dy Cy].
  rewrite Hly in Dy, Cy.
  rewrite Hlr, (Dbody YieldTerminator (repeat ots_f32_rt (length carries)) _ _ Dy).
  rewrite (Cbody YieldExit (repeat ots_f32_rt (length carries)) _ Cy).
  cbn [decoded_argument_ids decoded_argument_types decoded_body].
  rewrite list_equalb_refl by apply runtime_type_eqb_refl.
  unfold finish_decoded_instruction.
  cbn [check_instruction operand_typesb repeat].
  rewrite Hlo, Hhi, Hst; cbn [andb runtime_type_eqb scalar_type_eqb].
  rewrite <- Hli, operand_typesb_f32_list by exact Hinit.
  rewrite forallb_f32_valid; cbn [andb].
  rewrite Hli, Hbind_local, (Cbody YieldExit (repeat ots_f32_rt (length carries)) _ Cy).
  rewrite <- Hlr, Hbind_final.
  cbn [primitive_results]. rewrite decode_annotations_f32, map_fst_f32_bindings.
  assert (Hres_bound : operand_typesb final results (repeat ots_f32_rt (length results)) = true).
  { apply operand_typesb_f32_list.
    pose proof (bind_types_sound _ _ _ _ Hbind_final) as Hfb.
    clear -Hfb.
    assert (Hgen : forall e ids n f,
      fresh_type_bindings e ids (repeat ots_f32_rt n) f ->
      Forall (fun id => f id = Some ots_f32_rt) ids).
    { intros e ids; revert e; induction ids as [|id ids IH]; intros e n f H; [constructor|].
      destruct n; inversion H; subst.
      constructor.
      - eapply fresh_type_bindings_preserve; [eassumption | apply extend_type_same].
      - eapply IH; eassumption. }
    eapply Hgen; exact Hfb. }
  cbn -[operand_typesb repeat]; rewrite Hres_bound; reflexivity.
Qed.

Lemma bind_types_f32_seq : forall (f : nat -> nat) n env,
  (forall i j, (i < n)%nat -> (j < n)%nat -> f i = f j -> i = j) ->
  (forall i, (i < n)%nat -> env (f i) = None) ->
  exists env',
    bind_types env (map f (seq 0 n)) (repeat ots_f32_rt n) = Some env' /\
    (forall i, (i < n)%nat -> env' (f i) = Some ots_f32_rt) /\
    (forall id, (forall i, (i < n)%nat -> id <> f i) -> env' id = env id).
Proof.
  intros f n.
  assert (Hgen : forall start len env,
    (forall i j, (start <= i < start + len)%nat -> (start <= j < start + len)%nat -> f i = f j -> i = j) ->
    (forall i, (start <= i < start + len)%nat -> env (f i) = None) ->
    exists env',
      bind_types env (map f (seq start len)) (repeat ots_f32_rt len) = Some env' /\
      (forall i, (start <= i < start + len)%nat -> env' (f i) = Some ots_f32_rt) /\
      (forall id, (forall i, (start <= i < start + len)%nat -> id <> f i) -> env' id = env id)).
  { intros start len; revert start; induction len as [|len IH]; intros start env Hinj Hfresh.
    - exists env; cbn; split; [reflexivity | split; [intros; lia | intros; reflexivity]].
    - cbn [seq map repeat bind_types]; unfold bind_type.
      rewrite (Hfresh start ltac:(lia)).
      destruct (IH (S start) (extend_type env (f start) ots_f32_rt)) as [env' [Hbind [Hhit Hmiss]]].
      + intros i j Hi Hj Heq; apply Hinj; lia.
      + intros i Hi; rewrite extend_type_neq; [apply Hfresh; lia | intro Heq; pose proof (Hinj i start ltac:(lia) ltac:(lia) Heq); lia].
      + exists env'; repeat split; [exact Hbind | | ].
        * intros i Hi. destruct (Nat.eq_dec i start) as [-> | Hne].
          -- rewrite Hmiss; [apply extend_type_same | intros j Hj Heq; pose proof (Hinj start j ltac:(lia) ltac:(lia) Heq); lia].
          -- apply Hhit; lia.
        * intros id Hid. rewrite Hmiss by (intros i Hi; apply Hid; lia).
          rewrite extend_type_neq by (apply Hid; lia); reflexivity. }
  intros env Hinj Hfresh.
  destruct (Hgen 0%nat n env) as [env' [H1 [H2 H3]]].
  - intros i j Hi Hj; apply Hinj; lia.
  - intros i Hi; apply Hfresh; lia.
  - exists env'; repeat split; [exact H1 | intros i Hi; apply H2; lia | intros id Hid; apply H3; intros i Hi; apply Hid; lia].
Qed.

Lemma bind_types_app : forall env ids1 tys1 ids2 tys2 mid fin,
  bind_types env ids1 tys1 = Some mid ->
  bind_types mid ids2 tys2 = Some fin ->
  bind_types env (ids1 ++ ids2) (tys1 ++ tys2) = Some fin.
Proof.
  intros env ids1; revert env; induction ids1 as [|id ids1 IH]; intros env [|ty tys1] ids2 tys2 mid fin H1 H2;
    cbn in H1; try discriminate.
  - injection H1 as <-; exact H2.
  - unfold bind_type in H1. destruct (env id) eqn:E; [discriminate|].
    cbn; unfold bind_type; rewrite E; eapply IH; eassumption.
Qed.

End DecodingFramework.

(** ** Tile geometry facts from [gt_validb] and [gt_print_tileb] *)
Section GeometryFacts.

Lemma ots_valid_tile_facts : forall s t limit,
  gt_validb s t = true ->
  gt_print_tileb limit t = true ->
  gt_batch_shift (gt_operands s) = false ->
  (0 < gt_lm t /\ gt_lm t <= 32 /\ 0 < gt_ln t /\ gt_ln t <= 32 /\ 0 < gt_wm t /\ 0 < gt_wn t /\
   0 < gt_tm t /\ gt_tm t mod 4 = 0 /\ gt_tm t <= 32 /\
   0 < gt_tn t /\ gt_tn t mod 4 = 0 /\ gt_tn t <= 32 /\
   0 < gt_bm t /\ 0 < gt_bn t /\ 0 < gt_bk t /\ gt_bk t <= 64 /\
   gt_bm t <= gt_rows_cap s /\ gt_bn t <= gt_columns s /\
   32 <= gt_threads t /\ gt_threads t <= 1024 /\
   gt_tm t * gt_tn t <= 128 /\
   0 < gt_grid s t)%nat.
Proof.
  intros s t limit Hv Hp Hops.
  unfold gt_validb in Hv; repeat rewrite Bool.andb_true_iff in Hv.
  destruct Hv as [[[[[[[[[[[[[[[[[Hlm Hlm32] Hwm] Hwn] Hwmlm] Hwnln] Htm0] Htm4] Htn0] Htn4] Hbm0] Hbmwm] Hbn0] Hbnwn] Hbk0] Hbmm] Hbnn] _].
  unfold gt_print_tileb in Hp; repeat rewrite Bool.andb_true_iff in Hp.
  destruct Hp as [[[[[[[[[[[[Hth_hi Hth_lo] _] _] _] _] _] _] _] _] _] Hbk_hi] Hna].
  apply Nat.ltb_lt in Hlm, Hwm, Hwn, Htm0, Htn0, Hbm0, Hbn0, Hbk0.
  apply Nat.eqb_eq in Hlm32, Htm4, Htn4.
  apply Nat.leb_le in Hbmm, Hbnn, Hth_hi, Hth_lo, Hbk_hi, Hna.
  assert (Htm_ge4 : (4 <= gt_tm t)%nat).
  { pose proof (Nat.div_mod (gt_tm t) 4 ltac:(lia)); lia. }
  assert (Htn_ge4 : (4 <= gt_tn t)%nat).
  { pose proof (Nat.div_mod (gt_tn t) 4 ltac:(lia)); lia. }
  assert (Htm_le : (gt_tm t <= 32)%nat) by nia.
  assert (Htn_le : (gt_tn t <= 32)%nat) by nia.
  assert (Hlm_le : (gt_lm t <= 32)%nat).
  { destruct (le_lt_dec (gt_lm t) 32); [lia|].
    pose proof (Nat.div_mod 32 (gt_lm t) ltac:(lia)).
    rewrite Nat.div_small in H by lia; rewrite Hlm32 in H; lia. }
  assert (Hln : (0 < gt_ln t /\ gt_ln t <= 32)%nat).
  { unfold gt_ln; split; [apply Nat.div_str_pos; lia | apply Nat.Div0.div_le_upper_bound; lia]. }
  assert (Hgrid : (0 < gt_grid s t)%nat).
  { unfold gt_grid, gt_tiles_m, gt_tiles_n; rewrite Hops.
    assert (Htn_pos : (0 < (gt_columns s + gt_bn t - 1) / gt_bn t)%nat) by (apply Nat.div_str_pos; lia).
    assert (Htm_pos : (0 < (gt_rows_cap s + gt_bm t - 1) / gt_bm t)%nat) by (apply Nat.div_str_pos; lia).
    nia. }
  repeat split; lia.
Qed.

End GeometryFacts.

(** ** Decoding of the epilogue graph (#1700) *)
Lemma decode_sb_binop_f32 : forall env id code a b,
  env a = Some ots_f32_rt -> env b = Some ots_f32_rt -> env id = None ->
  decode_normalized_instruction Index64 env (sb_binop id (ots_ep_binop_name code) sb_f32 a b) =
    Some (FloatingInstruction id (FloatBinary Binary32 NearestEven code) [a; b], extend_type env id ots_f32_rt).
Proof.
  intros env id code a b Ha Hb Hfresh.
  destruct code;
  unfold decode_normalized_instruction, decode_normalized_primitive, ots_ep_binop_name, sb_binop, sb_op, sb_prim, sb_f32;
  cbn; rewrite Ha, Hb; cbn; unfold check_primitive_instruction; cbn; rewrite Ha, Hb; cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_cmpf : forall env id p a b,
  env a = Some ots_f32_rt -> env b = Some ots_f32_rt -> env id = None ->
  decode_normalized_instruction Index64 env
    (sb_op id "arith.cmpf" [(a, sb_f32); (b, sb_f32)] [(id, sb_i1)] [("predicate", FloatingAttribute (FloatingPredicate p))]) =
    Some (FloatingInstruction id (FloatCompare Binary32 p) [a; b], extend_type env id ots_i1_rt).
Proof.
  intros env id p a b Ha Hb Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_op, sb_prim, sb_f32, sb_i1.
  cbn; rewrite Ha, Hb; cbn; unfold check_primitive_instruction; cbn; rewrite Ha, Hb; cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_select_f32 : forall env id c y n,
  env c = Some ots_i1_rt -> env y = Some ots_f32_rt -> env n = Some ots_f32_rt -> env id = None ->
  decode_normalized_instruction Index64 env (sb_select id sb_f32 c y n) =
    Some (FloatingInstruction id (FloatSelect Binary32) [c; y; n], extend_type env id ots_f32_rt).
Proof.
  intros env id c y n Hc Hy Hn Hfresh.
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_select, sb_op, sb_prim, sb_f32, sb_i1.
  cbn; rewrite Hc, Hy, Hn; cbn; unfold check_primitive_instruction; cbn; rewrite Hc, Hy, Hn; cbn; unfold bind_type; rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Lemma decode_sb_const_f32 : forall env id w,
  ote_raw_okb w = true -> env id = None ->
  decode_normalized_instruction Index64 env (sb_const_f32 id w) =
    Some (ots_s_const_f32 id w, extend_type env id ots_f32_rt).
Proof.
  intros env id w Hw Hfresh.
  assert (V : floating_raw_validb Binary32 w = true).
  { unfold ote_raw_okb in Hw; apply andb_true_iff in Hw as [H0 H1]; apply Z.leb_le in H0; apply Z.ltb_lt in H1.
    unfold floating_raw_validb; apply andb_true_iff; split; [apply Z.leb_le; lia | apply Z.ltb_lt; cbn; lia]. }
  unfold decode_normalized_instruction, decode_normalized_primitive, sb_const_f32, sb_op, sb_prim, sb_f32, check_primitive_instruction.
  unfold construct_code, construct_floating_instruction; cbn -[floating_raw_validb]; rewrite V.
  cbn; unfold check_primitive_instruction; cbn -[floating_raw_validb]; rewrite ?V; cbn; unfold bind_type.
  rewrite Hfresh; cbn; rewrite extend_type_same; reflexivity.
Qed.

Definition ots_ep_type (op : ote_op) : runtime_type := if ote_word_op op then ots_f32_rt else ots_i1_rt.
Definition ots_ep_none : ote_op := OteCompare FloatAlwaysFalse OteAcc OteAcc.

Lemma ots_ep_arg_typed : forall plan i j nlits pre o env,
  ote_operand_okb nlits pre o = true ->
  env (id_tail_res_acc (i * gt_tn (ots_tile plan) + j)) = Some ots_f32_rt ->
  env (id_e_row_base i + 7)%nat = Some ots_f32_rt ->
  (forall k, (k < nlits)%nat -> env (id_e_lit k) = Some ots_f32_rt) ->
  (forall m, (m < length pre)%nat -> env (id_e_ep i j m) = Some (ots_ep_type (nth m pre ots_ep_none))) ->
  env (ots_ep_arg plan i j o) = Some ots_f32_rt.
Proof.
  intros plan i j nlits pre o env Ok Hacc Hbias Hlit Htmp.
  destruct o as [| |k|m]; cbn [ots_ep_arg ote_operand_okb] in *; try assumption.
  - apply Hlit; apply Nat.ltb_lt; exact Ok.
  - apply andb_true_iff in Ok as [Lt Word]; apply Nat.ltb_lt in Lt.
    rewrite Htmp by exact Lt; unfold ots_ep_type, ots_ep_none; rewrite Word; reflexivity.
Qed.

Lemma ots_ep_code_decodes : forall plan i j nlits ops pre env,
  ote_graph_okb nlits pre ops = true ->
  (length pre + length ops <= 16)%nat -> (j < 32)%nat -> (i * gt_tn (ots_tile plan) + j < 2048)%nat -> (nlits <= 16)%nat ->
  env (id_tail_res_acc (i * gt_tn (ots_tile plan) + j)) = Some ots_f32_rt ->
  env (id_e_row_base i + 7)%nat = Some ots_f32_rt ->
  (forall k, (k < nlits)%nat -> env (id_e_lit k) = Some ots_f32_rt) ->
  (forall m, (m < length pre)%nat -> env (id_e_ep i j m) = Some (ots_ep_type (nth m pre ots_ep_none))) ->
  (forall m, (length pre <= m < 16)%nat -> env (id_e_ep i j m) = None) ->
  exists env',
    decodes_seq (ots_ep_code plan i j (length pre) ops) (ots_s_ep_code plan i j (length pre) ops) env env' /\
    (forall m, (m < length pre + length ops)%nat -> env' (id_e_ep i j m) = Some (ots_ep_type (nth m (pre ++ ops) ots_ep_none))) /\
    (forall id, (forall m, (length pre <= m < 16)%nat -> id <> id_e_ep i j m) -> env' id = env id).
Proof.
  intros plan i j nlits ops; induction ops as [|op rest IH]; intros pre env Ok Len Hj Hq Hnl Hacc Hbias Hlit Htmp Hfresh.
  - exists env; split; [apply decodes_seq_nil|]; split; [|intros; reflexivity].
    intros m Hm; rewrite app_nil_r; apply Htmp; cbn [length] in Hm; lia.
  - cbn [ote_graph_okb] in Ok; apply andb_true_iff in Ok as [OpOk RestOk].
    cbn [length] in Len.
    set (res := id_e_ep i j (length pre)).
    assert (Hres : env res = None) by (apply Hfresh; lia).
    set (env1 := extend_type env res (ots_ep_type op)).
    assert (Hdec : decode_normalized_instruction Index64 env (ots_ep_instruction plan i j (length pre) op) =
      Some (ots_s_ep_instruction plan i j (length pre) op, env1)).
    { unfold env1; destruct op as [code a b|a b c|p a b|c a b]; cbn [ots_ep_instruction ots_s_ep_instruction ots_ep_type ote_word_op];
        cbn [ote_op_okb] in OpOk; fold res.
      - apply andb_true_iff in OpOk as [Oa Ob].
        apply decode_sb_binop_f32; [eapply ots_ep_arg_typed; eassumption | eapply ots_ep_arg_typed; eassumption | exact Hres].
      - apply andb_true_iff in OpOk as [Oab Oc]; apply andb_true_iff in Oab as [Oa Ob].
        apply decode_sb_fma; [eapply ots_ep_arg_typed; eassumption | eapply ots_ep_arg_typed; eassumption | eapply ots_ep_arg_typed; eassumption | exact Hres].
      - apply andb_true_iff in OpOk as [Oa Ob].
        apply decode_sb_cmpf; [eapply ots_ep_arg_typed; eassumption | eapply ots_ep_arg_typed; eassumption | exact Hres].
      - apply andb_true_iff in OpOk as [Ocab Ob]; apply andb_true_iff in Ocab as [Oca Oa]; apply andb_true_iff in Oca as [Lt Cond].
        apply Nat.ltb_lt in Lt; apply negb_true_iff in Cond.
        apply decode_sb_select_f32; [| eapply ots_ep_arg_typed; eassumption | eapply ots_ep_arg_typed; eassumption | exact Hres].
        rewrite Htmp by exact Lt; unfold ots_ep_type; rewrite (nth_indep pre _ (OteBinary ComputeAdd OteAcc OteAcc)) by exact Lt.
        rewrite Cond; reflexivity. }
    assert (Hne : forall m, (m < 16)%nat -> m <> length pre -> id_e_ep i j m <> res).
    { intros m Hm Hneq E; unfold res, id_e_ep in E; lia. }
    destruct (IH (pre ++ [op]) env1 RestOk ltac:(rewrite length_app; cbn [length]; lia) Hj Hq Hnl) as [env' [Hrest [Htyped Hkeep]]].
    + unfold env1; rewrite extend_type_neq by (unfold res, id_e_ep, id_tail_res_acc; lia); exact Hacc.
    + unfold env1; rewrite extend_type_neq by (unfold res, id_e_ep, id_e_row_base; lia); exact Hbias.
    + intros k Hk; unfold env1; rewrite extend_type_neq by (unfold res, id_e_ep, id_e_lit; lia); apply Hlit, Hk.
    + intros m Hm; rewrite length_app in Hm; cbn [length] in Hm; unfold env1.
      destruct (Nat.eq_dec m (length pre)) as [-> | Hneq].
      * fold res; rewrite extend_type_same, app_nth2, Nat.sub_diag by lia; reflexivity.
      * rewrite extend_type_neq by (apply Hne; lia); rewrite app_nth1 by lia; apply Htmp; lia.
    + intros m Hm; rewrite length_app in Hm; cbn [length] in Hm; unfold env1.
      rewrite extend_type_neq by (apply Hne; lia); apply Hfresh; lia.
    + rewrite length_app in Hrest; cbn [length] in Hrest; rewrite Nat.add_1_r in Hrest.
      exists env'; split; [|split].
      * cbn [ots_ep_code ots_s_ep_code]; eapply decodes_seq_cons; [exact Hdec | exact Hrest].
      * intros m Hm; rewrite <- app_assoc in Htyped; apply Htyped; rewrite length_app; cbn [length] in Hm |- *; lia.
      * intros id Hid; rewrite Hkeep by (intros m Hm; apply Hid; rewrite length_app in Hm; cbn [length] in Hm; lia).
        unfold env1; apply extend_type_neq; apply Hid; lia.
Qed.

Lemma ots_last_nth : forall (l : list ote_op) d, l <> [] -> nth (List.length l - 1) l d = last l d.
Proof.
  induction l as [|a l IH]; intros d H; [congruence|].
  destruct l as [|b l]; [reflexivity|].
  specialize (IH d ltac:(discriminate)); cbn [List.length] in IH |- *.
  replace (S (S (List.length l)) - 1)%nat with (S (List.length l)) by lia.
  replace (S (List.length l) - 1)%nat with (List.length l) in IH by lia.
  exact IH.
Qed.

Lemma ots_ep_on_facts : forall plan ep cs, ots_ep_on plan = Some (ep, cs) ->
  ots_ep plan = Some ep /\ ots_conv plan = Some cs /\
  ote_graph_okb (List.length (ote_lits ep)) [] (ote_graph ep) = true /\
  (0 < List.length (ote_graph ep) <= 16)%nat /\
  ote_word_op (last (ote_graph ep) ots_ep_none) = true /\
  (List.length (ote_lits ep) <= 16)%nat /\
  (forall k, (k < List.length (ote_lits ep))%nat -> ote_raw_okb (nth k (ote_lits ep) 0) = true) /\
  0 <= ote_bias_extent ep < 2^62 /\
  ots_d_extent plan = ote_bias_extent ep.
Proof.
  intros plan ep cs On; destruct (ots_ep_on_some _ _ _ On) as [E [C Chk]].
  unfold ots_ep_checkb, ote_okb in Chk.
  apply andb_true_iff in Chk as [Chk Hhi]; apply andb_true_iff in Chk as [Chk Hlo].
  apply andb_true_iff in Chk as [Chk Hraw]; apply andb_true_iff in Chk as [Chk Hll].
  apply andb_true_iff in Chk as [Chk Hlast]; apply andb_true_iff in Chk as [Chk Hle].
  apply andb_true_iff in Chk as [Hg Hpos].
  apply Nat.ltb_lt in Hpos; apply Nat.leb_le in Hle; apply Nat.leb_le in Hll; apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi.
  rewrite forallb_forall in Hraw.
  refine (conj E (conj C (conj Hg (conj (conj Hpos Hle) (conj Hlast (conj Hll (conj _ (conj (conj Hlo Hhi) _)))))))).
  - intros k Hk; apply Hraw, nth_In, Hk.
  - unfold ots_d_extent; rewrite On; reflexivity.
Qed.

Lemma ots_lits_decodes : forall (g : nat -> Z) m n env,
  (n + m <= 16)%nat ->
  (forall k, (n <= k < n + m)%nat -> ote_raw_okb (g k) = true) ->
  (forall k, (n <= k < 16)%nat -> env (id_e_lit k) = None) ->
  exists env',
    decodes_seq (map (fun k => sb_const_f32 (id_e_lit k) (g k)) (seq n m))
                (map (fun k => ots_s_const_f32 (id_e_lit k) (g k)) (seq n m)) env env' /\
    (forall k, (n <= k < n + m)%nat -> env' (id_e_lit k) = Some ots_f32_rt) /\
    (forall id, (id < id_e_lit n \/ id_e_lit (n + m) <= id)%nat -> env' id = env id).
Proof.
  intros g m; induction m as [|m IH]; intros n env Hle Hok Hfresh.
  - exists env; split; [apply decodes_seq_nil|]; split; [intros; lia | intros; reflexivity].
  - set (env1 := extend_type env (id_e_lit n) ots_f32_rt).
    destruct (IH (S n) env1) as [env' [D [T F]]].
    + lia.
    + intros k Hk; apply Hok; lia.
    + intros k Hk; unfold env1; rewrite extend_type_neq by (unfold id_e_lit; lia); apply Hfresh; lia.
    + exists env'; split; [|split].
      * cbn [seq map]; eapply decodes_seq_cons; [apply decode_sb_const_f32; [apply Hok; lia | apply Hfresh; lia] | exact D].
      * intros k Hk; destruct (Nat.eq_dec k n) as [-> | Hne].
        -- rewrite F by (unfold id_e_lit; lia); unfold env1; apply extend_type_same.
        -- apply T; lia.
      * intros id Hid; rewrite F by (unfold id_e_lit in *; lia); unfold env1; apply extend_type_neq; unfold id_e_lit in *; lia.
Qed.

(** The decoded function properties: no visibility, known block [NT x 1 x 1]
    and known grid [grid x 1 x 1]. *)
Definition ots_properties (s : gt_shape) (t : gt_tile) : function_properties :=
  {| property_visibility := None;
     property_known_block := Some {| dim_x := Z.of_nat (gt_threads t); dim_y := 1; dim_z := 1 |};
     property_known_grid := Some {| dim_x := Z.of_nat (gt_grid s t); dim_y := 1; dim_z := 1 |} |}.

(** ** Phase-by-phase decoding proofs and main theorem *)
Lemma ots_id_bp_small : forall plan, (ots_id_bp plan < 100)%nat.
Proof. intros plan; unfold ots_id_bp, id_c_bp, id_c_bn; destruct (ots_btr plan); lia. Qed.

Section DecodeProof.
Variable plan : ots_plan.
Variable limit : nat.

Let s := ots_shape plan.
Let t := ots_tile plan.
Let BM := gt_bm t.
Let BN := gt_bn t.
Let BK := gt_bk t.
Let WM := gt_wm t.
Let WN := gt_wn t.
Let LM := gt_lm t.
Let LN := gt_ln t.
Let TM := gt_tm t.
Let TN := gt_tn t.
Let M := gt_rows_cap s.
Let N := gt_columns s.
Let P := gt_pitch s.
Let AP := gt_a_pitch t.
Let AKW := gt_akw t.
Let APR := gt_a_rows_per_pass t.
Let BW := gt_b_width t.
Let BQ := gt_b_rows_per_pass t.
Let ACOUNT := gt_a_count t.
Let NL := ots_nl t.
Let NA := ots_na t.
Let BT := ots_btr plan.
Let BP := ots_bp BT t.
Let Q := gt_b_pitch (gt_operands s).

Hypothesis Hvalid : gt_validb s t = true.
Hypothesis Hprint : gt_print_tileb limit t = true.
Hypothesis Hops : ots_layout_ok plan.
Hypothesis Hmask : gt_mask s = GtMaskNone.
Hypothesis Harith : gt_arith s = GtFma \/ gt_arith s = GtMulAdd.
Hypothesis Hsym : ots_symbol plan <> "".
Hypothesis Ha_ext : 0 <= ots_a_extent plan < 2^63.
Hypothesis Hb_ext : 0 <= ots_b_extent plan < 2^63.
Hypothesis Hc_ext : 0 <= ots_c_extent plan < 2^63.
Hypothesis HM_bound : Z.of_nat M < 2^30.
Hypothesis HN_bound : Z.of_nat N < 2^30.
Hypothesis HP_bound : Z.of_nat P < 2^30.
Hypothesis Hgrid_bound : Z.of_nat (gt_grid s t) < 2^31.
Hypothesis Hnl_bound : (NL <= 1024)%nat.

Let ta_rt := FloatingMemrefType Binary32 (ots_memref_constraints GlobalSpace (ots_a_extent plan)).
Let tb_rt := FloatingMemrefType Binary32 (ots_memref_constraints GlobalSpace (ots_b_extent plan)).
Let tc_rt := FloatingMemrefType Binary32 (ots_memref_constraints GlobalSpace (ots_c_extent plan)).
Let tas_rt := FloatingMemrefType Binary32 (ots_memref_constraints WorkgroupSpace (Z.of_nat (gt_a_scratch t))).
Let tbs_rt := FloatingMemrefType Binary32 (ots_memref_constraints WorkgroupSpace (Z.of_nat (ots_b_scratch BT t))).
Let td_rt := FloatingMemrefType Binary32 (ots_memref_constraints GlobalSpace (ots_d_extent plan)).

Lemma ots_facts :
  (0 < LM /\ LM <= 32 /\ 0 < LN /\ LN <= 32 /\ 0 < WM /\ 0 < WN /\
   0 < TM /\ TM mod 4 = 0 /\ TM <= 32 /\
   0 < TN /\ TN mod 4 = 0 /\ TN <= 32 /\
   0 < BM /\ 0 < BN /\ 0 < BK /\ BK <= 64 /\
   BM <= M /\ BN <= N /\
   32 <= gt_threads t /\ gt_threads t <= 1024 /\
   NA <= 128 /\
   0 < gt_grid s t)%nat.
Proof. exact (ots_valid_tile_facts s t limit Hvalid Hprint (ots_layout_shift plan Hops)). Qed.

Lemma nat_div_le_self : forall a b : nat, (a / b <= a)%nat.
Proof.
  intros a [|b]; [cbn; lia | apply Nat.Div0.div_le_upper_bound; cbn; lia].
Qed.

Lemma nat_mul_Z_bound : forall (a b : nat) (A B : Z),
  Z.of_nat a <= A -> Z.of_nat b <= B -> Z.of_nat (a * b) <= A * B.
Proof. intros a b A B Ha Hb; rewrite Nat2Z.inj_mul; nia. Qed.

Lemma ots_as_ext : 0 <= Z.of_nat (gt_a_scratch t) < 2^63.
Proof.
  pose proof ots_facts as Hf.
  unfold gt_a_scratch, gt_a_pitch, gt_apad.
  assert (H1 : Z.of_nat (gt_bk t * (gt_bm t + 4)) <= 64 * (2^30 + 4))
    by (apply nat_mul_Z_bound; unfold BK, BM, M in *; lia).
  rewrite Nat2Z.inj_mul in *; lia.
Qed.

Lemma ots_bp_bound : (BP <= N + 4)%nat.
Proof.
  pose proof ots_facts as Hf; unfold BP, ots_bp, BT.
  destruct (Bool.bool_dec (ots_btr plan) true) as [Bt|Bt%Bool.not_true_is_false]; rewrite Bt; unfold BN, N in *; lia.
Qed.

Lemma ots_bs_ext : 0 <= Z.of_nat (ots_b_scratch BT t) < 2^63.
Proof.
  pose proof ots_facts as Hf; pose proof ots_bp_bound as Hbp.
  unfold ots_b_scratch; fold BP.
  assert (H1 : Z.of_nat (gt_bk t * BP) <= 64 * (2^30 + 4))
    by (apply nat_mul_Z_bound; unfold BK, BN, N in *; lia).
  rewrite Nat2Z.inj_mul in *; lia.
Qed.

(** The pitch [Q] of a transposed [B]. *)
Lemma ots_q_bound : BT = true -> Z.of_nat Q < 2^30.
Proof.
  intros Bt; destruct (ots_layout_bt plan Hops Bt) as (_ & _ & _ & _ & Hq & _); exact Hq.
Qed.

Lemma ots_const_bound_nat : forall n : nat,
  Z.of_nat n < 2^64 -> 0 <= Z.of_nat n < 2^64.
Proof. intros n Hn; lia. Qed.

(** Bound helper for prologue/fetch/load index constants. *)
Lemma nat_mod_le_self : forall a b : nat, (a mod b <= a)%nat.
Proof.
  intros a [|b]; [cbn; lia | apply Nat.Div0.mod_le].
Qed.

Lemma ots_a_offsets_bound : forall q : nat, (q < ACOUNT)%nat ->
  0 <= Z.of_nat (ots_a_row t q * APR * P + ots_a_group t q * AKW) < 2^64 /\
  0 <= Z.of_nat (BK + ots_a_row t q * APR * P + ots_a_group t q * AKW) < 2^64 /\
  0 <= Z.of_nat (ots_a_group t q * AKW) < 2^64 /\
  0 <= Z.of_nat (BK + ots_a_group t q * AKW) < 2^64 /\
  0 <= Z.of_nat (ots_a_row t q * APR + ots_a_group t q * AKW * AP) < 2^64.
Proof.
  intros q Hq.
  pose proof ots_facts as Hf.
  assert (Hbk : (BK <= 64)%nat) by lia.
  assert (Hth : (gt_threads t <= 1024)%nat) by lia.
  assert (Hq_le : (q < 1024)%nat) by (unfold NL, ots_nl, ACOUNT in *; lia).
  assert (Hap : (AP <= M + 4)%nat) by (unfold AP, gt_a_pitch, gt_apad; lia).
  assert (Hakw : (AKW <= 64)%nat) by (unfold AKW, gt_akw; destruct (Nat.eqb _ 0); lia).
  assert (Hapr : (APR <= 1024)%nat) by (unfold APR, gt_a_rows_per_pass; pose proof (nat_div_le_self (gt_threads t) (gt_akw t)); lia).
  assert (Harow : (ots_a_row t q <= q)%nat) by (unfold ots_a_row; apply nat_div_le_self).
  assert (Hagroup : (ots_a_group t q <= q)%nat) by (unfold ots_a_group; apply nat_mod_le_self).
  assert (H1 : Z.of_nat (ots_a_row t q * APR) <= 1024 * 1024) by (apply nat_mul_Z_bound; lia).
  assert (H2 : Z.of_nat (ots_a_group t q * AKW) <= 1024 * 64) by (apply nat_mul_Z_bound; lia).
  assert (H3 : Z.of_nat (ots_a_row t q * APR * P) <= 1024 * 1024 * 2^30) by (apply nat_mul_Z_bound; lia).
  assert (H4 : Z.of_nat (ots_a_group t q * AKW * AP) <= 1024 * 64 * (2^30 + 4)) by (apply nat_mul_Z_bound; lia).
  repeat split; lia.
Qed.

Lemma ots_b_offsets_bound6 : forall j : nat, (j < gt_b_count t)%nat ->
  0 <= Z.of_nat (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) < 2^64 /\
  0 <= Z.of_nat (ots_kstep BT t N + ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) < 2^64 /\
  0 <= Z.of_nat (ots_b_koff BT t j) < 2^64 /\
  0 <= Z.of_nat (BK + ots_b_koff BT t j) < 2^64 /\
  0 <= Z.of_nat (ots_b_koff BT t j * BP + ots_b_coff BT t j) < 2^64 /\
  0 <= Z.of_nat (ots_b_coff BT t j) < 2^64.
Proof.
  intros j Hj.
  pose proof ots_facts as Hf.
  pose proof ots_q_bound as Hq_b.
  unfold BP, ots_bp, ots_b_lin, ots_kstep, ots_b_koff, ots_b_coff; fold BK BN BQ BW.
  unfold BT in Hq_b |- *; destruct (Bool.bool_dec (ots_btr plan) true) as [Bt|Bt%Bool.not_true_is_false]; rewrite Bt.
  { specialize (Hq_b Bt).
    assert (Hth : (gt_threads t <= 1024)%nat) by lia.
    assert (Hj_le : (j < 1024)%nat) by (unfold NL, ots_nl in *; lia).
    assert (Hakw : (AKW <= 64)%nat) by (unfold AKW, gt_akw; destruct (Nat.eqb _ 0); lia).
    assert (Hg : (j mod ots_bt_groups t <= j)%nat) by apply nat_mod_le_self.
    assert (Hc : (j / ots_bt_groups t <= j)%nat) by apply nat_div_le_self.
    assert (Hr : (ots_bt_cols t <= 1024)%nat)
      by (unfold ots_bt_cols; pose proof (nat_div_le_self (gt_threads t) (gt_akw t)); lia).
    assert (H1 : Z.of_nat (j mod ots_bt_groups t * AKW) <= 1024 * 64) by (apply nat_mul_Z_bound; lia).
    assert (H2 : Z.of_nat (j / ots_bt_groups t * ots_bt_cols t) <= 1024 * 1024) by (apply nat_mul_Z_bound; lia).
    assert (H3 : Z.of_nat (j / ots_bt_groups t * ots_bt_cols t * Q) <= 1024 * 1024 * 2^30)
      by (apply nat_mul_Z_bound; lia).
    assert (H4 : Z.of_nat (j mod ots_bt_groups t * AKW * (BN + 4)) <= 1024 * 64 * (2^30 + 4))
      by (apply nat_mul_Z_bound; unfold BN, N in *; lia).
    fold AKW Q; repeat split; rewrite ?Nat2Z.inj_add; lia. }
  assert (Hbk : (BK <= 64)%nat) by lia.
  assert (Hbn : (BN <= N)%nat) by lia.
  assert (Hth : (gt_threads t <= 1024)%nat) by lia.
  assert (Hj_le : (j < 1024)%nat) by (unfold NL, ots_nl in *; lia).
  assert (Hbw : (BW <= 1024)%nat)
    by (unfold BW, gt_b_width; pose proof (Nat.divide_pos_le _ (gt_threads t) ltac:(lia) (Nat.gcd_divide_l (gt_threads t) (gt_bn t))); lia).
  assert (Hbq : (BQ <= 1024)%nat) by (unfold BQ, gt_b_rows_per_pass; pose proof (nat_div_le_self (gt_threads t) (gt_b_width t)); lia).
  assert (Hbrow : (ots_b_row t j <= j)%nat) by (unfold ots_b_row; apply nat_div_le_self).
  assert (Hbstrip : (ots_b_strip t j <= j)%nat) by (unfold ots_b_strip; apply nat_mod_le_self).
  assert (H1 : Z.of_nat (ots_b_row t j * BQ) <= 1024 * 1024) by (apply nat_mul_Z_bound; lia).
  assert (H2 : Z.of_nat (ots_b_strip t j * BW) <= 1024 * 1024) by (apply nat_mul_Z_bound; lia).
  assert (H3 : Z.of_nat (ots_b_row t j * BQ * N) <= 1024 * 1024 * 2^30) by (apply nat_mul_Z_bound; lia).
  assert (H4 : Z.of_nat (ots_b_row t j * BQ * BN) <= 1024 * 1024 * 2^30) by (apply nat_mul_Z_bound; lia).
  assert (H5 : Z.of_nat (BK * N) <= 64 * 2^30) by (apply nat_mul_Z_bound; lia).
  repeat split; lia.
Qed.

Lemma ots_b_offsets_bound : forall j : nat, (j < gt_b_count t)%nat ->
  0 <= Z.of_nat (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) < 2^64 /\
  0 <= Z.of_nat (ots_kstep BT t N + ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) < 2^64 /\
  0 <= Z.of_nat (ots_b_koff BT t j) < 2^64 /\
  0 <= Z.of_nat (BK + ots_b_koff BT t j) < 2^64 /\
  0 <= Z.of_nat (ots_b_koff BT t j * BP + ots_b_coff BT t j) < 2^64.
Proof. intros j Hj; destruct (ots_b_offsets_bound6 j Hj) as (A & B & C & D & E & _); repeat split; tauto. Qed.

Lemma ots_b_column_bound : forall j : nat, (j < gt_b_count t)%nat -> 0 <= Z.of_nat (ots_b_coff BT t j) < 2^64.
Proof. intros j Hj; destruct (ots_b_offsets_bound6 j Hj) as [_ [_ [_ [_ [_ H]]]]]; exact H. Qed.

(** Base environment invariant after [ots_setup]. *)
Record ots_env_base (env : type_environment) : Prop := {
  eb_a : env (ots_view_a plan) = Some ta_rt;
  eb_b : env (ots_view_b plan) = Some tb_rt;
  eb_c : env (ots_id_c plan) = Some tc_rt;
  eb_rows : env (ots_id_rows plan) = Some ots_ix_rt;
  eb_count : env id_count = Some ots_ix_rt;
  eb_as : env id_as = Some tas_rt;
  eb_bs : env id_bs = Some tbs_rt;
  eb_zero : env id_zero = Some ots_ix_rt;
  eb_one : env id_one = Some ots_ix_rt;
  eb_two : env id_two = Some ots_ix_rt;
  eb_fz : env id_fz = Some ots_f32_rt;
  eb_c_bk : env id_c_bk = Some ots_ix_rt;
  eb_c_bn : env id_c_bn = Some ots_ix_rt;
  eb_c_n : env id_c_n = Some ots_ix_rt;
  eb_c_ap : env id_c_ap = Some ots_ix_rt;
  eb_c_bkap : env id_c_bkap = Some ots_ix_rt;
  eb_c_bkbn : env id_c_bkbn = Some ots_ix_rt;
  eb_c_bkn : env id_c_bkn = Some ots_ix_rt;
  eb_c_bp : env (ots_id_bp plan) = Some ots_ix_rt;
  eb_row0 : env id_row0 = Some ots_ix_rt;
  eb_col0 : env id_col0 = Some ots_ix_rt;
  eb_rowb : env id_rowb = Some ots_ix_rt;
  eb_colb : env id_colb = Some ots_ix_rt;
  eb_wm : env id_wm = Some ots_ix_rt;
  eb_wn : env id_wn = Some ots_ix_rt;
  eb_lm4 : env id_lm4 = Some ots_ix_rt;
  eb_ln4 : env id_ln4 = Some ots_ix_rt;
  eb_ak : env id_ak = Some ots_ix_rt;
  eb_bk : env id_bk = Some ots_ix_rt;
  eb_bcol : env id_bcol = Some ots_ix_rt;
  eb_aidx : env id_aidx = Some ots_ix_rt;
  eb_bidx : env id_bidx = Some ots_ix_rt;
  eb_as0 : env id_as0 = Some ots_ix_rt;
  eb_bs0 : env id_bs0 = Some ots_ix_rt;
  eb_fa0 : env id_fa0 = Some ots_ix_rt;
  eb_fb0 : env id_fb0 = Some ots_ix_rt;
  eb_full : env id_full = Some ots_ix_rt;
  eb_rem : env id_rem = Some ots_ix_rt;
  eb_nm : env id_nm = Some ots_ix_rt;
  eb_conv : ots_conv plan <> None -> forall id, (id_c_cxb < id <= id_c_kdd)%nat \/ id = id_cxb -> env id = Some ots_ix_rt;
  eb_oc : ots_conv plan <> None -> env id_c_oc = Some ots_ix_rt;
  eb_d : ots_ep_on plan <> None -> env id_d = Some td_rt
}.

Lemma ots_env_base_preserve : forall env1 env2,
  ots_env_base env1 ->
  (forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs -> env2 id = env1 id) ->
  ots_env_base env2.
Proof.
  intros env1 env2 H Hsame; pose proof (ots_views_small plan) as Views.
  assert (Bp_small : (ots_id_bp plan < 100)%nat) by (unfold ots_id_bp, id_c_bp, id_c_bn; destruct (Bool.bool_dec (ots_btr plan) true) as [Bt|Bt%Bool.not_true_is_false]; rewrite Bt; lia).
  constructor; [.. | intros Conv id Hid; rewrite Hsame by (unfold id_c_cxb, id_c_kdd, id_cxb in Hid; lia); apply (eb_conv _ H Conv id Hid)
    | intros Conv; rewrite Hsame by (unfold id_c_oc; lia); apply (eb_oc _ H Conv)
    | intros On; rewrite Hsame by (unfold id_d; lia); apply (eb_d _ H On)];
    rewrite Hsame by (unfold id_a, id_b, id_c, id_rows, id_count, id_as, id_bs,
    id_zero, id_one, id_two, id_fz, id_c_bk, id_c_bn, id_c_n, id_c_ap, id_c_bkap, id_c_bkbn, id_c_bkn,
    id_row0, id_col0, id_rowb, id_colb, id_wm, id_wn, id_lm4, id_ln4, id_ak, id_bk, id_bcol,
    id_aidx, id_bidx, id_as0, id_bs0, id_fa0, id_fb0, id_full, id_rem, id_nm; ots_id_facts; lia);
    apply H.
Qed.

Lemma ots_env_base_extend : forall env id ty,
  ots_env_base env ->
  (100 <= id)%nat -> id <> id_as -> id <> id_bs ->
  ots_env_base (extend_type env id ty).
Proof.
  intros env id ty Hb Hge Hnas Hnbs.
  eapply ots_env_base_preserve; [exact Hb | intros other Hlo; apply extend_type_neq; lia].
Qed.

Lemma ots_extend_neq_bool : forall env id ty other,
  Nat.eqb other id = false -> extend_type env id ty other = env other.
Proof. intros env id ty other H; unfold extend_type; rewrite H; reflexivity. Qed.

Ltac split_and := repeat (match goal with |- _ /\ _ => split end).

(** Helper tactic for stepping through a single instruction in [decodes_seq]. *)
Ltac ots_ext_lookup :=
  repeat (first [ apply extend_type_same
                | rewrite ots_extend_neq_bool by reflexivity
                | rewrite extend_type_neq by (unfold id_a, id_b, id_c, id_rows, id_count, id_as, id_bs,
                    id_zero, id_one, id_two, id_fz, id_c32, id_c4, id_c_tiles_n, id_c_bm, id_c_bn, id_c_bk,
                    id_c_m_sub_bm, id_c_n_sub_bn, id_c_warps_n, id_c_wm, id_c_wn, id_c_ln, id_c_akw, id_c_bw,
                    id_c_p, id_c_n, id_c_ap, id_c_bkap, id_c_bkbn, id_c_bkn, id_c_q, id_c_bp,
                    id_tid, id_tile, id_trow, id_tcol, id_row0, id_col0, id_rowb_cmp, id_rowb, id_colb_cmp, id_colb,
                    id_warp, id_lane, id_wq, id_wr, id_wm, id_wn, id_lm, id_ln, id_ak, id_ar, id_bn, id_bk,
                    id_arow, id_arowp, id_aidx, id_bkn_off, id_bcol, id_bidx, id_asak, id_as0, id_bsbk, id_bs0,
                    id_lm4, id_fa0, id_ln4, id_fb0, id_full, id_rem, id_nm_cmp, id_nm_sub, id_nm,
                    id_c_oc, id_c_cxb, id_c_ow, id_c_dw, id_c_owh, id_c_dh, id_c_kw, id_c_kdw, id_c_kwh, id_c_kdh,
                    id_c_taps, id_c_kdd, id_wrow, id_batch, id_cxb, id_d, id_bin, id_c_rb, id_c_sb, id_bbq, id_bbat,
                    id_main_t, id_m_par, id_m_ao, id_m_bo, id_m_nao, id_m_nbo, id_m_next, id_m_next_ok,
                    id_m_fa, id_m_fb, id_m_next_k, id_m_next_kn, id_m_next_aidx, id_m_next_bidx,
                    id_m_next_ak, id_m_next_bk,
                    id_t_par, id_t_ao, id_t_bo, id_t_fa, id_t_fb, id_tail_k, id_t_ka, id_t_kb, id_t_fka, id_t_fkb,
                    id_e_sr0, id_e_srl, id_e_sc0, id_e_scl, id_c_ep, id_rows_ep; ots_id_facts; lia) ]).

(** Extents of the constants of a convolution. *)
Lemma ots_conv_constants : forall cs, ots_conv plan = Some cs ->
  Z.of_nat (oc_terms cs) < 2^30 /\ Z.of_nat (oc_out_channels cs) < 2^31 /\
  Z.of_nat (oc_in_channels cs * oc_plane cs) < 2^31 /\
  Z.of_nat (oc_out_w cs) < 2^31 /\ Z.of_nat (oc_width cs - oc_out_w cs) < 2^31 /\
  Z.of_nat (oc_out_w cs * oc_out_h cs) < 2^31 /\
  Z.of_nat (oc_height cs * oc_width cs - oc_out_h cs * oc_width cs) < 2^31 /\
  Z.of_nat (oc_kernel_w cs) < 2^31 /\ Z.of_nat (oc_width cs - oc_kernel_w cs) < 2^31 /\
  Z.of_nat (oc_kernel_w cs * oc_kernel_h cs) < 2^31 /\
  Z.of_nat (oc_height cs * oc_width cs - oc_kernel_h cs * oc_width cs) < 2^31 /\
  Z.of_nat (oc_taps cs) < 2^31 /\ Z.of_nat (oc_plane cs - oc_kernel_d cs * (oc_height cs * oc_width cs)) < 2^31.
Proof.
  intros cs Conv; pose proof Hops as Layout; unfold ots_layout_ok in Layout; rewrite Conv in Layout.
  assert (Terms : P = oc_terms cs) by (unfold P, s; rewrite (oco_shape _ _ Layout); reflexivity).
  rewrite <- Terms; split; [exact HP_bound|]; split; [exact (oco_rows _ _ Layout)|].
  exact (ots_conv_sizes cs _ Layout).
Qed.


(** *** Phase 1: Setup *)
Lemma ots_setup_decodes : forall env0,
  env0 (ots_view_a plan) = Some ta_rt ->
  env0 (ots_view_b plan) = Some tb_rt ->
  env0 (ots_id_c plan) = Some tc_rt ->
  env0 (ots_id_rows plan) = Some ots_ix_rt ->
  (ots_conv plan = None -> env0 (ots_count_param plan) = Some ots_ix_rt) ->
  (ots_ep_on plan <> None -> env0 id_d = Some td_rt) ->
  env0 id_as = Some tas_rt ->
  env0 id_bs = Some tbs_rt ->
  (forall id, (10 <= id)%nat -> id <> id_as -> id <> id_bs -> env0 id = None) ->
  exists env1,
    decodes_seq (ots_setup plan) (ots_s_setup plan) env0 env1 /\
    ots_env_base env1 /\
    (forall id, (100 <= id)%nat -> id <> id_as -> id <> id_bs -> env1 id = None).
Proof.
  intros env0 Ha Hb Hc Hrows Hcount Hd Has Hbs Hfresh.
  pose proof ots_facts as Hf.
  assert (Htiles_n : 0 <= Z.of_nat (gt_tiles_n s t) < 2^64)
    by (unfold gt_tiles_n; pose proof (nat_div_le_self (gt_columns s + gt_bn t - 1) (gt_bn t)); lia).
  assert (Hwarps_n : 0 <= Z.of_nat (gt_warps_n t) < 2^64)
    by (unfold gt_warps_n; pose proof (nat_div_le_self (gt_bn t) (gt_wn t)); lia).
  assert (Hwm_b : 0 <= Z.of_nat WM < 2^64).
  { unfold WM. assert (gt_wm t <= gt_bm t)%nat.
    { unfold gt_validb in Hvalid; repeat rewrite Bool.andb_true_iff in Hvalid.
      destruct Hvalid as [[[[[[[_ H] _] _] _] _] _] _].
      destruct (le_lt_dec (gt_wm t) (gt_bm t)); [lia|].
      pose proof (Nat.div_mod (gt_bm t) (gt_wm t) ltac:(lia)).
      rewrite Nat.div_small in H0 by lia.
      apply Nat.eqb_eq in H; lia. } lia. }
  assert (Hwn_b : 0 <= Z.of_nat WN < 2^64).
  { unfold WN. assert (gt_wn t <= gt_bn t)%nat.
    { unfold gt_validb in Hvalid; repeat rewrite Bool.andb_true_iff in Hvalid.
      destruct Hvalid as [[[[[_ H] _] _] _] _].
      destruct (le_lt_dec (gt_wn t) (gt_bn t)); [lia|].
      pose proof (Nat.div_mod (gt_bn t) (gt_wn t) ltac:(lia)).
      rewrite Nat.div_small in H0 by lia.
      apply Nat.eqb_eq in H; lia. } lia. }
  assert (Hln_b : 0 <= Z.of_nat LN < 2^64) by (unfold LN, gt_ln; pose proof (nat_div_le_self 32 (gt_lm t)); lia).
  assert (Hakw_b : 0 <= Z.of_nat AKW < 2^64) by (unfold AKW, gt_akw; destruct (Nat.eqb _ 0); lia).
  assert (Hbw_b : 0 <= Z.of_nat BW < 2^64)
    by (unfold BW, gt_b_width; pose proof (Nat.divide_pos_le _ (gt_threads t) ltac:(lia) (Nat.gcd_divide_l (gt_threads t) (gt_bn t))); lia).
  assert (Hap_b : 0 <= Z.of_nat AP < 2^64) by (unfold AP, gt_a_pitch, gt_apad; lia).
  assert (Hbkap_b : 0 <= Z.of_nat (BK * AP) < 2^64)
    by (assert (Z.of_nat (BK * AP) <= 64 * (2^30 + 4)) by (apply nat_mul_Z_bound; unfold AP, gt_a_pitch, gt_apad; lia); lia).
  pose proof ots_bp_bound as Hbp.
  assert (Hbkbn_b : 0 <= Z.of_nat (BK * BP) < 2^64)
    by (assert (Z.of_nat (BK * BP) <= 64 * (2^30 + 4)) by (apply nat_mul_Z_bound; lia); lia).
  assert (Hbkn_b : 0 <= Z.of_nat (ots_kstep BT t N) < 2^64)
    by (unfold ots_kstep, BT; destruct (Bool.bool_dec (ots_btr plan) true) as [Bt|Bt%Bool.not_true_is_false]; rewrite Bt; [|assert (Z.of_nat (BK * N) <= 64 * 2^30) by (apply nat_mul_Z_bound; lia)]; fold BK; lia).
  assert (Hbp_b : 0 <= Z.of_nat BP < 2^64) by lia.
  assert (Hq_b : BT = true -> 0 <= Z.of_nat (gt_b_pitch (gt_operands s)) < 2^64) by (intros Bt; pose proof (ots_q_bound Bt); unfold Q in *; lia).
  assert (Hrb_b : forall rb, ots_conv plan = None -> gt_batch_rows (gt_operands s) = S rb ->
    0 <= Z.of_nat (S rb) < 2^64 /\ 0 <= Z.of_nat (gt_batch_stride (gt_operands s)) < 2^64).
  { intros rb Conv Rb; pose proof (ots_gemm_batch_constants plan Hops (gt_validb_geometry s t Hvalid) rb Conv Rb) as [C1 C2];
    fold s in C1, C2; lia. }
  Ltac ots_setup_steps Hfresh Htiles_n Hwarps_n Hwm_b Hwn_b Hln_b Hakw_b Hbw_b Hap_b Hbkap_b Hbkbn_b Hbkn_b :=
    repeat (eapply decodes_seq_cons;
      [ first [ apply decode_sb_const_idx;
                  [ first [ lia | exact Htiles_n | exact Hwarps_n | exact Hwm_b | exact Hwn_b
                          | exact Hln_b | exact Hakw_b | exact Hbw_b | exact Hap_b
                          | exact Hbkap_b | exact Hbkbn_b | exact Hbkn_b ]
                  | ots_ext_lookup; apply Hfresh; unfold id_as, id_bs,
                      id_zero, id_one, id_two, id_fz, id_c32, id_c4, id_c_tiles_n, id_c_bm, id_c_bn, id_c_bk,
                      id_c_m_sub_bm, id_c_n_sub_bn, id_c_warps_n, id_c_wm, id_c_wn, id_c_ln, id_c_akw, id_c_bw,
                      id_c_p, id_c_n, id_c_ap, id_c_bkap, id_c_bkbn, id_c_bkn, id_c_q, id_c_bp,
                      id_c_oc, id_c_cxb, id_c_ow, id_c_dw, id_c_owh, id_c_dh, id_c_kw, id_c_kdw, id_c_kwh, id_c_kdh,
                      id_c_taps, id_c_kdd, id_count, id_c_rb, id_c_sb; lia ]
              | apply decode_sb_const_f32_zero;
                  ots_ext_lookup; apply Hfresh; unfold id_as, id_bs, id_fz; lia
              | apply decode_sb_query;
                  [ reflexivity
                  | ots_ext_lookup; apply Hfresh; unfold id_as, id_bs, id_tid, id_tile; lia ]
              | apply decode_sb_idx_binop;
                  [ reflexivity
                  | ots_ext_lookup; try assumption
                  | ots_ext_lookup; try assumption
                  | ots_ext_lookup; apply Hfresh; unfold id_as, id_bs,
                      id_trow, id_tcol, id_row0, id_col0, id_warp, id_lane, id_wq, id_wr, id_wm, id_wn,
                      id_lm, id_ln, id_ak, id_ar, id_bn, id_bk, id_arow, id_arowp, id_aidx, id_bkn_off,
                      id_bcol, id_bidx, id_asak, id_as0, id_bsbk, id_bs0, id_lm4, id_fa0, id_ln4, id_fb0,
                      id_full, id_rem, id_nm_sub, id_wrow, id_batch, id_cxb, id_bin, id_bbq, id_bbat; lia ]
              | apply decode_sb_cmpi;
                  [ ots_ext_lookup; try assumption
                  | ots_ext_lookup; try assumption
                  | ots_ext_lookup; apply Hfresh; unfold id_as, id_bs, id_rowb_cmp, id_colb_cmp, id_nm_cmp; lia ]
              | apply decode_sb_select_idx;
                  [ ots_ext_lookup; try assumption
                  | ots_ext_lookup; try assumption
                  | ots_ext_lookup; try assumption
                  | ots_ext_lookup; apply Hfresh; unfold id_as, id_bs, id_rowb, id_colb, id_nm; lia ] ] | ]).
  Ltac ots_setup_finish :=
    lazymatch goal with Fresh : forall id, (10 <= id)%nat -> id <> id_as -> id <> id_bs -> ?env id = None |- _ =>
    split;
    [ constructor;
      [ repeat rewrite extend_type_neq by (apply Nat.lt_neq; eapply Nat.lt_le_trans; [eassumption | apply Nat.leb_le; reflexivity]); assumption
      | repeat rewrite extend_type_neq by (apply Nat.lt_neq; eapply Nat.lt_le_trans; [eassumption | apply Nat.leb_le; reflexivity]); assumption
      | .. ]; [try (unfold ots_id_bp; match goal with B : ots_btr plan = _ |- _ => rewrite B end; cbv beta iota); ots_ext_lookup; try assumption .. | | | ]
    | intros id Hge Hnas Hnbs; ots_ext_lookup; apply Fresh; lia ]
    end.
  unfold ots_setup, ots_s_setup, ots_count_setup, ots_s_count_setup, ots_row_setup, ots_s_row_setup,
    ots_bidx_setup, ots_s_bidx_setup, sdb_split_bound, sb_minui, ots_s_minui, sb_divui, sb_remui, sb_muli, sb_addi, sb_subi,
    ots_b_split_rem, ots_s_b_split_rem, ots_b_split_div, ots_s_b_split_div, ots_bt_consts, ots_s_bt_consts,
    ots_b_column_setup, ots_s_b_column_setup, ots_b_inner_id, ots_id_bp;
    fold s t BM BN BK WM WN LM LN TM TN M N P AP AKW APR BW BQ.
  unfold BP, BT in Hbkbn_b, Hbkn_b, Hbp_b, Hq_b.
  destruct (ots_views_small plan) as [Hviews_a Hviews_b].
  destruct (ots_conv plan) as [cs|] eqn:Conv.
  - assert (Bt : ots_btr plan = false) by (unfold ots_btr; rewrite Conv; reflexivity).
    rewrite Bt in Hbkbn_b, Hbkn_b, Hbp_b; rewrite Bt; cbn [app]; rewrite ?tc_fast_z_spec.
    destruct (ots_conv_constants cs Conv) as [K1 [K2 [K3 [K4 [K5 [K6 [K7 [K8 [K9 [K10 [K11 [K12 K13]]]]]]]]]]]].
    eexists; split.
    + ots_setup_steps Hfresh Htiles_n Hwarps_n Hwm_b Hwn_b Hln_b Hakw_b Hbw_b Hap_b Hbkap_b Hbkbn_b Hbkn_b.
      apply decodes_seq_nil.
    + ots_setup_finish.
      * intros _ id Hid.
        assert (Cases : In id [83; 84; 85; 86; 87; 88; 89; 90; 91; 92; 95]%nat)
          by (unfold id_c_cxb, id_c_kdd, id_cxb in Hid; cbn [In]; lia).
        cbn [In] in Cases; repeat (destruct Cases as [<- | Cases]; [ots_ext_lookup|]); destruct Cases.
      * intros _; ots_ext_lookup.
      * intros On; ots_ext_lookup; apply Hd, On.
  - destruct (Bool.bool_dec (ots_btr plan) true) as [Bt|Bt%Bool.not_true_is_false]; rewrite Bt; rewrite Bt in Hbkbn_b, Hbkn_b, Hbp_b; try specialize (Hq_b Bt);
      cbn [app]; rewrite ?tc_fast_z_spec;
    try (match goal with B : ots_btr plan = true |- _ =>
      destruct (ots_layout_bt plan Hops B) as (_ & _ & Rb0 & _); fold s in Rb0; rewrite Rb0 end);
    destruct (gt_batch_rows (gt_operands s)) as [|rb] eqn:Rb; cbn [app];
      try destruct (Hrb_b rb ltac:(first [reflexivity | assumption]) eq_refl) as [Hrb_c Hsb_c];
    (eexists; split;
    [ eapply decodes_seq_cons; [apply decode_sb_const_idx; [lia | apply Hfresh; unfold id_as, id_bs, id_zero; lia] |];
      (* The copy of the count parameter. *)
      eapply decodes_seq_cons; [apply decode_sb_idx_binop;
        [ reflexivity
        | rewrite extend_type_neq by (pose proof (ots_count_param_small plan); unfold id_zero; lia); exact (Hcount eq_refl)
        | apply extend_type_same
        | rewrite extend_type_neq by (unfold id_zero, id_count; lia); apply Hfresh; unfold id_as, id_bs, id_count; lia ] |];
      ots_setup_steps Hfresh Htiles_n Hwarps_n Hwm_b Hwn_b Hln_b Hakw_b Hbw_b Hap_b Hbkap_b Hbkbn_b Hbkn_b;
      apply decodes_seq_nil
    | ots_setup_finish;
      first [ intros Some_conv; exfalso; apply Some_conv; exact Conv
            | intros On; exfalso; apply On; unfold ots_ep_on; rewrite Conv; destruct (ots_ep plan); reflexivity ] ]).
Qed.

(** *** Address code of a staged word of [B] *)
Lemma ots_b_address_decodes : forall env b base goff coff n_middle s_middle (f : nat -> option runtime_type),
  (100 <= b)%nat -> b <> id_as -> base <> b ->
  0 <= goff < 2^64 -> 0 <= coff < 2^64 ->
  ots_env_base env -> env base = Some ots_ix_rt ->
  (forall id, (b <= id < b + 32)%nat -> id <> id_as /\ id <> id_bs /\ env id = None) ->
  (ots_conv plan <> None -> f 3%nat = Some ots_ix_rt) ->
  (forall e1, (forall id, id <> b -> id <> (b + 1)%nat -> e1 id = env id) ->
    exists e2, decodes_seq n_middle s_middle e1 e2 /\
      (forall o, (2 <= o <= 8)%nat -> e2 (b + o)%nat = f o) /\
      (forall id, (id < b + 2 \/ b + 9 <= id)%nat -> e2 id = e1 id)) ->
  exists e3,
    decodes_seq (ots_b_address plan b base goff n_middle coff) (ots_s_b_address plan b base goff s_middle coff) env e3 /\
    e3 (b + 1)%nat = Some ots_ix_rt /\
    (forall o, (2 <= o <= 8)%nat -> e3 (b + o)%nat = f o) /\
    (forall id, (id < b \/ b + 32 <= id)%nat -> e3 id = env id).
Proof.
  intros env b base goff coff n_middle s_middle f Hb Hnas Hbase Hgoff Hcoff Henv Hbt Hfresh Hterm Hmiddle.
  unfold ots_b_address, ots_s_b_address, ots_b_linear, ots_s_b_linear, ots_b_gather, ots_s_b_gather.
  destruct (ots_conv plan) as [cs|] eqn:Conv.
  - destruct (Hmiddle env (fun _ _ _ => eq_refl)) as [e2 [D2 [F2 S2]]].
    assert (Hconv : forall id, (id_c_cxb < id <= id_c_kdd)%nat \/ id = id_cxb -> e2 id = Some ots_ix_rt)
      by (intros id Hid; rewrite S2 by (unfold id_c_cxb, id_c_kdd, id_cxb in Hid; lia); apply (eb_conv _ Henv ltac:(rewrite Conv; discriminate) id Hid)).
    assert (Hbcol : e2 id_bcol = Some ots_ix_rt) by (rewrite S2 by (unfold id_bcol; lia); apply (eb_bcol _ Henv)).
    assert (Hk : e2 (b + 3)%nat = Some ots_ix_rt) by (rewrite F2 by lia; apply Hterm; discriminate).
    assert (Hnew : forall o, (o = 1 \/ 9 <= o < 32)%nat -> e2 (b + o)%nat = None)
      by (intros o Ho; rewrite S2 by lia; apply Hfresh; lia).
    unfold sb_addi, sb_muli, sb_divui; eexists; split; [|split; [apply extend_type_same | split]].
    + cbn [app]; eapply decodes_seq_app; [exact D2|].
      eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hcoff | apply Hnew; lia] |].
      repeat (eapply decodes_seq_cons; [apply decode_sb_idx_binop;
        [ reflexivity
        | repeat first [apply extend_type_same | rewrite extend_type_neq by (cbv [id_bcol id_cxb]; lia)]; first [exact Hbcol | exact Hk | apply Hconv; cbv; lia]
        | repeat first [apply extend_type_same | rewrite extend_type_neq by (cbv [id_c_ow id_c_dw id_c_owh id_c_dh id_c_kw id_c_kdw id_c_kwh id_c_kdh id_c_taps id_c_kdd]; lia)]; first [exact Hk | apply Hconv; cbv [id_c_ow id_c_dw id_c_owh id_c_dh id_c_kw id_c_kdw id_c_kwh id_c_kdh id_c_taps id_c_kdd id_c_cxb id_cxb]; lia]
        | repeat rewrite extend_type_neq by lia; apply Hnew; lia ] |]).
      apply decodes_seq_nil.
    + intros o Ho; repeat rewrite extend_type_neq by lia; apply F2; exact Ho.
    + intros id Hid; repeat rewrite extend_type_neq by lia; apply S2; lia.
  - unfold sb_addi; set (e1 := extend_type (extend_type env b ots_ix_rt) (b + 1)%nat ots_ix_rt).
    destruct (Hmiddle e1) as [e2 [D2 [F2 S2]]].
    { intros id H0 H1; unfold e1; rewrite !extend_type_neq by assumption; reflexivity. }
    exists e2; split; [|split; [|split]].
    + rewrite !app_nil_r.
      eapply decodes_seq_app; [|exact D2].
      eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hgoff | apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop;
        [ reflexivity | rewrite extend_type_neq by exact Hbase; exact Hbt | apply extend_type_same
        | rewrite extend_type_neq by lia; apply Hfresh; lia ] |].
      apply decodes_seq_nil.
    + rewrite S2 by lia; apply extend_type_same.
    + exact F2.
    + intros id Hid; rewrite S2 by lia; unfold e1; rewrite !extend_type_neq by lia; reflexivity.
Qed.

(** The term and guard code of the prologue and of the guarded loop fetch. *)
Definition ots_guard_types (o : nat) : option runtime_type :=
  match o with 2 | 3 => Some ots_ix_rt | 4 => Some ots_i1_rt | _ => None end%nat.
Lemma ots_guard_decodes : forall env e1 b k koff,
  (100 <= b)%nat -> (k < 100)%nat -> ots_env_base env -> env k = Some ots_ix_rt -> 0 <= koff < 2^64 ->
  (forall id, (b <= id < b + 32)%nat -> id <> id_as /\ id <> id_bs /\ env id = None) ->
  (forall id, id <> b -> id <> (b + 1)%nat -> e1 id = env id) ->
  exists e2,
    decodes_seq [sb_const_idx (b + 2)%nat koff; sb_addi (b + 3)%nat k (b + 2)%nat; sb_cmpi (b + 4)%nat ULt (b + 3)%nat id_count]
      [ots_s_const_idx (b + 2)%nat koff; ots_s_binop (b + 3)%nat Add k (b + 2)%nat; ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count] e1 e2 /\
    (forall o, (2 <= o <= 8)%nat -> e2 (b + o)%nat = ots_guard_types o) /\
    (forall id, (id < b + 2 \/ b + 9 <= id)%nat -> e2 id = e1 id).
Proof.
  intros env e1 b k koff Hb Hk Henv Hkt Hkoff Hfresh Hsame; unfold sb_addi.
  assert (Hn : forall o, (2 <= o < 32)%nat -> e1 (b + o)%nat = None) by (intros o Ho; rewrite Hsame by lia; apply Hfresh; lia).
  eexists; split; [|split].
  - eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hkoff | apply Hn; lia] |].
    eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by lia; rewrite Hsame by lia; exact Hkt | apply extend_type_same | rewrite extend_type_neq by lia; apply Hn; lia] |].
    eapply decodes_seq_cons; [apply decode_sb_cmpi; [apply extend_type_same | rewrite !extend_type_neq by (unfold id_count; lia); rewrite Hsame by (unfold id_count; lia); apply (eb_count _ Henv) | rewrite !extend_type_neq by lia; apply Hn; lia] |].
    apply decodes_seq_nil.
  - intros o Ho; assert (Cases : (o = 2 \/ o = 3 \/ o = 4 \/ 5 <= o)%nat) by lia.
    destruct Cases as [-> | [-> | [-> | Hge]]]; [repeat first [apply extend_type_same | rewrite extend_type_neq by lia] .. |].
    rewrite !extend_type_neq by lia; rewrite Hn by lia; destruct o as [|[|[|[|[|o]]]]]; [lia .. | reflexivity].
  - intros id Hid; rewrite !extend_type_neq by lia; reflexivity.
Qed.

(** *** Phase 2: Prologue window 0 & window 1 *)
Lemma ots_pro0_item_decodes : forall env q,
  (q < NL)%nat ->
  ots_env_base env ->
  (forall id, (id_pro0_base q <= id < id_pro0_base q + 32)%nat -> env id = None) ->
  exists env',
    decodes_seq (ots_pro0_item plan q) (ots_s_pro0_item plan q) env env' /\
    (forall id, (id < id_pro0_base q \/ id_pro0_base q + 32 <= id)%nat -> env' id = env id).
Proof.
  intros env q Hq Hb Hfresh.
  unfold ots_pro0_item, ots_s_pro0_item, ots_a_type, ots_b_type, ots_as_type, ots_bs_type, sb_addi;
    fold s t BT BP Q ACOUNT APR P AKW AP BQ N BW BN; rewrite ?tc_fast_z_spec.
  destruct (Nat.ltb_spec q ACOUNT) as [Hlt | Hge].
  - destruct (ots_a_offsets_bound q Hlt) as [Hgoff [_ [Hkoff [_ Hsoff]]]].
    eexists; split.
    + eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hgoff | apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (unfold id_pro0_base, id_aidx; lia); apply (eb_aidx _ Hb) | apply extend_type_same | rewrite extend_type_neq by lia; apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hkoff | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | repeat (rewrite extend_type_neq by (unfold id_pro0_base, id_ak; lia)); apply (eb_ak _ Hb) | apply extend_type_same | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_cmpi; [apply extend_type_same | repeat (rewrite extend_type_neq by (unfold id_pro0_base, id_count; lia)); apply (eb_count _ Hb) | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_if_guarded_load with (space := GlobalSpace) (extent := ots_a_extent plan);
        [ exact Ha_ext
        | apply extend_type_same
        | repeat (rewrite extend_type_neq by (pose proof (ots_views_small plan); unfold id_pro0_base; lia)); apply (eb_a _ Hb)
        | repeat (rewrite extend_type_neq by lia); apply extend_type_same
        | repeat (rewrite extend_type_neq by (unfold id_pro0_base, id_fz; lia)); apply (eb_fz _ Hb)
        | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia
        | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia ] |].
      eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hsoff | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | repeat (rewrite extend_type_neq by (unfold id_pro0_base, id_as0; lia)); apply (eb_as0 _ Hb) | apply extend_type_same | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_store_f32 with (space := WorkgroupSpace) (extent := Z.of_nat (gt_a_scratch t));
        [ exact ots_as_ext
        | repeat (rewrite extend_type_neq by (unfold id_pro0_base, id_as; lia)); apply (eb_as _ Hb)
        | repeat (rewrite extend_type_neq by lia); apply extend_type_same
        | apply extend_type_same ] |].
      apply decodes_seq_nil.
    + intros id Hout; repeat (rewrite extend_type_neq by lia); reflexivity.
  - assert (Hj : (q - ACOUNT < gt_b_count t)%nat) by (unfold NL, ots_nl, ACOUNT in *; lia).
    destruct (ots_b_offsets_bound (q - ACOUNT)%nat Hj) as [Hgoff [_ [Hkoff [_ Hsoff]]]].
    pose proof (ots_b_column_bound (q - ACOUNT)%nat Hj) as Hcoff.
    assert (Hfree : forall id, (id_pro0_base q <= id < id_pro0_base q + 32)%nat -> id <> id_as /\ id <> id_bs /\ env id = None)
      by (intros id Hid; split; [unfold id_pro0_base, id_as in *; lia | split; [unfold id_pro0_base, id_bs in *; lia | apply Hfresh; exact Hid]]).
    match goal with |- context [ots_b_address plan _ _ ?g (?i1 :: ?i2 :: ?i3 :: nil) ?c] =>
      destruct (ots_b_address_decodes env (id_pro0_base q) id_bidx g c [i1; i2; i3]
        [ots_s_const_idx (id_pro0_base q + 2)%nat (Z.of_nat (ots_b_koff BT t (q - ACOUNT))); ots_s_binop (id_pro0_base q + 3)%nat Add id_bk (id_pro0_base q + 2)%nat; ots_s_cmpi (id_pro0_base q + 4)%nat ULt (id_pro0_base q + 3)%nat id_count]
        ots_guard_types) as [e3 [D3 [A3 [F3 S3]]]] end;
      [ unfold id_pro0_base; lia | unfold id_pro0_base, id_as; lia | unfold id_pro0_base, id_bidx; lia | exact Hgoff | exact Hcoff | exact Hb | apply (eb_bidx _ Hb) | exact Hfree | reflexivity
      | intros e1 Hsame; exact (ots_guard_decodes env e1 (id_pro0_base q) id_bk _ ltac:(unfold id_pro0_base; lia) ltac:(unfold id_bk; lia) Hb (eb_bk _ Hb) Hkoff Hfree Hsame)
      | ].
    eexists; split.
    + eapply decodes_seq_app; [exact D3|].
      eapply decodes_seq_cons; [apply decode_sb_if_guarded_load with (space := GlobalSpace) (extent := ots_b_extent plan);
        [ exact Hb_ext
        | rewrite F3 by lia; reflexivity
        | rewrite S3 by (pose proof (ots_views_small plan); unfold id_pro0_base; lia); apply (eb_b _ Hb)
        | exact A3
        | rewrite S3 by (unfold id_pro0_base, id_fz; lia); apply (eb_fz _ Hb)
        | rewrite F3 by lia; reflexivity
        | rewrite F3 by lia; reflexivity ] |].
      eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hsoff | rewrite extend_type_neq by lia; rewrite F3 by lia; reflexivity] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite !extend_type_neq by (unfold id_pro0_base, id_bs0; lia); rewrite S3 by (unfold id_pro0_base, id_bs0; lia); apply (eb_bs0 _ Hb) | apply extend_type_same | rewrite !extend_type_neq by lia; rewrite F3 by lia; reflexivity] |].
      eapply decodes_seq_cons; [apply decode_sb_store_f32 with (space := WorkgroupSpace) (extent := Z.of_nat (ots_b_scratch BT t));
        [ exact ots_bs_ext
        | rewrite !extend_type_neq by (unfold id_pro0_base, id_bs; lia); rewrite S3 by (unfold id_pro0_base, id_bs; lia); apply (eb_bs _ Hb)
        | rewrite !extend_type_neq by lia; apply extend_type_same
        | apply extend_type_same ] |].
      apply decodes_seq_nil.
    + intros id Hout; repeat (rewrite extend_type_neq by lia); apply S3; lia.
Qed.

Lemma ots_pro1_item_decodes : forall env q,
  (q < NL)%nat ->
  ots_env_base env ->
  (forall id, (id_pro1_base q <= id < id_pro1_base q + 32)%nat -> env id = None) ->
  exists env',
    decodes_seq (ots_pro1_item plan q) (ots_s_pro1_item plan q) env env' /\
    env' (id_pro1_val q) = Some ots_f32_rt /\
    (forall id, (id < id_pro1_base q \/ id_pro1_base q + 32 <= id)%nat -> env' id = env id).
Proof.
  intros env q Hq Hb Hfresh.
  unfold ots_pro1_item, ots_s_pro1_item, ots_a_type, ots_b_type, sb_addi;
    fold s t ACOUNT APR P AKW BK BQ N BW; rewrite ?tc_fast_z_spec.
  destruct (Nat.ltb_spec q ACOUNT) as [Hlt | Hge].
  - destruct (ots_a_offsets_bound q Hlt) as [_ [Hgoff [_ [Hkoff _]]]].
    eexists; split_and.
    + eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hgoff | apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (unfold id_pro1_base, id_aidx; lia); apply (eb_aidx _ Hb) | apply extend_type_same | rewrite extend_type_neq by lia; apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hkoff | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | repeat (rewrite extend_type_neq by (unfold id_pro1_base, id_ak; lia)); apply (eb_ak _ Hb) | apply extend_type_same | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_cmpi; [apply extend_type_same | repeat (rewrite extend_type_neq by (unfold id_pro1_base, id_count; lia)); apply (eb_count _ Hb) | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_if_guarded_load with (space := GlobalSpace) (extent := ots_a_extent plan);
        [ exact Ha_ext
        | apply extend_type_same
        | repeat (rewrite extend_type_neq by (pose proof (ots_views_small plan); unfold id_pro1_base; lia)); apply (eb_a _ Hb)
        | repeat (rewrite extend_type_neq by lia); apply extend_type_same
        | repeat (rewrite extend_type_neq by (unfold id_pro1_base, id_fz; lia)); apply (eb_fz _ Hb)
        | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia
        | repeat (rewrite extend_type_neq by lia); apply Hfresh; lia ] |].
      apply decodes_seq_nil.
    + unfold id_pro1_val, id_pro1_base; apply extend_type_same.
    + intros id Hout; repeat (rewrite extend_type_neq by lia); reflexivity.
  - assert (Hj : (q - ACOUNT < gt_b_count t)%nat) by (unfold NL, ots_nl, ACOUNT in *; lia).
    destruct (ots_b_offsets_bound (q - ACOUNT)%nat Hj) as [_ [Hgoff [_ [Hkoff _]]]].
    pose proof (ots_b_column_bound (q - ACOUNT)%nat Hj) as Hcoff.
    assert (Hfree : forall id, (id_pro1_base q <= id < id_pro1_base q + 32)%nat -> id <> id_as /\ id <> id_bs /\ env id = None)
      by (intros id Hid; split; [unfold id_pro1_base, id_as in *; lia | split; [unfold id_pro1_base, id_bs in *; lia | apply Hfresh; exact Hid]]).
    match goal with |- context [ots_b_address plan _ _ ?g (?i1 :: ?i2 :: ?i3 :: nil) ?c] =>
      destruct (ots_b_address_decodes env (id_pro1_base q) id_bidx g c [i1; i2; i3]
        [ots_s_const_idx (id_pro1_base q + 2)%nat (Z.of_nat (BK + ots_b_koff BT t (q - ACOUNT))); ots_s_binop (id_pro1_base q + 3)%nat Add id_bk (id_pro1_base q + 2)%nat; ots_s_cmpi (id_pro1_base q + 4)%nat ULt (id_pro1_base q + 3)%nat id_count]
        ots_guard_types) as [e3 [D3 [A3 [F3 S3]]]] end;
      [ unfold id_pro1_base; lia | unfold id_pro1_base, id_as; lia | unfold id_pro1_base, id_bidx; lia | exact Hgoff | exact Hcoff | exact Hb | apply (eb_bidx _ Hb) | exact Hfree | reflexivity
      | intros e1 Hsame; exact (ots_guard_decodes env e1 (id_pro1_base q) id_bk _ ltac:(unfold id_pro1_base; lia) ltac:(unfold id_bk; lia) Hb (eb_bk _ Hb) Hkoff Hfree Hsame)
      | ].
    eexists; split_and.
    + eapply decodes_seq_app; [exact D3|].
      eapply decodes_seq_cons; [apply decode_sb_if_guarded_load with (space := GlobalSpace) (extent := ots_b_extent plan);
        [ exact Hb_ext
        | rewrite F3 by lia; reflexivity
        | rewrite S3 by (pose proof (ots_views_small plan); unfold id_pro1_base; lia); apply (eb_b _ Hb)
        | exact A3
        | rewrite S3 by (unfold id_pro1_base, id_fz; lia); apply (eb_fz _ Hb)
        | rewrite F3 by lia; reflexivity
        | rewrite F3 by lia; reflexivity ] |].
      apply decodes_seq_nil.
    + unfold id_pro1_val, id_pro1_base; apply extend_type_same.
    + intros id Hout; repeat (rewrite extend_type_neq by lia); apply S3; lia.
Qed.

Lemma ots_prologue_stage_decodes : forall env1,
  ots_env_base env1 ->
  (forall id, (100 <= id)%nat -> id <> id_as -> id <> id_bs -> env1 id = None) ->
  exists env2,
    decodes_seq (ots_prologue_stage plan) (ots_s_prologue_stage plan) env1 env2 /\
    ots_env_base env2 /\
    (forall q, (q < NL)%nat -> env2 (id_pro1_val q) = Some ots_f32_rt) /\
    (forall id, ((100 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (100 * 1000 <= id))%nat -> env2 id = None).
Proof.
  intros env1 Hb1 Hfresh1.
  destruct (decodes_seq_flat_map (ots_pro0_item plan) (ots_s_pro0_item plan)
    (fun done env => ots_env_base env /\
      forall id, ((100 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (20 * 1000 + 32 * length done <= id))%nat -> env id = None)
    (seq 0 NL) env1) as [env_m [Hpro0 [Hbm Hfm]]].
  - intros done q after env Hsplit [Hb Hf].
    destruct (seq_split 0 NL done q after Hsplit) as [Hq_eq [Hq_lt _]].
    destruct (ots_pro0_item_decodes env q ltac:(lia) Hb) as [env' [Hdec Hsame]].
    + intros id Hid; apply Hf; unfold id_pro0_base in Hid; right; lia.
    + exists env'; split; [exact Hdec|].
      split.
      * eapply ots_env_base_preserve; [exact Hb | intros id Hid; apply Hsame; unfold id_pro0_base, id_as, id_bs in *; lia].
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
        rewrite Hsame by (unfold id_pro0_base in *; lia).
        apply Hf; lia.
  - split; [exact Hb1 | intros id Hid; apply Hfresh1; unfold id_as, id_bs in *; lia].
  - destruct (decodes_seq_flat_map (ots_pro1_item plan) (ots_s_pro1_item plan)
      (fun done env => ots_env_base env /\
        (forall q, (q < length done)%nat -> env (id_pro1_val q) = Some ots_f32_rt) /\
        forall id, ((100 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (60 * 1000 + 32 * length done <= id))%nat -> env id = None)
      (seq 0 NL) env_m) as [env2 [Hpro1 [Hb2 [Hvals Hf2]]]].
    + intros done q after env Hsplit [Hb [Hv Hf]].
      destruct (seq_split 0 NL done q after Hsplit) as [Hq_eq [Hq_lt _]].
      destruct (ots_pro1_item_decodes env q ltac:(lia) Hb) as [env' [Hdec [Hval Hsame]]].
      * intros id Hid; apply Hf; unfold id_pro1_base in Hid; right; lia.
      * exists env'; split; [exact Hdec | split_and].
        -- eapply ots_env_base_preserve; [exact Hb | intros id Hid; apply Hsame; unfold id_pro1_base, id_as, id_bs in *; lia].
        -- intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'.
           destruct (Nat.eq_dec q' q) as [-> | Hne]; [exact Hval|].
           rewrite Hsame by (unfold id_pro1_val, id_pro1_base; lia).
           apply Hv; lia.
        -- intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
           rewrite Hsame by (unfold id_pro1_base in *; lia).
           apply Hf; lia.
    + split_and; [exact Hbm | intros q Hq; cbn in Hq; lia | intros id Hid; apply Hfm; rewrite length_seq; cbn [length] in Hid; lia].
    + exists env2; split_and.
      * unfold ots_prologue_stage, ots_s_prologue_stage; eapply decodes_seq_app; [exact Hpro0 | exact Hpro1].
      * exact Hb2.
      * intros q Hq; apply Hvals; rewrite length_seq; exact Hq.
      * intros id Hid; apply Hf2; rewrite length_seq; lia.
Qed.

(** *** Shared fragment-load and arithmetic-step decoding helpers *)
Lemma ots_load_a_frags_decodes : forall env k fa_id base_fn,
  (k < 64)%nat ->
  ots_env_base env ->
  env fa_id = Some ots_ix_rt ->
  (forall e, (e < TM)%nat -> (20 * 1000 <= base_fn e)%nat) ->
  (forall e1 e2 o1 o2, (e1 < TM)%nat -> (e2 < TM)%nat -> (o1 < 3)%nat -> (o2 < 3)%nat ->
     (base_fn e1 + o1 = base_fn e2 + o2)%nat -> e1 = e2 /\ o1 = o2) ->
  (forall e o, (e < TM)%nat -> (o < 3)%nat -> env (base_fn e + o)%nat = None) ->
  (forall e o, (e < TM)%nat -> (o < 3)%nat -> fa_id <> (base_fn e + o)%nat) ->
  exists env',
    decodes_seq
      (flat_map (fun g => flat_map (ots_load_a_elem plan k fa_id base_fn g) (seq 0 4)) (seq 0 (TM / 4)))
      (flat_map (fun g => flat_map (ots_s_load_a_elem plan k fa_id base_fn g) (seq 0 4)) (seq 0 (TM / 4)))
      env env' /\
    (forall e, (e < TM)%nat -> env' (base_fn e + 2)%nat = Some ots_f32_rt) /\
    (forall id, (forall e o, (e < TM)%nat -> (o < 3)%nat -> id <> (base_fn e + o)%nat) -> env' id = env id).
Proof.
  intros env k fa_id base_fn Hk Hb Hfa Hlo Hinj Hfresh Hnfa.
  pose proof ots_facts as Hf.
  assert (Htm4 : (4 * (TM / 4) = TM)%nat) by (pose proof (Nat.div_mod TM 4 ltac:(lia)); lia).
  destruct (decodes_seq_flat_map
    (fun g => flat_map (ots_load_a_elem plan k fa_id base_fn g) (seq 0 4))
    (fun g => flat_map (ots_s_load_a_elem plan k fa_id base_fn g) (seq 0 4))
    (fun done env_g =>
      (forall e, (e < 4 * length done)%nat -> env_g (base_fn e + 2)%nat = Some ots_f32_rt) /\
      (forall id, (forall e o, (e < 4 * length done)%nat -> (o < 3)%nat -> id <> (base_fn e + o)%nat) -> env_g id = env id))
    (seq 0 (TM / 4)) env) as [env' [Hdec [Hhit Hmiss]]].
  - intros done g after env_g Hsplit [Hghit Hgmiss].
    destruct (seq_split 0 (TM / 4) done g after Hsplit) as [Hg_eq [Hg_lt _]].
    destruct (decodes_seq_flat_map
      (ots_load_a_elem plan k fa_id base_fn g)
      (ots_s_load_a_elem plan k fa_id base_fn g)
      (fun d_l env_l =>
        (forall l, (l < length d_l)%nat -> env_l (base_fn (4 * g + l)%nat + 2)%nat = Some ots_f32_rt) /\
        (forall id, (forall l o, (l < length d_l)%nat -> (o < 3)%nat -> id <> (base_fn (4 * g + l)%nat + o)%nat) -> env_l id = env_g id))
      (seq 0 4) env_g) as [env_g' [Hdec_g [Hlhit Hlmiss]]].
    + intros d_l l a_l env_l Hlsplit [Hlh Hlm].
      destruct (seq_split 0 4 d_l l a_l Hlsplit) as [Hl_eq [Hl_lt _]].
      set (e := (4 * g + l)%nat).
      assert (He : (e < TM)%nat) by lia.
      assert (Hoff : 0 <= Z.of_nat (k * AP + g * LM * 4 + l) < 2^64).
      { assert (H1 : Z.of_nat (k * AP) <= 64 * (2^30 + 4)) by (apply nat_mul_Z_bound; unfold AP, gt_a_pitch, gt_apad; lia).
        assert (H2 : Z.of_nat (g * LM) <= 32 * 32) by (apply nat_mul_Z_bound; lia).
        lia. }
      assert (Hfresh_e : forall o, (o < 3)%nat -> env_l (base_fn e + o)%nat = None).
      { intros o Ho.
        rewrite Hlm.
        - rewrite Hgmiss.
          + apply Hfresh; assumption.
          + intros e' o' He' Ho' Heq. destruct (Hinj e e' o o' He ltac:(lia) Ho Ho' Heq); lia.
        - intros l' o' Hl' Ho' Heq. destruct (Hinj e (4 * g + l')%nat o o' He ltac:(lia) Ho Ho' Heq); lia. }
      assert (Hfa_l : env_l fa_id = Some ots_ix_rt).
      { rewrite Hlm; [rewrite Hgmiss; [exact Hfa | intros e' o' He' Ho'; apply Hnfa; lia] | intros l' o' Hl' Ho'; apply Hnfa; lia]. }
      assert (Has_l : env_l id_as = Some tas_rt).
      { rewrite Hlm; [rewrite Hgmiss; [apply (eb_as _ Hb) | ] | ]; intros;
          intro Heq; [pose proof (Hlo e0 ltac:(lia)) | pose proof (Hlo (4 * g + l0)%nat ltac:(lia))];
          unfold id_as in *; lia. }
      unfold ots_load_a_elem, ots_s_load_a_elem, ots_as_type, sb_addi; fold s t AP LM e.
      eexists; split.
      * eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hoff | replace (base_fn e) with (base_fn e + 0)%nat by lia; apply Hfresh_e; lia] |].
        eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (pose proof (Hnfa e 0%nat He ltac:(lia)); lia); exact Hfa_l | apply extend_type_same | rewrite extend_type_neq by lia; apply Hfresh_e; lia] |].
        eapply decodes_seq_cons; [apply decode_sb_load_f32 with (space := WorkgroupSpace) (extent := Z.of_nat (gt_a_scratch t));
          [ exact ots_as_ext
          | repeat (rewrite extend_type_neq by (pose proof (Hlo e He); unfold id_as in *; lia)); exact Has_l
          | apply extend_type_same
          | repeat (rewrite extend_type_neq by lia); apply Hfresh_e; lia ] |].
        apply decodes_seq_nil.
      * split.
        -- intros l' Hl'; rewrite length_app in Hl'; cbn [length] in Hl'.
           destruct (Nat.eq_dec l' l) as [-> | Hne]; [apply extend_type_same|].
           rewrite extend_type_neq by (intro Heq; destruct (Hinj (4 * g + l')%nat e 2%nat 2%nat ltac:(lia) He ltac:(lia) ltac:(lia) Heq); lia).
           rewrite extend_type_neq by (intro Heq; destruct (Hinj (4 * g + l')%nat e 2%nat 1%nat ltac:(lia) He ltac:(lia) ltac:(lia) Heq); lia).
           rewrite extend_type_neq by (intro Heq; destruct (Hinj (4 * g + l')%nat e 2%nat 0%nat ltac:(lia) He ltac:(lia) ltac:(lia) ltac:(lia)); lia).
           apply Hlh; lia.
        -- intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
           rewrite extend_type_neq by (apply (Hid l 2%nat); lia).
           rewrite extend_type_neq by (apply (Hid l 1%nat); lia).
           rewrite extend_type_neq by (pose proof (Hid l 0%nat ltac:(lia) ltac:(lia)); unfold e; lia).
           apply Hlm; intros l' o' Hl' Ho'; apply Hid; lia.
    + split; [intros l Hl; cbn in Hl; lia | intros; reflexivity].
    + exists env_g'; split; [exact Hdec_g | split].
      * intros e He; rewrite length_app in He; cbn [length] in He.
        destruct (lt_dec e (4 * length done)) as [Hlt | Hge].
        -- rewrite Hlmiss; [apply Hghit; exact Hlt | intros l o Hl Ho Heq; rewrite length_seq in Hl; destruct (Hinj e (4 * g + l)%nat 2%nat o ltac:(lia) ltac:(lia) ltac:(lia) Ho Heq); lia].
        -- replace e with (4 * g + (e - 4 * g))%nat by lia.
           apply Hlhit; rewrite length_seq; lia.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
        rewrite Hlmiss by (intros l o Hl Ho; rewrite length_seq in Hl; apply Hid; lia).
        apply Hgmiss; intros e o He Ho; apply Hid; lia.
  - split; [intros e He; cbn in He; lia | intros; reflexivity].
  - exists env'; split_and; [exact Hdec | | ].
    + intros e He; apply Hhit; rewrite length_seq; lia.
    + intros id Hid; apply Hmiss; rewrite length_seq; intros e o He Ho; apply Hid; lia.
Qed.

Lemma ots_load_b_frags_decodes : forall env k fb_id base_fn,
  (k < 64)%nat ->
  ots_env_base env ->
  env fb_id = Some ots_ix_rt ->
  (forall e, (e < TN)%nat -> (20 * 1000 <= base_fn e)%nat) ->
  (forall e1 e2 o1 o2, (e1 < TN)%nat -> (e2 < TN)%nat -> (o1 < 3)%nat -> (o2 < 3)%nat ->
     (base_fn e1 + o1 = base_fn e2 + o2)%nat -> e1 = e2 /\ o1 = o2) ->
  (forall e o, (e < TN)%nat -> (o < 3)%nat -> env (base_fn e + o)%nat = None) ->
  (forall e o, (e < TN)%nat -> (o < 3)%nat -> fb_id <> (base_fn e + o)%nat) ->
  exists env',
    decodes_seq
      (flat_map (fun g => flat_map (ots_load_b_elem plan k fb_id base_fn g) (seq 0 4)) (seq 0 (TN / 4)))
      (flat_map (fun g => flat_map (ots_s_load_b_elem plan k fb_id base_fn g) (seq 0 4)) (seq 0 (TN / 4)))
      env env' /\
    (forall e, (e < TN)%nat -> env' (base_fn e + 2)%nat = Some ots_f32_rt) /\
    (forall id, (forall e o, (e < TN)%nat -> (o < 3)%nat -> id <> (base_fn e + o)%nat) -> env' id = env id).
Proof.
  intros env k fb_id base_fn Hk Hb Hfb Hlo Hinj Hfresh Hnfb.
  pose proof ots_facts as Hf.
  assert (Htn4 : (4 * (TN / 4) = TN)%nat) by (pose proof (Nat.div_mod TN 4 ltac:(lia)); lia).
  destruct (decodes_seq_flat_map
    (fun g => flat_map (ots_load_b_elem plan k fb_id base_fn g) (seq 0 4))
    (fun g => flat_map (ots_s_load_b_elem plan k fb_id base_fn g) (seq 0 4))
    (fun done env_g =>
      (forall e, (e < 4 * length done)%nat -> env_g (base_fn e + 2)%nat = Some ots_f32_rt) /\
      (forall id, (forall e o, (e < 4 * length done)%nat -> (o < 3)%nat -> id <> (base_fn e + o)%nat) -> env_g id = env id))
    (seq 0 (TN / 4)) env) as [env' [Hdec [Hhit Hmiss]]].
  - intros done g after env_g Hsplit [Hghit Hgmiss].
    destruct (seq_split 0 (TN / 4) done g after Hsplit) as [Hg_eq [Hg_lt _]].
    destruct (decodes_seq_flat_map
      (ots_load_b_elem plan k fb_id base_fn g)
      (ots_s_load_b_elem plan k fb_id base_fn g)
      (fun d_l env_l =>
        (forall l, (l < length d_l)%nat -> env_l (base_fn (4 * g + l)%nat + 2)%nat = Some ots_f32_rt) /\
        (forall id, (forall l o, (l < length d_l)%nat -> (o < 3)%nat -> id <> (base_fn (4 * g + l)%nat + o)%nat) -> env_l id = env_g id))
      (seq 0 4) env_g) as [env_g' [Hdec_g [Hlhit Hlmiss]]].
    + intros d_l l a_l env_l Hlsplit [Hlh Hlm].
      destruct (seq_split 0 4 d_l l a_l Hlsplit) as [Hl_eq [Hl_lt _]].
      set (e := (4 * g + l)%nat).
      assert (He : (e < TN)%nat) by lia.
      assert (Hoff : 0 <= Z.of_nat (k * BP + g * LN * 4 + l) < 2^64).
      { pose proof ots_bp_bound as Hbp.
        assert (H1 : Z.of_nat (k * BP) <= 64 * (2^30 + 4)) by (apply nat_mul_Z_bound; lia).
        assert (H2 : Z.of_nat (g * LN) <= 32 * 32) by (apply nat_mul_Z_bound; lia).
        lia. }
      assert (Hfresh_e : forall o, (o < 3)%nat -> env_l (base_fn e + o)%nat = None).
      { intros o Ho.
        rewrite Hlm.
        - rewrite Hgmiss.
          + apply Hfresh; assumption.
          + intros e' o' He' Ho' Heq. destruct (Hinj e e' o o' He ltac:(lia) Ho Ho' Heq); lia.
        - intros l' o' Hl' Ho' Heq. destruct (Hinj e (4 * g + l')%nat o o' He ltac:(lia) Ho Ho' Heq); lia. }
      assert (Hfb_l : env_l fb_id = Some ots_ix_rt).
      { rewrite Hlm; [rewrite Hgmiss; [exact Hfb | intros e' o' He' Ho'; apply Hnfb; lia] | intros l' o' Hl' Ho'; apply Hnfb; lia]. }
      assert (Hbs_l : env_l id_bs = Some tbs_rt).
      { rewrite Hlm; [rewrite Hgmiss; [apply (eb_bs _ Hb) | ] | ]; intros;
          intro Heq; [pose proof (Hlo e0 ltac:(lia)) | pose proof (Hlo (4 * g + l0)%nat ltac:(lia))];
          unfold id_bs in *; lia. }
      unfold ots_load_b_elem, ots_s_load_b_elem, ots_bs_type, sb_addi; fold s t BT BP BN LN e.
      eexists; split.
      * eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hoff | replace (base_fn e) with (base_fn e + 0)%nat by lia; apply Hfresh_e; lia] |].
        eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (pose proof (Hnfb e 0%nat He ltac:(lia)); lia); exact Hfb_l | apply extend_type_same | rewrite extend_type_neq by lia; apply Hfresh_e; lia] |].
        eapply decodes_seq_cons; [apply decode_sb_load_f32 with (space := WorkgroupSpace) (extent := Z.of_nat (ots_b_scratch BT t));
          [ exact ots_bs_ext
          | repeat (rewrite extend_type_neq by (pose proof (Hlo e He); unfold id_bs in *; lia)); exact Hbs_l
          | apply extend_type_same
          | repeat (rewrite extend_type_neq by lia); apply Hfresh_e; lia ] |].
        apply decodes_seq_nil.
      * split.
        -- intros l' Hl'; rewrite length_app in Hl'; cbn [length] in Hl'.
           destruct (Nat.eq_dec l' l) as [-> | Hne]; [apply extend_type_same|].
           rewrite extend_type_neq by (intro Heq; destruct (Hinj (4 * g + l')%nat e 2%nat 2%nat ltac:(lia) He ltac:(lia) ltac:(lia) Heq); lia).
           rewrite extend_type_neq by (intro Heq; destruct (Hinj (4 * g + l')%nat e 2%nat 1%nat ltac:(lia) He ltac:(lia) ltac:(lia) Heq); lia).
           rewrite extend_type_neq by (intro Heq; destruct (Hinj (4 * g + l')%nat e 2%nat 0%nat ltac:(lia) He ltac:(lia) ltac:(lia) ltac:(lia)); lia).
           apply Hlh; lia.
        -- intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
           rewrite extend_type_neq by (apply (Hid l 2%nat); lia).
           rewrite extend_type_neq by (apply (Hid l 1%nat); lia).
           rewrite extend_type_neq by (pose proof (Hid l 0%nat ltac:(lia) ltac:(lia)); unfold e; lia).
           apply Hlm; intros l' o' Hl' Ho'; apply Hid; lia.
    + split; [intros l Hl; cbn in Hl; lia | intros; reflexivity].
    + exists env_g'; split; [exact Hdec_g | split].
      * intros e He; rewrite length_app in He; cbn [length] in He.
        destruct (lt_dec e (4 * length done)) as [Hlt | Hge].
        -- rewrite Hlmiss; [apply Hghit; exact Hlt | intros l o Hl Ho Heq; rewrite length_seq in Hl; destruct (Hinj e (4 * g + l)%nat 2%nat o ltac:(lia) ltac:(lia) ltac:(lia) Ho Heq); lia].
        -- replace e with (4 * g + (e - 4 * g))%nat by lia.
           apply Hlhit; rewrite length_seq; lia.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
        rewrite Hlmiss by (intros l o Hl Ho; rewrite length_seq in Hl; apply Hid; lia).
        apply Hgmiss; intros e o He Ho; apply Hid; lia.
  - split; [intros e He; cbn in He; lia | intros; reflexivity].
  - exists env'; split_and; [exact Hdec | | ].
    + intros e He; apply Hhit; rewrite length_seq; lia.
    + intros id Hid; apply Hmiss; rewrite length_seq; intros e o He Ho; apply Hid; lia.
Qed.

Lemma ots_arith_step_decodes : forall env id_mul id_acc a b acc_in,
  id_mul <> id_acc ->
  env a = Some ots_f32_rt ->
  env b = Some ots_f32_rt ->
  env acc_in = Some ots_f32_rt ->
  env id_mul = None ->
  env id_acc = None ->
  exists env',
    decodes_seq (ots_arith_step plan id_mul id_acc a b acc_in)
                (ots_s_arith_step (gt_arith s) id_mul id_acc a b acc_in) env env' /\
    env' id_acc = Some ots_f32_rt /\
    (forall id, id <> id_mul -> id <> id_acc -> env' id = env id).
Proof.
  intros env id_mul id_acc a b acc_in Hne Ha Hb Hacc Hfm Hfa.
  unfold ots_arith_step, ots_s_arith_step; fold s.
  destruct Harith as [Har | Har]; rewrite Har.
  - eexists; split_and.
    + apply decodes_seq_single, decode_sb_fma; assumption.
    + apply extend_type_same.
    + intros id _ Hna; apply extend_type_neq; exact Hna.
  - eexists; split_and.
    + eapply decodes_seq_cons; [apply decode_sb_mulf; assumption|].
      eapply decodes_seq_cons; [apply decode_sb_addf;
        [ rewrite extend_type_neq by (intro Heq; subst; congruence); exact Hacc
        | apply extend_type_same
        | rewrite extend_type_neq by lia; exact Hfa ] |].
      apply decodes_seq_nil.
    + apply extend_type_same.
    + intros id Hnm Hna; rewrite !extend_type_neq by assumption; reflexivity.
Qed.

Lemma ots_accum_loop_decodes : forall env mul_fn acc_fn ael_fn bel_fn acc_in_fn,
  (forall q, (q < NA)%nat -> mul_fn q <> acc_fn q) ->
  (forall q1 q2, (q1 < NA)%nat -> (q2 < NA)%nat -> q1 <> q2 ->
     mul_fn q1 <> mul_fn q2 /\ mul_fn q1 <> acc_fn q2 /\ acc_fn q1 <> mul_fn q2 /\ acc_fn q1 <> acc_fn q2) ->
  (forall q, (q < NA)%nat -> env (ael_fn (q / TN)%nat) = Some ots_f32_rt) ->
  (forall q, (q < NA)%nat -> env (bel_fn (q mod TN)%nat) = Some ots_f32_rt) ->
  (forall q, (q < NA)%nat -> env (acc_in_fn q) = Some ots_f32_rt) ->
  (forall q, (q < NA)%nat -> env (mul_fn q) = None /\ env (acc_fn q) = None) ->
  exists env',
    decodes_seq
      (flat_map (fun q => ots_arith_step plan (mul_fn q) (acc_fn q) (ael_fn (q / TN)%nat) (bel_fn (q mod TN)%nat) (acc_in_fn q)) (seq 0 NA))
      (flat_map (fun q => ots_s_arith_step (gt_arith s) (mul_fn q) (acc_fn q) (ael_fn (q / TN)%nat) (bel_fn (q mod TN)%nat) (acc_in_fn q)) (seq 0 NA))
      env env' /\
    (forall q, (q < NA)%nat -> env' (acc_fn q) = Some ots_f32_rt) /\
    (forall id, (forall q, (q < NA)%nat -> id <> mul_fn q /\ id <> acc_fn q) -> env' id = env id).
Proof.
  intros env mul_fn acc_fn ael_fn bel_fn acc_in_fn Hne1 Hdisj Hael Hbel Haccin Hfresh.
  destruct (decodes_seq_flat_map
    (fun q => ots_arith_step plan (mul_fn q) (acc_fn q) (ael_fn (q / TN)%nat) (bel_fn (q mod TN)%nat) (acc_in_fn q))
    (fun q => ots_s_arith_step (gt_arith s) (mul_fn q) (acc_fn q) (ael_fn (q / TN)%nat) (bel_fn (q mod TN)%nat) (acc_in_fn q))
    (fun done env_q =>
      (forall q, (q < length done)%nat -> env_q (acc_fn q) = Some ots_f32_rt) /\
      (forall id, (forall q, (q < length done)%nat -> id <> mul_fn q /\ id <> acc_fn q) -> env_q id = env id))
    (seq 0 NA) env) as [env' [Hdec [Hhit Hmiss]]].
  - intros done q after env_q Hsplit [Hqh Hqm].
    destruct (seq_split 0 NA done q after Hsplit) as [Hq_eq [Hq_lt _]].
    assert (Henv_eq : forall id, env id <> None -> env_q id = env id).
    { intros id Hsome. apply Hqm; intros q' Hq'.
      destruct (Hfresh q' ltac:(lia)) as [Hm Ha]. split; intro Heq; subst; contradiction. }
    assert (Hfresh_q : env_q (mul_fn q) = None /\ env_q (acc_fn q) = None).
    { destruct (Hfresh q ltac:(lia)) as [Hm Ha].
      split; (rewrite Hqm; [assumption | intros q' Hq'; destruct (Hdisj q q' ltac:(lia) ltac:(lia) ltac:(lia)) as [H1 [H2 [H3 H4]]]; auto]). }
    destruct (ots_arith_step_decodes env_q (mul_fn q) (acc_fn q) (ael_fn (q / TN)%nat) (bel_fn (q mod TN)%nat) (acc_in_fn q))
      as [env_q' [Hstep [Hacc' Hsame]]].
    + apply Hne1; lia.
    + rewrite Henv_eq; [apply Hael; lia | rewrite Hael by lia; discriminate].
    + rewrite Henv_eq; [apply Hbel; lia | rewrite Hbel by lia; discriminate].
    + rewrite Henv_eq; [apply Haccin; lia | rewrite Haccin by lia; discriminate].
    + exact (proj1 Hfresh_q).
    + exact (proj2 Hfresh_q).
    + exists env_q'; split; [exact Hstep | split].
      * intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'.
        destruct (Nat.eq_dec q' q) as [-> | Hne]; [exact Hacc'|].
        destruct (Hdisj q' q ltac:(lia) ltac:(lia) Hne) as [_ [_ [H3 H4]]].
        rewrite Hsame by assumption; apply Hqh; lia.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
        destruct (Hid q ltac:(lia)) as [Hnm Hna].
        rewrite Hsame by assumption; apply Hqm; intros q' Hq'; apply Hid; lia.
  - split; [intros q Hq; cbn in Hq; lia | intros; reflexivity].
  - exists env'; split_and; [exact Hdec | | ].
    + intros q Hq; apply Hhit; rewrite length_seq; exact Hq.
    + intros id Hid; apply Hmiss; rewrite length_seq; exact Hid.
Qed.

Lemma id_m_ael_eq : forall k e, id_m_ael k e = (id_m_a_base k e + 2)%nat. Proof. reflexivity. Qed.
Lemma id_m_bel_eq : forall k e, id_m_bel k e = (id_m_b_base k e + 2)%nat. Proof. reflexivity. Qed.
Lemma id_t_ael_eq : forall e, id_t_ael e = (id_t_a_base e + 2)%nat. Proof. reflexivity. Qed.
Lemma id_t_bel_eq : forall e, id_t_bel e = (id_t_b_base e + 2)%nat. Proof. reflexivity. Qed.

(** *** Phase 3: Main loop *)
(** *** The main-loop body: its four parts, and both orders of them *)
Record ots_loop_env (env : type_environment) : Prop := {
  ol_base : ots_env_base env;
  ol_nao : env id_m_nao = Some ots_ix_rt;
  ol_nbo : env id_m_nbo = Some ots_ix_rt;
  ol_next : env id_m_next = Some ots_ix_rt;
  ol_next_ok : env id_m_next_ok = Some ots_i1_rt;
  ol_fa : env id_m_fa = Some ots_ix_rt;
  ol_fb : env id_m_fb = Some ots_ix_rt;
  ol_acc : forall q, (q < NA)%nat -> env (id_main_carry_acc q) = Some ots_f32_rt;
  ol_held : forall q, (q < NL)%nat -> env (id_main_carry_held q) = Some ots_f32_rt
}.

Lemma ots_loop_env_preserve : forall env env', ots_loop_env env ->
  (forall id, (id < 110 \/ id = id_as \/ id = id_bs \/ 100 * 1000 <= id < 103 * 1000)%nat -> env' id = env id) -> ots_loop_env env'.
Proof.
  intros env env' Hl Same; pose proof ots_facts as Hf; destruct Hl; constructor;
    try (rewrite Same by (unfold id_m_nao, id_m_nbo, id_m_next, id_m_next_ok, id_m_fa, id_m_fb; lia); assumption).
  - eapply ots_env_base_preserve; [eassumption | intros id Hid; apply Same; lia].
  - intros q Hq; rewrite Same by (unfold id_main_carry_acc; lia); auto.
  - intros q Hq; rewrite Same by (unfold id_main_carry_held; lia); auto.
Qed.

Lemma ots_control_decodes : forall local, ots_env_base local -> local id_main_t = Some ots_ix_rt ->
  (forall id, (101 <= id < 110)%nat -> local id = None) ->
  exists env_c, decodes_seq ots_main_control ots_s_main_control local env_c /\
    ots_env_base env_c /\
    env_c id_m_nao = Some ots_ix_rt /\ env_c id_m_nbo = Some ots_ix_rt /\
    env_c id_m_next = Some ots_ix_rt /\ env_c id_m_next_ok = Some ots_i1_rt /\
    env_c id_m_fa = Some ots_ix_rt /\ env_c id_m_fb = Some ots_ix_rt /\
    (forall id, (id < 101 \/ 110 <= id)%nat -> env_c id = local id).
Proof.
  intros local Hb_local Ht_local Hfr; unfold ots_main_control, ots_s_main_control.
  unfold sb_remui, sb_muli, sb_subi, sb_addi; eexists; split_and.
        - eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | exact Ht_local | apply (eb_two _ Hb_local) | apply Hfr; unfold id_m_par; lia] |].
          eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | apply extend_type_same | ots_ext_lookup; apply (eb_c_bkap _ Hb_local) | ots_ext_lookup; apply Hfr; unfold id_m_ao; lia] |].
          eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup | ots_ext_lookup; apply (eb_c_bkbn _ Hb_local) | ots_ext_lookup; apply Hfr; unfold id_m_bo; lia] |].
          eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_c_bkap _ Hb_local) | ots_ext_lookup | ots_ext_lookup; apply Hfr; unfold id_m_nao; lia] |].
          eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_c_bkbn _ Hb_local) | ots_ext_lookup | ots_ext_lookup; apply Hfr; unfold id_m_nbo; lia] |].
          eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; exact Ht_local | ots_ext_lookup; apply (eb_two _ Hb_local) | ots_ext_lookup; apply Hfr; unfold id_m_next; lia] |].
          eapply decodes_seq_cons; [apply decode_sb_cmpi; [apply extend_type_same | ots_ext_lookup; apply (eb_full _ Hb_local) | ots_ext_lookup; apply Hfr; unfold id_m_next_ok; lia] |].
          eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_fa0 _ Hb_local) | ots_ext_lookup | ots_ext_lookup; apply Hfr; unfold id_m_fa; lia] |].
          eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_fb0 _ Hb_local) | ots_ext_lookup | ots_ext_lookup; apply Hfr; unfold id_m_fb; lia] |].
          apply decodes_seq_nil.
        - eapply ots_env_base_preserve; [exact Hb_local | intros id Hid; unfold id_as, id_bs in Hid; ots_ext_lookup; reflexivity].
        - ots_ext_lookup.
        - ots_ext_lookup.
        - ots_ext_lookup.
        - ots_ext_lookup.
        - ots_ext_lookup.
        - ots_ext_lookup.
        - intros id Hid; repeat (rewrite extend_type_neq by (unfold id_m_par, id_m_ao, id_m_bo, id_m_nao, id_m_nbo, id_m_next, id_m_next_ok, id_m_fa, id_m_fb; lia)); reflexivity.
Qed.

Lemma ots_k_steps_decode : forall env_c, ots_loop_env env_c -> (forall id, (160 * 1000 <= id < 200 * 1000)%nat -> env_c id = None) ->
  exists env_k, decodes_seq (flat_map (ots_main_k_step plan) (seq 0 BK)) (flat_map (ots_s_main_k_step plan) (seq 0 BK)) env_c env_k /\
    (forall q, (q < NA)%nat -> env_k (id_m_acc_step (BK - 1) q) = Some ots_f32_rt) /\
    (forall id, (id < 160 * 1000 \/ 200 * 1000 <= id)%nat -> env_k id = env_c id).
Proof.
  intros env_c Hl Hfr.
  destruct Hl as [Hb_c Hnao_c Hnbo_c Hnext_c Hnok_c Hfa_c Hfb_c Hca_local Hch_hit]; pose proof ots_facts as Hf.
      destruct (decodes_seq_flat_map (ots_main_k_step plan) (ots_s_main_k_step plan)
        (fun done env_k =>
          (forall k' q, (k' < length done)%nat -> (q < NA)%nat -> env_k (id_m_acc_step k' q) = Some ots_f32_rt) /\
          (forall id, (id < 160 * 1000 \/
            (160 * 1000 + 128 * length done <= id < 170 * 1000) \/
            (170 * 1000 + 128 * length done <= id < 180 * 1000) \/
            (180 * 1000 + 256 * length done <= id))%nat -> env_k id = env_c id))
        (seq 0 BK) env_c) as [env_k [Hk_dec [Hk_acc Hk_same]]].
      * intros done k after env_k Hsplit [Hka Hks].
        destruct (seq_split 0 BK done k after Hsplit) as [Hk_eq [Hk_lt _]].
        assert (Hb_k : ots_env_base env_k).
        { eapply ots_env_base_preserve; [exact Hb_c | intros id Hid; apply Hks; unfold id_as, id_bs in *; lia]. }
        destruct (ots_load_a_frags_decodes env_k k id_m_fa (id_m_a_base k)) as [env_ka [Hka_dec [Hka_hit Hka_miss]]].
        -- lia.
        -- exact Hb_k.
        -- rewrite Hks by (unfold id_m_fa; lia); exact Hfa_c.
        -- intros e _; unfold id_m_a_base, id_as, id_bs; lia.
        -- intros e1 e2 o1 o2 _ _ Ho1 Ho2 Heq; unfold id_m_a_base in Heq; lia.
        -- intros e o He Ho; rewrite Hks by (unfold id_m_a_base; lia); apply Hfr; unfold id_m_a_base; lia.
        -- intros e o _ _; unfold id_m_fa, id_m_a_base; lia.
        -- destruct (ots_load_b_frags_decodes env_ka k id_m_fb (id_m_b_base k)) as [env_kb [Hkb_dec [Hkb_hit Hkb_miss]]].
           ++ lia.
           ++ eapply ots_env_base_preserve; [exact Hb_k | intros id Hid; apply Hka_miss; intros e o He Ho; unfold id_m_a_base, id_as, id_bs in *; lia].
           ++ rewrite Hka_miss by (intros e o He Ho; unfold id_m_fb, id_m_a_base; lia); rewrite Hks by (unfold id_m_fb; lia); exact Hfb_c.
           ++ intros e _; unfold id_m_b_base, id_as, id_bs; lia.
           ++ intros e1 e2 o1 o2 _ _ Ho1 Ho2 Heq; unfold id_m_b_base in Heq; lia.
           ++ intros e o He Ho; rewrite Hka_miss by (intros e' o' He' Ho'; unfold id_m_b_base, id_m_a_base; lia);
              rewrite Hks by (unfold id_m_b_base; lia); apply Hfr; unfold id_m_b_base; lia.
           ++ intros e o He Ho; unfold id_m_fb, id_m_b_base; lia.
           ++ destruct (ots_accum_loop_decodes env_kb (id_m_mul k) (id_m_acc_step k) (id_m_ael k) (id_m_bel k)
                (fun q => match k with O => id_main_carry_acc q | S k' => id_m_acc_step k' q end))
                as [env_k' [Hacc_dec [Hacc_hit Hacc_miss]]].
              ** intros q _; unfold id_m_mul, id_m_acc_step; lia.
              ** intros q1 q2 _ _ Hne; unfold id_m_mul, id_m_acc_step; lia.
              ** intros q Hq; rewrite Hkb_miss by (intros e o He Ho; pose proof (nat_div_le_self q TN); unfold id_m_ael, id_m_b_base; lia).
                 rewrite id_m_ael_eq; apply Hka_hit; apply Nat.Div0.div_lt_upper_bound; unfold NA, ots_na in Hq; rewrite Nat.mul_comm; exact Hq.
              ** intros q Hq; rewrite id_m_bel_eq; apply Hkb_hit; apply Nat.mod_upper_bound; lia.
              ** intros q Hq; rewrite Hkb_miss, Hka_miss.
                 --- destruct k as [|k'].
                     +++ rewrite Hks by (unfold id_main_carry_acc; lia); apply Hca_local; exact Hq.
                     +++ apply Hka; lia.
                 --- intros e o He Ho; destruct k; unfold id_main_carry_acc, id_m_acc_step, id_m_a_base; lia.
                 --- intros e o He Ho; destruct k; unfold id_main_carry_acc, id_m_acc_step, id_m_b_base; lia.
              ** intros q Hq; split;
                 rewrite Hkb_miss by (intros e o He Ho; unfold id_m_mul, id_m_acc_step, id_m_b_base; lia);
                 rewrite Hka_miss by (intros e o He Ho; unfold id_m_mul, id_m_acc_step, id_m_a_base; lia);
                 rewrite Hks by (unfold id_m_mul, id_m_acc_step; lia);
                 apply Hfr; unfold id_m_mul, id_m_acc_step; lia.
              ** exists env_k'; split.
                 --- unfold ots_main_k_step, ots_s_main_k_step; fold s t TM TN NA.
                     eapply decodes_seq_app; [exact Hka_dec | eapply decodes_seq_app; [exact Hkb_dec | exact Hacc_dec]].
                 --- split.
                     +++ intros k' q Hk' Hq; rewrite length_app in Hk'; cbn [length] in Hk'.
                         destruct (Nat.eq_dec k' k) as [-> | Hne]; [apply Hacc_hit; exact Hq|].
                         rewrite Hacc_miss by (intros q' Hq'; unfold id_m_acc_step, id_m_mul; lia).
                         rewrite Hkb_miss by (intros e o He Ho; unfold id_m_acc_step, id_m_b_base; lia).
                         rewrite Hka_miss by (intros e o He Ho; unfold id_m_acc_step, id_m_a_base; lia).
                         apply Hka; lia.
                     +++ intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
                         rewrite Hacc_miss by (intros q' Hq'; unfold id_m_mul, id_m_acc_step; lia).
                         rewrite Hkb_miss by (intros e o He Ho; unfold id_m_b_base; lia).
                         rewrite Hka_miss by (intros e o He Ho; unfold id_m_a_base; lia).
                         apply Hks; lia.
      * split; [intros k' q Hk'; cbn in Hk'; lia | intros; reflexivity].
      * exists env_k; split; [exact Hk_dec | split].
        -- intros q Hq; apply Hk_acc; [rewrite length_seq; lia | exact Hq].
        -- intros id Hid; rewrite length_seq in Hk_same; apply Hk_same; lia.
Qed.

Lemma ots_store_decodes : forall env_k, ots_loop_env env_k -> (forall id, (110 * 1000 <= id < 115 * 1000)%nat -> env_k id = None) ->
  exists env_s, decodes_seq (ots_main_store_held plan) (ots_s_main_store_held plan) env_k env_s /\
    (forall id, (id < 110 * 1000 \/ 115 * 1000 <= id)%nat -> env_s id = env_k id).
Proof.
  intros env_k Hl Hfr.
  destruct Hl as [Hb_c Hnao_c Hnbo_c Hnext_c Hnok_c Hfa_c Hfb_c Hca_local Hch_hit]; pose proof ots_facts as Hf.
        destruct (decodes_seq_flat_map (ots_main_store_item plan) (ots_s_main_store_item plan)
          (fun done env_s =>
            forall id, (id < 110 * 1000 \/ 110 * 1000 + 4 * length done <= id)%nat -> env_s id = env_k id)
          (seq 0 NL) env_k) as [env_s [Hst_dec Hst_same]].
        -- intros done q after env_s Hsplit Hs_same.
           destruct (seq_split 0 NL done q after Hsplit) as [Hq_eq [Hq_lt _]].
           assert (Hfr_s : forall o, (o < 3)%nat -> env_s (id_m_store_base q + o)%nat = None).
           { intros o Ho; rewrite Hs_same by (unfold id_m_store_base; lia); apply Hfr; unfold id_m_store_base; lia. }
           assert (Hheld_s : env_s (id_main_carry_held q) = Some ots_f32_rt).
           { rewrite Hs_same by (unfold id_main_carry_held; lia); apply Hch_hit; lia. }
           unfold ots_main_store_item, ots_s_main_store_item, ots_as_type, ots_bs_type, sb_addi;
             fold s t BT BP Q ACOUNT APR AKW AP BQ BN BW.
           destruct (Nat.ltb_spec q ACOUNT) as [Hlt | Hge].
           ++ destruct (ots_a_offsets_bound q Hlt) as [_ [_ [_ [_ Hsoff]]]].
              eexists; split.
              ** eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hsoff | replace (id_m_store_base q) with (id_m_store_base q + 0)%nat by lia; apply Hfr_s; lia] |].
                 eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (unfold id_m_store_base, id_as0; lia); rewrite Hs_same by (unfold id_as0; lia); apply (eb_as0 _ Hb_c) | apply extend_type_same | rewrite extend_type_neq by lia; apply Hfr_s; lia] |].
                 eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | apply extend_type_same | repeat (rewrite extend_type_neq by (unfold id_m_store_base, id_m_nao; lia)); rewrite Hs_same by (unfold id_m_nao; lia); exact Hnao_c | repeat (rewrite extend_type_neq by lia); apply Hfr_s; lia] |].
                 eapply decodes_seq_cons; [apply decode_sb_store_f32 with (space := WorkgroupSpace) (extent := Z.of_nat (gt_a_scratch t));
                   [ exact ots_as_ext
                   | repeat (rewrite extend_type_neq by (unfold id_m_store_base, id_as; lia)); rewrite Hs_same by (unfold id_as; lia); apply (eb_as _ Hb_c)
                   | repeat (rewrite extend_type_neq by (unfold id_m_store_base, id_main_carry_held; lia)); exact Hheld_s
                   | apply extend_type_same ] |].
                 apply decodes_seq_nil.
              ** intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
                 repeat (rewrite extend_type_neq by (unfold id_m_store_base; lia)); apply Hs_same; lia.
           ++ assert (Hj : (q - ACOUNT < gt_b_count t)%nat) by (unfold NL, ots_nl, ACOUNT in *; lia).
              destruct (ots_b_offsets_bound (q - ACOUNT)%nat Hj) as [_ [_ [_ [_ Hsoff]]]].
              eexists; split.
              ** eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hsoff | replace (id_m_store_base q) with (id_m_store_base q + 0)%nat by lia; apply Hfr_s; lia] |].
                 eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (unfold id_m_store_base, id_bs0; lia); rewrite Hs_same by (unfold id_bs0; lia); apply (eb_bs0 _ Hb_c) | apply extend_type_same | rewrite extend_type_neq by lia; apply Hfr_s; lia] |].
                 eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | apply extend_type_same | repeat (rewrite extend_type_neq by (unfold id_m_store_base, id_m_nbo; lia)); rewrite Hs_same by (unfold id_m_nbo; lia); exact Hnbo_c | repeat (rewrite extend_type_neq by lia); apply Hfr_s; lia] |].
                 eapply decodes_seq_cons; [apply decode_sb_store_f32 with (space := WorkgroupSpace) (extent := Z.of_nat (ots_b_scratch BT t));
                   [ exact ots_bs_ext
                   | repeat (rewrite extend_type_neq by (unfold id_m_store_base, id_bs; lia)); rewrite Hs_same by (unfold id_bs; lia); apply (eb_bs _ Hb_c)
                   | repeat (rewrite extend_type_neq by (unfold id_m_store_base, id_main_carry_held; lia)); exact Hheld_s
                   | apply extend_type_same ] |].
                 apply decodes_seq_nil.
              ** intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
                 repeat (rewrite extend_type_neq by (unfold id_m_store_base; lia)); apply Hs_same; lia.
        -- intros; reflexivity.
        -- exists env_s; split; [exact Hst_dec | intros id Hid; rewrite length_seq in Hst_same; apply Hst_same; lia].
Qed.

Definition ots_fetch_decodes_as (fetch : list normalized_instruction) (code : list structured_instruction) : Prop :=
  forall env_s, ots_loop_env env_s -> (forall id, (110 <= id < 116)%nat -> env_s id = None) ->
  (forall id, (120 * 1000 <= id < 153 * 1000)%nat -> env_s id = None) ->
  exists env_f, decodes_seq fetch code env_s env_f /\
    (forall q, (q < NL)%nat -> env_f (id_m_fetch_val q) = Some ots_f32_rt) /\
    (forall id, (id < 110 \/ 116 <= id < 120 * 1000 \/ 153 * 1000 <= id)%nat -> env_f id = env_s id).

Lemma ots_plain_fetch_decodes : ots_fetch_decodes_as (ots_main_fetch_next_plain plan) (ots_s_main_fetch_next_plain plan).
Proof.
  intros env_s Hl Hnew_c Hnew_f.
  destruct Hl as [Hb_c Hnao_c Hnbo_c Hnext_c Hnok_c Hfa_c Hfb_c Hca_local Hch_hit]; pose proof ots_facts as Hf.
           assert (Hfctrl : exists env_fc,
             decodes_seq
               [ sb_muli id_m_next_k id_m_next id_c_bk;
                 sb_muli id_m_next_kn id_m_next id_c_bkn;
                 sb_addi id_m_next_aidx id_aidx id_m_next_k;
                 sb_addi id_m_next_bidx id_bidx id_m_next_kn;
                 sb_addi id_m_next_ak id_m_next_k id_ak;
                 sb_addi id_m_next_bk id_m_next_k id_bk ]
               [ ots_s_binop id_m_next_k Mul id_m_next id_c_bk;
                 ots_s_binop id_m_next_kn Mul id_m_next id_c_bkn;
                 ots_s_binop id_m_next_aidx Add id_aidx id_m_next_k;
                 ots_s_binop id_m_next_bidx Add id_bidx id_m_next_kn;
                 ots_s_binop id_m_next_ak Add id_m_next_k id_ak;
                 ots_s_binop id_m_next_bk Add id_m_next_k id_bk ]
               env_s env_fc /\
             env_fc id_m_next_aidx = Some ots_ix_rt /\ env_fc id_m_next_bidx = Some ots_ix_rt /\
             env_fc id_m_next_ak = Some ots_ix_rt /\ env_fc id_m_next_bk = Some ots_ix_rt /\
             (forall id, (id < 110 \/ 116 <= id)%nat -> env_fc id = env_s id)).
           { unfold sb_remui, sb_muli, sb_subi, sb_addi; eexists; split_and.
             - eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | exact Hnext_c | apply (eb_c_bk _ Hb_c) | apply Hnew_c; unfold id_m_next_k, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; exact Hnext_c | ots_ext_lookup; apply (eb_c_bkn _ Hb_c) | ots_ext_lookup; apply Hnew_c; unfold id_m_next_kn, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_aidx _ Hb_c) | ots_ext_lookup | ots_ext_lookup; apply Hnew_c; unfold id_m_next_aidx, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_bidx _ Hb_c) | ots_ext_lookup | ots_ext_lookup; apply Hnew_c; unfold id_m_next_bidx, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup | ots_ext_lookup; apply (eb_ak _ Hb_c) | ots_ext_lookup; apply Hnew_c; unfold id_m_next_ak, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup | ots_ext_lookup; apply (eb_bk _ Hb_c) | ots_ext_lookup; apply Hnew_c; unfold id_m_next_bk, id_as, id_bs; lia] |].
               apply decodes_seq_nil.
             - ots_ext_lookup.
             - ots_ext_lookup.
             - ots_ext_lookup.
             - ots_ext_lookup.
             - intros id Hid; repeat (rewrite extend_type_neq by (unfold id_m_next_k, id_m_next_kn, id_m_next_aidx, id_m_next_bidx, id_m_next_ak, id_m_next_bk; lia)); reflexivity. }
           destruct Hfctrl as [env_fc [Hfc_dec [Hnaidx [Hnbidx [Hnak [Hnbk Hfc_same]]]]]].
           destruct (decodes_seq_flat_map (ots_main_fetch_plain_item plan) (ots_s_main_fetch_plain_item plan)
             (fun done env_f =>
               (forall q, (q < length done)%nat -> env_f (id_m_fetch_val q) = Some ots_f32_rt) /\
               (forall id, (id < 120 * 1000 \/ 120 * 1000 + 32 * length done <= id)%nat -> env_f id = env_fc id))
             (seq 0 NL) env_fc) as [env_f [Hf_dec [Hf_hit Hf_same]]].
           ++ intros done q after env_f Hsplit [Hfh Hfs].
              destruct (seq_split 0 NL done q after Hsplit) as [Hq_eq [Hq_lt _]].
              assert (Hfr_f : forall o, (o < 32)%nat -> env_f (id_m_fetch_base q + o)%nat = None).
              { intros o Ho; rewrite Hfs by (unfold id_m_fetch_base; lia); rewrite Hfc_same by (unfold id_m_fetch_base; lia);
                apply Hnew_f; unfold id_m_fetch_base; lia. }
              unfold ots_main_fetch_plain_item, ots_s_main_fetch_plain_item, ots_a_type, ots_b_type, sb_addi;
                fold s t ACOUNT APR P AKW BQ N BW; rewrite ?tc_fast_z_spec.
              destruct (Nat.ltb_spec q ACOUNT) as [Hlt | Hge].
              ** destruct (ots_a_offsets_bound q Hlt) as [Hgoff [_ [Hkoff _]]].
                 eexists; split.
                 --- eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hgoff | replace (id_m_fetch_base q) with (id_m_fetch_base q + 0)%nat by lia; apply Hfr_f; lia] |].
                     eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (unfold id_m_fetch_base, id_m_next_aidx; lia); rewrite Hfs by (unfold id_m_next_aidx; lia); exact Hnaidx | apply extend_type_same | rewrite extend_type_neq by lia; apply Hfr_f; lia] |].
                     eapply decodes_seq_cons; [apply decode_sb_load_f32 with (space := GlobalSpace) (extent := ots_a_extent plan);
                       [ exact Ha_ext
                       | repeat (rewrite extend_type_neq by (pose proof (ots_views_small plan); unfold id_m_fetch_base; lia)); rewrite Hfs, Hfc_same by (pose proof (ots_views_small plan); lia); apply (eb_a _ Hb_c)
                       | apply extend_type_same
                       | repeat (rewrite extend_type_neq by lia); apply Hfr_f; lia ] |].
                     apply decodes_seq_nil.
                 --- split.
                     +++ intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'.
                         destruct (Nat.eq_dec q' q) as [-> | Hne]; [unfold id_m_fetch_val, id_m_fetch_base; apply extend_type_same|].
                         repeat (rewrite extend_type_neq by (unfold id_m_fetch_val, id_m_fetch_base; lia)); apply Hfh; lia.
                     +++ intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
                         repeat (rewrite extend_type_neq by (unfold id_m_fetch_base; lia)); apply Hfs; lia.
              ** assert (Hj : (q - ACOUNT < gt_b_count t)%nat) by (unfold NL, ots_nl, ACOUNT in *; lia).
                 destruct (ots_b_offsets_bound (q - ACOUNT)%nat Hj) as [Hgoff [_ [Hkoff _]]].
                 pose proof (ots_b_column_bound (q - ACOUNT)%nat Hj) as Hcoff.
                 assert (Hb_f : ots_env_base env_f).
                 { eapply ots_env_base_preserve; [exact Hb_c|]; intros id Hid.
                   rewrite Hfs, Hfc_same by (unfold id_as, id_bs in Hid; lia); reflexivity. }
                 assert (Hfree : forall id, (id_m_fetch_base q <= id < id_m_fetch_base q + 32)%nat -> id <> id_as /\ id <> id_bs /\ env_f id = None).
                 { intros id Hid; split; [unfold id_m_fetch_base, id_as in *; lia | split; [unfold id_m_fetch_base, id_bs in *; lia |]].
                   replace id with (id_m_fetch_base q + (id - id_m_fetch_base q))%nat by lia; apply Hfr_f; lia. }
                 match goal with |- context [ots_b_address plan _ _ ?g ?m ?c] =>
                   destruct (ots_b_address_decodes env_f (id_m_fetch_base q) id_m_next_bidx g c m
        (ots_s_b_term plan (id_m_fetch_base q) (Z.of_nat (ots_b_koff BT t (q - ACOUNT))))
        (fun o => match ots_conv plan with None => None | Some _ => match o with 2 | 3 => Some ots_ix_rt | _ => None end%nat end)) as [e3 [D3 [A3 [F3 S3]]]] end;
        [ unfold id_m_fetch_base; lia | unfold id_m_fetch_base, id_as; lia | unfold id_m_fetch_base, id_m_next_bidx; lia | exact Hgoff | exact Hcoff | exact Hb_f
        | rewrite Hfs by (unfold id_m_next_bidx; lia); exact Hnbidx | exact Hfree
        | intros Some_conv; destruct (ots_conv plan); [reflexivity | exfalso; apply Some_conv; reflexivity]
        | intros e1 Hsame; unfold ots_b_term, ots_s_b_term;
          assert (Hn : forall o, (2 <= o < 32)%nat -> e1 (id_m_fetch_base q + o)%nat = None) by (intros o Ho; rewrite Hsame by lia; apply Hfree; lia);
          destruct (ots_conv plan) as [cs|];
          [ eexists; split; [|split];
            [ eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hkoff | apply Hn; lia] |];
              eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (unfold id_m_fetch_base, id_m_next_bk; lia); rewrite Hsame by (unfold id_m_fetch_base, id_m_next_bk; lia); rewrite Hfs by (unfold id_m_next_bk; lia); exact Hnbk | apply extend_type_same | rewrite extend_type_neq by lia; apply Hn; lia] |];
              apply decodes_seq_nil
            | intros o Ho; assert (Cases : (o = 2 \/ o = 3 \/ 4 <= o)%nat) by lia;
              destruct Cases as [-> | [-> | Hge4]];
              [ repeat first [apply extend_type_same | rewrite extend_type_neq by lia] | apply extend_type_same
              | rewrite !extend_type_neq by lia; rewrite Hn by lia; destruct o as [|[|[|[|o]]]]; [lia .. | reflexivity] ]
            | intros id Hid; rewrite !extend_type_neq by lia; reflexivity ]
          | exists e1; split; [apply decodes_seq_nil | split; [intros o Ho; apply Hn; lia | intros; reflexivity]] ]
        | ].
                 eexists; split.
                 --- eapply decodes_seq_app; [exact D3|].
                     eapply decodes_seq_cons; [apply decode_sb_load_f32 with (space := GlobalSpace) (extent := ots_b_extent plan);
                       [ exact Hb_ext
                       | rewrite S3 by (pose proof (ots_views_small plan); unfold id_m_fetch_base; lia); apply (eb_b _ Hb_f)
                       | exact A3
                       | rewrite F3 by lia; destruct (ots_conv plan) as [cs|]; reflexivity ] |].
                     apply decodes_seq_nil.
                 --- split.
                     +++ intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'.
                         destruct (Nat.eq_dec q' q) as [-> | Hne]; [unfold id_m_fetch_val, id_m_fetch_base; apply extend_type_same|].
                         repeat (rewrite extend_type_neq by (unfold id_m_fetch_val, id_m_fetch_base; lia)); rewrite S3 by (unfold id_m_fetch_val, id_m_fetch_base; lia); apply Hfh; lia.
                     +++ intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
                         repeat (rewrite extend_type_neq by (unfold id_m_fetch_base; lia)); rewrite S3 by (unfold id_m_fetch_base; lia); apply Hfs; lia.
           ++ split; [intros q Hq; cbn in Hq; lia | intros; reflexivity].
           ++ exists env_f; split; [unfold ots_main_fetch_next_plain, ots_s_main_fetch_next_plain; eapply decodes_seq_app; [exact Hfc_dec | exact Hf_dec] | split].
              ** intros q Hq; apply Hf_hit; rewrite length_seq; exact Hq.
              ** intros id Hid; rewrite length_seq in Hf_same; rewrite Hf_same by lia; apply Hfc_same; lia.
Qed.

Lemma ots_guarded_fetch_decodes : ots_fetch_decodes_as (ots_main_fetch_next plan) (ots_s_main_fetch_next plan).
Proof.
  intros env_s Hl Hnew_c Hnew_f.
  destruct Hl as [Hb_c Hnao_c Hnbo_c Hnext_c Hnok_c Hfa_c Hfb_c Hca_local Hch_hit]; pose proof ots_facts as Hf.
           assert (Hfctrl : exists env_fc,
             decodes_seq
               [ sb_muli id_m_next_k id_m_next id_c_bk;
                 sb_muli id_m_next_kn id_m_next id_c_bkn;
                 sb_addi id_m_next_aidx id_aidx id_m_next_k;
                 sb_addi id_m_next_bidx id_bidx id_m_next_kn;
                 sb_addi id_m_next_ak id_m_next_k id_ak;
                 sb_addi id_m_next_bk id_m_next_k id_bk ]
               [ ots_s_binop id_m_next_k Mul id_m_next id_c_bk;
                 ots_s_binop id_m_next_kn Mul id_m_next id_c_bkn;
                 ots_s_binop id_m_next_aidx Add id_aidx id_m_next_k;
                 ots_s_binop id_m_next_bidx Add id_bidx id_m_next_kn;
                 ots_s_binop id_m_next_ak Add id_m_next_k id_ak;
                 ots_s_binop id_m_next_bk Add id_m_next_k id_bk ]
               env_s env_fc /\
             env_fc id_m_next_aidx = Some ots_ix_rt /\ env_fc id_m_next_bidx = Some ots_ix_rt /\
             env_fc id_m_next_ak = Some ots_ix_rt /\ env_fc id_m_next_bk = Some ots_ix_rt /\
             (forall id, (id < 110 \/ 116 <= id)%nat -> env_fc id = env_s id)).
           { unfold sb_remui, sb_muli, sb_subi, sb_addi; eexists; split_and.
             - eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | exact Hnext_c | apply (eb_c_bk _ Hb_c) | apply Hnew_c; unfold id_m_next_k, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; exact Hnext_c | ots_ext_lookup; apply (eb_c_bkn _ Hb_c) | ots_ext_lookup; apply Hnew_c; unfold id_m_next_kn, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_aidx _ Hb_c) | ots_ext_lookup | ots_ext_lookup; apply Hnew_c; unfold id_m_next_aidx, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_bidx _ Hb_c) | ots_ext_lookup | ots_ext_lookup; apply Hnew_c; unfold id_m_next_bidx, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup | ots_ext_lookup; apply (eb_ak _ Hb_c) | ots_ext_lookup; apply Hnew_c; unfold id_m_next_ak, id_as, id_bs; lia] |].
               eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup | ots_ext_lookup; apply (eb_bk _ Hb_c) | ots_ext_lookup; apply Hnew_c; unfold id_m_next_bk, id_as, id_bs; lia] |].
               apply decodes_seq_nil.
             - ots_ext_lookup.
             - ots_ext_lookup.
             - ots_ext_lookup.
             - ots_ext_lookup.
             - intros id Hid; repeat (rewrite extend_type_neq by (unfold id_m_next_k, id_m_next_kn, id_m_next_aidx, id_m_next_bidx, id_m_next_ak, id_m_next_bk; lia)); reflexivity. }
           destruct Hfctrl as [env_fc [Hfc_dec [Hnaidx [Hnbidx [Hnak [Hnbk Hfc_same]]]]]].
           destruct (decodes_seq_flat_map (ots_main_fetch_item plan) (ots_s_main_fetch_item plan)
             (fun done env_f =>
               (forall q, (q < length done)%nat -> env_f (id_m_fetch_val q) = Some ots_f32_rt) /\
               (forall id, (id < 120 * 1000 \/ 120 * 1000 + 32 * length done <= id)%nat -> env_f id = env_fc id))
             (seq 0 NL) env_fc) as [env_f [Hf_dec [Hf_hit Hf_same]]].
           ++ intros done q after env_f Hsplit [Hfh Hfs].
              destruct (seq_split 0 NL done q after Hsplit) as [Hq_eq [Hq_lt _]].
              assert (Hfr_f : forall o, (o < 32)%nat -> env_f (id_m_fetch_base q + o)%nat = None).
              { intros o Ho; rewrite Hfs by (unfold id_m_fetch_base; lia); rewrite Hfc_same by (unfold id_m_fetch_base; lia);
                apply Hnew_f; unfold id_m_fetch_base; lia. }
              unfold ots_main_fetch_item, ots_s_main_fetch_item, ots_a_type, ots_b_type, sb_addi;
                fold s t ACOUNT APR P AKW BQ N BW; rewrite ?tc_fast_z_spec.
              destruct (Nat.ltb_spec q ACOUNT) as [Hlt | Hge].
              ** destruct (ots_a_offsets_bound q Hlt) as [Hgoff [_ [Hkoff _]]].
                 eexists; split.
                 --- eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hgoff | replace (id_m_fetch_base q) with (id_m_fetch_base q + 0)%nat by lia; apply Hfr_f; lia] |].
                     eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (unfold id_m_fetch_base, id_m_next_aidx; lia); rewrite Hfs by (unfold id_m_next_aidx; lia); exact Hnaidx | apply extend_type_same | rewrite extend_type_neq by lia; apply Hfr_f; lia] |].
                     eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hkoff | repeat (rewrite extend_type_neq by lia); apply Hfr_f; lia] |].
                     eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | repeat (rewrite extend_type_neq by (unfold id_m_fetch_base, id_m_next_ak; lia)); rewrite Hfs by (unfold id_m_next_ak; lia); exact Hnak | apply extend_type_same | repeat (rewrite extend_type_neq by lia); apply Hfr_f; lia] |].
                     eapply decodes_seq_cons; [apply decode_sb_cmpi; [apply extend_type_same | repeat (rewrite extend_type_neq by (unfold id_m_fetch_base, id_count; lia)); rewrite Hfs, Hfc_same by (unfold id_count; lia); apply (eb_count _ Hb_c) | repeat (rewrite extend_type_neq by lia); apply Hfr_f; lia] |].
                     eapply decodes_seq_cons; [apply decode_sb_andi; [repeat (rewrite extend_type_neq by (unfold id_m_fetch_base, id_m_next_ok; lia)); rewrite Hfs, Hfc_same by (unfold id_m_next_ok; lia); exact Hnok_c | apply extend_type_same | repeat (rewrite extend_type_neq by lia); apply Hfr_f; lia] |].
                     eapply decodes_seq_cons; [apply decode_sb_if_guarded_load with (space := GlobalSpace) (extent := ots_a_extent plan);
                       [ exact Ha_ext
                       | apply extend_type_same
                       | repeat (rewrite extend_type_neq by (pose proof (ots_views_small plan); unfold id_m_fetch_base; lia)); rewrite Hfs, Hfc_same by (pose proof (ots_views_small plan); lia); apply (eb_a _ Hb_c)
                       | repeat (rewrite extend_type_neq by lia); apply extend_type_same
                       | repeat (rewrite extend_type_neq by (unfold id_m_fetch_base, id_fz; lia)); rewrite Hfs, Hfc_same by (unfold id_fz; lia); apply (eb_fz _ Hb_c)
                       | repeat (rewrite extend_type_neq by lia); apply Hfr_f; lia
                       | repeat (rewrite extend_type_neq by lia); apply Hfr_f; lia ] |].
                     apply decodes_seq_nil.
                 --- split.
                     +++ intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'.
                         destruct (Nat.eq_dec q' q) as [-> | Hne]; [unfold id_m_fetch_val, id_m_fetch_base; apply extend_type_same|].
                         repeat (rewrite extend_type_neq by (unfold id_m_fetch_val, id_m_fetch_base; lia)); apply Hfh; lia.
                     +++ intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
                         repeat (rewrite extend_type_neq by (unfold id_m_fetch_base; lia)); apply Hfs; lia.
              ** assert (Hj : (q - ACOUNT < gt_b_count t)%nat) by (unfold NL, ots_nl, ACOUNT in *; lia).
                 destruct (ots_b_offsets_bound (q - ACOUNT)%nat Hj) as [Hgoff [_ [Hkoff _]]].
                 pose proof (ots_b_column_bound (q - ACOUNT)%nat Hj) as Hcoff.
                 assert (Hb_f : ots_env_base env_f).
                 { eapply ots_env_base_preserve; [exact Hb_c|]; intros id Hid.
                   rewrite Hfs, Hfc_same by (unfold id_as, id_bs in Hid; lia); reflexivity. }
                 assert (Hfree : forall id, (id_m_fetch_base q <= id < id_m_fetch_base q + 32)%nat -> id <> id_as /\ id <> id_bs /\ env_f id = None).
                 { intros id Hid; split; [unfold id_m_fetch_base, id_as in *; lia | split; [unfold id_m_fetch_base, id_bs in *; lia |]].
                   replace id with (id_m_fetch_base q + (id - id_m_fetch_base q))%nat by lia; apply Hfr_f; lia. }
                 match goal with |- context [ots_b_address plan _ _ ?g ?m ?c] =>
                   destruct (ots_b_address_decodes env_f (id_m_fetch_base q) id_m_next_bidx g c m
        ([ots_s_const_idx (id_m_fetch_base q + 2)%nat (Z.of_nat (ots_b_koff BT t (q - ACOUNT))); ots_s_binop (id_m_fetch_base q + 3)%nat Add id_m_next_bk (id_m_fetch_base q + 2)%nat; ots_s_cmpi (id_m_fetch_base q + 4)%nat ULt (id_m_fetch_base q + 3)%nat id_count;
          ots_s_andi (id_m_fetch_base q + 5)%nat id_m_next_ok (id_m_fetch_base q + 4)%nat])
        (fun o => match o with 2 | 3 => Some ots_ix_rt | 4 | 5 => Some ots_i1_rt | _ => None end%nat)) as [e3 [D3 [A3 [F3 S3]]]] end;
        [ unfold id_m_fetch_base; lia | unfold id_m_fetch_base, id_as; lia | unfold id_m_fetch_base, id_m_next_bidx; lia | exact Hgoff | exact Hcoff | exact Hb_f
        | rewrite Hfs by (unfold id_m_next_bidx; lia); exact Hnbidx | exact Hfree
        | reflexivity
        | intros e1 Hsame;
          assert (Hn : forall o, (2 <= o < 32)%nat -> e1 (id_m_fetch_base q + o)%nat = None) by (intros o Ho; rewrite Hsame by lia; apply Hfree; lia);
          eexists; split; [|split];
          [ eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hkoff | apply Hn; lia] |];
            eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (unfold id_m_fetch_base, id_m_next_bk; lia); rewrite Hsame by (unfold id_m_fetch_base, id_m_next_bk; lia); rewrite Hfs by (unfold id_m_next_bk; lia); exact Hnbk | apply extend_type_same | rewrite extend_type_neq by lia; apply Hn; lia] |];
            eapply decodes_seq_cons; [apply decode_sb_cmpi; [apply extend_type_same | rewrite !extend_type_neq by (unfold id_m_fetch_base, id_count; lia); rewrite Hsame by (unfold id_m_fetch_base, id_count; lia); apply (eb_count _ Hb_f) | rewrite !extend_type_neq by lia; apply Hn; lia] |];
            eapply decodes_seq_cons; [apply decode_sb_andi; [rewrite !extend_type_neq by (unfold id_m_fetch_base, id_m_next_ok; lia); rewrite Hsame by (unfold id_m_fetch_base, id_m_next_ok; lia); rewrite Hfs, Hfc_same by (unfold id_m_next_ok; lia); exact Hnok_c | apply extend_type_same | rewrite !extend_type_neq by lia; apply Hn; lia] |];
            apply decodes_seq_nil
          | intros o Ho; assert (Cases : (o = 2 \/ o = 3 \/ o = 4 \/ o = 5 \/ 6 <= o)%nat) by lia;
            destruct Cases as [-> | [-> | [-> | [-> | Hge6]]]];
            [ repeat first [apply extend_type_same | rewrite extend_type_neq by lia] .. |];
            rewrite !extend_type_neq by lia; rewrite Hn by lia; destruct o as [|[|[|[|[|[|o]]]]]]; [lia .. | reflexivity]
          | intros id Hid; rewrite !extend_type_neq by lia; reflexivity ]
        | ].
                 eexists; split.
                 --- eapply decodes_seq_app; [exact D3|].
                     eapply decodes_seq_cons; [apply decode_sb_if_guarded_load with (space := GlobalSpace) (extent := ots_b_extent plan);
                       [ exact Hb_ext
                       | rewrite F3 by lia; reflexivity
                       | rewrite S3 by (pose proof (ots_views_small plan); unfold id_m_fetch_base; lia); apply (eb_b _ Hb_f)
                       | exact A3
                       | rewrite S3 by (unfold id_m_fetch_base, id_fz; lia); apply (eb_fz _ Hb_f)
                       | rewrite F3 by lia; reflexivity
                       | rewrite F3 by lia; reflexivity ] |].
                     apply decodes_seq_nil.
                 --- split.
                     +++ intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'.
                         destruct (Nat.eq_dec q' q) as [-> | Hne]; [unfold id_m_fetch_val, id_m_fetch_base; apply extend_type_same|].
                         repeat (rewrite extend_type_neq by (unfold id_m_fetch_val, id_m_fetch_base; lia)); rewrite S3 by (unfold id_m_fetch_val, id_m_fetch_base; lia); apply Hfh; lia.
                     +++ intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
                         repeat (rewrite extend_type_neq by (unfold id_m_fetch_base; lia)); rewrite S3 by (unfold id_m_fetch_base; lia); apply Hfs; lia.
           ++ split; [intros q Hq; cbn in Hq; lia | intros; reflexivity].
           ++ exists env_f; split; [unfold ots_main_fetch_next, ots_s_main_fetch_next; eapply decodes_seq_app; [exact Hfc_dec | exact Hf_dec] | split].
              ** intros q Hq; apply Hf_hit; rewrite length_seq; exact Hq.
              ** intros id Hid; rewrite length_seq in Hf_same; rewrite Hf_same by lia; apply Hfc_same; lia.
Qed.

Lemma ots_iteration_decodes : forall fetch code site local, ots_fetch_decodes_as fetch code ->
  ots_env_base local -> local id_main_t = Some ots_ix_rt ->
  (forall q, (q < NA)%nat -> local (id_main_carry_acc q) = Some ots_f32_rt) ->
  (forall q, (q < NL)%nat -> local (id_main_carry_held q) = Some ots_f32_rt) ->
  (forall id, ((101 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (110 * 1000 <= id))%nat -> local id = None) ->
  exists env_f,
    decodes_seq (ots_loop_first plan ++ ots_main_store_held plan ++ (fetch ++ ots_loop_last plan) ++ [sb_barrier site])
      (ots_s_loop_first plan ++ ots_s_main_store_held plan ++ (code ++ ots_s_loop_last plan) ++ [ots_s_barrier site]) local env_f /\
    Forall (fun id => env_f id = Some ots_f32_rt) (map (id_m_acc_step (BK - 1)) (seq 0 NA) ++ map id_m_fetch_val (seq 0 NL)).
Proof.
  intros fetch code site local Fetch Hb Ht Hacc Hheld Hfr; pose proof ots_facts as Hf.
  assert (Yield : forall env : type_environment, (forall q, (q < NA)%nat -> env (id_m_acc_step (BK - 1) q) = Some ots_f32_rt) ->
    (forall q, (q < NL)%nat -> env (id_m_fetch_val q) = Some ots_f32_rt) ->
    Forall (fun id => env id = Some ots_f32_rt) (map (id_m_acc_step (BK - 1)) (seq 0 NA) ++ map id_m_fetch_val (seq 0 NL))).
  { intros env A B; apply Forall_app; split; apply Forall_forall; intros id Hin; apply in_map_iff in Hin as [q [<- Hqin]];
      apply in_seq in Hqin; [apply A | apply B]; lia. }
  destruct (ots_control_decodes local Hb Ht ltac:(intros id Hid; apply Hfr; unfold id_as, id_bs; lia))
    as [e1 [D1 [B1 [C1 [C2 [C3 [C4 [C5 [C6 S1]]]]]]]]].
  assert (L1 : ots_loop_env e1).
  { constructor; try assumption; intros q Hq; rewrite S1 by (unfold id_main_carry_acc, id_main_carry_held; lia); auto. }
  unfold ots_loop_first, ots_s_loop_first, ots_loop_last, ots_s_loop_last, ots_main_compute, ots_s_main_compute; fold t BK.
  destruct (ots_late plan).
  - destruct (ots_store_decodes e1 L1 ltac:(intros id Hid; rewrite S1 by lia; apply Hfr; lia)) as [e2 [D2 S2]].
    assert (L2 : ots_loop_env e2) by (apply (ots_loop_env_preserve e1); [exact L1 | intros id Hid; apply S2; unfold id_as, id_bs in Hid; lia]).
    destruct (Fetch e2 L2 ltac:(intros id Hid; rewrite S2, S1 by lia; apply Hfr; unfold id_as, id_bs; lia)
      ltac:(intros id Hid; rewrite S2, S1 by lia; apply Hfr; lia)) as [e3 [D3 [V3 S3]]].
    assert (L3 : ots_loop_env e3) by (apply (ots_loop_env_preserve e2); [exact L2 | intros id Hid; apply S3; unfold id_as, id_bs in Hid; lia]).
    destruct (ots_k_steps_decode e3 L3 ltac:(intros id Hid; rewrite S3, S2, S1 by lia; apply Hfr; lia)) as [e4 [D4 [V4 S4]]].
    exists e4; split.
    + eapply decodes_seq_app; [exact D1 | eapply decodes_seq_app; [exact D2 | eapply decodes_seq_app; [eapply decodes_seq_app; [exact D3 | exact D4]|]]].
      apply decodes_seq_single, decode_sb_barrier.
    + apply Yield; [exact V4 | intros q Hq; rewrite S4 by (unfold id_m_fetch_val, id_m_fetch_base; lia); apply V3; exact Hq].
  - destruct (ots_k_steps_decode e1 L1 ltac:(intros id Hid; rewrite S1 by lia; apply Hfr; lia)) as [e2 [D2 [V2 S2]]].
    assert (L2 : ots_loop_env e2) by (apply (ots_loop_env_preserve e1); [exact L1 | intros id Hid; apply S2; unfold id_as, id_bs in Hid; lia]).
    destruct (ots_store_decodes e2 L2 ltac:(intros id Hid; rewrite S2, S1 by lia; apply Hfr; lia)) as [e3 [D3 S3]].
    assert (L3 : ots_loop_env e3) by (apply (ots_loop_env_preserve e2); [exact L2 | intros id Hid; apply S3; unfold id_as, id_bs in Hid; lia]).
    destruct (Fetch e3 L3 ltac:(intros id Hid; rewrite S3, S2, S1 by lia; apply Hfr; unfold id_as, id_bs; lia)
      ltac:(intros id Hid; rewrite S3, S2, S1 by lia; apply Hfr; lia)) as [e4 [D4 [V4 S4]]].
    exists e4; split.
    + eapply decodes_seq_app; [eapply decodes_seq_app; [exact D1 | exact D2] | eapply decodes_seq_app; [exact D3 |]].
      rewrite !app_nil_r; eapply decodes_seq_app; [exact D4 | apply decodes_seq_single, decode_sb_barrier].
    + apply Yield; [|exact V4].
      intros q Hq; rewrite S4, S3 by (unfold id_m_acc_step; lia); apply V2; exact Hq.
Qed.

Lemma ots_steady_loop_decodes : forall env2,
  ots_env_base env2 ->
  (forall q, (q < NL)%nat -> env2 (id_pro1_val q) = Some ots_f32_rt) ->
  (forall id, ((100 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (100 * 1000 <= id))%nat -> env2 id = None) ->
  exists env3,
    decodes_seq [sdb_steady_loop (ots_sdb_spec plan)] [ots_s_steady_loop plan] env2 env3 /\
    ots_env_base env3 /\
    (forall q, (q < NA)%nat -> env3 (id_steady_res_acc q) = Some ots_f32_rt) /\
    (forall q, (q < NL)%nat -> env3 (id_steady_res_held q) = Some ots_f32_rt) /\
    (forall id, ((100 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (100 * 1000 <= id < 106 * 1000) \/ (109 * 1000 <= id))%nat -> env3 id = None).
Proof.
  intros env2 Hb2 Hpro1 Hf2.
  pose proof ots_facts as Hf.
  (* Bind local carry env: id_main_t :: id_main_carry_acc :: id_main_carry_held *)
  set (env_t := extend_type env2 id_main_t ots_ix_rt).
  destruct (bind_types_f32_seq id_main_carry_acc NA env_t) as [env_ca [Hbind_ca [Hca_hit Hca_miss]]].
  - intros i j _ _ Heq; unfold id_main_carry_acc in Heq; lia.
  - intros i Hi; unfold env_t; rewrite extend_type_neq by (unfold id_main_carry_acc, id_main_t; lia); apply Hf2; unfold id_main_carry_acc; right; lia.
  - destruct (bind_types_f32_seq id_main_carry_held NL env_ca) as [local [Hbind_ch [Hch_hit Hch_miss]]].
    + intros i j _ _ Heq; unfold id_main_carry_held in Heq; lia.
    + intros i Hi; rewrite Hca_miss by (intros j Hj; unfold id_main_carry_held, id_main_carry_acc; lia).
      unfold env_t; rewrite extend_type_neq by (unfold id_main_carry_held, id_main_t; lia).
      apply Hf2; unfold id_main_carry_held; right; lia.
    + assert (Hbind_local : bind_types env2
        (id_main_t :: map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
        (ots_ix_rt :: repeat ots_f32_rt (length (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL)))) = Some local).
      { rewrite length_app, !length_map, !length_seq, repeat_app.
        cbn [bind_types]; unfold bind_type.
        rewrite (Hf2 id_main_t ltac:(unfold id_main_t, id_as, id_bs; lia)).
        eapply bind_types_app; [exact Hbind_ca | exact Hbind_ch]. }
      assert (Hb_local : ots_env_base local).
      { eapply ots_env_base_preserve; [exact Hb2|].
        intros id Hid; rewrite Hch_miss by (intros i _; unfold id_main_carry_held, id_as, id_bs in *; lia).
        rewrite Hca_miss by (intros i _; unfold id_main_carry_acc, id_as, id_bs in *; lia).
        apply extend_type_neq; unfold id_main_t, id_as, id_bs in *; lia. }
      assert (Ht_local : local id_main_t = Some ots_ix_rt).
      { rewrite Hch_miss by (intros i _; unfold id_main_carry_held, id_main_t; lia).
        rewrite Hca_miss by (intros i _; unfold id_main_carry_acc, id_main_t; lia).
        apply extend_type_same. }
      assert (Hca_local : forall q, (q < NA)%nat -> local (id_main_carry_acc q) = Some ots_f32_rt).
      { intros q Hq; rewrite Hch_miss by (intros i _; unfold id_main_carry_held, id_main_carry_acc; lia); apply Hca_hit; exact Hq. }
      assert (Hf_local : forall id, ((101 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (110 * 1000 <= id))%nat -> local id = None).
      { intros id Hid; rewrite Hch_miss by (intros i Hi; unfold id_main_carry_held; lia).
        rewrite Hca_miss by (intros i Hi; unfold id_main_carry_acc; lia).
        unfold env_t; rewrite extend_type_neq by (unfold id_main_t; lia).
        apply Hf2; lia. }
      destruct (ots_iteration_decodes _ _ site_steady local ots_plain_fetch_decodes Hb_local Ht_local Hca_local
        ltac:(intros q Hq; apply Hch_hit; exact Hq) Hf_local) as [env_f [Hbody_dec Hyield_all]].
              destruct (bind_types_f32_seq id_steady_res_acc NA env2) as [env_ra [Hbind_ra [Hra_hit Hra_miss]]].
              { intros i j _ _ Heq; unfold id_steady_res_acc in Heq; lia. }
              { intros i _; apply Hf2; unfold id_steady_res_acc; right; lia. }
              destruct (bind_types_f32_seq id_steady_res_held NL env_ra) as [env3 [Hbind_rh [Hrh_hit Hrh_miss]]].
              { intros i j _ _ Heq; unfold id_steady_res_held in Heq; lia. }
              { intros i _; rewrite Hra_miss by (intros j Hj; unfold id_steady_res_held, id_steady_res_acc; lia); apply Hf2; unfold id_steady_res_held; right; lia. }
              assert (Hbind_final : bind_types env2
                (map id_steady_res_acc (seq 0 NA) ++ map id_steady_res_held (seq 0 NL))
                (repeat ots_f32_rt (length (map id_steady_res_acc (seq 0 NA) ++ map id_steady_res_held (seq 0 NL)))) = Some env3).
              { rewrite length_app, !length_map, !length_seq, repeat_app; eapply bind_types_app; [exact Hbind_ra | exact Hbind_rh]. }
              assert (Hinit_all : Forall (fun id => env2 id = Some ots_f32_rt) (repeat id_fz NA ++ map id_pro1_val (seq 0 NL))).
              { apply Forall_app; split.
                - apply Forall_forall; intros id Hin; apply repeat_spec in Hin; subst; apply (eb_fz _ Hb2).
                - apply Forall_forall; intros id Hin; apply in_map_iff in Hin as [q [<- Hqin]]; apply in_seq in Hqin; apply Hpro1; lia. }
              exists env3; split_and.
              ** apply decodes_seq_single.
                 unfold sdb_steady_loop, ots_sdb_spec, ots_s_steady_loop;
                   cbn [sdb_steady_results_accs sdb_steady_results_held sdb_zero sdb_split sdb_one
                        sdb_main_init_accs sdb_main_init_held sdb_main_iv sdb_main_carry_accs
                        sdb_main_carry_held sdb_main_compute sdb_main_store_held sdb_steady_fetch_next
                        sdb_site_steady sdb_main_yield_accs sdb_main_yield_held].
                 fold s t NA NL BK.
                 pose proof (decode_sb_for_f32 env2 id_zero id_nm id_one id_main_t
                   (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
                   (repeat id_fz NA ++ map id_pro1_val (seq 0 NL))
                   (map id_steady_res_acc (seq 0 NA) ++ map id_steady_res_held (seq 0 NL))
                   (map (id_m_acc_step (BK - 1)) (seq 0 NA) ++ map id_m_fetch_val (seq 0 NL))
                   _ _ local env_f env3
                   (eb_zero _ Hb2) (eb_nm _ Hb2) (eb_one _ Hb2)
                   Hinit_all
                   ltac:(rewrite !length_app, !repeat_length, !length_map, !length_seq; reflexivity)
                   ltac:(rewrite !length_app, !length_map, !length_seq; reflexivity)
                   ltac:(rewrite !length_app, !length_map, !length_seq; reflexivity)
                   Hbind_local Hbody_dec Hyield_all Hbind_final) as Hfor.
                 rewrite length_app, !length_map, !length_seq in Hfor; exact Hfor.
              ** eapply ots_env_base_preserve; [exact Hb2 | intros id Hid; rewrite Hrh_miss, Hra_miss; try reflexivity; intros i _; unfold id_steady_res_held, id_steady_res_acc, id_as, id_bs in *; lia].
              ** intros q Hq; rewrite Hrh_miss by (intros i Hi; unfold id_steady_res_held, id_steady_res_acc; lia); apply Hra_hit; exact Hq.
              ** intros q Hq; apply Hrh_hit; exact Hq.
              ** intros id Hid; rewrite Hrh_miss by (intros i Hi; unfold id_steady_res_held in *; lia);
                 rewrite Hra_miss by (intros i Hi; unfold id_steady_res_acc in *; lia); apply Hf2; lia.
Qed.


Lemma ots_main_loop_decodes : forall env2,
  ots_env_base env2 ->
  (forall q, (q < NA)%nat -> env2 (id_steady_res_acc q) = Some ots_f32_rt) ->
  (forall q, (q < NL)%nat -> env2 (id_steady_res_held q) = Some ots_f32_rt) ->
  (forall id, ((100 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (100 * 1000 <= id < 106 * 1000) \/ (109 * 1000 <= id))%nat -> env2 id = None) ->
  exists env3,
    decodes_seq [sdb_main_loop (ots_sdb_spec plan)] [ots_s_main_loop plan] env2 env3 /\
    ots_env_base env3 /\
    (forall q, (q < NA)%nat -> env3 (id_main_res_acc q) = Some ots_f32_rt) /\
    (forall id, ((120 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (200 * 1000 <= id))%nat -> env3 id = None).
Proof.
  intros env2 Hb2 Hsta Hsth Hf2.
  pose proof ots_facts as Hf.
  (* Bind local carry env: id_main_t :: id_main_carry_acc :: id_main_carry_held *)
  set (env_t := extend_type env2 id_main_t ots_ix_rt).
  destruct (bind_types_f32_seq id_main_carry_acc NA env_t) as [env_ca [Hbind_ca [Hca_hit Hca_miss]]].
  - intros i j _ _ Heq; unfold id_main_carry_acc in Heq; lia.
  - intros i Hi; unfold env_t; rewrite extend_type_neq by (unfold id_main_carry_acc, id_main_t; lia); apply Hf2; unfold id_main_carry_acc; right; lia.
  - destruct (bind_types_f32_seq id_main_carry_held NL env_ca) as [local [Hbind_ch [Hch_hit Hch_miss]]].
    + intros i j _ _ Heq; unfold id_main_carry_held in Heq; lia.
    + intros i Hi; rewrite Hca_miss by (intros j Hj; unfold id_main_carry_held, id_main_carry_acc; lia).
      unfold env_t; rewrite extend_type_neq by (unfold id_main_carry_held, id_main_t; lia).
      apply Hf2; unfold id_main_carry_held; right; lia.
    + assert (Hbind_local : bind_types env2
        (id_main_t :: map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
        (ots_ix_rt :: repeat ots_f32_rt (length (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL)))) = Some local).
      { rewrite length_app, !length_map, !length_seq, repeat_app.
        cbn [bind_types]; unfold bind_type.
        rewrite (Hf2 id_main_t ltac:(unfold id_main_t, id_as, id_bs; lia)).
        eapply bind_types_app; [exact Hbind_ca | exact Hbind_ch]. }
      assert (Hb_local : ots_env_base local).
      { eapply ots_env_base_preserve; [exact Hb2|].
        intros id Hid; rewrite Hch_miss by (intros i _; unfold id_main_carry_held, id_as, id_bs in *; lia).
        rewrite Hca_miss by (intros i _; unfold id_main_carry_acc, id_as, id_bs in *; lia).
        apply extend_type_neq; unfold id_main_t, id_as, id_bs in *; lia. }
      assert (Ht_local : local id_main_t = Some ots_ix_rt).
      { rewrite Hch_miss by (intros i _; unfold id_main_carry_held, id_main_t; lia).
        rewrite Hca_miss by (intros i _; unfold id_main_carry_acc, id_main_t; lia).
        apply extend_type_same. }
      assert (Hca_local : forall q, (q < NA)%nat -> local (id_main_carry_acc q) = Some ots_f32_rt).
      { intros q Hq; rewrite Hch_miss by (intros i _; unfold id_main_carry_held, id_main_carry_acc; lia); apply Hca_hit; exact Hq. }
      assert (Hf_local : forall id, ((101 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (110 * 1000 <= id))%nat -> local id = None).
      { intros id Hid; rewrite Hch_miss by (intros i Hi; unfold id_main_carry_held; lia).
        rewrite Hca_miss by (intros i Hi; unfold id_main_carry_acc; lia).
        unfold env_t; rewrite extend_type_neq by (unfold id_main_t; lia).
        apply Hf2; lia. }
      destruct (ots_iteration_decodes _ _ site_loop local ots_guarded_fetch_decodes Hb_local Ht_local Hca_local
        ltac:(intros q Hq; apply Hch_hit; exact Hq) Hf_local) as [env_f [Hbody_dec Hyield_all]].
              destruct (bind_types_f32_seq id_main_res_acc NA env2) as [env_ra [Hbind_ra [Hra_hit Hra_miss]]].
              { intros i j _ _ Heq; unfold id_main_res_acc in Heq; lia. }
              { intros i Hi; apply Hf2; unfold id_main_res_acc; right; left; lia. }
              destruct (bind_types_f32_seq id_main_res_held NL env_ra) as [env3 [Hbind_rh [Hrh_hit Hrh_miss]]].
              { intros i j _ _ Heq; unfold id_main_res_held in Heq; lia. }
              { intros i Hi; rewrite Hra_miss by (intros j Hj; unfold id_main_res_held, id_main_res_acc; lia); apply Hf2; unfold id_main_res_held; right; left; lia. }
              assert (Hbind_final : bind_types env2
                (map id_main_res_acc (seq 0 NA) ++ map id_main_res_held (seq 0 NL))
                (repeat ots_f32_rt (length (map id_main_res_acc (seq 0 NA) ++ map id_main_res_held (seq 0 NL)))) = Some env3).
              { rewrite length_app, !length_map, !length_seq, repeat_app; eapply bind_types_app; [exact Hbind_ra | exact Hbind_rh]. }
              assert (Hinit_all : Forall (fun id => env2 id = Some ots_f32_rt) (map id_steady_res_acc (seq 0 NA) ++ map id_steady_res_held (seq 0 NL))).
              { apply Forall_app; split.
                - apply Forall_forall; intros id Hin; apply in_map_iff in Hin as [q [<- Hqin]]; apply in_seq in Hqin; apply Hsta; lia.
                - apply Forall_forall; intros id Hin; apply in_map_iff in Hin as [q [<- Hqin]]; apply in_seq in Hqin; apply Hsth; lia. }
              exists env3; split_and.
              ** apply decodes_seq_single.
                 unfold sdb_main_loop, ots_sdb_spec, ots_s_main_loop;
                   cbn [sdb_main_results_accs sdb_main_results_held sdb_split sdb_full sdb_one
                        sdb_steady_results_accs sdb_steady_results_held sdb_main_iv sdb_main_carry_accs
                        sdb_main_carry_held sdb_main_compute sdb_main_store_held sdb_main_fetch_next
                        sdb_site_loop sdb_main_yield_accs sdb_main_yield_held].
                 fold s t NA NL BK.
                 pose proof (decode_sb_for_f32 env2 id_nm id_full id_one id_main_t
                   (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
                   (map id_steady_res_acc (seq 0 NA) ++ map id_steady_res_held (seq 0 NL))
                   (map id_main_res_acc (seq 0 NA) ++ map id_main_res_held (seq 0 NL))
                   (map (id_m_acc_step (BK - 1)) (seq 0 NA) ++ map id_m_fetch_val (seq 0 NL))
                   _ _ local env_f env3
                   (eb_nm _ Hb2) (eb_full _ Hb2) (eb_one _ Hb2)
                   Hinit_all
                   ltac:(rewrite !length_app, !length_map, !length_seq; reflexivity)
                   ltac:(rewrite !length_app, !length_map, !length_seq; reflexivity)
                   ltac:(rewrite !length_app, !length_map, !length_seq; reflexivity)
                   Hbind_local Hbody_dec Hyield_all Hbind_final) as Hfor.
                 rewrite length_app, !length_map, !length_seq in Hfor; exact Hfor.
              ** eapply ots_env_base_preserve; [exact Hb2 | intros id Hid; rewrite Hrh_miss, Hra_miss; try reflexivity; intros i _; unfold id_main_res_held, id_main_res_acc, id_as, id_bs in *; lia].
              ** intros q Hq; rewrite Hrh_miss by (intros i Hi; unfold id_main_res_held, id_main_res_acc; lia); apply Hra_hit; exact Hq.
              ** intros id Hid; rewrite Hrh_miss by (intros i Hi; unfold id_main_res_held; lia);
                 rewrite Hra_miss by (intros i Hi; unfold id_main_res_acc; lia); apply Hf2; lia.
Qed.

(** *** Phase 4: Tail setup & tail loop *)
Lemma ots_tail_decodes : forall env3,
  ots_env_base env3 ->
  (forall q, (q < NA)%nat -> env3 (id_main_res_acc q) = Some ots_f32_rt) ->
  (forall id, ((120 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (200 * 1000 <= id))%nat -> env3 id = None) ->
  exists env4,
    decodes_seq (ots_tail_setup ++ [sdb_tail_loop (ots_sdb_spec plan)])
                (ots_s_tail_setup ++ [ots_s_tail_loop plan]) env3 env4 /\
    ots_env_base env4 /\
    (forall q, (q < NA)%nat -> env4 (id_tail_res_acc q) = Some ots_f32_rt) /\
    (forall id, ((130 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (210 * 1000 <= id))%nat -> env4 id = None).
Proof.
  intros env3 Hb3 Hres3 Hf3.
  pose proof ots_facts as Hf.
  (* Tail setup: 5 instructions 120..124 *)
  assert (Htsetup : exists env_ts,
    decodes_seq ots_tail_setup ots_s_tail_setup env3 env_ts /\
    ots_env_base env_ts /\
    env_ts id_t_fa = Some ots_ix_rt /\ env_ts id_t_fb = Some ots_ix_rt /\
    (forall id, (id < 120 \/ 125 <= id)%nat -> env_ts id = env3 id)).
  { unfold ots_tail_setup, ots_s_tail_setup, sb_remui, sb_muli, sb_addi.
    eexists; split_and.
    - eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | apply (eb_full _ Hb3) | apply (eb_two _ Hb3) | apply Hf3; unfold id_t_par, id_as, id_bs; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | apply extend_type_same | ots_ext_lookup; apply (eb_c_bkap _ Hb3) | ots_ext_lookup; apply Hf3; unfold id_t_ao, id_as, id_bs; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup | ots_ext_lookup; apply (eb_c_bkbn _ Hb3) | ots_ext_lookup; apply Hf3; unfold id_t_bo, id_as, id_bs; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_fa0 _ Hb3) | ots_ext_lookup | ots_ext_lookup; apply Hf3; unfold id_t_fa, id_as, id_bs; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_fb0 _ Hb3) | ots_ext_lookup | ots_ext_lookup; apply Hf3; unfold id_t_fb, id_as, id_bs; lia] |].
      apply decodes_seq_nil.
    - eapply ots_env_base_preserve; [exact Hb3 | intros id Hid; unfold id_as, id_bs in Hid; ots_ext_lookup; reflexivity].
    - ots_ext_lookup.
    - ots_ext_lookup.
    - intros id Hid; repeat (rewrite extend_type_neq by (unfold id_t_par, id_t_ao, id_t_bo, id_t_fa, id_t_fb; lia)); reflexivity. }
  destruct Htsetup as [env_ts [Hts_dec [Hb_ts [Htfa_ts [Htfb_ts Hts_same]]]]].
  (* Tail loop local carry env *)
  set (env_tk := extend_type env_ts id_tail_k ots_ix_rt).
  destruct (bind_types_f32_seq id_tail_carry_acc NA env_tk) as [local [Hbind_tc [Htc_hit Htc_miss]]].
  - intros i j _ _ Heq; unfold id_tail_carry_acc in Heq; lia.
  - intros i _; unfold env_tk; rewrite extend_type_neq by (unfold id_tail_carry_acc, id_tail_k; lia);
    rewrite Hts_same by (unfold id_tail_carry_acc; lia); apply Hf3; unfold id_tail_carry_acc; right; lia.
  - assert (Hbind_local : bind_types env_ts (id_tail_k :: map id_tail_carry_acc (seq 0 NA))
      (ots_ix_rt :: repeat ots_f32_rt (length (map id_tail_carry_acc (seq 0 NA)))) = Some local).
    { rewrite length_map, length_seq; cbn [bind_types]; unfold bind_type.
      rewrite Hts_same by (unfold id_tail_k; lia); rewrite (Hf3 id_tail_k ltac:(unfold id_tail_k, id_as, id_bs; lia)); exact Hbind_tc. }
    assert (Hb_local : ots_env_base local).
    { eapply ots_env_base_preserve; [exact Hb_ts | intros id Hid; rewrite Htc_miss by (intros i _; unfold id_tail_carry_acc, id_as, id_bs in *; lia); apply extend_type_neq; unfold id_tail_k, id_as, id_bs in *; lia]. }
    (* 4 index ops of tail body: 126..129 *)
    assert (Htidx : exists env_ti,
      decodes_seq
        [ sb_muli id_t_ka id_tail_k id_c_ap;
          sb_muli id_t_kb id_tail_k (ots_id_bp plan);
          sb_addi id_t_fka id_t_fa id_t_ka;
          sb_addi id_t_fkb id_t_fb id_t_kb ]
        [ ots_s_binop id_t_ka Mul id_tail_k id_c_ap;
          ots_s_binop id_t_kb Mul id_tail_k (ots_id_bp plan);
          ots_s_binop id_t_fka Add id_t_fa id_t_ka;
          ots_s_binop id_t_fkb Add id_t_fb id_t_kb ]
        local env_ti /\
      ots_env_base env_ti /\
      env_ti id_t_fka = Some ots_ix_rt /\ env_ti id_t_fkb = Some ots_ix_rt /\
      (forall id, (id < 126 \/ 130 <= id)%nat -> env_ti id = local id)).
    { assert (Htk_loc : local id_tail_k = Some ots_ix_rt)
        by (rewrite Htc_miss by (intros i _; unfold id_tail_carry_acc, id_tail_k; lia); apply extend_type_same).
      assert (Hfr_loc : forall id, ((126 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ 202 * 1000 <= id)%nat -> local id = None).
      { intros id Hid; rewrite Htc_miss by (intros i Hi; unfold id_tail_carry_acc; lia);
        unfold env_tk; rewrite extend_type_neq by (unfold id_tail_k; lia);
        rewrite Hts_same by lia; apply Hf3; lia. }
      unfold sb_muli, sb_addi; eexists; split_and.
      - eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | exact Htk_loc | apply (eb_c_ap _ Hb_local) | apply Hfr_loc; unfold id_t_ka, id_as, id_bs; lia] |].
        eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; exact Htk_loc | rewrite extend_type_neq by (pose proof (ots_id_bp_small plan); unfold id_t_ka; lia); apply (eb_c_bp _ Hb_local) | ots_ext_lookup; apply Hfr_loc; unfold id_t_kb, id_as, id_bs; lia] |].
        eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; rewrite Htc_miss by (intros i _; unfold id_tail_carry_acc, id_t_fa; lia); unfold env_tk; rewrite extend_type_neq by (unfold id_tail_k, id_t_fa; lia); exact Htfa_ts | ots_ext_lookup | ots_ext_lookup; apply Hfr_loc; unfold id_t_fka, id_as, id_bs; lia] |].
        eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; rewrite Htc_miss by (intros i _; unfold id_tail_carry_acc, id_t_fb; lia); unfold env_tk; rewrite extend_type_neq by (unfold id_tail_k, id_t_fb; lia); exact Htfb_ts | ots_ext_lookup | ots_ext_lookup; apply Hfr_loc; unfold id_t_fkb, id_as, id_bs; lia] |].
        apply decodes_seq_nil.
      - eapply ots_env_base_preserve; [exact Hb_local | intros id Hid; unfold id_as, id_bs in Hid; ots_ext_lookup; reflexivity].
      - ots_ext_lookup.
      - ots_ext_lookup.
      - intros id Hid; repeat (rewrite extend_type_neq by (unfold id_t_ka, id_t_kb, id_t_fka, id_t_fkb; lia)); reflexivity. }
    destruct Htidx as [env_ti [Hti_dec [Hb_ti [Htfka [Htfkb Hti_same]]]]].
    destruct (ots_load_a_frags_decodes env_ti 0 id_t_fka id_t_a_base) as [env_ta [Hta_dec [Hta_hit Hta_miss]]].
    + lia.
    + exact Hb_ti.
    + exact Htfka.
    + intros e _; unfold id_t_a_base, id_as, id_bs; lia.
    + intros e1 e2 o1 o2 _ _ Ho1 Ho2 Heq; unfold id_t_a_base in Heq; lia.
    + intros e o _ _; rewrite Hti_same by (unfold id_t_a_base; lia); rewrite Htc_miss by (intros i Hi; unfold id_t_a_base, id_tail_carry_acc; lia);
      unfold env_tk; rewrite extend_type_neq by (unfold id_t_a_base, id_tail_k; lia); rewrite Hts_same by (unfold id_t_a_base; lia); apply Hf3; unfold id_t_a_base; right; lia.
    + intros e o _ _; unfold id_t_fka, id_t_a_base; lia.
    + destruct (ots_load_b_frags_decodes env_ta 0 id_t_fkb id_t_b_base) as [env_tb [Htb_dec [Htb_hit Htb_miss]]].
      * lia.
      * eapply ots_env_base_preserve; [exact Hb_ti | intros id Hid; apply Hta_miss; intros e o He Ho; unfold id_t_a_base, id_as, id_bs in *; lia].
      * rewrite Hta_miss by (intros e o He Ho; unfold id_t_fkb, id_t_a_base; lia); exact Htfkb.
      * intros e _; unfold id_t_b_base, id_as, id_bs; lia.
      * intros e1 e2 o1 o2 _ _ Ho1 Ho2 Heq; unfold id_t_b_base in Heq; lia.
      * intros e o He Ho; rewrite Hta_miss by (intros e' o' He' Ho'; unfold id_t_b_base, id_t_a_base; lia);
        rewrite Hti_same by (unfold id_t_b_base; lia); rewrite Htc_miss by (intros i Hi; unfold id_t_b_base, id_tail_carry_acc; lia);
        unfold env_tk; rewrite extend_type_neq by (unfold id_t_b_base, id_tail_k; lia); rewrite Hts_same by (unfold id_t_b_base; lia); apply Hf3; unfold id_t_b_base; right; lia.
      * intros e o He Ho; unfold id_t_fkb, id_t_b_base; lia.
      * destruct (ots_accum_loop_decodes env_tb id_t_mul id_t_acc id_t_ael id_t_bel id_tail_carry_acc)
          as [env_tend [Htend_dec [Htend_hit _]]].
        -- intros q _; unfold id_t_mul, id_t_acc; lia.
        -- intros q1 q2 _ _ Hne; unfold id_t_mul, id_t_acc; lia.
        -- intros q Hq; rewrite Htb_miss by (intros e o He Ho; pose proof (nat_div_le_self q TN); unfold id_t_ael, id_t_b_base; lia);
           rewrite id_t_ael_eq; apply Hta_hit; apply Nat.Div0.div_lt_upper_bound; unfold NA, ots_na in Hq; rewrite Nat.mul_comm; exact Hq.
        -- intros q Hq; rewrite id_t_bel_eq; apply Htb_hit; apply Nat.mod_upper_bound; lia.
        -- intros q Hq; rewrite Htb_miss by (intros e o He Ho; unfold id_tail_carry_acc, id_t_b_base; lia);
           rewrite Hta_miss by (intros e o He Ho; unfold id_tail_carry_acc, id_t_a_base; lia);
           rewrite Hti_same by (unfold id_tail_carry_acc; lia); apply Htc_hit; exact Hq.
        -- intros q Hq; split;
           rewrite Htb_miss by (intros e o He Ho; unfold id_t_mul, id_t_acc, id_t_b_base; lia);
           rewrite Hta_miss by (intros e o He Ho; unfold id_t_mul, id_t_acc, id_t_a_base; lia);
           rewrite Hti_same by (unfold id_t_mul, id_t_acc; lia);
           rewrite Htc_miss by (intros i Hi; unfold id_t_mul, id_t_acc, id_tail_carry_acc; lia);
           unfold env_tk; rewrite extend_type_neq by (unfold id_t_mul, id_t_acc, id_tail_k; lia);
           rewrite Hts_same by (unfold id_t_mul, id_t_acc; lia);
           apply Hf3; unfold id_t_mul, id_t_acc; right; lia.
        -- destruct (bind_types_f32_seq id_tail_res_acc NA env_ts) as [env4 [Hbind_tr [Htr_hit Htr_miss]]].
           { intros i j _ _ Heq; unfold id_tail_res_acc in Heq; lia. }
           { intros i _; rewrite Hts_same by (unfold id_tail_res_acc; lia); apply Hf3; unfold id_tail_res_acc; right; lia. }
           assert (Htbody_dec : decodes_seq (ots_tail_body plan) (ots_s_tail_body plan) local env_tend).
           { unfold ots_tail_body, ots_s_tail_body; fold s t TM TN NA.
             eapply decodes_seq_app; [exact Hti_dec | eapply decodes_seq_app; [exact Hta_dec | eapply decodes_seq_app; [exact Htb_dec | exact Htend_dec]]]. }
           assert (Hinit_t : Forall (fun id => env_ts id = Some ots_f32_rt) (map id_main_res_acc (seq 0 NA))).
           { apply Forall_forall; intros id Hin; apply in_map_iff in Hin as [q [<- Hqin]]; apply in_seq in Hqin;
             rewrite Hts_same by (unfold id_main_res_acc; lia); apply Hres3; lia. }
           assert (Hyield_t : Forall (fun id => env_tend id = Some ots_f32_rt) (map id_t_acc (seq 0 NA))).
           { apply Forall_forall; intros id Hin; apply in_map_iff in Hin as [q [<- Hqin]]; apply in_seq in Hqin; apply Htend_hit; lia. }
           assert (Hbind_tr' : bind_types env_ts (map id_tail_res_acc (seq 0 NA)) (repeat ots_f32_rt (length (map id_tail_res_acc (seq 0 NA)))) = Some env4)
             by (rewrite length_map, length_seq; exact Hbind_tr).
           exists env4; split_and.
           ++ eapply decodes_seq_app; [exact Hts_dec | apply decodes_seq_single].
              unfold sdb_tail_loop, ots_sdb_spec, ots_s_tail_loop;
                cbn [sdb_tail_results_accs sdb_zero sdb_rem sdb_one sdb_main_results_accs
                     sdb_tail_iv sdb_tail_carry_accs sdb_tail_body sdb_tail_yield_accs]; fold s t NA.
              pose proof (decode_sb_for_f32 env_ts id_zero id_rem id_one id_tail_k
                (map id_tail_carry_acc (seq 0 NA))
                (map id_main_res_acc (seq 0 NA))
                (map id_tail_res_acc (seq 0 NA))
                (map id_t_acc (seq 0 NA))
                _ _ local env_tend env4
                (eb_zero _ Hb_ts) (eb_rem _ Hb_ts) (eb_one _ Hb_ts)
                Hinit_t
                ltac:(rewrite !length_map, !length_seq; reflexivity)
                ltac:(rewrite !length_map, !length_seq; reflexivity)
                ltac:(rewrite !length_map, !length_seq; reflexivity)
                Hbind_local Htbody_dec Hyield_t Hbind_tr') as Hfor.
              rewrite length_map, length_seq in Hfor; exact Hfor.
           ++ eapply ots_env_base_preserve; [exact Hb_ts | intros id Hid; apply Htr_miss; intros i _; unfold id_tail_res_acc, id_as, id_bs in *; lia].
           ++ exact Htr_hit.
           ++ intros id Hid; rewrite Htr_miss by (intros i Hi; unfold id_tail_res_acc; lia);
              rewrite Hts_same by lia; apply Hf3; lia.
Qed.

(** *** Phase 5: Epilogue *)
(** *** One output column of the epilogue *)
Lemma ots_epilogue_col_decodes : forall i rb j env_j,
  (i < TM)%nat -> (j < TN)%nat -> (rb < 220 * 1000)%nat ->
  env_j rb = Some ots_ix_rt ->
  env_j id_e_scl = Some ots_ix_rt ->
  env_j id_col0 = Some ots_ix_rt ->
  env_j (ots_id_c plan) = Some tc_rt ->
  env_j (id_tail_res_acc (i * TN + j)) = Some ots_f32_rt ->
  (ots_ep_on plan <> None -> env_j (id_e_row_base i + 7)%nat = Some ots_f32_rt) ->
  (forall ep cs, ots_ep_on plan = Some (ep, cs) -> forall k, (k < List.length (ote_lits ep))%nat -> env_j (id_e_lit k) = Some ots_f32_rt) ->
  (forall o, (o < 4)%nat -> env_j (id_e_col_base i j + o)%nat = None) ->
  (forall k, (k < 16)%nat -> env_j (id_e_ep i j k) = None) ->
  exists env', decodes_seq (ots_epilogue_col plan i rb j) (ots_s_epilogue_col plan i rb j) env_j env' /\
    (forall id, (id < id_e_col_base i j \/ id_e_col_base i j + 4 <= id)%nat -> env' id = env_j id).
Proof.
  intros i rb j env_j Hi Hj Hrb Hrbt Hscl Hcol0 Hc Hacc Hbias Hlit Hfc Hfe.
  pose proof ots_facts as Hf.
  assert (Hln_le : (LN <= 32)%nat) by lia.
  assert (Hcoff : 0 <= Z.of_nat ((j / 4) * (LN * 4) + j mod 4) < 2^64).
  { pose proof (nat_div_le_self j 4); pose proof (nat_mod_le_self j 4);
    assert (Z.of_nat ((j / 4) * (LN * 4)) <= 32 * (32 * 4)) by (apply nat_mul_Z_bound; lia); lia. }
  assert (HiTN_le : (i * TN <= 32 * 32)%nat) by (apply Nat.mul_le_mono; lia).
  unfold ots_epilogue_col, ots_s_epilogue_col, ots_epilogue_publish, ots_s_epilogue_publish, ots_c_type, sb_addi; fold s t LN TN.
  assert (Hb_range : (220 * 1000 <= id_e_col_base i j /\ id_e_col_base i j + 4 <= 230 * 1000)%nat)
    by (unfold id_e_col_base; lia).
  set (b := id_e_col_base i j) in *.
  set (e1 := extend_type env_j b ots_ix_rt).
  set (e2 := extend_type e1 (b + 1)%nat ots_ix_rt).
  set (e3 := extend_type e2 (b + 2)%nat ots_i1_rt).
  set (e4 := extend_type e3 (b + 3)%nat ots_ix_rt).
  assert (He4 : forall id, (id < b \/ b + 4 <= id)%nat -> e4 id = env_j id)
    by (intros id Hid; unfold e4, e3, e2, e1; repeat rewrite extend_type_neq by lia; reflexivity).
  assert (Hc4 : e4 (ots_id_c plan) = Some tc_rt) by (rewrite He4 by (ots_id_facts; lia); exact Hc).
  assert (Hix4 : e4 (b + 3)%nat = Some ots_ix_rt) by apply extend_type_same.
  assert (Hpub : exists e_end, decodes_seq
      ((match ots_ep_on plan with None => [] | Some (ep, _) => ots_ep_code plan i j 0 (ote_graph ep) end) ++
         [sb_store (ots_ep_value plan i j) (ots_id_c plan) (NormalizedFloatingMemref Binary32 GlobalSpace [Some (ots_c_extent plan)] NormalizedIdentity) (b + 3)%nat])
      ((match ots_ep_on plan with None => [] | Some (ep, _) => ots_s_ep_code plan i j 0 (ote_graph ep) end) ++
         [StoreInstruction (ots_id_c plan) (ots_ep_value plan i j) [(b + 3)%nat]])
      e4 e_end).
  { unfold ots_ep_value; destruct (ots_ep_on plan) as [[ep cs]|] eqn:On.
    - destruct (ots_ep_on_facts plan ep cs On) as [_ [_ [Hg [[Hpos Hle] [Hlast [Hll _]]]]]].
      destruct (ots_ep_code_decodes plan i j (List.length (ote_lits ep)) (ote_graph ep) [] e4 Hg) as [e5 [D5 [T5 K5]]];
        change (gt_tn (ots_tile plan)) with TN in *.
      + cbn [List.length]; lia.
      + lia.
      + lia.
      + exact Hll.
      + rewrite He4 by (unfold id_tail_res_acc; lia); exact Hacc.
      + rewrite He4 by (unfold id_e_row_base; lia); apply Hbias; first [discriminate | rewrite On; discriminate].
      + intros k Hk; rewrite He4 by (unfold id_e_lit; lia); apply (Hlit ep cs); [first [reflexivity | exact On] | exact Hk].
      + intros m Hm; cbn [List.length] in Hm; lia.
      + intros m Hm; rewrite He4 by (unfold id_e_ep; lia); apply Hfe; lia.
      + cbn [List.length app] in D5, T5, K5.
        exists e5; eapply decodes_seq_app; [exact D5|].
        eapply decodes_seq_cons; [apply decode_sb_store_f32 with (space := GlobalSpace) (extent := ots_c_extent plan);
          [ exact Hc_ext
          | rewrite K5 by (intros m Hm; unfold id_e_ep; ots_id_facts; lia); exact Hc4
          | rewrite T5 by lia; unfold ots_ep_type; rewrite ots_last_nth by (intros E; rewrite E in Hpos; cbn in Hpos; lia); rewrite Hlast; reflexivity
          | rewrite K5 by (intros m Hm; unfold id_e_ep; lia); exact Hix4 ] | apply decodes_seq_nil].
    - exists e4; cbn [app]; change (gt_tn (ots_tile plan)) with TN in *.
      eapply decodes_seq_cons; [apply decode_sb_store_f32 with (space := GlobalSpace) (extent := ots_c_extent plan);
        [ exact Hc_ext | exact Hc4 | rewrite He4 by (unfold id_tail_res_acc; lia); exact Hacc | exact Hix4 ] | apply decodes_seq_nil]. }
  destruct Hpub as [e_end Hpub].
  exists e3; split.
  - eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hcoff | replace b with (b + 0)%nat by lia; apply Hfc; lia] |].
    eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | rewrite extend_type_neq by (unfold id_e_scl; lia); exact Hscl | apply extend_type_same | rewrite extend_type_neq by lia; apply Hfc; lia] |].
    eapply decodes_seq_cons; [apply decode_sb_cmpi; [apply extend_type_same | unfold e2, e1; repeat (rewrite extend_type_neq by (unfold id_col0; lia)); exact Hcol0 | unfold e2, e1; repeat (rewrite extend_type_neq by lia); apply Hfc; lia] |].
    eapply decodes_seq_cons; [eapply decode_sb_if_void; [apply extend_type_same | ] | apply decodes_seq_nil].
    eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | unfold e3, e2, e1; repeat (rewrite extend_type_neq by lia); exact Hrbt | unfold e3, e2; repeat (rewrite extend_type_neq by lia); apply extend_type_same | unfold e3, e2, e1; repeat (rewrite extend_type_neq by lia); apply Hfc; lia] |].
    exact Hpub.
  - intros id Hid; unfold e3, e2, e1; repeat rewrite extend_type_neq by lia; reflexivity.
Qed.

Lemma ots_epilogue_decodes : forall env4,
  ots_env_base env4 ->
  (forall q, (q < NA)%nat -> env4 (id_tail_res_acc q) = Some ots_f32_rt) ->
  (forall id, ((130 <= id < 20 * 1000 /\ id <> id_as /\ id <> id_bs) \/ (210 * 1000 <= id))%nat -> env4 id = None) ->
  exists env5, decodes_seq (ots_epilogue plan) (ots_s_epilogue plan) env4 env5.
Proof.
  intros env4 Hb4 Hres4 Hf4.
  pose proof ots_facts as Hf.
  assert (Hlm_le : (LM <= 32)%nat) by lia.
  assert (Hln_le : (LN <= 32)%nat) by lia.
  assert (Hebase : exists env_eb,
    decodes_seq
      [ sb_addi id_e_sr0 id_rowb id_wm;
        sb_addi id_e_srl id_e_sr0 id_lm4;
        sb_addi id_e_sc0 id_colb id_wn;
        sb_addi id_e_scl id_e_sc0 id_ln4 ]
      [ ots_s_binop id_e_sr0 Add id_rowb id_wm;
        ots_s_binop id_e_srl Add id_e_sr0 id_lm4;
        ots_s_binop id_e_sc0 Add id_colb id_wn;
        ots_s_binop id_e_scl Add id_e_sc0 id_ln4 ]
      env4 env_eb /\
    ots_env_base env_eb /\
    env_eb id_e_srl = Some ots_ix_rt /\ env_eb id_e_scl = Some ots_ix_rt /\
    (forall id, (id < 130 \/ 134 <= id)%nat -> env_eb id = env4 id)).
  { unfold sb_addi; eexists; split_and.
    - eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | apply (eb_rowb _ Hb4) | apply (eb_wm _ Hb4) | apply Hf4; unfold id_e_sr0, id_as, id_bs; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | apply extend_type_same | ots_ext_lookup; apply (eb_lm4 _ Hb4) | ots_ext_lookup; apply Hf4; unfold id_e_srl, id_as, id_bs; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | ots_ext_lookup; apply (eb_colb _ Hb4) | ots_ext_lookup; apply (eb_wn _ Hb4) | ots_ext_lookup; apply Hf4; unfold id_e_sc0, id_as, id_bs; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | apply extend_type_same | ots_ext_lookup; apply (eb_ln4 _ Hb4) | ots_ext_lookup; apply Hf4; unfold id_e_scl, id_as, id_bs; lia] |].
      apply decodes_seq_nil.
    - eapply ots_env_base_preserve; [exact Hb4 | intros id Hid; unfold id_as, id_bs in Hid; ots_ext_lookup; reflexivity].
    - ots_ext_lookup.
    - ots_ext_lookup.
    - intros id Hid; repeat (rewrite extend_type_neq by (unfold id_e_sr0, id_e_srl, id_e_sc0, id_e_scl; lia)); reflexivity. }
  destruct Hebase as [env_eb [Heb_dec [Hb_eb [Hsrl [Hscl Heb_same]]]]].
  assert (Hlits : exists env_l, decodes_seq (ots_epilogue_lits plan) (ots_s_epilogue_lits plan) env_eb env_l /\
    (forall ep cs, ots_ep_on plan = Some (ep, cs) -> forall k, (k < List.length (ote_lits ep))%nat -> env_l (id_e_lit k) = Some ots_f32_rt) /\
    (forall id, (id < 134 \/ 150 <= id)%nat -> env_l id = env_eb id)).
  { unfold ots_epilogue_lits, ots_s_epilogue_lits.
    destruct (ots_ep_on plan) as [[ep cs]|] eqn:On.
    - destruct (ots_ep_on_facts plan ep cs On) as [_ [_ [_ [_ [_ [Hll [Hraw _]]]]]]].
      destruct (ots_lits_decodes (fun k => nth k (ote_lits ep) 0) (List.length (ote_lits ep)) 0 env_eb) as [env_l [D [T F]]].
      + lia.
      + intros k Hk; apply Hraw; lia.
      + intros k Hk; rewrite Heb_same by (unfold id_e_lit; lia); apply Hf4; unfold id_e_lit, id_as, id_bs; left; lia.
      + exists env_l; split; [exact D | split].
        * intros ep' cs' On' k Hk; first [rewrite On in On' | idtac]; injection On' as <- <-; apply T; lia.
        * intros id Hid; apply F; unfold id_e_lit; lia.
    - exists env_eb; split; [apply decodes_seq_nil | split; [intros ? ? E; discriminate E | intros; reflexivity]]. }
  destruct Hlits as [env_l [Hl_dec [Hl_typed Hl_same]]].
  assert (Hb_l : ots_env_base env_l)
    by (eapply ots_env_base_preserve; [exact Hb_eb | intros id Hid; apply Hl_same; unfold id_as, id_bs in Hid; lia]).
  assert (Hl4 : forall id, (id < 130 \/ 150 <= id)%nat -> env_l id = env4 id)
    by (intros id Hid; rewrite Hl_same by lia; apply Heb_same; lia).
  assert (Hsrl_l : env_l id_e_srl = Some ots_ix_rt) by (rewrite Hl_same by (unfold id_e_srl; lia); exact Hsrl).
  assert (Hscl_l : env_l id_e_scl = Some ots_ix_rt) by (rewrite Hl_same by (unfold id_e_scl; lia); exact Hscl).
  destruct (decodes_seq_flat_map (ots_epilogue_row plan) (ots_s_epilogue_row plan)
    (fun done env_r => forall id, (id < 210 * 1000 \/ 210 * 1000 + 8 * length done <= id)%nat -> env_r id = env_l id)
    (seq 0 TM) env_l) as [env5 [Hrows_dec _]].
  - intros done i after env_r Hsplit Hr_same.
    destruct (seq_split 0 TM done i after Hsplit) as [Hi_eq [Hi_lt _]].
    assert (Hroff : 0 <= Z.of_nat ((i / 4) * (LM * 4) + i mod 4) < 2^64).
    { pose proof (nat_div_le_self i 4); pose proof (nat_mod_le_self i 4);
      assert (Z.of_nat ((i / 4) * (LM * 4)) <= 32 * (32 * 4)) by (apply nat_mul_Z_bound; lia); lia. }
    assert (Hfr_r : forall o, (o < 8)%nat -> env_r (id_e_row_base i + o)%nat = None).
    { intros o Ho; rewrite Hr_same by (unfold id_e_row_base; lia); rewrite Hl4 by (unfold id_e_row_base; lia); apply Hf4; unfold id_e_row_base; right; lia. }
    unfold ots_epilogue_row, ots_s_epilogue_row, sb_addi, sb_muli; fold s t LM TN.
    set (b := id_e_row_base i) in *.
    (* Build outer 5 instructions of row i *)
    set (env_r1 := extend_type env_r b ots_ix_rt).
    set (env_r2 := extend_type env_r1 (b + 1)%nat ots_ix_rt).
    set (env_r3 := extend_type env_r2 (b + 2)%nat ots_i1_rt).
    set (env_r4 := extend_type env_r3 (b + 3)%nat ots_i1_rt).
    set (env_r5 := extend_type env_r4 (b + 4)%nat ots_i1_rt).
    set (env_rb := extend_type env_r5 (b + 5)%nat ots_ix_rt).
    assert (Hb_lo : (b = 210 * 1000 + 8 * i /\ b + 8 <= 220 * 1000)%nat).
    { unfold b, id_e_row_base; lia. }
    assert (Hfar : forall id, (id < 210 * 1000 \/ b + 8 <= id)%nat -> env_rb id = env_l id).
    { intros id Hid; unfold env_rb, env_r5, env_r4, env_r3, env_r2, env_r1;
        repeat rewrite extend_type_neq by lia; apply Hr_same; lia. }
    assert (Hsetup : exists env_rs,
      decodes_seq (ots_epilogue_row_setup plan i) (ots_s_epilogue_row_setup plan i) env_rb env_rs /\
      (forall id, id <> (b + 6)%nat -> id <> (b + 7)%nat -> env_rs id = env_rb id) /\
      (ots_ep_on plan <> None -> env_rs (b + 7)%nat = Some ots_f32_rt)).
    { unfold ots_epilogue_row_setup, ots_s_epilogue_row_setup, ots_d_type, sb_remui.
      destruct (ots_ep_on plan) as [[ep cs]|] eqn:On.
      - destruct (ots_ep_on_facts plan ep cs On) as [_ [Conv [_ [_ [_ [_ [_ [Hext Hdext]]]]]]]].
        eexists; split; [|split].
        + eapply decodes_seq_cons; [apply decode_sb_idx_binop;
            [ reflexivity
            | unfold env_rb, env_r5, env_r4, env_r3, env_r2; repeat rewrite extend_type_neq by lia; apply extend_type_same
            | rewrite Hfar by (unfold id_c_oc; lia); apply (eb_oc _ Hb_l); rewrite Conv; discriminate
            | unfold env_rb, env_r5, env_r4, env_r3, env_r2, env_r1; repeat rewrite extend_type_neq by lia; apply Hfr_r; lia ] |].
          eapply decodes_seq_cons; [apply decode_sb_load_f32 with (space := GlobalSpace) (extent := ots_d_extent plan);
            [ rewrite Hdext; lia
            | rewrite extend_type_neq by (unfold id_d; lia); rewrite Hfar by (unfold id_d; lia); apply (eb_d _ Hb_l); rewrite On; discriminate
            | apply extend_type_same
            | rewrite extend_type_neq by lia; unfold env_rb, env_r5, env_r4, env_r3, env_r2, env_r1; repeat rewrite extend_type_neq by lia; apply Hfr_r; lia ] |].
          apply decodes_seq_nil.
        + intros id H6 H7; repeat rewrite extend_type_neq by lia; reflexivity.
        + intros _; apply extend_type_same.
      - exists env_rb; split; [apply decodes_seq_nil | split; [intros; reflexivity | intros C; exfalso; apply C; reflexivity]]. }
    destruct Hsetup as [env_rs [Hrs_dec [Hrs_same Hrs_d]]].
    assert (Hrs_far : forall id, (id < 210 * 1000 \/ b + 8 <= id)%nat -> env_rs id = env_l id)
      by (intros id Hid; rewrite Hrs_same by lia; apply Hfar; exact Hid).
    assert (Hcols : exists env_c_end,
      decodes_seq (flat_map (ots_epilogue_col plan i (b + 5)%nat) (seq 0 TN))
                  (flat_map (ots_s_epilogue_col plan i (b + 5)%nat) (seq 0 TN)) env_rs env_c_end).
    { destruct (decodes_seq_flat_map (ots_epilogue_col plan i (b + 5)%nat) (ots_s_epilogue_col plan i (b + 5)%nat)
        (fun d_j env_j => forall id, (id < 220 * 1000 + 128 * i \/ 220 * 1000 + 128 * i + 4 * length d_j <= id)%nat -> env_j id = env_rs id)
        (seq 0 TN) env_rs) as [env_c_end [Hc_dec _]].
      - intros d_j j a_j env_j Hjsplit Hj_same.
        destruct (seq_split 0 TN d_j j a_j Hjsplit) as [Hj_eq [Hj_lt _]].
        assert (Hj_rs : forall id, (id < 220 * 1000 \/ 230 * 1000 <= id)%nat -> env_j id = env_rs id)
          by (intros id Hid; apply Hj_same; lia).
        assert (HiTN : (i * TN + j < NA)%nat).
        { unfold NA, ots_na. assert (Hi_le : (S i <= TM)%nat) by lia.
          pose proof (Nat.mul_le_mono_r (S i) TM TN Hi_le); cbn in H; lia. }
        assert (HiTN_le : (i * TN <= 32 * 32)%nat) by (apply Nat.mul_le_mono; lia).
        destruct (ots_epilogue_col_decodes i (b + 5)%nat j env_j) as [env' [Dj Fj]].
        + lia.
        + lia.
        + lia.
        + rewrite Hj_rs by lia; rewrite Hrs_same by lia; unfold env_rb; apply extend_type_same.
        + rewrite Hj_rs by (unfold id_e_scl; lia); rewrite Hrs_far by (unfold id_e_scl; lia); exact Hscl_l.
        + rewrite Hj_rs by (unfold id_col0; lia); rewrite Hrs_far by (unfold id_col0; lia); apply (eb_col0 _ Hb_l).
        + rewrite Hj_rs by (ots_id_facts; lia); rewrite Hrs_far by (ots_id_facts; lia); apply (eb_c _ Hb_l).
        + rewrite Hj_rs by (unfold id_tail_res_acc; lia); rewrite Hrs_far by (unfold id_tail_res_acc; lia);
            rewrite Hl4 by (unfold id_tail_res_acc; lia); apply Hres4; exact HiTN.
        + intros On; change (id_e_row_base i) with b; rewrite Hj_rs by lia; apply Hrs_d, On.
        + intros ep cs On k Hk; destruct (ots_ep_on_facts plan ep cs On) as [_ [_ [_ [_ [_ [Hll _]]]]]].
          rewrite Hj_rs by (unfold id_e_lit; lia); rewrite Hrs_far by (unfold id_e_lit; lia); exact (Hl_typed ep cs On k Hk).
        + intros o Ho; rewrite Hj_same by (unfold id_e_col_base; lia); rewrite Hrs_far by (unfold id_e_col_base; lia);
            rewrite Hl4 by (unfold id_e_col_base; lia); apply Hf4; unfold id_e_col_base; right; lia.
        + intros k Hk; rewrite Hj_same by (unfold id_e_ep; lia); rewrite Hrs_far by (unfold id_e_ep; lia);
            rewrite Hl4 by (unfold id_e_ep; lia); apply Hf4; unfold id_e_ep; right; lia.
        + exists env'; split; [exact Dj|].
          intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
          rewrite Fj by (unfold id_e_col_base; lia); apply Hj_same; lia.
      - intros; reflexivity.
      - exists env_c_end; exact Hc_dec. }
    destruct Hcols as [env_c_end Hcols_dec].
    exists env_r5; split.
    + eapply decodes_seq_cons; [apply decode_sb_const_idx; [exact Hroff | replace b with (b + 0)%nat by lia; apply Hfr_r; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | unfold env_r1; rewrite extend_type_neq by (unfold id_e_srl; lia); rewrite Hr_same by (unfold id_e_srl; lia); exact Hsrl_l | apply extend_type_same | unfold env_r1; rewrite extend_type_neq by lia; apply Hfr_r; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_cmpi; [apply extend_type_same | unfold env_r2, env_r1; repeat (rewrite extend_type_neq by (unfold id_row0; lia)); rewrite Hr_same by (unfold id_row0; lia); apply (eb_row0 _ Hb_l) | unfold env_r2, env_r1; repeat (rewrite extend_type_neq by lia); apply Hfr_r; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_cmpi; [unfold env_r3; rewrite extend_type_neq by lia; apply extend_type_same | unfold env_r3, env_r2, env_r1; repeat (rewrite extend_type_neq by (ots_id_facts; lia)); rewrite Hr_same by (ots_id_facts; lia); apply (eb_rows _ Hb_l) | unfold env_r3, env_r2, env_r1; repeat (rewrite extend_type_neq by lia); apply Hfr_r; lia] |].
      eapply decodes_seq_cons; [apply decode_sb_andi; [unfold env_r4; rewrite extend_type_neq by lia; apply extend_type_same | apply extend_type_same | unfold env_r4, env_r3, env_r2, env_r1; repeat (rewrite extend_type_neq by lia); apply Hfr_r; lia] |].
      eapply decodes_seq_cons; [eapply decode_sb_if_void; [apply extend_type_same | ] | apply decodes_seq_nil].
      eapply decodes_seq_cons; [apply decode_sb_idx_binop; [reflexivity | unfold env_r5, env_r4, env_r3; repeat (rewrite extend_type_neq by lia); apply extend_type_same | unfold env_r5, env_r4, env_r3, env_r2, env_r1; repeat (rewrite extend_type_neq by (unfold id_c_n; lia)); rewrite Hr_same by (unfold id_c_n; lia); apply (eb_c_n _ Hb_l) | unfold env_r5, env_r4, env_r3, env_r2, env_r1; repeat (rewrite extend_type_neq by lia); apply Hfr_r; lia] |].
      eapply decodes_seq_app; [exact Hrs_dec | exact Hcols_dec].
    + intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
      unfold env_r5, env_r4, env_r3, env_r2, env_r1; repeat (rewrite extend_type_neq by lia); apply Hr_same; lia.
  - intros; reflexivity.
  - exists env5; unfold ots_epilogue, ots_s_epilogue; eapply decodes_seq_app; [exact Heb_dec | eapply decodes_seq_app; [exact Hl_dec | exact Hrows_dec]].
Qed.

(** *** Full function decoding theorem *)
(** The body decodes from any initial type environment that types the
    caller parameters (with the count at [ots_count_param plan]) and the two
    workgroup views, and leaves every identity from [10] up (other than the
    views) unbound. *)
Lemma ots_body_decodes_from : forall env0,
  env0 (ots_view_a plan) = Some ta_rt -> env0 (ots_view_b plan) = Some tb_rt -> env0 (ots_id_c plan) = Some tc_rt -> env0 (ots_id_rows plan) = Some ots_ix_rt ->
  (ots_conv plan = None -> env0 (ots_count_param plan) = Some ots_ix_rt) ->
  (ots_ep_on plan <> None -> env0 id_d = Some td_rt) -> env0 id_as = Some tas_rt -> env0 id_bs = Some tbs_rt ->
  (forall id, (10 <= id)%nat -> id <> id_as -> id <> id_bs -> env0 id = None) ->
  decode_normalized_body Index64 env0 KernelTerminator [] (ots_candidate_body plan) = Some (ots_structured_body plan) /\
  check_region Index64 env0 ReturnExit [] (ots_structured_body plan) = true.
Proof.
  intros env0 H0a H0b H0c H0r H0k H0d H0as H0bs H0fresh.
  pose proof ots_facts as Hf.
  destruct (ots_setup_decodes env0 H0a H0b H0c H0r H0k H0d H0as H0bs H0fresh) as [env1 [Hdec1 [Hb1 Hf1]]].
  destruct (ots_prologue_stage_decodes env1 Hb1 Hf1) as [env2 [Hdec2 [Hb2 [Hpro1 Hf2]]]].
  destruct (ots_steady_loop_decodes env2 Hb2 Hpro1 Hf2) as [env2' [Hdec2' [Hb2' [Hsta2 [Hsth2 Hf2']]]]].
  destruct (ots_main_loop_decodes env2' Hb2' Hsta2 Hsth2 Hf2') as [env3 [Hdec3 [Hb3 [Hres3 Hf3]]]].
  destruct (ots_tail_decodes env3 Hb3 Hres3 Hf3) as [env4 [Hdec4 [Hb4 [Hres4 Hf4]]]].
  destruct (ots_epilogue_decodes env4 Hb4 Hres4 Hf4) as [env5 Hdec5].
  assert (Hfull_seq : decodes_seq
    (ots_setup plan ++ ots_prologue_stage plan ++ [sb_barrier site_prologue; sdb_steady_loop (ots_sdb_spec plan); sdb_main_loop (ots_sdb_spec plan)] ++
     ots_tail_setup ++ [sdb_tail_loop (ots_sdb_spec plan)] ++ ots_epilogue plan)
    (ots_s_setup plan ++ ots_s_prologue_stage plan ++ [ots_s_barrier site_prologue; ots_s_steady_loop plan; ots_s_main_loop plan] ++
     ots_s_tail_setup ++ [ots_s_tail_loop plan] ++ ots_s_epilogue plan)
    env0 env5).
  { eapply decodes_seq_app; [exact Hdec1|].
    eapply decodes_seq_app; [exact Hdec2|].
    eapply decodes_seq_app; [eapply decodes_seq_cons; [apply decode_sb_barrier | eapply decodes_seq_app with (n1 := [sdb_steady_loop (ots_sdb_spec plan)]) (s1 := [ots_s_steady_loop plan]); [exact Hdec2' | exact Hdec3]] |].
    rewrite (app_assoc ots_tail_setup), (app_assoc ots_s_tail_setup).
    eapply decodes_seq_app; [exact Hdec4 | exact Hdec5]. }
  destruct Hfull_seq as [Dfull Cfull].
  destruct (decode_sb_return env5) as [Dret Cret].
  split.
  - unfold ots_candidate_body, build_sync_double_buffer, ots_structured_body;
      cbn [sdb_setup sdb_prologue_stage sdb_site_prologue sdb_tail_setup sdb_epilogue].
    exact (Dfull KernelTerminator [] sb_return (RegionEnd ReturnExit []) Dret).
  - unfold ots_structured_body; exact (Cfull ReturnExit [] (RegionEnd ReturnExit []) Cret).
Qed.

Ltac ots_bind0 :=
  cbn [bind_types]; unfold bind_type; cbn [empty_type_environment];
  repeat (rewrite extend_type_neq by (unfold id_a, id_b, id_c, id_d, id_rows, id_c_ep, id_rows_ep, id_spare, id_as, id_bs; lia); cbn [empty_type_environment]);
  reflexivity.

Theorem ots_decode_function_local :
  exists decoded,
    decode_normalized_function Index64 (ots_candidate_function plan) = Some decoded /\
    decoded_function_symbol decoded = ots_symbol plan /\
    decoded_function_role decoded = KernelFunction /\
    decoded_function_parameters decoded = ots_signature plan /\
    decoded_function_returns decoded = [] /\
    decoded_function_properties decoded = ots_properties s t /\
    decoded_function_body decoded = ots_structured_body plan /\
    decoded_function_workgroup decoded = [ots_as_declaration t; ots_bs_declaration BT t].
Proof.
  pose proof ots_facts as Hf.
  (* Attributes *)
  assert (Hattrs : decode_function_properties KernelFunction (ots_function_attributes plan) =
    Some {| property_visibility := None;
            property_known_block := Some {| dim_x := Z.of_nat (gt_threads t); dim_y := 1; dim_z := 1 |};
            property_known_grid := Some {| dim_x := Z.of_nat (gt_grid s t); dim_y := 1; dim_z := 1 |} |}).
  { unfold decode_function_properties, ots_function_attributes; fold s t;
    cbn -[known_dimensions_validb gt_threads gt_grid].
    replace (known_dimensions_validb {| dim_x := Z.of_nat (gt_threads t); dim_y := 1; dim_z := 1 |}) with true
      by (symmetry; apply known_dimensions_validb_spec; unfold known_dimensions_valid, dimensions_positive, dimensions_representable;
          cbn [dim_x dim_y dim_z]; change (scalar_half Index32 Index) with (2^31); lia).
    replace (known_dimensions_validb {| dim_x := Z.of_nat (gt_grid s t); dim_y := 1; dim_z := 1 |}) with true
      by (symmetry; apply known_dimensions_validb_spec; unfold known_dimensions_valid, dimensions_positive, dimensions_representable;
          cbn [dim_x dim_y dim_z]; change (scalar_half Index32 Index) with (2^31); lia).
    reflexivity. }
  assert (Hwg : decode_attribution_list Index64 WorkgroupAttribution (ots_function_workgroup plan) =
    Some [(ots_as_declaration t, tas_rt); (ots_bs_declaration BT t, tbs_rt)]).
  { unfold ots_function_workgroup; cbn [decode_attribution_list];
    unfold decode_static_attribution, ots_as_type, ots_bs_type; cbn [snd fst]; fold t BT.
    rewrite (decode_ots_memref_type WorkgroupSpace (Z.of_nat (gt_a_scratch t)) ots_as_ext).
    rewrite (decode_ots_memref_type WorkgroupSpace (Z.of_nat (ots_b_scratch BT t)) ots_bs_ext).
    reflexivity. }
  destruct (ots_conv plan) as [cs|] eqn:Conv; [|destruct (ots_wide plan) eqn:Wide].
  - (* The convolution layout: [(B, A, D, C, rows)] with an epilogue, [(B, A, C, rows)] without. *)
    destruct (ots_ep_on plan) as [[ep cs']|] eqn:On.
    + destruct (ots_ep_on_facts plan ep cs' On) as [_ [_ [_ [_ [_ [_ [_ [Hd_ext0 Hdext]]]]]]]].
      assert (Hd_ext : 0 <= ots_d_extent plan < 2^63) by (rewrite Hdext; lia).
      set (env0 := (extend_type (extend_type (extend_type (extend_type (extend_type (extend_type (extend_type empty_type_environment id_a tb_rt) id_b ta_rt) id_d td_rt) id_c_ep tc_rt) id_rows_ep ots_ix_rt) id_as tas_rt) id_bs tbs_rt)).
      assert (Hbind0 : bind_types empty_type_environment
        [id_a; id_b; id_d; id_c_ep; id_rows_ep; id_as; id_bs]
        [tb_rt; ta_rt; td_rt; tc_rt; ots_ix_rt; tas_rt; tbs_rt] = Some env0) by ots_bind0.
      assert (Hbd : decode_normalized_body Index64 env0 KernelTerminator [] (ots_candidate_body plan) = Some (ots_structured_body plan) /\
        check_region Index64 env0 ReturnExit [] (ots_structured_body plan) = true).
      { assert (Hidc : ots_id_c plan = id_c_ep) by (unfold ots_id_c; rewrite On; reflexivity).
        apply ots_body_decodes_from; unfold ots_view_a, ots_view_b, ots_id_rows; rewrite ?Hidc, ?Conv; try discriminate;
        try (intros _; unfold env0; ots_ext_lookup; fail); try (unfold env0; ots_ext_lookup; fail).
        intros id Hge Hnas Hnbs; unfold env0;
          repeat (rewrite extend_type_neq by (unfold id_a, id_b, id_c, id_d, id_rows, id_c_ep, id_rows_ep, id_spare, id_as, id_bs in *; lia)); reflexivity. }
      destruct Hbd as [Hbody_dec Hbody_chk].
      unfold decode_normalized_function, ots_candidate_function;
        cbn [function_operation function_symbol function_parameters function_returns
             function_workgroup function_private function_attributes function_region_count
             function_extra_fields function_operands function_results function_body].
      change (decode_role "gpu.func") with (Some KernelFunction); cbv iota.
      rewrite Hattrs.
      assert (Hparams : decode_annotations Index64 (ots_function_parameters plan) = Some [tb_rt; ta_rt; td_rt; tc_rt; ots_ix_rt]).
      { unfold ots_function_parameters; rewrite Conv, On; unfold ots_a_type, ots_b_type, ots_c_type, ots_d_type, sb_ix; cbn [decode_annotations].
        rewrite !decode_ots_memref_type by assumption; reflexivity. }
      rewrite Hparams, Hwg; cbn [decode_type_list decode_attribution_list].
      replace (negb (String.eqb (ots_symbol plan) "")) with true
        by (symmetry; apply Bool.negb_true_iff; destruct (String.eqb_spec (ots_symbol plan) ""); [contradiction | reflexivity]).
      cbn [Nat.eqb length forallb caller_parameterb role_signatureb space_eqb andb].
      cbn [decode_normalized_region sb_region normalized_block_count normalized_region_attributes
           normalized_block_arguments Nat.eqb no_attributes].
      assert (Hreg_ann : decode_annotations Index64 (ots_function_parameters plan ++ ots_function_workgroup plan) =
        Some [tb_rt; ta_rt; td_rt; tc_rt; ots_ix_rt; tas_rt; tbs_rt]).
      { unfold ots_function_parameters, ots_function_workgroup; rewrite Conv, On; cbn [app decode_annotations];
        unfold ots_a_type, ots_b_type, ots_c_type, ots_d_type, ots_as_type, ots_bs_type, sb_ix; fold t.
        rewrite !decode_ots_memref_type by first [exact Ha_ext | exact Hb_ext | exact Hc_ext | exact Hd_ext | exact ots_as_ext | exact ots_bs_ext].
        reflexivity. }
      rewrite Hreg_ann.
      replace (map fst (ots_function_parameters plan ++ ots_function_workgroup plan))
        with [id_a; id_b; id_d; id_c_ep; id_rows_ep; id_as; id_bs] by (unfold ots_function_parameters; rewrite Conv, On; reflexivity).
      cbn [role_terminator terminator_exit]; rewrite Hbind0, Hbody_dec, Hbody_chk.
      cbn [decoded_argument_ids decoded_argument_types decoded_body map fst snd app];
        change (attribution_identity (ots_as_declaration t)) with id_as;
        change (attribution_identity (ots_bs_declaration BT t)) with id_bs;
        unfold ots_function_parameters, ots_function_workgroup; rewrite ?Conv, ?On;
        cbn [map fst app andb decoded_argument_ids decoded_argument_types decoded_body].
      change (caller_parameterb ta_rt) with true; change (caller_parameterb tb_rt) with true;
        change (caller_parameterb tc_rt) with true; change (caller_parameterb td_rt) with true; change (caller_parameterb ots_ix_rt) with true;
        cbn [andb].
      rewrite (list_equalb_refl _ Nat.eqb Nat.eqb_refl), (list_equalb_refl _ runtime_type_eqb runtime_type_eqb_refl).
      cbn [andb].
      unfold ots_signature; rewrite Conv, On.
      eexists; split_and; reflexivity.
    + set (env0 := (extend_type (extend_type (extend_type (extend_type (extend_type (extend_type empty_type_environment id_a tb_rt) id_b ta_rt) id_c tc_rt) id_rows ots_ix_rt) id_as tas_rt) id_bs tbs_rt)).
      assert (Hbind0 : bind_types empty_type_environment
        [id_a; id_b; id_c; id_rows; id_as; id_bs]
        [tb_rt; ta_rt; tc_rt; ots_ix_rt; tas_rt; tbs_rt] = Some env0) by ots_bind0.
      assert (Hbd : decode_normalized_body Index64 env0 KernelTerminator [] (ots_candidate_body plan) = Some (ots_structured_body plan) /\
        check_region Index64 env0 ReturnExit [] (ots_structured_body plan) = true).
      { assert (Hidc : ots_id_c plan = id_c) by (unfold ots_id_c; rewrite On; reflexivity).
        apply ots_body_decodes_from; unfold ots_view_a, ots_view_b, ots_id_rows; rewrite ?Hidc, ?Conv; try discriminate;
        try (rewrite On; intros C; exfalso; apply C; reflexivity); try (unfold env0; ots_ext_lookup; fail).
        intros id Hge Hnas Hnbs; unfold env0;
          repeat (rewrite extend_type_neq by (unfold id_a, id_b, id_c, id_d, id_rows, id_c_ep, id_rows_ep, id_spare, id_as, id_bs in *; lia)); reflexivity. }
      destruct Hbd as [Hbody_dec Hbody_chk].
      unfold decode_normalized_function, ots_candidate_function;
        cbn [function_operation function_symbol function_parameters function_returns
             function_workgroup function_private function_attributes function_region_count
             function_extra_fields function_operands function_results function_body].
      change (decode_role "gpu.func") with (Some KernelFunction); cbv iota.
      rewrite Hattrs.
      assert (Hparams : decode_annotations Index64 (ots_function_parameters plan) = Some [tb_rt; ta_rt; tc_rt; ots_ix_rt]).
      { unfold ots_function_parameters; rewrite Conv, On; unfold ots_a_type, ots_b_type, ots_c_type, sb_ix; cbn [decode_annotations].
        rewrite !decode_ots_memref_type by assumption; reflexivity. }
      rewrite Hparams, Hwg; cbn [decode_type_list decode_attribution_list].
      replace (negb (String.eqb (ots_symbol plan) "")) with true
        by (symmetry; apply Bool.negb_true_iff; destruct (String.eqb_spec (ots_symbol plan) ""); [contradiction | reflexivity]).
      cbn [Nat.eqb length forallb caller_parameterb role_signatureb space_eqb andb].
      cbn [decode_normalized_region sb_region normalized_block_count normalized_region_attributes
           normalized_block_arguments Nat.eqb no_attributes].
      assert (Hreg_ann : decode_annotations Index64 (ots_function_parameters plan ++ ots_function_workgroup plan) =
        Some [tb_rt; ta_rt; tc_rt; ots_ix_rt; tas_rt; tbs_rt]).
      { unfold ots_function_parameters, ots_function_workgroup; rewrite Conv, On; cbn [app decode_annotations];
        unfold ots_a_type, ots_b_type, ots_c_type, ots_as_type, ots_bs_type, sb_ix; fold t.
        rewrite !decode_ots_memref_type by first [exact Ha_ext | exact Hb_ext | exact Hc_ext | exact ots_as_ext | exact ots_bs_ext].
        reflexivity. }
      rewrite Hreg_ann.
      replace (map fst (ots_function_parameters plan ++ ots_function_workgroup plan))
        with [id_a; id_b; id_c; id_rows; id_as; id_bs] by (unfold ots_function_parameters; rewrite Conv, On; reflexivity).
      cbn [role_terminator terminator_exit]; rewrite Hbind0, Hbody_dec, Hbody_chk.
      cbn [decoded_argument_ids decoded_argument_types decoded_body map fst snd app];
        change (attribution_identity (ots_as_declaration t)) with id_as;
        change (attribution_identity (ots_bs_declaration BT t)) with id_bs;
        unfold ots_function_parameters, ots_function_workgroup; rewrite ?Conv, ?On;
        cbn [map fst app andb decoded_argument_ids decoded_argument_types decoded_body].
      change (caller_parameterb ta_rt) with true; change (caller_parameterb tb_rt) with true;
        change (caller_parameterb tc_rt) with true; change (caller_parameterb ots_ix_rt) with true;
        cbn [andb].
      rewrite (list_equalb_refl _ Nat.eqb Nat.eqb_refl), (list_equalb_refl _ runtime_type_eqb runtime_type_eqb_refl).
      cbn [andb].
      unfold ots_signature; rewrite Conv, On.
      eexists; split_and; reflexivity.
  - (* The wide layout [(A, B, C, rows, n, count)]. *)
    set (env0 := (extend_type (extend_type (extend_type (extend_type (extend_type (extend_type (extend_type (extend_type empty_type_environment id_a ta_rt) id_b tb_rt) id_c tc_rt) id_rows ots_ix_rt) id_spare ots_ix_rt) 5%nat ots_ix_rt) id_as tas_rt) id_bs tbs_rt)).
    assert (Hbind0 : bind_types empty_type_environment
      [id_a; id_b; id_c; id_rows; id_spare; 5%nat; id_as; id_bs]
      [ta_rt; tb_rt; tc_rt; ots_ix_rt; ots_ix_rt; ots_ix_rt; tas_rt; tbs_rt] = Some env0) by ots_bind0.
    assert (Hbd : decode_normalized_body Index64 env0 KernelTerminator [] (ots_candidate_body plan) = Some (ots_structured_body plan) /\
      check_region Index64 env0 ReturnExit [] (ots_structured_body plan) = true).
    { assert (Hidc : ots_id_c plan = id_c) by (unfold ots_id_c, ots_ep_on; rewrite Conv; destruct (ots_ep plan); reflexivity).
      apply ots_body_decodes_from; unfold ots_count_param, ots_view_a, ots_view_b, ots_id_rows; rewrite ?Hidc, ?Conv, ?Wide;
      try (intros C; exfalso; apply C; unfold ots_ep_on; rewrite Conv; destruct (ots_ep plan); reflexivity);
      try intros _; try (unfold env0; ots_ext_lookup; fail).
      intros id Hge Hnas Hnbs; unfold env0;
        repeat (rewrite extend_type_neq by (unfold id_a, id_b, id_c, id_d, id_rows, id_c_ep, id_rows_ep, id_spare, id_as, id_bs in *; lia)); reflexivity. }
    destruct Hbd as [Hbody_dec Hbody_chk].
    unfold decode_normalized_function, ots_candidate_function;
      cbn [function_operation function_symbol function_parameters function_returns
           function_workgroup function_private function_attributes function_region_count
           function_extra_fields function_operands function_results function_body].
    change (decode_role "gpu.func") with (Some KernelFunction); cbv iota.
    rewrite Hattrs.
    assert (Hparams : decode_annotations Index64 (ots_function_parameters plan) = Some [ta_rt; tb_rt; tc_rt; ots_ix_rt; ots_ix_rt; ots_ix_rt]).
    { unfold ots_function_parameters; rewrite Conv, Wide; unfold ots_a_type, ots_b_type, ots_c_type, sb_ix; cbn [decode_annotations].
      rewrite !decode_ots_memref_type by assumption; reflexivity. }
    rewrite Hparams, Hwg; cbn [decode_type_list decode_attribution_list].
    replace (negb (String.eqb (ots_symbol plan) "")) with true
      by (symmetry; apply Bool.negb_true_iff; destruct (String.eqb_spec (ots_symbol plan) ""); [contradiction | reflexivity]).
    cbn [Nat.eqb length forallb caller_parameterb role_signatureb space_eqb andb].
    cbn [decode_normalized_region sb_region normalized_block_count normalized_region_attributes
         normalized_block_arguments Nat.eqb no_attributes].
    assert (Hreg_ann : decode_annotations Index64 (ots_function_parameters plan ++ ots_function_workgroup plan) =
      Some [ta_rt; tb_rt; tc_rt; ots_ix_rt; ots_ix_rt; ots_ix_rt; tas_rt; tbs_rt]).
    { unfold ots_function_parameters, ots_function_workgroup; rewrite Conv, Wide; cbn [app decode_annotations];
      unfold ots_a_type, ots_b_type, ots_c_type, ots_as_type, ots_bs_type, sb_ix; fold t.
      rewrite !decode_ots_memref_type by first [exact Ha_ext | exact Hb_ext | exact Hc_ext | exact ots_as_ext | exact ots_bs_ext].
      reflexivity. }
    rewrite Hreg_ann.
    replace (map fst (ots_function_parameters plan ++ ots_function_workgroup plan))
      with [id_a; id_b; id_c; id_rows; id_spare; 5%nat; id_as; id_bs] by (unfold ots_function_parameters; rewrite Conv, Wide; reflexivity).
    cbn [role_terminator terminator_exit]; rewrite Hbind0, Hbody_dec, Hbody_chk.
    cbn [decoded_argument_ids decoded_argument_types decoded_body map fst snd app];
      change (attribution_identity (ots_as_declaration t)) with id_as;
      change (attribution_identity (ots_bs_declaration BT t)) with id_bs;
      unfold ots_function_parameters, ots_function_workgroup; rewrite ?Conv, ?Wide;
      cbn [map fst app andb decoded_argument_ids decoded_argument_types decoded_body].
    change (caller_parameterb ta_rt) with true; change (caller_parameterb tb_rt) with true;
      change (caller_parameterb tc_rt) with true; change (caller_parameterb ots_ix_rt) with true;
      cbn [andb].
    rewrite (list_equalb_refl _ Nat.eqb Nat.eqb_refl), (list_equalb_refl _ runtime_type_eqb runtime_type_eqb_refl).
    cbn [andb].
    unfold ots_signature; rewrite Conv, Wide.
    eexists; split_and; reflexivity.
  - (* The five-parameter layout [(A, B, C, rows, count)]. *)
    set (env0 := (extend_type (extend_type (extend_type (extend_type (extend_type (extend_type (extend_type empty_type_environment id_a ta_rt) id_b tb_rt) id_c tc_rt) id_rows ots_ix_rt) 4%nat ots_ix_rt) id_as tas_rt) id_bs tbs_rt)).
    assert (Hbind0 : bind_types empty_type_environment
      [id_a; id_b; id_c; id_rows; 4%nat; id_as; id_bs]
      [ta_rt; tb_rt; tc_rt; ots_ix_rt; ots_ix_rt; tas_rt; tbs_rt] = Some env0) by ots_bind0.
    assert (Hbd : decode_normalized_body Index64 env0 KernelTerminator [] (ots_candidate_body plan) = Some (ots_structured_body plan) /\
      check_region Index64 env0 ReturnExit [] (ots_structured_body plan) = true).
    { assert (Hidc : ots_id_c plan = id_c) by (unfold ots_id_c, ots_ep_on; rewrite Conv; destruct (ots_ep plan); reflexivity).
      apply ots_body_decodes_from; unfold ots_count_param, ots_view_a, ots_view_b, ots_id_rows; rewrite ?Hidc, ?Conv, ?Wide;
      try (intros C; exfalso; apply C; unfold ots_ep_on; rewrite Conv; destruct (ots_ep plan); reflexivity);
      try intros _; try (unfold env0; ots_ext_lookup; fail).
      intros id Hge Hnas Hnbs; unfold env0;
        repeat (rewrite extend_type_neq by (unfold id_a, id_b, id_c, id_d, id_rows, id_c_ep, id_rows_ep, id_spare, id_as, id_bs in *; lia)); reflexivity. }
    destruct Hbd as [Hbody_dec Hbody_chk].
    unfold decode_normalized_function, ots_candidate_function;
      cbn [function_operation function_symbol function_parameters function_returns
           function_workgroup function_private function_attributes function_region_count
           function_extra_fields function_operands function_results function_body].
    change (decode_role "gpu.func") with (Some KernelFunction); cbv iota.
    rewrite Hattrs.
    assert (Hparams : decode_annotations Index64 (ots_function_parameters plan) = Some [ta_rt; tb_rt; tc_rt; ots_ix_rt; ots_ix_rt]).
    { unfold ots_function_parameters; rewrite Conv, Wide; unfold ots_a_type, ots_b_type, ots_c_type, sb_ix; cbn [decode_annotations].
      rewrite !decode_ots_memref_type by assumption; reflexivity. }
    rewrite Hparams, Hwg; cbn [decode_type_list decode_attribution_list].
    replace (negb (String.eqb (ots_symbol plan) "")) with true
      by (symmetry; apply Bool.negb_true_iff; destruct (String.eqb_spec (ots_symbol plan) ""); [contradiction | reflexivity]).
    cbn [Nat.eqb length forallb caller_parameterb role_signatureb space_eqb andb].
    cbn [decode_normalized_region sb_region normalized_block_count normalized_region_attributes
         normalized_block_arguments Nat.eqb no_attributes].
    assert (Hreg_ann : decode_annotations Index64 (ots_function_parameters plan ++ ots_function_workgroup plan) =
      Some [ta_rt; tb_rt; tc_rt; ots_ix_rt; ots_ix_rt; tas_rt; tbs_rt]).
    { unfold ots_function_parameters, ots_function_workgroup; rewrite Conv, Wide; cbn [app decode_annotations];
      unfold ots_a_type, ots_b_type, ots_c_type, ots_as_type, ots_bs_type, sb_ix; fold t.
      rewrite !decode_ots_memref_type by first [exact Ha_ext | exact Hb_ext | exact Hc_ext | exact ots_as_ext | exact ots_bs_ext].
      reflexivity. }
    rewrite Hreg_ann.
    replace (map fst (ots_function_parameters plan ++ ots_function_workgroup plan))
      with [id_a; id_b; id_c; id_rows; 4%nat; id_as; id_bs] by (unfold ots_function_parameters; rewrite Conv, Wide; reflexivity).
    cbn [role_terminator terminator_exit]; rewrite Hbind0, Hbody_dec, Hbody_chk.
    cbn [decoded_argument_ids decoded_argument_types decoded_body map fst snd app];
      change (attribution_identity (ots_as_declaration t)) with id_as;
      change (attribution_identity (ots_bs_declaration BT t)) with id_bs;
      unfold ots_function_parameters, ots_function_workgroup; rewrite ?Conv, ?Wide;
      cbn [map fst app andb decoded_argument_ids decoded_argument_types decoded_body].
    change (caller_parameterb ta_rt) with true; change (caller_parameterb tb_rt) with true;
      change (caller_parameterb tc_rt) with true; change (caller_parameterb ots_ix_rt) with true;
      cbn [andb].
    rewrite (list_equalb_refl _ Nat.eqb Nat.eqb_refl), (list_equalb_refl _ runtime_type_eqb runtime_type_eqb_refl).
    cbn [andb].
    unfold ots_signature; rewrite Conv, Wide.
    eexists; split_and; reflexivity.
Qed.

End DecodeProof.

Theorem ots_decode_function : forall plan limit,
  let s := ots_shape plan in
  let t := ots_tile plan in
  gt_validb s t = true ->
  gt_print_tileb limit t = true ->
  ots_layout_ok plan ->
  gt_mask s = GtMaskNone ->
  (gt_arith s = GtFma \/ gt_arith s = GtMulAdd) ->
  ots_symbol plan <> "" ->
  0 <= ots_a_extent plan < 2^63 ->
  0 <= ots_b_extent plan < 2^63 ->
  0 <= ots_c_extent plan < 2^63 ->
  Z.of_nat (gt_rows_cap s) < 2^30 ->
  Z.of_nat (gt_columns s) < 2^30 ->
  Z.of_nat (gt_pitch s) < 2^30 ->
  Z.of_nat (gt_grid s t) < 2^31 ->
  (ots_nl t <= 1024)%nat ->
  exists decoded,
    decode_normalized_function Index64 (ots_candidate_function plan) = Some decoded /\
    decoded_function_symbol decoded = ots_symbol plan /\
    decoded_function_role decoded = KernelFunction /\
    decoded_function_parameters decoded = ots_signature plan /\
    decoded_function_returns decoded = [] /\
    decoded_function_properties decoded = ots_properties s t /\
    decoded_function_body decoded = ots_structured_body plan /\
    decoded_function_workgroup decoded = [ots_as_declaration t; ots_bs_declaration (ots_btr plan) t].
Proof.
  intros plan limit s t Hv Hp Hops Hmask Harith Hsym Ha Hb Hc HM HN HP Hgrid Hnl.
  eapply ots_decode_function_local; eassumption.
Qed.
