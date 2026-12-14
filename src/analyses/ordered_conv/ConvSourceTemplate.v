(** The accepted decoded strict FP32 2D and 3D convolution sources (#434).

    root constants;
    for r < rows { batch = r / OC; channel = r % OC; base = batch * (IC*PLANE);
      wbase = channel * TERMS; obase = r * OP;
      for p < OP {
        sum = for t < TERMS iter_args(acc = +0.0) {
          ic = t / TAPS; tap = t % TAPS; row = ic * PLANE;
          (2D) kw = tap % KW; kh = tap / KW; ow = p % OW; oh = p / OW;
               ch = oh + kh; cw = ow + kw; column = ch*W + cw;
          (3D) kw = tap % KW; kr = tap / KW; kh = kr % KH; kd = kr / KH;
               ow = p % OW; orr = p / OW; oh = orr % OH; od = orr / OH;
               cd = od + kd; ch = oh + kh; cw = ow + kw; column = (cd*(H*W) + ch*W) + cw;
          local = row + column; addr = base + local; x = input[addr]; widx = wbase + t; w = weight[widx];
          next = fma(w, x, acc) }
        outidx = obase + p; output[outidx] = sum } }

    This is the strict source the standard-convolution generator prints with
    [rounded=False] (#423, bench/problems/kernelbench_conv_standard/workload.py):
    the window decomposition of the #427 TF32 template without the operand
    rounding graph. The row prefix and tail are those of the Conv1d template
    (Tf32SourceTemplate.v), whose identity record is reused for them; its
    rounding identities are unused. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import OrderedTileConv.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

(** [csi_base] carries the Conv1d identities with [tid_len] the input plane, [tid_kw] the
    tap count and [tid_col] the in-plane offset ([column]). *)
Record cs_ids := {
  csi_base:tc_ids;
  csi_dims:nat;
  csi_kernel_w:nat;csi_kernel_h:nat;csi_out_w:nat;csi_out_h:nat;csi_stride_h:nat;csi_stride_d:nat;
  csi_kw:nat;csi_krest:nat;csi_kh:nat;csi_kd:nat;
  csi_ow:nat;csi_orest:nat;csi_oh:nat;csi_od:nat;
  csi_cd:nat;csi_ch:nat;csi_cw:nat;csi_offd:nat;csi_offh:nat;csi_partial:nat}.

Definition cs_window2_template syntax ids :=
  let base:=csi_base ids in
  [ScalarInstruction (tid_ic base) (tc_index_op DivU) [wf_induction syntax;tid_kw base];
   ScalarInstruction (tid_tap base) (tc_index_op RemU) [wf_induction syntax;tid_kw base];
   ScalarInstruction (tid_rowv base) (tc_index_op Mul) [tid_ic base;tid_len base];
   ScalarInstruction (csi_kw ids) (tc_index_op RemU) [tid_tap base;csi_kernel_w ids];
   ScalarInstruction (csi_kh ids) (tc_index_op DivU) [tid_tap base;csi_kernel_w ids];
   ScalarInstruction (csi_ow ids) (tc_index_op RemU) [wf_column syntax;csi_out_w ids];
   ScalarInstruction (csi_oh ids) (tc_index_op DivU) [wf_column syntax;csi_out_w ids];
   ScalarInstruction (csi_ch ids) (tc_index_op Add) [csi_oh ids;csi_kh ids];
   ScalarInstruction (csi_cw ids) (tc_index_op Add) [csi_ow ids;csi_kw ids];
   ScalarInstruction (csi_offh ids) (tc_index_op Mul) [csi_ch ids;csi_stride_h ids];
   ScalarInstruction (tid_col base) (tc_index_op Add) [csi_offh ids;csi_cw ids]].
Definition cs_window3_template syntax ids :=
  let base:=csi_base ids in
  [ScalarInstruction (tid_ic base) (tc_index_op DivU) [wf_induction syntax;tid_kw base];
   ScalarInstruction (tid_tap base) (tc_index_op RemU) [wf_induction syntax;tid_kw base];
   ScalarInstruction (tid_rowv base) (tc_index_op Mul) [tid_ic base;tid_len base];
   ScalarInstruction (csi_kw ids) (tc_index_op RemU) [tid_tap base;csi_kernel_w ids];
   ScalarInstruction (csi_krest ids) (tc_index_op DivU) [tid_tap base;csi_kernel_w ids];
   ScalarInstruction (csi_kh ids) (tc_index_op RemU) [csi_krest ids;csi_kernel_h ids];
   ScalarInstruction (csi_kd ids) (tc_index_op DivU) [csi_krest ids;csi_kernel_h ids];
   ScalarInstruction (csi_ow ids) (tc_index_op RemU) [wf_column syntax;csi_out_w ids];
   ScalarInstruction (csi_orest ids) (tc_index_op DivU) [wf_column syntax;csi_out_w ids];
   ScalarInstruction (csi_oh ids) (tc_index_op RemU) [csi_orest ids;csi_out_h ids];
   ScalarInstruction (csi_od ids) (tc_index_op DivU) [csi_orest ids;csi_out_h ids];
   ScalarInstruction (csi_cd ids) (tc_index_op Add) [csi_od ids;csi_kd ids];
   ScalarInstruction (csi_ch ids) (tc_index_op Add) [csi_oh ids;csi_kh ids];
   ScalarInstruction (csi_cw ids) (tc_index_op Add) [csi_ow ids;csi_kw ids];
   ScalarInstruction (csi_offd ids) (tc_index_op Mul) [csi_cd ids;csi_stride_d ids];
   ScalarInstruction (csi_offh ids) (tc_index_op Mul) [csi_ch ids;csi_stride_h ids];
   ScalarInstruction (csi_partial ids) (tc_index_op Add) [csi_offd ids;csi_offh ids];
   ScalarInstruction (tid_col base) (tc_index_op Add) [csi_partial ids;csi_cw ids]].
Definition cs_window_template syntax ids :=
  if Nat.eqb (csi_dims ids) 2 then cs_window2_template syntax ids else cs_window3_template syntax ids.
(** The loads and the fused multiply-add of the raw words. *)
Definition cs_load_template syntax ids :=
  let base:=csi_base ids in
  [ScalarInstruction (tid_local base) (tc_index_op Add) [tid_rowv base;tid_col base];
   ScalarInstruction (tid_addr base) (tc_index_op Add) [tid_base base;tid_local base];
   LoadInstruction (tid_x base) (tid_input base) [tid_addr base];
   ScalarInstruction (tid_widx base) (tc_index_op Add) [tid_wbase base;wf_induction syntax];
   LoadInstruction (tid_w base) (tid_weight base) [tid_widx base];
   FloatingInstruction (tid_next base) (FloatFMA Binary32 NearestEven) [tid_w base;tid_x base;nth 0 (wf_arguments syntax) 0]].
Definition cs_body_template syntax ids := cs_window_template syntax ids++cs_load_template syntax ids.

(** Proposal: identities by position. The body has 11 (2D) or 18 (3D) window instructions. *)
Definition cs_dims_of syntax := if Nat.eqb (List.length (wf_body syntax)) 17 then 2 else 3.
Definition cs_propose syntax : cs_ids :=
  let dims:=cs_dims_of syntax in
  let body:=wf_body syntax in let row:=wf_row_prefix syntax in
  let at_:=fun position=>nth position body (UnsupportedInstruction EmptyString) in
  let row_at:=fun position=>nth position row (UnsupportedInstruction EmptyString) in
  let wn:=if Nat.eqb dims 2 then 11 else 18 in
  let ld:=fun position=>at_ (wn+position) in
  {|csi_base:={|tid_oc:=tc_operand (row_at 0) 1;tid_len:=tc_operand (at_ 2) 1;tid_bstride:=tc_operand (row_at 2) 1;
      tid_lout:=tc_operand (row_at 4) 1;tid_terms:=tc_operand (row_at 3) 1;tid_kw:=tc_operand (at_ 0) 1;
      tid_mag:=0;tid_inf:=0;tid_half:=0;tid_keep:=0;tid_nan:=0;
      tid_input:=tc_view (ld 2);tid_weight:=tc_view (ld 4);
      tid_batch:=tc_result (row_at 0);tid_channel:=tc_result (row_at 1);tid_base:=tc_result (row_at 2);
      tid_wbase:=tc_result (row_at 3);tid_obase:=tc_result (row_at 4);
      tid_ic:=tc_result (at_ 0);tid_tap:=tc_result (at_ 1);tid_rowv:=tc_result (at_ 2);tid_col:=tc_result (at_ (wn-1));
      tid_local:=tc_result (ld 0);tid_addr:=tc_result (ld 1);tid_x:=tc_result (ld 2);tid_widx:=tc_result (ld 3);
      tid_w:=tc_result (ld 4);
      tid_wb:=0;tid_wm:=0;tid_wn:=0;tid_wa:=0;tid_wk:=0;tid_ws:=0;tid_wr:=0;
      tid_xb:=0;tid_xm:=0;tid_xn:=0;tid_xa:=0;tid_xk:=0;tid_xs:=0;tid_xr:=0;
      tid_next:=tc_result (ld 5);
      tid_outidx:=tc_result (nth 0 (wf_tail syntax) (UnsupportedInstruction EmptyString))|};
    csi_dims:=dims;
    csi_kernel_w:=tc_operand (at_ 3) 1;
    csi_kernel_h:=if Nat.eqb dims 2 then 0 else tc_operand (at_ 5) 1;
    csi_out_w:=tc_operand (at_ (if Nat.eqb dims 2 then 5 else 7)) 1;
    csi_out_h:=if Nat.eqb dims 2 then 0 else tc_operand (at_ 9) 1;
    csi_stride_h:=tc_operand (at_ (if Nat.eqb dims 2 then 9 else 15)) 1;
    csi_stride_d:=if Nat.eqb dims 2 then 0 else tc_operand (at_ 14) 1;
    csi_kw:=tc_result (at_ 3);
    csi_krest:=if Nat.eqb dims 2 then 0 else tc_result (at_ 4);
    csi_kh:=tc_result (at_ (if Nat.eqb dims 2 then 4 else 5));
    csi_kd:=if Nat.eqb dims 2 then 0 else tc_result (at_ 6);
    csi_ow:=tc_result (at_ (if Nat.eqb dims 2 then 5 else 7));
    csi_orest:=if Nat.eqb dims 2 then 0 else tc_result (at_ 8);
    csi_oh:=tc_result (at_ (if Nat.eqb dims 2 then 6 else 9));
    csi_od:=if Nat.eqb dims 2 then 0 else tc_result (at_ 10);
    csi_cd:=if Nat.eqb dims 2 then 0 else tc_result (at_ 11);
    csi_ch:=tc_result (at_ (if Nat.eqb dims 2 then 7 else 12));
    csi_cw:=tc_result (at_ (if Nat.eqb dims 2 then 8 else 13));
    csi_offd:=if Nat.eqb dims 2 then 0 else tc_result (at_ 14);
    csi_offh:=tc_result (at_ (if Nat.eqb dims 2 then 9 else 15));
    csi_partial:=if Nat.eqb dims 2 then 0 else tc_result (at_ 16)|}.

(** The shape the source declares. *)
Definition cs_source_shape syntax ids : option oc_shape :=
  let root:=wf_root syntax in let base:=csi_base ids in
  match tc_root_constant root (tid_oc base) Index,tc_root_constant root (tid_terms base) Index,
    tc_root_constant root (tid_kw base) Index,tc_root_constant root (tid_lout base) Index,
    tc_root_constant root (csi_kernel_w ids) Index,tc_root_constant root (csi_out_w ids) Index,
    tc_root_constant root (csi_stride_h ids) Index with
  | Some oc,Some terms,Some taps,Some lout,Some kw,Some ow,Some width=>
    if Nat.eqb (csi_dims ids) 2 then
      if (0<?oc)%Z && (0<?taps)%Z && (0<?kw)%Z && (0<?ow)%Z && (0<?width)%Z && (0<=?terms)%Z && (0<=?lout)%Z then
        let kh:=(taps/kw)%Z in let oh:=(lout/ow)%Z in
        Some {|oc_out_channels:=Z.to_nat oc;oc_in_channels:=Z.to_nat (terms/taps)%Z;oc_depth:=1;
          oc_height:=Z.to_nat (oh+kh-1)%Z;oc_width:=Z.to_nat width;oc_kernel_d:=1;oc_kernel_h:=Z.to_nat kh;
          oc_kernel_w:=Z.to_nat kw|}
      else None
    else match tc_root_constant root (csi_kernel_h ids) Index,tc_root_constant root (csi_out_h ids) Index,
      tc_root_constant root (csi_stride_d ids) Index with
    | Some kh,Some oh,Some sd=>
      if (0<?oc)%Z && (0<?taps)%Z && (0<?kw)%Z && (0<?kh)%Z && (0<?ow)%Z && (0<?oh)%Z && (0<?width)%Z &&
        (0<=?sd)%Z && (0<=?terms)%Z && (0<=?lout)%Z then
        let kd:=(taps/(kh*kw))%Z in let od:=(lout/(oh*ow))%Z in
        Some {|oc_out_channels:=Z.to_nat oc;oc_in_channels:=Z.to_nat (terms/taps)%Z;oc_depth:=Z.to_nat (od+kd-1)%Z;
          oc_height:=Z.to_nat (sd/width)%Z;oc_width:=Z.to_nat width;oc_kernel_d:=Z.to_nat kd;oc_kernel_h:=Z.to_nat kh;
          oc_kernel_w:=Z.to_nat kw|}
      else None
    | _,_,_=>None end
  | _,_,_,_,_,_,_=>None end.

Definition cs_window_results ids :=
  if Nat.eqb (csi_dims ids) 2 then
    [csi_kw ids;csi_kh ids;csi_ow ids;csi_oh ids;csi_ch ids;csi_cw ids;csi_offh ids]
  else [csi_kw ids;csi_krest ids;csi_kh ids;csi_kd ids;csi_ow ids;csi_orest ids;csi_oh ids;csi_od ids;
    csi_cd ids;csi_ch ids;csi_cw ids;csi_offd ids;csi_offh ids;csi_partial ids].
Definition cs_window_constants ids :=
  if Nat.eqb (csi_dims ids) 2 then [csi_kernel_w ids;csi_out_w ids;csi_stride_h ids]
  else [csi_kernel_w ids;csi_kernel_h ids;csi_out_w ids;csi_out_h ids;csi_stride_h ids;csi_stride_d ids].
(** The window constants the shape fixes. *)
Definition cs_window_constantsb root ids s :=
  tc_constant_is root (csi_kernel_w ids) Index (tc_fast_z (oc_kernel_w s)) &&
  tc_constant_is root (csi_out_w ids) Index (tc_fast_z (oc_out_w s)) &&
  tc_constant_is root (csi_stride_h ids) Index (tc_fast_z (oc_width s)) &&
  (if Nat.eqb (csi_dims ids) 2 then Nat.eqb (oc_depth s) 1 && Nat.eqb (oc_kernel_d s) 1
   else tc_constant_is root (csi_kernel_h ids) Index (tc_fast_z (oc_kernel_h s)) &&
     tc_constant_is root (csi_out_h ids) Index (tc_fast_z (oc_out_h s)) &&
     tc_constant_is root (csi_stride_d ids) Index (tc_fast_z (oc_height s*oc_width s))).

(** The identities the proofs distinguish. *)
Definition cs_root_ids base := [tid_oc base;tid_len base;tid_bstride base;tid_lout base;tid_terms base;tid_kw base].
Definition cs_body_results base :=
  [tid_ic base;tid_tap base;tid_rowv base;tid_col base;tid_local base;tid_addr base;tid_x base;tid_widx base;tid_w base;
   tid_next base].
Definition cs_checked_ids syntax ids :=
  let base:=csi_base ids in
  cs_root_ids base++cs_window_constants ids++tc_row_results base++cs_body_results base++cs_window_results ids++
  [tid_outidx base;tid_input base;tid_weight base;wf_view syntax;wf_row syntax;wf_column syntax;wf_induction syntax;
   nth 0 (wf_arguments syntax) 0;wf_value syntax;wf_rows syntax;wf_zero syntax;wf_one syntax].

Definition cs_source_checkb syntax ids s :=
  let root:=wf_root syntax in let base:=csi_base ids in
  (Nat.eqb (csi_dims ids) 2 || Nat.eqb (csi_dims ids) 3) &&
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (cs_body_template syntax ids) &&
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (tc_row_template syntax base) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax))
    [ScalarInstruction (tid_outidx base) (tc_index_op Add) [tid_obase base;wf_column syntax]] &&
  Nat.eqb (wf_index syntax) (tid_outidx base) &&
  tc_nat_listb (wf_arguments syntax) [nth 0 (wf_arguments syntax) 0] &&
  tc_nat_listb (wf_yields syntax) [tid_next base] &&
  tc_nat_listb (wf_results syntax) [wf_value syntax] &&
  (match wf_types syntax with [FloatingType Binary32]=>true | _=>false end) &&
  (match wf_initial syntax with [init]=>tc_root_float_zero root init | _=>false end) &&
  tc_constant_is root (wf_zero syntax) Index 0 && tc_constant_is root (wf_one syntax) Index 1 &&
  tc_constant_is root (tid_oc base) Index (tc_fast_z (oc_out_channels s)) &&
  tc_constant_is root (tid_len base) Index (tc_fast_z (oc_plane s)) &&
  tc_constant_is root (tid_bstride base) Index (tc_fast_z (oc_in_channels s*oc_plane s)) &&
  tc_constant_is root (tid_lout base) Index (tc_fast_z (oc_out_plane s)) &&
  tc_constant_is root (wf_columns syntax) Index (tc_fast_z (oc_out_plane s)) &&
  Nat.eqb (wf_count syntax) (tid_terms base) &&
  tc_constant_is root (tid_terms base) Index (tc_fast_z (oc_terms s)) &&
  tc_constant_is root (tid_kw base) Index (tc_fast_z (oc_taps s)) &&
  cs_window_constantsb root ids s &&
  tc_distinctb (cs_checked_ids syntax ids) &&
  oc_shape_validb s && tc_root_constantsb root.
