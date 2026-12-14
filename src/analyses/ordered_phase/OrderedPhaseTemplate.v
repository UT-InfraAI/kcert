(** The accepted decoded strict FP32 grouped strided transposed convolution sources (#453).

    The gather form of a grouped transposed convolution with a step (transposed stride) on every
    axis it has (bench/problems/kernelbench_conv_transpose_common/workload.py, [rounded=False],
    [groups >= 1] printed with the grouped row prefix):

    root constants;
    for r < rows { batch = r / OC; channel = r % OC; group = channel / OCg; local = channel % OCg;
      batch_base = batch * (IC*PLANE); group_base = group * (ICg*PLANE); base = batch_base + group_base;
      group_weight = group * (ICg*OCg*TAPS); local_weight = local * TAPS;
      wbase = group_weight + local_weight; obase = r * OP;
      for p < OP {
        sum = for t < TERMS iter_args(acc = +0.0) {
          (the prefix, window decomposition, phased axes, flag conjunction and offsets of the
           TF32 phase template, Tf32PhaseTemplate.v: ic = t / TAPS is the group-local channel)
          local = row + column; addr = base + local; x = input[addr];
          wrow = ic * (OCg*TAPS); tnext = tap + 1; fprod = tnext * (TAPS-1); flip = fprod % TAPS;
          wlocal = wrow + flip; widx = wbase + wlocal; w = weight[widx];
          product = fma(w, x, acc); next = select(inside, product, acc) }
        outidx = obase + p; output[outidx] = sum } }

    with [OC = G*OCg], [IC = G*ICg] and [TERMS = ICg*TAPS]. The body is the TF32 phase body
    without the operand rounding graph; its window identities and checks are those of the
    TF32 phase template, over the group shape (ICg input and OCg output channels). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

(** [xqi_tq] carries the window, load, product and result identities in the records of the TF32
    phase template (its rounding identities are zero and unused); the grouped row prefix has its
    own identities. *)
Record xq_ids := {
  xqi_tq:tq_ids;
  xqi_group_channels:nat;xqi_group_stride:nat;xqi_group_weights:nat;
  xqi_group:nat;xqi_group_local:nat;xqi_batch_base:nat;xqi_group_base:nat;xqi_group_weight:nat;xqi_local_weight:nat}.
Definition xqi_base ids := tqi_base (xqi_tq ids).

(** The grouped row prefix. *)
Definition xq_row_template syntax ids :=
  let b:=xqi_base ids in
  [ScalarInstruction (tid_batch b) (tc_index_op DivU) [wf_row syntax;tid_oc b];
   ScalarInstruction (tid_channel b) (tc_index_op RemU) [wf_row syntax;tid_oc b];
   ScalarInstruction (xqi_group ids) (tc_index_op DivU) [tid_channel b;xqi_group_channels ids];
   ScalarInstruction (xqi_group_local ids) (tc_index_op RemU) [tid_channel b;xqi_group_channels ids];
   ScalarInstruction (xqi_batch_base ids) (tc_index_op Mul) [tid_batch b;tid_bstride b];
   ScalarInstruction (xqi_group_base ids) (tc_index_op Mul) [xqi_group ids;xqi_group_stride ids];
   ScalarInstruction (tid_base b) (tc_index_op Add) [xqi_batch_base ids;xqi_group_base ids];
   ScalarInstruction (xqi_group_weight ids) (tc_index_op Mul) [xqi_group ids;xqi_group_weights ids];
   ScalarInstruction (xqi_local_weight ids) (tc_index_op Mul) [xqi_group_local ids;tid_kw b];
   ScalarInstruction (tid_wbase b) (tc_index_op Add) [xqi_group_weight ids;xqi_local_weight ids];
   ScalarInstruction (tid_obase b) (tc_index_op Mul) [wf_row syntax;tid_lout b]].
(** The loads, the flipped weight address and the selected FMA of the raw words. *)
Definition xq_load_template syntax (tq:tq_ids) :=
  let b:=tqi_base tq in
  [ScalarInstruction (tid_local b) (tc_index_op Add) [tid_rowv b;tid_col b];
   ScalarInstruction (tid_addr b) (tc_index_op Add) [tid_base b;tid_local b];
   LoadInstruction (tid_x b) (tid_input b) [tid_addr b]]++
  tg_weight_template syntax (tq_load_ids tq)++
  [LoadInstruction (tid_w b) (tid_weight b) [tid_widx b];
   FloatingInstruction (tqi_product tq) (FloatFMA Binary32 NearestEven) [tid_w b;tid_x b;nth 0 (wf_arguments syntax) 0];
   FloatingInstruction (tid_next b) (FloatSelect Binary32) [tq_inside_id tq;tqi_product tq;nth 0 (wf_arguments syntax) 0]].
(** The strict phase body: the TF32 phase prefix and window, then the strict loads. *)
Definition xq_phase_body_template syntax (tq:tq_ids) :=
  tq_prefix_template syntax tq++tq_window_template syntax tq++xq_load_template syntax tq.
Definition xq_body_template syntax ids := xq_phase_body_template syntax (xqi_tq ids).

(** ** Proposal: identities by parsing the body (the window part is that of [tq_propose]). *)
Definition xq_propose syntax : xq_ids :=
  let dims:=tg_dims_of syntax in
  let body:=wf_body syntax in let row:=wf_row_prefix syntax in let tail:=wf_tail syntax in
  let at_:=fun position=>nth position body (UnsupportedInstruction EmptyString) in
  let row_at:=fun position=>nth position row (UnsupportedInstruction EmptyString) in
  let tap:=tc_result (at_ 1) in
  let kw:=tc_result (at_ 3) in
  let kh:=tc_result (at_ (if Nat.eqb dims 2 then 4 else 5)) in
  let kd:=tc_result (at_ 6) in
  let start:=match dims with 1=>3 | 2=>7 | _=>11 end in
  let '(ad,p1):=if Nat.eqb dims 3 then tq_parse_axis body start kd else (tq_none,start) in
  let '(ah,p2):=if Nat.ltb 1 dims then tq_parse_axis body p1 kh else (tq_none,p1) in
  let '(aw,p3):=if Nat.eqb dims 1 then tq_parse_axis body p2 tap else tq_parse_axis body p2 kw in
  let nands:=2*dims-1 in
  let p4:=p3+nands in
  let offsets:=match dims with 1=>0 | 2=>2 | _=>4 end in
  let p5:=p4+offsets in
  let ld:=fun position=>at_ (p5+position) in
  {|xqi_tq:={|
    tqi_base:={|tid_oc:=tc_operand (row_at 0) 1;tid_len:=tc_operand (at_ 2) 1;tid_bstride:=tc_operand (row_at 4) 1;
      tid_lout:=tc_operand (row_at 10) 1;tid_terms:=wf_count syntax;tid_kw:=tc_operand (at_ 0) 1;
      tid_mag:=0;tid_inf:=0;tid_half:=0;tid_keep:=0;tid_nan:=0;
      tid_input:=tc_view (ld 2);tid_weight:=tc_view (ld 9);
      tid_batch:=tc_result (row_at 0);tid_channel:=tc_result (row_at 1);tid_base:=tc_result (row_at 6);
      tid_wbase:=tc_result (row_at 9);tid_obase:=tc_result (row_at 10);
      tid_ic:=tc_result (at_ 0);tid_tap:=tap;tid_rowv:=tc_result (at_ 2);
      tid_col:=if Nat.eqb dims 1 then tqa_column aw else tc_result (at_ (p5-1));
      tid_local:=tc_result (ld 0);tid_addr:=tc_result (ld 1);tid_x:=tc_result (ld 2);tid_widx:=tc_result (ld 8);
      tid_w:=tc_result (ld 9);
      tid_wb:=0;tid_wm:=0;tid_wn:=0;tid_wa:=0;tid_wk:=0;tid_ws:=0;tid_wr:=0;
      tid_xb:=0;tid_xm:=0;tid_xn:=0;tid_xa:=0;tid_xk:=0;tid_xs:=0;tid_xr:=0;
      tid_next:=tc_result (ld 11);
      tid_outidx:=tc_result (nth 0 tail (UnsupportedInstruction EmptyString))|};
    tqi_dims:=dims;
    tqi_kernel_w:=tc_operand (at_ 3) 1;
    tqi_kernel_h:=tc_operand (at_ 5) 1;
    tqi_out_w:=tc_operand (at_ (if Nat.eqb dims 2 then 5 else 7)) 1;
    tqi_out_h:=tc_operand (at_ 9) 1;
    tqi_stride_h:=tc_operand (at_ (p4+(if Nat.eqb dims 2 then 0 else 1))) 1;
    tqi_stride_d:=tc_operand (at_ p4) 1;
    tqi_kw:=kw;tqi_krest:=tc_result (at_ 4);tqi_kh:=kh;tqi_kd:=kd;
    tqi_ow:=tc_result (at_ (if Nat.eqb dims 2 then 5 else 7));tqi_orest:=tc_result (at_ 8);
    tqi_oh:=tc_result (at_ (if Nat.eqb dims 2 then 6 else 9));tqi_od:=tc_result (at_ 10);
    tqi_axis_d:=ad;tqi_axis_h:=ah;tqi_axis_w:=aw;
    tqi_ands:=map (fun i=>tc_result (at_ (p3+i))) (seq 0 nands);
    tqi_offd:=tc_result (at_ p4);tqi_offh:=tc_result (at_ (p4+(if Nat.eqb dims 2 then 0 else 1)));
    tqi_partial:=tc_result (at_ (p4+2));
    tqi_product:=tc_result (ld 10);
    tqi_wstride:=tc_operand (ld 3) 1;tqi_last_tap:=tc_operand (ld 5) 1;
    tqi_wrow:=tc_result (ld 3);tqi_tnext:=tc_result (ld 4);tqi_fprod:=tc_result (ld 5);tqi_flip:=tc_result (ld 6);
    tqi_wlocal:=tc_result (ld 7)|};

    xqi_group_channels:=tc_operand (row_at 2) 1;xqi_group_stride:=tc_operand (row_at 5) 1;
    xqi_group_weights:=tc_operand (row_at 7) 1;
    xqi_group:=tc_result (row_at 2);xqi_group_local:=tc_result (row_at 3);xqi_batch_base:=tc_result (row_at 4);
    xqi_group_base:=tc_result (row_at 5);xqi_group_weight:=tc_result (row_at 7);xqi_local_weight:=tc_result (row_at 8)|}.

(** ** The shape the source declares: the window of [tq_source_shape], with [OCg] output
    channels per group and [OC/OCg] groups. *)
Definition xq_group_shape (t:tq_shape) (ocg:nat) : tq_shape :=
  {|tq_out_channels:=ocg;tq_in_channels:=tq_in_channels t;
    tq_depth:=tq_depth t;tq_height:=tq_height t;tq_width:=tq_width t;
    tq_kernel_d:=tq_kernel_d t;tq_kernel_h:=tq_kernel_h t;tq_kernel_w:=tq_kernel_w t;
    tq_step_d:=tq_step_d t;tq_step_h:=tq_step_h t;tq_step_w:=tq_step_w t;
    tq_dilation_d:=tq_dilation_d t;tq_dilation_h:=tq_dilation_h t;tq_dilation_w:=tq_dilation_w t;
    tq_pad_d:=tq_pad_d t;tq_pad_h:=tq_pad_h t;tq_pad_w:=tq_pad_w t;
    tq_out_d:=tq_out_d t;tq_out_h:=tq_out_h t;tq_out_w:=tq_out_w t|}.
Definition xq_source_shape syntax ids : option xq_shape :=
  match tq_source_shape syntax (xqi_tq ids),tg_root_index (wf_root syntax) (xqi_group_channels ids) with
  | Some t,Some ocg=>if (0<?ocg)%Z then
      Some {|xq_groups:=tq_out_channels t/Z.to_nat ocg;xq_group:=xq_group_shape t (Z.to_nat ocg)|}
    else None
  | _,_=>None end.

(** ** The check *)
Definition xq_row_results ids :=
  let b:=xqi_base ids in
  [tid_batch b;tid_channel b;xqi_group ids;xqi_group_local ids;xqi_batch_base ids;xqi_group_base ids;tid_base b;
   xqi_group_weight ids;xqi_local_weight ids;tid_wbase b;tid_obase b].
Definition xq_root_ids ids :=
  let b:=xqi_base ids in
  [tid_oc b;tid_len b;tid_bstride b;tid_lout b;tid_terms b;tid_kw b;
   xqi_group_channels ids;xqi_group_stride ids;xqi_group_weights ids].
Definition xq_body_results ids :=
  let b:=xqi_base ids in
  [tid_ic b;tid_tap b;tid_rowv b]++(if Nat.eqb (tqi_dims (xqi_tq ids)) 1 then [] else [tid_col b])++
  [tid_local b;tid_addr b;tid_x b;tid_widx b;tid_w b;tid_next b].
Definition xq_checked_ids syntax ids :=
  let b:=xqi_base ids in
  xq_root_ids ids++tq_window_constants syntax (xqi_tq ids)++xq_row_results ids++xq_body_results ids++
  tq_window_results syntax (xqi_tq ids)++
  [tid_outidx b;tid_input b;tid_weight b;wf_view syntax;wf_row syntax;
   wf_column syntax;wf_induction syntax;nth 0 (wf_arguments syntax) 0;nth 0 (wf_results syntax) 0;wf_rows syntax;wf_zero syntax;
   wf_one syntax].

Definition xq_source_checkb syntax ids s :=
  let root:=wf_root syntax in let b:=xqi_base ids in let tq:=xqi_tq ids in let q:=xq_group s in
  (Nat.eqb (tqi_dims tq) 1 || Nat.eqb (tqi_dims tq) 2 || Nat.eqb (tqi_dims tq) 3) &&
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (xq_body_template syntax ids) &&
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (xq_row_template syntax ids) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax)) (tq_tail_template syntax tq) &&
  Nat.eqb (wf_index syntax) (tid_outidx b) &&
  tc_nat_listb (wf_arguments syntax) [nth 0 (wf_arguments syntax) 0] &&
  tc_nat_listb (wf_yields syntax) [tid_next (xqi_base ids)] &&
  tc_nat_listb (wf_results syntax) [nth 0 (wf_results syntax) 0] &&
  Nat.eqb (wf_value syntax) (nth 0 (wf_results syntax) 0) &&
  (match wf_types syntax with [FloatingType Binary32]=>true | _=>false end) &&
  (match wf_initial syntax with [init]=>tc_root_float_zero root init | _=>false end) &&
  tc_constant_is root (wf_zero syntax) Index 0 && tc_constant_is root (wf_one syntax) Index 1 &&
  tc_constant_is root (tid_oc b) Index (tc_fast_z (xq_oc s)) &&
  tc_constant_is root (xqi_group_channels ids) Index (tc_fast_z (xq_ocg s)) &&
  tc_constant_is root (tid_len b) Index (tc_fast_z (tq_plane q)) &&
  tc_constant_is root (tid_bstride b) Index (tc_fast_z (xq_ic s*tq_plane q)) &&
  tc_constant_is root (xqi_group_stride ids) Index (tc_fast_z (xq_icg s*tq_plane q)) &&
  tc_constant_is root (xqi_group_weights ids) Index (tc_fast_z (xq_icg s*xq_ocg s*tq_taps q)) &&
  tc_constant_is root (tid_lout b) Index (tc_fast_z (tq_out_plane q)) &&
  tc_constant_is root (wf_columns syntax) Index (tc_fast_z (tq_out_plane q)) &&
  Nat.eqb (wf_count syntax) (tid_terms b) &&
  tc_constant_is root (tid_terms b) Index (tc_fast_z (tq_terms q)) &&
  tc_constant_is root (tid_kw b) Index (tc_fast_z (tq_taps q)) &&
  tq_window_constantsb syntax tq q &&
  tc_constant_is root (tqi_wstride tq) Index (tc_fast_z (xq_ocg s*tq_taps q)) &&
  tc_constant_is root (tqi_last_tap tq) Index (tc_fast_z (tq_taps q-1)) &&
  tc_distinctb (xq_checked_ids syntax ids) &&
  xq_shape_validb s && tc_root_constantsb root.
