(** The accepted decoded block-tap TF32 phase-convolution sources [packed_conv]
    (study/compiler_requests/tf32-phase-opt/CONTRACT_blocktap.md).

    [packed_conv] is the phase-template source (Tf32PhaseTemplate.v) whose weight argument is the
    buffer packed by [pack_weights], with exactly two changes:
    - six root constants [8, 4, 2, 32, IC/8, OC/8] (after the rounding constants);
    - the six-instruction flipped weight address [wbase + (ic*(OC*TAPS) + flip)] of the term loop is
      replaced by
      {v
      tnext = tap + 1; fprod = tnext * (TAPS-1); flip = fprod % TAPS;
      block = ic / 8; octet = channel / 8; lane_hi = channel % 8; ic8 = ic % 8;
      lane_lo = ic8 % 4; half = ic8 / 4;
      p0 = flip * (IC/8); p1 = p0 + block; p2 = p1 * (OC/8); p3 = p2 + octet; p4 = p3 * 32;
      p5 = lane_hi * 4; p6 = p4 + p5; p7 = p6 + lane_lo; p8 = p7 * 2; widx = p8 + half
      v}
      i.e. [widx = tb_pack s ic channel flip].
    The prefix, the window, the input address and load, the weight load, the two roundings and the
    selected FMA are those of the phase template. The row prefix still computes [wbase] and the
    root still holds the weight stride constant; neither is read by the new address (they are
    tolerated and not checked). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction Tf32PhaseBlockTapContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

(** [tbi_tq] carries the identities of the phase template (its [tqi_wstride], [tqi_wrow] and
    [tqi_wlocal] are unused); the packed address has its own constants and results. *)
Record tb_ids := {
  tbi_tq:tq_ids;
  tbi_eight:nat;tbi_four:nat;tbi_two:nat;tbi_lanes:nat;tbi_blocks:nat;tbi_octets:nat;
  tbi_block:nat;tbi_octet:nat;tbi_lane_hi:nat;tbi_ic8:nat;tbi_lane_lo:nat;tbi_half:nat;
  tbi_p0:nat;tbi_p1:nat;tbi_p2:nat;tbi_p3:nat;tbi_p4:nat;tbi_p5:nat;tbi_p6:nat;tbi_p7:nat;tbi_p8:nat}.
Notation tbi_base ids := (tqi_base (tbi_tq ids)).

(** ** The packed weight address *)
Definition tb_weight_template syntax ids :=
  let tq:=tbi_tq ids in let b:=tqi_base tq in
  [ScalarInstruction (tqi_tnext tq) (tc_index_op Add) [tid_tap b;wf_one syntax];
   ScalarInstruction (tqi_fprod tq) (tc_index_op Mul) [tqi_tnext tq;tqi_last_tap tq];
   ScalarInstruction (tqi_flip tq) (tc_index_op RemU) [tqi_fprod tq;tid_kw b];
   ScalarInstruction (tbi_block ids) (tc_index_op DivU) [tid_ic b;tbi_eight ids];
   ScalarInstruction (tbi_octet ids) (tc_index_op DivU) [tid_channel b;tbi_eight ids];
   ScalarInstruction (tbi_lane_hi ids) (tc_index_op RemU) [tid_channel b;tbi_eight ids];
   ScalarInstruction (tbi_ic8 ids) (tc_index_op RemU) [tid_ic b;tbi_eight ids];
   ScalarInstruction (tbi_lane_lo ids) (tc_index_op RemU) [tbi_ic8 ids;tbi_four ids];
   ScalarInstruction (tbi_half ids) (tc_index_op DivU) [tbi_ic8 ids;tbi_four ids];
   ScalarInstruction (tbi_p0 ids) (tc_index_op Mul) [tqi_flip tq;tbi_blocks ids];
   ScalarInstruction (tbi_p1 ids) (tc_index_op Add) [tbi_p0 ids;tbi_block ids];
   ScalarInstruction (tbi_p2 ids) (tc_index_op Mul) [tbi_p1 ids;tbi_octets ids];
   ScalarInstruction (tbi_p3 ids) (tc_index_op Add) [tbi_p2 ids;tbi_octet ids];
   ScalarInstruction (tbi_p4 ids) (tc_index_op Mul) [tbi_p3 ids;tbi_lanes ids];
   ScalarInstruction (tbi_p5 ids) (tc_index_op Mul) [tbi_lane_hi ids;tbi_four ids];
   ScalarInstruction (tbi_p6 ids) (tc_index_op Add) [tbi_p4 ids;tbi_p5 ids];
   ScalarInstruction (tbi_p7 ids) (tc_index_op Add) [tbi_p6 ids;tbi_lane_lo ids];
   ScalarInstruction (tbi_p8 ids) (tc_index_op Mul) [tbi_p7 ids;tbi_two ids];
   ScalarInstruction (tid_widx b) (tc_index_op Add) [tbi_p8 ids;tbi_half ids]].
(** The loads, the two roundings and the selected FMA: the phase template's load part with the
    packed address. *)
Definition tb_load_template syntax ids :=
  let tq:=tbi_tq ids in let b:=tqi_base tq in
  [ScalarInstruction (tid_local b) (tc_index_op Add) [tid_rowv b;tid_col b];
   ScalarInstruction (tid_addr b) (tc_index_op Add) [tid_base b;tid_local b];
   LoadInstruction (tid_x b) (tid_input b) [tid_addr b]]++
  tb_weight_template syntax ids++
  [LoadInstruction (tid_w b) (tid_weight b) [tid_widx b]]++
  tc_rna_template b (tid_w b) (tid_wb b) (tid_wm b) (tid_wn b) (tid_wa b) (tid_wk b) (tid_ws b) (tid_wr b)++
  tc_rna_template b (tid_x b) (tid_xb b) (tid_xm b) (tid_xn b) (tid_xa b) (tid_xk b) (tid_xs b) (tid_xr b)++
  [FloatingInstruction (tqi_product tq) (FloatFMA Binary32 NearestEven) [tid_wr b;tid_xr b;nth 0 (wf_arguments syntax) 0];
   FloatingInstruction (tid_next b) (FloatSelect Binary32) [tq_inside_id tq;tqi_product tq;nth 0 (wf_arguments syntax) 0]].
Definition tb_body_template syntax ids :=
  tq_prefix_template syntax (tbi_tq ids)++tq_window_template syntax (tbi_tq ids)++tb_load_template syntax ids.

(** ** Proposal: identities by parsing the body (the window part is that of [tq_propose]). *)
Definition tb_propose syntax : tb_ids :=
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
  {|tbi_tq:={|
    tqi_base:={|tid_oc:=tc_operand (row_at 0) 1;tid_len:=tc_operand (at_ 2) 1;tid_bstride:=tc_operand (row_at 2) 1;
      tid_lout:=tc_operand (row_at 4) 1;tid_terms:=wf_count syntax;tid_kw:=tc_operand (at_ 0) 1;
      tid_mag:=tc_operand (ld 24) 1;tid_inf:=tc_operand (ld 25) 1;tid_half:=tc_operand (ld 26) 1;
      tid_keep:=tc_operand (ld 27) 1;tid_nan:=tc_operand (ld 28) 1;
      tid_input:=tc_view (ld 2);tid_weight:=tc_view (ld 22);
      tid_batch:=tc_result (row_at 0);tid_channel:=tc_result (row_at 1);tid_base:=tc_result (row_at 2);
      tid_wbase:=tc_result (row_at 3);tid_obase:=tc_result (row_at 4);
      tid_ic:=tc_result (at_ 0);tid_tap:=tap;tid_rowv:=tc_result (at_ 2);
      tid_col:=if Nat.eqb dims 1 then tqa_column aw else tc_result (at_ (p5-1));
      tid_local:=tc_result (ld 0);tid_addr:=tc_result (ld 1);tid_x:=tc_result (ld 2);tid_widx:=tc_result (ld 21);
      tid_w:=tc_result (ld 22);
      tid_wb:=tc_result (ld 23);tid_wm:=tc_result (ld 24);tid_wn:=tc_result (ld 25);tid_wa:=tc_result (ld 26);
      tid_wk:=tc_result (ld 27);tid_ws:=tc_result (ld 28);tid_wr:=tc_result (ld 29);
      tid_xb:=tc_result (ld 30);tid_xm:=tc_result (ld 31);tid_xn:=tc_result (ld 32);tid_xa:=tc_result (ld 33);
      tid_xk:=tc_result (ld 34);tid_xs:=tc_result (ld 35);tid_xr:=tc_result (ld 36);
      tid_next:=tc_result (ld 38);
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
    tqi_product:=tc_result (ld 37);
    tqi_wstride:=0;tqi_last_tap:=tc_operand (ld 4) 1;
    tqi_wrow:=0;tqi_tnext:=tc_result (ld 3);tqi_fprod:=tc_result (ld 4);tqi_flip:=tc_result (ld 5);
    tqi_wlocal:=0|};
    tbi_eight:=tc_operand (ld 6) 1;tbi_four:=tc_operand (ld 10) 1;tbi_two:=tc_operand (ld 20) 1;
    tbi_lanes:=tc_operand (ld 16) 1;tbi_blocks:=tc_operand (ld 12) 1;tbi_octets:=tc_operand (ld 14) 1;
    tbi_block:=tc_result (ld 6);tbi_octet:=tc_result (ld 7);tbi_lane_hi:=tc_result (ld 8);tbi_ic8:=tc_result (ld 9);
    tbi_lane_lo:=tc_result (ld 10);tbi_half:=tc_result (ld 11);
    tbi_p0:=tc_result (ld 12);tbi_p1:=tc_result (ld 13);tbi_p2:=tc_result (ld 14);tbi_p3:=tc_result (ld 15);
    tbi_p4:=tc_result (ld 16);tbi_p5:=tc_result (ld 17);tbi_p6:=tc_result (ld 18);tbi_p7:=tc_result (ld 19);
    tbi_p8:=tc_result (ld 20)|}.

(** ** The shape the source declares: that of the phase template. *)
Definition tb_source_shape syntax ids : option tq_shape := tq_source_shape syntax (tbi_tq ids).

(** ** The check *)
Definition tb_window_results syntax (tq:tq_ids) :=
  (match tqi_dims tq with
   | 2=>[tqi_kw tq;tqi_kh tq;tqi_ow tq;tqi_oh tq;tqi_offh tq]
   | 3=>[tqi_kw tq;tqi_krest tq;tqi_kh tq;tqi_kd tq;tqi_ow tq;tqi_orest tq;tqi_oh tq;tqi_od tq;
         tqi_offd tq;tqi_offh tq;tqi_partial tq]
   | _=>[] end)++
  flat_map tq_axis_results (tq_used_axes syntax tq)++tqi_ands tq++
  [tqi_product tq;tqi_tnext tq;tqi_fprod tq;tqi_flip tq].
Definition tb_window_constants syntax (tq:tq_ids) :=
  (match tqi_dims tq with
   | 2=>[tqi_kernel_w tq;tqi_out_w tq;tqi_stride_h tq]
   | 3=>[tqi_kernel_w tq;tqi_kernel_h tq;tqi_out_w tq;tqi_out_h tq;tqi_stride_h tq;tqi_stride_d tq]
   | _=>[] end)++
  flat_map tq_axis_constants (tq_used_axes syntax tq)++[tqi_last_tap tq].
Definition tb_pack_constants ids := [tbi_eight ids;tbi_four ids;tbi_two ids;tbi_lanes ids;tbi_blocks ids;tbi_octets ids].
Definition tb_pack_results ids :=
  [tbi_block ids;tbi_octet ids;tbi_lane_hi ids;tbi_ic8 ids;tbi_lane_lo ids;tbi_half ids;
   tbi_p0 ids;tbi_p1 ids;tbi_p2 ids;tbi_p3 ids;tbi_p4 ids;tbi_p5 ids;tbi_p6 ids;tbi_p7 ids;tbi_p8 ids].
Definition tb_checked_ids syntax ids :=
  let tq:=tbi_tq ids in let base:=tqi_base tq in
  tc_root_ids base++tb_window_constants syntax tq++tb_pack_constants ids++tc_row_results base++
  (if Nat.eqb (tqi_dims tq) 1 then filter (fun id=>negb (Nat.eqb id (tid_col base))) (tc_body_results base)
   else tc_body_results base)++
  tb_window_results syntax tq++tb_pack_results ids++
  [tid_outidx base;tid_input base;tid_weight base;wf_view syntax;wf_row syntax;
   wf_column syntax;wf_induction syntax;nth 0 (wf_arguments syntax) 0;nth 0 (wf_results syntax) 0;wf_rows syntax;wf_zero syntax;
   wf_one syntax].

Definition tb_source_checkb syntax ids s :=
  let root:=wf_root syntax in let tq:=tbi_tq ids in let base:=tqi_base tq in
  (Nat.eqb (tqi_dims tq) 1 || Nat.eqb (tqi_dims tq) 2 || Nat.eqb (tqi_dims tq) 3) &&
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (tb_body_template syntax ids) &&
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (tc_row_template syntax (tq_row_base tq)) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax)) (tq_tail_template syntax tq) &&
  Nat.eqb (wf_index syntax) (tid_outidx base) &&
  tc_nat_listb (wf_arguments syntax) [nth 0 (wf_arguments syntax) 0] &&
  tc_nat_listb (wf_yields syntax) [tid_next base] &&
  tc_nat_listb (wf_results syntax) [nth 0 (wf_results syntax) 0] &&
  Nat.eqb (wf_value syntax) (nth 0 (wf_results syntax) 0) &&
  (match wf_types syntax with [FloatingType Binary32]=>true | _=>false end) &&
  (match wf_initial syntax with [init]=>tc_root_float_zero root init | _=>false end) &&
  tc_constant_is root (wf_zero syntax) Index 0 && tc_constant_is root (wf_one syntax) Index 1 &&
  tc_constant_is root (tid_oc base) Index (tc_fast_z (tq_out_channels s)) &&
  tc_constant_is root (tid_len base) Index (tc_fast_z (tq_plane s)) &&
  tc_constant_is root (tid_bstride base) Index (tc_fast_z (tq_in_channels s*tq_plane s)) &&
  tc_constant_is root (tid_lout base) Index (tc_fast_z (tq_out_plane s)) &&
  tc_constant_is root (wf_columns syntax) Index (tc_fast_z (tq_out_plane s)) &&
  Nat.eqb (wf_count syntax) (tid_terms base) &&
  tc_constant_is root (tid_terms base) Index (tc_fast_z (tq_terms s)) &&
  tc_constant_is root (tid_kw base) Index (tc_fast_z (tq_taps s)) &&
  tq_window_constantsb syntax tq s &&
  tc_constant_is root (tqi_last_tap tq) Index (tc_fast_z (tq_taps s-1)) &&
  tc_constant_is root (tbi_eight ids) Index 8 &&
  tc_constant_is root (tbi_four ids) Index 4 &&
  tc_constant_is root (tbi_two ids) Index 2 &&
  tc_constant_is root (tbi_lanes ids) Index 32 &&
  tc_constant_is root (tbi_blocks ids) Index (tc_fast_z (tb_kc s)) &&
  tc_constant_is root (tbi_octets ids) Index (tc_fast_z (tb_nt s)) &&
  tc_constant_is root (tid_mag base) (Integer W32) 2147483647 &&
  tc_constant_is root (tid_inf base) (Integer W32) 2139095040 &&
  tc_constant_is root (tid_half base) (Integer W32) 4096 &&
  tc_constant_is root (tid_keep base) (Integer W32) 4294959104 &&
  tc_constant_is root (tid_nan base) (Integer W32) 2143289344 &&
  tc_distinctb (tb_checked_ids syntax ids) &&
  tb_shape_validb s && tc_root_constantsb root.
