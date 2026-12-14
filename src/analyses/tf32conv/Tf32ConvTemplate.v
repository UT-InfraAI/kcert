(** The accepted decoded TF32 convolution sources (generalization of #366 and #427).

    root constants;
    for r < rows { batch = r / OC; channel = r % OC; base = batch * (IC*PLANE);
      wbase = channel * TERMS (flipped: channel * TAPS); obase = r * OP;
      for p < OP {
        sum = for t < TERMS iter_args(acc = +0.0) {
          ic = t / TAPS; tap = t % TAPS; row = ic * PLANE;
          (2D) kw = tap % KW; kh = tap / KW; ow = p % OW; oh = p / OW;
          (3D) kw = tap % KW; kr = tap / KW; kh = kr % KH; kd = kr / KH;
               ow = p % OW; orr = p / OW; oh = orr % OH; od = orr / OH;
          (1D) the output coordinate is p and the tap coordinate is tap;
          per axis a (d, h, w, outer first), from its output coordinate o and tap k:
            [scaled = o * STEP]    with a stride;
            [spread = k * DIL]     with a dilation;
            sum = scaled + spread (or o, k);
            [low = sum >= PAD; high = sum <= LIMIT; inside_a = low & high;
             shifted = sum + SHIFT; c = shifted % EXTENT]   with padding (else c = sum);
          inside = conjunction of the padded axes' inside_a, left to right;
          (2D) offh = ch*W; column = offh + cw;  (3D) offd = cd*(H*W); offh = ch*W; partial = offd + offh;
          column = partial + cw;  (1D) column = cw;
          local = row + column; addr = base + local; x = input[addr];
          (direct)  widx = wbase + t;
          (flipped) wrow = ic * (OC*TAPS); tnext = tap + 1; fprod = tnext * (TAPS-1); flip = fprod % TAPS;
                    wlocal = wrow + flip; widx = wbase + wlocal;
          w = weight[widx];
          wr = tf32-rna/v1(w); xr = tf32-rna/v1(x);
          (unpadded) next = fma(wr, xr, acc)
          (padded)   product = fma(wr, xr, acc); next = select(inside, product, acc) }
        (no bias) outidx = obase + p; output[outidx] = sum
        (bias)    bias_value = bias[channel]; biased = sum + bias_value; outidx = obase + p; output[outidx] = biased } }

    This is the form the standard-convolution packages generate (#423,
    bench/problems/kernelbench_conv_standard/workload.py). The common row
    prefix and the rounding graph are those of the Conv1d template
    (Tf32SourceTemplate.v), whose identity record is reused for them. The
    unit-stride, unpadded 2D and 3D bodies of #427 are the instances with no
    axis feature, instruction for instruction. The flipped weight layout is the
    gather form of a stride-1 transposed convolution (#431,
    bench/problems/kernelbench_conv_transpose_common/workload.py): the weight
    [[IC, OC, TAPS]] read at the reversed tap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

(** The identities of one axis: its features, root constants and results. *)
Record tg_axis_ids := {
  tax_strided:bool;tax_dilated:bool;tax_padded:bool;
  tax_step:nat;tax_dil:nat;tax_pad:nat;tax_limit:nat;tax_extent:nat;tax_shift:nat;
  tax_scaled:nat;tax_spread:nat;tax_sum:nat;tax_low:nat;tax_high:nat;tax_inside:nat;tax_shifted:nat;tax_coord:nat}.
(** [tgi_base] carries the Conv1d identities with [tid_len] the input plane, [tid_kw] the
    tap count and [tid_col] the in-plane offset ([column]). *)
Record tg_ids := {
  tgi_base:tc_ids;
  tgi_dims:nat;
  tgi_kernel_w:nat;tgi_kernel_h:nat;tgi_out_w:nat;tgi_out_h:nat;tgi_stride_h:nat;tgi_stride_d:nat;
  tgi_kw:nat;tgi_krest:nat;tgi_kh:nat;tgi_kd:nat;
  tgi_ow:nat;tgi_orest:nat;tgi_oh:nat;tgi_od:nat;
  tgi_axis_d:tg_axis_ids;tgi_axis_h:tg_axis_ids;tgi_axis_w:tg_axis_ids;
  tgi_and1:nat;tgi_and2:nat;
  tgi_offd:nat;tgi_offh:nat;tgi_partial:nat;
  tgi_product:nat;
  tgi_has_bias:bool;tgi_bias:nat;tgi_bias_value:nat;tgi_biased:nat;
  (* the flipped weight layout (#431): constants [OC*TAPS] and [TAPS-1], and the address results *)
  tgi_flipped:bool;tgi_wstride:nat;tgi_last_tap:nat;tgi_wrow:nat;tgi_tnext:nat;tgi_fprod:nat;tgi_flip:nat;tgi_wlocal:nat}.

(** The row-prefix identities: with the flipped layout the weight base is [channel * TAPS]. *)
Definition tc_with_terms (b:tc_ids) (terms:nat) : tc_ids :=
  {|tid_oc:=tid_oc b;tid_len:=tid_len b;tid_bstride:=tid_bstride b;tid_lout:=tid_lout b;tid_terms:=terms;tid_kw:=tid_kw b;
    tid_mag:=tid_mag b;tid_inf:=tid_inf b;tid_half:=tid_half b;tid_keep:=tid_keep b;tid_nan:=tid_nan b;
    tid_input:=tid_input b;tid_weight:=tid_weight b;
    tid_batch:=tid_batch b;tid_channel:=tid_channel b;tid_base:=tid_base b;tid_wbase:=tid_wbase b;tid_obase:=tid_obase b;
    tid_ic:=tid_ic b;tid_tap:=tid_tap b;tid_rowv:=tid_rowv b;tid_col:=tid_col b;tid_local:=tid_local b;tid_addr:=tid_addr b;
    tid_x:=tid_x b;tid_widx:=tid_widx b;tid_w:=tid_w b;
    tid_wb:=tid_wb b;tid_wm:=tid_wm b;tid_wn:=tid_wn b;tid_wa:=tid_wa b;tid_wk:=tid_wk b;tid_ws:=tid_ws b;tid_wr:=tid_wr b;
    tid_xb:=tid_xb b;tid_xm:=tid_xm b;tid_xn:=tid_xn b;tid_xa:=tid_xa b;tid_xk:=tid_xk b;tid_xs:=tid_xs b;tid_xr:=tid_xr b;
    tid_next:=tid_next b;tid_outidx:=tid_outidx b|}.
Definition tg_row_base ids :=
  tc_with_terms (tgi_base ids) (if tgi_flipped ids then tid_kw (tgi_base ids) else tid_terms (tgi_base ids)).

Definition tg_uge := tc_op (Compare UGe) [Index;Index] (Integer W1).
Definition tg_ule := tc_op (Compare ULe) [Index;Index] (Integer W1).
Definition tg_flag_and := tc_op (Binary And) [Integer W1;Integer W1] (Integer W1).

(** ** The window decomposition *)
Definition tg_decompose_template syntax ids :=
  let base:=tgi_base ids in
  match tgi_dims ids with
  | 2=>[ScalarInstruction (tgi_kw ids) (tc_index_op RemU) [tid_tap base;tgi_kernel_w ids];
        ScalarInstruction (tgi_kh ids) (tc_index_op DivU) [tid_tap base;tgi_kernel_w ids];
        ScalarInstruction (tgi_ow ids) (tc_index_op RemU) [wf_column syntax;tgi_out_w ids];
        ScalarInstruction (tgi_oh ids) (tc_index_op DivU) [wf_column syntax;tgi_out_w ids]]
  | 3=>[ScalarInstruction (tgi_kw ids) (tc_index_op RemU) [tid_tap base;tgi_kernel_w ids];
        ScalarInstruction (tgi_krest ids) (tc_index_op DivU) [tid_tap base;tgi_kernel_w ids];
        ScalarInstruction (tgi_kh ids) (tc_index_op RemU) [tgi_krest ids;tgi_kernel_h ids];
        ScalarInstruction (tgi_kd ids) (tc_index_op DivU) [tgi_krest ids;tgi_kernel_h ids];
        ScalarInstruction (tgi_ow ids) (tc_index_op RemU) [wf_column syntax;tgi_out_w ids];
        ScalarInstruction (tgi_orest ids) (tc_index_op DivU) [wf_column syntax;tgi_out_w ids];
        ScalarInstruction (tgi_oh ids) (tc_index_op RemU) [tgi_orest ids;tgi_out_h ids];
        ScalarInstruction (tgi_od ids) (tc_index_op DivU) [tgi_orest ids;tgi_out_h ids]]
  | _=>[] end.

(** One axis from its output coordinate [o] and tap coordinate [k]. *)
Definition tg_axis_coord a := if tax_padded a then tax_coord a else tax_sum a.
Definition tg_axis_template a (o k:nat) :=
  (if tax_strided a then [ScalarInstruction (tax_scaled a) (tc_index_op Mul) [o;tax_step a]] else [])++
  (if tax_dilated a then [ScalarInstruction (tax_spread a) (tc_index_op Mul) [k;tax_dil a]] else [])++
  [ScalarInstruction (tax_sum a) (tc_index_op Add)
     [if tax_strided a then tax_scaled a else o;if tax_dilated a then tax_spread a else k]]++
  (if tax_padded a then
    [ScalarInstruction (tax_low a) tg_uge [tax_sum a;tax_pad a];
     ScalarInstruction (tax_high a) tg_ule [tax_sum a;tax_limit a];
     ScalarInstruction (tax_inside a) tg_flag_and [tax_low a;tax_high a];
     ScalarInstruction (tax_shifted a) (tc_index_op Add) [tax_sum a;tax_shift a];
     ScalarInstruction (tax_coord a) (tc_index_op RemU) [tax_shifted a;tax_extent a]] else []).
(** The axes in order (outer first) with their output and tap coordinates. *)
Definition tg_axes syntax ids : list (tg_axis_ids*nat*nat) :=
  match tgi_dims ids with
  | 1=>[(tgi_axis_w ids,wf_column syntax,tid_tap (tgi_base ids))]
  | 2=>[(tgi_axis_h ids,tgi_oh ids,tgi_kh ids);(tgi_axis_w ids,tgi_ow ids,tgi_kw ids)]
  | _=>[(tgi_axis_d ids,tgi_od ids,tgi_kd ids);(tgi_axis_h ids,tgi_oh ids,tgi_kh ids);(tgi_axis_w ids,tgi_ow ids,tgi_kw ids)] end.
Definition tg_axes_template syntax ids :=
  flat_map (fun '(a,o,k)=>tg_axis_template a o k) (tg_axes syntax ids).
(** The inside flags of the padded axes and their left-to-right conjunction. *)
Definition tg_inside_flags syntax ids :=
  map (fun '(a,_,_)=>tax_inside a) (filter (fun '(a,_,_)=>tax_padded a) (tg_axes syntax ids)).
Definition tg_paddedb syntax ids := match tg_inside_flags syntax ids with []=>false | _=>true end.
Definition tg_and_template syntax ids :=
  match tg_inside_flags syntax ids with
  | i0::i1::rest=>ScalarInstruction (tgi_and1 ids) tg_flag_and [i0;i1]::
    match rest with i2::_=>[ScalarInstruction (tgi_and2 ids) tg_flag_and [tgi_and1 ids;i2]] | []=>[] end
  | _=>[] end.
Definition tg_inside_id syntax ids :=
  match tg_inside_flags syntax ids with [i]=>i | [_;_]=>tgi_and1 ids | []=>0 | _=>tgi_and2 ids end.
(** The row-major in-plane offset of the axis coordinates. *)
Definition tg_offset_template ids :=
  let base:=tgi_base ids in
  match tgi_dims ids with
  | 2=>[ScalarInstruction (tgi_offh ids) (tc_index_op Mul) [tg_axis_coord (tgi_axis_h ids);tgi_stride_h ids];
        ScalarInstruction (tid_col base) (tc_index_op Add) [tgi_offh ids;tg_axis_coord (tgi_axis_w ids)]]
  | 3=>[ScalarInstruction (tgi_offd ids) (tc_index_op Mul) [tg_axis_coord (tgi_axis_d ids);tgi_stride_d ids];
        ScalarInstruction (tgi_offh ids) (tc_index_op Mul) [tg_axis_coord (tgi_axis_h ids);tgi_stride_h ids];
        ScalarInstruction (tgi_partial ids) (tc_index_op Add) [tgi_offd ids;tgi_offh ids];
        ScalarInstruction (tid_col base) (tc_index_op Add) [tgi_partial ids;tg_axis_coord (tgi_axis_w ids)]]
  | _=>[] end.
Definition tg_window_template syntax ids :=
  tg_decompose_template syntax ids++tg_axes_template syntax ids++tg_and_template syntax ids++tg_offset_template ids.
(** The weight address: [wbase + t], or with the flipped layout
    [wbase + (ic*(OC*TAPS) + ((tap+1)*(TAPS-1)) mod TAPS)], the reversed tap
    [TAPS-1-tap] of the transposed weight. *)
Definition tg_weight_template syntax ids :=
  let base:=tgi_base ids in
  if tgi_flipped ids then
    [ScalarInstruction (tgi_wrow ids) (tc_index_op Mul) [tid_ic base;tgi_wstride ids];
     ScalarInstruction (tgi_tnext ids) (tc_index_op Add) [tid_tap base;wf_one syntax];
     ScalarInstruction (tgi_fprod ids) (tc_index_op Mul) [tgi_tnext ids;tgi_last_tap ids];
     ScalarInstruction (tgi_flip ids) (tc_index_op RemU) [tgi_fprod ids;tid_kw base];
     ScalarInstruction (tgi_wlocal ids) (tc_index_op Add) [tgi_wrow ids;tgi_flip ids];
     ScalarInstruction (tid_widx base) (tc_index_op Add) [tid_wbase base;tgi_wlocal ids]]
  else [ScalarInstruction (tid_widx base) (tc_index_op Add) [tid_wbase base;wf_induction syntax]].
(** The loads, the two roundings and the fused multiply-add, as in the Conv1d body; with padding
    the product is selected by the inside flag. *)
Definition tg_load_template syntax ids :=
  let base:=tgi_base ids in
  [ScalarInstruction (tid_local base) (tc_index_op Add) [tid_rowv base;tid_col base];
   ScalarInstruction (tid_addr base) (tc_index_op Add) [tid_base base;tid_local base];
   LoadInstruction (tid_x base) (tid_input base) [tid_addr base]]++
  tg_weight_template syntax ids++
  [LoadInstruction (tid_w base) (tid_weight base) [tid_widx base]]++
  tc_rna_template base (tid_w base) (tid_wb base) (tid_wm base) (tid_wn base) (tid_wa base) (tid_wk base) (tid_ws base) (tid_wr base)++
  tc_rna_template base (tid_x base) (tid_xb base) (tid_xm base) (tid_xn base) (tid_xa base) (tid_xk base) (tid_xs base) (tid_xr base)++
  (if tg_paddedb syntax ids then
    [FloatingInstruction (tgi_product ids) (FloatFMA Binary32 NearestEven) [tid_wr base;tid_xr base;nth 0 (wf_arguments syntax) 0];
     FloatingInstruction (tid_next base) (FloatSelect Binary32) [tg_inside_id syntax ids;tgi_product ids;nth 0 (wf_arguments syntax) 0]]
   else [FloatingInstruction (tid_next base) (FloatFMA Binary32 NearestEven) [tid_wr base;tid_xr base;nth 0 (wf_arguments syntax) 0]]).
Definition tg_prefix_template syntax ids :=
  let base:=tgi_base ids in
  [ScalarInstruction (tid_ic base) (tc_index_op DivU) [wf_induction syntax;tid_kw base];
   ScalarInstruction (tid_tap base) (tc_index_op RemU) [wf_induction syntax;tid_kw base];
   ScalarInstruction (tid_rowv base) (tc_index_op Mul) [tid_ic base;tid_len base]].
Definition tg_body_template syntax ids := tg_prefix_template syntax ids++tg_window_template syntax ids++tg_load_template syntax ids.
(** The tail: the output index, after the bias load and addition with a bias. *)
Definition tg_tail_template syntax ids :=
  let base:=tgi_base ids in
  (if tgi_has_bias ids then
    [LoadInstruction (tgi_bias_value ids) (tgi_bias ids) [tid_channel base];
     FloatingInstruction (tgi_biased ids) (FloatBinary Binary32 NearestEven ComputeAdd) [nth 0 (wf_results syntax) 0;tgi_bias_value ids]]
   else [])++
  [ScalarInstruction (tid_outidx base) (tc_index_op Add) [tid_obase base;wf_column syntax]].

(** ** Proposal: identities by parsing the body. *)
Definition tg_opcodeb instruction opcode := match instruction with
  | ScalarInstruction _ operation _=>match scalar_instruction operation,opcode with
    | Binary a,Binary b=>match a,b with Mul,Mul | RemU,RemU | Add,Add=>true | _,_=>false end
    | Compare _,Compare _=>true | _,_=>false end
  | _=>false end.
Definition tg_no_axis : tg_axis_ids :=
  {|tax_strided:=false;tax_dilated:=false;tax_padded:=false;tax_step:=0;tax_dil:=0;tax_pad:=0;tax_limit:=0;
    tax_extent:=0;tax_shift:=0;tax_scaled:=0;tax_spread:=0;tax_sum:=0;tax_low:=0;tax_high:=0;tax_inside:=0;
    tax_shifted:=0;tax_coord:=0|}.
(** Parse the axis starting at [position] of [body] with coordinates [o] and [k]; returns the
    identities and the next position. *)
Definition tg_parse_axis (body:list structured_instruction) position (o k:nat) : tg_axis_ids*nat :=
  let at_:=fun i=>nth i body (UnsupportedInstruction EmptyString) in
  let strided:=tg_opcodeb (at_ position) (Binary Mul) && Nat.eqb (tc_operand (at_ position) 0) o in
  let p1:=if strided then S position else position in
  let dilated:=tg_opcodeb (at_ p1) (Binary Mul) && Nat.eqb (tc_operand (at_ p1) 0) k in
  let p2:=if dilated then S p1 else p1 in
  let padded:=tg_opcodeb (at_ (S p2)) (Compare UGe) in
  ({|tax_strided:=strided;tax_dilated:=dilated;tax_padded:=padded;
     tax_step:=tc_operand (at_ position) 1;tax_dil:=tc_operand (at_ p1) 1;
     tax_pad:=tc_operand (at_ (S p2)) 1;tax_limit:=tc_operand (at_ (p2+2)) 1;
     tax_shift:=tc_operand (at_ (p2+4)) 1;tax_extent:=tc_operand (at_ (p2+5)) 1;
     tax_scaled:=tc_result (at_ position);tax_spread:=tc_result (at_ p1);tax_sum:=tc_result (at_ p2);
     tax_low:=tc_result (at_ (S p2));tax_high:=tc_result (at_ (p2+2));tax_inside:=tc_result (at_ (p2+3));
     tax_shifted:=tc_result (at_ (p2+4));tax_coord:=tc_result (at_ (p2+5))|},
   if padded then p2+6 else S p2).
Definition tg_dims_of syntax :=
  let at_:=fun i=>nth i (wf_body syntax) (UnsupportedInstruction EmptyString) in
  if tg_opcodeb (at_ 3) (Binary RemU) && Nat.eqb (tc_operand (at_ 3) 0) (tc_result (at_ 1)) then
    if Nat.eqb (tc_operand (at_ 5) 0) (wf_column syntax) then 2 else 3
  else 1.
Definition tg_propose syntax : tg_ids :=
  let dims:=tg_dims_of syntax in
  let body:=wf_body syntax in let row:=wf_row_prefix syntax in let tail:=wf_tail syntax in
  let at_:=fun position=>nth position body (UnsupportedInstruction EmptyString) in
  let row_at:=fun position=>nth position row (UnsupportedInstruction EmptyString) in
  let tap:=tc_result (at_ 1) in
  let kw:=tc_result (at_ 3) in
  let kh:=tc_result (at_ (if Nat.eqb dims 2 then 4 else 5)) in
  let kd:=tc_result (at_ 6) in
  let ow:=tc_result (at_ (if Nat.eqb dims 2 then 5 else 7)) in
  let oh:=tc_result (at_ (if Nat.eqb dims 2 then 6 else 9)) in
  let od:=tc_result (at_ 10) in
  let start:=match dims with 1=>3 | 2=>7 | _=>11 end in
  let '(ad,p1):=if Nat.eqb dims 3 then tg_parse_axis body start od kd else (tg_no_axis,start) in
  let '(ah,p2):=if Nat.ltb 1 dims then tg_parse_axis body p1 oh kh else (tg_no_axis,p1) in
  let '(aw,p3):=if Nat.eqb dims 1 then tg_parse_axis body p2 (wf_column syntax) tap else tg_parse_axis body p2 ow kw in
  let padded_count:=List.length (filter (fun a=>tax_padded a) [ad;ah;aw]) in
  let ands:=padded_count-1 in
  let p4:=p3+ands in
  let offsets:=match dims with 1=>0 | 2=>2 | _=>4 end in
  let p5:=p4+offsets in
  let flipped:=tg_opcodeb (at_ (p5+3)) (Binary Mul) in
  let ld0:=fun position=>at_ (p5+position) in
  (* past the weight address, the flipped layout's five address instructions shift the loads *)
  let ld:=fun position=>if Nat.ltb position 3 then ld0 position else ld0 (if flipped then position+5 else position) in
  let has_bias:=Nat.eqb (List.length tail) 3 in
  let tail_at:=fun position=>nth position tail (UnsupportedInstruction EmptyString) in
  {|tgi_base:={|tid_oc:=tc_operand (row_at 0) 1;tid_len:=tc_operand (at_ 2) 1;tid_bstride:=tc_operand (row_at 2) 1;
      tid_lout:=tc_operand (row_at 4) 1;tid_terms:=(if flipped then wf_count syntax else tc_operand (row_at 3) 1);tid_kw:=tc_operand (at_ 0) 1;
      tid_mag:=tc_operand (ld 6) 1;tid_inf:=tc_operand (ld 7) 1;tid_half:=tc_operand (ld 8) 1;
      tid_keep:=tc_operand (ld 9) 1;tid_nan:=tc_operand (ld 10) 1;
      tid_input:=tc_view (ld 2);tid_weight:=tc_view (ld 4);
      tid_batch:=tc_result (row_at 0);tid_channel:=tc_result (row_at 1);tid_base:=tc_result (row_at 2);
      tid_wbase:=tc_result (row_at 3);tid_obase:=tc_result (row_at 4);
      tid_ic:=tc_result (at_ 0);tid_tap:=tap;tid_rowv:=tc_result (at_ 2);
      tid_col:=if Nat.eqb dims 1 then tg_axis_coord aw else tc_result (at_ (p5-1));
      tid_local:=tc_result (ld 0);tid_addr:=tc_result (ld 1);tid_x:=tc_result (ld 2);tid_widx:=tc_result (ld 3);
      tid_w:=tc_result (ld 4);
      tid_wb:=tc_result (ld 5);tid_wm:=tc_result (ld 6);tid_wn:=tc_result (ld 7);tid_wa:=tc_result (ld 8);
      tid_wk:=tc_result (ld 9);tid_ws:=tc_result (ld 10);tid_wr:=tc_result (ld 11);
      tid_xb:=tc_result (ld 12);tid_xm:=tc_result (ld 13);tid_xn:=tc_result (ld 14);tid_xa:=tc_result (ld 15);
      tid_xk:=tc_result (ld 16);tid_xs:=tc_result (ld 17);tid_xr:=tc_result (ld 18);
      tid_next:=tc_result (ld (if Nat.eqb padded_count 0 then 19 else 20));
      tid_outidx:=tc_result (tail_at (if has_bias then 2 else 0))|};
    tgi_dims:=dims;
    tgi_kernel_w:=tc_operand (at_ 3) 1;
    tgi_kernel_h:=tc_operand (at_ 5) 1;
    tgi_out_w:=tc_operand (at_ (if Nat.eqb dims 2 then 5 else 7)) 1;
    tgi_out_h:=tc_operand (at_ 9) 1;
    tgi_stride_h:=tc_operand (at_ (p4+(if Nat.eqb dims 2 then 0 else 1))) 1;
    tgi_stride_d:=tc_operand (at_ p4) 1;
    tgi_kw:=kw;tgi_krest:=tc_result (at_ 4);tgi_kh:=kh;tgi_kd:=kd;
    tgi_ow:=ow;tgi_orest:=tc_result (at_ 8);tgi_oh:=oh;tgi_od:=od;
    tgi_axis_d:=ad;tgi_axis_h:=ah;tgi_axis_w:=aw;
    tgi_and1:=tc_result (at_ p3);tgi_and2:=tc_result (at_ (S p3));
    tgi_offd:=tc_result (at_ p4);tgi_offh:=tc_result (at_ (p4+(if Nat.eqb dims 2 then 0 else 1)));
    tgi_partial:=tc_result (at_ (p4+2));
    tgi_product:=tc_result (ld 19);
    tgi_has_bias:=has_bias;tgi_bias:=tc_view (tail_at 0);tgi_bias_value:=tc_result (tail_at 0);
    tgi_biased:=tc_result (tail_at 1);
    tgi_flipped:=flipped;tgi_wstride:=tc_operand (ld0 3) 1;tgi_last_tap:=tc_operand (ld0 5) 1;
    tgi_wrow:=tc_result (ld0 3);tgi_tnext:=tc_result (ld0 4);tgi_fprod:=tc_result (ld0 5);tgi_flip:=tc_result (ld0 6);
    tgi_wlocal:=tc_result (ld0 7)|}.

(** ** The shape the source declares *)
Definition tg_root_index root id := tc_root_constant root id Index.
Definition tg_axis_param root (present:bool) id (default:Z) : option Z :=
  if present then tg_root_index root id else Some default.
Definition tg_source_shape syntax ids : option tg_shape :=
  let root:=wf_root syntax in let base:=tgi_base ids in let dims:=tgi_dims ids in
  let ad:=tgi_axis_d ids in let ah:=tgi_axis_h ids in let aw:=tgi_axis_w ids in
  match tg_root_index root (tid_oc base),tg_root_index root (tid_terms base),tg_root_index root (tid_kw base),
    tg_root_index root (tid_len base),
    (if Nat.eqb dims 1 then Some 1%Z else tg_root_index root (tgi_kernel_w ids)),
    (if Nat.eqb dims 3 then tg_root_index root (tgi_kernel_h ids) else Some 1%Z),
    (if Nat.eqb dims 1 then Some 0%Z else tg_root_index root (tgi_stride_h ids)),
    (if Nat.eqb dims 3 then tg_root_index root (tgi_stride_d ids) else Some 0%Z) with
  | Some oc,Some terms,Some taps,Some plane,Some kw0,Some kh0,Some width0,Some sd=>
    match tg_axis_param root (tax_strided ad) (tax_step ad) 1,tg_axis_param root (tax_strided ah) (tax_step ah) 1,
      tg_axis_param root (tax_strided aw) (tax_step aw) 1,tg_axis_param root (tax_dilated ad) (tax_dil ad) 1,
      tg_axis_param root (tax_dilated ah) (tax_dil ah) 1,tg_axis_param root (tax_dilated aw) (tax_dil aw) 1,
      tg_axis_param root (tax_padded ad) (tax_pad ad) 0,tg_axis_param root (tax_padded ah) (tax_pad ah) 0 with
    | Some std,Some sth,Some stw,Some dld,Some dlh,Some dlw,Some pd,Some ph=>
      match tg_axis_param root (tax_padded aw) (tax_pad aw) 0 with
      | Some pw=>
        let kw:=if Nat.eqb dims 1 then taps else kw0 in
        let width:=if Nat.eqb dims 1 then plane else width0 in
        if (0<?oc)%Z && (0<?taps)%Z && (0<?kw)%Z && (0<?kh0)%Z && (0<?width)%Z && (0<=?terms)%Z && (0<=?plane)%Z &&
          (0<=?sd)%Z && (0<=?std)%Z && (0<=?sth)%Z && (0<=?stw)%Z && (0<=?dld)%Z && (0<=?dlh)%Z && (0<=?dlw)%Z &&
          (0<=?pd)%Z && (0<=?ph)%Z && (0<=?pw)%Z then
          let kh:=if Nat.eqb dims 2 then (taps/kw)%Z else kh0 in
          let kd:=(taps/(kh*kw))%Z in
          let height:=match dims with 1=>1%Z | 2=>(plane/width)%Z | _=>(sd/width)%Z end in
          let depth:=(plane/(height*width))%Z in
          Some {|tg_out_channels:=Z.to_nat oc;tg_in_channels:=Z.to_nat (terms/taps)%Z;
            tg_depth:=Z.to_nat depth;tg_height:=Z.to_nat height;tg_width:=Z.to_nat width;
            tg_kernel_d:=Z.to_nat kd;tg_kernel_h:=Z.to_nat kh;tg_kernel_w:=Z.to_nat kw;
            tg_stride_d:=Z.to_nat std;tg_stride_h:=Z.to_nat sth;tg_stride_w:=Z.to_nat stw;
            tg_dilation_d:=Z.to_nat dld;tg_dilation_h:=Z.to_nat dlh;tg_dilation_w:=Z.to_nat dlw;
            tg_pad_d:=Z.to_nat pd;tg_pad_h:=Z.to_nat ph;tg_pad_w:=Z.to_nat pw;tg_bias:=tgi_has_bias ids;
            tg_weight_flipped:=tgi_flipped ids|}
        else None
      | None=>None end
    | _,_,_,_,_,_,_,_=>None end
  | _,_,_,_,_,_,_,_=>None end.

(** ** The check *)
Definition tg_axis_results a :=
  (if tax_strided a then [tax_scaled a] else [])++(if tax_dilated a then [tax_spread a] else [])++[tax_sum a]++
  (if tax_padded a then [tax_low a;tax_high a;tax_inside a;tax_shifted a;tax_coord a] else []).
Definition tg_axis_constants a :=
  (if tax_strided a then [tax_step a] else [])++(if tax_dilated a then [tax_dil a] else [])++
  (if tax_padded a then [tax_pad a;tax_limit a;tax_extent a;tax_shift a] else []).
(** The constants of an axis: its stride, dilation and padding, and the padding form's limit,
    extent and shift. An absent feature has the unit value. *)
Definition tg_axis_checkb root a extent stride dilation pad :=
  (if tax_strided a then tc_constant_is root (tax_step a) Index (tc_fast_z stride) else Nat.eqb stride 1) &&
  (if tax_dilated a then tc_constant_is root (tax_dil a) Index (tc_fast_z dilation) else Nat.eqb dilation 1) &&
  (if tax_padded a then
    tc_constant_is root (tax_pad a) Index (tc_fast_z pad) &&
    tc_constant_is root (tax_limit a) Index (tc_fast_z (extent+pad-1)) &&
    tc_constant_is root (tax_extent a) Index (tc_fast_z extent) &&
    tc_constant_is root (tax_shift a) Index (tc_fast_z (extent-pad))
   else Nat.eqb pad 0).
Definition tg_used_axes syntax ids := map (fun '(a,_,_)=>a) (tg_axes syntax ids).
Definition tg_window_results syntax ids :=
  let dims:=tgi_dims ids in
  (match dims with
   | 2=>[tgi_kw ids;tgi_kh ids;tgi_ow ids;tgi_oh ids;tgi_offh ids]
   | 3=>[tgi_kw ids;tgi_krest ids;tgi_kh ids;tgi_kd ids;tgi_ow ids;tgi_orest ids;tgi_oh ids;tgi_od ids;
         tgi_offd ids;tgi_offh ids;tgi_partial ids]
   | _=>[] end)++
  flat_map tg_axis_results (tg_used_axes syntax ids)++
  (match tg_inside_flags syntax ids with _::_::rest=>tgi_and1 ids::match rest with _::_=>[tgi_and2 ids] | []=>[] end | _=>[] end)++
  (if tg_paddedb syntax ids then [tgi_product ids] else [])++
  (if tgi_has_bias ids then [tgi_bias_value ids;tgi_biased ids;tgi_bias ids] else [])++
  (if tgi_flipped ids then [tgi_wrow ids;tgi_tnext ids;tgi_fprod ids;tgi_flip ids;tgi_wlocal ids] else []).
Definition tg_window_constants syntax ids :=
  (match tgi_dims ids with
   | 2=>[tgi_kernel_w ids;tgi_out_w ids;tgi_stride_h ids]
   | 3=>[tgi_kernel_w ids;tgi_kernel_h ids;tgi_out_w ids;tgi_out_h ids;tgi_stride_h ids;tgi_stride_d ids]
   | _=>[] end)++
  flat_map tg_axis_constants (tg_used_axes syntax ids)++
  (if tgi_flipped ids then [tgi_wstride ids;tgi_last_tap ids] else []).
(** The weight layout the source reads, and with the flipped layout its constants [OC*TAPS] and [TAPS-1]. *)
Definition tg_layout_checkb syntax ids s :=
  Bool.eqb (tgi_flipped ids) (tg_weight_flipped s) &&
  (if tgi_flipped ids then
    tc_constant_is (wf_root syntax) (tgi_wstride ids) Index (tc_fast_z (tg_out_channels s*tg_taps s)) &&
    tc_constant_is (wf_root syntax) (tgi_last_tap ids) Index (tc_fast_z (tg_taps s-1))
   else true).
(** The window constants the shape fixes. *)
Definition tg_window_constantsb syntax ids s :=
  let root:=wf_root syntax in
  match tgi_dims ids with
  | 1=>Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_height s) 1 && Nat.eqb (tg_kernel_d s) 1 && Nat.eqb (tg_kernel_h s) 1 &&
       tg_axis_checkb root tg_no_axis (tg_depth s) (tg_stride_d s) (tg_dilation_d s) (tg_pad_d s) &&
       tg_axis_checkb root tg_no_axis (tg_height s) (tg_stride_h s) (tg_dilation_h s) (tg_pad_h s) &&
       tg_axis_checkb root (tgi_axis_w ids) (tg_width s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s) &&
       Nat.eqb (tid_col (tgi_base ids)) (tg_axis_coord (tgi_axis_w ids)) &&
       (* a unit-stride, unpadded Conv1d without a bias is the #366 template's domain *)
       (tax_strided (tgi_axis_w ids) || tax_dilated (tgi_axis_w ids) || tax_padded (tgi_axis_w ids) || tgi_has_bias ids)
  | 2=>tc_constant_is root (tgi_kernel_w ids) Index (tc_fast_z (tg_kernel_w s)) &&
       tc_constant_is root (tgi_out_w ids) Index (tc_fast_z (tg_out_w s)) &&
       tc_constant_is root (tgi_stride_h ids) Index (tc_fast_z (tg_width s)) &&
       Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_kernel_d s) 1 &&
       tg_axis_checkb root tg_no_axis (tg_depth s) (tg_stride_d s) (tg_dilation_d s) (tg_pad_d s) &&
       tg_axis_checkb root (tgi_axis_h ids) (tg_height s) (tg_stride_h s) (tg_dilation_h s) (tg_pad_h s) &&
       tg_axis_checkb root (tgi_axis_w ids) (tg_width s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s)
  | 3=>tc_constant_is root (tgi_kernel_w ids) Index (tc_fast_z (tg_kernel_w s)) &&
       tc_constant_is root (tgi_kernel_h ids) Index (tc_fast_z (tg_kernel_h s)) &&
       tc_constant_is root (tgi_out_w ids) Index (tc_fast_z (tg_out_w s)) &&
       tc_constant_is root (tgi_out_h ids) Index (tc_fast_z (tg_out_h s)) &&
       tc_constant_is root (tgi_stride_h ids) Index (tc_fast_z (tg_width s)) &&
       tc_constant_is root (tgi_stride_d ids) Index (tc_fast_z (tg_height s*tg_width s)) &&
       tg_axis_checkb root (tgi_axis_d ids) (tg_depth s) (tg_stride_d s) (tg_dilation_d s) (tg_pad_d s) &&
       tg_axis_checkb root (tgi_axis_h ids) (tg_height s) (tg_stride_h s) (tg_dilation_h s) (tg_pad_h s) &&
       tg_axis_checkb root (tgi_axis_w ids) (tg_width s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s)
  | _=>false end.

Definition tg_source_checkb syntax ids s :=
  let root:=wf_root syntax in let base:=tgi_base ids in
  (Nat.eqb (tgi_dims ids) 1 || Nat.eqb (tgi_dims ids) 2 || Nat.eqb (tgi_dims ids) 3) &&
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (tg_body_template syntax ids) &&
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (tc_row_template syntax (tg_row_base ids)) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax)) (tg_tail_template syntax ids) &&
  Nat.eqb (wf_index syntax) (tid_outidx base) &&
  Bool.eqb (tgi_has_bias ids) (tg_bias s) &&
  tc_nat_listb (wf_arguments syntax) [nth 0 (wf_arguments syntax) 0] &&
  tc_nat_listb (wf_yields syntax) [tid_next base] &&
  tc_nat_listb (wf_results syntax) [nth 0 (wf_results syntax) 0] &&
  Nat.eqb (wf_value syntax) (if tgi_has_bias ids then tgi_biased ids else nth 0 (wf_results syntax) 0) &&
  (match wf_types syntax with [FloatingType Binary32]=>true | _=>false end) &&
  (match wf_initial syntax with [init]=>tc_root_float_zero root init | _=>false end) &&
  tc_constant_is root (wf_zero syntax) Index 0 && tc_constant_is root (wf_one syntax) Index 1 &&
  tc_constant_is root (tid_oc base) Index (tc_fast_z (tg_out_channels s)) &&
  tc_constant_is root (tid_len base) Index (tc_fast_z (tg_plane s)) &&
  tc_constant_is root (tid_bstride base) Index (tc_fast_z (tg_in_channels s*tg_plane s)) &&
  tc_constant_is root (tid_lout base) Index (tc_fast_z (tg_out_plane s)) &&
  tc_constant_is root (wf_columns syntax) Index (tc_fast_z (tg_out_plane s)) &&
  Nat.eqb (wf_count syntax) (tid_terms base) &&
  tc_constant_is root (tid_terms base) Index (tc_fast_z (tg_terms s)) &&
  tc_constant_is root (tid_kw base) Index (tc_fast_z (tg_taps s)) &&
  tg_window_constantsb syntax ids s &&
  tc_constant_is root (tid_mag base) (Integer W32) 2147483647 &&
  tc_constant_is root (tid_inf base) (Integer W32) 2139095040 &&
  tc_constant_is root (tid_half base) (Integer W32) 4096 &&
  tc_constant_is root (tid_keep base) (Integer W32) 4294959104 &&
  tc_constant_is root (tid_nan base) (Integer W32) 2143289344 &&
  tc_distinctb (tc_root_ids base++tg_window_constants syntax ids++tc_row_results base++
    (if Nat.eqb (tgi_dims ids) 1 then filter (fun id=>negb (Nat.eqb id (tid_col base))) (tc_body_results base) else tc_body_results base)++
    tg_window_results syntax ids++
    [tid_outidx base;tid_input base;tid_weight base;wf_view syntax;wf_row syntax;wf_column syntax;wf_induction syntax;
     nth 0 (wf_arguments syntax) 0;nth 0 (wf_results syntax) 0;wf_rows syntax;wf_zero syntax;wf_one syntax]) &&
  tg_shape_validb s && tc_root_constantsb root && tg_layout_checkb syntax ids s.
