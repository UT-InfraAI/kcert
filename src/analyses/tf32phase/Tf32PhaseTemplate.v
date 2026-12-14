(** The accepted decoded TF32 strided transposed convolution sources (#442).

    The gather form of a transposed convolution with a step (transposed stride) on every axis it
    has (bench/problems/kernelbench_conv_transpose_common/workload.py, [rounded=True], one group):

    root constants;
    for r < rows { batch = r / OC; channel = r % OC; base = batch * (IC*PLANE);
      wbase = channel * TAPS; obase = r * OP;
      for p < OP {
        sum = for t < TERMS iter_args(acc = +0.0) {
          ic = t / TAPS; tap = t % TAPS; row = ic * PLANE;
          (2D, 3D) the kernel and output coordinates of tap and p, as in the conv template;
          per axis a (d, h, w, outer first), from its output coordinate o and flipped tap k:
            [spread = k * DIL]  with a dilation;
            v = o + spread (or o + k);
            low = v >= PAD; high = v <= LIMIT; inside_a = low & high;
            shifted = v + SHIFT; dilated = shifted % EXTENT;
            phase = dilated % STEP; aligned_a = phase == 0; c_a = dilated / STEP;
          inside = (((inside_a0 & aligned_a0) & inside_a1) & aligned_a1) ..., left to right;
          (2D) offh = ch*W; column = offh + cw;  (3D) offd = cd*(H*W); offh = ch*W; partial = offd + offh;
          column = partial + cw;  (1D) column = cw;
          local = row + column; addr = base + local; x = input[addr];
          wrow = ic * (OC*TAPS); tnext = tap + 1; fprod = tnext * (TAPS-1); flip = fprod % TAPS;
          wlocal = wrow + flip; widx = wbase + wlocal; w = weight[widx];
          wr = tf32-rna/v1(w); xr = tf32-rna/v1(x);
          product = fma(wr, xr, acc); next = select(inside, product, acc) }
        outidx = obase + p; output[outidx] = sum } }

    with [LIMIT = PAD + STEP*(L-1)], [EXTENT = STEP*L] and [(PAD + SHIFT) mod EXTENT = 0]. The
    prefix, the decomposition, the offsets, the flipped weight address, the loads and the
    rounding graph are those of the convolution template (Tf32ConvTemplate.v); the load part is
    literally [tg_load_template] of the view [tq_load_ids]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

(** The identities of one phased axis: its constants and results. *)
Record tq_axis_ids := {
  tqa_dilated:bool;
  tqa_dil:nat;tqa_pad:nat;tqa_limit:nat;tqa_extent:nat;tqa_shift:nat;tqa_step:nat;
  tqa_spread:nat;tqa_sum:nat;tqa_low:nat;tqa_high:nat;tqa_inside:nat;tqa_shifted:nat;tqa_dilated_id:nat;
  tqa_phase:nat;tqa_aligned:nat;tqa_column:nat}.
Record tq_ids := {
  tqi_base:tc_ids;
  tqi_dims:nat;
  tqi_kernel_w:nat;tqi_kernel_h:nat;tqi_out_w:nat;tqi_out_h:nat;tqi_stride_h:nat;tqi_stride_d:nat;
  tqi_kw:nat;tqi_krest:nat;tqi_kh:nat;tqi_kd:nat;
  tqi_ow:nat;tqi_orest:nat;tqi_oh:nat;tqi_od:nat;
  tqi_axis_d:tq_axis_ids;tqi_axis_h:tq_axis_ids;tqi_axis_w:tq_axis_ids;
  tqi_ands:list nat;
  tqi_offd:nat;tqi_offh:nat;tqi_partial:nat;
  tqi_product:nat;
  tqi_wstride:nat;tqi_last_tap:nat;tqi_wrow:nat;tqi_tnext:nat;tqi_fprod:nat;tqi_flip:nat;tqi_wlocal:nat}.

Definition tq_eq := tc_op (Compare Eq) [Index;Index] (Integer W1).

(** ** The window decomposition (that of the convolution template) *)
Definition tq_decompose_template syntax ids :=
  let base:=tqi_base ids in
  match tqi_dims ids with
  | 2=>[ScalarInstruction (tqi_kw ids) (tc_index_op RemU) [tid_tap base;tqi_kernel_w ids];
        ScalarInstruction (tqi_kh ids) (tc_index_op DivU) [tid_tap base;tqi_kernel_w ids];
        ScalarInstruction (tqi_ow ids) (tc_index_op RemU) [wf_column syntax;tqi_out_w ids];
        ScalarInstruction (tqi_oh ids) (tc_index_op DivU) [wf_column syntax;tqi_out_w ids]]
  | 3=>[ScalarInstruction (tqi_kw ids) (tc_index_op RemU) [tid_tap base;tqi_kernel_w ids];
        ScalarInstruction (tqi_krest ids) (tc_index_op DivU) [tid_tap base;tqi_kernel_w ids];
        ScalarInstruction (tqi_kh ids) (tc_index_op RemU) [tqi_krest ids;tqi_kernel_h ids];
        ScalarInstruction (tqi_kd ids) (tc_index_op DivU) [tqi_krest ids;tqi_kernel_h ids];
        ScalarInstruction (tqi_ow ids) (tc_index_op RemU) [wf_column syntax;tqi_out_w ids];
        ScalarInstruction (tqi_orest ids) (tc_index_op DivU) [wf_column syntax;tqi_out_w ids];
        ScalarInstruction (tqi_oh ids) (tc_index_op RemU) [tqi_orest ids;tqi_out_h ids];
        ScalarInstruction (tqi_od ids) (tc_index_op DivU) [tqi_orest ids;tqi_out_h ids]]
  | _=>[] end.

(** One phased axis from its output coordinate [o] and tap coordinate [k]; [zero] is the index 0. *)
Definition tq_axis_template a (zero o k:nat) :=
  (if tqa_dilated a then [ScalarInstruction (tqa_spread a) (tc_index_op Mul) [k;tqa_dil a]] else [])++
  [ScalarInstruction (tqa_sum a) (tc_index_op Add) [o;if tqa_dilated a then tqa_spread a else k];
   ScalarInstruction (tqa_low a) tg_uge [tqa_sum a;tqa_pad a];
   ScalarInstruction (tqa_high a) tg_ule [tqa_sum a;tqa_limit a];
   ScalarInstruction (tqa_inside a) tg_flag_and [tqa_low a;tqa_high a];
   ScalarInstruction (tqa_shifted a) (tc_index_op Add) [tqa_sum a;tqa_shift a];
   ScalarInstruction (tqa_dilated_id a) (tc_index_op RemU) [tqa_shifted a;tqa_extent a];
   ScalarInstruction (tqa_phase a) (tc_index_op RemU) [tqa_dilated_id a;tqa_step a];
   ScalarInstruction (tqa_aligned a) tq_eq [tqa_phase a;zero];
   ScalarInstruction (tqa_column a) (tc_index_op DivU) [tqa_dilated_id a;tqa_step a]].
(** The axes in order (outer first) with their output and tap coordinates. *)
Definition tq_axes syntax ids : list (tq_axis_ids*nat*nat) :=
  match tqi_dims ids with
  | 1=>[(tqi_axis_w ids,wf_column syntax,tid_tap (tqi_base ids))]
  | 2=>[(tqi_axis_h ids,tqi_oh ids,tqi_kh ids);(tqi_axis_w ids,tqi_ow ids,tqi_kw ids)]
  | _=>[(tqi_axis_d ids,tqi_od ids,tqi_kd ids);(tqi_axis_h ids,tqi_oh ids,tqi_kh ids);(tqi_axis_w ids,tqi_ow ids,tqi_kw ids)] end.
Definition tq_axes_template syntax ids :=
  flat_map (fun '(a,o,k)=>tq_axis_template a (wf_zero syntax) o k) (tq_axes syntax ids).
(** The flags of every axis, [inside_a] then [aligned_a], and their left-to-right conjunction:
    [ands_0 = f0 & f1], [ands_(i+1) = ands_i & f(i+2)]. *)
Definition tq_flags syntax ids := flat_map (fun '(a,_,_)=>[tqa_inside a;tqa_aligned a]) (tq_axes syntax ids).
Fixpoint tq_and_chain (acc:nat) (flags ands:list nat) : list structured_instruction :=
  match flags,ands with
  | f::fs,a::rest=>ScalarInstruction a tg_flag_and [acc;f]::tq_and_chain a fs rest
  | _,_=>[] end.
Definition tq_and_template syntax ids :=
  match tq_flags syntax ids with f0::fs=>tq_and_chain f0 fs (tqi_ands ids) | []=>[] end.
Definition tq_inside_id ids := last (tqi_ands ids) 0.
(** The row-major in-plane offset of the axis coordinates. *)
Definition tq_offset_template ids :=
  let base:=tqi_base ids in
  match tqi_dims ids with
  | 2=>[ScalarInstruction (tqi_offh ids) (tc_index_op Mul) [tqa_column (tqi_axis_h ids);tqi_stride_h ids];
        ScalarInstruction (tid_col base) (tc_index_op Add) [tqi_offh ids;tqa_column (tqi_axis_w ids)]]
  | 3=>[ScalarInstruction (tqi_offd ids) (tc_index_op Mul) [tqa_column (tqi_axis_d ids);tqi_stride_d ids];
        ScalarInstruction (tqi_offh ids) (tc_index_op Mul) [tqa_column (tqi_axis_h ids);tqi_stride_h ids];
        ScalarInstruction (tqi_partial ids) (tc_index_op Add) [tqi_offd ids;tqi_offh ids];
        ScalarInstruction (tid_col base) (tc_index_op Add) [tqi_partial ids;tqa_column (tqi_axis_w ids)]]
  | _=>[] end.
Definition tq_window_template syntax ids :=
  tq_decompose_template syntax ids++tq_axes_template syntax ids++tq_and_template syntax ids++tq_offset_template ids.

(** The conv-template view of the load part: one padded axis whose inside flag is the final
    conjunction, the flipped layout and no bias. *)
Definition tq_load_axis ids : tg_axis_ids :=
  {|tax_strided:=false;tax_dilated:=false;tax_padded:=true;tax_step:=0;tax_dil:=0;tax_pad:=0;tax_limit:=0;
    tax_extent:=0;tax_shift:=0;tax_scaled:=0;tax_spread:=0;tax_sum:=0;tax_low:=0;tax_high:=0;
    tax_inside:=tq_inside_id ids;tax_shifted:=0;tax_coord:=0|}.
Definition tq_load_ids ids : tg_ids :=
  {|tgi_base:=tqi_base ids;tgi_dims:=1;
    tgi_kernel_w:=0;tgi_kernel_h:=0;tgi_out_w:=0;tgi_out_h:=0;tgi_stride_h:=0;tgi_stride_d:=0;
    tgi_kw:=0;tgi_krest:=0;tgi_kh:=0;tgi_kd:=0;tgi_ow:=0;tgi_orest:=0;tgi_oh:=0;tgi_od:=0;
    tgi_axis_d:=tg_no_axis;tgi_axis_h:=tg_no_axis;tgi_axis_w:=tq_load_axis ids;
    tgi_and1:=0;tgi_and2:=0;tgi_offd:=0;tgi_offh:=0;tgi_partial:=0;
    tgi_product:=tqi_product ids;
    tgi_has_bias:=false;tgi_bias:=0;tgi_bias_value:=0;tgi_biased:=0;
    tgi_flipped:=true;tgi_wstride:=tqi_wstride ids;tgi_last_tap:=tqi_last_tap ids;tgi_wrow:=tqi_wrow ids;
    tgi_tnext:=tqi_tnext ids;tgi_fprod:=tqi_fprod ids;tgi_flip:=tqi_flip ids;tgi_wlocal:=tqi_wlocal ids|}.
Definition tq_load_template syntax ids := tg_load_template syntax (tq_load_ids ids).
Definition tq_prefix_template syntax ids := tg_prefix_template syntax (tq_load_ids ids).
Definition tq_body_template syntax ids := tq_prefix_template syntax ids++tq_window_template syntax ids++tq_load_template syntax ids.
(** The row prefix: the weight base is [channel * TAPS]. *)
Definition tq_row_base ids := tc_with_terms (tqi_base ids) (tid_kw (tqi_base ids)).
Definition tq_tail_template syntax ids :=
  [ScalarInstruction (tid_outidx (tqi_base ids)) (tc_index_op Add) [tid_obase (tqi_base ids);wf_column syntax]].

(** ** Proposal: identities by parsing the body. *)
Definition tq_parse_axis (body:list structured_instruction) position (k:nat) : tq_axis_ids*nat :=
  let at_:=fun i=>nth i body (UnsupportedInstruction EmptyString) in
  let dilated:=tg_opcodeb (at_ position) (Binary Mul) && Nat.eqb (tc_operand (at_ position) 0) k in
  let p:=if dilated then S position else position in
  ({|tqa_dilated:=dilated;tqa_dil:=tc_operand (at_ position) 1;
     tqa_pad:=tc_operand (at_ (S p)) 1;tqa_limit:=tc_operand (at_ (p+2)) 1;
     tqa_shift:=tc_operand (at_ (p+4)) 1;tqa_extent:=tc_operand (at_ (p+5)) 1;tqa_step:=tc_operand (at_ (p+6)) 1;
     tqa_spread:=tc_result (at_ position);tqa_sum:=tc_result (at_ p);
     tqa_low:=tc_result (at_ (S p));tqa_high:=tc_result (at_ (p+2));tqa_inside:=tc_result (at_ (p+3));
     tqa_shifted:=tc_result (at_ (p+4));tqa_dilated_id:=tc_result (at_ (p+5));tqa_phase:=tc_result (at_ (p+6));
     tqa_aligned:=tc_result (at_ (p+7));tqa_column:=tc_result (at_ (p+8))|},
   p+9).
Definition tq_none : tq_axis_ids :=
  {|tqa_dilated:=false;tqa_dil:=0;tqa_pad:=0;tqa_limit:=0;tqa_extent:=0;tqa_shift:=0;tqa_step:=0;
    tqa_spread:=0;tqa_sum:=0;tqa_low:=0;tqa_high:=0;tqa_inside:=0;tqa_shifted:=0;tqa_dilated_id:=0;
    tqa_phase:=0;tqa_aligned:=0;tqa_column:=0|}.
Definition tq_propose syntax : tq_ids :=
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
  {|tqi_base:={|tid_oc:=tc_operand (row_at 0) 1;tid_len:=tc_operand (at_ 2) 1;tid_bstride:=tc_operand (row_at 2) 1;
      tid_lout:=tc_operand (row_at 4) 1;tid_terms:=wf_count syntax;tid_kw:=tc_operand (at_ 0) 1;
      tid_mag:=tc_operand (ld 11) 1;tid_inf:=tc_operand (ld 12) 1;tid_half:=tc_operand (ld 13) 1;
      tid_keep:=tc_operand (ld 14) 1;tid_nan:=tc_operand (ld 15) 1;
      tid_input:=tc_view (ld 2);tid_weight:=tc_view (ld 9);
      tid_batch:=tc_result (row_at 0);tid_channel:=tc_result (row_at 1);tid_base:=tc_result (row_at 2);
      tid_wbase:=tc_result (row_at 3);tid_obase:=tc_result (row_at 4);
      tid_ic:=tc_result (at_ 0);tid_tap:=tap;tid_rowv:=tc_result (at_ 2);
      tid_col:=if Nat.eqb dims 1 then tqa_column aw else tc_result (at_ (p5-1));
      tid_local:=tc_result (ld 0);tid_addr:=tc_result (ld 1);tid_x:=tc_result (ld 2);tid_widx:=tc_result (ld 8);
      tid_w:=tc_result (ld 9);
      tid_wb:=tc_result (ld 10);tid_wm:=tc_result (ld 11);tid_wn:=tc_result (ld 12);tid_wa:=tc_result (ld 13);
      tid_wk:=tc_result (ld 14);tid_ws:=tc_result (ld 15);tid_wr:=tc_result (ld 16);
      tid_xb:=tc_result (ld 17);tid_xm:=tc_result (ld 18);tid_xn:=tc_result (ld 19);tid_xa:=tc_result (ld 20);
      tid_xk:=tc_result (ld 21);tid_xs:=tc_result (ld 22);tid_xr:=tc_result (ld 23);
      tid_next:=tc_result (ld 25);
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
    tqi_product:=tc_result (ld 24);
    tqi_wstride:=tc_operand (ld 3) 1;tqi_last_tap:=tc_operand (ld 5) 1;
    tqi_wrow:=tc_result (ld 3);tqi_tnext:=tc_result (ld 4);tqi_fprod:=tc_result (ld 5);tqi_flip:=tc_result (ld 6);
    tqi_wlocal:=tc_result (ld 7)|}.

(** ** The shape the source declares *)
Definition tq_axis_value root (present:bool) id (default:Z) : option Z :=
  if present then tg_root_index root id else Some default.
(** One axis: dilation, padding, the zero-inserted extent [STEP*L] and the step; [None] for an
    axis the source does not have (the unit axis). *)
Definition tq_axis_shape root (present:bool) (a:tq_axis_ids) : option (Z*Z*Z*Z) :=
  if present then
    match tq_axis_value root (tqa_dilated a) (tqa_dil a) 1,tg_root_index root (tqa_pad a),
      tg_root_index root (tqa_extent a),tg_root_index root (tqa_step a) with
    | Some dl,Some pd,Some ex,Some st=>if (0<?st)%Z && (0<=?dl)%Z && (0<=?pd)%Z && (0<=?ex)%Z then Some (dl,pd,ex/st,st)%Z else None
    | _,_,_,_=>None end
  else Some (1,0,1,1)%Z.
Definition tq_source_shape syntax ids : option tq_shape :=
  let root:=wf_root syntax in let base:=tqi_base ids in let dims:=tqi_dims ids in
  match tg_root_index root (tid_oc base),tg_root_index root (tid_terms base),tg_root_index root (tid_kw base),
    tg_root_index root (tid_lout base),
    (if Nat.eqb dims 1 then tg_root_index root (tid_kw base) else tg_root_index root (tqi_kernel_w ids)),
    (if Nat.eqb dims 3 then tg_root_index root (tqi_kernel_h ids) else Some 1%Z),
    (if Nat.eqb dims 1 then tg_root_index root (tid_lout base) else tg_root_index root (tqi_out_w ids)),
    (if Nat.eqb dims 3 then tg_root_index root (tqi_out_h ids) else Some 1%Z) with
  | Some oc,Some terms,Some taps,Some lout,Some kw,Some kh0,Some ow,Some oh0=>
    match tq_axis_shape root (Nat.eqb dims 3) (tqi_axis_d ids),tq_axis_shape root (Nat.ltb 1 dims) (tqi_axis_h ids),
      tq_axis_shape root true (tqi_axis_w ids) with
    | Some (dd,pd,ld,sd),Some (dh,ph,lh,sh),Some (dw,pw,lw,sw)=>
      if (0<?oc)%Z && (0<?taps)%Z && (0<?kw)%Z && (0<?kh0)%Z && (0<?ow)%Z && (0<?oh0)%Z && (0<=?terms)%Z && (0<=?lout)%Z then
        let kh:=if Nat.eqb dims 2 then (taps/kw)%Z else kh0 in
        let kd:=(taps/(kh*kw))%Z in
        let oh:=if Nat.eqb dims 2 then (lout/ow)%Z else oh0 in
        let od:=(lout/(oh*ow))%Z in
        Some {|tq_out_channels:=Z.to_nat oc;tq_in_channels:=Z.to_nat (terms/taps)%Z;
          tq_depth:=Z.to_nat ld;tq_height:=Z.to_nat lh;tq_width:=Z.to_nat lw;
          tq_kernel_d:=Z.to_nat kd;tq_kernel_h:=Z.to_nat kh;tq_kernel_w:=Z.to_nat kw;
          tq_step_d:=Z.to_nat sd;tq_step_h:=Z.to_nat sh;tq_step_w:=Z.to_nat sw;
          tq_dilation_d:=Z.to_nat dd;tq_dilation_h:=Z.to_nat dh;tq_dilation_w:=Z.to_nat dw;
          tq_pad_d:=Z.to_nat pd;tq_pad_h:=Z.to_nat ph;tq_pad_w:=Z.to_nat pw;
          tq_out_d:=Z.to_nat od;tq_out_h:=Z.to_nat oh;tq_out_w:=Z.to_nat ow|}
      else None
    | _,_,_=>None end
  | _,_,_,_,_,_,_,_=>None end.

(** ** The check *)
Definition tq_axis_results a :=
  (if tqa_dilated a then [tqa_spread a] else [])++
  [tqa_sum a;tqa_low a;tqa_high a;tqa_inside a;tqa_shifted a;tqa_dilated_id a;tqa_phase a;tqa_aligned a;tqa_column a].
Definition tq_axis_constants a :=
  (if tqa_dilated a then [tqa_dil a] else [])++[tqa_pad a;tqa_limit a;tqa_extent a;tqa_shift a;tqa_step a].
(** The constants of one phased axis: [LIMIT = PAD + STEP*(L-1)], [EXTENT = STEP*L], a shift below
    the extent with [(PAD + SHIFT) mod EXTENT = 0], the step, and the dilation (1 without its
    multiplication). *)
Definition tq_axis_checkb root a extent step dilation pad :=
  (if tqa_dilated a then tc_constant_is root (tqa_dil a) Index (tc_fast_z dilation) else Nat.eqb dilation 1) &&
  tc_constant_is root (tqa_pad a) Index (tc_fast_z pad) &&
  tc_constant_is root (tqa_limit a) Index (tc_fast_z (pad+step*(extent-1))) &&
  tc_constant_is root (tqa_extent a) Index (tc_fast_z (step*extent)) &&
  tc_constant_is root (tqa_step a) Index (tc_fast_z step) &&
  match tg_root_index root (tqa_shift a) with
  | Some shift=>(0<=?shift)%Z && (shift<?tc_fast_z (step*extent))%Z &&
    ((tc_fast_z pad+shift) mod tc_fast_z (step*extent)=?0)%Z
  | None=>false end.
(** A unit axis: everything one, padding 0. *)
Definition tq_unit_axisb extent kernel step dilation pad out :=
  Nat.eqb extent 1 && Nat.eqb kernel 1 && Nat.eqb step 1 && Nat.eqb dilation 1 && Nat.eqb pad 0 && Nat.eqb out 1.
Definition tq_used_axes syntax ids := map (fun '(a,_,_)=>a) (tq_axes syntax ids).
Definition tq_window_results syntax ids :=
  (match tqi_dims ids with
   | 2=>[tqi_kw ids;tqi_kh ids;tqi_ow ids;tqi_oh ids;tqi_offh ids]
   | 3=>[tqi_kw ids;tqi_krest ids;tqi_kh ids;tqi_kd ids;tqi_ow ids;tqi_orest ids;tqi_oh ids;tqi_od ids;
         tqi_offd ids;tqi_offh ids;tqi_partial ids]
   | _=>[] end)++
  flat_map tq_axis_results (tq_used_axes syntax ids)++tqi_ands ids++
  [tqi_product ids;tqi_wrow ids;tqi_tnext ids;tqi_fprod ids;tqi_flip ids;tqi_wlocal ids].
Definition tq_window_constants syntax ids :=
  (match tqi_dims ids with
   | 2=>[tqi_kernel_w ids;tqi_out_w ids;tqi_stride_h ids]
   | 3=>[tqi_kernel_w ids;tqi_kernel_h ids;tqi_out_w ids;tqi_out_h ids;tqi_stride_h ids;tqi_stride_d ids]
   | _=>[] end)++
  flat_map tq_axis_constants (tq_used_axes syntax ids)++[tqi_wstride ids;tqi_last_tap ids].
(** The window constants the shape fixes. *)
Definition tq_window_constantsb syntax ids s :=
  let root:=wf_root syntax in
  Nat.eqb (List.length (tqi_ands ids)) (2*tqi_dims ids-1) &&
  match tqi_dims ids with
  | 1=>tq_unit_axisb (tq_depth s) (tq_kernel_d s) (tq_step_d s) (tq_dilation_d s) (tq_pad_d s) (tq_out_d s) &&
       tq_unit_axisb (tq_height s) (tq_kernel_h s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s) (tq_out_h s) &&
       tq_axis_checkb root (tqi_axis_w ids) (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) &&
       Nat.eqb (tid_col (tqi_base ids)) (tqa_column (tqi_axis_w ids))
  | 2=>tc_constant_is root (tqi_kernel_w ids) Index (tc_fast_z (tq_kernel_w s)) &&
       tc_constant_is root (tqi_out_w ids) Index (tc_fast_z (tq_out_w s)) &&
       tc_constant_is root (tqi_stride_h ids) Index (tc_fast_z (tq_width s)) &&
       tq_unit_axisb (tq_depth s) (tq_kernel_d s) (tq_step_d s) (tq_dilation_d s) (tq_pad_d s) (tq_out_d s) &&
       tq_axis_checkb root (tqi_axis_h ids) (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s) &&
       tq_axis_checkb root (tqi_axis_w ids) (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s)
  | 3=>tc_constant_is root (tqi_kernel_w ids) Index (tc_fast_z (tq_kernel_w s)) &&
       tc_constant_is root (tqi_kernel_h ids) Index (tc_fast_z (tq_kernel_h s)) &&
       tc_constant_is root (tqi_out_w ids) Index (tc_fast_z (tq_out_w s)) &&
       tc_constant_is root (tqi_out_h ids) Index (tc_fast_z (tq_out_h s)) &&
       tc_constant_is root (tqi_stride_h ids) Index (tc_fast_z (tq_width s)) &&
       tc_constant_is root (tqi_stride_d ids) Index (tc_fast_z (tq_height s*tq_width s)) &&
       tq_axis_checkb root (tqi_axis_d ids) (tq_depth s) (tq_step_d s) (tq_dilation_d s) (tq_pad_d s) &&
       tq_axis_checkb root (tqi_axis_h ids) (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s) &&
       tq_axis_checkb root (tqi_axis_w ids) (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s)
  | _=>false end.

Definition tq_source_checkb syntax ids s :=
  let root:=wf_root syntax in let base:=tqi_base ids in
  (Nat.eqb (tqi_dims ids) 1 || Nat.eqb (tqi_dims ids) 2 || Nat.eqb (tqi_dims ids) 3) &&
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (tq_body_template syntax ids) &&
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (tc_row_template syntax (tq_row_base ids)) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax)) (tq_tail_template syntax ids) &&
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
  tq_window_constantsb syntax ids s &&
  tc_constant_is root (tqi_wstride ids) Index (tc_fast_z (tq_out_channels s*tq_taps s)) &&
  tc_constant_is root (tqi_last_tap ids) Index (tc_fast_z (tq_taps s-1)) &&
  tc_constant_is root (tid_mag base) (Integer W32) 2147483647 &&
  tc_constant_is root (tid_inf base) (Integer W32) 2139095040 &&
  tc_constant_is root (tid_half base) (Integer W32) 4096 &&
  tc_constant_is root (tid_keep base) (Integer W32) 4294959104 &&
  tc_constant_is root (tid_nan base) (Integer W32) 2143289344 &&
  tc_distinctb (tc_root_ids base++tq_window_constants syntax ids++tc_row_results base++
    (if Nat.eqb (tqi_dims ids) 1 then filter (fun id=>negb (Nat.eqb id (tid_col base))) (tc_body_results base)
     else tc_body_results base)++
    tq_window_results syntax ids++
    [tid_outidx base;tid_input base;tid_weight base;wf_view syntax;wf_row syntax;
     wf_column syntax;wf_induction syntax;nth 0 (wf_arguments syntax) 0;nth 0 (wf_results syntax) 0;wf_rows syntax;wf_zero syntax;
     wf_one syntax]) &&
  tq_shape_validb s && tc_root_constantsb root.
