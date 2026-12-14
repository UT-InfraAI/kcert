(** * Native machine for the exact ordered FP32 implicit-GEMM convolution (#434).

    The reference scalar IR is unchanged. This optional native machine models
    the CUDA-core kernel printed by emit/OrderedTileConvPrinter.v for the
    strict FP32 2D/3D convolution source (unit stride and dilation, no
    padding, no bias; the #423 generator with [rounded=False]):

      for r < rows { b = r / OC; oc = r mod OC;
        for p < OD*OH*OW { acc = +0;
          for k < TERMS { acc = fma(w[oc*TERMS + k], x[input(b, p, k)], acc) };
          y[r*OP + p] = acc } }

    with [TERMS = IC*KD*KH*KW] in the source term order
    [k = ((ic*KD + kd)*KH + kh)*KW + kw] and [input(b, p, k)] the input word of
    output position [p] (row-major over the output dims) and term [k].

    It is the ordered tiled GEMM machine of spec/machine/OrderedTileGemm.v
    (#252) for [rows x OP] outputs and [K = TERMS], instantiated over two
    operands:
    - A is the caller's weight, read as a batched A with zero batch stride:
      row [r] reads [w[(r mod OC)*TERMS + k]];
    - B is the implicit im2col operand [oc_im2col]: the B word of row [r],
      term [k] and column [p] is the caller's input word [x[input(r/OC, p, k)]].
    Every staged B word of a tile is therefore one input word of the tile's
    batch, fetched by the printed kernel at its input address; the tile
    geometry, the K windows, the register chain and the publication action
    are those of the GEMM machine. No device premise is involved: every step
    is the source's own FP32 FMA. The correspondence between the printed
    kernel and this machine is part of the external printer and backend
    boundary (docs/SOURCE_REFINEMENT_MODEL.md). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.machine Require Import OrderedTileGemm.
Import ListNotations.
Open Scope nat_scope.

Record oc_shape := {
  oc_out_channels:nat;
  oc_in_channels:nat;
  oc_depth:nat; oc_height:nat; oc_width:nat;
  oc_kernel_d:nat; oc_kernel_h:nat; oc_kernel_w:nat
}.
Definition oc_out_d s := oc_depth s-oc_kernel_d s+1.
Definition oc_out_h s := oc_height s-oc_kernel_h s+1.
Definition oc_out_w s := oc_width s-oc_kernel_w s+1.
Definition oc_taps s := oc_kernel_d s*oc_kernel_h s*oc_kernel_w s.
Definition oc_terms s := oc_in_channels s*oc_taps s.
Definition oc_plane s := oc_depth s*oc_height s*oc_width s.
Definition oc_out_plane s := oc_out_d s*oc_out_h s*oc_out_w s.
(** Accepted shapes: positive channel counts and complete windows. *)
Definition oc_shape_validb s :=
  Nat.ltb 0 (oc_out_channels s) && Nat.ltb 0 (oc_in_channels s) &&
  Nat.ltb 0 (oc_kernel_d s) && Nat.leb (oc_kernel_d s) (oc_depth s) &&
  Nat.ltb 0 (oc_kernel_h s) && Nat.leb (oc_kernel_h s) (oc_height s) &&
  Nat.ltb 0 (oc_kernel_w s) && Nat.leb (oc_kernel_w s) (oc_width s).

(** Coordinates of a term [k] (source term order) and of an output position
    [p] (row-major over the output dims), and the input word both read. *)
Definition oc_term_channel s k := k/oc_taps s.
Definition oc_term_kw s k := (k mod oc_taps s) mod oc_kernel_w s.
Definition oc_term_kh s k := ((k mod oc_taps s)/oc_kernel_w s) mod oc_kernel_h s.
Definition oc_term_kd s k := ((k mod oc_taps s)/oc_kernel_w s)/oc_kernel_h s.
Definition oc_pos_w s p := p mod oc_out_w s.
Definition oc_pos_h s p := (p/oc_out_w s) mod oc_out_h s.
Definition oc_pos_d s p := (p/oc_out_w s)/oc_out_h s.
Definition oc_input_index s b p k :=
  (b*oc_in_channels s+oc_term_channel s k)*oc_plane s+
  ((oc_pos_d s p+oc_term_kd s k)*oc_height s+(oc_pos_h s p+oc_term_kh s k))*oc_width s+(oc_pos_w s p+oc_term_kw s k).
Definition oc_weight_index s oc k := oc*oc_terms s+k.

(** The declared chain of output [(r, p)]: [TERMS] FP32 FMAs from +0 in
    source order over the caller's weight words [W] and input words [X]. *)
Definition oc_chain s (W X:nat->Z) r p : Z :=
  fold_left (fun acc k=>gt_fma_word (W (oc_weight_index s (r mod oc_out_channels s) k))
    (X (oc_input_index s (r/oc_out_channels s) p k)) acc) (seq 0 (oc_terms s)) 0%Z.

(** ** The GEMM machine instance *)
Definition oc_span s := oc_terms s*oc_out_plane s.
Definition oc_layout s : gt_layout :=
  {|gt_a_transposed:=false;gt_b_transposed:=false;gt_b_pitch:=0;
    gt_batch_rows:=oc_out_channels s;gt_batch_stride:=oc_span s;
    gt_a_batched:=true;gt_a_batch_stride:=0;gt_batch_shift:=false|}.
Definition oc_gemm_shape s rows_cap : gt_shape :=
  {|gt_rows_cap:=rows_cap;gt_columns:=oc_out_plane s;gt_pitch:=oc_terms s;gt_arith:=GtFma;
    gt_operands:=oc_layout s;gt_mask:=GtMaskNone|}.
(** The implicit im2col operand: B word [b*SPAN + k*OP + p] is input word [input(b, p, k)]. *)
Definition oc_im2col s (X:nat->Z) (i:nat) : Z :=
  X (oc_input_index s (i/oc_span s) (i mod oc_out_plane s) ((i mod oc_span s)/oc_out_plane s)).

(** The machine of a launch: the GEMM machine over the weight and the implicit operand. *)
Definition oc_machine_step s t rows_cap W X rows :=
  gt_machine_step (oc_gemm_shape s rows_cap) t W (oc_im2col s X) rows (oc_terms s).
Definition oc_run s t rows_cap W X rows :=
  gt_run (oc_gemm_shape s rows_cap) t W (oc_im2col s X) rows (oc_terms s).
