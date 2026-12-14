(** Strict FP32 word semantics for register-resident row LayerNorm.
    The first tree is a sum, followed by division by the width; the second
    tree sums centered squares, followed by division, epsilon, strict sqrt
    and strict reciprocal. No associativity, hardware rsqrt property or
    exact-real normalization identity is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingCompute FloatingUnary FloatingOps RuntimeBinding.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding OrderedWarpRow.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldLaunch.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowExecution WarpRowLaunch WarpRowTail WarpRowKernel.
Import ListNotations.
Open Scope Z_scope.

Definition rln_divide_operation := FloatBinary Binary32 NearestEven ComputeDivide.
Definition rln_sqrt_operation := FloatUnary Binary32 NearestEven ComputeSqrt.
Definition rln_binary_word operation a b :=
 warp_fold_encode(wr_eval operation[warp_fold_decode a;warp_fold_decode b]).
Definition rln_subtract_word := rln_binary_word wr_subtract_operation.
Definition rln_multiply_word := rln_binary_word wr_multiply_operation.
Definition rln_divide_word := rln_binary_word rln_divide_operation.
Definition rln_sqrt_word a := warp_fold_encode(wr_eval rln_sqrt_operation[warp_fold_decode a]).
Definition rln_one_word : Z := 1065353216.
Definition rln_square_word a := rln_multiply_word a a.
Definition rln_centered_square mean word := rln_square_word(rln_subtract_word word mean).
Definition rln_inverse variance epsilon :=
 rln_divide_word rln_one_word(rln_sqrt_word(wr_add_word variance epsilon)).
Definition rln_affine word mean inverse gamma beta :=
 wr_add_word(rln_multiply_word(rln_multiply_word(rln_subtract_word word mean)inverse)gamma)beta.

Lemma rln_eval_roundtrip : forall operation args,
 floating_operation_result operation=FloatingType Binary32 ->
 warp_fold_decode(warp_fold_encode(wr_eval operation args))=wr_eval operation args.
Proof.
 intros operation args Result;unfold wr_eval.
 destruct(eval_floating Index64 operation args)as[value| | | |]eqn:Eval;try reflexivity.
 eapply wr_f32_round;[exact Result|exact Eval].
Qed.

(** Shape checking is separate from arithmetic: epsilon and every input word
    remain explicit parameters, including poison and nonfinite values. *)
Definition rln_shape_checkb levels count columns :=
 Nat.leb levels 5 && Nat.ltb 0 count && Nat.leb count 64 &&
 Nat.eqb columns(warp_row_width levels*count) && Nat.ltb columns 2147483648.
Definition rln_shape_facts levels count columns : Prop :=
 (levels<=5)%nat /\ (0<count<=64)%nat /\
 columns=(warp_row_width levels*count)%nat /\ (columns<2147483648)%nat.
Theorem rln_shape_checkb_sound : forall levels count columns,
 rln_shape_checkb levels count columns=true -> rln_shape_facts levels count columns.
Proof.
 intros levels count columns Checked;unfold rln_shape_checkb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[Levels Positive]Count]Columns]Range].
 apply Nat.leb_le in Levels,Count;apply Nat.ltb_lt in Positive,Range;apply Nat.eqb_eq in Columns.
 unfold rln_shape_facts;auto.
Qed.
Theorem rln_shape_columns_whole : forall levels count columns,
 rln_shape_facts levels count columns -> (columns mod warp_row_width levels=0)%nat.
Proof.
 intros levels count columns[_[_[-> _]]].
 rewrite Nat.mul_comm,Nat.mod_mul;[reflexivity|apply Nat.pow_nonzero;lia].
Qed.

Section Words.
Variable levels count columns:nat.
Variable width_word epsilon:Z.
Variable input:nat->nat->Z.
Variable gamma beta:nat->Z.
Notation lanes := (warp_row_width levels).

Definition rln_column lane index := (index*lanes+lane)%nat.
Definition rln_lane_sum row lane :=
 fold_left(fun carry index=>wr_add_word carry(input row(rln_column lane index)))(seq 0 count)0.
Definition rln_sum row := warp_row_root levels wr_add_word(rln_lane_sum row).
Definition rln_mean row := rln_divide_word(rln_sum row)width_word.
Definition rln_lane_squares row mean lane :=
 fold_left(fun carry index=>wr_add_word carry(rln_centered_square mean(input row(rln_column lane index))))
  (seq 0 count)0.
Definition rln_squares row := warp_row_root levels wr_add_word(rln_lane_squares row(rln_mean row)).
Definition rln_variance row := rln_divide_word(rln_squares row)width_word.
Definition rln_row_inverse row := rln_inverse(rln_variance row)epsilon.
Definition rln_row_words row :=
 [rln_sum row;rln_squares row;rln_mean row;rln_variance row;rln_row_inverse row].
Definition rln_output_word row column :=
 rln_affine(input row column)(rln_mean row)(rln_row_inverse row)(gamma column)(beta column).

Definition rln_finish roots :=
 let mean:=rln_divide_word(nth 0 roots 0)width_word in
 let variance:=rln_divide_word(nth 1 roots 0)width_word in
 roots++[mean;variance;rln_inverse variance epsilon].
Definition rln_machine : warp_row_kernel := {|
 warp_row_levels:=levels;warp_row_families:=2;
 warp_row_operation:=fun _=>wr_add_word;
 warp_row_indices:=seq 0 count;warp_row_initial:=[0];
 warp_row_update:=fun row lane index words=>[wr_add_word(nth 0 words 0)(input row(rln_column lane index))];
 warp_row_seed:=fun row family lane carried roots=>
  if Nat.eqb family 0 then nth 0 carried 0
  else rln_lane_squares row(rln_divide_word(nth 0 roots 0)width_word)lane;
 warp_row_finish:=fun _=>rln_finish|}.

Lemma rln_single_word_sum : forall row lane indices seed,
 nth 0(fold_left(fun words index=>[wr_add_word(nth 0 words 0)(input row(rln_column lane index))])
  indices[seed])0=
 fold_left(fun carry index=>wr_add_word carry(input row(rln_column lane index)))indices seed.
Proof.
 intros row lane indices;induction indices as[|index rest IH];intros seed;cbn;[reflexivity|apply IH].
Qed.
Lemma rln_machine_partial : forall row lane,
 nth 0(warp_row_partial rln_machine row lane)0=rln_lane_sum row lane.
Proof. intros;unfold warp_row_partial,rln_lane_sum;cbn[rln_machine];apply rln_single_word_sum. Qed.
Theorem rln_machine_roots : forall row,
 warp_row_expected_roots rln_machine row 2=[rln_sum row;rln_squares row].
Proof.
 intros row;cbn[warp_row_expected_roots].
 unfold warp_row_leaves;cbn[warp_row_seed rln_machine warp_row_operation warp_row_levels Nat.eqb].
 assert(First:warp_row_root levels wr_add_word(fun lane=>nth 0(warp_row_partial rln_machine row lane)0)=rln_sum row).
 { unfold rln_sum,warp_row_root;apply wr_node_value_ext;intros lane;apply rln_machine_partial. }
 rewrite First;reflexivity.
Qed.
Theorem rln_machine_words : forall row,
 warp_row_source_words rln_machine row=rln_row_words row.
Proof.
 intros row;unfold warp_row_source_words;cbn[warp_row_families rln_machine].
 rewrite rln_machine_roots;reflexivity.
Qed.
Theorem rln_machine_ok : (levels<=5)%nat -> warp_row_kernel_ok rln_machine=true.
Proof.
 intros Levels;unfold warp_row_kernel_ok;cbn[rln_machine].
 apply Bool.andb_true_iff;split;[apply Nat.leb_le;exact Levels|reflexivity].
Qed.

(** The word retained by an owning lane is literally the word the source
    element loads. This does not depend on floating-point algebra. *)
Theorem rln_register_word : forall row lane index,
 input row(rln_column lane index)=input row(index*lanes+lane)%nat.
Proof. reflexivity. Qed.
Theorem rln_register_affine : forall row lane index,
 rln_affine(input row(rln_column lane index))(rln_mean row)(rln_row_inverse row)
  (gamma(rln_column lane index))(beta(rln_column lane index))=
 rln_output_word row(rln_column lane index).
Proof. reflexivity. Qed.

Variable order:byte_order.
Definition rln_payload output words := encode_integer order Store32
 (rln_affine(input(output/columns)%nat(output mod columns)%nat)(nth 2 words 0)(nth 4 words 0)
   (gamma(output mod columns)%nat)(beta(output mod columns)%nat)).
Definition rln_reference output := encode_integer order Store32
 (rln_output_word(output/columns)%nat(output mod columns)%nat).
Theorem rln_source_payload : forall output,
 warp_row_source_payload rln_machine columns rln_payload output=rln_reference output.
Proof. intros;unfold warp_row_source_payload;rewrite rln_machine_words;reflexivity. Qed.
Theorem rln_reference_length : forall output,List.length(rln_reference output)=4%nat.
Proof. intros;unfold rln_reference;apply encode_integer_length. Qed.
End Words.
