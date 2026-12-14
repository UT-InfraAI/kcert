(** Check the ordered serial suffix of a strided GEMM reduction. The
    first stage sums each row's partials and computes its source scalar
    result. The second adds that result to an original caller view. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingValue FloatingOps.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldValues.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.ordered_gemm Require Import StridedReductionLeaf OrderedRowReduction.
Import ListNotations.
Open Scope nat_scope.

Record osr_final := {
  osr_syntax:warp_fold_syntax;
  osr_partials:nat;
  osr_tile_rows:nat;
  osr_sum:nat;
  osr_epilogue:list structured_instruction
}.

Definition osr_scalar_instructionb instruction :=
  match instruction with
  | FloatingInstruction _ (FloatHardwareUnary _) _
  | FloatingInstruction _ (FloatHardwareBinary _) _=>false
  | FloatingInstruction _ _ _=>true
  | _=>false end.

Definition osr_epilogueb syntax result instructions :=
  (Nat.eqb (wf_value syntax) result || tc_wf_inb (wf_value syntax) (ep_tail_results instructions)) &&
  forallb osr_scalar_instructionb instructions &&
  match ep_tail_scope (wf_root syntax) 0 0 []
    {|eps_floats:=[result];eps_conditions:=[];eps_indices:=[]|} instructions with
  | Some scope=>ep_floatb (wf_root syntax) scope (wf_value syntax)
  | None=>false end.

Definition osr_check_final leaves tile syntax :=
  let root:=wf_root syntax in
  match wf_row_prefix syntax,wf_column_prefix syntax,wf_body syntax,wf_tail syntax,
        wf_arguments syntax,wf_initial syntax,wf_results syntax,wf_types syntax,wf_yields syntax with
  | [base;out_base],[offset;row],[stride;address;LoadInstruction word input [at_index];sum],
    out::tail,[carry],[seed],[result],[FloatingType Binary32],[next]=>
    if (0<?tile) && (tile<=?128) && tc_root_constantsb root &&
       tc_constant_is root (wf_zero syntax) Index 0%Z &&
       tc_constant_is root (wf_one syntax) Index 1%Z &&
       tc_constant_is root (wf_columns syntax) Index (tc_fast_z tile) &&
       tc_constant_is root (wf_count syntax) Index (tc_fast_z leaves) &&
       tc_root_float_zero root seed &&
       sr_mul root base (wf_row syntax) (tile*leaves) &&
       sr_mul root out_base (wf_row syntax) tile &&
       sr_mul root offset (wf_column syntax) leaves &&
       sr_add row (tc_result base) (tc_result offset) &&
       sr_mul root stride (wf_induction syntax) 1 &&
       sr_add address (tc_result row) (tc_result stride) &&
       Nat.eqb (tc_result address) at_index && orr_add sum carry word &&
       Nat.eqb next (tc_result sum) &&
       sr_add out (tc_result out_base) (wf_column syntax) &&
       Nat.eqb (wf_index syntax) (tc_result out) &&
       negb (Nat.eqb input (wf_view syntax)) && osr_epilogueb syntax result tail
    then Some {|osr_syntax:=syntax;osr_partials:=input;osr_tile_rows:=tile;osr_sum:=result;osr_epilogue:=tail|}
    else None
  | _,_,_,_,_,_,_,_,_=>None end.

Definition osr_decode_final leaves body :=
  match wf_describe body with
  | Some syntax=>match wf_root_index_value (wf_root syntax) (wf_columns syntax) with
    | Some columns=>osr_check_final leaves (Z.to_nat columns) syntax
    | None=>None end
  | None=>None end.

Record osr_residual := {
  osr_residual_loop:store_loop;
  osr_original_input:nat;
  osr_row_result:nat
}.

Definition osr_index_div root width op index :=
  match op with
  | ScalarInstruction result _ [_;divisor] =>
    tc_constant_is root divisor Index (tc_fast_z width) &&
    tc_instructions_equalb [tc_erase op] [ScalarInstruction result (tc_index_op DivU) [index;divisor]]
  | _=>false end.

Definition osr_residual_views width loop :=
  let root:=sl_prefix loop in let index:=sl_induction loop in
  match sl_body loop with
  | [LoadInstruction word input [offset];divide;LoadInstruction row_value row_view [row_index];add]=>
    if tc_root_constantsb root &&
       tc_constant_is root (sl_lower loop) Index 0%Z &&
       tc_constant_is root (sl_step loop) Index 1%Z &&
       Nat.eqb offset index && osr_index_div root width divide index &&
       Nat.eqb row_index (tc_result divide) && orr_add add word row_value &&
       Nat.eqb (sl_value loop) (tc_result add) &&
       negb (Nat.eqb input row_view) &&
       negb (Nat.eqb input (sl_view loop)) && negb (Nat.eqb row_view (sl_view loop)) then
      Some (input,row_view)
    else None
  | _=>None end.

Definition osr_decode_residual_loop width loop :=
  option_map (fun '(input,activation)=>
    {|osr_residual_loop:=loop;osr_original_input:=input;osr_row_result:=activation|})
    (osr_residual_views width loop).

Definition osr_decode_residual width body :=
  match describe_store_loop body with
  | Some loop=>osr_decode_residual_loop width loop
  | None=>None end.

Lemma osr_final_reads_the_original_row : forall tile leaves outer column step,
  outer*(tile*leaves)+column*leaves+step=(outer*tile+column)*leaves+step.
Proof. intros;nia. Qed.

Lemma osr_residual_reads_the_same_row : forall width row column,
  0<width -> column<width ->
  (row*width+column)/width=row.
Proof.
  intros. rewrite Nat.div_add_l by lia. rewrite Nat.div_small by assumption. lia.
Qed.

Lemma osr_serial_sum_uses_one_add_per_leaf : forall words count carry,
  fold_left (fun value column=>warp_fold_add value (words column)) (seq 0 (S count)) carry=
  warp_fold_add (fold_left (fun value column=>warp_fold_add value (words column)) (seq 0 count) carry)
    (words count).
Proof.
  intros. replace (S count) with (count+1) by lia.
  rewrite seq_app, fold_left_app. reflexivity.
Qed.

Lemma osr_residual_decode_checked : forall width body residual,
  osr_decode_residual width body=Some residual ->
  describe_store_loop body=Some (osr_residual_loop residual) /\
  osr_decode_residual_loop width (osr_residual_loop residual)=Some residual.
Proof.
  intros width body residual Check. unfold osr_decode_residual in Check.
  destruct (describe_store_loop body) as [loop|];[|discriminate].
  assert (Same:osr_residual_loop residual=loop).
  { unfold osr_decode_residual_loop in Check.
    destruct (osr_residual_views width loop) as [[input activation]|];[|discriminate].
    now injection Check as <-.
  }
  now rewrite Same.
Qed.
