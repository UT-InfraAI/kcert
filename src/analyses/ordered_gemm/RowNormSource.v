(** Source identification for the first pass of an ordered row normalization.
    A packet visits the matrix word and the same column of the FP32 bias. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR FloatingValue FloatingCompute FloatingOps.
From Kcert.Analyses.ordered_gemm Require Import StridedReductionLeaf.
Import ListNotations.
Local Open Scope nat_scope.

Definition rn_bias_view (leaf:sr_leaf) :=
  match sr_column leaf with
  | Some col=>match sr_instructions leaf with
    | [load;add]=>match load with
      | LoadInstruction loaded bias [address]=>match add with
        | FloatingInstruction result (FloatBinary Binary32 NearestEven ComputeAdd) [word;other]=>
          if Nat.eqb col address && Nat.eqb (sr_dot leaf) word && Nat.eqb loaded other &&
             Nat.eqb (sr_value leaf) result && negb (Nat.eqb col word) && negb (Nat.eqb loaded word)
          then Some bias else None
        | _=>None end
      | _=>None end
    | _=>None end
  | None=>None end.

Definition rn_mean_source width workers steps body :=
  match sr_decode width workers (seq 0 steps) body with
  | Some leaf=>option_map (fun bias=>(leaf,bias)) (rn_bias_view leaf)
  | None=>None end.

Lemma rn_bias_view_sound : forall leaf bias,
  rn_bias_view leaf=Some bias ->
  exists col loaded,
    sr_column leaf=Some col /\ col<>sr_dot leaf /\ loaded<>sr_dot leaf /\
    sr_instructions leaf=[LoadInstruction loaded bias [col];
      FloatingInstruction (sr_value leaf) (FloatBinary Binary32 NearestEven ComputeAdd) [sr_dot leaf;loaded]].
Proof.
  intros leaf bias Selected. unfold rn_bias_view in Selected.
  destruct (sr_column leaf) as [col|] eqn:Column;[|discriminate].
  destruct (sr_instructions leaf) as [|load [|add [|extra body]]] eqn:Instructions;try discriminate.
  destruct load as [ | loaded actual [|address [|extra addresses]] |  |  |  |  |  |  |  |  |  | ];cbn in Selected;try discriminate.
  destruct add as [ |  |  |  |  |  |  |  |  |  | result op operands | ];cbn in Selected;try discriminate.
  destruct op as [ | format rounding arithmetic |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ];cbn in Selected;try discriminate.
  destruct format,rounding,arithmetic;cbn in Selected;try discriminate.
  destruct operands as [|word [|other [|extra rest]]];cbn in Selected;try discriminate.
  repeat match type of Selected with context[if ?gate then _ else _]=>
    destruct gate eqn:Checked;[|discriminate] end.
  injection Selected as <-. repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[[Address Dot] Loaded] Result] Separate] Fresh].
  apply Nat.eqb_eq in Address,Dot,Loaded,Result.
  apply negb_true_iff,Nat.eqb_neq in Separate,Fresh.
  subst address word other result. exists col,loaded. now repeat split.
Qed.

Theorem rn_mean_source_bound : forall width workers steps body leaf bias,
  rn_mean_source width workers steps body=Some (leaf,bias) ->
  sr_decode width workers (seq 0 steps) body=Some leaf /\ rn_bias_view leaf=Some bias.
Proof.
  intros width workers steps body leaf bias Check. unfold rn_mean_source in Check.
  destruct (sr_decode width workers (seq 0 steps) body) as [selected|] eqn:Decode;[|discriminate].
  destruct (rn_bias_view selected) as [given|] eqn:Bias;[|discriminate].
  injection Check as <- <-. now split.
Qed.

From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes FloatingUnary.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogueWord.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits RuntimeBinding.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.reduction Require Import OrderedFp32.
From Kcert.Analyses.warpfold Require Import WarpFoldValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileValue RowNormRetention.
Local Open Scope nat_scope.

Lemma rn_mean_bias_word : forall hw leaf bias load column raw bias_word,
  rn_bias_view leaf=Some bias -> (0<=Z.of_nat column<scalar_half Index64 Index)%Z ->
  load bias column=Some bias_word ->
  floating_raw_valid Binary32 raw -> floating_raw_valid Binary32 bias_word ->
  sr_scalar_word hw leaf load column raw=policy_add raw bias_word.
Proof.
  intros hw leaf bias load column raw bias_word Bound Column Load RawValid BiasValid.
  destruct (rn_bias_view_sound _ _ Bound) as [col [loaded [View [ColumnFresh [WordFresh Code]]]]].
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd raw bias_word RawValid BiasValid)
    as [result Add].
  unfold sr_scalar_word. rewrite View,Code. cbn [ep_run ep_step].
  unfold ep_update at 1. rewrite (proj2 (Nat.eqb_neq _ _) ColumnFresh).
  unfold ep_update at 1. rewrite Nat.eqb_refl. unfold ep_index_binding.
  rewrite tc_index_value by exact Column. rewrite Nat2Z.id,Load.
  cbn [lookup_bindings].
  unfold ep_update at 1. rewrite (proj2 (Nat.eqb_neq (sr_dot leaf) loaded) ltac:(congruence)).
  unfold ep_update at 1. rewrite Nat.eqb_refl.
  unfold ep_update at 1. rewrite Nat.eqb_refl.
  cbn [bind_execution ep_eval floating_operation_hardware eval_floating_payload ep_word_binding floating_raw_outcome].
  rewrite Add. cbn [floating_raw_outcome ep_run]. unfold ep_update at 1. rewrite Nat.eqb_refl.
  unfold policy_add,policy_binary. now rewrite Add.
Qed.

Lemma rn_fold_add_word : forall x y,
  floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y -> warp_fold_add x y=policy_add x y.
Proof.
  intros x y X Y. unfold warp_fold_add,warp_fold_decode.
  rewrite (proj2 (Z.leb_le _ _) (proj1 X)),(proj2 (Z.leb_le _ _) (proj1 Y)).
  change (warp_fold_encode (match eval_floating Index64
    (FloatBinary Binary32 NearestEven ComputeAdd)
    [FloatingBinding (FloatBits Binary32 x);FloatingBinding (FloatBits Binary32 y)] with
    | Returned value=>value | _=>FloatingBinding (FloatPoison Binary32) end)=policy_add x y).
  rewrite ordered_fp32_add_actual_operation by assumption. reflexivity.
Qed.

Theorem rn_source_mean_partial : forall hw width workers steps body leaf bias_view bias load matrix row worker,
  rn_mean_source width workers steps body=Some (leaf,bias_view) -> worker<workers ->
  (Z.of_nat width<=scalar_half Index64 Index)%Z ->
  (forall column,load bias_view column=Some (bias column)) ->
  (forall i,floating_raw_valid Binary32 (matrix i)) -> (forall i,floating_raw_valid Binary32 (bias i)) ->
  sr_source_fold hw leaf load matrix width workers row worker steps=
  rn_ordered_add (rn_worker_words workers steps (fun column=>policy_add (matrix (row*width+column)) (bias column)) worker).
Proof.
  intros hw width workers steps body leaf bias_view bias load matrix row worker Source Worker Width Load Matrix Bias.
  destruct (rn_mean_source_bound _ _ _ _ _ _ Source) as [Decoded BiasView].
  destruct (sr_decoded_source _ _ _ _ _ Decoded) as [Proposal _].
  pose proof (sr_schedule_preserves_source_fold hw leaf load matrix width workers row worker (seq 0 steps)
    Proposal Worker) as Scheduled.
  rewrite length_seq in Scheduled. rewrite <- Scheduled.
  unfold sr_schedule_fold,rn_ordered_add,rn_worker_words,rn_worker_columns.
  rewrite map_map,gt_fold_map.
  assert (Equivalence:forall order acc,Forall (fun k=>k<steps) order -> floating_raw_valid Binary32 acc ->
    fold_left (fun carry k=>warp_fold_add carry
      (sr_scalar_word hw leaf load (worker+k*workers) (matrix (row*width+(worker+k*workers))))) order acc=
    fold_left (fun carry k=>policy_add carry (policy_add (matrix (row*width+(rn_column workers worker k)))
      (bias (rn_column workers worker k)))) order acc).
  { intros order;induction order as [|k rest IH];intros acc Trips Valid;[reflexivity|].
    pose proof (Forall_inv Trips) as Trip. pose proof (Forall_inv_tail Trips) as Remaining.
    assert (OrderIndex:k<List.length (seq 0 steps)) by now rewrite length_seq.
    pose proof (proj1 (sr_leaf_column _ _ _ _ _ Proposal OrderIndex Worker)) as BelowWidth.
    assert (Column:(0<=Z.of_nat (worker+k*workers)<scalar_half Index64 Index)%Z) by lia.
    cbn [fold_left]. rewrite (rn_mean_bias_word _ _ _ _ _ _ _ BiasView Column (Load _) (Matrix _) (Bias _)).
    unfold rn_column. replace (k*workers+worker) with (worker+k*workers) by lia.
    rewrite rn_fold_add_word by (try exact Valid;apply ordered_fp32_add_valid).
    apply IH;[exact Remaining|apply ordered_fp32_add_valid]. }
  apply Equivalence.
  - apply Forall_forall. intros k Member. apply in_seq in Member. lia.
  - unfold floating_raw_valid. cbn. lia.
Qed.

Definition rn_index_literal root opcode instruction left right :=
  match instruction with
  | ScalarInstruction result _ [_;constant]=>
    tc_instructions_equalb [tc_erase instruction] [ScalarInstruction result (tc_index_op opcode) [left;constant]] &&
    tc_constant_is root constant Index (tc_fast_z right)
  | _=>false end.

Definition rn_float_binary opcode instruction left right :=
  tc_instructions_equalb [instruction]
    [FloatingInstruction (tc_result instruction) (FloatBinary Binary32 NearestEven opcode) [left;right]].

Definition rn_float_literal root opcode instruction left right :=
  match instruction with
  | FloatingInstruction _ _ [_;identity]=>rn_float_binary opcode instruction left identity &&
    match ep_root_literal root identity with Some raw=>Z.eqb raw right | None=>false end
  | _=>false end.

Definition rn_float_sqrt instruction input :=
  tc_instructions_equalb [instruction]
    [FloatingInstruction (tc_result instruction) (FloatUnary Binary32 NearestEven ComputeSqrt) [input]].

Definition rn_single_foldb (syntax:warp_fold_syntax) rows_width scratch_width workers steps :=
  let root:=wf_root syntax in
  match wf_row_prefix syntax,wf_column_prefix syntax,wf_arguments syntax,wf_initial syntax,wf_results syntax,wf_types syntax with
  | [base;outbase],[offset;first],[_],[seed],[_],[FloatingType Binary32]=>
    tc_root_constantsb root && tc_constant_is root (wf_zero syntax) Index 0%Z &&
    tc_constant_is root (wf_one syntax) Index 1%Z &&
    tc_constant_is root (wf_columns syntax) Index (tc_fast_z workers) &&
    tc_constant_is root (wf_count syntax) Index (tc_fast_z steps) && tc_root_float_zero root seed &&
    sr_mul root base (wf_row syntax) rows_width && sr_mul root outbase (wf_row syntax) scratch_width &&
    sr_add first (tc_result base) (tc_result offset)
  | _,_,_,_,_,_=>false end.

Record rn_variance_stage := {
  rn_variance_syntax:warp_fold_syntax;
  rn_variance_input:nat;
  rn_variance_bias:nat;
  rn_variance_mean:nat
}.

Definition rn_variance_at workers steps (syntax:warp_fold_syntax) :=
  let root:=wf_root syntax in
  let width:=workers*steps in
  match wf_row_prefix syntax,wf_column_prefix syntax,wf_arguments syntax,wf_results syntax,wf_yields syntax,
        wf_body syntax,wf_tail syntax with
  | [_;outbase],[offset;first],[carry],[total],[next],
    [stride;address;LoadInstruction input_word input [input_at];column;LoadInstruction bias_word bias [bias_at];
     combined;group;LoadInstruction mean_word mean [mean_at];difference;square;sum],[output]=>
    if rn_single_foldb syntax width workers workers steps &&
       sr_mul root offset (wf_column syntax) 1 && sr_mul root stride (wf_induction syntax) workers &&
       sr_add address (tc_result first) (tc_result stride) && Nat.eqb (tc_result address) input_at &&
       rn_index_literal root RemU column input_at width && Nat.eqb (tc_result column) bias_at &&
       rn_float_binary ComputeAdd combined input_word bias_word &&
       rn_index_literal root DivU group input_at width && Nat.eqb (tc_result group) mean_at &&
       rn_float_binary ComputeSubtract difference (tc_result combined) mean_word &&
       rn_float_binary ComputeMultiply square (tc_result difference) (tc_result difference) &&
       rn_float_binary ComputeAdd sum carry (tc_result square) && Nat.eqb (tc_result sum) next &&
       sr_add output (tc_result outbase) (wf_column syntax) && Nat.eqb (tc_result output) (wf_index syntax) &&
       Nat.eqb (wf_value syntax) total
    then Some {|rn_variance_syntax:=syntax;rn_variance_input:=input;rn_variance_bias:=bias;rn_variance_mean:=mean|}
    else None
  | _,_,_,_,_,_,_=>None end.

Definition rn_variance_source workers steps body :=
  match wf_describe body with Some syntax=>rn_variance_at workers steps syntax | None=>None end.

Inductive rn_final_statistic := RNMean | RNDenominator.
Record rn_final_stage := {
  rn_final_syntax:warp_fold_syntax;
  rn_final_input:nat
}.

Definition rn_final_calculation statistic root count epsilon total output body :=
  match statistic,body with
  | RNMean,[divide]=>
    rn_float_literal root ComputeDivide divide total count && Nat.eqb (tc_result divide) output
  | RNDenominator,[divide;shift;sqrt]=>
    rn_float_literal root ComputeDivide divide total count &&
    rn_float_literal root ComputeAdd shift (tc_result divide) epsilon &&
    rn_float_sqrt sqrt (tc_result shift) && Nat.eqb (tc_result sqrt) output
  | _,_=>false end.

Definition rn_final_at statistic workers tile count epsilon (syntax:warp_fold_syntax) :=
  let root:=wf_root syntax in
  match wf_row_prefix syntax,wf_column_prefix syntax,wf_arguments syntax,wf_results syntax,wf_yields syntax,
        wf_body syntax,wf_tail syntax with
  | [_;outbase],[offset;first],[carry],[total],[next],
    [stride;address;LoadInstruction word input [input_at];sum],output::tail=>
    if rn_single_foldb syntax (tile*workers) tile tile workers &&
       sr_mul root offset (wf_column syntax) workers && sr_mul root stride (wf_induction syntax) 1 &&
       sr_add address (tc_result first) (tc_result stride) && Nat.eqb (tc_result address) input_at &&
       rn_float_binary ComputeAdd sum carry word && Nat.eqb (tc_result sum) next &&
       sr_add output (tc_result outbase) (wf_column syntax) && Nat.eqb (tc_result output) (wf_index syntax) &&
       rn_final_calculation statistic root count epsilon total (wf_value syntax) tail
    then Some {|rn_final_syntax:=syntax;rn_final_input:=input|} else None
  | _,_,_,_,_,_,_=>None end.

Definition rn_final_source statistic workers tile count epsilon body :=
  match wf_describe body with Some syntax=>rn_final_at statistic workers tile count epsilon syntax | None=>None end.

From Kcert.Analyses.samefusion Require Import SameIndexForm.

Record rn_output_stage := {
  rn_output_loop:store_loop;
  rn_output_matrix:nat;
  rn_output_bias:nat;
  rn_output_mean:nat;
  rn_output_denom:nat;
  rn_output_residual:nat
}.

Definition rn_output_at width (loop:store_loop) :=
  let root:=sl_prefix loop in let index:=sl_induction loop in
  match sl_body loop with
  | [LoadInstruction word matrix [matrix_at];column;LoadInstruction bias_word bias [bias_at];combined;
     group;LoadInstruction mean_word mean [mean_at];centered;LoadInstruction denom_word denom [denom_at];normalized;
     LoadInstruction side residual [side_at];sum;product]=>
    if tc_root_constantsb root && tc_constant_is root (sl_lower loop) Index 0%Z &&
       tc_constant_is root (sl_step loop) Index 1%Z &&
       Nat.eqb matrix_at index && rn_index_literal root RemU column index width && Nat.eqb bias_at (tc_result column) &&
       rn_float_binary ComputeAdd combined word bias_word &&
       rn_index_literal root DivU group index width && Nat.eqb mean_at (tc_result group) && Nat.eqb denom_at mean_at &&
       rn_float_binary ComputeSubtract centered (tc_result combined) mean_word &&
       rn_float_binary ComputeDivide normalized (tc_result centered) denom_word && Nat.eqb side_at index &&
       rn_float_binary ComputeAdd sum (tc_result normalized) side &&
       rn_float_binary ComputeMultiply product (tc_result sum) side && Nat.eqb (sl_value loop) (tc_result product)
    then Some {|rn_output_loop:=loop;rn_output_matrix:=matrix;rn_output_bias:=bias;
      rn_output_mean:=mean;rn_output_denom:=denom;rn_output_residual:=residual|} else None
  | _=>None end.

Definition rn_output_source width body :=
  match describe_store_loop body with Some loop=>rn_output_at width loop | None=>None end.
