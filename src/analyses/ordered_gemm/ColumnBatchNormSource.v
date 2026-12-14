(** Recognize the two ordered column statistics and their training-state
    publication from the decoded source. Column scaling and the post-affine
    activation are determined by the source operations. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR FloatingCompute FloatingOps
  FloatingUnary FloatingSoftware FloatingConversions.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import RowNormSource StridedReductionLeaf.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
Import ListNotations.
Local Open Scope nat_scope.

(** A source proposal is checked against every stage and its caller views. *)
Record cbn_shape := { cbn_rows:nat; cbn_columns:nat; cbn_leaf_rows:nat; cbn_finish_columns:nat }.
Definition cbn_shape_of rows columns :=
  let leaf:=Nat.min 32 (Nat.max 1 (rows/2)) in
  let finish:=Nat.min 256 columns in
  if (2<=?rows) && (rows<=?16777216) && (0<?columns) && (columns<?2147483648) && (rows*columns<?2147483648) &&
     Nat.eqb (rows mod leaf) 0 && Nat.eqb (columns mod finish) 0
  then Some {|cbn_rows:=rows;cbn_columns:=columns;cbn_leaf_rows:=leaf;cbn_finish_columns:=finish|}
  else None.
Definition cbn_chunks shape := cbn_rows shape/cbn_leaf_rows shape.
Definition cbn_final_chunks shape := cbn_columns shape/cbn_finish_columns shape.
Definition cbn_matrix_words shape := cbn_rows shape*cbn_columns shape.
Definition cbn_partial_words shape := cbn_chunks shape*cbn_columns shape.
Definition cbn_unsigned_word count := floating_compute_from_integer Binary32 NearestEven (tc_fast_z count).
Definition cbn_count_word shape := cbn_unsigned_word (cbn_rows shape).
Definition cbn_degrees_word shape := cbn_unsigned_word (cbn_rows shape-1).
Definition cbn_epsilon_word := 925353388%Z.
Definition cbn_keep_word := 1063675494%Z.
Definition cbn_take_word := 1036831949%Z.

Record cbn_prefix := {
  cbn_input_view : nat;
  cbn_bias_view : nat;
  cbn_scale_view : option nat;
  cbn_column_id : nat;
  cbn_value_id : nat
}.

Definition cbn_prefix_at root columns index body :=
  match body with
  | LoadInstruction value input [at_input]::rem::LoadInstruction offset bias [at_bias]::add::rest =>
    let column:=tc_result rem in let added:=tc_result add in
    if Nat.eqb index at_input && rn_index_literal root RemU rem index columns &&
       Nat.eqb column at_bias && rn_float_binary ComputeAdd add value offset then
      match rest with
      | LoadInstruction factor scale [at_scale]::mul::tail =>
        if Nat.eqb column at_scale && rn_float_binary ComputeMultiply mul added factor then
          Some ({|cbn_input_view:=input;cbn_bias_view:=bias;cbn_scale_view:=Some scale;
            cbn_column_id:=column;cbn_value_id:=tc_result mul|},tail)
        else Some ({|cbn_input_view:=input;cbn_bias_view:=bias;cbn_scale_view:=None;
            cbn_column_id:=column;cbn_value_id:=added|},rest)
      | _ => Some ({|cbn_input_view:=input;cbn_bias_view:=bias;cbn_scale_view:=None;
            cbn_column_id:=column;cbn_value_id:=added|},rest)
      end
    else None
  | _=>None end.

Definition cbn_center_at (prefix:cbn_prefix) centered body :=
  match centered,body with
  | false,[sum]=>Some (None,cbn_value_id prefix,sum)
  | true,[LoadInstruction word mean [column];delta;square;sum]=>
    if Nat.eqb (cbn_column_id prefix) column &&
       rn_float_binary ComputeSubtract delta (cbn_value_id prefix) word &&
       rn_float_binary ComputeMultiply square (tc_result delta) (tc_result delta)
    then Some (Some mean,tc_result square,sum) else None
  | _,_=>None end.

Record cbn_leaves := {
  cbn_leaf_source : warp_fold_syntax;
  cbn_leaf_prefix : cbn_prefix;
  cbn_leaf_mean : option nat
}.

Definition cbn_leaves_at columns leaf_rows centered (syntax:warp_fold_syntax) :=
  let root:=wf_root syntax in
  match wf_row_prefix syntax,wf_column_prefix syntax,wf_arguments syntax,wf_results syntax,
    wf_yields syntax,wf_body syntax,wf_tail syntax with
  | [_;outbase],[offset;first],[carry],[total],[next],stride::address::body,[output]=>
    let at_word:=tc_result address in
    if rn_single_foldb syntax (leaf_rows*columns) columns columns leaf_rows &&
       sr_mul root offset (wf_column syntax) 1 && sr_mul root stride (wf_induction syntax) columns &&
       sr_add address (tc_result first) (tc_result stride) &&
       sr_add output (tc_result outbase) (wf_column syntax) && Nat.eqb (tc_result output) (wf_index syntax) &&
       Nat.eqb (wf_value syntax) total
    then match cbn_prefix_at root columns at_word body with
      | Some (prefix,tail)=>
        match cbn_center_at prefix centered tail with
        | Some (mean,term,sum)=>
          if rn_float_binary ComputeAdd sum carry term && Nat.eqb (tc_result sum) next
          then Some {|cbn_leaf_source:=syntax;cbn_leaf_prefix:=prefix;cbn_leaf_mean:=mean|} else None
        | None=>None end
      | None=>None end
    else None
  | _,_,_,_,_,_,_=>None end.

Definition cbn_leaves_source columns leaf_rows centered body :=
  match wf_describe body with Some syntax=>cbn_leaves_at columns leaf_rows centered syntax | None=>None end.

(** The final leaves read consecutive chunk indices at the same column. *)
Definition cbn_finish_address syntax tile chunks columns :=
  let root:=wf_root syntax in
  match wf_row_prefix syntax,wf_column_prefix syntax,wf_arguments syntax,wf_results syntax,
    wf_yields syntax,wf_body syntax with
  | [_;outbase],[offset;first],[carry],[total],[next],
    [stride;address;LoadInstruction word input [at_word];sum]=>
    if rn_single_foldb syntax tile tile tile chunks &&
       sr_mul root offset (wf_column syntax) 1 && sr_mul root stride (wf_induction syntax) columns &&
       sr_add address (tc_result first) (tc_result stride) && Nat.eqb (tc_result address) at_word &&
       rn_float_binary ComputeAdd sum carry word && Nat.eqb (tc_result sum) next
    then Some (input,total,tc_result outbase) else None
  | _,_,_,_,_,_=>None end.

Definition cbn_mean_finish_source tile chunks columns count body :=
  match wf_describe body with
  | Some syntax => match cbn_finish_address syntax tile chunks columns,wf_tail syntax with
    | Some (input,total,outbase),[address;divide]=>
      if sr_add address outbase (wf_column syntax) && Nat.eqb (tc_result address) (wf_index syntax) &&
         rn_float_literal (wf_root syntax) ComputeDivide divide total count && Nat.eqb (tc_result divide) (wf_value syntax)
      then Some (syntax,input) else None
    | _,_=>None end
  | None=>None end.

Record cbn_update_views := {
  cbn_finish_mean : nat;
  cbn_old_mean : nat;
  cbn_old_variance : nat;
  cbn_new_mean : nat;
  cbn_new_variance : nat
}.

Definition cbn_parse_update_tail body :=
  let '(instructions,rest):=wf_take_straight body in
  match rest with
  | RegionDo (StoreInstruction denominator radius [column])
    (RegionDo (StoreInstruction next_mean updated_mean [at_mean])
    (RegionDo (StoreInstruction next_var updated_var [at_var]) (RegionEnd YieldExit []))) =>
    if Nat.eqb column at_mean && Nat.eqb column at_var then
      Some (instructions,denominator,radius,column,(next_mean,updated_mean,next_var,updated_var))
    else None
  | _=>None end.

Definition cbn_update_source tile chunks columns count degrees epsilon keep take body :=
  match wf_parse_with cbn_parse_update_tail body with
  | Some (syntax,(new_mean,val_mean,new_var,val_var)) =>
    let root:=wf_root syntax in let output_index:=wf_index syntax in
    match cbn_finish_address syntax tile chunks columns,wf_tail syntax with
    | Some (input,total,outbase),
      [address;variance;shift;sqrt;LoadInstruction mean_word mean [col_mean];
       LoadInstruction old_mu old_mean [col_old_mean];LoadInstruction old_var old_variance [col_old_var];
       mean_prev;mean_curr;mean_add;bias_num;bias_denom;var_prev;var_curr;var_add]=>
      if sr_add address outbase (wf_column syntax) && Nat.eqb (tc_result address) output_index &&
         Nat.eqb output_index col_mean && Nat.eqb output_index col_old_mean && Nat.eqb output_index col_old_var &&
         rn_float_literal root ComputeDivide variance total count &&
         rn_float_literal root ComputeAdd shift (tc_result variance) epsilon &&
         rn_float_sqrt sqrt (tc_result shift) && Nat.eqb (tc_result sqrt) (wf_value syntax) &&
         rn_float_literal root ComputeMultiply mean_prev old_mu keep &&
         rn_float_literal root ComputeMultiply mean_curr mean_word take &&
         rn_float_binary ComputeAdd mean_add (tc_result mean_prev) (tc_result mean_curr) && Nat.eqb (tc_result mean_add) val_mean &&
         rn_float_literal root ComputeMultiply bias_num (tc_result variance) count &&
         rn_float_literal root ComputeDivide bias_denom (tc_result bias_num) degrees &&
         rn_float_literal root ComputeMultiply var_prev old_var keep &&
         rn_float_literal root ComputeMultiply var_curr (tc_result bias_denom) take &&
         rn_float_binary ComputeAdd var_add (tc_result var_prev) (tc_result var_curr) && Nat.eqb (tc_result var_add) val_var &&
         structured_region_equalb body
           (wf_kernel_with syntax (wf_column_with syntax
             (wf_after_fold_with syntax
               (RegionDo (wf_store syntax)
                 (RegionDo (StoreInstruction new_mean val_mean [output_index])
                   (RegionDo (StoreInstruction new_var val_var [output_index]) (RegionEnd YieldExit [])))))))
      then Some (syntax,input,{|cbn_finish_mean:=mean;cbn_old_mean:=old_mean;cbn_old_variance:=old_variance;
        cbn_new_mean:=new_mean;cbn_new_variance:=new_var|})
      else None
    | _,_=>None end
  | None=>None end.

Inductive cbn_activation := CbnAffine | CbnGeluRelu.

Definition cbn_post_at root value result body :=
  match body with
  | []=>if Nat.eqb value result then Some CbnAffine else None
  | [scale;FloatingInstruction erf (FloatSoftwareUnary SoftwareFP32ErfApproxV1) [erf_input];
     halve;shift;gelu;FloatingInstruction negative (FloatCompare Binary32 FloatOrderedLessEqual) [gelu_at;zero];
     FloatingInstruction clipped (FloatSelect Binary32) [choose;yes;no]]=>
    if rn_float_literal root ComputeMultiply scale value 1060439283%Z &&
       Nat.eqb (tc_result scale) erf_input &&
       rn_float_literal root ComputeMultiply halve value 1056964608%Z &&
       (match shift with
        | FloatingInstruction _ _ [one;_] =>
          rn_float_binary ComputeAdd shift one erf &&
          (match ep_root_literal root one with Some raw=>Z.eqb raw 1065353216%Z | None=>false end)
        | _=>false end) &&
       rn_float_binary ComputeMultiply gelu (tc_result halve) (tc_result shift) &&
       Nat.eqb (tc_result gelu) gelu_at && tc_root_float_zero root zero &&
       Nat.eqb choose negative && Nat.eqb yes zero && Nat.eqb no gelu_at && Nat.eqb clipped result
    then Some CbnGeluRelu else None
  | _=>None end.

Record cbn_affine_stage := {
  cbn_affine_loop : store_loop;
  cbn_affine_prefix : cbn_prefix;
  cbn_affine_mean : nat;
  cbn_affine_radius : nat;
  cbn_affine_gain : nat;
  cbn_affine_offset : nat;
  cbn_affine_activation : cbn_activation
}.

Definition cbn_affine_at columns (loop:store_loop) :=
  let root:=sl_prefix loop in let index:=sl_induction loop in
  if tc_root_constantsb root && tc_constant_is root (sl_lower loop) Index 0%Z &&
       tc_constant_is root (sl_step loop) Index 1%Z
  then match cbn_prefix_at root columns index (sl_body loop) with
    | Some (prefix,LoadInstruction mean_word mean [col_mean]::delta::
       LoadInstruction denom_word radius [col_radius]::normalized::
       LoadInstruction gain_word gain [col_gain]::scale::
       LoadInstruction offset_word offset [col_offset]::affine::tail)=>
      let col:=cbn_column_id prefix in
      if Nat.eqb col col_mean && Nat.eqb col col_radius && Nat.eqb col col_gain && Nat.eqb col col_offset &&
         rn_float_binary ComputeSubtract delta (cbn_value_id prefix) mean_word &&
         rn_float_binary ComputeDivide normalized (tc_result delta) denom_word &&
         rn_float_binary ComputeMultiply scale (tc_result normalized) gain_word &&
         rn_float_binary ComputeAdd affine (tc_result scale) offset_word
      then match cbn_post_at root (tc_result affine) (sl_value loop) tail with
        | Some activation=>Some {|cbn_affine_loop:=loop;cbn_affine_prefix:=prefix;
             cbn_affine_mean:=mean;cbn_affine_radius:=radius;cbn_affine_gain:=gain;
             cbn_affine_offset:=offset;cbn_affine_activation:=activation|}
        | None=>None end
      else None
    | _=>None end
  else None.

Definition cbn_affine_source columns body :=
  match describe_store_loop body with Some loop=>cbn_affine_at columns loop | None=>None end.
