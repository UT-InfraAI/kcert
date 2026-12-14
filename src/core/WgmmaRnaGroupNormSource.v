(** Source binding for the direct RNA WGMMA and width-64 GroupNorm fusion.
    The two original stages stay available to the source checker. This
    recognizer checks the exact scalar shape of the GroupNorm consumer and
    the shared allocation identity and logical coordinates of its producer. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeTypes RuntimeBinding
  FloatingBits FloatingMode FloatingOps FloatingCompute FloatingUnary FloatingConversions FloatingSoftware
  NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowLayerNormPlan WarpRowLayerNormGatherPlan
  WarpRowLayerNormGatherNormalized WarpRowLayerNormGatherFinish.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Framework Require Import SourcePipeline.
From Kcert.Core Require Import MixedSourcePipeline.
From Kcert.Emit Require Import WgmmaWideGemmPrinter.
Import ListNotations.
Open Scope nat_scope.

Definition wgn_ids (checks:list (nat*nat)) := forallb (fun pair=>Nat.eqb (fst pair) (snd pair)) checks.
Lemma wgn_ids_sound : forall pairs,wgn_ids pairs=true -> forall a b,In (a,b) pairs -> a=b.
Proof.
  intros pairs E a b InPair;unfold wgn_ids in E.
  apply forallb_forall with (x:=(a,b)) in E;[apply Nat.eqb_eq;exact E|exact InPair].
Qed.
Definition wgn_wordb root id expected :=
  match rlnp_find_float root id with Some word=>Z.eqb word expected | None=>false end.
Definition wgn_indexb root id expected :=
  match wf_root_index_value root id with Some value=>Z.eqb value expected | None=>false end.
Definition wgn_remainderb op := match scalar_instruction op,scalar_result op with
  | Binary RemU,Index=>true | _,_=>false end.
Definition wgn_add_indexb op := match scalar_instruction op,scalar_result op with
  | Binary Add,Index=>true | _,_=>false end.

(** Stable sigmoid source, followed by the source's multiply and extra bias.
    Result identifiers are taken from the operations and every use is checked. *)
Definition wgn_source_input_views (channels:Z) root (head:rlgt_head) : option (nat*nat*nat) :=
  match gh_code head with
  | [LoadInstruction c gemm [input];ScalarInstruction col rem [address;channel_count];
     LoadInstruction bias linear_bias [bias_column];
     FloatingInstruction linear (FloatBinary Binary32 NearestEven ComputeAdd) [cv;bv];
     FloatingInstruction negative (FloatCompare Binary32 FloatOrderedGreater) [zero;linear1];
     FloatingInstruction negated (FloatBinary Binary32 NearestEven ComputeMultiply) [linear2;minus_one];
     FloatingInstruction stable (FloatSelect Binary32) [negative1;linear3;negated1];
     FloatingInstruction exponential (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [stable1];
     FloatingInstruction denominator (FloatBinary Binary32 NearestEven ComputeAdd) [one;exponential1];
     FloatingInstruction numerator (FloatSelect Binary32) [negative2;exponential2;one1];
     FloatingInstruction sigmoid (FloatBinary Binary32 NearestEven ComputeDivide) [numerator1;denominator1];
     FloatingInstruction swish (FloatBinary Binary32 NearestEven ComputeMultiply) [linear4;sigmoid1];
     LoadInstruction extra extra_bias [extra_column];
     FloatingInstruction result (FloatBinary Binary32 NearestEven ComputeAdd) [swish1;extra1]] =>
    if wgn_remainderb rem && wgn_indexb root channel_count channels && wgn_wordb root zero 0%Z &&
      wgn_wordb root minus_one 0xbf800000%Z && wgn_wordb root one 0x3f800000%Z &&
      wgn_ids [(input,gh_index head);(address,gh_index head);(bias_column,col);(cv,c);(bv,bias);
        (linear1,linear);(linear2,linear);(negative1,negative);(linear3,linear);(negated1,negated);
        (stable1,stable);(exponential1,exponential);(negative2,negative);(exponential2,exponential);
        (one1,one);(numerator1,numerator);(denominator1,denominator);(linear4,linear);(sigmoid1,sigmoid);
        (extra_column,col);(swish1,swish);(extra1,extra);(result,gh_value head)]
    then Some (gemm,linear_bias,extra_bias) else None
  | _=>None end.

Definition wgn_source_inverse root (plan:rlgp_plan) : option nat :=
  match rlgp_finish plan with
  | [FloatingInstruction variance (FloatBinary Binary32 NearestEven ComputeDivide) [squares;count];
     FloatingInstruction shifted (FloatBinary Binary32 NearestEven ComputeAdd) [variance1;epsilon];
     FloatingInstruction std (FloatUnary Binary32 NearestEven ComputeSqrt) [shifted1];
     FloatingInstruction inverse (FloatBinary Binary32 NearestEven ComputeDivide) [one;std1]] =>
    if wgn_wordb root count 0x42800000%Z && wgn_wordb root epsilon 0x3727c5ac%Z && wgn_wordb root one 0x3f800000%Z &&
      wgn_ids [(squares,rlgp_sum_root plan);(variance1,variance);(shifted1,shifted);(std1,std)]
    then Some inverse else None
  | _=>None end.

Definition wgn_source_affine_views (channels:Z) root (recipe:rlgn_recipe) inverse : option (nat*nat) :=
  let main:=rlgn_main recipe in let plan:=rlgn_plan recipe in let head:=rlgp_head plan in
  match rlgp_rest plan with
  | [FloatingInstruction normalized (FloatBinary Binary32 NearestEven ComputeMultiply) [centered;inv];
     ScalarInstruction flat add [base;column];ScalarInstruction channel rem [flat1;extent];
     LoadInstruction gain weight [gain_column];
     FloatingInstruction product (FloatBinary Binary32 NearestEven ComputeMultiply) [normalized1;gain1];
     LoadInstruction offset beta [offset_column];
     FloatingInstruction result (FloatBinary Binary32 NearestEven ComputeAdd) [product1;offset1]] =>
    if wgn_add_indexb add && wgn_remainderb rem && wgn_indexb root extent channels &&
      wgn_ids [(centered,gh_difference head);(inv,inverse);(base,gh_base head);(column,gh_column head);(flat1,flat);
        (gain_column,channel);(normalized1,normalized);(gain1,gain);(offset_column,channel);
        (product1,product);(offset1,offset);(result,wf_value main)]
    then Some (weight,beta) else None
  | _=>None end.

Record wgn_tail_view_positions := {
  wgn_result_input : nat;
  wgn_linear_bias : nat;
  wgn_extra_bias : nat;
  wgn_gain : nat;
  wgn_offset : nat;
  wgn_output : nat;
  wgn_group_rows : nat
}.
Definition wgn_tail_views channels (recipe:rlgn_recipe) : option wgn_tail_view_positions :=
  let root:=wf_root (rlgn_main recipe) in let plan:=rlgn_plan recipe in
  let position id:=wf_parameter_position (decoded_function_parameters (rlgn_decoded recipe)) id in
  match wgn_source_input_views channels root (rlgp_head plan),wgn_source_inverse root plan with
  | Some (gemm,bias,extra),Some inv =>
    match wgn_source_affine_views channels root recipe inv with
    | Some (gain,offset) => match position gemm,position bias,position extra,position gain,position offset with
      | Some pG,Some pB,Some pE,Some pW,Some pO =>
        if Z.eqb (rlgn_columns recipe) 64 && Z.eqb (Z.mul (rlgn_count recipe) (rlgn_pitch recipe)) 64 &&
          Z.eqb (rlgp_width_word plan) 0x42800000 then
          Some {|wgn_result_input:=pG;wgn_linear_bias:=pB;wgn_extra_bias:=pE;wgn_gain:=pW;wgn_offset:=pO;
                 wgn_output:=rlgn_out_position recipe;wgn_group_rows:=rlgn_rows_position recipe|}
        else None
      | _,_,_,_,_=>None end
    | None=>None end
  | _,_=>None end.

From Kcert.Spec.ir Require Import NormalizedTypes NormalizedStructured.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourcePass.
From Kcert.Analyses Require Import base.NativeArgumentSeparation.
From Kcert.Emit Require Import NormalizedPrinter.

Definition wgn_tail_recipe_of target (stage:source_pipeline_component target) : option rlgn_recipe :=
  let session:=pipeline_session _ stage in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ stage) in
  match normalized_single_function source with
  | Some function=>match rlgn_check_recipe function with
    | Some recipe=>if rlgn_origin_matchesb original recipe then Some recipe else None
    | None=>None end
  | None=>None end.

Record wgn_fusion_plan := {
  wgn_gemm_plan : ww_print_plan;
  wgn_reference_tail : rlgn_recipe;
  wgn_intermediate : nat;
  wgn_fused_views : list nat;
  wgn_gemm_rows : source_pipeline_argument;
  wgn_gemm_depth : source_pipeline_argument;
  wgn_tail_rows : source_pipeline_argument
}.

Definition wgn_pointer_arg bindings position :=
  match nth_error bindings position with Some (PipelineArgument id)=>Some id | _=>None end.

Definition wgn_view_roles (gemm:ww_print_plan) (tail:wgn_tail_view_positions) bindings_gemm bindings_tail :=
  match wgn_pointer_arg bindings_gemm (wwp_a_position gemm),wgn_pointer_arg bindings_gemm (wwp_b_position gemm),
    wgn_pointer_arg bindings_gemm (wwp_c_position gemm),wgn_pointer_arg bindings_tail (wgn_result_input tail),
    wgn_pointer_arg bindings_tail (wgn_linear_bias tail),wgn_pointer_arg bindings_tail (wgn_extra_bias tail),
    wgn_pointer_arg bindings_tail (wgn_gain tail),wgn_pointer_arg bindings_tail (wgn_offset tail),
    wgn_pointer_arg bindings_tail (wgn_output tail) with
  | Some a,Some b,Some intermediate,Some tail_input,Some bias,Some extra,Some gain,Some offset,Some output=>
    let views:=[a;b;bias;extra;gain;offset;output] in
    if Nat.eqb intermediate tail_input && normalized_distinct_naturalsb (intermediate::views)
    then Some (intermediate,views) else None
  | _,_,_,_,_,_,_,_,_=>None end.

Definition wgn_direct_shape (gemm:ww_print_plan) :=
  let s:=wwp_shape gemm in
  negb (wwp_split gemm) && Z.eqb (wwp_mode gemm) 5 && gt_b_transposed (gt_operands s) &&
  Nat.eqb (gt_b_pitch (gt_operands s)) (gt_pitch s) &&
  Nat.ltb 0 (gt_rows_cap s) && Nat.ltb 0 (gt_columns s) && Nat.eqb (gt_columns s mod 128) 0 &&
  Nat.ltb 0 (gt_pitch s) && Nat.eqb (gt_pitch s mod 32) 0 && Nat.eqb (wwp_grid gemm mod 2) 0.

Definition wgn_bind_fusion target (gemm tail:source_pipeline_component target) : option wgn_fusion_plan :=
  let gb:=pipeline_arguments _ gemm in let tb:=pipeline_arguments _ tail in
  match ww_pipeline_plan target gemm,wgn_tail_recipe_of target tail with
  | Some (plan,_),Some recipe =>
    if wgn_direct_shape plan then
      match wgn_tail_views (normalized_natural_integer (gt_columns (wwp_shape plan))) recipe with
      | Some roles=>match wgn_view_roles plan roles gb tb,
        nth_error gb (wwp_rows_position plan),nth_error gb (wwp_count_position plan),nth_error tb (wgn_group_rows roles) with
        | Some (intermediate,views),Some rows,Some depth,Some groups=>
          Some {|wgn_gemm_plan:=plan;wgn_reference_tail:=recipe;wgn_intermediate:=intermediate;wgn_fused_views:=views;
                 wgn_gemm_rows:=rows;wgn_gemm_depth:=depth;wgn_tail_rows:=groups|}
        | _,_,_,_=>None end
      | None=>None end
    else None
  | _,_=>None end.

Definition wgn_result_extent_check plan (rows depth groups:Z) : bool :=
  let s:=wwp_shape (wgn_gemm_plan plan) in
  (0 <=? rows)%Z && (rows <=? normalized_natural_integer (gt_rows_cap s))%Z &&
  Z.eqb depth (if Z.eqb rows 0 then 0%Z else normalized_natural_integer (gt_pitch s)) &&
  Z.eqb groups (rows * normalized_natural_integer (gt_columns s / 64)).

Lemma wgn_result_extent_check_sound : forall plan rows depth groups,
  wgn_result_extent_check plan rows depth groups=true ->
  let s:=wwp_shape (wgn_gemm_plan plan) in
  (0<=rows<=Z.of_nat (gt_rows_cap s))%Z /\ depth=(if Z.eqb rows 0 then 0%Z else Z.of_nat (gt_pitch s)) /\
  groups=(rows * Z.of_nat (gt_columns s/64))%Z.
Proof.
  intros plan rows depth groups C;unfold wgn_result_extent_check in C.
  repeat rewrite normalized_natural_integer_correct in C.
  repeat rewrite Bool.andb_true_iff in C;destruct C as [[[L U] K] G].
  apply Z.leb_le in L,U;apply Z.eqb_eq in K,G;auto.
Qed.

From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.

Definition wgn_bound_index values binding : option Z :=
  match bind_pipeline_arguments [binding] values with
  | Some [ScalarBinding (Bits Index value)]=>Some value
  | _=>None end.

Definition wgn_view_bytes entries values (position words:nat) : option (nat*Z*Z) :=
  match argument_view values position with
  | Some view=>match view_element view,view_extents view,view_strides view,listed_memory entries (view_allocation view) with
    | Store32,[count],[stride],Some allocation =>
      let bytes:=(4*normalized_natural_integer words)%Z in
      let base:=allocation_base allocation in
      if Z.eqb (view_offset view) 0 && Z.eqb stride 1 && Z.eqb count (normalized_natural_integer words) &&
        Z.eqb (base mod 16) 0 && (0<=?base)%Z && (bytes<=?allocation_size allocation)%Z && allocation_live allocation
      then Some (view_allocation view,base,(base+bytes)%Z) else None
    | _,_,_,_=>None end
  | None=>None end.

Fixpoint wgn_pointer_ranges entries values views lengths : option (list (nat*Z*Z)) :=
  match views,lengths with
  | [],[]=>Some []
  | v::vs,n::ns=>match wgn_view_bytes entries values v n,wgn_pointer_ranges entries values vs ns with
    | Some head,Some rest=>Some (head::rest) | _,_=>None end
  | _,_=>None end.

Definition wgn_ranges_separate one two :=
  let '(a,a0,a1):=one in let '(b,b0,b1):=two in
  negb (Nat.eqb a b) && ((a1<=?b0)%Z || (b1<=?a0)%Z).
Fixpoint wgn_ranges_disjoint ranges :=
  match ranges with
  | []=>true
  | head::rest=>forallb (wgn_ranges_separate head) rest && wgn_ranges_disjoint rest end.

Definition wgn_caller_check plan values entries :=
  let shape:=wwp_shape (wgn_gemm_plan plan) in
  let m:=gt_rows_cap shape in let n:=gt_columns shape in let k:=gt_pitch shape in
  match wgn_bound_index values (wgn_gemm_rows plan),wgn_bound_index values (wgn_gemm_depth plan),
    wgn_bound_index values (wgn_tail_rows plan),
    wgn_pointer_ranges entries values (wgn_intermediate plan::wgn_fused_views plan) [(m*n)%nat;(m*k)%nat;(n*k)%nat;n;n;n;n;(m*n)%nat] with
  | Some rows,Some depth,Some groups,Some ranges=>
    wgn_result_extent_check plan rows depth groups && wgn_ranges_disjoint ranges
  | _,_,_,_=>false end.

Lemma wgn_ranges_separate_sound : forall a a0 a1 b b0 b1,
  wgn_ranges_separate (a,a0,a1) (b,b0,b1)=true ->
  a<>b /\ ((a1<=b0)%Z \/ (b1<=a0)%Z).
Proof.
  intros a a0 a1 b b0 b1 H;unfold wgn_ranges_separate in H.
  rewrite andb_true_iff,negb_true_iff,Nat.eqb_neq,orb_true_iff,!Z.leb_le in H;exact H.
Qed.
