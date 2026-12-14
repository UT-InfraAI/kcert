(** Checked final-store recipe for an ordered FP32 convolution with channel
    bias and a fixed scalar epilogue. The dot projection is used only
    to reuse the strict convolution syntax and geometry checks. Native
    origin matching still uses the full body including its sole store. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StaticTypes StructuredIR
  NormalizedDeclarations NormalizedStructured FloatingBits FloatingCompute FloatingConversions FloatingOps
  FloatingSoftware.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding OrderedTileConv OrderedTileGemm.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks
  execution.IterationFootprints execution.StructuredEquality integer.SubgroupNativeOrigin
  integer.SubgroupCallerViews integer.SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_conv Require Import ConvSourceTemplate ConvRecipe.
Import ListNotations.

Record ce_literals := { ce_divisor:Z; ce_slope:Z }.
Record ce_tail_ids := {
  ce_bias_view:nat; ce_bias_value:nat; ce_added:nat; ce_scaled:nat;
  ce_positive:nat; ce_negative:nat; ce_selected:nat;
  ce_divisor_id:nat; ce_slope_id:nat; ce_zero_id:nat
}.

Definition ce_tail_proposal instructions : option ce_tail_ids :=
  match instructions with
  | [LoadInstruction loaded bias [_];
     FloatingInstruction added _ [_;_];
     FloatingInstruction scaled _ [_;divisor];
     FloatingInstruction positive _ [_;zero];
     FloatingInstruction negative _ [_;slope];
     FloatingInstruction selected _ [_;_;_];_] =>
    Some {|ce_bias_view:=bias;ce_bias_value:=loaded;ce_added:=added;ce_scaled:=scaled;
      ce_positive:=positive;ce_negative:=negative;ce_selected:=selected;
      ce_divisor_id:=divisor;ce_slope_id:=slope;ce_zero_id:=zero|}
  | _=>None end.

Definition ce_tail_operations syntax ids ep :=
  [LoadInstruction (ce_bias_value ep) (ce_bias_view ep) [tid_channel (csi_base ids)];
   FloatingInstruction (ce_added ep) (FloatBinary Binary32 NearestEven ComputeAdd)
     [nth 0 (wf_results syntax) 0;ce_bias_value ep];
   FloatingInstruction (ce_scaled ep) (FloatBinary Binary32 NearestEven ComputeDivide)
     [ce_added ep;ce_divisor_id ep];
   FloatingInstruction (ce_positive ep) (FloatCompare Binary32 FloatOrderedGreater)
     [ce_scaled ep;ce_zero_id ep];
   FloatingInstruction (ce_negative ep) (FloatBinary Binary32 NearestEven ComputeMultiply)
     [ce_scaled ep;ce_slope_id ep];
   FloatingInstruction (ce_selected ep) (FloatSelect Binary32)
     [ce_positive ep;ce_scaled ep;ce_negative ep]].
Definition ce_index_instruction syntax ids :=
  ScalarInstruction (tid_outidx (csi_base ids)) (tc_index_op Add)
    [tid_obase (csi_base ids);wf_column syntax].

Definition ce_dot_projection syntax :=
  {|wf_root:=wf_root syntax;wf_zero:=wf_zero syntax;wf_one:=wf_one syntax;
    wf_rows:=wf_rows syntax;wf_row:=wf_row syntax;wf_row_prefix:=wf_row_prefix syntax;
    wf_columns:=wf_columns syntax;wf_column:=wf_column syntax;wf_column_prefix:=wf_column_prefix syntax;
    wf_count:=wf_count syntax;wf_induction:=wf_induction syntax;
    wf_arguments:=wf_arguments syntax;wf_initial:=wf_initial syntax;
    wf_results:=wf_results syntax;wf_types:=wf_types syntax;wf_body:=wf_body syntax;
    wf_yields:=wf_yields syntax;wf_tail:=[last (wf_tail syntax) (UnsupportedInstruction String.EmptyString)];
    wf_view:=wf_view syntax;wf_value:=nth 0 (wf_results syntax) 0;wf_index:=wf_index syntax|}.

Fixpoint ce_root_literal root id : option Z :=
  match root with
  | []=>None
  | FloatingInstruction result (FloatConstant Binary32 word) []::rest=>
    if Nat.eqb result id then Some word else ce_root_literal rest id
  | _::rest=>ce_root_literal rest id end.
Definition ce_positive_finiteb word := (0 <? word)%Z && (word <? 2139095040)%Z.
Definition ce_literals_of syntax tail :=
  match ce_root_literal (wf_root syntax) (ce_divisor_id tail),
        ce_root_literal (wf_root syntax) (ce_slope_id tail) with
  | Some divisor,Some slope=>
    if ce_positive_finiteb divisor && ce_positive_finiteb slope &&
      tc_root_float_zero (wf_root syntax) (ce_zero_id tail) then
      Some {|ce_divisor:=divisor;ce_slope:=slope|} else None
  | _,_=>None end.

(** The two pinned CUDA expressions have distinct rounded graphs. In
    particular, the scalar /6 in the first graph uses the Binary32
    reciprocal before clamping. The second graph clamps before either
    multiply. Both preserve unordered operands through ReLU and clamp. *)
Inductive ch_pattern := ChReluHardSwish | ChHardSwishRelu.

Definition ch_three : Z := 1077936128.
Definition ch_sixth : Z := 1042983595.
Definition ch_upper pattern : Z :=
  match pattern with ChReluHardSwish=>1065353216 | ChHardSwishRelu=>1086324736 end.

Inductive ch_opcode := ChAdd | ChMultiply | ChLessEqual | ChGreater | ChSelect.
Definition ch_float_op op :=
  match op with
  | ChAdd=>FloatBinary Binary32 NearestEven ComputeAdd
  | ChMultiply=>FloatBinary Binary32 NearestEven ComputeMultiply
  | ChLessEqual=>FloatCompare Binary32 FloatOrderedLessEqual
  | ChGreater=>FloatCompare Binary32 FloatOrderedGreater
  | ChSelect=>FloatSelect Binary32 end.

Definition ch_graph {A:Type} pattern (biased zero three sixth upper:A) (temp:nat->A)
    : list (A*ch_opcode*list A) :=
  let binary i op x y := (temp i,op,[x;y]) in
  let select i predicate yes no := (temp i,ChSelect,[predicate;yes;no]) in
  match pattern with
  | ChReluHardSwish=>
    [binary 0 ChLessEqual biased zero;
     select 1 (temp 0) zero biased;
     binary 2 ChAdd (temp 1) three;
     binary 3 ChMultiply (temp 2) sixth;
     binary 4 ChGreater zero (temp 3);
     select 5 (temp 4) zero (temp 3);
     binary 6 ChGreater (temp 5) upper;
     select 7 (temp 6) upper (temp 5);
     binary 8 ChMultiply (temp 1) (temp 7)]
  | ChHardSwishRelu=>
    [binary 0 ChAdd biased three;
     binary 1 ChGreater zero (temp 0);
     select 2 (temp 1) zero (temp 0);
     binary 3 ChGreater (temp 2) upper;
     select 4 (temp 3) upper (temp 2);
     binary 5 ChMultiply biased (temp 4);
     binary 6 ChMultiply (temp 5) sixth;
     binary 7 ChLessEqual (temp 6) zero;
     select 8 (temp 7) zero (temp 6)]
  end.

Record ch_tail_ids := {
  ch_bias_view:nat; ch_bias_value:nat; ch_added:nat;
  ch_zero_id:nat; ch_three_id:nat; ch_sixth_id:nat; ch_upper_id:nat;
  ch_temporaries:list nat
}.
Definition ch_temp ep i := nth i (ch_temporaries ep) 0.
Definition ch_selected ep := ch_temp ep 8.

Definition ch_tail_proposal instructions : option (ch_pattern*ch_tail_ids) :=
  match instructions with
  | [LoadInstruction loaded bias [_];FloatingInstruction added _ [_;_];
     FloatingInstruction t0 op0 args0; FloatingInstruction t1 _ args1;
     FloatingInstruction t2 _ args2; FloatingInstruction t3 _ args3;
     FloatingInstruction t4 _ _; FloatingInstruction t5 _ _;
     FloatingInstruction t6 _ args6; FloatingInstruction t7 _ args7;
     FloatingInstruction t8 _ _; _] =>
    let ids zero three sixth upper :=
      {|ch_bias_view:=bias;ch_bias_value:=loaded;ch_added:=added;
        ch_zero_id:=zero;ch_three_id:=three;ch_sixth_id:=sixth;ch_upper_id:=upper;
        ch_temporaries:=[t0;t1;t2;t3;t4;t5;t6;t7;t8]|} in
    match op0,args0,args1,args2,args3,args6,args7 with
    | FloatCompare Binary32 FloatOrderedLessEqual,[_;zero],_,[_;three],[_;sixth],[_;upper],_ =>
      Some (ChReluHardSwish,ids zero three sixth upper)
    | FloatBinary Binary32 NearestEven ComputeAdd,[_;three],[zero;_],_,[_;upper],[_;sixth],_ =>
      Some (ChHardSwishRelu,ids zero three sixth upper)
    | _,_,_,_,_,_,_=>None end
  | _=>None end.

Definition ch_tail_operations syntax ids pattern ep :=
  LoadInstruction (ch_bias_value ep) (ch_bias_view ep) [tid_channel (csi_base ids)] ::
  FloatingInstruction (ch_added ep) (FloatBinary Binary32 NearestEven ComputeAdd)
    [nth 0 (wf_results syntax) 0;ch_bias_value ep] ::
  map (fun '(result,operation,operands)=>FloatingInstruction result (ch_float_op operation) operands)
    (ch_graph pattern (ch_added ep) (ch_zero_id ep) (ch_three_id ep) (ch_sixth_id ep)
      (ch_upper_id ep) (ch_temp ep)).

Definition ch_literalb root id word :=
  match ce_root_literal root id with Some found=>Z.eqb found word | None=>false end.
Definition ch_literalsb syntax pattern ep :=
  let root:=wf_root syntax in
  tc_root_float_zero root (ch_zero_id ep) &&
  ch_literalb root (ch_three_id ep) ch_three &&
  ch_literalb root (ch_sixth_id ep) ch_sixth &&
  ch_literalb root (ch_upper_id ep) (ch_upper pattern).

(** Two subtractions of positive finite literals, then the guarded
    rational Mish [v*(e*e+e*2)/((e*e+e*2)+2)]. Here [e] is the declared
    [fp32-exp-approx/v1] of [v] clamped above at 20, and words above 20 pass
    through unchanged. The ordered comparison keeps NaN in the rational
    branch. Each operation rounds separately to nearest even. *)
Definition cm_cutoff : Z := 1101004800.
Definition cm_two : Z := 1073741824.
Record cm_literals := { cm_first:Z; cm_second:Z }.

Inductive cm_opcode := CmSubtract | CmAdd | CmMultiply | CmDivide | CmGreater | CmSelect | CmExp.
Definition cm_float_op op :=
  match op with
  | CmSubtract=>FloatBinary Binary32 NearestEven ComputeSubtract
  | CmAdd=>FloatBinary Binary32 NearestEven ComputeAdd
  | CmMultiply=>FloatBinary Binary32 NearestEven ComputeMultiply
  | CmDivide=>FloatBinary Binary32 NearestEven ComputeDivide
  | CmGreater=>FloatCompare Binary32 FloatOrderedGreater
  | CmSelect=>FloatSelect Binary32
  | CmExp=>FloatSoftwareUnary SoftwareFP32ExpApproxV1 end.

Definition cm_graph {A:Type} (biased first second cutoff two:A) (temp:nat->A)
    : list (A*cm_opcode*list A) :=
  [(temp 0,CmSubtract,[biased;first]);
   (temp 1,CmSubtract,[temp 0;second]);
   (temp 2,CmGreater,[temp 1;cutoff]);
   (temp 3,CmSelect,[temp 2;cutoff;temp 1]);
   (temp 4,CmExp,[temp 3]);
   (temp 5,CmMultiply,[temp 4;temp 4]);
   (temp 6,CmMultiply,[temp 4;two]);
   (temp 7,CmAdd,[temp 5;temp 6]);
   (temp 8,CmAdd,[temp 7;two]);
   (temp 9,CmDivide,[temp 7;temp 8]);
   (temp 10,CmMultiply,[temp 1;temp 9]);
   (temp 11,CmSelect,[temp 2;temp 1;temp 10])].

Record cm_tail_ids := {
  cm_bias_view:nat; cm_bias_value:nat; cm_added:nat;
  cm_first_id:nat; cm_second_id:nat; cm_cutoff_id:nat; cm_two_id:nat;
  cm_temporaries:list nat
}.
Definition cm_temp ep i := nth i (cm_temporaries ep) 0.
Definition cm_selected ep := cm_temp ep 11.

Definition cm_tail_proposal instructions : option cm_tail_ids :=
  match instructions with
  | [LoadInstruction loaded bias [_];FloatingInstruction added _ [_;_];
     FloatingInstruction t0 _ [_;first];FloatingInstruction t1 _ [_;second];
     FloatingInstruction t2 _ [_;cutoff];FloatingInstruction t3 _ _;
     FloatingInstruction t4 _ _;FloatingInstruction t5 _ _;
     FloatingInstruction t6 _ [_;two];FloatingInstruction t7 _ _;
     FloatingInstruction t8 _ _;FloatingInstruction t9 _ _;
     FloatingInstruction t10 _ _;FloatingInstruction t11 _ _;_] =>
    Some {|cm_bias_view:=bias;cm_bias_value:=loaded;cm_added:=added;
      cm_first_id:=first;cm_second_id:=second;cm_cutoff_id:=cutoff;cm_two_id:=two;
      cm_temporaries:=[t0;t1;t2;t3;t4;t5;t6;t7;t8;t9;t10;t11]|}
  | _=>None end.

Definition cm_tail_operations syntax ids ep :=
  LoadInstruction (cm_bias_value ep) (cm_bias_view ep) [tid_channel (csi_base ids)] ::
  FloatingInstruction (cm_added ep) (FloatBinary Binary32 NearestEven ComputeAdd)
    [nth 0 (wf_results syntax) 0;cm_bias_value ep] ::
  map (fun '(result,operation,operands)=>FloatingInstruction result (cm_float_op operation) operands)
    (cm_graph (cm_added ep) (cm_first_id ep) (cm_second_id ep) (cm_cutoff_id ep) (cm_two_id ep) (cm_temp ep)).

Definition cm_literals_of syntax ep :=
  let root:=wf_root syntax in
  match ce_root_literal root (cm_first_id ep),ce_root_literal root (cm_second_id ep) with
  | Some first,Some second=>
    if ce_positive_finiteb first && ce_positive_finiteb second &&
      ch_literalb root (cm_cutoff_id ep) cm_cutoff && ch_literalb root (cm_two_id ep) cm_two then
      Some {|cm_first:=first;cm_second:=second|} else None
  | _,_=>None end.

Inductive ce_kind := CeLeaky (literals:ce_literals) | CeHardSwish (pattern:ch_pattern) | CeMish (literals:cm_literals).
Inductive ce_tail :=
  | CeLeakyTail (ep:ce_tail_ids) (literals:ce_literals)
  | CeHardSwishTail (pattern:ch_pattern) (ep:ch_tail_ids)
  | CeMishTail (ep:cm_tail_ids) (literals:cm_literals).

Definition ce_tail_kind tail :=
  match tail with
  | CeLeakyTail _ literals=>CeLeaky literals | CeHardSwishTail pattern _=>CeHardSwish pattern
  | CeMishTail _ literals=>CeMish literals end.
Definition ce_tail_bias tail :=
  match tail with
  | CeLeakyTail ep _=>ce_bias_view ep | CeHardSwishTail _ ep=>ch_bias_view ep
  | CeMishTail ep _=>cm_bias_view ep end.
Definition ce_tail_result tail :=
  match tail with
  | CeLeakyTail ep _=>ce_selected ep | CeHardSwishTail _ ep=>ch_selected ep
  | CeMishTail ep _=>cm_selected ep end.
Definition ce_tail_code syntax ids tail :=
  match tail with
  | CeLeakyTail ep _=>ce_tail_operations syntax ids ep
  | CeHardSwishTail pattern ep=>ch_tail_operations syntax ids pattern ep
  | CeMishTail ep _=>cm_tail_operations syntax ids ep end.
Definition ce_tail_literalsb syntax tail :=
  match tail with
  | CeLeakyTail ep literals=>
    match ce_literals_of syntax ep with
    | Some found=>Z.eqb (ce_divisor found) (ce_divisor literals) &&
        Z.eqb (ce_slope found) (ce_slope literals)
    | None=>false end
  | CeHardSwishTail pattern ep=>ch_literalsb syntax pattern ep
  | CeMishTail ep literals=>
    match cm_literals_of syntax ep with
    | Some found=>Z.eqb (cm_first found) (cm_first literals) &&
        Z.eqb (cm_second found) (cm_second literals)
    | None=>false end end.
Definition ce_propose_tail syntax :=
  match ce_tail_proposal (wf_tail syntax) with
  | Some ep=>option_map (CeLeakyTail ep) (ce_literals_of syntax ep)
  | None=>
    match ch_tail_proposal (wf_tail syntax) with
    | Some (pattern,ep)=>Some (CeHardSwishTail pattern ep)
    | None=>
      match cm_tail_proposal (wf_tail syntax) with
      | Some ep=>option_map (CeMishTail ep) (cm_literals_of syntax ep)
      | None=>None end
    end
  end.

Record ce_source_recipe := {
  ces_syntax:warp_fold_syntax; ces_ids:cs_ids; ces_shape:oc_shape; ces_tail:ce_tail;
  ces_input:nat; ces_weight:nat; ces_bias:nat; ces_output:nat; ces_rows:nat
}.

Definition ce_check_source parameters schema body : option ce_source_recipe :=
  match wf_describe body with
  | Some syntax=>
    let dot:=ce_dot_projection syntax in
    let ids:=cs_propose dot in
    let base:=csi_base ids in
    match cs_source_shape dot ids,ce_propose_tail syntax with
    | Some shape,Some tail=>
      match wf_parameter_position parameters (tid_input base),wf_parameter_position parameters (tid_weight base),
        find_iteration_view parameters (ce_tail_bias tail),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax) with
      | Some input,Some weight,Some (bias,_,extent),Some output,Some rows=>
        if cs_source_checkb dot ids shape &&
          tc_instructions_equalb (map tc_erase (wf_tail syntax))
            (ce_tail_code syntax ids tail ++ [ce_index_instruction syntax ids]) &&
          Nat.eqb (wf_value syntax) (ce_tail_result tail) &&
          ce_tail_literalsb syntax tail &&
          cs_views_checkb parameters dot ids output &&
          subgroup_caller_fp32_viewb parameters (ce_tail_bias tail) &&
          subgroup_parameter_read_views_checkb parameters output [ce_tail_bias tail] &&
          native_argument_noaliasb (map snd parameters) schema output &&
          (tc_fast_z (oc_out_channels shape) <=? extent)%Z &&
          existsb (cache_buffer_coversb bias (tc_fast_z (oc_out_channels shape))) (contract_buffers schema)
        then Some {|ces_syntax:=syntax;ces_ids:=ids;ces_shape:=shape;ces_tail:=tail;
                    ces_input:=input;ces_weight:=weight;ces_bias:=bias;ces_output:=output;ces_rows:=rows|}
        else None
      | _,_,_,_,_=>None end
    | _,_=>None end
  | None=>None end.

Definition ce_checked_reference schema function : option (decoded_function * ce_source_recipe) :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match ce_check_source (decoded_function_parameters decoded) schema
                             (decoded_body (decoded_function_region decoded)) with
        | Some recipe=>Some (decoded,recipe) | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Definition ce_origin_matchesb origin decoded :=
  match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
      (decoded_function_parameters decoded) &&
    structured_region_equalb (subgroup_origin_body origin) (decoded_body (decoded_function_region decoded))
  | Index32=>false end.

Theorem ce_origin_matches_full : forall origin decoded,
  ce_origin_matchesb origin decoded=true ->
  subgroup_origin_index origin=Index64 /\
  subgroup_origin_parameters origin=decoded_function_parameters decoded /\
  subgroup_origin_body origin=decoded_body (decoded_function_region decoded).
Proof.
  intros origin decoded Checked;unfold ce_origin_matchesb in Checked.
  destruct (subgroup_origin_index origin);[discriminate|].
  apply Bool.andb_true_iff in Checked as [Parameters Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in Parameters.
  apply structured_region_equalb_spec in Body;auto.
Qed.

Theorem ce_checked_source_facts : forall parameters schema body recipe,
  ce_check_source parameters schema body=Some recipe ->
  wf_describe body=Some (ces_syntax recipe) /\
  cs_source_checkb (ce_dot_projection (ces_syntax recipe)) (ces_ids recipe) (ces_shape recipe)=true /\
  map tc_erase (wf_tail (ces_syntax recipe))=
    ce_tail_code (ces_syntax recipe) (ces_ids recipe) (ces_tail recipe) ++
      [ce_index_instruction (ces_syntax recipe) (ces_ids recipe)] /\
  wf_value (ces_syntax recipe)=ce_tail_result (ces_tail recipe) /\
  ce_tail_literalsb (ces_syntax recipe) (ces_tail recipe)=true /\
  subgroup_parameter_read_views_checkb parameters (ces_output recipe) [ce_tail_bias (ces_tail recipe)]=true /\
  native_argument_noaliasb (map snd parameters) schema (ces_output recipe)=true /\
  exists extent,find_iteration_view parameters (ce_tail_bias (ces_tail recipe))=Some (ces_bias recipe,Store32,extent) /\
    (tc_fast_z (oc_out_channels (ces_shape recipe))<=extent)%Z /\
    exists requirement,In requirement (contract_buffers schema) /\
      cache_buffer_coversb (ces_bias recipe) (tc_fast_z (oc_out_channels (ces_shape recipe))) requirement=true.
Proof.
  intros parameters schema body recipe Selected;unfold ce_check_source in Selected.
  destruct (wf_describe body) as [syntax|] eqn:Described;[|discriminate].
  set (dot:=ce_dot_projection syntax) in *;set (ids:=cs_propose dot) in *.
  destruct (cs_source_shape dot ids) as [shape|];[|discriminate].
  destruct (ce_propose_tail syntax) as [tail|];[|discriminate].
  destruct (wf_parameter_position parameters (tid_input (csi_base ids))) as [input|];[|discriminate].
  destruct (wf_parameter_position parameters (tid_weight (csi_base ids))) as [weight|];[|discriminate].
  destruct (find_iteration_view parameters (ce_tail_bias tail)) as [[[bias width] extent]|] eqn:Bias;[|discriminate].
  destruct (wf_parameter_position parameters (wf_view syntax)) as [output|];[|discriminate].
  destruct (wf_parameter_position parameters (wf_rows syntax)) as [rows|];[|discriminate].
  match type of Selected with (if ?check then _ else _)=_=>destruct check eqn:Checks;[|discriminate] end.
  injection Selected as <-;cbn.
  repeat rewrite Bool.andb_true_iff in Checks.
  destruct Checks as [[[[[[[[[Dot Tail] Value] Literals] Views] BiasView] ReadViews] NoAlias] Extent] Initialized].
  apply tc_instructions_equalb_spec in Tail;apply Nat.eqb_eq in Value;apply Z.leb_le in Extent.
  unfold subgroup_caller_fp32_viewb in BiasView;rewrite Bias in BiasView.
  apply Bool.andb_true_iff in BiasView as [Width _];apply storage_eqb_spec in Width;subst width.
  repeat split;try assumption.
  exists extent;repeat split;try assumption.
  apply existsb_exists in Initialized;exact Initialized.
Qed.

(** Exact rounded word operations for the publication recipe. *)
Definition ce_word literals acc bias :=
  let biased:=gt_binary_word ComputeAdd acc bias in
  let scaled:=gt_binary_word ComputeDivide biased (ce_divisor literals) in
  let negative:=gt_binary_word ComputeMultiply scaled (ce_slope literals) in
  match floating_compute_compare Binary32 FloatOrderedGreater scaled 0 with
  | Some true=>scaled | _=>negative end.


Definition ch_compare comparison a b :=
  match floating_compute_compare Binary32 comparison a b with Some true=>true | _=>false end.
Definition ch_relu x := if ch_compare FloatOrderedLessEqual x 0 then 0%Z else x.
Definition ch_clamp upper x :=
  let low:=if ch_compare FloatOrderedGreater 0 x then 0%Z else x in
  if ch_compare FloatOrderedGreater low upper then upper else low.
Definition ch_word pattern acc bias :=
  let biased:=gt_binary_word ComputeAdd acc bias in
  match pattern with
  | ChReluHardSwish=>
    let relu:=ch_relu biased in
    let shifted:=gt_binary_word ComputeAdd relu ch_three in
    gt_binary_word ComputeMultiply relu
      (ch_clamp (ch_upper pattern) (gt_binary_word ComputeMultiply shifted ch_sixth))
  | ChHardSwishRelu=>
    let shifted:=gt_binary_word ComputeAdd biased ch_three in
    let product:=gt_binary_word ComputeMultiply biased (ch_clamp (ch_upper pattern) shifted) in
    ch_relu (gt_binary_word ComputeMultiply product ch_sixth)
  end.
Definition cm_exp_word x :=
  match floating_software_compute SoftwareFP32ExpApproxV1 x with Some r=>r | None=>0%Z end.
Definition cm_word literals acc bias :=
  let biased:=gt_binary_word ComputeAdd acc bias in
  let shifted:=gt_binary_word ComputeSubtract
    (gt_binary_word ComputeSubtract biased (cm_first literals)) (cm_second literals) in
  let high:=ch_compare FloatOrderedGreater shifted cm_cutoff in
  let e:=cm_exp_word (if high then cm_cutoff else shifted) in
  let numerator:=gt_binary_word ComputeAdd (gt_binary_word ComputeMultiply e e)
    (gt_binary_word ComputeMultiply e cm_two) in
  let ratio:=gt_binary_word ComputeDivide numerator (gt_binary_word ComputeAdd numerator cm_two) in
  if high then shifted else gt_binary_word ComputeMultiply shifted ratio.
Definition ce_kind_word kind :=
  match kind with
  | CeLeaky literals=>ce_word literals | CeHardSwish pattern=>ch_word pattern
  | CeMish literals=>cm_word literals end.
