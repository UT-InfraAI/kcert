(** The checked tail reads its channel's bias and evaluates the strict FP32
    operations on the incoming accumulator, preserving memory up to the
    final store. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR RuntimeStructured
  ExecutionOutcome RuntimeMemory FloatingBits FloatingCompute FloatingConversions FloatingOps FloatingSoftware.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext I32Subgroup OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceIteration Tf32SourceFold Tf32SourcePrefix.
From Kcert.Analyses.ordered_conv Require Import ConvSourceTemplate ConvSourceFacts ConvSourceEvent ConvEpilogueRecipe.
Import ListNotations.
Open Scope Z_scope.

Lemma ce_float_head : forall cfg context fuel env memory remaining values final id operation operands arguments,
  check_execution_context Index64 context=Returned tt ->
  floating_operation_hardware operation=false ->
  lookup_bindings env operands=Returned arguments ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (FloatingInstruction id operation operands) remaining) env memory=Returned (values,final) ->
  exists rest local value,tc_keeps env local /\ local id=Some value /\
    eval_floating_payload Index64 operation arguments=Returned value /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory remaining values final id operation operands arguments Context Hardware Args Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [rest [local [state [_ [Head Tail]]]]].
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context Head) as [actual [value [Lookup [Eval [Bind ->]]]]].
  rewrite Args in Lookup;injection Lookup as <-.
  rewrite eval_floating_in_non_hardware in Eval by exact Hardware.
  unfold eval_floating in Eval.
  destruct (_ && _) eqn:Checked;[|discriminate].
  destruct (eval_floating_payload Index64 operation arguments) eqn:Payload;cbn [bind_execution] in Eval;try discriminate.
  destruct (runtime_binding_check _ _ _) eqn:Result;[|discriminate].
  injection Eval as ->.
  exists rest,local,value;repeat split;try assumption.
  - exact (tc_keeps_fresh _ _ _ _ Bind).
  - exact (tc_fresh _ _ _ _ Bind).
Qed.

Lemma ce_erase_tail_prefix : forall operations instructions index,
  Forall (fun op=>match op with LoadInstruction _ _ _ | FloatingInstruction _ _ _=>True | _=>False end)
    operations ->
  map tc_erase instructions=operations++[index] ->
  exists last,instructions=operations++[last] /\ tc_erase last=index.
Proof.
  intros operations instructions index Shape;revert instructions.
  induction Shape as [|op operations IsTail Shape IH];
    intros [|head rest] Erased;cbn in Erased;try discriminate.
  - destruct rest;[exists head;split;[reflexivity|congruence]|discriminate].
  - injection Erased as Head Rest.
    assert (head=op) by (destruct op;cbn in IsTail;try contradiction;
      [eapply tc_erase_load_inv|eapply tc_erase_floating_inv];exact Head).
    subst head;destruct (IH rest Rest) as [last [-> Index]];exists last;auto.
Qed.

Lemma ce_tail_decomposition : forall syntax ids ep,
  map tc_erase (wf_tail syntax)=ce_tail_code syntax ids ep ++ [ce_index_instruction syntax ids] ->
  exists index,wf_tail syntax=ce_tail_code syntax ids ep ++ [index] /\
    tc_erase index=ce_index_instruction syntax ids.
Proof.
  intros syntax ids [ep literals|pattern ep|ep literals] Tail;apply ce_erase_tail_prefix;try exact Tail.
  - repeat constructor.
  - destruct pattern;repeat constructor.
  - repeat constructor.
Qed.

Lemma ce_binary_head : forall cfg context fuel env memory remaining values final id operation left right a b,
  check_execution_context Index64 context=Returned tt ->
  env left=Some (tc_word_binding a) -> env right=Some (tc_word_binding b) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (FloatingInstruction id (FloatBinary Binary32 NearestEven operation) [left;right]) remaining)
    env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\ local id=Some (tc_word_binding (gt_binary_word operation a b)) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory remaining values final id operation left right a b Context A B Run.
  destruct (ce_float_head cfg context fuel env memory remaining values final id
    (FloatBinary Binary32 NearestEven operation) [left;right] [tc_word_binding a;tc_word_binding b] Context eq_refl
    ltac:(cbn [lookup_bindings];unfold lookup_binding;rewrite A,B;reflexivity) Run)
    as [rest [local [value [Keep [Result [Payload Tail]]]]]].
  cbn [tc_word_binding eval_floating_payload] in Payload.
  unfold gt_binary_word,floating_raw_outcome in *.
  destruct (floating_compute_binary Binary32 NearestEven operation a b);[|discriminate].
  injection Payload as <-;exists rest,local;repeat split;assumption.
Qed.

Lemma cm_exp_head : forall cfg context fuel env memory remaining values final id input a,
  check_execution_context Index64 context=Returned tt ->
  env input=Some (tc_word_binding a) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (FloatingInstruction id (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [input]) remaining)
    env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\ local id=Some (tc_word_binding (cm_exp_word a)) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory remaining values final id input a Context A Run.
  destruct (ce_float_head cfg context fuel env memory remaining values final id
    (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [input] [tc_word_binding a] Context eq_refl
    ltac:(cbn [lookup_bindings];unfold lookup_binding;rewrite A;reflexivity) Run)
    as [rest [local [value [Keep [Result [Payload Tail]]]]]].
  cbn [tc_word_binding eval_floating_payload] in Payload.
  unfold cm_exp_word,floating_raw_outcome in *.
  destruct (floating_software_compute SoftwareFP32ExpApproxV1 a);[|discriminate].
  injection Payload as <-;exists rest,local;repeat split;assumption.
Qed.

Definition ce_is_positive value := match floating_compute_compare Binary32 FloatOrderedGreater value 0 with
  | Some true=>true | _=>false end.

Lemma ce_compare_word_head : forall cfg context fuel env memory remaining values final id comparison left right a b,
  check_execution_context Index64 context=Returned tt ->
  env left=Some (tc_word_binding a) -> env right=Some (tc_word_binding b) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (FloatingInstruction id (FloatCompare Binary32 comparison) [left;right]) remaining)
    env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\
    local id=Some (ScalarBinding (Bits (Integer W1) (if ch_compare comparison a b then 1 else 0))) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory remaining values final id comparison left right a b Context A B Run.
  destruct (ce_float_head cfg context fuel env memory remaining values final id
    (FloatCompare Binary32 comparison) [left;right] [tc_word_binding a;tc_word_binding b] Context eq_refl
    ltac:(cbn [lookup_bindings];unfold lookup_binding;rewrite A,B;reflexivity) Run)
    as [rest [local [value [Keep [Result [Payload Tail]]]]]].
  cbn [tc_word_binding eval_floating_payload] in Payload.
  unfold ch_compare;destruct (floating_compute_compare Binary32 comparison a b) as [[|]|];try discriminate;
    injection Payload as <-;exists rest,local;repeat split;assumption.
Qed.

Lemma ce_compare_head : forall cfg context fuel env memory remaining values final id left right a,
  check_execution_context Index64 context=Returned tt ->
  env left=Some (tc_word_binding a) -> env right=Some (tc_word_binding 0) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (FloatingInstruction id (FloatCompare Binary32 FloatOrderedGreater) [left;right]) remaining)
    env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\
    local id=Some (ScalarBinding (Bits (Integer W1) (if ce_is_positive a then 1 else 0))) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory remaining values final id left right a.
  exact (ce_compare_word_head cfg context fuel env memory remaining values final id
    FloatOrderedGreater left right a 0).
Qed.

Lemma ce_select_head : forall cfg context fuel env memory remaining values final id condition yes no (choose:bool) a b,
  check_execution_context Index64 context=Returned tt ->
  env condition=Some (ScalarBinding (Bits (Integer W1) (if choose then 1 else 0))) ->
  env yes=Some (tc_word_binding a) -> env no=Some (tc_word_binding b) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (FloatingInstruction id (FloatSelect Binary32) [condition;yes;no]) remaining)
    env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\ local id=Some (tc_word_binding (if choose then a else b)) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory remaining values final id condition yes no choose a b Context Condition A B Run.
  destruct (ce_float_head cfg context fuel env memory remaining values final id (FloatSelect Binary32) [condition;yes;no]
    [ScalarBinding (Bits (Integer W1) (if choose then 1 else 0));tc_word_binding a;tc_word_binding b]
    Context eq_refl ltac:(cbn [lookup_bindings];unfold lookup_binding;rewrite Condition,A,B;reflexivity) Run)
    as [rest [local [value [Keep [Result [Payload Tail]]]]]].
  destruct choose;cbn [tc_word_binding eval_floating_payload] in Payload;injection Payload as <-;
    exists rest,local;repeat split;assumption.
Qed.

Lemma ce_bias_load_head : forall cfg context fuel env memory remaining values final id bias channel_id view channel,
  check_execution_context Index64 context=Returned tt ->
  env bias=Some (FloatingMemrefBinding Binary32 view) ->
  env channel_id=Some (ScalarBinding (Bits Index channel)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (LoadInstruction id bias [channel_id]) remaining) env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\
    local id=Some (tc_word_binding (tc_load_word cfg context memory view channel)) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory remaining values final id bias channel_id view channel Context Bias Channel Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [_ [Load Tail1]]]]].
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context Load)
    as [descriptor [indices [value [View [Indices [Read [Bind ->]]]]]]].
  unfold lookup_runtime_view in View;rewrite Bias in View;cbn [bind_execution] in View;injection View as <-.
  cbn [lookup_scalars] in Indices;rewrite Channel in Indices;cbn [bind_execution] in Indices;injection Indices as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Read) as [-> _].
  pose proof (tc_fresh _ _ _ _ Bind) as Loaded;pose proof (tc_keeps_fresh _ _ _ _ Bind) as K1.
  exists f1,e1;repeat split;assumption.
Qed.

Theorem ce_tail_value : forall cfg context syntax ids ep literals fuel env memory remaining values final acc view channel,
  check_execution_context Index64 context=Returned tt ->
  env (nth 0 (wf_results syntax) 0%nat)=Some (tc_word_binding acc) ->
  env (ce_bias_view ep)=Some (FloatingMemrefBinding Binary32 view) ->
  env (tid_channel (csi_base ids))=Some (ScalarBinding (Bits Index channel)) ->
  env (ce_divisor_id ep)=Some (tc_word_binding (ce_divisor literals)) ->
  env (ce_slope_id ep)=Some (tc_word_binding (ce_slope literals)) ->
  env (ce_zero_id ep)=Some (tc_word_binding 0) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (fold_right RegionDo remaining (ce_tail_operations syntax ids ep)) env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\
    local (ce_selected ep)=Some (tc_word_binding
      (ce_word literals acc (tc_load_word cfg context memory view channel))) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context syntax ids ep literals fuel env memory remaining values final acc view channel Context
    Acc Bias Channel Divisor Slope Zero Run.
  cbn [ce_tail_operations fold_right] in Run.
  destruct (ce_bias_load_head _ _ _ _ _ _ _ _ _ _ _ _ _ Context Bias Channel Run)
    as [f1 [e1 [K1 [Loaded Tail1]]]].
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context (K1 _ _ Acc) Loaded Tail1)
    as [f2 [e2 [K2 [Added Tail2]]]].
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Added (K2 _ _ (K1 _ _ Divisor)) Tail2)
    as [f3 [e3 [K3 [Scaled Tail3]]]].
  destruct (ce_compare_head _ _ _ _ _ _ _ _ _ _ _ _ Context Scaled (K3 _ _ (K2 _ _ (K1 _ _ Zero))) Tail3)
    as [f4 [e4 [K4 [Positive Tail4]]]].
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context (K4 _ _ Scaled)
    (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Slope)))) Tail4) as [f5 [e5 [K5 [Negative Tail5]]]].
  destruct (ce_select_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context (K5 _ _ Positive)
    (K5 _ _ (K4 _ _ Scaled)) Negative Tail5) as [f6 [e6 [K6 [Selected Tail6]]]].
  exists f6,e6;repeat split;try assumption.
  - intros id binding Known;apply K6,K5,K4,K3,K2,K1,Known.
  - unfold ce_word,ce_is_positive in *.
    destruct (floating_compute_compare Binary32 FloatOrderedGreater _ 0) as [[|]|];exact Selected.
Qed.

Theorem ch_tail_value : forall cfg context syntax ids pattern ep fuel env memory remaining values final acc view channel,
  check_execution_context Index64 context=Returned tt ->
  env (nth 0 (wf_results syntax) 0%nat)=Some (tc_word_binding acc) ->
  env (ch_bias_view ep)=Some (FloatingMemrefBinding Binary32 view) ->
  env (tid_channel (csi_base ids))=Some (ScalarBinding (Bits Index channel)) ->
  env (ch_zero_id ep)=Some (tc_word_binding 0) ->
  env (ch_three_id ep)=Some (tc_word_binding ch_three) ->
  env (ch_sixth_id ep)=Some (tc_word_binding ch_sixth) ->
  env (ch_upper_id ep)=Some (tc_word_binding (ch_upper pattern)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (fold_right RegionDo remaining (ch_tail_operations syntax ids pattern ep)) env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\
    local (ch_selected ep)=Some (tc_word_binding
      (ch_word pattern acc (tc_load_word cfg context memory view channel))) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context syntax ids pattern ep fuel env memory remaining values final acc view channel Context
    Acc Bias Channel Zero Three Sixth Upper Run.
  cbn [ch_tail_operations fold_right] in Run.
  destruct (ce_bias_load_head _ _ _ _ _ _ _ _ _ _ _ _ _ Context Bias Channel Run)
    as [f1 [e1 [K1 [Loaded Tail1]]]].
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context (K1 _ _ Acc) Loaded Tail1)
    as [f2 [e2 [K2 [Added Tail2]]]].
  apply K1 in Zero,Three,Sixth,Upper;apply K2 in Zero,Three,Sixth,Upper.
  destruct pattern;cbn [ch_graph ch_float_op map fold_right ch_word ch_relu ch_clamp ch_selected] in *.
  - destruct (ce_compare_word_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Added Zero Tail2)
      as [f3 [e3 [K3 [NonPositive Tail3]]]].
    apply K3 in Zero,Three,Sixth,Upper,Added.
    destruct (ce_select_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context NonPositive Zero Added Tail3)
      as [f4 [e4 [K4 [Relu Tail4]]]].
    apply K4 in Zero,Three,Sixth,Upper.
    destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Relu Three Tail4)
      as [f5 [e5 [K5 [Shifted Tail5]]]].
    apply K5 in Zero,Sixth,Upper,Relu.
    destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Shifted Sixth Tail5)
      as [f6 [e6 [K6 [Scaled Tail6]]]].
    apply K6 in Zero,Upper,Relu.
    destruct (ce_compare_word_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Zero Scaled Tail6)
      as [f7 [e7 [K7 [Below Tail7]]]].
    apply K7 in Zero,Upper,Relu,Scaled.
    destruct (ce_select_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Below Zero Scaled Tail7)
      as [f8 [e8 [K8 [Low Tail8]]]].
    apply K8 in Upper,Relu.
    destruct (ce_compare_word_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Low Upper Tail8)
      as [f9 [e9 [K9 [Above Tail9]]]].
    apply K9 in Upper,Relu,Low.
    destruct (ce_select_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Above Upper Low Tail9)
      as [f10 [e10 [K10 [Clamped Tail10]]]].
    apply K10 in Relu.
    destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Relu Clamped Tail10)
      as [f11 [e11 [K11 [Selected Tail11]]]].
    exists f11,e11;repeat split;try assumption.
    intros id binding Known;apply K11,K10,K9,K8,K7,K6,K5,K4,K3,K2,K1,Known.
  - destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Added Three Tail2)
      as [f3 [e3 [K3 [Shifted Tail3]]]].
    apply K3 in Zero,Sixth,Upper,Added.
    destruct (ce_compare_word_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Zero Shifted Tail3)
      as [f4 [e4 [K4 [Below Tail4]]]].
    apply K4 in Zero,Sixth,Upper,Added,Shifted.
    destruct (ce_select_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Below Zero Shifted Tail4)
      as [f5 [e5 [K5 [Low Tail5]]]].
    apply K5 in Zero,Sixth,Upper,Added.
    destruct (ce_compare_word_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Low Upper Tail5)
      as [f6 [e6 [K6 [Above Tail6]]]].
    apply K6 in Zero,Sixth,Upper,Added,Low.
    destruct (ce_select_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Above Upper Low Tail6)
      as [f7 [e7 [K7 [Clamped Tail7]]]].
    apply K7 in Zero,Sixth,Added.
    destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Added Clamped Tail7)
      as [f8 [e8 [K8 [Product Tail8]]]].
    apply K8 in Zero,Sixth.
    destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Product Sixth Tail8)
      as [f9 [e9 [K9 [Scaled Tail9]]]].
    apply K9 in Zero.
    destruct (ce_compare_word_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Scaled Zero Tail9)
      as [f10 [e10 [K10 [NonPositive Tail10]]]].
    apply K10 in Zero,Scaled.
    destruct (ce_select_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context NonPositive Zero Scaled Tail10)
      as [f11 [e11 [K11 [Selected Tail11]]]].
    exists f11,e11;repeat split;try assumption.
    intros id binding Known;apply K11,K10,K9,K8,K7,K6,K5,K4,K3,K2,K1,Known.
Qed.

Theorem cm_tail_value : forall cfg context syntax ids ep literals fuel env memory remaining values final acc view channel,
  check_execution_context Index64 context=Returned tt ->
  env (nth 0 (wf_results syntax) 0%nat)=Some (tc_word_binding acc) ->
  env (cm_bias_view ep)=Some (FloatingMemrefBinding Binary32 view) ->
  env (tid_channel (csi_base ids))=Some (ScalarBinding (Bits Index channel)) ->
  env (cm_first_id ep)=Some (tc_word_binding (cm_first literals)) ->
  env (cm_second_id ep)=Some (tc_word_binding (cm_second literals)) ->
  env (cm_cutoff_id ep)=Some (tc_word_binding cm_cutoff) ->
  env (cm_two_id ep)=Some (tc_word_binding cm_two) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (fold_right RegionDo remaining (cm_tail_operations syntax ids ep)) env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\
    local (cm_selected ep)=Some (tc_word_binding
      (cm_word literals acc (tc_load_word cfg context memory view channel))) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context syntax ids ep literals fuel env memory remaining values final acc view channel Context
    Acc Bias Channel First Second Cutoff Two Run.
  cbn [cm_tail_operations cm_graph cm_float_op map fold_right] in Run.
  destruct (ce_bias_load_head _ _ _ _ _ _ _ _ _ _ _ _ _ Context Bias Channel Run)
    as [f1 [e1 [K1 [Loaded Tail1]]]].
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context (K1 _ _ Acc) Loaded Tail1)
    as [f2 [e2 [K2 [Added Tail2]]]].
  apply K1 in First,Second,Cutoff,Two;apply K2 in First,Second,Cutoff,Two.
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Added First Tail2)
    as [f3 [e3 [K3 [Partial Tail3]]]].
  apply K3 in Second,Cutoff,Two.
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Partial Second Tail3)
    as [f4 [e4 [K4 [Shifted Tail4]]]].
  apply K4 in Cutoff,Two.
  destruct (ce_compare_word_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Shifted Cutoff Tail4)
    as [f5 [e5 [K5 [High Tail5]]]].
  apply K5 in Cutoff,Two,Shifted.
  destruct (ce_select_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context High Cutoff Shifted Tail5)
    as [f6 [e6 [K6 [Bounded Tail6]]]].
  apply K6 in Two,Shifted,High.
  destruct (cm_exp_head _ _ _ _ _ _ _ _ _ _ _ Context Bounded Tail6)
    as [f7 [e7 [K7 [Exponential Tail7]]]].
  apply K7 in Two,Shifted,High.
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Exponential Exponential Tail7)
    as [f8 [e8 [K8 [Square Tail8]]]].
  apply K8 in Two,Shifted,High,Exponential.
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Exponential Two Tail8)
    as [f9 [e9 [K9 [Double Tail9]]]].
  apply K9 in Two,Shifted,High,Square.
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Square Double Tail9)
    as [f10 [e10 [K10 [Numerator Tail10]]]].
  apply K10 in Two,Shifted,High.
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Numerator Two Tail10)
    as [f11 [e11 [K11 [Denominator Tail11]]]].
  apply K11 in Shifted,High,Numerator.
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Numerator Denominator Tail11)
    as [f12 [e12 [K12 [Ratio Tail12]]]].
  apply K12 in Shifted,High.
  destruct (ce_binary_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Shifted Ratio Tail12)
    as [f13 [e13 [K13 [Rational Tail13]]]].
  apply K13 in Shifted,High.
  destruct (ce_select_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context High Shifted Rational Tail13)
    as [f14 [e14 [K14 [Selected Tail14]]]].
  exists f14,e14;repeat split;try assumption.
  intros id binding Known;apply K14,K13,K12,K11,K10,K9,K8,K7,K6,K5,K4,K3,K2,K1,Known.
Qed.

Definition ce_tail_bindings ep (env:runtime_environment) :=
  match ep with
  | CeLeakyTail tail literals=>
    env (ce_divisor_id tail)=Some (tc_word_binding (ce_divisor literals)) /\
    env (ce_slope_id tail)=Some (tc_word_binding (ce_slope literals)) /\
    env (ce_zero_id tail)=Some (tc_word_binding 0)
  | CeHardSwishTail pattern tail=>
    env (ch_zero_id tail)=Some (tc_word_binding 0) /\
    env (ch_three_id tail)=Some (tc_word_binding ch_three) /\
    env (ch_sixth_id tail)=Some (tc_word_binding ch_sixth) /\
    env (ch_upper_id tail)=Some (tc_word_binding (ch_upper pattern))
  | CeMishTail tail literals=>
    env (cm_first_id tail)=Some (tc_word_binding (cm_first literals)) /\
    env (cm_second_id tail)=Some (tc_word_binding (cm_second literals)) /\
    env (cm_cutoff_id tail)=Some (tc_word_binding cm_cutoff) /\
    env (cm_two_id tail)=Some (tc_word_binding cm_two)
  end.

Lemma ce_root_literal_member : forall root id word,
  ce_root_literal root id=Some word -> In (FloatingInstruction id (FloatConstant Binary32 word) []) root.
Proof.
  induction root as [|head rest IH];intros id word Found;[discriminate|].
  cbn [ce_root_literal] in Found.
  destruct head as [| | | | | | | | | |r op operands|];try (right;apply IH;exact Found).
  destruct op;try (right;apply IH;exact Found).
  destruct format;try (right;apply IH;exact Found).
  destruct operands;try (right;apply IH;exact Found).
  destruct (Nat.eqb_spec r id) as [->|Other].
  - injection Found as ->;left;reflexivity.
  - right;apply IH;exact Found.
Qed.

Lemma ch_literal_checked : forall root id word,
  ch_literalb root id word=true -> In (FloatingInstruction id (FloatConstant Binary32 word) []) root.
Proof.
  intros root id word Checked;unfold ch_literalb in Checked.
  destruct (ce_root_literal root id) eqn:Found;[|discriminate].
  apply Z.eqb_eq in Checked;subst;apply ce_root_literal_member;exact Found.
Qed.

Theorem ce_checked_tail_bindings : forall context syntax ep env local,
  check_execution_context Index64 context=Returned tt ->
  tc_root_constantsb (wf_root syntax)=true ->
  ce_tail_literalsb syntax ep=true ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned local ->
  ce_tail_bindings ep local.
Proof.
  intros context syntax ep env local Context Constants Checked Run.
  assert (Bound:forall id word,In (FloatingInstruction id (FloatConstant Binary32 word) []) (wf_root syntax) ->
    local id=Some (tc_word_binding word)).
  { intros id word Member;exact (tc_root_prefix _ _ _ _ Context Constants Run _ _ _ Member eq_refl). }
  destruct ep as [tail [divisor slope]|pattern tail|tail [first second]];cbn [ce_tail_literalsb ce_tail_bindings] in *.
  - unfold ce_literals_of in Checked.
    destruct (ce_root_literal (wf_root syntax) (ce_divisor_id tail)) as [d|] eqn:Divisor;[|discriminate].
    destruct (ce_root_literal (wf_root syntax) (ce_slope_id tail)) as [s|] eqn:Slope;[|discriminate].
    destruct (ce_positive_finiteb d && ce_positive_finiteb s && _) eqn:Valid;[|discriminate].
    cbn in Checked;apply Bool.andb_true_iff in Checked as [D S].
    apply Z.eqb_eq in D,S;subst d s.
    apply Bool.andb_true_iff in Valid as [_ Zero].
    repeat split;apply Bound.
    + apply ce_root_literal_member;exact Divisor.
    + apply ce_root_literal_member;exact Slope.
    + apply tc_root_float_zero_member;exact Zero.
  - unfold ch_literalsb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
    destruct Checked as [[[Zero Three] Sixth] Upper].
    repeat split;apply Bound.
    + apply tc_root_float_zero_member;exact Zero.
    + apply ch_literal_checked;exact Three.
    + apply ch_literal_checked;exact Sixth.
    + apply ch_literal_checked;exact Upper.
  - unfold cm_literals_of in Checked.
    destruct (ce_root_literal (wf_root syntax) (cm_first_id tail)) as [f|] eqn:First;[|discriminate].
    destruct (ce_root_literal (wf_root syntax) (cm_second_id tail)) as [s|] eqn:Second;[|discriminate].
    destruct (ce_positive_finiteb f && ce_positive_finiteb s && _ && _) eqn:Valid;[|discriminate].
    cbn in Checked;apply Bool.andb_true_iff in Checked as [F S].
    apply Z.eqb_eq in F,S;subst f s.
    repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as [[_ Cutoff] Two].
    repeat split;apply Bound.
    + apply ce_root_literal_member;exact First.
    + apply ce_root_literal_member;exact Second.
    + apply ch_literal_checked;exact Cutoff.
    + apply ch_literal_checked;exact Two.
Qed.

Lemma ce_tail_bindings_kept : forall ep env local,
  tc_keeps env local -> ce_tail_bindings ep env -> ce_tail_bindings ep local.
Proof.
  intros [ep literals|pattern ep|ep literals] env local Keep Bindings;cbn in *;
    decompose [and] Bindings;repeat split;apply Keep;assumption.
Qed.

Theorem ce_checked_tail_value : forall cfg context syntax ids ep fuel env memory remaining values final acc view channel,
  check_execution_context Index64 context=Returned tt ->
  env (nth 0 (wf_results syntax) 0%nat)=Some (tc_word_binding acc) ->
  env (ce_tail_bias ep)=Some (FloatingMemrefBinding Binary32 view) ->
  env (tid_channel (csi_base ids))=Some (ScalarBinding (Bits Index channel)) ->
  ce_tail_bindings ep env ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (fold_right RegionDo remaining (ce_tail_code syntax ids ep)) env memory=Returned (values,final) ->
  exists rest local,tc_keeps env local /\
    local (ce_tail_result ep)=Some (tc_word_binding
      (ce_kind_word (ce_tail_kind ep) acc (tc_load_word cfg context memory view channel))) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context syntax ids [ep literals|pattern ep|ep literals] fuel env memory remaining values final acc view channel
    Context Acc Bias Channel Bindings Run;cbn in Bindings.
  - destruct Bindings as [Divisor [Slope Zero]];exact
      (ce_tail_value cfg context syntax ids ep literals fuel env memory remaining values final acc view channel
        Context Acc Bias Channel Divisor Slope Zero Run).
  - destruct Bindings as [Zero [Three [Sixth Upper]]];exact
      (ch_tail_value cfg context syntax ids pattern ep fuel env memory remaining values final acc view channel
        Context Acc Bias Channel Zero Three Sixth Upper Run).
  - destruct Bindings as [First [Second [Cutoff Two]]];exact
      (cm_tail_value cfg context syntax ids ep literals fuel env memory remaining values final acc view channel
        Context Acc Bias Channel First Second Cutoff Two Run).
Qed.

(** Source event at the same guarded row and column as the native
    publication. The tail receives the very word of the ordered dot fold. *)
Theorem ce_source_event_store : forall cfg context syntax ids shape ep env fuel memory after
  base wbase obase column channel xview wview bview oview,
  cs_source_facts (ce_dot_projection syntax) ids shape ->
  map tc_erase (wf_tail syntax)=ce_tail_code syntax ids ep ++ [ce_index_instruction syntax ids] ->
  wf_value syntax=ce_tail_result ep ->
  check_execution_context Index64 context=Returned tt ->
  cs_window_env ids shape env ->
  env (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) ->
  env (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  env (tid_terms (csi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (oc_terms shape)))) ->
  env (tid_base (csi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_wbase (csi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  env (tid_obase (csi_base ids))=Some (ScalarBinding (Bits Index obase)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index column)) ->
  (forall init,wf_initial syntax=[init] -> env init=Some (tc_word_binding 0)) ->
  env (tid_input (csi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (csi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  env (ce_tail_bias ep)=Some (FloatingMemrefBinding Binary32 bview) ->
  env (tid_channel (csi_base ids))=Some (ScalarBinding (Bits Index channel)) ->
  ce_tail_bindings ep env ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=column<Z.of_nat (oc_out_plane shape) ->
  base+Z.of_nat (oc_in_channels shape*oc_plane shape)<scalar_half Index64 Index ->
  wbase+Z.of_nat (oc_terms shape)<scalar_half Index64 Index ->
  obase+column<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) env memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+column))
      (encode_integer (config_byte_order cfg) Store32 (ce_kind_word (ce_tail_kind ep)
        (cs_event_word ids shape cfg context memory xview wview base wbase column)
        (tc_load_word cfg context memory bview channel)))).
Proof.
  intros cfg context syntax ids shape ep env fuel memory after base wbase obase column channel
    xview wview bview oview Facts Tail Value Context Window Zero One Terms Base WeightBase OutputBase Column
    Init Input Weight Output Bias Channel Literals Element Offset Strides B0 W0 O0 J0
    InputBound WeightBound OutputBound Run.
  pose proof (csf_column _ _ _ Facts) as NoPrefix.
  change (wf_column_prefix syntax=[]) in NoPrefix.
  unfold wf_column_region in Run;rewrite NoPrefix in Run;cbn [fold_right] in Run.
  change (wf_fold_instruction syntax) with (wf_fold_instruction (ce_dot_projection syntax)) in Run.
  destruct (cs_event_fold_prefix (ce_dot_projection syntax) ids shape cfg context Facts Context
    env fuel memory after base wbase column xview wview (wf_after_fold syntax)
    Window Zero One Terms Base WeightBase Column Init Input Weight B0 W0 J0 ltac:(lia) InputBound WeightBound Run)
    as [f1 [e1 [K1 [Dot After]]]].
  destruct (ce_tail_decomposition _ _ _ Tail) as [index [Operations IndexIs]].
  unfold wf_after_fold in After;rewrite Operations,fold_right_app in After;cbn [fold_right] in After.
  destruct (ce_checked_tail_value cfg context syntax ids ep f1 e1 memory _ [] after _ bview channel Context
    Dot (K1 _ _ Bias) (K1 _ _ Channel) (ce_tail_bindings_kept _ _ _ K1 Literals) After)
    as [f2 [e2 [K2 [Result Store]]]].
  eapply cs_store_after_index;[exact Context|exact IndexIs|exact (csf_index _ _ _ Facts)|
    exact (K2 _ _ (K1 _ _ OutputBase))|exact (K2 _ _ (K1 _ _ Column))|exact (K2 _ _ (K1 _ _ Output))|
    rewrite Value;exact Result|exact Element|exact Offset|exact Strides|exact O0|lia|exact OutputBound|exact Store].
Qed.
