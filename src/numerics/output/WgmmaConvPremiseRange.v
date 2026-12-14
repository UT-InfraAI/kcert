(** * The guard-free [wgmma] convolution's input range, proved from the caller's premises (tf32-input-precondition)

    The guard-free im2col kernel ([contraction.tf32_wgmma [grid] ["conv-premised"]], spec/machine/WgmmaConvUnguarded.v)
    is correct for inputs in range: its stage relation ([Tf32PipelineStage.wc_stage_relation],
    [wce_stage_relation]) holds when every word its run reads is a TF32 word, zero or normal, below [2^56]
    ([wc_stage_precondition], [WgmmaConvPremised.wcf_precondition]). This file discharges that precondition inside
    the composed pipeline theorem for the pipelines whose first two stages are exact rounded transposes
    ([nhwc.transpose_source(rounded=True)], analyses/transpose/TransposeSource.v) of two caller views and whose third
    stage is the guard-free convolution over their outputs:

    - stage 0, NHWC[(b*P + p)*IC + c] = tf32-rna/v1(x[(b*IC + c)*P + p]);
    - stage 1, the KRSC weight as the same transpose with batch = OC, channels = IC and plane = TAPS:
      KRSC[(oc*TAPS + tap)*IC + ic] = tf32-rna/v1(w[(oc*IC + ic)*TAPS + tap]);
    - stage 2, the convolution, reading NHWC and KRSC.

    The hypotheses are the caller's premises on the model input [x] and weight [w] (spec/problem/ValuePremise.v):
    a value premise of power at most 55 ([value_premises_valid]) and a no-subnormal premise ([normal_premises_valid]),
    together with the extracted checker [wcr_prefix_checkb] (the stage shapes, the bindings, distinct allocations
    and that the transposes cover every word the convolution reads). Then every word the convolution reads is
    [tf32-rna/v1] of a premised word, which is in range ([WgmmaConvPremised.wcf_premise_rna_in_range]).

    The source semantics of each transpose stage is the one [core/TransposeRefinement.v] proves
    ([tt_source_kernel_bytes]), here recognized on the stage's original source ([ttx_stage_recipe]) rather than on
    its native plan, so the stage may be scheduled by any exact pass. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes FloatingBits RuntimeMemory.
From Kcert.Spec.target Require Import Baseline Tf32Numerics.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation MemoryTotality Invocation NormalizedInvocation.
From Kcert.Spec.machine Require Import Tf32ConvContraction TransposeTiles WgmmaConvContraction.
From Kcert.Spec.problem Require Import InputContract ValuePremise BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory memory.InitializedCallerTransport readonly.ReadonlyAllocationLocalTransport.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues Tf32SourceIteration Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRecipe Tf32ConvDischarge Tf32ConvEpilogueTemplate.
From Kcert.Analyses.transpose Require Import TransposeSource TransposeRecipe.
From Kcert.Analyses.numerics Require Import WgmmaConvPremised.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import TransposeTilesPlan.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission WgmmaConvPrinter WgmmaConvEpiloguePrinter.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission SourcePipeline SourceMixedPipeline LaunchRefinement.
From Kcert.Core Require Import OrderedTileGemmRefinement TransposeRefinement MixedSourcePipeline.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.profiles.h100_v0 Require Import MmaTf32Numerics.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain.
From Kcert.Analyses.split_tf32 Require Import H100Tf32Profile.
From Kcert.Analyses.numerics Require Import Tf32ConvNumerics Tf32MmaNumerics.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32RowConvEpilogueRefinement Tf32PipelineStage.
Import ListNotations.
Open Scope nat_scope.

(** ** The transpose recipe of an original source
    [tt_source_recipe] on the original's parameters and body (no native plan, no pass). *)
Definition ttx_source_recipe (parameters:list (nat*runtime_type)) (body:structured_region) :
    option (warp_fold_syntax*tc_ids*tt_shape*(nat*nat*nat)) :=
  match wf_describe body with
  | Some syntax=>let ids:=tt_propose syntax in
    match tt_source_shape syntax ids with
    | Some s=>if tt_source_checkb syntax ids s then
      match wf_parameter_position parameters (tid_input ids),wf_parameter_position parameters (wf_view syntax),
        wf_parameter_position parameters (wf_rows syntax) with
      | Some input,Some output,Some rows=>
        match nth_error parameters input,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if tt_views_checkb parameters syntax ids output then Some (syntax,ids,s,(input,output,rows)) else None
        | _,_,_=>None end
      | _,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Theorem ttx_source_recipe_sound : forall parameters body syntax ids s input output rows,
  ttx_source_recipe parameters body=Some (syntax,ids,s,(input,output,rows)) ->
  wf_describe body=Some syntax /\ ids=tt_propose syntax /\
  tt_source_shape syntax ids=Some s /\ tt_source_checkb syntax ids s=true /\
  wf_parameter_position parameters (tid_input ids)=Some input /\
  wf_parameter_position parameters (wf_view syntax)=Some output /\
  wf_parameter_position parameters (wf_rows syntax)=Some rows /\
  tt_views_checkb parameters syntax ids output=true /\
  nth_error parameters rows=Some (wf_rows syntax,ScalarType Index).
Proof.
  intros parameters body syntax ids s input output rows Checked;unfold ttx_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (tt_source_shape found (tt_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tt_source_checkb found (tt_propose found) shape) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (tid_input _)) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (tt_views_checkb _ _ _ _) eqn:Views;[|discriminate].
  injection Checked as <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption.
  rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.

(** A bound site of the rows argument whose upper bound keeps every source index below [2^62]. *)
Definition ttx_siteb syntax s rows_position (site:nat*nat*Z) :=
  let '(position,identity,upper):=site in
  Nat.eqb position rows_position && Nat.eqb identity (wf_rows syntax) && (0<?upper)%Z && tt_sizes_boundb s upper.
(** The recipe of a rounded transpose stage: an [Index64] original whose body is the rounded transpose source,
    with a separated output and a bound site of its rows. *)
Definition ttx_stage_recipe (original:subgroup_native_origin) (flags:list bool) sites :
    option (warp_fold_syntax*tc_ids*tt_shape*(nat*nat*nat)) :=
  match subgroup_origin_index original with
  | Index64=>match ttx_source_recipe (subgroup_origin_parameters original) (subgroup_origin_body original) with
    | Some (syntax,ids,s,(input,output,rows))=>
      if tt_rounded s && nth output flags false && existsb (ttx_siteb syntax s rows) sites then
        Some (syntax,ids,s,(input,output,rows)) else None
    | None=>None end
  | Index32=>None end.
Definition ttx_pipeline_recipe target (component:source_pipeline_component target) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
    (stage_source _ _ _ _ _ (pipeline_handle _ component)) with
  | Some sites=>ttx_stage_recipe original (native_noalias_mask (map snd (subgroup_origin_parameters original))
      (session_schema _ session)) sites
  | None=>None end.

(** ** The source run of a rounded transpose stage
    The caller memory with every output word [idx < rows*C] replaced by [tf32-rna/v1] of the input word at the
    transposed index; the output view is a unit-stride FP32 view at offset 0. *)
Theorem ttx_source_bytes : forall target (session:source_session target) sites source syntax ids s input output rowsp
  values entries,
  let original:=source_api_native_origin target session in
  ttx_stage_recipe original (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites=Some (syntax,ids,s,(input,output,rowsp)) ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview allocation final,
  nth_error values rowsp=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values input=Some xview /\ argument_view values output=Some output_view /\
  view_element output_view=Store32 /\ view_offset output_view=0%Z /\ view_strides output_view=[1%Z] /\
  source_contract_index target=Index64 /\ tt_rounded s=true /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
       (tt_staged s (tc_view_words cfg context memory xview) (tt_input_index s index)))
      (seq 0 (rows*tt_channels s)) (allocation_cells allocation))).
Proof.
  intros target session sites source syntax ids s input output rowsp values entries original Selected BoundPlan Input
    cfg context memory.
  unfold ttx_stage_recipe in Selected.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  destruct (ttx_source_recipe _ _) as [[[[syntax' ids'] s'] [[input' output'] rows']]|] eqn:SourceRecipe;[|discriminate].
  destruct (tt_rounded s' && _ && _) eqn:Checks;[|discriminate].
  injection Selected as -> -> -> -> -> ->.
  apply Bool.andb_true_iff in Checks as [Checks Site];apply Bool.andb_true_iff in Checks as [Rounded Flag].
  destruct (ttx_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [OutputPosition [RowsPosition [Views RowsAt]]]]]]]].
  pose proof (tt_source_checkb_sound _ _ _ SourceChecked) as Facts.
  unfold tt_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[InputView OutputView] ReadViews].
  unfold wf_describe in Described.
  destruct (wf_parse _) as [parsed|];[|discriminate].
  destruct (structured_region_equalb _ (wf_kernel parsed)) eqn:Kernel_shape;[|discriminate];injection Described as Same;subst parsed.
  apply structured_region_equalb_spec in Kernel_shape.
  change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract.
  rewrite Index in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (ParameterEnvironment:parameter_environment (subgroup_origin_parameters original) values (argument_environment arguments)).
  { eapply attached_parameter_environment;[exact Unique|exact Attached]. }
  assert (ContextChecked:check_execution_context Index64 (source_subgroup_context target)=Returned tt).
  { rewrite <-Index;apply serial_execution_context_checked;exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as budget eqn:Budget in Run.
  rewrite Index,Kernel_shape in Run.
  set (parameters:=subgroup_origin_parameters original) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold ttx_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[SitePosition SiteIdentity] SitePositive] SizeBound].
  apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity.
  apply Z.ltb_lt in SitePositive.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan Member) as Bound.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract Bound) as [rows [RowsValue [RowsWellFormed [RowsRange UpperRange]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [binding [Binding RowsKnown]].
  rewrite RowsValue in Binding;injection Binding as <-.
  (* Views. *)
  apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment InputView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView)
    as [output_view [ViewBound [Element [Offset Strides]]]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values output=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  assert (InputArgument:argument_view values input=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  pose proof (tt_plan_sizes s upper rows SizeBound ltac:(lia)) as Sizes.
  destruct (tt_source_kernel_bytes syntax ids s parameters output cfg context Facts
    InputView OutputView ReadViews (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session)
    values entries output_view xview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tt_channels s))=(n*tt_channels s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  exists n,output_view,xview,allocation,final.
  split;[replace (Z.of_nat n) with rows by (unfold n;lia);exact RowsValue|].
  do 9 (split;[assumption|]).
  erewrite gt_reference_cells_ext;[exact Bytes|].
  intros index _;unfold tt_source_payload;rewrite (tt_source_word_index s cfg context _ _ index);reflexivity.
Qed.

(** ** The words a transpose stage writes *)
Open Scope Z_scope.
Lemma ttx_reference_cells_at : forall payload outputs cells i k,
  (forall o,List.length (payload o)=4%nat) -> In i outputs -> NoDup outputs -> (k<4)%nat ->
  warp_fold_reference_cells payload outputs cells (4*Z.of_nat i+Z.of_nat k)=nth_error (payload i) k.
Proof.
  intros payload outputs cells i k Length;induction outputs as [|o older IH];intros Member Distinct K;[contradiction|].
  cbn [warp_fold_reference_cells];unfold write_bytes;rewrite Length.
  inversion Distinct as [|? ? Fresh Rest];subst.
  destruct (Nat.eq_dec o i) as [->|Different].
  - replace ((4*Z.of_nat i <=? 4*Z.of_nat i+Z.of_nat k) && (4*Z.of_nat i+Z.of_nat k <? 4*Z.of_nat i+Z.of_nat 4)) with true
      by (symmetry;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia).
    f_equal;lia.
  - replace ((4*Z.of_nat o <=? 4*Z.of_nat i+Z.of_nat k) && (4*Z.of_nat i+Z.of_nat k <? 4*Z.of_nat o+Z.of_nat 4)) with false.
    + apply IH;[destruct Member as [E|M];[contradiction|exact M]|exact Rest|exact K].
    + symmetry;apply Bool.andb_false_iff;destruct (Nat.lt_ge_cases o i);[right;apply Z.ltb_ge|left;apply Z.leb_gt];lia.
Qed.

(** A word a unit-stride FP32 view at offset 0 loads is the decoding of the four bytes at [4*i]. *)
Lemma ttx_load_bytes : forall iw cfg ctx (memory:byte_memory) d a i raw bs,
  memory (view_allocation d)=Some a -> view_element d=Store32 -> view_offset d=0 -> view_strides d=[1] ->
  List.length bs=4%nat -> Forall byte_valid bs ->
  (forall k,(k<4)%nat -> allocation_cells a (4*i+Z.of_nat k)=nth_error bs k) ->
  eval_runtime_memref_load iw cfg ctx memory (FloatingMemrefBinding Binary32 d) [Bits Index i]=
    Returned (FloatingBinding (FloatBits Binary32 raw)) ->
  raw=normalize_bits iw (storage_type Store32) (decode_integer (config_byte_order cfg) bs).
Proof.
  intros iw cfg ctx memory d a i raw bs Present Element Offset Strides Length Valid Cells Load.
  destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ Load) as [raw' [Same [_ Typed]]].
  injection Same as <-.
  unfold eval_memref_load in Typed.
  destruct (admit_descriptor _ _ _ _) as [[]|r| |r|r];cbn [bind_execution] in Typed;try discriminate.
  unfold resolve_memref_access in Typed;cbn [decode_indices] in Typed.
  destruct (value_wfb iw (Bits Index i));[|discriminate].
  destruct (indices_check _ _);[|discriminate].
  destruct (nonnegative_indexb _ _);[|discriminate].
  cbn [bind_execution] in Typed.
  unfold memref_byte_offset in Typed;rewrite Element,Offset,Strides in Typed;cbn [dot_indices] in Typed.
  replace (Z.of_nat (storage_bytes Store32)*(0+(i*1+0))) with (4*i) in Typed by (change (storage_bytes Store32) with 4%nat;lia).
  unfold eval_byte_load in Typed;rewrite Present in Typed.
  destruct (allocation_validb _ _);[|discriminate].
  destruct (byte_access_check _ _ _ _ _ _);[|discriminate].
  replace (storage_bytes Store32) with (List.length bs) in Typed by (rewrite Length;reflexivity).
  rewrite read_bytes_from_lookup in Typed.
  - cbn [bind_execution] in Typed;injection Typed as Typed;unfold make_bits in Typed;exact (eq_sym Typed).
  - exact Valid.
  - intros k b At;assert (K:(k<4)%nat) by (rewrite <-Length;apply nth_error_Some;rewrite At;discriminate).
    rewrite (Cells k K);exact At.
Qed.

(** Every word of the output view below [rows*C] is [tf32-rna/v1] of an input word; it is in range when every
    rounded input word is. A word that does not load reads as [+0]. *)
Lemma ttx_written_in_range : forall cfg context (memory:byte_memory) allocation d s X n i,
  memory (view_allocation d)=Some allocation -> view_element d=Store32 -> view_offset d=0 -> view_strides d=[1] ->
  tt_rounded s=true -> tc_words_valid X ->
  (forall j,wcf_wordb (tf32_rna_word (X j))=true) -> (i<n*tt_channels s)%nat ->
  wcf_wordb (tc_load_word cfg context (subgroup_output_memory memory (view_allocation d) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32 (tt_staged s X (tt_input_index s index)))
      (seq 0 (n*tt_channels s)) (allocation_cells allocation))) d (Z.of_nat i))=true.
Proof.
  intros cfg context memory allocation d s X n i Present Element Offset Strides Rounded Valid Range I.
  unfold tc_load_word.
  destruct (eval_runtime_memref_load _ _ _ _ _ _) as [[value|view'|[format raw|format]|format view']| | | |] eqn:Load;
    try exact wcf_zero.
  destruct format;try exact wcf_zero.
  set (word:=tt_staged s X (tt_input_index s i)).
  assert (WordValid:0<=word<2^32).
  { unfold word,tt_staged,tt_value;rewrite Rounded;pose proof (tf32_rna_word_valid _ (Valid (tt_input_index s i))) as V.
    unfold floating_raw_valid in V;cbn in V;exact V. }
  set (cells:=warp_fold_reference_cells _ _ _) in Load.
  assert (Mem:subgroup_output_memory memory (view_allocation d) allocation cells (view_allocation d)=
    Some (with_cells allocation cells)) by (unfold subgroup_output_memory;apply replace_allocation_same).
  assert (Raw:raw=normalize_bits Index64 (storage_type Store32)
    (decode_integer (config_byte_order cfg) (encode_integer (config_byte_order cfg) Store32 word))).
  { apply (ttx_load_bytes Index64 cfg (execution_access_context context) _ d _ (Z.of_nat i) raw _ Mem Element Offset Strides
      (encode_integer_length (config_byte_order cfg) Store32 word) (encode_integer_valid _ _ _));[|exact Load].
    intros k K;cbn [allocation_cells with_cells];unfold cells.
    apply ttx_reference_cells_at;[intros o;exact (encode_integer_length _ Store32 _)|apply in_seq;lia|apply seq_NoDup|exact K]. }
  rewrite Raw.
  change (2^32) with 4294967296 in WordValid.
  rewrite (decode_encode_integer Index64) by (unfold value_well_formed;
    change (scalar_modulus Index64 (storage_type Store32)) with 4294967296;lia).
  rewrite normalize_bits_small by (change (scalar_modulus Index64 (storage_type Store32)) with 4294967296;lia).
  unfold word,tt_staged,tt_value;rewrite Rounded;apply Range.
Qed.

(** ** The caller's premises on a view *)
Definition wcr_value_coversb (premises:list value_premise) position :=
  existsb (fun premise=>Nat.eqb (premise_argument premise) position && (premise_magnitude_power premise<=?wcf_premise_power))
    premises.
Definition wcr_normal_coversb (premises:list normal_premise) position :=
  existsb (fun premise=>Nat.eqb (normal_premise_argument premise) position) premises.
Lemma wcr_premised_rna : forall cfg context memory values vpremises npremises position view,
  value_premises_valid Index64 cfg (execution_access_context context) memory values vpremises ->
  normal_premises_valid Index64 cfg (execution_access_context context) memory values npremises ->
  wcr_value_coversb vpremises position=true -> wcr_normal_coversb npremises position=true ->
  argument_view values position=Some view ->
  forall j,wcf_wordb (tf32_rna_word (tc_view_words cfg context memory view j))=true.
Proof.
  intros cfg context memory values vpremises npremises position view VValid NValid VCovers NCovers View j.
  unfold wcr_value_coversb in VCovers;apply existsb_exists in VCovers as [vp [VMember VMatch]].
  apply Bool.andb_true_iff in VMatch as [VSame Power];apply Nat.eqb_eq in VSame;apply Z.leb_le in Power.
  unfold wcr_normal_coversb in NCovers;apply existsb_exists in NCovers as [np [NMember NSame]];apply Nat.eqb_eq in NSame.
  unfold value_premises_valid in VValid;rewrite Forall_forall in VValid.
  unfold normal_premises_valid in NValid;rewrite Forall_forall in NValid.
  destruct (VValid vp VMember) as [vview [VAt VWords]].
  destruct (NValid np NMember) as [nview [NAt NWords]].
  rewrite VSame,View in VAt;injection VAt as <-.
  rewrite NSame,View in NAt;injection NAt as <-.
  unfold tc_view_words;rewrite tc_load_word_premise.
  destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[|vm_compute;reflexivity].
  exact (wcf_premise_rna_in_range _ _ Power (VWords _ _ Word) (NWords _ _ Word)).
Qed.

(** ** Agreement of one allocation *)
Lemma ttx_agree_refl : forall (memory:byte_memory) id,one_allocation_agreement memory memory id.
Proof. intros memory id;unfold one_allocation_agreement;destruct (memory id);[apply allocation_equiv_refl|exact I]. Qed.
Lemma ttx_agree_sym : forall first second id,one_allocation_agreement first second id -> one_allocation_agreement second first id.
Proof.
  intros first second id Agree;unfold one_allocation_agreement in *.
  destruct (first id),(second id);try contradiction;[apply allocation_equiv_sym;exact Agree|exact I].
Qed.
Lemma ttx_agree_trans : forall first second third id,one_allocation_agreement first second id ->
  one_allocation_agreement second third id -> one_allocation_agreement first third id.
Proof.
  intros first second third id A B;unfold one_allocation_agreement in *.
  destruct (first id),(second id),(third id);try contradiction;[eapply allocation_equiv_trans;eassumption|exact I].
Qed.
Lemma ttx_equiv_agree : forall first second id,byte_memory_equiv first second -> one_allocation_agreement first second id.
Proof. intros first second id Equal;exact (Equal id). Qed.
Lemma ttx_caller_result_agree : forall values entries memory id allocation,listed_memory entries id=Some allocation ->
  one_allocation_agreement (caller_result (serial_input values entries) memory) memory id.
Proof.
  intros values entries memory id allocation Present.
  destruct (lookup_allocation_entry _ _ _ Present) as [entry [Member [Identity _]]].
  assert (Listed:existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries=true)
    by (apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity]).
  unfold one_allocation_agreement,caller_result;cbn [serial_input input_caller];rewrite Listed.
  destruct (memory id);[apply allocation_equiv_refl|exact I].
Qed.
Lemma ttx_refreshed_present : forall entries memory id allocation,listed_memory entries id=Some allocation ->
  exists actual,listed_memory (refreshed_entries memory entries) id=Some actual.
Proof. intros entries memory id allocation Present;rewrite refreshed_lookup,Present;eexists;reflexivity. Qed.
Lemma ttx_words_agree : forall cfg context first second d,one_allocation_agreement first second (view_allocation d) ->
  forall j,tc_view_words cfg context first d j=tc_view_words cfg context second d j.
Proof.
  intros cfg context first second d Agree j;unfold tc_view_words,tc_load_word.
  rewrite (runtime_load_one_allocation _ _ _ first second);[reflexivity|].
  intros view Layout;cbn in Layout;injection Layout as <-;exact Agree.
Qed.
Lemma ttx_load_agree : forall cfg context first second d index,one_allocation_agreement first second (view_allocation d) ->
  tc_load_word cfg context first d index=tc_load_word cfg context second d index.
Proof.
  intros cfg context first second d index Agree;unfold tc_load_word.
  rewrite (runtime_load_one_allocation _ _ _ first second);[reflexivity|].
  intros view Layout;cbn in Layout;injection Layout as <-;exact Agree.
Qed.

(** The source outcome of a stage is the caller-visible part of its evaluation. *)
Lemma ttx_outcome_execute : forall target component values entries final source,
  pipeline_component_callers target component values entries ->
  source_api_execute target (pipeline_session _ component)
    (initial_source_stage _ _ _ _ (session_admission _ (pipeline_session _ component))) values entries=Returned ([],final) ->
  pipeline_component_outcome target false component values entries source ->
  byte_memory_equiv (caller_result (serial_input values entries) final) source.
Proof.
  intros target component values entries final source Caller Execute Outcome.
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct Caller as [actual [caller [Equal [Contract Globals]]]];injection Equal as Values Entries;subst actual caller.
  unfold source_api_execute in Execute;rewrite Input in Execute.
  unfold source_api_run in Execute;cbn [initial_source_stage stage_checked] in Execute.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  exact (serial_stage_outcome_matches_evaluation _ _ _ _ _ _ _ _ _ _ _ Contract Globals Attached Execute Outcome).
Qed.

(** ** The checker of the prefix (extracted)
    The first two components are exact rounded transposes ([ttx_pipeline_recipe]); the third is a [wgmma]
    convolution stage ([wcr_conv_plan]) whose input and weight arguments are the transposes' outputs; the transposes
    read the caller arguments [x] and [w], each under a value premise of power at most 55 and a no-subnormal
    premise; the NHWC allocation is neither the KRSC one (the weight transpose does not overwrite the NHWC words)
    nor [w]'s (the input transpose does not overwrite the weight); and the transposes write every word the
    convolution reads: [wcf_input_words] and [wcf_weight_words] are at most [rows*C] of each transpose. *)
Open Scope nat_scope.
From Kcert.Analyses.tf32conv Require Import WgmmaConvFoldRecipe.
From Kcert.Emit Require Import WgmmaConvFoldPlan.
From Kcert.Analyses.numerics Require Import WgmmaFoldMachine WgmmaConvNumerics.
From Kcert.Numerics.output Require Import WgmmaConvFoldRefinement.

From Kcert.Analyses.tf32conv Require Import WgmmaPhaseStoreRecipe.
From Kcert.Numerics.output Require Import WgmmaPhaseStoreSource WgmmaPhaseStoreRefinement.
From Kcert.Emit Require Import WgmmaPhaseStorePrinter.
From Kcert.Analyses.tf32conv Require Import WgmmaConvMomentsRecipe.
From Kcert.Emit Require Import WgmmaConvMomentsPlan.
From Kcert.Numerics.output Require Import WgmmaConvMomentsRefinement.

Definition wpr_phase_plan target (component:source_mixed_pipeline_component target) :=
  match mixed_pipeline_wc_plan target component with
  | Some (plan,r)=>Some (wcp_shape plan,r)
  | None=>match mixed_pipeline_wci_plan target component with
    | Some (_,ir)=>let r:=tger_conv (wcir_ep ir) in Some (tgr_shape r,r)
    | None=>None end end.

Definition wcr_conv_plan target (component:source_mixed_pipeline_component target) : option (tg_shape*(nat*nat*nat)*bool) :=
  match wpr_phase_plan target component with
  | Some (s,r)=>Some (s,(tgr_input_position r,tgr_weight_position r,tgr_rows_position r),false)
  | None=>match mixed_pipeline_wce_plan target component with
    | Some (plan,r)=>Some (wcp_shape (wcep_conv plan),(tgr_input_position (tger_conv r),
        tgr_weight_position (tger_conv r),tgr_rows_position (tger_conv r)),false)
    | None=>match mixed_pipeline_wcm_plan target component with
      | Some (plan,r)=>Some (wcp_shape (wcmp_conv plan),(wcm_input_position r,wcm_weight_position r,wcm_images_position r),true)
      | None=>match mixed_pipeline_wcmm_plan target component with
        | Some (plan,r)=>Some (wcp_shape (wcmmp_conv plan),(wcmm_input_position r,wcmm_weight_position r,wcmm_rows_position r),
            false)
        | None=>None end end end end.

Definition wcr_machine_rows (folded:bool) s count :=
  if folded then count*tg_out_channels s else count.
Definition wcr_binding (bindings:list source_pipeline_argument) position : option nat :=
  match nth_error bindings position with Some (PipelineArgument argument)=>Some argument | _=>None end.
Definition wcr_rows (arguments:list runtime_binding) position : option nat :=
  match nth_error arguments position with Some (ScalarBinding (Bits Index rows))=>Some (Z.to_nat rows) | _=>None end.
Definition wcr_allocation values argument : option nat :=
  match argument_view values argument with Some view=>Some (view_allocation view) | None=>None end.

(** The checked transpose prefix, the convolution it covers, and the other stages. *)
Definition wcr_split target (components:list (source_mixed_pipeline_component target)) :=
  match components with
  | c0::c1::conv::rest=>Some (c0,c1,conv,rest)
  | _=>None end.

Definition wcr_prefix3_checkb target (components:list (source_mixed_pipeline_component target)) values
    (vpremises:list value_premise) (npremises:list normal_premise) : bool :=
  match wcr_split target components with
  | Some (c0,c1,c2,_)=>
    match mixed_pipeline_policy c0,mixed_pipeline_policy c1,
      ttx_pipeline_recipe target (mixed_pipeline_component c0),ttx_pipeline_recipe target (mixed_pipeline_component c1),
      wcr_conv_plan target c2 with
    | PipelineExactPolicy,PipelineExactPolicy,Some (_,_,s0,(in0,out0,r0)),Some (_,_,s1,(in1,out1,r1)),Some (s,(pin,pw,pr),folded)=>
      match wcr_binding (pipeline_arguments _ (mixed_pipeline_component c0)) in0,
        wcr_binding (pipeline_arguments _ (mixed_pipeline_component c0)) out0,
        wcr_binding (pipeline_arguments _ (mixed_pipeline_component c1)) in1,
        wcr_binding (pipeline_arguments _ (mixed_pipeline_component c1)) out1,
        wcr_binding (pipeline_arguments _ (mixed_pipeline_component c2)) pin,
        wcr_binding (pipeline_arguments _ (mixed_pipeline_component c2)) pw,
        bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c0)) values,
        bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c1)) values,
        bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c2)) values with
      | Some ax,Some an,Some aw,Some ak,Some an',Some ak',Some a0,Some a1,Some a2=>
        match wcr_allocation values an,wcr_allocation values ak,wcr_allocation values aw,
          wcr_rows a0 r0,wcr_rows a1 r1,wcr_rows a2 pr with
        | Some idn,Some idk,Some idw,Some rows0,Some rows1,Some rows=>
          Nat.eqb an an' && Nat.eqb ak ak' && negb (Nat.eqb idn idk) && negb (Nat.eqb idw idn) &&
          wcr_value_coversb vpremises ax && wcr_normal_coversb npremises ax &&
          wcr_value_coversb vpremises aw && wcr_normal_coversb npremises aw &&
          Nat.leb (wcf_input_words s (wcr_machine_rows folded s rows)) (rows0*tt_channels s0) && Nat.leb (wcf_weight_words s) (rows1*tt_channels s1)
        | _,_,_,_,_,_=>false end
      | _,_,_,_,_,_,_,_,_=>false end
    | _,_,_,_,_=>false end
  | _=>false end.

Lemma wcr_prefix3_checkb_sound : forall target (c0 c1 c2:source_mixed_pipeline_component target) rest values vpremises npremises,
  wcr_prefix3_checkb target (c0::c1::c2::rest) values vpremises npremises=true ->
  let b0:=pipeline_arguments _ (mixed_pipeline_component c0) in
  let b1:=pipeline_arguments _ (mixed_pipeline_component c1) in
  let b2:=pipeline_arguments _ (mixed_pipeline_component c2) in
  exists sy0 i0 s0 in0 out0 r0 sy1 i1 s1 in1 out1 r1 s pin pw pr folded ax an aw ak a0 a1 a2 idn idk idw rows0 rows1 rows,
  mixed_pipeline_policy c0=PipelineExactPolicy /\ mixed_pipeline_policy c1=PipelineExactPolicy /\
  ttx_pipeline_recipe target (mixed_pipeline_component c0)=Some (sy0,i0,s0,(in0,out0,r0)) /\
  ttx_pipeline_recipe target (mixed_pipeline_component c1)=Some (sy1,i1,s1,(in1,out1,r1)) /\
  wcr_conv_plan target c2=Some (s,(pin,pw,pr),folded) /\
  wcr_binding b0 in0=Some ax /\ wcr_binding b0 out0=Some an /\ wcr_binding b1 in1=Some aw /\ wcr_binding b1 out1=Some ak /\
  wcr_binding b2 pin=Some an /\ wcr_binding b2 pw=Some ak /\
  bind_pipeline_arguments b0 values=Some a0 /\ bind_pipeline_arguments b1 values=Some a1 /\
  bind_pipeline_arguments b2 values=Some a2 /\
  wcr_allocation values an=Some idn /\ wcr_allocation values ak=Some idk /\ wcr_allocation values aw=Some idw /\
  wcr_rows a0 r0=Some rows0 /\ wcr_rows a1 r1=Some rows1 /\ wcr_rows a2 pr=Some rows /\
  idn<>idk /\ idw<>idn /\
  wcr_value_coversb vpremises ax=true /\ wcr_normal_coversb npremises ax=true /\
  wcr_value_coversb vpremises aw=true /\ wcr_normal_coversb npremises aw=true /\
  wcf_input_words s (wcr_machine_rows folded s rows)<=rows0*tt_channels s0 /\ wcf_weight_words s<=rows1*tt_channels s1.
Proof.
  intros target c0 c1 c2 rest values vpremises npremises Check b0 b1 b2;unfold wcr_prefix3_checkb in Check;cbn [wcr_split] in Check.
  destruct (mixed_pipeline_policy c0) eqn:P0;try discriminate.
  destruct (mixed_pipeline_policy c1) eqn:P1;try discriminate.
  destruct (ttx_pipeline_recipe target (mixed_pipeline_component c0)) as [[[[sy0 i0] s0] [[in0 out0] r0]]|] eqn:R0;
    [|discriminate].
  destruct (ttx_pipeline_recipe target (mixed_pipeline_component c1)) as [[[[sy1 i1] s1] [[in1 out1] r1]]|] eqn:R1;
    [|discriminate].
  destruct (wcr_conv_plan target c2) as [[[s [[pin pw] pr]] folded]|] eqn:Plan;[|discriminate].
  fold b0 b1 b2 in Check.
  destruct (wcr_binding b0 in0) as [ax|] eqn:Bx;[|discriminate].
  destruct (wcr_binding b0 out0) as [an|] eqn:Bn;[|discriminate].
  destruct (wcr_binding b1 in1) as [aw|] eqn:Bw;[|discriminate].
  destruct (wcr_binding b1 out1) as [ak|] eqn:Bk;[|discriminate].
  destruct (wcr_binding b2 pin) as [an'|] eqn:Bn';[|discriminate].
  destruct (wcr_binding b2 pw) as [ak'|] eqn:Bk';[|discriminate].
  destruct (bind_pipeline_arguments b0 values) as [a0|] eqn:A0;[|discriminate].
  destruct (bind_pipeline_arguments b1 values) as [a1|] eqn:A1;[|discriminate].
  destruct (bind_pipeline_arguments b2 values) as [a2|] eqn:A2;[|discriminate].
  destruct (wcr_allocation values an) as [idn|] eqn:In;[|discriminate].
  destruct (wcr_allocation values ak) as [idk|] eqn:Ik;[|discriminate].
  destruct (wcr_allocation values aw) as [idw|] eqn:Iw;[|discriminate].
  destruct (wcr_rows a0 r0) as [rows0|] eqn:Rows0;[|discriminate].
  destruct (wcr_rows a1 r1) as [rows1|] eqn:Rows1;[|discriminate].
  destruct (wcr_rows a2 pr) as [rows|] eqn:Rows;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Check.
  destruct Check as [[[[[[[[[Sn Sk] Dnk] Dwn] Vx] Nx] Vw] Nw] Cx] Cw].
  apply Nat.eqb_eq in Sn,Sk;subst an' ak'.
  apply Bool.negb_true_iff,Nat.eqb_neq in Dnk,Dwn;apply Nat.leb_le in Cx,Cw.
  exists sy0,i0,s0,in0,out0,r0,sy1,i1,s1,in1,out1,r1,s,pin,pw,pr,folded,ax,an,aw,ak,a0,a1,a2,idn,idk,idw,rows0,rows1,rows.
  repeat split;assumption.
Qed.

Lemma wcr_bind_nth : forall bindings values args position argument,
  bind_pipeline_arguments bindings values=Some args -> wcr_binding bindings position=Some argument ->
  nth_error args position=nth_error values argument.
Proof.
  induction bindings as [|binding rest IH];intros values args position argument Bound Binding.
  - unfold wcr_binding in Binding;destruct position;discriminate.
  - cbn [bind_pipeline_arguments] in Bound.
    destruct (match binding with PipelineArgument p=>nth_error values p | PipelineIndex v=>Some (ScalarBinding (Bits Index v)) end)
      as [value|] eqn:Value;[|discriminate].
    destruct (bind_pipeline_arguments rest values) as [following|] eqn:Following;[|discriminate].
    injection Bound as <-.
    destruct position as [|position];unfold wcr_binding in Binding;cbn [nth_error] in Binding|-*.
    + destruct binding as [p|v];[|discriminate];injection Binding as <-;symmetry;exact Value.
    + apply (IH values following position argument Following);unfold wcr_binding;exact Binding.
Qed.
Lemma wcr_bind_view : forall bindings values args position argument,
  bind_pipeline_arguments bindings values=Some args -> wcr_binding bindings position=Some argument ->
  argument_view args position=argument_view values argument.
Proof. intros;unfold argument_view;erewrite wcr_bind_nth;[reflexivity|eassumption|eassumption]. Qed.
Lemma wcr_allocation_view : forall values argument id,wcr_allocation values argument=Some id ->
  exists view,argument_view values argument=Some view /\ view_allocation view=id.
Proof.
  intros values argument id Found;unfold wcr_allocation in Found.
  destruct (argument_view values argument) as [view|];[injection Found as <-;exists view;split;reflexivity|discriminate].
Qed.
Lemma wcr_rows_value : forall args position rows found,
  nth_error args position=Some (ScalarBinding (Bits Index (Z.of_nat rows))) -> wcr_rows args position=Some found -> found=rows.
Proof. intros args position rows found At Found;unfold wcr_rows in Found;rewrite At in Found;injection Found as <-;lia. Qed.

(** ** What the convolution reads *)
Definition wcr_reads_with folded target s (pin pw pr:nat) values entries : Prop :=
  forall rows xview wview,nth_error values pr=Some (ScalarBinding (Bits Index (Z.of_nat rows))) ->
  argument_view values pin=Some xview -> argument_view values pw=Some wview ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  wcf_words_below (wcf_weight_words s) (tc_view_words cfg context memory wview) /\
  wcf_words_below (wcf_input_words s (wcr_machine_rows folded s rows)) (tc_view_words cfg context memory xview).

Definition wcr_reads_in_range := wcr_reads_with false.

(** After the two transposes, every word the convolution reads is in range. *)
Theorem wcr_prefix3_reads : forall target (c0 c1 c2:source_mixed_pipeline_component target) rest values vpremises npremises
  a0 a1 a2 entries source0 middle0 source1 middle1 s pin pw pr folded,
  wcr_prefix3_checkb target (c0::c1::c2::rest) values vpremises npremises=true ->
  wcr_conv_plan target c2=Some (s,(pin,pw,pr),folded) ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c0)) values=Some a0 ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c1)) values=Some a1 ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c2)) values=Some a2 ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values vpremises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values npremises ->
  pipeline_component_callers target (mixed_pipeline_component c0) a0 entries ->
  pipeline_component_outcome target false (mixed_pipeline_component c0) a0 entries source0 ->
  byte_memory_equiv source0 middle0 -> memory_initialized_extension (listed_memory entries) middle0 ->
  pipeline_component_callers target (mixed_pipeline_component c1) a1 (refreshed_entries middle0 entries) ->
  pipeline_component_outcome target false (mixed_pipeline_component c1) a1 (refreshed_entries middle0 entries) source1 ->
  byte_memory_equiv source1 middle1 -> memory_initialized_extension (listed_memory (refreshed_entries middle0 entries)) middle1 ->
  wcr_reads_with folded target s pin pw pr a2 (refreshed_entries middle1 (refreshed_entries middle0 entries)).
Proof.
  intros target c0 c1 c2 rest values vpremises npremises a0 a1 a2 entries source0 middle0 source1 middle1 s pin pw pr folded
    Check Plan A0 A1 A2 VValid NValid Caller0 Source0 Equal0 Ext0 Caller1 Source1 Equal1 Ext1.
  set (entries1:=refreshed_entries middle0 entries) in *.
  set (entries2:=refreshed_entries middle1 entries1).
  destruct (wcr_prefix3_checkb_sound _ _ _ _ _ _ _ _ Check) as
    [sy0 [i0 [s0 [in0 [out0 [r0 [sy1 [i1 [s1 [in1 [out1 [r1 [s' [pin' [pw' [pr' [folded' [ax [an [aw [ak [a0' [a1' [a2' [idn [idk [idw [rows0 [rows1 [rowsc [_ [_ [R0 [R1 [Plan' [Bx [Bn [Bw [Bk [Bn2 [Bk2 [A0' [A1' [A2' [In [Ik [Iw [Rows0 [Rows1 [Rowsc [Dnk [Dwn [Vx [Nx [Vw [Nw [Cx Cw]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  rewrite Plan in Plan';injection Plan' as <- <- <- <- <-.
  rewrite A0 in A0';rewrite A1 in A1';rewrite A2 in A2';injection A0' as <-;injection A1' as <-;injection A2' as <-.
  destruct (wcr_allocation_view _ _ _ In) as [vn [Vn VnId]].
  destruct (wcr_allocation_view _ _ _ Ik) as [vk [Vk VkId]].
  destruct (wcr_allocation_view _ _ _ Iw) as [vw [Vw' VwId]].
  (* The input transpose. *)
  unfold ttx_pipeline_recipe in R0.
  destruct (contract_native_bound_plan Index64 _ _ (stage_source _ _ _ _ _ (pipeline_handle _ (mixed_pipeline_component c0))))
    as [sites0|] eqn:Sites0;[|discriminate].
  destruct (ttx_source_bytes _ _ _ _ _ _ _ _ _ _ _ _ R0 Sites0 (pipeline_component_input_check _ _ _ _ Caller0))
    as [n0 [ov0 [xv0 [al0 [f0 [RowsAt0 [XAt0 [OAt0 [El0 [Off0 [Str0 [Index [Rounded0 [Exec0 [Present0 Bytes0]]]]]]]]]]]]]]].
  rewrite (wcr_bind_view _ _ _ _ _ A0 Bn),Vn in OAt0;injection OAt0 as <-.
  rewrite (wcr_bind_view _ _ _ _ _ A0 Bx) in XAt0.
  pose proof (wcr_rows_value _ _ _ _ RowsAt0 Rows0) as ->.
  pose proof (ttx_outcome_execute _ _ _ _ _ _ Caller0 Exec0 Source0) as Out0.
  (* The weight transpose. *)
  unfold ttx_pipeline_recipe in R1.
  destruct (contract_native_bound_plan Index64 _ _ (stage_source _ _ _ _ _ (pipeline_handle _ (mixed_pipeline_component c1))))
    as [sites1|] eqn:Sites1;[|discriminate].
  destruct (ttx_source_bytes _ _ _ _ _ _ _ _ _ _ _ _ R1 Sites1 (pipeline_component_input_check _ _ _ _ Caller1))
    as [n1 [ov1 [xv1 [al1 [f1 [RowsAt1 [XAt1 [OAt1 [El1 [Off1 [Str1 [_ [Rounded1 [Exec1 [Present1 Bytes1]]]]]]]]]]]]]]].
  rewrite (wcr_bind_view _ _ _ _ _ A1 Bk),Vk in OAt1;injection OAt1 as <-.
  rewrite (wcr_bind_view _ _ _ _ _ A1 Bw),Vw' in XAt1;injection XAt1 as <-.
  pose proof (wcr_rows_value _ _ _ _ RowsAt1 Rows1) as ->.
  pose proof (ttx_outcome_execute _ _ _ _ _ _ Caller1 Exec1 Source1) as Out1.
  rewrite Index in VValid,NValid.
  set (cfg:=source_contract_memory target) in *;set (context:=source_subgroup_context target) in *.
  set (cells0:=warp_fold_reference_cells _ _ (allocation_cells al0)) in Bytes0.
  set (cells1:=warp_fold_reference_cells _ _ (allocation_cells al1)) in Bytes1.
  set (written0:=subgroup_output_memory (listed_memory entries) (view_allocation vn) al0 cells0) in Bytes0.
  set (written1:=subgroup_output_memory (listed_memory entries1) (view_allocation vk) al1 cells1) in Bytes1.
  (* The memory the convolution reads agrees with the weight transpose's writes at every allocation, and with
     the input transpose's writes at the NHWC allocation. *)
  assert (Step1:forall id,(exists a,listed_memory entries1 id=Some a) ->
    one_allocation_agreement (listed_memory entries2) written1 id).
  { intros id [a Listed].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,refreshed_memory_equiv,Ext1|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Equal1|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Out1|].
    eapply ttx_agree_trans;[eapply ttx_caller_result_agree,Listed|].
    apply ttx_equiv_agree,Bytes1. }
  assert (Step0:forall id,(exists a,listed_memory entries id=Some a) ->
    one_allocation_agreement (listed_memory entries1) written0 id).
  { intros id [a Listed].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,refreshed_memory_equiv,Ext0|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Equal0|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Out0|].
    eapply ttx_agree_trans;[eapply ttx_caller_result_agree,Listed|].
    apply ttx_equiv_agree,Bytes0. }
  (* The weight transpose read the caller's weight words. *)
  assert (W1:forall j,tc_view_words cfg context (listed_memory entries1) vw j=tc_view_words cfg context (listed_memory entries) vw j).
  { apply ttx_words_agree.
    destruct (listed_memory entries (view_allocation vw)) as [a|] eqn:Listed.
    - eapply ttx_agree_trans;[apply Step0;exists a;exact Listed|].
      apply ttx_agree_sym,subgroup_output_memory_inputs;rewrite VwId,VnId;exact Dwn.
    - unfold one_allocation_agreement,entries1;rewrite refreshed_lookup;try rewrite Listed;cbn;exact I. }
  intros rows xview wview RowsAt XAt WAt;cbv zeta.
  pose proof (wcr_rows_value _ _ _ _ RowsAt Rowsc) as ->.
  rewrite (wcr_bind_view _ _ _ _ _ A2 Bn2),Vn in XAt;injection XAt as <-.
  rewrite (wcr_bind_view _ _ _ _ _ A2 Bk2),Vk in WAt;injection WAt as <-.
  destruct (ttx_refreshed_present _ middle0 _ _ Present0) as [al0' Present0'].
  split;intros i I.
  - (* the KRSC words *)
    unfold tc_view_words;rewrite (ttx_load_agree _ _ _ written1 _ _ (Step1 _ (ex_intro _ _ Present1))).
    apply ttx_written_in_range;try assumption;[intros j;apply tc_load_word_valid| |lia].
    intros j;rewrite W1.
    exact (wcr_premised_rna cfg context _ values vpremises npremises aw vw VValid NValid Vw Nw Vw' j).
  - (* the NHWC words *)
    unfold tc_view_words.
    rewrite (ttx_load_agree _ _ _ written1 _ _ (Step1 _ (ex_intro _ _ Present0'))).
    rewrite <-(ttx_load_agree _ _ (listed_memory entries1) written1 _ _).
    2:{ apply subgroup_output_memory_inputs;rewrite VnId,VkId;exact Dnk. }
    rewrite (ttx_load_agree _ _ _ written0 _ _ (Step0 _ (ex_intro _ _ Present0))).
    apply ttx_written_in_range;try assumption;[intros j;apply tc_load_word_valid| |lia].
    exact (wcr_premised_rna cfg context _ values vpremises npremises ax xv0 VValid NValid Vx Nx XAt0).
Qed.

(** ** The composed pipeline theorem
    [wcr_stages3 stage components] is the pipeline's declared stages with the third one's relation strengthened by
    [wcr_reads_in_range]: the words it reads are in range. With [wc_stage_relation] (or [wce_stage_relation]) that
    discharges [wc_stage_precondition] ([wcr_wc_relation_discharged], [wcr_wce_relation_discharged]). *)
Definition wcr_stage target (stage:mixed_pipeline_stage target) (component:source_mixed_pipeline_component target) :
    mixed_pipeline_stage target :=
  match wcr_conv_plan target component with
  | Some (s,(pin,pw,pr),folded)=>{|mixed_stage_component:=mixed_stage_component stage;mixed_stage_result:=mixed_stage_result stage;
      mixed_stage_relation:=fun values entries source result=>mixed_stage_relation stage values entries source result /\
        wcr_reads_with folded target s pin pw pr values entries;
      mixed_stage_condition:=mixed_stage_condition stage|}
  | None=>stage end.
Definition wcr_stages3 target (stage:source_mixed_pipeline_component target->mixed_pipeline_stage target)
    (components:list (source_mixed_pipeline_component target)) : list (mixed_pipeline_stage target) :=
  match wcr_split target components with
  | Some (c0,c1,c2,rest)=>stage c0::stage c1::wcr_stage target (stage c2) c2::map stage rest
  | None=>map stage components end.

Lemma wcr_chain_inv : forall target stage rest arguments following entries memory,
  mixed_pipeline_chain target (stage::rest) (arguments::following) entries memory ->
  exists source middle,pipeline_component_callers target (mixed_stage_component stage) arguments entries /\
    pipeline_component_outcome target false (mixed_stage_component stage) arguments entries source /\
    mixed_stage_relation stage arguments entries source middle /\
    memory_initialized_extension (listed_memory entries) middle /\
    mixed_pipeline_chain target rest following (refreshed_entries middle entries) memory.
Proof. intros target stage rest arguments following entries memory Chain;inversion Chain;subst;eauto 10. Qed.

(** Every chain of the declared stages is a chain of the strengthened stages, for any stage map that declares the
    exact components as exact stages. *)
Theorem wcr_chain3_discharged : forall target (stage:source_mixed_pipeline_component target->mixed_pipeline_stage target)
  components values vpremises npremises arguments entries memory,
  (forall component,mixed_pipeline_policy component=PipelineExactPolicy ->
    stage component=exact_mixed_stage target (mixed_pipeline_component component)) ->
  source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments ->
  wcr_prefix3_checkb target components values vpremises npremises=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values vpremises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values npremises ->
  mixed_pipeline_chain target (map stage components) arguments entries memory ->
  mixed_pipeline_chain target (wcr_stages3 target stage components) arguments entries memory.
Proof.
  intros target stage components values vpremises npremises arguments entries memory Exact Arguments Prefix VValid NValid
    Chain.
  destruct components as [|c0 [|c1 [|c2 rest]]];try (cbn in Prefix;discriminate).
  pose proof Prefix as Facts.
  apply wcr_prefix3_checkb_sound in Facts.
  destruct Facts as
    [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [s [pin [pw [pr [folded [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [P0 [P1 [_ [_ [Plan _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  cbn [map source_pipeline_arguments] in Arguments.
  destruct (bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c0)) values) as [a0|] eqn:A0;
    [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c1)) values) as [a1|] eqn:A1;
    [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c2)) values) as [a2|] eqn:A2;
    [|discriminate].
  destruct (source_pipeline_arguments target (map mixed_pipeline_component rest) values) as [following|];[|discriminate].
  injection Arguments as <-.
  cbn [map] in Chain.
  destruct (wcr_chain_inv _ _ _ _ _ _ _ Chain) as [source0 [middle0 [Caller0 [Source0 [Rel0 [Ext0 Chain1]]]]]].
  destruct (wcr_chain_inv _ _ _ _ _ _ _ Chain1) as [source1 [middle1 [Caller1 [Source1 [Rel1 [Ext1 Chain2]]]]]].
  destruct (wcr_chain_inv _ _ _ _ _ _ _ Chain2) as [source2 [middle2 [Caller2 [Source2 [Rel2 [Ext2 Chain3]]]]]].
  cbn [wcr_stages3 wcr_split].
  apply (MixedChainStep target _ _ _ _ _ source0 middle0);[exact Caller0|exact Source0|exact Rel0|exact Ext0|].
  apply (MixedChainStep target _ _ _ _ _ source1 middle1);[exact Caller1|exact Source1|exact Rel1|exact Ext1|].
  unfold wcr_stage;rewrite Plan.
  apply (MixedChainStep target _ _ _ _ _ source2 middle2);[exact Caller2|exact Source2| |exact Ext2|exact Chain3].
  cbn [mixed_stage_relation];split;[exact Rel2|].
  rewrite (Exact c0 P0) in Caller0,Source0,Rel0;rewrite (Exact c1 P1) in Caller1,Source1,Rel1.
  cbn [mixed_stage_component mixed_stage_relation exact_mixed_stage] in Caller0,Source0,Rel0,Caller1,Source1,Rel1.
  exact (wcr_prefix3_reads target c0 c1 c2 rest values vpremises npremises a0 a1 a2 entries source0 middle0 source1 middle1
    s pin pw pr folded Prefix Plan A0 A1 A2 VValid NValid Caller0 Source0 Rel0 Ext0 Caller1 Source1 Rel1 Ext1).
Qed.

Lemma wcr_exact_profile : forall mparams params wnative native target (component:source_mixed_pipeline_component target),
  mixed_pipeline_policy component=PipelineExactPolicy ->
  mixed_pipeline_stage_profile mparams params wnative native target component=exact_mixed_stage target (mixed_pipeline_component component).
Proof.
  intros mparams params wnative native target component Policy.
  unfold mixed_pipeline_stage_profile,mixed_pipeline_wp_plan,mixed_pipeline_wc_plan,mixed_pipeline_wpi_plan,
    mixed_pipeline_wce_plan,mixed_pipeline_wcm_plan,mixed_pipeline_wpe_plan,mixed_pipeline_wci_plan,mixed_pipeline_wcmm_plan,mixed_pipeline_ww_plan,mixed_pipeline_vps_plan,mixed_pipeline_stage_of_at;rewrite Policy;reflexivity.
Qed.
Lemma wcr_exact_at : forall params wnative native target (component:source_mixed_pipeline_component target),
  mixed_pipeline_policy component=PipelineExactPolicy ->
  mixed_pipeline_stage_at params wnative native target component=exact_mixed_stage target (mixed_pipeline_component component).
Proof.
  intros params wnative native target component Policy.
  unfold mixed_pipeline_stage_at,mixed_pipeline_wp_plan,mixed_pipeline_wc_plan,mixed_pipeline_wpi_plan,
    mixed_pipeline_wce_plan,mixed_pipeline_wcm_plan,mixed_pipeline_wpe_plan,mixed_pipeline_wci_plan,mixed_pipeline_wcmm_plan,mixed_pipeline_ww_plan,mixed_pipeline_vps_plan,mixed_pipeline_stage_of;rewrite Policy;reflexivity.
Qed.

(** ** An exact stage between the transposes and the convolution (#988: #17's anchor stage)
    The prefix may also be [t0; t1; m; conv]: [m] an exact stage every store of whose original source names a
    parameter view of an allocation other than the two transposes' outputs ([wcr_mid_frameb]). Its run then keeps
    those two allocations ([StoreViewFrame.region_store_frame]), so the words the convolution reads are the
    transposes' words, as in the three-stage prefix. *)
From Kcert.Analyses.execution Require Import StoreViewFrame.

Definition wcr_store_allowedb (params:list (nat*runtime_type)) (bindings:list source_pipeline_argument) values
    (forbidden:list nat) (view:nat) : bool :=
  match wf_parameter_position params view with
  | Some p=>match wcr_binding bindings p with
    | Some ai=>match wcr_allocation values ai with
      | Some id=>negb (existsb (Nat.eqb id) forbidden) | None=>false end
    | None=>false end
  | None=>false end.

Definition wcr_mid_frameb target (c0 c1 m:source_mixed_pipeline_component target) values : bool :=
  match mixed_pipeline_policy m,ttx_pipeline_recipe target (mixed_pipeline_component c0),
    ttx_pipeline_recipe target (mixed_pipeline_component c1) with
  | PipelineExactPolicy,Some (_,_,_,(_,out0,_)),Some (_,_,_,(_,out1,_))=>
    match wcr_binding (pipeline_arguments _ (mixed_pipeline_component c0)) out0,
      wcr_binding (pipeline_arguments _ (mixed_pipeline_component c1)) out1 with
    | Some an,Some ak=>match wcr_allocation values an,wcr_allocation values ak with
      | Some idn,Some idk=>
        let original:=source_api_native_origin target (pipeline_session _ (mixed_pipeline_component m)) in
        forallb (wcr_store_allowedb (subgroup_origin_parameters original) (pipeline_arguments _ (mixed_pipeline_component m))
          values [idn;idk]) (region_store_views (subgroup_origin_body original))
      | _,_=>false end
    | _,_=>false end
  | _,_,_=>false end.

(** The run of an exact source keeps every allocation that none of its stores names. *)
Lemma wcr_source_store_frame : forall target (session:source_session target) values entries final (allowed:nat->Prop),
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=
    Returned ([],final) ->
  let original:=source_api_native_origin target session in
  (forall view,In view (region_store_views (subgroup_origin_body original)) ->
    exists p descriptor,wf_parameter_position (subgroup_origin_parameters original) view=Some p /\
      argument_view values p=Some descriptor /\ allowed (view_allocation descriptor)) ->
  forall id,~allowed id -> final id=listed_memory entries id.
Proof.
  intros target session values entries final allowed Input Execute original Stores.
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [args| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned args) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [_ [Unique _]].
  assert (Env:parameter_environment (subgroup_origin_parameters original) values (argument_environment args))
    by (eapply attached_parameter_environment;[exact Unique|exact Attached]).
  change (eval_region_in_context (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _
    (serial_source_plan _ _ _ _ (session_admission _ session)))) (source_contract_index target)
    (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment args) (listed_memory entries)=Returned ([],final)) in Run.
  refine (region_store_frame _ _ _ _ _ _ _ _ allowed (listed_memory entries) (listed_memory entries) [] final _ _ Run);
    [|intros i _;reflexivity].
  intros view Member. destruct (Stores view Member) as [p [descriptor [Position [View Allowed]]]].
  destruct (wf_position_from_sound _ _ _ _ Position) as [_ [ty At]];rewrite Nat.sub_0_r in At.
  destruct (Env _ _ _ At) as [binding [Binding Known]].
  exists binding,descriptor. split;[exact Known|split;[|exact Allowed]].
  unfold argument_view in View;rewrite Binding in View.
  destruct binding;try discriminate;injection View as ->;reflexivity.
Qed.

(** The mid stage keeps the transposes' output allocations. *)
Lemma wcr_mid_frame : forall target (c0 c1 m:source_mixed_pipeline_component target) values a entries source middle,
  wcr_mid_frameb target c0 c1 m values=true ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component m)) values=Some a ->
  pipeline_component_callers target (mixed_pipeline_component m) a entries ->
  pipeline_component_outcome target false (mixed_pipeline_component m) a entries source ->
  byte_memory_equiv source middle -> memory_initialized_extension (listed_memory entries) middle ->
  exists an ak idn idk sy0 i0 s0 in0 out0 r0 sy1 i1 s1 in1 out1 r1,
    ttx_pipeline_recipe target (mixed_pipeline_component c0)=Some (sy0,i0,s0,(in0,out0,r0)) /\
    ttx_pipeline_recipe target (mixed_pipeline_component c1)=Some (sy1,i1,s1,(in1,out1,r1)) /\
    wcr_binding (pipeline_arguments _ (mixed_pipeline_component c0)) out0=Some an /\
    wcr_binding (pipeline_arguments _ (mixed_pipeline_component c1)) out1=Some ak /\
    wcr_allocation values an=Some idn /\ wcr_allocation values ak=Some idk /\
    forall id,(id=idn \/ id=idk) -> (exists al,listed_memory entries id=Some al) ->
      one_allocation_agreement (listed_memory (refreshed_entries middle entries)) (listed_memory entries) id.
Proof.
  intros target c0 c1 m values a entries source middle Check A Caller Source Rel Ext.
  unfold wcr_mid_frameb in Check.
  destruct (mixed_pipeline_policy m);try discriminate.
  destruct (ttx_pipeline_recipe target (mixed_pipeline_component c0)) as [[[[sy0 i0] s0] [[in0 out0] r0]]|] eqn:R0;
    [|discriminate].
  destruct (ttx_pipeline_recipe target (mixed_pipeline_component c1)) as [[[[sy1 i1] s1] [[in1 out1] r1]]|] eqn:R1;
    [|discriminate].
  destruct (wcr_binding _ out0) as [an|] eqn:Bn;[|discriminate].
  destruct (wcr_binding _ out1) as [ak|] eqn:Bk;[|discriminate].
  destruct (wcr_allocation values an) as [idn|] eqn:In;[|discriminate].
  destruct (wcr_allocation values ak) as [idk|] eqn:Ik;[|discriminate].
  exists an,ak,idn,idk,sy0,i0,s0,in0,out0,r0,sy1,i1,s1,in1,out1,r1.
  do 6 (split;[first [reflexivity|assumption]|]).
  intros id Watched [al Listed].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof (ttx_outcome_execute _ _ _ _ _ _ Caller Execute Source) as Out.
  assert (Keep:final id=listed_memory entries id).
  { apply (wcr_source_store_frame target _ a entries final (fun id=>id<>idn /\ id<>idk) Input Execute).
    - intros view Member. rewrite forallb_forall in Check. specialize (Check view Member).
      unfold wcr_store_allowedb in Check.
      destruct (wf_parameter_position _ view) as [p|] eqn:Position;[|discriminate].
      destruct (wcr_binding _ p) as [ai|] eqn:Bi;[|discriminate].
      destruct (wcr_allocation values ai) as [idv|] eqn:Iv;[|discriminate].
      destruct (wcr_allocation_view _ _ _ Iv) as [descriptor [V VId]].
      exists p,descriptor. split;[reflexivity|split].
      + rewrite (wcr_bind_view _ _ _ _ _ A Bi). exact V.
      + rewrite VId. cbn [existsb] in Check. apply Bool.negb_true_iff,Bool.orb_false_iff in Check as [N Rest].
        apply Bool.orb_false_iff in Rest as [K _]. apply Nat.eqb_neq in N,K. split;assumption.
    - intros [N K]. destruct Watched;contradiction. }
  eapply ttx_agree_trans;[apply ttx_equiv_agree,refreshed_memory_equiv,Ext|].
  eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Rel|].
  eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Out|].
  eapply ttx_agree_trans;[eapply ttx_caller_result_agree,Listed|].
  unfold one_allocation_agreement;rewrite Keep;apply ttx_agree_refl.
Qed.

Definition wcr_mid_checkb target (components:list (source_mixed_pipeline_component target)) values
    (vpremises:list value_premise) (npremises:list normal_premise) : bool :=
  match components with
  | c0::c1::m::c3::rest=>wcr_prefix3_checkb target (c0::c1::c3::rest) values vpremises npremises &&
      wcr_mid_frameb target c0 c1 m values
  | _=>false end.

(** After the two transposes and the mid stage, every word the convolution reads is in range. *)
Theorem wcr_mid_reads : forall target (c0 c1 m c3:source_mixed_pipeline_component target) rest values vpremises npremises
  a0 a1 am a3 entries source0 middle0 source1 middle1 sourcem middlem s pin pw pr folded,
  wcr_mid_checkb target (c0::c1::m::c3::rest) values vpremises npremises=true ->
  wcr_conv_plan target c3=Some (s,(pin,pw,pr),folded) ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c0)) values=Some a0 ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c1)) values=Some a1 ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component m)) values=Some am ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c3)) values=Some a3 ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values vpremises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values npremises ->
  pipeline_component_callers target (mixed_pipeline_component c0) a0 entries ->
  pipeline_component_outcome target false (mixed_pipeline_component c0) a0 entries source0 ->
  byte_memory_equiv source0 middle0 -> memory_initialized_extension (listed_memory entries) middle0 ->
  pipeline_component_callers target (mixed_pipeline_component c1) a1 (refreshed_entries middle0 entries) ->
  pipeline_component_outcome target false (mixed_pipeline_component c1) a1 (refreshed_entries middle0 entries) source1 ->
  byte_memory_equiv source1 middle1 -> memory_initialized_extension (listed_memory (refreshed_entries middle0 entries)) middle1 ->
  let entries2:=refreshed_entries middle1 (refreshed_entries middle0 entries) in
  pipeline_component_callers target (mixed_pipeline_component m) am entries2 ->
  pipeline_component_outcome target false (mixed_pipeline_component m) am entries2 sourcem ->
  byte_memory_equiv sourcem middlem -> memory_initialized_extension (listed_memory entries2) middlem ->
  wcr_reads_with folded target s pin pw pr a3 (refreshed_entries middlem entries2).
Proof.
  intros target c0 c1 m c3 rest values vpremises npremises a0 a1 am a3 entries source0 middle0 source1 middle1 sourcem middlem
    s pin pw pr folded Check Plan A0 A1 Am A3 VValid NValid Caller0 Source0 Equal0 Ext0 Caller1 Source1 Equal1 Ext1 entries2
    Callerm Sourcem Equalm Extm.
  unfold wcr_mid_checkb in Check. apply Bool.andb_true_iff in Check as [Three Mid].
  pose proof (wcr_prefix3_reads target c0 c1 c3 rest values vpremises npremises a0 a1 a3 entries source0 middle0 source1 middle1
    s pin pw pr folded Three Plan A0 A1 A3 VValid NValid Caller0 Source0 Equal0 Ext0 Caller1 Source1 Equal1 Ext1) as Reads.
  fold entries2 in Reads.
  destruct (wcr_prefix3_checkb_sound _ _ _ _ _ _ _ _ Three) as
    [sy0 [i0 [s0 [in0 [out0 [r0 [sy1 [i1 [s1 [in1 [out1 [r1 [s' [pin' [pw' [pr' [folded' [ax [an [aw [ak [a0' [a1' [a3' [idn [idk [idw [rows0 [rows1 [rowsc [_ [_ [R0 [R1 [Plan' [Bx [Bn [Bw [Bk [Bn2 [Bk2 [A0' [A1' [A3' [In [Ik [Iw [Rows0 [Rows1 [Rowsc _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  rewrite Plan in Plan';injection Plan' as <- <- <- <- <-.
  rewrite A3 in A3';injection A3' as <-.
  destruct (wcr_mid_frame target c0 c1 m values am entries2 sourcem middlem Mid Am Callerm Sourcem Equalm Extm)
    as [an' [ak' [idn' [idk' [sy0' [i0' [s0' [in0' [out0' [r0' [sy1' [i1' [s1' [in1' [out1' [r1'
      [R0' [R1' [Bn' [Bk' [In' [Ik' Keep]]]]]]]]]]]]]]]]]]]]]].
  rewrite R0 in R0';injection R0' as <- <- <- <- <- <-. rewrite R1 in R1';injection R1' as <- <- <- <- <- <-.
  rewrite Bn in Bn';injection Bn' as <-. rewrite Bk in Bk';injection Bk' as <-.
  rewrite In in In';injection In' as <-. rewrite Ik in Ik';injection Ik' as <-.
  intros rows xview wview RowsAt XAt WAt.
  destruct (Reads rows xview wview RowsAt XAt WAt) as [WR XR].
  destruct (wcr_allocation_view _ _ _ In) as [vn [Vn VnId]].
  destruct (wcr_allocation_view _ _ _ Ik) as [vk [Vk VkId]].
  rewrite (wcr_bind_view _ _ _ _ _ A3 Bn2),Vn in XAt;injection XAt as <-.
  rewrite (wcr_bind_view _ _ _ _ _ A3 Bk2),Vk in WAt;injection WAt as <-.
  assert (Agree:forall v,(view_allocation v=idn \/ view_allocation v=idk) ->
    forall j,tc_view_words (source_contract_memory target) (source_subgroup_context target)
      (listed_memory (refreshed_entries middlem entries2)) v j=
    tc_view_words (source_contract_memory target) (source_subgroup_context target) (listed_memory entries2) v j).
  { intros v Which j. apply ttx_words_agree.
    destruct (listed_memory entries2 (view_allocation v)) as [al|] eqn:Listed.
    - apply Keep;[exact Which|exists al;exact Listed].
    - unfold one_allocation_agreement. rewrite refreshed_lookup,Listed. cbn. exact I. }
  cbv zeta. split;intros i I.
  - rewrite (Agree vk (or_intror VkId)). exact (WR i I).
  - rewrite (Agree vn (or_introl VnId)). exact (XR i I).
Qed.

(** The stages with the convolution after the mid stage strengthened. *)
Definition wcr_mid_stages target (stage:source_mixed_pipeline_component target->mixed_pipeline_stage target)
    (components:list (source_mixed_pipeline_component target)) : list (mixed_pipeline_stage target) :=
  match components with
  | c0::c1::m::c3::rest=>stage c0::stage c1::stage m::wcr_stage target (stage c3) c3::map stage rest
  | _=>map stage components end.

Theorem wcr_mid_chain_discharged : forall target (stage:source_mixed_pipeline_component target->mixed_pipeline_stage target)
  components values vpremises npremises arguments entries memory,
  (forall component,mixed_pipeline_policy component=PipelineExactPolicy ->
    stage component=exact_mixed_stage target (mixed_pipeline_component component)) ->
  source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments ->
  wcr_mid_checkb target components values vpremises npremises=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values vpremises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values npremises ->
  mixed_pipeline_chain target (map stage components) arguments entries memory ->
  mixed_pipeline_chain target (wcr_mid_stages target stage components) arguments entries memory.
Proof.
  intros target stage components values vpremises npremises arguments entries memory Exact Arguments Prefix VValid NValid
    Chain.
  destruct components as [|c0 [|c1 [|m [|c3 rest]]]];try (cbn in Prefix;discriminate).
  pose proof Prefix as Check. unfold wcr_mid_checkb in Check. apply Bool.andb_true_iff in Check as [Three Mid].
  pose proof Three as Facts. apply wcr_prefix3_checkb_sound in Facts.
  destruct Facts as
    [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [s [pin [pw [pr [folded [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [P0 [P1 [_ [_ [Plan _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  assert (Pm:mixed_pipeline_policy m=PipelineExactPolicy).
  { unfold wcr_mid_frameb in Mid. destruct (mixed_pipeline_policy m);[reflexivity|discriminate|discriminate|discriminate|discriminate]. }
  cbn [map source_pipeline_arguments] in Arguments.
  destruct (bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c0)) values) as [a0|] eqn:A0;
    [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c1)) values) as [a1|] eqn:A1;
    [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component m)) values) as [am|] eqn:Am;
    [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c3)) values) as [a3|] eqn:A3;
    [|discriminate].
  destruct (source_pipeline_arguments target (map mixed_pipeline_component rest) values) as [following|];[|discriminate].
  injection Arguments as <-.
  cbn [map] in Chain.
  destruct (wcr_chain_inv _ _ _ _ _ _ _ Chain) as [source0 [middle0 [Caller0 [Source0 [Rel0 [Ext0 Chain1]]]]]].
  destruct (wcr_chain_inv _ _ _ _ _ _ _ Chain1) as [source1 [middle1 [Caller1 [Source1 [Rel1 [Ext1 Chain2]]]]]].
  destruct (wcr_chain_inv _ _ _ _ _ _ _ Chain2) as [sourcem [middlem [Callerm [Sourcem [Relm [Extm Chain3]]]]]].
  destruct (wcr_chain_inv _ _ _ _ _ _ _ Chain3) as [source3 [middle3 [Caller3 [Source3 [Rel3 [Ext3 Chain4]]]]]].
  cbn [wcr_mid_stages].
  apply (MixedChainStep target _ _ _ _ _ source0 middle0);[exact Caller0|exact Source0|exact Rel0|exact Ext0|].
  apply (MixedChainStep target _ _ _ _ _ source1 middle1);[exact Caller1|exact Source1|exact Rel1|exact Ext1|].
  apply (MixedChainStep target _ _ _ _ _ sourcem middlem);[exact Callerm|exact Sourcem|exact Relm|exact Extm|].
  unfold wcr_stage;rewrite Plan.
  apply (MixedChainStep target _ _ _ _ _ source3 middle3);[exact Caller3|exact Source3| |exact Ext3|exact Chain4].
  cbn [mixed_stage_relation];split;[exact Rel3|].
  rewrite (Exact c0 P0) in Caller0,Source0,Rel0;rewrite (Exact c1 P1) in Caller1,Source1,Rel1;
    rewrite (Exact m Pm) in Callerm,Sourcem,Relm.
  cbn [mixed_stage_component mixed_stage_relation exact_mixed_stage] in Caller0,Source0,Rel0,Caller1,Source1,Rel1,
    Callerm,Sourcem,Relm.
  exact (wcr_mid_reads target c0 c1 m c3 rest values vpremises npremises a0 a1 am a3 entries source0 middle0 source1 middle1
    sourcem middlem s pin pw pr folded Prefix Plan A0 A1 Am A3 VValid NValid Caller0 Source0 Rel0 Ext0 Caller1 Source1 Rel1 Ext1
    Callerm Sourcem Relm Extm).
Qed.

(** ** The prefix check: the three-stage prefix, or the prefix with a mid stage *)
Definition wcr_prefix_checkb target (components:list (source_mixed_pipeline_component target)) values
    (vpremises:list value_premise) (npremises:list normal_premise) : bool :=
  wcr_prefix3_checkb target components values vpremises npremises || wcr_mid_checkb target components values vpremises npremises.
Definition wcr_stages target (stage:source_mixed_pipeline_component target->mixed_pipeline_stage target)
    (components:list (source_mixed_pipeline_component target)) : list (mixed_pipeline_stage target) :=
  match components with
  | _::_::c2::_::_=>match wcr_conv_plan target c2 with
    | Some _=>wcr_stages3 target stage components
    | None=>wcr_mid_stages target stage components end
  | _=>wcr_stages3 target stage components end.

Theorem wcr_chain_discharged : forall target (stage:source_mixed_pipeline_component target->mixed_pipeline_stage target)
  components values vpremises npremises arguments entries memory,
  (forall component,mixed_pipeline_policy component=PipelineExactPolicy ->
    stage component=exact_mixed_stage target (mixed_pipeline_component component)) ->
  source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments ->
  wcr_prefix_checkb target components values vpremises npremises=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values vpremises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values npremises ->
  mixed_pipeline_chain target (map stage components) arguments entries memory ->
  mixed_pipeline_chain target (wcr_stages target stage components) arguments entries memory.
Proof.
  intros target stage components values vpremises npremises arguments entries memory Exact Arguments Prefix VValid NValid
    Chain.
  unfold wcr_prefix_checkb in Prefix. apply Bool.orb_true_iff in Prefix as [Three|Mid].
  - assert (Same:wcr_stages target stage components=wcr_stages3 target stage components).
    { destruct components as [|c0 [|c1 [|c2 [|c3 rest]]]];try reflexivity.
      apply wcr_prefix3_checkb_sound in Three.
      destruct Three as
        [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [s [pin [pw [pr [folded [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Plan _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
      cbn [wcr_stages]. rewrite Plan. reflexivity. }
    rewrite Same. exact (wcr_chain3_discharged target stage components values vpremises npremises arguments entries memory
      Exact Arguments Three VValid NValid Chain).
  - assert (Same:wcr_stages target stage components=wcr_mid_stages target stage components).
    { destruct components as [|c0 [|c1 [|m [|c3 rest]]]];try (cbn in Mid;discriminate).
      cbn [wcr_stages]. unfold wcr_mid_checkb in Mid. apply Bool.andb_true_iff in Mid as [_ Frame].
      unfold wcr_mid_frameb in Frame.
      destruct (mixed_pipeline_policy m) eqn:Pm;try discriminate.
      unfold wcr_conv_plan,wpr_phase_plan,mixed_pipeline_wc_plan,mixed_pipeline_wci_plan,mixed_pipeline_wce_plan,
        mixed_pipeline_wcm_plan,mixed_pipeline_wcmm_plan. rewrite Pm. reflexivity. }
    rewrite Same. exact (wcr_mid_chain_discharged target stage components values vpremises npremises arguments entries memory
      Exact Arguments Mid VValid NValid Chain).
Qed.

(** The h100@v0 composition ([source_mixed_pipeline_bound_check_sound_h100]) with the guard-free convolution's
    precondition discharged: under the caller's value premise (power at most 55) and no-subnormal premise on the
    model input and weight, every result chains the declared relations, the convolution's with every word it reads
    in range. *)
Theorem source_mixed_pipeline_premised_conv_sound_h100 : forall target components values entries evidence wnative native
  vpremises npremises,
  h100_wgmma_tf32_documented_conformance wnative -> h100_wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    h100_mma_tf32_numerical_conformance native /\ h100_mma_tf32_native_responds native) ->
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  wcr_prefix_checkb target components values vpremises npremises=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values vpremises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values npremises ->
  let stage:=mixed_pipeline_stage_profile h100_mma_tf32_envelope_parameters wgmma_tf32_documented_parameters wnative native
    target in
  exists arguments,source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments /\
    source_pipeline_callers target (map mixed_pipeline_component components) arguments entries /\
    (mixed_pipeline_conditions target (map stage components) arguments entries ->
      exists memory,mixed_pipeline_outcome target (map stage components) arguments entries memory) /\
    (forall memory,mixed_pipeline_conditions target (map stage components) arguments entries ->
      mixed_pipeline_outcome target (map stage components) arguments entries memory ->
      mixed_pipeline_chain target (wcr_stages target stage components) arguments entries memory) /\
    (forall memory,source_pipeline_outcome target true (map mixed_pipeline_component components) arguments entries memory ->
      source_pipeline_outcome target false (map mixed_pipeline_component components) arguments entries memory).
Proof.
  intros target components values entries evidence wnative native vpremises npremises Conforming Responds Premises Check Prefix
    VValid NValid stage.
  destruct (source_mixed_pipeline_bound_check_sound_h100 target components values entries evidence wnative native Conforming Responds
    Premises Check) as [arguments [Arguments [Callers [Exists [Chained Candidate]]]]].
  exists arguments;split;[exact Arguments|split;[exact Callers|split;[exact Exists|split;[|exact Candidate]]]].
  intros memory Conditions Outcome.
  apply (wcr_chain_discharged target stage components values vpremises npremises);try assumption;[|exact (Chained memory Conditions Outcome)].
  intros component Policy;apply wcr_exact_profile;exact Policy.
Qed.
(** The same for the pipelines whose only budget stages are [wgmma] ones
    ([source_mixed_pipeline_bound_check_sound_documented]). *)
Theorem source_mixed_pipeline_premised_conv_sound_documented : forall target components values entries evidence wnative native
  vpremises npremises,
  h100_wgmma_tf32_documented_conformance wnative -> h100_wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    a100_mma_tf32_numerical_conformance native /\ mma_tf32_native_responds native) ->
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  wcr_prefix_checkb target components values vpremises npremises=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values vpremises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values npremises ->
  let stage:=mixed_pipeline_stage_at wgmma_tf32_documented_parameters wnative native target in
  exists arguments,source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments /\
    source_pipeline_callers target (map mixed_pipeline_component components) arguments entries /\
    (mixed_pipeline_conditions target (map stage components) arguments entries ->
      exists memory,mixed_pipeline_outcome target (map stage components) arguments entries memory) /\
    (forall memory,mixed_pipeline_conditions target (map stage components) arguments entries ->
      mixed_pipeline_outcome target (map stage components) arguments entries memory ->
      mixed_pipeline_chain target (wcr_stages target stage components) arguments entries memory) /\
    (forall memory,source_pipeline_outcome target true (map mixed_pipeline_component components) arguments entries memory ->
      source_pipeline_outcome target false (map mixed_pipeline_component components) arguments entries memory).
Proof.
  intros target components values entries evidence wnative native vpremises npremises Conforming Responds Premises Check Prefix
    VValid NValid stage.
  destruct (source_mixed_pipeline_bound_check_sound_documented target components values entries evidence wnative native
    Conforming Responds
    Premises Check) as [arguments [Arguments [Callers [Exists [Chained Candidate]]]]].
  exists arguments;split;[exact Arguments|split;[exact Callers|split;[exact Exists|split;[|exact Candidate]]]].
  intros memory Conditions Outcome.
  apply (wcr_chain_discharged target stage components values vpremises npremises);try assumption;[|exact (Chained memory Conditions Outcome)].
  intros component Policy;apply wcr_exact_at;exact Policy.
Qed.

(** ** The strengthened relation of the [wgmma] convolution stage
    With the words it reads in range, the guard-free stage's relation holds with no hypothesis: every published
    word is within the budget of the source chain. *)
Theorem wcr_wc_relation_discharged : forall params target plan recipe values entries source result,
  wc_stage_relation params target plan recipe values entries source result ->
  wcr_reads_in_range target (wcp_shape plan) (tgr_input_position recipe) (tgr_weight_position recipe)
    (tgr_rows_position recipe) values entries ->
  let s:=wcp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation (log:list (nat*Z)),
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (tg_value_payload s cfg context memory xview wview xview)) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation log) /\
   wg_stage_covered rows (tg_out_plane s) log) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx word,In (idx,word) log -> (idx<rows*tg_out_plane s)%nat /\
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) word.
Proof.
  intros params target plan recipe values entries source result Relation Reads s cfg context memory.
  destruct Relation as [rows [output_view [xview [wview [allocation [log [Views [Present [Source [Result Words]]]]]]]]]].
  exists rows,output_view,xview,wview,allocation,log.
  do 4 (split;[assumption|]).
  cbv zeta;intros idx word Logged;apply Words;[|exact Logged].
  destruct Views as [RowsAt [XAt [WAt _]]].
  intros _;exact (Reads rows xview wview RowsAt XAt WAt).
Qed.
Theorem wcr_wce_relation_discharged : forall params target plan recipe values entries source result,
  wce_stage_relation params target plan recipe values entries source result ->
  wcr_reads_in_range target (wcp_shape (wcep_conv plan)) (tgr_input_position (tger_conv recipe))
    (tgr_weight_position (tger_conv recipe)) (tgr_rows_position (tger_conv recipe)) values entries ->
  let s:=wcp_shape (wcep_conv plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation (log:list (nat*Z)),
  tg_stage_views (tger_conv recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (tc_stage_memory memory output_view allocation (rows*tg_out_plane s)
    (fun idx=>encode_integer (config_byte_order cfg) Store32 (word idx (tg_value_word s cfg context memory xview wview xview idx)))) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wce_log word log)) /\
   wg_stage_covered rows (tg_out_plane s) (wce_log word log)) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx published,In (idx,published) log -> (idx<rows*tg_out_plane s)%nat /\
    let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
    let j:=(idx mod tg_out_plane s)%nat in
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) published.
Proof.
  intros params target plan recipe values entries source result Relation Reads s cfg context memory word.
  destruct Relation as [rows [output_view [xview [wview [allocation [log [Views [Present [Source [Result Words]]]]]]]]]].
  exists rows,output_view,xview,wview,allocation,log.
  do 4 (split;[assumption|]).
  cbv zeta;intros idx published Logged;apply Words;[|exact Logged].
  destruct Views as [RowsAt [XAt [WAt _]]].
  intros _;exact (Reads rows xview wview RowsAt XAt WAt).
Qed.

Theorem wcr_wci_relation_discharged params target plan ir values entries source result :
  wci_stage_relation params target plan ir values entries source result ->
  let r:=tger_conv (wcir_ep ir) in
  wcr_reads_in_range target (tgr_shape r) (tgr_input_position r) (tgr_weight_position r) (tgr_rows_position r) values entries ->
  let recipe:=wcir_ep ir in let m:=wcir_map ir in let s:=tgr_shape (tger_conv recipe) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s recipe in
  exists rows output_view xview wview allocation (log:list (nat*Z)),
  tg_stage_views (tger_conv recipe) values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (wci_reference s m cfg context memory values recipe output_view xview wview allocation rows) /\
  (byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wci_memory_log s m word log)) /\
   wci_stage_covered m rows (wci_memory_log s m word log)) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (forall idx raw,In (idx,raw) log -> wc_published_related params s w x rows idx raw) /\
  forall address stored,In (address,stored) (wc_store_log s (wci_store m) word log) ->
    exists idx raw,In (idx,raw) log /\ wc_store_index s (wci_store m) idx=Some address /\
      stored=word idx raw /\ wc_published_related params s w x rows idx raw.

Proof.
  intros Relation r Reads recipe m s cfg context memory word.
  destruct Relation as [rows [ov [xv [wv [al [log [Views [Present [Source [Result Words]]]]]]]]]].
  exists rows,ov,xv,wv,al,log. do 4 (split;[assumption|]).
  apply Words. destruct Views as [Rows [X [W _]]]. intros _. exact (Reads _ _ _ Rows X W).
Qed.

Theorem wcr_wcm_relation_discharged params target plan r values entries source result :
  wcm_stage_relation params target plan r values entries source result ->
  let s:=wcp_shape (wcmp_conv plan) in
  wcr_reads_with true target s (wcm_input_position r) (wcm_weight_position r) (wcm_images_position r) values entries ->
  let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in let mem:=listed_memory entries in
  let n:=wcm_groups (wcm_syntax r) in
  exists images ov xv wv bv alloc log,wcm_views r values images ov xv wv bv /\ mem (view_allocation ov)=Some alloc /\
    byte_memory_equiv source (tc_stage_memory mem ov alloc (images*(n*tg_out_plane s)) (fun i=>
      encode_integer (config_byte_order cfg) Store32 (wcm_source_value s n (wcm_fold r) cfg ctx mem xv wv bv i))) /\
    (byte_memory_equiv result (wp_log_memory cfg mem ov alloc log) /\
     (forall i,(i<images*(n*tg_out_plane s))%nat -> exists word,In (i,word) log)) /\
    wcm_log_related params s n images (tc_view_words cfg ctx mem bv) (wcm_op_of (config_hardware cfg) (wcm_fold r))
      (tc_view_words cfg ctx mem wv) (tc_view_words cfg ctx mem xv) log.
Proof.
  intros Relation s Reads cfg ctx mem n.
  destruct Relation as [images [ov [xv [wv [bv [alloc [log [Views [Present [Source [Result Words]]]]]]]]]]].
  exists images,ov,xv,wv,bv,alloc,log. do 4 (split;[assumption|]). apply Words.
  destruct Views as [Img [_ [X [W _]]]]. intros _. exact (Reads _ _ _ Img X W).
Qed.

(** The fused moments stage (#988): its relation with the read range discharges the precondition. *)
Theorem wcr_wcmm_relation_discharged params target plan r values entries source result :
  wcmm_stage_relation params target plan r values entries source result ->
  let s:=wcp_shape (wcmmp_conv plan) in
  wcr_reads_with false target s (wcmm_input_position r) (wcmm_weight_position r) (wcmm_rows_position r) values entries ->
  let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in let mem:=listed_memory entries in
  let slots:=wcmmp_slots plan in let ybase:=Z.to_nat (wcmmp_ybase plan) in
  exists rows ov xv wv av alloc log,wcmm_views r values rows ov xv wv av /\ mem (view_allocation ov)=Some alloc /\
    byte_memory_equiv source (wcmm_reference s slots ybase cfg ctx mem xv wv av ov alloc rows) /\
    (byte_memory_equiv result (wp_log_memory cfg mem ov alloc log) /\
     (forall i,In i (wcmm_written s rows slots ybase) -> exists word,In (i,word) log)) /\
    wcmm_log_related params s rows slots ybase (tc_view_words cfg ctx mem av) (tc_view_words cfg ctx mem wv)
      (tc_view_words cfg ctx mem xv) log.
Proof.
  intros Relation s Reads cfg ctx mem slots ybase.
  destruct Relation as [rows [ov [xv [wv [av [alloc [log [Views [Present [Source [Result Words]]]]]]]]]]].
  exists rows,ov,xv,wv,av,alloc,log. do 4 (split;[assumption|]). apply Words.
  destruct Views as [Rows [_ [X [W _]]]]. intros _. exact (Reads _ _ _ Rows X W).
Qed.

(** ** The premises the composition takes, and the extracted check
    [wcr_prefix_premises] names them for a pipeline whose first two components are rounded transposes: a value
    premise of power 55 and a no-subnormal premise on each transpose's input argument. [wcr_prefix_checkedb] is
    [wcr_prefix_checkb] at those premises; the pipeline checker evaluates it on the caller's arguments. The premises
    themselves are statements about the caller's data, the hypotheses [value_premises_valid] and
    [normal_premises_valid] of [source_mixed_pipeline_premised_conv_sound_h100] (proved checkers:
    [check_value_premises_sound], [check_normal_premises_sound]). *)
Definition wcr_prefix_premises target (components:list (source_mixed_pipeline_component target)) :
    option (list value_premise*list normal_premise) :=
  match components with
  | c0::c1::_=>
    match ttx_pipeline_recipe target (mixed_pipeline_component c0),ttx_pipeline_recipe target (mixed_pipeline_component c1) with
    | Some (_,_,_,(in0,_,_)),Some (_,_,_,(in1,_,_))=>
      match wcr_binding (pipeline_arguments _ (mixed_pipeline_component c0)) in0,
        wcr_binding (pipeline_arguments _ (mixed_pipeline_component c1)) in1 with
      | Some ax,Some aw=>Some ([{|premise_argument:=ax;premise_magnitude_power:=wcf_premise_power|};
          {|premise_argument:=aw;premise_magnitude_power:=wcf_premise_power|}],
          [{|normal_premise_argument:=ax|};{|normal_premise_argument:=aw|}])
      | _,_=>None end
    | _,_=>None end
  | _=>None end.
Definition wcr_prefix_checkedb target (components:list (source_mixed_pipeline_component target)) values : bool :=
  match wcr_prefix_premises target components with
  | Some (vpremises,npremises)=>wcr_prefix_checkb target components values vpremises npremises
  | None=>false end.
Lemma wcr_prefix_checkedb_sound : forall target components values,wcr_prefix_checkedb target components values=true ->
  exists vpremises npremises,wcr_prefix_premises target components=Some (vpremises,npremises) /\
    wcr_prefix_checkb target components values vpremises npremises=true.
Proof.
  intros target components values Check;unfold wcr_prefix_checkedb in Check.
  destruct (wcr_prefix_premises target components) as [[vpremises npremises]|];[|discriminate].
  exists vpremises,npremises;split;[reflexivity|exact Check].
Qed.

(** The API reports only the convolution from the partition used by [wcr_stages]. *)
Definition wcr_prefix_coverage target (components:list (source_mixed_pipeline_component target)) values :
    option (list value_premise*list nat) :=
  match wcr_prefix_premises target components,wcr_split target components with
  | Some (vpremises,npremises),Some (c0,c1,c2,_)=>
    if wcr_prefix3_checkb target components values vpremises npremises then
      Some (vpremises,seq (List.length [c0;c1]) (List.length [c2]))
    else if wcr_mid_checkb target components values vpremises npremises then Some (vpremises,[3]) else None
  | _,_=>None end.
