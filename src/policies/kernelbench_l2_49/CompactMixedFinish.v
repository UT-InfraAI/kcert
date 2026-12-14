(** A checked finishing stage consumes the phase words in the caller's
    current allocations and has the same byte effect as its serial source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Reals.Reals Bool.Bool Logic.FunctionalExtensionality Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR NormalizedDeclarations NormalizedStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments NormalizedInvocation SerialInvocation LaunchContext.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingSubtraction PolicyOperations.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource.
From Kcert.Analyses.memory Require Import InitializedCallerTransport.
From Kcert.Analyses.phases Require Import ViewAccess.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
  SourcePipeline SourcePipelineFusion SourceMixedPipeline SourceSubgroupAdmission.
From Kcert.Core Require Import MixedSourcePipeline.
From Kcert.Numerics.output Require Import Tf32PipelineStage.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactArithmetic CompactTailComplete CompactTailComposition
  CompactTailGather CompactTailMemory CompactTailNative CompactTailNativeLoads CompactTailPixel CompactTailRow.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition l49_finisher_logits cfg context input phases bias batch pixel :=
  l49_pixel_logit cfg context input phases bias (Z.of_nat batch) (Z.of_nat pixel).

Definition l49_finisher_numbers hw (logits:nat->nat->nat->Z) batches spread :=
  forall batch pixel,(batch<batches)%nat -> (pixel<131072)%nat ->
  let row:=logits batch pixel in
  (forall j,(j<64)%nat -> policy_finite (row j)) /\
  (forall a b,(a<64)%nat -> (b<64)%nat -> (fp32_word_real (row a)-fp32_word_real (row b)<=spread)%R) /\
  (forall c,(c<64)%nat ->
    let probability:=l49_native_probability hw (l49_row_term hw row (l49_owned_maximum row)) c in
    let divisor:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 probability)) in
    policy_finite probability /\ (bpow radix2 (-126)<=Rabs (fp32_word_real divisor)<bpow radix2 126)%R).

Definition l49_native_finisher_log cfg context input phases bias batches :=
  l49_native_finish_log (config_hardware cfg) (l49_native_load_logits cfg context input phases bias) batches.

Lemma l49_native_finisher_publication : forall cfg context input phases bias batches,
  fp32_hardware_documented (config_hardware cfg) ->
  l49_tail_publication batches
    (fun batch channel pixel=>l49_native_channel_word (config_hardware cfg)
      (l49_finisher_logits cfg context input phases bias batch pixel) channel)
    (l49_native_finisher_log cfg context input phases bias batches).
Proof.
  intros cfg context input phases bias batches Documented. unfold l49_native_finisher_log.
  rewrite (l49_native_finish_publication _ _ (l49_finisher_logits cfg context input phases bias)) by
    (try exact Documented;intros block warp iteration W I;apply functional_extensionality;intro;
      now apply l49_native_load_logits_word).
  apply l49_tail_log_publication.
Qed.

Lemma l49_single_kernel_decode : forall iw source function decoded selector kernel,
  normalized_single_function source=Some function ->
  decode_normalized_module iw source=Some decoded -> select_decoded_kernel decoded selector=Some kernel ->
  decode_normalized_function iw function=Some kernel.
Proof.
  intros iw source function decoded selector kernel Single Module Selected. unfold normalized_single_function in Single.
  destruct (module_items source) as [|[ref|gpu|other] [|extra rest]] eqn:Items;try discriminate.
  destruct (gpu_module_functions gpu) as [|only [|more rest]] eqn:Functions;try discriminate. injection Single as <-.
  unfold decode_normalized_module in Module. rewrite Items in Module.
  destruct (envelope_header_check "builtin.module" (module_header source)) eqn:Header;[|discriminate].
  destruct (decode_envelope_properties true (module_symbol source) (module_attributes source)) as [properties|];[|discriminate].
  cbn [decode_module_items decode_module_item] in Module.
  unfold decode_normalized_gpu_module in Module. rewrite Functions in Module.
  destruct (envelope_header_check "gpu.module" (gpu_module_header gpu));[|discriminate].
  destruct (decode_envelope_properties false (Some (gpu_module_symbol gpu)) (gpu_module_attributes gpu)) as [inner|];[|discriminate].
  cbn [decode_function_list] in Module.
  destruct (decode_normalized_function iw only) as [actual|] eqn:Decode;[|discriminate].
  destruct (role_eqb _ _);[|discriminate]. destruct (distinct_symbolsb (map decoded_function_symbol [actual]));[|discriminate].
  cbn in Module.
  injection Module as <-. unfold select_decoded_kernel in Selected. cbn [decoded_module_items lookup_decoded_gpu_module] in Selected.
  destruct (String.eqb _ _);[|discriminate]. cbn [decoded_gpu_functions lookup_decoded_function] in Selected.
  destruct (String.eqb _ _);[|discriminate]. now injection Selected as <-.
Qed.

Lemma l49_parameter_binding : forall parameters values env position id ty value,
  parameter_environment parameters values env -> nth_error parameters position=Some (id,ty) ->
  nth_error values position=Some value -> env id=Some value.
Proof.
  intros parameters values env position id ty value Environment Param Value.
  destruct (Environment _ _ _ Param) as [actual [At Bound]]. congruence.
Qed.

Lemma l49_forall2_index : forall (A B:Type) (relate:A->B->Prop) first second,
  Datatypes.length first=Datatypes.length second ->
  (forall position a b,nth_error first position=Some a -> nth_error second position=Some b -> relate a b) ->
  Forall2 relate first second.
Proof.
  intros A B relate first. induction first as [|head rest IH];intros [|value values] Length Elements;try discriminate.
  - constructor.
  - constructor;[exact (Elements 0%nat _ _ eq_refl eq_refl)|].
    apply IH;[now injection Length|intros position;exact (Elements (S position))].
Qed.

Record l49_finish_caller (values:list runtime_binding) (memory:byte_memory) := {
  l49_finish_views:list memref_descriptor;
  l49_finish_bias_view:memref_descriptor;
  l49_finish_out_view:memref_descriptor;
  l49_finish_allocation:byte_allocation;
  l49_finish_active:nat;
  l49_finish_views_count:Datatypes.length l49_finish_views=8%nat;
  l49_finish_arguments:values=map (FloatingMemrefBinding Binary32) l49_finish_views++
    [FloatingMemrefBinding Binary32 l49_finish_bias_view;FloatingMemrefBinding Binary32 l49_finish_out_view;
     ScalarBinding (Bits Index (Z.of_nat l49_finish_active))];
  l49_finish_live:(l49_finish_active<=16)%nat;
  l49_finish_phase_layouts:Forall (fun phase=>flat_view phase 16777216) l49_finish_views;
  l49_finish_bias_layout:flat_view l49_finish_bias_view 64;
  l49_finish_storage:flat_view l49_finish_out_view 134217728;
  l49_finish_present:memory (view_allocation l49_finish_out_view)=Some l49_finish_allocation;
  l49_finish_inputs_separate:Forall (fun input=>view_allocation input<>view_allocation l49_finish_out_view)
    (l49_finish_bias_view::l49_finish_views)
}.
Arguments l49_finish_views {values memory}.
Arguments l49_finish_bias_view {values memory}.
Arguments l49_finish_out_view {values memory}.
Arguments l49_finish_allocation {values memory}.
Arguments l49_finish_active {values memory}.
Arguments l49_finish_views_count {values memory}.
Arguments l49_finish_arguments {values memory}.
Arguments l49_finish_live {values memory}.
Arguments l49_finish_phase_layouts {values memory}.
Arguments l49_finish_bias_layout {values memory}.
Arguments l49_finish_storage {values memory}.
Arguments l49_finish_present {values memory}.
Arguments l49_finish_inputs_separate {values memory}.

Lemma l49_finish_parameter_frame : forall decoded values env memory (caller:l49_finish_caller values memory)
    bias bias_type output output_type count,
  skipn 8 (decoded_function_parameters decoded)=[(bias,bias_type);(output,output_type);(count,ScalarType Index)] ->
  parameter_environment (decoded_function_parameters decoded) values env ->
  Forall2 (l49_gather_view env (l49_finish_out_view caller))
    (map fst (firstn 8 (decoded_function_parameters decoded))) (l49_finish_views caller) /\
  env count=Some (ScalarBinding (Bits Index (Z.of_nat (l49_finish_active caller)))) /\
  env output=Some (FloatingMemrefBinding Binary32 (l49_finish_out_view caller)) /\
  l49_gather_view env (l49_finish_out_view caller) bias (l49_finish_bias_view caller).
Proof.
  intros decoded values env memory caller bias bias_type output output_type count Parameters Environment.
  pose proof (l49_finish_views_count caller) as Count.
  pose proof (l49_finish_arguments caller) as Args.
  pose proof (l49_finish_inputs_separate caller) as Disjoint.
  apply Forall_cons_iff in Disjoint as [Bias Phase].
  assert (Long:(8<=Datatypes.length (decoded_function_parameters decoded))%nat).
  { pose proof (f_equal (@List.length (nat*runtime_type)) Parameters) as Length. rewrite length_skipn in Length. cbn in Length. lia. }
  split.
  - apply l49_forall2_index.
    + now rewrite length_map,length_firstn,Nat.min_l by exact Long.
    + intros pos id view At Has. rewrite nth_error_map in At.
      destruct (nth_error (firstn 8 (decoded_function_parameters decoded)) pos) as [[name ty]|] eqn:AtType;
        [|discriminate]. cbn in At. injection At as <-.
      assert (Position:(pos<8)%nat).
      { rewrite <-Count. apply nth_error_Some. congruence. }
      rewrite nth_error_firstn,(proj2 (Nat.ltb_lt _ _) Position) in AtType. split.
      * apply (l49_parameter_binding _ _ _ pos _ _ _ Environment AtType).
        rewrite Args,nth_error_app1 by (rewrite length_map,Count;exact Position). now rewrite nth_error_map,Has.
      * rewrite Forall_forall in Phase. apply Phase. eapply nth_error_In;exact Has.
  - assert (ValueAt:forall index identity ty value,
      nth_error [(bias,bias_type);(output,output_type);(count,ScalarType Index)] index=Some (identity,ty) ->
      nth_error [FloatingMemrefBinding Binary32 (l49_finish_bias_view caller);
        FloatingMemrefBinding Binary32 (l49_finish_out_view caller);
        ScalarBinding (Bits Index (Z.of_nat (l49_finish_active caller)))] index=Some value -> env identity=Some value).
    { intros index identity ty value Param Value. apply (l49_parameter_binding _ _ _ (8+index)%nat _ ty _ Environment).
      - now rewrite <-nth_error_skipn,Parameters.
      - rewrite Args,nth_error_app2 by (rewrite length_map,Count;lia). rewrite length_map,Count.
        replace (8+index-8)%nat with index by lia. exact Value. }
    split;[exact (ValueAt 2%nat _ _ _ eq_refl eq_refl)|].
    split;[exact (ValueAt 1%nat _ _ _ eq_refl eq_refl)|].
    split;[exact (ValueAt 0%nat _ _ _ eq_refl eq_refl)|exact Bias].
Qed.

Definition l49_finish_memory cfg context values memory (caller:l49_finish_caller values memory) :=
  wp_log_memory cfg memory (l49_finish_out_view caller) (l49_finish_allocation caller)
    (l49_native_finisher_log cfg context memory (l49_finish_views caller) (l49_finish_bias_view caller) (l49_finish_active caller)).

Definition l49_finish_valid_numbers cfg context values memory (caller:l49_finish_caller values memory) :=
  exists spread,l49_finisher_numbers (config_hardware cfg)
    (l49_finisher_logits cfg context memory (l49_finish_views caller) (l49_finish_bias_view caller)) (l49_finish_active caller) spread.

Definition l49_finish_condition target values entries :=
  (exists caller:l49_finish_caller values (listed_memory entries),True) /\
  forall caller:l49_finish_caller values (listed_memory entries),
    l49_finish_valid_numbers (source_contract_memory target) (source_subgroup_context target) values (listed_memory entries) caller.

Definition l49_finish_result target values entries result :=
  exists caller:l49_finish_caller values (listed_memory entries),
  byte_memory_equiv result (l49_finish_memory (source_contract_memory target) (source_subgroup_context target)
    values (listed_memory entries) caller).

Definition l49_mixed_finish target (component:source_pipeline_component target) : mixed_pipeline_stage target :=
  {| mixed_stage_component:=component;
     mixed_stage_result:=l49_finish_result target;
     mixed_stage_relation:=fun values entries source result=>
       byte_memory_equiv source result /\ l49_finish_result target values entries result;
     mixed_stage_condition:=l49_finish_condition target |}.

Definition l49_finish_ready target (component:source_pipeline_component target) :=
  source_contract_index target=Index64 /\
  exists function,normalized_single_function (session_original _ (pipeline_session _ component))=Some function /\ vcr_match function=true.

Lemma l49_finish_kernel_decode : forall target (component:source_pipeline_component target) function,
  source_contract_index target=Index64 ->
  normalized_single_function (session_original _ (pipeline_session _ component))=Some function ->
  decode_normalized_function Index64 function=Some (pipeline_component_kernel target component).
Proof.
  intros target component function Width Single.
  set (session:=pipeline_session _ component).
  set (plan:=serial_source_plan _ _ _ _ (session_admission _ session)).
  set (contract:=plan_contract _ _ _ _ plan).
  pose proof (contract_module_decoded _ _ _ _ contract) as Module. rewrite Width in Module.
  exact (l49_single_kernel_decode _ _ _ _ _ _ Single Module (contract_kernel_selected _ _ _ _ contract)).
Qed.

Theorem l49_mixed_finish_sound : forall target (component:source_pipeline_component target),
  fp32_hardware_documented (config_hardware (source_contract_memory target)) ->
  l49_finish_ready target component -> mixed_stage_sound target (l49_mixed_finish target component).
Proof.
  intros target component Documented [Width [function [Single Match]]] values entries result Caller [_ Numbers] [caller Native].
  pose proof (l49_finish_kernel_decode _ _ _ Width Single) as Decode.
  set (kernel:=pipeline_component_kernel target component) in *.
  set (cfg:=source_contract_memory target) in *.
  set (context:=source_subgroup_context target) in *.
  set (input:=listed_memory entries) in *.
  destruct (pipeline_component_run _ _ _ _ Caller) as (arguments & fuel & final & Unique & Attached & Contract & Context & Run & Extension & SourceMatch).
  fold kernel cfg context input in Attached,Context,Run,Extension. rewrite Width in Context,Run.
  pose proof (attached_parameter_environment _ _ _ Unique Attached) as Environment.
  destruct (vcr_match_checked function Match) as (decoded & root & steps & bias & bias_type & output & output_type &
    count & lower & outer_step & batch_id & inner_begin & inner_end & inner_step & pixel_id & Parsed & Shape).
  rewrite Decode in Parsed. injection Parsed as <-. cbn zeta in Shape.
  destruct Shape as (Parameters & _).
  destruct (l49_finish_parameter_frame kernel _ _ _ caller _ _ _ _ _ Parameters Environment) as [Views _].
  assert (Tail:forall bias' bias_type' output' output_type' count',
    skipn 8 (decoded_function_parameters kernel)=[(bias',bias_type');(output',output_type');(count',ScalarType Index)] ->
    argument_environment arguments count'=Some (ScalarBinding (Bits Index (Z.of_nat (l49_finish_active caller)))) /\
    argument_environment arguments output'=Some (FloatingMemrefBinding Binary32 (l49_finish_out_view caller)) /\
    l49_gather_view (argument_environment arguments) (l49_finish_out_view caller) bias' (l49_finish_bias_view caller)).
  { intros. exact (proj2 (l49_finish_parameter_frame kernel _ _ _ caller _ _ _ _ _ H Environment)). }
  destruct (Numbers caller) as [spread Values].
  destruct (l49_finish_storage caller) as [Element [Offset [Extent Stride]]].
  destruct (l49_decoded_finish_applies_words function kernel cfg context fuel (argument_environment arguments) input final
    (l49_finish_views caller) (l49_finish_bias_view caller) (l49_finish_out_view caller) (l49_finish_active caller) spread
    Documented Match Decode Context Views (l49_finish_views_count caller) Tail Element Offset Stride (l49_finish_live caller)
    Run Values) as [Final _].
  assert (Observed:final=l49_finish_memory cfg context values input caller).
  { unfold l49_finish_memory. rewrite Final. symmetry.
    apply l49_native_publication_matches_serial_memory;[exact (l49_finish_live caller)|exact (l49_finish_present caller)|].
    now apply l49_native_finisher_publication. }
  assert (Same:byte_memory_equiv result final) by (rewrite Observed;exact Native).
  destruct (source_stage_outcome_exists _ _ _ _ _ _ Caller) as [source Outcome].
  exists source. split;[exact Outcome|]. split.
  - split;[|now exists caller].
    eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact (SourceMatch _ Outcome)|].
    eapply byte_memory_equiv_trans;[apply caller_result_extension;exact Extension|now apply byte_memory_equiv_sym].
  - eapply memory_initialized_extension_trans;[exact Extension|].
    apply initialized_extension_equiv,byte_memory_equiv_sym. exact Same.
Qed.

Theorem l49_mixed_finish_progress : forall target (component:source_pipeline_component target),
  mixed_stage_progress target (l49_mixed_finish target component).
Proof.
  intros target component values entries _ [[caller _] _].
  exists (l49_finish_memory (source_contract_memory target) (source_subgroup_context target) values (listed_memory entries) caller).
  exists caller. apply byte_memory_equiv_refl.
Qed.
