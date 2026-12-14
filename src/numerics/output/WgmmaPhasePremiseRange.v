(** * The guard-free WGMMA convolution input range for transpose and gather prefixes

    The caller supplies the power-55 and no-subnormal premises on two arguments: the input of the first rounded
    transpose and of the first rounded gather ([wpr_model_args]). The walk ([wpr_walk]) keeps a state of views
    whose words are in range, every word or the words below a count, and the allocations it watches. Its steps:
    - a rounded transpose of a premised or in-range view ([wpr_tstep_sound], from [ttx_source_bytes]): its words
      below [rows*C] are in range;
    - a phase gather ([pgx_source_effect]): rounded of a premised weight, or a packed copy of in-range words;
    - an exact gather of [RoundedGather] ([rgx_source_effect], #1092): every word it writes is a copy of an input
      word, or tf32-rna/v1 of one, or +0. Its output is in range when it rounds a premised word or copies or rounds
      an in-range one: the pair gather of #25, the stacked width-phase gather of L1 #73, the folded gathers of #2's
      sub-pixel store. Its other outputs (#2's bias copies) only have to avoid the watched allocations;
    - a [wgmma] convolution whose input and weight are in range at the words it reads ([wpr_cstep_reads]): it is
      marked, and its relation strengthened with [wcr_reads_with]. Its plan is any of [wcr_conv_plan]'s: the plain
      ([wc]) and phase-store ([wci]) convolutions, the fused pointwise epilogue ([wce]) and the channel fold
      ([wcm]: #25's fused fold on the pair route), whose input words are counted at [wcr_machine_rows]. Each
      writes only its output view ([wpr_conv_frame]).
    Every step writes only outside the watched allocations, so the state carries through their frames
    ([wpr_inv_frame]). The walk ends at the first stage it does not certify; the stages after it keep their
    declared relations. [wpr_walk_sound] strengthens every marked convolution (both interleaved #77 slices, all the
    phases of #20, #34, #36 and #91), and [wpr_prefix_coverage] reports the same marks. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes FloatingBits RuntimeMemory.
From Kcert.Spec.target Require Import Baseline Tf32Numerics.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation MemoryTotality Invocation NormalizedInvocation.
From Kcert.Spec.machine Require Import Tf32ConvContraction TransposeTiles WgmmaConvContraction.
From Kcert.Spec.problem Require Import InputContract ValuePremise BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationFootprints execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory memory.InitializedCallerTransport readonly.ReadonlyAllocationLocalTransport.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues Tf32SourceIteration Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRecipe Tf32ConvDischarge Tf32ConvEpilogueTemplate.
From Kcert.Analyses.transpose Require Import TransposeSource TransposeRecipe PhaseGatherIndex PhaseGatherSource
 PhaseGatherKernel PhaseGatherContract RoundedGather.
From Kcert.Analyses.numerics Require Import WgmmaConvPremised PhaseGatherRange.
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
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32RowConvEpilogueRefinement Tf32PipelineStage
 WgmmaConvPremiseRange.
Import ListNotations.
Open Scope Z_scope.

(** ** Decoding the phases of a gather (a candidate; [pg_stage_check] decides) *)
Definition pgx_tap (e:pg_expr) : option (Z*Z) :=
  match e with PgAdd (PgMul (PgRem _ t) _) (PgConst r)=>Some (t,r) | _=>None end.
Definition pgx_address (e:pg_expr) : option (pg_geometry*pg_phase) :=
  match e with
  | PgAdd (PgMul height (PgConst kw)) tapw=>
    match pgx_tap tapw,height with
    | Some (tw,rw),PgAdd (PgMul row (PgConst kh)) taph=>
      match pgx_tap taph,row with
      | Some (th,rh),PgAdd (PgMul (PgRem PgIndex ic) (PgConst oc)) _=>
        Some (Build_pg_geometry ic oc kh kw,Build_pg_phase th tw rh rw)
      | _,_=>None end
    | _,_=>None end
  | _=>None end.
(** The chunks of the loop body, as [pg_groups_ok] walks them: (output, address expression, input). *)
Fixpoint pgx_index_prefix body : nat :=
  match body with RegionDo (ScalarInstruction _ _ _) rest=>S (pgx_index_prefix rest) | _=>O end.

Definition pgx_chunk_shape body :=
  let k:=pgx_index_prefix body in
  match snd (pg_split k body) with
  | RegionDo (LoadInstruction _ input _) (RegionDo (StoreInstruction output _ _) _) => Some (k,input,output,false)
  | after => match pg_split 9 after with
    | (ins,_) => match pg_at ins 0,pg_at ins 8 with
      | LoadInstruction _ input _,StoreInstruction output _ _ => Some (k,input,output,true)
      | _,_ => None end end end.

Fixpoint pgx_chunks fuel n rounded (t:pg_table) body : option (list (nat*pg_phase)) :=
  match fuel with
  | O=>None
  | S remaining=>match body with
    | RegionEnd YieldExit []=>Some []
    | _=>match pgx_chunk_shape body with
      | Some (k,_,output,_) =>
        let '(prefix,after):=pg_split k body in
        let '(chunk,rest):=pg_split (if rounded:bool then 9%nat else 2%nat) after in
        match pg_indices (n-1) t prefix with
        | Some next=>match next (tc_operand (pg_at chunk 0) 0) with
          | Some e=>option_map (cons (output,PgIndexedAddress k e)) (pgx_chunks remaining n rounded next rest)
          | None=>None end
        | None=>None end
      | None=>None end end end.

Fixpoint pgx_phases (group:list (nat*pg_phase)) : option (list (nat*pg_phase)) :=
  match group with
  | []=>Some []
  | (output,PgIndexedAddress _ e)::rest=>match pgx_address e,pgx_phases rest with
    | Some (_,p),Some tail=>Some ((output,p)::tail) | _,_=>None end
  | _=>None end.
Definition pgx_layout size n r upper (input:nat) group :=
  let indexed:= (PgIndexed size n r upper,input,group) in
  match group,upper,r with
  | (_,PgIndexedAddress _ e)::_,None,true=>match pgx_address e,pgx_phases group with
    | Some (g,_),Some phases=>(g,input,phases) | _,_=>indexed end
  | _,_,_=>indexed end.
Definition pgx_source_recipe parameters (body:structured_region) : option (pg_geometry*nat*list (nat*pg_phase)) :=
  match describe_serial_elementwise body with
  | Some d=>let root:=elementwise_prefix d in let loop:=elementwise_body d in
    match pgx_chunk_shape loop with
    | Some (_,input,output,r)=>match find_iteration_view parameters input,find_iteration_view parameters output with
      | Some (_,_,size),Some (_,_,n)=>
        let upper:=match tc_root_constant root (elementwise_upper d) Index with
                   | Some _=>None | None=>Some (elementwise_upper d) end in
        option_map (pgx_layout size n r upper input)
          (pgx_chunks 16 n r (pg_initial root (elementwise_induction d)) loop)
      | _,_=>None end
    | None=>None end
  | None=>None end.
Definition pgx_positionsb (parameters:list (nat*runtime_type)) (ids:list nat) :=
  forallb (fun id=>match wf_parameter_position parameters id with Some _=>true | None=>false end) ids.
(** The recipe of a phase gather stage: an [Index64] original whose body passes [pg_stage_check] at the decoded
    phases, with a position for its input and every output. *)
Definition pgx_stage_recipe (original:subgroup_native_origin) schema : option (pg_geometry*nat*list (nat*pg_phase)) :=
  match subgroup_origin_index original with
  | Index64=>match pgx_source_recipe (subgroup_origin_parameters original) (subgroup_origin_body original) with
    | Some (g,input,((_::_) as group))=>
      if pg_stage_check (subgroup_origin_parameters original) schema g input group (subgroup_origin_body original) &&
         pgx_positionsb (subgroup_origin_parameters original) (input::map fst group)
      then Some (g,input,group) else None
    | _=>None end
  | Index32=>None end.
Definition pgx_pipeline_recipe target (component:source_pipeline_component target) :=
  let session:=pipeline_session _ component in
  pgx_stage_recipe (source_api_native_origin target session) (session_schema _ session).

Lemma pgx_positionsb_sound : forall parameters ids id,pgx_positionsb parameters ids=true -> In id ids ->
  exists position,wf_parameter_position parameters id=Some position.
Proof.
  intros parameters ids id Check Member;unfold pgx_positionsb in Check;rewrite forallb_forall in Check.
  specialize (Check id Member);destruct (wf_parameter_position parameters id) as [position|];[exists position;reflexivity|discriminate].
Qed.

(** A constant loop limit is checked against its output extent by the source
    recognizer. For a parameter limit, check that same extent on the bound ABI. *)
Definition pgx_upper_okb parameters values g :=
  match g with
  | PgIndexed _ n _ (Some id)=>match wf_parameter_position parameters id with
    | Some pos=>match nth_error values pos with
      | Some (ScalarBinding (Bits Index z))=>Z.eqb z n | _=>false end
    | None=>false end
  | _=>true end.

Lemma pgx_upper_sound : forall parameters values env g p,
  parameter_environment parameters values env -> pgx_upper_okb parameters values g=true ->
  forall id,pg_upper_parameter g=Some id -> env id=Some (ScalarBinding (Bits Index (pg_count g p))).
Proof.
  intros * Params Check id U;destruct g as [s|size n r [key|]];try discriminate.
  injection U as <-;cbn in Check.
  destruct (wf_parameter_position parameters key) as [pos|] eqn:P;[|discriminate].
  destruct (wf_position_from_sound _ _ _ _ P) as [_ [ty At]];rewrite Nat.sub_0_r in At.
  destruct (Params _ _ _ At) as [b [Val Bound]];rewrite Val in Check.
  destruct b as [[kind z|kind]| | |];try discriminate;destruct kind;try discriminate.
  apply Z.eqb_eq in Check;subst;exact Bound.
Qed.

(** ** The source run of a phase gather stage
    Its output views hold words in range when the caller's weight words are model words, and every other
    allocation is unchanged. *)
Theorem pgx_source_effect : forall target (session:source_session target) g input group values entries,
  let original:=source_api_native_origin target session in
  let parameters:=subgroup_origin_parameters original in
  pgx_stage_recipe original (session_schema _ session)=Some (g,input,group) ->
  pgx_upper_okb parameters values g=true ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists final position w,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  source_contract_index target=Index64 /\
  wf_parameter_position parameters input=Some position /\ argument_view values position=Some w /\
  ((forall j,0<=j<pg_input_words g -> pg_operand_wordb g (tc_load_word cfg context memory w j)=true) ->
    forall id p position v,In (id,p) group -> wf_parameter_position parameters id=Some position ->
      argument_view values position=Some v -> forall consumer,wcf_words_in_range (tc_view_words cfg consumer final v)) /\
  (forall alloc,(forall id p position v,In (id,p) group -> wf_parameter_position parameters id=Some position ->
      argument_view values position=Some v -> alloc<>view_allocation v) -> final alloc=memory alloc).
Proof.
  intros target session g input group values entries original parameters Selected Upper Input cfg context memory.
  unfold pgx_stage_recipe in Selected.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  destruct (pgx_source_recipe _ _) as [[[g' input'] [|[output first] tail]]|];try discriminate.
  destruct (pg_stage_check _ _ _ _ _ _ && _) eqn:Checks;[|discriminate].
  injection Selected as -> -> <-.
  apply Bool.andb_true_iff in Checks as [Checked Positions].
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
  rewrite Index in Run.
  fold parameters in Contract,ParameterEnvironment,Checked,Positions.
  set (env:=argument_environment arguments) in *.
  destruct (phase_krsc_contract_words _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Contract ParameterEnvironment (pgx_upper_sound _ _ _ _ first ParameterEnvironment Upper) ContextChecked Run)
    as [views [W [Outputs [Extents [_ [Writes Frame]]]]]].
  (* A parameter's position gives its argument view. *)
  assert (ViewAt:forall id position,wf_parameter_position parameters id=Some position ->
    forall v,env id=Some (FloatingMemrefBinding Binary32 v) -> argument_view values position=Some v).
  { intros id position Found v Bound.
    destruct (wf_position_from_sound _ _ _ _ Found) as [_ [ty At]];rewrite Nat.sub_0_r in At.
    destruct (ParameterEnvironment _ _ _ At) as [binding [Value Known]].
    rewrite Bound in Known;injection Known as <-;unfold argument_view;rewrite Value;reflexivity. }
  destruct (pgx_positionsb_sound _ _ input Positions ltac:(left;reflexivity)) as [position Position].
  exists final,position,(views input).
  split;[exact Execute|split;[exact Index|split;[exact Position|split;[exact (ViewAt _ _ Position _ W)|split]]]].
  - intros Model id p position' v Member Found View consumer.
    destruct (Outputs _ _ Member) as [Bound _].
    rewrite (ViewAt _ _ Found _ Bound) in View;injection View as <-.
    exact (phase_krsc_weight_precondition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Contract ParameterEnvironment ContextChecked
      (pgx_upper_sound _ _ _ _ first ParameterEnvironment Upper) W Model Run id p (views id) Member Bound consumer).
  - intros alloc Apart;apply Frame;intros Member.
    apply in_map_iff in Member as [[id p] [Same Member]];unfold pg_output_allocation in Same;cbn [fst] in Same.
    assert (Id:In id (input::map fst ((output,first)::tail))) by (right;apply in_map_iff;exists (id,p);split;[reflexivity|exact Member]).
    destruct (pgx_positionsb_sound _ _ _ Positions Id) as [position' Found].
    destruct (Outputs _ _ Member) as [Bound _].
    exact (Apart id p position' (views id) Member Found (ViewAt _ _ Found _ Bound) (eq_sym Same)).
Qed.

(** ** Frames of a stage: the allocations it leaves unchanged *)
Open Scope nat_scope.
Definition wpr_frame (before after:byte_memory) (written:list nat) :=
  forall id,~In id written -> one_allocation_agreement after before id.

Lemma wpr_frame_refreshed : forall entries middle written,
  memory_initialized_extension (listed_memory entries) middle ->
  (forall id a,~In id written -> listed_memory entries id=Some a -> one_allocation_agreement middle (listed_memory entries) id) ->
  wpr_frame (listed_memory entries) (listed_memory (refreshed_entries middle entries)) written.
Proof.
  intros entries middle written Ext Mid id Out.
  destruct (listed_memory entries id) as [a|] eqn:Listed.
  - eapply ttx_agree_trans;[apply ttx_equiv_agree,refreshed_memory_equiv,Ext|].
    exact (Mid id a Out Listed).
  - unfold one_allocation_agreement;rewrite refreshed_lookup,Listed;cbn;exact I.
Qed.

(** The watched words: the NHWC words below [n], the model words of the weight, and the phase weight views. *)
Definition wpr_xok cfg context (m:byte_memory) vn n := forall i,i<n -> wcf_wordb (tc_view_words cfg context m vn i)=true.
Definition wpr_model cfg context (m:byte_memory) vw := forall j,wcf_model_wordb (tc_load_word cfg context m vw j)=true.
Definition wpr_wok cfg context (m:byte_memory) (views:list memref_descriptor) :=
  forall v,In v views -> wcf_words_in_range (tc_view_words cfg context m v).

Lemma wpr_frame_words : forall cfg context before after written v,wpr_frame before after written ->
  ~In (view_allocation v) written -> forall j,tc_view_words cfg context after v j=tc_view_words cfg context before v j.
Proof. intros cfg context before after written v Frame Out j;apply ttx_words_agree,Frame,Out. Qed.
Lemma wpr_frame_load : forall cfg context before after written v,wpr_frame before after written ->
  ~In (view_allocation v) written -> forall j,tc_load_word cfg context after v j=tc_load_word cfg context before v j.
Proof. intros cfg context before after written v Frame Out j;apply ttx_load_agree,Frame,Out. Qed.

(** ** The stage a component declares *)
Lemma wpr_wp_none : forall target (c:source_mixed_pipeline_component target) plan recipe,
  mixed_pipeline_wc_plan target c=Some (plan,recipe) -> mixed_pipeline_wp_plan target c=None.
Proof.
  intros target c plan recipe Planned.
  destruct (mixed_pipeline_wc_plan_some _ _ _ _ Planned) as [[producers Policy] [T3 [Tc [Sg [Tg [Tq [Tqe [Wp _]]]]]]]].
  unfold mixed_pipeline_wp_plan;rewrite Policy,T3,Tc,Sg,Tg,Tq,Tqe;exact Wp.
Qed.
Lemma wpr_profile_wc : forall mparams params wnative native target (c:source_mixed_pipeline_component target) plan recipe,
  mixed_pipeline_wc_plan target c=Some (plan,recipe) ->
  mixed_pipeline_stage_profile mparams params wnative native target c=
    wc_mixed_stage params wnative target (mixed_pipeline_component c) plan recipe.
Proof.
  intros mparams params wnative native target c plan recipe Planned.
  unfold mixed_pipeline_stage_profile;rewrite (wpr_wp_none _ _ _ _ Planned),Planned;reflexivity.
Qed.
Lemma wpr_at_wc : forall params wnative native target (c:source_mixed_pipeline_component target) plan recipe,
  mixed_pipeline_wc_plan target c=Some (plan,recipe) ->
  mixed_pipeline_stage_at params wnative native target c=wc_mixed_stage params wnative target (mixed_pipeline_component c) plan recipe.
Proof.
  intros params wnative native target c plan recipe Planned.
  unfold mixed_pipeline_stage_at;rewrite (wpr_wp_none _ _ _ _ Planned),Planned;reflexivity.
Qed.

From Kcert.Analyses.tf32conv Require Import WgmmaPhaseStoreRecipe WgmmaConvFoldRecipe.
From Kcert.Emit Require Import WgmmaPhaseStorePrinter.

Lemma wpr_wci_earlier target c p r : mixed_pipeline_wci_plan target c=Some (p,r) ->
  mixed_pipeline_wp_plan target c=None /\ mixed_pipeline_wc_plan target c=None /\
  mixed_pipeline_wpi_plan target c=None /\ mixed_pipeline_wce_plan target c=None /\ mixed_pipeline_wcm_plan target c=None /\
  mixed_pipeline_wpe_plan target c=None.
Proof.
  intros Selected. destruct (mixed_pipeline_wci_plan_some _ _ _ _ Selected) as [[ps Policy]
    [T3 [Tc [Sg [Tg [Tq [Tqe [Wp [Wc [Wpi [Wce [Wcm [Wpe Found]]]]]]]]]]]]].
  unfold mixed_pipeline_wp_plan,mixed_pipeline_wc_plan,mixed_pipeline_wpi_plan,mixed_pipeline_wce_plan,mixed_pipeline_wcm_plan,
    mixed_pipeline_wpe_plan.
  rewrite Policy,T3,Tc,Sg,Tg,Tq,Tqe,Wp,Wc,Wpi,Wce,Wcm,Wpe. repeat split.
Qed.

Lemma wpr_profile_wci mparams params wnative native target c p r :
  mixed_pipeline_wci_plan target c=Some (p,r) ->
  mixed_pipeline_stage_profile mparams params wnative native target c=
    wci_mixed_stage params wnative target (mixed_pipeline_component c) p r.
Proof. intros H;destruct (wpr_wci_earlier _ _ _ _ H) as [A [B [C [D [E F]]]]].
  unfold mixed_pipeline_stage_profile;rewrite A,B,C,D,E,F,H;reflexivity. Qed.
Lemma wpr_at_wci params wnative native target c p r :
  mixed_pipeline_wci_plan target c=Some (p,r) ->
  mixed_pipeline_stage_at params wnative native target c=wci_mixed_stage params wnative target (mixed_pipeline_component c) p r.
Proof. intros H;destruct (wpr_wci_earlier _ _ _ _ H) as [A [B [C [D [E F]]]]].
  unfold mixed_pipeline_stage_at;rewrite A,B,C,D,E,F,H;reflexivity. Qed.

(** The fused-epilogue and fold convolutions: no earlier branch of the stage map takes them. *)
Lemma wpr_wce_earlier target c p r : mixed_pipeline_wce_plan target c=Some (p,r) ->
  mixed_pipeline_wp_plan target c=None /\ mixed_pipeline_wc_plan target c=None /\ mixed_pipeline_wpi_plan target c=None.
Proof.
  intros Selected. destruct (mixed_pipeline_wce_plan_some _ _ _ _ Selected) as [[ps Policy]
    [T3 [Tc [Sg [Tg [Tq [Tqe [Wp [Wc [Wpi Found]]]]]]]]]].
  unfold mixed_pipeline_wp_plan,mixed_pipeline_wc_plan,mixed_pipeline_wpi_plan.
  rewrite Policy,T3,Tc,Sg,Tg,Tq,Tqe,Wp,Wc,Wpi. repeat split.
Qed.
Lemma wpr_wcm_earlier target c p r : mixed_pipeline_wcm_plan target c=Some (p,r) ->
  mixed_pipeline_wp_plan target c=None /\ mixed_pipeline_wc_plan target c=None /\ mixed_pipeline_wpi_plan target c=None /\
  mixed_pipeline_wce_plan target c=None.
Proof.
  intros Selected. destruct (mixed_pipeline_wcm_plan_some _ _ _ _ Selected) as [[ps Policy]
    [T3 [Tc [Sg [Tg [Tq [Tqe [Wp [Wc [Wpi [Wce Found]]]]]]]]]]].
  unfold mixed_pipeline_wp_plan,mixed_pipeline_wc_plan,mixed_pipeline_wpi_plan,mixed_pipeline_wce_plan.
  rewrite Policy,T3,Tc,Sg,Tg,Tq,Tqe,Wp,Wc,Wpi,Wce. repeat split.
Qed.
Lemma wpr_profile_wce mparams params wnative native target c p r :
  mixed_pipeline_wce_plan target c=Some (p,r) ->
  mixed_pipeline_stage_profile mparams params wnative native target c=
    wce_mixed_stage params wnative target (mixed_pipeline_component c) p r.
Proof. intros H;destruct (wpr_wce_earlier _ _ _ _ H) as [A [B C]].
  unfold mixed_pipeline_stage_profile;rewrite A,B,C,H;reflexivity. Qed.
Lemma wpr_at_wce params wnative native target c p r :
  mixed_pipeline_wce_plan target c=Some (p,r) ->
  mixed_pipeline_stage_at params wnative native target c=wce_mixed_stage params wnative target (mixed_pipeline_component c) p r.
Proof. intros H;destruct (wpr_wce_earlier _ _ _ _ H) as [A [B C]].
  unfold mixed_pipeline_stage_at;rewrite A,B,C,H;reflexivity. Qed.
Lemma wpr_profile_wcm mparams params wnative native target c p r :
  mixed_pipeline_wcm_plan target c=Some (p,r) ->
  mixed_pipeline_stage_profile mparams params wnative native target c=
    wcm_mixed_stage params wnative target (mixed_pipeline_component c) p r.
Proof. intros H;destruct (wpr_wcm_earlier _ _ _ _ H) as [A [B [C D]]].
  unfold mixed_pipeline_stage_profile;rewrite A,B,C,D,H;reflexivity. Qed.
Lemma wpr_at_wcm params wnative native target c p r :
  mixed_pipeline_wcm_plan target c=Some (p,r) ->
  mixed_pipeline_stage_at params wnative native target c=wcm_mixed_stage params wnative target (mixed_pipeline_component c) p r.
Proof. intros H;destruct (wpr_wcm_earlier _ _ _ _ H) as [A [B [C D]]].
  unfold mixed_pipeline_stage_at;rewrite A,B,C,D,H;reflexivity. Qed.

(** The convolution stages a stage map declares: every [wgmma] convolution plan of [wcr_conv_plan] gets its stage. *)
Definition wpr_conv_stages target params wnative (stage:source_mixed_pipeline_component target->mixed_pipeline_stage target) : Prop :=
  (forall c plan recipe,mixed_pipeline_wc_plan target c=Some (plan,recipe) ->
    stage c=wc_mixed_stage params wnative target (mixed_pipeline_component c) plan recipe) /\
  (forall c plan recipe,mixed_pipeline_wci_plan target c=Some (plan,recipe) ->
    stage c=wci_mixed_stage params wnative target (mixed_pipeline_component c) plan recipe) /\
  (forall c plan recipe,mixed_pipeline_wce_plan target c=Some (plan,recipe) ->
    stage c=wce_mixed_stage params wnative target (mixed_pipeline_component c) plan recipe) /\
  (forall c plan r,mixed_pipeline_wcm_plan target c=Some (plan,r) ->
    stage c=wcm_mixed_stage params wnative target (mixed_pipeline_component c) plan r).
Lemma wpr_conv_stages_profile : forall mparams params wnative native target,
  wpr_conv_stages target params wnative (mixed_pipeline_stage_profile mparams params wnative native target).
Proof.
  intros mparams params wnative native target;repeat split;intros c plan recipe Planned.
  - apply wpr_profile_wc;exact Planned.
  - apply wpr_profile_wci;exact Planned.
  - apply wpr_profile_wce;exact Planned.
  - apply wpr_profile_wcm;exact Planned.
Qed.
Lemma wpr_conv_stages_at : forall params wnative native target,
  wpr_conv_stages target params wnative (mixed_pipeline_stage_at params wnative native target).
Proof.
  intros params wnative native target;repeat split;intros c plan recipe Planned.
  - apply wpr_at_wc;exact Planned.
  - apply wpr_at_wci;exact Planned.
  - apply wpr_at_wce;exact Planned.
  - apply wpr_at_wcm;exact Planned.
Qed.

(** ** Bound arguments *)
Lemma wpr_arguments_forall2 : forall target (components:list (source_mixed_pipeline_component target)) values arguments,
  source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments ->
  Forall2 (fun c a=>bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c)) values=Some a) components arguments.
Proof.
  intros target components;induction components as [|c rest IH];intros values arguments Bound;
    cbn [map source_pipeline_arguments] in Bound.
  - injection Bound as <-;constructor.
  - destruct (bind_pipeline_arguments _ values) as [a|] eqn:A;[|discriminate].
    destruct (source_pipeline_arguments target (map mixed_pipeline_component rest) values) as [following|] eqn:F;[|discriminate].
    injection Bound as <-;constructor;[exact A|exact (IH _ _ F)].
Qed.

Definition wpr_watched_views values (args:list nat) : list memref_descriptor :=
  flat_map (fun a=>match argument_view values a with Some v=>[v] | None=>[] end) args.
Lemma wpr_watched_views_in : forall values args a v,In a args -> argument_view values a=Some v ->
  In v (wpr_watched_views values args).
Proof.
  intros values args a v Member View;unfold wpr_watched_views;apply in_flat_map;exists a;split;[exact Member|].
  rewrite View;left;reflexivity.
Qed.

(** ** The gather stages *)
Fixpoint wpr_collect {A B} (f:A->option B) (l:list A) : option (list B) :=
  match l with
  | []=>Some []
  | x::rest=>match f x,wpr_collect f rest with Some y,Some ys=>Some (y::ys) | _,_=>None end end.
Lemma wpr_collect_in : forall A B (f:A->option B) l ys,wpr_collect f l=Some ys ->
  (forall x,In x l -> exists y,f x=Some y /\ In y ys) /\ (forall y,In y ys -> exists x,In x l /\ f x=Some y).
Proof.
  intros A B f l;induction l as [|x rest IH];intros ys Collected;cbn in Collected.
  - injection Collected as <-;split;intros ? [].
  - destruct (f x) as [y|] eqn:Fx;[|discriminate].
    destruct (wpr_collect f rest) as [tail|] eqn:Rest;[|discriminate].
    injection Collected as <-;destruct (IH _ eq_refl) as [Fwd Bwd];split.
    + intros x' [<-|Member];[exists y;split;[exact Fx|left;reflexivity]|].
      destruct (Fwd _ Member) as [y' [F' In']];exists y';split;[exact F'|right;exact In'].
    + intros y' [<-|Member];[exists x;split;[left;reflexivity|exact Fx]|].
      destruct (Bwd _ Member) as [x' [In' F']];exists x';split;[right;exact In'|exact F'].
Qed.

(** The output arguments of a gather component whose input is the pipeline argument [aw]. *)
Definition wpr_gather_outputs target (c:source_mixed_pipeline_component target) values (aw:nat) (rounded:bool) (limit:nat) : option (list nat) :=
  match mixed_pipeline_policy c,pgx_pipeline_recipe target (mixed_pipeline_component c) with
  | PipelineExactPolicy,Some (g,input,group)=>
    let parameters:=subgroup_origin_parameters
      (source_api_native_origin target (pipeline_session _ (mixed_pipeline_component c))) in
    let b:=pipeline_arguments _ (mixed_pipeline_component c) in
    match wf_parameter_position parameters input with
    | Some pin=>match wcr_binding b pin with
      | Some a=>if Nat.eqb a aw && Bool.eqb (pg_rounded g) rounded &&
        (rounded || Nat.leb (Z.to_nat (pg_input_words g)) limit) &&
        match bind_pipeline_arguments b values with
        | Some args=>pgx_upper_okb parameters args g | None=>false end then
          wpr_collect (fun entry=>match wf_parameter_position parameters (fst entry) with
            | Some position=>wcr_binding b position | None=>None end) group
        else None
      | None=>None end
    | None=>None end
  | _,_=>None end.
Definition wpr_allocations values (args:list nat) : option (list nat) := wpr_collect (wcr_allocation values) args.
(** A gather whose outputs lie outside [forbidden] (the NHWC, the weight and the earlier outputs' allocations). *)
Definition wpr_gather_okb target (c:source_mixed_pipeline_component target) values aw rounded limit (forbidden:list nat) : option (list nat) :=
  match wpr_gather_outputs target c values aw rounded limit with
  | Some outs=>match wpr_allocations values outs with
    | Some ids=>if forallb (fun id=>negb (existsb (Nat.eqb id) forbidden)) ids then Some outs else None
    | None=>None end
  | None=>None end.

Lemma wpr_absent_word : forall cfg context (m:byte_memory) v j,m (view_allocation v)=None ->
  tc_load_word cfg context m v j=0%Z.
Proof.
  intros cfg context m v j Absent;unfold tc_load_word;rewrite runtime_load_erasure_equation.
  destruct (runtime_view_check _);[|reflexivity].
  cbn [runtime_view_layout];unfold eval_memref_load,admit_descriptor.
  destruct (descriptor_shape_check _ _);[|reflexivity].
  rewrite Absent;reflexivity.
Qed.
Lemma wpr_model_premised : forall cfg context memory values vpremises npremises position view,
  value_premises_valid Index64 cfg (execution_access_context context) memory values vpremises ->
  normal_premises_valid Index64 cfg (execution_access_context context) memory values npremises ->
  wcr_value_coversb vpremises position=true -> wcr_normal_coversb npremises position=true ->
  argument_view values position=Some view -> wpr_model cfg context memory view.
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
  rewrite tc_load_word_premise.
  destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[|vm_compute;reflexivity].
  exact (proj2 (wcf_premise_model_word _ _ Power (VWords _ _ Word) (NWords _ _ Word))).
Qed.

Open Scope list_scope.
Lemma wpr_gather_step : forall target values aw vw (rounded:bool) limit,argument_view values aw=Some vw ->
  forall c a entries source middle outs forbidden,
  wpr_gather_okb target c values aw rounded limit forbidden=Some outs ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c)) values=Some a ->
  pipeline_component_callers target (mixed_pipeline_component c) a entries ->
  pipeline_component_outcome target false (mixed_pipeline_component c) a entries source ->
  byte_memory_equiv source middle -> memory_initialized_extension (listed_memory entries) middle ->
  (if rounded then wpr_model (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) vw
   else wpr_xok (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) vw limit) ->
  mixed_pipeline_policy c=PipelineExactPolicy /\
  exists ids,wpr_allocations values outs=Some ids /\ (forall id,In id ids -> ~In id forbidden) /\
    (forall a' v,In a' outs -> argument_view values a'=Some v -> In (view_allocation v) ids) /\
    wpr_frame (listed_memory entries) (listed_memory (refreshed_entries middle entries)) ids /\
    wpr_wok (source_contract_memory target) (source_subgroup_context target) (listed_memory (refreshed_entries middle entries)) (wpr_watched_views values outs).
Proof.
  intros target values aw vw rounded limit Vw c a entries source middle outs forbidden Check A Caller Source Rel Ext Model.
  unfold wpr_gather_okb in Check.
  destruct (wpr_gather_outputs target c values aw rounded limit) as [outs'|] eqn:Outputs;[|discriminate].
  destruct (wpr_allocations values outs') as [ids|] eqn:Ids;[|discriminate].
  destruct (forallb _ ids) eqn:Fresh;[|discriminate].
  injection Check as ->.
  unfold wpr_gather_outputs in Outputs.
  destruct (mixed_pipeline_policy c) eqn:Policy;try discriminate.
  destruct (pgx_pipeline_recipe target (mixed_pipeline_component c)) as [[[g input] group]|] eqn:Recipe;[|discriminate].
  set (session:=pipeline_session _ (mixed_pipeline_component c)) in *.
  set (parameters:=subgroup_origin_parameters (source_api_native_origin target session)) in *.
  set (b:=pipeline_arguments _ (mixed_pipeline_component c)) in *.
  destruct (wf_parameter_position parameters input) as [pin|] eqn:Pin;[|discriminate].
  destruct (wcr_binding b pin) as [aw'|] eqn:Bw;[|discriminate].
  fold b in A;rewrite A in Outputs.
  destruct (Nat.eqb aw' aw && _ && _ && _) eqn:Mode;[|discriminate].
  repeat rewrite andb_true_iff in Mode;destruct Mode as [[[Same Round] Limit] Upper].
  apply Nat.eqb_eq in Same;subst aw'. apply Bool.eqb_prop in Round.
  split;[reflexivity|].
  destruct (wpr_collect_in _ _ _ _ _ Outputs) as [OutFwd OutBwd].
  destruct (wpr_collect_in _ _ _ _ _ Ids) as [IdFwd IdBwd].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  unfold pgx_pipeline_recipe in Recipe;fold session in Recipe.
  destruct (pgx_source_effect target session g input group a entries Recipe Upper Input)
    as [final [posw [w [Execute [Index [PosW [WView [Words FrameF]]]]]]]].
  fold parameters in PosW,Words,FrameF.
  rewrite Pin in PosW;injection PosW as <-.
  rewrite (wcr_bind_view _ _ _ _ _ A Bw),Vw in WView;injection WView as <-.
  pose proof (ttx_outcome_execute _ _ _ _ _ _ Caller Execute Source) as Out.
  (* allocations of the outputs *)
  assert (OutAlloc:forall a' v,In a' outs -> argument_view values a'=Some v -> In (view_allocation v) ids).
  { intros a' v Member View;destruct (IdFwd _ Member) as [id [Alloc InIds]].
    unfold wcr_allocation in Alloc;rewrite View in Alloc;injection Alloc as <-;exact InIds. }
  (* every output of the group is one of [outs] *)
  assert (GroupOut:forall id p position v,In (id,p) group -> wf_parameter_position parameters id=Some position ->
    argument_view a position=Some v -> exists a',In a' outs /\ argument_view values a'=Some v).
  { intros id p position v Member Found View.
    destruct (OutFwd _ Member) as [a' [Binding InOuts]];cbn [fst] in Binding;rewrite Found in Binding.
    exists a';split;[exact InOuts|rewrite <-(wcr_bind_view _ _ _ _ _ A Binding);exact View]. }
  exists ids;split;[exact Ids|split;[|split;[exact OutAlloc|split]]].
  - intros id Member Bad.
    rewrite forallb_forall in Fresh;specialize (Fresh id Member).
    assert (existsb (Nat.eqb id) forbidden=true) by (apply existsb_exists;exists id;split;[exact Bad|apply Nat.eqb_refl]).
    rewrite H in Fresh;discriminate.
  - apply wpr_frame_refreshed;[exact Ext|].
    intros id al NotIn Listed.
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Rel|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Out|].
    eapply ttx_agree_trans;[eapply ttx_caller_result_agree,Listed|].
    unfold one_allocation_agreement;rewrite FrameF;[apply ttx_agree_refl|].
    intros id' p position v Member Found View Same;subst id.
    destruct (GroupOut _ _ _ _ Member Found View) as [a' [InOuts View']].
    exact (NotIn (OutAlloc _ _ InOuts View')).
  - intros v Member i.
    unfold wpr_watched_views in Member;apply in_flat_map in Member as [a' [InOuts View]].
    destruct (argument_view values a') as [v'|] eqn:A';[|contradiction].
    destruct View as [->|[]].
    destruct (OutBwd _ InOuts) as [[id p] [Member Binding]];cbn [fst] in Binding.
    destruct (wf_parameter_position parameters id) as [position|] eqn:Found;[|discriminate].
    assert (View:argument_view a position=Some v) by (rewrite (wcr_bind_view _ _ _ _ _ A Binding);exact A').
    assert (Operand:forall j,(0<=j<pg_input_words g)%Z ->
      pg_operand_wordb g (tc_load_word (source_contract_memory target) (source_subgroup_context target)
        (listed_memory entries) vw j)=true).
    { intros j J;unfold pg_operand_wordb;rewrite Round;destruct rounded;[apply Model|].
      cbn in Limit;apply Nat.leb_le in Limit.
      specialize (Model (Z.to_nat j) ltac:(lia));unfold tc_view_words in Model;rewrite Z2Nat.id in Model by lia;exact Model. }
    pose proof (Words Operand id p position v Member Found View (source_subgroup_context target)) as InRange.
    destruct (listed_memory entries (view_allocation v)) as [al|] eqn:Listed.
    + rewrite (ttx_words_agree _ _ _ final v);[exact (InRange i)|].
      eapply ttx_agree_trans;[apply ttx_equiv_agree,refreshed_memory_equiv,Ext|].
      eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Rel|].
      eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Out|].
      eapply ttx_caller_result_agree,Listed.
    + unfold tc_view_words;rewrite wpr_absent_word;[exact wcf_zero|].
      rewrite refreshed_lookup,Listed;reflexivity.
Qed.

(** The weight argument: the input of a phase gather. *)
Definition wpr_weight_argument target (c:source_mixed_pipeline_component target) : option nat :=
  match pgx_pipeline_recipe target (mixed_pipeline_component c) with
  | Some (_,input,_)=>
    let parameters:=subgroup_origin_parameters
      (source_api_native_origin target (pipeline_session _ (mixed_pipeline_component c))) in
    match wf_parameter_position parameters input with
    | Some pin=>wcr_binding (pipeline_arguments _ (mixed_pipeline_component c)) pin | None=>None end
  | None=>None end.

(** ** The exact gathers of [RoundedGather] (#1092)
    The pair, stacked, folded and bias gathers: each written word is a copy of an input word, or tf32-rna/v1 of one,
    or +0. *)
Definition rgx_stage_recipe (original:subgroup_native_origin) schema : option (Z*list rg_chunk) :=
  match subgroup_origin_index original with
  | Index64=>match rg_stage_check (subgroup_origin_parameters original) schema (subgroup_origin_body original) with
    | Some (n,chunks)=>if pgx_positionsb (subgroup_origin_parameters original) (map rg_input chunks++map rg_output chunks)
        then Some (n,chunks) else None
    | None=>None end
  | Index32=>None end.
Definition rgx_pipeline_recipe target (component:source_pipeline_component target) :=
  let session:=pipeline_session _ component in
  rgx_stage_recipe (source_api_native_origin target session) (session_schema _ session).
Definition rgx_transform (rounded:bool) word := if rounded then tf32_rna_word word else word.

Theorem rgx_source_effect : forall target (session:source_session target) n chunks values entries,
  let original:=source_api_native_origin target session in
  let parameters:=subgroup_origin_parameters original in
  rgx_stage_recipe original (session_schema _ session)=Some (n,chunks) ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  source_contract_index target=Index64 /\
  (forall c pin pout vin vout,In c chunks -> wf_parameter_position parameters (rg_input c)=Some pin ->
    wf_parameter_position parameters (rg_output c)=Some pout ->
    argument_view values pin=Some vin -> argument_view values pout=Some vout ->
    (forall j,wcf_wordb (rgx_transform (rg_rounded c) (tc_load_word cfg context memory vin j))=true) ->
    forall consumer,wcf_words_in_range (tc_view_words cfg consumer final vout)) /\
  (forall alloc,(forall c pout vout,In c chunks -> wf_parameter_position parameters (rg_output c)=Some pout ->
      argument_view values pout=Some vout -> alloc<>view_allocation vout) -> final alloc=memory alloc).
Proof.
  intros target session n chunks values entries original parameters Selected Input cfg context memory.
  unfold rgx_stage_recipe in Selected.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  destruct (rg_stage_check _ _ _) as [[n' chunks']|] eqn:Checked;[|discriminate].
  destruct (pgx_positionsb _ _) eqn:Positions;[|discriminate].
  injection Selected as -> ->.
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
  rewrite Index in Run.
  fold parameters in Contract,ParameterEnvironment,Checked,Positions.
  set (env:=argument_environment arguments) in *.
  destruct (rg_contract_words _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Contract ParameterEnvironment ContextChecked Run)
    as [views [Bound [Extents [_ [Words Frame]]]]].
  assert (ViewAt:forall id position,wf_parameter_position parameters id=Some position ->
    forall v,env id=Some (FloatingMemrefBinding Binary32 v) -> argument_view values position=Some v).
  { intros id position Found v B.
    destruct (wf_position_from_sound _ _ _ _ Found) as [_ [ty At]];rewrite Nat.sub_0_r in At.
    destruct (ParameterEnvironment _ _ _ At) as [binding [Value Known]].
    rewrite B in Known;injection Known as <-;unfold argument_view;rewrite Value;reflexivity. }
  exists final;split;[exact Execute|split;[exact Index|split]].
  - intros c pin pout vin vout Member Pin Pout Vin Vout Operand consumer.
    destruct (Bound c Member) as [Bin [Bout [Width [Offset Strides]]]].
    rewrite (ViewAt _ _ Pin _ Bin) in Vin;injection Vin as <-.
    rewrite (ViewAt _ _ Pout _ Bout) in Vout;injection Vout as <-.
    apply (pg_read_words_in_range _ _ _ _ _ Width Offset (Extents _ Member) Strides).
    intros i Range;destruct (Words c Member i Range) as [word [At Word]].
    exists word;split;[exact At|].
    specialize (Operand);unfold rg_word,rgx_transform in *;destruct (rg_rounded c).
    + destruct Word as [->|[j ->]].
      * split;[unfold floating_raw_valid;cbn;lia|exact wcf_zero].
      * split;[apply tf32_rna_word_valid,tc_load_word_valid|apply Operand].
    + destruct Word as [j ->];split;[apply tc_load_word_valid|apply Operand].
  - intros alloc Apart;apply Frame;intros Member.
    apply in_map_iff in Member as [c [Same Member]];unfold rg_output_allocation in Same.
    assert (Id:In (rg_output c) (map rg_input chunks++map rg_output chunks))
      by (apply in_or_app;right;apply in_map,Member).
    destruct (pgx_positionsb_sound _ _ _ Positions Id) as [pout Found].
    destruct (Bound c Member) as [_ [Bout _]].
    exact (Apart c pout (views (rg_output c)) Member Found (ViewAt _ _ Found _ Bout) (eq_sym Same)).
Qed.

(** ** The walk
    The state of the walk: the premised caller arguments [model] (every word is a model word), the views [st] whose
    words are in range ([None]: every word; [Some n]: the words below [n]), and the allocations [watched] of both,
    which no later stage may write. An exact stage is a rounded transpose of a premised or in-range view, a phase
    gather, or a [RoundedGather] gather; a [wgmma] convolution stage reads an in-range input and weight and is
    marked. The walk ends at the first stage it does not certify; the stages after it keep their declared
    relations. *)
Definition wpr_vok cfg context (m:byte_memory) v (limit:option nat) :=
  match limit with None=>wcf_words_in_range (tc_view_words cfg context m v) | Some n=>wpr_xok cfg context m v n end.
Fixpoint wpr_lookup (st:list (nat*option nat)) a : option (option nat) :=
  match st with []=>None | (b,l)::rest=>if Nat.eqb a b then Some l else wpr_lookup rest a end.
Lemma wpr_lookup_in : forall st a l,wpr_lookup st a=Some l -> In (a,l) st.
Proof.
  induction st as [|[b l'] rest IH];intros a l Found;cbn in Found;[discriminate|].
  destruct (Nat.eqb_spec a b) as [->|_];[injection Found as ->;left;reflexivity|right;exact (IH _ _ Found)].
Qed.
Definition wpr_memberb (watched:list nat) id := existsb (Nat.eqb id) watched.
Lemma wpr_memberb_in : forall watched id,wpr_memberb watched id=true <-> In id watched.
Proof.
  intros watched id;unfold wpr_memberb;rewrite existsb_exists;split.
  - intros [x [Member E]];apply Nat.eqb_eq in E;subst;exact Member.
  - intros Member;exists id;split;[exact Member|apply Nat.eqb_refl].
Qed.
Definition wpr_fullb (st:list (nat*option nat)) a := match wpr_lookup st a with Some None=>true | _=>false end.
Definition wpr_within (limit:option nat) words := match limit with None=>true | Some n=>Nat.leb words n end.

Definition wpr_inv cfg context (m:byte_memory) values (model:list nat) (st:list (nat*option nat)) (watched:list nat) :=
  (forall a,In a model -> exists v,argument_view values a=Some v /\ In (view_allocation v) watched /\ wpr_model cfg context m v) /\
  (forall a l,In (a,l) st -> exists v,argument_view values a=Some v /\ In (view_allocation v) watched /\ wpr_vok cfg context m v l).

Lemma wpr_inv_frame : forall cfg context before after written values model st watched,
  wpr_frame before after written -> (forall id,In id written -> ~In id watched) ->
  wpr_inv cfg context before values model st watched -> wpr_inv cfg context after values model st watched.
Proof.
  intros cfg context before after written values model st watched Frame Apart [Model State].
  assert (Out:forall v,In (view_allocation v) watched -> ~In (view_allocation v) written)
    by (intros v W Bad;exact (Apart _ Bad W)).
  split.
  - intros a Member;destruct (Model a Member) as [v [V [W M]]];exists v;split;[exact V|split;[exact W|]].
    intros j;rewrite (wpr_frame_load _ _ _ _ _ _ Frame (Out _ W));apply M.
  - intros a l Member;destruct (State a l Member) as [v [V [W Ok]]];exists v;split;[exact V|split;[exact W|]].
    destruct l as [n|];cbn in Ok|-*.
    + intros i I;rewrite (wpr_frame_words _ _ _ _ _ _ Frame (Out _ W));exact (Ok i I).
    + intros i;rewrite (wpr_frame_words _ _ _ _ _ _ Frame (Out _ W));exact (Ok i).
Qed.

(** A view in range at every word (or a model view) reads, at any index, a word whose tf32-rna/v1 rounding is in
    range; an in-range view also reads in-range words. *)
Lemma wpr_full_load : forall cfg context m v,wcf_words_in_range (tc_view_words cfg context m v) ->
  forall j,wcf_wordb (tc_load_word cfg context m v j)=true.
Proof.
  intros cfg context m v Full j;destruct (Z.lt_ge_cases j 0) as [Negative|Positive].
  - rewrite rg_load_negative by exact Negative;exact wcf_zero.
  - specialize (Full (Z.to_nat j));unfold tc_view_words in Full;rewrite Z2Nat.id in Full by exact Positive;exact Full.
Qed.
Lemma wpr_full_rna : forall cfg context m v,wcf_words_in_range (tc_view_words cfg context m v) ->
  forall j,wcf_wordb (tf32_rna_word (tc_load_word cfg context m v j))=true.
Proof.
  intros cfg context m v Full j;rewrite wcf_rna;[apply wpr_full_load,Full|apply tc_load_word_valid|apply wpr_full_load,Full].
Qed.
Lemma wpr_model_rna : forall cfg context m v,wpr_model cfg context m v ->
  forall j,wcf_wordb (tf32_rna_word (tc_load_word cfg context m v j))=true.
Proof. intros cfg context m v Model j;apply wcf_rna_in_range;[apply tc_load_word_valid|apply Model]. Qed.

(** The final words of an exact stage's outputs, read in the next stage's memory. *)
Lemma wpr_exact_words : forall target (c:source_mixed_pipeline_component target) a entries source middle final v,
  pipeline_component_callers target (mixed_pipeline_component c) a entries ->
  source_api_execute target (pipeline_session _ (mixed_pipeline_component c))
    (initial_source_stage _ _ _ _ (session_admission _ (pipeline_session _ (mixed_pipeline_component c)))) a entries=
    Returned ([],final) ->
  pipeline_component_outcome target false (mixed_pipeline_component c) a entries source ->
  byte_memory_equiv source middle -> memory_initialized_extension (listed_memory entries) middle ->
  (forall consumer,wcf_words_in_range (tc_view_words (source_contract_memory target) consumer final v)) ->
  wcf_words_in_range (tc_view_words (source_contract_memory target) (source_subgroup_context target)
    (listed_memory (refreshed_entries middle entries)) v).
Proof.
  intros target c a entries source middle final v Caller Execute Source Rel Ext InRange i.
  pose proof (ttx_outcome_execute _ _ _ _ _ _ Caller Execute Source) as Out.
  destruct (listed_memory entries (view_allocation v)) as [al|] eqn:Listed.
  - rewrite (ttx_words_agree _ _ _ final v);[exact (InRange _ i)|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,refreshed_memory_equiv,Ext|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Rel|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Out|].
    eapply ttx_caller_result_agree,Listed.
  - unfold tc_view_words;rewrite wpr_absent_word;[exact wcf_zero|].
    rewrite refreshed_lookup,Listed;reflexivity.
Qed.
(** The frame of an exact stage that leaves every allocation outside [written] unchanged. *)
Lemma wpr_exact_frame : forall target (c:source_mixed_pipeline_component target) a entries source middle final written,
  pipeline_component_callers target (mixed_pipeline_component c) a entries ->
  source_api_execute target (pipeline_session _ (mixed_pipeline_component c))
    (initial_source_stage _ _ _ _ (session_admission _ (pipeline_session _ (mixed_pipeline_component c)))) a entries=
    Returned ([],final) ->
  pipeline_component_outcome target false (mixed_pipeline_component c) a entries source ->
  byte_memory_equiv source middle -> memory_initialized_extension (listed_memory entries) middle ->
  (forall alloc,~In alloc written -> final alloc=listed_memory entries alloc) ->
  wpr_frame (listed_memory entries) (listed_memory (refreshed_entries middle entries)) written.
Proof.
  intros target c a entries source middle final written Caller Execute Source Rel Ext Frame.
  pose proof (ttx_outcome_execute _ _ _ _ _ _ Caller Execute Source) as Out.
  apply wpr_frame_refreshed;[exact Ext|].
  intros id al NotIn Listed.
  eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Rel|].
  eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Out|].
  eapply ttx_agree_trans;[eapply ttx_caller_result_agree,Listed|].
  unfold one_allocation_agreement;rewrite (Frame _ NotIn);apply ttx_agree_refl.
Qed.

(** *** A rounded transpose of a premised or in-range view *)
Definition wpr_tstep target (c:source_mixed_pipeline_component target) values (model:list nat) st watched :
    option (nat*nat*nat) :=
  match ttx_pipeline_recipe target (mixed_pipeline_component c) with
  | Some (_,_,s0,(in0,out0,r0))=>
    let b0:=pipeline_arguments _ (mixed_pipeline_component c) in
    match wcr_binding b0 in0,wcr_binding b0 out0,bind_pipeline_arguments b0 values with
    | Some ai,Some ao,Some a0=>match wcr_rows a0 r0,wcr_allocation values ao with
      | Some rows0,Some ido=>
        if (wpr_memberb model ai || wpr_fullb st ai) && negb (wpr_memberb watched ido)
        then Some (ao,rows0*tt_channels s0,ido) else None
      | _,_=>None end
    | _,_,_=>None end
  | None=>None end.

Lemma wpr_tstep_sound : forall target (c:source_mixed_pipeline_component target) values model st watched a entries source
    middle ao n0 ido,
  wpr_tstep target c values model st watched=Some (ao,n0,ido) ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c)) values=Some a ->
  pipeline_component_callers target (mixed_pipeline_component c) a entries ->
  pipeline_component_outcome target false (mixed_pipeline_component c) a entries source ->
  byte_memory_equiv source middle -> memory_initialized_extension (listed_memory entries) middle ->
  wpr_inv (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) values model st watched ->
  ~In ido watched /\ exists vo,argument_view values ao=Some vo /\ view_allocation vo=ido /\
  wpr_frame (listed_memory entries) (listed_memory (refreshed_entries middle entries)) [ido] /\
  wpr_xok (source_contract_memory target) (source_subgroup_context target) (listed_memory (refreshed_entries middle entries)) vo n0.
Proof.
  intros target c values model st watched a entries source middle ao n0 ido Check A Caller Source Rel Ext [Model State].
  unfold wpr_tstep in Check.
  destruct (ttx_pipeline_recipe target (mixed_pipeline_component c)) as [[[[sy0 i0] s0] [[in0 out0] r0]]|] eqn:R0;
    [|discriminate].
  destruct (wcr_binding _ in0) as [ai|] eqn:Bx;[|discriminate].
  destruct (wcr_binding _ out0) as [ao'|] eqn:Bn;[|discriminate].
  rewrite A in Check.
  destruct (wcr_rows a r0) as [rows0|] eqn:Rows0;[|discriminate].
  destruct (wcr_allocation values ao') as [ido'|] eqn:Ido;[|discriminate].
  destruct (_ && _) eqn:Checks;[|discriminate].
  injection Check as -> <- ->.
  apply andb_true_iff in Checks as [Source0 Fresh];apply negb_true_iff in Fresh.
  split;[intros Bad;apply wpr_memberb_in in Bad;congruence|].
  destruct (wcr_allocation_view _ _ _ Ido) as [vo [Vo VoId]].
  exists vo;split;[exact Vo|split;[exact VoId|]].
  unfold ttx_pipeline_recipe in R0.
  destruct (contract_native_bound_plan Index64 _ _ (stage_source _ _ _ _ _ (pipeline_handle _ (mixed_pipeline_component c))))
    as [sites0|] eqn:Sites0;[|discriminate].
  destruct (ttx_source_bytes _ _ _ _ _ _ _ _ _ _ _ _ R0 Sites0 (pipeline_component_input_check _ _ _ _ Caller))
    as [n [ov [xv [al [final [RowsAt [XAt [OAt [El [Off [Str [Index [Rounded [Exec [Present Bytes]]]]]]]]]]]]]]].
  rewrite (wcr_bind_view _ _ _ _ _ A Bn),Vo in OAt;injection OAt as <-.
  rewrite (wcr_bind_view _ _ _ _ _ A Bx) in XAt.
  pose proof (wcr_rows_value _ _ _ _ RowsAt Rows0) as ->.
  pose proof (ttx_outcome_execute _ _ _ _ _ _ Caller Exec Source) as Out.
  set (cfg:=source_contract_memory target) in *;set (context:=source_subgroup_context target) in *.
  set (cells:=warp_fold_reference_cells _ _ (allocation_cells al)) in Bytes.
  set (written:=subgroup_output_memory (listed_memory entries) (view_allocation vo) al cells) in Bytes.
  (* the words of the input view round into range *)
  assert (Round:forall j,wcf_wordb (tf32_rna_word (tc_view_words cfg context (listed_memory entries) xv j))=true).
  { intros j;unfold tc_view_words.
    apply orb_true_iff in Source0 as [Premised|Full].
    - apply wpr_memberb_in in Premised;destruct (Model _ Premised) as [v [V [_ M]]].
      rewrite XAt in V;injection V as ->;apply wpr_model_rna,M.
    - unfold wpr_fullb in Full;destruct (wpr_lookup st ai) as [[l|]|] eqn:L;try discriminate.
      destruct (State _ _ (wpr_lookup_in _ _ _ L)) as [v [V [_ Ok]]].
      rewrite XAt in V;injection V as ->;apply wpr_full_rna,Ok. }
  assert (Step:forall id,(exists a,listed_memory entries id=Some a) ->
    one_allocation_agreement (listed_memory (refreshed_entries middle entries)) written id).
  { intros id [a' Listed].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,refreshed_memory_equiv,Ext|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Rel|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Out|].
    eapply ttx_agree_trans;[eapply ttx_caller_result_agree,Listed|].
    apply ttx_equiv_agree,Bytes. }
  split.
  - apply wpr_frame_refreshed;[exact Ext|].
    intros id a' NotIn Listed.
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Rel|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,byte_memory_equiv_sym,Out|].
    eapply ttx_agree_trans;[eapply ttx_caller_result_agree,Listed|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree,Bytes|].
    apply ttx_agree_sym,subgroup_output_memory_inputs;intros Same;apply NotIn;left;rewrite <-VoId;symmetry;exact Same.
  - intros i I;unfold tc_view_words.
    rewrite (ttx_load_agree _ _ _ written _ _ (Step _ (ex_intro _ _ Present))).
    apply ttx_written_in_range;try assumption;intros j;apply tc_load_word_valid.
Qed.

(** *** A phase gather of a premised weight, or a copy of in-range words *)
Definition wpr_pstep target (c:source_mixed_pipeline_component target) values (model:list nat) st watched :
    option (list nat) :=
  match pgx_pipeline_recipe target (mixed_pipeline_component c),wpr_weight_argument target c with
  | Some (g,_,_),Some ai=>
    if pg_rounded g then (if wpr_memberb model ai then wpr_gather_okb target c values ai true 0 watched else None)
    else match wpr_lookup st ai with
      | Some l=>wpr_gather_okb target c values ai false
          (match l with Some n=>n | None=>Z.to_nat (pg_input_words g) end) watched
      | None=>None end
  | _,_=>None end.

Lemma wpr_pstep_sound : forall target (c:source_mixed_pipeline_component target) values model st watched a entries source
    middle outs,
  wpr_pstep target c values model st watched=Some outs ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c)) values=Some a ->
  pipeline_component_callers target (mixed_pipeline_component c) a entries ->
  pipeline_component_outcome target false (mixed_pipeline_component c) a entries source ->
  byte_memory_equiv source middle -> memory_initialized_extension (listed_memory entries) middle ->
  wpr_inv (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) values model st watched ->
  exists ids,wpr_allocations values outs=Some ids /\ (forall id,In id ids -> ~In id watched) /\
    (forall a' v,In a' outs -> argument_view values a'=Some v -> In (view_allocation v) ids) /\
    wpr_frame (listed_memory entries) (listed_memory (refreshed_entries middle entries)) ids /\
    wpr_wok (source_contract_memory target) (source_subgroup_context target) (listed_memory (refreshed_entries middle entries))
      (wpr_watched_views values outs).
Proof.
  intros target c values model st watched a entries source middle outs Check A Caller Source Rel Ext [Model State].
  unfold wpr_pstep in Check.
  destruct (pgx_pipeline_recipe target (mixed_pipeline_component c)) as [[[g input] group]|];[|discriminate].
  destruct (wpr_weight_argument target c) as [ai|];[|discriminate].
  destruct (pg_rounded g) eqn:Rounded.
  - destruct (wpr_memberb model ai) eqn:Premised;[|discriminate].
    apply wpr_memberb_in in Premised;destruct (Model _ Premised) as [v [V [_ M]]].
    destruct (wpr_gather_step target values ai v true 0 V c a entries source middle outs watched Check A Caller Source Rel Ext M)
      as [_ Facts];exact Facts.
  - destruct (wpr_lookup st ai) as [l|] eqn:L;[|discriminate].
    destruct (State _ _ (wpr_lookup_in _ _ _ L)) as [v [V [_ Ok]]].
    set (limit:=match l with Some n=>n | None=>Z.to_nat (pg_input_words g) end) in Check.
    assert (X:wpr_xok (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) v limit).
    { unfold limit;destruct l as [n|];[exact Ok|intros i _;apply Ok]. }
    destruct (wpr_gather_step target values ai v false limit V c a entries source middle outs watched Check A Caller Source Rel
      Ext X) as [_ Facts];exact Facts.
Qed.

(** *** A [RoundedGather] gather
    Its outputs lie outside [watched]. An output is in range when its chunk rounds a premised word, or copies or
    rounds an in-range one; the others are left out of the state. *)
Definition rgx_args target (c:source_mixed_pipeline_component target) (chunk:rg_chunk) : option (nat*nat) :=
  let parameters:=subgroup_origin_parameters (source_api_native_origin target (pipeline_session _ (mixed_pipeline_component c))) in
  let b:=pipeline_arguments _ (mixed_pipeline_component c) in
  match wf_parameter_position parameters (rg_input chunk),wf_parameter_position parameters (rg_output chunk) with
  | Some pin,Some pout=>match wcr_binding b pin,wcr_binding b pout with
    | Some ai,Some ao=>Some (ai,ao) | _,_=>None end
  | _,_=>None end.
Definition rgx_fullb (model:list nat) st (chunk:rg_chunk) ai := (rg_rounded chunk && wpr_memberb model ai) || wpr_fullb st ai.
Definition rgx_out target c values model st (chunk:rg_chunk) : option (nat*nat*bool) :=
  match rgx_args target c chunk with
  | Some (ai,ao)=>match wcr_allocation values ao with Some ido=>Some (ao,ido,rgx_fullb model st chunk ai) | None=>None end
  | None=>None end.
Definition wpr_rstep target (c:source_mixed_pipeline_component target) values (model:list nat) st watched :
    option (list nat*list nat) :=
  match rgx_pipeline_recipe target (mixed_pipeline_component c) with
  | Some (_,chunks)=>match wpr_collect (rgx_out target c values model st) chunks with
    | Some outs=>if forallb (fun o=>negb (wpr_memberb watched (snd (fst o)))) outs then
        let full:=filter snd outs in Some (map (fun o=>fst (fst o)) full,map (fun o=>snd (fst o)) full) else None
    | None=>None end
  | None=>None end.

Lemma wpr_rstep_sound : forall target (c:source_mixed_pipeline_component target) values model st watched a entries source
    middle outs ids,
  mixed_pipeline_policy c=PipelineExactPolicy ->
  wpr_rstep target c values model st watched=Some (outs,ids) ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c)) values=Some a ->
  pipeline_component_callers target (mixed_pipeline_component c) a entries ->
  pipeline_component_outcome target false (mixed_pipeline_component c) a entries source ->
  byte_memory_equiv source middle -> memory_initialized_extension (listed_memory entries) middle ->
  wpr_inv (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) values model st watched ->
  exists written,(forall id,In id written -> ~In id watched) /\
    wpr_frame (listed_memory entries) (listed_memory (refreshed_entries middle entries)) written /\
    (forall id,In id ids -> ~In id watched) /\
    (forall a' v,In a' outs -> argument_view values a'=Some v -> In (view_allocation v) ids) /\
    wpr_wok (source_contract_memory target) (source_subgroup_context target) (listed_memory (refreshed_entries middle entries))
      (wpr_watched_views values outs).
Proof.
  intros target c values model st watched a entries source middle outs ids Policy Check A Caller Source Rel Ext [Model State].
  unfold wpr_rstep in Check.
  destruct (rgx_pipeline_recipe target (mixed_pipeline_component c)) as [[n chunks]|] eqn:Recipe;[|discriminate].
  destruct (wpr_collect (rgx_out target c values model st) chunks) as [all|] eqn:Collected;[|discriminate].
  destruct (forallb _ all) eqn:Fresh;[|discriminate].
  injection Check as <- <-.
  rewrite forallb_forall in Fresh.
  destruct (wpr_collect_in _ _ _ _ _ Collected) as [Fwd Bwd].
  set (session:=pipeline_session _ (mixed_pipeline_component c)) in *.
  set (parameters:=subgroup_origin_parameters (source_api_native_origin target session)) in *.
  set (b:=pipeline_arguments _ (mixed_pipeline_component c)) in *.
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  unfold rgx_pipeline_recipe in Recipe;fold session in Recipe.
  destruct (rgx_source_effect target session n chunks a entries Recipe Input) as [final [Execute [Index [Words Frame]]]].
  fold parameters in Words,Frame.
  (* the output of a chunk *)
  assert (Chunk:forall chunk,In chunk chunks -> exists ai ao ido pin pout vin vout,rgx_out target c values model st chunk=Some (ao,ido,rgx_fullb model st chunk ai) /\
    wf_parameter_position parameters (rg_input chunk)=Some pin /\ wf_parameter_position parameters (rg_output chunk)=Some pout /\
    wcr_binding b pin=Some ai /\ wcr_binding b pout=Some ao /\ argument_view values ao=Some vout /\ view_allocation vout=ido /\
    (argument_view values ai=Some vin \/ argument_view values ai=None)).
  { intros chunk Member;destruct (Fwd _ Member) as [o [Out _]].
    unfold rgx_out in Out|-*;unfold rgx_args in Out|-*;fold session parameters b in Out|-*.
    destruct (wf_parameter_position parameters (rg_input chunk)) as [pin|] eqn:Pin;[|discriminate].
    destruct (wf_parameter_position parameters (rg_output chunk)) as [pout|] eqn:Pout;[|discriminate].
    destruct (wcr_binding b pin) as [ai|] eqn:Bin;[|discriminate].
    destruct (wcr_binding b pout) as [ao|] eqn:Bout;[|discriminate].
    destruct (wcr_allocation values ao) as [ido|] eqn:Ido;[|discriminate].
    destruct (wcr_allocation_view _ _ _ Ido) as [vout [Vout VoutId]].
    destruct (argument_view values ai) as [vin|] eqn:Vin.
    - exists ai,ao,ido,pin,pout,vin,vout;repeat split;auto.
    - exists ai,ao,ido,pin,pout,vout,vout;repeat split;auto. }
  set (written:=map (fun o=>snd (fst o)) all).
  exists written;split;[|split;[|split;[|split]]].
  - intros id Member;apply in_map_iff in Member as [o [<- Member]].
    specialize (Fresh o Member);apply negb_true_iff in Fresh;intros Bad;apply wpr_memberb_in in Bad;congruence.
  - apply (wpr_exact_frame target c a entries source middle final written Caller Execute Source Rel Ext).
    intros alloc NotIn;apply Frame;intros chunk pout vout Member Pout Vout Same;apply NotIn.
    destruct (Chunk _ Member) as [ai [ao [ido [pin [pout' [vin [vout' [Out [_ [Pout' [_ [Bout [Vout' [VoutId _]]]]]]]]]]]]]].
    rewrite Pout in Pout';injection Pout' as <-.
    rewrite (wcr_bind_view _ _ _ _ _ A Bout),Vout' in Vout;injection Vout as ->.
    destruct (wpr_collect_in _ _ _ _ _ Collected) as [Fwd' _].
    destruct (Fwd' _ Member) as [o [Out' InAll]];rewrite Out in Out';injection Out' as <-.
    apply in_map_iff;exists (ao,ido,rgx_fullb model st chunk ai);split;[cbn;rewrite Same,VoutId;reflexivity|exact InAll].
  - intros id Member;apply in_map_iff in Member as [o [<- Member]];apply filter_In in Member as [Member _].
    specialize (Fresh o Member);apply negb_true_iff in Fresh;intros Bad;apply wpr_memberb_in in Bad;congruence.
  - intros a' v Member V;apply in_map_iff in Member as [[[ao ido] full] [<- Member]];cbn [fst snd] in V|-*.
    apply in_map_iff;exists (ao,ido,full);split;[|exact Member];cbn.
    apply filter_In in Member as [Member _].
    destruct (Bwd _ Member) as [chunk [InChunks Out]].
    destruct (Chunk _ InChunks) as [ai [ao' [ido' [_ [_ [_ [vout [Out' [_ [_ [_ [_ [Vout [VoutId _]]]]]]]]]]]]]].
    rewrite Out in Out';injection Out' as -> -> _.
    rewrite V in Vout;injection Vout as ->;exact (eq_sym VoutId).
  - intros v Member i.
    unfold wpr_watched_views in Member;apply in_flat_map in Member as [a' [InOuts View]].
    destruct (argument_view values a') as [v'|] eqn:V';[|contradiction];destruct View as [<-|[]].
    apply in_map_iff in InOuts as [[[ao ido] full] [Same InFull]];cbn [fst] in Same;subst a'.
    apply filter_In in InFull as [InAll Full];cbn [snd] in Full;subst full.
    destruct (Bwd _ InAll) as [chunk [InChunks Out]].
    destruct (Chunk _ InChunks) as [ai [ao' [ido' [pin [pout [vin [vout [Out' [Pin [Pout [Bin [Bout [Vout [_ Vin]]]]]]]]]]]]]].
    rewrite Out in Out';injection Out' as -> -> Full'.
    rewrite V' in Vout;injection Vout as <-.
    assert (Operand:forall j,wcf_wordb (rgx_transform (rg_rounded chunk)
      (tc_load_word (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) vin j))=true /\
      argument_view values ai=Some vin).
    { symmetry in Full';unfold rgx_fullb in Full';apply orb_true_iff in Full' as [Premised|Inrange].
      - apply andb_true_iff in Premised as [R Premised];apply wpr_memberb_in in Premised.
        destruct (Model _ Premised) as [v [V [_ M]]].
        destruct Vin as [Vin|Vin];rewrite Vin in V;[injection V as ->|discriminate].
        intros j;unfold rgx_transform;rewrite R;split;[apply wpr_model_rna,M|exact Vin].
      - unfold wpr_fullb in Inrange;destruct (wpr_lookup st ai) as [[l|]|] eqn:L;try discriminate.
        destruct (State _ _ (wpr_lookup_in _ _ _ L)) as [v [V [_ Ok]]].
        destruct Vin as [Vin|Vin];rewrite Vin in V;[injection V as ->|discriminate].
        intros j;split;[|exact Vin].
        unfold rgx_transform;destruct (rg_rounded chunk);[apply wpr_full_rna,Ok|apply wpr_full_load,Ok]. }
    assert (VinA:argument_view a pin=Some vin).
    { rewrite (wcr_bind_view _ _ _ _ _ A Bin).
      destruct (Operand 0%Z) as [_ Vin'];exact Vin'. }
    assert (VoutA:argument_view a pout=Some v') by (rewrite (wcr_bind_view _ _ _ _ _ A Bout);exact V').
    pose proof (Words chunk pin pout vin v' InChunks Pin Pout VinA VoutA (fun j=>proj1 (Operand j))) as InRange.
    exact (wpr_exact_words target c a entries source middle final v' Caller Execute Source Rel Ext InRange i).
Qed.

(** *** A [wgmma] convolution of an in-range input and weight
    Any plan of [wcr_conv_plan]: [wc], [wci], the fused pointwise epilogue [wce] and the channel fold [wcm]. Its
    output position is [wpr_conv_output]. *)
Definition wpr_conv_output target (c:source_mixed_pipeline_component target) : option nat :=
  match wpr_phase_plan target c with
  | Some (_,r)=>Some (tgr_output_position r)
  | None=>match mixed_pipeline_wce_plan target c with
    | Some (_,r)=>Some (tgr_output_position (tger_conv r))
    | None=>match mixed_pipeline_wcm_plan target c with
      | Some (_,r)=>Some (wcm_output_position r)
      | None=>None end end end.

(** The frame of every [wgmma] convolution relation: its result is the log memory of its output view, so every
    other allocation keeps the words it had before the stage. *)
Lemma wpr_conv_frame : forall target params wnative stage,wpr_conv_stages target params wnative stage ->
  forall c pout a entries source middle,wpr_conv_output target c=Some pout ->
  mixed_stage_relation (stage c) a entries source middle ->
  exists ov,argument_view a pout=Some ov /\
    forall id al,id<>view_allocation ov -> listed_memory entries id=Some al -> one_allocation_agreement middle (listed_memory entries) id.
Proof.
  intros target params wnative stage [StageWc [StagePhase [StageWce StageWcm]]] c pout a entries source middle Output Rel.
  assert (Log:exists ov al log,argument_view a pout=Some ov /\
    byte_memory_equiv middle (wp_log_memory (source_contract_memory target) (listed_memory entries) ov al log)).
  { unfold wpr_conv_output,wpr_phase_plan in Output.
    destruct (mixed_pipeline_wc_plan target c) as [[p r]|] eqn:WC.
    - injection Output as <-. rewrite (StageWc _ _ _ WC) in Rel.
      destruct Rel as [n [ov [x [w [al [log [[_ [_ [_ Out]]] [_ [_ [[Result _] _]]]]]]]]]].
      do 3 eexists;split;eassumption.
    - destruct (mixed_pipeline_wci_plan target c) as [[p ir]|] eqn:Phase.
      + injection Output as <-. rewrite (StagePhase _ _ _ Phase) in Rel.
        destruct Rel as [n [ov [x [w [al [log [[_ [_ [_ Out]]] [_ [_ [[Result _] _]]]]]]]]]].
        do 3 eexists;split;eassumption.
      + destruct (mixed_pipeline_wce_plan target c) as [[p r]|] eqn:WCE.
        * injection Output as <-. rewrite (StageWce _ _ _ WCE) in Rel.
          destruct Rel as [n [ov [x [w [al [log [[_ [_ [_ Out]]] [_ [_ [[Result _] _]]]]]]]]]].
          do 3 eexists;split;eassumption.
        * destruct (mixed_pipeline_wcm_plan target c) as [[p r]|] eqn:WCM;[|discriminate].
          injection Output as <-. rewrite (StageWcm _ _ _ WCM) in Rel.
          destruct Rel as [n [ov [x [w [bv [al [log [[_ [Out _]] [_ [_ [[Result _] _]]]]]]]]]]].
          do 3 eexists;split;eassumption. }
  destruct Log as [ov [al [log [OAt Result]]]].
  exists ov;split;[exact OAt|].
  intros id al' Different _.
  eapply ttx_agree_trans;[apply ttx_equiv_agree,Result|].
  unfold wp_log_memory;apply ttx_agree_sym,subgroup_output_memory_inputs;exact Different.
Qed.

Definition wpr_cstep target (c:source_mixed_pipeline_component target) values st watched : bool :=
  match wcr_conv_plan target c,wpr_conv_output target c,
    bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c)) values with
  | Some (s,(pin,pw,pr),folded),Some pout,Some a=>
    let b:=pipeline_arguments _ (mixed_pipeline_component c) in
    match wcr_binding b pin,wcr_binding b pw,wcr_binding b pout,wcr_rows a pr with
    | Some ai,Some aj,Some ao,Some rows=>
      match wpr_lookup st ai,wpr_lookup st aj,wcr_allocation values ao with
      | Some li,Some lj,Some ido=>
        wpr_within li (wcf_input_words s (wcr_machine_rows folded s rows)) && wpr_within lj (wcf_weight_words s) &&
        negb (wpr_memberb watched ido)
      | _,_,_=>false end
    | _,_,_,_=>false end
  | _,_,_=>false end.

Lemma wpr_cstep_reads : forall target c values model st watched a entries,
  wpr_cstep target c values st watched=true ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c)) values=Some a ->
  wpr_inv (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) values model st watched ->
  match wcr_conv_plan target c with
  | Some (s,(pin,pw,pr),folded)=>wcr_reads_with folded target s pin pw pr a entries
  | None=>False end.
Proof.
  intros target c values model st watched a entries Check A [_ State];unfold wpr_cstep in Check.
  destruct (wcr_conv_plan target c) as [[[s [[pin pw] pr]] folded]|];[|discriminate].
  destruct (wpr_conv_output target c) as [pout|];[|discriminate].
  rewrite A in Check.
  destruct (wcr_binding _ pin) as [ai|] eqn:Bi;[|discriminate].
  destruct (wcr_binding _ pw) as [aj|] eqn:Bj;[|discriminate].
  destruct (wcr_binding _ pout) as [ao|];[|discriminate].
  destruct (wcr_rows a pr) as [rowsc|] eqn:Rows;[|discriminate].
  destruct (wpr_lookup st ai) as [li|] eqn:Li;[|discriminate].
  destruct (wpr_lookup st aj) as [lj|] eqn:Lj;[|discriminate].
  destruct (wcr_allocation values ao) as [ido|];[|discriminate].
  repeat rewrite andb_true_iff in Check;destruct Check as [[Wi Wj] _].
  destruct (State _ _ (wpr_lookup_in _ _ _ Li)) as [vi [Vi [_ Oki]]].
  destruct (State _ _ (wpr_lookup_in _ _ _ Lj)) as [vj [Vj [_ Okj]]].
  intros rows xview wview RowsAt XAt WAt;cbv zeta.
  pose proof (wcr_rows_value _ _ _ _ RowsAt Rows) as ->.
  rewrite (wcr_bind_view _ _ _ _ _ A Bi),Vi in XAt;injection XAt as <-.
  rewrite (wcr_bind_view _ _ _ _ _ A Bj),Vj in WAt;injection WAt as <-.
  split.
  - intros i I;destruct lj as [n|];cbn [wpr_within wpr_vok] in Wj,Okj;[apply Nat.leb_le in Wj;apply Okj;lia|apply Okj].
  - intros i I;destruct li as [n|];cbn [wpr_within wpr_vok] in Wi,Oki;[apply Nat.leb_le in Wi;apply Oki;lia|apply Oki].
Qed.

Lemma wpr_cstep_frame : forall target params wnative stage,wpr_conv_stages target params wnative stage ->
  forall values st watched c a entries source middle,wpr_cstep target c values st watched=true ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c)) values=Some a ->
  mixed_stage_relation (stage c) a entries source middle ->
  exists written,~In written watched /\
    forall id al,id<>written -> listed_memory entries id=Some al -> one_allocation_agreement middle (listed_memory entries) id.
Proof.
  intros target params wnative stage Stages values st watched c a entries source middle Check A Rel;
    unfold wpr_cstep in Check.
  destruct (wcr_conv_plan target c) as [[[s [[pin pw] pr]] folded]|];[|discriminate].
  destruct (wpr_conv_output target c) as [pout|] eqn:Output;[|discriminate].
  destruct (wpr_conv_frame _ _ _ _ Stages _ _ _ _ _ _ Output Rel) as [ov [OAt Agree]].
  rewrite A in Check.
  destruct (wcr_binding _ pin) as [ai|];[|discriminate].
  destruct (wcr_binding _ pw) as [aj|];[|discriminate].
  destruct (wcr_binding _ pout) as [ao|] eqn:Bo;[|discriminate].
  destruct (wcr_rows a pr) as [rowsc|];[|discriminate].
  destruct (wpr_lookup st ai);[|discriminate].
  destruct (wpr_lookup st aj);[|discriminate].
  destruct (wcr_allocation values ao) as [ido|] eqn:Ido;[|discriminate].
  repeat rewrite andb_true_iff in Check;destruct Check as [_ Out].
  apply negb_true_iff in Out.
  rewrite (wcr_bind_view _ _ _ _ _ A Bo) in OAt.
  destruct (wcr_allocation_view _ _ _ Ido) as [ov' [OAt' OvId]].
  rewrite OAt in OAt';injection OAt' as <-.
  exists ido;split.
  - intros Member;apply wpr_memberb_in in Member;congruence.
  - intros id al Different Listed;apply (Agree id al);[rewrite OvId;exact Different|exact Listed].
Qed.

(** *** The walk *)
Definition wpr_step target (c:source_mixed_pipeline_component target) values (model:list nat) st watched :
    option (bool*list (nat*option nat)*list nat) :=
  match mixed_pipeline_policy c with
  | PipelineExactPolicy=>
    match wpr_tstep target c values model st watched with
    | Some (ao,n0,ido)=>Some (false,(ao,Some n0)::st,ido::watched)
    | None=>match wpr_pstep target c values model st watched with
      | Some outs=>match wpr_allocations values outs with
        | Some ids=>Some (false,map (fun a=>(a,None)) outs++st,ids++watched) | None=>None end
      | None=>match wpr_rstep target c values model st watched with
        | Some (outs,ids)=>Some (false,map (fun a=>(a,None)) outs++st,ids++watched)
        | None=>None end end end
  | _=>if wpr_cstep target c values st watched then Some (true,st,watched) else None end.

Fixpoint wpr_walk target cs values model st watched : list bool :=
  match cs with
  | []=>[]
  | c::rest=>match wpr_step target c values model st watched with
    | Some (mark,st',watched')=>mark::wpr_walk target rest values model st' watched'
    | None=>[] end end.

Fixpoint wpr_marked_stages target (stage:source_mixed_pipeline_component target->mixed_pipeline_stage target) cs marks :=
  match cs,marks with
  | c::rest,(bit::bits)=> (if bit:bool then wcr_stage target (stage c) c else stage c)::
                           wpr_marked_stages target stage rest bits
  | _,_=>map stage cs end.

Lemma wpr_marked_nil : forall target stage cs,wpr_marked_stages target stage cs []=map stage cs.
Proof. intros target stage [|c cs];reflexivity. Qed.

(** New in-range outputs extend the state. *)
Lemma wpr_inv_add : forall cfg context m values model st watched outs ids,
  wpr_inv cfg context m values model st watched ->
  (forall a' v,In a' outs -> argument_view values a'=Some v -> In (view_allocation v) ids) ->
  wpr_wok cfg context m (wpr_watched_views values outs) ->
  (forall a',In a' outs -> exists v,argument_view values a'=Some v) ->
  wpr_inv cfg context m values model (map (fun a=>(a,None)) outs++st) (ids++watched).
Proof.
  intros cfg context m values model st watched outs ids [Model State] Ids Words Views;split.
  - intros a Member;destruct (Model a Member) as [v [V [W M]]];exists v;split;[exact V|split;[apply in_or_app;right;exact W|exact M]].
  - intros a l Member;apply in_app_or in Member as [New|Old].
    + apply in_map_iff in New as [a' [Same New]];injection Same as -> <-.
      destruct (Views a New) as [v V];exists v;split;[exact V|split;[apply in_or_app;left;exact (Ids _ _ New V)|]].
      exact (Words v (wpr_watched_views_in _ _ _ _ New V)).
    + destruct (State a l Old) as [v [V [W Ok]]];exists v;split;[exact V|split;[apply in_or_app;right;exact W|exact Ok]].
Qed.

Lemma wpr_views_of : forall values outs ids,wpr_allocations values outs=Some ids ->
  forall a',In a' outs -> exists v,argument_view values a'=Some v.
Proof.
  intros values outs ids Found a' Member;destruct (wpr_collect_in _ _ _ _ _ Found) as [Fwd _].
  destruct (Fwd _ Member) as [id [Alloc _]];unfold wcr_allocation in Alloc.
  destruct (argument_view values a') as [v|];[exists v;reflexivity|discriminate].
Qed.

Theorem wpr_walk_sound : forall target stage params wnative,
  (forall c,mixed_pipeline_policy c=PipelineExactPolicy -> stage c=exact_mixed_stage target (mixed_pipeline_component c)) ->
  wpr_conv_stages target params wnative stage ->
  forall values model cs args,Forall2 (fun c a=>bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component c)) values=Some a)
    cs args ->
  forall entries memory st watched,
  wpr_inv (source_contract_memory target) (source_subgroup_context target) (listed_memory entries) values model st watched ->
  mixed_pipeline_chain target (map stage cs) args entries memory ->
  mixed_pipeline_chain target (wpr_marked_stages target stage cs (wpr_walk target cs values model st watched)) args entries memory.
Proof.
  intros target stage params wnative Exact Stages values model cs args Bound.
  induction Bound as [|c a cs args A Bound IH];intros entries memory st watched Inv Chain;[exact Chain|].
  cbn [wpr_walk].
  destruct (wpr_step target c values model st watched) as [[[mark st'] watched']|] eqn:Step;[|exact Chain].
  cbn [wpr_marked_stages map] in Chain|-*.
  destruct (wcr_chain_inv _ _ _ _ _ _ _ Chain) as [source [middle [Caller [Source [Rel [Ext Tail]]]]]].
  unfold wpr_step in Step.
  destruct (mixed_pipeline_policy c) eqn:Policy.
  all:try (destruct (wpr_cstep target c values st watched) eqn:Conv1;[|discriminate];
    injection Step as <- <- <-;
    pose proof (wpr_cstep_reads target c values model st watched a entries Conv1 A Inv) as Reads;
    unfold wcr_stage;destruct (wcr_conv_plan target c) as [[[s [[pin pw] pr]] folded]|];[|contradiction];
    apply (MixedChainStep target _ _ _ _ _ source middle);[exact Caller|exact Source|split;[exact Rel|exact Reads]|exact Ext|];
    destruct (wpr_cstep_frame _ _ _ _ Stages _ _ _ _ _ _ _ _ Conv1 A Rel) as [written [Out Agree]];
    assert (Frame:wpr_frame (listed_memory entries) (listed_memory (refreshed_entries middle entries)) [written]);
    [apply wpr_frame_refreshed;[exact Ext|];
      intros id al Apart Listed;apply (Agree id al);[intros ->;apply Apart;left;reflexivity|exact Listed]|];
    apply (IH _ _ _ _ (wpr_inv_frame _ _ _ _ _ _ _ _ _ Frame ltac:(intros id [<-|[]];exact Out) Inv) Tail)).
  (* the exact stages *)
  rewrite (Exact c Policy) in Caller,Source,Rel|-*.
  cbn [exact_mixed_stage mixed_stage_component mixed_stage_relation] in Caller,Source,Rel.
  destruct (wpr_tstep target c values model st watched) as [[[ao n0] ido]|] eqn:T.
  { injection Step as <- <- <-;apply (MixedChainStep target _ _ _ _ _ source middle);[exact Caller|exact Source|exact Rel|exact Ext|].
    destruct (wpr_tstep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ T A Caller Source Rel Ext Inv)
      as [Fresh [vo [Vo [VoId [Frame X]]]]].
    apply (IH _ _ _ _);[|exact Tail].
    destruct (wpr_inv_frame _ _ _ _ _ _ _ _ _ Frame ltac:(intros id [<-|[]];exact Fresh) Inv) as [Model State].
    split.
    - intros a' Member;destruct (Model a' Member) as [v [V [W M]]];exists v;split;[exact V|split;[right;exact W|exact M]].
    - intros a' l [Same|Old].
      + injection Same as <- <-;exists vo;split;[exact Vo|split;[left;exact (eq_sym VoId)|exact X]].
      + destruct (State a' l Old) as [v [V [W Ok]]];exists v;split;[exact V|split;[right;exact W|exact Ok]]. }
  destruct (wpr_pstep target c values model st watched) as [outs|] eqn:P.
  { destruct (wpr_allocations values outs) as [ids|] eqn:Ids;[|discriminate].
    injection Step as <- <- <-;apply (MixedChainStep target _ _ _ _ _ source middle);[exact Caller|exact Source|exact Rel|exact Ext|].
    destruct (wpr_pstep_sound _ _ _ _ _ _ _ _ _ _ _ P A Caller Source Rel Ext Inv)
      as [ids' [Found [Fresh [Output [Frame Words]]]]].
    rewrite Ids in Found;injection Found as <-.
    apply (IH _ _ _ _);[|exact Tail].
    apply wpr_inv_add;[exact (wpr_inv_frame _ _ _ _ _ _ _ _ _ Frame Fresh Inv)|exact Output|exact Words|].
    exact (wpr_views_of _ _ _ Ids). }
  destruct (wpr_rstep target c values model st watched) as [[outs ids]|] eqn:R;[|discriminate].
  injection Step as <- <- <-;apply (MixedChainStep target _ _ _ _ _ source middle);[exact Caller|exact Source|exact Rel|exact Ext|].
  destruct (wpr_rstep_sound _ _ _ _ _ _ _ _ _ _ _ _ Policy R A Caller Source Rel Ext Inv)
    as [written [Apart [Frame [Fresh [Output Words]]]]].
  apply (IH _ _ _ _);[|exact Tail].
  apply wpr_inv_add;[exact (wpr_inv_frame _ _ _ _ _ _ _ _ _ Frame Apart Inv)|exact Output|exact Words|].
  intros a' Member;unfold wpr_rstep in R.
  destruct (rgx_pipeline_recipe target (mixed_pipeline_component c)) as [[n chunks]|];[|discriminate].
  destruct (wpr_collect (rgx_out target c values model st) chunks) as [all|] eqn:Collected;[|discriminate].
  destruct (forallb _ all);[|discriminate].
  injection R as <- _.
  apply in_map_iff in Member as [[[ao ido] full] [<- Member]];apply filter_In in Member as [Member _].
  destruct (wpr_collect_in _ _ _ _ _ Collected) as [_ Bwd].
  destruct (Bwd _ Member) as [chunk [_ Out]];unfold rgx_out in Out.
  destruct (rgx_args target c chunk) as [[ai ao']|];[|discriminate].
  destruct (wcr_allocation values ao') as [ido'|] eqn:Ido;[|discriminate].
  injection Out as -> -> _.
  destruct (wcr_allocation_view _ _ _ Ido) as [v [V _]];exists v;exact V.
Qed.

(** ** The premises: the inputs of the first rounded transpose and gather, or two distinct rounded gathers. *)
Fixpoint wpr_first_transpose target (cs:list (source_mixed_pipeline_component target)) : option nat :=
  match cs with
  | []=>None
  | c::rest=>match mixed_pipeline_policy c,ttx_pipeline_recipe target (mixed_pipeline_component c) with
    | PipelineExactPolicy,Some (_,_,_,(in0,_,_))=>wcr_binding (pipeline_arguments _ (mixed_pipeline_component c)) in0
    | _,_=>wpr_first_transpose target rest end end.
Definition wpr_rounded_input target (c:source_mixed_pipeline_component target) : option nat :=
  match pgx_pipeline_recipe target (mixed_pipeline_component c) with
  | Some (g,_,_)=>if pg_rounded g then wpr_weight_argument target c else None
  | None=>match rgx_pipeline_recipe target (mixed_pipeline_component c) with
    | Some (_,chunks)=>match find rg_rounded chunks with
      | Some chunk=>option_map fst (rgx_args target c chunk) | None=>None end
    | None=>None end end.
Fixpoint wpr_first_distinct_rounded target (cs:list (source_mixed_pipeline_component target))
    (excluded:option nat) : option nat :=
  match cs with
  | []=>None
  | c::rest=>match mixed_pipeline_policy c with
    | PipelineExactPolicy=>match wpr_rounded_input target c with
      | Some a=>match excluded with
        | Some previous=>if Nat.eqb a previous then wpr_first_distinct_rounded target rest excluded else Some a
        | None=>Some a end
      | None=>wpr_first_distinct_rounded target rest excluded end
    | _=>wpr_first_distinct_rounded target rest excluded end end.
Definition wpr_first_rounded target cs := wpr_first_distinct_rounded target cs None.
Definition wpr_model_args target components : option (nat*nat) :=
  match wpr_first_transpose target components,wpr_first_rounded target components with
  | Some ax,Some aw=>Some (ax,aw)
  | None,Some ax=>option_map (pair ax) (wpr_first_distinct_rounded target components (Some ax))
  | _,_=>None end.

Definition wpr_marks target components values : list bool :=
  match wpr_model_args target components with
  | Some (ax,aw)=>match wcr_allocation values ax,wcr_allocation values aw with
    | Some idx,Some idw=>wpr_walk target components values [ax;aw] [] [idx;idw]
    | _,_=>[] end
  | None=>[] end.
Definition wpr_stages target stage components values := wpr_marked_stages target stage components (wpr_marks target components values).

Definition wpr_prefix_checkb target components values vpremises npremises :=
  match source_contract_index target,wpr_model_args target components with
  | Index64,Some (ax,aw)=>wcr_value_coversb vpremises ax && wcr_normal_coversb npremises ax &&
      wcr_value_coversb vpremises aw && wcr_normal_coversb npremises aw &&
      existsb (fun b=>b) (wpr_marks target components values)
  | _,_=>false end.

Theorem wpr_chain_discharged : forall target (stage:source_mixed_pipeline_component target->mixed_pipeline_stage target)
  params wnative components values vpremises npremises arguments entries memory,
  (forall c,mixed_pipeline_policy c=PipelineExactPolicy -> stage c=exact_mixed_stage target (mixed_pipeline_component c)) ->
  wpr_conv_stages target params wnative stage ->
  source_pipeline_arguments target (map mixed_pipeline_component components) values=Some arguments ->
  wpr_prefix_checkb target components values vpremises npremises=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values vpremises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values npremises ->
  mixed_pipeline_chain target (map stage components) arguments entries memory ->
  mixed_pipeline_chain target (wpr_stages target stage components values) arguments entries memory.
Proof.
  intros target stage params wnative components values vpremises npremises arguments entries memory Exact Stages
    Arguments Check VValid NValid Chain.
  unfold wpr_prefix_checkb in Check;unfold wpr_stages,wpr_marks.
  destruct (source_contract_index target) eqn:Index;[discriminate|].
  destruct (wpr_model_args target components) as [[ax aw]|];[|discriminate].
  repeat rewrite andb_true_iff in Check;destruct Check as [[[[Vx Nx] Vw] Nw] _].
  destruct (wcr_allocation values ax) as [idx|] eqn:Idx;[|rewrite wpr_marked_nil;exact Chain].
  destruct (wcr_allocation values aw) as [idw|] eqn:Idw;[|rewrite wpr_marked_nil;exact Chain].
  destruct (wcr_allocation_view _ _ _ Idx) as [vx [Vx' VxId]].
  destruct (wcr_allocation_view _ _ _ Idw) as [vw [Vw' VwId]].
  apply (wpr_walk_sound _ _ _ _ Exact Stages _ _ _ _ (wpr_arguments_forall2 _ _ _ _ Arguments));[|exact Chain].
  split;[|intros ? ? []].
  intros a [<-|[<-|[]]].
  - exists vx;split;[exact Vx'|split;[left;exact (eq_sym VxId)|exact (wpr_model_premised _ _ _ _ _ _ _ _ VValid NValid Vx Nx Vx')]].
  - exists vw;split;[exact Vw'|split;[right;left;exact (eq_sym VwId)|exact (wpr_model_premised _ _ _ _ _ _ _ _ VValid NValid Vw Nw Vw')]].
Qed.
(** The h100@v0 composition with every guard-free phase convolution's precondition discharged. *)
Theorem source_mixed_pipeline_premised_phase_sound_h100 : forall target components values entries evidence wnative native
  vpremises npremises,
  h100_wgmma_tf32_documented_conformance wnative -> h100_wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    h100_mma_tf32_numerical_conformance native /\ h100_mma_tf32_native_responds native) ->
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  wpr_prefix_checkb target components values vpremises npremises=true ->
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
      mixed_pipeline_chain target (wpr_stages target stage components values) arguments entries memory) /\
    (forall memory,source_pipeline_outcome target true (map mixed_pipeline_component components) arguments entries memory ->
      source_pipeline_outcome target false (map mixed_pipeline_component components) arguments entries memory).
Proof.
  intros target components values entries evidence wnative native vpremises npremises Conforming Responds Premises Check Prefix
    VValid NValid stage.
  destruct (source_mixed_pipeline_bound_check_sound_h100 target components values entries evidence wnative native Conforming Responds
    Premises Check) as [arguments [Arguments [Callers [Exists [Chained Candidate]]]]].
  exists arguments;split;[exact Arguments|split;[exact Callers|split;[exact Exists|split;[|exact Candidate]]]].
  intros memory Conditions Outcome.
  apply (wpr_chain_discharged target stage wgmma_tf32_documented_parameters wnative components values vpremises npremises);
    try assumption;[| |exact (Chained memory Conditions Outcome)].
  - intros c Policy;apply wcr_exact_profile;exact Policy.
  - apply wpr_conv_stages_profile.
Qed.
(** The same for the pipelines whose only budget stages are [wgmma] ones. *)
Theorem source_mixed_pipeline_premised_phase_sound_documented : forall target components values entries evidence wnative native
  vpremises npremises,
  h100_wgmma_tf32_documented_conformance wnative -> h100_wgmma_tf32_native_responds wnative ->
  (existsb (mixed_pipeline_mma_stageb target) components=true ->
    a100_mma_tf32_numerical_conformance native /\ mma_tf32_native_responds native) ->
  source_mixed_pipeline_bound_check target components values entries evidence=true ->
  wpr_prefix_checkb target components values vpremises npremises=true ->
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
      mixed_pipeline_chain target (wpr_stages target stage components values) arguments entries memory) /\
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
  apply (wpr_chain_discharged target stage wgmma_tf32_documented_parameters wnative components values vpremises npremises);
    try assumption;[| |exact (Chained memory Conditions Outcome)].
  - intros c Policy;apply wcr_exact_at;exact Policy.
  - apply wpr_conv_stages_at.
Qed.

(** ** The premises the composition takes, and the extracted check *)
Definition wpr_prefix_premises target (components:list (source_mixed_pipeline_component target)) :
    option (list value_premise*list normal_premise) :=
  match wpr_model_args target components with
  | Some (ax,aw)=>Some ([{|premise_argument:=ax;premise_magnitude_power:=wcf_premise_power|};
      {|premise_argument:=aw;premise_magnitude_power:=wcf_premise_power|}],
      [{|normal_premise_argument:=ax|};{|normal_premise_argument:=aw|}])
  | None=>None end.
Definition wpr_prefix_checkedb target (components:list (source_mixed_pipeline_component target)) values : bool :=
  match wpr_prefix_premises target components with
  | Some (vpremises,npremises)=>wpr_prefix_checkb target components values vpremises npremises
  | None=>false end.
Lemma wpr_prefix_checkedb_sound : forall target components values,wpr_prefix_checkedb target components values=true ->
  exists vpremises npremises,wpr_prefix_premises target components=Some (vpremises,npremises) /\
    wpr_prefix_checkb target components values vpremises npremises=true.
Proof.
  intros target components values Check;unfold wpr_prefix_checkedb in Check.
  destruct (wpr_prefix_premises target components) as [[vpremises npremises]|];[|discriminate].
  exists vpremises,npremises;split;[reflexivity|exact Check].
Qed.

Fixpoint wpr_positions (at_stage:nat) marks := match marks with
  | []=>[] | bit::rest=>let tail:=wpr_positions (S at_stage) rest in if bit:bool then at_stage::tail else tail end.

(** The API reports the convolutions the walk marks, the same marks [wpr_stages] strengthens. *)
Definition wpr_prefix_coverage target components values : option (list value_premise*list nat) :=
  match wpr_prefix_premises target components with
  | Some (vpremises,npremises)=>if wpr_prefix_checkb target components values vpremises npremises then
    Some (vpremises,wpr_positions 0 (wpr_marks target components values)) else None
  | None=>None end.
