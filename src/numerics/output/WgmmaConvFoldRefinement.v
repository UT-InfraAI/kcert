(** Caller views, source words and guard-free publications for the channel fold. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvWindow Tf32ConvEvent Tf32ConvKernel Tf32ConvValues Tf32ConvRecipe Tf32ConvOutput Tf32ConvEpilogueTemplate Tf32ConvEpilogueEvent Tf32ConvEpilogueKernel.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaConvPlan.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission WgmmaConvPrinter WgmmaConvEpiloguePrinter.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32RowConvEpilogueRefinement.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.

From Kcert.Analyses.tf32mma Require Import Tf32SourceFold.
From Kcert.Analyses.tf32conv Require Import WgmmaConvFoldRecipe WgmmaConvFoldEvent WgmmaConvFoldKernel.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupInputPositions SubgroupContractInputs.
From Kcert.Analyses.numerics Require Import WgmmaFoldMachine WgmmaFoldOrders WgmmaPhaseConv WgmmaConvPremised.
From Kcert.Emit Require Import WgmmaConvFoldPlan.
From Kcert.Spec.machine Require Import WgmmaConvUnguarded.
Open Scope nat_scope.

From Stdlib Require Import ArithRing.
(** The machine's fold operation of a recipe kind (#1093): the minimum at the kind's scale, or the sum of
    exponentials at its shift with the hardware model [hw] (the configuration's, as the source evaluates
    [fp32-exp-hw/v1]). *)
Definition wcm_op_of hw kind := if wcm_sum kind then WcmOpExpSum hw (wcm_scale kind) else WcmOpMin (wcm_scale kind).
(** Output word [idx] of the fold with [n] groups: group [idx mod n] of conv pixel [idx / n] (image
    [(idx/n)/OP], position [(idx/n) mod OP]), the source-order fold of the kind (the minimum, or the sum of
    exponentials) over its [OC/n] channels [k] (conv channel [(idx mod n)*(OC/n) + k], bias word [k]). For [n = 1],
    every channel of pixel [idx]. *)
Definition wcm_source_value s n kind cfg ctx mem xv wv bv idx :=
  let oc:=tg_out_channels s in let plane:=tg_out_plane s in let size:=oc/n in
  wcm_min_word size (tc_view_words cfg ctx mem bv) (wcm_op_of (config_hardware cfg) kind)
    (fun k=>tg_value_word s cfg ctx mem xv wv xv
      (wfold_channel_site oc plane ((idx/n)/plane) ((idx/n) mod plane) ((idx mod n)*size+k))).

Lemma wcm_payload_value loops s kind cfg ctx mem xv wv bv idx :
  let t:=wcm_terms loops in let ids:=tg_propose t in let n:=wcm_groups loops in
  tg_source_facts t ids s -> tg_bias s=false -> tg_weight_flipped s=false ->
  n*(tg_out_channels s/n)=tg_out_channels s -> 1<=n ->
  wcm_payload loops s kind cfg ctx xv wv bv mem idx =
    encode_integer (config_byte_order cfg) Store32 (wcm_source_value s n kind cfg ctx mem xv wv bv idx).
Proof.
  intros t ids n Facts NB NF Split N1. unfold wcm_payload,wcm_source_value,wcm_pixel_word,wcm_min_word.
  set (plane:=tg_out_plane s). set (oc:=tg_out_channels s). set (size:=oc/n).
  pose proof (tg_out_plane_positive _ (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts))) as Plane.
  set (b:=idx/(n*plane)). set (j:=idx mod (n*plane)).
  assert (J:j<n*plane) by (apply Nat.mod_upper_bound;unfold plane;lia).
  assert (Idx:idx=b*(n*plane)+j) by (unfold b,j;pose proof (Nat.div_mod_eq idx (n*plane));lia).
  assert (B:(idx/n)/plane=b /\ (idx/n) mod plane=j/n /\ idx mod n=j mod n).
  { assert (Dn:idx/n=b*plane+j/n) by (rewrite Idx;replace (b*(n*plane)+j) with ((b*plane)*n+j) by ring;
      rewrite Nat.div_add_l by lia;reflexivity).
    assert (Jn:j/n<plane) by (apply Nat.Div0.div_lt_upper_bound;lia).
    rewrite Dn. destruct (wpc_divmod b plane (j/n) Jn) as [D M]. split;[exact D|split;[exact M|]].
    rewrite Idx. replace (b*(n*plane)+j) with ((b*plane)*n+j) by ring.
    rewrite Nat.add_comm,Nat.Div0.mod_add;reflexivity. }
  destruct B as [Bd [Bm Bn]]. rewrite Bd,Bm,Bn.
  change (Z.of_nat (wcm_groups loops)) with (Z.of_nat n).
  replace (Z.of_nat idx/(Z.of_nat n*Z.of_nat plane))%Z with (Z.of_nat b)
    by (unfold b,plane;rewrite <-Nat2Z.inj_mul,<-Nat2Z.inj_div;reflexivity).
  replace (Z.of_nat idx mod (Z.of_nat n*Z.of_nat plane))%Z with (Z.of_nat j)
    by (unfold j,plane;rewrite <-Nat2Z.inj_mul,<-Nat2Z.inj_mod;reflexivity).
  rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod.
  change 0%Z with (Z.of_nat 0) at 1. rewrite tc_zfold_seq.
  apply f_equal. assert (E:forall m,m<=size ->
    fold_left (fun a k=>wcm_channel_step loops s kind cfg ctx mem xv wv bv (Z.of_nat b) (Z.of_nat (j/n))
      (Z.of_nat (j mod n)*Z.of_nat (tg_out_channels s/wcm_groups loops)+Z.of_nat k) (Z.of_nat k) a)
      (seq 0 m) (wcm_seed_word kind) =
    wfold_indexed (fun k a=>wcm_op_step (wcm_op_of (config_hardware cfg) kind) a
      (wcm_lane_word (tc_view_words cfg ctx mem bv) (wcm_op_of (config_hardware cfg) kind)
      (fun c=>tg_value_word s cfg ctx mem xv wv xv (wfold_channel_site oc plane b (j/n) ((j mod n)*size+c))) k))
      (wcm_op_seed (wcm_op_of (config_hardware cfg) kind)) m).
  { induction m as [|k IH];intros K;[destruct kind;reflexivity|]. rewrite seq_S,fold_left_app;cbn [wfold_indexed fold_left].
    rewrite IH by lia. unfold wcm_channel_step,wcm_lane_word,wcm_op_step;fold t ids. rewrite Nat.add_0_l.
    set (c:=(j mod n)*size+k).
    assert (C:c<oc).
    { assert (Jm:j mod n<n) by (apply Nat.mod_upper_bound;lia). assert (H1:(j mod n+1)*size<=n*size) by (apply Nat.mul_le_mono_r;lia). assert (Sp:n*size=oc) by exact Split. rewrite Nat.mul_add_distr_r,Nat.mul_1_l in H1. unfold c. lia. }
    replace (Z.of_nat (j mod n)*Z.of_nat (tg_out_channels s/wcm_groups loops)+Z.of_nat k)%Z with (Z.of_nat c)
      by (unfold c,size,oc,n;rewrite Nat2Z.inj_add,Nat2Z.inj_mul;reflexivity).
    set (site:=wfold_channel_site oc plane b (j/n) c).
    pose proof (tg_source_word_value t ids s cfg ctx mem xv wv xv site Facts) as Src.
    change (tg_source_word ids s cfg ctx mem xv wv xv site=tg_value_word s cfg ctx mem xv wv xv site) in Src.
    rewrite <-Src. unfold tg_source_word,tg_event_word;rewrite NB,NF.
    rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod,<-Nat2Z.inj_div,<-Nat2Z.inj_mod;fold plane oc.
    assert (P:j/n<plane) by (apply Nat.Div0.div_lt_upper_bound;lia).
    unfold site,wfold_channel_site. destruct (wpc_divmod (b*oc+c) plane (j/n) P) as [Row Col].
    destruct (wpc_divmod b oc c C) as [Batch Channel].
    rewrite Row,Col,Batch,Channel. destruct kind;reflexivity. }
  apply E;lia.
Qed.

Lemma wcm_view_at params values env pos id cfg schema entries :
  input_contract_valid Index64 cfg (map snd params) schema values entries ->
  parameter_environment params values env ->
  subgroup_caller_fp32_viewb params id=true -> wf_parameter_position params id=Some pos ->
  exists view,argument_view values pos=Some view /\ env id=Some (FloatingMemrefBinding Binary32 view) /\
    view_element view=Store32 /\ view_offset view=0%Z /\ view_strides view=[1%Z].
Proof.
  intros Contract Env Checked Position.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Env Checked) as [v [Known Shape]].
  destruct (wf_position_from_sound _ _ _ _ Position) as [_ [ty At]];rewrite Nat.sub_0_r in At.
  destruct (Env _ _ _ At) as [binding [Nth Bound]]. rewrite Known in Bound;injection Bound as <-.
  exists v;split;[unfold argument_view;rewrite Nth;reflexivity|tauto].
Qed.

Definition wcm_views r values images ov xv wv bv :=
  nth_error values (wcm_images_position r)=Some (ScalarBinding (Bits Index (Z.of_nat images))) /\
  argument_view values (wcm_output_position r)=Some ov /\ argument_view values (wcm_input_position r)=Some xv /\
  argument_view values (wcm_weight_position r)=Some wv /\ argument_view values (wcm_bias_position r)=Some bv.

Lemma wcm_views_unique r values b ov xv wv bv b' ov' xv' wv' bv' :
  wcm_views r values b ov xv wv bv -> wcm_views r values b' ov' xv' wv' bv' ->
  b=b' /\ ov=ov' /\ xv=xv' /\ wv=wv' /\ bv=bv'.
Proof.
  intros [N [O [X [W B]]]] [N' [O' [X' [W' B']]]]. rewrite N in N';injection N' as H.
  apply Nat2Z.inj in H;repeat split;congruence.
Qed.

Theorem source_api_tf32_wgmma_conv_fold_refinement_views_at : forall params,tc_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan r values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wcm_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original))
    (session_schema _ session)) sites function=Some (plan,r) ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=wcp_shape (wcmp_conv plan) in let g:=wcp_geometry (wcmp_conv plan) in let grid:=wcp_grid (wcmp_conv plan) in
  let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in let mem:=listed_memory entries in
  let n:=wcm_groups (wcm_syntax r) in
  exists images ov xv wv bv alloc final,wcm_views r values images ov xv wv bv /\
    source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
    mem (view_allocation ov)=Some alloc /\ byte_memory_equiv final (subgroup_output_memory mem (view_allocation ov) alloc
      (warp_fold_reference_cells (fun i=>encode_integer (config_byte_order cfg) Store32
        (wcm_source_value s n (wcm_fold r) cfg ctx mem xv wv bv i)) (seq 0 (images*(n*tg_out_plane s))) (allocation_cells alloc))) /\
    let w:=tc_view_words cfg ctx mem wv in let x:=tc_view_words cfg ctx mem xv in let bias:=tc_view_words cfg ctx mem bv in
    forall base actions state,wcf_precondition true s (images*tg_out_channels s) w x ->
      wcm_fold_run native s g n images (wc_plan s grid base) grid w x bias (wcm_op_of (config_hardware cfg) (wcm_fold r))
        actions wc_initial state ->
      exists raw,wcf_run native s g (images*tg_out_channels s) (wc_plan s grid base) grid w x actions wc_initial raw /\
      forall i out,In (i,out) (wc_log state) ->
        wcm_store_words s n images bias (wcm_op_of (config_hardware cfg) (wcm_fold r)) (wc_log raw) i out /\
        forall j v,In (j,v) (wc_log raw) -> wc_published_related params s w x (images*tg_out_channels s) j v.
Proof.
  intros params Profile target session bits sites source f plan r values entries native Device original Selected Sites Input.
  destruct (wcm_native_plan_sound _ _ _ _ _ _ _ Selected) as [Checked [Origin [Flag [OC [Depth [Groups
    [grid [pp [xe [we [oe [be [[[position id] upper] [-> [Member Site]]]]]]]]]]]]]]].
  intros shape geom grid' cfg ctx mem groups. unfold shape,geom,grid' in *;clear shape geom grid'.
  cbn [wcm_make_plan wcmp_conv wcp_shape wcp_geometry wcp_grid] in *.
  set (s:=wcm_shape r) in *.
  destruct (wcm_check_recipe_sound _ _ Checked) as [Ref [Decode [Parse [Ids [Kernel [Facts [Check [Kind
    [XPos [WPos [BPos [OPos [IPos PCheck]]]]]]]]]]]]].
  rewrite Ids in Facts,Check,XPos,WPos,PCheck.
  set (loops:=wcm_syntax r) in *. set (t:=wcm_terms loops) in *. set (o:=wcm_owners loops) in *.
  set (ids:=tg_propose t) in *. set (base:=tgi_base ids) in *. set (lane:=wcm_lane r) in *.
  set (parameters:=decoded_function_parameters (wcm_decoded r)) in *.
  change (wcm_kind_of (wf_root t) lane=Some (wcm_fold r)) in Kind.
  unfold wcm_origin_matchesb in Origin. destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  apply Bool.andb_true_iff in Origin as [Params Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in Params. apply structured_region_equalb_spec in Body.
  fold parameters in Params. change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) cfg (map snd (subgroup_origin_parameters original))
    (session_schema _ session) values entries) in Contract. rewrite Index,Params in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [args| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned args) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [_ [Unique [_ [_ [_ [_ [_ [_ [Launch _]]]]]]]]].
  assert (Env:parameter_environment (subgroup_origin_parameters original) values (argument_environment args))
    by (eapply attached_parameter_environment;[exact Unique|exact Attached]).
  assert (ValidContext:check_execution_context Index64 ctx=Returned tt)
    by (rewrite <-Index;apply serial_execution_context_checked;exact Launch).
  change (eval_region_in_context (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _
    (serial_source_plan _ _ _ _ (session_admission _ session)))) (source_contract_index target) cfg ctx ReturnExit []
    (subgroup_origin_body original) (argument_environment args) mem=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as fuel eqn:Fuel in Run.
  rewrite Index,Body,Kernel in Run. rewrite Params in Env,Flag.
  apply wf_noalias_mask_selected in Flag.
  unfold wcm_bound_siteb in Site. repeat rewrite Bool.andb_true_iff in Site.
  destruct Site as [[[[[[[Pos Id] _] Sizes] _] _] _] _]. apply Nat.eqb_eq in Pos,Id;subst position id.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ Sites Member) as Upper. rewrite Params in Upper.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract Upper) as [n [N [Valid [Range _]]]].
  destruct (wf_position_from_sound _ _ _ _ IPos) as [_ [ty At]];rewrite Nat.sub_0_r in At.
  destruct (Env _ _ _ At) as [binding [Binding Img]]. rewrite N in Binding;injection Binding as <-.
  unfold wcm_parameters_checkb,tg_views_checkb in PCheck; repeat rewrite Bool.andb_true_iff in PCheck.
  destruct PCheck as [[[[[[[XF WF] OF] _] Reads] BF] BiasRead] _].
  destruct (wcm_view_at _ _ _ _ _ _ _ _ Contract Env XF XPos) as [xv [XA [X _]]].
  destruct (wcm_view_at _ _ _ _ _ _ _ _ Contract Env WF WPos) as [wv [WA [W _]]].
  destruct (wcm_view_at _ _ _ _ _ _ _ _ Contract Env BF BPos) as [bv [BA [B _]]].
  destruct (wcm_view_at _ _ _ _ _ _ _ _ Contract Env OF OPos) as [ov [OA [O [Element [Offset Strides]]]]].
  assert (Apart:forall read id v,subgroup_parameter_read_views_checkb parameters (wcm_output_position r) read=true ->
    In id read -> argument_environment args id=Some (FloatingMemrefBinding Binary32 v) -> view_allocation v<>view_allocation ov).
  { intros read id v Safe InRead Known. exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _
      Contract Flag Env OA Safe id _ v InRead Known eq_refl). }
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract OA) as [_ [_ [alloc [Present _]]]].
  destruct (wcm_source_kernel_bytes loops s lane (wcm_fold r) _ cfg ctx ValidContext Check Kind Facts n xv wv bv ov
    (wcm_sizesb_sound _ _ _ n Sizes ltac:(lia))
    (Apart _ _ _ Reads (or_introl eq_refl) X) (Apart _ _ _ Reads (or_intror (or_introl eq_refl)) W)
    (Apart _ _ _ BiasRead (or_introl eq_refl) B) Element Offset Strides _ _ _ _ _ _ Img X W B O Present Run)
    as [_ Bytes].
  set (images:=Z.to_nat n). assert (NIs:Z.of_nat images=n) by (unfold images;lia).
  replace (Z.to_nat (n*(Z.of_nat (wcm_groups loops)*Z.of_nat (tg_out_plane s))))
    with (images*(groups*tg_out_plane s)) in Bytes by (unfold images,groups;lia).
  destruct (wcm_source_fields _ _ _ _ _ Check Kind) as [NB [NF _]].
  destruct (wcm_groups_split loops s lane (wcm_fold r) _ Check Kind) as [Split N1].
  assert (Payload:forall idx,wcm_payload loops s (wcm_fold r) cfg ctx xv wv bv mem idx =
    encode_integer (config_byte_order cfg) Store32 (wcm_source_value s groups (wcm_fold r) cfg ctx mem xv wv bv idx))
    by (intro idx;eapply wcm_payload_value;eassumption).
  exists images,ov,xv,wv,bv,alloc,final.
  split;[unfold wcm_views;rewrite NIs;tauto|]. split;[exact Execute|]. split;[exact Present|]. split.
  - rewrite <-(tg_reference_cells_ext (wcm_payload loops s (wcm_fold r) cfg ctx xv wv bv mem)).
    + exact Bytes.
    + intros idx _;apply Payload.
  - cbv zeta;intros bas actions state Pre Machine.
    eapply wcm_machine_words_at;try eassumption;try reflexivity.
    + exact (tgf_shape _ _ _ Facts).
    + apply tg_out_plane_positive,tg_shape_validb_facts,(tgf_shape _ _ _ Facts).
    + intro i;apply tc_load_word_valid.
    + intro i;apply tc_load_word_valid.
Qed.
