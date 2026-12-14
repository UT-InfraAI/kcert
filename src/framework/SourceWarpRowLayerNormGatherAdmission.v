(** Checked gathered LayerNorm rendering refines the immutable admitted caller source. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup OrderedWarpFold
 OrderedWarpRow LaunchContext SerialInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldSyntax WarpFoldPlan WarpFoldCheck WarpFoldKernel WarpFoldKernelBytes
 WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowSingleSyntax WarpRowSingleFold WarpRowSingleTail WarpRowSingleEvent
 WarpRowSingleKernel WarpRowSingleCheck WarpRowSingleNormalized.
From Kcert.Analyses.warprow Require Import WarpRowNative.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission.
From Kcert.Analyses.warprow Require Import WarpRowLayerNormPlan WarpRowLayerNormNormalized WarpRowLayerNormGatherFold
 WarpRowLayerNormGatherFinish WarpRowLayerNormGatherPlan WarpRowLayerNormGatherNormalized.

From Kcert.Analyses.warprow Require Import WarpRowLayerNormKernel WarpRowLayerNormGatherKernel.
Import ListNotations.

From Kcert.Framework Require Import SourceWarpFoldAdmission.

Theorem source_api_warp_row_layernorm_gather_physical_admission:forall target(session:source_session target)bits sites source function native values entries,
 let original:=source_api_native_origin target session in
 rlgb_native_plan_of(Some original)bits(native_noalias_mask(map snd(subgroup_origin_parameters original))(session_schema _ session))
  sites function=Some native->
 contract_native_bound_plan Index64(subgroup_origin_parameters original)(session_schema _ session)source=Some sites->
 source_api_input_check target session(initial_source_stage _ _ _ _(session_admission _ session))values entries=true->
 let recipe:=rlgb_recipe native in
 let syntax:=rlgn_main recipe in let plan:=rlgn_plan recipe in
 exists rows output_view root allocation final,
 source_api_execute target session(initial_source_stage _ _ _ _(session_admission _ session))values entries=Returned([],final) /\
 argument_view values(rlgn_out_position recipe)=Some output_view /\listed_memory entries(view_allocation output_view)=Some allocation /\
 0<=rows /\
 let machine:=rlgk_machine(rlgp_levels plan)syntax(rlgp_first plan)(rlgp_width_word plan)(rlgp_max_root plan)
 (rlgp_sum_root plan)(rlgp_finish plan)(rlgp_head plan)(rlgn_columns recipe)(rlgn_count recipe)(rlgn_pitch recipe)
  (source_contract_memory target)(source_subgroup_context target)(listed_memory entries)root in
 let observe:=fun state=>subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation
  (warp_fold_log_cells(rlgk_machine_payload syntax(rlgp_max_root plan)
    (rlgp_sum_root plan)(rlgp_finish plan)(rlgp_rest plan)(rlgp_head plan)(rlgn_columns recipe)
    (source_contract_memory target)(source_subgroup_context target)(listed_memory entries)root)
   (warp_row_write_log state)(allocation_cells allocation))in
 (exists actions state,warp_row_physical_run machine(Z.to_nat(rlgn_columns recipe))(Z.to_nat rows)(rlgb_warps native)
   (Z.to_nat(rlgb_grid native))actions(warp_row_launch_initial machine)=Some state /\
  warp_row_launch_finished machine(Z.to_nat rows)state /\byte_memory_equiv final(observe state)) /\
 (forall actions state,warp_row_physical_run machine(Z.to_nat(rlgn_columns recipe))(Z.to_nat rows)(rlgb_warps native)
   (Z.to_nat(rlgb_grid native))actions(warp_row_launch_initial machine)=Some state->
  (forall action next,warp_row_physical_step machine(Z.to_nat(rlgn_columns recipe))(Z.to_nat rows)(rlgb_warps native)
    (Z.to_nat(rlgb_grid native))action state<>Some next)->
  warp_row_launch_finished machine(Z.to_nat rows)state /\byte_memory_equiv final(observe state)).
Proof.
 intros target session bits sites source function native values entries original Selected BoundPlan Input recipe syntax plan.
 destruct(rlgb_native_plan_requires_recipe _ _ _ _ _ _ Selected)
  as[actual[Origin[Bits[Recipe[Matches[Flag[block[grid[Dimensions[Grid[Warps[Aligned[BlockRange[GridRange Site]]]]]]]]]]]]]].
 injection Origin as <-.
 destruct(rlgn_check_recipe_sound _ _ Recipe)as[Decoded[[mid Described][SourceChecked[KernelChecked RowsParameter]]]].
 fold recipe syntax plan in Decoded,Described,SourceChecked,KernelChecked,RowsParameter|-*.
 destruct(rlgp_source_checkb_sound _ _ SourceChecked)as[_ Facts].
 pose proof(rlgp_kernel_checkb_sound _ _ _ _ _ _ _ KernelChecked)as Kernel.
 unfold rlgn_origin_matchesb in Matches.
 destruct(subgroup_origin_index original)eqn:Index;[discriminate|].
 apply Bool.andb_true_iff in Matches as[Parameters Body].
 apply(list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec)in Parameters.
 apply structured_region_equalb_spec in Body.
 unfold wrs_describe in Described.
 destruct(wrs_parse _)as[[[parsed parsed_first]parsed_mid]|];[|discriminate].
 destruct(structured_region_equalb _(wf_kernel parsed))eqn:Kernel_shape;[|discriminate];injection Described as Same _ _;subst parsed.
 apply structured_region_equalb_spec in Kernel_shape.
 change(source_contract_index target=Index64)in Index.
 destruct(source_api_checked_input_contract _ _ _ _ _ Input)as[Contract Globals].
 change(input_contract_valid(source_contract_index target)(source_contract_memory target)
  (map snd(subgroup_origin_parameters original))(session_schema _ session)values entries)in Contract.
 rewrite Index in Contract.
 destruct(source_api_execute_total _ _ _ _ _ Input)as[final Execute].
 pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
 unfold source_api_run in Run;cbn[initial_source_stage stage_checked]in Run.
 destruct(attach_arguments _ values)as[arguments| | | |]eqn:Attached;try discriminate.
 change(attach_arguments(subgroup_origin_parameters original)values=Returned arguments)in Attached.
 destruct(serial_kernel_check_sound _ _(serial_source_checked _ _ _ _(session_admission _ session)))
  as[Attributions[Unique[Integers[Identity[Ids[Types[Program[FunctionCheck[Launch Rest]]]]]]]]].
 assert(ParameterEnvironment:parameter_environment(subgroup_origin_parameters original)values(argument_environment arguments)).
 { eapply attached_parameter_environment;[exact Unique|exact Attached]. }
 assert(Context:check_execution_context Index64(source_subgroup_context target)=Returned tt).
 { rewrite <-Index;apply serial_execution_context_checked;exact Launch. }
 change(eval_region_in_context
  (source_execution_fuel _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _(session_admission _ session))))
  (source_contract_index target)(source_contract_memory target)(source_subgroup_context target)ReturnExit[]
  (subgroup_origin_body original)(argument_environment arguments)(listed_memory entries)=Returned([],final))in Run.
 remember(source_execution_fuel _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _(session_admission _ session))))
  as budget eqn:Budget in Run.
 fold recipe in Body;fold syntax in Kernel_shape.
 rewrite Index,Body,Kernel_shape in Run.
 rewrite Parameters in Contract,ParameterEnvironment.
 (* Caller-derived bounds, separation and output view. *)
 apply existsb_exists in Site as[[[position identity]upper][Member SiteChecked]].
 unfold rlgb_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
 destruct SiteChecked as[[[[SitePosition SiteIdentity]SitePositive]Covered]Area].
 apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity;apply Z.ltb_lt in SitePositive,Area;apply Z.leb_le in Covered.
 pose proof(subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan Member)as Bound.
 rewrite Parameters in Bound.
 destruct(native_index_upper_sound _ _ _ _ _ _ _ _ Contract Bound)as[rows[RowsValue[RowsWellFormed[RowsRange UpperRange]]]].
 destruct(ParameterEnvironment _ _ _ RowsParameter)as[binding[Binding RowsKnown]].
 fold recipe in RowsValue;rewrite RowsValue in Binding;injection Binding as <-.
 rewrite Parameters in Flag;apply wf_noalias_mask_selected in Flag.
 destruct(subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment(rlgkf_view_parameter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Kernel))
  as[output_view[ViewBound[Width[Offset Strides]]]].
 pose proof(rlgkf_view_position _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Kernel)as ViewPosition.
 destruct(nth_error(decoded_function_parameters(rlgn_decoded recipe))(rlgn_out_position recipe))as[[view_id ty]|]eqn:ViewAt;[|discriminate].
 apply Nat.eqb_eq in ViewPosition;subst view_id.
 destruct(ParameterEnvironment _ _ _ ViewAt)as[view_binding[ViewValue ViewKnown]].
 rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
 assert(Output:argument_view values(rlgn_out_position recipe)=Some output_view)
  by(unfold argument_view;rewrite ViewValue;reflexivity).
 pose proof(rlgkf_columns_range _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Kernel)as ColumnsRange.
 fold recipe in Area,Covered,Member.
 assert(RowsArea:rows*rlgn_columns recipe<2147483648).
 { assert(rows*rlgn_columns recipe<=(upper-1)*rlgn_columns recipe)by(apply Z.mul_le_mono_nonneg_r;lia);lia. }
 assert(WarpsPositive:(0<rlgb_warps native)%nat).
 { rewrite Warps;apply Nat2Z.inj_lt;rewrite Z2Nat.id by(apply Z.div_pos;lia).
   cbn;apply Z.div_str_pos;pose proof(Z.mod_pos_bound block 32 ltac:(lia));
   assert(block=32*(block/32))by(rewrite(Z.div_mod block 32)at 1 by lia;lia);lia. }
 assert(Geometry:(Z.to_nat rows<=warp_row_groups(rlgb_warps native)(rlgp_levels plan)*Z.to_nat(rlgb_grid native))%nat).
 { fold plan in Covered;rewrite Grid;apply Nat2Z.inj_le;rewrite Nat2Z.inj_mul,!Z2Nat.id by lia;lia. }
 destruct(rlgk_kernel_launch_bytes(rlgp_levels plan)syntax(rlgp_first plan)(rlgp_max_nodes plan)(rlgp_rawsum_root plan)(rlgp_width_id plan)(rlgp_width_word plan)(rlgp_max_root plan)(rlgp_shared1 plan)
  (rlgp_shared2 plan)(rlgp_comps1 plan)(rlgp_comps2 plan)(rlgp_sum_nodes plan)(rlgp_sum_root plan)(rlgp_finish plan)
  (rlgp_rest plan)(rlgp_head plan)_ _(rlgn_columns recipe)(rlgn_count recipe)(rlgn_pitch recipe)_ _ Facts Kernel(argument_environment arguments)
  (session_schema _ session)values entries output_view rows _ _ final(rlgb_warps native)(Z.to_nat(rlgb_grid native))
  Contract Flag ParameterEnvironment Output Context RowsKnown(proj1 RowsRange)RowsArea WarpsPositive Geometry Run)
  as[_[root[allocation[RootRun[Present Bytes]]]]].
 exists rows,output_view,root,allocation,final;split;[exact Execute|split;[exact Output|split;[exact Present|split;[lia|]]]].
 exact Bytes.
Qed.
