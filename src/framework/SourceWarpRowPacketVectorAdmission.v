(** Native [single] warp-row kernels refine the immutable admitted source:
    for every caller accepted by the original contract, the closed-form
    segmented warp-row machine has a finished execution, and every finite
    maximal execution leaves the original source's final caller bytes,
    inactive outputs included. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeMemory RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup OrderedWarpFold
 OrderedWarpRow LaunchContext SerialInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldSyntax WarpFoldPlan WarpFoldCheck WarpFoldKernel WarpFoldKernelBytes
 WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowSingleSyntax WarpRowSingleFold WarpRowSingleTail WarpRowSingleEvent
 WarpRowSingleKernel WarpRowSingleCheck WarpRowSingleNormalized
 WarpRowPacketFold WarpRowPacketEvent WarpRowPacketKernel WarpRowPacketCheck WarpRowPacketNormalized WarpRowPacketPublication.
From Kcert.Analyses.warprow Require Import WarpRowNative.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission.
Import ListNotations.

From Kcert.Framework Require Import SourceWarpFoldAdmission.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.warprow Require Import WarpRowPacketVector.

From Kcert.Framework Require Import SourceWarpRowPacketAdmission.
From Kcert.Analyses.warprow Require Import WarpRowPacketVectorCaller WarpRowPacketOwnership WarpRowKernel WarpRowLaunch.
From Kcert.Spec.machine Require Import VectorTransport TypedStorage.
From Kcert.Spec.target Require Import Vector.
From Kcert.Spec.ir Require Import NormalizedVector.

Theorem source_api_warp_row_packet4_vector_admission:forall target(session:source_session target)bits sites source function native values entries,
 let original:=source_api_native_origin target session in
 wrp_native_plan_of(Some original)bits(native_noalias_mask(map snd(subgroup_origin_parameters original))(session_schema _ session))
  sites function=Some native->
 contract_native_bound_plan Index64(subgroup_origin_parameters original)(session_schema _ session)source=Some sites->
 source_api_input_check target session(initial_source_stage _ _ _ _(session_admission _ session))values entries=true->
 wpp_packet(wpr_plan(wpn_recipe native))=4%nat->
 let recipe:=wpn_recipe native in
 let syntax:=wpr_main recipe in let plan:=wpr_plan recipe in
 exists rows output_view root final xview extent allocation output_allocation output_extent,
 let payload:=wrp_source_payload(wpp_levels plan)(wpp_packet plan)syntax(wpp_first plan)(wpp_max_root plan)(wpp_shared1 plan)
  (wpp_exponential plan)(wpp_sum_root plan)(wpp_finish plan)(wpp_rest plan)(wpp_head plan)(wpr_columns recipe)
  (wpr_count recipe)(wpr_pitch recipe)(source_contract_memory target)(source_subgroup_context target)(listed_memory entries)root in
 source_api_execute target session(initial_source_stage _ _ _ _(session_admission _ session))values entries=Returned([],final) /\
 argument_view values(wpr_out_position recipe)=Some output_view /\
 listed_memory entries(view_allocation output_view)=Some output_allocation /\
 view_element output_view=Store32 /\view_offset output_view=0 /\view_extents output_view=[output_extent] /\view_strides output_view=[1] /\
 0<=rows /\
 eval_pure_prefix Index64(source_subgroup_context target)(wf_root syntax)(argument_environment
  (match attach_arguments(subgroup_origin_parameters original)values with Returned arguments=>arguments|_=>[] end))=Returned root /\
 root(ws_view(wpp_shared1 plan))=Some(FloatingMemrefBinding Binary32 xview) /\
 view_element xview=Store32 /\view_offset xview=0 /\view_extents xview=[extent] /\view_strides xview=[1] /\
 listed_memory entries(view_allocation xview)=Some allocation /\
 (forall output,(output<Z.to_nat(rows*wpr_columns recipe))%nat->
 (exists raw,floating_raw_valid Binary32 raw /\
 eval_runtime_memref_load Index64(source_contract_memory target)(execution_access_context(source_subgroup_context target))
  (listed_memory entries)(FloatingMemrefBinding Binary32 xview)[Bits Index(Z.of_nat output)]=
  Returned(FloatingBinding(FloatBits Binary32 raw))) /\
 (exists raw,floating_raw_valid Binary32 raw /\
 payload output=
  encode_integer(config_byte_order(source_contract_memory target))Store32 raw)) /\
 (forall row lane step capabilities,
 (row<Z.to_nat rows)%nat->(lane<wrp_recipe_width recipe)%nat->(step<Z.to_nat(wpr_count recipe))%nat->
 vector_transport_capabilities_valid capabilities->Z.log2(vector_required_alignment capabilities)<=64->
 let start:=(row*Z.to_nat(wpr_columns recipe)+wrp_column(wrp_recipe_width recipe)4 lane(step*4))%nat in
 exists input output,vector_four_valid input /\vector_four_valid output /\
 (normalized_vector_wrapped_native_guard 64 capabilities(allocation_base allocation)(Z.of_nat start)extent=true->
  (allocation_base allocation+4*Z.of_nat start)mod vector_required_alignment capabilities=0 /\
  vector_four_load_scalar_expansion Index64(source_contract_memory target)(execution_access_context(source_subgroup_context target))
   (listed_memory entries)(view_allocation xview)(4*Z.of_nat start)(FloatingStorage Binary32)=Returned input /\
  forall kind exponential maximum carry,
   wrp_lane_step kind exponential(source_contract_memory target)(source_subgroup_context target)(listed_memory entries)
    (FloatingMemrefBinding Binary32 xview)(Z.of_nat row*wpr_columns recipe)(wpr_pitch recipe)maximum 4 lane step carry=
   fold_left(fun acc word=>wrs_step_word kind exponential maximum acc word)(four_lanes(vector_four_bits input))carry) /\
 (normalized_vector_wrapped_native_guard 64 capabilities(allocation_base output_allocation)(Z.of_nat start)output_extent=true->
  0<=Z.of_nat start /\Z.of_nat start+3<output_extent /\
  (allocation_base output_allocation+4*Z.of_nat start)mod vector_required_alignment capabilities=0) /\
 (forall roots cells address,
  warp_fold_log_cells(fun index _=>payload index)[(start,roots);((start+1)%nat,roots);((start+2)%nat,roots);((start+3)%nat,roots)]cells address=
   vector_four_write_cells(config_byte_order(source_contract_memory target))cells(4*Z.of_nat start)output address)) /\
 let machine:=wrp_machine(wpp_levels plan)(wpp_packet plan)syntax(wpp_first plan)(wpp_max_root plan)(wpp_shared1 plan)
  (wpp_exponential plan)(wpp_sum_root plan)(wpp_finish plan)(wpr_columns recipe)(wpr_count recipe)(wpr_pitch recipe)
  (source_contract_memory target)(source_subgroup_context target)(listed_memory entries)root in
 let observe:=fun state=>subgroup_output_memory(listed_memory entries)(view_allocation output_view)output_allocation
  (warp_fold_log_cells(wrp_machine_payload syntax(wpp_max_root plan)(wpp_shared1 plan)(wpp_exponential plan)
    (wpp_sum_root plan)(wpp_finish plan)(wpp_rest plan)(wpp_head plan)(wpr_columns recipe)
    (source_contract_memory target)(source_subgroup_context target)(listed_memory entries)root)
   (warp_row_packet_log machine(Z.to_nat(wpr_columns recipe))(wpp_packet plan)(warp_row_write_log state))(allocation_cells output_allocation))in
 (exists actions state,warp_row_physical_run machine(Z.to_nat(wpr_columns recipe))(Z.to_nat rows)(wpn_warps native)
   (Z.to_nat(wpn_grid native))actions(warp_row_launch_initial machine)=Some state /\
  warp_row_launch_finished machine(Z.to_nat rows)state /\byte_memory_equiv final(observe state)) /\
 (forall actions state,warp_row_physical_run machine(Z.to_nat(wpr_columns recipe))(Z.to_nat rows)(wpn_warps native)
   (Z.to_nat(wpn_grid native))actions(warp_row_launch_initial machine)=Some state->
  (forall action next,warp_row_physical_step machine(Z.to_nat(wpr_columns recipe))(Z.to_nat rows)(wpn_warps native)
    (Z.to_nat(wpn_grid native))action state<>Some next)->
  warp_row_launch_finished machine(Z.to_nat rows)state /\byte_memory_equiv final(observe state)).
Proof.
 intros target session bits sites source function native values entries original Selected BoundPlan Input Packet recipe syntax plan.
 pose proof(source_api_warp_row_packet_transport_admission target session bits sites source function native values entries
  Selected BoundPlan Input)as Certificate.
 fold original recipe syntax plan in Certificate.
 destruct Certificate as(rows&output_view&root&final&xview&extent&allocation&output_allocation&output_extent&Execute&Output&OutputPresent&WidthY&OffsetY&ExtentsY&StridesY&Rows&Root&XView&Width&Offset&Extents&Strides&Present&Ready&Bytes).
 exists rows,output_view,root,final,xview,extent,allocation,output_allocation,output_extent;cbv zeta.
 split;[exact Execute|split;[exact Output|split;[exact OutputPresent|]]].
 split;[exact WidthY|split;[exact OffsetY|split;[exact ExtentsY|split;[exact StridesY|split;[exact Rows|split;[exact Root|]]]]]].
 split;[exact XView|split;[exact Width|split;[exact Offset|split;[exact Extents|split;[exact Strides|split;[exact Present|]]]]]].
 split;[exact Ready|split;[|exact Bytes]].
 intros row lane step capabilities Row Lane Step Caps Fits.
 set(start:=(row*Z.to_nat(wpr_columns recipe)+wrp_column(wrp_recipe_width recipe)4 lane(step*4))%nat).
 pose proof(wrp_native_plan_reuse _ _ _ _ _ _ Selected)as Reuse;fold recipe in Reuse.
 unfold wrp_reuseb in Reuse;repeat rewrite Bool.andb_true_iff in Reuse.
 destruct Reuse as[[[[Packets Pitch]Complete]Count]Words].
 apply Z.eqb_eq in Pitch,Complete;apply Z.leb_le in Count,Words.
 change(wpp_packet plan=4%nat)in Packet.
 change(wpr_pitch recipe=Z.of_nat(wrp_recipe_width recipe*wpp_packet plan))in Pitch.
 assert(Dimensions:Z.to_nat(wpr_columns recipe)=(wrp_recipe_width recipe*4*Z.to_nat(wpr_count recipe))%nat).
 { rewrite Packet in Pitch;rewrite <-Complete,Pitch,Z2Nat.inj_mul by lia;rewrite Nat2Z.id;lia. }
 assert(WidthPositive:(0<wrp_recipe_width recipe)%nat).
 { unfold wrp_recipe_width,warp_row_width;pose proof(Nat.pow_nonzero 2(wpp_levels(wpr_plan recipe))ltac:(lia));lia. }
 destruct(wrp_packet4_active_same_row(wrp_recipe_width recipe)(Z.to_nat(wpr_count recipe))(Z.to_nat rows)
  row lane step(Z.to_nat(wpr_columns recipe))WidthPositive Dimensions Row Lane Step)as[Active SameRow].
 fold start in Active.
 rewrite <-Z2Nat.inj_mul in Active by lia.
 assert(PayloadLength:forall output,List.length(wrp_source_payload(wpp_levels plan)(wpp_packet plan)syntax(wpp_first plan)(wpp_max_root plan)(wpp_shared1 plan)
  (wpp_exponential plan)(wpp_sum_root plan)(wpp_finish plan)(wpp_rest plan)(wpp_head plan)(wpr_columns recipe)
  (wpr_count recipe)(wpr_pitch recipe)(source_contract_memory target)(source_subgroup_context target)(listed_memory entries)root output)=4%nat).
 { intros output;unfold wrp_source_payload,warp_row_source_payload,wrp_machine_payload;apply wrs_rest_value_length. }
 destruct(wrp_packet4_caller_transport capabilities(source_contract_memory target)(execution_access_context(source_subgroup_context target))
  (listed_memory entries)xview extent allocation(Z.to_nat(rows*wpr_columns recipe))_ start
  Caps Fits Present Width Offset Extents Strides Active PayloadLength Ready)
  as[input[output[InputValid[OutputValid[Guarded Stored]]]]].
 exists input,output;split;[exact InputValid|split;[exact OutputValid|split;[|split;[|exact Stored]]]].
 2:{ intros OutputGuard;exact(normalized_vector_wrapped_native_guard_sound 64 capabilities(allocation_base output_allocation)
   (Z.of_nat start)output_extent ltac:(lia)Caps Fits OutputGuard). }
 intros Guard;destruct(Guarded Guard)as[Align Load];split;[exact Align|split;[exact Load|]].
 assert(Column:wrp_column(wrp_recipe_width recipe)4 lane(step*4)=(step*wrp_recipe_width recipe*4+lane*4)%nat).
 { replace(step*4)%nat with(step*4+0)%nat at 1 by lia;rewrite wrp_column_step_packet by lia;lia. }
 assert(ColumnsNonnegative:0<=wpr_columns recipe).
 { rewrite <-Complete,Pitch;pose proof(Nat2Z.is_nonneg(wrp_recipe_width recipe*wpp_packet plan));nia. }
 assert(Index:Z.of_nat start=Z.of_nat row*wpr_columns recipe+Z.of_nat step*wpr_pitch recipe+Z.of_nat(lane*4)).
 { unfold start;rewrite Column,!Nat2Z.inj_add,!Nat2Z.inj_mul,Z2Nat.id by exact ColumnsNonnegative.
   rewrite Pitch,Packet,!Nat2Z.inj_mul;ring. }
 destruct(wrp_packet4_caller_update capabilities(source_contract_memory target)(source_subgroup_context target)(listed_memory entries)
  xview extent allocation(Z.to_nat(rows*wpr_columns recipe))(Z.of_nat row*wpr_columns recipe)(wpr_pitch recipe)lane step start
  Caps Fits Present Width Offset Extents Strides Index Active
  ltac:(intros out Out;exact(proj1(Ready out Out)))Guard)as[updated[Updated[Valid Update]]].
 rewrite Load in Updated;injection Updated as <-;exact Update.
Qed.
