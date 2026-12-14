From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR StaticStructured StaticTypes
 FloatingValue FloatingOps NormalizedOrderedTree.
From Kcert.Spec.machine Require Import OrderedWarpRow AddressBinding.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.integer Require Import SubgroupSourceRecipe SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldSyntax WarpFoldTail WarpFoldPlan WarpFoldCheck
 WarpFoldKernel WarpFoldKernelWrites.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowTailRun WarpRowCheck WarpRowSingleSyntax WarpRowSingleFold
 WarpRowSingleTail WarpRowSingleEvent WarpRowSingleKernel.
Import ListNotations.
Open Scope nat_scope.

From Kcert.Analyses.warprow Require Import WarpRowSingleCheck WarpRowPacketWord WarpRowPacketFold WarpRowPacketEvent WarpRowPacketKernel.
From Kcert.Analyses.integer Require Import SubgroupSourceKernel.
Open Scope nat_scope.

Definition wrp_fold_checkb kind exponential maximum syntax s packet comps:=
 wf_instructions_eqb(wf_body syntax)(wrp_body_code kind exponential maximum s comps)&&
 Nat.eqb(ws_induction s)(wf_induction syntax)&&
 list_equalb Nat.eqb(wf_arguments syntax)(map wpc_carry comps)&&
 list_equalb Nat.eqb(wf_yields syntax)(map wpc_result comps)&&
 list_equalb runtime_type_eqb(wf_types syntax)(repeat warp_fold_f32(List.length comps))&&
 wrs_mul_indexb(ws_mul s)&&wrs_add_indexb(ws_base_add s)&&
 forallb(fun c=>wrs_add_indexb(wc_add c))(flat_map wpc_words comps)&&
 match kind with WrsMax=>true|WrsSum=>negb(floating_operation_hardware exponential)&&
  wrs_f32_typeb(floating_operation_result exponential)end&&
 readonly_prefix_checkb(wf_body syntax)&&
 forallb(fun c=>Nat.eqb(List.length(wpc_words c))packet&&wrp_chain_checkb(wpc_carry c)(wpc_result c)(wpc_words c))comps.
Theorem wrp_fold_checkb_sound:forall kind exponential maximum syntax s packet comps,
 wrp_fold_checkb kind exponential maximum syntax s packet comps=true->wrp_fold_facts kind exponential maximum syntax s packet comps.
Proof.
 intros kind exponential maximum syntax s packet comps Checked;unfold wrp_fold_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[Body Induction]Arguments]Yields]Types]Mul]Add]Adds]Kind]Readonly]Packets].
 constructor.
 - apply wf_instructions_eqb_spec;exact Body.
 - apply Nat.eqb_eq;exact Induction.
 - apply wf_nat_list_equalb;exact Arguments.
 - apply wf_nat_list_equalb;exact Yields.
 - apply(list_equalb_spec _ _ runtime_type_eqb_spec);exact Types.
 - apply wrs_mul_indexb_sound;exact Mul.
 - apply wrs_add_indexb_sound;exact Add.
 - apply Forall_forall;intros c Member;rewrite forallb_forall in Adds;apply wrs_add_indexb_sound,Adds,Member.
 - intros ->;apply Bool.andb_true_iff in Kind as[Software Result];split;
   [apply Bool.negb_true_iff;exact Software|apply wrs_f32_typeb_sound;exact Result].
 - exact Readonly.
 - apply Forall_forall;intros c Member;rewrite forallb_forall in Packets;specialize(Packets c Member).
   apply Bool.andb_true_iff in Packets as[Length Chain];split;[apply Nat.eqb_eq;exact Length|apply wrp_chain_checkb_sound;exact Chain].
Qed.

Definition wrp_propose_components kind packet(syntax:warp_fold_syntax):option(list wrp_component):=
 let lanes:=List.length(wf_arguments syntax)in
 match wrs_propose_components kind(lanes*packet)(skipn 2(wf_body syntax))with
 | Some words=>Some(map(fun lane=>{|wpc_carry:=nth lane(wf_arguments syntax)0;
   wpc_result:=nth lane(wf_yields syntax)0;wpc_words:=firstn packet(skipn(lane*packet)words)|})(seq 0 lanes))
 | None=>None end.
(** The plan. *)
Record wrp_plan:={
 wpp_levels:nat;wpp_packet:nat;wpp_first:warp_fold_syntax;wpp_max_nodes:list wr_max_node;wpp_max_root:nat;
 wpp_shared1:wrs_shared;wpp_comps1:list wrp_component;wpp_shared2:wrs_shared;wpp_comps2:list wrp_component;
 wpp_exponential:floating_operation;wpp_sum_nodes:list ordered_float_node;wpp_sum_root:nat;
 wpp_finish:list structured_instruction;wpp_head:wrs_head;wpp_rest:list structured_instruction}.
Definition wrs_propose_head(instructions:list structured_instruction):option wrs_head:=match instructions with
 | ScalarInstruction index add[base;column]::LoadInstruction value view _::FloatingInstruction difference _ _::
   FloatingInstruction numerator _ _::_=>
   Some{|wh_index:=index;wh_add:=add;wh_base:=base;wh_column:=column;wh_value:=value;wh_view:=view;
     wh_difference:=difference;wh_numerator:=numerator|}
 | _=>None end.
Definition wrs_default_max_node:={|wmn_greater:=0;wmn_unordered:=0;wmn_ordered:=0;wmn_result:=0;wmn_left:=0;wmn_right:=0|}.
Definition wrs_default_sum_node:={|ordered_node_result:=0;ordered_node_left:=0;ordered_node_right:=0|}.
Definition wrp_make_plan(main first:warp_fold_syntax)(mid:list structured_instruction):option wrp_plan:=
 let lanes:=List.length(wf_arguments main)in let levels:=Nat.log2 lanes in
 let packet:=(List.length(wf_body main)-2)/(wrs_kind_size WrsSum*lanes)in
 let tail:=wf_tail main in
 match wrs_propose_shared(wf_body first),wrp_propose_components WrsMax packet first,
  wrs_propose_shared(wf_body main),wrp_propose_components WrsSum packet main,
  wr_decode_max lanes mid,wf_decode_nodes(firstn(lanes-1)tail)with
 | Some shared1,Some comps1,Some shared2,Some comps2,Some max_nodes,Some sum_nodes=>
   let max_root:=if Nat.eqb lanes 1 then nth 0(wf_results first)0 else wmn_result(last max_nodes wrs_default_max_node)in
   let sum_root:=if Nat.eqb lanes 1 then nth 0(wf_results main)0 else ordered_node_result(last sum_nodes wrs_default_sum_node)in
   let after:=skipn(lanes-1)tail in
   let finish:=wr_take_finish(max_root::sum_root::runtime_prefix_result_ids(wf_root main))after in
   let element:=skipn(List.length finish)after in
   match wrs_propose_head element with
   | Some head=>Some{|wpp_levels:=levels;wpp_packet:=packet;wpp_first:=first;wpp_max_nodes:=max_nodes;wpp_max_root:=max_root;
     wpp_shared1:=shared1;wpp_comps1:=comps1;wpp_shared2:=shared2;wpp_comps2:=comps2;
     wpp_exponential:=wrs_propose_exponential(wf_body main);wpp_sum_nodes:=sum_nodes;wpp_sum_root:=sum_root;
     wpp_finish:=finish;wpp_head:=head;wpp_rest:=skipn 4 element|}
   | None=>None end
 | _,_,_,_,_,_=>None end.

Section SourceCheck.
Variable main:warp_fold_syntax.
Variable plan:wrp_plan.
Notation levels:=(wpp_levels plan).
Notation lanes:=(warp_row_width(wpp_levels plan)).
Notation first:=(wpp_first plan).
Notation mid:=(flat_map wr_max_code(wpp_max_nodes plan)).
Notation head:=(wpp_head plan).
Notation rest:=(wpp_rest plan).
Definition wrp_initialb syntax:=Nat.eqb(List.length(wf_initial syntax))lanes&&
 forallb(fun position=>Nat.eqb(nth position(wf_initial syntax)0)(nth 0(wf_initial syntax)0))(seq 0 lanes).
Lemma wrp_initialb_sound:forall syntax,wrp_initialb syntax=true->List.length(wf_initial syntax)=lanes /\
 forall position,position<lanes->nth position(wf_initial syntax)0=nth 0(wf_initial syntax)0.
Proof.
 intros syntax Checked;unfold wrp_initialb in Checked;apply Bool.andb_true_iff in Checked as[Length Same].
 split;[apply Nat.eqb_eq;exact Length|intros position Position].
 rewrite forallb_forall in Same;apply Nat.eqb_eq,Same,in_seq;lia.
Qed.
Definition wrp_source_checkb:=
 Nat.eqb(Nat.pow 2 levels)(List.length(wf_arguments main))&&
 wf_instructions_eqb(wf_column_prefix main)(wf_fold_instruction first::mid)&&
 Nat.eqb(wf_zero first)(wf_zero main)&&Nat.eqb(wf_one first)(wf_one main)&&
 wrp_fold_checkb WrsMax(wpp_exponential plan)0 first(wpp_shared1 plan)(wpp_packet plan)(wpp_comps1 plan)&&
 wrp_fold_checkb WrsSum(wpp_exponential plan)(wpp_max_root plan)main(wpp_shared2 plan)(wpp_packet plan)(wpp_comps2 plan)&&
 Nat.eqb(List.length(wpp_comps1 plan))lanes&&Nat.eqb(List.length(wpp_comps2 plan))lanes&&
 Nat.eqb(List.length(wf_results first))lanes&&
 wr_tree_rootb levels(wf_results first)(map wr_max_triple(wpp_max_nodes plan))(wpp_max_root plan)&&
 wrs_tail_checkb levels(wpp_exponential plan)(wpp_sum_nodes plan)(wpp_max_root plan)(wpp_sum_root plan)(wpp_finish plan)rest head
  (wf_value main)(runtime_prefix_result_ids(wf_root main))(wf_results first)(runtime_prefix_result_ids mid)(wf_results main)
  (wf_tail main)&&
 wrp_initialb first&&wrp_initialb main&&
 Nat.eqb(wf_index main)(wh_index head)&&Nat.eqb(wh_base head)(ws_base(wpp_shared1 plan))&&
 Nat.eqb(wh_column head)(wf_column main)&&Nat.eqb(wh_view head)(ws_view(wpp_shared1 plan))&&
 Nat.eqb(ws_view(wpp_shared2 plan))(ws_view(wpp_shared1 plan))&&Nat.eqb(ws_base(wpp_shared2 plan))(ws_base(wpp_shared1 plan))&&
 forallb(fun id=>negb(wf_inb id(wf_results first))&&negb(wf_inb id(runtime_prefix_result_ids mid))&&
  negb(wf_inb id(wf_results main))&&negb(wf_inb id(runtime_prefix_result_ids(wf_tail main))))(readonly_prefix_views rest).
Theorem wrp_source_checkb_sound:wrp_source_checkb=true->
 lanes=List.length(wf_arguments main) /\
 wrp_source_facts levels(wpp_packet plan)main first(wpp_max_nodes plan)(wpp_max_root plan)(wpp_shared1 plan)(wpp_shared2 plan)
  (wpp_comps1 plan)(wpp_comps2 plan)(wpp_exponential plan)(wpp_sum_nodes plan)(wpp_sum_root plan)(wpp_finish plan)rest head.
Proof.
 intros Checked;unfold wrp_source_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[[Width Prefix]Zero]One]Fold1]Fold2]Lanes1]Lanes2]Results1]MaxTree]Tail]Initial1]Initial2]Index]HeadBase]HeadColumn]HeadView]SharedView]SharedBase]Views].
 split;[apply Nat.eqb_eq;exact Width|].
 constructor.
 - apply wf_instructions_eqb_spec;exact Prefix.
 - apply Nat.eqb_eq;exact Zero.
 - apply Nat.eqb_eq;exact One.
 - apply wrp_fold_checkb_sound;exact Fold1.
 - apply wrp_fold_checkb_sound;exact Fold2.
 - apply Nat.eqb_eq;exact Lanes1.
 - apply Nat.eqb_eq;exact Lanes2.
 - apply Nat.eqb_eq;exact Results1.
 - exact MaxTree.
 - apply wrs_tail_checkb_sound;exact Tail.
 - apply wrp_initialb_sound;exact Initial1.
 - apply wrp_initialb_sound;exact Initial2.
 - apply Nat.eqb_eq;exact Index.
 - apply Nat.eqb_eq;exact HeadBase.
 - apply Nat.eqb_eq;exact HeadColumn.
 - apply Nat.eqb_eq;exact HeadView.
 - apply Nat.eqb_eq;exact SharedView.
 - apply Nat.eqb_eq;exact SharedBase.
 - intros id Member;rewrite forallb_forall in Views;specialize(Views id Member).
   repeat rewrite Bool.andb_true_iff in Views;destruct Views as[[[A B]C]D].
   repeat split;apply wf_inb_false,Bool.negb_true_iff;assumption.
Qed.
End SourceCheck.

Section KernelCheck.
Variable main:warp_fold_syntax.
Variable plan:wrp_plan.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count pitch:Z.
Notation levels:=(wpp_levels plan).
Notation lanes:=(warp_row_width(wpp_levels plan)).
Notation first:=(wpp_first plan).
Notation root:=(wf_root main).
Definition wrp_out_base_instructionb instruction:=match instruction with
 | ScalarInstruction result operation[row;cols]=>Nat.eqb result(ws_base(wpp_shared1 plan))&&Nat.eqb row(wf_row main)&&
   Nat.eqb cols(wf_columns main)&&wrs_mul_indexb operation
 | _=>false end.
Fixpoint wrp_columns_checkb(root:list structured_instruction)start(words:list wrs_component):=match words with
 | []=>true
 | c::rest=>subgroup_source_has_constant root(wc_column c)Index(Z.of_nat start)&&wrp_columns_checkb root(S start)rest end.
Lemma wrp_columns_checkb_sound:forall root words start bound,
 (start+List.length words<=bound)%nat->wrp_columns_checkb root start words=true->
 Forall2(fun c offset=>In(subgroup_source_constant(wc_column c)Index offset)root /\(0<=offset<Z.of_nat bound)%Z)
  words(map Z.of_nat(seq start(List.length words))).
Proof.
 intros root words;induction words as[|c rest IH];intros start bound Bound Checked;cbn in Checked|-*;[constructor|].
 apply Bool.andb_true_iff in Checked as[Head Tail];constructor.
 - split;[apply subgroup_source_has_constant_checked;exact Head|cbn in Bound;lia].
 - apply IH;[cbn in Bound;lia|exact Tail].
Qed.
Definition wrp_lane_columnsb comps:=forallb(fun lane=>
 let words:=wpc_words(nth lane comps wrp_default_component)in
 Nat.eqb(List.length words)(wpp_packet plan)&&wrp_columns_checkb root(lane*wpp_packet plan)words)(seq 0 lanes).
Lemma wrp_lane_columnsb_sound:forall comps,wrp_lane_columnsb comps=true->
 forall lane,(lane<lanes)%nat->Forall2(fun c offset=>
 In(subgroup_source_constant(wc_column c)Index offset)root /\(0<=offset<Z.of_nat(lanes*wpp_packet plan))%Z)
 (wpc_words(nth lane comps wrp_default_component))(wrp_word_columns(wpp_packet plan)lane).
Proof.
 intros comps Checked lane Lane;unfold wrp_lane_columnsb in Checked;rewrite forallb_forall in Checked.
 specialize(Checked lane ltac:(apply in_seq;lia));apply Bool.andb_true_iff in Checked as[Length Columns].
 apply Nat.eqb_eq in Length;unfold wrp_word_columns.
 replace(map Z.of_nat(seq(lane*wpp_packet plan)(wpp_packet plan)))with
  (map Z.of_nat(seq(lane*wpp_packet plan)(List.length(wpc_words(nth lane comps wrp_default_component)))))
  by(now rewrite Length).
 apply wrp_columns_checkb_sound;[nia|exact Columns].
Qed.
Definition wrp_kernel_checkb:=
 Nat.leb levels 5&&Nat.ltb 0(wpp_packet plan)&&Z.eqb pitch(Z.of_nat(lanes*wpp_packet plan))&&
 forallb wf_constantb root&&forallb wf_pureb(wf_row_prefix main)&&
 subgroup_source_has_constant root(wf_zero main)Index 0&&
 subgroup_source_has_constant root(wf_one main)Index 1&&
 subgroup_source_has_constant root(wf_columns main)Index columns&&Z.ltb 0 columns&&Z.ltb columns 2147483648&&
 Nat.eqb(Z.to_nat columns mod(lanes*wpp_packet plan))0&&
 subgroup_source_has_constant root(wf_count first)Index count&&
 subgroup_source_has_constant root(wf_count main)Index count&&Z.leb 0 count&&Z.ltb count 2147483648&&
 subgroup_source_has_constant root(ws_pitch(wpp_shared1 plan))Index pitch&&
 subgroup_source_has_constant root(ws_pitch(wpp_shared2 plan))Index pitch&&Z.leb 0 pitch&&Z.ltb pitch 2147483648&&
 Z.leb(count*pitch)columns&&
 wrp_lane_columnsb(wpp_comps1 plan)&&wrp_lane_columnsb(wpp_comps2 plan)&&
 wf_inb(nth 0(wf_initial first)0)(runtime_prefix_result_ids root)&&
 wf_inb(nth 0(wf_initial main)0)(runtime_prefix_result_ids root)&&
 existsb wrp_out_base_instructionb(wf_row_prefix main)&&
 subgroup_caller_fp32_viewb parameters(wf_view main)&&
 match nth_error parameters out_position with Some(id,_)=>Nat.eqb id(wf_view main)|None=>false end&&
 subgroup_caller_fp32_viewb parameters(ws_view(wpp_shared1 plan))&&
 subgroup_parameter_read_views_checkb parameters out_position
  (readonly_prefix_views(wrs_head_code(wpp_exponential plan)(wpp_max_root plan)(wpp_head plan)++wpp_rest plan)).
Theorem wrp_kernel_checkb_sound:wrp_kernel_checkb=true->
 wrp_kernel_facts levels(wpp_packet plan)main first(wpp_max_root plan)(wpp_shared1 plan)(wpp_shared2 plan)(wpp_comps1 plan)(wpp_comps2 plan)
  (wpp_exponential plan)(wpp_rest plan)(wpp_head plan)parameters out_position columns count pitch.
Proof.
 intros Checked;unfold wrp_kernel_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[[[[[[[[[[[Levels Packet]PitchShape]Root]Row]Zero]One]Columns]ColumnsLow]ColumnsHigh]Whole]Count1]Count2]CountLow]CountHigh]Pitch1]Pitch2]PitchLow]PitchHigh]Area]Lanes1]Lanes2]Seed1]Seed2]Base]View]Position]Input]Inputs].
 constructor.
 - apply Nat.leb_le;exact Levels.
 - apply Nat.ltb_lt;exact Packet.
 - apply Z.eqb_eq;exact PitchShape.
 - exact Root.
 - apply wf_pure_prefix;exact Row.
 - apply wf_pure_readonly;exact Row.
 - apply subgroup_source_has_constant_checked;exact Zero.
 - apply subgroup_source_has_constant_checked;exact One.
 - apply subgroup_source_has_constant_checked;exact Columns.
 - apply Z.ltb_lt in ColumnsLow,ColumnsHigh;lia.
 - apply Nat.eqb_eq;exact Whole.
 - apply subgroup_source_has_constant_checked;exact Count1.
 - apply subgroup_source_has_constant_checked;exact Count2.
 - apply Z.leb_le in CountLow;apply Z.ltb_lt in CountHigh;lia.
 - apply subgroup_source_has_constant_checked;exact Pitch1.
 - apply subgroup_source_has_constant_checked;exact Pitch2.
 - apply Z.leb_le in PitchLow,Area;apply Z.ltb_lt in PitchHigh;lia.
 - apply wrp_lane_columnsb_sound;exact Lanes1.
 - apply wrp_lane_columnsb_sound;exact Lanes2.
 - apply wf_inb_spec;exact Seed1.
 - apply wf_inb_spec;exact Seed2.
 - apply existsb_exists in Base as[instruction[Member Checked]].
   destruct instruction as[result operation[|row[|cols[|]]]| | | | | | | | | | |];cbn in Checked;try discriminate.
   repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[Result Same]Cols]Kind].
   apply Nat.eqb_eq in Result,Same,Cols;subst.
   exists operation;split;[exact Member|apply wrs_mul_indexb_sound;exact Kind].
 - exact View.
 - exact Position.
 - exact Input.
 - exact Inputs.
Qed.
End KernelCheck.
