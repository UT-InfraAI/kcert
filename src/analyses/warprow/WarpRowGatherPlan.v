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

From Kcert.Analyses.warprow Require Import WarpRowSingleCheck WarpRowPacketWord WarpRowPacketFold WarpRowPacketEvent WarpRowPacketKernel WarpRowPacketCheck WarpRowLayerNormGatherElement WarpRowLayerNormGatherFinish WarpRowLayerNormGatherCheck WarpRowLayerNormGatherPlan WarpRowGatherFold WarpRowGatherEvent WarpRowGatherKernel.
From Kcert.Analyses.integer Require Import SubgroupSourceKernel.
Open Scope nat_scope.

Definition wrg_fold_checkb kind exponential maximum element syntax s codes packet comps:=
 wf_instructions_eqb(wf_body syntax)(wrg_body_code kind exponential maximum s codes comps)&&
 Nat.eqb(ws_induction s)(wf_induction syntax)&&
 list_equalb Nat.eqb(wf_arguments syntax)(map wpc_carry comps)&&
 list_equalb Nat.eqb(wf_yields syntax)(map wpc_result comps)&&
 list_equalb runtime_type_eqb(wf_types syntax)(repeat warp_fold_f32(List.length comps))&&
 wrs_mul_indexb(ws_mul s)&&wrs_add_indexb(ws_base_add s)&&
 forallb(fun c=>wrs_add_indexb(wc_add c))(flat_map wpc_words comps)&&
 match kind with WrsMax=>true|WrsSum=>negb(floating_operation_hardware exponential)&&
  wrs_f32_typeb(floating_operation_result exponential)end&&
 readonly_prefix_checkb(wf_body syntax)&&rlge_views_withinb element(wf_body syntax)&&
 forallb(fun c=>rlge_copyb element(wrg_code codes c)(wc_index c)(wc_value c))(flat_map wpc_words comps)&&
 forallb(fun c=>Nat.eqb(List.length(wpc_words c))packet&&wrp_chain_checkb(wpc_carry c)(wpc_result c)(wpc_words c))comps.
Theorem wrg_fold_checkb_sound:forall kind exponential maximum element syntax s codes packet comps,
 wrg_fold_checkb kind exponential maximum element syntax s codes packet comps=true->wrg_fold_facts kind exponential maximum element syntax s codes packet comps.
Proof.
 intros kind exponential maximum element syntax s codes packet comps Checked;unfold wrg_fold_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[Body Induction]Arguments]Yields]Types]Mul]Add]Adds]Kind]Readonly]Views]Copies]Packets].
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
 - exact Views.
 - apply Forall_forall;intros c Inside;rewrite forallb_forall in Copies;apply Copies,Inside.
 - apply Forall_forall;intros c Member;rewrite forallb_forall in Packets;specialize(Packets c Member).
   apply Bool.andb_true_iff in Packets as[Length Chain];split;[apply Nat.eqb_eq;exact Length|apply wrp_chain_checkb_sound;exact Chain].
Qed.


(** The head supplies the canonical gather length. Parse each ordered word
    and its candidate element code, then check every decoded instruction. *)
Definition wrg_parse_word kind size(instructions:list structured_instruction):option(wrs_component*list structured_instruction):=
 match instructions with
 | ScalarInstruction index add[_;column]::rest=>
  let code:=firstn size rest in match kind,skipn size rest with
  | WrsMax,FloatingInstruction first _[value;carry]::FloatingInstruction second _ _::
    FloatingInstruction third _ _::FloatingInstruction result _ _::_=>
    Some({|wc_index:=index;wc_add:=add;wc_column:=column;wc_value:=value;wc_carry:=carry;
      wc_first:=first;wc_second:=second;wc_third:=third;wc_result:=result|},code)
  | WrsSum,FloatingInstruction first _[value;_]::FloatingInstruction second _ _::
    FloatingInstruction result _[carry;_]::_=>
    Some({|wc_index:=index;wc_add:=add;wc_column:=column;wc_value:=value;wc_carry:=carry;
      wc_first:=first;wc_second:=second;wc_third:=0;wc_result:=result|},code)
  | _,_=>None end
 | _=>None end.
Fixpoint wrg_parse_words kind size count instructions:option(list(wrs_component*list structured_instruction)):=
 match count with
 | O=>Some[]
 | S n=>match wrg_parse_word kind size instructions,
   wrg_parse_words kind size n(skipn(size+wrs_kind_size kind-1)instructions)with
   | Some word,Some rest=>Some(word::rest)|_,_=>None end end.
Definition wrg_propose_components kind size lanes packet syntax:option(list wrp_component*wrg_codes):=
 match wrg_parse_words kind size(lanes*packet)(skipn 2(wf_body syntax))with
 | Some words=>let components:=map fst words in
   Some(map(fun lane=>{|wpc_carry:=nth lane(wf_arguments syntax)0;
    wpc_result:=nth lane(wf_yields syntax)0;wpc_words:=firstn packet(skipn(lane*packet)components)|})(seq 0 lanes),
    map(fun entry=>(wc_index(fst entry),snd entry))words)
 | None=>None end.
Record wrg_plan:={
 wrgp_levels:nat;wrgp_packet:nat;wrgp_first:warp_fold_syntax;wrgp_max_nodes:list wr_max_node;wrgp_max_root:nat;
 wrgp_codes1:wrg_codes;wrgp_codes2:wrg_codes;wrgp_shared1:wrs_shared;wrgp_comps1:list wrp_component;wrgp_shared2:wrs_shared;wrgp_comps2:list wrp_component;
 wrgp_exponential:floating_operation;wrgp_sum_nodes:list ordered_float_node;wrgp_sum_root:nat;
 wrgp_finish:list structured_instruction;wrgp_head:rlgt_head;wrgp_rest:list structured_instruction}.

Definition wrg_make_plan(main first:warp_fold_syntax)(mid:list structured_instruction):option wrg_plan:=
 let lanes:=List.length(wf_arguments main)in let levels:=Nat.log2 lanes in let tail:=wf_tail main in
 match wr_decode_max lanes mid,wf_decode_nodes(firstn(lanes-1)tail)with
 | Some max_nodes,Some sum_nodes=>
   let max_root:=if Nat.eqb lanes 1 then nth 0(wf_results first)0 else wmn_result(last max_nodes wrs_default_max_node)in
   let sum_root:=if Nat.eqb lanes 1 then nth 0(wf_results main)0 else ordered_node_result(last sum_nodes wrs_default_sum_node)in
   let after:=skipn(lanes-1)tail in
   let finish:=wr_take_finish(max_root::sum_root::runtime_prefix_result_ids(wf_root main))after in
   match rlgp_propose_head max_root(skipn(List.length finish)after)with
   | Some(head,rest)=>let size:=List.length(gh_code head)in
     let packet:=(List.length(wf_body main)-2)/((4+size)*lanes)in
     match rlgp_propose_shared(wf_body first),rlgp_propose_shared(wf_body main),
      wrg_propose_components WrsMax size lanes packet first,wrg_propose_components WrsSum size lanes packet main,
      nth_error(wf_body main)(4+size)with
     | Some shared1,Some shared2,Some(comps1,codes1),Some(comps2,codes2),Some(FloatingInstruction _ exponential _)=>
       Some{|wrgp_levels:=levels;wrgp_packet:=packet;wrgp_first:=first;wrgp_max_nodes:=max_nodes;wrgp_max_root:=max_root;
         wrgp_shared1:=shared1;wrgp_shared2:=shared2;wrgp_comps1:=comps1;wrgp_comps2:=comps2;
         wrgp_codes1:=codes1;wrgp_codes2:=codes2;wrgp_exponential:=exponential;wrgp_sum_nodes:=sum_nodes;wrgp_sum_root:=sum_root;
         wrgp_finish:=finish;wrgp_head:=head;wrgp_rest:=rest|}
     | _,_,_,_,_=>None end
   | None=>None end
 | _,_=>None end.
Section SourceCheck.
Variable main:warp_fold_syntax.
Variable plan:wrg_plan.
Notation levels:=(wrgp_levels plan).
Notation lanes:=(warp_row_width(wrgp_levels plan)).
Notation first:=(wrgp_first plan).
Notation mid:=(flat_map wr_max_code(wrgp_max_nodes plan)).
Notation head:=(wrgp_head plan).
Notation rest:=(wrgp_rest plan).
Notation element:=(rlgt_element(wrgp_head plan)).
Definition wrgp_source_checkb:=
 Nat.eqb(Nat.pow 2 levels)(List.length(wf_arguments main))&&
 wf_instructions_eqb(wf_column_prefix main)(wf_fold_instruction first::mid)&&
 Nat.eqb(wf_zero first)(wf_zero main)&&Nat.eqb(wf_one first)(wf_one main)&&
 wrg_fold_checkb WrsMax(wrgp_exponential plan)0 element first(wrgp_shared1 plan)(wrgp_codes1 plan)(wrgp_packet plan)(wrgp_comps1 plan)&&
 wrg_fold_checkb WrsSum(wrgp_exponential plan)(wrgp_max_root plan)element main(wrgp_shared2 plan)(wrgp_codes2 plan)(wrgp_packet plan)(wrgp_comps2 plan)&&
 Nat.eqb(List.length(wrgp_comps1 plan))lanes&&Nat.eqb(List.length(wrgp_comps2 plan))lanes&&
 Nat.eqb(List.length(wf_results first))lanes&&
 wr_tree_rootb levels(wf_results first)(map wr_max_triple(wrgp_max_nodes plan))(wrgp_max_root plan)&&
 rlgtc_tail_checkb levels(wrgp_sum_nodes plan)(wrgp_max_root plan)(wrgp_sum_root plan)(wrgp_finish plan)rest head
  (wf_value main)(runtime_prefix_result_ids(wf_root main))(wf_results first)(runtime_prefix_result_ids mid)(wf_results main)
  (wf_tail main)&&
 rlgp_initialb lanes first&&rlgp_initialb lanes main&&
 Nat.eqb(wf_index main)(gh_index head)&&Nat.eqb(gh_base head)(ws_base(wrgp_shared1 plan))&&
 Nat.eqb(gh_column head)(wf_column main)&&Nat.eqb(ws_base(wrgp_shared2 plan))(ws_base(wrgp_shared1 plan))&&
 forallb(fun id=>negb(wf_inb id(wf_results first))&&negb(wf_inb id(runtime_prefix_result_ids mid))&&
  negb(wf_inb id(wf_results main))&&negb(wf_inb id(runtime_prefix_result_ids(wf_tail main))))(readonly_prefix_views rest).
Theorem wrgp_source_checkb_sound:wrgp_source_checkb=true->
 lanes=List.length(wf_arguments main) /\
 wrg_source_facts levels(wrgp_packet plan)main first(wrgp_max_nodes plan)(wrgp_exponential plan)(wrgp_max_root plan)
  (wrgp_shared1 plan)(wrgp_shared2 plan)(wrgp_codes1 plan)(wrgp_codes2 plan)(wrgp_comps1 plan)(wrgp_comps2 plan)(wrgp_sum_nodes plan)(wrgp_sum_root plan)
  (wrgp_finish plan)rest head.
Proof.
 intros Checked;unfold wrgp_source_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[Width Prefix]Zero]One]Fold1]Fold2]Lanes1]Lanes2]Results1]MaxTree]Tail]Initial1]Initial2]Index]HeadBase]HeadColumn]SharedBase]Views].
 split;[apply Nat.eqb_eq;exact Width|].
 constructor.
 - apply wrs_instructions_eqb_spec;exact Prefix.
 - apply Nat.eqb_eq;exact Zero.
 - apply Nat.eqb_eq;exact One.
 - apply wrg_fold_checkb_sound;exact Fold1.
 - apply wrg_fold_checkb_sound;exact Fold2.
 - apply Nat.eqb_eq;exact Lanes1.
 - apply Nat.eqb_eq;exact Lanes2.
 - apply Nat.eqb_eq;exact Results1.
 - exact MaxTree.
 - apply rlgtc_tail_checkb_sound;exact Tail.
 - apply rlgp_initialb_sound;exact Initial1.
 - apply rlgp_initialb_sound;exact Initial2.
 - apply Nat.eqb_eq;exact Index.
 - apply Nat.eqb_eq;exact HeadBase.
 - apply Nat.eqb_eq;exact HeadColumn.
 - apply Nat.eqb_eq;exact SharedBase.
 - intros id Member;rewrite forallb_forall in Views;specialize(Views id Member).
   repeat rewrite Bool.andb_true_iff in Views;destruct Views as[[[A B]C]D].
   repeat split;apply wf_inb_false,Bool.negb_true_iff;assumption.
Qed.
End SourceCheck.

Section KernelCheck.
Variable main:warp_fold_syntax.
Variable plan:wrg_plan.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count pitch:Z.
Notation levels:=(wrgp_levels plan).
Notation lanes:=(warp_row_width(wrgp_levels plan)).
Notation first:=(wrgp_first plan).
Notation root:=(wf_root main).
Definition wrgp_out_base_instructionb instruction:=match instruction with
 | ScalarInstruction result operation[row;cols]=>Nat.eqb result(ws_base(wrgp_shared1 plan))&&Nat.eqb row(wf_row main)&&
   Nat.eqb cols(wf_columns main)&&wrs_mul_indexb operation
 | _=>false end.
Definition wrgp_lane_columnsb comps:=forallb(fun lane=>
 let words:=wpc_words(nth lane comps wrp_default_component)in
 Nat.eqb(List.length words)(wrgp_packet plan)&&wrp_columns_checkb root(lane*wrgp_packet plan)words)(seq 0 lanes).
Lemma wrgp_lane_columnsb_sound:forall comps,wrgp_lane_columnsb comps=true->
 forall lane,(lane<lanes)%nat->Forall2(fun c offset=>
 In(subgroup_source_constant(wc_column c)Index offset)root /\(0<=offset<Z.of_nat(lanes*wrgp_packet plan))%Z)
 (wpc_words(nth lane comps wrp_default_component))(wrp_word_columns(wrgp_packet plan)lane).
Proof.
 intros comps Checked lane Lane;unfold wrgp_lane_columnsb in Checked;rewrite forallb_forall in Checked.
 specialize(Checked lane ltac:(apply in_seq;lia));apply Bool.andb_true_iff in Checked as[Length Columns].
 apply Nat.eqb_eq in Length;unfold wrp_word_columns.
 replace(map Z.of_nat(seq(lane*wrgp_packet plan)(wrgp_packet plan)))with
  (map Z.of_nat(seq(lane*wrgp_packet plan)(List.length(wpc_words(nth lane comps wrp_default_component)))))
  by(now rewrite Length).
 apply wrp_columns_checkb_sound;[nia|exact Columns].
Qed.
Definition wrgp_kernel_checkb:=
 Nat.leb levels 5&&Nat.ltb 0(wrgp_packet plan)&&Z.eqb pitch(Z.of_nat(lanes*wrgp_packet plan))&&
 forallb wf_constantb root&&forallb wf_pureb(wf_row_prefix main)&&
 subgroup_source_has_constant root(wf_zero main)Index 0&&
 subgroup_source_has_constant root(wf_one main)Index 1&&
 subgroup_source_has_constant root(wf_columns main)Index columns&&Z.ltb 0 columns&&Z.ltb columns 2147483648&&
 Nat.eqb(Z.to_nat columns mod(lanes*wrgp_packet plan))0&&
 subgroup_source_has_constant root(wf_count first)Index count&&
 subgroup_source_has_constant root(wf_count main)Index count&&Z.leb 0 count&&Z.ltb count 2147483648&&
 subgroup_source_has_constant root(ws_pitch(wrgp_shared1 plan))Index pitch&&
 subgroup_source_has_constant root(ws_pitch(wrgp_shared2 plan))Index pitch&&Z.leb 0 pitch&&Z.ltb pitch 2147483648&&
 Z.leb(count*pitch)columns&&
 wrgp_lane_columnsb(wrgp_comps1 plan)&&wrgp_lane_columnsb(wrgp_comps2 plan)&&
 wf_inb(nth 0(wf_initial first)0)(runtime_prefix_result_ids root)&&
 wf_inb(nth 0(wf_initial main)0)(runtime_prefix_result_ids root)&&
 existsb wrgp_out_base_instructionb(wf_row_prefix main)&&
 subgroup_caller_fp32_viewb parameters(wf_view main)&&
 match nth_error parameters out_position with Some(id,_)=>Nat.eqb id(wf_view main)|None=>false end&&
 forallb(fun id=>wf_inb id(runtime_prefix_result_ids root)||wf_inb id(map fst parameters))(rlge_free(rlgt_element(wrgp_head plan)))&&
 subgroup_parameter_read_views_checkb parameters out_position
  (readonly_prefix_views(rlgt_head_code(wrgp_max_root plan)(wrgp_head plan)++wrgp_rest plan)).
Theorem wrgp_kernel_checkb_sound:wrgp_kernel_checkb=true->
 wrgk_kernel_facts levels(wrgp_packet plan)main first(wrgp_max_root plan)(wrgp_shared1 plan)(wrgp_shared2 plan)(wrgp_comps1 plan)(wrgp_comps2 plan)
 (wrgp_rest plan)(wrgp_head plan)parameters out_position columns count pitch.
Proof.
 intros Checked;unfold wrgp_kernel_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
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
 - apply wrgp_lane_columnsb_sound;exact Lanes1.
 - apply wrgp_lane_columnsb_sound;exact Lanes2.
 - apply wf_inb_spec;exact Seed1.
 - apply wf_inb_spec;exact Seed2.
 - apply existsb_exists in Base as[instruction[Member Checked]].
   destruct instruction as[result operation[|row[|cols[|]]]| | | | | | | | | | |];cbn in Checked;try discriminate.
   repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[Result Same]Cols]Kind].
   apply Nat.eqb_eq in Result,Same,Cols;subst.
   exists operation;split;[exact Member|apply wrs_mul_indexb_sound;exact Kind].
 - exact View.
 - exact Position.
 - intros id Member;rewrite forallb_forall in Input;specialize(Input id Member).
   apply Bool.orb_true_iff in Input as[InRoot|Param];[left|right];apply wf_inb_spec;assumption.
 - exact Inputs.
Qed.
End KernelCheck.
