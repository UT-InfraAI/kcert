(** Parsed LayerNorm proposal and executable source/kernel certificates. *)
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
 WarpRowSingleTail WarpRowSingleEvent WarpRowSingleKernel WarpRowSingleCheck WarpRowLayerNormWords WarpRowLayerNormFold WarpRowLayerNormCheck WarpRowLayerNormTail WarpRowLayerNormFinish WarpRowLayerNormEvent WarpRowLayerNormKernel.
Import ListNotations.
Open Scope nat_scope.

From Kcert.Spec.ir Require Import FloatingConversions FloatingCompute FloatingMode.
Open Scope nat_scope.

Record rlnp_plan:={
 rlnp_levels:nat;rlnp_first:warp_fold_syntax;rlnp_max_nodes:list ordered_float_node;
 rlnp_rawsum_root:nat;rlnp_width_id:nat;rlnp_width_word:Z;rlnp_max_root:nat;
 rlnp_shared1:wrs_shared;rlnp_comps1:list wrs_component;rlnp_shared2:wrs_shared;rlnp_comps2:list wrs_component;
 rlnp_sum_nodes:list ordered_float_node;rlnp_sum_root:nat;
 rlnp_finish:list structured_instruction;rlnp_head:wrs_head;rlnp_rest:list structured_instruction}.
Definition rlnp_propose_component kind(instructions:list structured_instruction):option wrs_component:=
 match kind,instructions with
 | RlnSum,ScalarInstruction index add[_;column]::LoadInstruction value _ _::FloatingInstruction result _[carry;_]::_=>
   Some{|wc_index:=index;wc_add:=add;wc_column:=column;wc_value:=value;wc_carry:=carry;
    wc_first:=0;wc_second:=0;wc_third:=0;wc_result:=result|}
 | RlnSquares,ScalarInstruction index add[_;column]::LoadInstruction value _ _::FloatingInstruction difference _ _::
   FloatingInstruction square _ _::FloatingInstruction result _[carry;_]::_=>
   Some{|wc_index:=index;wc_add:=add;wc_column:=column;wc_value:=value;wc_carry:=carry;
    wc_first:=difference;wc_second:=square;wc_third:=0;wc_result:=result|}
 | _,_=>None end.
Fixpoint rlnp_propose_components kind(fuel:nat)instructions:option(list wrs_component):=match fuel with
 | O=>Some[]
 | S rest=>match rlnp_propose_component kind instructions with
   | Some c=>match rlnp_propose_components kind rest(skipn(match kind with RlnSum=>3|RlnSquares=>5 end)instructions)with
     | Some cs=>Some(c::cs)|None=>None end
   | None=>None end end.
Definition rlnp_propose_head(instructions:list structured_instruction):option wrs_head:=match instructions with
 | ScalarInstruction index add[base;column]::LoadInstruction value view _::FloatingInstruction difference _ _::_=>
   Some{|wh_index:=index;wh_add:=add;wh_base:=base;wh_column:=column;wh_value:=value;wh_view:=view;
     wh_difference:=difference;wh_numerator:=difference|}
 | _=>None end.
Fixpoint rlnp_find_float(root:list structured_instruction)(id:nat):option Z:=match root with
 | []=>None
 | FloatingInstruction result(FloatConstant Binary32 word)[]::rest=>if Nat.eqb id result then Some word else rlnp_find_float rest id
 | _::rest=>rlnp_find_float rest id end.
Definition rlnp_floating_constantb root id word:=existsb(fun instruction=>wf_instructions_eqb[instruction]
 [FloatingInstruction id(FloatConstant Binary32 word)[]])root.
Lemma rlnp_floating_constantb_sound:forall root id word,rlnp_floating_constantb root id word=true->
 In(FloatingInstruction id(FloatConstant Binary32 word)[])root.
Proof.
 intros root id word Checked;apply existsb_exists in Checked as[instruction[Member Equal]].
 apply wrs_instructions_eqb_spec in Equal;injection Equal as ->;exact Member.
Qed.
Definition rlnp_make_plan(main first:warp_fold_syntax)(mid:list structured_instruction):option rlnp_plan:=
 let lanes:=List.length(wf_arguments main)in let levels:=Nat.log2 lanes in let tail:=wf_tail main in
 match wrs_propose_shared(wf_body first),rlnp_propose_components RlnSum lanes(skipn 2(wf_body first)),
  wrs_propose_shared(wf_body main),rlnp_propose_components RlnSquares lanes(skipn 2(wf_body main)),
  wf_decode_nodes(firstn(lanes-1)mid),wf_decode_nodes(firstn(lanes-1)tail),nth_error mid(lanes-1)with
 | Some shared1,Some comps1,Some shared2,Some comps2,Some sum_nodes,Some square_nodes,
   Some(FloatingInstruction mean(FloatBinary Binary32 NearestEven ComputeDivide)[rawsum;width_id])=>
   match rlnp_find_float(wf_root main)width_id with
   | Some width_word=>
     let square_root:=if Nat.eqb lanes 1 then nth 0(wf_results main)0 else ordered_node_result(last square_nodes wrs_default_sum_node)in
     let after:=skipn(lanes-1)tail in
     let finish:=wr_take_finish(mean::square_root::runtime_prefix_result_ids(wf_root main))after in
     let element:=skipn(List.length finish)after in
     match rlnp_propose_head element with
     | Some head=>Some{|rlnp_levels:=levels;rlnp_first:=first;rlnp_max_nodes:=sum_nodes;rlnp_rawsum_root:=rawsum;
       rlnp_width_id:=width_id;rlnp_width_word:=width_word;rlnp_max_root:=mean;
       rlnp_shared1:=shared1;rlnp_comps1:=comps1;rlnp_shared2:=shared2;rlnp_comps2:=comps2;
       rlnp_sum_nodes:=square_nodes;rlnp_sum_root:=square_root;rlnp_finish:=finish;rlnp_head:=head;rlnp_rest:=skipn 3 element|}
     | None=>None end
   | None=>None end
 | _,_,_,_,_,_,_=>None end.

Section SourceCheck.
Variable main:warp_fold_syntax.
Variable plan:rlnp_plan.
Notation levels:=(rlnp_levels plan).
Notation lanes:=(warp_row_width(rlnp_levels plan)).
Notation first:=(rlnp_first plan).
Notation mid:=(rln_mean_code(rlnp_max_nodes plan)(rlnp_rawsum_root plan)(rlnp_max_root plan)(rlnp_width_id plan)).
Notation head:=(rlnp_head plan).
Notation rest:=(rlnp_rest plan).
Definition rlnp_initialb syntax:=Nat.eqb(List.length(wf_initial syntax))lanes&&
 forallb(fun position=>Nat.eqb(nth position(wf_initial syntax)0)(nth 0(wf_initial syntax)0))(seq 0 lanes).
Lemma rlnp_initialb_sound:forall syntax,rlnp_initialb syntax=true->List.length(wf_initial syntax)=lanes /\
 forall position,position<lanes->nth position(wf_initial syntax)0=nth 0(wf_initial syntax)0.
Proof.
 intros syntax Checked;unfold rlnp_initialb in Checked;apply Bool.andb_true_iff in Checked as[Length Same].
 split;[apply Nat.eqb_eq;exact Length|intros position Position].
 rewrite forallb_forall in Same;apply Nat.eqb_eq,Same,in_seq;lia.
Qed.
Definition rlnp_source_checkb:=
 Nat.eqb(Nat.pow 2 levels)(List.length(wf_arguments main))&&
 wf_instructions_eqb(wf_column_prefix main)(wf_fold_instruction first::mid)&&
 Nat.eqb(wf_zero first)(wf_zero main)&&Nat.eqb(wf_one first)(wf_one main)&&
 rlnf_fold_checkb RlnSum wr_multiply_operation 0 first(rlnp_shared1 plan)(rlnp_comps1 plan)&&
 rlnf_fold_checkb RlnSquares wr_multiply_operation(rlnp_max_root plan)main(rlnp_shared2 plan)(rlnp_comps2 plan)&&
 Nat.eqb(List.length(rlnp_comps1 plan))lanes&&Nat.eqb(List.length(rlnp_comps2 plan))lanes&&
 Nat.eqb(List.length(wf_results first))lanes&&
 wr_tree_rootb levels(wf_results first)(rlnp_max_nodes plan)(rlnp_rawsum_root plan)&&
 rlntc_tail_checkb levels(rlnp_sum_nodes plan)(rlnp_max_root plan)(rlnp_sum_root plan)(rlnp_finish plan)rest head
  (wf_value main)(runtime_prefix_result_ids(wf_root main))(wf_results first)(runtime_prefix_result_ids mid)(wf_results main)
  (wf_tail main)&&
 rlnp_initialb first&&rlnp_initialb main&&
 Nat.eqb(wf_index main)(wh_index head)&&Nat.eqb(wh_base head)(ws_base(rlnp_shared1 plan))&&
 Nat.eqb(wh_column head)(wf_column main)&&Nat.eqb(wh_view head)(ws_view(rlnp_shared1 plan))&&
 Nat.eqb(ws_view(rlnp_shared2 plan))(ws_view(rlnp_shared1 plan))&&Nat.eqb(ws_base(rlnp_shared2 plan))(ws_base(rlnp_shared1 plan))&&
 forallb(fun id=>negb(wf_inb id(wf_results first))&&negb(wf_inb id(runtime_prefix_result_ids mid))&&
  negb(wf_inb id(wf_results main))&&negb(wf_inb id(runtime_prefix_result_ids(wf_tail main))))(readonly_prefix_views rest).
Theorem rlnp_source_checkb_sound:rlnp_source_checkb=true->
 lanes=List.length(wf_arguments main) /\
 rlns_source_facts levels main first(rlnp_max_nodes plan)(rlnp_rawsum_root plan)(rlnp_width_id plan)(rlnp_max_root plan)(rlnp_shared1 plan)(rlnp_shared2 plan)
  (rlnp_comps1 plan)(rlnp_comps2 plan)(rlnp_sum_nodes plan)(rlnp_sum_root plan)(rlnp_finish plan)rest head.
Proof.
 intros Checked;unfold rlnp_source_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[[Width Prefix]Zero]One]Fold1]Fold2]Lanes1]Lanes2]Results1]MaxTree]Tail]Initial1]Initial2]Index]HeadBase]HeadColumn]HeadView]SharedView]SharedBase]Views].
 split;[apply Nat.eqb_eq;exact Width|].
 constructor.
 - apply wrs_instructions_eqb_spec;exact Prefix.
 - apply Nat.eqb_eq;exact Zero.
 - apply Nat.eqb_eq;exact One.
 - apply rlnf_fold_checkb_sound;exact Fold1.
 - apply rlnf_fold_checkb_sound;exact Fold2.
 - apply Nat.eqb_eq;exact Lanes1.
 - apply Nat.eqb_eq;exact Lanes2.
 - apply Nat.eqb_eq;exact Results1.
 - exact MaxTree.
 - apply rlntc_tail_checkb_sound;exact Tail.
 - apply rlnp_initialb_sound;exact Initial1.
 - apply rlnp_initialb_sound;exact Initial2.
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
Variable plan:rlnp_plan.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count pitch:Z.
Notation levels:=(rlnp_levels plan).
Notation lanes:=(warp_row_width(rlnp_levels plan)).
Notation first:=(rlnp_first plan).
Notation root:=(wf_root main).
Definition rlnp_out_base_instructionb instruction:=match instruction with
 | ScalarInstruction result operation[row;cols]=>Nat.eqb result(ws_base(rlnp_shared1 plan))&&Nat.eqb row(wf_row main)&&
   Nat.eqb cols(wf_columns main)&&wrs_mul_indexb operation
 | _=>false end.
Definition rlnp_lane_columnsb comps:=forallb(fun lane=>
 subgroup_source_has_constant root(wc_column(nth lane comps wrs_default_component))Index(Z.of_nat lane))(seq 0 lanes).
Definition rlnp_kernel_core_checkb:=
 Nat.leb levels 5&&
 forallb wf_constantb root&&forallb wf_pureb(wf_row_prefix main)&&
 subgroup_source_has_constant root(wf_zero main)Index 0&&
 subgroup_source_has_constant root(wf_one main)Index 1&&
 subgroup_source_has_constant root(wf_columns main)Index columns&&Z.ltb 0 columns&&Z.ltb columns 2147483648&&
 Nat.eqb(Z.to_nat columns mod lanes)0&&
 subgroup_source_has_constant root(wf_count first)Index count&&
 subgroup_source_has_constant root(wf_count main)Index count&&Z.leb 0 count&&Z.ltb count 2147483648&&
 subgroup_source_has_constant root(ws_pitch(rlnp_shared1 plan))Index pitch&&
 subgroup_source_has_constant root(ws_pitch(rlnp_shared2 plan))Index pitch&&Z.leb 0 pitch&&Z.ltb pitch 2147483648&&
 Z.leb(count*pitch)columns&&
 rlnp_lane_columnsb(rlnp_comps1 plan)&&rlnp_lane_columnsb(rlnp_comps2 plan)&&
 rlnp_floating_constantb root(rlnp_width_id plan)(rlnp_width_word plan)&&
 wf_inb(nth 0(wf_initial first)0)(runtime_prefix_result_ids root)&&
 wf_inb(nth 0(wf_initial main)0)(runtime_prefix_result_ids root)&&
 existsb rlnp_out_base_instructionb(wf_row_prefix main)&&
 subgroup_caller_fp32_viewb parameters(wf_view main)&&
 match nth_error parameters out_position with Some(id,_)=>Nat.eqb id(wf_view main)|None=>false end&&
 subgroup_caller_fp32_viewb parameters(ws_view(rlnp_shared1 plan))&&
 subgroup_parameter_read_views_checkb parameters out_position
  (readonly_prefix_views(rlnt_head_code(rlnp_max_root plan)(rlnp_head plan)++rlnp_rest plan)).
Theorem rlnp_kernel_core_checkb_sound:rlnp_kernel_core_checkb=true->
 rlnk_kernel_facts levels main first(rlnp_width_id plan)(rlnp_width_word plan)(rlnp_max_root plan)(rlnp_shared1 plan)(rlnp_shared2 plan)(rlnp_comps1 plan)(rlnp_comps2 plan)
  (rlnp_rest plan)(rlnp_head plan)parameters out_position columns count pitch.
Proof.
 intros Checked;unfold rlnp_kernel_core_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[[[[[[[[[[Levels Root]Row]Zero]One]Columns]ColumnsLow]ColumnsHigh]Whole]Count1]Count2]CountLow]CountHigh]Pitch1]Pitch2]PitchLow]PitchHigh]Area]Lanes1]Lanes2]WidthWord]Seed1]Seed2]Base]View]Position]Input]Inputs].
 constructor.
 - apply Nat.leb_le;exact Levels.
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
 - intros lane Lane;unfold rlnp_lane_columnsb in Lanes1;rewrite forallb_forall in Lanes1.
   apply subgroup_source_has_constant_checked,Lanes1,in_seq;lia.
 - intros lane Lane;unfold rlnp_lane_columnsb in Lanes2;rewrite forallb_forall in Lanes2.
   apply subgroup_source_has_constant_checked,Lanes2,in_seq;lia.
 - apply rlnp_floating_constantb_sound;exact WidthWord.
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

Definition rlnp_kernel_checkb main plan parameters out_position columns count pitch:=
 rlnp_kernel_core_checkb main plan parameters out_position columns count pitch&&
 Z.eqb(rlnp_width_word plan)(floating_compute_from_integer Binary32 NearestEven columns)&&
 rlnp_floating_constantb(wf_root main)(nth 0(wf_initial(rlnp_first plan))0)0&&
 rlnp_floating_constantb(wf_root main)(nth 0(wf_initial main)0)0&&
 Z.eqb pitch(Z.of_nat(warp_row_width(rlnp_levels plan)))&&Z.eqb(count*pitch)columns&&Z.leb 1 count&&Z.leb count 64.
Theorem rlnp_kernel_checkb_sound:forall main plan parameters out_position columns count pitch,
 rlnp_kernel_checkb main plan parameters out_position columns count pitch=true->
 rlnk_kernel_facts(rlnp_levels plan)main(rlnp_first plan)(rlnp_width_id plan)(rlnp_width_word plan)(rlnp_max_root plan)
  (rlnp_shared1 plan)(rlnp_shared2 plan)(rlnp_comps1 plan)(rlnp_comps2 plan)(rlnp_rest plan)(rlnp_head plan)
  parameters out_position columns count pitch.
Proof.
 intros main plan parameters out_position columns count pitch Checked;unfold rlnp_kernel_checkb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[Core _]_ ]_]_]_]_]_];apply rlnp_kernel_core_checkb_sound;exact Core.
Qed.
