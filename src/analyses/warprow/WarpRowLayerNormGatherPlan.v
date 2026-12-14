(** Parsed gathered LayerNorm proposal and executable source/kernel
    certificates. The proposal only reads positions; every fact the
    refinement uses is rechecked by [rlgp_source_checkb] and
    [rlgp_kernel_checkb] over the actual decoded body. *)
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
 WarpRowSingleTail WarpRowSingleCheck WarpRowLayerNormWords WarpRowLayerNormFold WarpRowLayerNormCheck WarpRowLayerNormTail
 WarpRowLayerNormFinish WarpRowLayerNormPlan WarpRowLayerNormGatherElement WarpRowLayerNormGatherFold WarpRowLayerNormGatherFinish
 WarpRowLayerNormGatherCheck WarpRowLayerNormGatherEvent WarpRowLayerNormGatherKernel.
Import ListNotations.
Open Scope nat_scope.

Record rlgp_plan:={
 rlgp_levels:nat;rlgp_first:warp_fold_syntax;rlgp_max_nodes:list ordered_float_node;
 rlgp_rawsum_root:nat;rlgp_width_id:nat;rlgp_width_word:Z;rlgp_max_root:nat;
 rlgp_shared1:wrs_shared;rlgp_comps1:list rlgf_component;rlgp_shared2:wrs_shared;rlgp_comps2:list rlgf_component;
 rlgp_sum_nodes:list ordered_float_node;rlgp_sum_root:nat;
 rlgp_finish:list structured_instruction;rlgp_head:rlgt_head;rlgp_rest:list structured_instruction}.
Definition rlgp_element plan:=rlgt_element(rlgp_head plan).

(** Proposals. The head is the flat index, the element code up to the first
    subtraction of the mean, and that subtraction. *)
Fixpoint rlgp_split_head(mean:nat)(acc instructions:list structured_instruction):
 option(list structured_instruction*nat*nat*list structured_instruction):=
 match instructions with
 | []=>None
 | instruction::rest=>match instruction with
   | FloatingInstruction difference _[value;operand]=>if Nat.eqb operand mean then Some(rev acc,value,difference,rest)
     else rlgp_split_head mean(instruction::acc)rest
   | _=>rlgp_split_head mean(instruction::acc)rest end end.
Definition rlgp_propose_head(mean:nat)(instructions:list structured_instruction):option(rlgt_head*list structured_instruction):=
 match instructions with
 | ScalarInstruction index add[base;column]::rest=>match rlgp_split_head mean[]rest with
   | Some(code,value,difference,after)=>Some({|gh_index:=index;gh_add:=add;gh_base:=base;gh_column:=column;gh_code:=code;
      gh_value:=value;gh_difference:=difference|},after)
   | None=>None end
 | _=>None end.
Definition rlgp_propose_component kind(size:nat)(instructions:list structured_instruction):option rlgf_component:=
 match instructions with
 | ScalarInstruction index add[_;column]::rest=>let code:=firstn size rest in
   match kind,skipn size rest with
   | RlnSum,FloatingInstruction result _[carry;value]::_=>
     Some{|gfc_index:=index;gfc_add:=add;gfc_column:=column;gfc_code:=code;gfc_value:=value;gfc_carry:=carry;
      gfc_first:=0;gfc_second:=0;gfc_result:=result|}
   | RlnSquares,FloatingInstruction first _[value;_]::FloatingInstruction second _ _::FloatingInstruction result _[carry;_]::_=>
     Some{|gfc_index:=index;gfc_add:=add;gfc_column:=column;gfc_code:=code;gfc_value:=value;gfc_carry:=carry;
      gfc_first:=first;gfc_second:=second;gfc_result:=result|}
   | _,_=>None end
 | _=>None end.
Fixpoint rlgp_propose_components kind size(fuel:nat)instructions:option(list rlgf_component):=match fuel with
 | O=>Some[]
 | S rest=>match rlgp_propose_component kind size instructions with
   | Some c=>match rlgp_propose_components kind size rest
      (skipn(S size+match kind with RlnSum=>1|RlnSquares=>3 end)instructions)with
     | Some cs=>Some(c::cs)|None=>None end
   | None=>None end end.
Definition rlgp_propose_shared(body:list structured_instruction):option wrs_shared:=match body with
 | ScalarInstruction offset mul[induction;pitch]::ScalarInstruction step_base add[base;_]::_=>
   Some{|ws_offset:=offset;ws_mul:=mul;ws_induction:=induction;ws_pitch:=pitch;ws_step_base:=step_base;
     ws_base_add:=add;ws_base:=base;ws_view:=0|}
 | _=>None end.
Definition rlgp_make_plan(main first:warp_fold_syntax)(mid:list structured_instruction):option rlgp_plan:=
 let lanes:=List.length(wf_arguments main)in let levels:=Nat.log2 lanes in let tail:=wf_tail main in
 match wf_decode_nodes(firstn(lanes-1)mid),wf_decode_nodes(firstn(lanes-1)tail),nth_error mid(lanes-1)with
 | Some sum_nodes,Some square_nodes,
   Some(FloatingInstruction mean(FloatBinary Binary32 NearestEven ComputeDivide)[rawsum;width_id])=>
   match rlnp_find_float(wf_root main)width_id with
   | Some width_word=>
     let square_root:=if Nat.eqb lanes 1 then nth 0(wf_results main)0 else ordered_node_result(last square_nodes wrs_default_sum_node)in
     let after:=skipn(lanes-1)tail in
     let finish:=wr_take_finish(mean::square_root::runtime_prefix_result_ids(wf_root main))after in
     let element:=skipn(List.length finish)after in
     match rlgp_propose_head mean element with
     | Some(head,rest)=>let size:=List.length(gh_code head)in
       match rlgp_propose_shared(wf_body first),rlgp_propose_components RlnSum size lanes(skipn 2(wf_body first)),
        rlgp_propose_shared(wf_body main),rlgp_propose_components RlnSquares size lanes(skipn 2(wf_body main))with
       | Some shared1,Some comps1,Some shared2,Some comps2=>
         Some{|rlgp_levels:=levels;rlgp_first:=first;rlgp_max_nodes:=sum_nodes;rlgp_rawsum_root:=rawsum;
          rlgp_width_id:=width_id;rlgp_width_word:=width_word;rlgp_max_root:=mean;
          rlgp_shared1:=shared1;rlgp_comps1:=comps1;rlgp_shared2:=shared2;rlgp_comps2:=comps2;
          rlgp_sum_nodes:=square_nodes;rlgp_sum_root:=square_root;rlgp_finish:=finish;rlgp_head:=head;rlgp_rest:=rest|}
       | _,_,_,_=>None end
     | None=>None end
   | None=>None end
 | _,_,_=>None end.

Definition rlgp_initialb lanes syntax:=Nat.eqb(List.length(wf_initial syntax))lanes&&
 forallb(fun position=>Nat.eqb(nth position(wf_initial syntax)0)(nth 0(wf_initial syntax)0))(seq 0 lanes).
Lemma rlgp_initialb_sound:forall lanes syntax,rlgp_initialb lanes syntax=true->List.length(wf_initial syntax)=lanes /\
 forall position,position<lanes->nth position(wf_initial syntax)0=nth 0(wf_initial syntax)0.
Proof.
 intros lanes syntax Checked;unfold rlgp_initialb in Checked;apply Bool.andb_true_iff in Checked as[Length Same].
 split;[apply Nat.eqb_eq;exact Length|intros position Position].
 rewrite forallb_forall in Same;apply Nat.eqb_eq,Same,in_seq;lia.
Qed.

Section SourceCheck.
Variable main:warp_fold_syntax.
Variable plan:rlgp_plan.
Notation levels:=(rlgp_levels plan).
Notation lanes:=(warp_row_width(rlgp_levels plan)).
Notation first:=(rlgp_first plan).
Notation mid:=(rln_mean_code(rlgp_max_nodes plan)(rlgp_rawsum_root plan)(rlgp_max_root plan)(rlgp_width_id plan)).
Notation head:=(rlgp_head plan).
Notation rest:=(rlgp_rest plan).
Notation element:=(rlgt_element(rlgp_head plan)).
Definition rlgp_source_checkb:=
 Nat.eqb(Nat.pow 2 levels)(List.length(wf_arguments main))&&
 wf_instructions_eqb(wf_column_prefix main)(wf_fold_instruction first::mid)&&
 Nat.eqb(wf_zero first)(wf_zero main)&&Nat.eqb(wf_one first)(wf_one main)&&
 rlgf_fold_checkb RlnSum wr_multiply_operation 0 element first(rlgp_shared1 plan)(rlgp_comps1 plan)&&
 rlgf_fold_checkb RlnSquares wr_multiply_operation(rlgp_max_root plan)element main(rlgp_shared2 plan)(rlgp_comps2 plan)&&
 Nat.eqb(List.length(rlgp_comps1 plan))lanes&&Nat.eqb(List.length(rlgp_comps2 plan))lanes&&
 Nat.eqb(List.length(wf_results first))lanes&&
 wr_tree_rootb levels(wf_results first)(rlgp_max_nodes plan)(rlgp_rawsum_root plan)&&
 rlgtc_tail_checkb levels(rlgp_sum_nodes plan)(rlgp_max_root plan)(rlgp_sum_root plan)(rlgp_finish plan)rest head
  (wf_value main)(runtime_prefix_result_ids(wf_root main))(wf_results first)(runtime_prefix_result_ids mid)(wf_results main)
  (wf_tail main)&&
 rlgp_initialb lanes first&&rlgp_initialb lanes main&&
 Nat.eqb(wf_index main)(gh_index head)&&Nat.eqb(gh_base head)(ws_base(rlgp_shared1 plan))&&
 Nat.eqb(gh_column head)(wf_column main)&&Nat.eqb(ws_base(rlgp_shared2 plan))(ws_base(rlgp_shared1 plan))&&
 forallb(fun id=>negb(wf_inb id(wf_results first))&&negb(wf_inb id(runtime_prefix_result_ids mid))&&
  negb(wf_inb id(wf_results main))&&negb(wf_inb id(runtime_prefix_result_ids(wf_tail main))))(readonly_prefix_views rest).
Theorem rlgp_source_checkb_sound:rlgp_source_checkb=true->
 lanes=List.length(wf_arguments main) /\
 rlgs_source_facts levels main first(rlgp_max_nodes plan)(rlgp_rawsum_root plan)(rlgp_width_id plan)(rlgp_max_root plan)
  (rlgp_shared1 plan)(rlgp_shared2 plan)(rlgp_comps1 plan)(rlgp_comps2 plan)(rlgp_sum_nodes plan)(rlgp_sum_root plan)
  (rlgp_finish plan)rest head.
Proof.
 intros Checked;unfold rlgp_source_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[Width Prefix]Zero]One]Fold1]Fold2]Lanes1]Lanes2]Results1]MaxTree]Tail]Initial1]Initial2]Index]HeadBase]HeadColumn]SharedBase]Views].
 split;[apply Nat.eqb_eq;exact Width|].
 constructor.
 - apply wrs_instructions_eqb_spec;exact Prefix.
 - apply Nat.eqb_eq;exact Zero.
 - apply Nat.eqb_eq;exact One.
 - apply rlgf_fold_checkb_sound;exact Fold1.
 - apply rlgf_fold_checkb_sound;exact Fold2.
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
Variable plan:rlgp_plan.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count pitch:Z.
Notation levels:=(rlgp_levels plan).
Notation lanes:=(warp_row_width(rlgp_levels plan)).
Notation first:=(rlgp_first plan).
Notation root:=(wf_root main).
Notation element:=(rlgt_element(rlgp_head plan)).
Definition rlgp_out_base_instructionb instruction:=match instruction with
 | ScalarInstruction result operation[row;cols]=>Nat.eqb result(ws_base(rlgp_shared1 plan))&&Nat.eqb row(wf_row main)&&
   Nat.eqb cols(wf_columns main)&&wrs_mul_indexb operation
 | _=>false end.
Definition rlgp_lane_columnsb comps:=forallb(fun lane=>
 subgroup_source_has_constant root(gfc_column(nth lane comps rlgf_default_component))Index(Z.of_nat lane))(seq 0 lanes).
Definition rlgp_kernel_core_checkb:=
 Nat.leb levels 5&&
 forallb wf_constantb root&&forallb wf_pureb(wf_row_prefix main)&&
 subgroup_source_has_constant root(wf_zero main)Index 0&&
 subgroup_source_has_constant root(wf_one main)Index 1&&
 subgroup_source_has_constant root(wf_columns main)Index columns&&Z.ltb 0 columns&&Z.ltb columns 2147483648&&
 Nat.eqb(Z.to_nat columns mod lanes)0&&
 subgroup_source_has_constant root(wf_count first)Index count&&
 subgroup_source_has_constant root(wf_count main)Index count&&Z.leb 0 count&&Z.ltb count 2147483648&&
 subgroup_source_has_constant root(ws_pitch(rlgp_shared1 plan))Index pitch&&
 subgroup_source_has_constant root(ws_pitch(rlgp_shared2 plan))Index pitch&&Z.leb 0 pitch&&Z.ltb pitch 2147483648&&
 Z.leb(count*pitch)columns&&
 rlgp_lane_columnsb(rlgp_comps1 plan)&&rlgp_lane_columnsb(rlgp_comps2 plan)&&
 rlnp_floating_constantb root(rlgp_width_id plan)(rlgp_width_word plan)&&
 wf_inb(nth 0(wf_initial first)0)(runtime_prefix_result_ids root)&&
 wf_inb(nth 0(wf_initial main)0)(runtime_prefix_result_ids root)&&
 existsb rlgp_out_base_instructionb(wf_row_prefix main)&&
 subgroup_caller_fp32_viewb parameters(wf_view main)&&
 match nth_error parameters out_position with Some(id,_)=>Nat.eqb id(wf_view main)|None=>false end&&
 forallb(fun id=>wf_inb id(runtime_prefix_result_ids root)||wf_inb id(map fst parameters))(rlge_free element)&&
 subgroup_parameter_read_views_checkb parameters out_position
  (readonly_prefix_views(rlgt_head_code(rlgp_max_root plan)(rlgp_head plan)++rlgp_rest plan)).
Theorem rlgp_kernel_core_checkb_sound:rlgp_kernel_core_checkb=true->
 rlgk_kernel_facts levels main first(rlgp_width_id plan)(rlgp_width_word plan)(rlgp_max_root plan)(rlgp_shared1 plan)(rlgp_shared2 plan)
  (rlgp_comps1 plan)(rlgp_comps2 plan)(rlgp_rest plan)(rlgp_head plan)parameters out_position columns count pitch.
Proof.
 intros Checked;unfold rlgp_kernel_core_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[[[[[[[[[[Levels Root]Row]Zero]One]Columns]ColumnsLow]ColumnsHigh]Whole]Count1]Count2]CountLow]CountHigh]Pitch1]Pitch2]PitchLow]PitchHigh]Area]Lanes1]Lanes2]WidthWord]Seed1]Seed2]Base]View]Position]Free]Inputs].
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
 - intros lane Lane;unfold rlgp_lane_columnsb in Lanes1;rewrite forallb_forall in Lanes1.
   apply subgroup_source_has_constant_checked,Lanes1,in_seq;lia.
 - intros lane Lane;unfold rlgp_lane_columnsb in Lanes2;rewrite forallb_forall in Lanes2.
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
 - intros id Member;rewrite forallb_forall in Free;specialize(Free id Member).
   apply Bool.orb_true_iff in Free as[InRoot|Param];[left|right];apply wf_inb_spec;assumption.
 - exact Inputs.
Qed.
End KernelCheck.

From Kcert.Spec.ir Require Import FloatingConversions FloatingCompute FloatingMode.
Open Scope nat_scope.
Definition rlgp_kernel_checkb main plan parameters out_position columns count pitch:=
 rlgp_kernel_core_checkb main plan parameters out_position columns count pitch&&
 Z.eqb(rlgp_width_word plan)(floating_compute_from_integer Binary32 NearestEven columns)&&
 rlnp_floating_constantb(wf_root main)(nth 0(wf_initial(rlgp_first plan))0)0&&
 rlnp_floating_constantb(wf_root main)(nth 0(wf_initial main)0)0&&
 Z.eqb pitch(Z.of_nat(warp_row_width(rlgp_levels plan)))&&Z.eqb(count*pitch)columns&&Z.leb 1 count&&Z.leb count 64.
Theorem rlgp_kernel_checkb_sound:forall main plan parameters out_position columns count pitch,
 rlgp_kernel_checkb main plan parameters out_position columns count pitch=true->
 rlgk_kernel_facts(rlgp_levels plan)main(rlgp_first plan)(rlgp_width_id plan)(rlgp_width_word plan)(rlgp_max_root plan)
  (rlgp_shared1 plan)(rlgp_shared2 plan)(rlgp_comps1 plan)(rlgp_comps2 plan)(rlgp_rest plan)(rlgp_head plan)
  parameters out_position columns count pitch.
Proof.
 intros main plan parameters out_position columns count pitch Checked;unfold rlgp_kernel_checkb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[Core _]_ ]_]_]_]_]_];apply rlgp_kernel_core_checkb_sound;exact Core.
Qed.
