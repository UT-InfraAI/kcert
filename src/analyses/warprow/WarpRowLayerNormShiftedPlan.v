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
 WarpRowSingleTail WarpRowSingleEvent WarpRowSingleKernel WarpRowSingleCheck WarpRowLayerNormWords WarpRowLayerNormFold WarpRowLayerNormCheck WarpRowLayerNormTail WarpRowLayerNormFinish WarpRowLayerNormEvent WarpRowLayerNormKernel WarpRowLayerNormPlan WarpRowLayerNormShiftedFold WarpRowLayerNormShiftedTail WarpRowLayerNormShiftedPhase WarpRowLayerNormShiftedCheck WarpRowLayerNormShiftedEvent WarpRowLayerNormShiftedKernel.
Import ListNotations.
Open Scope nat_scope.

From Kcert.Spec.ir Require Import FloatingConversions FloatingCompute FloatingMode.
Open Scope nat_scope.

Record rlnhp_plan:={rlnhp_base:rlnp_plan;rlnhp_anchor:rlnh_anchor;rlnhp_delta:nat}.
Definition rlnhp_propose_component(instructions:list structured_instruction):option wrs_component:=
 match instructions with
 | ScalarInstruction index add[_;column]::LoadInstruction value _ _::FloatingInstruction difference _ _::
   FloatingInstruction result _[carry;_]::_=>
   Some{|wc_index:=index;wc_add:=add;wc_column:=column;wc_value:=value;wc_carry:=carry;
    wc_first:=difference;wc_second:=0;wc_third:=0;wc_result:=result|}
 | _=>None end.
Fixpoint rlnhp_propose_components(fuel:nat)instructions:option(list wrs_component):=match fuel with
 | O=>Some[]
 | S rest=>match rlnhp_propose_component instructions,rlnhp_propose_components rest(skipn 4 instructions)with
   |Some c,Some cs=>Some(c::cs)|_,_=>None end end.
Definition rlnhp_propose_anchor prefix:option rlnh_anchor:=match prefix with
 |[ScalarInstruction index add[base;zero];LoadInstruction value view[_]]=>
  Some{|rha_index:=index;rha_add:=add;rha_base:=base;rha_zero:=zero;rha_value:=value;rha_view:=view|}
 | _=>None end.
Definition rlnhp_make_plan(main first:warp_fold_syntax)anchor_prefix(mid:list structured_instruction):option rlnhp_plan:=
 let lanes:=List.length(wf_arguments main)in let levels:=Nat.log2 lanes in let tail:=wf_tail main in
 match rlnhp_propose_anchor anchor_prefix,wrs_propose_shared(wf_body first),rlnhp_propose_components lanes(skipn 2(wf_body first)),
  wrs_propose_shared(wf_body main),rlnp_propose_components RlnSquares lanes(skipn 2(wf_body main)),
  wf_decode_nodes(firstn(lanes-1)mid),wf_decode_nodes(firstn(lanes-1)tail),nth_error mid(lanes-1),nth_error mid lanes with
 | Some anchor,Some shared1,Some comps1,Some shared2,Some comps2,Some sum_nodes,Some square_nodes,
   Some(FloatingInstruction delta(FloatBinary Binary32 NearestEven ComputeDivide)[rawsum;width_id]),
   Some(FloatingInstruction mean(FloatBinary Binary32 NearestEven ComputeAdd)[_;_])=>
   match rlnp_find_float(wf_root main)width_id with
   | Some width_word=>
     let square_root:=if Nat.eqb lanes 1 then nth 0(wf_results main)0 else ordered_node_result(last square_nodes wrs_default_sum_node)in
     let after:=skipn(lanes-1)tail in
     let finish:=wr_take_finish(mean::square_root::runtime_prefix_result_ids(wf_root main))after in
     let element:=skipn(List.length finish)after in
     match rlnp_propose_head element with
     | Some head=>Some{|rlnhp_base:={|rlnp_levels:=levels;rlnp_first:=first;rlnp_max_nodes:=sum_nodes;rlnp_rawsum_root:=rawsum;
       rlnp_width_id:=width_id;rlnp_width_word:=width_word;rlnp_max_root:=mean;
       rlnp_shared1:=shared1;rlnp_comps1:=comps1;rlnp_shared2:=shared2;rlnp_comps2:=comps2;
       rlnp_sum_nodes:=square_nodes;rlnp_sum_root:=square_root;rlnp_finish:=finish;rlnp_head:=head;rlnp_rest:=skipn 3 element|};
       rlnhp_anchor:=anchor;rlnhp_delta:=delta|}
     | None=>None end
   | None=>None end
 | _,_,_,_,_,_,_,_,_=>None end.
Section SourceCheck.
Variable main:warp_fold_syntax.
Variable shifted:rlnhp_plan.
Notation plan:=(rlnhp_base shifted).
Notation anchor:=(rlnhp_anchor shifted).
Notation delta:=(rlnhp_delta shifted).
Notation levels:=(rlnp_levels plan).
Notation lanes:=(warp_row_width(rlnp_levels plan)).
Notation first:=(rlnp_first plan).
Notation mid:=(rlnh_mid_code(rlnp_max_nodes plan)(rlnp_rawsum_root plan)delta(rlnp_max_root plan)(rlnp_width_id plan)(rha_value anchor)).
Notation head:=(rlnp_head plan).
Notation rest:=(rlnp_rest plan).
Definition rlnhp_source_checkb:=
 Nat.eqb(Nat.pow 2 levels)(List.length(wf_arguments main))&&
 wf_instructions_eqb(wf_column_prefix main)(rlnh_anchor_code anchor++wf_fold_instruction first::mid)&&
 Nat.eqb(wf_zero first)(wf_zero main)&&Nat.eqb(wf_one first)(wf_one main)&&
 rlnhc_phase_checkb levels first(rlnp_shared1 plan)(rlnp_comps1 plan)anchor(rlnp_max_nodes plan)(rlnp_rawsum_root plan)&&
 rlnf_fold_checkb RlnSquares wr_multiply_operation(rlnp_max_root plan)main(rlnp_shared2 plan)(rlnp_comps2 plan)&&
 Nat.eqb(List.length(rlnp_comps1 plan))lanes&&Nat.eqb(List.length(rlnp_comps2 plan))lanes&&
 Nat.eqb(List.length(wf_results first))lanes&&
 wr_tree_rootb levels(wf_results first)(rlnp_max_nodes plan)(rlnp_rawsum_root plan)&&
 rlntc_tail_checkb levels(rlnp_sum_nodes plan)(rlnp_max_root plan)(rlnp_sum_root plan)(rlnp_finish plan)rest head
  (wf_value main)(runtime_prefix_result_ids(wf_root main))(wf_results first)(runtime_prefix_result_ids mid)(wf_results main)
  (wf_tail main)&&
 rlnhc_initialb lanes first&&rlnhc_initialb lanes main&&
 Nat.eqb(wf_index main)(wh_index head)&&Nat.eqb(wh_base head)(ws_base(rlnp_shared1 plan))&&
 Nat.eqb(wh_column head)(wf_column main)&&Nat.eqb(wh_view head)(ws_view(rlnp_shared1 plan))&&
 Nat.eqb(ws_view(rlnp_shared2 plan))(ws_view(rlnp_shared1 plan))&&Nat.eqb(ws_base(rlnp_shared2 plan))(ws_base(rlnp_shared1 plan))&&
 forallb(fun id=>negb(wf_inb id[rha_index anchor;rha_value anchor])&&negb(wf_inb id(wf_results first))&&negb(wf_inb id(runtime_prefix_result_ids mid))&&
  negb(wf_inb id(wf_results main))&&negb(wf_inb id(runtime_prefix_result_ids(wf_tail main))))(readonly_prefix_views rest).
Theorem rlnhp_source_checkb_sound:rlnhp_source_checkb=true->
 lanes=List.length(wf_arguments main) /\
 rlnhs_source_facts levels main first(rlnp_max_nodes plan)(rlnp_rawsum_root plan)(rlnp_width_id plan)(rlnp_max_root plan)anchor delta(rlnp_shared1 plan)(rlnp_shared2 plan)
  (rlnp_comps1 plan)(rlnp_comps2 plan)(rlnp_sum_nodes plan)(rlnp_sum_root plan)(rlnp_finish plan)rest head.
Proof.
 intros Checked;unfold rlnhp_source_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[[Width Prefix]Zero]One]Fold1]Fold2]Lanes1]Lanes2]Results1]MaxTree]Tail]Initial1]Initial2]Index]HeadBase]HeadColumn]HeadView]SharedView]SharedBase]Views].
 split;[apply Nat.eqb_eq;exact Width|].
 constructor.
 - apply wrs_instructions_eqb_spec;exact Prefix.
 - apply Nat.eqb_eq;exact Zero.
 - apply Nat.eqb_eq;exact One.
 - apply rlnhc_phase_checkb_sound;exact Fold1.
 - apply rlnf_fold_checkb_sound;exact Fold2.
 - apply Nat.eqb_eq;exact Lanes1.
 - apply Nat.eqb_eq;exact Lanes2.
 - apply Nat.eqb_eq;exact Results1.
 - exact MaxTree.
 - apply rlntc_tail_checkb_sound;exact Tail.
 - apply rlnhc_initialb_sound;exact Initial1.
 - apply rlnhc_initialb_sound;exact Initial2.
 - apply Nat.eqb_eq;exact Index.
 - apply Nat.eqb_eq;exact HeadBase.
 - apply Nat.eqb_eq;exact HeadColumn.
 - apply Nat.eqb_eq;exact HeadView.
 - apply Nat.eqb_eq;exact SharedView.
 - apply Nat.eqb_eq;exact SharedBase.
 - intros id Member;rewrite forallb_forall in Views;specialize(Views id Member).
   repeat rewrite Bool.andb_true_iff in Views;destruct Views as[[[[A B]C]D]E].
   repeat split;apply wf_inb_false,Bool.negb_true_iff;assumption.
Qed.
End SourceCheck.

