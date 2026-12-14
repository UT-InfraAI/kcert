(** Decidable checks for every structural fact of the [single] warp-row
    refinement, and the plan proposal. The plan is data: every fact the
    refinement uses is rechecked here over the actual decoded body. *)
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

Lemma wrs_instructions_eqb_spec:forall first second,wf_instructions_eqb first second=true->first=second.
Proof. exact wf_instructions_eqb_spec. Qed.
Definition wrs_f32_typeb(ty:runtime_type):=match ty with FloatingType Binary32=>true|_=>false end.
Definition wrs_add_indexb(operation:scalar_operation):=
 match scalar_instruction operation,scalar_result operation with Binary Add,Index=>true|_,_=>false end.
Definition wrs_mul_indexb(operation:scalar_operation):=
 match scalar_instruction operation,scalar_result operation with Binary Mul,Index=>true|_,_=>false end.
Lemma wrs_add_indexb_sound:forall operation,wrs_add_indexb operation=true->
 scalar_instruction operation=Binary Add /\scalar_result operation=Index.
Proof.
 intros operation Checked;unfold wrs_add_indexb in Checked.
 destruct(scalar_instruction operation)as[bits|opcode|predicate|cast| |name];try discriminate;destruct opcode;try discriminate;
 destruct(scalar_result operation);try discriminate;auto.
Qed.
Lemma wrs_mul_indexb_sound:forall operation,wrs_mul_indexb operation=true->
 scalar_instruction operation=Binary Mul /\scalar_result operation=Index.
Proof.
 intros operation Checked;unfold wrs_mul_indexb in Checked.
 destruct(scalar_instruction operation)as[bits|opcode|predicate|cast| |name];try discriminate;destruct opcode;try discriminate;
 destruct(scalar_result operation);try discriminate;auto.
Qed.
Lemma wrs_f32_typeb_sound:forall ty,wrs_f32_typeb ty=true->ty=FloatingType Binary32.
Proof. intros[| |[]|];cbn;congruence. Qed.

(** The fold template. *)
Definition wrs_fold_checkb kind exponential maximum syntax s comps:=
 wf_instructions_eqb(wf_body syntax)(wrs_body_code kind exponential maximum s comps)&&
 Nat.eqb(ws_induction s)(wf_induction syntax)&&
 list_equalb Nat.eqb(wf_arguments syntax)(map wc_carry comps)&&
 list_equalb Nat.eqb(wf_yields syntax)(map wc_result comps)&&
 list_equalb runtime_type_eqb(wf_types syntax)(repeat warp_fold_f32(List.length comps))&&
 wrs_mul_indexb(ws_mul s)&&wrs_add_indexb(ws_base_add s)&&forallb(fun c=>wrs_add_indexb(wc_add c))comps&&
 match kind with WrsMax=>true|WrsSum=>negb(floating_operation_hardware exponential)&&
  wrs_f32_typeb(floating_operation_result exponential)end&&
 readonly_prefix_checkb(wf_body syntax).
Theorem wrs_fold_checkb_sound:forall kind exponential maximum syntax s comps,
 wrs_fold_checkb kind exponential maximum syntax s comps=true->wrs_fold_facts kind exponential maximum syntax s comps.
Proof.
 intros kind exponential maximum syntax s comps Checked;unfold wrs_fold_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[Body Induction]Arguments]Yields]Types]Mul]Add]Adds]Kind]Readonly].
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
Qed.

(** The tail checks. *)
Section TailCheck.
Variable levels:nat.
Variable exponential:floating_operation.
Variable sum_nodes:list ordered_float_node.
Variable max_root sum_root:nat.
Variable finish rest:list structured_instruction.
Variable head:wrs_head.
Variable value:nat.
Variable root_ids first_results mid_ids second_results:list nat.
Variable tail:list structured_instruction.
Notation stats:=(map ordered_node_instruction sum_nodes).
Notation finish_ids:=(wr_finish_ids finish).
Notation numerator:=(wh_numerator head).
Notation head_ids:=[wh_index head;wh_value head;wh_difference head;numerator].
Definition wrs_outsideb id:=negb(wf_inb id first_results)&&negb(wf_inb id mid_ids)&&negb(wf_inb id second_results)&&
 negb(wf_inb id(runtime_prefix_result_ids stats)).
Definition wrs_tail_checkb:=
 wf_instructions_eqb tail(stats++finish++wrs_head_code exponential max_root head++rest)&&
 Nat.eqb(List.length second_results)(warp_row_width levels)&&
 wr_tree_rootb levels second_results sum_nodes sum_root&&
 negb(floating_operation_hardware exponential)&&wrs_f32_typeb(floating_operation_result exponential)&&
 wrs_add_indexb(wh_add head)&&forallb wr_f32_instructionb finish&&
 forallb(fun id=>wf_inb id finish_ids||Nat.eqb id max_root||Nat.eqb id sum_root||wf_inb id root_ids)(wf_segment_names finish)&&
 readonly_prefix_checkb rest&&forallb warp_fold_straightb rest&&
 forallb(fun id=>wf_inb id(runtime_prefix_result_ids rest)||wf_inb id finish_ids||Nat.eqb id max_root||Nat.eqb id sum_root||
  Nat.eqb id numerator||(wrs_outsideb id&&negb(wf_inb id head_ids)))(wf_segment_names rest)&&
 mapping_ids_distinctb(max_root::sum_root::finish_ids++[numerator])&&
 (wf_inb max_root first_results||wf_inb max_root mid_ids)&&
 (wf_inb sum_root second_results||wf_inb sum_root(runtime_prefix_result_ids stats))&&
 forallb(fun id=>wrs_outsideb id&&negb(wf_inb id root_ids))finish_ids&&
 wrs_outsideb numerator&&negb(wf_inb numerator root_ids)&&
 wf_inb value(runtime_prefix_result_ids rest).
Lemma wrs_outsideb_sound:forall id,wrs_outsideb id=true->
 ~In id first_results /\~In id mid_ids /\~In id second_results /\~In id(runtime_prefix_result_ids stats).
Proof.
 intros id Checked;unfold wrs_outsideb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[First Mid]Second]Stat].
 repeat split;apply wf_inb_false,Bool.negb_true_iff;assumption.
Qed.
Theorem wrs_tail_checkb_sound:wrs_tail_checkb=true->
 wrs_tail_facts levels exponential sum_nodes max_root sum_root finish rest head value root_ids first_results mid_ids second_results tail.
Proof.
 intros Checked;unfold wrs_tail_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[Split Results]SumTree]Software]Result]HeadAdd]FinishF32]FinishSupport]RestReadonly]RestStraight]RestSupport]Distinct]MaxDefined]SumDefined]FinishFresh]NumOutside]NumRoot]Value].
 constructor.
 - apply wf_instructions_eqb_spec;exact Split.
 - apply Nat.eqb_eq;exact Results.
 - exact SumTree.
 - split;[apply Bool.negb_true_iff;exact Software|apply wrs_f32_typeb_sound;exact Result].
 - apply wrs_add_indexb_sound;exact HeadAdd.
 - exact FinishF32.
 - intros id Member;rewrite forallb_forall in FinishSupport;specialize(FinishSupport id Member).
   repeat rewrite Bool.orb_true_iff in FinishSupport.
   destruct FinishSupport as[[[Finish|Max]|Sum]|Root];
   [left;apply wf_inb_spec;exact Finish|right;left;apply Nat.eqb_eq;exact Max|
    right;right;left;apply Nat.eqb_eq;exact Sum|right;right;right;apply wf_inb_spec;exact Root].
 - exact RestReadonly.
 - exact RestStraight.
 - intros id Member;rewrite forallb_forall in RestSupport;specialize(RestSupport id Member).
   repeat rewrite Bool.orb_true_iff in RestSupport.
   destruct RestSupport as[[[[[Result'|Finish]|Max]|Sum]|Num]|Other].
   + left;apply wf_inb_spec;exact Result'.
   + right;left;apply wf_inb_spec;exact Finish.
   + right;right;left;apply Nat.eqb_eq;exact Max.
   + right;right;right;left;apply Nat.eqb_eq;exact Sum.
   + right;right;right;right;left;apply Nat.eqb_eq;exact Num.
   + right;right;right;right;right;apply Bool.andb_true_iff in Other as[Outside NotHead].
     destruct(wrs_outsideb_sound _ Outside)as[A[B[C D]]].
     repeat split;try assumption;apply wf_inb_false,Bool.negb_true_iff;exact NotHead.
 - apply mapping_ids_distinctb_spec;exact Distinct.
 - apply Bool.orb_true_iff in MaxDefined as[First|Mid];[left|right];apply wf_inb_spec;assumption.
 - apply Bool.orb_true_iff in SumDefined as[Second|Stat];[left|right];apply wf_inb_spec;assumption.
 - intros id Member;rewrite forallb_forall in FinishFresh;specialize(FinishFresh id Member).
   apply Bool.andb_true_iff in FinishFresh as[Outside NotRoot].
   destruct(wrs_outsideb_sound _ Outside)as[A[B[C D]]].
   repeat split;try assumption;apply wf_inb_false,Bool.negb_true_iff;exact NotRoot.
 - destruct(wrs_outsideb_sound _ NumOutside)as[A[B[C D]]].
   repeat split;try assumption;apply wf_inb_false,Bool.negb_true_iff;exact NumRoot.
 - apply wf_inb_spec;exact Value.
Qed.
End TailCheck.

(** The plan. *)
Record wrs_plan:={
 wsp_levels:nat;wsp_first:warp_fold_syntax;wsp_max_nodes:list wr_max_node;wsp_max_root:nat;
 wsp_shared1:wrs_shared;wsp_comps1:list wrs_component;wsp_shared2:wrs_shared;wsp_comps2:list wrs_component;
 wsp_exponential:floating_operation;wsp_sum_nodes:list ordered_float_node;wsp_sum_root:nat;
 wsp_finish:list structured_instruction;wsp_head:wrs_head;wsp_rest:list structured_instruction}.
Definition wrs_propose_head(instructions:list structured_instruction):option wrs_head:=match instructions with
 | ScalarInstruction index add[base;column]::LoadInstruction value view _::FloatingInstruction difference _ _::
   FloatingInstruction numerator _ _::_=>
   Some{|wh_index:=index;wh_add:=add;wh_base:=base;wh_column:=column;wh_value:=value;wh_view:=view;
     wh_difference:=difference;wh_numerator:=numerator|}
 | _=>None end.
Definition wrs_default_max_node:={|wmn_greater:=0;wmn_unordered:=0;wmn_ordered:=0;wmn_result:=0;wmn_left:=0;wmn_right:=0|}.
Definition wrs_default_sum_node:={|ordered_node_result:=0;ordered_node_left:=0;ordered_node_right:=0|}.
Definition wrs_make_plan(main first:warp_fold_syntax)(mid:list structured_instruction):option wrs_plan:=
 let lanes:=List.length(wf_arguments main)in let levels:=Nat.log2 lanes in
 let tail:=wf_tail main in
 match wrs_propose_shared(wf_body first),wrs_propose_components WrsMax lanes(skipn 2(wf_body first)),
  wrs_propose_shared(wf_body main),wrs_propose_components WrsSum lanes(skipn 2(wf_body main)),
  wr_decode_max lanes mid,wf_decode_nodes(firstn(lanes-1)tail)with
 | Some shared1,Some comps1,Some shared2,Some comps2,Some max_nodes,Some sum_nodes=>
   let max_root:=if Nat.eqb lanes 1 then nth 0(wf_results first)0 else wmn_result(last max_nodes wrs_default_max_node)in
   let sum_root:=if Nat.eqb lanes 1 then nth 0(wf_results main)0 else ordered_node_result(last sum_nodes wrs_default_sum_node)in
   let after:=skipn(lanes-1)tail in
   let finish:=wr_take_finish(max_root::sum_root::runtime_prefix_result_ids(wf_root main))after in
   let element:=skipn(List.length finish)after in
   match wrs_propose_head element with
   | Some head=>Some{|wsp_levels:=levels;wsp_first:=first;wsp_max_nodes:=max_nodes;wsp_max_root:=max_root;
     wsp_shared1:=shared1;wsp_comps1:=comps1;wsp_shared2:=shared2;wsp_comps2:=comps2;
     wsp_exponential:=wrs_propose_exponential(wf_body main);wsp_sum_nodes:=sum_nodes;wsp_sum_root:=sum_root;
     wsp_finish:=finish;wsp_head:=head;wsp_rest:=skipn 4 element|}
   | None=>None end
 | _,_,_,_,_,_=>None end.

Section SourceCheck.
Variable main:warp_fold_syntax.
Variable plan:wrs_plan.
Notation levels:=(wsp_levels plan).
Notation lanes:=(warp_row_width(wsp_levels plan)).
Notation first:=(wsp_first plan).
Notation mid:=(flat_map wr_max_code(wsp_max_nodes plan)).
Notation head:=(wsp_head plan).
Notation rest:=(wsp_rest plan).
Definition wrs_initialb syntax:=Nat.eqb(List.length(wf_initial syntax))lanes&&
 forallb(fun position=>Nat.eqb(nth position(wf_initial syntax)0)(nth 0(wf_initial syntax)0))(seq 0 lanes).
Lemma wrs_initialb_sound:forall syntax,wrs_initialb syntax=true->List.length(wf_initial syntax)=lanes /\
 forall position,position<lanes->nth position(wf_initial syntax)0=nth 0(wf_initial syntax)0.
Proof.
 intros syntax Checked;unfold wrs_initialb in Checked;apply Bool.andb_true_iff in Checked as[Length Same].
 split;[apply Nat.eqb_eq;exact Length|intros position Position].
 rewrite forallb_forall in Same;apply Nat.eqb_eq,Same,in_seq;lia.
Qed.
Definition wrs_source_checkb:=
 Nat.eqb(Nat.pow 2 levels)(List.length(wf_arguments main))&&
 wf_instructions_eqb(wf_column_prefix main)(wf_fold_instruction first::mid)&&
 Nat.eqb(wf_zero first)(wf_zero main)&&Nat.eqb(wf_one first)(wf_one main)&&
 wrs_fold_checkb WrsMax(wsp_exponential plan)0 first(wsp_shared1 plan)(wsp_comps1 plan)&&
 wrs_fold_checkb WrsSum(wsp_exponential plan)(wsp_max_root plan)main(wsp_shared2 plan)(wsp_comps2 plan)&&
 Nat.eqb(List.length(wsp_comps1 plan))lanes&&Nat.eqb(List.length(wsp_comps2 plan))lanes&&
 Nat.eqb(List.length(wf_results first))lanes&&
 wr_tree_rootb levels(wf_results first)(map wr_max_triple(wsp_max_nodes plan))(wsp_max_root plan)&&
 wrs_tail_checkb levels(wsp_exponential plan)(wsp_sum_nodes plan)(wsp_max_root plan)(wsp_sum_root plan)(wsp_finish plan)rest head
  (wf_value main)(runtime_prefix_result_ids(wf_root main))(wf_results first)(runtime_prefix_result_ids mid)(wf_results main)
  (wf_tail main)&&
 wrs_initialb first&&wrs_initialb main&&
 Nat.eqb(wf_index main)(wh_index head)&&Nat.eqb(wh_base head)(ws_base(wsp_shared1 plan))&&
 Nat.eqb(wh_column head)(wf_column main)&&Nat.eqb(wh_view head)(ws_view(wsp_shared1 plan))&&
 Nat.eqb(ws_view(wsp_shared2 plan))(ws_view(wsp_shared1 plan))&&Nat.eqb(ws_base(wsp_shared2 plan))(ws_base(wsp_shared1 plan))&&
 forallb(fun id=>negb(wf_inb id(wf_results first))&&negb(wf_inb id(runtime_prefix_result_ids mid))&&
  negb(wf_inb id(wf_results main))&&negb(wf_inb id(runtime_prefix_result_ids(wf_tail main))))(readonly_prefix_views rest).
Theorem wrs_source_checkb_sound:wrs_source_checkb=true->
 lanes=List.length(wf_arguments main) /\
 wrs_source_facts levels main first(wsp_max_nodes plan)(wsp_max_root plan)(wsp_shared1 plan)(wsp_shared2 plan)
  (wsp_comps1 plan)(wsp_comps2 plan)(wsp_exponential plan)(wsp_sum_nodes plan)(wsp_sum_root plan)(wsp_finish plan)rest head.
Proof.
 intros Checked;unfold wrs_source_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[[Width Prefix]Zero]One]Fold1]Fold2]Lanes1]Lanes2]Results1]MaxTree]Tail]Initial1]Initial2]Index]HeadBase]HeadColumn]HeadView]SharedView]SharedBase]Views].
 split;[apply Nat.eqb_eq;exact Width|].
 constructor.
 - apply wf_instructions_eqb_spec;exact Prefix.
 - apply Nat.eqb_eq;exact Zero.
 - apply Nat.eqb_eq;exact One.
 - apply wrs_fold_checkb_sound;exact Fold1.
 - apply wrs_fold_checkb_sound;exact Fold2.
 - apply Nat.eqb_eq;exact Lanes1.
 - apply Nat.eqb_eq;exact Lanes2.
 - apply Nat.eqb_eq;exact Results1.
 - exact MaxTree.
 - apply wrs_tail_checkb_sound;exact Tail.
 - apply wrs_initialb_sound;exact Initial1.
 - apply wrs_initialb_sound;exact Initial2.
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
Variable plan:wrs_plan.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count pitch:Z.
Notation levels:=(wsp_levels plan).
Notation lanes:=(warp_row_width(wsp_levels plan)).
Notation first:=(wsp_first plan).
Notation root:=(wf_root main).
Definition wrs_out_base_instructionb instruction:=match instruction with
 | ScalarInstruction result operation[row;cols]=>Nat.eqb result(ws_base(wsp_shared1 plan))&&Nat.eqb row(wf_row main)&&
   Nat.eqb cols(wf_columns main)&&wrs_mul_indexb operation
 | _=>false end.
Definition wrs_lane_columnsb comps:=forallb(fun lane=>
 subgroup_source_has_constant root(wc_column(nth lane comps wrs_default_component))Index(Z.of_nat lane))(seq 0 lanes).
Definition wrs_kernel_checkb:=
 Nat.leb levels 5&&
 forallb wf_constantb root&&forallb wf_pureb(wf_row_prefix main)&&
 subgroup_source_has_constant root(wf_zero main)Index 0&&
 subgroup_source_has_constant root(wf_one main)Index 1&&
 subgroup_source_has_constant root(wf_columns main)Index columns&&Z.ltb 0 columns&&Z.ltb columns 2147483648&&
 Nat.eqb(Z.to_nat columns mod lanes)0&&
 subgroup_source_has_constant root(wf_count first)Index count&&
 subgroup_source_has_constant root(wf_count main)Index count&&Z.leb 0 count&&Z.ltb count 2147483648&&
 subgroup_source_has_constant root(ws_pitch(wsp_shared1 plan))Index pitch&&
 subgroup_source_has_constant root(ws_pitch(wsp_shared2 plan))Index pitch&&Z.leb 0 pitch&&Z.ltb pitch 2147483648&&
 Z.leb(count*pitch)columns&&
 wrs_lane_columnsb(wsp_comps1 plan)&&wrs_lane_columnsb(wsp_comps2 plan)&&
 wf_inb(nth 0(wf_initial first)0)(runtime_prefix_result_ids root)&&
 wf_inb(nth 0(wf_initial main)0)(runtime_prefix_result_ids root)&&
 existsb wrs_out_base_instructionb(wf_row_prefix main)&&
 subgroup_caller_fp32_viewb parameters(wf_view main)&&
 match nth_error parameters out_position with Some(id,_)=>Nat.eqb id(wf_view main)|None=>false end&&
 subgroup_caller_fp32_viewb parameters(ws_view(wsp_shared1 plan))&&
 subgroup_parameter_read_views_checkb parameters out_position
  (readonly_prefix_views(wrs_head_code(wsp_exponential plan)(wsp_max_root plan)(wsp_head plan)++wsp_rest plan)).
Theorem wrs_kernel_checkb_sound:wrs_kernel_checkb=true->
 wrs_kernel_facts levels main first(wsp_max_root plan)(wsp_shared1 plan)(wsp_shared2 plan)(wsp_comps1 plan)(wsp_comps2 plan)
  (wsp_exponential plan)(wsp_rest plan)(wsp_head plan)parameters out_position columns count pitch.
Proof.
 intros Checked;unfold wrs_kernel_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[[[[[[[[[Levels Root]Row]Zero]One]Columns]ColumnsLow]ColumnsHigh]Whole]Count1]Count2]CountLow]CountHigh]Pitch1]Pitch2]PitchLow]PitchHigh]Area]Lanes1]Lanes2]Seed1]Seed2]Base]View]Position]Input]Inputs].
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
 - intros lane Lane;unfold wrs_lane_columnsb in Lanes1;rewrite forallb_forall in Lanes1.
   apply subgroup_source_has_constant_checked,Lanes1,in_seq;lia.
 - intros lane Lane;unfold wrs_lane_columnsb in Lanes2;rewrite forallb_forall in Lanes2.
   apply subgroup_source_has_constant_checked,Lanes2,in_seq;lia.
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
