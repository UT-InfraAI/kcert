(** Decidable checks for every structural fact of the warp-row refinement,
    and the plan proposal. The plan is data: every fact the refinement uses
    is rechecked here over the actual decoded body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR StaticStructured StaticTypes
 FloatingValue FloatingOps NormalizedOrderedTree NormalizedPrimitive.
From Kcert.Spec.machine Require Import OrderedWarpRow AddressBinding.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming Fp16LoadRunExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames ScopedStructuredRenaming StructuredEquality BoundedStructured.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.integer Require Import SubgroupSourceKernel SubgroupSourceRecipe SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldSyntax WarpFoldFold WarpFoldTail WarpFoldEvent
 WarpFoldKernel WarpFoldPlan WarpFoldCheck WarpFoldKernelWrites.
From Kcert.Analyses.warprow Require Import WarpRowFold WarpRowTail WarpRowTailRun WarpRowEvent WarpRowFrame WarpRowKernel.
Import ListNotations.
Open Scope nat_scope.

Section Component.
Variable lanes:nat.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Definition wr_classifyb lane id:=
 let rename:=wr_rename lanes syntax shared size lane in
 let segment:=runtime_prefix_result_ids(wf_segment_at syntax shared size lane) in
 let shared_results:=runtime_prefix_result_ids(wf_shared_part syntax shared) in
 let early:=runtime_prefix_result_ids(wf_shared_part syntax shared++wf_before syntax shared size lane) in
 let before:=runtime_prefix_result_ids(wf_before syntax shared size lane) in
 (wf_inb id segment&&wf_scopeb syntax captures(rename id)&&negb(wf_inb(rename id)shared_results)&&
   wf_inb(rename id)(runtime_prefix_result_ids(wf_segment_at syntax shared size 0))) ||
 (existsb(fun family=>Nat.eqb id(nth(lanes*family+lane)(wf_arguments syntax)0)&&
   Nat.eqb(rename id)(nth(lanes*family)(wf_arguments syntax)0))(seq 0 families)&&
   negb(wf_inb id early)&&negb(wf_inb(rename id)shared_results)) ||
 (wf_inb(rename id)(map fst captures)&&negb(wf_inb id early)&&negb(wf_inb(rename id)shared_results)&&
   negb(wf_inb id(wf_induction syntax::wf_arguments syntax))&&negb(wf_inb(rename id)(wf_induction syntax::wf_arguments syntax))) ||
 (Nat.eqb(rename id)id&&wf_scopeb syntax captures id&&negb(wf_inb id before)).
Definition wr_componentb lane:=
 let support:=wr_support lanes syntax shared size lane in let rename:=wr_rename lanes syntax shared size lane in
 forallb(fun position=>wf_inb(nth position(wf_yields syntax)0)(runtime_prefix_result_ids(wf_segment_at syntax shared size lane)))
  (wr_positions lanes families lane)&&
 wf_renamedb support rename(wf_segment_at syntax shared size lane)(wf_segment_at syntax shared size 0)&&
 scoped_injectiveb support rename&&
 list_equalb Nat.eqb(wr_lane_yields lanes syntax families)(map rename(wr_component_ids lanes(wf_yields syntax)families lane))&&
 forallb(fun position=>wf_inb(nth position(wf_yields syntax)0)support)(wr_positions lanes families lane)&&
 forallb(wr_classifyb lane)support.
Theorem wr_componentb_sound:forall lane,wr_componentb lane=true->wr_component_facts lanes syntax families shared size captures lane.
Proof.
 intros lane Checked;unfold wr_componentb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[Defined Renamed]Injective]Yields]Supported]Classify].
 constructor.
 - apply Forall_forall;intros position Member;rewrite forallb_forall in Defined;apply wf_inb_spec,Defined,Member.
 - apply wf_renamedb_sound;exact Renamed.
 - apply scoped_injectiveb_sound;exact Injective.
 - apply wf_nat_list_equalb;exact Yields.
 - apply Forall_forall;intros position Member;rewrite forallb_forall in Supported;apply wf_inb_spec,Supported,Member.
 - intros id Member;rewrite forallb_forall in Classify;specialize(Classify id Member);unfold wr_classifyb in Classify.
   repeat rewrite Bool.orb_true_iff in Classify;repeat rewrite Bool.andb_true_iff in Classify.
   destruct Classify as[[[[[[Defined' Scope]NotShared]Zero]|[[Carry NotEarly]NotLane]]|[[[[Capture NotEarly]NotLane]NotSource]NotTarget]]|[[Fixed Scope]NotBefore]].
   + left;split;[apply wf_inb_spec;exact Defined'|split;[apply(wf_scopeb_sound syntax captures);exact Scope|split;
     [apply wf_inb_false,Bool.negb_true_iff;exact NotShared|apply wf_inb_spec;exact Zero]]].
   + right;left;apply existsb_exists in Carry as[family[Family Same]];apply Bool.andb_true_iff in Same as[Source Target].
     apply Nat.eqb_eq in Source,Target;apply in_seq in Family.
     exists family;split;[lia|split;[exact Source|split;[exact Target|split;
      [apply wf_inb_false,Bool.negb_true_iff;exact NotEarly|apply wf_inb_false,Bool.negb_true_iff;exact NotLane]]]].
   + right;right;left.
     apply wf_inb_spec,in_map_iff in Capture as[[name scale][Name Inside]];cbn in Name;subst name.
     exists scale;split;[exact Inside|split;[apply wf_inb_false,Bool.negb_true_iff;exact NotEarly|split;
      [apply wf_inb_false,Bool.negb_true_iff;exact NotLane|split;
      [apply wf_inb_false,Bool.negb_true_iff;exact NotSource|apply wf_inb_false,Bool.negb_true_iff;exact NotTarget]]]].
   + right;right;right;apply Nat.eqb_eq in Fixed;split;[exact Fixed|split;
     [apply(wf_scopeb_sound syntax captures);exact Scope|apply wf_inb_false,Bool.negb_true_iff;exact NotBefore]].
Qed.
End Component.



Section FoldCheck.
Variable lanes:nat.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Definition wr_fold_checkb:=
 Nat.ltb 0 lanes&&Nat.ltb 0 families&&Nat.eqb(List.length(wf_arguments syntax))(lanes*families)&&
 Nat.eqb(List.length(wf_yields syntax))(lanes*families)&&
 list_equalb runtime_type_eqb(wf_types syntax)(repeat warp_fold_f32(lanes*families))&&
 forallb warp_fold_straightb(wf_body syntax)&&
 readonly_prefix_checkb(wf_shared_part syntax shared++wf_segment_at syntax shared size 0)&&
 forallb(fun instruction=>match elementwise_instruction_ids instruction with
  | Some ids=>forallb(wf_scopeb syntax captures)ids|None=>false end)(wf_shared_part syntax shared)&&
 forallb(wr_componentb lanes syntax families shared size captures)(seq 0 lanes).
Theorem wr_fold_checkb_sound:wr_fold_checkb=true->wr_fold_facts lanes syntax families shared size captures.
Proof.
 intros Checked;unfold wr_fold_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[Lanes Families]Arity]Yields]Types]Straight]Readonly]Scope]Components].
 constructor.
 - apply Nat.ltb_lt;exact Lanes.
 - apply Nat.ltb_lt;exact Families.
 - apply Nat.eqb_eq;exact Arity.
 - apply Nat.eqb_eq;exact Yields.
 - apply(list_equalb_spec _ _ runtime_type_eqb_spec);exact Types.
 - exact Straight.
 - exact Readonly.
 - apply Forall_forall;intros instruction Member;rewrite forallb_forall in Scope;specialize(Scope instruction Member).
   destruct(elementwise_instruction_ids instruction)as[ids|]eqn:Ids;[|discriminate].
   exists ids;split;[exact Ids|apply Forall_forall;intros id Inside;rewrite forallb_forall in Scope;
    apply(wf_scopeb_sound syntax captures),Scope,Inside].
 - intros lane Lane;rewrite forallb_forall in Components;apply wr_componentb_sound,Components,in_seq;lia.
Qed.
End FoldCheck.

(** Lane-varying literals proposed from the second component's renaming. *)
Definition wr_make_captures lanes syntax shared size:list(nat*Z):=
 let rename:=wr_rename lanes syntax shared size 1 in
 wf_dedup_captures[](flat_map(fun id=>
  if negb(wf_inb id(runtime_prefix_result_ids(wf_segment_at syntax shared size 1)))&&
     negb(wf_inb id(wf_arguments syntax))&&negb(Nat.eqb(rename id)id)then
  match wf_root_index_value(wf_root syntax)id,wf_root_index_value(wf_root syntax)(rename id)with
  | Some value,Some base=>[(rename id,(value-base)%Z)]|_,_=>[]end else[])(wr_support lanes syntax shared size 1)).

(** Term segments [d = m_j - M; e = exp d; u_j = s_j * e]. *)
Definition wr_term_propose(instructions:list structured_instruction):option(wr_term*floating_operation):=match instructions with
 | FloatingInstruction difference _[partial_max;_]::FloatingInstruction exponential operation[_]::
   FloatingInstruction term _[partial_sum;_]::_=>
   Some({|wrt_difference:=difference;wrt_exponential:=exponential;wrt_term:=term;wrt_max:=partial_max;wrt_sum:=partial_sum|},operation)
 | _=>None end.
Fixpoint wr_decode_terms(fuel:nat)(instructions:list structured_instruction):option(list wr_term*option floating_operation):=
 match fuel with
 | O=>Some([],None)
 | S rest=>match wr_term_propose instructions with
   | Some(term,operation)=>match wr_decode_terms rest(skipn 3 instructions)with
     | Some(terms,_)=>Some(term::terms,Some operation)|None=>None end
   | None=>None end end.
Fixpoint wr_take_finish(allowed:list nat)(instructions:list structured_instruction):list structured_instruction:=
 match instructions with
 | []=>[]
 | instruction::rest=>match instruction with
   | FloatingInstruction result _ operands=>
     if wr_f32_instructionb instruction&&forallb(fun id=>wf_inb id allowed)operands
     then instruction::wr_take_finish(result::allowed)rest else[]
   | _=>[] end end.
Fixpoint wr_index_base(element:list structured_instruction)index column:option nat:=match element with
 | []=>None
 | ScalarInstruction result operation[base;actual]::rest=>
   if Nat.eqb result index&&Nat.eqb actual column then Some base else wr_index_base rest index column
 | _::rest=>wr_index_base rest index column end.

Record wr_plan:={
 wrp_levels:nat;wrp_shared:nat;wrp_size:nat;wrp_captures:list(nat*Z);
 wrp_max_nodes:list wr_max_node;wrp_exponential:floating_operation;wrp_terms:list wr_term;
 wrp_sum_nodes:list ordered_float_node;wrp_max_root:nat;wrp_sum_root:nat;
 wrp_finish:list structured_instruction;wrp_element:list structured_instruction;wrp_out_base:nat}.
Definition wr_lanes_of syntax:=List.length(wf_arguments syntax)/2.
Definition wr_make_plan syntax:option wr_plan:=
 let lanes:=wr_lanes_of syntax in let levels:=Nat.log2 lanes in
 let split:=if Nat.eqb lanes 1 then Some(0,List.length(wf_body syntax))else wr_split lanes syntax in
 let tail:=wf_tail syntax in
 let max_part:=firstn(4*(lanes-1))tail in
 let term_part:=firstn(3*lanes)(skipn(4*(lanes-1))tail) in
 let sum_part:=firstn(lanes-1)(skipn(4*(lanes-1)+3*lanes)tail) in
 let rest:=skipn(4*(lanes-1)+3*lanes+(lanes-1))tail in
 match split,wr_decode_max lanes max_part,wr_decode_terms lanes term_part,wf_decode_nodes sum_part with
 | Some(shared,size),Some max_nodes,Some(terms,Some exponential),Some sum_nodes=>
   let max_root:=if Nat.eqb lanes 1 then nth 0(wf_results syntax)0 else wmn_result(last max_nodes
    {|wmn_greater:=0;wmn_unordered:=0;wmn_ordered:=0;wmn_result:=0;wmn_left:=0;wmn_right:=0|}) in
   let sum_root:=if Nat.eqb lanes 1 then wrt_term(nth 0 terms wr_default_term)else ordered_node_result(last sum_nodes
    {|ordered_node_result:=0;ordered_node_left:=0;ordered_node_right:=0|}) in
   let finish:=wr_take_finish(max_root::sum_root::runtime_prefix_result_ids(wf_root syntax))rest in
   let element:=skipn(List.length finish)rest in
   match wr_index_base element(wf_index syntax)(wf_column syntax)with
   | Some out_base=>Some{|wrp_levels:=levels;wrp_shared:=shared;wrp_size:=size;
     wrp_captures:=if Nat.eqb lanes 1 then[]else wr_make_captures lanes syntax shared size;
     wrp_max_nodes:=max_nodes;wrp_exponential:=exponential;wrp_terms:=terms;wrp_sum_nodes:=sum_nodes;
     wrp_max_root:=max_root;wrp_sum_root:=sum_root;wrp_finish:=finish;wrp_element:=element;wrp_out_base:=out_base|}
   | None=>None end
 | _,_,_,_=>None end.

Section SourceCheck.
Variable syntax:warp_fold_syntax.
Variable plan:wr_plan.
Notation levels:=(wrp_levels plan).
Notation lanes:=(warp_row_width(wrp_levels plan)).
Notation shared:=(wrp_shared plan).
Notation size:=(wrp_size plan).
Notation captures:=(wrp_captures plan).
Notation max_nodes:=(wrp_max_nodes plan).
Notation exponential:=(wrp_exponential plan).
Notation terms:=(wrp_terms plan).
Notation sum_nodes:=(wrp_sum_nodes plan).
Notation max_root:=(wrp_max_root plan).
Notation sum_root:=(wrp_sum_root plan).
Notation finish:=(wrp_finish plan).
Notation element:=(wrp_element plan).
Notation out_base:=(wrp_out_base plan).
Notation root_ids:=(runtime_prefix_result_ids(wf_root syntax)).
Notation stats:=(wr_stats max_nodes exponential terms sum_nodes max_root).
Notation finish_ids:=(wr_finish_ids finish).
Notation results:=(wf_results syntax).

Definition wr_tail_checkb:=
 wf_instructions_eqb(wf_tail syntax)(stats++finish++element)&&
 Nat.eqb(List.length results)(2*lanes)&&Nat.eqb(List.length terms)lanes&&
 forallb(fun lane=>Nat.eqb(wrt_max(nth lane terms wr_default_term))(nth lane results 0)&&
  Nat.eqb(wrt_sum(nth lane terms wr_default_term))(nth(lanes+lane)results 0))(seq 0 lanes)&&
 negb(floating_operation_hardware exponential)&&
 wr_tree_rootb levels(firstn lanes results)(map wr_max_triple max_nodes)max_root&&
 wr_tree_rootb levels(map wrt_term terms)sum_nodes sum_root&&
 forallb wf_pureb stats&&forallb wr_f32_instructionb finish&&
 forallb(fun id=>wf_inb id finish_ids||Nat.eqb id max_root||Nat.eqb id sum_root||wf_inb id root_ids)(wf_segment_names finish)&&
 readonly_prefix_checkb element&&forallb warp_fold_straightb element&&
 forallb(fun id=>wf_inb id(runtime_prefix_result_ids element)||wf_inb id finish_ids||Nat.eqb id max_root||Nat.eqb id sum_root||
  (negb(wf_inb id results)&&negb(wf_inb id(runtime_prefix_result_ids stats))))(wf_segment_names element)&&
 mapping_ids_distinctb(max_root::sum_root::finish_ids)&&
 (wf_inb max_root results||wf_inb max_root(runtime_prefix_result_ids stats))&&
 (wf_inb sum_root results||wf_inb sum_root(runtime_prefix_result_ids stats))&&
 forallb(fun id=>negb(wf_inb id results)&&negb(wf_inb id(runtime_prefix_result_ids stats))&&negb(wf_inb id root_ids))finish_ids.
Lemma wf_instructions_eqb_spec:forall first second,wf_instructions_eqb first second=true->first=second.
Proof. intros first second;unfold wf_instructions_eqb;destruct(list_eq_dec _ _ _);congruence. Qed.
Theorem wr_tail_checkb_sound:wr_tail_checkb=true->
 wr_tail_facts levels syntax max_nodes exponential terms sum_nodes max_root sum_root finish element root_ids.
Proof.
 intros Checked;unfold wr_tail_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[Split Results]TermsLength]Inputs]Software]MaxTree]SumTree]StatsPure]FinishF32]FinishSupport]ElementReadonly]ElementStraight]ElementSupport]Distinct]MaxDefined]SumDefined]FinishFresh].
 constructor.
 - apply wf_instructions_eqb_spec;exact Split.
 - apply Nat.eqb_eq;exact Results.
 - apply Nat.eqb_eq;exact TermsLength.
 - intros lane Lane;rewrite forallb_forall in Inputs;specialize(Inputs lane ltac:(apply in_seq;lia)).
   apply Bool.andb_true_iff in Inputs as[Max Sum];apply Nat.eqb_eq in Max,Sum;split;assumption.
 - apply Bool.negb_true_iff;exact Software.
 - exact MaxTree.
 - exact SumTree.
 - exact StatsPure.
 - exact FinishF32.
 - intros id Member;rewrite forallb_forall in FinishSupport;specialize(FinishSupport id Member).
   repeat rewrite Bool.orb_true_iff in FinishSupport.
   destruct FinishSupport as[[[Finish|Max]|Sum]|Root];
   [left;apply wf_inb_spec;exact Finish|right;left;apply Nat.eqb_eq;exact Max|
    right;right;left;apply Nat.eqb_eq;exact Sum|right;right;right;apply wf_inb_spec;exact Root].
 - exact ElementReadonly.
 - exact ElementStraight.
 - intros id Member;rewrite forallb_forall in ElementSupport;specialize(ElementSupport id Member).
   repeat rewrite Bool.orb_true_iff in ElementSupport.
   destruct ElementSupport as[[[[Result|Finish]|Max]|Sum]|Other].
   + left;apply wf_inb_spec;exact Result.
   + right;left;apply wf_inb_spec;exact Finish.
   + right;right;left;apply Nat.eqb_eq;exact Max.
   + right;right;right;left;apply Nat.eqb_eq;exact Sum.
   + right;right;right;right;apply Bool.andb_true_iff in Other as[NotOut NotStat].
     split;apply wf_inb_false,Bool.negb_true_iff;assumption.
 - apply mapping_ids_distinctb_spec;exact Distinct.
 - apply Bool.orb_true_iff in MaxDefined as[Out|Stat];[left|right];apply wf_inb_spec;assumption.
 - apply Bool.orb_true_iff in SumDefined as[Out|Stat];[left|right];apply wf_inb_spec;assumption.
 - intros id Member;rewrite forallb_forall in FinishFresh;specialize(FinishFresh id Member).
   repeat rewrite Bool.andb_true_iff in FinishFresh;destruct FinishFresh as[[NotOut NotStat]NotRoot].
   split;[|split];apply wf_inb_false,Bool.negb_true_iff;assumption.
Qed.

Definition wr_index_instructionb instruction:=match instruction with
 | ScalarInstruction result operation[base;column]=>Nat.eqb result(wf_index syntax)&&Nat.eqb base out_base&&
   Nat.eqb column(wf_column syntax)&&
   match scalar_instruction operation,scalar_result operation with Binary Add,Index=>true|_,_=>false end
 | _=>false end.
Definition wr_source_checkb:=
 Nat.eqb(Nat.pow 2 levels)(wr_lanes_of syntax)&&
 wr_fold_checkb lanes syntax 2 shared size captures&&wr_tail_checkb&&
 Nat.eqb(List.length(wf_initial syntax))(lanes*2)&&
 forallb(fun lane=>forallb(fun position=>Nat.eqb(nth position(wf_initial syntax)0)(nth(lanes*(position/lanes))(wf_initial syntax)0))
  (wr_positions lanes 2 lane))(seq 0 lanes)&&
 (wf_inb(wf_value syntax)(runtime_prefix_result_ids element)||wf_inb(wf_value syntax)finish_ids||
  Nat.eqb(wf_value syntax)max_root||Nat.eqb(wf_value syntax)sum_root)&&
 existsb wr_index_instructionb element&&wf_inb(wf_index syntax)(runtime_prefix_result_ids element)&&
 negb(wf_inb out_base results)&&negb(wf_inb out_base(runtime_prefix_result_ids(wf_tail syntax)))&&
 negb(wf_inb(wf_column syntax)results)&&negb(wf_inb(wf_column syntax)(runtime_prefix_result_ids(wf_tail syntax)))&&
 negb(wf_inb(wf_view syntax)results)&&negb(wf_inb(wf_view syntax)(runtime_prefix_result_ids(wf_tail syntax)))&&
 forallb(fun id=>negb(wf_inb id results)&&negb(wf_inb id(runtime_prefix_result_ids(wf_tail syntax))))(readonly_prefix_views element)&&
 match wf_column_prefix syntax with[]=>true|_=>false end.
Theorem wr_source_checkb_sound:wr_source_checkb=true->
 wr_source_facts levels syntax shared size captures max_nodes exponential terms sum_nodes max_root sum_root finish element out_base.
Proof.
 intros Checked;unfold wr_source_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[Width Fold]Tail]Initial]Seeds]Value]Index]IndexResult]BaseOut]BaseTail]ColumnOut]ColumnTail]ViewOut]ViewTail]Views]Column].
 constructor.
 - apply wr_fold_checkb_sound;exact Fold.
 - apply wr_tail_checkb_sound;exact Tail.
 - apply Nat.eqb_eq;exact Initial.
 - intros lane position Lane Member;rewrite forallb_forall in Seeds;specialize(Seeds lane ltac:(apply in_seq;lia)).
   rewrite forallb_forall in Seeds;apply Nat.eqb_eq,Seeds,Member.
 - repeat rewrite Bool.orb_true_iff in Value;destruct Value as[[[Result|Finish]|Max]|Sum].
   + left;apply wf_inb_spec;exact Result.
   + right;left;apply wf_inb_spec;exact Finish.
   + right;right;left;apply Nat.eqb_eq;exact Max.
   + right;right;right;apply Nat.eqb_eq;exact Sum.
 - apply existsb_exists in Index as[instruction[Member Checked]].
   destruct instruction as[result operation[|base[|column[|]]]| | | | | | | | | | |];cbn in Checked;try discriminate.
   repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[Result Base]Same]Kind].
   apply Nat.eqb_eq in Result,Base,Same;subst.
   exists operation;split;[exact Member|].
   destruct(scalar_instruction operation)as[bits|opcode|predicate|cast| |name];try discriminate;destruct opcode;try discriminate;
   destruct(scalar_result operation);try discriminate;auto.
 - apply wf_inb_spec;exact IndexResult.
 - split;apply wf_inb_false,Bool.negb_true_iff;assumption.
 - split;apply wf_inb_false,Bool.negb_true_iff;assumption.
 - split;apply wf_inb_false,Bool.negb_true_iff;assumption.
 - intros id Member;rewrite forallb_forall in Views;specialize(Views id Member).
   apply Bool.andb_true_iff in Views as[NotOut NotTail];split;apply wf_inb_false,Bool.negb_true_iff;assumption.
 - destruct(wf_column_prefix syntax);[reflexivity|discriminate].
Qed.
End SourceCheck.

Section KernelCheck.
Variable syntax:warp_fold_syntax.
Variable plan:wr_plan.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count:Z.
Notation levels:=(wrp_levels plan).
Notation lanes:=(warp_row_width(wrp_levels plan)).
Notation shared:=(wrp_shared plan).
Notation size:=(wrp_size plan).
Notation captures:=(wrp_captures plan).
Notation element:=(wrp_element plan).
Notation out_base:=(wrp_out_base plan).
Notation fold_views:=(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0)).
Notation frame_support:=(wr_frame_support lanes syntax 2 shared size).
Notation lane_region:=(wr_lane_region lanes syntax 2 shared size).

Definition wr_out_base_instructionb instruction:=match instruction with
 | ScalarInstruction result operation[row;cols]=>Nat.eqb result out_base&&Nat.eqb row(wf_row syntax)&&Nat.eqb cols(wf_columns syntax)&&
   match scalar_instruction operation,scalar_result operation with Binary Mul,Index=>true|_,_=>false end
 | _=>false end.
Definition wr_capture_rootb(capture:nat*Z):=match wf_root_index_value(wf_root syntax)(fst capture)with
 | Some raw=>subgroup_source_has_constant(wf_root syntax)(fst capture)Index raw&&Z.leb 0 raw&&Z.ltb raw 4611686018427387904
 | None=>false end.
Definition wr_capture_laneb lane id:=forallb(fun capture=>
 if Nat.eqb(fst capture)(wr_rename lanes syntax shared size lane id)then
 match wf_root_index_value(wf_root syntax)(fst capture)with
 | Some raw0=>subgroup_source_has_constant(wf_root syntax)(fst capture)Index raw0&&
   subgroup_source_has_constant(wf_root syntax)id Index(raw0+snd capture*Z.of_nat lane)&&Z.leb 0 raw0&&Z.ltb raw0 4611686018427387904
 | None=>false end else true)captures.
Definition wr_frame_checkb:=match certify_scoped_structured_region frame_support(fun id=>id)lane_region lane_region with
 | Some _=>true|None=>false end.
Definition wr_kernel_checkb:=
 Nat.leb levels 5&&
 forallb wf_constantb(wf_root syntax)&&forallb wf_pureb(wf_row_prefix syntax)&&
 subgroup_source_has_constant(wf_root syntax)(wf_zero syntax)Index 0&&
 subgroup_source_has_constant(wf_root syntax)(wf_one syntax)Index 1&&
 subgroup_source_has_constant(wf_root syntax)(wf_columns syntax)Index columns&&Z.ltb 0 columns&&Z.ltb columns 2147483648&&
 Nat.eqb(Z.to_nat columns mod lanes)0&&
 subgroup_source_has_constant(wf_root syntax)(wf_count syntax)Index count&&Z.leb 0 count&&Z.ltb count 2147483648&&
 existsb wr_out_base_instructionb(wf_row_prefix syntax)&&
 mapping_ids_distinctb(map fst captures)&&forallb wr_capture_rootb captures&&
 forallb(fun lane=>forallb(wr_capture_laneb lane)(wr_support lanes syntax shared size lane))(seq 0 lanes)&&
 forallb(fun family=>wf_inb(nth(lanes*family)(wf_initial syntax)0)(runtime_prefix_result_ids(wf_root syntax)))(seq 0 2)&&
 subgroup_caller_fp32_viewb parameters(wf_view syntax)&&
 match nth_error parameters out_position with Some(id,_)=>Nat.eqb id(wf_view syntax)|None=>false end&&
 subgroup_parameter_read_views_checkb parameters out_position fold_views&&
 subgroup_parameter_read_views_checkb parameters out_position(readonly_prefix_views element)&&
 forallb(fun id=>wf_scopeb syntax captures id&&negb(Nat.eqb id(wf_induction syntax)))fold_views&&
 wr_frame_checkb&&negb(wf_inb(wf_column syntax)frame_support).
Theorem wr_kernel_checkb_sound:wr_kernel_checkb=true->
 wr_kernel_facts levels syntax shared size captures element out_base parameters out_position columns count.
Proof.
 intros Checked;unfold wr_kernel_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[[[[[[Levels Root]Row]Zero]One]Columns]ColumnsLow]ColumnsHigh]Whole]Count]CountLow]CountHigh]Base]Names]CaptureRoots]CaptureLanes]Seeds]View]Position]Inputs]ElementInputs]Views]Frame]FrameColumn].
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
 - apply subgroup_source_has_constant_checked;exact Count.
 - apply Z.leb_le in CountLow;apply Z.ltb_lt in CountHigh;lia.
 - apply existsb_exists in Base as[instruction[Member Checked]].
   destruct instruction as[result operation[|row[|cols[|]]]| | | | | | | | | | |];cbn in Checked;try discriminate.
   repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[Result Same]Cols]Kind].
   apply Nat.eqb_eq in Result,Same,Cols;subst.
   exists operation;split;[exact Member|].
   destruct(scalar_instruction operation)as[bits|opcode|predicate|cast| |name];try discriminate;destruct opcode;try discriminate;
   destruct(scalar_result operation);try discriminate;auto.
 - apply mapping_ids_distinctb_spec;exact Names.
 - intros capture Member;rewrite forallb_forall in CaptureRoots;specialize(CaptureRoots capture Member).
   unfold wr_capture_rootb in CaptureRoots.
   destruct(wf_root_index_value(wf_root syntax)(fst capture))as[raw|];[|discriminate].
   repeat rewrite Bool.andb_true_iff in CaptureRoots;destruct CaptureRoots as[[Constant Low]High].
   exists raw;split;[apply subgroup_source_has_constant_checked;exact Constant|apply Z.leb_le in Low;apply Z.ltb_lt in High;lia].
 - intros lane id scale Lane Member Capture.
   rewrite forallb_forall in CaptureLanes;specialize(CaptureLanes lane ltac:(apply in_seq;lia)).
   rewrite forallb_forall in CaptureLanes;specialize(CaptureLanes id Member).
   unfold wr_capture_laneb in CaptureLanes;rewrite forallb_forall in CaptureLanes;specialize(CaptureLanes _ Capture).
   cbn[fst snd]in CaptureLanes;rewrite Nat.eqb_refl in CaptureLanes.
   destruct(wf_root_index_value(wf_root syntax)(wr_rename lanes syntax shared size lane id))as[raw0|];[|discriminate].
   repeat rewrite Bool.andb_true_iff in CaptureLanes;destruct CaptureLanes as[[[First Second]Low]High].
   exists raw0;split;[apply subgroup_source_has_constant_checked;exact First|split;
    [apply subgroup_source_has_constant_checked;exact Second|apply Z.leb_le in Low;apply Z.ltb_lt in High;lia]].
 - intros family Family;rewrite forallb_forall in Seeds;apply wf_inb_spec,Seeds,in_seq;lia.
 - exact View.
 - exact Position.
 - exact Inputs.
 - exact ElementInputs.
 - intros id Member;rewrite forallb_forall in Views;specialize(Views id Member).
   apply Bool.andb_true_iff in Views as[Scope Induction].
   split;[apply(wf_scopeb_sound syntax captures);exact Scope|apply Bool.negb_true_iff,Nat.eqb_neq in Induction;exact Induction].
 - unfold wr_frame_checkb in Frame.
   destruct(certify_scoped_structured_region frame_support(fun id=>id)lane_region lane_region)as[Proof|];[exact Proof|discriminate].
 - apply wf_inb_false,Bool.negb_true_iff;exact FrameColumn.
Qed.
End KernelCheck.
