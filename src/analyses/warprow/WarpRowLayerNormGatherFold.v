(** Source lane folds of the gathered row LayerNorm. Component [j] of step
    [k] computes its flat index [base + k*pitch + j], runs its copy of the
    element code (WarpRowLayerNormGatherElement) and folds the element word
    into its carry: the first fold adds it, the second adds its centered
    square. The word and closed-form helpers are WarpRowLayerNormFold's. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes
 RuntimeStructured StructuredIR StaticStructured FloatingValue FloatingOps FloatingBits RuntimeMemory NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext MemoryEquivalence Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import StructuredBindingFrame RuntimeResultReadFrames ParallelCoordinateExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport ReadonlyPairedCarriedLoops.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldLoop WarpFoldBindings WarpFoldSyntax
 WarpFoldFoldRun WarpFoldEvent WarpFoldKernelWrites.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowTailRun WarpRowSingleFold WarpRowLayerNormWords WarpRowLayerNormFold
 WarpRowLayerNormGatherElement.
Import ListNotations.
Open Scope Z_scope.

Record rlgf_component:={gfc_index:nat;gfc_add:scalar_operation;gfc_column:nat;gfc_code:list structured_instruction;
 gfc_value:nat;gfc_carry:nat;gfc_first:nat;gfc_second:nat;gfc_result:nat}.
Definition rlgf_default_component:={|gfc_index:=0;gfc_add:={|scalar_instruction:=Binary Add;scalar_operands:=[];scalar_result:=Index;
 scalar_properties:=[]|};gfc_column:=0;gfc_code:=[];gfc_value:=0;gfc_carry:=0;gfc_first:=0;gfc_second:=0;gfc_result:=0|}%nat.
Definition rlgf_word_code kind multiply(mean:nat)c:=match kind with
 | RlnSum=>[FloatingInstruction(gfc_result c)wr_add_operation[gfc_carry c;gfc_value c]]
 | RlnSquares=>[FloatingInstruction(gfc_first c)wr_subtract_operation[gfc_value c;mean];
   FloatingInstruction(gfc_second c)multiply[gfc_first c;gfc_first c];
   FloatingInstruction(gfc_result c)wr_add_operation[gfc_carry c;gfc_second c]] end.
Definition rlgf_index_instruction s c:=ScalarInstruction(gfc_index c)(gfc_add c)[ws_step_base s;gfc_column c].
Definition rlgf_component_code kind multiply mean s c:=
 rlgf_index_instruction s c::gfc_code c++rlgf_word_code kind multiply mean c.
Definition rlgf_body_code kind multiply mean s comps:=
 wrs_shared_code s++flat_map(rlgf_component_code kind multiply mean s)comps.

Section Closed.
Variable kind:rlnf_kind.
Variable multiply:floating_operation.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Variable root:runtime_environment.
Variable element:rlge_element.
Variable base pitch mean:Z.
Definition rlgf_lane_step(lane index:nat)(carry:Z):=rlnf_step_word kind multiply mean carry
 (rlge_word cfg context snapshot root element(base+Z.of_nat index*pitch+Z.of_nat lane)).
Definition rlgf_fold_update(lanes:nat)(index:nat)(words:list Z):=
 map(fun lane=>rlgf_lane_step lane index(nth lane words 0))(seq 0 lanes).
Definition rlgf_lane_words lane count(seed:Z):=fold_left(fun carry index=>rlgf_lane_step lane index carry)(seq 0 count)seed.
Lemma rlgf_fold_update_nth:forall lanes items start lane,(lane<lanes)%nat->
 nth lane(fold_left(fun words index=>rlgf_fold_update lanes index words)items start)0=
 fold_left(fun carry index=>rlgf_lane_step lane index carry)items(nth lane start 0).
Proof.
 intros lanes items;induction items as[|index rest IH];intros start lane Lane;cbn;[reflexivity|].
 rewrite IH by exact Lane;f_equal;unfold rlgf_fold_update;rewrite wrs_nth_map_seq by exact Lane;reflexivity.
Qed.
End Closed.

Record rlgf_fold_facts kind multiply(maximum:nat)(element:rlge_element)(syntax:warp_fold_syntax)s(comps:list rlgf_component):Prop:={
 rlgff_body:wf_body syntax=rlgf_body_code kind multiply maximum s comps;
 rlgff_induction:ws_induction s=wf_induction syntax;
 rlgff_arguments:wf_arguments syntax=map gfc_carry comps;
 rlgff_yields:wf_yields syntax=map gfc_result comps;
 rlgff_types:wf_types syntax=repeat warp_fold_f32(List.length comps);
 rlgff_mul:scalar_instruction(ws_mul s)=Binary Mul /\scalar_result(ws_mul s)=Index;
 rlgff_add:scalar_instruction(ws_base_add s)=Binary Add /\scalar_result(ws_base_add s)=Index;
 rlgff_component_add:Forall(fun c=>scalar_instruction(gfc_add c)=Binary Add /\scalar_result(gfc_add c)=Index)comps;
 rlgff_copies:Forall(fun c=>rlge_copyb element(gfc_code c)(gfc_index c)(gfc_value c)=true)comps;
 rlgff_software:kind=RlnSquares->floating_operation_hardware multiply=false /\
  floating_operation_result multiply=FloatingType Binary32;
 rlgff_readonly:readonly_prefix_checkb(wf_body syntax)=true;
 rlgff_views:rlge_views_withinb element(wf_body syntax)=true}.

Lemma rlgf_skipn_nth:forall A(items:list A)position default,(position<List.length items)%nat->
 skipn position items=nth position items default::skipn(S position)items.
Proof.
 intros A items;induction items as[|item rest IH];intros position default Position;cbn in Position;[lia|].
 destruct position as[|position];[reflexivity|cbn;apply IH;lia].
Qed.

Section Fold.
Variable kind:rlnf_kind.
Variable multiply:floating_operation.
Variable maximum:nat.
Variable element:rlge_element.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable comps:list rlgf_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Variable root:runtime_environment.
Hypothesis canonical:rlge_canonical element.
Hypothesis facts:rlgf_fold_facts kind multiply maximum element syntax s comps.
Notation lanes:=(List.length comps).

Lemma rlgf_body_member:forall c instruction,In c comps->In instruction(rlgf_component_code kind multiply maximum s c)->
 In instruction(wf_body syntax).
Proof.
 intros c instruction Member Inside;rewrite(rlgff_body _ _ _ _ _ _ _ facts);unfold rlgf_body_code;apply in_or_app;right.
 apply in_flat_map;exists c;split;assumption.
Qed.
Lemma rlgf_body_straight:forallb warp_fold_straightb(wf_body syntax)=true.
Proof.
 rewrite(rlgff_body _ _ _ _ _ _ _ facts);unfold rlgf_body_code;rewrite forallb_app;apply Bool.andb_true_iff;split;[reflexivity|].
 apply forallb_forall;intros instruction Member;apply in_flat_map in Member as[c[Comp Inside]].
 pose proof(rlgff_copies _ _ _ _ _ _ _ facts)as Copies;rewrite Forall_forall in Copies.
 pose proof(rlge_copy_straight _ _ _ _(Copies c Comp))as Straight.
 unfold rlgf_component_code in Inside;destruct Inside as[<-|Inside];[reflexivity|].
 apply in_app_or in Inside as[Code|Word];[rewrite forallb_forall in Straight;apply Straight;exact Code|].
 destruct kind;cbn in Word;repeat destruct Word as[<-|Word];try reflexivity;contradiction.
Qed.
Lemma rlgf_body_split:forall lane,(lane<lanes)%nat->
 wf_body syntax=(wrs_shared_code s++flat_map(rlgf_component_code kind multiply maximum s)(firstn lane comps))++
  [rlgf_index_instruction s(nth lane comps rlgf_default_component)]++
  (gfc_code(nth lane comps rlgf_default_component)++
   (rlgf_word_code kind multiply maximum(nth lane comps rlgf_default_component)++
    flat_map(rlgf_component_code kind multiply maximum s)(skipn(S lane)comps))).
Proof.
 intros lane Lane;rewrite(rlgff_body _ _ _ _ _ _ _ facts);unfold rlgf_body_code.
 rewrite <-(firstn_skipn lane comps)at 1.
 rewrite(rlgf_skipn_nth _ comps lane rlgf_default_component Lane),flat_map_app;cbn[flat_map].
 unfold rlgf_component_code;rewrite <-!app_assoc;cbn[app];rewrite <-!app_assoc;reflexivity.
Qed.

Theorem rlgf_iteration:forall parent iv carried next final fuel memory base pitch mword,
 check_execution_context Index64 context=Returned tt->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 (forall lane,(lane<lanes)%nat->parent(gfc_column(nth lane comps rlgf_default_component))=Some(ScalarBinding(Bits Index(Z.of_nat lane))))->
 (kind=RlnSquares->parent maximum=Some(warp_fold_decode mword))->
 (forall id,In id(rlge_free element)->parent id=root id /\root id<>None)->
 (forall id binding view,In id(readonly_prefix_views(rlge_code element))->root id=Some binding->
  runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 0<=iv<4611686018427387904->0<=base->0<=pitch->base+iv*pitch+Z.of_nat lanes<4611686018427387904->
 runtime_arguments_check Index64(wf_types syntax)carried=true->
 bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  (fun local=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)local memory)=
  Returned(next,final)->
 final=memory /\
 warp_fold_encodes next=map(fun lane=>rlnf_step_word kind multiply mword(nth lane(warp_fold_encodes carried)0)
  (rlge_word cfg context snapshot root element(base+iv*pitch+Z.of_nat lane)))(seq 0 lanes).
Proof.
 intros parent iv carried next final fuel memory base pitch mword Context Pitch Base Columns Maximum FreeRoot RootViews
  IvLow BaseLow PitchLow Range Typed Run.
 destruct(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  as[entry| | | |]eqn:Entry;cbn[bind_execution]in Run;try discriminate.
 unfold wf_fold_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Yield]]]].
 destruct(warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield)as[Lookup[FinalState NextTyped]];subst final.
 pose proof rlgf_body_straight as Straight.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Prefix)as[StateMemory[Fresh[Kept _]]];subst state.
 split;[reflexivity|].
 assert(EntryKept:forall id value,parent id=Some value->entry id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 assert(EntryFree:forall id,In id(rlge_free element)->entry id=root id).
 { intros id Member;destruct(FreeRoot id Member)as[Same Bound].
   destruct(root id)as[v|]eqn:V;[|contradiction];apply EntryKept;exact Same. }
 assert(Views:prefix_load_allocations_agree(wf_body syntax)entry memory snapshot).
 { intros id found layout Member Known Layout.
   pose proof(rlge_views_within _ _ _(rlgff_views _ _ _ _ _ _ _ facts)Member)as Canonical.
   rewrite(EntryFree id(rlgec_views _ canonical id Canonical))in Known.
   exact(RootViews id found layout Canonical Known Layout). }
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _(rlgff_readonly _ _ _ _ _ _ _ facts)Views Prefix)
  as[_ SnapshotPrefix].
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ entry snapshot local snapshot
  (wr_straight_readonly _ Straight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ SnapshotPrefix))as[_[_ RunFacts]].
 rewrite Forall_forall in RunFacts.
 assert(Kept':forall id value,parent id=Some value->local id=Some value)by(intros;apply Kept,EntryKept;assumption).
 assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value)by exact wrs_small.
 assert(Induction:local(ws_induction s)=Some(ScalarBinding(Bits Index iv))).
 { rewrite(rlgff_induction _ _ _ _ _ _ _ facts);apply Kept.
   rewrite(warp_fold_bind_lookup _ _ _ _ Entry 0 _ _ eq_refl eq_refl),Small by nia;reflexivity. }
 assert(SharedMember:forall instruction,In instruction(wrs_shared_code s)->In instruction(wf_body syntax)).
 { intros instruction Member;rewrite(rlgff_body _ _ _ _ _ _ _ facts);unfold rlgf_body_code;apply in_or_app;left;exact Member. }
 destruct(proj1(RunFacts _(SharedMember _(or_introl eq_refl))))as[ovalues[ovalue[OArgs[OEval OBound]]]].
 cbn[lookup_scalars]in OArgs;rewrite Induction,(Kept' _ _ Pitch)in OArgs;cbn[bind_execution]in OArgs;injection OArgs as <-.
 destruct(rlgff_mul _ _ _ _ _ _ _ facts)as[MulOp MulResult].
 rewrite(wf_mul_value _ _ _ _ MulOp MulResult OEval),Small in OBound by nia.
 destruct(proj1(RunFacts _(SharedMember _(or_intror(or_introl eq_refl)))))as[bvalues[bvalue[BArgs[BEval BBound]]]].
 cbn[lookup_scalars]in BArgs;rewrite(Kept' _ _ Base),OBound in BArgs;cbn[bind_execution]in BArgs;injection BArgs as <-.
 destruct(rlgff_add _ _ _ _ _ _ _ facts)as[AddOp AddResult].
 rewrite(wf_index_add_value _ _ _ _ AddOp AddResult BEval),Small in BBound by nia.
 assert(Carried:forall lane,(lane<lanes)%nat->
  local(gfc_carry(nth lane comps rlgf_default_component))=Some(nth lane carried(ScalarBinding(Poison Index)))).
 { intros lane Lane;apply Kept.
   apply(warp_fold_bind_lookup _ _ _ _ Entry(S lane)).
   - cbn;rewrite(rlgff_arguments _ _ _ _ _ _ _ facts),nth_error_map.
     rewrite(nth_error_nth' comps rlgf_default_component Lane);reflexivity.
   - cbn;apply nth_error_nth';rewrite(warp_fold_arguments_length _ _ _ Typed),(rlgff_types _ _ _ _ _ _ _ facts),repeat_length;exact Lane. }
 assert(CarriedLength:List.length carried=lanes)
  by(rewrite(warp_fold_arguments_length _ _ _ Typed),(rlgff_types _ _ _ _ _ _ _ facts),repeat_length;reflexivity).
 assert(Word:forall lane,(lane<lanes)%nat->
  local(gfc_result(nth lane comps rlgf_default_component))=Some(warp_fold_decode(rlnf_step_word kind multiply mword
   (nth lane(warp_fold_encodes carried)0)(rlge_word cfg context snapshot root element(base+iv*pitch+Z.of_nat lane))))).
 { intros lane Lane;pose proof(Columns lane Lane)as Col;pose proof(Carried lane Lane)as CarriedLane.
   set(c:=nth lane comps rlgf_default_component)in *.
   assert(Member:In c comps)by(apply nth_In;exact Lane).
   assert(Fact:forall instruction,In instruction(rlgf_component_code kind multiply maximum s c)->
    complete_readonly_fact Index64 cfg context snapshot local instruction).
   { intros instruction Inside;apply RunFacts,(rlgf_body_member c);assumption. }
   destruct(proj1(Fact _(or_introl eq_refl)))as[ivalues[ivalue[IArgs[IEval IBound]]]].
   cbn[lookup_scalars]in IArgs;rewrite BBound,(Kept' _ _ Col)in IArgs;cbn[bind_execution]in IArgs.
   injection IArgs as <-.
   pose proof(rlgff_component_add _ _ _ _ _ _ _ facts)as Adds;rewrite Forall_forall in Adds.
   destruct(Adds c Member)as[COp CResult].
   rewrite(wf_index_add_value _ _ _ _ COp CResult IEval),Small in IBound by nia.
   (* The copy of the element code, from the snapshot run of the body. *)
   pose proof(rlgf_body_split lane Lane)as Split;fold c in Split.
   pose proof Straight as Parts;rewrite Split in Parts.
   rewrite forallb_app in Parts;apply Bool.andb_true_iff in Parts as[SharedStraight Parts].
   rewrite forallb_app in Parts;apply Bool.andb_true_iff in Parts as[IndexStraight Parts].
   rewrite forallb_app in Parts;apply Bool.andb_true_iff in Parts as[CodeStraight _].
   rewrite Split in SnapshotPrefix.
   destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ SnapshotPrefix)as[f1[env1[m1[Run1 Rest1]]]].
   destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Rest1)as[f2[env2[m2[IndexRun Rest2]]]].
   destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Rest2)as[f3[env3[m3[CodeRun Rest3]]]].
   destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ SharedStraight Run1)as[M1[_[Kept1 _]]];subst m1.
   destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ IndexStraight IndexRun)as[M2[_[Kept2 _]]];subst m2.
   pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ CodeRun)as Kept3.
   pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Rest3)as Kept4.
   assert(IndexValue:env2(gfc_index c)=Some(ScalarBinding(Bits Index(base+iv*pitch+Z.of_nat lane)))).
   { pose proof(warp_fold_prefix_bound _ _ _ _ _ _ _ _ _ _ IndexStraight IndexRun(gfc_index c)
      ltac:(cbn;left;reflexivity))as Bound.
     destruct(env2(gfc_index c))as[v|]eqn:V;[|contradiction].
     rewrite(Kept4 _ _(Kept3 _ _ V))in IBound;exact IBound. }
   assert(FreeEnv:forall id,In id(rlge_free element)->env2 id=root id).
   { intros id Free;rewrite <-(EntryFree id Free).
     destruct(entry id)as[v|]eqn:V;[apply Kept2,Kept1,V|].
     exfalso;rewrite(EntryFree id Free)in V;exact(proj2(FreeRoot id Free)V). }
   pose proof(rlgff_copies _ _ _ _ _ _ _ facts)as Copies;rewrite Forall_forall in Copies.
   destruct(rlge_copy_run element(gfc_code c)(gfc_index c)(gfc_value c)cfg context snapshot root env2 env3 f2 f3 m3
    (base+iv*pitch+Z.of_nat lane)canonical(Copies c Member)Context IndexValue FreeEnv CodeRun)as[_ Value].
   assert(Loaded:local(gfc_value c)=Some(warp_fold_decode(rlge_word cfg context snapshot root element(base+iv*pitch+Z.of_nat lane))))
    by(apply Kept4,Value).
   assert(WordMember:forall instruction,In instruction(rlgf_word_code kind multiply maximum c)->
    In instruction(rlgf_component_code kind multiply maximum s c)).
   { intros instruction Inside;unfold rlgf_component_code;right;apply in_or_app;right;exact Inside. }
   assert(Carry:local(gfc_carry c)=Some(warp_fold_decode(nth lane(warp_fold_encodes carried)0))).
   { rewrite CarriedLane;unfold warp_fold_encodes.
     rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
     rewrite map_nth,(warp_fold_decode_encode Index64);[reflexivity|].
     apply wrs_nth_typed;[rewrite CarriedLength,<-(rlgff_types _ _ _ _ _ _ _ facts);exact Typed|lia]. }
   unfold rlnf_step_word;rewrite wrs_decode_normal.
   destruct kind eqn:Kind.
   - apply(wr_add_sound local{|ordered_node_result:=gfc_result c;ordered_node_left:=gfc_carry c;ordered_node_right:=gfc_value c|});
      [apply(proj2(Fact _(WordMember _(or_introl eq_refl))))|exact Carry|exact Loaded].
   - destruct(rlgff_software _ _ _ _ _ _ _ facts eq_refl)as[Software ExpResult].
     assert(MaxBound:local maximum=Some(warp_fold_decode mword))by(apply Kept',Maximum;reflexivity).
     pose proof(proj2(Fact _(WordMember _(or_introl eq_refl))))as Difference.
     pose proof(proj2(Fact _(WordMember _(or_intror(or_introl eq_refl)))))as Exponential.
     pose proof(proj2(Fact _(WordMember _(or_intror(or_intror(or_introl eq_refl))))))as Sum.
     unfold floating_instruction_fact in Difference,Exponential,Sum;rewrite Software in Exponential.
     cbn[floating_operation_hardware wr_subtract_operation wr_add_operation]in Difference,Sum.
     destruct Difference as[da[dv[DA[DE DB]]]];cbn[lookup_bindings]in DA;rewrite Loaded,MaxBound in DA;
      cbn[bind_execution]in DA;injection DA as <-.
     destruct Exponential as[ea[ev[EA[EE EB]]]];cbn[lookup_bindings]in EA;rewrite DB in EA;cbn[bind_execution]in EA;injection EA as <-.
     assert(ExpWord:local(gfc_second c)=Some(warp_fold_decode(rlnf_square_word multiply mword
      (rlge_word cfg context snapshot root element(base+iv*pitch+Z.of_nat lane))))).
     { rewrite EB;unfold rlnf_square_word;rewrite(wr_eval_returned _ _ _ DE),(wr_eval_returned _ _ _ EE).
       f_equal;symmetry;eapply wr_f32_round;[exact ExpResult|exact EE]. }
     apply(wr_add_sound local{|ordered_node_result:=gfc_result c;ordered_node_left:=gfc_carry c;ordered_node_right:=gfc_second c|});
      [exact Sum|exact Carry|exact ExpWord]. }
 apply(nth_ext _ _ 0 0).
 - rewrite warp_fold_encodes_length,length_map,length_seq,(warp_fold_lookup_length _ _ _ Lookup),(rlgff_yields _ _ _ _ _ _ _ facts),length_map;reflexivity.
 - intros lane Lane;rewrite warp_fold_encodes_length,(warp_fold_lookup_length _ _ _ Lookup),(rlgff_yields _ _ _ _ _ _ _ facts),length_map in Lane.
   rewrite wrs_nth_map_seq by exact Lane.
   pose proof(warp_fold_lookup_nth _ _ _ lane Lookup ltac:(rewrite(rlgff_yields _ _ _ _ _ _ _ facts),length_map;exact Lane))as Found.
   rewrite(rlgff_yields _ _ _ _ _ _ _ facts)in Found.
   rewrite(nth_indep _ 0%nat(gfc_result rlgf_default_component))in Found by(rewrite length_map;exact Lane).
   rewrite map_nth,(Word lane Lane)in Found;injection Found as Found.
   unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))
    by(rewrite length_map,(warp_fold_lookup_length _ _ _ Lookup),(rlgff_yields _ _ _ _ _ _ _ facts),length_map;exact Lane).
   rewrite map_nth,<-Found;unfold rlnf_step_word;rewrite wrs_decode_normal;reflexivity.
Qed.
End Fold.

Section Run.
Variable kind:rlnf_kind.
Variable multiply:floating_operation.
Variable maximum:nat.
Variable element:rlge_element.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable comps:list rlgf_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Variable root:runtime_environment.
Hypothesis canonical:rlge_canonical element.
Hypothesis facts:rlgf_fold_facts kind multiply maximum element syntax s comps.
Notation lanes:=(List.length comps).

(** The whole source fold: component [j] ends with lane [j]'s closed-form word. *)
Theorem rlgf_fold_run:forall parent fuel memory local final count base pitch mword seed,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))->parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))->0<=count<4611686018427387904->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 (forall lane,(lane<lanes)%nat->parent(gfc_column(nth lane comps rlgf_default_component))=Some(ScalarBinding(Bits Index(Z.of_nat lane))))->
 (kind=RlnSquares->parent maximum=Some(warp_fold_decode mword))->
 (forall id,In id(rlge_free element)->parent id=root id /\root id<>None)->
 (forall id binding view,In id(readonly_prefix_views(rlge_code element))->root id=Some binding->
  runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 0<=base->0<=pitch->base+count*pitch+Z.of_nat lanes<4611686018427387904->
 List.length(wf_initial syntax)=lanes->
 (forall position,(position<lanes)%nat->nth position(wf_initial syntax)0%nat=nth 0(wf_initial syntax)0%nat)->
 parent(nth 0(wf_initial syntax)0%nat)=Some seed->
 eval_instruction_in_context Index64 cfg context fuel(eval_region_in_context fuel Index64 cfg context)(wf_fold_instruction syntax)
  parent memory=Returned(local,final)->
 final=memory /\exists out,bind_runtime_values parent(wf_results syntax)out=Returned local /\
 runtime_arguments_check Index64(wf_types syntax)out=true /\List.length out=lanes /\
 forall lane,(lane<lanes)%nat->nth lane(warp_fold_encodes out)0=
  rlgf_lane_words kind multiply cfg context snapshot root element base pitch mword lane(Z.to_nat count)(warp_fold_encode seed).
Proof.
 intros parent fuel memory local final count base pitch mword seed Context Zero One Count CountRange Pitch Base Columns
  Maximum FreeRoot RootViews BaseLow PitchLow Range InitialLength Initials Seed Loop.
 assert(Half:0<=count<scalar_half Index64 Index)by(change(scalar_half Index64 Index)with 9223372036854775808;lia).
 destruct(warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Zero Count One Half Loop)as[values[out[Initial[Typed[Run Bind]]]]].
 set(source_body:=fun index carried state=>bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)
    (ScalarBinding(make_bits Index64 Index index)::carried))
    (fun environment=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)environment state)).
 change(run_runtime_for fuel Index64(wf_types syntax)source_body 0 count 1 values memory=Returned(out,final))in Run.
 assert(CountNat:count=Z.of_nat(0+Z.to_nat count))by lia.
 rewrite CountNat in Run;change 0 with(Z.of_nat 0)in Run.
 destruct(wrs_loop_update fuel Index64(wf_types syntax)source_body
  (rlgf_fold_update kind multiply cfg context snapshot root element base pitch mword lanes)memory(Z.to_nat count))
  with(count:=Z.to_nat count)(start:=0%nat)(values:=values)(out:=out)(final:=final)as[Final Fold];
  [| |lia|exact Typed|exact Run|].
 - intros index carried next Index Checked Step.
   destruct(rlgf_iteration kind multiply maximum element syntax s comps cfg context snapshot root canonical facts parent(Z.of_nat index)
    carried next memory fuel memory base pitch mword Context Pitch Base Columns Maximum FreeRoot RootViews ltac:(lia)BaseLow PitchLow
    ltac:(nia)Checked Step)as[_ Words].
   rewrite Words;reflexivity.
 - intros index carried next state Step.
   unfold source_body in Step.
   destruct(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index(Z.of_nat index))::carried))
    as[entry| | | |]eqn:Entry;cbn[bind_execution]in Step;try discriminate.
   unfold wf_fold_region in Step.
   destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Step)as[remaining[env[middle[Prefix Yield]]]].
   destruct(warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield)as[_[<- _]].
   exact(proj1(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _(rlgf_body_straight kind multiply maximum element syntax s comps facts)Prefix)).
 - assert(OutTyped:runtime_arguments_check Index64(wf_types syntax)out=true)
    by(unfold run_runtime_for in Run;eapply run_typed_for_result_typed;[exact Typed|exact Run]).
   split;[exact Final|exists out;split;[exact Bind|split;[exact OutTyped|split]]].
   + rewrite(warp_fold_arguments_length _ _ _ OutTyped),(rlgff_types _ _ _ _ _ _ _ facts),repeat_length;reflexivity.
   + intros lane Lane;rewrite Fold,rlgf_fold_update_nth by exact Lane.
     unfold rlgf_lane_words;f_equal.
     assert(Length:List.length values=List.length(wf_initial syntax))by(eapply warp_fold_lookup_length;exact Initial).
     pose proof(warp_fold_lookup_nth _ _ _ lane Initial ltac:(lia))as Found.
     rewrite(Initials lane Lane),Seed in Found;injection Found as Found.
     unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
     rewrite map_nth,<-Found;reflexivity.
Qed.
End Run.
