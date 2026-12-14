(** Source lane folds for row LayerNorm. The first fold adds the input
    words; the second adds the centered square with an explicit rounded
    subtraction and multiplication. Generic loop, load and typed-binding
    helpers are reused from WarpRowSingleFold. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes
 RuntimeStructured StructuredIR StaticStructured FloatingValue FloatingOps FloatingBits RuntimeMemory NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext MemoryEquivalence Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import StructuredBindingFrame RuntimeResultReadFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport ReadonlyPairedCarriedLoops.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldLoop WarpFoldBindings WarpFoldSyntax
 WarpFoldFoldRun WarpFoldEvent WarpFoldKernelWrites.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowTailRun WarpRowSingleFold WarpRowLayerNormWords.
Import ListNotations.
Open Scope Z_scope.


Inductive rlnf_kind := RlnSum | RlnSquares.
Definition rlnf_word_code kind multiply(mean:nat)c:=match kind with
 | RlnSum=>[FloatingInstruction(wc_result c)wr_add_operation[wc_carry c;wc_value c]]
 | RlnSquares=>[FloatingInstruction(wc_first c)wr_subtract_operation[wc_value c;mean];
   FloatingInstruction(wc_second c)multiply[wc_first c;wc_first c];
   FloatingInstruction(wc_result c)wr_add_operation[wc_carry c;wc_second c]] end.
Definition rlnf_component_code kind multiply mean s c:=
 ScalarInstruction(wc_index c)(wc_add c)[ws_step_base s;wc_column c]::LoadInstruction(wc_value c)(ws_view s)[wc_index c]::
 rlnf_word_code kind multiply mean c.
Definition rlnf_body_code kind multiply mean s comps:=
 wrs_shared_code s++flat_map(rlnf_component_code kind multiply mean s)comps.
Definition rlnf_square_word multiply mean word:=
 let difference:=wr_eval wr_subtract_operation[warp_fold_decode word;warp_fold_decode mean]in
 warp_fold_encode(wr_eval multiply[difference;difference]).
Definition rlnf_step_word kind multiply mean carry word:=wrs_normal(match kind with
 | RlnSum=>wr_add_word carry word
 | RlnSquares=>wr_add_word carry(rlnf_square_word multiply mean word) end).
Lemma rlnf_normal_add : forall first second,wrs_normal(wr_add_word first second)=wr_add_word first second.
Proof.
 intros;unfold wrs_normal,wr_add_word;rewrite rln_eval_roundtrip by reflexivity;reflexivity.
Qed.
Lemma rlnf_square_correspondence : forall mean word,
 rlnf_square_word wr_multiply_operation mean word=rln_centered_square mean word.
Proof.
 intros;unfold rlnf_square_word,rln_centered_square,rln_square_word,rln_multiply_word,
  rln_subtract_word,rln_binary_word.
 rewrite rln_eval_roundtrip by reflexivity;reflexivity.
Qed.
Lemma rlnf_sum_step : forall multiply mean carry word,
 rlnf_step_word RlnSum multiply mean carry word=wr_add_word carry word.
Proof. intros;unfold rlnf_step_word;apply rlnf_normal_add. Qed.
Lemma rlnf_squares_step : forall mean carry word,
 rlnf_step_word RlnSquares wr_multiply_operation mean carry word=
 wr_add_word carry(rln_centered_square mean word).
Proof. intros;unfold rlnf_step_word;rewrite rlnf_normal_add,rlnf_square_correspondence;reflexivity. Qed.
Section Closed.
Variable kind:rlnf_kind.
Variable multiply:floating_operation.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Variable binding:runtime_binding.
Variable base pitch mean:Z.
Definition rlnf_lane_step(lane index:nat)(carry:Z):=rlnf_step_word kind multiply mean carry
 (wrs_load_word cfg context snapshot binding(base+Z.of_nat index*pitch+Z.of_nat lane)).
Definition rlnf_fold_update(lanes:nat)(index:nat)(words:list Z):=
 map(fun lane=>rlnf_lane_step lane index(nth lane words 0))(seq 0 lanes).
Definition rlnf_lane_words lane count(seed:Z):=fold_left(fun carry index=>rlnf_lane_step lane index carry)(seq 0 count)seed.
Lemma rlnf_fold_update_nth:forall lanes items start lane,(lane<lanes)%nat->
 nth lane(fold_left(fun words index=>rlnf_fold_update lanes index words)items start)0=
 fold_left(fun carry index=>rlnf_lane_step lane index carry)items(nth lane start 0).
Proof.
 intros lanes items;induction items as[|index rest IH];intros start lane Lane;cbn;[reflexivity|].
 rewrite IH by exact Lane;f_equal;unfold rlnf_fold_update;rewrite wrs_nth_map_seq by exact Lane;reflexivity.
Qed.
End Closed.

Record rlnf_fold_facts kind multiply(maximum:nat)(syntax:warp_fold_syntax)s(comps:list wrs_component):Prop:={
 rlnff_body:wf_body syntax=rlnf_body_code kind multiply maximum s comps;
 rlnff_induction:ws_induction s=wf_induction syntax;
 rlnff_arguments:wf_arguments syntax=map wc_carry comps;
 rlnff_yields:wf_yields syntax=map wc_result comps;
 rlnff_types:wf_types syntax=repeat warp_fold_f32(List.length comps);
 rlnff_mul:scalar_instruction(ws_mul s)=Binary Mul /\scalar_result(ws_mul s)=Index;
 rlnff_add:scalar_instruction(ws_base_add s)=Binary Add /\scalar_result(ws_base_add s)=Index;
 rlnff_component_add:Forall(fun c=>scalar_instruction(wc_add c)=Binary Add /\scalar_result(wc_add c)=Index)comps;
 rlnff_software:kind=RlnSquares->floating_operation_hardware multiply=false /\
  floating_operation_result multiply=FloatingType Binary32;
 rlnff_readonly:readonly_prefix_checkb(wf_body syntax)=true}.

Section Fold.
Variable kind:rlnf_kind.
Variable multiply:floating_operation.
Variable maximum:nat.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable comps:list wrs_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Hypothesis facts:rlnf_fold_facts kind multiply maximum syntax s comps.
Notation lanes:=(List.length comps).

Lemma rlnf_body_member:forall c instruction,In c comps->In instruction(rlnf_component_code kind multiply maximum s c)->
 In instruction(wf_body syntax).
Proof.
 intros c instruction Member Inside;rewrite(rlnff_body _ _ _ _ _ _ facts);unfold rlnf_body_code;apply in_or_app;right.
 apply in_flat_map;exists c;split;assumption.
Qed.
Lemma rlnf_body_straight:forallb warp_fold_straightb(wf_body syntax)=true.
Proof.
 rewrite(rlnff_body _ _ _ _ _ _ facts);unfold rlnf_body_code;rewrite forallb_app;apply Bool.andb_true_iff;split;[reflexivity|].
 apply forallb_forall;intros instruction Member;apply in_flat_map in Member as[c[_ Inside]].
 destruct kind;cbn in Inside;repeat destruct Inside as[<-|Inside];try reflexivity;contradiction.
Qed.

Theorem rlnf_iteration:forall parent iv carried next final fuel memory base pitch mword view,
 check_execution_context Index64 context=Returned tt->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 parent(ws_view s)=Some(FloatingMemrefBinding Binary32 view)->
 (forall lane,(lane<lanes)%nat->parent(wc_column(nth lane comps wrs_default_component))=Some(ScalarBinding(Bits Index(Z.of_nat lane))))->
 (kind=RlnSquares->parent maximum=Some(warp_fold_decode mword))->
 0<=iv<4611686018427387904->0<=base->0<=pitch->base+iv*pitch+Z.of_nat lanes<4611686018427387904->
 one_allocation_agreement memory snapshot(view_allocation view)->
 runtime_arguments_check Index64(wf_types syntax)carried=true->
 bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  (fun local=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)local memory)=
  Returned(next,final)->
 final=memory /\
 warp_fold_encodes next=map(fun lane=>rlnf_step_word kind multiply mword(nth lane(warp_fold_encodes carried)0)
  (wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+iv*pitch+Z.of_nat lane)))(seq 0 lanes).
Proof.
 intros parent iv carried next final fuel memory base pitch mword view Context Pitch Base View Columns Maximum
  IvLow BaseLow PitchLow Range Agree Typed Run.
 destruct(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  as[entry| | | |]eqn:Entry;cbn[bind_execution]in Run;try discriminate.
 unfold wf_fold_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Yield]]]].
 destruct(warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield)as[Lookup[FinalState NextTyped]];subst final.
 pose proof rlnf_body_straight as Straight.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Prefix)as[StateMemory[Fresh[Kept _]]];subst state.
 split;[reflexivity|].
 assert(EntryKept:forall id value,parent id=Some value->entry id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 assert(Views:prefix_load_allocations_agree(wf_body syntax)entry memory snapshot).
 { intros id found layout Member Known Layout.
   rewrite(rlnff_body _ _ _ _ _ _ facts)in Member;unfold rlnf_body_code,readonly_prefix_views in Member.
   rewrite flat_map_app in Member;apply in_app_or in Member as[Member|Member];[cbn in Member;contradiction|].
   apply in_flat_map in Member as[instruction[Inside Load]].
   apply in_flat_map in Inside as[c[_ Inside]].
   assert(Same:id=ws_view s).
   { destruct kind;cbn in Inside;repeat destruct Inside as[<-|Inside];cbn in Load;try contradiction;
     destruct Load as[<-|[]];reflexivity. }
   subst id;rewrite(EntryKept _ _ View)in Known;injection Known as <-;cbn in Layout;injection Layout as <-;exact Agree. }
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _(rlnff_readonly _ _ _ _ _ _ facts)Views Prefix)
  as[_ SnapshotPrefix].
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ entry snapshot local snapshot
  (wr_straight_readonly _ Straight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ SnapshotPrefix))as[_[_ RunFacts]].
 rewrite Forall_forall in RunFacts.
 assert(Kept':forall id value,parent id=Some value->local id=Some value)by(intros;apply Kept,EntryKept;assumption).
 assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value)by exact wrs_small.
 (* The shared step base. *)
 assert(Induction:local(ws_induction s)=Some(ScalarBinding(Bits Index iv))).
 { rewrite(rlnff_induction _ _ _ _ _ _ facts);apply Kept.
   rewrite(warp_fold_bind_lookup _ _ _ _ Entry 0 _ _ eq_refl eq_refl),Small by nia;reflexivity. }
 assert(SharedMember:forall instruction,In instruction(wrs_shared_code s)->In instruction(wf_body syntax)).
 { intros instruction Member;rewrite(rlnff_body _ _ _ _ _ _ facts);unfold rlnf_body_code;apply in_or_app;left;exact Member. }
 destruct(proj1(RunFacts _(SharedMember _(or_introl eq_refl))))as[ovalues[ovalue[OArgs[OEval OBound]]]].
 cbn[lookup_scalars]in OArgs;rewrite Induction,(Kept' _ _ Pitch)in OArgs;cbn[bind_execution]in OArgs;injection OArgs as <-.
 destruct(rlnff_mul _ _ _ _ _ _ facts)as[MulOp MulResult].
 rewrite(wf_mul_value _ _ _ _ MulOp MulResult OEval),Small in OBound by nia.
 destruct(proj1(RunFacts _(SharedMember _(or_intror(or_introl eq_refl)))))as[bvalues[bvalue[BArgs[BEval BBound]]]].
 cbn[lookup_scalars]in BArgs;rewrite(Kept' _ _ Base),OBound in BArgs;cbn[bind_execution]in BArgs;injection BArgs as <-.
 destruct(rlnff_add _ _ _ _ _ _ facts)as[AddOp AddResult].
 rewrite(wf_index_add_value _ _ _ _ AddOp AddResult BEval),Small in BBound by nia.
 (* Each component's word. *)
 assert(Carried:forall lane,(lane<lanes)%nat->
  local(wc_carry(nth lane comps wrs_default_component))=Some(nth lane carried(ScalarBinding(Poison Index)))).
 { intros lane Lane;apply Kept.
   apply(warp_fold_bind_lookup _ _ _ _ Entry(S lane)).
   - cbn;rewrite(rlnff_arguments _ _ _ _ _ _ facts),nth_error_map.
     rewrite(nth_error_nth' comps wrs_default_component Lane);reflexivity.
   - cbn;apply nth_error_nth';rewrite(warp_fold_arguments_length _ _ _ Typed),(rlnff_types _ _ _ _ _ _ facts),repeat_length;exact Lane. }
 assert(CarriedLength:List.length carried=lanes)
  by(rewrite(warp_fold_arguments_length _ _ _ Typed),(rlnff_types _ _ _ _ _ _ facts),repeat_length;reflexivity).
 assert(Word:forall lane,(lane<lanes)%nat->
  local(wc_result(nth lane comps wrs_default_component))=Some(warp_fold_decode(rlnf_step_word kind multiply mword
   (nth lane(warp_fold_encodes carried)0)(wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)
    (base+iv*pitch+Z.of_nat lane))))).
 { intros lane Lane;pose proof(Columns lane Lane)as Col;pose proof(Carried lane Lane)as CarriedLane.
   set(c:=nth lane comps wrs_default_component)in *.
   assert(Member:In c comps)by(apply nth_In;exact Lane).
   assert(Fact:forall instruction,In instruction(rlnf_component_code kind multiply maximum s c)->
    complete_readonly_fact Index64 cfg context snapshot local instruction).
   { intros instruction Inside;apply RunFacts,(rlnf_body_member c);assumption. }
   destruct(proj1(Fact _(or_introl eq_refl)))as[ivalues[ivalue[IArgs[IEval IBound]]]].
   cbn[lookup_scalars]in IArgs;rewrite BBound,(Kept' _ _ Col)in IArgs;cbn[bind_execution]in IArgs.
   injection IArgs as <-.
   pose proof(rlnff_component_add _ _ _ _ _ _ facts)as Adds;rewrite Forall_forall in Adds.
   destruct(Adds c Member)as[COp CResult].
   rewrite(wf_index_add_value _ _ _ _ COp CResult IEval),Small in IBound by nia.
   destruct(proj1(Fact _(or_intror(or_introl eq_refl))))as[lbinding[lvalues[lvalue[LView[LArgs[LLoad LBound]]]]]].
   unfold lookup_runtime_view in LView;rewrite(Kept' _ _ View)in LView;injection LView as <-.
   cbn[lookup_scalars]in LArgs;rewrite IBound in LArgs;cbn[bind_execution]in LArgs;injection LArgs as <-.
   pose proof(wrs_load_typed _ _ _ _ _ _ _ LLoad eq_refl)as LoadTyped.
   assert(Loaded:local(wc_value c)=Some(warp_fold_decode(wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)
    (base+iv*pitch+Z.of_nat lane)))).
   { unfold wrs_load_word;rewrite LLoad,LoadTyped;exact LBound. }
   assert(Carry:local(wc_carry c)=Some(warp_fold_decode(nth lane(warp_fold_encodes carried)0))).
   { rewrite CarriedLane;unfold warp_fold_encodes.
     rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
     rewrite map_nth,(warp_fold_decode_encode Index64);[reflexivity|].
     apply wrs_nth_typed;[rewrite CarriedLength,<-(rlnff_types _ _ _ _ _ _ facts);exact Typed|lia]. }
   unfold rlnf_step_word;rewrite wrs_decode_normal.
   destruct kind eqn:Kind.
   - apply(wr_add_sound local{|ordered_node_result:=wc_result c;ordered_node_left:=wc_carry c;ordered_node_right:=wc_value c|});
      [apply(proj2(Fact _(or_intror(or_intror(or_introl eq_refl)))))|exact Carry|exact Loaded].
   - destruct(rlnff_software _ _ _ _ _ _ facts eq_refl)as[Software ExpResult].
     assert(MaxBound:local maximum=Some(warp_fold_decode mword))by(apply Kept',Maximum;reflexivity).
     pose proof(proj2(Fact _(or_intror(or_intror(or_introl eq_refl)))))as Difference.
     pose proof(proj2(Fact _(or_intror(or_intror(or_intror(or_introl eq_refl))))))as Exponential.
     pose proof(proj2(Fact _(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))))as Sum.
     unfold floating_instruction_fact in Difference,Exponential,Sum;rewrite Software in Exponential.
     cbn[floating_operation_hardware wr_subtract_operation wr_add_operation]in Difference,Sum.
     destruct Difference as[da[dv[DA[DE DB]]]];cbn[lookup_bindings]in DA;rewrite Loaded,MaxBound in DA;
      cbn[bind_execution]in DA;injection DA as <-.
     destruct Exponential as[ea[ev[EA[EE EB]]]];cbn[lookup_bindings]in EA;rewrite DB in EA;cbn[bind_execution]in EA;injection EA as <-.
     assert(ExpWord:local(wc_second c)=Some(warp_fold_decode(rlnf_square_word multiply mword
      (wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+iv*pitch+Z.of_nat lane))))).
     { rewrite EB;unfold rlnf_square_word;rewrite(wr_eval_returned _ _ _ DE),(wr_eval_returned _ _ _ EE).
       f_equal;symmetry;eapply wr_f32_round;[exact ExpResult|exact EE]. }
     apply(wr_add_sound local{|ordered_node_result:=wc_result c;ordered_node_left:=wc_carry c;ordered_node_right:=wc_second c|});
      [exact Sum|exact Carry|exact ExpWord]. }
 apply(nth_ext _ _ 0 0).
 - rewrite warp_fold_encodes_length,length_map,length_seq,(warp_fold_lookup_length _ _ _ Lookup),(rlnff_yields _ _ _ _ _ _ facts),length_map;reflexivity.
 - intros lane Lane;rewrite warp_fold_encodes_length,(warp_fold_lookup_length _ _ _ Lookup),(rlnff_yields _ _ _ _ _ _ facts),length_map in Lane.
   rewrite wrs_nth_map_seq by exact Lane.
   pose proof(warp_fold_lookup_nth _ _ _ lane Lookup ltac:(rewrite(rlnff_yields _ _ _ _ _ _ facts),length_map;exact Lane))as Found.
   rewrite(rlnff_yields _ _ _ _ _ _ facts)in Found.
   rewrite(nth_indep _ 0%nat(wc_result wrs_default_component))in Found by(rewrite length_map;exact Lane).
   rewrite map_nth,(Word lane Lane)in Found;injection Found as Found.
   unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))
    by(rewrite length_map,(warp_fold_lookup_length _ _ _ Lookup),(rlnff_yields _ _ _ _ _ _ facts),length_map;exact Lane).
   rewrite map_nth,<-Found;unfold rlnf_step_word;rewrite wrs_decode_normal;reflexivity.
Qed.
End Fold.

Section Run.
Variable kind:rlnf_kind.
Variable multiply:floating_operation.
Variable maximum:nat.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable comps:list wrs_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Hypothesis facts:rlnf_fold_facts kind multiply maximum syntax s comps.
Notation lanes:=(List.length comps).

(** The whole source fold: component [j] ends with lane [j]'s closed-form word. *)
Theorem rlnf_fold_run:forall parent fuel memory local final count base pitch mword view seed,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))->parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))->0<=count<4611686018427387904->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 parent(ws_view s)=Some(FloatingMemrefBinding Binary32 view)->
 (forall lane,(lane<lanes)%nat->parent(wc_column(nth lane comps wrs_default_component))=Some(ScalarBinding(Bits Index(Z.of_nat lane))))->
 (kind=RlnSquares->parent maximum=Some(warp_fold_decode mword))->
 0<=base->0<=pitch->base+count*pitch+Z.of_nat lanes<4611686018427387904->
 one_allocation_agreement memory snapshot(view_allocation view)->
 List.length(wf_initial syntax)=lanes->
 (forall position,(position<lanes)%nat->nth position(wf_initial syntax)0%nat=nth 0(wf_initial syntax)0%nat)->
 parent(nth 0(wf_initial syntax)0%nat)=Some seed->
 eval_instruction_in_context Index64 cfg context fuel(eval_region_in_context fuel Index64 cfg context)(wf_fold_instruction syntax)
  parent memory=Returned(local,final)->
 final=memory /\exists out,bind_runtime_values parent(wf_results syntax)out=Returned local /\
 runtime_arguments_check Index64(wf_types syntax)out=true /\List.length out=lanes /\
 forall lane,(lane<lanes)%nat->nth lane(warp_fold_encodes out)0=
  rlnf_lane_words kind multiply cfg context snapshot(FloatingMemrefBinding Binary32 view)base pitch mword lane(Z.to_nat count)
   (warp_fold_encode seed).
Proof.
 intros parent fuel memory local final count base pitch mword view seed Context Zero One Count CountRange Pitch Base View Columns
  Maximum BaseLow PitchLow Range Agree InitialLength Initials Seed Loop.
 assert(Half:0<=count<scalar_half Index64 Index)by(change(scalar_half Index64 Index)with 9223372036854775808;lia).
 destruct(warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Zero Count One Half Loop)as[values[out[Initial[Typed[Run Bind]]]]].
 set(source_body:=fun index carried state=>bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)
    (ScalarBinding(make_bits Index64 Index index)::carried))
    (fun environment=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)environment state)).
 change(run_runtime_for fuel Index64(wf_types syntax)source_body 0 count 1 values memory=Returned(out,final))in Run.
 assert(CountNat:count=Z.of_nat(0+Z.to_nat count))by lia.
 rewrite CountNat in Run;change 0 with(Z.of_nat 0)in Run.
 destruct(wrs_loop_update fuel Index64(wf_types syntax)source_body
  (rlnf_fold_update kind multiply cfg context snapshot(FloatingMemrefBinding Binary32 view)base pitch mword lanes)memory(Z.to_nat count))
  with(count:=Z.to_nat count)(start:=0%nat)(values:=values)(out:=out)(final:=final)as[Final Fold];
  [| |lia|exact Typed|exact Run|].
 - intros index carried next Index Checked Step.
   destruct(rlnf_iteration kind multiply maximum syntax s comps cfg context snapshot facts parent(Z.of_nat index)carried next memory
    fuel memory base pitch mword view Context Pitch Base View Columns Maximum ltac:(lia)BaseLow PitchLow ltac:(nia)Agree Checked Step)
    as[_ Words].
   rewrite Words;reflexivity.
 - intros index carried next state Step.
   unfold source_body in Step.
   destruct(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index(Z.of_nat index))::carried))
    as[entry| | | |]eqn:Entry;cbn[bind_execution]in Step;try discriminate.
   unfold wf_fold_region in Step.
   destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Step)as[remaining[env[middle[Prefix Yield]]]].
   destruct(warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield)as[_[<- _]].
   exact(proj1(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _(rlnf_body_straight kind multiply maximum syntax s comps facts)Prefix)).
 - assert(OutTyped:runtime_arguments_check Index64(wf_types syntax)out=true)
    by(unfold run_runtime_for in Run;eapply run_typed_for_result_typed;[exact Typed|exact Run]).
   split;[exact Final|exists out;split;[exact Bind|split;[exact OutTyped|split]]].
   + rewrite(warp_fold_arguments_length _ _ _ OutTyped),(rlnff_types _ _ _ _ _ _ facts),repeat_length;reflexivity.
   + intros lane Lane;rewrite Fold,rlnf_fold_update_nth by exact Lane.
     unfold rlnf_lane_words;f_equal.
     assert(Length:List.length values=List.length(wf_initial syntax))by(eapply warp_fold_lookup_length;exact Initial).
     pose proof(warp_fold_lookup_nth _ _ _ lane Initial ltac:(lia))as Found.
     rewrite(Initials lane Lane),Seed in Found;injection Found as Found.
     unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
     rewrite map_nth,<-Found;reflexivity.
Qed.
End Run.
