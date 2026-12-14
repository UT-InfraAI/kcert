(** The two folds of the [single] order of [loop.warp_row_softmax] in closed
    form. Each fold carries one FP32 word per component; component [j] of
    step [k] loads the word at [base + k*pitch + j] and folds it into its
    carry: the maximum fold by Level 1's [max_step], the sum fold by
    [carry + exp(x - M)]. The body is checked to be exactly the template, so
    every executed iteration is the closed-form update of the immutable
    caller snapshot, and the loop result of component [j] is the lane word
    [wrs_lane_words j]. *)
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
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowTailRun.
Import ListNotations.
Open Scope Z_scope.

Inductive wrs_kind := WrsMax | WrsSum.
Record wrs_shared:={ws_offset:nat;ws_mul:scalar_operation;ws_induction:nat;ws_pitch:nat;
 ws_step_base:nat;ws_base_add:scalar_operation;ws_base:nat;ws_view:nat}.
Record wrs_component:={wc_index:nat;wc_add:scalar_operation;wc_column:nat;wc_value:nat;wc_carry:nat;
 wc_first:nat;wc_second:nat;wc_third:nat;wc_result:nat}.
Definition wrs_default_component:={|wc_index:=0;wc_add:={|scalar_instruction:=Binary Add;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|};wc_column:=0;wc_value:=0;
 wc_carry:=0;wc_first:=0;wc_second:=0;wc_third:=0;wc_result:=0|}%nat.

Definition wrs_shared_code s:=
 [ScalarInstruction(ws_offset s)(ws_mul s)[ws_induction s;ws_pitch s];
  ScalarInstruction(ws_step_base s)(ws_base_add s)[ws_base s;ws_offset s]].
Definition wrs_max_node c:=
 {|wmn_greater:=wc_first c;wmn_unordered:=wc_second c;wmn_ordered:=wc_third c;wmn_result:=wc_result c;
   wmn_left:=wc_carry c;wmn_right:=wc_value c|}.
Definition wrs_word_code kind exponential(maximum:nat)c:=match kind with
 | WrsMax=>wr_max_code(wrs_max_node c)
 | WrsSum=>[FloatingInstruction(wc_first c)wr_subtract_operation[wc_value c;maximum];
   FloatingInstruction(wc_second c)exponential[wc_first c];
   FloatingInstruction(wc_result c)wr_add_operation[wc_carry c;wc_second c]] end.
Definition wrs_component_code kind exponential maximum s c:=
 ScalarInstruction(wc_index c)(wc_add c)[ws_step_base s;wc_column c]::LoadInstruction(wc_value c)(ws_view s)[wc_index c]::
 wrs_word_code kind exponential maximum c.
Definition wrs_body_code kind exponential maximum s comps:=
 wrs_shared_code s++flat_map(wrs_component_code kind exponential maximum s)comps.

(** Proposals: the checker compares the body with the template. *)
Definition wrs_kind_size kind:=match kind with WrsMax=>6%nat|WrsSum=>5%nat end.
Definition wrs_propose_component kind(instructions:list structured_instruction):option wrs_component:=
 match kind,instructions with
 | WrsMax,ScalarInstruction index add[_;column]::LoadInstruction value _ _::FloatingInstruction greater _[_;carry]::
   FloatingInstruction unordered _ _::FloatingInstruction ordered _ _::FloatingInstruction result _ _::_=>
   Some{|wc_index:=index;wc_add:=add;wc_column:=column;wc_value:=value;wc_carry:=carry;
     wc_first:=greater;wc_second:=unordered;wc_third:=ordered;wc_result:=result|}
 | WrsSum,ScalarInstruction index add[_;column]::LoadInstruction value _ _::FloatingInstruction difference _ _::
   FloatingInstruction exponential _ _::FloatingInstruction result _[carry;_]::_=>
   Some{|wc_index:=index;wc_add:=add;wc_column:=column;wc_value:=value;wc_carry:=carry;
     wc_first:=difference;wc_second:=exponential;wc_third:=0;wc_result:=result|}
 | _,_=>None end.
Fixpoint wrs_propose_components kind(fuel:nat)instructions:option(list wrs_component):=match fuel with
 | O=>Some[]
 | S rest=>match wrs_propose_component kind instructions with
   | Some c=>match wrs_propose_components kind rest(skipn(wrs_kind_size kind)instructions)with
     | Some cs=>Some(c::cs)|None=>None end
   | None=>None end end.
Definition wrs_propose_shared(body:list structured_instruction):option wrs_shared:=match body with
 | ScalarInstruction offset mul[induction;pitch]::ScalarInstruction step_base add[base;_]::
   ScalarInstruction _ _ _::LoadInstruction _ view _::_=>
   Some{|ws_offset:=offset;ws_mul:=mul;ws_induction:=induction;ws_pitch:=pitch;ws_step_base:=step_base;
     ws_base_add:=add;ws_base:=base;ws_view:=view|}
 | _=>None end.
Definition wrs_propose_exponential(body:list structured_instruction):floating_operation:=
 match nth_error body 5 with
 | Some(FloatingInstruction _ operation _)=>operation|_=>wr_subtract_operation end.

(** Closed forms of the words. *)
Definition wrs_load_word cfg context snapshot(binding:runtime_binding)(address:Z):Z:=
 match eval_runtime_memref_load Index64 cfg(execution_access_context context)snapshot binding[Bits Index address]with
 | Returned value=>warp_fold_encode value|_=>0 end.
Definition wrs_exp_word exponential maximum word:=
 warp_fold_encode(wr_eval exponential[wr_eval wr_subtract_operation[warp_fold_decode word;warp_fold_decode maximum]]).
(** Words are kept in the decoded image: [wrs_normal] maps every negative
    word to the poison word [-1]. *)
Definition wrs_normal word:=warp_fold_encode(warp_fold_decode word).
Lemma wrs_decode_normal:forall word,warp_fold_decode(wrs_normal word)=warp_fold_decode word.
Proof. intros word;unfold wrs_normal,warp_fold_decode;destruct(0<=?word)eqn:Sign;cbn;[rewrite Sign;reflexivity|reflexivity]. Qed.
Definition wrs_step_word kind exponential maximum carry word:=wrs_normal(match kind with
 | WrsMax=>wr_max_word carry word
 | WrsSum=>wr_add_word carry(wrs_exp_word exponential maximum word) end).

Lemma wrs_nth_map_seq:forall A(f:nat->A)count lane default,(lane<count)%nat->nth lane(map f(seq 0 count))default=f lane.
Proof.
 intros A f count lane default Lane;rewrite(nth_indep _ default(f 0%nat))by(rewrite length_map,length_seq;exact Lane).
 rewrite map_nth,seq_nth by exact Lane;reflexivity.
Qed.
Section Closed.
Variable kind:wrs_kind.
Variable exponential:floating_operation.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Variable binding:runtime_binding.
Variable base pitch maximum:Z.
Definition wrs_lane_step(lane index:nat)(carry:Z):=wrs_step_word kind exponential maximum carry
 (wrs_load_word cfg context snapshot binding(base+Z.of_nat index*pitch+Z.of_nat lane)).
Definition wrs_fold_update(lanes:nat)(index:nat)(words:list Z):=
 map(fun lane=>wrs_lane_step lane index(nth lane words 0))(seq 0 lanes).
Definition wrs_lane_words lane count(seed:Z):=fold_left(fun carry index=>wrs_lane_step lane index carry)(seq 0 count)seed.

Lemma wrs_fold_update_nth:forall lanes items start lane,(lane<lanes)%nat->
 nth lane(fold_left(fun words index=>wrs_fold_update lanes index words)items start)0=
 fold_left(fun carry index=>wrs_lane_step lane index carry)items(nth lane start 0).
Proof.
 intros lanes items;induction items as[|index rest IH];intros start lane Lane;cbn;[reflexivity|].
 rewrite IH by exact Lane;f_equal;unfold wrs_fold_update;rewrite wrs_nth_map_seq by exact Lane;reflexivity.
Qed.
(** The machine's one-word lane loop. *)
Lemma wrs_single_word_fold:forall lane items seed,
 nth 0(fold_left(fun words index=>[wrs_lane_step lane index(nth 0 words 0)])items[seed])0=
 fold_left(fun carry index=>wrs_lane_step lane index carry)items seed.
Proof. intros lane items;induction items as[|index rest IH];intros seed;cbn;[reflexivity|apply IH]. Qed.
End Closed.

Lemma wrs_nth_typed:forall iw ty values position,runtime_arguments_check iw(repeat ty(List.length values))values=true->
 (position<List.length values)%nat->runtime_binding_check iw ty(nth position values(ScalarBinding(Poison Index)))=true.
Proof.
 intros iw ty values;induction values as[|value rest IH];intros position Checked Bound;cbn in Bound;[lia|].
 cbn in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
 destruct position as[|position];[exact Head|apply IH;[exact Tail|lia]].
Qed.
Lemma wrs_small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value.
Proof.
 intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
 change(scalar_modulus Index64 Index)with 18446744073709551616;lia.
Qed.
Lemma wrs_load_typed:forall cfg context memory format view address value,
 eval_runtime_memref_load Index64 cfg(execution_access_context context)memory(FloatingMemrefBinding format view)[Bits Index address]=
  Returned value->format=Binary32->warp_fold_decode(warp_fold_encode value)=value.
Proof.
 intros cfg context memory format view address value Load Format;subst format.
 destruct(runtime_floating_load_bits _ _ _ _ _ _ _ _ Load)as[raw[->[Valid _]]].
 unfold floating_raw_valid in Valid;cbn;unfold warp_fold_decode;rewrite(proj2(Z.leb_le 0 raw)(proj1 Valid));reflexivity.
Qed.

Record wrs_fold_facts kind exponential(maximum:nat)(syntax:warp_fold_syntax)s(comps:list wrs_component):Prop:={
 wrsf_body:wf_body syntax=wrs_body_code kind exponential maximum s comps;
 wrsf_induction:ws_induction s=wf_induction syntax;
 wrsf_arguments:wf_arguments syntax=map wc_carry comps;
 wrsf_yields:wf_yields syntax=map wc_result comps;
 wrsf_types:wf_types syntax=repeat warp_fold_f32(List.length comps);
 wrsf_mul:scalar_instruction(ws_mul s)=Binary Mul /\scalar_result(ws_mul s)=Index;
 wrsf_add:scalar_instruction(ws_base_add s)=Binary Add /\scalar_result(ws_base_add s)=Index;
 wrsf_component_add:Forall(fun c=>scalar_instruction(wc_add c)=Binary Add /\scalar_result(wc_add c)=Index)comps;
 wrsf_software:kind=WrsSum->floating_operation_hardware exponential=false /\
  floating_operation_result exponential=FloatingType Binary32;
 wrsf_readonly:readonly_prefix_checkb(wf_body syntax)=true}.

Section Fold.
Variable kind:wrs_kind.
Variable exponential:floating_operation.
Variable maximum:nat.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable comps:list wrs_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Hypothesis facts:wrs_fold_facts kind exponential maximum syntax s comps.
Notation lanes:=(List.length comps).

Lemma wrs_body_member:forall c instruction,In c comps->In instruction(wrs_component_code kind exponential maximum s c)->
 In instruction(wf_body syntax).
Proof.
 intros c instruction Member Inside;rewrite(wrsf_body _ _ _ _ _ _ facts);unfold wrs_body_code;apply in_or_app;right.
 apply in_flat_map;exists c;split;assumption.
Qed.
Lemma wrs_body_straight:forallb warp_fold_straightb(wf_body syntax)=true.
Proof.
 rewrite(wrsf_body _ _ _ _ _ _ facts);unfold wrs_body_code;rewrite forallb_app;apply Bool.andb_true_iff;split;[reflexivity|].
 apply forallb_forall;intros instruction Member;apply in_flat_map in Member as[c[_ Inside]].
 destruct kind;cbn in Inside;repeat destruct Inside as[<-|Inside];try reflexivity;contradiction.
Qed.

Theorem wrs_iteration:forall parent iv carried next final fuel memory base pitch mword view,
 check_execution_context Index64 context=Returned tt->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 parent(ws_view s)=Some(FloatingMemrefBinding Binary32 view)->
 (forall lane,(lane<lanes)%nat->parent(wc_column(nth lane comps wrs_default_component))=Some(ScalarBinding(Bits Index(Z.of_nat lane))))->
 (kind=WrsSum->parent maximum=Some(warp_fold_decode mword))->
 0<=iv<4611686018427387904->0<=base->0<=pitch->base+iv*pitch+Z.of_nat lanes<4611686018427387904->
 one_allocation_agreement memory snapshot(view_allocation view)->
 runtime_arguments_check Index64(wf_types syntax)carried=true->
 bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  (fun local=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)local memory)=
  Returned(next,final)->
 final=memory /\
 warp_fold_encodes next=map(fun lane=>wrs_step_word kind exponential mword(nth lane(warp_fold_encodes carried)0)
  (wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+iv*pitch+Z.of_nat lane)))(seq 0 lanes).
Proof.
 intros parent iv carried next final fuel memory base pitch mword view Context Pitch Base View Columns Maximum
  IvLow BaseLow PitchLow Range Agree Typed Run.
 destruct(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  as[entry| | | |]eqn:Entry;cbn[bind_execution]in Run;try discriminate.
 unfold wf_fold_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Yield]]]].
 destruct(warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield)as[Lookup[FinalState NextTyped]];subst final.
 pose proof wrs_body_straight as Straight.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Prefix)as[StateMemory[Fresh[Kept _]]];subst state.
 split;[reflexivity|].
 assert(EntryKept:forall id value,parent id=Some value->entry id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 assert(Views:prefix_load_allocations_agree(wf_body syntax)entry memory snapshot).
 { intros id found layout Member Known Layout.
   rewrite(wrsf_body _ _ _ _ _ _ facts)in Member;unfold wrs_body_code,readonly_prefix_views in Member.
   rewrite flat_map_app in Member;apply in_app_or in Member as[Member|Member];[cbn in Member;contradiction|].
   apply in_flat_map in Member as[instruction[Inside Load]].
   apply in_flat_map in Inside as[c[_ Inside]].
   assert(Same:id=ws_view s).
   { destruct kind;cbn in Inside;repeat destruct Inside as[<-|Inside];cbn in Load;try contradiction;
     destruct Load as[<-|[]];reflexivity. }
   subst id;rewrite(EntryKept _ _ View)in Known;injection Known as <-;cbn in Layout;injection Layout as <-;exact Agree. }
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _(wrsf_readonly _ _ _ _ _ _ facts)Views Prefix)
  as[_ SnapshotPrefix].
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ entry snapshot local snapshot
  (wr_straight_readonly _ Straight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ SnapshotPrefix))as[_[_ RunFacts]].
 rewrite Forall_forall in RunFacts.
 assert(Kept':forall id value,parent id=Some value->local id=Some value)by(intros;apply Kept,EntryKept;assumption).
 assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value)by exact wrs_small.
 (* The shared step base. *)
 assert(Induction:local(ws_induction s)=Some(ScalarBinding(Bits Index iv))).
 { rewrite(wrsf_induction _ _ _ _ _ _ facts);apply Kept.
   rewrite(warp_fold_bind_lookup _ _ _ _ Entry 0 _ _ eq_refl eq_refl),Small by nia;reflexivity. }
 assert(SharedMember:forall instruction,In instruction(wrs_shared_code s)->In instruction(wf_body syntax)).
 { intros instruction Member;rewrite(wrsf_body _ _ _ _ _ _ facts);unfold wrs_body_code;apply in_or_app;left;exact Member. }
 destruct(proj1(RunFacts _(SharedMember _(or_introl eq_refl))))as[ovalues[ovalue[OArgs[OEval OBound]]]].
 cbn[lookup_scalars]in OArgs;rewrite Induction,(Kept' _ _ Pitch)in OArgs;cbn[bind_execution]in OArgs;injection OArgs as <-.
 destruct(wrsf_mul _ _ _ _ _ _ facts)as[MulOp MulResult].
 rewrite(wf_mul_value _ _ _ _ MulOp MulResult OEval),Small in OBound by nia.
 destruct(proj1(RunFacts _(SharedMember _(or_intror(or_introl eq_refl)))))as[bvalues[bvalue[BArgs[BEval BBound]]]].
 cbn[lookup_scalars]in BArgs;rewrite(Kept' _ _ Base),OBound in BArgs;cbn[bind_execution]in BArgs;injection BArgs as <-.
 destruct(wrsf_add _ _ _ _ _ _ facts)as[AddOp AddResult].
 rewrite(wf_index_add_value _ _ _ _ AddOp AddResult BEval),Small in BBound by nia.
 (* Each component's word. *)
 assert(Carried:forall lane,(lane<lanes)%nat->
  local(wc_carry(nth lane comps wrs_default_component))=Some(nth lane carried(ScalarBinding(Poison Index)))).
 { intros lane Lane;apply Kept.
   apply(warp_fold_bind_lookup _ _ _ _ Entry(S lane)).
   - cbn;rewrite(wrsf_arguments _ _ _ _ _ _ facts),nth_error_map.
     rewrite(nth_error_nth' comps wrs_default_component Lane);reflexivity.
   - cbn;apply nth_error_nth';rewrite(warp_fold_arguments_length _ _ _ Typed),(wrsf_types _ _ _ _ _ _ facts),repeat_length;exact Lane. }
 assert(CarriedLength:List.length carried=lanes)
  by(rewrite(warp_fold_arguments_length _ _ _ Typed),(wrsf_types _ _ _ _ _ _ facts),repeat_length;reflexivity).
 assert(Word:forall lane,(lane<lanes)%nat->
  local(wc_result(nth lane comps wrs_default_component))=Some(warp_fold_decode(wrs_step_word kind exponential mword
   (nth lane(warp_fold_encodes carried)0)(wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)
    (base+iv*pitch+Z.of_nat lane))))).
 { intros lane Lane;pose proof(Columns lane Lane)as Col;pose proof(Carried lane Lane)as CarriedLane.
   set(c:=nth lane comps wrs_default_component)in *.
   assert(Member:In c comps)by(apply nth_In;exact Lane).
   assert(Fact:forall instruction,In instruction(wrs_component_code kind exponential maximum s c)->
    complete_readonly_fact Index64 cfg context snapshot local instruction).
   { intros instruction Inside;apply RunFacts,(wrs_body_member c);assumption. }
   destruct(proj1(Fact _(or_introl eq_refl)))as[ivalues[ivalue[IArgs[IEval IBound]]]].
   cbn[lookup_scalars]in IArgs;rewrite BBound,(Kept' _ _ Col)in IArgs;cbn[bind_execution]in IArgs.
   injection IArgs as <-.
   pose proof(wrsf_component_add _ _ _ _ _ _ facts)as Adds;rewrite Forall_forall in Adds.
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
     apply wrs_nth_typed;[rewrite CarriedLength,<-(wrsf_types _ _ _ _ _ _ facts);exact Typed|lia]. }
   unfold wrs_step_word;rewrite wrs_decode_normal.
   destruct kind eqn:Kind.
   - apply(wr_max_sound local(wrs_max_node c));[|exact Carry|exact Loaded].
     apply Forall_forall;intros instruction Inside;apply(proj2(Fact instruction(or_intror(or_intror Inside)))).
   - destruct(wrsf_software _ _ _ _ _ _ facts eq_refl)as[Software ExpResult].
     assert(MaxBound:local maximum=Some(warp_fold_decode mword))by(apply Kept',Maximum;reflexivity).
     pose proof(proj2(Fact _(or_intror(or_intror(or_introl eq_refl)))))as Difference.
     pose proof(proj2(Fact _(or_intror(or_intror(or_intror(or_introl eq_refl))))))as Exponential.
     pose proof(proj2(Fact _(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))))as Sum.
     unfold floating_instruction_fact in Difference,Exponential,Sum;rewrite Software in Exponential.
     cbn[floating_operation_hardware wr_subtract_operation wr_add_operation]in Difference,Sum.
     destruct Difference as[da[dv[DA[DE DB]]]];cbn[lookup_bindings]in DA;rewrite Loaded,MaxBound in DA;
      cbn[bind_execution]in DA;injection DA as <-.
     destruct Exponential as[ea[ev[EA[EE EB]]]];cbn[lookup_bindings]in EA;rewrite DB in EA;cbn[bind_execution]in EA;injection EA as <-.
     assert(ExpWord:local(wc_second c)=Some(warp_fold_decode(wrs_exp_word exponential mword
      (wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+iv*pitch+Z.of_nat lane))))).
     { rewrite EB;unfold wrs_exp_word;rewrite(wr_eval_returned _ _ _ DE),(wr_eval_returned _ _ _ EE).
       f_equal;symmetry;eapply wr_f32_round;[exact ExpResult|exact EE]. }
     apply(wr_add_sound local{|ordered_node_result:=wc_result c;ordered_node_left:=wc_carry c;ordered_node_right:=wc_second c|});
      [exact Sum|exact Carry|exact ExpWord]. }
 apply(nth_ext _ _ 0 0).
 - rewrite warp_fold_encodes_length,length_map,length_seq,(warp_fold_lookup_length _ _ _ Lookup),(wrsf_yields _ _ _ _ _ _ facts),length_map;reflexivity.
 - intros lane Lane;rewrite warp_fold_encodes_length,(warp_fold_lookup_length _ _ _ Lookup),(wrsf_yields _ _ _ _ _ _ facts),length_map in Lane.
   rewrite wrs_nth_map_seq by exact Lane.
   pose proof(warp_fold_lookup_nth _ _ _ lane Lookup ltac:(rewrite(wrsf_yields _ _ _ _ _ _ facts),length_map;exact Lane))as Found.
   rewrite(wrsf_yields _ _ _ _ _ _ facts)in Found.
   rewrite(nth_indep _ 0%nat(wc_result wrs_default_component))in Found by(rewrite length_map;exact Lane).
   rewrite map_nth,(Word lane Lane)in Found;injection Found as Found.
   unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))
    by(rewrite length_map,(warp_fold_lookup_length _ _ _ Lookup),(wrsf_yields _ _ _ _ _ _ facts),length_map;exact Lane).
   rewrite map_nth,<-Found;unfold wrs_step_word;rewrite wrs_decode_normal;reflexivity.
Qed.
End Fold.

(** [warp_fold_loop_update] with the update required only below a bound. *)
Theorem wrs_loop_update:forall fuel iw types(body:runtime_loop_body)(update:nat->list Z->list Z)memory bound,
 (forall index values next,(index<bound)%nat->runtime_arguments_check iw types values=true->
   body(Z.of_nat index)values memory=Returned(next,memory)->
   update index(warp_fold_encodes values)=warp_fold_encodes next)->
 (forall index values next final,body(Z.of_nat index)values memory=Returned(next,final)->final=memory)->
 forall count start values out final,(start+count<=bound)%nat->
 runtime_arguments_check iw types values=true->
 run_runtime_for fuel iw types body(Z.of_nat start)(Z.of_nat(start+count))1 values memory=Returned(out,final)->
 final=memory /\warp_fold_encodes out=fold_left(fun acc index=>update index acc)(seq start count)(warp_fold_encodes values).
Proof.
 intros fuel iw types body update memory bound Update Keeps count;revert fuel;induction count as[|count IH];
 intros fuel start values out final Bound Typed Run;unfold run_runtime_for in Run.
 - destruct fuel;cbn[run_typed_for]in Run;rewrite Nat.add_0_r,Z.ltb_irrefl in Run;injection Run as <- <-;split;reflexivity.
 - destruct fuel as[|fuel];cbn[run_typed_for]in Run;
   rewrite(proj2(Z.ltb_lt _ _)(ltac:(lia):Z.of_nat start<Z.of_nat(start+S count)))in Run;[discriminate|].
   destruct(signed_index_rangeb iw(Z.of_nat start+1));[|discriminate].
   destruct(check_typed_region_result(runtime_arguments_check iw types)(body(Z.of_nat start)values memory))
    as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(checked_carried_result _ _ _ _ Step)as[Actual Checked].
   assert(State:state=memory)by(eapply Keeps;exact Actual);subst state.
   replace(Z.of_nat start+1)with(Z.of_nat(S start))in Run by lia.
   replace(start+S count)%nat with(S start+count)%nat in Run by lia.
   destruct(IH fuel(S start)next out final ltac:(lia)Checked Run)as[Final Fold].
   split;[exact Final|];rewrite Fold;cbn[seq fold_left].
   rewrite(Update start values next ltac:(lia)Typed Actual);reflexivity.
Qed.

Section Run.
Variable kind:wrs_kind.
Variable exponential:floating_operation.
Variable maximum:nat.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable comps:list wrs_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Hypothesis facts:wrs_fold_facts kind exponential maximum syntax s comps.
Notation lanes:=(List.length comps).

(** The whole source fold: component [j] ends with lane [j]'s closed-form word. *)
Theorem wrs_fold_run:forall parent fuel memory local final count base pitch mword view seed,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))->parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))->0<=count<4611686018427387904->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 parent(ws_view s)=Some(FloatingMemrefBinding Binary32 view)->
 (forall lane,(lane<lanes)%nat->parent(wc_column(nth lane comps wrs_default_component))=Some(ScalarBinding(Bits Index(Z.of_nat lane))))->
 (kind=WrsSum->parent maximum=Some(warp_fold_decode mword))->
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
  wrs_lane_words kind exponential cfg context snapshot(FloatingMemrefBinding Binary32 view)base pitch mword lane(Z.to_nat count)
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
  (wrs_fold_update kind exponential cfg context snapshot(FloatingMemrefBinding Binary32 view)base pitch mword lanes)memory(Z.to_nat count))
  with(count:=Z.to_nat count)(start:=0%nat)(values:=values)(out:=out)(final:=final)as[Final Fold];
  [| |lia|exact Typed|exact Run|].
 - intros index carried next Index Checked Step.
   destruct(wrs_iteration kind exponential maximum syntax s comps cfg context snapshot facts parent(Z.of_nat index)carried next memory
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
   exact(proj1(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _(wrs_body_straight kind exponential maximum syntax s comps facts)Prefix)).
 - assert(OutTyped:runtime_arguments_check Index64(wf_types syntax)out=true)
    by(unfold run_runtime_for in Run;eapply run_typed_for_result_typed;[exact Typed|exact Run]).
   split;[exact Final|exists out;split;[exact Bind|split;[exact OutTyped|split]]].
   + rewrite(warp_fold_arguments_length _ _ _ OutTyped),(wrsf_types _ _ _ _ _ _ facts),repeat_length;reflexivity.
   + intros lane Lane;rewrite Fold,wrs_fold_update_nth by exact Lane.
     unfold wrs_lane_words;f_equal.
     assert(Length:List.length values=List.length(wf_initial syntax))by(eapply warp_fold_lookup_length;exact Initial).
     pose proof(warp_fold_lookup_nth _ _ _ lane Initial ltac:(lia))as Found.
     rewrite(Initials lane Lane),Seed in Found;injection Found as Found.
     unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
     rewrite map_nth,<-Found;reflexivity.
Qed.
End Run.
