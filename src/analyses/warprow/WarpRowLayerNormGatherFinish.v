(** Gathered LayerNorm tail after the centered-square fold: exact sum tree,
    strict finish, the head (flat index, the canonical element code, one
    subtraction), then the readonly element tail on the immutable snapshot.
    WarpRowLayerNormFinish with the element code in place of the load. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps NormalizedOrderedTree RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext OrderedWarpRow MemoryEquivalence Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames StructuredBindingFrame
 ParallelCoordinateExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldTail
 WarpFoldEvent.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowTail WarpRowTailRun WarpRowSingleFold WarpRowSingleTail WarpRowLayerNormWords
 WarpRowLayerNormFinish WarpRowLayerNormGatherElement.
Import ListNotations.
Open Scope Z_scope.


Record rlgt_head:={gh_index:nat;gh_add:scalar_operation;gh_base:nat;gh_column:nat;gh_code:list structured_instruction;
 gh_value:nat;gh_difference:nat}.
Definition rlgt_element h:={|rlge_code:=gh_code h;rlge_input:=gh_index h;rlge_value:=gh_value h|}.
Definition rlgt_index_instruction h:=ScalarInstruction(gh_index h)(gh_add h)[gh_base h;gh_column h].
Definition rlgt_difference_instruction(maximum:nat)h:=FloatingInstruction(gh_difference h)wr_subtract_operation[gh_value h;maximum].
Definition rlgt_head_code(maximum:nat)(h:rlgt_head):=
 rlgt_index_instruction h::gh_code h++[rlgt_difference_instruction maximum h].
Lemma rlgt_head_split:forall maximum h,rlgt_head_code maximum h=[rlgt_index_instruction h]++(gh_code h++[rlgt_difference_instruction maximum h]).
Proof. reflexivity. Qed.
Lemma rlgt_numerator_result:forall maximum h,In(gh_difference h)(runtime_prefix_result_ids(rlgt_head_code maximum h)).
Proof.
 intros maximum h;unfold rlgt_head_code,runtime_prefix_result_ids;cbn[flat_map];apply in_or_app;right.
 rewrite flat_map_app;apply in_or_app;right;cbn;left;reflexivity.
Qed.
Lemma rlgt_index_result:forall maximum h,In(gh_index h)(runtime_prefix_result_ids(rlgt_head_code maximum h)).
Proof. intros;unfold rlgt_head_code,runtime_prefix_result_ids;cbn[flat_map];left;reflexivity. Qed.

Section Tail.
Variable levels:nat.
Variable sum_nodes:list ordered_float_node.
Variable max_root sum_root:nat.
Variable finish rest:list structured_instruction.
Variable head:rlgt_head.
Variable value:nat.
Variable root_ids first_results mid_ids second_results:list nat.
Variable tail:list structured_instruction.
Notation lanes:=(warp_row_width levels).
Notation stats:=(map ordered_node_instruction sum_nodes).
Notation finish_ids:=(wr_finish_ids finish).
Notation numerator:=(gh_difference head).
Notation head_ids:=(runtime_prefix_result_ids(rlgt_head_code max_root head)).

Record rlgt_tail_facts:Prop:={
 rlgtf_split:tail=stats++finish++rlgt_head_code max_root head++rest;
 rlgtf_results:List.length second_results=lanes;
 rlgtf_sum_tree:wr_tree_rootb levels second_results sum_nodes sum_root=true;
 rlgtf_head_add:scalar_instruction(gh_add head)=Binary Add /\scalar_result(gh_add head)=Index;
 rlgtf_canonical:rlge_canonical(rlgt_element head);
 rlgtf_self:rlge_copyb(rlgt_element head)(gh_code head)(gh_index head)(gh_value head)=true;
 rlgtf_finish_f32:forallb wr_f32_instructionb finish=true;
 rlgtf_finish_support:forall id,In id(wf_segment_names finish)->
  In id finish_ids \/id=max_root \/id=sum_root \/In id root_ids;
 rlgtf_rest_readonly:readonly_prefix_checkb rest=true;
 rlgtf_rest_straight:forallb warp_fold_straightb rest=true;
 rlgtf_rest_support:forall id,In id(wf_segment_names rest)->
  In id(runtime_prefix_result_ids rest) \/In id finish_ids \/id=max_root \/id=sum_root \/id=numerator \/
  (~In id first_results /\~In id mid_ids /\~In id second_results /\~In id(runtime_prefix_result_ids stats) /\~In id head_ids);
 rlgtf_distinct:NoDup(max_root::sum_root::finish_ids++[numerator]);
 rlgtf_max_defined:In max_root first_results \/In max_root mid_ids;
 rlgtf_sum_defined:In sum_root second_results \/In sum_root(runtime_prefix_result_ids stats);
 rlgtf_finish_fresh:forall id,In id finish_ids->~In id first_results /\~In id mid_ids /\~In id second_results /\
  ~In id(runtime_prefix_result_ids stats) /\~In id root_ids;
 rlgtf_numerator_fresh:~In numerator first_results /\~In numerator mid_ids /\~In numerator second_results /\
  ~In numerator(runtime_prefix_result_ids stats) /\~In numerator root_ids;
 rlgtf_value:In value(runtime_prefix_result_ids rest)}.
Hypothesis facts:rlgt_tail_facts.

(** The output's rest environment: its own bindings, the two roots, the
    finish values and the head's word. *)
Definition rlgt_payload_env(parent:runtime_environment)(words:list Z):=
 bind_runtime_values parent(max_root::sum_root::finish_ids++[numerator])(warp_fold_decodes words).
Definition rlgt_rest_value cfg context snapshot parent(words:list Z):list Z:=
 match rlgt_payload_env parent words with
 | Returned payload=>match eval_instruction_prefix(List.length rest)Index64 cfg context rest payload snapshot with
   | Returned(_,(env,_))=>match env value with
     | Some(FloatingBinding(FloatBits Binary32 raw))=>encode_integer(config_byte_order cfg)Store32 raw
     | _=>[0;0;0;0]end
   | _=>[0;0;0;0]end
 | _=>[0;0;0;0]end.
Lemma rlgt_rest_value_length:forall cfg context snapshot parent words,List.length(rlgt_rest_value cfg context snapshot parent words)=4%nat.
Proof.
 intros;unfold rlgt_rest_value.
 destruct(rlgt_payload_env _ _)as[payload| | | |];try reflexivity.
 destruct(eval_instruction_prefix _ _ _ _ _ _ _)as[[remaining[env memory]]| | | |];try reflexivity.
 destruct(env value)as[[| |[format raw|]|]|];try reflexivity;destruct format;try reflexivity.
 apply encode_integer_length.
Qed.

Theorem rlgt_tail_execution:forall cfg context parent mid root out local(sums:nat->Z)fuel memory snapshot remaining env_tail final
 maximum base column,
 check_execution_context Index64 context=Returned tt->
 bind_runtime_values mid second_results out=Returned local->
 runtime_arguments_check Index64(repeat warp_fold_f32 lanes)out=true->
 (forall lane,(lane<lanes)%nat->warp_fold_encode(nth lane out(ScalarBinding(Poison Index)))=sums lane)->
 (forall id value,root id=Some value->parent id=Some value)->
 (forall id,In id root_ids->root id<>None)->
 (forall id value,parent id=Some value->mid id=Some value)->
 (forall id,~In id first_results->~In id mid_ids->mid id=parent id)->
 (forall id,In id first_results \/In id mid_ids->parent id=None)->
 mid max_root=Some(warp_fold_decode maximum)->
 parent(gh_base head)=Some(ScalarBinding(Bits Index base))->parent(gh_column head)=Some(ScalarBinding(Bits Index column))->
 0<=base+column<4611686018427387904->
 (forall id,In id(rlge_free(rlgt_element head))->root id<>None)->
 (forall id binding view,In id(readonly_prefix_views(gh_code head))->root id=Some binding->
  runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 (forall id,In id(readonly_prefix_views rest)->~In id first_results /\~In id mid_ids /\~In id second_results /\
  ~In id(runtime_prefix_result_ids tail))->
 (forall id binding view,In id(readonly_prefix_views rest)->parent id=Some binding->runtime_view_layout binding=Some view->
  one_allocation_agreement memory snapshot(view_allocation view))->
 eval_instruction_prefix fuel Index64 cfg context tail local memory=Returned(remaining,(env_tail,final))->
 let total:=warp_row_root levels wr_add_word sums in
 let word:=rlnt_difference maximum(rlge_word cfg context snapshot root(rlgt_element head)(base+column))in
 let words:=maximum::total::wr_finish_words max_root sum_root finish context root[maximum;total]++[word]in
 final=memory /\env_tail(gh_index head)=Some(ScalarBinding(Bits Index(base+column))) /\
 exists payload payload_env,
 rlgt_payload_env parent words=Returned payload /\
 eval_instruction_prefix(List.length rest)Index64 cfg context rest payload snapshot=Returned(0%nat,(payload_env,snapshot)) /\
 forall id,In id(runtime_prefix_result_ids rest)->env_tail id=payload_env id.
Proof.
 intros cfg context parent mid root out local sums fuel memory snapshot remaining env_tail final maximum base column
  Context Bind Typed Sums RootKept RootBound MidKept MidSame ParentFresh MaxMid Base Column Address FreeBound RootViews Views ViewAgree Run
  total word words.
 rewrite(rlgtf_split facts)in Run.
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Run)as[f1[env_s[m1[StatsRun Rest1]]]].
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Rest1)as[f2[env_f[m2[FinishRun Rest2]]]].
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Rest2)as[f3[env_h[m3[HeadRun RestRun]]]].
 assert(StatsStraight:forallb warp_fold_straightb stats=true).
 { apply forallb_forall;intros instruction Member;apply in_map_iff in Member as[node[<- _]];reflexivity. }
 pose proof(wr_pure_straight _(wr_f32_pure _(rlgtf_finish_f32 facts)))as FinishStraight.
 assert(HeadStraight:forallb warp_fold_straightb(rlgt_head_code max_root head)=true).
 { unfold rlgt_head_code;cbn[forallb];rewrite forallb_app.
   pose proof(rlgec_straight _(rlgtf_canonical facts))as CS;cbn[rlge_code rlgt_element]in CS;rewrite CS;reflexivity. }
 pose proof(rlgtf_rest_straight facts)as RestStraight.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ StatsStraight StatsRun)as[M1[StatsFresh[StatsKept _]]];subst m1.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ FinishStraight FinishRun)as[M2[FinishFresh[FinishKept _]]];subst m2.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ HeadStraight HeadRun)as[M3[HeadFresh[HeadKept _]]];subst m3.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ RestStraight RestRun)as[Final[RestFresh[RestKept _]]];subst final.
 destruct(warp_fold_bind_success_facts _ _ _ _ Bind)as[ResultsDistinct[ResultsUnbound ResultsLength]].
 assert(TailStraight:forallb warp_fold_straightb(stats++finish++rlgt_head_code max_root head++rest)=true)
  by(rewrite !forallb_app,StatsStraight,FinishStraight,HeadStraight,RestStraight;reflexivity).
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ local memory env_tail memory
  (wr_straight_readonly _ TailStraight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Run))as[_[_ TailFacts]].
 rewrite Forall_forall in TailFacts.
 assert(Fact:forall instruction,In instruction(stats++finish++rlgt_head_code max_root head++rest)->
  floating_instruction_fact Index64 env_tail instruction)by(intros;apply TailFacts;assumption).
 assert(LocalKept:forall id value,mid id=Some value->local id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 assert(HeadEnvKept:forall id value,local id=Some value->env_h id=Some value)by(intros;apply HeadKept,FinishKept,StatsKept;assumption).
 assert(TailKept:forall id value,local id=Some value->env_tail id=Some value)by(intros;apply RestKept,HeadEnvKept;assumption).
 assert(ParentTail:forall id value,parent id=Some value->env_tail id=Some value)by(intros;apply TailKept,LocalKept,MidKept;assumption).
 assert(OutLength:List.length out=lanes)by(rewrite <-ResultsLength;exact(rlgtf_results facts)).
 (* The sum tree. *)
 assert(SumBinding:env_tail sum_root=Some(warp_fold_decode total)).
 { apply(wr_checked_root_binding wr_add_word wr_add_fact wr_add_sound levels second_results sum_nodes);
   [|apply Forall_forall|exact(rlgtf_sum_tree facts)].
   - intros lane Lane;apply TailKept.
     rewrite(warp_fold_bind_lookup _ _ _ _ Bind lane _(nth lane out(ScalarBinding(Poison Index))))
      by(apply nth_error_nth';lia).
     rewrite <-Sums by exact Lane;f_equal;symmetry;apply(warp_fold_decode_encode Index64).
     apply wrs_nth_typed;[rewrite OutLength;exact Typed|lia].
   - intros node Member;apply Fact,in_or_app;left;apply in_map;exact Member. }
 (* Root freshness and the roots in the earlier environments. *)
 assert(DefinedUnbound:forall id,In id first_results \/In id mid_ids \/In id second_results \/
  In id(runtime_prefix_result_ids stats)->parent id=None).
 { intros id[First|[Mid|[Second|Stat]]];[apply ParentFresh;left;exact First|apply ParentFresh;right;exact Mid| |].
   - destruct(parent id)as[v|]eqn:V;[|reflexivity];pose proof(MidKept _ _ V)as K;rewrite(ResultsUnbound id Second)in K;discriminate.
   - pose proof(StatsFresh id Stat)as Unbound;destruct(parent id)as[v|]eqn:V;[|reflexivity].
     rewrite(LocalKept _ _(MidKept _ _ V))in Unbound;discriminate. }
 assert(RootUnbound:forall id,parent id=None->root id=None).
 { intros id Unbound;destruct(root id)as[v|]eqn:V;[rewrite(RootKept _ _ V)in Unbound;discriminate|reflexivity]. }
 assert(MaxParent:parent max_root=None)
  by(apply DefinedUnbound;destruct(rlgtf_max_defined facts);[left|right;left];assumption).
 assert(SumParent:parent sum_root=None)
  by(apply DefinedUnbound;destruct(rlgtf_sum_defined facts);[right;right;left|right;right;right];assumption).
 assert(MaxStats:env_s max_root=Some(warp_fold_decode maximum))by(apply StatsKept,LocalKept,MaxMid).
 assert(SumStats:env_s sum_root=Some(warp_fold_decode total)).
 { destruct(rlgtf_sum_defined facts)as[Second|Stat].
   - destruct(In_nth_error _ _ Second)as[position At].
     assert(Position:(position<lanes)%nat)by(rewrite <-(rlgtf_results facts);apply nth_error_Some;rewrite At;discriminate).
     assert(OutAt:nth_error out position=Some(nth position out(ScalarBinding(Poison Index))))by(apply nth_error_nth';lia).
     pose proof(StatsKept _ _(warp_fold_bind_lookup _ _ _ _ Bind position _ _ At OutAt))as Bound.
     rewrite(RestKept _ _(HeadKept _ _(FinishKept _ _ Bound)))in SumBinding;injection SumBinding as <-;exact Bound.
   - pose proof(warp_fold_prefix_bound _ _ _ _ _ _ _ _ _ _ StatsStraight StatsRun _ Stat)as Bound.
     destruct(env_s sum_root)as[v|]eqn:V;[|contradiction].
     rewrite(RestKept _ _(HeadKept _ _(FinishKept _ _ V)))in SumBinding;exact SumBinding. }
 pose proof(rlgtf_distinct facts)as Distinct.
 inversion Distinct as[|? ? MaxOutside Distinct1];subst;inversion Distinct1 as[|? ? SumOutside Distinct2];subst.
 assert(FinishDistinct:NoDup finish_ids)by(apply NoDup_app_remove_r in Distinct2;exact Distinct2).
 (* The finish on the root environment. *)
 destruct(warp_fold_bind_succeeds[max_root;sum_root]root[warp_fold_decode maximum;warp_fold_decode total]
  ltac:(constructor;[intros[Same|[]];apply MaxOutside;left;exact Same|constructor;[intros[]|constructor]])
  ltac:(intros id[<-|[<-|[]]];apply RootUnbound;assumption)eq_refl)as[entry Entry].
 set(finish_scope:=fun id=>In id(wf_segment_names finish)).
 assert(FinishAgree:scoped_renamed_environment finish_scope(fun id=>id)env_s entry).
 { intros id Member;destruct(rlgtf_finish_support facts id Member)as[Result|[->|[->|Root]]].
   - destruct(rlgtf_finish_fresh facts id Result)as[NotFirst[NotMid[NotSecond[NotStat NotRoot]]]].
     assert(NotMax:id<>max_root)by(intro Same;subst;apply MaxOutside;right;apply in_or_app;left;exact Result).
     assert(NotSum:id<>sum_root)by(intro Same;subst;apply SumOutside;apply in_or_app;left;exact Result).
     rewrite(warp_fold_bind_outside _ _ _ _ Entry id ltac:(intros[Same|[Same|[]]];congruence)).
     rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ StatsRun id NotStat).
     rewrite(warp_fold_bind_outside _ _ _ _ Bind id NotSecond),(MidSame id NotFirst NotMid).
     destruct(parent id)as[v|]eqn:V;[|symmetry;apply RootUnbound;exact V].
     exfalso;pose proof(FinishFresh id Result)as Unbound;rewrite(StatsKept _ _(LocalKept _ _(MidKept _ _ V)))in Unbound;discriminate.
   - rewrite MaxStats;symmetry;exact(warp_fold_bind_lookup _ _ _ _ Entry 0 _ _ eq_refl eq_refl).
   - rewrite SumStats;symmetry;exact(warp_fold_bind_lookup _ _ _ _ Entry 1 _ _ eq_refl eq_refl).
   - pose proof(RootBound id Root)as Bound;destruct(root id)as[v|]eqn:V;[|contradiction].
     assert(NotMax:id<>max_root)by(intro Same;subst;rewrite(RootUnbound _ MaxParent)in V;discriminate).
     assert(NotSum:id<>sum_root)by(intro Same;subst;rewrite(RootUnbound _ SumParent)in V;discriminate).
     rewrite(warp_fold_bind_outside _ _ _ _ Entry id ltac:(intros[Same|[Same|[]]];congruence)),V.
     apply StatsKept,LocalKept,MidKept,RootKept;exact V. }
 assert(FinishRelated:Forall2(warp_fold_renamed_instruction finish_scope(fun id=>id))finish finish)
  by(apply wr_identity_related;[intros id Member;exact Member|exact FinishStraight]).
 assert(Identity:forall scope,scoped_renaming_injective scope(fun id=>id))by(intros scope a b _ _ Same;exact Same).
 destruct(warp_fold_renamed_prefix Index64 cfg context finish_scope(fun id=>id)finish finish env_s entry memory f1 f2 env_f memory
  (List.length finish)Context(Identity _)FinishRelated FinishAgree FinishRun(le_n _))as[finished[FinishTarget FinishAfter]].
 assert(FinishPure:eval_pure_prefix Index64 context finish entry=Returned finished)
  by(eapply wf_pure_prefix_eval;[exact(wf_pure_prefix _(wr_f32_pure _(rlgtf_finish_f32 facts)))|exact FinishTarget]).
 assert(FinishValue:forall id,In id finish_ids->exists v,env_f id=Some v /\finished id=Some v /\
  runtime_binding_check Index64 warp_fold_f32 v=true).
 { intros id Member.
   destruct(wr_f32_result _ _(rlgtf_finish_f32 facts)Member)as[operation[operands[Inside[Software Format]]]].
   pose proof(Fact _(ltac:(apply in_or_app;right;apply in_or_app;left;exact Inside)))as InstructionFact.
   unfold floating_instruction_fact in InstructionFact;rewrite Software in InstructionFact.
   destruct InstructionFact as[args[v[_[Eval Bound]]]].
   pose proof(warp_fold_prefix_bound _ _ _ _ _ _ _ _ _ _ FinishStraight FinishRun id Member)as FinishBound.
   destruct(env_f id)as[actual|]eqn:Actual;[|contradiction].
   assert(Same:actual=v)by(rewrite(RestKept _ _(HeadKept _ _ Actual))in Bound;injection Bound as <-;reflexivity).
   subst actual;exists v;split;[reflexivity|split].
   - rewrite <-(FinishAfter id(ltac:(unfold finish_scope,wf_segment_names;
      apply in_flat_map;exists(FloatingInstruction id operation operands);split;[exact Inside|left;reflexivity])));exact Actual.
   - pose proof(eval_floating_return_typed _ _ _ _ Eval)as Checked;rewrite Format in Checked;exact Checked. }
 assert(FinishWords:wr_finish_words max_root sum_root finish context root[maximum;total]=
  warp_fold_encodes(map(fun id=>match finished id with Some v=>v|None=>FloatingBinding(FloatPoison Binary32)end)finish_ids)).
 { unfold wr_finish_words;cbn[warp_fold_decodes map];rewrite Entry;cbn[bind_execution].
   unfold warp_fold_decodes in Entry;cbn in Entry;rewrite FinishPure;reflexivity. }
 (* The head. *)
 assert(HeadMember:forall instruction,In instruction(rlgt_head_code max_root head)->
  In instruction(stats++finish++rlgt_head_code max_root head++rest)).
 { intros instruction Member;apply in_or_app;right;apply in_or_app;right;apply in_or_app;left;exact Member. }
 destruct(proj1(TailFacts _(HeadMember _(or_introl eq_refl))))as[ivalues[ivalue[IArgs[IEval IBound]]]].
 cbn[lookup_scalars]in IArgs;rewrite(ParentTail _ _ Base),(ParentTail _ _ Column)in IArgs;cbn[bind_execution]in IArgs.
 injection IArgs as <-.
 destruct(rlgtf_head_add facts)as[HOp HResult].
 rewrite(wf_index_add_value _ _ _ _ HOp HResult IEval),wrs_small in IBound by lia.
 pose proof HeadRun as HeadParts;rewrite rlgt_head_split in HeadParts.
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ HeadParts)as[g1[env_i[n1[IndexRun HeadRest]]]].
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ HeadRest)as[g2[env_c[n2[CodeRun DiffRun]]]].
 pose proof(rlgec_straight _(rlgtf_canonical facts))as CodeStraight.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _(eq_refl:forallb warp_fold_straightb[rlgt_index_instruction head]=true)IndexRun)
  as[N1[_[IndexKept _]]];subst n1.
 pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ CodeRun)as CodeKept.
 pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ DiffRun)as DiffKept.
 assert(HeadTail:forall id value,env_h id=Some value->env_tail id=Some value)
  by(intros;eapply instruction_prefix_preserves_existing;[exact RestRun|assumption]).
 assert(IndexValue:env_i(gh_index head)=Some(ScalarBinding(Bits Index(base+column)))).
 { pose proof(warp_fold_prefix_bound _ _ _ _ _ _ _ _ _ _(eq_refl:forallb warp_fold_straightb[rlgt_index_instruction head]=true)
    IndexRun(gh_index head)ltac:(cbn;left;reflexivity))as Bound.
   destruct(env_i(gh_index head))as[v|]eqn:V;[|contradiction].
   rewrite(HeadTail _ _(DiffKept _ _(CodeKept _ _ V)))in IBound;exact IBound. }
 assert(FreeEnv:forall id,In id(rlge_free(rlgt_element head))->env_i id=root id).
 { intros id Free;pose proof(FreeBound id Free)as Bound;destruct(root id)as[v|]eqn:V;[|contradiction].
   apply IndexKept,FinishKept,StatsKept,LocalKept,MidKept,RootKept,V. }
 assert(CodeLoads:prefix_load_allocations_agree(gh_code head)env_i memory snapshot).
 { intros id found layout Member Known Layout.
   pose proof(rlgec_views _(rlgtf_canonical facts)id Member)as Free.
   rewrite(FreeEnv id Free)in Known;exact(RootViews id found layout Member Known Layout). }
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _(rlgec_readonly _(rlgtf_canonical facts))
  CodeLoads CodeRun)as[_ CodeSnapshot].
 destruct(rlge_copy_run(rlgt_element head)(gh_code head)(gh_index head)(gh_value head)cfg context snapshot root env_i env_c
  g1 g2 snapshot(base+column)(rlgtf_canonical facts)(rlgtf_self facts)Context IndexValue FreeEnv CodeSnapshot)as[_ Value].
 assert(Loaded:env_tail(gh_value head)=Some(warp_fold_decode(rlge_word cfg context snapshot root(rlgt_element head)(base+column))))
  by(apply HeadTail,DiffKept,Value).
 assert(MaxTail:env_tail max_root=Some(warp_fold_decode maximum))by(apply TailKept,LocalKept,MaxMid).
 assert(DiffMember:In(rlgt_difference_instruction max_root head)(rlgt_head_code max_root head)).
 { unfold rlgt_head_code;right;apply in_or_app;right;left;reflexivity. }
 pose proof(proj2(TailFacts _(HeadMember _ DiffMember)))as Difference.
 unfold floating_instruction_fact,rlgt_difference_instruction in Difference.
 cbn[floating_operation_hardware wr_subtract_operation]in Difference.
 destruct Difference as[da[dv[DA[DE DB]]]];cbn[lookup_bindings]in DA;rewrite Loaded,MaxTail in DA;
  cbn[bind_execution]in DA;injection DA as <-.
 assert(Numerator:env_tail numerator=Some(warp_fold_decode word)).
 { rewrite DB;unfold word,rlnt_difference,rln_subtract_word,rln_binary_word.
   rewrite(wr_eval_returned _ _ _ DE).
   f_equal;symmetry;exact(wr_f32_round wr_subtract_operation _ _ eq_refl DE). }
 split;[reflexivity|split;[exact IBound|]].
 (* The payload environment. *)
 assert(FinishUnbound:forall id,In id finish_ids->parent id=None).
 { intros id Member;pose proof(FinishFresh id Member)as Unbound;destruct(parent id)as[v|]eqn:V;[|reflexivity].
   rewrite(StatsKept _ _(LocalKept _ _(MidKept _ _ V)))in Unbound;discriminate. }
 destruct(rlgtf_numerator_fresh facts)as[NumFirst[NumMid[NumSecond[NumStat NumRoot]]]].
 assert(NumUnbound:parent numerator=None).
 { pose proof(HeadFresh numerator(rlgt_numerator_result max_root head))as Unbound.
   destruct(parent numerator)as[v|]eqn:V;[|reflexivity].
   rewrite(FinishKept _ _(StatsKept _ _(LocalKept _ _(MidKept _ _ V))))in Unbound;discriminate. }
 destruct(warp_fold_bind_succeeds(max_root::sum_root::finish_ids++[numerator])parent(warp_fold_decodes words)Distinct
  ltac:(intros id[<-|[<-|Member]];[exact MaxParent|exact SumParent|];apply in_app_or in Member as[Member|[<-|[]]];
   [apply FinishUnbound;exact Member|exact NumUnbound])
  ltac:(unfold words,warp_fold_decodes;rewrite FinishWords;unfold warp_fold_encodes;cbn[List.length map app];
   repeat rewrite ?length_map,?length_app;cbn[List.length];lia))
  as[payload Payload].
 assert(PayloadFinish:forall id,In id finish_ids->payload id=env_f id).
 { intros id Member;destruct(FinishValue id Member)as[v[Actual[Finished Checked]]];rewrite Actual.
   apply In_nth_error in Member as[position At].
   apply(warp_fold_bind_lookup _ _ _ _ Payload(S(S position)));[cbn;rewrite nth_error_app1;[exact At|apply nth_error_Some;rewrite At;discriminate]|].
   unfold words,warp_fold_decodes;rewrite FinishWords;cbn[map nth_error].
   assert(Position:(position<List.length finish_ids)%nat)by(apply nth_error_Some;rewrite At;discriminate).
   rewrite map_app,nth_error_app1 by(unfold warp_fold_encodes;rewrite !length_map;exact Position).
   unfold warp_fold_encodes;rewrite !map_map,nth_error_map,At;cbn.
   rewrite Finished;f_equal;eapply warp_fold_decode_encode;exact Checked. }
 assert(PayloadNum:payload numerator=Some(warp_fold_decode word)).
 { apply(warp_fold_bind_lookup _ _ _ _ Payload(S(S(List.length finish_ids)))).
   - cbn;rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity.
   - unfold words,warp_fold_decodes;rewrite FinishWords;cbn[map nth_error].
     unfold warp_fold_encodes;rewrite map_app,nth_error_app2 by(rewrite !length_map;lia).
     rewrite !length_map,Nat.sub_diag;reflexivity. }
 assert(EnvFMax:env_f max_root=Some(warp_fold_decode maximum))by(apply FinishKept;exact MaxStats).
 assert(EnvFSum:env_f sum_root=Some(warp_fold_decode total))by(apply FinishKept;exact SumStats).
 assert(PayloadMax:payload max_root=Some(warp_fold_decode maximum))by exact(warp_fold_bind_lookup _ _ _ _ Payload 0 _ _ eq_refl eq_refl).
 assert(PayloadSum:payload sum_root=Some(warp_fold_decode total))by exact(warp_fold_bind_lookup _ _ _ _ Payload 1 _ _ eq_refl eq_refl).
 assert(RootIds:forall id,In id(max_root::sum_root::finish_ids++[numerator])->env_h id=payload id).
 { intros id[<-|[<-|Member]].
   - rewrite PayloadMax;apply HeadKept,EnvFMax.
   - rewrite PayloadSum;apply HeadKept,EnvFSum.
   - apply in_app_or in Member as[Finish|[<-|[]]].
     + rewrite PayloadFinish by exact Finish;destruct(FinishValue id Finish)as[v[Actual _]];rewrite Actual;apply HeadKept,Actual.
     + rewrite PayloadNum.
       destruct(env_h numerator)as[v|]eqn:V;[rewrite(RestKept _ _ V)in Numerator;exact Numerator|].
       exfalso;exact(warp_fold_prefix_bound _ _ _ _ _ _ _ _ _ _ HeadStraight HeadRun numerator(rlgt_numerator_result max_root head)V). }
 (* The rest code on the payload environment. *)
 set(rest_scope:=fun id=>In id(wf_segment_names rest)).
 assert(RestAgree:scoped_renamed_environment rest_scope(fun id=>id)env_h payload).
 { intros id Member;destruct(In_dec Nat.eq_dec id(runtime_prefix_result_ids rest))as[Result|NotResult].
   - rewrite(RestFresh id Result).
     destruct(In_dec Nat.eq_dec id(max_root::sum_root::finish_ids++[numerator]))as[Root|NotRoot].
     + exfalso;pose proof(RestFresh id Result)as Unbound;rewrite RootIds in Unbound by exact Root.
       destruct Root as[<-|[<-|Root]];[rewrite PayloadMax in Unbound|rewrite PayloadSum in Unbound|];try discriminate.
       apply in_app_or in Root as[Finish|[<-|[]]];[rewrite PayloadFinish in Unbound by exact Finish;
        destruct(FinishValue id Finish)as[v[Actual _]];rewrite Actual in Unbound|rewrite PayloadNum in Unbound];discriminate.
     + rewrite(warp_fold_bind_outside _ _ _ _ Payload id NotRoot).
       symmetry;destruct(parent id)as[v|]eqn:V;[|reflexivity].
       pose proof(RestFresh id Result)as Unbound;rewrite(HeadKept _ _(FinishKept _ _(StatsKept _ _(LocalKept _ _(MidKept _ _ V)))))in Unbound;
       discriminate.
   - destruct(In_dec Nat.eq_dec id(max_root::sum_root::finish_ids++[numerator]))as[Root|NotRoot];[apply RootIds;exact Root|].
     destruct(rlgtf_rest_support facts id Member)as[Result|[Finish|[Same|[Same|[Same|[NotFirst[NotMid[NotSecond[NotStat NotHead]]]]]]]]];
      try contradiction;try(exfalso;apply NotRoot;subst;
       first[left;reflexivity|right;left;reflexivity|right;right;apply in_or_app;first[left;assumption|right;left;reflexivity]]).
     rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ HeadRun id NotHead).
     assert(NotFinish:~In id finish_ids)by(intro Inside;apply NotRoot;right;right;apply in_or_app;left;exact Inside).
     rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ FinishRun id NotFinish).
     rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ StatsRun id NotStat).
     rewrite(warp_fold_bind_outside _ _ _ _ Bind id NotSecond),(MidSame id NotFirst NotMid).
     rewrite(warp_fold_bind_outside _ _ _ _ Payload id NotRoot);reflexivity. }
 assert(RestRelated:Forall2(warp_fold_renamed_instruction rest_scope(fun id=>id))rest rest)
  by(apply wr_identity_related;[intros id Member;exact Member|exact RestStraight]).
 destruct(warp_fold_renamed_prefix Index64 cfg context rest_scope(fun id=>id)rest rest env_h payload memory f3 remaining env_tail memory
  (List.length rest)Context(Identity _)RestRelated RestAgree RestRun(le_n _))as[payload_env[RestTarget RestAfter]].
 rewrite Nat.sub_diag in RestTarget.
 assert(Loads:prefix_load_allocations_agree rest payload memory snapshot).
 { intros id binding layout Member Known Layout;destruct(Views id Member)as[NotFirst[NotMid[NotSecond NotTail]]].
   assert(NotRoot:~In id(max_root::sum_root::finish_ids++[numerator])).
   { rewrite(rlgtf_split facts)in NotTail;intros[<-|[<-|Inside]].
     - destruct(rlgtf_max_defined facts);contradiction.
     - destruct(rlgtf_sum_defined facts)as[Second|Stat];[contradiction|apply NotTail,wr_results_app;left;exact Stat].
     - apply in_app_or in Inside as[Finish|[<-|[]]].
       + apply NotTail,wr_results_app;right;apply wr_results_app;left;exact Finish.
       + apply NotTail,wr_results_app;right;apply wr_results_app;right;apply wr_results_app;left;apply rlgt_numerator_result. }
   rewrite(warp_fold_bind_outside _ _ _ _ Payload id NotRoot)in Known.
   exact(ViewAgree id binding layout Member Known Layout). }
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _(rlgtf_rest_readonly facts)Loads RestTarget)
  as[_ SnapshotRun].
 exists payload,payload_env;split;[exact Payload|split;[exact SnapshotRun|]].
 intros id Result;apply RestAfter;unfold rest_scope,wf_segment_names.
 unfold runtime_prefix_result_ids in Result;apply in_flat_map in Result as[instruction[Inside Here]].
 apply in_flat_map;exists instruction;split;[exact Inside|].
 assert(Straight:warp_fold_straightb instruction=true)by(rewrite forallb_forall in RestStraight;apply RestStraight;exact Inside).
 destruct instruction;cbn in Straight;try discriminate;cbn in Here|-*;destruct Here as[<-|[]];left;reflexivity.
Qed.
End Tail.
