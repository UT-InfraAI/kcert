(** Gathered score words and ordered packet folds for the two softmax reductions. *)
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
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowTailRun.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.warprow Require Import WarpRowSingleFold WarpRowPacketWord.

From Kcert.Analyses.warprow Require Import WarpRowPacketFold WarpRowLayerNormGatherElement.
Import ListNotations.
Open Scope Z_scope.

(** A checked copy of the gathered element is indexed by its defining SSA index.
    The same parsed packet coordinates and carry chain are used for both folds. *)
Definition wrg_codes:=list(nat*list structured_instruction).
Definition wrg_code(codes:wrg_codes)c:=
 match find(fun entry=>Nat.eqb(fst entry)(wc_index c))codes with
 | Some(_,code)=>code | None=>[] end.
Definition wrg_index s c:=ScalarInstruction(wc_index c)(wc_add c)[ws_step_base s;wc_column c].
Definition wrg_component_code kind exponential maximum s codes c:=
 wrg_index s c :: wrg_code codes c ++ wrs_word_code kind exponential maximum c.
Definition wrg_body_code kind exponential maximum s codes comps:=
 wrs_shared_code s++flat_map(wrg_component_code kind exponential maximum s codes)(flat_map wpc_words comps).
Definition wrg_components_word kind exponential (word:Z->Z) base maximum (columns:list Z)(seed:Z):=
 fold_left(fun carry column=>wrs_step_word kind exponential maximum carry(word(base+column)))columns seed.
Definition wrg_lane_step kind exponential word base pitch maximum packet lane index carry :=
 wrg_components_word kind exponential word(base+Z.of_nat index*pitch)maximum
  (wrp_word_columns packet lane)carry.
Definition wrg_fold_update kind exponential word base pitch maximum packet lanes index words :=
 map(fun lane=>wrg_lane_step kind exponential word base pitch maximum packet lane index(nth lane words 0))
  (seq 0 lanes).
Definition wrg_lane_words kind exponential word base pitch maximum packet lane count seed :=
 fold_left(fun carry index=>wrg_lane_step kind exponential word base pitch maximum packet lane index carry)
  (seq 0 count)seed.
Lemma wrg_fold_update_nth:forall kind exponential word base pitch maximum packet lanes items start lane,
 (lane<lanes)%nat->
 nth lane(fold_left(fun words index=>wrg_fold_update kind exponential word base pitch maximum packet lanes index words)items start)0=
 fold_left(fun carry index=>wrg_lane_step kind exponential word base pitch maximum packet lane index carry)items(nth lane start 0).
Proof.
 intros kind exponential word base pitch maximum packet lanes items;
 induction items as[|index rest IH];intros start lane Lane;cbn;[reflexivity|].
 rewrite IH by exact Lane;f_equal;unfold wrg_fold_update;rewrite wrs_nth_map_seq by exact Lane;reflexivity.
Qed.
Lemma wrg_single_word_fold:forall kind exponential word base pitch maximum packet lane items seed,
 nth 0(fold_left(fun words index=>[wrg_lane_step kind exponential word base pitch maximum packet lane index(nth 0 words 0)])items[seed])0=
 fold_left(fun carry index=>wrg_lane_step kind exponential word base pitch maximum packet lane index carry)items seed.
Proof.
 intros kind exponential word base pitch maximum packet lane items;
 induction items as[|index rest IH];intros seed;cbn;[reflexivity|apply IH].
Qed.
Lemma wrg_components_word_normal:forall kind exponential word base maximum columns seed,
 wrs_normal seed=seed->
 wrs_normal(wrg_components_word kind exponential word base maximum columns seed)=
  wrg_components_word kind exponential word base maximum columns seed.
Proof.
 intros kind exponential word base maximum columns;unfold wrg_components_word.
 induction columns as[|column rest IH];intros seed Normal;cbn[fold_left];[exact Normal|].
 apply IH;unfold wrs_step_word;unfold wrs_normal at 1;rewrite wrs_decode_normal;reflexivity.
Qed.
Lemma wrg_word_result:forall kind exponential maximum c local word carry mword,
 (forall instruction,In instruction(wrs_word_code kind exponential maximum c)->
 floating_instruction_fact Index64 local instruction)->
 local(wc_value c)=Some(warp_fold_decode word)->local(wc_carry c)=Some(warp_fold_decode carry)->
 (kind=WrsSum->local maximum=Some(warp_fold_decode mword))->
 (kind=WrsSum->floating_operation_hardware exponential=false /\floating_operation_result exponential=FloatingType Binary32)->
 local(wc_result c)=Some(warp_fold_decode(wrs_step_word kind exponential mword carry word)).
Proof.
 intros kind exponential maximum c local word carry mword Fact Loaded Carry Maximum Software.
 unfold wrs_step_word;rewrite wrs_decode_normal.
 destruct kind.
 - apply(wr_max_sound local(wrs_max_node c));[|exact Carry|exact Loaded].
   apply Forall_forall;intros instruction Inside;apply(Fact instruction Inside).
 - destruct(Software eq_refl)as[Soft ExpResult].
   pose proof(Maximum eq_refl)as MaxBound.
   pose proof(Fact _(or_introl eq_refl))as Difference.
   pose proof(Fact _(or_intror(or_introl eq_refl)))as Exponential.
   pose proof(Fact _(or_intror(or_intror(or_introl eq_refl))))as Sum.
   unfold floating_instruction_fact in Difference,Exponential,Sum;rewrite Soft in Exponential.
   cbn[floating_operation_hardware wr_subtract_operation wr_add_operation]in Difference,Sum.
   destruct Difference as[da[dv[DA[DE DB]]]];cbn[lookup_bindings]in DA;rewrite Loaded,MaxBound in DA;
    cbn[bind_execution]in DA;injection DA as <-.
   destruct Exponential as[ea[ev[EA[EE EB]]]];cbn[lookup_bindings]in EA;rewrite DB in EA;cbn[bind_execution]in EA;injection EA as <-.
   assert(ExpWord:local(wc_second c)=Some(warp_fold_decode(wrs_exp_word exponential mword
    word))).
   { rewrite EB;unfold wrs_exp_word;rewrite(wr_eval_returned _ _ _ DE),(wr_eval_returned _ _ _ EE).
     f_equal;symmetry;eapply wr_f32_round;[exact ExpResult|exact EE]. }
   apply(wr_add_sound local{|ordered_node_result:=wc_result c;ordered_node_left:=wc_carry c;ordered_node_right:=wc_second c|});
    [exact Sum|exact Carry|exact ExpWord].
Qed.

Lemma wrg_chain_words:forall kind exponential maximum word base mword local components,
 (forall c column,In c components->local(wc_column c)=Some(ScalarBinding(Bits Index column))->
  0<=base+column<4611686018427387904->local(wc_value c)=Some(warp_fold_decode(word(base+column))))->
 (forall c instruction,In c components->In instruction(wrs_word_code kind exponential maximum c)->
  floating_instruction_fact Index64 local instruction)->
 (kind=WrsSum->local maximum=Some(warp_fold_decode mword))->
 (kind=WrsSum->floating_operation_hardware exponential=false /\floating_operation_result exponential=FloatingType Binary32)->
 forall columns carry result seed,
 Forall2(fun c column=>local(wc_column c)=Some(ScalarBinding(Bits Index column)) /\
  0<=base+column<4611686018427387904)components columns->
 wrp_chain carry result components->local carry=Some(warp_fold_decode seed)->
 local result=Some(warp_fold_decode(wrg_components_word kind exponential word base mword columns seed)).
Proof.
 intros kind exponential maximum word base mword local components.
 induction components as[|c rest IH];intros Values Facts Maximum Software columns carry result seed Coordinates Chain Carry.
 - inversion Coordinates;subst;cbn in Chain;subst result;exact Carry.
 - inversion Coordinates as[|first column others following[Column Range]Tail];subst.
   cbn in Chain;destruct Chain as[Head Chain].
   pose proof(wrg_word_result kind exponential maximum c local(word(base+column))seed mword
    (fun i Inside=>Facts c i(or_introl eq_refl)Inside)(Values c column(or_introl eq_refl)Column Range)
    ltac:(rewrite Head;exact Carry)Maximum Software)as Result.
   unfold wrg_components_word;cbn[fold_left];eapply IH with(carry:=wc_result c);try assumption.
   + intros q off InQ;apply Values;right;exact InQ.
   + intros q instr InQ;apply (Facts q instr);right;exact InQ.
Qed.
Record wrg_fold_facts kind exponential(maximum:nat)element (syntax:warp_fold_syntax)s codes(packet:nat)(comps:list wrp_component):Prop:={
 wgf_body:wf_body syntax=wrg_body_code kind exponential maximum s codes comps;
 wgf_induction:ws_induction s=wf_induction syntax;
 wgf_arguments:wf_arguments syntax=map wpc_carry comps;
 wgf_yields:wf_yields syntax=map wpc_result comps;
 wgf_types:wf_types syntax=repeat warp_fold_f32(List.length comps);
 wgf_mul:scalar_instruction(ws_mul s)=Binary Mul /\ scalar_result(ws_mul s)=Index;
 wgf_add:scalar_instruction(ws_base_add s)=Binary Add /\ scalar_result(ws_base_add s)=Index;
 wgf_component_add:Forall(fun c=>scalar_instruction(wc_add c)=Binary Add /\scalar_result(wc_add c)=Index)
  (flat_map wpc_words comps);
 wgf_software:kind=WrsSum->floating_operation_hardware exponential=false /\floating_operation_result exponential=FloatingType Binary32;
 wgf_readonly:readonly_prefix_checkb(wf_body syntax)=true;
 wgf_views:rlge_views_withinb element(wf_body syntax)=true;
 wgf_copies:Forall(fun c=>rlge_copyb element(wrg_code codes c)(wc_index c)(wc_value c)=true)(flat_map wpc_words comps);
 wgf_packet:Forall(fun c=>List.length(wpc_words c)=packet /\ wrp_chain(wpc_carry c)(wpc_result c)(wpc_words c))comps}.
Section Fold.
Variable kind:wrs_kind.
Variable exponential:floating_operation.
Variable maximum:nat.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable codes:wrg_codes.
Variable element:rlge_element.
Variable packet:nat.
Variable comps:list wrp_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Variable root:runtime_environment.
Hypothesis canonical:rlge_canonical element.
Hypothesis facts:wrg_fold_facts kind exponential maximum element syntax s codes packet comps.
Notation read_word:=(rlge_word cfg context snapshot root element).
Notation lanes:=(List.length comps).
Lemma wrg_body_member:forall c instruction,In c(flat_map wpc_words comps)->
 In instruction(wrg_component_code kind exponential maximum s codes c)->In instruction(wf_body syntax).
Proof.
 intros c instruction Member Inside;rewrite(wgf_body _ _ _ _ _ _ _ _ _ facts).
 unfold wrg_body_code;apply in_or_app;right;apply in_flat_map;exists c;auto.
Qed.
Lemma wrg_body_straight:forallb warp_fold_straightb(wf_body syntax)=true.
Proof.
 rewrite(wgf_body _ _ _ _ _ _ _ _ _ facts);unfold wrg_body_code;rewrite forallb_app;apply Bool.andb_true_iff;split;[reflexivity|].
 apply forallb_forall;intros instruction Member;apply in_flat_map in Member as[c[Comp Inside]].
 pose proof(wgf_copies _ _ _ _ _ _ _ _ _ facts)as Copies;rewrite Forall_forall in Copies.
 pose proof(rlge_copy_straight _ _ _ _(Copies c Comp))as Straight.
 unfold wrg_component_code in Inside;destruct Inside as[<-|Inside];[reflexivity|].
 apply in_app_or in Inside as[Code|Word];[rewrite forallb_forall in Straight;apply Straight;exact Code|].
 destruct kind;cbn in Word;repeat destruct Word as[<-|Word];try reflexivity;contradiction.
Qed.
Lemma wrg_body_split:forall c,In c(flat_map wpc_words comps)->exists before after,
 wf_body syntax=before++[wrg_index s c]++(wrg_code codes c++after).
Proof.
 intros c Member;apply in_split in Member as[prior[later Parts]].
 eexists (wrs_shared_code s++flat_map(wrg_component_code kind exponential maximum s codes)prior).
 eexists (wrs_word_code kind exponential maximum c++flat_map(wrg_component_code kind exponential maximum s codes)later).
 rewrite(wgf_body _ _ _ _ _ _ _ _ _ facts);unfold wrg_body_code;rewrite Parts,flat_map_app;cbn[flat_map].
 unfold wrg_component_code;rewrite <-!app_assoc;cbn[app];rewrite <-!app_assoc;reflexivity.
Qed.
Theorem wrg_iteration:forall parent iv carried next final fuel memory base pitch mword,
 check_execution_context Index64 context=Returned tt->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 (forall lane,(lane<lanes)%nat->Forall2(fun c column=>
  parent(wc_column c)=Some(ScalarBinding(Bits Index column)) /\ 0<=column<Z.of_nat(lanes*packet))
  (wpc_words(nth lane comps wrp_default_component))(wrp_word_columns packet lane))->
 (kind=WrsSum->parent maximum=Some(warp_fold_decode mword))->
 0<=iv<4611686018427387904->0<=base->0<=pitch->base+iv*pitch+Z.of_nat(lanes*packet)<4611686018427387904->
 (forall id,In id(rlge_free element)->parent id=root id /\root id<>None)->
 (forall id binding view,In id(readonly_prefix_views(rlge_code element))->root id=Some binding->
  runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 runtime_arguments_check Index64(wf_types syntax)carried=true->
 bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  (fun local=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)local memory)=
  Returned(next,final)->
 final=memory /\ warp_fold_encodes next=map(fun lane=>
  wrg_components_word kind exponential read_word(base+iv*pitch)mword
   (wrp_word_columns packet lane)(nth lane(warp_fold_encodes carried)0))(seq 0 lanes).
Proof.
 intros parent iv carried next final fuel memory base pitch mword Context Pitch Base Columns Maximum
  IvLow BaseLow PitchLow Range FreeRoot RootViews Typed Run.
 destruct(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  as[entry| | | |]eqn:Entry;cbn[bind_execution]in Run;try discriminate.
 unfold wf_fold_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Yield]]]].
 destruct(warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield)as[Lookup[FinalState NextTyped]];subst final.
 pose proof wrg_body_straight as Straight.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Prefix)as[StateMemory[Fresh[Kept _]]];subst state.
 split;[reflexivity|].
 assert(EntryKept:forall id value,parent id=Some value->entry id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 assert(EntryFree:forall id,In id(rlge_free element)->entry id=root id).
 { intros id Member;destruct(FreeRoot id Member)as[Same Bound].
   destruct(root id)as[v|]eqn:V;[|contradiction];apply EntryKept;exact Same. }
 assert(Views:prefix_load_allocations_agree(wf_body syntax)entry memory snapshot).
 { intros id found layout Member Known Layout.
   pose proof(rlge_views_within _ _ _(wgf_views _ _ _ _ _ _ _ _ _ facts)Member)as Canonical.
   rewrite(EntryFree id(rlgec_views _ canonical id Canonical))in Known.
   exact(RootViews id found layout Canonical Known Layout). }
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _(wgf_readonly _ _ _ _ _ _ _ _ _ facts)Views Prefix)
  as[_ SnapshotPrefix].
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ entry snapshot local snapshot
  (wr_straight_readonly _ Straight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ SnapshotPrefix))as[_[_ RunFacts]].
 rewrite Forall_forall in RunFacts.
 assert(Kept':forall id value,parent id=Some value->local id=Some value)by(intros;apply Kept,EntryKept;assumption).
 assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value)by exact wrs_small.
 (* The shared step base. *)
 assert(Induction:local(ws_induction s)=Some(ScalarBinding(Bits Index iv))).
 { rewrite(wgf_induction _ _ _ _ _ _ _ _ _ facts);apply Kept.
   rewrite(warp_fold_bind_lookup _ _ _ _ Entry 0 _ _ eq_refl eq_refl),Small by nia;reflexivity. }
 assert(SharedMember:forall instruction,In instruction(wrs_shared_code s)->In instruction(wf_body syntax)).
 { intros instruction Member;rewrite(wgf_body _ _ _ _ _ _ _ _ _ facts);unfold wrg_body_code;apply in_or_app;left;exact Member. }
 destruct(proj1(RunFacts _(SharedMember _(or_introl eq_refl))))as[ovalues[ovalue[OArgs[OEval OBound]]]].
 cbn[lookup_scalars]in OArgs;rewrite Induction,(Kept' _ _ Pitch)in OArgs;cbn[bind_execution]in OArgs;injection OArgs as <-.
 destruct(wgf_mul _ _ _ _ _ _ _ _ _ facts)as[MulOp MulResult].
 rewrite(wf_mul_value _ _ _ _ MulOp MulResult OEval),Small in OBound by nia.
 destruct(proj1(RunFacts _(SharedMember _(or_intror(or_introl eq_refl)))))as[bvalues[bvalue[BArgs[BEval BBound]]]].
 cbn[lookup_scalars]in BArgs;rewrite(Kept' _ _ Base),OBound in BArgs;cbn[bind_execution]in BArgs;injection BArgs as <-.
 destruct(wgf_add _ _ _ _ _ _ _ _ _ facts)as[AddOp AddResult].
 rewrite(wf_index_add_value _ _ _ _ AddOp AddResult BEval),Small in BBound by nia.
 (* Each lane's packet is the checked ordered carry chain. *)
 assert(Carried:forall lane,(lane<lanes)%nat->
  local(wpc_carry(nth lane comps wrp_default_component))=Some(nth lane carried(ScalarBinding(Poison Index)))).
 { intros lane Lane;apply Kept.
   apply(warp_fold_bind_lookup _ _ _ _ Entry(S lane)).
   - cbn;rewrite(wgf_arguments _ _ _ _ _ _ _ _ _ facts),nth_error_map.
     rewrite(nth_error_nth' comps wrp_default_component Lane);reflexivity.
   - cbn;apply nth_error_nth';rewrite(warp_fold_arguments_length _ _ _ Typed),(wgf_types _ _ _ _ _ _ _ _ _ facts),repeat_length;exact Lane. }
 assert(CarriedLength:List.length carried=lanes)
  by(rewrite(warp_fold_arguments_length _ _ _ Typed),(wgf_types _ _ _ _ _ _ _ _ _ facts),repeat_length;reflexivity).
 assert(Loaded:forall c column,In c(flat_map wpc_words comps)->
  local(wc_column c)=Some(ScalarBinding(Bits Index column))->0<=base+iv*pitch+column<4611686018427387904->
  local(wc_value c)=Some(warp_fold_decode(read_word(base+iv*pitch+column)))).
 { intros c column Member Col Bound.
   assert(Fact:forall instruction,In instruction(wrg_component_code kind exponential maximum s codes c)->
    complete_readonly_fact Index64 cfg context snapshot local instruction).
   { intros instruction Inside;apply RunFacts,(wrg_body_member c);assumption. }
   destruct(proj1(Fact _(or_introl eq_refl)))as[ivalues[ivalue[IArgs[IEval IBound]]]].
   cbn[lookup_scalars]in IArgs;rewrite BBound,Col in IArgs;cbn[bind_execution]in IArgs.
   injection IArgs as <-.
   pose proof(wgf_component_add _ _ _ _ _ _ _ _ _ facts)as Adds;rewrite Forall_forall in Adds.
   destruct(Adds c Member)as[COp CResult].
   rewrite(wf_index_add_value _ _ _ _ COp CResult IEval),Small in IBound by nia.
   (* The copy of the element code, from the snapshot run of the body. *)
   destruct(wrg_body_split c Member)as[before[after Split]].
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
   assert(IndexValue:env2(wc_index c)=Some(ScalarBinding(Bits Index(base+iv*pitch+column)))).
   { pose proof(warp_fold_prefix_bound _ _ _ _ _ _ _ _ _ _ IndexStraight IndexRun(wc_index c)
      ltac:(cbn;left;reflexivity))as Defined.
     destruct(env2(wc_index c))as[v|]eqn:V;[|contradiction].
     rewrite(Kept4 _ _(Kept3 _ _ V))in IBound;exact IBound. }
   assert(FreeEnv:forall id,In id(rlge_free element)->env2 id=root id).
   { intros id Free;rewrite <-(EntryFree id Free).
     destruct(entry id)as[v|]eqn:V;[apply Kept2,Kept1,V|].
     exfalso;rewrite(EntryFree id Free)in V;exact(proj2(FreeRoot id Free)V). }
   pose proof(wgf_copies _ _ _ _ _ _ _ _ _ facts)as Copies;rewrite Forall_forall in Copies.
   destruct(rlge_copy_run element(wrg_code codes c)(wc_index c)(wc_value c)cfg context snapshot root env2 env3 f2 f3 m3
    (base+iv*pitch+column)canonical(Copies c Member)Context IndexValue FreeEnv CodeRun)as[_ Value].
   apply Kept4,Value. }
 assert(Word:forall lane,(lane<lanes)%nat->
  local(wpc_result(nth lane comps wrp_default_component))=Some(warp_fold_decode(
   wrg_components_word kind exponential read_word(base+iv*pitch)mword
    (wrp_word_columns packet lane)(nth lane(warp_fold_encodes carried)0)))).
 { intros lane Lane;set(component:=nth lane comps wrp_default_component).
   assert(Member:In component comps)by(apply nth_In;exact Lane).
   apply wrg_chain_words with(maximum:=maximum)(carry:=wpc_carry component)(components:=wpc_words component).
   - intros c column Inside;apply Loaded,in_flat_map;exists component;auto.
   - intros c instruction Inside InCode;apply(proj2(RunFacts instruction ltac:(apply(wrg_body_member c);
      [apply in_flat_map;exists component;auto|unfold wrg_component_code;right;apply in_or_app;right;exact InCode]))).
   - intros Kind;apply Kept',Maximum,Kind.
   - exact(wgf_software _ _ _ _ _ _ _ _ _ facts).
   - pose proof(Columns lane Lane)as Coordinates;fold component in Coordinates.
     induction Coordinates as[|c column cs columns[Column ColumnRange]Tail IH];constructor;try exact IH.
     split;[apply Kept';exact Column|nia].
   - pose proof(wgf_packet _ _ _ _ _ _ _ _ _ facts)as PacketFacts.
     rewrite Forall_forall in PacketFacts;exact(proj2(PacketFacts component Member)).
   - unfold component;rewrite Carried by exact Lane;unfold warp_fold_encodes.
     rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
     rewrite map_nth,(warp_fold_decode_encode Index64);[reflexivity|].
     apply wrs_nth_typed;[rewrite CarriedLength,<-(wgf_types _ _ _ _ _ _ _ _ _ facts);exact Typed|lia]. }
 apply(nth_ext _ _ 0 0).
 - rewrite warp_fold_encodes_length,length_map,length_seq,(warp_fold_lookup_length _ _ _ Lookup),(wgf_yields _ _ _ _ _ _ _ _ _ facts),length_map;reflexivity.
 - intros lane Lane;rewrite warp_fold_encodes_length,(warp_fold_lookup_length _ _ _ Lookup),(wgf_yields _ _ _ _ _ _ _ _ _ facts),length_map in Lane.
   rewrite wrs_nth_map_seq by exact Lane.
   pose proof(warp_fold_lookup_nth _ _ _ lane Lookup ltac:(rewrite(wgf_yields _ _ _ _ _ _ _ _ _ facts),length_map;exact Lane))as Found.
   rewrite(wgf_yields _ _ _ _ _ _ _ _ _ facts)in Found.
   rewrite(nth_indep _ 0%nat(wpc_result wrp_default_component))in Found by(rewrite length_map;exact Lane).
   rewrite map_nth,(Word lane Lane)in Found;injection Found as Found.
   unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))
    by(rewrite length_map,(warp_fold_lookup_length _ _ _ Lookup),(wgf_yields _ _ _ _ _ _ _ _ _ facts),length_map;exact Lane).
   rewrite map_nth,<-Found.
   apply wrg_components_word_normal.
   unfold wrs_normal,warp_fold_encodes.
   rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
   rewrite map_nth,(warp_fold_decode_encode Index64);[reflexivity|].
   apply wrs_nth_typed;[rewrite CarriedLength,<-(wgf_types _ _ _ _ _ _ _ _ _ facts);exact Typed|lia].
Qed.
End Fold.

Section Run.
Variable kind:wrs_kind.
Variable exponential:floating_operation.
Variable maximum:nat.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable codes:wrg_codes.
Variable element:rlge_element.
Variable packet:nat.
Variable comps:list wrp_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Variable root:runtime_environment.
Hypothesis canonical:rlge_canonical element.
Hypothesis facts:wrg_fold_facts kind exponential maximum element syntax s codes packet comps.
Notation read_word:=(rlge_word cfg context snapshot root element).
Notation lanes:=(List.length comps).

(** The whole source fold: component [j] ends with lane [j]'s closed-form word. *)
Theorem wrg_fold_run:forall parent fuel memory local final count base pitch mword seed,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))->parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))->0<=count<4611686018427387904->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 (forall lane,(lane<lanes)%nat->Forall2(fun c column=>parent(wc_column c)=Some(ScalarBinding(Bits Index column)) /\
  0<=column<Z.of_nat(lanes*packet))(wpc_words(nth lane comps wrp_default_component))(wrp_word_columns packet lane))->
 (kind=WrsSum->parent maximum=Some(warp_fold_decode mword))->
 0<=base->0<=pitch->base+count*pitch+Z.of_nat(lanes*packet)<4611686018427387904->
 (forall id,In id(rlge_free element)->parent id=root id /\root id<>None)->
 (forall id binding view,In id(readonly_prefix_views(rlge_code element))->root id=Some binding->
  runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 List.length(wf_initial syntax)=lanes->
 (forall position,(position<lanes)%nat->nth position(wf_initial syntax)0%nat=nth 0(wf_initial syntax)0%nat)->
 parent(nth 0(wf_initial syntax)0%nat)=Some seed->
 eval_instruction_in_context Index64 cfg context fuel(eval_region_in_context fuel Index64 cfg context)(wf_fold_instruction syntax)
  parent memory=Returned(local,final)->
 final=memory /\exists out,bind_runtime_values parent(wf_results syntax)out=Returned local /\
 runtime_arguments_check Index64(wf_types syntax)out=true /\List.length out=lanes /\
 forall lane,(lane<lanes)%nat->nth lane(warp_fold_encodes out)0=
  wrg_lane_words kind exponential read_word base pitch mword packet lane(Z.to_nat count)
   (warp_fold_encode seed).
Proof.
 intros parent fuel memory local final count base pitch mword seed Context Zero One Count CountRange Pitch Base Columns
  Maximum BaseLow PitchLow Range FreeRoot RootViews InitialLength Initials Seed Loop.
 assert(Half:0<=count<scalar_half Index64 Index)by(change(scalar_half Index64 Index)with 9223372036854775808;lia).
 destruct(warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Zero Count One Half Loop)as[values[out[Initial[Typed[Run Bind]]]]].
 set(source_body:=fun index carried state=>bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)
    (ScalarBinding(make_bits Index64 Index index)::carried))
    (fun environment=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)environment state)).
 change(run_runtime_for fuel Index64(wf_types syntax)source_body 0 count 1 values memory=Returned(out,final))in Run.
 assert(CountNat:count=Z.of_nat(0+Z.to_nat count))by lia.
 rewrite CountNat in Run;change 0 with(Z.of_nat 0)in Run.
 destruct(wrs_loop_update fuel Index64(wf_types syntax)source_body
  (wrg_fold_update kind exponential read_word base pitch mword packet lanes)memory(Z.to_nat count))
  with(count:=Z.to_nat count)(start:=0%nat)(values:=values)(out:=out)(final:=final)as[Final Fold];
  [| |lia|exact Typed|exact Run|].
 - intros index carried next Index Checked Step.
   destruct(wrg_iteration kind exponential maximum syntax s codes element packet comps cfg context snapshot root canonical facts parent(Z.of_nat index)carried next memory
    fuel memory base pitch mword Context Pitch Base Columns Maximum ltac:(lia)BaseLow PitchLow ltac:(nia)FreeRoot RootViews Checked Step)
    as[_ Words].
   rewrite Words;reflexivity.
 - intros index carried next state Step.
   unfold source_body in Step.
   destruct(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index(Z.of_nat index))::carried))
    as[entry| | | |]eqn:Entry;cbn[bind_execution]in Step;try discriminate.
   unfold wf_fold_region in Step.
   destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Step)as[remaining[env[middle[Prefix Yield]]]].
   destruct(warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield)as[_[<- _]].
   exact(proj1(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _(wrg_body_straight kind exponential maximum syntax s codes element packet comps facts)Prefix)).
 - assert(OutTyped:runtime_arguments_check Index64(wf_types syntax)out=true)
    by(unfold run_runtime_for in Run;eapply run_typed_for_result_typed;[exact Typed|exact Run]).
   split;[exact Final|exists out;split;[exact Bind|split;[exact OutTyped|split]]].
   + rewrite(warp_fold_arguments_length _ _ _ OutTyped),(wgf_types _ _ _ _ _ _ _ _ _ facts),repeat_length;reflexivity.
   + intros lane Lane;rewrite Fold,wrg_fold_update_nth by exact Lane.
     unfold wrg_lane_words;f_equal.
     assert(Length:List.length values=List.length(wf_initial syntax))by(eapply warp_fold_lookup_length;exact Initial).
     pose proof(warp_fold_lookup_nth _ _ _ lane Initial ltac:(lia))as Found.
     rewrite(Initials lane Lane),Seed in Found;injection Found as Found.
     unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
     rewrite map_nth,<-Found;reflexivity.
Qed.
End Run.
