(** Packet source folds: each lane carries one FP32 word and executes
    a checked chain of P existing word templates per step. *)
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

From Kcert.Analyses.warprow Require Import WarpRowSingleFold WarpRowPacketWord.

Record wrp_component := {wpc_carry:nat;wpc_result:nat;wpc_words:list wrs_component}.
Definition wrp_default_component := {|wpc_carry:=0;wpc_result:=0;wpc_words:=[]|}%nat.
Definition wrp_component_code kind exponential maximum s component :=
 flat_map(wrs_component_code kind exponential maximum s)(wpc_words component).
Definition wrp_body_code kind exponential maximum s comps :=
 wrs_shared_code s++flat_map(wrp_component_code kind exponential maximum s)comps.
Definition wrp_word_columns packet lane := map Z.of_nat(seq(lane*packet)packet).
Definition wrp_lane_step kind exponential cfg context snapshot binding base pitch maximum packet lane index carry :=
 wrp_components_word kind exponential cfg context snapshot binding(base+Z.of_nat index*pitch)maximum
  (wrp_word_columns packet lane)carry.
Definition wrp_fold_update kind exponential cfg context snapshot binding base pitch maximum packet lanes index words :=
 map(fun lane=>wrp_lane_step kind exponential cfg context snapshot binding base pitch maximum packet lane index(nth lane words 0))
  (seq 0 lanes).
Definition wrp_lane_words kind exponential cfg context snapshot binding base pitch maximum packet lane count seed :=
 fold_left(fun carry index=>wrp_lane_step kind exponential cfg context snapshot binding base pitch maximum packet lane index carry)
  (seq 0 count)seed.
Lemma wrp_fold_update_nth:forall kind exponential cfg context snapshot binding base pitch maximum packet lanes items start lane,
 (lane<lanes)%nat->
 nth lane(fold_left(fun words index=>wrp_fold_update kind exponential cfg context snapshot binding base pitch maximum packet lanes index words)items start)0=
 fold_left(fun carry index=>wrp_lane_step kind exponential cfg context snapshot binding base pitch maximum packet lane index carry)items(nth lane start 0).
Proof.
 intros kind exponential cfg context snapshot binding base pitch maximum packet lanes items;
 induction items as[|index rest IH];intros start lane Lane;cbn;[reflexivity|].
 rewrite IH by exact Lane;f_equal;unfold wrp_fold_update;rewrite wrs_nth_map_seq by exact Lane;reflexivity.
Qed.
Lemma wrp_single_word_fold:forall kind exponential cfg context snapshot binding base pitch maximum packet lane items seed,
 nth 0(fold_left(fun words index=>[wrp_lane_step kind exponential cfg context snapshot binding base pitch maximum packet lane index(nth 0 words 0)])items[seed])0=
 fold_left(fun carry index=>wrp_lane_step kind exponential cfg context snapshot binding base pitch maximum packet lane index carry)items seed.
Proof.
 intros kind exponential cfg context snapshot binding base pitch maximum packet lane items;
 induction items as[|index rest IH];intros seed;cbn;[reflexivity|apply IH].
Qed.
Lemma wrp_lane_step_one:forall kind exponential cfg context snapshot binding base pitch maximum lane index carry,
 wrp_lane_step kind exponential cfg context snapshot binding base pitch maximum 1 lane index carry=
 wrs_lane_step kind exponential cfg context snapshot binding base pitch maximum lane index carry.
Proof.
 intros;unfold wrp_lane_step,wrp_components_word,wrp_word_columns,wrs_lane_step.
 cbn[seq map fold_left];rewrite Nat.mul_1_r;reflexivity.
Qed.
Lemma wrp_components_word_normal:forall kind exponential cfg context snapshot binding base maximum columns seed,
 wrs_normal seed=seed->
 wrs_normal(wrp_components_word kind exponential cfg context snapshot binding base maximum columns seed)=
  wrp_components_word kind exponential cfg context snapshot binding base maximum columns seed.
Proof.
 intros kind exponential cfg context snapshot binding base maximum columns;unfold wrp_components_word.
 induction columns as[|column rest IH];intros seed Normal;cbn[fold_left];[exact Normal|].
 apply IH;unfold wrs_step_word;unfold wrs_normal at 1;rewrite wrs_decode_normal;reflexivity.
Qed.
Record wrp_fold_facts kind exponential(maximum:nat)(syntax:warp_fold_syntax)s(packet:nat)(comps:list wrp_component):Prop:={
 wrpf_body:wf_body syntax=wrp_body_code kind exponential maximum s comps;
 wrpf_induction:ws_induction s=wf_induction syntax;
 wrpf_arguments:wf_arguments syntax=map wpc_carry comps;
 wrpf_yields:wf_yields syntax=map wpc_result comps;
 wrpf_types:wf_types syntax=repeat warp_fold_f32(List.length comps);
 wrpf_mul:scalar_instruction(ws_mul s)=Binary Mul /\ scalar_result(ws_mul s)=Index;
 wrpf_add:scalar_instruction(ws_base_add s)=Binary Add /\ scalar_result(ws_base_add s)=Index;
 wrpf_component_add:Forall(fun c=>scalar_instruction(wc_add c)=Binary Add /\scalar_result(wc_add c)=Index)
  (flat_map wpc_words comps);
 wrpf_software:kind=WrsSum->floating_operation_hardware exponential=false /\floating_operation_result exponential=FloatingType Binary32;
 wrpf_readonly:readonly_prefix_checkb(wf_body syntax)=true;
 wrpf_packet:Forall(fun c=>List.length(wpc_words c)=packet /\ wrp_chain(wpc_carry c)(wpc_result c)(wpc_words c))comps}.
Section Fold.
Variable kind:wrs_kind.
Variable exponential:floating_operation.
Variable maximum:nat.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable packet:nat.
Variable comps:list wrp_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Hypothesis facts:wrp_fold_facts kind exponential maximum syntax s packet comps.
Notation lanes:=(List.length comps).
Lemma wrp_body_member:forall component word instruction,In component comps->In word(wpc_words component)->
 In instruction(wrs_component_code kind exponential maximum s word)->In instruction(wf_body syntax).
Proof.
 intros component word instruction Component Word Inside;rewrite(wrpf_body _ _ _ _ _ _ _ facts).
 unfold wrp_body_code;apply in_or_app;right;apply in_flat_map;exists component;split;[exact Component|].
 unfold wrp_component_code;apply in_flat_map;exists word;auto.
Qed.
Lemma wrp_body_straight:forallb warp_fold_straightb(wf_body syntax)=true.
Proof.
 rewrite(wrpf_body _ _ _ _ _ _ _ facts);unfold wrp_body_code;rewrite forallb_app;apply Bool.andb_true_iff;split;[reflexivity|].
 apply forallb_forall;intros instruction Member;apply in_flat_map in Member as[component[_ Inside]].
 unfold wrp_component_code in Inside;apply in_flat_map in Inside as[c[_ Inside]].
 destruct kind;cbn in Inside;repeat destruct Inside as[<-|Inside];try reflexivity;contradiction.
Qed.
Theorem wrp_iteration:forall parent iv carried next final fuel memory base pitch mword view,
 check_execution_context Index64 context=Returned tt->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 parent(ws_view s)=Some(FloatingMemrefBinding Binary32 view)->
 (forall lane,(lane<lanes)%nat->Forall2(fun c column=>
  parent(wc_column c)=Some(ScalarBinding(Bits Index column)) /\ 0<=column<Z.of_nat(lanes*packet))
  (wpc_words(nth lane comps wrp_default_component))(wrp_word_columns packet lane))->
 (kind=WrsSum->parent maximum=Some(warp_fold_decode mword))->
 0<=iv<4611686018427387904->0<=base->0<=pitch->base+iv*pitch+Z.of_nat(lanes*packet)<4611686018427387904->
 one_allocation_agreement memory snapshot(view_allocation view)->
 runtime_arguments_check Index64(wf_types syntax)carried=true->
 bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  (fun local=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)local memory)=
  Returned(next,final)->
 final=memory /\ warp_fold_encodes next=map(fun lane=>
  wrp_components_word kind exponential cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+iv*pitch)mword
   (wrp_word_columns packet lane)(nth lane(warp_fold_encodes carried)0))(seq 0 lanes).
Proof.
 intros parent iv carried next final fuel memory base pitch mword view Context Pitch Base View Columns Maximum
  IvLow BaseLow PitchLow Range Agree Typed Run.
 destruct(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  as[entry| | | |]eqn:Entry;cbn[bind_execution]in Run;try discriminate.
 unfold wf_fold_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Yield]]]].
 destruct(warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield)as[Lookup[FinalState NextTyped]];subst final.
 pose proof wrp_body_straight as Straight.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Prefix)as[StateMemory[Fresh[Kept _]]];subst state.
 split;[reflexivity|].
 assert(EntryKept:forall id value,parent id=Some value->entry id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 assert(Views:prefix_load_allocations_agree(wf_body syntax)entry memory snapshot).
 { intros id found layout Member Known Layout.
   rewrite(wrpf_body _ _ _ _ _ _ _ facts)in Member;unfold wrp_body_code,readonly_prefix_views in Member.
   rewrite flat_map_app in Member;apply in_app_or in Member as[Member|Member];[cbn in Member;contradiction|].
   apply in_flat_map in Member as[instruction[Inside Load]].
   apply in_flat_map in Inside as[component[_ Inside]].
   unfold wrp_component_code in Inside;apply in_flat_map in Inside as[c[_ Inside]].
   assert(Same:id=ws_view s).
   { destruct kind;cbn in Inside;repeat destruct Inside as[<-|Inside];cbn in Load;try contradiction;
     destruct Load as[<-|[]];reflexivity. }
   subst id;rewrite(EntryKept _ _ View)in Known;injection Known as <-;cbn in Layout;injection Layout as <-;exact Agree. }
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _(wrpf_readonly _ _ _ _ _ _ _ facts)Views Prefix)
  as[_ SnapshotPrefix].
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ entry snapshot local snapshot
  (wr_straight_readonly _ Straight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ SnapshotPrefix))as[_[_ RunFacts]].
 rewrite Forall_forall in RunFacts.
 assert(Kept':forall id value,parent id=Some value->local id=Some value)by(intros;apply Kept,EntryKept;assumption).
 assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value)by exact wrs_small.
 (* The shared step base. *)
 assert(Induction:local(ws_induction s)=Some(ScalarBinding(Bits Index iv))).
 { rewrite(wrpf_induction _ _ _ _ _ _ _ facts);apply Kept.
   rewrite(warp_fold_bind_lookup _ _ _ _ Entry 0 _ _ eq_refl eq_refl),Small by nia;reflexivity. }
 assert(SharedMember:forall instruction,In instruction(wrs_shared_code s)->In instruction(wf_body syntax)).
 { intros instruction Member;rewrite(wrpf_body _ _ _ _ _ _ _ facts);unfold wrp_body_code;apply in_or_app;left;exact Member. }
 destruct(proj1(RunFacts _(SharedMember _(or_introl eq_refl))))as[ovalues[ovalue[OArgs[OEval OBound]]]].
 cbn[lookup_scalars]in OArgs;rewrite Induction,(Kept' _ _ Pitch)in OArgs;cbn[bind_execution]in OArgs;injection OArgs as <-.
 destruct(wrpf_mul _ _ _ _ _ _ _ facts)as[MulOp MulResult].
 rewrite(wf_mul_value _ _ _ _ MulOp MulResult OEval),Small in OBound by nia.
 destruct(proj1(RunFacts _(SharedMember _(or_intror(or_introl eq_refl)))))as[bvalues[bvalue[BArgs[BEval BBound]]]].
 cbn[lookup_scalars]in BArgs;rewrite(Kept' _ _ Base),OBound in BArgs;cbn[bind_execution]in BArgs;injection BArgs as <-.
 destruct(wrpf_add _ _ _ _ _ _ _ facts)as[AddOp AddResult].
 rewrite(wf_index_add_value _ _ _ _ AddOp AddResult BEval),Small in BBound by nia.
 (* Each lane's packet is the checked ordered carry chain. *)
 assert(Carried:forall lane,(lane<lanes)%nat->
  local(wpc_carry(nth lane comps wrp_default_component))=Some(nth lane carried(ScalarBinding(Poison Index)))).
 { intros lane Lane;apply Kept.
   apply(warp_fold_bind_lookup _ _ _ _ Entry(S lane)).
   - cbn;rewrite(wrpf_arguments _ _ _ _ _ _ _ facts),nth_error_map.
     rewrite(nth_error_nth' comps wrp_default_component Lane);reflexivity.
   - cbn;apply nth_error_nth';rewrite(warp_fold_arguments_length _ _ _ Typed),(wrpf_types _ _ _ _ _ _ _ facts),repeat_length;exact Lane. }
 assert(CarriedLength:List.length carried=lanes)
  by(rewrite(warp_fold_arguments_length _ _ _ Typed),(wrpf_types _ _ _ _ _ _ _ facts),repeat_length;reflexivity).
 assert(Word:forall lane,(lane<lanes)%nat->
  local(wpc_result(nth lane comps wrp_default_component))=Some(warp_fold_decode(
   wrp_components_word kind exponential cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+iv*pitch)mword
    (wrp_word_columns packet lane)(nth lane(warp_fold_encodes carried)0)))).
 { intros lane Lane;set(component:=nth lane comps wrp_default_component).
   assert(Member:In component comps)by(apply nth_In;exact Lane).
   apply wrp_component_chain_words with(maximum:=maximum)(s:=s)(carry:=wpc_carry component)(components:=wpc_words component).
   - intros c Inside instruction InCode;apply RunFacts,(wrp_body_member component c);assumption.
   - intros c Inside;pose proof(wrpf_component_add _ _ _ _ _ _ _ facts)as Adds.
     rewrite Forall_forall in Adds;apply Adds,in_flat_map;exists component;auto.
   - exact BBound.
   - apply Kept';exact View.
   - intros Kind;apply Kept',Maximum,Kind.
   - exact(wrpf_software _ _ _ _ _ _ _ facts).
   - pose proof(Columns lane Lane)as Coordinates;fold component in Coordinates.
     induction Coordinates as[|c column cs columns[Column ColumnRange]Tail IH];constructor;try exact IH.
     split;[apply Kept';exact Column|nia].
   - pose proof(wrpf_packet _ _ _ _ _ _ _ facts)as PacketFacts.
     rewrite Forall_forall in PacketFacts;exact(proj2(PacketFacts component Member)).
   - unfold component;rewrite Carried by exact Lane;unfold warp_fold_encodes.
     rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
     rewrite map_nth,(warp_fold_decode_encode Index64);[reflexivity|].
     apply wrs_nth_typed;[rewrite CarriedLength,<-(wrpf_types _ _ _ _ _ _ _ facts);exact Typed|lia]. }
 apply(nth_ext _ _ 0 0).
 - rewrite warp_fold_encodes_length,length_map,length_seq,(warp_fold_lookup_length _ _ _ Lookup),(wrpf_yields _ _ _ _ _ _ _ facts),length_map;reflexivity.
 - intros lane Lane;rewrite warp_fold_encodes_length,(warp_fold_lookup_length _ _ _ Lookup),(wrpf_yields _ _ _ _ _ _ _ facts),length_map in Lane.
   rewrite wrs_nth_map_seq by exact Lane.
   pose proof(warp_fold_lookup_nth _ _ _ lane Lookup ltac:(rewrite(wrpf_yields _ _ _ _ _ _ _ facts),length_map;exact Lane))as Found.
   rewrite(wrpf_yields _ _ _ _ _ _ _ facts)in Found.
   rewrite(nth_indep _ 0%nat(wpc_result wrp_default_component))in Found by(rewrite length_map;exact Lane).
   rewrite map_nth,(Word lane Lane)in Found;injection Found as Found.
   unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))
    by(rewrite length_map,(warp_fold_lookup_length _ _ _ Lookup),(wrpf_yields _ _ _ _ _ _ _ facts),length_map;exact Lane).
   rewrite map_nth,<-Found.
   apply wrp_components_word_normal.
   unfold wrs_normal,warp_fold_encodes.
   rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
   rewrite map_nth,(warp_fold_decode_encode Index64);[reflexivity|].
   apply wrs_nth_typed;[rewrite CarriedLength,<-(wrpf_types _ _ _ _ _ _ _ facts);exact Typed|lia].
Qed.
End Fold.

Section Run.
Variable kind:wrs_kind.
Variable exponential:floating_operation.
Variable maximum:nat.
Variable syntax:warp_fold_syntax.
Variable s:wrs_shared.
Variable packet:nat.
Variable comps:list wrp_component.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Hypothesis facts:wrp_fold_facts kind exponential maximum syntax s packet comps.
Notation lanes:=(List.length comps).

(** The whole source fold: component [j] ends with lane [j]'s closed-form word. *)
Theorem wrp_fold_run:forall parent fuel memory local final count base pitch mword view seed,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))->parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))->0<=count<4611686018427387904->
 parent(ws_pitch s)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base s)=Some(ScalarBinding(Bits Index base))->
 parent(ws_view s)=Some(FloatingMemrefBinding Binary32 view)->
 (forall lane,(lane<lanes)%nat->Forall2(fun c column=>parent(wc_column c)=Some(ScalarBinding(Bits Index column)) /\
  0<=column<Z.of_nat(lanes*packet))(wpc_words(nth lane comps wrp_default_component))(wrp_word_columns packet lane))->
 (kind=WrsSum->parent maximum=Some(warp_fold_decode mword))->
 0<=base->0<=pitch->base+count*pitch+Z.of_nat(lanes*packet)<4611686018427387904->
 one_allocation_agreement memory snapshot(view_allocation view)->
 List.length(wf_initial syntax)=lanes->
 (forall position,(position<lanes)%nat->nth position(wf_initial syntax)0%nat=nth 0(wf_initial syntax)0%nat)->
 parent(nth 0(wf_initial syntax)0%nat)=Some seed->
 eval_instruction_in_context Index64 cfg context fuel(eval_region_in_context fuel Index64 cfg context)(wf_fold_instruction syntax)
  parent memory=Returned(local,final)->
 final=memory /\exists out,bind_runtime_values parent(wf_results syntax)out=Returned local /\
 runtime_arguments_check Index64(wf_types syntax)out=true /\List.length out=lanes /\
 forall lane,(lane<lanes)%nat->nth lane(warp_fold_encodes out)0=
  wrp_lane_words kind exponential cfg context snapshot(FloatingMemrefBinding Binary32 view)base pitch mword packet lane(Z.to_nat count)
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
  (wrp_fold_update kind exponential cfg context snapshot(FloatingMemrefBinding Binary32 view)base pitch mword packet lanes)memory(Z.to_nat count))
  with(count:=Z.to_nat count)(start:=0%nat)(values:=values)(out:=out)(final:=final)as[Final Fold];
  [| |lia|exact Typed|exact Run|].
 - intros index carried next Index Checked Step.
   destruct(wrp_iteration kind exponential maximum syntax s packet comps cfg context snapshot facts parent(Z.of_nat index)carried next memory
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
   exact(proj1(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _(wrp_body_straight kind exponential maximum syntax s packet comps facts)Prefix)).
 - assert(OutTyped:runtime_arguments_check Index64(wf_types syntax)out=true)
    by(unfold run_runtime_for in Run;eapply run_typed_for_result_typed;[exact Typed|exact Run]).
   split;[exact Final|exists out;split;[exact Bind|split;[exact OutTyped|split]]].
   + rewrite(warp_fold_arguments_length _ _ _ OutTyped),(wrpf_types _ _ _ _ _ _ _ facts),repeat_length;reflexivity.
   + intros lane Lane;rewrite Fold,wrp_fold_update_nth by exact Lane.
     unfold wrp_lane_words;f_equal.
     assert(Length:List.length values=List.length(wf_initial syntax))by(eapply warp_fold_lookup_length;exact Initial).
     pose proof(warp_fold_lookup_nth _ _ _ lane Initial ltac:(lia))as Found.
     rewrite(Initials lane Lane),Seed in Found;injection Found as Found.
     unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map;lia).
     rewrite map_nth,<-Found;reflexivity.
Qed.
End Run.
