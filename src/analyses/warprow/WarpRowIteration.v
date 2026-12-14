(** One source loop iteration with [lanes] components per family, projected
    onto a lane, is the lane's update on the immutable caller snapshot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext MemoryEquivalence Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames StructuredBindingFrame.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldFold.
From Kcert.Analyses.warprow Require Import WarpRowFold.
Import ListNotations.

Section Iteration.
Variable lanes:nat.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Hypothesis facts:wr_fold_facts lanes syntax families shared size captures.
Notation lane_parent:=(wf_lane_parent captures).
Notation support:=(wr_support lanes syntax shared size).
Notation rename:=(wr_rename lanes syntax shared size).

Lemma wr_positions_bound:forall lane position,(lane<lanes)%nat->In position(wr_positions lanes families lane)->
 (position<lanes*families)%nat.
Proof.
 intros lane position Lane Member;unfold wr_positions in Member;apply in_map_iff in Member as[family[<- Inside]].
 apply in_seq in Inside;nia.
Qed.
Lemma wr_positions_length:forall lane,List.length(wr_positions lanes families lane)=families.
Proof. intros;unfold wr_positions;rewrite length_map,length_seq;reflexivity. Qed.
Lemma wr_positions_nodup:forall lane,(lane<lanes)%nat->NoDup(wr_positions lanes families lane).
Proof.
 intros lane Lane;unfold wr_positions;apply NoDup_map_inv with(f:=fun position=>position/lanes).
 rewrite map_map;replace(map(fun family=>(lanes*family+lane)/lanes)(seq 0 families))with(seq 0 families).
 - apply seq_NoDup.
 - symmetry;rewrite <-(map_id(seq 0 families))at 2;apply map_ext;intros family.
   replace(lanes*family+lane)with(lane+family*lanes)by lia;rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;reflexivity.
Qed.

Theorem wr_iteration:forall parent lane iv carried next final fuel memory,
 (lane<lanes)%nat->check_execution_context Index64 context=Returned tt->
 runtime_arguments_check Index64(wf_types syntax)carried=true->
 (forall capture,In capture captures->parent(fst capture)<>None)->
 (forall id scale,In id(support lane)->In(rename lane id,scale)captures->parent id=lane_parent parent lane(rename lane id))->
 (forall id,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  wf_scope syntax captures id /\id<>wf_induction syntax) ->
 (forall id binding view,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  parent id=Some binding->runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  (fun local=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)local memory)=
  Returned(next,final)->
 final=memory /\
 wr_lane_eval lanes syntax families shared size captures cfg context snapshot parent lane iv(warp_fold_project carried(wr_positions lanes families lane))=
 Returned(warp_fold_project next(wr_positions lanes families lane),snapshot).
Proof.
 intros parent lane iv carried next final fuel memory Lane Context Typed CaptureBound Captures Views ViewAgree Source.
 destruct(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)(ScalarBinding(make_bits Index64 Index iv)::carried))
  as[source| | | |]eqn:SourceBind;cbn[bind_execution]in Source;try discriminate.
 destruct(warp_fold_bind_success_facts _ _ _ _ SourceBind)as[SourceDistinct[SourceUnbound SourceLength]].
 inversion SourceDistinct as[|? ? InductionOutside ArgumentsDistinct];subst.
 pose proof(wrf_components _ _ _ _ _ _ facts lane Lane)as Component.
 pose proof(wrf_types _ _ _ _ _ _ facts)as Types.
 set(positions:=wr_positions lanes families lane).
 set(lane_values:=warp_fold_project carried positions).
 assert(PositionIn:forall position,In position positions->(position<List.length(wf_arguments syntax))%nat).
 { intros position Inside;rewrite(wrf_arity _ _ _ _ _ _ facts);eapply wr_positions_bound;[exact Lane|exact Inside]. }
 assert(ZeroIn:forall position,In position(wr_positions lanes families 0)->(position<List.length(wf_arguments syntax))%nat).
 { intros position Inside;rewrite(wrf_arity _ _ _ _ _ _ facts);eapply wr_positions_bound;[|exact Inside];exact(wrf_lanes _ _ _ _ _ _ facts). }
 assert(LaneArgumentsIn:forall id,In id(wr_lane_arguments lanes syntax families)->In id(wf_arguments syntax)).
 { intros id Member;unfold wr_lane_arguments,wr_component_ids in Member;apply in_map_iff in Member as[position[<- Inside]].
   apply nth_In;apply ZeroIn;exact Inside. }
 assert(LaneArgumentsDistinct:NoDup(wf_induction syntax::wr_lane_arguments lanes syntax families)).
 { constructor.
   - intro Member;apply InductionOutside,LaneArgumentsIn;exact Member.
   - apply warp_fold_nodup_select;[exact ArgumentsDistinct|apply wr_positions_nodup;exact(wrf_lanes _ _ _ _ _ _ facts)|].
     apply Forall_forall;exact ZeroIn. }
 assert(NotCapture:forall id,parent id=None->find(fun capture=>Nat.eqb(fst capture)id)captures=None).
 { intros id Unbound;destruct(find _ captures)as[[name scale]|]eqn:Found;[|reflexivity].
   apply find_some in Found as[Member Same];apply Nat.eqb_eq in Same;cbn in Same;subst name.
   exfalso;exact(CaptureBound _ Member Unbound). }
 assert(LaneParentOutside:forall id,parent id=None->lane_parent parent lane id=None).
 { intros id Unbound;unfold wf_lane_parent;rewrite(NotCapture id Unbound);exact Unbound. }
 destruct(warp_fold_bind_succeeds(wf_induction syntax::wr_lane_arguments lanes syntax families)(lane_parent parent lane)
  (ScalarBinding(make_bits Index64 Index iv)::lane_values)LaneArgumentsDistinct
  ltac:(intros id[<-|Member];apply LaneParentOutside,SourceUnbound;[left;reflexivity|right;apply LaneArgumentsIn;exact Member])
  ltac:(cbn;unfold lane_values,warp_fold_project,positions,wr_lane_arguments,wr_component_ids;rewrite !length_map,!wr_positions_length;reflexivity))
  as[laneenv LaneBind].
 assert(ScopeNotCapture:forall id,wf_scope syntax captures id->find(fun capture=>Nat.eqb(fst capture)id)captures=None).
 { intros id[_ Outside];destruct(find _ captures)as[[name scale]|]eqn:Found;[|reflexivity].
   apply find_some in Found as[Member Same];apply Nat.eqb_eq in Same;cbn in Same;subst name.
   exfalso;apply Outside;apply in_map_iff;exists(id,scale);auto. }
 assert(Entry:scoped_renamed_environment(wf_scope syntax captures)(fun id=>id)source laneenv).
 { intros id Scope.
   destruct(Nat.eq_dec id(wf_induction syntax))as[->|NotInduction].
   - rewrite(warp_fold_bind_lookup _ _ _ _ SourceBind 0 _ _ eq_refl eq_refl).
     rewrite(warp_fold_bind_lookup _ _ _ _ LaneBind 0 _ _ eq_refl eq_refl);reflexivity.
   - destruct Scope as[NotArgument NotCaptureName].
     rewrite(warp_fold_bind_outside _ _ _ _ SourceBind id ltac:(intros[Same|Inside];[congruence|contradiction])).
     rewrite(warp_fold_bind_outside _ _ _ _ LaneBind id ltac:(intros[Same|Inside];[congruence|apply NotArgument,LaneArgumentsIn;exact Inside])).
     unfold wf_lane_parent;rewrite(ScopeNotCapture id(conj NotArgument NotCaptureName));reflexivity. }
 assert(Region:wf_fold_region syntax=fold_right RegionDo(RegionEnd YieldExit(wf_yields syntax))
  (wf_shared_part syntax shared++wf_before syntax shared size lane++wf_segment_at syntax shared size lane++wf_after syntax shared size lane)).
 { unfold wf_fold_region;rewrite <-wf_body_decomposition;reflexivity. }
 rewrite Region,Types in Source.
 assert(Straight:forallb warp_fold_straightb(wf_shared_part syntax shared++wf_before syntax shared size lane++
  wf_segment_at syntax shared size lane++wf_after syntax shared size lane)=true).
 { rewrite <-wf_body_decomposition;exact(wrf_straight _ _ _ _ _ _ facts). }
 assert(BodyFresh:forall id,In id(runtime_prefix_result_ids(wf_body syntax))->source id=None).
 { intros id Member.
   destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Source)as[remaining[local[state[Prefix _]]]].
   rewrite <-wf_body_decomposition in Prefix.
   exact(proj1(proj2(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _(wrf_straight _ _ _ _ _ _ facts)Prefix))id Member). }
 assert(SegmentZeroInBody:forall id,In id(runtime_prefix_result_ids(wf_segment_at syntax shared size 0))->
  In id(runtime_prefix_result_ids(wf_body syntax))).
 { intros id Member;rewrite(wf_body_decomposition syntax shared size 0).
   unfold runtime_prefix_result_ids;rewrite !flat_map_app;apply in_or_app;right;apply in_or_app;right;apply in_or_app;left;exact Member. }
 assert(LaneFresh:forall id,In id(runtime_prefix_result_ids(wf_segment_at syntax shared size 0))->laneenv id=None).
 { intros id Member;pose proof(BodyFresh id(SegmentZeroInBody id Member))as Unbound.
   assert(NotInduction:id<>wf_induction syntax).
   { intro Same;subst id;rewrite(warp_fold_bind_lookup _ _ _ _ SourceBind 0 _ _ eq_refl eq_refl)in Unbound;discriminate. }
   assert(NotArgument:~In id(wf_arguments syntax)).
   { intro Inside;apply In_nth_error in Inside as[position At].
     assert(Bound:(position<List.length carried)%nat).
     { assert(Inside:(position<List.length(wf_arguments syntax))%nat)by(apply nth_error_Some;rewrite At;discriminate).
       cbn in SourceLength;lia. }
     destruct(nth_error carried position)as[value|]eqn:Value;[|apply nth_error_None in Value;lia].
     rewrite(warp_fold_bind_lookup _ _ _ _ SourceBind(S position)_ _ At Value)in Unbound;discriminate. }
   rewrite(warp_fold_bind_outside _ _ _ _ LaneBind id ltac:(intros[Same|Inside];[congruence|apply NotArgument,LaneArgumentsIn;exact Inside])).
   rewrite(warp_fold_bind_outside _ _ _ _ SourceBind id ltac:(intros[Same|Inside];[congruence|contradiction]))in Unbound.
   apply LaneParentOutside;exact Unbound. }
 assert(Classify:forall id,In id(support lane)->
  (In id(runtime_prefix_result_ids(wf_segment_at syntax shared size lane)) /\wf_scope syntax captures(rename lane id) /\
   ~In(rename lane id)(runtime_prefix_result_ids(wf_shared_part syntax shared)) /\
   In(rename lane id)(runtime_prefix_result_ids(wf_segment_at syntax shared size 0))) \/
  (~In id(runtime_prefix_result_ids(wf_shared_part syntax shared++wf_before syntax shared size lane)) /\
   ~In(rename lane id)(runtime_prefix_result_ids(wf_shared_part syntax shared)) /\source id=laneenv(rename lane id)) \/
  (rename lane id=id /\wf_scope syntax captures id /\~In id(runtime_prefix_result_ids(wf_before syntax shared size lane)))).
 { intros id Member.
   destruct(wrc_classify _ _ _ _ _ _ _ Component id Member)as[Defined|[[family[Family[Carry[Renamed[Outside LaneOutside]]]]]|
    [[scale[Capture[Outside[LaneOutside[NotSource NotLane]]]]]|Fixed]]].
   - left;exact Defined.
   - right;left;split;[exact Outside|split;[exact LaneOutside|]].
     assert(SourcePosition:(lanes*family+lane<List.length carried)%nat).
     { cbn in SourceLength;rewrite(wrf_arity _ _ _ _ _ _ facts)in SourceLength;nia. }
     destruct(nth_error carried(lanes*family+lane))as[value|]eqn:Value;[|apply nth_error_None in Value;lia].
     assert(SourceId:nth_error(wf_induction syntax::wf_arguments syntax)(S(lanes*family+lane))=Some id).
     { cbn;rewrite Carry;apply nth_error_nth';rewrite(wrf_arity _ _ _ _ _ _ facts);nia. }
     rewrite(warp_fold_bind_lookup _ _ _ _ SourceBind(S(lanes*family+lane))_ _ SourceId ltac:(cbn;exact Value)).
     assert(LaneId:nth_error(wf_induction syntax::wr_lane_arguments lanes syntax families)(S family)=Some(rename lane id)).
     { cbn;rewrite Renamed;unfold wr_lane_arguments,wr_component_ids,wr_positions.
       rewrite nth_error_map,nth_error_map.
       rewrite(nth_error_nth'(seq 0 families)0(ltac:(rewrite length_seq;exact Family):(family<List.length(seq 0 families))%nat)),seq_nth by exact Family;cbn;rewrite Nat.add_0_r;reflexivity. }
     assert(LaneValue:nth_error(ScalarBinding(make_bits Index64 Index iv)::lane_values)(S family)=Some value).
     { cbn;unfold lane_values,warp_fold_project,positions,wr_positions.
       rewrite nth_error_map,nth_error_map.
       rewrite(nth_error_nth'(seq 0 families)0(ltac:(rewrite length_seq;exact Family):(family<List.length(seq 0 families))%nat)),seq_nth by exact Family;cbn.
       rewrite(nth_error_nth _ _ _ Value);reflexivity. }
     rewrite(warp_fold_bind_lookup _ _ _ _ LaneBind _ _ _ LaneId LaneValue);reflexivity.
   - right;left;split;[exact Outside|split;[exact LaneOutside|]].
     rewrite(warp_fold_bind_outside _ _ _ _ SourceBind id NotSource).
     rewrite(warp_fold_bind_outside _ _ _ _ LaneBind(rename lane id)
      ltac:(intros[Same|Inside];apply NotLane;[left;exact Same|right;apply LaneArgumentsIn;exact Inside])).
     exact(Captures id scale Member Capture).
   - right;right;exact Fixed. }
 destruct(warp_fold_component_iteration Index64 cfg context(wf_shared_part syntax shared)(wf_before syntax shared size lane)
  (wf_segment_at syntax shared size lane)(wf_after syntax shared size lane)(wf_yields syntax)positions
  (wf_segment_at syntax shared size 0)(wr_lane_yields lanes syntax families)(support lane)(rename lane)(wf_scope syntax captures)
  fuel(repeat warp_fold_f32(lanes*families))(lanes*families)source laneenv memory next final(wf_lane_fuel syntax shared size)
  Context Straight eq_refl
  ltac:(apply Forall_forall;intros position Inside;eapply wr_positions_bound;[exact Lane|exact Inside])
  (wrf_yield_arity _ _ _ _ _ _ facts)Source(wrc_defined _ _ _ _ _ _ _ Component)(wrc_renamed _ _ _ _ _ _ _ Component)
  (wrc_injective _ _ _ _ _ _ _ Component)(wrc_lane_yields _ _ _ _ _ _ _ Component)(wrc_supported _ _ _ _ _ _ _ Component)
  (wrf_shared_scope _ _ _ _ _ _ facts)Entry LaneFresh Classify ltac:(unfold wf_lane_fuel;lia))as[FinalMemory LaneRun].
 split;[exact FinalMemory|].
 unfold wr_lane_eval;rewrite LaneBind;cbn[bind_execution].
 assert(PositionsLength:List.length positions=families)by apply wr_positions_length.
 rewrite PositionsLength in LaneRun.
 unfold wr_lane_region in LaneRun|-*.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ LaneRun)as[remaining[local[state[Prefix Yield]]]].
 assert(Agree:prefix_load_allocations_agree(wf_shared_part syntax shared++wf_segment_at syntax shared size 0)laneenv memory snapshot).
 { intros id binding view Member Known Layout;destruct(Views id Member)as[[NotArgument NotCaptureName]NotInduction].
   rewrite(warp_fold_bind_outside _ _ _ _ LaneBind id ltac:(intros[Same|Inside];[congruence|apply NotArgument,LaneArgumentsIn;exact Inside]))in Known.
   unfold wf_lane_parent in Known;rewrite(ScopeNotCapture id(conj NotArgument NotCaptureName))in Known.
   exact(ViewAgree id binding view Member Known Layout). }
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _(wrf_lane_readonly _ _ _ _ _ _ facts)Agree Prefix)
  as[StateMemory SnapshotPrefix];subst state.
 rewrite region_prefix_execution,SnapshotPrefix;cbn[bind_execution].
 destruct(warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield)as[Lookup[_ YieldTyped]].
 destruct remaining as[|remaining];[cbn in Yield;rewrite Context in Yield;discriminate|].
 apply warp_fold_yield_run;assumption.
Qed.
End Iteration.
