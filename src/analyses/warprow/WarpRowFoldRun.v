(** The complete source fold loop with [lanes] components per family: every
    lane's projected results are the lane's iterated machine update from the
    family seeds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingValue RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext MemoryEquivalence Memref.
From Kcert.Analyses.readonly Require Import ReadonlyPairedCarriedLoops ReadonlyAllocationLocalTransport ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldLoop WarpFoldSyntax WarpFoldFold WarpFoldIteration
 WarpFoldFoldRun.
From Kcert.Analyses.warprow Require Import WarpRowFold WarpRowIteration.
Import ListNotations.
Open Scope Z_scope.

Section Lanes.
Variable lanes:nat.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Hypothesis facts:wr_fold_facts lanes syntax families shared size captures.

Definition wr_lane_body parent lane:runtime_loop_body:=fun iv carried memory=>
 bind_execution(wr_lane_eval lanes syntax families shared size captures cfg context snapshot parent lane iv carried)
 (fun result=>Returned(fst result,memory)).
Definition wr_seed_words parent:=warp_fold_encodes(map(fun family=>match parent(nth(lanes*family)(wf_initial syntax)0%nat)with
 | Some binding=>binding|None=>ScalarBinding(Poison Index)end)(seq 0 families)).

Theorem wr_fold_lanes:forall parent fuel memory local final count,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))->parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))->0<=count<scalar_half Index64 Index->
 (forall lane position,(lane<lanes)%nat->In position(wr_positions lanes families lane)->
  nth position(wf_initial syntax)0%nat=nth(lanes*(position/lanes))(wf_initial syntax)0%nat)->
 List.length(wf_initial syntax)=(lanes*families)%nat->
 (forall capture,In capture captures->parent(fst capture)<>None)->
 (forall lane id scale,(lane<lanes)%nat->In id(wr_support lanes syntax shared size lane)->
  In(wr_rename lanes syntax shared size lane id,scale)captures->parent id=wf_lane_parent captures parent lane(wr_rename lanes syntax shared size lane id))->
 (forall id,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  wf_scope syntax captures id /\id<>wf_induction syntax) ->
 (forall id binding view,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  parent id=Some binding->runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 eval_instruction_in_context Index64 cfg context fuel(eval_region_in_context fuel Index64 cfg context)(wf_fold_instruction syntax)
  parent memory=Returned(local,final)->
 final=memory /\exists out,bind_runtime_values parent(wf_results syntax)out=Returned local /\
 runtime_arguments_check Index64(wf_types syntax)out=true /\
 forall lane,(lane<lanes)%nat->
 warp_fold_encodes(warp_fold_project out(wr_positions lanes families lane))=
 fold_left(fun words index=>wr_update lanes syntax families shared size captures cfg context snapshot parent lane index words)
  (seq 0(Z.to_nat count))(wr_seed_words parent).
Proof.
 intros parent fuel memory local final count Context Zero One Count CountRange Seeds InitialLength CaptureBound Captures Views ViewAgree Loop.
 destruct(warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Zero Count One CountRange Loop)
  as[values[out[Initial[Typed[Run Bind]]]]].
 pose proof(wrf_types _ _ _ _ _ _ facts)as Types.
 set(source_body:=fun index carried state=>bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)
    (ScalarBinding(make_bits Index64 Index index)::carried))
    (fun environment=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)environment state)).
 change(run_runtime_for fuel Index64(wf_types syntax)source_body 0 count 1 values memory=Returned(out,final))in Run.
 assert(Lane0:(0<lanes)%nat)by exact(wrf_lanes _ _ _ _ _ _ facts).
 assert(Project:forall lane,(lane<lanes)%nat->final=memory /\
  run_runtime_for fuel Index64(repeat warp_fold_f32 families)(wr_lane_body parent lane)0 count 1
   (warp_fold_project values(wr_positions lanes families lane))memory=Returned(warp_fold_project out(wr_positions lanes families lane),memory)).
 { intros lane Lane.
   apply(warp_fold_loop_projection_at fuel Index64(wf_types syntax)(repeat warp_fold_f32 families)
    (fun carried=>warp_fold_project carried(wr_positions lanes families lane))source_body(wr_lane_body parent lane)memory).
   - intros carried Checked;rewrite Types in Checked.
     replace(repeat warp_fold_f32 families)with(repeat warp_fold_f32(List.length(wr_positions lanes families lane)))
      by(rewrite wr_positions_length;reflexivity).
     eapply warp_fold_project_typed;[exact Checked|].
     apply Forall_forall;intros position Inside;eapply wr_positions_bound;[exact Lane|exact Inside].
   - intros iv carried next state Checked Step.
     destruct(wr_iteration lanes syntax families shared size captures cfg context snapshot facts parent lane iv carried next state fuel memory
      Lane Context Checked CaptureBound(fun id scale=>Captures lane id scale Lane)Views ViewAgree Step)as[State Eval].
     split;[exact State|unfold wr_lane_body;rewrite Eval;reflexivity].
   - exact Typed.
   - exact Run. }
 destruct(Project 0%nat Lane0)as[Final _];split;[exact Final|].
 exists out;split;[exact Bind|split].
 - unfold run_runtime_for in Run;eapply run_typed_for_result_typed;[exact Typed|exact Run].
 - intros lane Lane;destruct(Project lane Lane)as[_ LaneRun].
   assert(Seed:warp_fold_encodes(warp_fold_project values(wr_positions lanes families lane))=wr_seed_words parent).
   { unfold wr_seed_words,warp_fold_project,wr_positions;rewrite !map_map;f_equal;apply map_ext_in;intros family Inside.
     apply in_seq in Inside.
     assert(ValueLength:List.length values=List.length(wf_initial syntax))by(eapply warp_fold_lookup_length;exact Initial).
     assert(Position:(lanes*family+lane<List.length(wf_initial syntax))%nat)by(rewrite InitialLength;nia).
     pose proof(warp_fold_lookup_nth _ _ _ _ Initial Position)as Found.
     assert(Member:In(lanes*family+lane)%nat(wr_positions lanes families lane)).
     { unfold wr_positions;apply in_map_iff;exists family;split;[reflexivity|apply in_seq;lia]. }
     rewrite(Seeds lane _ Lane Member)in Found.
     replace((lanes*family+lane)/lanes)%nat with family in Found
      by(replace(lanes*family+lane)%nat with(lane+family*lanes)%nat by lia;
         rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;reflexivity).
     rewrite Found;reflexivity. }
   rewrite <-Seed.
   assert(CountNat:count=Z.of_nat(0+Z.to_nat count))by lia.
   rewrite CountNat in LaneRun.
   change 0 with(Z.of_nat 0)in LaneRun.
   assert(UpdateStep:forall index carried next,runtime_arguments_check Index64(repeat warp_fold_f32 families)carried=true->
    wr_lane_body parent lane(Z.of_nat index)carried memory=Returned(next,memory)->
    wr_update lanes syntax families shared size captures cfg context snapshot parent lane index(warp_fold_encodes carried)=warp_fold_encodes next).
   { intros index carried next Checked Step.
     unfold wr_update;rewrite(warp_fold_decodes_encodes Index64 carried)
      by(rewrite(warp_fold_arguments_length _ _ _ Checked),repeat_length;exact Checked).
     unfold wr_lane_body in Step.
     destruct(wr_lane_eval lanes syntax families shared size captures cfg context snapshot parent lane(Z.of_nat index)carried)
      as[[result state]| | | |];cbn[bind_execution]in Step;try discriminate.
     injection Step as <-;reflexivity. }
   assert(KeepStep:forall index carried next state,wr_lane_body parent lane(Z.of_nat index)carried memory=Returned(next,state)->state=memory).
   { intros index carried next state Step;unfold wr_lane_body in Step.
     destruct(wr_lane_eval _ _ _ _ _ _ _ _ _ _ _ _ _)as[[result other]| | | |];cbn[bind_execution]in Step;try discriminate.
     injection Step as _ <-;reflexivity. }
   assert(InitialTyped:runtime_arguments_check Index64(repeat warp_fold_f32 families)(warp_fold_project values(wr_positions lanes families lane))=true).
   { replace(repeat warp_fold_f32 families)with(repeat warp_fold_f32(List.length(wr_positions lanes families lane)))
      by(rewrite wr_positions_length;reflexivity).
     eapply warp_fold_project_typed;[rewrite <-Types;exact Typed|].
     apply Forall_forall;intros position Inside;eapply wr_positions_bound;[exact Lane|exact Inside]. }
   destruct(warp_fold_loop_update fuel Index64(repeat warp_fold_f32 families)(wr_lane_body parent lane)
    (wr_update lanes syntax families shared size captures cfg context snapshot parent lane)memory UpdateStep KeepStep
    (Z.to_nat count)0%nat _ _ _ InitialTyped LaneRun)as[_ Fold].
   exact Fold.
Qed.
End Lanes.
