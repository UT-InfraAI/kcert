(** The complete source fold loop: every lane's projected results are the
    lane's iterated machine update from the family seeds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingValue RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext MemoryEquivalence Memref.
From Kcert.Analyses.readonly Require Import ReadonlyPairedCarriedLoops ReadonlyAllocationLocalTransport ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldLoop WarpFoldSyntax WarpFoldFold WarpFoldIteration.
Import ListNotations.
Open Scope Z_scope.

(** The loop instruction with known unit controls and typed initial values. *)
Theorem warp_fold_unit_loop:forall iw cfg context fuel parent memory lower_id upper_id step_id
 induction arguments initial results types body upper local final,
 parent lower_id=Some(ScalarBinding(Bits Index 0))->parent upper_id=Some(ScalarBinding(Bits Index upper))->
 parent step_id=Some(ScalarBinding(Bits Index 1))->0<=upper<scalar_half iw Index->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (ForInstruction lower_id upper_id step_id induction arguments initial results types body)parent memory=Returned(local,final)->
 exists values out,
 lookup_bindings parent initial=Returned values /\runtime_arguments_check iw types values=true /\
 run_runtime_for fuel iw types
  (fun index carried state=>bind_execution(bind_runtime_values parent(induction::arguments)
    (ScalarBinding(make_bits iw Index index)::carried))
    (fun environment=>eval_region_in_context fuel iw cfg context YieldExit types body environment state))
  0 upper 1 values memory=Returned(out,final) /\bind_runtime_values parent results out=Returned local.
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id step_id induction arguments initial results types body upper local final
 Lower Upper Step Range Loop.
 unfold eval_instruction_in_context in Loop.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in Loop;try discriminate.
 unfold lookup_scalar in Loop;rewrite Lower,Upper,Step in Loop;cbn[bind_execution]in Loop.
 destruct(lookup_bindings parent initial)as[values|reason| |reason|reason]eqn:Initial;cbn[bind_execution]in Loop;try discriminate.
 destruct(Nat.eqb(List.length arguments)(List.length types)&&Nat.eqb(List.length results)(List.length types));[|discriminate].
 unfold eval_runtime_for,eval_typed_for in Loop.
 assert(Controls:scalar_arguments_check iw[Index;Index;Index][Bits Index 0;Bits Index upper;Bits Index 1]=true).
 { cbn[scalar_arguments_check value_type scalar_type_eqb].
   assert(Zero:value_wfb iw(Bits Index 0)=true)by(destruct iw;reflexivity).
   assert(One:value_wfb iw(Bits Index 1)=true)by(destruct iw;reflexivity).
   assert(Valid:value_wfb iw(Bits Index upper)=true).
   { apply value_wfb_spec;cbn;pose proof(index_half_modulus iw);change(0<=upper<scalar_modulus iw Index);lia. }
   rewrite Zero,Valid,One;reflexivity. }
 rewrite Controls in Loop;cbn[andb]in Loop.
 destruct(runtime_arguments_check iw types values)eqn:Typed;cbn[andb]in Loop;[|discriminate].
 assert(ZeroRange:0<=0<scalar_half iw Index)by(destruct iw;vm_compute;split;congruence).
 assert(OneRange:0<=1<scalar_half iw Index)by(destruct iw;vm_compute;split;congruence).
 rewrite(signed_nonnegative_index iw 1 OneRange)in Loop;cbn[Z.ltb]in Loop.
 rewrite(signed_nonnegative_index iw 0 ZeroRange),(signed_nonnegative_index iw upper Range)in Loop.
 replace(0<?1)with true in Loop by reflexivity.
 unfold bind_instruction_results in Loop.
 destruct(run_typed_for fuel iw(runtime_arguments_check iw types)
   (fun index carried state=>bind_execution(bind_runtime_values parent(induction::arguments)
      (ScalarBinding(make_bits iw Index index)::carried))
      (fun environment=>eval_region_in_context fuel iw cfg context YieldExit types body environment state))
   0 upper 1 values memory)as[[out state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Loop;try discriminate.
 destruct(bind_runtime_values parent results out)as[bound|reason| |reason|reason]eqn:Bound;cbn[bind_execution]in Loop;try discriminate.
 injection Loop as <- <-;exists values,out;repeat split;assumption.
Qed.

(** Projection with a fixed loop memory. *)
Theorem warp_fold_loop_projection_at:forall fuel iw(source_types lane_types:list runtime_type)
 (project:list runtime_binding->list runtime_binding)(source_body lane_body:runtime_loop_body)memory,
 (forall values,runtime_arguments_check iw source_types values=true->runtime_arguments_check iw lane_types(project values)=true)->
 (forall iv values next final,runtime_arguments_check iw source_types values=true->
   source_body iv values memory=Returned(next,final)->final=memory /\lane_body iv(project values)memory=Returned(project next,memory))->
 forall iv upper stride values out final,
 runtime_arguments_check iw source_types values=true->
 run_runtime_for fuel iw source_types source_body iv upper stride values memory=Returned(out,final)->
 final=memory /\run_runtime_for fuel iw lane_types lane_body iv upper stride(project values)memory=Returned(project out,memory).
Proof.
 intros fuel;induction fuel as[|fuel IH];intros iw source_types lane_types project source_body lane_body memory
 Types Body iv upper stride values out final Initial Run;
 unfold run_runtime_for in Run|-*;cbn[run_typed_for]in Run|-*;destruct(iv<?upper);try discriminate;
 try(injection Run as Values Memory;subst;split;reflexivity).
 destruct(signed_index_rangeb iw(iv+stride));[|discriminate].
 destruct(check_typed_region_result(runtime_arguments_check iw source_types)(source_body iv values memory))
   as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 destruct(checked_carried_result _ _ _ _ Step)as[Actual Checked].
 destruct(Body _ _ _ _ Initial Actual)as[State Lane];subst state.
 rewrite Lane;cbn[check_typed_region_result bind_execution].
 rewrite(Types _ Checked);cbn[bind_execution].
 eapply IH;[exact Types|exact Body|exact Checked|exact Run].
Qed.

Lemma warp_fold_lookup_nth:forall environment ids values position,
 lookup_bindings environment ids=Returned values->(position<List.length ids)%nat->
 environment(nth position ids 0%nat)=Some(nth position values(ScalarBinding(Poison Index))).
Proof.
 intros environment ids;induction ids as[|id ids IH];intros values position Lookup Bound;cbn in Bound;[lia|].
 cbn[lookup_bindings]in Lookup;destruct(environment id)as[value|]eqn:Value;[|discriminate].
 destruct(lookup_bindings environment ids)as[tail| | | |]eqn:Tail;cbn[bind_execution]in Lookup;try discriminate.
 injection Lookup as <-;destruct position as[|position];cbn;[exact Value|apply IH;[reflexivity|lia]].
Qed.
Lemma warp_fold_lookup_length:forall environment ids values,
 lookup_bindings environment ids=Returned values->List.length values=List.length ids.
Proof.
 intros environment ids;induction ids as[|id ids IH];intros values Lookup;cbn[lookup_bindings]in Lookup.
 - injection Lookup as <-;reflexivity.
 - destruct(environment id);[|discriminate].
   destruct(lookup_bindings environment ids)as[tail| | | |]eqn:Tail;cbn[bind_execution]in Lookup;try discriminate.
   injection Lookup as <-;cbn;f_equal;apply IH;reflexivity.
Qed.
Lemma warp_fold_arguments_length:forall iw types bindings,
 runtime_arguments_check iw types bindings=true->List.length bindings=List.length types.
Proof.
 intros iw types;induction types as[|ty rest IH];intros[|binding bindings]Checked;cbn in Checked;try discriminate;[reflexivity|].
 apply Bool.andb_true_iff in Checked as[_ Tail];cbn;f_equal;apply IH;exact Tail.
Qed.
Section Lanes.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Hypothesis facts:wf_fold_facts syntax families shared size captures.

Definition wf_lane_body parent lane:runtime_loop_body:=fun iv carried memory=>
 bind_execution(wf_lane_eval syntax families shared size captures cfg context snapshot parent lane iv carried)
 (fun result=>Returned(fst result,memory)).
Definition wf_seed_words parent:=warp_fold_encodes(map(fun family=>match parent(nth(wf_lanes*family)(wf_initial syntax)0%nat)with
 | Some binding=>binding|None=>ScalarBinding(Poison Index)end)(seq 0 families)).

Theorem wf_fold_lanes:forall parent fuel memory local final count,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))->parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))->0<=count<scalar_half Index64 Index->
 (forall lane position,(lane<wf_lanes)%nat->In position(wf_positions families lane)->
  nth position(wf_initial syntax)0%nat=nth(wf_lanes*(position/wf_lanes))(wf_initial syntax)0%nat)->
 List.length(wf_initial syntax)=(wf_lanes*families)%nat->
 (forall capture,In capture captures->parent(fst capture)<>None)->
 (forall lane id scale,(lane<wf_lanes)%nat->In id(wf_support syntax shared size lane)->
  In(wf_rename syntax shared size lane id,scale)captures->parent id=wf_lane_parent captures parent lane(wf_rename syntax shared size lane id))->
 (forall id,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  wf_scope syntax captures id /\id<>wf_induction syntax) ->
 (forall id binding view,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  parent id=Some binding->runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 eval_instruction_in_context Index64 cfg context fuel(eval_region_in_context fuel Index64 cfg context)(wf_fold_instruction syntax)
  parent memory=Returned(local,final)->
 final=memory /\exists out,bind_runtime_values parent(wf_results syntax)out=Returned local /\
 runtime_arguments_check Index64(wf_types syntax)out=true /\
 forall lane,(lane<wf_lanes)%nat->
 warp_fold_encodes(warp_fold_project out(wf_positions families lane))=
 fold_left(fun words index=>wf_update syntax families shared size captures cfg context snapshot parent lane index words)
  (seq 0(Z.to_nat count))(wf_seed_words parent).
Proof.
 intros parent fuel memory local final count Context Zero One Count CountRange Seeds InitialLength CaptureBound Captures Views ViewAgree Loop.
 destruct(warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Zero Count One CountRange Loop)
  as[values[out[Initial[Typed[Run Bind]]]]].
 pose proof(wff_types _ _ _ _ _ facts)as Types.
 set(source_body:=fun index carried state=>bind_execution(bind_runtime_values parent(wf_induction syntax::wf_arguments syntax)
    (ScalarBinding(make_bits Index64 Index index)::carried))
    (fun environment=>eval_region_in_context fuel Index64 cfg context YieldExit(wf_types syntax)(wf_fold_region syntax)environment state)).
 change(run_runtime_for fuel Index64(wf_types syntax)source_body 0 count 1 values memory=Returned(out,final))in Run.
 assert(Lane0:(0<wf_lanes)%nat)by(unfold wf_lanes;lia).
 assert(Project:forall lane,(lane<wf_lanes)%nat->final=memory /\
  run_runtime_for fuel Index64(repeat warp_fold_f32 families)(wf_lane_body parent lane)0 count 1
   (warp_fold_project values(wf_positions families lane))memory=Returned(warp_fold_project out(wf_positions families lane),memory)).
 { intros lane Lane.
   apply(warp_fold_loop_projection_at fuel Index64(wf_types syntax)(repeat warp_fold_f32 families)
    (fun carried=>warp_fold_project carried(wf_positions families lane))source_body(wf_lane_body parent lane)memory).
   - intros carried Checked;rewrite Types in Checked.
     replace(repeat warp_fold_f32 families)with(repeat warp_fold_f32(List.length(wf_positions families lane)))
      by(rewrite wf_positions_length;reflexivity).
     eapply warp_fold_project_typed;[exact Checked|].
     apply Forall_forall;intros position Inside;eapply wf_positions_bound;[exact Lane|exact Inside].
   - intros iv carried next state Checked Step.
     destruct(wf_iteration syntax families shared size captures cfg context snapshot facts parent lane iv carried next state fuel memory
      Lane Context Checked CaptureBound(fun id scale=>Captures lane id scale Lane)Views ViewAgree Step)as[State Eval].
     split;[exact State|unfold wf_lane_body;rewrite Eval;reflexivity].
   - exact Typed.
   - exact Run. }
 destruct(Project 0%nat Lane0)as[Final _];split;[exact Final|].
 exists out;split;[exact Bind|split].
 - unfold run_runtime_for in Run;eapply run_typed_for_result_typed;[exact Typed|exact Run].
 - intros lane Lane;destruct(Project lane Lane)as[_ LaneRun].
   assert(Seed:warp_fold_encodes(warp_fold_project values(wf_positions families lane))=wf_seed_words parent).
   { unfold wf_seed_words,warp_fold_project,wf_positions;rewrite !map_map;f_equal;apply map_ext_in;intros family Inside.
     apply in_seq in Inside.
     assert(ValueLength:List.length values=List.length(wf_initial syntax))by(eapply warp_fold_lookup_length;exact Initial).
     assert(Position:(wf_lanes*family+lane<List.length(wf_initial syntax))%nat)by(rewrite InitialLength;unfold wf_lanes in *;lia).
     pose proof(warp_fold_lookup_nth _ _ _ _ Initial Position)as Found.
     assert(Member:In(wf_lanes*family+lane)%nat(wf_positions families lane)).
     { unfold wf_positions;apply in_map_iff;exists family;split;[reflexivity|apply in_seq;lia]. }
     rewrite(Seeds lane _ Lane Member)in Found.
     replace((wf_lanes*family+lane)/wf_lanes)%nat with family in Found
      by(unfold wf_lanes in *;replace(32*family+lane)%nat with(lane+family*32)%nat by lia;
         rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;reflexivity).
     rewrite Found;reflexivity. }
   rewrite <-Seed.
   assert(CountNat:count=Z.of_nat(0+Z.to_nat count))by lia.
   rewrite CountNat in LaneRun.
   change 0 with(Z.of_nat 0)in LaneRun.
   assert(UpdateStep:forall index carried next,runtime_arguments_check Index64(repeat warp_fold_f32 families)carried=true->
    wf_lane_body parent lane(Z.of_nat index)carried memory=Returned(next,memory)->
    wf_update syntax families shared size captures cfg context snapshot parent lane index(warp_fold_encodes carried)=warp_fold_encodes next).
   { intros index carried next Checked Step.
     unfold wf_update;rewrite(warp_fold_decodes_encodes Index64 carried)
      by(rewrite(warp_fold_arguments_length _ _ _ Checked),repeat_length;exact Checked).
     unfold wf_lane_body in Step.
     destruct(wf_lane_eval syntax families shared size captures cfg context snapshot parent lane(Z.of_nat index)carried)
      as[[result state]| | | |];cbn[bind_execution]in Step;try discriminate.
     injection Step as <-;reflexivity. }
   assert(KeepStep:forall index carried next state,wf_lane_body parent lane(Z.of_nat index)carried memory=Returned(next,state)->state=memory).
   { intros index carried next state Step;unfold wf_lane_body in Step.
     destruct(wf_lane_eval _ _ _ _ _ _ _ _ _ _ _ _)as[[result other]| | | |];cbn[bind_execution]in Step;try discriminate.
     injection Step as _ <-;reflexivity. }
   assert(InitialTyped:runtime_arguments_check Index64(repeat warp_fold_f32 families)(warp_fold_project values(wf_positions families lane))=true).
   { replace(repeat warp_fold_f32 families)with(repeat warp_fold_f32(List.length(wf_positions families lane)))
      by(rewrite wf_positions_length;reflexivity).
     eapply warp_fold_project_typed;[rewrite <-Types;exact Typed|].
     apply Forall_forall;intros position Inside;eapply wf_positions_bound;[exact Lane|exact Inside]. }
   destruct(warp_fold_loop_update fuel Index64(repeat warp_fold_f32 families)(wf_lane_body parent lane)
    (wf_update syntax families shared size captures cfg context snapshot parent lane)memory UpdateStep KeepStep
    (Z.to_nat count)0%nat _ _ _ InitialTyped LaneRun)as[_ Fold].
   exact Fold.
Qed.
End Lanes.
