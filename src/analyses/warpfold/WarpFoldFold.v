(** The source's multi-carry loop, projected onto each lane, is the lane's
    iterated machine update. The lane update executes the shared prefix and
    the first component's code with the lane's capture values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames StructuredBindingFrame.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldLoop WarpFoldBindings WarpFoldSyntax.
Import ListNotations.


Section Fold.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.

Definition wf_shared_part:=wf_shared syntax shared.
Definition wf_segment_at lane:=wf_segment syntax shared size lane.
Definition wf_before lane:=firstn(size*lane)(skipn shared(wf_body syntax)).
Definition wf_after lane:=skipn(shared+size*S lane)(wf_body syntax).
Definition wf_support lane:=wf_component_support syntax shared size lane.
Definition wf_rename lane:=wf_component_rename syntax shared size lane.
Definition wf_scope id:=~In id(wf_arguments syntax) /\~In id(map fst captures).
Definition wf_lane_arguments:=wf_component_ids(wf_arguments syntax)families 0.
Definition wf_lane_yields:=wf_component_ids(wf_yields syntax)families 0.
Definition wf_lane_region:=fold_right RegionDo(RegionEnd YieldExit wf_lane_yields)(wf_shared_part++wf_segment_at 0).
Definition wf_lane_fuel:=S(List.length wf_shared_part+List.length(wf_segment_at 0)).
Definition wf_lane_types:=repeat warp_fold_f32 families.
(** The lane environment: component zero's capture identities take the
    lane's affine values; every other binding is the output's own. *)
Definition wf_lane_parent(parent:runtime_environment)(lane:nat):runtime_environment:=fun id=>
 match find(fun capture=>Nat.eqb(fst capture)id)captures with
 | Some(_,scale)=>match parent id with
   | Some(ScalarBinding(Bits Index value))=>Some(ScalarBinding(make_bits Index64 Index(value+scale*Z.of_nat lane)%Z))
   | other=>other end
 | None=>parent id end.
Definition wf_lane_eval parent lane iv carried:=
 bind_execution(bind_runtime_values(wf_lane_parent parent lane)(wf_induction syntax::wf_lane_arguments)
  (ScalarBinding(make_bits Index64 Index iv)::carried))(fun environment=>
 eval_region_in_context wf_lane_fuel Index64 cfg context YieldExit wf_lane_types wf_lane_region environment snapshot).
Definition wf_update parent lane index(words:list Z):list Z:=
 match wf_lane_eval parent lane(Z.of_nat index)(warp_fold_decodes words)with
 | Returned(values,_)=>warp_fold_encodes values|_=>words end.

Record wf_component_facts lane:Prop:={
 wfc_defined:Forall(fun position=>In(nth position(wf_yields syntax)0)(runtime_prefix_result_ids(wf_segment_at lane)))
  (wf_positions families lane);
 wfc_renamed:Forall2(warp_fold_renamed_instruction(fun id=>In id(wf_support lane))(wf_rename lane))
  (wf_segment_at lane)(wf_segment_at 0);
 wfc_injective:scoped_renaming_injective(fun id=>In id(wf_support lane))(wf_rename lane);
 wfc_lane_yields:wf_lane_yields=map(wf_rename lane)(wf_component_ids(wf_yields syntax)families lane);
 wfc_supported:Forall(fun position=>In(nth position(wf_yields syntax)0)(wf_support lane))(wf_positions families lane);
 wfc_classify:forall id,In id(wf_support lane)->
  (In id(runtime_prefix_result_ids(wf_segment_at lane)) /\wf_scope(wf_rename lane id) /\
   ~In(wf_rename lane id)(runtime_prefix_result_ids wf_shared_part) /\In(wf_rename lane id)(runtime_prefix_result_ids(wf_segment_at 0))) \/
  (exists family,(family<families)%nat /\id=nth(wf_lanes*family+lane)(wf_arguments syntax)0 /\
   wf_rename lane id=nth(wf_lanes*family)(wf_arguments syntax)0 /\
   ~In id(runtime_prefix_result_ids(wf_shared_part++wf_before lane)) /\~In(wf_rename lane id)(runtime_prefix_result_ids wf_shared_part)) \/
  (exists scale,In(wf_rename lane id,scale)captures /\
   ~In id(runtime_prefix_result_ids(wf_shared_part++wf_before lane)) /\~In(wf_rename lane id)(runtime_prefix_result_ids wf_shared_part) /\
   ~In id(wf_induction syntax::wf_arguments syntax) /\~In(wf_rename lane id)(wf_induction syntax::wf_arguments syntax)) \/
  (wf_rename lane id=id /\wf_scope id /\~In id(runtime_prefix_result_ids(wf_before lane)))}.

Record wf_fold_facts:Prop:={
 wff_families:(0<families)%nat;
 wff_arity:List.length(wf_arguments syntax)=(wf_lanes*families)%nat;
 wff_yield_arity:List.length(wf_yields syntax)=(wf_lanes*families)%nat;
 wff_types:wf_types syntax=repeat warp_fold_f32(wf_lanes*families);
 wff_straight:forallb warp_fold_straightb(wf_body syntax)=true;
 wff_lane_readonly:readonly_prefix_checkb(wf_shared_part++wf_segment_at 0)=true;
 wff_shared_scope:Forall(scoped_primitive_ids wf_scope)wf_shared_part;
 wff_components:forall lane,(lane<wf_lanes)%nat->wf_component_facts lane}.

Lemma wf_list_split4:forall A(items:list A)first second third,
 items=firstn first items++firstn second(skipn first items)++firstn third(skipn(first+second)items)++skipn(first+second+third)items.
Proof.
 intros A items first second third.
 rewrite <-(firstn_skipn first items)at 1;f_equal.
 rewrite <-(firstn_skipn second(skipn first items))at 1;f_equal.
 rewrite skipn_skipn,Nat.add_comm.
 rewrite <-(firstn_skipn third(skipn(first+second)items))at 1;f_equal.
 rewrite skipn_skipn;f_equal;lia.
Qed.
Lemma wf_body_decomposition:forall lane,
 wf_body syntax=wf_shared_part++wf_before lane++wf_segment_at lane++wf_after lane.
Proof.
 intros lane;unfold wf_shared_part,wf_before,wf_segment_at,wf_after,wf_shared,wf_segment.
 replace(shared+size*S lane)%nat with(shared+size*lane+size)%nat by lia.
 apply wf_list_split4.
Qed.
End Fold.
