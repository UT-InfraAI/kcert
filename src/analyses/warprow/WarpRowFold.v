(** The source's multi-carry loop with [lanes] components per family,
    projected onto each lane, is the lane's iterated machine update. This is
    [WarpFoldFold] with the component count as a parameter: component [j] of
    family [f] is carry [lanes*f + j]. The lane update executes the shared
    prefix and the first component's code with the lane's capture values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames StructuredBindingFrame.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldLoop WarpFoldBindings WarpFoldSyntax WarpFoldFold.
Import ListNotations.

(** Families, components and segments with [lanes] components per family. *)
Definition wr_families lanes syntax:=List.length(wf_arguments syntax)/lanes.
Definition wr_positions lanes families lane:=map(fun family=>lanes*family+lane)(seq 0 families).
Definition wr_component_ids lanes(ids:list nat)families lane:=map(fun position=>nth position ids 0)(wr_positions lanes families lane).
Definition wr_segment_end lanes syntax lane:=fold_right(fun id best=>match wf_index_of id(wf_body syntax)0,best with
 | Some position,Some other=>Some(Nat.max position other)
 | Some position,None=>Some position
 | None,_=>None end)None(wr_component_ids lanes(wf_yields syntax)(wr_families lanes syntax)lane).
(** The proposed split: shared length and segment length. *)
Definition wr_split lanes syntax:option(nat*nat):=match wr_segment_end lanes syntax 0,wr_segment_end lanes syntax 1 with
 | Some first,Some second=>if Nat.ltb first second then
   let size:=second-first in if Nat.leb size(S first)then Some(S first-size,size)else None else None
 | _,_=>None end.
Definition wr_component_support lanes syntax shared size lane:=
 nodup Nat.eq_dec(wf_segment_names(wf_segment syntax shared size lane)++
  wr_component_ids lanes(wf_yields syntax)(wr_families lanes syntax)lane).
Definition wr_component_rename lanes syntax shared size lane:=inferred_name_map(combine
 (wf_segment_names(wf_segment syntax shared size lane)++wr_component_ids lanes(wf_yields syntax)(wr_families lanes syntax)lane)
 (wf_segment_names(wf_segment syntax shared size 0)++wr_component_ids lanes(wf_yields syntax)(wr_families lanes syntax)0)).

Section Fold.
Variable lanes:nat.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.

Notation shared_part:=(wf_shared_part syntax shared).
Notation segment_at:=(wf_segment_at syntax shared size).
Notation before:=(wf_before syntax shared size).
Notation scope:=(wf_scope syntax captures).
Definition wr_support lane:=wr_component_support lanes syntax shared size lane.
Definition wr_rename lane:=wr_component_rename lanes syntax shared size lane.
Definition wr_lane_arguments:=wr_component_ids lanes(wf_arguments syntax)families 0.
Definition wr_lane_yields:=wr_component_ids lanes(wf_yields syntax)families 0.
Definition wr_lane_region:=fold_right RegionDo(RegionEnd YieldExit wr_lane_yields)(shared_part++segment_at 0).
Definition wr_lane_eval parent lane iv carried:=
 bind_execution(bind_runtime_values(wf_lane_parent captures parent lane)(wf_induction syntax::wr_lane_arguments)
  (ScalarBinding(make_bits Index64 Index iv)::carried))(fun environment=>
 eval_region_in_context(wf_lane_fuel syntax shared size)Index64 cfg context YieldExit(wf_lane_types families)wr_lane_region environment snapshot).
Definition wr_update parent lane index(words:list Z):list Z:=
 match wr_lane_eval parent lane(Z.of_nat index)(warp_fold_decodes words)with
 | Returned(values,_)=>warp_fold_encodes values|_=>words end.

Record wr_component_facts lane:Prop:={
 wrc_defined:Forall(fun position=>In(nth position(wf_yields syntax)0)(runtime_prefix_result_ids(segment_at lane)))
  (wr_positions lanes families lane);
 wrc_renamed:Forall2(warp_fold_renamed_instruction(fun id=>In id(wr_support lane))(wr_rename lane))
  (segment_at lane)(segment_at 0);
 wrc_injective:scoped_renaming_injective(fun id=>In id(wr_support lane))(wr_rename lane);
 wrc_lane_yields:wr_lane_yields=map(wr_rename lane)(wr_component_ids lanes(wf_yields syntax)families lane);
 wrc_supported:Forall(fun position=>In(nth position(wf_yields syntax)0)(wr_support lane))(wr_positions lanes families lane);
 wrc_classify:forall id,In id(wr_support lane)->
  (In id(runtime_prefix_result_ids(segment_at lane)) /\scope(wr_rename lane id) /\
   ~In(wr_rename lane id)(runtime_prefix_result_ids shared_part) /\In(wr_rename lane id)(runtime_prefix_result_ids(segment_at 0))) \/
  (exists family,(family<families)%nat /\id=nth(lanes*family+lane)(wf_arguments syntax)0 /\
   wr_rename lane id=nth(lanes*family)(wf_arguments syntax)0 /\
   ~In id(runtime_prefix_result_ids(shared_part++before lane)) /\~In(wr_rename lane id)(runtime_prefix_result_ids shared_part)) \/
  (exists scale,In(wr_rename lane id,scale)captures /\
   ~In id(runtime_prefix_result_ids(shared_part++before lane)) /\~In(wr_rename lane id)(runtime_prefix_result_ids shared_part) /\
   ~In id(wf_induction syntax::wf_arguments syntax) /\~In(wr_rename lane id)(wf_induction syntax::wf_arguments syntax)) \/
  (wr_rename lane id=id /\scope id /\~In id(runtime_prefix_result_ids(before lane)))}.

Record wr_fold_facts:Prop:={
 wrf_lanes:(0<lanes)%nat;
 wrf_families:(0<families)%nat;
 wrf_arity:List.length(wf_arguments syntax)=(lanes*families)%nat;
 wrf_yield_arity:List.length(wf_yields syntax)=(lanes*families)%nat;
 wrf_types:wf_types syntax=repeat warp_fold_f32(lanes*families);
 wrf_straight:forallb warp_fold_straightb(wf_body syntax)=true;
 wrf_lane_readonly:readonly_prefix_checkb(shared_part++segment_at 0)=true;
 wrf_shared_scope:Forall(scoped_primitive_ids scope)shared_part;
 wrf_components:forall lane,(lane<lanes)%nat->wr_component_facts lane}.
End Fold.
