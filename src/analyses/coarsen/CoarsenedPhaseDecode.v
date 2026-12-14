(** Derive a checked grouped phase proposal from the immutable source region. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Analyses Require Import prefix.PurePrefix coarsen.CoarsenedPhaseProgram.
Import ListNotations.
Fixpoint coarsened_split_setup region:=(match region with
 |RegionDo instruction next=>if pure_prefix_instruction instruction then
   let '(prefix,tail):=coarsened_split_setup next in(instruction::prefix,tail)else([],region)
 |_ =>([],region)end)%list.
Fixpoint coarsened_split_barrier region:option(list structured_instruction*barrier_operation*structured_region):=
 match region with
 |RegionDo(BarrierInstruction operation[])next=>Some([],operation,next)
 |RegionDo(BarrierInstruction _ _) _=>None
 |RegionDo instruction next=>match coarsened_split_barrier next with
   |Some(before,operation,after)=>Some(instruction::before,operation,after)|None=>None end
 |_=>None end.
Theorem coarsened_split_setup_exact:forall source prefix rest,
 coarsened_split_setup source=(prefix,rest)->source=fold_right RegionDo rest prefix.
Proof.
 induction source as[kind values|instruction next IH];intros prefix rest Split;cbn[coarsened_split_setup]in Split.
 - injection Split as <- <-;reflexivity.
 - destruct(pure_prefix_instruction instruction).
   + destruct(coarsened_split_setup next)as[following tail]eqn:Tail;injection Split as <- <-;cbn[fold_right];rewrite<-(IH _ _ eq_refl);reflexivity.
   + injection Split as <- <-;reflexivity.
Qed.
Theorem coarsened_split_setup_pure:forall source prefix rest,
 coarsened_split_setup source=(prefix,rest)->forallb pure_prefix_instruction prefix=true.
Proof.
 induction source as[kind values|instruction next IH];intros prefix rest Split;cbn[coarsened_split_setup]in Split.
 - injection Split as <- <-;reflexivity.
 - destruct(pure_prefix_instruction instruction)eqn:Pure.
   + destruct(coarsened_split_setup next)as[following tail]eqn:Tail;injection Split as <- <-;cbn[forallb];rewrite Pure,(IH _ _ eq_refl);reflexivity.
   + injection Split as <- <-;reflexivity.
Qed.
Theorem coarsened_split_barrier_exact:forall source before operation after,
 coarsened_split_barrier source=Some(before,operation,after)->
 source=fold_right RegionDo(RegionDo(BarrierInstruction operation[])after)before.
Proof.
 induction source as[kind values|instruction next IH];intros before operation after Split;[discriminate|].
 destruct instruction;cbn[coarsened_split_barrier]in Split.
 all:try(destruct(coarsened_split_barrier next)as[[[prefix barrier]tail]|]eqn:Tail;[|discriminate];
  injection Split as <- <- <-;cbn[fold_right];rewrite<-(IH _ _ _ eq_refl);reflexivity).
 destruct operands as[|head rest];[injection Split as <- <- <-;reflexivity|discriminate].
Qed.
Record checked_source_coarsened_phase limits factor shape bound parameters source:={
 checked_source_phase:coarsened_phase_source;
 checked_source_phase_exact:source=coarsened_phase_source_region checked_source_phase;
 checked_source_phase_plan:checked_coarsened_phase_plan limits factor shape bound parameters checked_source_phase
}.
Definition certify_source_coarsened_phase limits factor shape bound parameters source:
 option(checked_source_coarsened_phase limits factor shape bound parameters source).
Proof.
 destruct(coarsened_split_setup source)as[prefix rest]eqn:Setup.
 destruct(coarsened_split_barrier rest)as[[[before operation]after]|]eqn:Split;[|exact None].
 pose(description:={|coarsened_phase_setup:=prefix;coarsened_phase_before:=before;
 coarsened_phase_barrier:=operation;coarsened_phase_after:=after|}).
 destruct(certify_coarsened_phase_plan limits factor shape bound parameters description)as[Checked|];[|exact None].
 refine(Some{|checked_source_phase:=description;checked_source_phase_plan:=Checked|}).
 unfold coarsened_phase_source_region;cbn[coarsened_phase_setup coarsened_phase_before coarsened_phase_barrier coarsened_phase_after description].
 rewrite<-(coarsened_split_barrier_exact _ _ _ _ Split);exact(coarsened_split_setup_exact _ _ _ Setup).
Defined.
Definition coarsened_source_candidate limits factor shape bound parameters source:=
 match certify_source_coarsened_phase limits factor shape bound parameters source with
 |Some checked=>Some(coarsened_phase_program factor shape bound(checked_source_phase _ _ _ _ _ _ checked))
 |None=>None end.
