(** * Source-derived paths for exact admitted instruction replacements.
    Enclosing output loops are void. Carried/conditional ancestors require
    their own context laws and are rejected by this first reusable fragment. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import admission.LoopAdmission admission.ProgramAdmission admission.MappedLoopAdmission admission.PreciseContextualAdmission
 contextual.ContextualAdmission contextual.ContextualValueAdmission execution.StructuredEquality
 rewrite.AdmittedReplacement rewrite.AdmittedLoopContext.
Import ListNotations.
Section Paths.
Context(iw:index_width)(scope:thread_execution_context->Prop).
Context(checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction)).
Context(local:forall facts source candidate,option(admitted_instruction_rewrite iw scope facts source candidate)).
Fixpoint certify_admitted_replacement_path expected facts types (path:list nat) source candidate {struct source}:
 option(admitted_region_rewrite iw scope expected facts types source candidate).
Proof.
 destruct source as[kind ids|instruction following];[exact None|].
 destruct candidate as[kind ids|replaced next];[exact None|].
 destruct path as[|position rest];[exact None|].
 destruct position as[|position].
 - destruct rest as[|position rest].
   + destruct(local facts instruction replaced)as[head|];[|exact None].
     destruct(structured_region_eq_dec following next)as[<-|Different];[|exact None].
     destruct(certify_precise_contextual_region iw scope checker expected
      (contextual_instruction_next _ _ _ _(rewrite_instruction_source _ _ _ _ _ head))types following)as[tail|];[|exact None].
     exact(Some(admitted_sequence iw scope expected facts types instruction replaced following following head
      (admitted_region_identity iw scope expected _ types following tail))).
   + destruct instruction as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
     result source offsets sizes steps ty|result operation operands|operation operands|condition ids branchtypes yes no|
     lower upper step induction arguments initial results carriedtypes body|result operation operands|name].
     all:lazymatch goal with|-option(admitted_region_rewrite _ _ _ _ _ (RegionDo(ForInstruction _ _ _ _ _ _ _ _ _)_)_)=>idtac|_=>exact None end.
     destruct arguments;[|exact None];destruct initial;[|exact None];destruct results;[|exact None];destruct carriedtypes;[|exact None].
     destruct replaced as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
     result source offsets sizes steps ty|result operation operands|operation operands|condition ids branchtypes yes no|
     nextlower nextupper nextstep nextinduction nextarguments nextinitial nextresults nexttypes nextbody|result operation operands|name].
     all:lazymatch goal with|-option(admitted_region_rewrite _ _ _ _ _ _ (RegionDo(ForInstruction _ _ _ _ _ _ _ _ _)_))=>idtac|_=>exact None end.
     destruct(structured_instruction_eq_dec
      (ForInstruction lower upper step induction [] [] [] [] body)
      (ForInstruction nextlower nextupper nextstep nextinduction nextarguments nextinitial nextresults nexttypes body))as[Headers|Different];[|exact None].
     injection Headers as <- <- <- <- <- <- <- <-.
     destruct(structured_region_eq_dec following next)as[<-|Different];[|exact None].
     destruct(derive_loop_geometry facts lower upper step)as[geometry|];[|exact None].
     destruct(check_mapped_loop_geometry iw facts lower upper step geometry)eqn:Geometry;[|exact None].
     destruct(admission_bind facts induction(AdmissionIndex(geometry_lower geometry)(geometry_upper_bound geometry)))as[localfacts|]eqn:Induction;[|exact None].
     destruct(certify_admitted_replacement_path YieldExit localfacts [](position::rest)body nextbody)as[nested|];[|exact None].
     pose(head:=admitted_void_loop iw scope facts lower upper step induction body nextbody geometry localfacts Geometry Induction nested).
     destruct(certify_precise_contextual_region iw scope checker expected
      (contextual_instruction_next _ _ _ _(rewrite_instruction_source _ _ _ _ _ head))types following)as[tail|];[|exact None].
     exact(Some(admitted_sequence iw scope expected facts types _ _ following following head
      (admitted_region_identity iw scope expected _ types following tail))).
 - destruct(structured_instruction_eq_dec instruction replaced)as[<-|Different];[|exact None].
   destruct(certify_precise_contextual_instruction iw scope checker facts instruction)as[checked|];[|exact None].
   destruct(certify_admitted_replacement_path expected(contextual_instruction_next _ _ _ _ checked)types(position::rest)following next)as[tail|];[|exact None].
   exact(Some(admitted_sequence iw scope expected facts types instruction instruction following next
    (admitted_instruction_identity iw scope facts instruction checked)tail)).
Defined.
End Paths.
