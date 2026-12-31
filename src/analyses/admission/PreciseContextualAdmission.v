(** Semantic admission keeps exact capture facts through nested readonly code.
    The source interpreter and the ordinary contextual certificates stay shared. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualExactExports admission.ProgramAdmission admission.ValueRegionAdmission admission.LoopAdmission admission.MappedLoopAdmission admission.ConditionalAdmission.
Import ListNotations.
Open Scope Z_scope.
Fixpoint certify_precise_contextual_region iw scope
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))
 expected facts types region{struct region}:option(contextual_value_region_admission iw scope expected facts types region)
with certify_precise_contextual_instruction iw scope
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))
 facts instruction{struct instruction}:option(contextual_instruction_admission iw scope facts instruction).
Proof.
 - destruct region as[kind operands|instruction following].
   + destruct(exit_eqb kind expected)eqn:Exit;[|exact None].
     destruct(admission_runtime_operands_check facts operands types)eqn:Operands;[|exact None].
     exact(Some(contextual_value_terminator iw scope expected facts types kind operands Exit Operands)).
   + destruct(certify_precise_contextual_instruction iw scope checker facts instruction)as[first|];[|exact None].
     destruct(certify_precise_contextual_region iw scope checker expected(contextual_instruction_next _ _ _ _ first)types following)as[rest|];[|exact None].
     exact(Some(contextual_value_sequence iw scope expected facts types instruction following first rest)).
 - destruct instruction as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
 result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
 lower upper step induction arguments initial results types body|result operation operands|name].
   all:try(match goal with|-option(contextual_instruction_admission _ _ _ ?instruction)=>
    lazymatch instruction with IfInstruction _ _ _ _ _=>fail|ForInstruction _ _ _ _ _ _ _ _ _=>fail|_=>exact(checker facts instruction)end end).
   + destruct(certify_contextual_exact_exports iw scope checker facts(IfInstruction condition results types yes no))as[exact_exports|];[exact(Some exact_exports)|].
     destruct(admission_runtime_operands_check facts[condition][ScalarType(Integer W1)])eqn:Boolean;[|exact None].
     destruct(admission_bind_typed facts results types)as[resultfacts|]eqn:Results;[|exact None].
     destruct(certify_precise_contextual_region iw scope checker YieldExit facts types yes)as[first|];[|exact None].
     destruct(certify_precise_contextual_region iw scope checker YieldExit facts types no)as[second|];[|exact None].
     exact(Some(contextual_typed_if iw scope facts condition results types yes no resultfacts Boolean Results first second)).
   + destruct(derive_loop_geometry facts lower upper step)as[geometry|];[|exact None].
     destruct(check_mapped_loop_geometry iw facts lower upper step geometry)eqn:Geometry;[|exact None].
     destruct(admission_bind facts induction(AdmissionIndex(geometry_lower geometry)(loop_induction_upper_bound facts lower geometry)))as[inductionfacts|]eqn:Induction;[|exact None].
     destruct(admission_bind_typed inductionfacts arguments types)as[localfacts|]eqn:Arguments;[|exact None].
     destruct(admission_bind_typed facts results types)as[resultfacts|]eqn:Results;[|exact None].
     destruct(admission_runtime_operands_check facts initial types)eqn:Initial;[|exact None].
     destruct(geometry_upper_bound geometry<=?geometry_lower geometry)eqn:Empty.
     * apply Z.leb_le in Empty;exact(Some(contextual_empty_typed_loop iw scope facts lower upper step induction arguments initial results types body geometry
       resultfacts Geometry Empty(admission_bind_typed_length _ _ _ _ Arguments)Results Initial)).
     * destruct(certify_precise_contextual_region iw scope checker YieldExit localfacts types body)as[body_checked|];[|exact None].
       exact(Some(contextual_stepped_typed_bounded_loop iw scope facts lower upper step induction arguments initial results types body geometry
     inductionfacts localfacts resultfacts Geometry Induction Arguments Results Initial body_checked)).
Defined.
