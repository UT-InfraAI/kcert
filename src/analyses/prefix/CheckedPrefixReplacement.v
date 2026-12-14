(** Finite context checks lift a local exact law through the current prefix.
    Unchanged tails reuse source completion and keep their actual writes. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualSuccessfulFacts admission.ConditionalAdmission rewrite.LocalReplacement correspondence.ObservedPrefixReplacement readonly.ReadonlyRegion scheduling.ThreadFragmentContext execution.StructuredEquality admission.PreciseContextualAdmission.
Import ListNotations.
Definition prefix_models iw cfg context base facts env memory:=
 admission_environment_models iw cfg(execution_access_context context)base facts env/\memory_initialized_extension base memory.
Record checked_prefix_region iw scope expected facts source candidate:={
 cpr_source_void:fragment_void_rootb expected source=true;
 cpr_candidate_void:fragment_void_rootb expected candidate=true;
 cpr_law:forall cfg context base,scope context->check_execution_context iw context=Returned tt->
 observed_region_replacement iw cfg context expected(prefix_models iw cfg context base facts)source candidate
}.
Record checked_prefix_instruction iw scope facts source candidate:={
 cpi_law:forall cfg context base,scope context->check_execution_context iw context=Returned tt->
 observed_instruction_replacement iw cfg context(prefix_models iw cfg context base facts)source candidate
}.
Definition checked_prefix_region_same iw scope expected facts source(Void:fragment_void_rootb expected source=true):
 checked_prefix_region iw scope expected facts source source.
Proof. refine{|cpr_source_void:=Void;cpr_candidate_void:=Void|};intros;apply observed_region_replacement_same;exact Void. Defined.
Definition checked_prefix_region_sequence iw scope expected facts instruction following after
 (first:contextual_instruction_admission iw scope facts instruction)
 (tail:checked_prefix_region iw scope expected(contextual_instruction_next _ _ _ _ first)following after):
 checked_prefix_region iw scope expected facts(RegionDo instruction following)(RegionDo instruction after).
Proof.
 refine(@Build_checked_prefix_region iw scope expected facts(RegionDo instruction following)(RegionDo instruction after)
 (cpr_source_void _ _ _ _ _ _ tail)(cpr_candidate_void _ _ _ _ _ _ tail)_).
 intros cfg context base Scope Context;eapply observed_region_replacement_cons.
 - exact Context.
 - apply observed_instruction_replacement_same;exact Context.
 - intros fuel env memory local final[Models Extension]Run.
   exact(contextual_instruction_facts_after_success _ _ _ _ first _ _ _ _ _ _ _ _ Scope Context Models Extension Run).
 - exact(cpr_law _ _ _ _ _ _ tail cfg context base Scope Context).
Defined.
Definition checked_prefix_region_head iw scope expected facts source candidate tail
 (head:checked_prefix_instruction iw scope facts source candidate)(Void:fragment_void_rootb expected tail=true):
 checked_prefix_region iw scope expected facts(RegionDo source tail)(RegionDo candidate tail).
Proof.
 refine(@Build_checked_prefix_region iw scope expected facts(RegionDo source tail)(RegionDo candidate tail)Void Void _).
 intros cfg context base Scope Context;eapply observed_region_replacement_cons with(Q:=fun _ _=>True).
 - exact Context.
 - exact(cpi_law _ _ _ _ _ head cfg context base Scope Context).
 - intros;exact I.
 - apply observed_region_replacement_same;exact Void.
Defined.
Definition checked_prefix_instruction_local iw scope facts source candidate
 (local:checked_local_replacement iw scope facts source candidate)
 (Old:readonly_instructionb source=true)(New:readonly_instructionb candidate=true):
 checked_prefix_instruction iw scope facts source candidate.
Proof. constructor;intros cfg context base Scope Context;exact(observed_readonly_local_replacement _ _ _ _ _ local cfg context base Scope Context Old New). Defined.
Theorem prefix_admitted_boolean_choice:forall iw cfg context base facts condition env memory,
 admission_runtime_operands_check facts[condition][ScalarType(Integer W1)]=true->
 prefix_models iw cfg context base facts env memory->exists selected:bool,
 lookup_scalar env condition=Returned(Bits(Integer W1)(if selected then 1 else 0)%Z).
Proof.
 intros iw cfg context base facts condition env memory Boolean[Models Extension].
 destruct(admitted_boolean_lookup _ _ _ _ _ _ _ Boolean Models)as[bits[Condition Valid]].
 assert(Bits:value_well_formed iw(Bits(Integer W1)bits)).
 { cbn[scalar_arguments_check value_type]in Valid.
   repeat rewrite Bool.andb_true_iff in Valid.
   apply value_wfb_spec;tauto. }
 assert(Range:(0<=bits<2)%Z)by(destruct iw;exact Bits).
 destruct(Z.eq_dec bits 0)as[Zero|Nonzero];[exists false;subst bits;exact Condition|].
 exists true;assert(bits=1%Z)by lia;subst bits;exact Condition.
Qed.
Definition checked_prefix_instruction_scope iw scope facts condition yes no newyes newno
 (Boolean:admission_runtime_operands_check facts[condition][ScalarType(Integer W1)]=true)
 (first:checked_prefix_region iw scope YieldExit facts yes newyes)
 (second:checked_prefix_region iw scope YieldExit facts no newno):
 checked_prefix_instruction iw scope facts(IfInstruction condition[][]yes no)(IfInstruction condition[][]newyes newno).
Proof.
 constructor;intros cfg context base Scope Context.
 eapply observed_instruction_replacement_void_if;[exact Context| |exact(cpr_source_void _ _ _ _ _ _ first)|exact(cpr_source_void _ _ _ _ _ _ second)|
 exact(cpr_candidate_void _ _ _ _ _ _ first)|exact(cpr_candidate_void _ _ _ _ _ _ second)| |].
 - intros;eapply prefix_admitted_boolean_choice;[exact Boolean|eassumption].
 - intros fuel env memory final[Models Condition]Run;exact(cpr_law _ _ _ _ _ _ first cfg context base Scope Context fuel env memory final Models Run).
 - intros fuel env memory final[Models Condition]Run;exact(cpr_law _ _ _ _ _ _ second cfg context base Scope Context fuel env memory final Models Run).
Defined.
Fixpoint certify_prefix_region iw scope
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))
 (local_checker:forall facts source candidate,option(checked_local_replacement iw scope facts source candidate))
 expected facts source candidate{struct source}:option(checked_prefix_region iw scope expected facts source candidate)
with certify_prefix_instruction iw scope
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))
 (local_checker:forall facts source candidate,option(checked_local_replacement iw scope facts source candidate))
 facts source candidate{struct source}:option(checked_prefix_instruction iw scope facts source candidate).
Proof.
 - destruct(fragment_void_rootb expected source)eqn:OldVoid;[|exact None].
   destruct(structured_region_eq_dec source candidate)as[Same|Different];[subst candidate;exact(Some(checked_prefix_region_same iw scope expected facts source OldVoid))|].
   destruct source as[kind values|instruction following];[exact None|].
   destruct candidate as[kind values|changed after];[exact None|].
   destruct(structured_instruction_eq_dec instruction changed)as[Same|DifferentHead].
   + subst changed;destruct(certify_precise_contextual_instruction iw scope checker facts instruction)as[first|];[|exact None].
     destruct(certify_prefix_region iw scope checker local_checker expected(contextual_instruction_next _ _ _ _ first)following after)as[tail|];[|exact None].
     exact(Some(checked_prefix_region_sequence iw scope expected facts instruction following after first tail)).
   + destruct(structured_region_eq_dec following after)as[Same|DifferentTail];[subst after|exact None].
     destruct(certify_prefix_instruction iw scope checker local_checker facts instruction changed)as[head|];[|exact None].
     exact(Some(checked_prefix_region_head iw scope expected facts instruction changed following head OldVoid)).
 - destruct(local_checker facts source candidate)as[local|].
   + destruct(readonly_instructionb source)eqn:Old;[|exact None].
     destruct(readonly_instructionb candidate)eqn:New;[|exact None].
     exact(Some(checked_prefix_instruction_local iw scope facts source candidate local Old New)).
   + destruct source as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
     result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
     lower upper step induction arguments initial results types body|result operation operands|name].
     all:lazymatch goal with|-option(checked_prefix_instruction _ _ _(IfInstruction _ _ _ _ _)_)=>idtac|_=>exact None end.
     destruct results as[|result results];[|exact None];destruct types as[|ty types];[|exact None].
     destruct candidate as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
     result source offsets sizes steps ty|result operation operands|operation operands|changed newresults newtypes newyes newno|
     lower upper step induction arguments initial results types body|result operation operands|name].
     all:lazymatch goal with|-option(checked_prefix_instruction _ _ _ _(IfInstruction _ _ _ _ _))=>idtac|_=>exact None end.
     destruct newresults as[|result results];[|exact None];destruct newtypes as[|ty types];[|exact None].
     destruct(Nat.eq_dec condition changed)as[Same|Different];[subst changed|exact None].
     destruct(admission_runtime_operands_check facts[condition][ScalarType(Integer W1)])eqn:Boolean;[|exact None].
     destruct(certify_prefix_region iw scope checker local_checker YieldExit facts yes newyes)as[first|];[|exact None].
     destruct(certify_prefix_region iw scope checker local_checker YieldExit facts no newno)as[second|];[|exact None].
     exact(Some(checked_prefix_instruction_scope iw scope facts condition yes no newyes newno Boolean first second)).
Defined.
