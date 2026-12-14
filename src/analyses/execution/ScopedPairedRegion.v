(** Ordinary SCF regions that apply two original bodies with private SSA scopes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence execution.StructuredBindingFrame execution.IterationFootprints execution.ScopedRegionApplication execution.StructuredFuelMonotonicity readonly.ReadonlyPairedCarriedLoops readonly.ReadonlyRegion execution.TerminalValueLoopExecution.
Import ListNotations.
Lemma runtime_lookup_existing_frame:forall operands first second values,
 existing_bindings_preserved first second->lookup_bindings first operands=Returned values->lookup_bindings second operands=Returned values.
Proof.
 induction operands as[|id rest IH];intros first second values Frame Lookup;cbn[lookup_bindings]in Lookup|-*.
 - exact Lookup.
 - destruct(first id)as[value|]eqn:Known;[|discriminate].
   rewrite(Frame _ _ Known).
   destruct(lookup_bindings first rest)as[tail|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Lookup;try discriminate.
   rewrite(IH _ _ _ Frame Tail);cbn[bind_execution];exact Lookup.
Qed.
Lemma runtime_lookup_append:forall first second env left right,
 lookup_bindings env first=Returned left->lookup_bindings env second=Returned right->
 lookup_bindings env(first++second)=Returned(left++right).
Proof.
 induction first as[|id rest IH];intros second env left right First Second;cbn[lookup_bindings]in First.
 - injection First as <-;exact Second.
 - destruct(env id)as[value|]eqn:Known;[|discriminate].
   destruct(lookup_bindings env rest)as[tail|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in First;try discriminate.
   injection First as <-;cbn[app lookup_bindings];rewrite Known,(IH _ _ _ _ Tail Second);reflexivity.
Qed.
Lemma runtime_types_append:forall iw first_types second_types first second,
 runtime_arguments_check iw first_types first=true->runtime_arguments_check iw second_types second=true->
 runtime_arguments_check iw(first_types++second_types)(first++second)=true.
Proof.
 intros iw first_types second_types first second First Second.
 assert(Length:length first=length first_types)by(symmetry;eapply runtime_arguments_length;exact First).
 pose proof(paired_carried_split first second)as[Left Right];rewrite Length in Left,Right.
 rewrite runtime_paired_carried_check;unfold paired_carried_check;rewrite Left,Right,First,Second;reflexivity.
Qed.
Theorem runtime_fresh_results_complete:forall ids env values,
 NoDup ids->(forall id,In id ids->env id=None)->length ids=length values->
 exists after,bind_runtime_values env ids values=Returned after.
Proof.
 induction ids as[|id rest IH];intros env[|value values]Unique Fresh Length;cbn[length]in Length;try discriminate.
 - exists env;reflexivity.
 - inversion Unique as[|head tail Excluded TailUnique];subst.
   assert(Head:env id=None)by(apply Fresh;cbn;auto).
   set(middle:=fun other=>if Nat.eqb other id then Some value else env other).
   assert(Bind:bind_fresh env id value=Returned middle)by(unfold bind_fresh;rewrite Head;reflexivity).
   destruct(IH middle values TailUnique)as[after After].
   + intros other Member;unfold middle;destruct(Nat.eqb other id)eqn:Equal.
     * apply Nat.eqb_eq in Equal;subst;contradiction.
     * apply Fresh;cbn;auto.
   + lia.
   + exists after;cbn[bind_runtime_values];rewrite Bind;cbn[bind_execution];exact After.
Qed.
Definition scoped_paired_region condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback:=
 RegionDo(scoped_region_application condition first_arguments first_input_types first_operands first_results first_types first_body first_fallback)
 (RegionDo(scoped_region_application condition second_arguments second_input_types second_operands second_results second_types second_body second_fallback)
 (RegionEnd YieldExit(first_results++second_results))).
Theorem scoped_pair_readonly:forall condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback,
 readonly_regionb first_body=true->readonly_regionb second_body=true->
 readonly_regionb(scoped_paired_region condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback)=true.
Proof.
 intros;unfold scoped_paired_region,scoped_region_application,scoped_value_alias;
 cbn[readonly_regionb];rewrite H,H0;reflexivity.
Qed.
Theorem scoped_pair_actual_execution:forall fuel bound iw cfg context condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback
 first_parent first_local second_parent second_local candidate_parent middle after memory
 first_values first_output second_values second_output,
 check_execution_context iw context=Returned tt->
 environments_agree_below bound first_parent candidate_parent->environments_agree_below bound second_parent candidate_parent->
 identities_below bound first_arguments->identities_below bound second_arguments->
 bounded_structured_regionb bound first_body=true->bounded_structured_regionb bound second_body=true->
 bind_runtime_values first_parent first_arguments first_values=Returned first_local->
 bind_runtime_values second_parent second_arguments second_values=Returned second_local->
 lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1)->
 lookup_bindings candidate_parent first_operands=Returned first_values->
 lookup_bindings candidate_parent second_operands=Returned second_values->
 runtime_arguments_check iw first_input_types first_values=true->runtime_arguments_check iw second_input_types second_values=true->
 eval_region_in_context fuel iw cfg context YieldExit first_types first_body first_local memory=Returned(first_output,memory)->
 eval_region_in_context fuel iw cfg context YieldExit second_types second_body second_local memory=Returned(second_output,memory)->
 Forall(fun id=>(bound<=id)%nat)first_results->
 bind_runtime_values candidate_parent first_results first_output=Returned middle->
 bind_runtime_values middle second_results second_output=Returned after->
 eval_region_in_context(S(S(S fuel)))iw cfg context YieldExit(first_types++second_types)
 (scoped_paired_region condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback)
 candidate_parent memory=Returned(first_output++second_output,memory).
Proof.
 intros fuel bound iw cfg context condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback
 first_parent first_local second_parent second_local candidate_parent middle after memory first_values first_output second_values second_output
 Context FirstAgree SecondAgree FirstIds SecondIds FirstBody SecondBody FirstBind SecondBind Condition FirstLookup SecondLookup
 FirstTypes SecondTypes FirstRun SecondRun FirstFresh FirstResults SecondResults.
 pose proof(region_complete_more_fuel fuel(S fuel)iw cfg context YieldExit first_types first_body first_local memory first_output memory ltac:(lia)FirstRun)as Promoted.
 pose proof(scoped_original_instruction_application(S fuel)bound iw cfg context condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 first_parent first_local candidate_parent memory first_values first_output memory middle
 Context FirstAgree FirstIds FirstBody FirstBind Condition FirstLookup FirstTypes Promoted FirstResults)as First.
 assert(Frame:existing_bindings_preserved candidate_parent middle)by(eapply bind_runtime_values_preserves_existing;exact FirstResults).
 assert(MiddleAgree:environments_agree_below bound second_parent middle).
 { eapply environments_agree_below_trans;[exact SecondAgree|].
   eapply scoped_application_outer_frame;[exact FirstFresh|exact First]. }
 assert(MiddleCondition:lookup_scalar middle condition=Returned(Bits(Integer W1)1)).
 { unfold lookup_scalar in Condition|-*;destruct(candidate_parent condition)as[[scalar|floating|view|vector]|]eqn:Known;try discriminate.
   rewrite(Frame _ _ Known);exact Condition. }
 assert(MiddleLookup:lookup_bindings middle second_operands=Returned second_values)by(eapply runtime_lookup_existing_frame;[exact Frame|exact SecondLookup]).
 pose proof(scoped_original_instruction_application fuel bound iw cfg context condition
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback
 second_parent second_local middle memory second_values second_output memory after
 Context MiddleAgree SecondIds SecondBody SecondBind MiddleCondition MiddleLookup SecondTypes SecondRun SecondResults)as Second.
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ FirstRun)as FirstOutputTypes.
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ SecondRun)as SecondOutputTypes.
 assert(Outputs:lookup_bindings after(first_results++second_results)=Returned(first_output++second_output)).
 { eapply runtime_lookup_append.
   - eapply runtime_lookup_existing_frame;[eapply bind_runtime_values_preserves_existing;exact SecondResults|].
     eapply successful_runtime_results_readback;exact FirstResults.
   - eapply successful_runtime_results_readback;exact SecondResults. }
 unfold scoped_paired_region.
 change(bind_execution(check_execution_context iw context)(fun _=>bind_execution
 (eval_instruction_in_context iw cfg context(S(S fuel))(eval_region_in_context(S(S fuel))iw cfg context)
 (scoped_region_application condition first_arguments first_input_types first_operands first_results first_types first_body first_fallback)candidate_parent memory)
 (fun '(local,state)=>eval_region_in_context(S(S fuel))iw cfg context YieldExit(first_types++second_types)
 (RegionDo(scoped_region_application condition second_arguments second_input_types second_operands second_results second_types second_body second_fallback)
 (RegionEnd YieldExit(first_results++second_results)))local state))=Returned(first_output++second_output,memory)).
 rewrite Context;cbn[bind_execution];rewrite First;cbn[bind_execution].
 change(bind_execution(check_execution_context iw context)(fun _=>bind_execution
 (eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
 (scoped_region_application condition second_arguments second_input_types second_operands second_results second_types second_body second_fallback)middle memory)
 (fun '(local,state)=>eval_region_in_context(S fuel)iw cfg context YieldExit(first_types++second_types)
 (RegionEnd YieldExit(first_results++second_results))local state))=Returned(first_output++second_output,memory)).
 rewrite Context;cbn[bind_execution];rewrite Second;cbn[bind_execution].
 eapply scoped_yield_known_bindings;[exact Context|exact Outputs|eapply runtime_types_append;[exact FirstOutputTypes|exact SecondOutputTypes]].
Qed.
