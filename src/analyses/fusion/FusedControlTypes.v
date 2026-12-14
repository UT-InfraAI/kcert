(** Completed source loops supply canonical controls for generated guards. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram execution.ScopedReadonlyLoopFusion base.BoundedEnvironment readonly.ReadonlyGuardTotality.
From Kcert.Analyses Require Import fusion.FusedExportLookup fusion.FusedStaticLoop.
Import ListNotations.
Definition fusion_canonical_control iw(environment:runtime_environment)id:=exists raw,
 environment id=Some(ScalarBinding(Bits Index raw))/\value_well_formed iw(Bits Index raw).
Theorem fusion_runtime_for_control_check:forall fuel iw types body lower upper step values memory out final,
 eval_runtime_for fuel iw types body lower upper step values memory=Returned(out,final)->
 scalar_arguments_check iw[Index;Index;Index][lower;upper;step]=true.
Proof. intros;unfold eval_runtime_for,eval_typed_for in H;
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]&&runtime_arguments_check iw types values)eqn:Inputs;
 [apply Bool.andb_true_iff in Inputs;tauto|discriminate]. Qed.
Definition fusion_scalar_concrete value:=match value with Bits _ _=>True|Poison _=>False end.
Theorem fusion_runtime_for_concrete:forall fuel iw types body lower upper step values memory out final,
 eval_runtime_for fuel iw types body lower upper step values memory=Returned(out,final)->
 fusion_scalar_concrete lower/\fusion_scalar_concrete upper/\fusion_scalar_concrete step.
Proof. intros;unfold eval_runtime_for,eval_typed_for in H;
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]&&runtime_arguments_check iw types values);[|discriminate];
 destruct lower,upper,step;try discriminate;cbn[fusion_scalar_concrete];auto. Qed.
Lemma fusion_canonical_from_lookup:forall iw environment id value,
 lookup_scalar environment id=Returned value->value_type value=Index->value_well_formed iw value->fusion_scalar_concrete value->
 fusion_canonical_control iw environment id.
Proof. intros iw environment id value Lookup TypeOf Valid Concrete;destruct value;[|contradiction];cbn[value_type]in TypeOf;subst;
 unfold lookup_scalar in Lookup;destruct(environment id)as[binding|]eqn:Binding;[|discriminate];destruct binding;try discriminate;
 injection Lookup as Equal;subst;unfold fusion_canonical_control;eexists;split;[exact Binding|exact Valid]. Qed.
Theorem fusion_source_loop_controls:forall fuel iw cfg context member parent memory after final,
 check_execution_context iw context=Returned tt->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (fusion_member_loop member)parent memory=Returned(after,final)->
 Forall(fusion_canonical_control iw parent)(fusion_member_controls member).
Proof.
 intros fuel iw cfg context member parent memory after final Context Run.
 destruct(completed_source_for_static_captures fuel iw cfg context parent[][]parent
 (fusion_member_lower member)(fusion_member_upper member)(fusion_member_step member)(fusion_member_induction member)
 (fusion_member_arguments member)(fusion_member_initial member)(fusion_member_results member)(fusion_member_types member)
 (fusion_member_body member)memory after final Context eq_refl Run)
 as[lower[upper[step[values[out[Lower[Upper[Step[Initial[Loop Results]]]]]]]]]].
 pose proof(fusion_runtime_for_control_check _ _ _ _ _ _ _ _ _ _ _ Loop)as Controls.
 destruct(fusion_runtime_for_concrete _ _ _ _ _ _ _ _ _ _ _ Loop)as[LowerBits[UpperBits StepBits]].
 apply scalar_arguments_check_sound in Controls;inversion Controls as[|a lower' tail rest LowerTyped More];subst.
 inversion More as[|a upper' tail rest UpperTyped Last];subst;inversion Last as[|a step' tail rest StepTyped End];subst.
 destruct LowerTyped as[LowerType LowerValid],UpperTyped as[UpperType UpperValid],StepTyped as[StepType StepValid].
 unfold fusion_member_controls;constructor;[eapply fusion_canonical_from_lookup;eassumption|];constructor;
 [eapply fusion_canonical_from_lookup;eassumption|];constructor;[eapply fusion_canonical_from_lookup;eassumption|constructor].
Qed.
Theorem fusion_exported_canonical_controls:forall bound member exported values parent local target iw,
 length(fusion_member_capture_ids member)=length exported->
 bind_runtime_values parent(fusion_member_capture_ids member)values=Returned local->
 lookup_bindings target exported=Returned values->environments_agree_below bound parent target->
 identities_below bound(fusion_member_controls member)->
 Forall(fusion_canonical_control iw local)(fusion_member_controls member)->
 Forall(fusion_canonical_control iw target)(fusion_exported_ids member exported(fusion_member_controls member)).
Proof.
 intros bound member exported values parent local target iw Length Bind Lookup Agree Bounds Controls.
 unfold fusion_exported_ids;apply Forall_forall;intros id Member;apply in_map_iff in Member as[old[<- Inside]].
 apply Forall_forall with(x:=old)in Bounds;[|exact Inside].
 apply Forall_forall with(x:=old)in Controls;[|exact Inside].
 destruct Controls as[raw[Binding Valid]];exists raw;split;[|exact Valid].
 rewrite<-(fusion_export_lookup_below _ _ _ _ _ _ _ Length Bind Lookup Agree _ Bounds);exact Binding.
Qed.
Theorem fusion_guard_values_from_controls:forall first second iw environment,
 length first=length second->Forall(fusion_canonical_control iw environment)first->Forall(fusion_canonical_control iw environment)second->
 ReadonlyGuardTotality.guard_control_values iw environment(combine first second).
Proof.
 induction first as[|head tail IH];intros[|other rest]iw environment Length First Second;cbn[length]in Length;try discriminate.
 - intros pair Member;contradiction.
 - inversion First as[|h t Head Tail];subst;inversion Second as[|h t Other Rest];subst.
   intros pair[<-|Member].
   + destruct Head as[a[A Av]],Other as[b[B Bv]];exists a,b;cbn;auto.
   + exact(IH rest iw environment ltac:(lia) Tail Rest pair Member).
Qed.
