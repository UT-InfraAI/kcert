(** Instantiate the shared product-loop theorem with source-derived captures. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram base.BoundedEnvironment execution.StructuredBodyCorrespondence readonly.ReadonlyRegion execution.ScopedReadonlyLoopFusion execution.CheckedScopedPairedRegion execution.ScopedPairedRegion readonly.ReadonlyControlGuard execution.ScopedRegionChecks execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import fusion.FusedExportLookup fusion.FusedStaticLoop.
Import ListNotations.
Lemma fusion_checked_member_operand_bounds:forall bound member,
 fusion_member_checkb bound member=true->identities_below bound(fusion_member_controls member++fusion_member_initial member).
Proof.
 intros bound member Check;unfold fusion_member_checkb in Check;repeat rewrite Bool.andb_true_iff in Check.
 destruct Check as[[[[[[[Outer Inner]Read]Args]Initial]Results]Void]Bound].
 unfold fusion_member_loop in Bound;cbn[bounded_structured_regionb]in Bound;
 repeat rewrite Bool.andb_true_iff in Bound;destruct Bound as[[Ids Body]Suffix].
 apply bounded_identitiesb_sound in Ids;apply Forall_forall;intros id Member.
 apply Forall_forall with(x:=id)in Ids;[exact Ids|].
 unfold fusion_member_controls in Member;cbn[app]in Member|-*.
 cbn in *;repeat rewrite in_app_iff;tauto.
Qed.
Lemma fusion_control_bounds:forall bound member,
 identities_below bound(fusion_member_controls member++fusion_member_initial member)->
 (fusion_member_lower member<bound/\fusion_member_upper member<bound/\fusion_member_step member<bound)%nat/\
 identities_below bound(fusion_member_initial member).
Proof. intros bound member Bounds;cbn[fusion_member_controls app]in Bounds;inversion Bounds;subst;
 match goal with H:Forall _ (_::_)|-_=>inversion H;subst end;
 match goal with H:Forall _ (_::_)|-_=>inversion H;subst end;auto. Qed.
Lemma fusion_outer_results_length:forall bound phase,
 length(fusion_ids_first_results(fusion_phase_ids bound phase)++fusion_ids_second_results(fusion_phase_ids bound phase))=
 length(fusion_member_types(fusion_phase_first phase)++fusion_member_types(fusion_phase_second phase)).
Proof. intros;unfold fusion_phase_ids,allocate_fusion_program_ids;cbn[fusion_ids_first_results fusion_ids_second_results];
 rewrite !length_app,!length_seq;reflexivity. Qed.
Lemma fusion_outer_results_unique:forall bound phase,
 NoDup(fusion_ids_first_results(fusion_phase_ids bound phase)++fusion_ids_second_results(fusion_phase_ids bound phase)).
Proof. intros;unfold fusion_phase_ids,allocate_fusion_program_ids;cbn[fusion_ids_first_results fusion_ids_second_results];
 rewrite<-seq_app;apply seq_NoDup. Qed.

Theorem generated_joint_from_source_loops:forall fuel bound phase iw cfg context parent candidate first_local second_local
 first_static second_static memory first_after second_after,
 let ids:=fusion_phase_ids bound phase in
 fusion_phase_program_checkb bound phase=true->
 fusion_member_checkb bound(fusion_phase_first phase)=true->fusion_member_checkb bound(fusion_phase_second phase)=true->
 check_execution_context iw context=Returned tt->environments_agree_below bound parent candidate->
 lookup_scalar candidate(fusion_ids_truth ids)=Returned(Bits(Integer W1)1%Z)->
 bind_runtime_values parent(fusion_member_capture_ids(fusion_phase_first phase))first_static=Returned first_local->
 bind_runtime_values parent(fusion_member_capture_ids(fusion_phase_second phase))second_static=Returned second_local->
 runtime_arguments_check iw(fusion_member_capture_types(fusion_phase_first phase))first_static=true->
 runtime_arguments_check iw(fusion_member_capture_types(fusion_phase_second phase))second_static=true->
 lookup_bindings candidate(fusion_ids_first_exports ids)=Returned first_static->
 lookup_bindings candidate(fusion_ids_second_exports ids)=Returned second_static->
 Forall(equal_control_bindings candidate)(fusion_phase_control_pairs bound phase)->
 (forall id,In id(fusion_ids_induction ids::fusion_ids_first_arguments ids++fusion_ids_second_arguments ids)->candidate id=None)->
 (forall id,In id(fusion_ids_first_yields ids++fusion_ids_second_yields ids)->candidate id=None)->
 (forall id,In id(fusion_ids_first_results ids++fusion_ids_second_results ids)->candidate id=None)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (fusion_member_loop(fusion_phase_first phase))first_local memory=Returned(first_after,memory)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (fusion_member_loop(fusion_phase_second phase))second_local memory=Returned(second_after,memory)->
 exists first_output second_output after,
 bind_runtime_values first_local(fusion_member_results(fusion_phase_first phase))first_output=Returned first_after/\
 bind_runtime_values second_local(fusion_member_results(fusion_phase_second phase))second_output=Returned second_after/\
 bind_runtime_values candidate(fusion_ids_first_results ids++fusion_ids_second_results ids)(first_output++second_output)=Returned after/\
 runtime_arguments_check iw(fusion_member_types(fusion_phase_first phase))first_output=true/\
 runtime_arguments_check iw(fusion_member_types(fusion_phase_second phase))second_output=true/\
 eval_instruction_in_context iw cfg context(S(S(S fuel)))(eval_region_in_context(S(S(S fuel)))iw cfg context)
 (fusion_joint_instruction bound phase)candidate memory=Returned(after,memory).
Proof.
 intros fuel bound phase iw cfg context parent candidate first_local second_local first_static second_static memory first_after second_after ids
 Checked FirstCheck SecondCheck Context Agree Truth FirstBind SecondBind FirstTyped SecondTyped FirstLookup SecondLookup Common
 JointFresh YieldFresh OuterFresh First Second.
 unfold fusion_phase_program_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked;
 destruct Checked as[[[[FirstPure SecondPure]Joint]FirstPub]SecondPub].
 destruct(scoped_joint_loop_checks_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Joint)
 as[Pair[FirstArity[SecondArity[JointUnique[JointAbove ResultsSeparate]]]]].
 destruct(fusion_control_bounds _ _(fusion_checked_member_operand_bounds _ _ FirstCheck))as[[FirstLower[FirstUpper FirstStep]]FirstInitial].
 destruct(fusion_control_bounds _ _(fusion_checked_member_operand_bounds _ _ SecondCheck))as[[SecondLower[SecondUpper SecondStep]]SecondInitial].
 assert(FirstLength:length(fusion_member_capture_ids(fusion_phase_first phase))=length(fusion_ids_first_exports ids)).
 { unfold ids,fusion_phase_ids,allocate_fusion_program_ids,fusion_member_capture_ids;cbn[fusion_ids_first_exports];rewrite length_map,length_seq;reflexivity. }
 assert(SecondLength:length(fusion_member_capture_ids(fusion_phase_second phase))=length(fusion_ids_second_exports ids)).
 { unfold ids,fusion_phase_ids,allocate_fusion_program_ids,fusion_member_capture_ids;cbn[fusion_ids_second_exports];rewrite length_map,length_seq;reflexivity. }
 destruct(completed_source_for_static_captures _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context FirstBind First)
 as[lower[upper[step[left[left_output[Lower[Upper[Step[Initial[FirstRun FirstResults]]]]]]]]]].
 destruct(completed_source_for_static_captures _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context SecondBind Second)
 as[other_lower[other_upper[other_step[right[right_output[OtherLower[OtherUpper[OtherStep[OtherInitial[SecondRun SecondResults]]]]]]]]]].
 assert(Control:lookup_scalars candidate
 (fusion_exported_ids(fusion_phase_first phase)(fusion_ids_first_exports ids)(fusion_member_controls(fusion_phase_first phase)))=
 lookup_scalars candidate
 (fusion_exported_ids(fusion_phase_second phase)(fusion_ids_second_exports ids)(fusion_member_controls(fusion_phase_second phase)))).
 { apply equal_control_bindings_lookup_scalars;[unfold fusion_exported_ids,fusion_member_controls;rewrite !length_map;reflexivity|exact Common]. }
 assert(LowerValue:other_lower=lower/\other_upper=upper/\other_step=step).
 { unfold fusion_exported_ids,fusion_member_controls in Control;cbn[map lookup_scalars]in Control.
   unfold lookup_scalar in Lower,Upper,Step,OtherLower,OtherUpper,OtherStep.
   (* Scalar lookup equalities avoid any assumption about unused capture values. *)
   assert(L1:=fusion_export_lookup_below _ _ _ _ _ _ _ FirstLength FirstBind FirstLookup Agree _ FirstLower).
   assert(U1:=fusion_export_lookup_below _ _ _ _ _ _ _ FirstLength FirstBind FirstLookup Agree _ FirstUpper).
   assert(S1:=fusion_export_lookup_below _ _ _ _ _ _ _ FirstLength FirstBind FirstLookup Agree _ FirstStep).
   assert(L2:=fusion_export_lookup_below _ _ _ _ _ _ _ SecondLength SecondBind SecondLookup Agree _ SecondLower).
   assert(U2:=fusion_export_lookup_below _ _ _ _ _ _ _ SecondLength SecondBind SecondLookup Agree _ SecondUpper).
   assert(S2:=fusion_export_lookup_below _ _ _ _ _ _ _ SecondLength SecondBind SecondLookup Agree _ SecondStep).
   destruct(first_local(fusion_member_lower(fusion_phase_first phase)))as[a|]eqn:FL;[|discriminate];destruct a;try discriminate.
   destruct(first_local(fusion_member_upper(fusion_phase_first phase)))as[a|]eqn:FU;[|discriminate];destruct a;try discriminate.
   destruct(first_local(fusion_member_step(fusion_phase_first phase)))as[a|]eqn:FS;[|discriminate];destruct a;try discriminate.
   destruct(second_local(fusion_member_lower(fusion_phase_second phase)))as[a|]eqn:SL;[|discriminate];destruct a;try discriminate.
   destruct(second_local(fusion_member_upper(fusion_phase_second phase)))as[a|]eqn:SU;[|discriminate];destruct a;try discriminate.
   destruct(second_local(fusion_member_step(fusion_phase_second phase)))as[a|]eqn:SS;[|discriminate];destruct a;try discriminate.
   injection Lower as <-;injection Upper as <-;injection Step as <-;injection OtherLower as <-;injection OtherUpper as <-;injection OtherStep as <-.
   rewrite<-L1,<-U1,<-S1,<-L2,<-U2,<-S2 in Control;cbn[bind_execution]in Control.
   injection Control;auto. }
 destruct LowerValue as[<- [<- <-]].
 assert(TargetLower:lookup_scalar candidate(fusion_exported_id(fusion_member_capture_ids(fusion_phase_first phase))
 (fusion_ids_first_exports ids)(fusion_member_lower(fusion_phase_first phase)))=Returned other_lower).
 { rewrite(fusion_remapped_scalar _ _ _ _ _ _ _ _ FirstLength FirstBind FirstLookup Agree FirstLower);exact Lower. }
 assert(TargetUpper:lookup_scalar candidate(fusion_exported_id(fusion_member_capture_ids(fusion_phase_first phase))
 (fusion_ids_first_exports ids)(fusion_member_upper(fusion_phase_first phase)))=Returned other_upper).
 { rewrite(fusion_remapped_scalar _ _ _ _ _ _ _ _ FirstLength FirstBind FirstLookup Agree FirstUpper);exact Upper. }
 assert(TargetStep:lookup_scalar candidate(fusion_exported_id(fusion_member_capture_ids(fusion_phase_first phase))
 (fusion_ids_first_exports ids)(fusion_member_step(fusion_phase_first phase)))=Returned other_step).
 { rewrite(fusion_remapped_scalar _ _ _ _ _ _ _ _ FirstLength FirstBind FirstLookup Agree FirstStep);exact Step. }
 assert(TargetInitial:lookup_bindings candidate
 (fusion_exported_ids(fusion_phase_first phase)(fusion_ids_first_exports ids)(fusion_member_initial(fusion_phase_first phase))++
 fusion_exported_ids(fusion_phase_second phase)(fusion_ids_second_exports ids)(fusion_member_initial(fusion_phase_second phase)))=Returned(left++right)).
 { apply runtime_lookup_append.
   - unfold fusion_exported_ids;rewrite(fusion_remapped_bindings _ _ _ _ _ _ _ _ FirstLength FirstBind FirstLookup Agree FirstInitial);exact Initial.
   - unfold fusion_exported_ids;rewrite(fusion_remapped_bindings _ _ _ _ _ _ _ _ SecondLength SecondBind SecondLookup Agree SecondInitial);exact OtherInitial. }
 destruct(checked_scoped_joint_instruction fuel bound iw cfg context(fusion_ids_truth ids)(fusion_ids_induction ids)
 (fusion_loop_source_arguments(fusion_phase_first phase))(fusion_loop_source_arguments(fusion_phase_second phase))
 (fusion_ids_first_exports ids)(fusion_ids_second_exports ids)(fusion_ids_first_arguments ids)(fusion_ids_second_arguments ids)
 (fusion_ids_first_yields ids)(fusion_ids_second_yields ids)
 (fusion_member_capture_types(fusion_phase_first phase))(fusion_member_capture_types(fusion_phase_second phase))
 (fusion_member_types(fusion_phase_first phase))(fusion_member_types(fusion_phase_second phase))
 (fusion_member_body(fusion_phase_first phase))(fusion_member_body(fusion_phase_second phase))
 (fusion_ids_first_arguments ids)(fusion_ids_second_arguments ids)parent parent candidate first_static second_static
 Pair Context Agree Agree FirstArity SecondArity JointUnique JointAbove JointFresh YieldFresh ResultsSeparate Truth
 FirstLookup SecondLookup FirstTyped SecondTyped _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 TargetLower TargetUpper TargetStep TargetInitial(fusion_outer_results_length _ _)(fusion_outer_results_unique _ _)OuterFresh FirstRun SecondRun)
 as[after[Bind Execute]].
 exists left_output,right_output,after;repeat split;try assumption.
 - eapply eval_runtime_for_result_typed;exact FirstRun.
 - eapply eval_runtime_for_result_typed;exact SecondRun.
Qed.
