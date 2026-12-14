(** Actual scoped SCF bodies implement the product of readonly carried loops.
    Both original arithmetic orders and their typed results are retained. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence execution.IterationFootprints readonly.ReadonlyRegion readonly.ReadonlyPairedCarriedLoops execution.ScopedPairedRegion execution.CheckedScopedPairedRegion execution.ScopedRegionApplication execution.ScopedRegionChecks execution.RuntimeResultReadFrames execution.StructuredBindingFrame rewrite.ScalarReplayFacts execution.StructuredFuelMonotonicity tiling.TiledRuntimeCallbacks execution.TerminalValueLoopExecution.
Import ListNotations.
Open Scope Z_scope.

Lemma lookup_bindings_append_equation:forall ids tail environment,
 lookup_bindings environment(ids++tail)=bind_execution(lookup_bindings environment ids)
 (fun values=>bind_execution(lookup_bindings environment tail)(fun rest=>Returned(values++rest))).
Proof.
 induction ids as[|id ids IH];intros tail environment;cbn[lookup_bindings app];[destruct(lookup_bindings environment tail);reflexivity|].
 destruct(environment id)as[value|]eqn:Known;[|reflexivity].
 rewrite IH;destruct(lookup_bindings environment ids)as[values|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct(lookup_bindings environment tail)as[rest|reason| |reason|reason];reflexivity.
Qed.
Lemma lookup_bindings_partition:forall ids tail environment values rest,
 length ids=length values->lookup_bindings environment(ids++tail)=Returned(values++rest)->
 lookup_bindings environment ids=Returned values/\lookup_bindings environment tail=Returned rest.
Proof.
 intros ids tail environment values rest Length Lookup;rewrite lookup_bindings_append_equation in Lookup.
 destruct(lookup_bindings environment ids)as[first|reason| |reason|reason]eqn:First;cbn[bind_execution]in Lookup;try discriminate.
 destruct(lookup_bindings environment tail)as[second|reason| |reason|reason]eqn:Second;cbn[bind_execution]in Lookup;try discriminate.
 injection Lookup as Equal.
 pose proof(lookup_bindings_length _ _ _ First)as FirstLength.
 pose proof(paired_carried_split first second)as[Left Right].
 pose proof(paired_carried_split values rest)as[ExpectedLeft ExpectedRight].
 assert(FirstValue:first=values).
 { apply(f_equal(firstn(length ids)))in Equal;rewrite FirstLength in Left;rewrite <-Length in ExpectedLeft;
   rewrite Left,ExpectedLeft in Equal;exact Equal. }
 subst first;apply app_inv_head in Equal;subst second;auto.
Qed.
Lemma bind_joint_loop_values_readback:forall environment induction first_ids second_ids iv first second after,
 length first_ids=length first->
 bind_runtime_values environment(induction::first_ids++second_ids)(ScalarBinding iv::first++second)=Returned after->
 lookup_scalar after induction=Returned iv/\lookup_bindings after first_ids=Returned first/\lookup_bindings after second_ids=Returned second.
Proof.
 intros environment induction first_ids second_ids iv first second after Length Bind.
 pose proof(successful_runtime_results_readback _ _ _ _ Bind)as Lookup.
 cbn[lookup_bindings]in Lookup.
 destruct(after induction)as[value|]eqn:Induction;[|discriminate].
 destruct(lookup_bindings after(first_ids++second_ids))as[values|reason| |reason|reason]eqn:Rest;
 cbn[bind_execution]in Lookup;try discriminate.
 injection Lookup as Equal Values;subst value values.
 split;[unfold lookup_scalar;rewrite Induction;reflexivity|].
 eapply lookup_bindings_partition;[exact Length|exact Rest].
Qed.
Lemma runtime_index_arguments:forall iw iv types values,
 runtime_arguments_check iw types values=true->
 runtime_arguments_check iw(ScalarType Index::types)(ScalarBinding(make_bits iw Index iv)::values)=true.
Proof.
 intros iw iv types values Types;cbn[runtime_arguments_check runtime_binding_check].
 rewrite make_bits_type,(proj2(scalar_type_eqb_spec Index Index)eq_refl),
 (proj2(value_wfb_spec iw(make_bits iw Index iv))(make_bits_well_formed _ _ _)),Types;reflexivity.
Qed.

Theorem typed_for_checked_body_transport:forall A source_fuel target_fuel iw check(first second:typed_loop_body A),
 (source_fuel<=target_fuel)%nat->
 (forall iv values memory out final,check values=true->first iv values memory=Returned(out,final)->
 second iv values memory=Returned(out,final))->
 forall iv upper step values memory out final,check values=true->
 run_typed_for source_fuel iw check first iv upper step values memory=Returned(out,final)->
 run_typed_for target_fuel iw check second iv upper step values memory=Returned(out,final).
Proof.
 intros A source_fuel;induction source_fuel as[|source_fuel IH];intros target_fuel iw check first second Fuel Body iv upper step values memory out final Types Run.
 - cbn[run_typed_for]in Run;destruct(iv<?upper)eqn:Active;[discriminate|].
   destruct target_fuel;cbn[run_typed_for];rewrite Active;exact Run.
 - destruct target_fuel as[|target_fuel];[lia|].
   cbn[run_typed_for]in Run|-*;destruct(iv<?upper);[|exact Run].
   destruct(signed_index_rangeb iw(iv+step));[|discriminate].
   destruct(check_typed_region_result check(first iv values memory))as[[next state]|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Run;try discriminate.
   destruct(checked_carried_result _ _ _ _ Step)as[Actual NextTypes].
   rewrite(Body _ _ _ _ _ Types Actual);cbn[check_typed_region_result bind_execution];rewrite NextTypes;cbn[bind_execution].
   eapply IH;[lia|exact Body|exact NextTypes|exact Run].
Qed.

Theorem typed_for_evaluation_checked_transport:forall A source_fuel target_fuel iw check(first second:typed_loop_body A),
 (source_fuel<=target_fuel)%nat->
 (forall iv values memory out final,check values=true->first iv values memory=Returned(out,final)->
 second iv values memory=Returned(out,final))->
 forall lower upper step values memory out final,
 eval_typed_for source_fuel iw check first lower upper step values memory=Returned(out,final)->
 eval_typed_for target_fuel iw check second lower upper step values memory=Returned(out,final).
Proof.
 intros A source_fuel target_fuel iw check first second Fuel Body lower upper step values memory out final Run.
 unfold eval_typed_for in Run|-*.
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]&&check values)eqn:Inputs;[|discriminate].
 apply Bool.andb_true_iff in Inputs as[Controls Types].
 destruct lower,upper,step;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
 eapply typed_for_checked_body_transport;[exact Fuel|exact Body|exact Types|exact Run].
Qed.
Lemma completed_for_initial_types:forall fuel iw types body lower upper step values memory out final,
 eval_runtime_for fuel iw types body lower upper step values memory=Returned(out,final)->
 runtime_arguments_check iw types values=true.
Proof.
 intros fuel iw types body lower upper step values memory out final Run.
 unfold eval_runtime_for,eval_typed_for in Run.
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]&&runtime_arguments_check iw types values)eqn:Inputs;
 [apply Bool.andb_true_iff in Inputs;tauto|discriminate].
Qed.

Definition static_scoped_loop_body fuel iw cfg context parent arguments static_values result_types body:runtime_loop_body:=
 fun iv carried memory=>bind_execution
 (bind_runtime_values parent arguments(static_values++ScalarBinding(make_bits iw Index iv)::carried))
 (fun local=>eval_region_in_context fuel iw cfg context YieldExit result_types body local memory).
Lemma static_scoped_loop_readonly:forall fuel iw cfg context parent arguments static_values types body,
 readonly_regionb body=true->readonly_carried_body(static_scoped_loop_body fuel iw cfg context parent arguments static_values types body).
Proof.
 intros fuel iw cfg context parent arguments static_values types body Readonly iv carried memory values final Run.
 unfold static_scoped_loop_body in Run.
 destruct(bind_runtime_values parent arguments(static_values++ScalarBinding(make_bits iw Index iv)::carried))
 as[local|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
 eapply readonly_region_memory;[exact Readonly|exact Run].
Qed.

Section Product.
Variables (fuel bound:nat)(iw:index_width)(cfg:byte_memory_config)(context:thread_execution_context)(condition joint_induction:nat).
Variables(first_arguments second_arguments first_static_operands second_static_operands first_joint_arguments second_joint_arguments first_results second_results:list nat).
Variables(first_static_types second_static_types first_types second_types:list runtime_type).
Variables(first_body second_body:structured_region)(first_fallback second_fallback:list nat).
Variables(first_parent second_parent candidate_parent:runtime_environment)(first_static_values second_static_values:list runtime_binding).
Let first_input_types:=first_static_types++ScalarType Index::first_types.
Let second_input_types:=second_static_types++ScalarType Index::second_types.
Let first_operands:=first_static_operands++joint_induction::first_joint_arguments.
Let second_operands:=second_static_operands++joint_induction::second_joint_arguments.
Let joint_ids:=joint_induction::first_joint_arguments++second_joint_arguments.
Let result_ids:=first_results++second_results.
Let first_source:=static_scoped_loop_body fuel iw cfg context first_parent first_arguments first_static_values first_types first_body.
Let second_source:=static_scoped_loop_body fuel iw cfg context second_parent second_arguments second_static_values second_types second_body.
Let joint_region:=scoped_paired_region condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback.
Definition scoped_joint_carried_body:runtime_loop_body:=fun iv carried memory=>
 bind_execution(bind_runtime_values candidate_parent joint_ids(ScalarBinding(make_bits iw Index iv)::carried))
 (fun local=>eval_region_in_context(S(S(S fuel)))iw cfg context YieldExit(first_types++second_types)joint_region local memory).

Definition scoped_joint_loop_checksb:=
 scoped_pair_checksb bound condition first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body&&
 Nat.eqb(length first_joint_arguments)(length first_types)&&
 Nat.eqb(length second_joint_arguments)(length second_types)&&
 replay_id_uniqueb joint_ids&&forallb(fun id=>Nat.leb bound id)joint_ids&&
 result_ids_disjointb result_ids joint_ids.
Record checked_scoped_joint_loop:={scoped_joint_loop_checked:scoped_joint_loop_checksb=true}.
Definition certify_scoped_joint_loop:option checked_scoped_joint_loop.
Proof.
 destruct scoped_joint_loop_checksb eqn:Check;[exact(Some{|scoped_joint_loop_checked:=Check|})|exact None].
Defined.
Theorem scoped_joint_loop_checks_sound:scoped_joint_loop_checksb=true->
 scoped_pair_checksb bound condition first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body=true/\
 length first_joint_arguments=length first_types/\length second_joint_arguments=length second_types/\
 NoDup joint_ids/\Forall(fun id=>(bound<=id)%nat)joint_ids/\result_ids_disjointb result_ids joint_ids=true.
Proof.
 intros Checked;unfold scoped_joint_loop_checksb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[Pair First]Second]Unique]Above]Separate].
 split;[exact Pair|];split;[apply Nat.eqb_eq;exact First|];split;[apply Nat.eqb_eq;exact Second|].
 split;[apply replay_id_uniqueb_spec;exact Unique|];split;[|exact Separate].
 apply Forall_forall;intros id Member;apply forallb_forall with(x:=id)in Above;[apply Nat.leb_le;exact Above|exact Member].
Qed.

Hypothesis Checked:scoped_pair_checksb bound condition
 first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body=true.
Hypothesis Context:check_execution_context iw context=Returned tt.
Hypothesis FirstAgree:environments_agree_below bound first_parent candidate_parent.
Hypothesis SecondAgree:environments_agree_below bound second_parent candidate_parent.
Hypothesis FirstArity:length first_joint_arguments=length first_types.
Hypothesis SecondArity:length second_joint_arguments=length second_types.
Hypothesis JointUnique:NoDup joint_ids.
Hypothesis JointAbove:Forall(fun id=>(bound<=id)%nat)joint_ids.
Hypothesis JointFresh:forall id,In id joint_ids->candidate_parent id=None.
Hypothesis ResultsFresh:forall id,In id result_ids->candidate_parent id=None.
Hypothesis ResultsSeparate:result_ids_disjointb result_ids joint_ids=true.
Hypothesis Condition:lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1).
Hypothesis FirstLookup:lookup_bindings candidate_parent first_static_operands=Returned first_static_values.
Hypothesis SecondLookup:lookup_bindings candidate_parent second_static_operands=Returned second_static_values.
Hypothesis FirstStaticTypes:runtime_arguments_check iw first_static_types first_static_values=true.
Hypothesis SecondStaticTypes:runtime_arguments_check iw second_static_types second_static_values=true.

Lemma checked_product_body_readonly:
 readonly_carried_body first_source/\readonly_carried_body second_source.
Proof.
 unfold scoped_pair_checksb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[First Second]Disjoint].
 unfold scoped_application_checksb in First,Second;repeat rewrite Bool.andb_true_iff in First,Second.
 split;apply static_scoped_loop_readonly;tauto.
Qed.

Theorem checked_scoped_joint_carried_step:forall iv carried memory values final,
 runtime_arguments_check iw(first_types++second_types)carried=true->
 paired_carried_body(length first_types)(runtime_arguments_check iw first_types)(runtime_arguments_check iw second_types)
 first_source second_source iv carried memory=Returned(values,final)->
 scoped_joint_carried_body iv carried memory=Returned(values,final).
Proof.
 intros iv carried memory values final Types Pair.
 set(left:=firstn(length first_types)carried).
 set(right:=skipn(length first_types)carried).
 assert(Carries:carried=left++right)by(unfold left,right;symmetry;apply firstn_skipn).
 rewrite runtime_paired_carried_check in Types;unfold paired_carried_check in Types.
 apply Bool.andb_true_iff in Types as[LeftTypes RightTypes];fold left in LeftTypes;fold right in RightTypes.
 unfold paired_carried_body in Pair;fold left right in Pair.
 destruct(check_typed_region_result(runtime_arguments_check iw first_types)(first_source iv left memory))
 as[[left_values left_memory]|reason| |reason|reason]eqn:First;cbn[bind_execution]in Pair;try discriminate.
 destruct(check_typed_region_result(runtime_arguments_check iw second_types)(second_source iv right left_memory))
 as[[right_values right_memory]|reason| |reason|reason]eqn:Second;cbn[bind_execution]in Pair;try discriminate.
 destruct(checked_carried_result _ _ _ _ First)as[FirstRun FirstOutTypes].
 destruct(checked_carried_result _ _ _ _ Second)as[SecondRun SecondOutTypes].
 destruct checked_product_body_readonly as[FirstReadonly SecondReadonly].
 pose proof(FirstReadonly _ _ _ _ _ FirstRun)as FirstMemory;subst left_memory.
 pose proof(SecondReadonly _ _ _ _ _ SecondRun)as SecondMemory;subst right_memory.
 injection Pair as Values Memory;subst values final.
 unfold first_source,static_scoped_loop_body in FirstRun.
 destruct(bind_runtime_values first_parent first_arguments(first_static_values++ScalarBinding(make_bits iw Index iv)::left))
 as[first_local|reason| |reason|reason]eqn:FirstBind;cbn[bind_execution]in FirstRun;try discriminate.
 unfold second_source,static_scoped_loop_body in SecondRun.
 destruct(bind_runtime_values second_parent second_arguments(second_static_values++ScalarBinding(make_bits iw Index iv)::right))
 as[second_local|reason| |reason|reason]eqn:SecondBind;cbn[bind_execution]in SecondRun;try discriminate.
 assert(LeftLength:length first_joint_arguments=length left).
 { rewrite FirstArity;exact(runtime_arguments_length _ _ _ LeftTypes). }
 assert(RightLength:length second_joint_arguments=length right).
 { rewrite SecondArity;exact(runtime_arguments_length _ _ _ RightTypes). }
 assert(JointLength:length joint_ids=length(ScalarBinding(make_bits iw Index iv)::carried)).
 { unfold joint_ids;cbn[length];rewrite Carries,!length_app;lia. }
 destruct(runtime_fresh_results_complete joint_ids candidate_parent _ JointUnique JointFresh JointLength)as[local JointBind].
 assert(BindParts:bind_runtime_values candidate_parent joint_ids(ScalarBinding(make_bits iw Index iv)::left++right)=Returned local).
 { rewrite <-Carries;exact JointBind. }
 destruct(bind_joint_loop_values_readback _ _ _ _ _ _ _ _ LeftLength BindParts)as[InductionLookup[LeftLookup RightLookup]].
 assert(Frame:existing_bindings_preserved candidate_parent local)by(eapply bind_runtime_values_preserves_existing;exact JointBind).
 assert(Agreement:environments_agree_below bound candidate_parent local)by(eapply fresh_runtime_values_preserve_below;[exact JointAbove|exact JointBind]).
 assert(LocalCondition:lookup_scalar local condition=Returned(Bits(Integer W1)1)).
 { unfold lookup_scalar in Condition|-*;destruct(candidate_parent condition)as[value|]eqn:Known;[|discriminate].
   rewrite(Frame _ _ Known);exact Condition. }
 assert(LocalFirst:lookup_bindings local first_operands=Returned(first_static_values++ScalarBinding(make_bits iw Index iv)::left)).
 { unfold first_operands;eapply runtime_lookup_append;[eapply runtime_lookup_existing_frame;[exact Frame|exact FirstLookup]|].
   cbn[lookup_bindings];unfold lookup_scalar in InductionLookup;destruct(local joint_induction)as[value|]eqn:Known;[|discriminate].
   destruct value;try discriminate;injection InductionLookup as Same;rewrite Same,LeftLookup;reflexivity. }
 assert(LocalSecond:lookup_bindings local second_operands=Returned(second_static_values++ScalarBinding(make_bits iw Index iv)::right)).
 { unfold second_operands;eapply runtime_lookup_append;[eapply runtime_lookup_existing_frame;[exact Frame|exact SecondLookup]|].
   cbn[lookup_bindings];unfold lookup_scalar in InductionLookup;destruct(local joint_induction)as[value|]eqn:Known;[|discriminate].
   destruct value;try discriminate;injection InductionLookup as Same;rewrite Same,RightLookup;reflexivity. }
 assert(LocalFresh:forall id,In id result_ids->local id=None).
 { intros id Member;rewrite(bind_runtime_values_frame _ _ _ _ _ JointBind
   (result_ids_disjointb_sound _ _ ResultsSeparate id Member));apply ResultsFresh;exact Member. }
 unfold scoped_joint_carried_body;rewrite JointBind;cbn[bind_execution];unfold joint_region.
 eapply checked_scoped_pair_complete;
 [exact Checked|exact Context|eapply environments_agree_below_trans;[exact FirstAgree|exact Agreement]|
 eapply environments_agree_below_trans;[exact SecondAgree|exact Agreement]|exact FirstBind|exact SecondBind|
 exact LocalCondition|exact LocalFirst|exact LocalSecond| | |exact LocalFresh|exact FirstRun|exact SecondRun].
 - unfold first_input_types;eapply runtime_types_append;[exact FirstStaticTypes|apply runtime_index_arguments;exact LeftTypes].
 - unfold second_input_types;eapply runtime_types_append;[exact SecondStaticTypes|apply runtime_index_arguments;exact RightTypes].
Qed.

Theorem checked_scoped_joint_carried_run:forall source_fuel target_fuel iv upper step carried memory values final,
 (source_fuel<=target_fuel)%nat->runtime_arguments_check iw(first_types++second_types)carried=true->
 run_runtime_for source_fuel iw(first_types++second_types)
 (paired_carried_body(length first_types)(runtime_arguments_check iw first_types)(runtime_arguments_check iw second_types)first_source second_source)
 iv upper step carried memory=Returned(values,final)->
 run_runtime_for target_fuel iw(first_types++second_types)scoped_joint_carried_body
 iv upper step carried memory=Returned(values,final).
Proof.
 intros;eapply typed_for_checked_body_transport;[exact H| |exact H0|exact H1].
 intros;eapply checked_scoped_joint_carried_step;eassumption.
Qed.
Theorem checked_scoped_joint_carried_evaluation:forall source_fuel target_fuel lower upper step carried memory values final,
 (source_fuel<=target_fuel)%nat->
 eval_runtime_for source_fuel iw(first_types++second_types)
 (paired_carried_body(length first_types)(runtime_arguments_check iw first_types)(runtime_arguments_check iw second_types)first_source second_source)
 lower upper step carried memory=Returned(values,final)->
 eval_runtime_for target_fuel iw(first_types++second_types)scoped_joint_carried_body
 lower upper step carried memory=Returned(values,final).
Proof.
 intros;eapply typed_for_evaluation_checked_transport;[exact H| |exact H0].
 intros;eapply checked_scoped_joint_carried_step;eassumption.
Qed.

Theorem checked_scoped_joint_instruction:forall lower_id upper_id step_id initial_ids outer_results
 lower upper step left right memory left_output left_final right_output right_final,
 lookup_scalar candidate_parent lower_id=Returned lower->lookup_scalar candidate_parent upper_id=Returned upper->
 lookup_scalar candidate_parent step_id=Returned step->lookup_bindings candidate_parent initial_ids=Returned(left++right)->
 length outer_results=length(first_types++second_types)->NoDup outer_results->
 (forall id,In id outer_results->candidate_parent id=None)->
 eval_runtime_for fuel iw first_types first_source lower upper step left memory=Returned(left_output,left_final)->
 eval_runtime_for fuel iw second_types second_source lower upper step right memory=Returned(right_output,right_final)->
 exists after,bind_runtime_values candidate_parent outer_results(left_output++right_output)=Returned after/\
 eval_instruction_in_context iw cfg context(S(S(S fuel)))(eval_region_in_context(S(S(S fuel)))iw cfg context)
 (ForInstruction lower_id upper_id step_id joint_induction(first_joint_arguments++second_joint_arguments)
 initial_ids outer_results(first_types++second_types)joint_region)candidate_parent memory=Returned(after,memory).
Proof.
 intros lower_id upper_id step_id initial_ids outer_results lower upper step left right memory left_output left_final right_output right_final
 Lower Upper Step Initial Arity Unique Fresh First Second.
 assert(LeftTypes:runtime_arguments_check iw first_types left=true)by(eapply completed_for_initial_types;exact First).
 assert(RightTypes:runtime_arguments_check iw second_types right=true)by(eapply completed_for_initial_types;exact Second).
 destruct checked_product_body_readonly as[FirstReadonly SecondReadonly].
 pose proof(readonly_paired_runtime_evaluations fuel iw first_types second_types first_source second_source
 lower upper step left right memory left_output left_final right_output right_final LeftTypes RightTypes FirstReadonly SecondReadonly First Second)as Pair.
 pose proof(checked_scoped_joint_carried_evaluation fuel(S(S(S fuel)))lower upper step(left++right)memory
 (left_output++right_output)memory ltac:(lia)Pair)as Joint.
 assert(OutputTypes:runtime_arguments_check iw(first_types++second_types)(left_output++right_output)=true).
 { eapply eval_typed_for_result_typed;exact Joint. }
 assert(OutputLength:length outer_results=length(left_output++right_output)).
 { rewrite Arity;exact(runtime_arguments_length _ _ _ OutputTypes). }
 destruct(runtime_fresh_results_complete _ _ _ Unique Fresh OutputLength)as[after Bound].
 exists after;split;[exact Bound|].
 unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Lower,Upper,Step,Initial;cbn[bind_execution].
 assert(Arguments:length(first_joint_arguments++second_joint_arguments)=length(first_types++second_types)).
 { rewrite !length_app,FirstArity,SecondArity;reflexivity. }
 rewrite Arguments,Arity,!Nat.eqb_refl;cbn[bind_execution].
 change(bind_instruction_results candidate_parent outer_results
 (eval_runtime_for(S(S(S fuel)))iw(first_types++second_types)scoped_joint_carried_body
 lower upper step(left++right)memory)=Returned(after,memory)).
 unfold bind_instruction_results;rewrite Joint;cbn[bind_execution];rewrite Bound;reflexivity.
Qed.
End Product.
