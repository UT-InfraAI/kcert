(** Actual axis queries and prefix decomposition for canonical parallel dots. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution prefix.PurePrefixBindings correspondence.OwnedOriginalEntryAgreement execution.IterationControl memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.
Definition parallel_axis_query kind axis id:=GpuIdentityInstruction id
 {|identity_kind:=kind;identity_axis:=axis;identity_result:=Index;identity_operands:=[];identity_properties:=[]|}[].
Theorem parallel_axis_query_pure:forall iw limits physical kind axis id env,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 eval_pure_instruction iw(PhysicalContext limits physical)(parallel_axis_query kind axis id)env=
 bind_fresh env id(ScalarBinding(Bits Index(gpu_identity_value physical kind axis))).
Proof.
 intros iw limits physical kind axis id env Context.
 unfold eval_pure_instruction;rewrite Context;cbn[parallel_axis_query lookup_scalars bind_execution].
 unfold eval_gpu_identity;cbn[identity_declaration_check identity_result identity_operands identity_properties scalar_type_eqb andb].
 cbn[check_execution_context]in Context;destruct(index_width_eqb iw(launch_index_width limits))eqn:Width;[|discriminate].
 rewrite Context;reflexivity.
Qed.
Theorem parallel_axis_value_range:forall iw limits physical kind axis,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 0<=gpu_identity_value physical kind axis<scalar_half iw Index.
Proof.
 intros iw limits physical kind axis Context;cbn[check_execution_context]in Context.
 destruct(index_width_eqb iw(launch_index_width limits))eqn:Width;[|discriminate].
 apply index_width_eqb_spec in Width;subst iw;apply gpu_identity_value_range.
 apply check_launch_context_sound;exact Context.
Qed.
Theorem instruction_prefix_append:forall first second fuel iw cfg context env memory,
 eval_instruction_prefix fuel iw cfg context(first++second)env memory=
 bind_execution(eval_instruction_prefix fuel iw cfg context first env memory)
 (fun '(remaining,(local,state))=>eval_instruction_prefix remaining iw cfg context second local state).
Proof.
 induction first as[|instruction following IH];intros second fuel iw cfg context env memory;[reflexivity|].
 cbn[app eval_instruction_prefix].
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct fuel as[|rest];[reflexivity|].
 destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env memory)
 as[[local state]|reason| |reason|reason];cbn[bind_execution];try reflexivity;apply IH.
Qed.
Theorem instruction_prefix_append_returned:forall first second fuel iw cfg context env memory remaining final state,
 eval_instruction_prefix fuel iw cfg context(first++second)env memory=Returned(remaining,(final,state))->
 exists middle_fuel middle memory_middle,
 eval_instruction_prefix fuel iw cfg context first env memory=Returned(middle_fuel,(middle,memory_middle))/\
 eval_instruction_prefix middle_fuel iw cfg context second middle memory_middle=Returned(remaining,(final,state)).
Proof.
 intros first second fuel iw cfg context env memory remaining final state Run;rewrite instruction_prefix_append in Run.
 destruct(eval_instruction_prefix fuel iw cfg context first env memory)as[[middle_fuel[middle memory_middle]]|reason| |reason|reason]eqn:First;
 cbn[bind_execution]in Run;try discriminate;exists middle_fuel,middle,memory_middle;auto.
Qed.
Theorem actual_parallel_axis_query:forall iw cfg limits physical kind axis id fuel first memory remaining local final,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 eval_instruction_prefix fuel iw cfg(PhysicalContext limits physical)[parallel_axis_query kind axis id]first memory=Returned(remaining,(local,final))->
 fuel=S remaining/\final=memory/\
 bind_runtime_values first[id][ScalarBinding(make_bits iw Index(gpu_identity_value physical kind axis))]=Returned local.
Proof.
 intros iw cfg limits physical kind axis id fuel first memory remaining local final Context Run.
 cbn[eval_instruction_prefix]in Run;rewrite Context in Run;cbn[bind_execution]in Run;destruct fuel as[|rest];[discriminate|].
 rewrite(pure_instruction_memory_independent iw cfg(PhysicalContext limits physical)rest(eval_region_in_context rest iw cfg(PhysicalContext limits physical))
 (parallel_axis_query kind axis id)first memory eq_refl)in Run.
 rewrite(parallel_axis_query_pure _ _ _ _ _ _ _ Context)in Run.
 destruct(bind_fresh first id(ScalarBinding(Bits Index(gpu_identity_value physical kind axis))))as[after|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution eval_instruction_prefix]in Run;try discriminate.
 inversion Run;subst rest after final.
 split;[reflexivity|];split;[reflexivity|].
 pose proof(parallel_axis_value_range iw limits physical kind axis Context)as Range.
 unfold make_bits;rewrite normalize_bits_small by(pose proof(index_half_modulus iw);lia).
 cbn[bind_runtime_values];rewrite Bind;reflexivity.
Qed.
Theorem pure_prefix_axis_binding:forall prefix iw limits physical first final kind axis id,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 In(parallel_axis_query kind axis id)prefix ->
 eval_pure_prefix iw(PhysicalContext limits physical)prefix first=Returned final ->
 final id=Some(ScalarBinding(Bits Index(gpu_identity_value physical kind axis))).
Proof.
 induction prefix as[|instruction following IH];intros iw limits physical first final kind axis id Context Member Run;[contradiction|].
 cbn[eval_pure_prefix]in Run;destruct(eval_pure_instruction iw(PhysicalContext limits physical)instruction first)
 as[local|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 destruct Member as[Same|Member];[subst instruction|eapply IH;eassumption].
 rewrite(parallel_axis_query_pure _ _ _ _ _ _ _ Context)in Step.
 eapply pure_prefix_preserves_existing;[exact Run|eapply bind_fresh_lookup;exact Step].
Qed.
