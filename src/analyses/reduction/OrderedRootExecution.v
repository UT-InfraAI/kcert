(** Source-derived symbolic guard expressions are realized by actual scalar
    evaluation. Opaque uniform leaves retain caller or GPU block values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import OrderedSubgroup.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.reduction Require Import OrderedUniformity OrderedSourcePattern.
Import ListNotations.
Definition ordered_root_realizes env expressions uniform physical:=forall id expression,
 ordered_expression_lookup id expressions=Some expression ->exists value,
 env id=Some(ScalarBinding value) /\ordered_root_eval uniform physical expression=Returned value.
Lemma ordered_root_lookup_evaluates : forall env expressions uniform physical id expression value,
 ordered_root_realizes env expressions uniform physical ->ordered_expression_lookup id expressions=Some expression ->
 lookup_scalar env id=Returned value ->ordered_root_eval uniform physical expression=Returned value.
Proof.
 intros env expressions uniform physical id expression value Models Found Actual.
 destruct(Models _ _ Found)as[held[Bound Eval]].
 unfold lookup_scalar,lookup_binding in Actual;rewrite Bound in Actual;injection Actual as <-;exact Eval.
Qed.
Theorem ordered_scalar_expression_actual : forall env expressions uniform physical operation args expression values,
 ordered_root_realizes env expressions uniform physical ->ordered_scalar_expression expressions operation args=Some expression ->
 lookup_scalars env args=Returned values ->
 ordered_root_eval uniform physical expression=eval_scalar Index64 operation values.
Proof.
 intros env expressions uniform physical operation args expression values Models Built Args.
 destruct args as[|a[|b[|c[|d rest]]]];cbn[ordered_scalar_expression]in Built;try discriminate.
 - injection Built as <-;injection Args as <-;reflexivity.
 - destruct(ordered_expression_lookup a expressions)as[first|]eqn:First;[|discriminate].
   injection Built as <-;destruct(Models _ _ First)as[one[One Eval]].
   cbn[lookup_scalars]in Args;rewrite One in Args;cbn[bind_execution]in Args;injection Args as <-.
   cbn[ordered_root_eval];rewrite Eval;reflexivity.
 - destruct(ordered_expression_lookup a expressions)as[first|]eqn:First;[|discriminate].
   destruct(ordered_expression_lookup b expressions)as[second|]eqn:Second;[|discriminate].
   injection Built as <-;destruct(Models _ _ First)as[one[One Eval1]].
   destruct(Models _ _ Second)as[two[Two Eval2]].
   cbn[lookup_scalars]in Args;rewrite One,Two in Args;cbn[bind_execution]in Args;injection Args as <-.
   cbn[ordered_root_eval];rewrite Eval1,Eval2;reflexivity.
 - destruct(ordered_expression_lookup a expressions)as[first|]eqn:First;[|discriminate].
   destruct(ordered_expression_lookup b expressions)as[second|]eqn:Second;[|discriminate].
   destruct(ordered_expression_lookup c expressions)as[third|]eqn:Third;[|discriminate].
   injection Built as <-;destruct(Models _ _ First)as[one[One Eval1]].
   destruct(Models _ _ Second)as[two[Two Eval2]].
   destruct(Models _ _ Third)as[three[Three Eval3]].
   cbn[lookup_scalars]in Args;rewrite One,Two,Three in Args;cbn[bind_execution]in Args;injection Args as <-.
   cbn[ordered_root_eval];rewrite Eval1,Eval2,Eval3;reflexivity.
Qed.
Theorem ordered_root_realizes_preserved : forall before after expressions uniform physical,
 existing_bindings_preserved before after ->ordered_root_realizes before expressions uniform physical ->
 ordered_root_realizes after expressions uniform physical.
Proof. intros before after expressions uniform physical Preserved Models id expression Found.
 destruct(Models _ _ Found)as[value[Bound Eval]];exists value;split;[apply Preserved;exact Bound|exact Eval]. Qed.
Theorem ordered_root_realizes_new_binding : forall env expressions uniform physical id expression value,
 ordered_root_realizes env expressions uniform physical ->env id=Some(ScalarBinding value) ->
 ordered_root_eval uniform physical expression=Returned value ->
 ordered_root_realizes env((id,expression)::expressions)uniform physical.
Proof.
 intros env expressions uniform physical id expression value Models Bound Eval other next Found.
 cbn[ordered_expression_lookup]in Found;destruct(Nat.eqb other id)eqn:Same.
 - apply Nat.eqb_eq in Same;subst other;injection Found as <-;exists value;auto.
 - apply Models;exact Found.
Qed.
Print Assumptions ordered_scalar_expression_actual.
Print Assumptions ordered_root_realizes_preserved.

From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedOrderedTree.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
Theorem ordered_actual_scalar_expression_step : forall cfg context fuel run primitive result operation args
 env memory final last expressions uniform physical,
 ordered_primitive_instruction primitive=Some(ScalarInstruction result operation args) ->
 eval_instruction_in_context Index64 cfg context fuel run(ScalarInstruction result operation args)env memory=Returned(final,last) ->
 ordered_root_realizes env expressions uniform physical ->
 ordered_root_realizes final(ordered_expression_step expressions primitive)uniform physical.
Proof.
 intros cfg context fuel run primitive result operation args env memory final last expressions uniform physical Decode Step Models.
 destruct(readonly_step Index64 cfg context fuel run(ScalarInstruction result operation args)env memory final last I Step)as[_[Preserved[Fact _]]].
 pose proof(ordered_root_realizes_preserved _ _ _ _ _ Preserved Models)as Later.
 unfold ordered_expression_step;rewrite Decode.
 destruct(ordered_scalar_expression expressions operation args)as[expression|]eqn:Built;[|exact Later].
 destruct Fact as[values[value[Args[Eval Bound]]]].
 eapply ordered_root_realizes_new_binding;[exact Later|exact Bound|].
 rewrite(ordered_scalar_expression_actual _ _ _ _ _ _ _ _ Later Built Args);exact Eval.
Qed.
Theorem ordered_actual_guard_binding : forall env expressions uniform physical layout id expression,
 ordered_root_realizes env expressions uniform physical ->ordered_expression_lookup id expressions=Some expression ->
 physical<32*ordered_output_groups layout ->ordered_root_leaderb layout expression=true ->
 env id=Some(ScalarBinding(make_bits Index64(Integer W1)
 (if Nat.ltb physical(ordered_output_groups layout)then 1%Z else 0%Z))).
Proof.
 intros env expressions uniform physical layout id expression Models Found Bound Checked.
 destruct(Models _ _ Found)as[value[Value Eval]].
 rewrite(ordered_root_leader_sound _ _ _ _ Bound Checked)in Eval;injection Eval as <-;exact Value.
Qed.
Theorem ordered_actual_block_guard_binding : forall env expressions uniform physical layout block id expression,
 ordered_root_realizes env expressions uniform physical ->ordered_expression_lookup id expressions=Some expression ->
 physical<block ->ordered_root_block_leaderb layout block expression=true ->
 env id=Some(ScalarBinding(make_bits Index64(Integer W1)
 (if Nat.ltb physical(ordered_output_groups layout)then 1%Z else 0%Z))).
Proof.
 intros env expressions uniform physical layout block id expression Models Found Bound Checked.
 destruct(Models _ _ Found)as[value[Value Eval]].
 rewrite(ordered_root_block_leader_sound _ _ _ _ _ Bound Checked)in Eval;injection Eval as <-;exact Value.
Qed.
Print Assumptions ordered_actual_block_guard_binding.
Print Assumptions ordered_actual_scalar_expression_step.
Print Assumptions ordered_actual_guard_binding.

From Kcert.Spec.ir Require Import NormalizedTypes.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
Definition ordered_parameter_ready (env:runtime_environment)(uniform:nat->option scalar_value)(binding:nat*normalized_type):=match snd binding with
 |NormalizedIndex|NormalizedInteger _ Signless=>exists value,
 env(fst binding)=Some(ScalarBinding value)/\uniform(fst binding)=Some value
 |_=>True end.
Theorem ordered_parameters_realize : forall bindings env uniform physical,
 Forall(ordered_parameter_ready env uniform)bindings ->
 ordered_root_realizes env(ordered_parameter_expressions bindings)uniform physical.
Proof.
 induction bindings as[|[id ty]rest IH];intros env uniform physical Bindings.
 - intros name expression Found;discriminate.
 - inversion Bindings as[|? ? Head Tail];subst.
   pose proof(IH env uniform physical Tail)as Rest.
   unfold ordered_parameter_ready in Head;cbn[fst snd]in Head.
   destruct ty;cbn[ordered_parameter_expressions fst snd];try exact Rest.
   + destruct signedness;try exact Rest.
     destruct Head as[value[Bound Uniform]].
     apply(ordered_root_realizes_new_binding env(ordered_parameter_expressions rest)uniform physical id(OrderedUniformValue id)value);
     [exact Rest|exact Bound|cbn[ordered_root_eval];rewrite Uniform;reflexivity].
   + destruct Head as[value[Bound Uniform]].
     apply(ordered_root_realizes_new_binding env(ordered_parameter_expressions rest)uniform physical id(OrderedUniformValue id)value);
     [exact Rest|exact Bound|cbn[ordered_root_eval];rewrite Uniform;reflexivity].
Qed.
Definition ordered_gpu_root_expression result operation:=match identity_kind operation,identity_axis operation with
 |GpuThreadId,AxisX=>OrderedPhysicalThread
 |GpuThreadId,_=>OrderedRootLiteral(make_bits Index64 Index 0)
 |_,_=>OrderedUniformValue result end.
Definition ordered_gpu_root_witness (uniform:nat->option scalar_value)physical(result:nat)operation context:=
 match identity_kind operation,identity_axis operation with
 |GpuThreadId,AxisX=>gpu_identity_value context GpuThreadId AxisX=Z.of_nat physical
 |GpuThreadId,_=>gpu_identity_value context(identity_kind operation)(identity_axis operation)=0%Z
 |_,_=>uniform result=Some(Bits Index(gpu_identity_value context(identity_kind operation)(identity_axis operation)))end.
Lemma ordered_actual_gpu_root_value : forall limits context operation value uniform physical result,
 eval_gpu_identity Index64 limits context operation[]=Returned value ->
 ordered_gpu_root_witness uniform physical result operation context ->
 ordered_root_eval uniform physical(ordered_gpu_root_expression result operation)=Returned value.
Proof.
 intros limits context operation value uniform physical result Eval Witness.
 pose proof(eval_gpu_identity_typed _ _ _ _ _ _ Eval)as[_ Valid].
 destruct(eval_gpu_identity_exact _ _ _ _ _ _ Eval)as[_[_[_[_ Value]]]];subst value.
 unfold value_well_formed in Valid.
 unfold ordered_gpu_root_witness in Witness;unfold ordered_gpu_root_expression.
 destruct(identity_kind operation);destruct(identity_axis operation);cbn[ordered_root_eval];
 try(rewrite Witness;reflexivity).
 all:unfold make_bits;rewrite normalize_bits_small;[rewrite Witness;reflexivity|rewrite<-Witness;exact Valid].
Qed.
Theorem ordered_actual_gpu_expression_step : forall cfg limits context fuel run primitive result operation
 env memory final last expressions uniform physical,
 ordered_primitive_instruction primitive=Some(GpuIdentityInstruction result operation[]) ->
 eval_instruction_in_context Index64 cfg(PhysicalContext limits context)fuel run
 (GpuIdentityInstruction result operation[])env memory=Returned(final,last) ->
 ordered_root_realizes env expressions uniform physical ->
 ordered_gpu_root_witness uniform physical result operation context ->
 ordered_root_realizes final(ordered_expression_step expressions primitive)uniform physical.
Proof.
 intros cfg limits context fuel run primitive result operation env memory final last expressions uniform physical Decode Step Models Witness.
 pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Step)as Preserved.
 unfold eval_instruction_in_context in Step.
 destruct(check_execution_context Index64(PhysicalContext limits context))as[[]|reason| |reason|reason];cbn[bind_execution lookup_scalars]in Step;try discriminate.
 destruct(eval_gpu_identity Index64 limits context operation[])as[value|reason| |reason|reason]eqn:Eval;
 cbn[bind_execution]in Step;try discriminate.
 destruct(bind_fresh env result(ScalarBinding value))as[local|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Step;try discriminate.
 injection Step as <- <-.
 unfold ordered_expression_step;rewrite Decode.
 pose proof(ordered_actual_gpu_root_value _ _ _ _ _ _ _ Eval Witness)as RootValue.
 unfold ordered_gpu_root_expression in RootValue.
 destruct(identity_kind operation);destruct(identity_axis operation).
 all:eapply ordered_root_realizes_new_binding.
 all:try(eapply ordered_root_realizes_preserved;[exact Preserved|exact Models]).
 all:try(eapply bind_fresh_lookup;exact Bind).
 all:exact RootValue.
Qed.
Theorem ordered_block_queries_are_uniform : forall first second kind axis,
 context_launch first=context_launch second ->context_block_coordinates first=context_block_coordinates second ->
 kind<>GpuThreadId ->gpu_identity_value first kind axis=gpu_identity_value second kind axis.
Proof. intros first second kind axis Shape Block Different;destruct kind;[contradiction| | |];unfold gpu_identity_value;congruence. Qed.
Print Assumptions ordered_parameters_realize.
Print Assumptions ordered_actual_gpu_expression_step.
Print Assumptions ordered_block_queries_are_uniform.

From Stdlib Require Import Lia.
Theorem ordered_one_dimensional_thread_witness : forall limits context operation uniform result,
 launch_context_valid limits context ->
 dim_y(launch_block(context_launch context))=1%Z ->dim_z(launch_block(context_launch context))=1%Z ->
 identity_kind operation=GpuThreadId ->
 ordered_gpu_root_witness uniform(Z.to_nat(dim_x(context_thread_coordinates context)))result operation context.
Proof.
 intros limits context operation uniform result Valid Y Z Kind.
 destruct Valid as[_[_[_ Threads]]].
 unfold coordinates_in_bounds in Threads;destruct Threads as[Xbound[Ybound Zbound]].
 unfold ordered_gpu_root_witness;rewrite Kind.
 destruct(identity_axis operation);unfold gpu_identity_value;cbn.
 - rewrite Z2Nat.id by lia;reflexivity.
 - rewrite Y in Ybound;lia.
 - rewrite Z in Zbound;lia.
Qed.
Theorem ordered_actual_root_primitive_step : forall cfg limits context fuel run primitive instruction
 env memory final last expressions uniform physical,
 ordered_primitive_instruction primitive=Some instruction ->
 eval_instruction_in_context Index64 cfg(PhysicalContext limits context)fuel run instruction env memory=Returned(final,last) ->
 ordered_root_realizes env expressions uniform physical ->
 (match instruction with GpuIdentityInstruction result operation[]=>
 ordered_gpu_root_witness uniform physical result operation context|_=>True end) ->
 ordered_root_realizes final(ordered_expression_step expressions primitive)uniform physical.
Proof.
 intros cfg limits context fuel run primitive instruction env memory final last expressions uniform physical Decode Step Models Witness.
 pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Step)as Preserved.
 destruct instruction;try(eapply ordered_actual_scalar_expression_step;[exact Decode|exact Step|exact Models]).
 all:try(unfold ordered_expression_step;rewrite Decode;eapply ordered_root_realizes_preserved;[exact Preserved|exact Models]).
 destruct operands as[|first rest].
 - eapply ordered_actual_gpu_expression_step;[exact Decode|exact Step|exact Models|exact Witness].
 - unfold ordered_expression_step;rewrite Decode;eapply ordered_root_realizes_preserved;[exact Preserved|exact Models].
Qed.
Print Assumptions ordered_one_dimensional_thread_witness.
Print Assumptions ordered_actual_root_primitive_step.
