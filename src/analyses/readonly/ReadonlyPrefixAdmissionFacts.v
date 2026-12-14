(** Defined original operands are derived from registered instruction admission.
    Raw FP16 includes every initialized bit pattern. Prefix facts are compiled
    static certificates; requests cannot provide their semantic laws. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext OperationalReplay AddressBinding.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution admission.AdmissionCertificate readonly.ReadonlyPrefixReadSetTransport memory.RankOneAccess.
Import ListNotations.

Theorem readonly_instruction_admitted_after_success:forall iw facts instruction
 (checked:instruction_admission iw facts instruction)cfg context base env memory fuel run local final,
 readonly_prefix_primitiveb instruction=true ->
 check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts env ->
 memory_initialized_extension base memory ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->
 admission_environment_models iw cfg(execution_access_context context)base
   (instruction_admission_next _ _ _ checked)local /\memory_initialized_extension base final.
Proof.
 intros iw facts instruction checked cfg context base env memory fuel run local final Primitive Context Model Memory Executed.
 destruct(instruction_admission_total _ _ _ checked cfg context base env memory
   (N.to_nat(instruction_admission_budget _ _ _ checked))Context Model Memory(Nat.le_refl _))
   as[after[state[Actual[Facts Extension]]]].
 rewrite <-(readonly_prefix_primitive_fuel instruction iw cfg context fuel
   (N.to_nat(instruction_admission_budget _ _ _ checked))run
   (eval_region_in_context(N.to_nat(instruction_admission_budget _ _ _ checked))iw cfg context)env memory Primitive)in Actual.
 rewrite Executed in Actual;inversion Actual;subst;auto.
Qed.

Record checked_readonly_prefix_facts iw facts prefix := {
 readonly_prefix_next_facts:admission_facts;
 readonly_prefix_admitted_after_success:forall cfg context base env memory fuel remaining local final,
   check_execution_context iw context=Returned tt ->
   admission_environment_models iw cfg(execution_access_context context)base facts env ->
   memory_initialized_extension base memory ->
   eval_instruction_prefix fuel iw cfg context prefix env memory=Returned(remaining,(local,final))->
   admission_environment_models iw cfg(execution_access_context context)base readonly_prefix_next_facts local /\
   memory_initialized_extension base final
}.

Definition empty_readonly_prefix_facts iw facts:checked_readonly_prefix_facts iw facts [].
Proof.
 refine{|readonly_prefix_next_facts:=facts|}.
 intros cfg context base env memory fuel remaining local final Context Model Memory Executed.
 cbn[eval_instruction_prefix]in Executed;inversion Executed;subst;auto.
Defined.

Definition compose_readonly_prefix_facts iw facts instruction prefix
 (Primitive:readonly_prefix_primitiveb instruction=true)
 (first:instruction_admission iw facts instruction)
 (rest:checked_readonly_prefix_facts iw(instruction_admission_next _ _ _ first)prefix):
 checked_readonly_prefix_facts iw facts(instruction::prefix).
Proof.
 refine{|readonly_prefix_next_facts:=readonly_prefix_next_facts _ _ _ rest|}.
 intros cfg context base env memory fuel remaining local final Context Model Memory Executed.
 cbn[eval_instruction_prefix]in Executed;rewrite Context in Executed;cbn[bind_execution]in Executed.
 destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[after state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Executed;try discriminate.
 destruct(readonly_instruction_admitted_after_success iw facts instruction first cfg context base env memory fuel
   (eval_region_in_context fuel iw cfg context)after state Primitive Context Model Memory Step)as[Facts Extension].
 eapply readonly_prefix_admitted_after_success;[exact Context|exact Facts|exact Extension|exact Executed].
Defined.

Fixpoint certify_readonly_prefix_facts(rules:list admission_rule)iw facts prefix {struct prefix}:
 option(checked_readonly_prefix_facts iw facts prefix).
Proof.
 destruct prefix as[|instruction following];[exact(Some(empty_readonly_prefix_facts iw facts))|].
 destruct(readonly_prefix_primitiveb instruction)eqn:Primitive;[|exact None].
 destruct(certify_registered_instruction rules iw facts instruction)as[first|];[|exact None].
 destruct(certify_readonly_prefix_facts rules iw(instruction_admission_next _ _ _ first)following)as[rest|];[|exact None].
 exact(Some(compose_readonly_prefix_facts iw facts instruction following Primitive first rest)).
Defined.

Definition readonly_prefix_results_absentb facts prefix:=
 forallb(fun id=>match admission_lookup facts id with None=>true|_=>false end)(readonly_prefix_results prefix).

Theorem admitted_readonly_prefix_results_fresh:forall iw cfg context base facts env prefix,
 admission_environment_models iw cfg context base facts env ->
 readonly_prefix_results_absentb facts prefix=true ->prefix_results_fresh prefix env.
Proof.
 intros iw cfg context base facts env prefix Model Checked id Member.
 unfold readonly_prefix_results_absentb in Checked;rewrite forallb_forall in Checked;specialize(Checked id Member).
 specialize(Model id);destruct(admission_lookup facts id);[discriminate|exact Model].
Qed.

(** Pure prefixes neither read nor write memory, so admitted models survive them. *)
Local Open Scope Z_scope.

Theorem actual_pure_prefix_memory_replay:forall instructions fuel iw cfg context first memory remaining local final other,
 forallb pure_prefix_instruction instructions=true ->
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned(remaining,(local,final))->
 final=memory /\eval_instruction_prefix fuel iw cfg context instructions first other=Returned(remaining,(local,other)).
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg context first memory remaining local final other Pure Execute.
 - cbn[eval_instruction_prefix]in Execute|-*;inversion Execute;subst;auto.
 - cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
   cbn[eval_instruction_prefix]in Execute|-*.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct fuel as[|rest];[discriminate|].
   rewrite(pure_instruction_memory_independent iw cfg context rest(eval_region_in_context rest iw cfg context)instruction first memory Head)in Execute.
   rewrite(pure_instruction_memory_independent iw cfg context rest(eval_region_in_context rest iw cfg context)instruction first other Head).
   destruct(eval_pure_instruction iw context instruction first)as[after|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   exact(IH rest iw cfg context after memory remaining local final other Tail Execute).
Qed.

Theorem actual_region_context_checked:forall fuel iw cfg context expected types body environment memory values final,
 eval_region_in_context fuel iw cfg context expected types body environment memory=Returned(values,final)->
 check_execution_context iw context=Returned tt.
Proof.
 intros fuel iw cfg context expected types body environment memory values final Execute.
 destruct fuel;cbn[eval_region_in_context]in Execute;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;
 cbn[bind_execution]in Execute;try discriminate;reflexivity.
Qed.

Theorem admitted_pure_prefix_after_success:forall iw facts prefix(checked:checked_readonly_prefix_facts iw facts prefix)
 cfg context base first memory fuel remaining local final,
 forallb pure_prefix_instruction prefix=true ->check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts first ->
 eval_instruction_prefix fuel iw cfg context prefix first memory=Returned(remaining,(local,final))->
 admission_environment_models iw cfg(execution_access_context context)base(readonly_prefix_next_facts _ _ _ checked)local.
Proof.
 intros iw facts prefix checked cfg context base first memory fuel remaining local final Pure Context Model Execute.
 destruct(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _ base Pure Execute)as[_ Replay].
 exact(proj1(readonly_prefix_admitted_after_success _ _ _ checked cfg context base first base fuel remaining local base
 Context Model(memory_initialized_extension_refl base)Replay)).
Qed.

Theorem admitted_reached_index_bind:forall iw cfg access base facts next first induction upper index local,
 admission_bind facts induction(AdmissionIndex 0 upper)=Some next ->
 admission_environment_models iw cfg access base facts first ->0<=index<upper ->0<=index<scalar_half iw Index ->
 bind_runtime_values first[induction][ScalarBinding(make_bits iw Index index)]=Returned local ->
 admission_environment_models iw cfg access base next local.
Proof.
 intros iw cfg access base facts next first induction upper index local Bind Model Range Headroom Execute.
 assert(Value:admission_binding_models iw cfg access base(AdmissionIndex 0 upper)(ScalarBinding(make_bits iw Index index))).
 { exists index;unfold make_bits;rewrite normalize_bits_small by(pose proof(index_half_modulus iw);lia).
   split;[reflexivity|]. split;[unfold value_well_formed;pose proof(index_half_modulus iw);lia|exact Range]. }
 destruct(admission_bind_sound _ _ _ _ _ _ _ _ _ _ Bind Model Value)as[after[Bound After]].
 cbn[bind_runtime_values]in Execute;rewrite Bound in Execute;cbn[bind_execution]in Execute;inversion Execute;subst;exact After.
Qed.
