(** Generated equality guards establish common loop controls from actual
    scalar execution. Unequal controls can retain the original fallback. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import boolean.BooleanGuardProvenance prefix.ScalarPrefixProvenance prefix.PrefixExecution.
Import ListNotations.
Open Scope Z_scope.

Theorem actual_index_equality_nonzero:forall iw first second raw,
 eval_scalar iw index_guard_equal_operation[first;second]=Returned(Bits(Integer W1)raw)->raw<>0->first=second.
Proof.
 intros iw first second raw Execute Nonzero.
 pose proof(eval_scalar_requires_checked_inputs _ _ _ _ Execute)as[_ Inputs].
 unfold scalar_arguments_well_formed,index_guard_equal_operation in Inputs;cbn[scalar_operands]in Inputs.
 inversion Inputs as[|ty lhs types rest Left More];subst;inversion More as[|ty rhs types rest Right Empty];subst.
 destruct Left as[LeftType LeftValid],Right as[RightType RightValid].
 destruct first as[firsttype left|firsttype],second as[secondtype right|secondtype];cbn[value_type]in LeftType,RightType;subst firsttype secondtype.
 all:unfold eval_scalar in Execute;
 destruct(validate_scalar_operation iw index_guard_equal_operation);[|discriminate];
 destruct(scalar_arguments_check iw(scalar_operands index_guard_equal_operation)_);[|discriminate].
 all:cbn[eval_scalar_payload index_guard_equal_operation scalar_instruction eval_compare_payload payload_of value_type compare_bits]in Execute;try discriminate.
 destruct(left=?right)eqn:Equal.
 - apply Z.eqb_eq in Equal;subst;reflexivity.
 - destruct iw;vm_compute in Execute;injection Execute as Same;subst raw;contradiction.
Qed.

Definition equal_control_bindings(environment:runtime_environment)(pair:nat*nat):=
 exists value,environment(fst pair)=Some(ScalarBinding value)/\environment(snd pair)=Some(ScalarBinding value).
Inductive checked_index_guard_chain instructions: nat->nat->list(nat*nat)->Prop:=
 |IndexGuardDone:forall condition,checked_index_guard_chain instructions condition condition[]
 |IndexGuardNext:forall previous equality current output first second pairs,
 In(ScalarInstruction equality index_guard_equal_operation[first;second])instructions->
 In(ScalarInstruction current boolean_guard_and_operation[previous;equality])instructions->
 checked_index_guard_chain instructions current output pairs->
 checked_index_guard_chain instructions previous output((first,second)::pairs).

Theorem actual_index_guard_chain_equal:forall instructions previous output pairs,
 checked_index_guard_chain instructions previous output pairs->
 forall fuel iw cfg context environment memory remaining local final raw,
 eval_instruction_prefix fuel iw cfg context instructions environment memory=Returned(remaining,(local,final))->
 lookup_scalar local output=Returned(Bits(Integer W1)raw)->raw<>0->
 (exists initial,lookup_scalar local previous=Returned(Bits(Integer W1)initial)/\initial<>0)/\
 Forall(equal_control_bindings local)pairs.
Proof.
 intros instructions previous output pairs Checked;induction Checked;
 intros fuel iw cfg context environment memory remaining local final raw Execute Selected Nonzero.
 - split;[exists raw;auto|constructor].
 - destruct(IHChecked _ _ _ _ _ _ _ _ _ _ Execute Selected Nonzero)as[[middle[Middle MiddleNonzero]]Pairs].
   apply lookup_scalar_actual_binding in Middle.
   destruct(actual_scalar_prefix_observed_result instructions current boolean_guard_and_operation[previous;equality]
   fuel iw cfg context environment memory remaining local final(Bits(Integer W1)middle)H0 Execute Middle)as[args[Args Eval]].
   pose proof(actual_boolean_and_true_operands _ _ _ Eval MiddleNonzero)as Actual;subst args.
   destruct(lookup_scalars_pair_actual_bindings _ _ _ _ Args)as[left[right[Both[Left Right]]]].
   injection Both as LeftValue RightValue;subst left right.
   destruct(actual_scalar_prefix_observed_result instructions equality index_guard_equal_operation[first;second]
   fuel iw cfg context environment memory remaining local final(Bits(Integer W1)1)H Execute Right)as[values[Values Compare]].
   destruct(lookup_scalars_pair_actual_bindings _ _ _ _ Values)as[lhs[rhs[Pair[Lhs Rhs]]]].
   rewrite Pair in Compare;pose proof(actual_index_equality_nonzero _ _ _ _ Compare ltac:(discriminate))as Same;subst rhs.
   split.
   + exists 1;split;[unfold lookup_scalar;rewrite Left;reflexivity|discriminate].
   + constructor;[exists lhs;cbn;auto|exact Pairs].
Qed.

Fixpoint index_control_guard_program previous base pairs:=match pairs with
 |[] =>([],previous)
 |(first,second)::tail=>let '(following,output):=index_control_guard_program(S base)(S(S base))tail in
 (ScalarInstruction base index_guard_equal_operation[first;second]::
 ScalarInstruction(S base)boolean_guard_and_operation[previous;base]::following,output)end.

Theorem generated_index_control_guard_checked:forall pairs previous base instructions output entire,
 index_control_guard_program previous base pairs=(instructions,output)->
 (forall instruction,In instruction instructions->In instruction entire)->
 checked_index_guard_chain entire previous output pairs.
Proof.
 induction pairs as[|[first second]pairs IH];intros previous base instructions output entire Program Included.
 - cbn[index_control_guard_program]in Program;injection Program as <- <-;constructor.
 - cbn[index_control_guard_program]in Program.
   destruct(index_control_guard_program(S base)(S(S base))pairs)as[following next]eqn:Tail.
   injection Program as <- <-.
   eapply IndexGuardNext with(equality:=base)(current:=S base).
   + apply Included;cbn;auto.
   + apply Included;cbn;auto.
   + eapply IH;[exact Tail|].
     intros instruction Member;apply Included;cbn;auto.
Qed.

Theorem equal_control_bindings_lookup_scalars:forall first second environment,
 length first=length second->Forall(equal_control_bindings environment)(combine first second)->
 lookup_scalars environment first=lookup_scalars environment second.
Proof.
 induction first as[|lhs first IH];intros[|rhs second]environment Length Equal;
 cbn[length]in Length;try discriminate;[reflexivity|].
 inversion Equal as[|pair rest Head Tail];subst.
 destruct Head as[value[Left Right]];cbn[fst snd]in Left,Right.
 cbn[lookup_scalars];rewrite Left,Right,(IH second environment ltac:(lia)Tail);reflexivity.
Qed.

Theorem actual_guard_establishes_common_controls:forall instructions previous output pairs first second,
 checked_index_guard_chain instructions previous output pairs->length first=length second->
 (forall pair,In pair(combine first second)->In pair pairs)->
 forall fuel iw cfg context environment memory remaining local final raw,
 eval_instruction_prefix fuel iw cfg context instructions environment memory=Returned(remaining,(local,final))->
 lookup_scalar local output=Returned(Bits(Integer W1)raw)->raw<>0->
 lookup_scalars local first=lookup_scalars local second.
Proof.
 intros instructions previous output pairs first second Checked Length Included fuel iw cfg context environment memory remaining local final raw Execute Selected Nonzero.
 destruct(actual_index_guard_chain_equal _ _ _ _ Checked _ _ _ _ _ _ _ _ _ _ Execute Selected Nonzero)as[_ Equal].
 apply equal_control_bindings_lookup_scalars;[exact Length|].
 apply Forall_forall;intros pair Member;apply Forall_forall with(x:=pair)in Equal;[exact Equal|apply Included;exact Member].
Qed.

Theorem actual_void_guarded_choice:forall fuel iw cfg context condition(selected:bool)yes no environment memory final,
 check_execution_context iw context=Returned tt->
 lookup_scalar environment condition=Returned(Bits(Integer W1)(if selected then 1 else 0))->
 eval_region_in_context fuel iw cfg context YieldExit[](if selected then yes else no)environment memory=Returned([],final)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (IfInstruction condition[][]yes no)environment memory=Returned(environment,final).
Proof.
 intros fuel iw cfg context condition selected yes no environment memory final Context Condition Run.
 unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
 unfold eval_runtime_if,eval_typed_if,bind_instruction_results.
 destruct selected,iw;cbn[scalar_arguments_check scalar_type_eqb value_type value_wfb];
 cbn[Z.eqb bind_execution];rewrite Run;reflexivity.
Qed.
