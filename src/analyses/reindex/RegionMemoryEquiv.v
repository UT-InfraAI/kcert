(** * Structured execution respects pointwise memory equivalence (issue #1640).
    If a region returns on a memory, it returns the same values on every
    [byte_memory_equiv] memory, ending in an equivalent memory. This is the
    region-level form of [primitive_instruction_equiv]; loops and branches
    follow by fuel induction. No functional extensionality is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding Structured RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence LaunchContext ThreadStep OperationalMemory.
Import ListNotations.

Definition outcome_memory_transport {A:Type}(first second:execution_outcome(A*byte_memory)):Prop :=
 forall value final,first=Returned(value,final)->exists other,second=Returned(value,other) /\byte_memory_equiv final other.

Lemma check_typed_region_result_transport : forall A(check:list A->bool)first second,
 outcome_memory_transport first second->
 outcome_memory_transport(check_typed_region_result check first)(check_typed_region_result check second).
Proof.
 intros A check first second Transport value final Run;unfold check_typed_region_result in Run|-*.
 destruct first as[[values memory]|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 destruct(Transport values memory eq_refl)as[other[Second Equiv]];rewrite Second;cbn[bind_execution].
 destruct(check values);inversion Run;subst;exists other;auto.
Qed.

Theorem run_typed_for_memory_transport : forall A fuel iw check(first second:typed_loop_body A)index upper step values memory other out final,
 (forall i carried m n next written,byte_memory_equiv m n->first i carried m=Returned(next,written)->
  exists after,second i carried n=Returned(next,after) /\byte_memory_equiv written after)->
 byte_memory_equiv memory other->
 run_typed_for fuel iw check first index upper step values memory=Returned(out,final)->
 exists after,run_typed_for fuel iw check second index upper step values other=Returned(out,after) /\byte_memory_equiv final after.
Proof.
 intros A fuel;induction fuel as[|fuel IH];intros iw check first second index upper step values memory other out final Bodies Equiv Run;
 cbn[run_typed_for]in Run|-*;destruct(index<?upper);try discriminate;
 try(inversion Run;subst;exists other;auto;fail).
 destruct(signed_index_rangeb iw(index+step));[|discriminate].
 unfold check_typed_region_result in Run|-*.
 destruct(first index values memory)as[[next written]|r| |r|r]eqn:Body;cbn[bind_execution]in Run;try discriminate.
 destruct(Bodies _ _ _ _ _ _ Equiv Body)as[after[Second Same]];rewrite Second;cbn[bind_execution].
 destruct(check next);[|discriminate];cbn[bind_execution]in Run|-*.
 eapply IH;eassumption.
Qed.

Section Transport.
Context(iw:index_width)(cfg:byte_memory_config)(context:thread_execution_context).

Definition region_memory_transport fuel:=forall expected types region env memory other out final,
 byte_memory_equiv memory other->
 eval_region_in_context fuel iw cfg context expected types region env memory=Returned(out,final)->
 exists after,eval_region_in_context fuel iw cfg context expected types region env other=Returned(out,after) /\byte_memory_equiv final after.

Lemma instruction_memory_transport : forall fuel,region_memory_transport fuel->
 forall instruction env memory other local final,byte_memory_equiv memory other->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 exists after,eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env other=Returned(local,after) /\
  byte_memory_equiv final after.
Proof.
 intros fuel Regions instruction env memory other local final Equiv Run.
 destruct(primitive_instruction instruction)eqn:Primitive.
 { eapply primitive_instruction_equiv;eassumption. }
 unfold eval_instruction_in_context in Run|-*.
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
 destruct instruction as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
 result source offsets sizes steps ty|result operation operands|operation operands|condition ids types yes no|
 lower upper step induction arguments initial ids types body|result operation operands|name];cbn in Primitive;try discriminate.
 - destruct(lookup_scalar env condition)as[condition_value|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   unfold bind_instruction_results in Run|-*.
   assert(Branch:outcome_memory_transport
    (eval_runtime_if iw types condition_value(eval_region_in_context fuel iw cfg context YieldExit types yes env)
     (eval_region_in_context fuel iw cfg context YieldExit types no env)memory)
    (eval_runtime_if iw types condition_value(eval_region_in_context fuel iw cfg context YieldExit types yes env)
     (eval_region_in_context fuel iw cfg context YieldExit types no env)other)).
   { unfold eval_runtime_if,eval_typed_if;intros value written Taken.
     destruct(scalar_arguments_check iw[Integer W1][condition_value]);[|discriminate].
     destruct condition_value as[ty z|ty];[|discriminate].
     destruct(z=?0).
     + apply(check_typed_region_result_transport _ _(eval_region_in_context fuel iw cfg context YieldExit types no env memory)
        (eval_region_in_context fuel iw cfg context YieldExit types no env other));[|exact Taken].
       intros v w Region;eapply Regions;eassumption.
     + apply(check_typed_region_result_transport _ _(eval_region_in_context fuel iw cfg context YieldExit types yes env memory)
        (eval_region_in_context fuel iw cfg context YieldExit types yes env other));[|exact Taken].
       intros v w Region;eapply Regions;eassumption. }
   destruct(eval_runtime_if iw types condition_value _ _ memory)as[[values written]|r| |r|r]eqn:Taken;cbn[bind_execution]in Run;try discriminate.
   destruct(Branch values written eq_refl)as[after[Other Same]];rewrite Other;cbn[bind_execution].
   destruct(bind_runtime_values env ids values)as[next|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   inversion Run;subst;exists after;auto.
 - destruct(lookup_scalar env lower)as[lo|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   destruct(lookup_scalar env upper)as[hi|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   destruct(lookup_scalar env step)as[delta|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   destruct(lookup_bindings env initial)as[values|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length ids)(length types));[|discriminate].
   unfold bind_instruction_results in Run|-*.
   assert(Loop:outcome_memory_transport
    (eval_runtime_for fuel iw types(fun iv carried m=>bind_execution(bind_runtime_values env(induction::arguments)
      (ScalarBinding(make_bits iw Index iv)::carried))(fun local=>eval_region_in_context fuel iw cfg context YieldExit types body local m))
     lo hi delta values memory)
    (eval_runtime_for fuel iw types(fun iv carried m=>bind_execution(bind_runtime_values env(induction::arguments)
      (ScalarBinding(make_bits iw Index iv)::carried))(fun local=>eval_region_in_context fuel iw cfg context YieldExit types body local m))
     lo hi delta values other)).
   { unfold eval_runtime_for,eval_typed_for;intros value written Ran.
     destruct(scalar_arguments_check iw[Index;Index;Index][lo;hi;delta]&&runtime_arguments_check iw types values);[|discriminate].
     destruct lo as[ty0 z0|ty0];try discriminate;destruct hi as[ty1 z1|ty1];try discriminate;destruct delta as[ty2 z2|ty2];try discriminate.
     destruct(0<?signed_bits iw Index z2)%Z;[|discriminate].
     eapply run_typed_for_memory_transport;[|exact Equiv|exact Ran].
     intros i carried m n next w Same Body;cbv beta in Body|-*.
     destruct(bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index i)::carried))as[local'|r| |r|r];
     cbn[bind_execution]in Body|-*;try discriminate.
     eapply Regions;eassumption. }
   destruct(eval_runtime_for fuel iw types _ lo hi delta values memory)as[[out written]|r| |r|r]eqn:Ran;cbn[bind_execution]in Run;try discriminate.
   destruct(Loop out written eq_refl)as[after[Other Same]];rewrite Other;cbn[bind_execution].
   destruct(bind_runtime_values env ids out)as[next|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   inversion Run;subst;exists after;auto.
Qed.

Theorem region_memory_equiv : forall fuel,region_memory_transport fuel.
Proof.
 induction fuel as[|fuel IH];intros expected types region env memory other out final Equiv Run;
 cbn[eval_region_in_context]in Run|-*;
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
 destruct region as[kind ids|instruction following].
 - destruct(exit_eqb kind expected);[|discriminate].
   unfold check_runtime_region_result in Run|-*.
   apply(check_typed_region_result_transport _ _(bind_execution(lookup_bindings env ids)(fun values=>Returned(values,memory)))
    (bind_execution(lookup_bindings env ids)(fun values=>Returned(values,other))));[|exact Run].
   intros values written Lookup;destruct(lookup_bindings env ids);cbn[bind_execution]in Lookup|-*;try discriminate.
   inversion Lookup;subst;exists other;auto.
 - destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[local middle]|r| |r|r]eqn:Head;cbn[bind_execution]in Run;try discriminate.
   destruct(instruction_memory_transport fuel IH instruction env memory other local middle Equiv Head)as[after[Other Same]].
   rewrite Other;cbn[bind_execution];eapply IH;eassumption.
Qed.

Theorem instruction_memory_equiv : forall fuel instruction env memory other local final,byte_memory_equiv memory other->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 exists after,eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env other=Returned(local,after) /\
  byte_memory_equiv final after.
Proof. intros fuel;apply instruction_memory_transport,region_memory_equiv. Qed.
End Transport.
