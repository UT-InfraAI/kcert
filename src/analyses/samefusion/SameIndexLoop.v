(** * Flat serial loops as indexed state sequences.
    A completed result-free [scf.for] is a finite sequence of memories, one
    per iteration, each obtained from the previous one by the loop body at
    [start + k * step]. Loops with the same bounds have the same count. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes Structured RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
Import ListNotations.
Open Scope Z_scope.

Record loop_run iw (g:typed_loop_body runtime_binding) (start step upper:Z) (count:nat) (states:nat->byte_memory) : Prop := {
 loop_run_steps : forall k,(k<count)%nat -> start+Z.of_nat k*step<upper /\
   g (start+Z.of_nat k*step) [] (states k)=Returned ([],states (S k));
 loop_run_next : forall k,(k<count)%nat -> signed_index_range iw (start+Z.of_nat (S k)*step);
 loop_run_stop : upper<=start+Z.of_nat count*step;
}.

Lemma runtime_empty_check : forall iw (values:list runtime_binding),runtime_arguments_check iw [] values=true -> values=[].
Proof. intros iw[|v vs]H;[reflexivity|discriminate]. Qed.

Theorem run_typed_for_loop_run : forall fuel iw g iv upper step memory out final,
 run_typed_for fuel iw (runtime_arguments_check iw []) g iv upper step [] memory=Returned (out,final) ->
 out=[] /\ exists count states,states O=memory /\ states count=final /\ loop_run iw g iv step upper count states.
Proof.
 induction fuel as[|fuel IH];intros iw g iv upper step memory out final Run;cbn[run_typed_for]in Run.
 - destruct(iv<?upper)eqn:Less;[discriminate|];injection Run as <- <-;split;[reflexivity|].
   exists O,(fun _=>memory);split;[reflexivity|];split;[reflexivity|].
   split;[intros k Bound;lia|intros k Bound;lia|apply Z.ltb_ge in Less;lia].
 - destruct(iv<?upper)eqn:Less.
   + destruct(signed_index_rangeb iw(iv+step))eqn:Range;[|discriminate].
     destruct(g iv[]memory)as[[values middle]|r| |r|r]eqn:Step;cbn[check_typed_region_result bind_execution]in Run;
     try discriminate.
     destruct(runtime_arguments_check iw[]values)eqn:Check;cbn[bind_execution]in Run;[|discriminate].
     apply runtime_empty_check in Check;subst values.
     destruct(IH _ _ _ _ _ _ _ _ Run)as[Out[count[states[First[Last Loop]]]]].
     split;[exact Out|].
     exists(S count),(fun k=>match k with O=>memory | S k=>states k end);split;[reflexivity|];split;[exact Last|].
     apply Z.ltb_lt in Less;apply signed_index_rangeb_spec in Range.
     split.
     * intros[|k]Bound.
       -- replace(iv+Z.of_nat 0*step)with iv by lia;split;[exact Less|rewrite Step,First;reflexivity].
       -- destruct(loop_run_steps _ _ _ _ _ _ _ Loop k ltac:(lia))as[Below Next].
          replace(iv+Z.of_nat(S k)*step)with(iv+step+Z.of_nat k*step)by lia;split;[exact Below|exact Next].
     * intros[|k]Bound.
       -- replace(iv+Z.of_nat 1*step)with(iv+step)by lia;exact Range.
       -- pose proof(loop_run_next _ _ _ _ _ _ _ Loop k ltac:(lia))as Next.
          replace(iv+Z.of_nat(S(S k))*step)with(iv+step+Z.of_nat(S k)*step)by lia;exact Next.
     * pose proof(loop_run_stop _ _ _ _ _ _ _ Loop);lia.
   + injection Run as <- <-;split;[reflexivity|].
     exists O,(fun _=>memory);split;[reflexivity|];split;[reflexivity|].
     split;[intros k Bound;lia|intros k Bound;lia|apply Z.ltb_ge in Less;lia].
Qed.

Theorem loop_run_count : forall iw g g' start step upper count count' states states',
 loop_run iw g start step upper count states -> loop_run iw g' start step upper count' states' -> count=count'.
Proof.
 intros iw g g' start step upper count count' states states' First Second.
 destruct(Nat.lt_trichotomy count count')as[Less|[Same|More]];[|exact Same|].
 - pose proof(proj1(loop_run_steps _ _ _ _ _ _ _ Second count Less));pose proof(loop_run_stop _ _ _ _ _ _ _ First);lia.
 - pose proof(proj1(loop_run_steps _ _ _ _ _ _ _ First count' More));pose proof(loop_run_stop _ _ _ _ _ _ _ Second);lia.
Qed.

Definition loop_value iw (value:scalar_value) := match value with Bits _ bits=>signed_bits iw Index bits | Poison _=>0 end.

Lemma index_modulus_twice : forall iw,scalar_modulus iw Index=2*scalar_half iw Index.
Proof.
 intros iw;unfold scalar_modulus,scalar_half.
 assert(Bits:(1<=scalar_bits iw Index)%nat) by (destruct iw;cbn;lia).
 replace(Z.of_nat(scalar_bits iw Index))with(Z.succ(Z.of_nat(scalar_bits iw Index-1)))by lia.
 rewrite Z.pow_succ_r by lia;reflexivity.
Qed.
Lemma signed_bits_index_range : forall iw bits,signed_index_range iw (signed_bits iw Index bits).
Proof.
 intros iw bits;unfold signed_index_range,signed_bits,normalize_bits.
 pose proof(index_modulus_twice iw)as Twice;pose proof(scalar_modulus_positive iw Index)as Positive.
 pose proof(Z.mod_pos_bound bits(scalar_modulus iw Index)Positive)as Bound.
 destruct(bits mod scalar_modulus iw Index>=?scalar_half iw Index)eqn:High;
 rewrite Z.geb_leb in High;[apply Z.leb_le in High|apply Z.leb_gt in High];lia.
Qed.
Theorem normalize_index_injective : forall iw first second,
 signed_index_range iw first -> signed_index_range iw second ->
 normalize_bits iw Index first=normalize_bits iw Index second -> first=second.
Proof.
 intros iw first second[F1 F2][S1 S2]Same;unfold normalize_bits in Same.
 pose proof(index_modulus_twice iw)as Twice;pose proof(scalar_modulus_positive iw Index)as Positive.
 assert(Divides:(first-second)mod scalar_modulus iw Index=0).
 { rewrite Zminus_mod,Same,Z.sub_diag;reflexivity. }
 apply Z.mod_divide in Divides;[|lia];destruct Divides as[c Ec].
 assert(c=0) by nia;subst c;lia.
Qed.

Theorem eval_runtime_for_run : forall fuel iw g lower upper step memory out final,
 eval_runtime_for fuel iw [] g lower upper step [] memory=Returned (out,final) ->
 0<loop_value iw step /\ signed_index_range iw (loop_value iw lower) /\
 run_typed_for fuel iw (runtime_arguments_check iw []) g (loop_value iw lower) (loop_value iw upper) (loop_value iw step) [] memory
   =Returned (out,final).
Proof.
 intros fuel iw g lower upper step memory out final Run;unfold eval_runtime_for,eval_typed_for in Run.
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]&&runtime_arguments_check iw[][]);[|discriminate].
 destruct lower as[tl lo|tl],upper as[tu hi|tu],step as[ts st|ts];try discriminate.
 destruct(0<?signed_bits iw Index st)eqn:Positive;[|discriminate].
 apply Z.ltb_lt in Positive;cbn[loop_value];split;[exact Positive|];split;[apply signed_bits_index_range|exact Run].
Qed.

Definition flat_loop_body iw (run:region_runner) env induction body : typed_loop_body runtime_binding :=
 fun iv carried memory=>bind_execution (bind_runtime_values env [induction] (ScalarBinding (make_bits iw Index iv)::carried))
   (fun local=>run YieldExit [] body local memory).

Theorem flat_loop_region_returned : forall prefix lower upper step induction body fuel iw cfg context env memory values final,
 check_execution_context iw context=Returned tt ->
 eval_region_in_context fuel iw cfg context ReturnExit []
   (fold_right RegionDo (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd ReturnExit [])) prefix)
   env memory=Returned (values,final) ->
 exists rest local middle lo hi st,
   eval_instruction_prefix fuel iw cfg context prefix env memory=Returned (S rest,(local,middle)) /\
   lookup_scalar local lower=Returned lo /\ lookup_scalar local upper=Returned hi /\ lookup_scalar local step=Returned st /\
   eval_runtime_for rest iw [] (flat_loop_body iw (eval_region_in_context rest iw cfg context) local induction body)
     lo hi st [] middle=Returned ([],final).
Proof.
 intros prefix lower upper step induction body fuel iw cfg context env memory values final Context Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[middle[Prefix Tail]]]].
 destruct remaining as[|rest];cbn[eval_region_in_context]in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail;[discriminate|].
 exists rest,local,middle.
 unfold eval_instruction_in_context in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail.
 destruct(lookup_scalar local lower)as[lo|r| |r|r];cbn[bind_execution]in Tail;try discriminate.
 destruct(lookup_scalar local upper)as[hi|r| |r|r];cbn[bind_execution]in Tail;try discriminate.
 destruct(lookup_scalar local step)as[st|r| |r|r];cbn[bind_execution]in Tail;try discriminate.
 cbn[lookup_bindings bind_execution length Nat.eqb andb]in Tail.
 unfold bind_instruction_results in Tail.
 destruct(eval_runtime_for rest iw[](fun iv carried m=>bind_execution(bind_runtime_values local[induction]
   (ScalarBinding(make_bits iw Index iv)::carried))(fun next=>eval_region_in_context rest iw cfg context YieldExit[]body next m))
   lo hi st[]middle)as[[out state]|r| |r|r]eqn:Loop;cbn[bind_execution]in Tail;try discriminate.
 destruct out as[|v vs];cbn[bind_runtime_values bind_execution]in Tail;[|discriminate].
 destruct rest as[|rest'];cbn[eval_region_in_context]in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail;[discriminate|].
 cbn[exit_eqb lookup_bindings bind_execution check_runtime_region_result]in Tail.
 unfold check_runtime_region_result,check_typed_region_result in Tail;cbn in Tail.
 injection Tail as _ <-.
 exists lo,hi,st;split;[exact Prefix|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|exact Loop].
Qed.

Theorem flat_loop_body_returned : forall iw run env induction body iv memory final,
 flat_loop_body iw run env induction body iv [] memory=Returned ([],final) ->
 exists local,bind_fresh env induction (ScalarBinding (make_bits iw Index iv))=Returned local /\
   run YieldExit [] body local memory=Returned ([],final).
Proof.
 intros iw run env induction body iv memory final Run;unfold flat_loop_body in Run;cbn[bind_runtime_values]in Run.
 destruct(bind_fresh env induction(ScalarBinding(make_bits iw Index iv)))as[local|r| |r|r];cbn[bind_execution]in Run;
 try discriminate;exists local;split;[reflexivity|exact Run].
Qed.

Theorem store_tail_returned : forall instructions view value indices fuel iw cfg context env memory values final,
 check_execution_context iw context=Returned tt ->
 eval_region_in_context fuel iw cfg context YieldExit []
   (fold_right RegionDo (RegionDo (StoreInstruction view value indices) (RegionEnd YieldExit [])) instructions)
   env memory=Returned (values,final) ->
 exists remaining local middle binding stored args,
   eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,middle)) /\
   lookup_runtime_view local view=Returned binding /\ lookup_binding local value=Returned stored /\
   lookup_scalars local indices=Returned args /\
   eval_runtime_memref_store iw cfg (execution_access_context context) middle binding args stored=Returned final.
Proof.
 intros instructions view value indices fuel iw cfg context env memory values final Context Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[middle[Prefix Tail]]]].
 exists remaining,local,middle.
 destruct remaining as[|rest];cbn[eval_region_in_context]in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail;[discriminate|].
 unfold eval_instruction_in_context in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail.
 destruct(lookup_runtime_view local view)as[binding|r| |r|r];cbn[bind_execution]in Tail;try discriminate.
 destruct(lookup_binding local value)as[stored|r| |r|r];cbn[bind_execution]in Tail;try discriminate.
 destruct(lookup_scalars local indices)as[args|r| |r|r];cbn[bind_execution]in Tail;try discriminate.
 destruct(eval_runtime_memref_store iw cfg(execution_access_context context)middle binding args stored)
   as[state|r| |r|r]eqn:Store;cbn[bind_execution]in Tail;try discriminate.
 destruct rest as[|rest'];cbn[eval_region_in_context]in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail;[discriminate|].
 unfold check_runtime_region_result,check_typed_region_result in Tail;cbn in Tail;injection Tail as _ <-.
 exists binding,stored,args;split;[exact Prefix|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|exact Store].
Qed.
