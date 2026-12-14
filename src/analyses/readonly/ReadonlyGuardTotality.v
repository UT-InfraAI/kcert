(** Guard construction is total for canonical source index values and fresh
    generated identities. Every original binding and all memory are retained. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import boolean.BooleanGuardProvenance prefix.PurePrefix execution.IterationFootprints.
From Kcert.Analyses Require Import readonly.ReadonlyControlGuard.
Import ListNotations.
Open Scope Z_scope.

Definition guard_boolean_bits(value:bool):=Bits(Integer W1)(if value then 1 else 0).
Definition guard_put_scalar(environment:runtime_environment)result value:runtime_environment:=
 fun id=>if Nat.eqb id result then Some(ScalarBinding value)else environment id.
Definition guard_pair_matches(environment:runtime_environment)(pair:nat*nat):=match environment(fst pair),environment(snd pair)with
 |Some(ScalarBinding(Bits Index first)),Some(ScalarBinding(Bits Index second))=>Z.eqb first second
 |_,_=>false end.
Definition guard_control_values iw(environment:runtime_environment)pairs:=forall pair,In pair pairs->
 exists first second,environment(fst pair)=Some(ScalarBinding(Bits Index first))/\
 environment(snd pair)=Some(ScalarBinding(Bits Index second))/\
 value_well_formed iw(Bits Index first)/\value_well_formed iw(Bits Index second).

Lemma index_guard_evaluation_exact:forall iw first second,
 value_well_formed iw(Bits Index first)->value_well_formed iw(Bits Index second)->
 eval_scalar iw index_guard_equal_operation[Bits Index first;Bits Index second]=Returned(guard_boolean_bits(first=?second)).
Proof.
 intros iw first second First Second.
 assert(FirstCheck:value_wfb iw(Bits Index first)=true)by(apply value_wfb_spec;exact First).
 assert(SecondCheck:value_wfb iw(Bits Index second)=true)by(apply value_wfb_spec;exact Second).
 unfold eval_scalar.
 assert(Declaration:validate_scalar_operation iw index_guard_equal_operation=true)by(destruct iw;reflexivity).
 rewrite Declaration;cbn[index_guard_equal_operation scalar_operands scalar_arguments_check value_type scalar_type_eqb].
 rewrite FirstCheck,SecondCheck;cbn[andb bind_execution eval_scalar_payload index_guard_equal_operation scalar_instruction eval_compare_payload payload_of compare_bits].
 destruct(first=?second);destruct iw;reflexivity.
Qed.
Lemma boolean_guard_evaluation_exact:forall iw first second,
 eval_scalar iw boolean_guard_and_operation[guard_boolean_bits first;guard_boolean_bits second]=
 Returned(guard_boolean_bits(first&&second)).
Proof. intros[][][];reflexivity. Qed.

Lemma guard_bind_scalar_exact:forall iw context environment result operation operands args value,
 check_execution_context iw context=Returned tt->lookup_scalars environment operands=Returned args->
 eval_scalar iw operation args=Returned value->environment result=None->
 eval_pure_instruction iw context(ScalarInstruction result operation operands)environment=
 Returned(guard_put_scalar environment result value).
Proof.
 intros iw context environment result operation operands args value Context Arguments Eval Fresh.
 unfold eval_pure_instruction;rewrite Context;cbn[bind_execution];rewrite Arguments;cbn[bind_execution];rewrite Eval;
 cbn[bind_execution];unfold bind_fresh;rewrite Fresh;reflexivity.
Qed.
Lemma guard_put_other:forall environment result value id,id<>result->guard_put_scalar environment result value id=environment id.
Proof. intros;unfold guard_put_scalar;rewrite(proj2(Nat.eqb_neq _ _)H);reflexivity. Qed.
Lemma guard_put_same:forall environment result value,guard_put_scalar environment result value result=Some(ScalarBinding value).
Proof. intros;unfold guard_put_scalar;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma guard_matches_preserved:forall iw before after pairs,
 guard_control_values iw before pairs->existing_bindings_preserved before after->
 forallb(guard_pair_matches before)pairs=forallb(guard_pair_matches after)pairs.
Proof.
 intros iw before after pairs;induction pairs as[|pair pairs IH];intros Controls Frame;[reflexivity|].
 destruct(Controls pair ltac:(cbn;auto))as[first[second[First[Second Types]]]].
 assert(Tail:guard_control_values iw before pairs)by(intros entry Member;apply Controls;cbn;auto).
 assert(Head:guard_pair_matches before pair=guard_pair_matches after pair).
 { unfold guard_pair_matches;rewrite First,Second,(Frame _ _ First),(Frame _ _ Second);reflexivity. }
 cbn[forallb];rewrite Head,(IH Tail Frame);reflexivity.
Qed.

Theorem generated_index_guard_total:forall pairs previous base iw context environment seed,
 check_execution_context iw context=Returned tt->(previous<base)%nat->
 environment previous=Some(ScalarBinding(guard_boolean_bits seed))->
 (forall id,(base<=id)%nat->environment id=None)->
 Forall(fun pair=>(fst pair<base/\snd pair<base)%nat)pairs->guard_control_values iw environment pairs->
 forall instructions output,index_control_guard_program previous base pairs=(instructions,output)->
 exists local,eval_pure_prefix iw context instructions environment=Returned local/\
 lookup_scalar local output=Returned(guard_boolean_bits(seed&&forallb(guard_pair_matches environment)pairs)).
Proof.
 induction pairs as[|[first second]pairs IH];intros previous base iw context environment seed Context Previous Known Fresh Bounds Controls instructions output Program.
 - cbn[index_control_guard_program]in Program;injection Program as <- <-.
   exists environment;split;[reflexivity|].
   unfold lookup_scalar;rewrite Known;rewrite Bool.andb_true_r;reflexivity.
 - cbn[index_control_guard_program]in Program.
   destruct(index_control_guard_program(S base)(S(S base))pairs)as[following next]eqn:Tail.
   injection Program as <- <-.
   inversion Bounds as[|pair rest Head TailBounds];subst;cbn[fst snd]in Head;destruct Head as[FirstBelow SecondBelow].
   destruct(Controls(first,second)ltac:(cbn;auto))as[left[right[Left[Right[LeftValid RightValid]]]]];cbn[fst snd]in Left,Right.
   set(equality:=guard_boolean_bits(left=?right)).
   set(conjunction:=guard_boolean_bits(seed&&(left=?right))).
   set(middle:=guard_put_scalar environment base equality).
   set(after:=guard_put_scalar middle(S base)conjunction).
   assert(Compare:eval_pure_instruction iw context(ScalarInstruction base index_guard_equal_operation[first;second])environment=Returned middle).
   { apply guard_bind_scalar_exact with(args:=[Bits Index left;Bits Index right]).
     - exact Context.
     - cbn[lookup_scalars];rewrite Left,Right;reflexivity.
     - apply index_guard_evaluation_exact;assumption.
     - apply Fresh;lia. }
   assert(Conjoin:eval_pure_instruction iw context(ScalarInstruction(S base)boolean_guard_and_operation[previous;base])middle=Returned after).
   { apply guard_bind_scalar_exact with(args:=[guard_boolean_bits seed;equality]).
     - exact Context.
     - cbn[lookup_scalars];unfold middle;rewrite guard_put_other by lia;rewrite Known,guard_put_same;reflexivity.
     - apply boolean_guard_evaluation_exact.
     - unfold middle;rewrite guard_put_other by lia;apply Fresh;lia. }
   assert(Prefix:eval_pure_prefix iw context[ScalarInstruction base index_guard_equal_operation[first;second];
     ScalarInstruction(S base)boolean_guard_and_operation[previous;base]]environment=Returned after).
   { cbn[eval_pure_prefix];rewrite Compare;cbn[bind_execution];rewrite Conjoin;reflexivity. }
   assert(Frame:existing_bindings_preserved environment after)by(eapply pure_prefix_preserves_existing;exact Prefix).
   assert(NextKnown:after(S base)=Some(ScalarBinding conjunction))by(apply guard_put_same).
   assert(NextFresh:forall id,(S(S base)<=id)%nat->after id=None).
   { intros id Range;unfold after,middle;rewrite !guard_put_other by lia;apply Fresh;lia. }
   assert(NextBounds:Forall(fun pair=>(fst pair<S(S base)/\snd pair<S(S base))%nat)pairs).
   { apply Forall_forall;intros pair Member;apply Forall_forall with(x:=pair)in TailBounds;[lia|exact Member]. }
   assert(TailControls:guard_control_values iw environment pairs).
   { intros pair Member;apply Controls;cbn;auto. }
   assert(NextControls:guard_control_values iw after pairs).
   { intros pair Member;destruct(TailControls _ Member)as[a[b[A[B[Va Vb]]]]];exists a,b;auto. }
   destruct(IH(S base)(S(S base))iw context after(seed&&(left=?right))Context ltac:(lia)NextKnown NextFresh
     NextBounds NextControls following next Tail)as[local[Rest Result]].
   exists local;split.
   + cbn[eval_pure_prefix];rewrite Compare;cbn[bind_execution];rewrite Conjoin;cbn[bind_execution];exact Rest.
   + pose proof(guard_matches_preserved _ _ _ _ TailControls Frame)as Matches.
     rewrite <-Matches in Result;cbn[forallb];unfold guard_pair_matches;cbn[fst snd];rewrite Left,Right.
     rewrite Bool.andb_assoc;exact Result.
Qed.
