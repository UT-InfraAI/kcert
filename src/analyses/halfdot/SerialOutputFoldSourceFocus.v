(** * Actual source loop entries and complete unit-step coverage.
    This observer retains the original callback and mutable memory order.
    Every recorded entry has an actual completed original body execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeTypes ScalarSemantics.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage prefix.PrefixExecution.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Record source_loop_entry := {
 source_entry_index:Z;source_entry_before:byte_memory;source_entry_after:byte_memory
}.
Fixpoint collect_empty_source_loop fuel iw (body:runtime_loop_body) lower upper memory
 :execution_outcome(list source_loop_entry*byte_memory):=
 if lower<?upper then match fuel with
 | O=>Exhausted
 | S rest=>if signed_index_rangeb iw(lower+1)then
   bind_execution(body lower[]memory)(fun '(values,state)=>
     if runtime_arguments_check iw[]values then
       bind_execution(collect_empty_source_loop rest iw body(lower+1)upper state)
         (fun '(following,final)=>Returned({|source_entry_index:=lower;source_entry_before:=memory;source_entry_after:=state|}::following,final))
     else Unsupported "source output-loop result")
   else Undefined "loop induction update overflow" end
 else Returned([],memory).
Inductive empty_source_loop_trace iw (body:runtime_loop_body) : Z->Z->byte_memory->list source_loop_entry->byte_memory->Prop:=
 | EmptySourceLoopDone:forall lower upper memory,upper<=lower ->empty_source_loop_trace iw body lower upper memory[]memory
 | EmptySourceLoopStep:forall lower upper memory next following final,
   lower<upper ->signed_index_rangeb iw(lower+1)=true ->body lower[]memory=Returned([],next) ->
   empty_source_loop_trace iw body(lower+1)upper next following final ->
   empty_source_loop_trace iw body lower upper memory
     ({|source_entry_index:=lower;source_entry_before:=memory;source_entry_after:=next|}::following)final.
Theorem checked_empty_source_result:forall iw values,
 runtime_arguments_check iw[]values=true ->values=[].
Proof. intros iw[|v vs]Checked;[reflexivity|discriminate]. Qed.
Theorem collect_empty_source_loop_sound:forall fuel iw body lower upper memory entries final,
 collect_empty_source_loop fuel iw body lower upper memory=Returned(entries,final)->
 run_runtime_for fuel iw[]body lower upper 1[]memory=Returned([],final) /\
 empty_source_loop_trace iw body lower upper memory entries final /\
 map source_entry_index entries=half_dot_iteration_indices lower(Z.to_nat(upper-lower)).
Proof.
 induction fuel as[|fuel IH];intros iw body lower upper memory entries final Collected;
 unfold collect_empty_source_loop in Collected;fold collect_empty_source_loop in Collected;
 destruct(lower<?upper)eqn:Active.
 - discriminate.
 - inversion Collected;subst;split;[unfold run_runtime_for;cbn[run_typed_for];rewrite Active;reflexivity|].
   split;[constructor;apply Z.ltb_ge;exact Active|].
   rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));reflexivity.
 - destruct(signed_index_rangeb iw(lower+1))eqn:Range;[|discriminate].
   destruct(body lower[]memory)as[[values next]|reason| |reason|reason]eqn:Body;
     cbn[bind_execution]in Collected;try discriminate.
   destruct(runtime_arguments_check iw[]values)eqn:Values;[|discriminate].
   apply checked_empty_source_result in Values;subst values.
   destruct(collect_empty_source_loop fuel iw body(lower+1)upper next)as[[following written]|reason| |reason|reason]eqn:Following;
     cbn[bind_execution]in Collected;try discriminate.
   inversion Collected;subst entries final.
   destruct(IH _ _ _ _ _ _ _ Following)as[Run[Trace Indices]].
   split.
   + unfold run_runtime_for;cbn[run_typed_for];rewrite Active,Range.
     unfold check_typed_region_result;rewrite Body;cbn[bind_execution runtime_arguments_check];exact Run.
   + split;[constructor;[apply Z.ltb_lt;exact Active|exact Range|exact Body|exact Trace]|].
     cbn[map];rewrite(half_dot_active_count lower upper ltac:(apply Z.ltb_lt;exact Active));cbn[half_dot_iteration_indices];rewrite Indices;reflexivity.
 - inversion Collected;subst;split;[unfold run_runtime_for;cbn[run_typed_for];rewrite Active;reflexivity|].
   split;[constructor;apply Z.ltb_ge;exact Active|].
   rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));reflexivity.
Qed.
Theorem collect_empty_source_loop_complete:forall fuel iw body lower upper memory values final,
 run_runtime_for fuel iw[]body lower upper 1[]memory=Returned(values,final)->
 values=[] /\exists entries,collect_empty_source_loop fuel iw body lower upper memory=Returned(entries,final).
Proof.
 induction fuel as[|fuel IH];intros iw body lower upper memory values final Run;
 unfold run_runtime_for in Run;cbn[run_typed_for]in Run;destruct(lower<?upper)eqn:Active.
 - discriminate.
 - inversion Run;subst;split;[reflexivity|exists[];unfold collect_empty_source_loop;rewrite Active;reflexivity].
 - destruct(signed_index_rangeb iw(lower+1))eqn:Range;[|discriminate].
   unfold check_typed_region_result in Run.
   destruct(body lower[]memory)as[[returned next]|reason| |reason|reason]eqn:Body;
     cbn[bind_execution]in Run;try discriminate.
   destruct(runtime_arguments_check iw[]returned)eqn:Typed;[|discriminate].
   apply checked_empty_source_result in Typed;subst returned;cbn[bind_execution]in Run.
   destruct(IH _ _ _ _ _ _ _ Run)as[Values[following Collected]].
   split;[exact Values|]. exists({|source_entry_index:=lower;source_entry_before:=memory;source_entry_after:=next|}::following).
   unfold collect_empty_source_loop;fold collect_empty_source_loop;rewrite Active,Range,Body;cbn[bind_execution runtime_arguments_check].
   rewrite Collected;reflexivity.
 - inversion Run;subst;split;[reflexivity|exists[];unfold collect_empty_source_loop;rewrite Active;reflexivity].
Qed.
Theorem empty_source_loop_entry_execution:forall iw body lower upper memory entries final entry,
 empty_source_loop_trace iw body lower upper memory entries final ->In entry entries ->
 body(source_entry_index entry)[](source_entry_before entry)=Returned([],source_entry_after entry).
Proof.
 intros iw body lower upper memory entries final entry Trace;induction Trace;intros Member;[contradiction|].
 destruct Member as[<-|Member];[exact H1|apply IHTrace;exact Member].
Qed.
Theorem empty_source_loop_entry_range:forall iw body lower upper memory entries final entry,
 empty_source_loop_trace iw body lower upper memory entries final ->In entry entries ->
 lower<=source_entry_index entry<upper.
Proof.
 intros iw body lower upper memory entries final entry Trace;induction Trace;intros Member;[contradiction|].
 destruct Member as[<-|Member];[cbn;lia|]. specialize(IHTrace Member);lia.
Qed.
Theorem source_iteration_indices_complete : forall count lower index,
 lower<=index<lower+Z.of_nat count ->In index(half_dot_iteration_indices lower count).
Proof.
 induction count as[|count IH];intros lower index Range;[cbn in Range;lia|].
 cbn[half_dot_iteration_indices];destruct(Z.eq_dec index lower)as[->|Different];[left;reflexivity|].
 right;apply IH;rewrite Nat2Z.inj_succ in Range;lia.
Qed.
Theorem collected_source_entries_complete:forall fuel iw body lower upper memory entries final index,
 collect_empty_source_loop fuel iw body lower upper memory=Returned(entries,final)->
 lower<=index<upper ->exists entry,In entry entries /\source_entry_index entry=index.
Proof.
 intros fuel iw body lower upper memory entries final index Collected Range.
 destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected)as[_[_ Indices]].
 assert(In index(map source_entry_index entries)).
 { rewrite Indices;apply source_iteration_indices_complete;rewrite Z2Nat.id by lia;lia. }
 apply in_map_iff in H as[entry[Value Member]];exists entry;split;[exact Member|exact Value].
Qed.
Theorem collected_source_entries_unique:forall fuel iw body lower upper memory entries final,
 collect_empty_source_loop fuel iw body lower upper memory=Returned(entries,final)->NoDup(map source_entry_index entries).
Proof.
 intros;destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ H)as[_[_ ->]];apply half_dot_iteration_indices_unique.
Qed.
Definition empty_source_region_body fuel iw cfg context parent induction body:runtime_loop_body:=
 fun index values memory=>bind_execution(bind_runtime_values parent[induction](ScalarBinding(make_bits iw Index index)::values))
   (fun local=>eval_region_in_context fuel iw cfg context YieldExit[]body local memory).
Theorem empty_source_region_entry_focus:forall iw cfg context fuel parent induction body lower upper memory entries final entry,
 empty_source_loop_trace iw(empty_source_region_body fuel iw cfg context parent induction body)lower upper memory entries final ->
 In entry entries ->exists local,
 bind_runtime_values parent[induction][ScalarBinding(make_bits iw Index(source_entry_index entry))]=Returned local /\
 eval_region_in_context fuel iw cfg context YieldExit[]body local(source_entry_before entry)=Returned([],source_entry_after entry).
Proof.
 intros;pose proof(empty_source_loop_entry_execution _ _ _ _ _ _ _ _ H H0)as Body.
 unfold empty_source_region_body in Body.
 destruct(bind_runtime_values parent[induction][ScalarBinding(make_bits iw Index(source_entry_index entry))])
   as[local|reason| |reason|reason]eqn:Bound;cbn[bind_execution]in Body;try discriminate.
 exists local;auto.
Qed.
