(** A decoded readonly prefix followed by one exact i32 carry addition.
    The term observer executes the source prefix with a zero carry. It is
    independent of the running accumulator; no caller supplies a term flag. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR
 RuntimeStructured RuntimeTypes RuntimeBinding ExecutionOutcome NormalizedPrimitive NormalizedTernaryDot.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext I32Subgroup.
From Kcert.Analyses Require Import execution.StructuredEquality readonly.ReadonlyRegion
 prefix.PrefixExecution prefix.FloatingPrefixExecution halfdot.HalfDotForm halfdot.HalfDotPrefixTransport
 vector.Fp16LoadRunExecution integer.TernaryDotExecution integer.SourceI32Fold.
Import ListNotations.
Open Scope Z_scope.

Definition source_i32_add_operation := scalar_declaration (Binary Add)
 [Integer W32;Integer W32] (Integer W32) [].
Record source_i32_form := {source_i32_prefix:list structured_instruction;
 source_i32_carry:nat;source_i32_term:nat;source_i32_next:nat}.
Definition source_i32_tail form := RegionDo
 (ScalarInstruction(source_i32_next form)source_i32_add_operation[source_i32_carry form;source_i32_term form])
 (RegionEnd YieldExit[source_i32_next form]).
Definition source_i32_form_region form := fold_right RegionDo(source_i32_tail form)(source_i32_prefix form).
Definition source_i32_formb form :=
 negb(Nat.eqb(source_i32_term form)(source_i32_carry form)) &&
 forallb(half_dot_prefix_instructionb(source_i32_carry form))(source_i32_prefix form).
Definition parse_source_i32_tail carry body:option source_i32_form :=
 match body with
 |RegionDo(ScalarInstruction next _ [first;term])(RegionEnd YieldExit[returned])=>
   Some{|source_i32_prefix:=[];source_i32_carry:=carry;source_i32_term:=term;source_i32_next:=next|}
 |_=>None end.
Definition describe_source_i32_tail carry body := match parse_source_i32_tail carry body with
 |Some form=>if structured_region_equalb body(source_i32_tail form)&&source_i32_formb form then Some form else None
 |None=>None end.
Fixpoint describe_source_i32_form carry body:option source_i32_form :=
 match describe_source_i32_tail carry body with
 |Some form=>Some form
 |None=>match body with
 |RegionDo instruction following=>if half_dot_prefix_instructionb carry instruction then
   match describe_source_i32_form carry following with
   |Some form=>Some{|source_i32_prefix:=instruction::source_i32_prefix form;
     source_i32_carry:=source_i32_carry form;source_i32_term:=source_i32_term form;source_i32_next:=source_i32_next form|}
   |None=>None end else None
 |_=>None end end.

Lemma source_i32_tail_checked:forall carry body form,
 describe_source_i32_tail carry body=Some form ->
 body=source_i32_form_region form /\source_i32_formb form=true /\source_i32_carry form=carry.
Proof.
 intros carry body form Checked;unfold describe_source_i32_tail in Checked.
 destruct(parse_source_i32_tail carry body)as[candidate|]eqn:Parsed;[|discriminate].
 destruct(_&&_)eqn:Shape;[|discriminate];injection Checked as <-.
 apply Bool.andb_true_iff in Shape as[Body Valid];apply structured_region_equalb_spec in Body.
 unfold parse_source_i32_tail in Parsed.
 repeat match type of Parsed with context[match ?x with _=>_ end]=>destruct x end;
  try discriminate;injection Parsed as <-;cbn[source_i32_form_region source_i32_prefix fold_right];auto.
Qed.
Theorem source_i32_form_checked:forall body carry form,
 describe_source_i32_form carry body=Some form ->
 body=source_i32_form_region form /\source_i32_formb form=true /\source_i32_carry form=carry.
Proof.
 induction body as[kind ids|instruction following IH];intros carry form Checked;
  cbn[describe_source_i32_form]in Checked;
  destruct(describe_source_i32_tail carry _)as[tail|]eqn:Tail.
 all:try(injection Checked as <-;apply source_i32_tail_checked in Tail;exact Tail).
 - discriminate.
 - destruct(half_dot_prefix_instructionb carry instruction)eqn:Prefix;[|discriminate].
   destruct(describe_source_i32_form carry following)as[rest|]eqn:Rest;[|discriminate].
   injection Checked as <-;destruct(IH _ _ Rest)as[Body[Valid Carry]].
   split.
   + unfold source_i32_form_region in Body|-*;cbn[source_i32_prefix source_i32_carry source_i32_term source_i32_next fold_right];rewrite Body;reflexivity.
   + split;[|exact Carry].
     unfold source_i32_formb in Valid|-*;cbn[source_i32_prefix source_i32_carry source_i32_term source_i32_next forallb].
     rewrite Carry in Valid;rewrite Carry,Prefix;exact Valid.
Qed.

Lemma source_i32_prefix_run:forall instructions fuel iw cfg context env memory remaining local final,
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final)) ->
 run_executes iw cfg context instructions env memory local final.
Proof.
 induction instructions;intros fuel iw cfg context env memory remaining local final Run.
 - injection Run as <- <- <-;constructor.
 - cbn[eval_instruction_prefix]in Run.
   destruct(check_execution_context iw context)as[[]| | | |];cbn[bind_execution]in Run;try discriminate.
   destruct fuel;[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)a env memory)
    as[[middle state]| | | |]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   econstructor;[exact Step|eapply IHinstructions;exact Run].
Qed.
Theorem source_i32_tail_value:forall form fuel cfg context env memory initial term values final,
 env(source_i32_carry form)=Some(source_i32_binding initial) ->
 env(source_i32_term form)=Some(source_i32_binding term) ->
 eval_region_in_context fuel Index64 cfg context YieldExit[ScalarType(Integer W32)]
  (source_i32_tail form)env memory=Returned(values,final) ->
 values=[source_i32_binding(subgroup_i32_add initial term)] /\final=memory.
Proof.
 intros form fuel cfg context env memory initial term values final Initial Term Run.
 change(eval_region_in_context fuel Index64 cfg context YieldExit[ScalarType(Integer W32)]
  (fold_right RegionDo(RegionEnd YieldExit[source_i32_next form])
   [ScalarInstruction(source_i32_next form)source_i32_add_operation[source_i32_carry form;source_i32_term form]])env memory=
  Returned(values,final))in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Yield]]]].
 destruct(readonly_run_facts _ _ _
  [ScalarInstruction(source_i32_next form)source_i32_add_operation[source_i32_carry form;source_i32_term form]]
  _ _ _ _ ltac:(repeat constructor)
  (source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Prefix))as[Memory[Preserved[Facts Fresh]]];subst state.
 inversion Facts as[|? ? Fact Rest];subst.
 assert(Recipe:dot_recipe_fact cfg context memory local
  (DotScalarRecipe(source_i32_next form)(Binary Add)[Integer W32;Integer W32](Integer W32)
   [source_i32_carry form;source_i32_term form])).
 { destruct Fact as[args[value[Args[Value Bound]]]].
   exists source_i32_add_operation,args,value;repeat split;try reflexivity;assumption. }
 pose proof(dot_binary_fact_payload _ _ _ _ _ _ _ _ _ initial term(initial+term)Recipe
  (Preserved _ _ Initial)(Preserved _ _ Term)eq_refl)as Result.
 change(local(source_i32_next form)=Some(source_i32_binding(subgroup_i32_add initial term)))in Result.
 destruct(yield_one_returned _ _ _ _ _ _ _ _ _ _ Yield)as[value[Bound[Values Last]]].
 rewrite Result in Bound;injection Bound as <-;split;assumption.
Qed.

Theorem source_i32_form_value:forall form fuel cfg context env memory initial term values final,
 source_i32_formb form=true ->
 env(source_i32_carry form)=Some(source_i32_binding initial) ->
 (forall remaining local state,
  eval_instruction_prefix fuel Index64 cfg context(source_i32_prefix form)env memory=Returned(remaining,(local,state)) ->
  local(source_i32_term form)=Some(source_i32_binding term)) ->
 eval_region_in_context fuel Index64 cfg context YieldExit[ScalarType(Integer W32)]
  (source_i32_form_region form)env memory=Returned(values,final) ->
 values=[source_i32_binding(subgroup_i32_add initial term)] /\final=memory.
Proof.
 intros form fuel cfg context env memory initial term values final Checked Initial Term Run.
 apply Bool.andb_true_iff in Checked as[Different PrefixChecked].
 unfold source_i32_form_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Tail]]]].
 assert(State:state=memory).
 { eapply readonly_prefix_memory;[|exact Prefix].
   apply forallb_forall;intros instruction Member;apply half_dot_prefix_readonly with(carry:=source_i32_carry form).
   rewrite forallb_forall in PrefixChecked;apply PrefixChecked;exact Member. }
 subst state;eapply source_i32_tail_value;[|apply(Term _ _ _ Prefix)|exact Tail].
 eapply instruction_prefix_preserves_existing;[exact Prefix|exact Initial].
Qed.

Definition source_i32_loop_body form fuel cfg context parent induction :=
 fun iv carried memory=>bind_execution
  (bind_runtime_values parent[induction;source_i32_carry form](ScalarBinding(make_bits Index64 Index iv)::carried))
  (fun env=>eval_region_in_context fuel Index64 cfg context YieldExit[ScalarType(Integer W32)]
   (source_i32_form_region form)env memory).
Definition observe_source_i32_term form fuel cfg context parent induction index memory:option Z :=
 match bind_runtime_values parent[induction;source_i32_carry form]
  [ScalarBinding(make_bits Index64 Index(Z.of_nat index));source_i32_binding 0]with
 |Returned env=>match eval_instruction_prefix fuel Index64 cfg context(source_i32_prefix form)env memory with
   |Returned(_, (local,_))=>match local(source_i32_term form)with
     |Some(ScalarBinding(Bits(Integer W32)value))=>Some value|_=>None end
   |_=>None end
 |_=>None end.

Lemma source_i32_bindings_except:forall parent induction carry iv initial first env,
 bind_fresh parent induction(ScalarBinding(make_bits Index64 Index iv))=Returned first ->
 bind_fresh first carry(source_i32_binding initial)=Returned env ->
 exists zero,
 bind_runtime_values parent[induction;carry][ScalarBinding(make_bits Index64 Index iv);source_i32_binding 0]=Returned zero /\
 environments_agree_except carry env zero.
Proof.
 intros parent induction carry iv initial first env Induction Carry.
 unfold bind_fresh in Carry;destruct(first carry)eqn:Absent;[discriminate|].
 injection Carry as <-.
 exists(fun id=>if Nat.eqb id carry then Some(source_i32_binding 0)else first id);split.
 - cbn[bind_runtime_values];rewrite Induction;cbn[bind_execution];unfold bind_fresh;rewrite Absent;reflexivity.
 - intros id Different;assert(Id:Nat.eqb id carry=false)by(apply Nat.eqb_neq;exact Different);rewrite Id;reflexivity.
Qed.
Theorem source_i32_observed_summary:forall form fuel cfg context parent induction count term memory,
 source_i32_formb form=true ->
 (forall index,(index<count)%nat ->observe_source_i32_term form fuel cfg context parent induction index memory=Some(term index)) ->
 source_i32_iteration_summary count(source_i32_loop_body form fuel cfg context parent induction)term memory.
Proof.
 intros form fuel cfg context parent induction count term memory Checked Observations index initial values final Bound InitialRange Run.
 unfold source_i32_loop_body in Run;cbn[bind_runtime_values]in Run.
 destruct(bind_fresh parent induction(ScalarBinding(make_bits Index64 Index(Z.of_nat index))))
  as[first| | | |]eqn:Induction;cbn[bind_execution]in Run;try discriminate.
 destruct(bind_fresh first(source_i32_carry form)(source_i32_binding initial))as[env| | | |]eqn:Carry;
  cbn[bind_execution bind_runtime_values]in Run;try discriminate.
 eapply source_i32_form_value;[exact Checked|eapply bind_fresh_lookup;exact Carry| |exact Run].
 intros remaining local state Prefix.
 apply Bool.andb_true_iff in Checked as[Different PrefixChecked].
 apply Bool.negb_true_iff,Nat.eqb_neq in Different.
 destruct(source_i32_bindings_except _ _ _ _ _ _ _ Induction Carry)as[zero[Zero Agree]].
 destruct(half_dot_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ PrefixChecked Agree Prefix)
  as[after[Other[Same[OriginalCarry ZeroCarry]]]].
 specialize(Observations index Bound);unfold observe_source_i32_term in Observations;rewrite Zero,Other in Observations.
 destruct(after(source_i32_term form))as[[[ty value|ty]| | |]|]eqn:Observed;try discriminate.
 destruct ty as[width|];[destruct width|];try discriminate.
 injection Observations as <-;rewrite(Same _ Different);exact Observed.
Qed.
