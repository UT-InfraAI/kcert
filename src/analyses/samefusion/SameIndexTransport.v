(** * Transport of straight-line primitive instruction lists for same-index fusion.
    A list of scalar, floating and load instructions run in one environment
    and memory is run again under an SSA renaming in another environment and
    another memory that agrees on every allocation the loads read. The
    renamed run is not constructed: both runs are given, and the lemma relates
    their results. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame ScopedStructuredRenaming RuntimeResultReadFrames.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
Import ListNotations.

Definition fusion_primitiveb instruction := match instruction with
 | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _=>true | _=>false end.
Definition fusion_load_view instruction := match instruction with LoadInstruction _ view _=>[view] | _=>[] end.
Definition fusion_load_views instructions := flat_map fusion_load_view instructions.
Definition fusion_result_ids instructions := flat_map instruction_result_ids instructions.

(** Every load of the list reads a view bound in [env] whose allocation agrees. *)
Definition loads_agree (instructions:list structured_instruction) (env:runtime_environment) (memory other:byte_memory) : Prop :=
 forall view,In view (fusion_load_views instructions) -> exists binding layout,env view=Some binding /\
   runtime_view_layout binding=Some layout /\ allocation_agree memory other (view_allocation layout).
Lemma loads_agree_tail : forall instruction following env local memory other,
 existing_bindings_preserved env local -> loads_agree (instruction::following) env memory other ->
 loads_agree following local memory other.
Proof.
 intros instruction following env local memory other Preserved Agree view Member.
 destruct(Agree view ltac:(cbn[fusion_load_views flat_map];apply in_or_app;right;exact Member))
   as[binding[layout[Bound[Layout Same]]]].
 exists binding,layout;split;[apply Preserved;exact Bound|split;assumption].
Qed.

Lemma primitive_memory_transport : forall iw cfg context fuel run fuel' run' instruction env memory other local final,
 fusion_primitiveb instruction=true -> loads_agree [instruction] env memory other ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
 final=memory /\ eval_instruction_in_context iw cfg context fuel' run' instruction env other=Returned (local,other).
Proof.
 intros iw cfg context fuel run fuel' run' instruction env memory other local final Primitive Agree Execute.
 destruct instruction;cbn[fusion_primitiveb]in Primitive;try discriminate;
 unfold eval_instruction_in_context in Execute|-*;
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
 - destruct(lookup_scalars env operands)as[args|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(eval_scalar iw operation args)as[value|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh env result(ScalarBinding value))as[next|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   injection Execute as <- <-;auto.
 - destruct(Agree view ltac:(left;reflexivity))as[binding[layout[Bound[Layout Same]]]].
   destruct(lookup_runtime_view env view)as[source|r| |r|r]eqn:Lookup;cbn[bind_execution]in Execute|-*;try discriminate.
   assert(Source:source=binding).
   { unfold lookup_runtime_view in Lookup;rewrite Bound in Lookup.
     destruct binding;cbn in Layout;try discriminate;injection Lookup as <-;reflexivity. }
   subst source.
   destruct(lookup_scalars env indices)as[args|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   rewrite<-(runtime_load_agree _ _ _ _ _ _ _ args Layout Same).
   destruct(eval_runtime_memref_load iw cfg(execution_access_context context)memory binding args)
     as[value|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh env result value)as[next|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   injection Execute as <- <-;auto.
 - destruct(lookup_bindings env operands)as[args|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(eval_floating_in(config_hardware cfg)iw operation args)as[value|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh env result value)as[next|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   injection Execute as <- <-;auto.
Qed.

(** Pairwise renamed primitive lists. *)
Fixpoint renamed_primitives (scope:nat->Prop) rename (source target:list structured_instruction) : Prop :=
 match source,target with
 | [],[]=>True
 | instruction::following,renamed::rest=>scoped_primitive_ids scope instruction /\
     vector_rename_instruction rename instruction=Some renamed /\ renamed_primitives scope rename following rest
 | _,_=>False end.
Fixpoint renamed_primitivesb support rename (source target:list structured_instruction) : bool :=
 match source,target with
 | [],[]=>true
 | instruction::following,renamed::rest=>
     match certify_scoped_primitive support rename instruction renamed with
     | Some _=>renamed_primitivesb support rename following rest | None=>false end
 | _,_=>false end.
Theorem renamed_primitivesb_sound : forall support rename source target,
 renamed_primitivesb support rename source target=true -> renamed_primitives (fun id=>In id support) rename source target.
Proof.
 intros support rename;induction source as[|instruction following IH];intros[|renamed rest]Check;
 cbn[renamed_primitivesb]in Check;try discriminate;[exact I|].
 destruct(certify_scoped_primitive support rename instruction renamed)as[[Ids Rename]|];[|discriminate].
 split;[exact Ids|];split;[exact Rename|apply IH;exact Check].
Qed.
Lemma renamed_primitives_app : forall scope rename first second first' second',
 renamed_primitives scope rename first first' -> renamed_primitives scope rename second second' ->
 renamed_primitives scope rename (first++second) (first'++second').
Proof.
 intros scope rename first;induction first as[|instruction following IH];intros second[|renamed rest]second' A B;
 cbn in A;try contradiction;[exact B|].
 destruct A as[Ids[Rename Tail]];cbn;split;[exact Ids|];split;[exact Rename|apply IH;assumption].
Qed.
Lemma renamed_primitives_length : forall scope rename source target,
 renamed_primitives scope rename source target -> length source=length target.
Proof.
 intros scope rename source;induction source as[|i rest IH];intros[|j js]H;cbn in H;try contradiction;[reflexivity|].
 cbn;f_equal;apply IH;apply H.
Qed.
Lemma renamed_primitive_kind : forall rename instruction renamed,
 vector_rename_instruction rename instruction=Some renamed -> fusion_primitiveb instruction=fusion_primitiveb renamed.
Proof. intros rename instruction renamed E;destruct instruction;cbn in E;try discriminate;injection E as <-;reflexivity. Qed.
Lemma renamed_primitives_scope : forall (scope wider:nat->Prop) rename source target,
 (forall id,scope id -> wider id) -> renamed_primitives scope rename source target -> renamed_primitives wider rename source target.
Proof.
 intros scope wider rename source;induction source as[|i rest IH];intros[|j js]Wider H;cbn in H|-*;try contradiction;[exact I|].
 destruct H as[[ids[Ids Included]][Rename Tail]];split;[|split;[exact Rename|apply IH;assumption]].
 exists ids;split;[exact Ids|];eapply Forall_impl;[exact Wider|exact Included].
Qed.

Theorem primitive_prefix_transport : forall instructions renamed scope rename iw cfg context fuel fuel'
 first second memory other remaining local final remaining' local' final',
 check_execution_context iw context=Returned tt -> forallb fusion_primitiveb instructions=true ->
 renamed_primitives scope rename instructions renamed ->
 scoped_renaming_injective scope rename -> scoped_renamed_environment scope rename first second ->
 loads_agree instructions first memory other ->
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned (remaining,(local,final)) ->
 eval_instruction_prefix fuel' iw cfg context renamed second other=Returned (remaining',(local',final')) ->
 final=memory /\ final'=other /\ scoped_renamed_environment scope rename local local'.
Proof.
 induction instructions as[|instruction following IH];
 intros[|renamed rest]scope rename iw cfg context fuel fuel' first second memory other remaining local final remaining' local' final'
 Context Primitive Related Injective Agree Loads Source Target;cbn[renamed_primitives]in Related;try contradiction.
 - cbn in Source,Target;injection Source as _ <- <-;injection Target as _ <- <-;auto.
 - destruct Related as[Ids[Rename Tail]];cbn[forallb]in Primitive;apply Bool.andb_true_iff in Primitive as[Head Rest].
   cbn[eval_instruction_prefix]in Source,Target;rewrite Context in Source,Target;cbn[bind_execution]in Source,Target.
   destruct fuel as[|fuel];[discriminate|];destruct fuel' as[|fuel'];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction first memory)
     as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Source;try discriminate.
   assert(HeadLoads:loads_agree[instruction]first memory other).
   { intros view Member;apply Loads;cbn[fusion_load_views flat_map];apply in_or_app;left;
     cbn[fusion_load_views flat_map app]in Member;rewrite app_nil_r in Member;exact Member. }
   destruct(primitive_memory_transport iw cfg context fuel(eval_region_in_context fuel iw cfg context)fuel
     (eval_region_in_context fuel iw cfg context)instruction first memory other middle state Head HeadLoads Step)as[-> Other].
   destruct(scoped_renamed_primitive scope rename iw cfg context fuel fuel'(eval_region_in_context fuel iw cfg context)
     (eval_region_in_context fuel' iw cfg context)instruction renamed first second other middle other
     Context Injective Agree Ids Rename Other)as[after[Mapped Updated]].
   rewrite Mapped in Target;cbn[bind_execution]in Target.
   eapply IH;[exact Context|exact Rest|exact Tail|exact Injective|exact Updated| |exact Source|exact Target].
   eapply loads_agree_tail;[|exact Loads].
   eapply structured_instruction_preserves_existing;exact Step.
Qed.

(** Results bound by a successful prefix were unbound before it. *)
Lemma primitive_result_fresh : forall iw cfg context fuel run instruction env memory local final id,
 fusion_primitiveb instruction=true ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
 In id (instruction_result_ids instruction) -> env id=None.
Proof.
 intros iw cfg context fuel run instruction env memory local final id Primitive Execute Member.
 destruct instruction;cbn[fusion_primitiveb]in Primitive;try discriminate;
 cbn[instruction_result_ids]in Member;destruct Member as[<-|[]];
 unfold eval_instruction_in_context in Execute;
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Execute;try discriminate;
 repeat match type of Execute with
 | context[bind_execution(bind_fresh ?e ?i ?v)_]=>unfold bind_fresh in Execute;destruct(e i);[discriminate|reflexivity]
 | context[bind_execution ?outcome _]=>let value:=fresh"value"in
     destruct outcome as[value|r| |r|r];cbn[bind_execution]in Execute;try discriminate end.
Qed.
Theorem primitive_prefix_results_fresh : forall instructions iw cfg context fuel env memory remaining local final id,
 forallb fusion_primitiveb instructions=true ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
 In id (fusion_result_ids instructions) -> env id=None.
Proof.
 induction instructions as[|instruction following IH];intros iw cfg context fuel env memory remaining local final id
 Primitive Execute Member;[contradiction|].
 cbn[forallb]in Primitive;apply Bool.andb_true_iff in Primitive as[Head Rest].
 cbn[eval_instruction_prefix]in Execute;destruct(check_execution_context iw context)as[[]|r| |r|r];
 cbn[bind_execution]in Execute;try discriminate;destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
 cbn[fusion_result_ids flat_map]in Member;apply in_app_or in Member as[Member|Member].
 - eapply primitive_result_fresh;eassumption.
 - destruct(env id)as[value|]eqn:Bound;[|reflexivity].
   pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Step id value Bound)as Later.
   rewrite(IH _ _ _ _ _ _ _ _ _ _ Rest Execute Member)in Later;discriminate.
Qed.
Theorem primitive_prefix_memory : forall instructions iw cfg context fuel env memory remaining local final,
 forallb fusion_primitiveb instructions=true ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) -> final=memory.
Proof.
 induction instructions as[|instruction following IH];intros iw cfg context fuel env memory remaining local final Primitive Execute;
 cbn[eval_instruction_prefix]in Execute;[injection Execute as _ _ <-;reflexivity|].
 cbn[forallb]in Primitive;apply Bool.andb_true_iff in Primitive as[Head Rest].
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Execute;try discriminate.
 destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
 assert(Loads:loads_agree[instruction]env memory memory).
 { intros view Member;destruct instruction;cbn in Member;try contradiction;destruct Member as[Same|[]];subst view.
   unfold eval_instruction_in_context in Step;destruct(check_execution_context iw context)as[[]|r| |r|r];
   cbn[bind_execution]in Step;try discriminate;unfold lookup_runtime_view in Step;
   match type of Step with context[env ?v]=>destruct(env v)as[[ | | | ]|]eqn:Bound end;
   cbn[bind_execution]in Step;try discriminate;
   eexists;eexists;(split;[reflexivity|split;[reflexivity|apply allocation_agree_refl]]). }
 destruct(primitive_memory_transport _ _ _ _ _ fuel(eval_region_in_context fuel iw cfg context)_ _ _ _ _ _ Head Loads Step)
   as[-> _].
 eapply IH;eassumption.
Qed.

Lemma prefix_app : forall first second fuel iw cfg context env memory,
 eval_instruction_prefix fuel iw cfg context (first++second) env memory=
 bind_execution (eval_instruction_prefix fuel iw cfg context first env memory)
   (fun '(remaining,(local,state))=>eval_instruction_prefix remaining iw cfg context second local state).
Proof.
 induction first as[|instruction following IH];intros;[reflexivity|].
 cbn[app eval_instruction_prefix];destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution];try reflexivity.
 destruct fuel as[|fuel];[reflexivity|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[local state]|r| |r|r];cbn[bind_execution];try reflexivity.
 apply IH.
Qed.
Lemma prefix_app_returned : forall first second fuel iw cfg context env memory remaining local final,
 eval_instruction_prefix fuel iw cfg context (first++second) env memory=Returned (remaining,(local,final)) ->
 exists middle middle_env middle_memory,
   eval_instruction_prefix fuel iw cfg context first env memory=Returned (middle,(middle_env,middle_memory)) /\
   eval_instruction_prefix middle iw cfg context second middle_env middle_memory=Returned (remaining,(local,final)).
Proof.
 intros;rewrite prefix_app in H.
 destruct(eval_instruction_prefix fuel iw cfg context first env memory)as[[middle[middle_env middle_memory]]|r| |r|r];
 cbn[bind_execution]in H;try discriminate;exists middle,middle_env,middle_memory;auto.
Qed.
Lemma prefix_preserves : forall instructions fuel iw cfg context env memory remaining local final,
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
 existing_bindings_preserved env local.
Proof. intros;intros id value Bound;eapply instruction_prefix_preserves_existing;eassumption. Qed.

Lemma renamed_primitives_results : forall scope rename source target,
 renamed_primitives scope rename source target -> fusion_result_ids target=map rename (fusion_result_ids source).
Proof.
 intros scope rename source;induction source as[|i rest IH];intros[|j js]H;cbn in H;try contradiction;[reflexivity|].
 destruct H as[_[Rename Tail]];cbn[fusion_result_ids flat_map];rewrite map_app;
 change(flat_map instruction_result_ids js)with(fusion_result_ids js);change(flat_map instruction_result_ids rest)with(fusion_result_ids rest).
 rewrite(IH _ Tail);f_equal;destruct i;cbn in Rename;try discriminate;injection Rename as <-;reflexivity.
Qed.
Lemma renamed_primitives_primitive : forall scope rename source target,
 renamed_primitives scope rename source target -> forallb fusion_primitiveb source=forallb fusion_primitiveb target.
Proof.
 intros scope rename source;induction source as[|i rest IH];intros[|j js]H;cbn in H;try contradiction;[reflexivity|].
 destruct H as[_[Rename Tail]];cbn[forallb];rewrite(renamed_primitive_kind _ _ _ Rename),(IH _ Tail);reflexivity.
Qed.
Lemma lookup_binding_some : forall env id value,lookup_binding env id=Returned value -> env id=Some value.
Proof. intros env id value H;unfold lookup_binding in H;destruct(env id)as[[ | | | ]|];try discriminate;injection H as <-;reflexivity. Qed.
Lemma lookup_runtime_view_some : forall env id value,lookup_runtime_view env id=Returned value -> env id=Some value.
Proof. intros env id value H;unfold lookup_runtime_view in H;destruct(env id)as[[ | | | ]|];try discriminate;injection H as <-;reflexivity. Qed.
Lemma lookup_runtime_view_layout : forall env id value layout,
 env id=Some value -> runtime_view_layout value=Some layout -> lookup_runtime_view env id=Returned value.
Proof. intros env id value layout E L;unfold lookup_runtime_view;rewrite E;destruct value;cbn in L;try discriminate;reflexivity. Qed.
Lemma bind_fresh_shape : forall env id value local,
 bind_fresh env id value=Returned local -> env id=None /\ local id=Some value /\ forall other,other<>id -> local other=env other.
Proof.
 intros env id value local H;unfold bind_fresh in H;destruct(env id)eqn:E;[discriminate|];injection H as <-.
 split;[reflexivity|];split;[rewrite Nat.eqb_refl;reflexivity|].
 intros other Different;apply Nat.eqb_neq in Different;rewrite Different;reflexivity.
Qed.
Lemma scoped_renaming_injective_subset : forall (scope wider:nat->Prop) rename,
 (forall id,scope id -> wider id) -> scoped_renaming_injective wider rename -> scoped_renaming_injective scope rename.
Proof. intros scope wider rename Sub Injective first second F S E;apply Injective;auto. Qed.

Lemma primitive_result_bound : forall iw cfg context fuel run instruction env memory local final id,
 fusion_primitiveb instruction=true ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
 In id (instruction_result_ids instruction) -> local id<>None.
Proof.
 intros iw cfg context fuel run instruction env memory local final id Primitive Execute Member.
 destruct instruction;cbn[fusion_primitiveb]in Primitive;try discriminate;
 cbn[instruction_result_ids]in Member;destruct Member as[<-|[]];
 unfold eval_instruction_in_context in Execute;
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Execute;try discriminate;
 repeat match type of Execute with
 | context[bind_execution(bind_fresh ?e ?i ?v)_]=>
     let Fresh:=fresh"Fresh"in destruct(bind_fresh e i v)as[next|r| |r|r]eqn:Fresh;cbn[bind_execution]in Execute;
     try discriminate;injection Execute as <- _;destruct(bind_fresh_shape _ _ _ _ Fresh)as[_[Here _]];rewrite Here;discriminate
 | context[bind_execution ?outcome _]=>let value:=fresh"value"in
     destruct outcome as[value|r| |r|r];cbn[bind_execution]in Execute;try discriminate end.
Qed.
Theorem primitive_prefix_results_bound : forall instructions iw cfg context fuel env memory remaining local final id,
 forallb fusion_primitiveb instructions=true ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
 In id (fusion_result_ids instructions) -> local id<>None.
Proof.
 induction instructions as[|instruction following IH];intros iw cfg context fuel env memory remaining local final id
 Primitive Execute Member;[contradiction|].
 cbn[forallb]in Primitive;apply Bool.andb_true_iff in Primitive as[Head Rest].
 cbn[eval_instruction_prefix]in Execute;destruct(check_execution_context iw context)as[[]|r| |r|r];
 cbn[bind_execution]in Execute;try discriminate;destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
 cbn[fusion_result_ids flat_map]in Member;apply in_app_or in Member as[Member|Member];[|eapply IH;eassumption].
 pose proof(primitive_result_bound _ _ _ _ _ _ _ _ _ _ _ Head Step Member)as Bound.
 destruct(middle id)as[value|]eqn:Value;[|contradiction].
 rewrite(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Execute id value Value);discriminate.
Qed.

Theorem prefix_constant_value : forall instructions iw cfg context fuel env memory remaining local final id operation,
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
 In (ScalarInstruction id operation []) instructions ->
 exists value,eval_scalar iw operation []=Returned value /\ local id=Some (ScalarBinding value).
Proof.
 induction instructions as[|instruction following IH];intros iw cfg context fuel env memory remaining local final id operation
 Execute Member;[contradiction|].
 cbn[eval_instruction_prefix]in Execute;destruct(check_execution_context iw context)as[[]|r| |r|r]eqn:Context;
 cbn[bind_execution]in Execute;try discriminate;destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
 destruct Member as[Same|Member];[subst instruction|eapply IH;eassumption].
 unfold eval_instruction_in_context in Step;rewrite Context in Step;cbn[bind_execution lookup_scalars]in Step.
 destruct(eval_scalar iw operation[])as[value|r| |r|r];cbn[bind_execution]in Step;try discriminate.
 destruct(bind_fresh env id(ScalarBinding value))as[next|r| |r|r]eqn:Fresh;cbn[bind_execution]in Step;try discriminate.
 injection Step as <- _;destruct(bind_fresh_shape _ _ _ _ Fresh)as[_[Here _]].
 exists value;split;[reflexivity|].
 exact(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Execute id _ Here).
Qed.

(** ** Loads of a body's own output view at its own index (the fourth relation). *)
Definition loads_agree_self iw (instructions:list structured_instruction) (env:runtime_environment) (memory other:byte_memory)
    self index (args:list scalar_value) : Prop :=
 forall result view indices,In (LoadInstruction result view indices) instructions -> exists binding layout,
   env view=Some binding /\ runtime_view_layout binding=Some layout /\
   (allocation_agree memory other (view_allocation layout) \/
    (view=self /\ indices=[index] /\ lookup_scalars env [index]=Returned args /\
     index_view_agree iw layout args memory other)).
Lemma lookup_scalars_preserved : forall ids env local values,
 existing_bindings_preserved env local -> lookup_scalars env ids=Returned values -> lookup_scalars local ids=Returned values.
Proof.
 induction ids as[|id rest IH];intros env local values Preserved Lookup;[exact Lookup|].
 cbn[lookup_scalars]in Lookup|-*;destruct(env id)as[[ | | | ]|]eqn:Bound;try discriminate.
 rewrite(Preserved _ _ Bound).
 destruct(lookup_scalars env rest)as[vs|r| |r|r]eqn:Rest;cbn[bind_execution]in Lookup|-*;try discriminate.
 rewrite(IH _ _ _ Preserved Rest);exact Lookup.
Qed.
Lemma loads_agree_self_tail : forall iw instruction following env local memory other self index args,
 existing_bindings_preserved env local -> loads_agree_self iw (instruction::following) env memory other self index args ->
 loads_agree_self iw following local memory other self index args.
Proof.
 intros iw instruction following env local memory other self index args Preserved Agree result view indices Member.
 destruct(Agree result view indices(or_intror Member))as[binding[layout[Bound[Layout Alternative]]]].
 exists binding,layout;split;[apply Preserved;exact Bound|];split;[exact Layout|].
 destruct Alternative as[Same|[View[Indices[Lookup Index]]]];[left;exact Same|right].
 split;[exact View|];split;[exact Indices|];split;[eapply lookup_scalars_preserved;eassumption|exact Index].
Qed.
Lemma primitive_memory_transport_self : forall iw cfg context fuel run fuel' run' instruction env memory other local final
 self index args,
 fusion_primitiveb instruction=true -> loads_agree_self iw [instruction] env memory other self index args ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
 final=memory /\ eval_instruction_in_context iw cfg context fuel' run' instruction env other=Returned (local,other).
Proof.
 intros iw cfg context fuel run fuel' run' instruction env memory other local final self index args Primitive Agree Execute.
 destruct instruction;cbn[fusion_primitiveb]in Primitive;try discriminate;
 unfold eval_instruction_in_context in Execute|-*;
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
 - destruct(lookup_scalars env operands)as[a|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(eval_scalar iw operation a)as[value|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh env result(ScalarBinding value))as[next|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   injection Execute as <- <-;auto.
 - destruct(Agree result view indices ltac:(left;reflexivity))as[binding[layout[Bound[Layout Alternative]]]].
   destruct(lookup_runtime_view env view)as[source|r| |r|r]eqn:Lookup;cbn[bind_execution]in Execute|-*;try discriminate.
   assert(Source:source=binding).
   { unfold lookup_runtime_view in Lookup;rewrite Bound in Lookup.
     destruct binding;cbn in Layout;try discriminate;injection Lookup as <-;reflexivity. }
   subst source.
   destruct(lookup_scalars env indices)as[a|r| |r|r]eqn:Indices;cbn[bind_execution]in Execute|-*;try discriminate.
   assert(Same:eval_runtime_memref_load iw cfg(execution_access_context context)memory binding a=
     eval_runtime_memref_load iw cfg(execution_access_context context)other binding a).
   { destruct Alternative as[Allocation|[_[->[Args Index]]]].
     - exact(runtime_load_agree _ _ _ _ _ _ _ a Layout Allocation).
     - rewrite Args in Indices;injection Indices as <-;exact(runtime_load_index_agree _ _ _ _ _ _ _ _ Layout Index). }
   rewrite<-Same.
   destruct(eval_runtime_memref_load iw cfg(execution_access_context context)memory binding a)
     as[value|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh env result value)as[next|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   injection Execute as <- <-;auto.
 - destruct(lookup_bindings env operands)as[a|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(eval_floating_in(config_hardware cfg)iw operation a)as[value|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh env result value)as[next|r| |r|r];cbn[bind_execution]in Execute|-*;try discriminate.
   injection Execute as <- <-;auto.
Qed.
Theorem primitive_prefix_transport_self : forall instructions renamed scope rename iw cfg context fuel fuel'
 first second memory other remaining local final remaining' local' final' self index args,
 check_execution_context iw context=Returned tt -> forallb fusion_primitiveb instructions=true ->
 renamed_primitives scope rename instructions renamed ->
 scoped_renaming_injective scope rename -> scoped_renamed_environment scope rename first second ->
 loads_agree_self iw instructions first memory other self index args ->
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned (remaining,(local,final)) ->
 eval_instruction_prefix fuel' iw cfg context renamed second other=Returned (remaining',(local',final')) ->
 final=memory /\ final'=other /\ scoped_renamed_environment scope rename local local'.
Proof.
 induction instructions as[|instruction following IH];
 intros[|renamed rest]scope rename iw cfg context fuel fuel' first second memory other remaining local final remaining' local' final'
 self index args Context Primitive Related Injective Agree Loads Source Target;cbn[renamed_primitives]in Related;try contradiction.
 - cbn in Source,Target;injection Source as _ <- <-;injection Target as _ <- <-;auto.
 - destruct Related as[Ids[Rename Tail]];cbn[forallb]in Primitive;apply Bool.andb_true_iff in Primitive as[Head Rest].
   cbn[eval_instruction_prefix]in Source,Target;rewrite Context in Source,Target;cbn[bind_execution]in Source,Target.
   destruct fuel as[|fuel];[discriminate|];destruct fuel' as[|fuel'];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction first memory)
     as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Source;try discriminate.
   assert(HeadLoads:loads_agree_self iw[instruction]first memory other self index args).
   { intros result view indices[Same|[]];exact(Loads result view indices(or_introl Same)). }
   destruct(primitive_memory_transport_self iw cfg context fuel(eval_region_in_context fuel iw cfg context)fuel
     (eval_region_in_context fuel iw cfg context)instruction first memory other middle state self index args Head HeadLoads Step)
     as[-> Other].
   destruct(scoped_renamed_primitive scope rename iw cfg context fuel fuel'(eval_region_in_context fuel iw cfg context)
     (eval_region_in_context fuel' iw cfg context)instruction renamed first second other middle other
     Context Injective Agree Ids Rename Other)as[after[Mapped Updated]].
   rewrite Mapped in Target;cbn[bind_execution]in Target.
   eapply IH;[exact Context|exact Rest|exact Tail|exact Injective|exact Updated| |exact Source|exact Target].
   eapply loads_agree_self_tail;[|exact Loads].
   eapply structured_instruction_preserves_existing;exact Step.
Qed.
