(** Exact SSA renaming on the identities used by a region. Other source
    carries and temporaries need not be present in the target environment. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.execution Require Import StructuredBodyCorrespondence.
Import ListNotations.
Definition scoped_renaming_injective (scope:nat->Prop) (rename:nat->nat) :=
 forall first second,scope first -> scope second -> rename first=rename second -> first=second.
Definition scoped_renamed_environment (scope:nat->Prop) (rename:nat->nat)
 (first second:runtime_environment) := forall id,scope id -> first id=second (rename id).
Lemma scoped_lookup_binding : forall scope rename first second id,
 scoped_renamed_environment scope rename first second -> scope id ->
 lookup_binding second (rename id)=lookup_binding first id.
Proof. intros;unfold lookup_binding;rewrite <-H by exact H0;reflexivity. Qed.
Lemma scoped_lookup_scalar : forall scope rename first second id,
 scoped_renamed_environment scope rename first second -> scope id ->
 lookup_scalar second (rename id)=lookup_scalar first id.
Proof. intros;unfold lookup_scalar;rewrite <-H by exact H0;reflexivity. Qed.
Lemma scoped_lookup_view : forall scope rename first second id,
 scoped_renamed_environment scope rename first second -> scope id ->
 lookup_runtime_view second (rename id)=lookup_runtime_view first id.
Proof. intros;unfold lookup_runtime_view;rewrite <-H by exact H0;reflexivity. Qed.
Lemma scoped_lookup_bindings : forall ids scope rename first second,
 scoped_renamed_environment scope rename first second -> Forall scope ids ->
 lookup_bindings second (map rename ids)=lookup_bindings first ids.
Proof.
 intros ids scope rename first second Agree Ids;rewrite vector_lookup_bindings_renamed.
 symmetry;apply readset_lookup_bindings;intros id Member;apply Agree.
 rewrite Forall_forall in Ids;exact (Ids id Member).
Qed.
Lemma scoped_lookup_scalars : forall ids scope rename first second,
 scoped_renamed_environment scope rename first second -> Forall scope ids ->
 lookup_scalars second (map rename ids)=lookup_scalars first ids.
Proof.
 intros ids scope rename first second Agree Ids;rewrite vector_lookup_scalars_renamed.
 symmetry;apply readset_lookup_scalars;intros id Member;apply Agree.
 rewrite Forall_forall in Ids;exact (Ids id Member).
Qed.
Theorem scoped_renamed_bind_fresh : forall scope rename first second id value local,
 scoped_renaming_injective scope rename -> scoped_renamed_environment scope rename first second ->
 scope id -> bind_fresh first id value=Returned local ->
 exists after,bind_fresh second (rename id) value=Returned after /\
 scoped_renamed_environment scope rename local after.
Proof.
 intros scope rename first second id value local Injective Agree Member Bind.
 unfold bind_fresh in Bind;destruct (first id) as [binding|] eqn:First;[discriminate|].
 inversion Bind;subst local.
 exists (fun other=>if Nat.eqb other (rename id) then Some value else second other);split.
 - unfold bind_fresh;rewrite <-(Agree _ Member),First;reflexivity.
 - intros other Included;cbn;destruct (Nat.eqb other id) eqn:Same.
   + apply Nat.eqb_eq in Same;subst;rewrite Nat.eqb_refl;reflexivity.
   + assert (Different:Nat.eqb (rename other) (rename id)=false).
     { apply Nat.eqb_neq;intro Equal;apply Nat.eqb_neq in Same;apply Same;apply Injective;assumption. }
     rewrite Different;apply Agree;exact Included.
Qed.
Theorem scoped_renamed_bind_values : forall ids scope rename first second values local,
 Forall scope ids -> scoped_renaming_injective scope rename -> scoped_renamed_environment scope rename first second ->
 bind_runtime_values first ids values=Returned local ->
 exists after,bind_runtime_values second (map rename ids) values=Returned after /\
 scoped_renamed_environment scope rename local after.
Proof.
 induction ids as [|id rest IH];intros scope rename first second [|value values] local Ids Injective Agree Bind;
 cbn [bind_runtime_values] in Bind|-*;try discriminate.
 - inversion Bind;subst;exists second;auto.
 - inversion Ids as [|head tail Head Tail];subst.
   destruct (bind_fresh first id value) as [middle|reason| |reason|reason] eqn:First;
   cbn [bind_execution] in Bind;try discriminate.
   destruct (scoped_renamed_bind_fresh _ _ _ _ _ _ _ Injective Agree Head First) as [mapped [Mapped Updated]].
   cbn [map bind_runtime_values];rewrite Mapped;cbn [bind_execution].
   eapply IH;[exact Tail|exact Injective|exact Updated|exact Bind].
Qed.
Definition scoped_primitive_ids scope instruction :=
 exists ids,elementwise_instruction_ids instruction=Some ids /\ Forall scope ids.
Theorem scoped_renamed_primitive : forall scope rename iw cfg context first_fuel second_fuel first_run second_run
 instruction renamed first second memory local final,
 check_execution_context iw context=Returned tt ->
 scoped_renaming_injective scope rename -> scoped_renamed_environment scope rename first second ->
 scoped_primitive_ids scope instruction -> vector_rename_instruction rename instruction=Some renamed ->
 eval_instruction_in_context iw cfg context first_fuel first_run instruction first memory=Returned (local,final) ->
 exists after,eval_instruction_in_context iw cfg context second_fuel second_run renamed second memory=Returned (after,final) /\
 scoped_renamed_environment scope rename local after.
Proof.
 intros scope rename iw cfg context first_fuel second_fuel first_run second_run instruction renamed first second memory local final
 Context Injective Agree [ids [Ids Included]] Rename Execute.
 destruct instruction;cbn [elementwise_instruction_ids] in Ids;try discriminate;injection Ids as <-;
 cbn [vector_rename_instruction] in Rename;inversion Rename;subst renamed.
 all:inversion Included as [|head tail Head Tail];subst.
 all:unfold eval_instruction_in_context in Execute|-*;rewrite Context in Execute|-*;cbn [bind_execution] in Execute|-*.
 - rewrite (scoped_lookup_scalars _ _ _ _ _ Agree Tail).
   destruct (lookup_scalars first operands) as [args|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (eval_scalar iw operation args) as [value|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (bind_fresh first result (ScalarBinding value)) as [next|reason| |reason|reason] eqn:Bind;
   cbn [bind_execution] in Execute;try discriminate;inversion Execute;subst local final.
   destruct (scoped_renamed_bind_fresh _ _ _ _ _ _ _ Injective Agree Head Bind) as [after [Bound Updated]].
   exists after;rewrite Bound;cbn [bind_execution];auto.
 - inversion Tail as [|head tail View Indices];subst.
   rewrite (scoped_lookup_view _ _ _ _ _ Agree View),(scoped_lookup_scalars _ _ _ _ _ Agree Indices).
   destruct (lookup_runtime_view first view) as [binding|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (lookup_scalars first indices) as [args|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (eval_runtime_memref_load iw cfg (execution_access_context context) memory binding args) as [value|reason| |reason|reason];
   cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (bind_fresh first result value) as [next|reason| |reason|reason] eqn:Bind;
   cbn [bind_execution] in Execute;try discriminate;inversion Execute;subst local final.
   destruct (scoped_renamed_bind_fresh _ _ _ _ _ _ _ Injective Agree Head Bind) as [after [Bound Updated]].
   exists after;rewrite Bound;cbn [bind_execution];auto.
 - inversion Tail as [|head tail Value Indices];subst.
   rewrite (scoped_lookup_view _ _ _ _ _ Agree Head),(scoped_lookup_binding _ _ _ _ _ Agree Value),
     (scoped_lookup_scalars _ _ _ _ _ Agree Indices).
   destruct (lookup_runtime_view first view) as [binding|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (lookup_binding first value) as [stored|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (lookup_scalars first indices) as [args|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (eval_runtime_memref_store iw cfg (execution_access_context context) memory binding args stored) as [state|reason| |reason|reason];
   cbn [bind_execution] in Execute|-*;try discriminate;inversion Execute;subst local final.
   exists second;auto.
 - rewrite (scoped_lookup_bindings _ _ _ _ _ Agree Tail).
   destruct (lookup_bindings first operands) as [args|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (eval_floating_in _ iw operation args) as [value|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
   destruct (bind_fresh first result value) as [next|reason| |reason|reason] eqn:Bind;
   cbn [bind_execution] in Execute;try discriminate;inversion Execute;subst local final.
   destruct (scoped_renamed_bind_fresh _ _ _ _ _ _ _ Injective Agree Head Bind) as [after [Bound Updated]].
   exists after;rewrite Bound;cbn [bind_execution];auto.
Qed.

Definition scoped_structured_instruction (scope:nat->Prop) rename
 (rel:structured_region->structured_region->Prop) instruction renamed : Prop :=
 match instruction,renamed with
 | ForInstruction lower upper step induction arguments initial results types body,
   ForInstruction lower' upper' step' induction' arguments' initial' results' types' body' =>
   (lower',upper',step',induction',arguments',initial',results',types')=
    (rename lower,rename upper,rename step,rename induction,map rename arguments,map rename initial,map rename results,types) /\
   Forall scope (lower::upper::step::induction::arguments++initial++results) /\ rel body body'
 | IfInstruction condition results types yes no,IfInstruction condition' results' types' yes' no' =>
   (condition',results',types')=(rename condition,map rename results,types) /\
   Forall scope (condition::results) /\ rel yes yes' /\ rel no no'
 | _,_=>scoped_primitive_ids scope instruction /\ vector_rename_instruction rename instruction=Some renamed
 end.
Fixpoint scoped_structured_region (scope:nat->Prop) rename body renamed : Prop :=
 match body,renamed with
 | RegionEnd kind ids,RegionEnd kind' ids'=>kind=kind' /\ map rename ids=ids' /\ Forall scope ids
 | RegionDo instruction following,RegionDo instruction' following'=>
   (match instruction,instruction' with
    | ForInstruction lower upper step induction arguments initial results types nested,
      ForInstruction lower' upper' step' induction' arguments' initial' results' types' nested' =>
      (lower',upper',step',induction',arguments',initial',results',types')=
       (rename lower,rename upper,rename step,rename induction,map rename arguments,map rename initial,map rename results,types) /\
      Forall scope (lower::upper::step::induction::arguments++initial++results) /\ scoped_structured_region scope rename nested nested'
    | IfInstruction condition results types yes no,IfInstruction condition' results' types' yes' no' =>
      (condition',results',types')=(rename condition,map rename results,types) /\
      Forall scope (condition::results) /\ scoped_structured_region scope rename yes yes' /\ scoped_structured_region scope rename no no'
    | _,_=>scoped_primitive_ids scope instruction /\ vector_rename_instruction rename instruction=Some instruction'
    end) /\ scoped_structured_region scope rename following following'
 | _,_=>False end.
Lemma scoped_structured_region_head : forall scope rename instruction following instruction' following',
 scoped_structured_region scope rename (RegionDo instruction following) (RegionDo instruction' following') ->
 scoped_structured_instruction scope rename (scoped_structured_region scope rename) instruction instruction' /\
 scoped_structured_region scope rename following following'.
Proof. intros;exact H. Qed.
Definition scoped_region_runner_transport scope rename (first_run second_run:region_runner) :=
 forall expected types body renamed first second memory values final,
 scoped_structured_region scope rename body renamed -> scoped_renamed_environment scope rename first second ->
 first_run expected types body first memory=Returned (values,final) ->
 second_run expected types renamed second memory=Returned (values,final).
Theorem scoped_structured_instruction_execution : forall scope rename iw cfg context fuel first_run second_run
 instruction renamed first second memory local final,
 check_execution_context iw context=Returned tt -> scoped_renaming_injective scope rename ->
 scoped_renamed_environment scope rename first second ->
 scoped_structured_instruction scope rename (scoped_structured_region scope rename) instruction renamed ->
 scoped_region_runner_transport scope rename first_run second_run ->
 eval_instruction_in_context iw cfg context fuel first_run instruction first memory=Returned (local,final) ->
 exists after,eval_instruction_in_context iw cfg context fuel second_run renamed second memory=Returned (after,final) /\
 scoped_renamed_environment scope rename local after.
Proof.
 intros scope rename iw cfg context fuel first_run second_run instruction renamed first second memory local final
 Context Injective Agree Related Runner Execute.
 destruct (primitive_instruction instruction) eqn:Primitive.
 - assert (PrimitiveRelated:scoped_primitive_ids scope instruction /\ vector_rename_instruction rename instruction=Some renamed).
   { destruct instruction;cbn [primitive_instruction] in Primitive;try discriminate;exact Related. }
   destruct PrimitiveRelated as [Ids Rename].
   eapply scoped_renamed_primitive;eassumption.
 - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name];
      cbn [primitive_instruction] in Primitive;try discriminate.
   all:try (destruct renamed;cbn [scoped_structured_instruction scoped_primitive_ids elementwise_instruction_ids vector_rename_instruction] in Related;
     destruct Related as [[ids [Impossible Rest]] Rest2];discriminate).
   + destruct renamed;cbn [scoped_structured_instruction] in Related;try (destruct Related as [H Hrename];discriminate Hrename).
     destruct Related as [Names [Included [Yes No]]];inversion Names;subst.
     inversion Included as [|head tail Condition Results];subst.
     unfold eval_instruction_in_context in Execute|-*;rewrite Context in Execute|-*;cbn [bind_execution] in Execute|-*.
     rewrite (scoped_lookup_scalar _ _ _ _ _ Agree Condition).
     destruct (lookup_scalar first condition) as [value|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
     unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Execute|-*.
     destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
     destruct value as [ty bits|ty];[|discriminate].
     destruct (bits=?0)%Z;unfold check_typed_region_result in Execute|-*.
     all:match type of Execute with
       | context [?runner YieldExit ?ts ?b ?env ?mem]=>
         destruct (runner YieldExit ts b env mem) as [[values state]|reason| |reason|reason] eqn:Branch;
         cbn [bind_execution] in Execute;try discriminate;
         match goal with H:scoped_structured_region ?sc ?ren b ?b' |- _=>
           pose proof (Runner YieldExit ts b b' first second memory values state H Agree Branch) as Mapped;
           rewrite Mapped;cbn [bind_execution] end
       end.
     all:destruct (runtime_arguments_check iw types values);cbn [bind_execution] in Execute|-*;[|discriminate].
     all:destruct (bind_runtime_values first results values) as [next|reason| |reason|reason] eqn:Bind;
       cbn [bind_execution] in Execute;try discriminate;inversion Execute;subst local final.
     all:destruct (scoped_renamed_bind_values _ _ _ _ _ _ _ Results Injective Agree Bind) as [after [Bound Updated]];
       exists after;rewrite Bound;cbn [bind_execution];auto.
   + destruct renamed;cbn [scoped_structured_instruction] in Related;try (destruct Related as [H Hrename];discriminate Hrename).
     destruct Related as [Names [Included Body]];inversion Names;subst.
     inversion Included as [|h t Lower Tail];subst;inversion Tail as [|h t Upper Tail2];subst;
       inversion Tail2 as [|h t Step Tail3];subst;inversion Tail3 as [|h t Induction Lists];subst.
     apply Forall_app in Lists as [Arguments Lists];apply Forall_app in Lists as [Initial Results].
     unfold eval_instruction_in_context in Execute|-*;rewrite Context in Execute|-*;cbn [bind_execution] in Execute|-*.
     rewrite (scoped_lookup_scalar _ _ _ _ _ Agree Lower),(scoped_lookup_scalar _ _ _ _ _ Agree Upper),
       (scoped_lookup_scalar _ _ _ _ _ Agree Step),(scoped_lookup_bindings _ _ _ _ _ Agree Initial).
     rewrite !length_map.
     destruct (lookup_scalar first lower) as [lo|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
     destruct (lookup_scalar first upper) as [hi|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
     destruct (lookup_scalar first step) as [delta|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
     destruct (lookup_bindings first initial) as [values|reason| |reason|reason];cbn [bind_execution] in Execute|-*;try discriminate.
     destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
     unfold bind_instruction_results in Execute|-*.
     match type of Execute with
       | context [eval_runtime_for ?loop_fuel ?loop_iw ?loop_types ?first_body ?loop_lo ?loop_hi ?loop_delta ?loop_values ?loop_memory]=>
         destruct (eval_runtime_for fuel iw types first_body lo hi delta values memory) as [[out state]|reason| |reason|reason] eqn:Loop;
         cbn [bind_execution] in Execute;try discriminate;
         assert (Transport:eval_runtime_for fuel iw types
           (fun index carried current=>bind_execution
             (bind_runtime_values second (rename induction::map rename arguments) (ScalarBinding (make_bits iw Index index)::carried))
             (fun mapped=>second_run YieldExit types body0 mapped current)) lo hi delta values memory=Returned (out,state) /\ True)
         by (eapply (eval_runtime_for_transport fuel iw types first_body _ (fun _=>True) lo hi delta values memory out state);[|exact I|exact Loop];
           intros index carried current next finalstate Trivial ExecuteBody;
           cbn beta in ExecuteBody|-*;
           destruct (bind_runtime_values first (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
             as [bodyenv|reason| |reason|reason] eqn:Bindings;cbn [bind_execution] in ExecuteBody;try discriminate;
           destruct (scoped_renamed_bind_values (induction::arguments) scope rename first second
             (ScalarBinding (make_bits iw Index index)::carried) bodyenv ltac:(constructor;assumption) Injective Agree Bindings)
             as [mapped [Mapped Updated]];cbn [map] in Mapped;rewrite Mapped;cbn [bind_execution];
           split;[eapply Runner;[exact Body|exact Updated|exact ExecuteBody]|exact I])
     end.
     destruct Transport as [Mapped Trivial];rewrite Mapped;cbn [bind_execution].
     destruct (bind_runtime_values first results out) as [next|reason| |reason|reason] eqn:Bind;
       cbn [bind_execution] in Execute;try discriminate;inversion Execute;subst local final.
     destruct (scoped_renamed_bind_values _ _ _ _ _ _ _ Results Injective Agree Bind) as [after [Bound Updated]].
     exists after;rewrite Bound;cbn [bind_execution];auto.
Qed.

Theorem scoped_structured_region_execution : forall fuel scope rename iw cfg context expected types body renamed
 first second memory values final,
 check_execution_context iw context=Returned tt -> scoped_renaming_injective scope rename ->
 scoped_renamed_environment scope rename first second -> scoped_structured_region scope rename body renamed ->
 eval_region_in_context fuel iw cfg context expected types body first memory=Returned (values,final) ->
 eval_region_in_context fuel iw cfg context expected types renamed second memory=Returned (values,final).
Proof.
 induction fuel as [|fuel IH];intros scope rename iw cfg context expected types body renamed first second memory values final
 Context Injective Agree Related Execute;
 cbn [eval_region_in_context] in Execute|-*;rewrite Context in Execute|-*;cbn [bind_execution] in Execute|-*;[discriminate|].
 destruct body as [kind ids|instruction following],renamed as [kind' ids'|instruction' following'];try contradiction.
 - destruct Related as [Kind [Names Included]];subst.
   rewrite (scoped_lookup_bindings _ _ _ _ _ Agree Included).
   exact Execute.
 - destruct (scoped_structured_region_head _ _ _ _ _ _ Related) as [Head Tail].
   destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction first memory)
     as [[local next_memory]|reason| |reason|reason] eqn:Instruction;cbn [bind_execution] in Execute;try discriminate.
   destruct (scoped_structured_instruction_execution scope rename iw cfg context fuel
     (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
     instruction instruction' first second memory local next_memory Context Injective Agree Head
     ltac:(intros e ts b r f s m vs n Rel Agr Ex;eapply IH;eassumption) Instruction)
     as [after [Mapped Updated]].
   rewrite Mapped;cbn [bind_execution];eapply IH;eassumption.
Qed.

(** The public checker receives a finite identity support, never an
    environment-equivalence premise or an arithmetic oracle. *)
From Kcert.Analyses.execution Require Import StructuredEquality.
Definition scoped_support_ids support ids:=forallb(fun id=>existsb(Nat.eqb id)support)ids.
Lemma scoped_support_ids_sound:forall support ids,
 scoped_support_ids support ids=true->Forall(fun id=>In id support)ids.
Proof.
 intros support ids Checked;apply Forall_forall;intros id Member.
 apply forallb_forall with(x:=id)in Checked;[|exact Member].
 apply existsb_exists in Checked as[other[Inside Same]];apply Nat.eqb_eq in Same;subst;exact Inside.
Qed.
Definition certify_scoped_primitive support rename instruction renamed:
 option(scoped_primitive_ids(fun id=>In id support)instruction /\ vector_rename_instruction rename instruction=Some renamed).
Proof.
 destruct(elementwise_instruction_ids instruction)as[ids|]eqn:Ids;[|exact None].
 destruct(scoped_support_ids support ids)eqn:Included;[|exact None].
 destruct(vector_rename_instruction rename instruction)as[mapped|]eqn:Mapped;[|exact None].
 destruct(structured_instruction_eq_dec mapped renamed)as[Same|Different];[subst mapped|exact None].
 exact(Some(conj(ex_intro _ ids(conj Ids(scoped_support_ids_sound _ _ Included)))eq_refl)).
Defined.
Fixpoint certify_scoped_structured_region support rename body renamed {struct body}:
 option(scoped_structured_region(fun id=>In id support)rename body renamed).
Proof.
 destruct body as[kind ids|instruction following],renamed as[kind' ids'|instruction' following'];[|exact None|exact None|].
 - destruct(exit_eqb kind kind')eqn:Kind;[|exact None].
   assert(Same:kind=kind')by(destruct kind,kind';cbn[exit_eqb]in Kind;congruence);subst kind'.
   destruct(list_eq_dec Nat.eq_dec(map rename ids)ids')as[Names|Different];[subst ids'|exact None].
   destruct(scoped_support_ids support ids)eqn:Included;[|exact None].
   exact(Some(conj eq_refl(conj eq_refl(scoped_support_ids_sound _ _ Included)))).
 - destruct(certify_scoped_structured_region support rename following following')as[Tail|];[|exact None].
   assert(Head:option(scoped_structured_instruction(fun id=>In id support)rename
     (scoped_structured_region(fun id=>In id support)rename)instruction instruction')).
   { destruct instruction as[result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types nested|result operation operands|name].
     all:try (exact(certify_scoped_primitive support rename _ instruction')).
     - destruct instruction';[exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None|exact None].
       destruct(structured_instruction_eq_dec
         (IfInstruction condition0 results0 types0 yes0 no0)
         (IfInstruction(rename condition)(map rename results)types yes0 no0))as[Names|Different];[|exact None].
       inversion Names;subst.
       destruct(scoped_support_ids support(condition::results))eqn:Included;[|exact None].
       destruct(certify_scoped_structured_region support rename yes yes0)as[Yes|];[|exact None].
       destruct(certify_scoped_structured_region support rename no no0)as[No|];[|exact None].
       exact(Some(conj eq_refl(conj(scoped_support_ids_sound _ _ Included)(conj Yes No)))).
     - destruct instruction';[exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
       destruct(structured_instruction_eq_dec
         (ForInstruction lower0 upper0 step0 induction0 arguments0 initial0 results0 types0 body)
         (ForInstruction(rename lower)(rename upper)(rename step)(rename induction)
           (map rename arguments)(map rename initial)(map rename results)types body))as[Names|Different];[|exact None].
       inversion Names;subst.
       destruct(scoped_support_ids support(lower::upper::step::induction::arguments++initial++results))eqn:Included;[|exact None].
       destruct(certify_scoped_structured_region support rename nested body)as[Body|];[|exact None].
       exact(Some(conj eq_refl(conj(scoped_support_ids_sound _ _ Included)Body))). }
   destruct Head as[Head|];[exact(Some(conj Head Tail))|exact None].
Defined.
Definition scoped_injectiveb support rename:=forallb(fun first=>forallb(fun second=>
 negb(Nat.eqb(rename first)(rename second))||Nat.eqb first second)support)support.
Theorem scoped_injectiveb_sound:forall support rename,
 scoped_injectiveb support rename=true->scoped_renaming_injective(fun id=>In id support)rename.
Proof.
 intros support rename Checked first second First Second Equal;unfold scoped_injectiveb in Checked.
 apply forallb_forall with(x:=first)in Checked;[|exact First].
 apply forallb_forall with(x:=second)in Checked;[|exact Second].
 rewrite Equal,Nat.eqb_refl in Checked;cbn in Checked;apply Nat.eqb_eq;exact Checked.
Qed.

From Kcert.Analyses.execution Require Import StructuredFuelMonotonicity RuntimeResultReadFrames.
From Kcert.Analyses.prefix Require Import PrefixExecution.
Theorem scoped_completed_region_results:forall first_fuel second_fuel scope rename iw cfg context expected types body renamed
 first second memory source_values source_final target_values target_final,
 check_execution_context iw context=Returned tt->scoped_renaming_injective scope rename->
 scoped_renamed_environment scope rename first second->scoped_structured_region scope rename body renamed->
 eval_region_in_context first_fuel iw cfg context expected types body first memory=Returned(source_values,source_final)->
 eval_region_in_context second_fuel iw cfg context expected types renamed second memory=Returned(target_values,target_final)->
 source_values=target_values/\source_final=target_final.
Proof.
 intros first_fuel second_fuel scope rename iw cfg context expected types body renamed first second memory source_values source_final target_values target_final
 Context Injective Agree Related Source Target.
 pose proof(scoped_structured_region_execution first_fuel scope rename iw cfg context expected types body renamed
 first second memory source_values source_final Context Injective Agree Related Source)as Mapped.
 pose proof(region_complete_more_fuel first_fuel(Nat.max first_fuel second_fuel)iw cfg context expected types renamed second memory source_values source_final
 (Nat.le_max_l _ _)Mapped)as LargeSource.
 pose proof(region_complete_more_fuel second_fuel(Nat.max first_fuel second_fuel)iw cfg context expected types renamed second memory target_values target_final
 (Nat.le_max_r _ _)Target)as LargeTarget.
 rewrite LargeSource in LargeTarget;injection LargeTarget;auto.
Qed.
Theorem scoped_prefix_environment_frame:forall scope rename instructions fuel iw cfg context first second memory remaining local final,
 (forall id,scope id->~In id(runtime_prefix_result_ids instructions))->
 scoped_renamed_environment scope rename first second->
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned(remaining,(local,final))->
 scoped_renamed_environment scope rename local second.
Proof.
 intros scope rename instructions fuel iw cfg context first second memory remaining local final Separate Agree Run id Included.
 rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Run id(Separate id Included));apply Agree;exact Included.
Qed.
