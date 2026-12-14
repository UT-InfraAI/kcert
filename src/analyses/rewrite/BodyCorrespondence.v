(** * Exact unchanged-body execution with fresh generated SSA bindings.
    Bounded environment agreement includes missing bindings and raw FP values.
    Global memory operations retain their complete allocation and byte effects. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext.
Import ListNotations.

Definition elementwise_instruction_ids instruction : option (list nat) := match instruction with
  | ScalarInstruction result _ operands | FloatingInstruction result _ operands=>Some (result::operands)
  | LoadInstruction result view indices=>Some (result::view::indices)
  | StoreInstruction view value indices=>Some (view::value::indices)
  | _=>None end.
Definition bounded_elementwise_instruction bound instruction :=
  exists ids,elementwise_instruction_ids instruction=Some ids /\ identities_below bound ids.
Fixpoint bounded_elementwise_region bound region : Prop := match region with
  | RegionEnd YieldExit []=>True
  | RegionDo instruction following=>bounded_elementwise_instruction bound instruction /\ bounded_elementwise_region bound following
  | _=>False end.
Definition bounded_elementwise_instructionb bound instruction := match elementwise_instruction_ids instruction with
  | Some ids=>forallb (fun id=>Nat.ltb id bound) ids | None=>false end.
Fixpoint bounded_elementwise_regionb bound region := match region with
  | RegionEnd YieldExit []=>true
  | RegionDo instruction following=>bounded_elementwise_instructionb bound instruction && bounded_elementwise_regionb bound following
  | _=>false end.
Lemma bounded_elementwise_instructionb_sound : forall bound instruction,
  bounded_elementwise_instructionb bound instruction=true -> bounded_elementwise_instruction bound instruction.
Proof.
  intros bound instruction H;unfold bounded_elementwise_instructionb in H.
  destruct (elementwise_instruction_ids instruction) as [ids|] eqn:E;[|discriminate].
  exists ids;split;[exact E|];apply Forall_forall;intros id Hi.
  apply forallb_forall with (x:=id) in H;[apply Nat.ltb_lt;exact H|exact Hi].
Qed.
Lemma bounded_elementwise_regionb_sound : forall region bound,
  bounded_elementwise_regionb bound region=true -> bounded_elementwise_region bound region.
Proof.
  induction region as [kind ids|instruction following IH];intros bound H.
  - destruct kind,ids;cbn in H|-*;try discriminate;exact I.
  - cbn in H|-*;apply Bool.andb_true_iff in H as [Hfirst Hrest];split.
    + apply bounded_elementwise_instructionb_sound;exact Hfirst.
    + apply IH;exact Hrest.
Qed.

Theorem bounded_elementwise_instruction_correspondence : forall bound iw cfg first_context second_context
    first_fuel second_fuel first_run second_run instruction first second memory local final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second ->
  bounded_elementwise_instruction bound instruction ->
  eval_instruction_in_context iw cfg first_context first_fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg second_context second_fuel second_run instruction second memory=Returned (after,final) /\
    environments_agree_below bound local after /\ memory_global_domains final.
Proof.
  intros bound iw cfg first_context second_context first_fuel second_fuel first_run second_run instruction first second memory local final
    Hfirst Hsecond Hglobal Hagree [ids [Eids Hids]] E.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;injection Eids as <-.
  all:inversion Hids as [|head tail Hhead Htail];subst.
  all:unfold eval_instruction_in_context in E|-*;rewrite Hfirst in E;rewrite Hsecond;cbn [bind_execution] in E|-*.
  - rewrite <-(bounded_lookup_scalars _ _ _ _ Hagree Htail).
    destruct (lookup_scalars first operands) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_scalar iw operation args) as [value|r| |r|r] eqn:Evalue;cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result (ScalarBinding value)) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
  - inversion Htail as [|head tail Hview Hindices];subst.
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hview),<-(bounded_lookup_scalars _ _ _ _ Hagree Hindices).
    destruct (lookup_runtime_view first view) as [source|r| |r|r] eqn:Eview;cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E|-*;try discriminate.
    rewrite <-(global_runtime_load_context iw cfg (execution_access_context first_context) (execution_access_context second_context) memory source args Hglobal).
    destruct (eval_runtime_memref_load iw cfg (execution_access_context first_context) memory source args) as [value|r| |r|r] eqn:Evalue;
      cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
  - inversion Htail as [|head tail Hvalue Hindices];subst.
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hhead),<-(bounded_lookup_binding _ _ _ _ Hagree Hvalue),
      <-(bounded_lookup_scalars _ _ _ _ Hagree Hindices).
    destruct (lookup_runtime_view first view) as [source|r| |r|r] eqn:Eview;cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_binding first value) as [binding|r| |r|r] eqn:Evalue;cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E|-*;try discriminate.
    rewrite <-(global_runtime_store_context iw cfg (execution_access_context first_context) (execution_access_context second_context) memory source args binding Hglobal).
    destruct (eval_runtime_memref_store iw cfg (execution_access_context first_context) memory source args binding) as [next|r| |r|r] eqn:Estore;
      cbn [bind_execution] in E|-*;try discriminate.
    inversion E;subst local final;exists second;split;[reflexivity|];split;[exact Hagree|].
    eapply runtime_store_global_domains;[exact Hglobal|exact Estore].
  - rewrite <-(bounded_lookup_bindings _ _ _ _ Hagree Htail).
    destruct (lookup_bindings first operands) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_floating_in _ iw operation args) as [value|r| |r|r] eqn:Evalue;cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
Qed.

Theorem bounded_elementwise_region_correspondence_global : forall fuel bound iw cfg first_context second_context body first second memory final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second -> bounded_elementwise_region bound body ->
  eval_region_in_context fuel iw cfg first_context YieldExit [] body first memory=Returned ([],final) ->
  eval_region_in_context fuel iw cfg second_context YieldExit [] body second memory=Returned ([],final) /\ memory_global_domains final.
Proof.
  induction fuel as [|fuel IH];intros bound iw cfg first_context second_context body first second memory final
    Hfirst Hsecond Hglobal Hagree Hbody E;
    cbn [eval_region_in_context] in E|-*;rewrite Hfirst in E;rewrite Hsecond;cbn [bind_execution] in E|-*;[discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct kind,ids;cbn in Hbody;try contradiction;cbn in E|-*;inversion E;subst;auto.
  - destruct Hbody as [Hinstruction Hfollowing].
    destruct (eval_instruction_in_context iw cfg first_context fuel (eval_region_in_context fuel iw cfg first_context) instruction first memory)
      as [[local next_memory]|r| |r|r] eqn:Einstruction;cbn [bind_execution] in E;try discriminate.
    destruct (bounded_elementwise_instruction_correspondence bound iw cfg first_context second_context fuel fuel
      (eval_region_in_context fuel iw cfg first_context) (eval_region_in_context fuel iw cfg second_context)
      instruction first second memory local next_memory Hfirst Hsecond Hglobal Hagree Hinstruction Einstruction)
      as [after [Eafter [Hafter Hnext]]].
    rewrite Eafter;cbn [bind_execution];eapply (IH bound iw cfg first_context second_context following local after next_memory final);eassumption.
Qed.
Theorem bounded_elementwise_region_correspondence : forall fuel bound iw cfg first_context second_context body first second memory final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second -> bounded_elementwise_region bound body ->
  eval_region_in_context fuel iw cfg first_context YieldExit [] body first memory=Returned ([],final) ->
  eval_region_in_context fuel iw cfg second_context YieldExit [] body second memory=Returned ([],final).
Proof.
  intros fuel bound iw cfg first_context second_context body first second memory final Hfirst Hsecond Hglobal Hagree Hbody E.
  exact (proj1 (bounded_elementwise_region_correspondence_global _ _ _ _ _ _ _ _ _ _ _ Hfirst Hsecond Hglobal Hagree Hbody E)).
Qed.
