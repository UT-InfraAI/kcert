(** * The allocations a structured region can change.
    A successful run changes only allocations that one of its store instructions addresses: when every view a
    store names ([region_store_views], through [If] and [For] bodies) is bound, in the environment the region starts
    from, to a view of an allocation in [allowed], every other allocation keeps its contents. SSA bindings are never
    overwritten ([structured_instruction_preserves_existing]), so the views keep their bindings through the run. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
  Structured RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep MemoryFraming.
From Kcert.Analyses Require Import execution.IterationFootprints execution.StructuredBindingFrame.
Import ListNotations.

Fixpoint region_store_views (region:structured_region) : list nat :=
  match region with
  | RegionEnd _ _=>[]
  | RegionDo instruction next=>instruction_store_views instruction++region_store_views next end
with instruction_store_views (instruction:structured_instruction) : list nat :=
  match instruction with
  | StoreInstruction view _ _=>[view]
  | IfInstruction _ _ _ yes no=>region_store_views yes++region_store_views no
  | ForInstruction _ _ _ _ _ _ _ _ body=>region_store_views body
  | _=>[] end.

(** Every store view of [views] is bound in [env] to a view of an allowed allocation. *)
Definition store_views_bound (env:runtime_environment) (views:list nat) (allowed:nat->Prop) :=
  forall view,In view views -> exists binding descriptor,env view=Some binding /\
    runtime_view_layout binding=Some descriptor /\ allowed (view_allocation descriptor).
Definition unchanged_outside (allowed:nat->Prop) (base current:byte_memory) :=
  forall id,~allowed id -> current id=base id.

Lemma store_views_bound_keep env env' views allowed :
  store_views_bound env views allowed -> existing_bindings_preserved env env' -> store_views_bound env' views allowed.
Proof.
  intros Bound Keep view Member. destruct (Bound view Member) as [b [d [E [L A]]]].
  exists b,d. split;[apply Keep,E|split;assumption].
Qed.
Lemma store_views_bound_app env first second allowed :
  store_views_bound env (first++second) allowed ->
  store_views_bound env first allowed /\ store_views_bound env second allowed.
Proof.
  intros Bound. split;intros view Member;apply Bound,in_or_app;[left|right];exact Member.
Qed.

Lemma runtime_store_other iw cfg ctx memory binding args value final descriptor :
  eval_runtime_memref_store iw cfg ctx memory binding args value=Returned final ->
  runtime_view_layout binding=Some descriptor ->
  forall id,id<>view_allocation descriptor -> final id=memory id.
Proof.
  intros E Layout id Different. rewrite runtime_store_erasure_equation in E.
  destruct (runtime_view_check binding);[|discriminate]. rewrite Layout in E.
  destruct (runtime_store_value binding value) as [container|reason| |reason|reason];cbn [bind_execution] in E;
    try discriminate.
  unfold eval_memref_store in E.
  destruct (admit_descriptor iw cfg memory descriptor) as [[]|reason| |reason|reason];cbn [bind_execution] in E;
    try discriminate.
  destruct (resolve_memref_access iw descriptor args) as [offset|reason| |reason|reason];cbn [bind_execution] in E;
    try discriminate.
  exact (eval_byte_store_frame_other _ _ _ _ _ _ _ _ _ _ E Different).
Qed.

Theorem instruction_store_frame : forall iw cfg context fuel run instruction env allowed base memory local final,
  store_views_bound env (instruction_store_views instruction) allowed -> unchanged_outside allowed base memory ->
  (forall expected types body env current values state,
    store_views_bound env (region_store_views body) allowed -> unchanged_outside allowed base current ->
    run expected types body env current=Returned (values,state) -> unchanged_outside allowed base state) ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  unchanged_outside allowed base final.
Proof.
  intros iw cfg context fuel run instruction env allowed base memory local final Views Frame Run E.
  destruct (primitive_instruction instruction) eqn:Primitive.
  - destruct instruction;cbn [primitive_instruction] in Primitive;try discriminate.
    all:unfold eval_instruction_in_context in E;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;
      try discriminate.
    all:try (destruct context;[discriminate|]).
    all:unfold bind_binding_result in E.
    all:repeat match type of E with
      | context [bind_execution ?outcome ?callback]=>let Eq:=fresh "Eoperation" in
          let payload:=fresh "payload" in let reason:=fresh "reason" in
          destruct outcome as [payload|reason| |reason|reason] eqn:Eq;cbn [bind_execution] in E;try discriminate
      end.
    all:inversion E;subst;try exact Frame.
    (* the store *)
    destruct (Views view (or_introl eq_refl)) as [b [d [Bound [Layout Allowed]]]].
    unfold lookup_runtime_view in Eoperation. rewrite Bound in Eoperation.
    assert (Same:payload=b) by (destruct b;try discriminate;injection Eoperation as <-;reflexivity). subst payload.
    intros id NotAllowed. rewrite (runtime_store_other _ _ _ _ _ _ _ _ _ Eoperation2 Layout).
    + apply Frame,NotAllowed.
    + intros ->. contradiction.
  - destruct instruction;cbn [primitive_instruction] in Primitive;try discriminate;
      unfold eval_instruction_in_context in E;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    + cbn [instruction_store_views] in Views. apply store_views_bound_app in Views as [Yes No].
      destruct (lookup_scalar env condition) as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (instruction_results_memory _ _ _ _ _ E) as [values Eif].
      unfold eval_runtime_if,eval_typed_if in Eif.
      destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
      destruct value as [ty bits|ty];[|discriminate].
      destruct (bits=?0)%Z;apply checked_region_memory in Eif;(eapply Run;[| |exact Eif];[assumption|exact Frame]).
    + cbn [instruction_store_views] in Views.
      destruct (lookup_scalar env lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar env upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar env step) as [delta|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_bindings env initial) as [values|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
      destruct (instruction_results_memory _ _ _ _ _ E) as [out Efor].
      unfold eval_runtime_for,eval_typed_for in Efor.
      destruct (scalar_arguments_check iw [Index;Index;Index] [lo;hi;delta] && runtime_arguments_check iw types values);
        [|discriminate].
      destruct lo,hi,delta;try discriminate.
      destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
      eapply run_typed_for_preserves_memory_predicate;[|exact Frame|exact Efor].
      intros index carried current next state Hcurrent Ebody.
      cbn beta in Ebody.
      destruct (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
        as [localenv|reason| |reason|reason] eqn:Ebindings;cbn [bind_execution] in Ebody;try discriminate.
      eapply Run;[|exact Hcurrent|exact Ebody].
      eapply store_views_bound_keep;[exact Views|].
      eapply bind_runtime_values_preserves_existing;exact Ebindings.
Qed.

Theorem region_store_frame : forall fuel iw cfg context expected types body env allowed base memory values final,
  store_views_bound env (region_store_views body) allowed -> unchanged_outside allowed base memory ->
  eval_region_in_context fuel iw cfg context expected types body env memory=Returned (values,final) ->
  unchanged_outside allowed base final.
Proof.
  induction fuel as [|fuel IH];intros iw cfg context expected types body env allowed base memory values final Views Frame E;
    cbn [eval_region_in_context] in E;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected);[|discriminate].
    apply checked_region_memory in E.
    destruct (lookup_bindings env ids) as [bindings|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    inversion E;subst;exact Frame.
  - cbn [region_store_views] in Views. apply store_views_bound_app in Views as [Here Later].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    assert (State:unchanged_outside allowed base state).
    { eapply instruction_store_frame;[exact Here|exact Frame| |exact Estep]. intros;eapply IH;eassumption. }
    eapply IH;[|exact State|exact E].
    eapply store_views_bound_keep;[exact Later|].
    eapply structured_instruction_preserves_existing;exact Estep.
Qed.
