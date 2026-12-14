(** * Shared framing for readonly and absent allocations.
    A successful store cannot change an absent or nonwritable allocation.
    The predicate concerns exact allocation contents, not sampled values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeMemory Structured RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep.
Import ListNotations.

Definition readonly_memory_frame (base current:byte_memory) : Prop := forall id,
  match base id with
  | None=>current id=None
  | Some original=>allocation_writable original=false -> current id=Some original end.
Lemma readonly_memory_frame_refl : forall memory,readonly_memory_frame memory memory.
Proof. intros memory id;destruct (memory id);auto. Qed.
Lemma readonly_memory_frame_trans : forall first middle final,
  readonly_memory_frame first middle -> readonly_memory_frame middle final -> readonly_memory_frame first final.
Proof.
  intros first middle final Hfirst Hsecond id;specialize (Hfirst id);specialize (Hsecond id).
  destruct (first id) as [original|] eqn:Efirst.
  - intros Hreadonly;specialize (Hfirst Hreadonly);rewrite Hfirst in Hsecond;apply Hsecond;exact Hreadonly.
  - rewrite Hfirst in Hsecond;exact Hsecond.
Qed.

Lemma instruction_results_memory : forall env ids outcome local final,
  bind_instruction_results env ids outcome=Returned (local,final) ->
  exists values,outcome=Returned (values,final).
Proof.
  intros env ids outcome local final E;unfold bind_instruction_results in E.
  destruct outcome as [[values state]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (bind_runtime_values env ids values) as [next|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  inversion E;subst;exists values;reflexivity.
Qed.
Lemma checked_region_memory : forall A check outcome (values:list A) final,
  check_typed_region_result check outcome=Returned (values,final) -> outcome=Returned (values,final).
Proof.
  intros A check outcome values final E;unfold check_typed_region_result in E.
  destruct outcome as [[out state]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (check out);[inversion E;reflexivity|discriminate].
Qed.
Theorem byte_store_readonly_frame : forall iw cfg ctx base memory id offset width value final,
  readonly_memory_frame base memory -> eval_byte_store iw cfg ctx memory id offset width value=Returned final ->
  readonly_memory_frame base final.
Proof.
  intros iw cfg ctx base memory id offset width value final Hframe E other.
  destruct (Nat.eq_dec other id) as [Eid|Hneq].
  - subst other;destruct (eval_byte_store_safe _ _ _ _ _ _ _ _ _ E)
      as [allocation [bits [Ea [_ [_ [_ Haccess]]]]]].
    specialize (Hframe id);destruct (base id) as [original|] eqn:Ebase.
    + intros Hreadonly;specialize (Hframe Hreadonly);rewrite Hframe in Ea;inversion Ea;subst allocation.
      destruct Haccess as [_ [_ [Hpermission _]]].
      cbn [access_permission] in Hpermission;congruence.
    + rewrite Hframe in Ea;discriminate.
  - rewrite (eval_byte_store_frame_other _ _ _ _ _ _ _ _ _ _ E Hneq);exact (Hframe other).
Qed.
Theorem memref_store_readonly_frame : forall iw cfg ctx base memory view args value final,
  readonly_memory_frame base memory -> eval_memref_store iw cfg ctx memory view args value=Returned final ->
  readonly_memory_frame base final.
Proof.
  intros iw cfg ctx base memory view args value final Hframe E;unfold eval_memref_store in E.
  destruct (admit_descriptor iw cfg memory view) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (resolve_memref_access iw view args) as [offset|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  eapply byte_store_readonly_frame;eassumption.
Qed.
Theorem runtime_store_readonly_frame : forall iw cfg ctx base memory source args value final,
  readonly_memory_frame base memory -> eval_runtime_memref_store iw cfg ctx memory source args value=Returned final ->
  readonly_memory_frame base final.
Proof.
  intros iw cfg ctx base memory source args value final Hframe E;rewrite runtime_store_erasure_equation in E.
  destruct (runtime_view_check source);[|discriminate].
  destruct (runtime_view_layout source) as [view|];[|discriminate].
  destruct (runtime_store_value source value) as [container|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  eapply memref_store_readonly_frame;eassumption.
Qed.

Theorem primitive_readonly_frame : forall iw cfg context fuel run instruction env base memory local final,
  primitive_instruction instruction=true -> readonly_memory_frame base memory ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  readonly_memory_frame base final.
Proof.
  intros iw cfg context fuel run instruction env base memory local final Hprimitive Hframe E.
  destruct instruction;cbn [primitive_instruction] in Hprimitive;try discriminate.
  all:unfold eval_instruction_in_context in E;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  all:try (destruct context;[discriminate|]).
  all:unfold bind_binding_result in E.
  all:repeat match type of E with
    | context [bind_execution ?outcome ?callback]=>let Eq:=fresh "Eoperation" in
        let payload:=fresh "payload" in let reason:=fresh "reason" in
        destruct outcome as [payload|reason| |reason|reason] eqn:Eq;cbn [bind_execution] in E;try discriminate
    end.
  all:inversion E;subst;try exact Hframe.
  eapply runtime_store_readonly_frame;eassumption.
Qed.

Theorem instruction_readonly_frame : forall iw cfg context fuel run instruction env base memory local final,
  readonly_memory_frame base memory ->
  (forall expected types body env current values state,
    readonly_memory_frame base current -> run expected types body env current=Returned (values,state) ->
    readonly_memory_frame base state) ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  readonly_memory_frame base final.
Proof.
  intros iw cfg context fuel run instruction env base memory local final Hframe Hrun E.
  destruct (primitive_instruction instruction) eqn:Hprimitive.
  - eapply primitive_readonly_frame;eassumption.
  - destruct instruction;cbn [primitive_instruction] in Hprimitive;try discriminate;
      unfold eval_instruction_in_context in E;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    + destruct (lookup_scalar env condition) as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (instruction_results_memory _ _ _ _ _ E) as [values Eif].
      unfold eval_runtime_if,eval_typed_if in Eif.
      destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
      destruct value as [ty bits|ty];[|discriminate].
      destruct (bits=?0)%Z;apply checked_region_memory in Eif;eapply Hrun;eassumption.
    + destruct (lookup_scalar env lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar env upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar env step) as [delta|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_bindings env initial) as [values|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
      destruct (instruction_results_memory _ _ _ _ _ E) as [out Efor].
      unfold eval_runtime_for,eval_typed_for in Efor.
      destruct (scalar_arguments_check iw [Index;Index;Index] [lo;hi;delta] && runtime_arguments_check iw types values);[|discriminate].
      destruct lo,hi,delta;try discriminate.
      destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
      eapply run_typed_for_preserves_memory_predicate;[|exact Hframe|exact Efor].
      intros index carried current next state Hcurrent Ebody.
      cbn beta in Ebody.
      destruct (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
        as [localenv|reason| |reason|reason] eqn:Ebindings;
        cbn [bind_execution] in Ebody;try discriminate.
      eapply Hrun;eassumption.
Qed.

Theorem region_readonly_frame : forall fuel iw cfg context expected types body env base memory values final,
  readonly_memory_frame base memory ->
  eval_region_in_context fuel iw cfg context expected types body env memory=Returned (values,final) ->
  readonly_memory_frame base final.
Proof.
  induction fuel as [|fuel IH];intros iw cfg context expected types body env base memory values final Hframe E;
    cbn [eval_region_in_context] in E;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected);[|discriminate].
    apply checked_region_memory in E.
    destruct (lookup_bindings env ids) as [bindings|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    inversion E;subst;exact Hframe.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    assert (Hstate:readonly_memory_frame base state).
    { eapply instruction_readonly_frame;[exact Hframe| |exact Estep];intros;eapply IH;eassumption. }
    eapply IH;eassumption.
Qed.
