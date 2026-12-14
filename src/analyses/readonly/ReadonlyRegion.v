(** * Readonly effects for nested regions with typed results.
    A successful checked region returns the same memory. Loop-carried values
    and nested loop results remain local. This effect query does not establish
    completion, view separation, or equality across different memories. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep MemoryFraming.
Import ListNotations.
Open Scope Z_scope.

Definition readonly_primitiveb instruction := match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _
  | DimInstruction _ _ _ | CastInstruction _ _ _ | SubViewInstruction _ _ _ _ _ _
  | GpuIdentityInstruction _ _ _=>true
  | _=>false end.
Fixpoint readonly_regionb region := match region with
  | RegionEnd _ _=>true
  | RegionDo instruction following=>
      (match instruction with
       | ForInstruction _ _ _ _ _ _ _ _ body=>readonly_regionb body
       | IfInstruction _ _ _ yes no=>readonly_regionb yes && readonly_regionb no
       | _=>readonly_primitiveb instruction end) && readonly_regionb following end.
Definition readonly_instructionb instruction := match instruction with
  | ForInstruction _ _ _ _ _ _ _ _ body=>readonly_regionb body
  | IfInstruction _ _ _ yes no=>readonly_regionb yes && readonly_regionb no
  | _=>readonly_primitiveb instruction end.
Lemma readonly_region_head : forall instruction following,
  readonly_regionb (RegionDo instruction following)=true ->
  readonly_instructionb instruction=true /\ readonly_regionb following=true.
Proof. intros;apply Bool.andb_true_iff in H;exact H. Qed.

Theorem readonly_primitive_memory : forall iw cfg context fuel run instruction env memory local final,
  readonly_primitiveb instruction=true ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) -> final=memory.
Proof.
  intros iw cfg context fuel run instruction env memory local final Hread E.
  destruct instruction;cbn in Hread;try discriminate;
    unfold eval_instruction_in_context in E;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  all:try (destruct context;[discriminate|]).
  all:unfold bind_binding_result in E.
  all:repeat match type of E with
    | context [bind_execution ?outcome _]=>let value:=fresh "value" in let reason:=fresh "reason" in let equation:=fresh "Epart" in
      destruct outcome as [value|reason| |reason|reason] eqn:equation;cbn [bind_execution] in E;try discriminate end.
  all:inversion E;reflexivity.
Qed.

Theorem readonly_instruction_memory : forall iw cfg context fuel run instruction env memory local final,
  readonly_instructionb instruction=true ->
  (forall expected types body env current values state,
    readonly_regionb body=true -> run expected types body env current=Returned (values,state) -> state=current) ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) -> final=memory.
Proof.
  intros iw cfg context fuel run instruction env memory local final Hread Hrun E.
  destruct (primitive_instruction instruction) eqn:Hprimitive.
  - eapply readonly_primitive_memory;[|exact E].
    destruct instruction;cbn in Hprimitive,Hread |- *;try discriminate;exact Hread.
  - destruct instruction;cbn [primitive_instruction] in Hprimitive;try discriminate;
      unfold eval_instruction_in_context in E;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    + cbn [readonly_instructionb] in Hread;apply Bool.andb_true_iff in Hread as [Hyes Hno].
      destruct (lookup_scalar env condition) as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (instruction_results_memory _ _ _ _ _ E) as [values Eif].
      unfold eval_runtime_if,eval_typed_if in Eif.
      destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
      destruct value as [ty bits|ty];[|discriminate].
      destruct (bits=?0)%Z;apply checked_region_memory in Eif.
      * eapply Hrun;[exact Hno|exact Eif].
      * eapply Hrun;[exact Hyes|exact Eif].
    + cbn [readonly_instructionb] in Hread.
      destruct (lookup_scalar env lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar env upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_scalar env step) as [delta|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (lookup_bindings env initial) as [values|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
      destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
      destruct (instruction_results_memory _ _ _ _ _ E) as [out Efor].
      unfold eval_runtime_for,eval_typed_for in Efor.
      destruct (scalar_arguments_check iw [Index;Index;Index] [lo;hi;delta] && runtime_arguments_check iw types values);[|discriminate].
      destruct lo,hi,delta;try discriminate.
      destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
      eapply run_typed_for_preserves_memory_predicate with (P:=fun state=>state=memory);[|reflexivity|exact Efor].
      intros index carried current next state Hcurrent Ebody.
      cbn beta in Ebody.
      destruct (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
        as [localenv|reason| |reason|reason] eqn:Ebindings;cbn [bind_execution] in Ebody;try discriminate.
      rewrite (Hrun _ _ _ _ _ _ _ Hread Ebody);exact Hcurrent.
Qed.
Theorem readonly_region_memory : forall fuel iw cfg context expected types body env memory values final,
  readonly_regionb body=true ->
  eval_region_in_context fuel iw cfg context expected types body env memory=Returned (values,final) -> final=memory.
Proof.
  induction fuel as [|fuel IH];intros iw cfg context expected types body env memory values final Hread E;
    cbn [eval_region_in_context] in E;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected);[|discriminate].
    apply checked_region_memory in E.
    destruct (lookup_bindings env ids) as [bindings|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    inversion E;reflexivity.
  - destruct (readonly_region_head _ _ Hread) as [Hhead Htail].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    assert (Hstate:state=memory).
    { eapply readonly_instruction_memory;[exact Hhead| |exact Estep];intros;eapply IH;eassumption. }
    subst state;eapply IH;eassumption.
Qed.
