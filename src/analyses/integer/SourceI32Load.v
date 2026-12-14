(** The i32-load form discharges term definedness from an actual memory read.
    The term function is computed by the readonly source-prefix observer. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory
 RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedMemory LaunchContext I32Subgroup.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotPrefixTransport
 prefix.PrefixExecution prefix.FloatingPrefixExecution vector.Fp16LoadRunExecution integer.SourceI32Fold integer.SourceI32Form.
Import ListNotations.
Open Scope Z_scope.

Lemma source_i32_memory_load_bits:forall cfg context memory descriptor args binding,
 view_element descriptor=Store32 ->
 eval_runtime_memref_load Index64 cfg context memory(MemrefBinding descriptor)args=Returned binding ->
 exists value,binding=source_i32_binding value /\0<=value<subgroup_i32_modulus.
Proof.
 intros cfg context memory descriptor args binding Width Run.
 rewrite runtime_integer_load_compatibility in Run.
 destruct(eval_memref_load Index64 cfg context memory descriptor args)as[scalar| | | |]eqn:Load;
  cbn[bind_execution]in Run;try discriminate;injection Run as <-.
 unfold eval_memref_load in Load.
 destruct(admit_descriptor Index64 cfg memory descriptor)as[[]| | | |];cbn[bind_execution]in Load;try discriminate.
 destruct(resolve_memref_access Index64 descriptor args)as[offset| | | |];cbn[bind_execution]in Load;try discriminate.
 rewrite Width in Load;destruct(byte_load_container _ _ _ _ _ _ _ _ Load)as[raw[Value Range]].
 subst scalar;exists raw;split;[reflexivity|exact Range].
Qed.
Definition source_i32_observed_value form fuel cfg context parent induction memory index :=
 match observe_source_i32_term form fuel cfg context parent induction index memory with Some value=>value|None=>0 end.

Theorem source_i32_load_summary:forall form prefix view indices fuel cfg context parent induction count memory descriptor,
 source_i32_formb form=true ->
 source_i32_prefix form=prefix++[LoadInstruction(source_i32_term form)view indices] ->
 parent view=Some(MemrefBinding descriptor) ->view_element descriptor=Store32 ->
 source_i32_iteration_summary count(source_i32_loop_body form fuel cfg context parent induction)
  (source_i32_observed_value form fuel cfg context parent induction memory)memory.
Proof.
 intros form prefix view indices fuel cfg context parent induction count memory descriptor Checked Shape View Width
  index initial values final InBounds InitialRange Run.
 unfold source_i32_loop_body in Run;cbn[bind_runtime_values]in Run.
 destruct(bind_fresh parent induction(ScalarBinding(make_bits Index64 Index(Z.of_nat index))))
  as[first| | | |]eqn:Induction;cbn[bind_execution]in Run;try discriminate.
 destruct(bind_fresh first(source_i32_carry form)(source_i32_binding initial))as[env| | | |]eqn:Carry;
  cbn[bind_execution bind_runtime_values]in Run;try discriminate.
 assert(EnvironmentView:env view=Some(MemrefBinding descriptor)).
 { eapply bind_fresh_preserves_known;[exact Carry|eapply bind_fresh_preserves_known;[exact Induction|exact View]]. }
 unfold source_i32_form_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Tail]]]].
 assert(PrefixChecked:forallb(half_dot_prefix_instructionb(source_i32_carry form))(source_i32_prefix form)=true)
  by(exact(proj2(proj1(Bool.andb_true_iff _ _)Checked))).
 assert(Readonly:Forall(readonly_instruction)(source_i32_prefix form)).
 { apply Forall_forall;intros instruction Member.
   rewrite forallb_forall in PrefixChecked;specialize(PrefixChecked instruction Member).
   destruct instruction;cbn[half_dot_prefix_instructionb half_dot_prefix_ids]in PrefixChecked;try discriminate;exact I. }
 destruct(readonly_run_facts _ _ _ _ _ _ _ _ Readonly(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Prefix))
  as[Memory[Preserved[Facts Fresh]]];subst state.
 assert(LoadFact:instruction_fact Index64 cfg context memory local(LoadInstruction(source_i32_term form)view indices)).
 { rewrite Forall_forall in Facts;apply Facts;rewrite Shape;apply in_or_app;right;left;reflexivity. }
 destruct LoadFact as[binding[args[value[KnownView[Args[Load Term]]]]]].
 unfold lookup_runtime_view in KnownView;rewrite(Preserved _ _ EnvironmentView)in KnownView;injection KnownView as <-.
 destruct(source_i32_memory_load_bits _ _ _ _ _ _ Width Load)as[raw[Value Range]];subst value.
 destruct(source_i32_bindings_except _ _ _ _ _ _ _ Induction Carry)as[zero[Zero Agree]].
 destruct(half_dot_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ PrefixChecked Agree Prefix)
  as[after[Other[Same[OriginalCarry ZeroCarry]]]].
 assert(Different:source_i32_term form<>source_i32_carry form).
 { apply Bool.andb_true_iff in Checked as[Different _];apply Bool.negb_true_iff,Nat.eqb_neq in Different;exact Different. }
 assert(Observed:observe_source_i32_term form fuel cfg context parent induction index memory=Some raw).
 { unfold observe_source_i32_term;rewrite Zero,Other;rewrite <-(Same _ Different),Term;reflexivity. }
 unfold source_i32_observed_value;rewrite Observed.
 eapply source_i32_tail_value;[|exact Term|exact Tail].
 eapply Preserved;apply(bind_fresh_lookup _ _ _ _ Carry).
Qed.
