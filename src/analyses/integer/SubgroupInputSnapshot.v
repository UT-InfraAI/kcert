(** All contribution and FP32 epilogue observations use the original inputs.
    Only allocations actually read need agree; prior output bytes may differ. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedTernaryDot.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport
 readonly.ReadonlyAllocationLocalTransport integer.SourceI32Fold integer.SourceI32Form
 integer.SourceTernaryFold integer.SourceTernaryIteration integer.I32SubgroupEpilogue.
Import ListNotations.
Lemma subgroup_allocation_agreement_sym:forall first second id,
 one_allocation_agreement first second id ->one_allocation_agreement second first id.
Proof.
 intros first second id Agree;unfold one_allocation_agreement in *.
 destruct(first id),(second id);try contradiction;[apply allocation_equiv_sym;exact Agree|exact I].
Qed.
Definition subgroup_prefix_environment instructions fuel cfg context env memory:=
 match eval_instruction_prefix fuel Index64 cfg context instructions env memory with
 |Returned(_, (local,_))=>Some local|_=>None end.
Theorem subgroup_prefix_snapshot:forall instructions fuel cfg context env first second,
 readonly_prefix_checkb instructions=true ->prefix_load_allocations_agree instructions env first second ->
 subgroup_prefix_environment instructions fuel cfg context env first=
 subgroup_prefix_environment instructions fuel cfg context env second.
Proof.
 intros instructions fuel cfg context env first second Checked Agree.
 assert(Reverse:prefix_load_allocations_agree instructions env second first).
 { intros id binding view Member Known Layout;apply subgroup_allocation_agreement_sym;eapply Agree;eassumption. }
 unfold subgroup_prefix_environment.
 destruct(eval_instruction_prefix fuel Index64 cfg context instructions env first)
 as[[remaining[local state]]| | | |]eqn:First.
 { destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _ Checked Agree First)
   as[Frame Replay];rewrite Replay;reflexivity. }
 all:destruct(eval_instruction_prefix fuel Index64 cfg context instructions env second)
  as[[remaining[local state]]| | | |]eqn:Second;try reflexivity;
  destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _ Checked Reverse Second)
   as[Frame Replay];rewrite First in Replay;discriminate.
Qed.
Theorem subgroup_source_bytes_snapshot:forall count cfg context first second descriptor base offset,
 one_allocation_agreement first second(view_allocation descriptor) ->
 source_dot_read_bytes count cfg context first descriptor base offset=
 source_dot_read_bytes count cfg context second descriptor base offset.
Proof.
 induction count;intros;[reflexivity|cbn[source_dot_read_bytes]].
 rewrite(runtime_load_one_allocation Index64 cfg(execution_access_context context)first second(MemrefBinding descriptor)
  [Bits Index(base+Z.of_nat offset)]ltac:(intros view Layout;injection Layout as <-;assumption)).
 rewrite(IHcount cfg context first second descriptor base(S offset)H);reflexivity.
Qed.
Theorem subgroup_epilogue_snapshot:forall ids fuel cfg context env first second,
 readonly_prefix_checkb(subgroup_epilogue_prefix ids)=true ->
 prefix_load_allocations_agree(subgroup_epilogue_prefix ids)env first second ->
 observe_subgroup_epilogue ids fuel cfg context env first=observe_subgroup_epilogue ids fuel cfg context env second.
Proof.
 intros ids fuel cfg context env first second Checked Agree.
 pose proof(subgroup_prefix_snapshot (subgroup_epilogue_prefix ids) fuel cfg context env first second Checked Agree)as Same.
 unfold subgroup_prefix_environment in Same;unfold observe_subgroup_epilogue.
 destruct(eval_instruction_prefix fuel Index64 cfg context(subgroup_epilogue_prefix ids)env first)
 as[[remaining[local state]]| | | |];
 destruct(eval_instruction_prefix fuel Index64 cfg context(subgroup_epilogue_prefix ids)env second)
 as[[remaining'[local' state']]| | | |];try discriminate;try reflexivity;
 injection Same as <-;reflexivity.
Qed.
Theorem subgroup_i32_term_snapshot:forall form fuel cfg context parent induction index first second,
 readonly_prefix_checkb(source_i32_prefix form)=true ->
 (forall env,bind_runtime_values parent[induction;source_i32_carry form]
  [ScalarBinding(make_bits Index64 Index(Z.of_nat index));source_i32_binding 0]=Returned env ->
  prefix_load_allocations_agree(source_i32_prefix form)env first second) ->
 observe_source_i32_term form fuel cfg context parent induction index first=
 observe_source_i32_term form fuel cfg context parent induction index second.
Proof.
 intros form fuel cfg context parent induction index first second Checked Agree;unfold observe_source_i32_term.
 destruct(bind_runtime_values _ _ _)as[env| | | |]eqn:Bound;try reflexivity.
 pose proof(subgroup_prefix_snapshot (source_i32_prefix form) fuel cfg context env first second Checked(Agree _ eq_refl))as Same.
 unfold subgroup_prefix_environment in Same.
 destruct(eval_instruction_prefix fuel Index64 cfg context(source_i32_prefix form)env first)
 as[[remaining[local state]]| | | |];
 destruct(eval_instruction_prefix fuel Index64 cfg context(source_i32_prefix form)env second)
 as[[remaining'[local' state']]| | | |];try discriminate;try reflexivity;
 injection Same as <-;reflexivity.
Qed.
Theorem subgroup_ternary_term_snapshot:forall inputs prefix fuel cfg context parent induction descriptor index first second,
 readonly_prefix_checkb prefix=true ->
 one_allocation_agreement first second(view_allocation descriptor) ->
 (forall env,bind_runtime_values parent[induction;dot_accumulator inputs]
  [ScalarBinding(make_bits Index64 Index(Z.of_nat index));source_i32_binding 0]=Returned env ->
  prefix_load_allocations_agree prefix env first second) ->
 observe_source_ternary_term inputs prefix fuel cfg context parent induction descriptor index first=
 observe_source_ternary_term inputs prefix fuel cfg context parent induction descriptor index second.
Proof.
 intros inputs prefix fuel cfg context parent induction descriptor index first second Checked Activation Agree.
 unfold observe_source_ternary_term.
 destruct(bind_runtime_values _ _ _)as[env| | | |]eqn:Bound;try reflexivity.
 pose proof(subgroup_prefix_snapshot prefix fuel cfg context env first second Checked(Agree _ eq_refl))as Same.
 unfold subgroup_prefix_environment in Same.
 destruct(eval_instruction_prefix fuel Index64 cfg context prefix env first)
 as[[remaining[local state]]| | | |];
 destruct(eval_instruction_prefix fuel Index64 cfg context prefix env second)
 as[[remaining'[local' state']]| | | |];try discriminate;try reflexivity.
 injection Same as <-.
 destruct(local(dot_word inputs))as[[[ty word|]| | |]|];try reflexivity;destruct ty as[width|];try reflexivity;
 destruct width;try reflexivity.
 destruct(local(dot_index inputs))as[[[ty base|]| | |]|];try reflexivity;destruct ty;try reflexivity.
 rewrite(subgroup_source_bytes_snapshot _ _ _ _ _ _ _ _ Activation);reflexivity.
Qed.
