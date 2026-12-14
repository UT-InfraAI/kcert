(** * Actual nested loop + two stores reaches a correctly initialized barrier. *)
From Stdlib Require Import Lists.List ZArith.ZArith Strings.String Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier AccessEvents Trace Ordering.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Analyses Require Import contextual.ContextualAdmission readonly.ReadonlyValueSuffix readonly.ReadonlySuffixSafety readonly.ReadonlyTerminalLoopSafety publication.PublicationBindingFrame execution.StructuredControlFrame publication.BlockPublicationLedger collective.BlockPhaseOrdering.
From Kcert.Analyses Require Import vector.LanePublicationControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.OwnedLanePublication.
From Kcert.Test.ir Require Import ReadonlySuffixSafetyRegression ReadonlyTerminalLoopSafetyRegression OwnedPublicationCapabilityRegression.
Import ListNotations.
Definition returned {A}(result:execution_outcome A):=match result with Returned _=>true|_=>false end.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition phase_following:=RegionEnd ReturnExit[].
Definition phase_suffix:=two_word_publication_region 100 20 101 21 6 barrier_op phase_following.
Definition full_env:runtime_environment:=fun id=>
  if Nat.eqb id 100 then Some(FloatingMemrefBinding Binary32 partial_view)
  else if Nat.eqb id 101 then Some(MemrefBinding flag_view)
  else if Nat.eqb id 6 then Some(ScalarBinding(Bits Index 0))else loop_env 2 id.
Definition full_facts:admission_facts:=[(100%nat,AdmissionFloatingView Binary32 32 false true);
  (101%nat,AdmissionView Store32 32 false true);(6%nat,AdmissionIndex 0 1)]++loop_facts 2.
Definition complete_checked:=certify_terminal_value_loop Index64(launch_context_scope shape)
  (certify_contextual_launch_instruction Index64 shape)full_facts 0 1 2 10[11;12]%nat[3;4]%nat[20;21]%nat
  [FloatingType Binary32;ScalarType(Integer W32)]nested_body.
Example complete_actual_entry_is_accepted:accepted complete_checked=true.
Proof. vm_compute;reflexivity. Qed.
Lemma initial_loop_environment_models :admission_environment_models Index64 a100_byte_memory_config owner_zero owned_base(loop_facts 2)(loop_env 2).
Proof.
  intros [|[|[|[|[|[|id]]]]]];cbn [loop_facts loop_env admission_lookup nth_error];
    try reflexivity;repeat eexists;try reflexivity;try(unfold admission_binding_models;repeat eexists;repeat split;vm_compute;try reflexivity;lia).
all:cbn [Nat.eqb nth_error];try reflexivity;try lia.
destruct id;reflexivity.
Qed.
Lemma complete_actual_entry_models :admission_environment_models Index64 a100_byte_memory_config owner_zero owned_base full_facts full_env.
Proof.
  intro id;unfold full_facts;cbn [app admission_lookup].
  destruct(Nat.eqb id 100)eqn:Partial;[|destruct(Nat.eqb id 101)eqn:Flag;[|destruct(Nat.eqb id 6)eqn:Tid]].
  - exists(FloatingMemrefBinding Binary32 partial_view);split;[unfold full_env;rewrite Partial;reflexivity|].
    exists partial_view;split;[reflexivity|];split;[reflexivity|];split.
    + intros index Range Impossible;discriminate.
    + intros index Range _;destruct(dense_owned_word_publication_total Index64 a100_byte_memory_config owner_zero owned_base partial_view 32 index 0
        owned_partial_access Range ltac:(change(0<=0<4294967296);split;lia))as [final[event[Store _]]].
      exists final;eapply traced_memref_store_result;exact Store.
  - exists(MemrefBinding flag_view);split;[unfold full_env;rewrite Partial,Flag;reflexivity|].
    exists flag_view;split;[reflexivity|];split;[reflexivity|];split.
    + intros index Range Impossible;discriminate.
    + intros index Range _;destruct(dense_owned_word_publication_total Index64 a100_byte_memory_config owner_zero owned_base flag_view 32 index 0
        owned_flag_access Range ltac:(change(0<=0<4294967296);split;lia))as [final[event[Store _]]].
      exists final;eapply traced_memref_store_result;exact Store.
  - exists(ScalarBinding(Bits Index 0));split;[unfold full_env;rewrite Partial,Flag,Tid;reflexivity|].
    exists 0;split;[reflexivity|];split;[change(0<=0<18446744073709551616);split;lia|lia].
  - change(match admission_lookup(loop_facts 2)id with None=>full_env id=None|Some fact=>exists binding,full_env id=Some binding /\
      admission_binding_models Index64 a100_byte_memory_config owner_zero owned_base fact binding end).
    unfold full_env;rewrite Partial,Flag,Tid;exact(initial_loop_environment_models id).
Qed.
Definition actual_source:=RegionDo(ForInstruction 0 1 2 10[11;12]%nat[3;4]%nat[20;21]%nat
  [FloatingType Binary32;ScalarType(Integer W32)]nested_body)phase_suffix.
Definition actual_start:=initial_thread_control actual_source full_env.
Definition after_local:=run_thread_steps 15 Index64 a100_byte_memory_config context actual_start owned_base.
Example actual_nested_loop_and_stores_reach_barrier:
  bind_execution after_local(fun '(control,_)=>match control with
    |ThreadRunning ReturnExit[](RegionDo(BarrierInstruction op[])_)_ FinishThread=>Returned op
    |_=>Unsupported "unexpected control"end)=Returned barrier_op.
Proof. vm_compute;reflexivity. Qed.
Example actual_nested_loop_publishes_partial_zero:
  bind_execution after_local(fun '(_,memory)=>erase_access(traced_runtime_memref_load Index64 a100_byte_memory_config owner_zero
    memory(FloatingMemrefBinding Binary32 partial_view)[Bits Index 0]))=Returned(FloatingBinding(FloatBits Binary32 0)).
Proof. vm_compute;reflexivity. Qed.
Example actual_nested_loop_publishes_i32_validity:
  bind_execution after_local(fun '(_,memory)=>erase_access(traced_runtime_memref_load Index64 a100_byte_memory_config owner_zero
    memory(MemrefBinding flag_view)[Bits Index 0]))=Returned(ScalarBinding(Bits(Integer W32)1)).
Proof. vm_compute;reflexivity. Qed.
Example unchanged_other_lane_is_still_uninitialized:
  returned(bind_execution after_local(fun '(_,memory)=>erase_access(traced_runtime_memref_load Index64 a100_byte_memory_config owner_zero
    memory(FloatingMemrefBinding Binary32 partial_view)[Bits Index 1])))=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_frames_keep_owned_views_and_physical_index:
  bind_execution(run_thread_steps 13 Index64 a100_byte_memory_config context actual_start owned_base)
    (fun '(control,_)=>match control with ThreadRunning _ _ _ env _=>Returned(env 100%nat,env 101%nat,env 6%nat)
      |_=>Returned(None,None,None)end)=Returned(Some(FloatingMemrefBinding Binary32 partial_view),Some(MemrefBinding flag_view),Some(ScalarBinding(Bits Index 0))).
Proof. vm_compute;reflexivity. Qed.
Lemma exact_initial_publication_bindings:publication_bindings 100 101 6 partial_view flag_view 0 full_env.
Proof. repeat split;reflexivity. Qed.
Theorem every_checked_actual_nested_loop_can_publish_without_a_success_premise : forall
  (checked:checked_terminal_value_loop Index64(launch_context_scope shape)full_facts 0 1 2 10
    [11;12]%nat[3;4]%nat[20;21]%nat[FloatingType Binary32;ScalarType(Integer W32)]nested_body)
  memory(Models:admission_environment_models Index64 a100_byte_memory_config(execution_access_context context)
    owned_base full_facts full_env),
  memory_initialized_extension owned_base memory ->exists env final,
  thread_execution Index64 a100_byte_memory_config context actual_start memory
    (publication_barrier_control barrier_op phase_following env)final /\
  memory_initialized_extension memory final /\
  published_lane_word Index64 a100_byte_memory_config final 100 0 /\
  published_lane_word Index64 a100_byte_memory_config final 101 0.
Proof.
  intros checked memory Models Extension.
  assert(Context:check_execution_context Index64 context=Returned tt)by reflexivity.
  assert(Scope:launch_context_scope shape context)by(unfold launch_context_scope,context;eexists;eexists;split;reflexivity).
  destruct(checked_terminal_value_loop_step _ _ _ _ _ _ _ _ _ _ _ _ checked a100_byte_memory_config context owned_base
    full_env memory phase_suffix Models Context)as [active[Step Local]].
  set(sink:=readonly_value_suffix Index64 a100_byte_memory_config context owned_base
    [FloatingType Binary32;ScalarType(Integer W32)][20;21]%nat phase_suffix full_facts
    (terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ checked)full_env
    (terminal_loop_results_binding _ _ _ _ _ _ _ _ _ _ _ _ checked)Models).
  assert(Frame:structured_control_frame actual_source(publication_bindings 100 101 6 partial_view flag_view 0)active).
  { eapply actual_publication_binding_frame_step;[exact Context| |exact Step].
    apply structured_initial_control_frame;exact exact_initial_publication_bindings. }
  assert(Cap:lane_publication_control Index64(launch_context_scope shape)a100_byte_memory_config context owned_base sink actual_source
    100 20 101 21 6 partial_view flag_view 0 barrier_op phase_following memory active).
  { constructor;assumption. }
  destruct(lane_publication_total_to_actual_barrier Index64(launch_context_scope shape)a100_byte_memory_config context owned_base sink
    actual_source 100 20 101 21 6 partial_view flag_view 0 barrier_op phase_following 32 Scope Context eq_refl eq_refl eq_refl
    ltac:(discriminate)ltac:(lia)memory active Extension
    (dense_owned_word_access_initialized_extension _ _ _ _ _ _ _ owned_partial_access Extension)
    (dense_owned_word_access_initialized_extension _ _ _ _ _ _ _ owned_flag_access Extension)Cap)
    as [env[final[Execution[Extended[Partial Flag]]]]].
  exists env,final;split;[econstructor;eassumption|auto].
Qed.
Definition actual_checked_certificate:checked_terminal_value_loop Index64(launch_context_scope shape)full_facts 0 1 2 10
  [11;12]%nat[3;4]%nat[20;21]%nat[FloatingType Binary32;ScalarType(Integer W32)]nested_body.
Proof.
  destruct complete_checked as [checked|]eqn:Checked;[exact checked|].
  pose proof complete_actual_entry_is_accepted as Accepted;rewrite Checked in Accepted;discriminate.
Defined.
Theorem concrete_actual_owned_loop_publication_is_complete : forall memory,
  memory_initialized_extension owned_base memory ->exists env final,
  thread_execution Index64 a100_byte_memory_config context actual_start memory
    (publication_barrier_control barrier_op phase_following env)final /\
  memory_initialized_extension memory final /\
  published_lane_word Index64 a100_byte_memory_config final 100 0 /\
  published_lane_word Index64 a100_byte_memory_config final 101 0.
Proof.
  intros memory Extension;eapply every_checked_actual_nested_loop_can_publish_without_a_success_premise;
    [exact actual_checked_certificate|exact complete_actual_entry_models|exact Extension].
Qed.
Definition leader_read:=access_event owner_zero ReadAccess 100
  {|allocation_domain:=WorkgroupDomain 0;allocation_base:=8448;allocation_size:=128;allocation_live:=true;
    allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}4 Store32(Bits(Integer W32)0)[0;0;0;0].
Definition actual_publication:barrier_publication:={|publication_block:=0;publication_occurrence:=
  {|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|};publication_participants:=[owner_zero;{|context_block:=0;context_thread:=1|}]|}.
Example publication_orders_other_lane_before_leader:
  check_no_unordered_conflict(published_block_trace[event 1 4]actual_publication[leader_read])=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_publication_refuses_cross_lane_read:
  check_no_unordered_conflict[MemoryEvent(event 1 4);MemoryEvent leader_read]=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_participant_set_refuses_cross_lane_read:
  check_no_unordered_conflict(published_block_trace[event 1 4]
    {|publication_block:=0;publication_occurrence:=publication_occurrence actual_publication;publication_participants:=[owner_zero]|}[leader_read])=false.
Proof. vm_compute;reflexivity. Qed.
