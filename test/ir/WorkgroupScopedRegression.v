(** Suspended nested control and actual same-block access events. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence
 Interleaving Barrier Trace AccessEvents.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Analyses Require Import execution.BoundedStructured readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedControlTransport scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport scheduling.WorkgroupScopedThread scheduling.WorkgroupScopedSymmetry scheduling.WorkgroupScopedCollective scheduling.WorkgroupScopedRefocus prefix.PrefixExecution correspondence.SourceContinuationRefocus collective.CollectivePostReplay.
From Kcert.Test.ir Require Import CoarsenedPhaseProgramRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Module F:=CoarsenedPhaseProgramRegression.

Definition scoped_env dead:runtime_environment:=fun id=>match id with
 |0%nat=>Some(MemrefBinding(F.planned_view 0 WorkgroupSpace))
 |1%nat=>Some(ScalarBinding(Bits Index 0))|2%nat=>Some(ScalarBinding(Bits Index 3))
 |3%nat=>Some(ScalarBinding(Bits Index 1))|4%nat=>Some(ScalarBinding(Bits(Integer W32)42))
 |5%nat=>Some(ScalarBinding(Bits(Integer W32)1))|6%nat=>Some(ScalarBinding(Bits(Integer W1)1))
 |99%nat=>dead|_=>None end.
Definition scoped_add:scalar_operation:={|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];
 scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition scoped_body:=RegionDo(ForInstruction 1 2 3 10[11]%nat[4]%nat[12]%nat[ScalarType(Integer W32)]
 (RegionDo(IfInstruction 6[13]%nat[ScalarType(Integer W32)]
 (RegionDo(ScalarInstruction 14 scoped_add[11;5]%nat)(RegionEnd YieldExit[14]%nat))(RegionEnd YieldExit[11]%nat))
 (RegionEnd YieldExit[13]%nat)))
 (RegionDo(StoreInstruction 0 12[1]%nat)(RegionEnd ReturnExit[])).
Definition scoped_ids:=structured_region_identities scoped_body.
Definition scoped_old:=PhysicalContext a100_launch_limits(F.planned_context F.planned_source_shape 1).
Definition scoped_new:=PhysicalContext a100_launch_limits(F.planned_context F.planned_target_shape 0).
Definition scoped_origin:=scoped_env(Some(ScalarBinding(Bits(Integer W32)999))).
Definition scoped_candidate:=scoped_env None.
Lemma scoped_memory_domains:memory_nonprivate_domains F.planned_memory.
Proof.
 intros id allocation Lookup;unfold F.planned_memory in Lookup.
 destruct id as[|[|id]];try discriminate;injection Lookup as <-;exact I.
Qed.
Example checked_scope_contains_nested_binders_and_result_ids:
 workgroup_scoped_checkb 20 scoped_ids scoped_body=true.
Proof. vm_compute;reflexivity. Qed.
Example a_scope_that_omits_a_defined_result_is_refused:
 workgroup_scoped_checkb 20(filter(fun id=>negb(Nat.eqb id 14))scoped_ids)scoped_body=false.
Proof. vm_compute;reflexivity. Qed.
Example dead_prefix_results_can_differ_at_member_entry:
 workgroup_scoped_controls 20 scoped_ids(initial_thread_control scoped_body scoped_origin)
 (initial_thread_control scoped_body scoped_candidate).
Proof.
 constructor;[apply workgroup_scoped_check_sound;exact checked_scope_contains_nested_binders_and_result_ids| |constructor].
 intros id Member;assert(Below:(id<20)%nat)by(vm_compute in Member;intuition subst;lia).
 unfold scoped_origin,scoped_candidate,scoped_env;do 20(destruct id as[|id];[reflexivity|]);lia.
Qed.
Definition scoped_suspended context env:=run_thread_steps 2 Index64 F.planned_config context
 (initial_thread_control scoped_body env)F.planned_memory.
Example the_shared_step_law_relates_the_actual_suspended_controls : forall active memory,
 scoped_suspended scoped_old scoped_origin=Returned(active,memory) ->
 exists after,scoped_suspended scoped_new scoped_candidate=Returned(after,memory) /\
 workgroup_scoped_controls 20 scoped_ids active after /\memory_nonprivate_domains memory.
Proof.
 intros active memory Source.
 eapply(workgroup_scoped_run_steps 2 20 scoped_ids Index64 F.planned_config scoped_old scoped_new
 (initial_thread_control scoped_body scoped_origin)(initial_thread_control scoped_body scoped_candidate)
 F.planned_memory active memory);
 [vm_compute;reflexivity|vm_compute;reflexivity|reflexivity|exact scoped_memory_domains|
 exact dead_prefix_results_can_differ_at_member_entry|exact Source].
Qed.
Example the_test_stops_inside_a_branch_inside_a_carried_loop:
 bind_execution(scoped_suspended scoped_old scoped_origin)(fun '(control,memory)=>match control with
 |ThreadRunning YieldExit _ _ _ (ResumeBranch _ (ResumeLoop frame FinishThread))=>Returned(loop_next_index frame)
 |_=>Unsupported "nested suspension missing"end)=Returned 1.
Proof. vm_compute;reflexivity. Qed.
Example either_physical_thread_completes_the_same_three_iteration_sum:
 bind_execution(run_thread_steps 15 Index64 F.planned_config scoped_old(initial_thread_control scoped_body scoped_origin)F.planned_memory)
 (fun '(control,memory)=>bind_execution(eval_byte_load Index64 F.planned_config(execution_access_context scoped_old)memory 0 0 Store32)
 (fun value=>Returned(control,value)))=Returned(ThreadFinished,Bits(Integer W32)45) /\
 bind_execution(run_thread_steps 15 Index64 F.planned_config scoped_new(initial_thread_control scoped_body scoped_candidate)F.planned_memory)
 (fun '(control,memory)=>bind_execution(eval_byte_load Index64 F.planned_config(execution_access_context scoped_new)memory 0 0 Store32)
 (fun value=>Returned(control,value)))=Returned(ThreadFinished,Bits(Integer W32)45).
Proof. vm_compute;split;reflexivity. Qed.
Example an_observed_result_collision_fails_before_any_store:
 let collision:=fun id=>if Nat.eqb id 14 then Some(ScalarBinding(Bits(Integer W32)7))else scoped_candidate id in
 run_thread_steps 3 Index64 F.planned_config scoped_new(initial_thread_control scoped_body collision)F.planned_memory=
 Unsupported "SSA identifier already bound".
Proof. vm_compute;reflexivity. Qed.
Example nested_gpu_queries_are_outside_the_replay_body_subset:
 workgroup_scoped_checkb 20[1]%nat(RegionDo(GpuIdentityInstruction 1(F.planned_query GpuThreadId)[])(RegionEnd ReturnExit[]))=false.
Proof. vm_compute;reflexivity. Qed.
Example an_inner_barrier_is_outside_the_replay_body_subset:
 workgroup_scoped_checkb 20[](RegionDo(BarrierInstruction F.planned_barrier[])(RegionEnd ReturnExit[]))=false.
Proof. vm_compute;reflexivity. Qed.

Definition scoped_half_view:memref_descriptor:={|view_allocation:=0;view_element:=Store16;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[1]%Z;view_strides:=[1]%Z|}.
Definition scoped_half_memory raw:byte_memory:=fun id=>match id with
 |0%nat=>Some{|allocation_domain:=WorkgroupDomain 0;allocation_base:=0;allocation_size:=2;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=write_bytes(fun _=>None)0(encode_integer LittleEndian Store16 raw)|}|_=>None end.
Definition scoped_half_env dead:runtime_environment:=fun id=>match id with
 |0%nat=>Some(FloatingMemrefBinding Binary16 scoped_half_view)|1%nat=>Some(ScalarBinding(Bits Index 0))
 |99%nat=>dead|_=>None end.
Definition scoped_half_load env:=ThreadRunning ReturnExit[](RegionDo(LoadInstruction 8 0[1]%nat)(RegionEnd ReturnExit[]))env FinishThread.
Definition scoped_load_bits context raw:=bind_execution(step_thread Index64 F.planned_config context
 (scoped_half_load(scoped_half_env None))(scoped_half_memory raw))
 (fun '(control,memory)=>match control with ThreadRunning _ _ _ env _=>Returned(env 8%nat)|_=>Unsupported "missing load result"end).
Example raw_half_nan_payload_survives_thread_reassignment:
 scoped_load_bits scoped_old 32002=Returned(Some(FloatingBinding(FloatBits Binary16 32002))) /\
 scoped_load_bits scoped_new 32002=Returned(Some(FloatingBinding(FloatBits Binary16 32002))).
Proof. vm_compute;split;reflexivity. Qed.
Example raw_half_negative_zero_survives_thread_reassignment:
 scoped_load_bits scoped_old 32768=Returned(Some(FloatingBinding(FloatBits Binary16 32768))) /\
 scoped_load_bits scoped_new 32768=Returned(Some(FloatingBinding(FloatBits Binary16 32768))).
Proof. vm_compute;split;reflexivity. Qed.
Definition scoped_access_signature context raw:=bind_execution(thread_access Index64 F.planned_config context
 (scoped_half_load(scoped_half_env None))(scoped_half_memory raw))(fun observation=>match observation with
 |Some event=>Returned(event_owner event,event_allocation event,event_offset event,event_value event,event_bytes event)
 |None=>Unsupported "no load event"end).
Example load_event_keeps_address_value_and_bytes_with_the_new_owner:
 scoped_access_signature scoped_new 32002=Returned(physical_access_context(F.planned_context F.planned_target_shape 0),0%nat,0,
 Bits(Integer W16)32002,encode_integer LittleEndian Store16 32002).
Proof. vm_compute;reflexivity. Qed.
Example another_workgroup_cannot_load_these_shared_bytes:
 scoped_load_bits(LogicalContext{|context_block:=1;context_thread:=0|})32002=Undefined "invalid byte read".
Proof. vm_compute;reflexivity. Qed.

Definition scoped_pool:barrier_state:={|collective_settings:=F.planned_settings F.planned_target_shape;
 collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[nonwaiting_thread(F.planned_context F.planned_target_shape 0)4(scoped_half_load(scoped_half_env None));
 nonwaiting_thread(F.planned_context F.planned_target_shape 1)4 ThreadFinished];
 collective_memory:=scoped_half_memory 32002;collective_publications:=[]|}.
Example actual_collective_advance_retains_peer_and_publication_state:
 bind_execution(traced_action(AdvanceThread 0)scoped_pool)(fun '(state,events)=>Returned
 (nth_error(collective_threads state)1,collective_publications state,
 map(fun event=>match event with MemoryEvent access=>Some(event_owner access,event_bytes access)|_=>None end)events))=
 Returned(Some(nonwaiting_thread(F.planned_context F.planned_target_shape 1)4 ThreadFinished),[],
 [Some(physical_access_context(F.planned_context F.planned_target_shape 0),encode_integer LittleEndian Store16 32002)]).
Proof. vm_compute;reflexivity. Qed.

Definition scoped_dead_prefix:=[ScalarInstruction 99{|scalar_instruction:=Constant 999;scalar_operands:=[];
 scalar_result:=Integer W32;scalar_properties:=[]|}[]].
Definition scoped_after_dead:=match eval_instruction_prefix 1 Index64 F.planned_config scoped_old scoped_dead_prefix
 scoped_candidate F.planned_memory with Returned(_, (env,_))=>env|_=>scoped_candidate end.
Example post_scope_is_derived_from_the_real_prefix_execution:
 workgroup_scoped_controls 20 scoped_ids(initial_thread_control scoped_body scoped_after_dead)
 (initial_thread_control scoped_body scoped_candidate).
Proof.
 eapply source_continuation_refocus_controls with(prefix:=scoped_dead_prefix)(prefix_fuel:=1%nat)(remaining:=0%nat)
 (iw:=Index64)(cfg:=F.planned_config)(context:=scoped_old)(prefix_memory:=F.planned_memory)(published:=F.planned_memory).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - constructor.
Qed.
