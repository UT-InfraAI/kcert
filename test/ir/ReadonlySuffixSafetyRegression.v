(** * Actual mixed scalar carries, nested branches/loops, and typed suffix progress. *)
From Stdlib Require Import Lists.List NArith.NArith ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingOps ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.OwnedBlockLocalAdmission readonly.ReadonlyValueRegion admission.ValueSuffixControlAdmission readonly.ReadonlyValueSuffix readonly.ReadonlySuffixEffects readonly.ReadonlySuffixSafety readonly.ReadonlyContinuationCut.
Import ListNotations.
Open Scope Z_scope.
Definition dims x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition shape:launch_shape:={|launch_grid:=dims 1 1 1;launch_block:=dims 32 1 1|}.
Definition context:=PhysicalContext a100_launch_limits
  {|context_launch:=shape;context_block_coordinates:=dims 0 0 0;context_thread_coordinates:=dims 0 0 0|}.
Definition emptyenv:runtime_environment:=fun _=>None.
Definition emptymemory:byte_memory:=fun _=>None.
Definition scalar_literal id value ty:=ScalarInstruction id
  {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=ty;scalar_properties:=[]|} [].
Definition nested_yes:=RegionDo(ForInstruction 0 1 2 15[16;17]%nat[11;12]%nat[18;19]%nat phase_local_types
  (RegionEnd YieldExit[16;17]%nat))(RegionEnd YieldExit[18]%nat).
Definition nested_body:=RegionDo(IfInstruction 5[13]%nat[FloatingType Binary32] nested_yes
  (RegionEnd YieldExit[11]%nat))(RegionEnd YieldExit[13;12]%nat).
Definition nested upper:=fold_right RegionDo
  (RegionDo(ForInstruction 0 1 2 10[11;12]%nat[3;4]%nat[20;21]%nat phase_local_types nested_body)
    (RegionEnd YieldExit[20;21]%nat))
  [scalar_literal 0 0 Index;scalar_literal 1 upper Index;scalar_literal 2 1 Index;
   FloatingInstruction 3(FloatConstant Binary32 0)[];scalar_literal 4 1(Integer W32);scalar_literal 5 1(Integer W1)].
Definition barrier_op:barrier_operation:={|barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition publishing:=RegionDo(BarrierInstruction barrier_op[])(RegionEnd ReturnExit[]).
Definition checked ids region:=certify_phase_local_region Index64(launch_context_scope shape)
  (certify_contextual_launch_instruction Index64 shape)[]ids region.
Definition accepted {A}(value:option A):=match value with Some _=>true|None=>false end.
Example actual_checked_nested_readonly_phase:accepted(checked[40;41]%nat(nested 2))=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_checked_empty_partition_phase:accepted(checked[40;41]%nat(nested 0))=true.
Proof. vm_compute;reflexivity. Qed.
Example checked_nested_phase_refuses_duplicate_result_ids:accepted(checked[40;40]%nat(nested 2))=false.
Proof. vm_compute;reflexivity. Qed.
Example checked_nested_phase_refuses_arity_mismatch:accepted(checked[40]%nat(nested 2))=false.
Proof. vm_compute;reflexivity. Qed.
Example checked_nested_phase_keeps_parent_and_local_result_scopes:accepted(checked[20;41]%nat(nested 2))=true.
Proof. vm_compute;reflexivity. Qed.
Example checked_nested_phase_refuses_local_store:
  accepted(checked[40;41]%nat(RegionDo(StoreInstruction 99 3[0]%nat)(nested 2)))=false.
Proof. vm_compute;reflexivity. Qed.
Example checked_nested_phase_refuses_local_barrier:
  accepted(checked[40;41]%nat(RegionDo(BarrierInstruction barrier_op[])(nested 2)))=false.
Proof. vm_compute;reflexivity. Qed.
Example nested_prefix_reaches_actual_publishing_result_bindings:
  bind_execution(run_thread_steps 20 Index64 a100_byte_memory_config context
    (phase_local_control[40;41]%nat(nested 2)publishing emptyenv)emptymemory)
    (fun '(control,_)=>match control with
      |ThreadRunning ReturnExit [] _ env FinishThread=>Returned(env 40%nat,env 41%nat)
      |_=>Returned(None,None)end)=
    Returned(Some(FloatingBinding(FloatBits Binary32 0)),Some(ScalarBinding(Bits(Integer W32)1))).
Proof. vm_compute;reflexivity. Qed.
Example empty_partition_reaches_actual_publishing_result_bindings:
  bind_execution(run_thread_steps 8 Index64 a100_byte_memory_config context
    (phase_local_control[40;41]%nat(nested 0)publishing emptyenv)emptymemory)
    (fun '(control,_)=>match control with
      |ThreadRunning ReturnExit [] _ env FinishThread=>Returned(env 40%nat,env 41%nat)
      |_=>Returned(None,None)end)=
    Returned(Some(FloatingBinding(FloatBits Binary32 0)),Some(ScalarBinding(Bits(Integer W32)1))).
Proof. vm_compute;reflexivity. Qed.
Lemma empty_environment_models : forall cfg ctx base,
  admission_environment_models Index64 cfg(execution_access_context ctx)base[]emptyenv.
Proof. intros cfg ctx base id;reflexivity. Qed.
Theorem every_checked_readonly_phase_has_memory_preserving_residual_completion :
  forall upper cfg ctx base memory (certificate:checked_phase_local_region Index64(launch_context_scope shape)[]
    [40;41]%nat(nested upper)),
  launch_context_scope shape ctx ->check_execution_context Index64 ctx=Returned tt ->
  memory_initialized_extension base memory ->exists local,
    thread_execution Index64 cfg ctx(phase_local_control[40;41]%nat(nested upper)publishing emptyenv)memory
      (ThreadRunning ReturnExit [] publishing local FinishThread)memory /\
    admission_environment_models Index64 cfg(execution_access_context ctx)base
      (phase_local_next _ _ _ _ _ certificate)local.
Proof.
  intros upper cfg ctx base memory certificate Scope Context Initialized.
  pose proof(checked_readonly_suffix_initial Index64(launch_context_scope shape)cfg ctx base phase_local_types
    [40;41]%nat publishing[](phase_local_next _ _ _ _ _ certificate)(nested upper)emptyenv
    (phase_local_readonly _ _ _ _ _ certificate)(phase_local_binding _ _ _ _ _ certificate)
    (empty_environment_models cfg ctx base))as Checked.
  exact(admitted_readonly_suffix_total _ _ _ _ _ _ _ _ Scope Context Checked Initialized).
Qed.
Example actual_nested_cut_has_same_erased_prefix :
  readonly_control_cut[40;41]%nat publishing emptyenv
    (phase_local_control[40;41]%nat(nested 2)publishing emptyenv)
    (phase_local_control[40;41]%nat(nested 2)cut_empty_region emptyenv).
Proof. constructor;constructor. Qed.
Example actual_nested_readonly_shape :readonly_suffix_control[40;41]%nat publishing emptyenv
  (phase_local_control[40;41]%nat(nested 2)publishing emptyenv).
Proof. apply readonly_suffix_initial;vm_compute;reflexivity. Qed.
Example publishing_suffix_is_excluded_from_local_readonly_effects :
  readonly_suffix_control[40;41]%nat publishing emptyenv
    (ThreadRunning ReturnExit [] publishing emptyenv FinishThread).
Proof. constructor. Qed.
Example actual_nested_prefix_returns_no_extra_output_ids:
  bind_execution(run_thread_steps 20 Index64 a100_byte_memory_config context
    (phase_local_control[40;41]%nat(nested 2)publishing emptyenv)emptymemory)
    (fun '(control,_)=>match control with
      |ThreadRunning _ _ _ env _=>Returned(env 20%nat,env 21%nat)
      |_=>Returned(None,None)end)=Returned(None,None).
Proof. vm_compute;reflexivity. Qed.
Example source_bound_result_facts_check_exact_operand_order:
  admission_runtime_operands_check[(41%nat,AdmissionScalar(Integer W32));(40%nat,AdmissionFloating Binary32)]
    [40;41]%nat phase_local_types=true.
Proof. vm_compute;reflexivity. Qed.
Example source_bound_result_facts_refuse_swapped_operand_order:
  admission_runtime_operands_check[(41%nat,AdmissionScalar(Integer W32));(40%nat,AdmissionFloating Binary32)]
    [41;40]%nat phase_local_types=false.
Proof. vm_compute;reflexivity. Qed.
Theorem every_checked_readonly_phase_derives_actual_publication_words :
  forall upper cfg ctx base memory(certificate:checked_phase_local_region Index64(launch_context_scope shape)[]
    [40;41]%nat(nested upper)),
  launch_context_scope shape ctx ->check_execution_context Index64 ctx=Returned tt ->
  memory_initialized_extension base memory ->exists local partial valid,
    thread_execution Index64 cfg ctx(phase_local_control[40;41]%nat(nested upper)publishing emptyenv)memory
      (ThreadRunning ReturnExit [] publishing local FinishThread)memory /\
    lookup_bindings local[40;41]%nat=Returned
      [FloatingBinding(FloatBits Binary32 partial);ScalarBinding(Bits(Integer W32)valid)] /\
    floating_raw_valid Binary32 partial /\value_well_formed Index64(Bits(Integer W32)partial) /\
    value_well_formed Index64(Bits(Integer W32)valid).
Proof.
  intros upper cfg ctx base memory certificate Scope Context Initialized.
  destruct(every_checked_readonly_phase_has_memory_preserving_residual_completion upper cfg ctx base memory certificate
    Scope Context Initialized)as [local[Execution Models]].
  destruct(checked_phase_local_ready_store_words Index64(launch_context_scope shape)[][40;41]%nat(nested upper)certificate cfg ctx base local Models)
    as [partial[valid[Lookup[Raw[Partial Valid]]]]].
  exists local,partial,valid;split;[exact Execution|];split;[exact Lookup|];split;[exact Raw|];split;assumption.
Qed.
