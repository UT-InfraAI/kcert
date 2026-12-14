(** * A scalar FMA kernel on the shared A100 machine.
    Every valid FP16 or FP32 input is permitted. The output allocation has one
    extra byte so that output framing has a nonempty protected interval. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
  FloatingValue FloatingMode FloatingCompute FloatingOps FloatingResult StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage TypedMemory TypedMemref Memref LaunchContext
  KernelArguments FiniteMemory ThreadStep ThreadCorrespondence ThreadRank Interleaving Barrier Trace Progress CollectiveRank FixedViews RankedLayout SingleThread PhaseAdmission OperationalConfluence FloatingExecution.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier MemoryLayout.
Import ListNotations.
Open Scope list_scope.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition fma_shape : launch_shape := {|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=1;dim_y:=1;dim_z:=1|}|}.
Definition fma_context : launch_context := {|context_launch:=fma_shape;context_block_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|};
  context_thread_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|}|}.
Definition fma_settings : interleaving_settings := {|settings_limits:=a100_launch_limits;settings_shape:=fma_shape;settings_memory:=a100_byte_memory_config|}.
Definition fma_view format : memref_descriptor := {|view_allocation:=0;view_element:=storage_representation (FloatingStorage format);
  view_space:=GlobalSpace;view_offset:=0;view_extents:=[1];view_strides:=[1]|}.
Definition fma_allocation format : byte_allocation := {|allocation_domain:=GlobalDomain;allocation_base:=4096;
  allocation_size:=Z.of_nat (floating_bytes format)+1;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
  allocation_cells:=fun address=>if (0<=?address)&&(address<?Z.of_nat (floating_bytes format)+1) then Some 0 else None|}.
Definition fma_entries format := [{|entry_identity:=0;entry_allocation:=fma_allocation format;entry_virtual_base:=4096|}].
Definition fma_memory format := listed_memory (fma_entries format).
Definition fma_constraints format : memref_constraints := {|constraint_element:=storage_representation (FloatingStorage format);
  constraint_space:=GlobalSpace;constraint_offset:=Some 0;constraint_extents:=[Some 1];constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition fma_parameters format := [(0%nat,FloatingMemrefType format (fma_constraints format));
  (1%nat,FloatingType format);(2%nat,FloatingType format);(3%nat,FloatingType format);(4%nat,ScalarType Index)].
Definition fma_values format x y z := [FloatingMemrefBinding format (fma_view format);
  FloatingBinding (FloatBits format x);FloatingBinding (FloatBits format y);FloatingBinding (FloatBits format z);ScalarBinding (Bits Index 0)].
Definition fma_arguments format x y z :=
  [{|argument_identity:=0;argument_type:=FloatingMemrefType format (fma_constraints format);argument_binding:=FloatingMemrefBinding format (fma_view format)|};
   {|argument_identity:=1;argument_type:=FloatingType format;argument_binding:=FloatingBinding (FloatBits format x)|};
   {|argument_identity:=2;argument_type:=FloatingType format;argument_binding:=FloatingBinding (FloatBits format y)|};
   {|argument_identity:=3;argument_type:=FloatingType format;argument_binding:=FloatingBinding (FloatBits format z)|};
   {|argument_identity:=4;argument_type:=ScalarType Index;argument_binding:=ScalarBinding (Bits Index 0)|}].
Definition fma_environment format x y z := argument_environment (fma_arguments format x y z).
Definition fma_end := RegionEnd ReturnExit [].
Definition fma_store := RegionDo (StoreInstruction 0 5 [4%nat]) fma_end.
Definition fma_body format := RegionDo (FloatingInstruction 5 (FloatFMA format NearestEven) [1%nat;2%nat;3%nat]) fma_store.
Definition fma_state control memory := single_thread_state fma_settings a100_barrier_capabilities fma_context control memory.
Definition fma_initial format x y z := fma_state (initial_thread_control (fma_body format) (fma_environment format x y z)) (fma_memory format).
Definition fma_input_valid format x y z := floating_raw_valid format x /\ floating_raw_valid format y /\ floating_raw_valid format z.
Definition fma_reference format x y z := floating_compute_encode format
  (floating_compute_fused format (floating_compute_mode NearestEven) (floating_compute_decode format x) (floating_compute_decode format y) (floating_compute_decode format z)).
Definition fma_output format raw := floating_write_memory LittleEndian (fma_memory format) 0 (fma_allocation format) 0 format raw.
Definition fma_slots format := [{|output_format:=format;output_allocation:=0;output_offset:=0|}].
Lemma fma_reference_valid : forall format x y z,floating_raw_valid format (fma_reference format x y z).
Proof. intros;apply floating_compute_encode_valid. Qed.
Lemma fma_reference_compute : forall format x y z,fma_input_valid format x y z ->
  floating_compute_fma format NearestEven x y z=Some (fma_reference format x y z).
Proof.
  intros format x y z [Hx [Hy Hz]];apply floating_raw_validb_spec in Hx;apply floating_raw_validb_spec in Hy;apply floating_raw_validb_spec in Hz.
  unfold floating_compute_fma;rewrite Hx,Hy,Hz;reflexivity.
Qed.
Lemma fma_eval : forall format x y z,fma_input_valid format x y z ->
  eval_floating Index64 (FloatFMA format NearestEven)
    [FloatingBinding (FloatBits format x);FloatingBinding (FloatBits format y);FloatingBinding (FloatBits format z)]=
    Returned (FloatingBinding (FloatBits format (fma_reference format x y z))).
Proof. intros;apply eval_floating_fma_bits;[exact (proj1 H)|exact (proj1 (proj2 H))|exact (proj2 (proj2 H))|apply fma_reference_compute;exact H]. Qed.
Lemma fma_bound : check_bound_launch_context a100_launch_limits fma_shape fma_context=Returned tt.
Proof. vm_compute;reflexivity. Qed.
Lemma fma_execution_context : check_execution_context Index64 (PhysicalContext a100_launch_limits fma_context)=Returned tt.
Proof. vm_compute;reflexivity. Qed.
Lemma fma_store_value : forall format raw,floating_raw_valid format raw ->
  eval_runtime_memref_store Index64 a100_byte_memory_config (physical_access_context fma_context) (fma_memory format)
    (FloatingMemrefBinding format (fma_view format)) [Bits Index 0] (FloatingBinding (FloatBits format raw))=Returned (fma_output format raw).
Proof.
  intros format raw Hv;rewrite runtime_floating_store_compatibility;[|reflexivity|exact Hv].
  assert (Et:typed_storage_validb {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|}=true).
  { apply typed_storage_validb_spec;unfold typed_storage_valid;cbn;rewrite typed_floating_capacity;exact Hv. }
  assert (Er:value_wfb Index64 (storage_container {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|})=true).
  { apply value_wfb_spec;apply storage_container_valid;unfold typed_storage_valid;cbn;rewrite typed_floating_capacity;exact Hv. }
  destruct format;unfold eval_typed_memref_store;rewrite Et;
    cbn -[value_wfb fma_output];unfold eval_memref_store;cbn -[value_wfb fma_output];rewrite Er;reflexivity.
Qed.
Definition fma_updated env format raw := replace_runtime_result env 5 (FloatingBinding (FloatBits format raw)).
Lemma fma_compute_step : forall format x y z memory,fma_input_valid format x y z ->
  step_thread Index64 a100_byte_memory_config (PhysicalContext a100_launch_limits fma_context)
    (initial_thread_control (fma_body format) (fma_environment format x y z)) memory=
    Returned (ThreadRunning ReturnExit [] fma_store (fma_updated (fma_environment format x y z) format (fma_reference format x y z)) FinishThread,memory).
Proof.
  intros;unfold step_thread;rewrite fma_execution_context;cbn -[eval_instruction_in_context eval_floating].
  unfold eval_instruction_in_context;rewrite fma_execution_context;cbn -[eval_floating].
  rewrite fma_eval by exact H;reflexivity.
Qed.
Lemma fma_store_step : forall format raw env,
  env 0%nat=Some (FloatingMemrefBinding format (fma_view format)) -> env 4%nat=Some (ScalarBinding (Bits Index 0)) ->
  env 5%nat=Some (FloatingBinding (FloatBits format raw)) -> floating_raw_valid format raw ->
  step_thread Index64 a100_byte_memory_config (PhysicalContext a100_launch_limits fma_context)
    (ThreadRunning ReturnExit [] fma_store env FinishThread) (fma_memory format)=
    Returned (ThreadRunning ReturnExit [] fma_end env FinishThread,fma_output format raw).
Proof.
  intros format raw env E0 E4 E5 Hv;unfold step_thread;rewrite fma_execution_context;cbn -[eval_instruction_in_context fma_memory].
  unfold eval_instruction_in_context;rewrite fma_execution_context;cbn -[eval_runtime_memref_store fma_memory].
  unfold lookup_runtime_view,lookup_binding;rewrite E0,E4,E5;cbn -[eval_runtime_memref_store fma_memory]. rewrite (fma_store_value format raw Hv);reflexivity.
Qed.
Lemma fma_return_step : forall env memory,
  step_thread Index64 a100_byte_memory_config (PhysicalContext a100_launch_limits fma_context)
    (ThreadRunning ReturnExit [] fma_end env FinishThread) memory=Returned (ThreadFinished,memory).
Proof. intros;unfold step_thread;rewrite fma_execution_context;reflexivity. Qed.
Lemma fma_collective_step : forall control memory after next_memory,
  step_thread Index64 a100_byte_memory_config (PhysicalContext a100_launch_limits fma_context) control memory=Returned (after,next_memory) ->
  collective_action (AdvanceThread 0) (fma_state control memory)=Returned (fma_state after next_memory).
Proof.
  intros control memory after next_memory E;unfold collective_action,advance_collective,fma_state,single_thread_state;cbn [collective_threads].
  unfold step_collective_thread;cbn -[check_bound_launch_context step_thread].
  rewrite fma_bound;cbn -[step_thread].
  destruct control as [expected types region env k|];[destruct region as [kind ids|instruction following];[|destruct instruction]|];
    try (rewrite E;reflexivity).
  exfalso;unfold step_thread,eval_instruction_in_context in E;rewrite fma_execution_context in E;cbn [bind_execution] in E;discriminate.
Qed.
Lemma fma_traced_step : forall control memory after next_memory,
  step_thread Index64 a100_byte_memory_config (PhysicalContext a100_launch_limits fma_context) control memory=Returned (after,next_memory) ->
  exists events,traced_action (AdvanceThread 0) (fma_state control memory)=Returned (fma_state after next_memory,events).
Proof.
  intros;pose proof (fma_collective_step _ _ _ _ H) as E;destruct (action_events_exist _ _ _ E) as [events Ee].
  exists events;unfold traced_action;rewrite E;cbn [bind_execution];rewrite Ee;reflexivity.
Qed.
Lemma fma_traced_compute : forall format x y z,fma_input_valid format x y z ->
  traced_action (AdvanceThread 0) (fma_initial format x y z)=Returned
    (fma_state (ThreadRunning ReturnExit [] fma_store
      (fma_updated (fma_environment format x y z) format (fma_reference format x y z)) FinishThread) (fma_memory format),[]).
Proof.
  intros format x y z Hv;pose proof (fma_collective_step _ _ _ _ (fma_compute_step format x y z (fma_memory format) Hv)) as E.
  unfold fma_initial,traced_action;rewrite E;reflexivity.
Qed.
Theorem fma_reference_execution : forall format x y z,fma_input_valid format x y z ->
  exists events,run_trace [AdvanceThread 0;AdvanceThread 0;AdvanceThread 0] (fma_initial format x y z)=
    Returned (fma_state ThreadFinished (fma_output format (fma_reference format x y z)),events).
Proof.
  intros format x y z Hi.
  destruct (fma_traced_step _ _ _ _ (fma_store_step format (fma_reference format x y z)
    (fma_updated (fma_environment format x y z) format (fma_reference format x y z)) eq_refl eq_refl eq_refl
    (fma_reference_valid format x y z))) as [stored Es].
  destruct (fma_traced_step _ _ _ _ (fma_return_step (fma_updated (fma_environment format x y z) format (fma_reference format x y z))
    (fma_output format (fma_reference format x y z)))) as [returned Er].
  exists (stored++returned);cbn [run_trace];rewrite fma_traced_compute by exact Hi;cbn [bind_execution];rewrite Es;cbn [bind_execution];rewrite Er;cbn [bind_execution];rewrite app_nil_r;reflexivity.
Qed.
Lemma fma_environment_lookup : forall format x y z id,fma_environment format x y z id=match id with
  | 0%nat=>Some (FloatingMemrefBinding format (fma_view format))
  | 1%nat=>Some (FloatingBinding (FloatBits format x)) | 2%nat=>Some (FloatingBinding (FloatBits format y))
  | 3%nat=>Some (FloatingBinding (FloatBits format z)) | 4%nat=>Some (ScalarBinding (Bits Index 0)) | _=>None end.
Proof. intros format x y z [|[|[|[|[|id]]]]];reflexivity. Qed.
Lemma fma_thread_terminates : forall format x y z,fma_input_valid format x y z ->
  exists memory,thread_execution Index64 a100_byte_memory_config (PhysicalContext a100_launch_limits fma_context)
    (initial_thread_control (fma_body format) (fma_environment format x y z)) (fma_memory format) ThreadFinished memory.
Proof.
  intros format x y z Hi;exists (fma_output format (fma_reference format x y z)).
  eapply thread_execution_step;[apply fma_compute_step;exact Hi|].
  eapply thread_execution_step;[apply fma_store_step with (raw:=fma_reference format x y z);try reflexivity;apply fma_reference_valid|].
  eapply thread_execution_step;[apply fma_return_step|constructor].
Qed.
Lemma fma_control_views : forall format x y z,
  control_views descriptor_injective (initial_thread_control (fma_body format) (fma_environment format x y z)).
Proof.
  intros;split;[reflexivity|];split;[|exact I].
  intros id binding E;rewrite fma_environment_lookup in E;destruct id as [|[|[|[|[|id]]]]];try discriminate;
    inversion E;subst binding;try exact I;apply identity_descriptor_injective;split;reflexivity.
Qed.
Lemma fma_initial_valid : forall format x y z,collective_valid (fma_initial format x y z).
Proof.
  intros format x y z.
  change ((launch_limits_well_formed a100_launch_limits /\ launch_valid a100_launch_limits fma_shape /\
    pool_bound fma_settings [{|thread_context:=fma_context;thread_state:=initial_thread_control (fma_body format) (fma_environment format x y z)|}] /\
    NoDup [physical_access_context fma_context]) /\
    full_blocksb fma_shape [physical_access_context fma_context]=true /\ barrier_capabilities_check a100_barrier_capabilities=true).
  split.
  - split;[apply a100_launch_limits_well_formed|].
    split;[apply launch_validb_spec;vm_compute;reflexivity|].
    split.
    + constructor;[split;[reflexivity|exact (proj2 (check_bound_launch_context_sound _ _ _ fma_bound))]|constructor].
    + constructor;[cbn;tauto|constructor].
  - split;vm_compute;reflexivity.
Qed.
Definition fma_source_certificate format x y z (Hi:fma_input_valid format x y z)
  : phase_source_certificate (fma_initial format x y z) :=
  single_thread_phase_certificate fma_settings a100_barrier_capabilities fma_context
    (fma_body format) (fma_environment format x y z) (fma_memory format) fma_bound
    (fma_initial_valid format x y z) (fma_control_views format x y z) (fma_thread_terminates format x y z Hi).
