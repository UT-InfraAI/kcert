(** * The outcome of a grid stage and its refinement of a source stage (approved 2026-11-18)

    A kernel with a grid barrier has no outcome in the reference collective machine (which never steps a grid
    barrier). Its outcome is a device run of the launch the runtime builds under [grid_runtime_contract]; the
    device is a parameter, and [grid_stage_refines] quantifies over every device satisfying the premise
    of the target's architecture, [grid_premise] (a hypothesis of the statement, never an axiom). Nothing existing changes:
    [source_outcome] / [source_refines] keep their meaning for every existing stage. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Barrier GridBarrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Memref LaunchContext Interleaving Barrier FiniteMemory KernelArguments
  StaticAttributions StaticScratch Invocation AttributedInvocation NormalizedInvocation SourceInitialization GridRelease.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
Import ListNotations.
Open Scope string_scope.

(** The participants and launch memory of a grid invocation: exactly the steps of
    [prepare_source_invocation] up to [initialize_full_launch], which is replaced by the grid
    machine's own initialization (the collective machine never steps a grid barrier). *)
Definition prepare_grid_invocation target source selector input
  : execution_outcome (decoded_function * list kernel_participant * byte_memory) :=
  let iw:=launch_index_width (baseline_launch (selected_contract target)) in
  let settings:=baseline_settings target (input_shape input) in
  let cfg:=settings_memory settings in
  match decode_normalized_module iw source with Some module=>match select_decoded_kernel module selector with Some kernel=>
    if check_target_program target (decoded_body (decoded_function_region kernel)) (decoded_function_parameters kernel)
      (decoded_function_attributions kernel) && function_launch_check kernel (input_shape input) &&
      caller_globalsb (input_caller input) && check_finite_memory cfg (input_caller input) &&
      check_scratch_extension cfg (input_caller input) (invocation_reservations (input_instances input)) &&
      check_attribution_coverage iw cfg (decoded_function_attributions kernel) (input_instances input)
        (invocation_owners (input_contexts input)) then
      bind_execution (attach_arguments (decoded_function_parameters kernel) (input_values input)) (fun arguments=>
        if check_arguments iw cfg (listed_memory (input_caller input)) arguments then
          bind_execution (attributed_participants (input_contexts input) arguments
            (decoded_function_attributions kernel) (input_instances input)) (fun participants=>
          Returned (kernel,participants,listed_memory (invocation_entries (input_caller input) (input_instances input))))
        else Unsupported "kernel argument type, value, or identity")
    else Unsupported "grid program check"
  | None=>Unsupported "kernel selection" end | None=>Unsupported "module decoding" end.

(** The launch the runtime performs: the decoded body, the participants, and a launch-private
    counter at [counter] (its value at launch is part of the runtime contract, below). *)
Definition grid_source_launch target kernel participants input counter : grid_launch :=
  {|grid_launch_settings:=baseline_settings target (input_shape input);
    grid_launch_capabilities:=baseline_barriers (selected_contract target);
    grid_launch_body:=decoded_body (decoded_function_region kernel);
    grid_launch_participants:=participants;grid_counter_address:=counter;grid_counter_at_launch:=0|}.

(** The runtime's scratch (approved 2026-11-19): [instances] are the launch's workgroup reservations.
    [prepare_grid_invocation] checks them (fresh and disjoint from the caller: check_scratch_extension; one
    exact layout per declaration and block, owners present: check_attribution_coverage); [caller_result]
    never reads them. *)
Definition grid_launch_input plan input instances : normalized_invocation_input :=
  {|input_shape:=source_plan_shape plan;input_contexts:=source_plan_contexts plan;
    input_values:=input_values input;input_caller:=input_caller input;input_instances:=instances|}.

(** A grid outcome: one device run of the launch, from a launch the runtime built under its contract. *)
Definition grid_source_outcome target source selector plan
  (device:grid_launch->byte_memory->byte_memory->Prop) input memory : Prop :=
  exists instances kernel participants init counter final,
    prepare_grid_invocation target source selector (grid_launch_input plan input instances)=Returned (kernel,participants,init) /\
    let l:=grid_source_launch target kernel participants (grid_launch_input plan input instances) counter in
    grid_runtime_contract l init /\ device l init final /\
    byte_memory_equiv (caller_result input final) memory.

(** The grid-barrier premise of the target's architecture (approved 2026-11-23, D2 of #1062):
    h100@v0's at sm_90a, a100@v0's otherwise. Both are [grid_barrier_conformance]. *)
Definition grid_premise target device : Prop :=
  if String.eqb (selection_architecture (selected_identity target)) "sm_90a"
  then h100_grid_barrier_conformance device
  else a100_grid_barrier_conformance device.

(** The guarantee of a grid stage over a source stage [before] (any existing stage kind): every
    grid outcome on every device satisfying the target's P1 ([grid_premise]) is an outcome of
    [before]. P1 stays a hypothesis of the statement (never an axiom); the caller contract is [before]'s. *)
Definition grid_stage_refines target first second selector schema kernel first_plan second_plan : Prop :=
  forall device,grid_premise target device ->
  forall input memory,launch_caller_contract target kernel schema input ->
    grid_source_outcome target second selector second_plan device input memory ->
    source_outcome target first selector first_plan input memory.
