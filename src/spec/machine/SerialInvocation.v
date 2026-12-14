(** * Portable one-block, one-thread initialization.
    Launch and capability checks remain target premises. The caller contract
    does not contain an execution-success assertion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier LaunchCoverage
  ThreadStep SingleThread KernelArguments Invocation FiniteMemory StaticScratch StaticAttributions AttributedInvocation.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition serial_launch_shape : launch_shape :=
  {|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=1;dim_y:=1;dim_z:=1|}|}.
Definition serial_launch_context : launch_context :=
  {|context_launch:=serial_launch_shape;context_block_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|};
    context_thread_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|}|}.
Definition serial_settings limits cfg : interleaving_settings :=
  {|settings_limits:=limits;settings_shape:=serial_launch_shape;settings_memory:=cfg|}.

Lemma serial_context_checked : forall limits,
  check_launch limits serial_launch_shape=Returned tt ->
  check_bound_launch_context limits serial_launch_shape serial_launch_context=Returned tt.
Proof.
  intros limits Hlaunch;unfold check_bound_launch_context,check_launch_context.
  cbn [serial_launch_context context_launch context_block_coordinates context_thread_coordinates].
  rewrite (proj2 (launch_shape_eqb_spec _ _) eq_refl),Hlaunch;reflexivity.
Qed.
Lemma serial_execution_context_checked : forall limits,
  check_launch limits serial_launch_shape=Returned tt ->
  check_execution_context (launch_index_width limits) (PhysicalContext limits serial_launch_context)=Returned tt.
Proof.
  intros limits Hlaunch;unfold check_execution_context;rewrite (proj2 (index_width_eqb_spec _ _) eq_refl).
  unfold check_launch_context;cbn [serial_launch_context context_launch context_block_coordinates context_thread_coordinates].
  rewrite Hlaunch;reflexivity.
Qed.

Theorem serial_full_launch_initialized : forall limits cfg capabilities body env memory,
  check_launch limits serial_launch_shape=Returned tt ->
  barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body=true ->
  initialize_full_launch (serial_settings limits cfg) capabilities body
    [{|participant_context:=serial_launch_context;participant_environment:=env|}] memory=
    Returned (single_thread_state (serial_settings limits cfg) capabilities serial_launch_context
      (initial_thread_control body env) memory).
Proof.
  intros limits cfg capabilities body env memory Hlaunch Hbarriers.
  pose proof (serial_context_checked limits Hlaunch) as Hcontext.
  assert (Hpool:check_pool (serial_settings limits cfg)
    [start_thread {|seed_context:=serial_launch_context;seed_body:=body;seed_environment:=env|}]=Returned tt).
  { change (bind_execution (check_bound_launch_context limits serial_launch_shape serial_launch_context)
      (fun _=>Returned tt)=Returned tt);rewrite Hcontext;reflexivity. }
  assert (Einitialize:initialize_interleaving (serial_settings limits cfg)
    [{|seed_context:=serial_launch_context;seed_body:=body;seed_environment:=env|}] memory=
    Returned {|machine_settings:=serial_settings limits cfg;
      machine_threads:=[start_thread {|seed_context:=serial_launch_context;seed_body:=body;seed_environment:=env|}];
      machine_memory:=memory|}).
  { unfold initialize_interleaving;change (bind_execution (check_launch limits serial_launch_shape)
      (fun _=>bind_execution (check_pool (serial_settings limits cfg)
        [start_thread {|seed_context:=serial_launch_context;seed_body:=body;seed_environment:=env|}])
        (fun _=>Returned {|machine_settings:=serial_settings limits cfg;
          machine_threads:=[start_thread {|seed_context:=serial_launch_context;seed_body:=body;seed_environment:=env|}];
          machine_memory:=memory|}))=
      Returned {|machine_settings:=serial_settings limits cfg;
        machine_threads:=[start_thread {|seed_context:=serial_launch_context;seed_body:=body;seed_environment:=env|}];
        machine_memory:=memory|}).
    rewrite Hlaunch;cbn [bind_execution];rewrite Hpool;reflexivity. }
  unfold initialize_full_launch,initialize_barriers;rewrite Hbarriers.
  change (bind_execution (bind_execution (initialize_interleaving (serial_settings limits cfg)
    [{|seed_context:=serial_launch_context;seed_body:=body;seed_environment:=env|}] memory)
    (fun initial=>if full_blocksb serial_launch_shape (pool_owners (machine_threads initial)) then
      Returned {|collective_settings:=serial_settings limits cfg;collective_capabilities:=capabilities;
        collective_threads:=map start_collective (machine_threads initial);collective_memory:=memory;collective_publications:=[]|}
      else Unsupported "incomplete block participants"))
    (fun state=>if full_gridb (settings_shape (collective_settings state)) (collective_owners (collective_threads state))
      then Returned state else Unsupported "incomplete launched grid")=
    Returned (single_thread_state (serial_settings limits cfg) capabilities serial_launch_context
      (initial_thread_control body env) memory)).
  rewrite Einitialize;reflexivity.
Qed.

Theorem serial_attributed_invocation_initialized : forall limits cfg capabilities body parameters values entries arguments,
  check_launch limits serial_launch_shape=Returned tt ->
  barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body=true ->
  caller_globalsb entries=true -> check_finite_memory cfg entries=true ->
  attach_arguments parameters values=Returned arguments ->
  check_arguments (launch_index_width limits) cfg (listed_memory entries) arguments=true ->
  initialize_attributed_invocation (serial_settings limits cfg) capabilities body [serial_launch_context]
    parameters values entries [] []=
    Returned (single_thread_state (serial_settings limits cfg) capabilities serial_launch_context
      (initial_thread_control body (argument_environment arguments)) (listed_memory entries)).
Proof.
  intros limits cfg capabilities body parameters values entries arguments Hlaunch Hbarriers Hglobals Hmemory Earguments Harguments.
  unfold initialize_attributed_invocation;cbn [serial_settings settings_limits settings_memory].
  rewrite Hglobals,Hmemory.
  unfold check_scratch_extension,invocation_reservations,extended_entries;cbn [map];rewrite app_nil_r,Hmemory.
  assert (Hattributions:check_attribution_coverage (launch_index_width limits) cfg [] []
    (invocation_owners [serial_launch_context])=true) by reflexivity.
  rewrite Hattributions;cbn [andb];rewrite Earguments;cbn [bind_execution];rewrite Harguments.
  cbn [bind_execution attributed_participants bind_attributions].
  unfold invocation_entries,invocation_reservations,extended_entries;cbn [map];rewrite app_nil_r.
  apply serial_full_launch_initialized;assumption.
Qed.
