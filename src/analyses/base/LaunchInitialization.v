(** * Checked static readiness for a complete physical launch.
    These premises depend on the body and launch, not on sampled caller data. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier LaunchCoverage SingleThread
  FiniteMemory KernelArguments Invocation StaticScratch StaticAttributions AttributedInvocation.
Import ListNotations.
Open Scope string_scope.

Fixpoint check_launch_contexts settings contexts := match contexts with
  | []=>Returned tt
  | context::rest=>bind_execution
      (check_bound_launch_context (settings_limits settings) (settings_shape settings) context)
      (fun _=>check_launch_contexts settings rest)
  end.
Record checked_launch_initialization settings capabilities body contexts := {
  initialization_shape_checked:check_launch (settings_limits settings) (settings_shape settings)=Returned tt;
  initialization_body_checked:barrier_capabilities_check capabilities && region_barriers_check body &&
    unique_barrier_sitesb body=true;
  initialization_contexts_checked:check_launch_contexts settings contexts=Returned tt;
  initialization_owners_distinct:owners_distinctb (map physical_access_context contexts)=true;
  initialization_blocks_checked:full_blocksb (settings_shape settings) (map physical_access_context contexts)=true;
  initialization_grid_checked:full_gridb (settings_shape settings) (map physical_access_context contexts)=true;
}.
Definition check_launch_initialization settings capabilities body contexts
  : option (checked_launch_initialization settings capabilities body contexts).
Proof.
  destruct (check_launch (settings_limits settings) (settings_shape settings)) as [[]|r| |r|r] eqn:El;
    [|exact None|exact None|exact None|exact None].
  destruct (barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body) eqn:Eb;
    [|exact None].
  destruct (check_launch_contexts settings contexts) as [[]|r| |r|r] eqn:Ec;
    [|exact None|exact None|exact None|exact None].
  destruct (owners_distinctb (map physical_access_context contexts)) eqn:Eowners;[|exact None].
  destruct (full_blocksb (settings_shape settings) (map physical_access_context contexts)) eqn:Eblocks;[|exact None].
  destruct (full_gridb (settings_shape settings) (map physical_access_context contexts)) eqn:Egrid;[|exact None].
  exact (Some {|initialization_shape_checked:=El;initialization_body_checked:=Eb;
    initialization_contexts_checked:=Ec;initialization_owners_distinct:=Eowners;
    initialization_blocks_checked:=Eblocks;initialization_grid_checked:=Egrid|}).
Defined.

Definition initial_launch_threads contexts body env :=
  map (fun context=>single_thread context (initial_thread_control body env)) contexts.
Definition initial_launch_state settings capabilities contexts body env memory :=
  {|collective_settings:=settings;collective_capabilities:=capabilities;
    collective_threads:=initial_launch_threads contexts body env;collective_memory:=memory;collective_publications:=[]|}.

Lemma checked_context_pool : forall contexts settings body env,
  check_launch_contexts settings contexts=Returned tt ->
  check_pool settings (map (fun context=>start_thread
    {|seed_context:=context;seed_body:=body;seed_environment:=env|}) contexts)=Returned tt.
Proof.
  induction contexts as [|context rest IH];intros settings body env E;[reflexivity|].
  cbn [check_launch_contexts] in E.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r] eqn:Ec;cbn [bind_execution] in E;try discriminate.
  cbn [map check_pool start_thread thread_context seed_context];rewrite Ec;cbn [bind_execution];apply IH;exact E.
Qed.


Theorem checked_contexts_bound : forall settings contexts,
  check_launch_contexts settings contexts=Returned tt ->
  Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts.
Proof.
  intros settings contexts;induction contexts as [|context rest IH];intros E;[constructor|].
  cbn [check_launch_contexts] in E.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r] eqn:Ec;cbn [bind_execution] in E;try discriminate.
  constructor;[exact Ec|apply IH;exact E].
Qed.

Theorem checked_full_launch_initialized : forall settings capabilities body contexts
  (checked:checked_launch_initialization settings capabilities body contexts) env memory,
  initialize_full_launch settings capabilities body
    (map (fun context=>{|participant_context:=context;participant_environment:=env|}) contexts) memory=
  Returned (initial_launch_state settings capabilities contexts body env memory).
Proof.
  intros settings capabilities body contexts checked env memory.
  pose proof (checked_context_pool _ _ body env (initialization_contexts_checked _ _ _ _ checked)) as Epool.
  assert (Eowners:pool_owners (map (fun context=>start_thread
    {|seed_context:=context;seed_body:=body;seed_environment:=env|}) contexts)=map physical_access_context contexts).
  { unfold pool_owners;rewrite map_map;reflexivity. }
  assert (Einitialize:initialize_interleaving settings
    (map (fun context=>{|seed_context:=context;seed_body:=body;seed_environment:=env|}) contexts) memory=
    Returned {|machine_settings:=settings;machine_threads:=map (fun context=>start_thread
      {|seed_context:=context;seed_body:=body;seed_environment:=env|}) contexts;machine_memory:=memory|}).
  { unfold initialize_interleaving;rewrite (initialization_shape_checked _ _ _ _ checked);cbn [bind_execution].
    rewrite map_map;rewrite Epool,Eowners;cbn [bind_execution];rewrite (initialization_owners_distinct _ _ _ _ checked);reflexivity. }
  unfold initialize_full_launch,initialize_barriers.
  rewrite (initialization_body_checked _ _ _ _ checked),map_map.
  cbn [participant_context participant_environment];rewrite Einitialize;cbn [bind_execution].
  cbn [machine_threads];rewrite Eowners,map_map.
  change (bind_execution
    (if full_blocksb (settings_shape settings) (map physical_access_context contexts)
     then Returned (initial_launch_state settings capabilities contexts body env memory)
     else Unsupported "incomplete block participants")
    (fun state=>if full_gridb (settings_shape (collective_settings state)) (collective_owners (collective_threads state))
      then Returned state else Unsupported "incomplete launched grid")=
    Returned (initial_launch_state settings capabilities contexts body env memory)).
  rewrite (initialization_blocks_checked _ _ _ _ checked);cbn [bind_execution initial_launch_state collective_settings collective_threads].
  unfold collective_owners,pool_owners,initial_launch_threads;rewrite !map_map.
  change ((if full_gridb (settings_shape settings) (map physical_access_context contexts)
    then Returned (initial_launch_state settings capabilities contexts body env memory)
    else Unsupported "incomplete launched grid")=
    Returned (initial_launch_state settings capabilities contexts body env memory)).
  rewrite (initialization_grid_checked _ _ _ _ checked);reflexivity.
Qed.

Lemma empty_attributed_participants : forall contexts arguments,
  attributed_participants contexts arguments [] []=
  Returned (map (fun context=>{|participant_context:=context;participant_environment:=argument_environment arguments|}) contexts).
Proof.
  induction contexts as [|context rest IH];intros arguments;[reflexivity|].
  cbn [attributed_participants bind_attributions];rewrite IH;reflexivity.
Qed.

Theorem checked_attributed_launch_initialized : forall settings capabilities body contexts
  (checked:checked_launch_initialization settings capabilities body contexts) parameters values entries arguments,
  caller_globalsb entries=true -> check_finite_memory (settings_memory settings) entries=true ->
  attach_arguments parameters values=Returned arguments ->
  check_arguments (launch_index_width (settings_limits settings)) (settings_memory settings) (listed_memory entries) arguments=true ->
  initialize_attributed_invocation settings capabilities body contexts parameters values entries [] []=
  Returned (initial_launch_state settings capabilities contexts body (argument_environment arguments) (listed_memory entries)).
Proof.
  intros settings capabilities body contexts checked parameters values entries arguments Hglobals Hmemory Earguments Harguments.
  unfold initialize_attributed_invocation;rewrite Hglobals,Hmemory.
  unfold check_scratch_extension,invocation_reservations,extended_entries;cbn [map];rewrite app_nil_r,Hmemory.
  assert (Hattributions:check_attribution_coverage (launch_index_width (settings_limits settings)) (settings_memory settings)
    [] [] (invocation_owners contexts)=true).
  { apply check_attribution_coverage_spec;split.
    - unfold instances_valid;repeat split;constructor.
    - split;[intros owner attribution Howner Hattribution;contradiction|constructor]. }
  rewrite Hattributions;cbn [andb];rewrite Earguments;cbn [bind_execution];rewrite Harguments.
  rewrite empty_attributed_participants;cbn [bind_execution].
  unfold invocation_entries,invocation_reservations,extended_entries;cbn [map];rewrite app_nil_r.
  apply checked_full_launch_initialized;exact checked.
Qed.
