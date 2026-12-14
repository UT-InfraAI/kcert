(** * Explicit owned realization for static workgroup scratch.
    This package uses the existing attributed invocation interfaces. It does not
    change checked source stages, launch_adapter, caller contracts, or catalogs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier Trace
  LaunchCoverage Invocation StaticScratch StaticAttributions AttributedInvocation NormalizedInvocation CompactParticipants.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction base.LaunchInitialization base.CompleteLaunchInitialization.
Import ListNotations.
Open Scope Z_scope.

Record owned_scratch_realization settings declarations caller := {
  realized_owned_instances:list attribution_instance;
  realized_owned_generated:realized_owned_instances=
    owned_workgroup_instances(settings_memory settings)(settings_shape settings)declarations caller;
  realized_owned_extension:check_scratch_extension(settings_memory settings)caller
    (invocation_reservations realized_owned_instances)=true;
  realized_owned_coverage:check_attribution_coverage(launch_index_width(settings_limits settings))(settings_memory settings) declarations
    realized_owned_instances(owned_workgroup_owners(settings_shape settings))=true;
}.
Definition realize_owned_workgroup settings declarations(plan:owned_workgroup_plan settings declarations)caller
  (Finite:check_finite_memory(settings_memory settings)caller=true)(Global:caller_globalsb caller=true)
  :owned_scratch_realization settings declarations caller :=
  {|realized_owned_instances:=owned_workgroup_instances(settings_memory settings)(settings_shape settings)declarations caller;
    realized_owned_generated:=eq_refl;realized_owned_extension:=owned_workgroup_extension_checked _ _ plan _ Finite Global;
    realized_owned_coverage:=owned_workgroup_coverage_checked _ _ plan caller|}.
Definition initialize_owned_invocation settings declarations caller(realization:owned_scratch_realization settings declarations caller)
  capabilities body parameters values :=
  initialize_attributed_invocation settings capabilities body
    (materialize_participants(settings_shape settings)CompleteLaunchParticipants) parameters values caller declarations
    (realized_owned_instances _ _ _ realization).
Definition execute_owned_invocation settings declarations caller(realization:owned_scratch_realization settings declarations caller)
  capabilities body parameters values schedule :=
  execute_attributed_invocation settings capabilities body
    (materialize_participants(settings_shape settings)CompleteLaunchParticipants)parameters values caller declarations
    (realized_owned_instances _ _ _ realization)schedule.
Definition retire_owned_memory settings declarations caller(realization:owned_scratch_realization settings declarations caller)memory :=
  retire_scratch memory(invocation_reservations(realized_owned_instances _ _ _ realization)).
Definition owned_caller_projection caller memory :byte_memory :=fun id=>
  if existsb(fun entry=>Nat.eqb id(entry_identity entry))caller then memory id else None.

Theorem realized_owned_fresh : forall settings declarations caller(realization:owned_scratch_realization settings declarations caller)instance,
  In instance(realized_owned_instances _ _ _ realization) ->
  ~In(scratch_identity(instance_reservation instance))(map entry_identity caller).
Proof. intros;rewrite(realized_owned_generated _ _ _ realization)in H;eapply owned_workgroup_instances_fresh;exact H. Qed.
Theorem realized_owned_unique : forall settings declarations caller(realization:owned_scratch_realization settings declarations caller),
  NoDup(map(fun instance=>scratch_identity(instance_reservation instance))(realized_owned_instances _ _ _ realization)).
Proof. intros;rewrite(realized_owned_generated _ _ _ realization);apply owned_workgroup_instances_unique. Qed.
Theorem realized_owned_caller_lookup : forall settings declarations caller(realization:owned_scratch_realization settings declarations caller)entry,
  In entry caller ->listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization))(entry_identity entry)=Some(entry_allocation entry).
Proof. intros;eapply checked_caller_lookup_preserved;[exact(realized_owned_extension _ _ _ realization)|exact H]. Qed.
Theorem realized_owned_starts_uninitialized : forall settings declarations caller(realization:owned_scratch_realization settings declarations caller)instance offset,
  In instance(realized_owned_instances _ _ _ realization) ->
  exists allocation,listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization))
    (scratch_identity(instance_reservation instance))=Some allocation /\
    allocation_cells allocation offset=None /\ allocation_live allocation=true /\
    exists block,allocation_domain allocation=WorkgroupDomain block.
Proof.
  intros settings declarations caller realization instance offset Hin;exists(scratch_allocation(instance_reservation instance));split.
  - eapply checked_scratch_lookup;[exact(realized_owned_extension _ _ _ realization)|unfold invocation_reservations;apply in_map;exact Hin].
  - split;[reflexivity|];split;[reflexivity|].
    rewrite(realized_owned_generated _ _ _ realization)in Hin;
    destruct(owned_workgroup_instances_domain _ _ _ _ _ Hin)as [block E];exists block;exact E.
Qed.
Theorem realized_owned_retirement_frames_caller : forall settings declarations caller(realization:owned_scratch_realization settings declarations caller)memory entry,
  In entry caller ->retire_owned_memory _ _ _ realization memory(entry_identity entry)=memory(entry_identity entry).
Proof. intros;unfold retire_owned_memory;eapply scratch_retirement_frames_caller;[exact(realized_owned_extension _ _ _ realization)|exact H]. Qed.
Theorem realized_owned_projection_retirement : forall settings declarations caller(realization:owned_scratch_realization settings declarations caller)memory id,
  owned_caller_projection caller(retire_owned_memory _ _ _ realization memory)id=owned_caller_projection caller memory id.
Proof.
  intros;unfold owned_caller_projection.
  destruct(existsb(fun entry=>Nat.eqb id(entry_identity entry))caller)eqn:E;[|reflexivity].
  apply existsb_exists in E as [entry [Hin Eq]];apply Nat.eqb_eq in Eq;subst id;apply realized_owned_retirement_frames_caller;exact Hin.
Qed.

Lemma owned_bind_attributions_complete : forall declarations instances owner env,
  NoDup(map attribution_identity declarations) ->
  (forall declaration,In declaration declarations ->exists instance,
    lookup_instance instances(attribution_key declaration owner)=Some instance) ->
  (forall declaration,In declaration declarations ->env(attribution_identity declaration)=None) ->
  exists next,bind_attributions env declarations instances owner=Returned next.
Proof.
  intros declarations;induction declarations as [|head rest IH];intros instances owner env Unique Available Fresh.
  - exists env;reflexivity.
  - inversion Unique as [|id ids Hnot Htail];subst.
    destruct(Available head (or_introl eq_refl))as [instance Lookup].
    set(middle:=fun other=>if Nat.eqb other(attribution_identity head)
      then Some(attribution_binding head(instance_reservation instance))else env other).
    assert(Bind:bind_fresh env(attribution_identity head)(attribution_binding head(instance_reservation instance))=Returned middle).
    { unfold bind_fresh;rewrite(Fresh head (or_introl eq_refl));reflexivity. }
    destruct(IH instances owner middle Htail)as [next Complete].
    + intros decl Hin;apply Available;now right.
    + intros decl Hin;unfold middle;destruct(Nat.eqb(attribution_identity decl)(attribution_identity head))eqn:E.
      * apply Nat.eqb_eq in E;exfalso;apply Hnot;rewrite <-E;apply in_map;exact Hin.
      * apply Fresh;now right.
    + exists next;cbn [bind_attributions];rewrite Lookup,Bind;cbn [bind_execution];exact Complete.
Qed.
Lemma owned_attributed_participants_complete : forall iw cfg contexts arguments declarations instances,
  check_attribution_coverage iw cfg declarations instances(map physical_access_context contexts)=true ->
  (forall declaration,In declaration declarations ->argument_environment arguments(attribution_identity declaration)=None) ->
  exists participants,attributed_participants contexts arguments declarations instances=Returned participants.
Proof.
  intros iw cfg contexts arguments declarations instances Checked Fresh;
  apply check_attribution_coverage_spec in Checked;destruct Checked as [[Unique _] [Coverage _]].
  induction contexts as [|context rest IH];[exists [];reflexivity|].
  destruct(owned_bind_attributions_complete declarations instances(physical_access_context context)
    (argument_environment arguments)Unique)as [env Bound].
  - intros declaration Hin;apply Coverage;[now left|exact Hin].
  - exact Fresh.
  - destruct IH as [tail Complete].
    + intros owner declaration Hinowner Hindecl;apply Coverage;[now right|exact Hindecl].
    + exists({|participant_context:=context;participant_environment:=env|}::tail).
      cbn [attributed_participants];rewrite Bound;cbn [bind_execution];rewrite Complete;reflexivity.
Qed.

Lemma owned_check_participant_pool : forall settings body participants,
  Forall(fun participant=>check_bound_launch_context(settings_limits settings)(settings_shape settings)
    (participant_context participant)=Returned tt)participants ->
  check_pool settings(map(fun participant=>start_thread
    {|seed_context:=participant_context participant;seed_body:=body;seed_environment:=participant_environment participant|})participants)=Returned tt.
Proof.
  intros settings body participants H;induction H;[reflexivity|].
  cbn [map check_pool start_thread thread_context seed_context];rewrite H;cbn [bind_execution];exact IHForall.
Qed.
Theorem owned_full_launch_initialized : forall settings capabilities body contexts
  (checked:checked_launch_initialization settings capabilities body contexts) participants memory,
  map participant_context participants=contexts ->exists initial,
  initialize_full_launch settings capabilities body participants memory=Returned initial.
Proof.
  intros settings capabilities body contexts checked participants memory Contexts.
  assert(Bound:Forall(fun participant=>check_bound_launch_context(settings_limits settings)(settings_shape settings)
    (participant_context participant)=Returned tt)participants).
  { pose proof(checked_contexts_bound _ _ (initialization_contexts_checked _ _ _ _ checked))as H;
    rewrite <-Contexts in H;rewrite Forall_forall in H|-*;intros participant Hin;apply H;apply in_map;exact Hin. }
  pose proof(owned_check_participant_pool _ body _ Bound)as Pool.
  assert(Owners:pool_owners(map(fun p=>start_thread
    {|seed_context:=participant_context p;seed_body:=body;seed_environment:=participant_environment p|})participants)=
    map physical_access_context contexts).
  { unfold pool_owners;rewrite map_map,<-Contexts,map_map;reflexivity. }
  unfold initialize_full_launch,initialize_barriers;rewrite(initialization_body_checked _ _ _ _ checked).
  unfold initialize_interleaving;rewrite(initialization_shape_checked _ _ _ _ checked);cbn [bind_execution];rewrite map_map.
  rewrite Pool,Owners;cbn [bind_execution];rewrite(initialization_owners_distinct _ _ _ _ checked);cbn [bind_execution machine_threads].
  rewrite Owners,(initialization_blocks_checked _ _ _ _ checked);cbn [bind_execution collective_settings collective_threads].
  unfold collective_owners,pool_owners;rewrite !map_map.
  assert(E:map(fun p=>physical_access_context(thread_context(collective_thread(start_collective(start_thread
    {|seed_context:=participant_context p;seed_body:=body;seed_environment:=participant_environment p|})))))participants=
    map physical_access_context contexts).
  { rewrite <-Contexts,map_map;reflexivity. }
  rewrite E,(initialization_grid_checked _ _ _ _ checked);eexists;reflexivity.
Qed.
Theorem initialize_owned_invocation_complete : forall settings declarations caller
  (plan:owned_workgroup_plan settings declarations)(realization:owned_scratch_realization settings declarations caller)
  capabilities body parameters values arguments,
  barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body=true ->
  check_finite_memory(settings_memory settings)caller=true ->caller_globalsb caller=true ->
  attach_arguments parameters values=Returned arguments ->
  check_arguments(launch_index_width(settings_limits settings))(settings_memory settings)(listed_memory caller)arguments=true ->
  (forall declaration,In declaration declarations ->argument_environment arguments(attribution_identity declaration)=None) ->
  exists initial,initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial.
Proof.
  intros settings declarations caller plan realization capabilities body parameters values arguments Body Finite Global Attached Arguments Fresh.
  pose (checked:=complete_launch_initialization settings capabilities body(owned_plan_launch _ _ plan)Body).
  destruct(owned_attributed_participants_complete _ _ _ arguments _ _ (realized_owned_coverage _ _ _ realization)Fresh)
    as [participants Participants].
  destruct(owned_full_launch_initialized _ _ _ _ checked participants
    (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))
    (attributed_participants_contexts _ _ _ _ _ Participants))as [initial Initialized].
  exists initial;unfold initialize_owned_invocation,initialize_attributed_invocation.
  assert(Coverage:check_attribution_coverage(launch_index_width(settings_limits settings))(settings_memory settings)declarations
    (realized_owned_instances _ _ _ realization)(invocation_owners(materialize_participants(settings_shape settings)CompleteLaunchParticipants))=true).
  { exact(realized_owned_coverage _ _ _ realization). }
  rewrite Global,Finite,(realized_owned_extension _ _ _ realization),Coverage;
  cbn [andb];rewrite Attached;cbn [bind_execution];rewrite Arguments,Participants;cbn [bind_execution];exact Initialized.
Qed.
Theorem initialize_owned_invocation_memory : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial,
  initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->
  launch_pool_complete initial /\collective_memory initial=
    listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)).
Proof.
  intros settings declarations caller realization capabilities body parameters values initial H;
  destruct(attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ H)as [Complete [_ [Memory _]]];auto.
Qed.
Theorem initialize_owned_invocation_uninitialized : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial instance offset,
  initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->
  In instance(realized_owned_instances _ _ _ realization) ->exists allocation,
  collective_memory initial(scratch_identity(instance_reservation instance))=Some allocation /\allocation_cells allocation offset=None.
Proof.
  intros settings declarations caller realization capabilities body parameters values initial instance offset Initialized Hin;
  destruct(initialize_owned_invocation_memory _ _ _ _ _ _ _ _ _ Initialized)as [_ Memory];rewrite Memory.
  destruct(realized_owned_starts_uninitialized _ _ _ realization _ offset Hin)as [allocation [Lookup [Cells _]]];eauto.
Qed.
Theorem execute_owned_invocation_retirement : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values schedule next events instance,
  execute_owned_invocation _ _ _ realization capabilities body parameters values schedule=Returned(next,events) ->
  In instance(realized_owned_instances _ _ _ realization) ->exists allocation,
  collective_memory next(scratch_identity(instance_reservation instance))=Some(retire_allocation allocation) /\
  allocation_live allocation=true /\allocation_domain allocation=scratch_domain(scratch_owner_id(instance_reservation instance)).
Proof.
  intros;destruct(checked_attributed_invocation_retirement _ _ _ _ _ _ _ _ _ _ _ _ (instance_reservation instance) H)
    as [allocation [Lookup [Live [Domain Rest]]]];
    [unfold invocation_reservations;apply in_map;exact H0|exists allocation;auto].
Qed.
Theorem execute_owned_invocation_caller_frame : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values schedule next events entry,
  execute_owned_invocation _ _ _ realization capabilities body parameters values schedule=Returned(next,events) ->In entry caller ->
  exists initial finished,initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial /\
    execute_trace schedule initial=Returned(finished,events) /\
    collective_memory next(entry_identity entry)=collective_memory finished(entry_identity entry).
Proof. intros;eapply checked_attributed_invocation_caller_frame;eassumption. Qed.
Theorem realized_owned_empty : forall settings caller(realization:owned_scratch_realization settings [] caller),
  realized_owned_instances _ _ _ realization=[].
Proof. intros;rewrite(realized_owned_generated _ _ _ realization);apply owned_workgroup_empty. Qed.
Theorem initialize_owned_empty_specialization : forall settings caller(realization:owned_scratch_realization settings [] caller)
  capabilities body parameters values,
  initialize_owned_invocation _ _ _ realization capabilities body parameters values=
    initialize_attributed_invocation settings capabilities body
      (materialize_participants(settings_shape settings)CompleteLaunchParticipants)parameters values caller [] [].
Proof. intros;unfold initialize_owned_invocation;rewrite(realized_owned_empty _ _ realization);reflexivity. Qed.
Theorem execute_owned_empty_specialization : forall settings caller(realization:owned_scratch_realization settings [] caller)
  capabilities body parameters values schedule,
  execute_owned_invocation _ _ _ realization capabilities body parameters values schedule=
    execute_attributed_invocation settings capabilities body
      (materialize_participants(settings_shape settings)CompleteLaunchParticipants)parameters values caller [] []schedule.
Proof. intros;unfold execute_owned_invocation;rewrite(realized_owned_empty _ _ realization);reflexivity. Qed.

(** The optional candidate package retains the actual normalized module and
    selected kernel. Declarations are read from that decoded kernel. Native
    resource receipts and target-program checks remain the existing boundary. *)
Definition owned_parameter_freshb (parameters:list parameter) declarations :=forallb(fun declaration=>
  negb(existsb(fun parameter=>Nat.eqb(attribution_identity declaration)(fst parameter))parameters))declarations.
Lemma owned_parameters_fresh : forall parameters declarations values arguments,
  owned_parameter_freshb parameters declarations=true ->attach_arguments parameters values=Returned arguments ->
  forall declaration,In declaration declarations ->argument_environment arguments(attribution_identity declaration)=None.
Proof.
  intros parameters declarations values arguments Fresh Attached declaration Hin.
  destruct(attach_arguments_exact _ _ _ Attached)as [Signature _].
  apply lookup_argument_absent.
  assert(Ids:argument_ids arguments=map fst parameters).
  { rewrite <-Signature;unfold argument_ids,argument_signature;rewrite map_map;reflexivity. }
  rewrite Ids;unfold owned_parameter_freshb in Fresh;rewrite forallb_forall in Fresh;
  specialize(Fresh declaration Hin);apply Bool.negb_true_iff in Fresh.
  intro Membership;apply in_map_iff in Membership as [parameter [E Hinparam]].
  assert(Found:existsb(fun parameter=>Nat.eqb(attribution_identity declaration)(fst parameter))parameters=true).
  { apply existsb_exists;exists parameter;split;[exact Hinparam|apply Nat.eqb_eq;symmetry;exact E]. }
  congruence.
Qed.
Record owned_candidate_plan settings source selector := {
  owned_candidate_module:decoded_module;
  owned_candidate_kernel:decoded_function;
  owned_candidate_decode:decode_normalized_module(launch_index_width(settings_limits settings))source=Some owned_candidate_module;
  owned_candidate_selected:select_decoded_kernel owned_candidate_module selector=Some owned_candidate_kernel;
  owned_candidate_launch:function_launch_check owned_candidate_kernel(settings_shape settings)=true;
  owned_candidate_parameters:owned_parameter_freshb(decoded_function_parameters owned_candidate_kernel)
    (decoded_function_attributions owned_candidate_kernel)=true;
  owned_candidate_scratch:owned_workgroup_plan settings(decoded_function_attributions owned_candidate_kernel);
}.
Definition certify_owned_candidate_plan settings source selector :option(owned_candidate_plan settings source selector).
Proof.
  destruct(decode_normalized_module(launch_index_width(settings_limits settings))source)as [module|]eqn:Decoded;[|exact None].
  destruct(select_decoded_kernel module selector)as [kernel|]eqn:Selected;[|exact None].
  destruct(function_launch_check kernel(settings_shape settings))eqn:Launch;[|exact None].
  destruct(owned_parameter_freshb(decoded_function_parameters kernel)(decoded_function_attributions kernel))eqn:Fresh;[|exact None].
  destruct(certify_owned_workgroup_plan settings(decoded_function_attributions kernel))as [plan|];[|exact None].
  exact(Some {|owned_candidate_module:=module;owned_candidate_kernel:=kernel;owned_candidate_decode:=Decoded;
    owned_candidate_selected:=Selected;owned_candidate_launch:=Launch;owned_candidate_parameters:=Fresh;owned_candidate_scratch:=plan|}).
Defined.
Theorem owned_candidate_plan_origin : forall settings source selector(plan:owned_candidate_plan settings source selector),
  selected_kernel_corresponds(launch_index_width(settings_limits settings))source
    (owned_candidate_module _ _ _ plan)selector(owned_candidate_kernel _ _ _ plan) /\
  function_launch_valid(owned_candidate_kernel _ _ _ plan)(settings_shape settings).
Proof.
  intros;split;[eapply select_decoded_kernel_sound;[eapply decode_normalized_module_sound;exact(owned_candidate_decode _ _ _ plan)|
    exact(owned_candidate_selected _ _ _ plan)]|apply function_launch_check_spec;exact(owned_candidate_launch _ _ _ plan)].
Qed.
Definition realize_owned_candidate settings source selector(plan:owned_candidate_plan settings source selector)caller
  (Finite:check_finite_memory(settings_memory settings)caller=true)(Global:caller_globalsb caller=true) :=
  realize_owned_workgroup settings(decoded_function_attributions(owned_candidate_kernel _ _ _ plan))
    (owned_candidate_scratch _ _ _ plan)caller Finite Global.
Definition initialize_owned_candidate settings source selector(plan:owned_candidate_plan settings source selector)caller
  (Finite:check_finite_memory(settings_memory settings)caller=true)(Global:caller_globalsb caller=true)capabilities values :=
  initialize_owned_invocation settings(decoded_function_attributions(owned_candidate_kernel _ _ _ plan))caller
    (realize_owned_candidate _ _ _ plan caller Finite Global)capabilities
    (decoded_body(decoded_function_region(owned_candidate_kernel _ _ _ plan)))
    (decoded_function_parameters(owned_candidate_kernel _ _ _ plan))values.
Theorem initialize_owned_candidate_complete : forall settings source selector(plan:owned_candidate_plan settings source selector)caller
  (Finite:check_finite_memory(settings_memory settings)caller=true)(Global:caller_globalsb caller=true)capabilities values arguments,
  barrier_capabilities_check capabilities &&
    region_barriers_check(decoded_body(decoded_function_region(owned_candidate_kernel _ _ _ plan))) &&
    unique_barrier_sitesb(decoded_body(decoded_function_region(owned_candidate_kernel _ _ _ plan)))=true ->
  attach_arguments(decoded_function_parameters(owned_candidate_kernel _ _ _ plan))values=Returned arguments ->
  check_arguments(launch_index_width(settings_limits settings))(settings_memory settings)(listed_memory caller)arguments=true ->
  exists initial,initialize_owned_candidate _ _ _ plan caller Finite Global capabilities values=Returned initial.
Proof.
  intros settings source selector plan caller Finite Global capabilities values arguments Body Attached Checked;
  unfold initialize_owned_candidate;eapply (initialize_owned_invocation_complete settings
    (decoded_function_attributions(owned_candidate_kernel _ _ _ plan))caller(owned_candidate_scratch _ _ _ plan));
  [exact Body|exact Finite|exact Global|exact Attached|exact Checked|].
  eapply owned_parameters_fresh;[exact(owned_candidate_parameters _ _ _ plan)|exact Attached].
Qed.
Theorem initialize_owned_invocation_caller_projection : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial id,
  initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->
  owned_caller_projection caller(collective_memory initial)id=owned_caller_projection caller(listed_memory caller)id.
Proof.
  intros settings declarations caller realization capabilities body parameters values initial id Initialized;
  destruct(initialize_owned_invocation_memory _ _ _ _ _ _ _ _ _ Initialized)as [_ Memory].
  destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as [_ [Finite _]].
  destruct(check_finite_memory_sound _ _ Finite)as [Unique _].
  unfold owned_caller_projection;destruct(existsb(fun entry=>Nat.eqb id(entry_identity entry))caller)eqn:E;[|reflexivity].
  apply existsb_exists in E as [entry [Hin Eq]];apply Nat.eqb_eq in Eq;subst id;rewrite Memory;
  rewrite(realized_owned_caller_lookup _ _ _ realization _ Hin);symmetry;apply lookup_allocation_member;assumption.
Qed.
