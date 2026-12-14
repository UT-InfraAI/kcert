(** * The [loop.map_group_pipeline] kernel's initial threads (#1639 step 3b, the initial thread environment).
    Each thread starts the candidate body with the caller's arguments and its workgroup's staging copies
    ([gp_declarations]: one dense FP32 word array of [SZ_e] words per staged view). The caller's
    allocations stay in the invocation memory; each copy is a live, word-aligned scratch allocation of the
    thread's workgroup domain, readable and writable through its descriptor ([gp_thread_workgroup]). The
    generic part of [row_scan_stage]'s StagedCandidate, for any list of entries. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingBits StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext CompactParticipants
  ThreadStep Interleaving Barrier Invocation StaticScratch StaticAttributions AttributedInvocation LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan ViewAccess WordMemory.
From Kcert.Spec.machine Require Import MemoryTotality.
From Kcert.Analyses Require Import coalesce.CoalescedPoolStepFacts admission.MappedCollectiveAdmission.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch correspondence.OwnedScratchConstruction
  publication.OwnedPublishedWordArray.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedCandidate.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Pool.
Import ListNotations.
Open Scope Z_scope.

Section Thread.
Variable settings:interleaving_settings.
Local Notation limits:=(settings_limits settings).
Local Notation cfg:=(settings_memory settings).
Hypothesis width:launch_index_width limits=Index64.
Hypothesis alignment:config_alignment cfg Store32=4.
Variables (grid T:Z).
Hypothesis grid_positive:0<grid.
Hypothesis width_positive:0<T.
Hypothesis shape_is:settings_shape settings=gp_launch grid T.
Variable gplan:group_pipeline_plan.
Local Notation entries:=(gpp_entriesB gplan).
Hypothesis wviews_distinct:NoDup (map ge_wview entries).
Hypothesis sizes:forall e,In e entries -> 4*ge_sz e<2^63.
Variables (caller:list allocation_entry) (instances:list attribution_instance).
Variable declarations:list static_attribution.
Hypothesis declarations_is:declarations=gp_declarations gplan.
Variable realization:owned_scratch_realization settings declarations caller.
Variable wplan:owned_workgroup_plan settings declarations.
Hypothesis instances_is:instances=realized_owned_instances _ _ _ realization.
Variables (capabilities:barrier_capabilities) (body:structured_region) (params:list (nat*runtime_type))
  (values:list runtime_binding) (initial:barrier_state).
Hypothesis initialized:initialize_attributed_invocation settings capabilities body
  (materialize_participants (settings_shape settings) CompleteLaunchParticipants) params values caller
  declarations instances=Returned initial.

Local Notation memory:=(collective_memory initial).
Local Notation threads:=(collective_threads initial).
Local Notation owner thread:=(physical_access_context (thread_context (collective_thread thread))).

Lemma gp_initial_origin : check_scratch_extension cfg caller (invocation_reservations instances)=true /\
  memory=listed_memory (invocation_entries caller instances) /\ collective_settings initial=settings /\ launch_pool_complete initial.
Proof.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ initialized) as [_ [_ [Extension _]]].
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ initialized) as [Complete [Settings [Memory _]]].
  split;[exact Extension|split;[exact Memory|split;[exact Settings|exact Complete]]].
Qed.

Lemma gp_caller_kept : forall id allocation,listed_memory caller id=Some allocation -> memory id=Some allocation.
Proof.
  intros id allocation Found;destruct gp_initial_origin as [Extension [Memory _]].
  destruct (listed_member caller id allocation Found) as [entry [Inside [<- <-]]].
  rewrite Memory;unfold invocation_entries;exact (checked_caller_lookup_preserved _ _ _ _ Extension Inside).
Qed.

Lemma gp_pool_order : coalesced_pool_order (gp_launch grid T) threads.
Proof.
  pose proof (coalesced_attributed_pool_order _ _ _ _ _ _ _ _ _ initialized) as Order;rewrite shape_is in Order;exact Order.
Qed.

Lemma gp_thread_owner_member : forall thread,In thread threads ->
  In (owner thread) (owned_workgroup_owners (settings_shape settings)).
Proof.
  intros thread Inside;unfold owned_workgroup_owners;rewrite shape_is,<-gp_pool_order,map_map.
  apply in_map_iff;exists thread;split;[reflexivity|exact Inside].
Qed.

Lemma gp_thread_checked : forall thread,In thread threads ->
  check_execution_context Index64 (plan_context settings thread)=Returned tt /\
  check_bound_launch_context limits (settings_shape settings) (thread_context (collective_thread thread))=Returned tt.
Proof.
  intros thread Inside;destruct gp_initial_origin as [_ [_ [Settings [[Valid _] _]]]].
  destruct Valid as [_ [_ [Bound _]]];cbn [project_collective machine_settings machine_threads] in Bound.
  rewrite Settings in Bound;unfold pool_bound in Bound;pose proof (proj1 (Forall_forall _ _) Bound) as Bound2;clear Bound.
  destruct (Bound2 (collective_thread thread) ltac:(apply in_map;exact Inside)) as [Shape Valid'].
  pose proof (coalesced_valid_bound_context _ _ _ Shape Valid') as Checked.
  split;[|exact Checked].
  unfold plan_context;rewrite <-width;exact (bound_context_execution _ _ _ Checked).
Qed.

Lemma gp_thread_owner_block : forall index thread,nth_error threads index=Some thread ->
  context_block (owner thread)=Z.to_N (thread_block thread).
Proof.
  intros index thread Found;destruct (gp_pool_ranges grid T grid_positive width_positive threads gp_pool_order index thread Found)
    as [_ [_ Id]].
  exact Id.
Qed.

(** Every workgroup owner finds each declared copy, a ready word array in its own workgroup domain. *)
Theorem gp_owner_declared : forall own decl extent,In own (owned_workgroup_owners (settings_shape settings)) -> In decl declarations ->
  attribution_kind_id decl=WorkgroupAttribution -> attribution_element decl=Store32 -> attribution_offset decl=0 ->
  attribution_extents decl=[extent] -> attribution_strides decl=[1] ->
  exists instance,lookup_instance instances (attribution_key decl own)=Some instance /\
    memory (scratch_identity (instance_reservation instance))=Some (scratch_allocation (instance_reservation instance)) /\
    scratch_domain (scratch_owner_id (instance_reservation instance))=WorkgroupDomain (context_block own) /\
    dense_owned_word_access Index64 cfg own memory (attribution_descriptor decl (instance_reservation instance)) extent.
Proof.
  intros own decl extent Owner Decl Kind Element Offset Extents Strides.
  destruct gp_initial_origin as [Extension [Memory _]].
  destruct (owned_dense_word_access_derived settings declarations caller wplan realization own decl extent memory
    Owner Decl Kind Element Offset Extents Strides alignment
    ltac:(rewrite Memory,<-instances_is;apply memory_initialized_extension_refl)) as [instance [Lookup Dense]].
  rewrite <-instances_is in Lookup;rewrite width in Dense.
  destruct (owned_workgroup_declared_layout _ _ wplan caller own decl Owner Decl) as [other [Other [_ Domain]]].
  rewrite <-(realized_owned_generated _ _ _ realization),<-instances_is,Lookup in Other;injection Other as <-.
  exists instance;split;[exact Lookup|split;[|split;[rewrite Domain;unfold attribution_domain;rewrite Kind;reflexivity|exact Dense]]].
  rewrite Memory;apply (checked_scratch_lookup _ _ _ _ Extension).
  unfold invocation_reservations;apply in_map;exact (proj1 (lookup_instance_in _ _ _ Lookup)).
Qed.

Lemma gp_dense_view_at : forall own view extent allocation mode,
  dense_owned_word_access Index64 cfg own memory view extent -> memory (view_allocation view)=Some allocation ->
  4*extent<2^63 -> view_at Index64 cfg own mode memory view extent (allocation_domain allocation) (allocation_base allocation).
Proof.
  intros own view extent allocation mode [Admit Element Offset Extents Strides [actual [Found [Live [Read [Write [Visible Base]]]]]] Align]
    Allocation Extent.
  rewrite Found in Allocation;injection Allocation as <-.
  exists actual;split;[|split;reflexivity].
  split;try assumption.
  - repeat split;assumption.
  - destruct mode;assumption.
Qed.

(** The copy of one staged view in a thread's workgroup. *)
Definition gp_copy_facts thread (e:gr_entry) (env:runtime_environment) (instance:attribution_instance) : Prop :=
  lookup_instance instances (attribution_key (gp_declaration e) (owner thread))=Some instance /\
  env (ge_wview e)=Some (FloatingMemrefBinding Binary32 (attribution_descriptor (gp_declaration e) (instance_reservation instance))) /\
  memory (scratch_identity (instance_reservation instance))=Some (scratch_allocation (instance_reservation instance)) /\
  scratch_domain (scratch_owner_id (instance_reservation instance))=WorkgroupDomain (Z.to_N (thread_block thread)) /\
  view_allocation (attribution_descriptor (gp_declaration e) (instance_reservation instance))=
    scratch_identity (instance_reservation instance) /\
  (forall mode,view_at Index64 cfg (owner thread) mode memory
     (attribution_descriptor (gp_declaration e) (instance_reservation instance)) (ge_sz e)
     (WorkgroupDomain (Z.to_N (thread_block thread))) (allocation_base (scratch_allocation (instance_reservation instance)))).

(** ** The initial environment of a thread. *)
Theorem gp_thread_entry : forall index thread,nth_error threads index=Some thread ->
  exists arguments env,attach_arguments params values=Returned arguments /\
    thread_state (collective_thread thread)=initial_thread_control body env /\
    collective_wait thread=None /\ collective_generation thread=0%N /\
    (forall id,~In id (map ge_wview entries) -> env id=argument_environment arguments id) /\
    (forall e,In e entries -> exists instance,gp_copy_facts thread e env instance).
Proof.
  intros index thread Found;pose proof (nth_error_In _ _ Found) as Inside.
  destruct (coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ thread initialized Inside)
    as [arguments [Attached [Bound [State [Wait Generation]]]]].
  exists arguments,(coalesced_entry_environment thread).
  split;[exact Attached|split;[exact State|split;[exact Wait|split;[exact Generation|split]]]].
  - intros id Out;apply (bind_attributions_frame _ _ _ _ _ _ Bound).
    rewrite declarations_is;unfold gp_declarations;rewrite map_map;exact Out.
  - intros e Ie.
    assert (Decl:In (gp_declaration e) declarations) by (rewrite declarations_is;apply in_map;exact Ie).
    destruct (gp_owner_declared _ (gp_declaration e) (ge_sz e) (gp_thread_owner_member thread Inside) Decl
      eq_refl eq_refl eq_refl eq_refl eq_refl) as [instance [Lookup [Scratch [Domain Dense]]]].
    rewrite (gp_thread_owner_block index thread Found) in Domain.
    assert (Ids:NoDup (map attribution_identity declarations))
      by (rewrite declarations_is;unfold gp_declarations;rewrite map_map;exact wviews_distinct).
    destruct (bind_attributions_exact _ _ _ _ _ Ids Bound (gp_declaration e) Decl) as [instance' [Lookup' Binding]].
    rewrite Lookup in Lookup';injection Lookup' as <-.
    exists instance;split;[exact Lookup|split].
    + change (ge_wview e) with (attribution_identity (gp_declaration e));rewrite Binding;f_equal;apply floating_attribution_binding;reflexivity.
    + split;[exact Scratch|split;[exact Domain|]].
      assert (Alloc:view_allocation (attribution_descriptor (gp_declaration e) (instance_reservation instance))=
        scratch_identity (instance_reservation instance)) by apply attribution_keeps_reservation_identity.
      split;[exact Alloc|].
      intros mode;rewrite <-Domain.
      change (scratch_domain (scratch_owner_id (instance_reservation instance))) with
        (allocation_domain (scratch_allocation (instance_reservation instance))).
      apply gp_dense_view_at;[exact Dense|rewrite Alloc;exact Scratch|exact (sizes e Ie)].
Qed.
End Thread.
