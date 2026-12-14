(** * The kernel's workgroup copies and caller arguments, per prepared invocation (#1639 part B, step 3b plumbing).
    - [gp_kwgalloc initial b w]: the allocation of [w]'s binding in the initial environment of the first thread of
      block [b] (0 when there is none). Every thread of block [b] binds [w] to that same allocation
      ([gp_kwgalloc_thread], the identity PlanThread0 assumes: [view_allocation dW = wgalloc (thread_block thread) w]).
    - [gp_wg_domain_case]: StageFinal's [wg_domain] for [gp_kwgalloc]: for every block [b < grid] and every
      workgroup copy [w], [gp_kwgalloc initial b w] is a non-global allocation of the prepared memory (the block's
      scratch reservation: Thread.gp_copy_facts and StaticScratch.scratch_is_live_owned_memory).
    - [gp_arguments_valid_case]: Dense.v's [runtime_arguments_valid Index64 (map snd params) values] for every case
      (the caller's input contract). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR NormalizedStructured
  NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext CompactParticipants
  ThreadStep Interleaving Barrier Invocation StaticScratch StaticAttributions AttributedInvocation LaunchCoverage
  NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract SourceAdmission.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch OwnedScratchConstruction.
From Kcert.Analyses.coalesce Require Import CoalescedPoolCorrespondence CoalescedPoolInitialization.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Contract Extent PassCheck Candidate RunSpec Pool PlanKernel Thread StageChain Stage
  StageEnv.
Import ListNotations.
Open Scope Z_scope.

(** ** The concrete workgroup-copy allocation. *)
Definition gp_thread_env (thread:barrier_thread) : option runtime_environment :=
  match thread_state (collective_thread thread) with ThreadRunning _ _ _ env _ => Some env | ThreadFinished => None end.

Definition gp_kwgalloc (initial:barrier_state) (b:Z) (w:nat) : nat :=
  match find (fun thread => Z.eqb (thread_block thread) b) (collective_threads initial) with
  | Some thread => match gp_thread_env thread with
    | Some env => match env w with
      | Some binding => match runtime_view_layout binding with Some d => view_allocation d | None => 0%nat end
      | None => 0%nat end
    | None => 0%nat end
  | None => 0%nat end.

(** ** The concrete global footprint maps: [w]'s view in the first thread's initial environment, which is the
    caller's argument environment off the workgroup copies ([gp_first_env_frame]); these are StageEnv's
    [gp_galloc]/[gp_goff] of that environment. *)
Definition gp_first_env (initial:barrier_state) : option runtime_environment :=
  match collective_threads initial with thread :: _ => gp_thread_env thread | [] => None end.
Definition gp_env_layout (env:runtime_environment) (w:nat) : option memref_descriptor :=
  match env w with Some b => runtime_view_layout b | None => None end.
Definition gp_kgalloc (initial:barrier_state) (w:nat) : nat :=
  match gp_first_env initial with
  | Some env => match gp_env_layout env w with Some d => view_allocation d | None => 0%nat end
  | None => 0%nat end.
Definition gp_kgoff (initial:barrier_state) (w:nat) : Z :=
  match gp_first_env initial with
  | Some env => match gp_env_layout env w with Some d => view_offset d | None => 0 end
  | None => 0 end.

Lemma gp_find_block : forall (threads:list barrier_thread) thread b,In thread threads -> thread_block thread=b ->
  exists first,find (fun t => Z.eqb (thread_block t) b) threads=Some first /\ In first threads /\ thread_block first=b.
Proof.
  intros threads thread b Inside Block.
  destruct (find (fun t => Z.eqb (thread_block t) b) threads) as [first|] eqn:Found.
  - destruct (find_some _ _ Found) as [In Eq];apply Z.eqb_eq in Eq;exists first;auto.
  - exfalso;pose proof (find_none _ _ Found thread Inside) as N;cbn beta in N;rewrite Block,Z.eqb_refl in N;discriminate.
Qed.

(** ** Workgroup copies of an initialized invocation (Thread.v's section, for [gp_kwgalloc]). *)
Section Copies.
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

Local Notation entry_of index thread:=(gp_thread_entry settings width alignment grid T grid_positive width_positive shape_is gplan
  wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values
  initial initialized index thread).

(** Every thread of a block binds each copy to the allocation [gp_kwgalloc] reads off the block's first thread. *)
Theorem gp_kwgalloc_thread : forall index thread e,nth_error threads index=Some thread -> In e entries ->
  exists instance,lookup_instance instances (attribution_key (gp_declaration e) (owner thread))=Some instance /\
    gp_kwgalloc initial (thread_block thread) (ge_wview e)=scratch_identity (instance_reservation instance) /\
    memory (scratch_identity (instance_reservation instance))=Some (scratch_allocation (instance_reservation instance)).
Proof.
  intros index thread e Found Ie.
  destruct (gp_find_block threads thread (thread_block thread) (nth_error_In _ _ Found) eq_refl) as [first [Find [InF BF]]].
  destruct (In_nth_error _ _ InF) as [index0 Found0].
  destruct (entry_of index0 first Found0) as [arguments [env [_ [State [_ [_ [_ Copies]]]]]]].
  destruct (Copies e Ie) as [instance [Lookup [Bind [Scratch [_ [Alloc _]]]]]].
  exists instance;split;[|split;[|exact Scratch]].
  - rewrite <-Lookup;unfold attribution_key,attribution_domain;cbn [gp_declaration attribution_kind_id attribution_identity].
    rewrite (gp_thread_owner_block settings grid T grid_positive width_positive shape_is caller instances declarations
      capabilities body params values initial initialized index thread Found).
    rewrite (gp_thread_owner_block settings grid T grid_positive width_positive shape_is caller instances declarations
      capabilities body params values initial initialized index0 first Found0).
    rewrite BF;reflexivity.
  - unfold gp_kwgalloc;rewrite Find;unfold gp_thread_env;rewrite State;unfold initial_thread_control.
    rewrite Bind;cbn [runtime_view_layout];exact Alloc.
Qed.

(** The copies of every launched block are non-global allocations of the initial memory. *)
Theorem gp_kwgalloc_domain : forall b e,0<=b<grid -> In e entries ->
  exists a,memory (gp_kwgalloc initial b (ge_wview e))=Some a /\ allocation_domain a<>GlobalDomain.
Proof.
  intros b e Hb Ie.
  destruct (gp_pool_cover grid T grid_positive width_positive threads
    (gp_pool_order settings grid T shape_is caller instances declarations capabilities body params values initial initialized)
    b 0 Hb ltac:(lia)) as [index [thread [Found [TB _]]]].
  destruct (gp_kwgalloc_thread index thread e Found Ie) as [instance [_ [W Scratch]]].
  rewrite TB in W;rewrite W.
  exists (scratch_allocation (instance_reservation instance));split;[exact Scratch|].
  exact (proj2 (scratch_is_live_owned_memory _)).
Qed.
(** The first thread's environment is the caller's argument environment off the copies. *)
Theorem gp_first_env_frame : threads <> [] -> forall arguments,attach_arguments params values=Returned arguments ->
  exists env,gp_first_env initial=Some env /\
    forall w,~In w (map ge_wview entries) -> env w=argument_environment arguments w.
Proof.
  intros Nonempty arguments Attached;unfold gp_first_env.
  destruct threads as [|thread rest] eqn:Threads;[contradiction|].
  assert (Found:nth_error threads 0=Some thread) by (rewrite Threads;reflexivity).
  destruct (entry_of 0%nat thread Found) as [arguments' [env [Attached' [State [_ [_ [Frame _]]]]]]].
  rewrite Attached in Attached';injection Attached' as <-.
  exists env;split;[|exact Frame].
  unfold gp_thread_env;rewrite State;reflexivity.
Qed.

Theorem gp_kgalloc_frame : threads <> [] -> forall arguments,attach_arguments params values=Returned arguments ->
  forall w,~In w (map ge_wview entries) ->
  gp_kgalloc initial w=match gp_env_layout (argument_environment arguments) w with
    Some d => view_allocation d | None => 0%nat end /\
  gp_kgoff initial w=match gp_env_layout (argument_environment arguments) w with
    Some d => view_offset d | None => 0 end.
Proof.
  intros Nonempty arguments Attached w Out.
  destruct (gp_first_env_frame Nonempty arguments Attached) as [env [First Frame]].
  unfold gp_kgalloc,gp_kgoff,gp_env_layout;rewrite First,(Frame w Out);split;reflexivity.
Qed.
End Copies.

(** ** The stage instance: every case of a prepared invocation. *)
Lemma gp_entries_cons : forall iw params body zpos Rm padw plan,group_pipeline_check iw params body zpos Rm padw=Some plan ->
  exists e rest,gpp_entriesB plan=e :: rest.
Proof.
  intros iw params body zpos Rm padw plan Check;unfold group_pipeline_check in Check.
  destruct (group_pipeline_extract iw params body zpos Rm) as [p|] eqn:Ex;[|discriminate].
  destruct (group_pipeline_checkb iw Rm padw p);[injection Check as <-|discriminate].
  unfold group_pipeline_extract in Ex.
  repeat (match type of Ex with context[match ?x with _ => _ end] => destruct x end;try discriminate).
  injection Ex as <-;cbn [gpp_entriesB];eexists;eexists;reflexivity.
Qed.

Section Instance.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variables (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan).
Variable candidate:normalized_module.
Variable prepared:owned_source_preparation target candidate selector (gp_launch grid threads).
Local Notation stage:=(SerialSourceStage serial).
Local Notation kernel:=(source_stage_kernel _ _ _ _ stage).
Local Notation owned_kernel:=(owned_preparation_kernel _ _ _ _ prepared).
Local Notation params:=(decoded_function_parameters kernel).
Hypothesis source_check:group_pipeline_check Index64 params (decoded_body (decoded_function_region kernel)) zpos Rm padw=Some plan.
Hypothesis pass_check:gp_pass_checkb schema params plan Rm threads grid=true.
Hypothesis candidate_parameters:decoded_function_parameters owned_kernel=params.
Hypothesis candidate_attributions:decoded_function_attributions owned_kernel=gp_declarations plan.
Hypothesis index:source_contract_index target=Index64.
Hypothesis alignment:config_alignment (source_contract_memory target) Store32=4.
Local Notation case:=(gp_chain_case target source selector schema serial threads grid plan candidate prepared).

Lemma gp_wviews_entries : forall w,In w (gp_wviews plan) -> In w (map ge_wview (gpp_entriesB plan)).
Proof.
  intros w Iw.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [Dups _]]].
  destruct (gp_entries_cons _ _ _ _ _ _ _ source_check) as [e [rest Entries]].
  unfold gp_wviews,gp_ez in Iw;rewrite Dups,Entries in Iw;rewrite Entries;cbn [skipn] in Iw;exact Iw.
Qed.

Theorem gp_wg_domain_case : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  forall b w,(0 <= b < grid)%Z -> In w (gp_wviews plan) -> exists a,
    collective_memory (prepared_initial invocation) (gp_kwgalloc (prepared_initial invocation) b w)=Some a /\
    allocation_domain a <> GlobalDomain.
Proof.
  intros values entries arguments invocation zR final s mid [_ [_ [Prepared _]]] b w Hb Iw.
  pose proof (gp_pass_check_sound _ _ _ _ _ _ pass_check) as Facts.
  destruct (gpf_threads _ _ _ _ _ _ Facts) as [Th _].
  apply gp_wviews_entries,in_map_iff in Iw;destruct Iw as [e [<- Ie]].
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global Init]].
  unfold initialize_owned_candidate,initialize_owned_invocation in Init.
  exact (gp_kwgalloc_domain (baseline_settings target (gp_launch grid threads)) index alignment grid threads ltac:(lia) ltac:(lia)
    eq_refl plan (gpf_wviews _ _ _ _ _ _ Facts) (gpf_sizes _ _ _ _ _ _ Facts) _ _ _ candidate_attributions _
    (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) eq_refl _ _ _ _ _ Init b e Hb Ie).
Qed.

(** Dense.v's argument hypothesis for every case. *)
Theorem gp_arguments_valid_case : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid -> runtime_arguments_valid Index64 (map snd params) values.
Proof.
  intros values entries arguments invocation zR final s mid [Caller _].
  destruct Caller as [values' [entries' [Same [Contract _]]]];injection Same as <- <-.
  destruct Contract as [Args _];rewrite <-index;exact Args.
Qed.
(** [kgalloc]/[kgoff] for every case: the caller's argument views off the workgroup copies. *)
Theorem gp_kgalloc_case : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid -> (0 < grid)%Z ->
  forall w,~In w (map ge_wview (gpp_entriesB plan)) ->
  gp_kgalloc (prepared_initial invocation) w=match gp_env_layout (argument_environment arguments) w with
    Some d => view_allocation d | None => 0%nat end /\
  gp_kgoff (prepared_initial invocation) w=match gp_env_layout (argument_environment arguments) w with
    Some d => view_offset d | None => 0 end.
Proof.
  intros values entries arguments invocation zR final s mid [_ [Attached [Prepared _]]] G0 w Out.
  pose proof (gp_pass_check_sound _ _ _ _ _ _ pass_check) as Facts.
  destruct (gpf_threads _ _ _ _ _ _ Facts) as [Th _].
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global Init]].
  unfold initialize_owned_candidate,initialize_owned_invocation in Init.
  assert (Nonempty:collective_threads (prepared_initial invocation)<>[]).
    { destruct (gp_pool_cover grid threads G0 ltac:(lia) _ (coalesced_attributed_pool_order _ _ _ _ _ _ _ _ _ Init) 0 0
        ltac:(lia) ltac:(lia)) as [ix [thread [Found _]]].
      intros E;rewrite E in Found;destruct ix;discriminate. }
    refine (gp_kgalloc_frame (baseline_settings target (gp_launch grid threads)) index alignment grid threads G0 ltac:(lia)
      eq_refl plan (gpf_wviews _ _ _ _ _ _ Facts) (gpf_sizes _ _ _ _ _ _ Facts) _ _ _ candidate_attributions _
      (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) eq_refl _ _ _ _ _ Init Nonempty
      arguments _ w Out).
    cbn [input_values serial_input].
    change (owned_candidate_kernel _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) with owned_kernel.
    rewrite candidate_parameters;exact Attached.
Qed.
Lemma gp_nodup_app_disjoint : forall (l1 l2:list nat) x,NoDup (l1 ++ l2) -> In x l1 -> ~In x l2.
Proof.
  induction l1 as [|a l1 IH];intros l2 x Nd I;[destruct I|].
  inversion Nd as [|? ? Na Nd'];subst.
  destruct I as [<-|I];[|exact (IH l2 x Nd' I)].
  intros I2;apply Na,in_app_iff;right;exact I2.
Qed.

(** StageEnv's [gp_env_agrees] for the concrete maps, for every case with a launched block. *)
Theorem gp_env_agrees_case : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid -> (0 < grid)%Z ->
  gp_env_agrees arguments plan (gp_kgalloc (prepared_initial invocation)) (gp_kgoff (prepared_initial invocation)).
Proof.
  intros values entries arguments invocation zR final s mid Case G0 w I.
  pose proof (gp_pass_check_sound _ _ _ _ _ _ pass_check) as Facts.
  assert (Body:In w (gp_body_views plan)) by (eapply gp_written_body;eauto).
  destruct (gpf_views _ _ _ _ _ _ Facts w Body) as [E Flat].
  unfold gp_param_flat in Flat;destruct (gp_position params w) as [p|] eqn:Pos;[|discriminate].
  assert (Param:In w (map fst params)) by exact (nth_error_In _ _ (gp_position_sound _ _ _ Pos)).
  assert (Out:~In w (map ge_wview (gpp_entriesB plan))).
  { pose proof (gpf_ids _ _ _ _ _ _ Facts) as Ids;unfold gp_all_ids in Ids.
    intros Iw;apply (gp_nodup_app_disjoint _ _ w Ids Param),in_app_iff;left;exact Iw. }
  destruct (gp_kgalloc_case values entries arguments invocation zR final s mid Case G0 w Out) as [A O].
  rewrite A,O;split;reflexivity.
Qed.
End Instance.
