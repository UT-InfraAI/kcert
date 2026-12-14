(** * Phase A's [th_kernelA] for the kernel instantiation (#1639 step 3b; PlanOpen.gp_open_th_kernelA).
    PlanThreadA2.gp_th_kernelA in PlanHyps2's Section Threads2 context: the entry frame ([gp_frame0]), the
    concrete global maps agree with the arguments ([gp_agree_case]), each workgroup copy is bound at
    [gp_kwgalloc initial b] with offset 0 ([gp_th_wt_case]), a load-only parameter is read-only
    ([gp_param_readonly_case]). The three allocation facts are generic (phase B uses them too). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext CompactParticipants
  ThreadStep Interleaving Barrier Invocation StaticScratch StaticAttributions AttributedInvocation LaunchCoverage FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch OwnedScratchConstruction.
From Kcert.Analyses.coalesce Require Import CoalescedPoolCorrespondence CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan WordMemory ViewAccess.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupKeepForm.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedContract.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Contract Extent Total Candidate RunSpec PassCheck Pool Thread Dense
  DenseTop Fresh Staged PrefixRun PlanKernel PlanSrc PrefixAgree StageWorkgroup PlanStatic PlanHyps SourceFrames
  Inject PhaseRun StoreEvents PlanSrcIter PlanInv Plan PlanReady PlanThread0 PlanStart PlanThread12 PlanThread12Src PlanSegLen PlanIterB2 PlanThreadB PlanAssemble StagePlan PlanScope
  PlanIterA2 PlanThreadA PlanFreshEnv PrefixX PlanStartX PlanThread12X PlanAssembleX PlanStep2X PlanThreadBX PlanHyps2 PlanOpen StageEnv PlanThreadA2.
From Kcert.Analyses.phases Require Import SegmentRun ScalarSteps PhaseViews PlanBuild WordCells.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import TypedStorage.
From Kcert.Forms.row_scan_stage Require Import StagedViews.
From Kcert.Spec.machine Require Import AddressBinding ThreadStep AccessEvents PhaseAdmission.
Import ListNotations.
Open Scope Z_scope.


Section KernelACase.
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
Local Notation env0 thread:=(coalesced_entry_environment thread).
Local Notation own thread:=(execution_access_context (plan_context settings thread)).

Variable Rm:Z.
Hypothesis grid_is:grid=Rm * gpp_D gplan.
Hypothesis body_is:body=gp_expected gplan T Index64.
Hypothesis valid:runtime_arguments_valid Index64 (map snd params) values.
Hypothesis flat:forall p,In p params -> gp_flat_typeb (snd p)=true.
Hypothesis ids:NoDup (gp_all_ids params gplan).

Local Notation order:=(gp_pool_order settings grid T shape_is caller instances declarations capabilities body params values initial
  initialized).
Variables (ez:gr_entry) (erest:list gr_entry).
Hypothesis ez_head:entries=ez :: erest.

(** The caller: attached arguments, the input contract, the pass's checks and the row count. *)
Variable arguments:list kernel_argument.
Hypothesis attached:attach_arguments params values=Returned arguments.
Variable schema:input_contract_schema.
Hypothesis contract:input_contract_valid Index64 cfg (map snd params) schema values caller.
Variables (zpos:nat) (padw:Z) (sbody:structured_region).
Hypothesis source_check:group_pipeline_check Index64 params sbody zpos Rm padw=Some gplan.
Hypothesis facts:gp_pass_facts schema params gplan Rm T grid.
Variable rows:Z.
Hypothesis row_bound:argument_environment arguments (gkf_upper (gpp_F gplan))=Some (ScalarBinding (Bits Index rows)).

Local Notation entry_of index thread Found:=(gp_thread_entry settings width alignment grid T grid_positive width_positive shape_is gplan
  wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values
  initial initialized index thread Found).
Local Notation N:=(gpp_next gplan).
Local Notation galloc:=(gp_kgalloc initial).
Local Notation wgalloc:=(gp_kwgalloc initial).
Local Notation zalloc:=(gp_kgalloc initial (gpp_z gplan)).

Local Notation goff:=(gp_kgoff initial).
Local Notation E0:=(argument_environment arguments).
Local Notation readonly:=(gp_kreadonly gplan galloc wgalloc grid).
Local Notation PRE := (settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized).

(** StageEnv's [gp_env_agrees] for the concrete global maps (shared with phase B). *)
Theorem gp_agree_case : gp_env_agrees arguments gplan galloc goff.
Proof.
  intros w Iw.
  destruct (gp_written_bound settings grid T gplan caller params values Rm arguments attached schema contract zpos padw sbody
    source_check facts w Iw) as [bv [dv [Bv Lv]]].
  destruct (gp_kgalloc_param settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized ids arguments attached w bv dv Bv Lv) as [A O].
  unfold gp_galloc, gp_goff, gp_arg_layout; rewrite Bv, Lv; split; assumption.
Qed.

(** Each thread binds every workgroup copy at [gp_kwgalloc initial b], element offset 0 (shared with phase B). *)
Theorem gp_th_wt_case : forall index thread e, nth_error threads index = Some thread -> In e entries ->
  exists b dv, env0 thread (ge_wview e) = Some b /\ runtime_view_layout b = Some dv /\
    view_allocation dv = wgalloc (thread_block thread) (ge_wview e) /\ view_offset dv = (fun _:nat => 0) (ge_wview e).
Proof.
  intros index thread e Found Ie.
  destruct (gp_thread_entry settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized index thread Found) as [arguments' [env [_ [State [_ [_ [_ Copies]]]]]]].
  destruct (Copies e Ie) as [instance [Lookup [Bind [_ [_ [Alloc _]]]]]].
  destruct (gp_kwgalloc_thread settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized index thread e Found Ie) as [instance' [Lookup' [W _]]].
  rewrite Lookup in Lookup'; injection Lookup' as <-.
  assert (E : env0 thread = env) by (unfold coalesced_entry_environment; rewrite State; reflexivity).
  rewrite E; eexists; eexists; split; [exact Bind|split; [reflexivity|split]].
  - rewrite W; exact Alloc.
  - reflexivity.
Qed.

(** A load-only parameter (accessed, never written) is read-only for the concrete maps (shared with phase B). *)
Theorem gp_param_readonly_case : forall v b dv, In v (gp_accessed gplan) -> ~ In v (gp_written gplan) ->
  E0 v = Some b -> runtime_view_layout b = Some dv -> readonly (view_allocation dv).
Proof.
  intros v b dv Ia Nw Bv Lv.
  destruct (gp_kgalloc_param settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized ids arguments attached v b dv Bv Lv) as [Ga _].
  split.
  - intros w Iw E; rewrite <- Ga in E.
    apply (gp_kgalloc_sep settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract facts w v Iw Ia); [intro Q; subst; exact (Nw Iw)|].
    symmetry; exact E.
  - intros b' w Hb Iw E.
    exact (gp_arg_not_wg settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ez erest ez_head arguments attached schema contract zpos padw sbody source_check
      v b dv b' w Bv Lv Hb Iw (eq_sym E)).
Qed.

Lemma gp_lvA_readonly : forall v b dv, gp_lvA gplan v = true -> E0 v = Some b -> runtime_view_layout b = Some dv ->
  readonly (view_allocation dv).
Proof.
  intros v b dv L Bv Lv; unfold gp_lvA in L; apply andb_true_iff in L as [M N'].
  apply (gp_param_readonly_case v b dv); [|intro Iw|exact Bv|exact Lv].
  - unfold gp_accessed; apply gp_dedup_in; right; apply in_or_app; right; apply in_or_app; left; exact (gp_memb_in _ _ M).
  - apply negb_true_iff in N'; unfold memb in N'.
    assert (Ex : existsb (Nat.eqb v) (gpp_z gplan :: gpp_ts gplan ++ gpp_outs gplan) = true)
      by (apply existsb_exists; exists v; split; [right; exact Iw|apply Nat.eqb_refl]).
    unfold memb in N'; rewrite N' in Ex; discriminate.
Qed.

(** PlanOpen.gp_open_th_kernelA. *)
Theorem gp_open_th_kernelA_case : gp_open_th_kernelA initial gplan grid T rows params.
Proof.
  intros index thread envP Found Env.
  exact (gp_th_kernelA threads gplan T params rows galloc goff wgalloc (fun _ => 0) grid schema Rm sbody zpos padw values arguments
    source_check facts valid attached (gp_frame0 settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized arguments attached)
    (fun index thread Found => let R := gp_pool_ranges grid T grid_positive width_positive threads order index thread Found in
       conj (proj1 R) (proj1 (proj2 R)))
    gp_agree_case gp_th_wt_case gp_lvA_readonly index thread envP Found Env).
Qed.
End KernelACase.
