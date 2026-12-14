(** * th_dup_ready: read-readiness of the phase-A duplicate source views in every thread (#1639 step 4;
    STATUS "th_dup_ready"), route (c). Dense flat FP32 binding, offset 0, admission, found/live/global, readable
    (contract part 1) and the alignment config are discharged; base alignment, the index-half extent bound and the
    slice bound are the named hypothesis [dup_static] (not given by the current checks; see STATUS). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext CompactParticipants
  ThreadStep Interleaving Barrier Invocation StaticScratch StaticAttributions AttributedInvocation LaunchCoverage FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch OwnedScratchConstruction.
From Kcert.Analyses.coalesce Require Import CoalescedPoolCorrespondence CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan WordMemory ViewAccess.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupKeepForm.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedContract.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Contract Extent Total Candidate RunSpec PassCheck Pool Thread Dense
  DenseTop Fresh Staged PrefixRun PlanKernel PlanSrc PrefixAgree StageWorkgroup PlanStatic PlanHyps SourceFrames
  Inject PhaseRun StoreEvents PlanSrcIter PlanInv Plan PlanReady PlanThread0 PlanStart PlanThread12 PlanThread12Src PlanSegLen PlanIterB2 PlanThreadB PlanAssemble StagePlan PlanScope
  PlanIterA2 PlanThreadA PlanFreshEnv PrefixX PlanStartX PlanThread12X PlanAssembleX PlanStep2X PlanThreadBX PlanHyps2 PlanOpen StageEnv PlanThreadA2 PlanSrcG4 Extent Layout.
From Kcert.Analyses.phases Require Import SegmentRun ScalarSteps PhaseViews PlanBuild WordCells.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import TypedStorage.
From Kcert.Forms.row_scan_stage Require Import StagedViews.
From Kcert.Spec.machine Require Import AddressBinding ThreadStep AccessEvents PhaseAdmission.
Import ListNotations.
Open Scope Z_scope.


Section DupReady.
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


(** Route (c): the facts the checks do not give for a phase-A duplicate's source view, as one named hypothesis
    (base alignment, the index-half extent bound, every block's slice inside the extent). *)
Hypothesis dup_static : forall e E dv a, In e (gpp_dupsA gplan) -> gp_param_flat params (ge_view e) = Some E ->
  E0 (ge_view e) = Some (FloatingMemrefBinding Binary32 dv) -> listed_memory caller (view_allocation dv) = Some a ->
  allocation_base a mod 4 = 0 /\ 4 * E < 2^63 /\ forall b, 0 <= b < grid -> gp_base_of gplan b e + ge_sz e <= E.

Lemma gp_flat32_binding : forall ty b E, gp_flat_typeb ty = true -> runtime_binding_check Index64 ty b = true ->
  gp_flat_type ty = Some E -> exists dv, b = FloatingMemrefBinding Binary32 dv /\ flat_view dv E.
Proof.
  intros ty b E Flat Check FT.
  destruct ty as [t|c|f|f c]; cbn [gp_flat_typeb gp_flat_type] in Flat, FT; try discriminate.
  destruct f; try discriminate.
  destruct b as [|d'|fv|f' d']; cbn [runtime_binding_check] in Check; try discriminate.
  pose proof Check as Check'; apply runtime_floating_memref_binding_spec in Check' as [-> [_ Cast]].
  exists d'; split; [reflexivity|exact (gp_flat_cast _ _ _ _ _ Cast FT)].
Qed.

Theorem gp_th_dup_ready : forall index thread e, nth_error threads index = Some thread -> In e (gpp_dupsA gplan) ->
  exists dv E a, E0 (ge_view e) = Some (FloatingMemrefBinding Binary32 dv) /\
    gp_dense_ready Index64 cfg (own thread) ReadAccess memory dv E a /\
    gp_base_of gplan (thread_block thread) e + ge_sz e <= E.
Proof.
  intros index thread e Found Ie.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Cov]]]]]]]]]].
  destruct (proj1 (Forall_forall _ _) Cov e Ie) as [_ [_ [pre [x [idx [rest [Body _]]]]]]].
  assert (Iv : In (ge_view e) (gp_body_views gplan)).
  { unfold gp_body_views; rewrite !in_app_iff; right; left.
    rewrite Body, gp_store_views_prepend, in_app_iff; right; left; reflexivity. }
  destruct (gpf_views _ _ _ _ _ _ facts _ Iv) as [E Flat].
  pose proof Flat as Flat'; unfold gp_param_flat in Flat'.
  destruct (gp_position params (ge_view e)) as [p|] eqn:Pos; [|discriminate].
  destruct (nth_error params p) as [[id ty]|] eqn:Np; [|discriminate].
  assert (Nt : nth_error (map snd params) p = Some ty) by (rewrite nth_error_map, Np; reflexivity).
  destruct (nth_error values p) as [value|] eqn:Value.
  2: { exfalso; apply nth_error_None in Value; pose proof (Forall2_length valid) as L.
       assert (p < length (map snd params))%nat by (apply nth_error_Some; rewrite Nt; discriminate).
       lia. }
  pose proof (forall2_nth _ _ _ _ _ _ _ _ valid Nt Value) as Chk.
  destruct (gp_flat32_binding ty value E (flat (id, ty) (nth_error_In _ _ Np)) Chk Flat') as [dv [-> Fv]].
  assert (Bv : E0 (ge_view e) = Some (FloatingMemrefBinding Binary32 dv))
    by (rewrite (gp_argument_lookup _ _ _ _ _ attached Pos); exact Value).
  pose proof (gp_arg_in_values params values arguments _ _ attached Bv) as Ib.
  pose proof contract as Ct; destruct Ct as [_ [_ [_ [Callers _]]]]; rewrite Forall_forall in Callers.
  destruct (Callers _ Ib) as [_ [Adm [a [Fa Live]]]].
  destruct (gp_contract_check_sound _ _ _ _ _ _ _ _ contract (gpf_contract _ _ _ _ _ _ facts)) as [Rd _].
  destruct (Rd e Ie) as [p' [view [a' [Pos' [View [Fa' Read]]]]]].
  rewrite Pos in Pos'; injection Pos' as <-.
  unfold argument_view in View; rewrite Value in View; injection View as <-.
  rewrite Fa in Fa'; injection Fa' as <-.
  destruct (dup_static e E dv a Ie Flat Bv Fa) as [Base [Ext Slice]].
  pose proof (gp_caller_kept settings caller instances declarations capabilities body params values initial initialized _ _ Fa) as Fk.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ initialized) as [Globals _].
  pose proof (checked_caller_global _ _ _ Globals Fa) as Gl.
  destruct (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found) as [_ [Rb _]].
  exists dv, E, a; split; [exact Bv|split; [|exact (Slice _ Rb)]].
  apply gp_flat_dense_ready; constructor.
  - exact Fv.
  - unfold admit_descriptor in Adm |- *; rewrite Fa in Adm; rewrite Fk; exact Adm.
  - exact Fk.
  - exact Live.
  - rewrite Gl; exact I.
  - exact Read.
  - exact alignment.
  - exact Base.
  - change (scalar_half Index64 Index) with (2^63); exact Ext.
Qed.
End DupReady.
