(** * srcB for the kernel instantiation (#1639 step 4, srcB part 7).
    [gp_open_srcB_case]: PlanOpen.gp_open_srcB in PlanKernelB's setting, on a fuel-bounded source chain
    ([gp_chain_le] from the caller memory [listed_memory caller] and [E0 := argument_environment arguments]).
    Each active thread of block [b] takes group [b]'s phase-B states (PlanSrcB6.gp_src_groupB_words) moved to the
    kernel context (PlanSrcB2.gp_sigB), and PlanSrcB5.gp_srcB_reduce leaves three memory facts, proved here:
    - [gr_entry_ok] of the entries: views bound in [E0] (z by PlanHyps2.gp_staged, kept intermediates by
      StageEnv.gp_alloc_holds), outside the output allocations (contract separation); the workgroup copies in [EB]
      (PlanThreadB2.gp_wt_EB), outside [E0]'s allocations (PlanHyps2.gp_arg_not_wg); the bases from [gp_prefix_env];
    - [rmem]: [mem_agree] by PlanSrcG2.gp_sig_mem_agree (load-only cells: PlanSrcFrame.gp_param_cells and
      PlanKernel.gp_kreadonly_unowned with the ready clause), [zslice] by PlanSrcG4.gp_zslice_dense (z: the staged
      clause of [gp_kready]; kept intermediates: its duplicate clause, readiness from [th_dup_ready]);
    - the output words: (i)/(ii) of gp_src_groupB_words, [M0] = kernel memory on caller allocations
      (Thread.gp_caller_kept) and the ready clause for cells no phase below 2 owns ([gp_out_unowned]).
    [th_dup_ready] (read readiness of the kept-intermediate source views) is the one section hypothesis beyond
    PlanKernelB's; STATUS "th_dup_ready". *)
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
  PlanIterA2 PlanThreadA PlanFreshEnv PrefixX PlanStartX PlanThread12X PlanAssembleX PlanStep2X PlanThreadBX PlanHyps2 PlanOpen StageEnv PlanThreadA2 PlanThreadB2 PlanKernelA.
From Kcert.Analyses.phases Require Import SegmentRun ScalarSteps PhaseViews PlanBuild WordCells.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import TypedStorage.
From Kcert.Spec.machine Require Import AddressBinding MemoryEquivalence.
From Kcert.Analyses.memory Require Import GlobalMemoryContext IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameGroupEffect.
From Kcert.Analyses.groupmap Require Import GroupContext.
From Kcert.Forms.loop_map_group_pipeline Require Import Frame StageChainLe PlanSrcB2 PlanSrcB3 PlanSrcB4 PlanSrcB5 PlanSrcB6
  PlanSrcG2 PlanSrcG4 PlanSrcFrame PlanKernelB.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_frame_cell : forall (Sa:nat -> Prop) m n id z, frame_agree Sa m n -> Sa id -> phase_cell n id z = phase_cell m id z.
Proof.
  intros Sa m n id z A S; pose proof (A id S) as Ag; unfold allocation_agree in Ag; unfold phase_cell.
  destruct (m id), (n id); try contradiction; [|reflexivity].
  destruct Ag as [_ Hc]; symmetry; exact (Hc z).
Qed.

Lemma gp_dense_ready_move : forall iw cfg owner mode m n d E a, gp_dense_ready iw cfg owner mode m d E a ->
  memory_headers_equal m n -> exists a', gp_dense_ready iw cfg owner mode n d E a'.
Proof.
  intros iw cfg owner mode m n d E a R H.
  pose proof (H (view_allocation d)) as Hd; rewrite (dr_found _ _ _ _ _ _ _ _ R) in Hd.
  destruct (n (view_allocation d)) as [a'|] eqn:Nd; [|discriminate].
  assert (Hh : allocation_header a = allocation_header a') by (cbn in Hd; congruence).
  exists a'; exact (gp_dense_ready_headers _ _ _ _ _ _ _ _ _ _ R Nd Hh).
Qed.

Lemma gp_view_at_dense : forall iw cfg owner mode m d E dom base, view_at iw cfg owner mode m d E dom base ->
  exists a, gp_dense_ready iw cfg owner mode m d E a /\ view_offset d = 0.
Proof.
  intros iw cfg owner mode m d E dom base [a [R _]]; exists a; split;
    [exact (gp_flat_dense_ready _ _ _ _ _ _ _ _ R)|exact (proj1 (proj2 (ready_flat _ _ _ _ _ _ _ _ R)))].
Qed.

Section KernelBCase.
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
Local Notation owns:=(gp_kowns gplan T galloc goff wgalloc (fun _:nat => 0) grid).
Local Notation F:=(gpp_F gplan).
Local Notation D:=(gpp_D gplan).
Local Notation KA:=(gpp_KA gplan).
Local Notation KB:=(gpp_KB gplan).
Local Notation outs:=(gpp_outs gplan).
Local Notation col thread:=(gp_col_of gplan (thread_block thread)).
Local Notation act thread:=(gp_active_of gplan (thread_block thread) rows).
Local Notation envA envP thread:=
  (gp_envA gplan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).
Local Notation envB envA thread:=
  (gp_envB gplan envA (thread_lane thread) (KB * col thread) (KB * col thread + KB) (act thread)).
Local Notation EB envP thread:=(envB (envA envP thread) thread).
Local Notation Ls local k := (gp_extend local (gkf_i2 F) (ScalarBinding (Bits Index k))).

(** The source side: the fuel-bounded chain from the caller memory. *)
Variables (scfg:byte_memory_config) (sctx:thread_execution_context) (sfuel:nat).
Hypothesis H_cfg : cfg = scfg.
Hypothesis Sctx : check_execution_context Index64 sctx = Returned tt.
Local Notation M0 := (listed_memory caller).
Variables (final:byte_memory) (s mid:nat -> byte_memory).
Hypothesis Chain : gp_chain_le Index64 scfg sctx gplan sfuel E0 M0 final rows s mid.
Hypothesis rows_le : rows <= Rm.
Local Notation serial_mid := (fun b:Z => mid (Z.to_nat b)).
Local Notation serial_end := (fun b:Z => s (S (Z.to_nat b))).
Local Notation ready:=(gp_kready gplan T rows memory galloc goff wgalloc (fun _:nat => 0) grid zalloc 0 serial_mid serial_end).

(** Read readiness of the kept-intermediate source views (PlanHyps agent; STATUS "th_dup_ready"). *)
Hypothesis th_dup_ready : forall index thread e, nth_error threads index = Some thread -> In e (gpp_dupsA gplan) ->
  exists dv E a, argument_environment arguments (ge_view e) = Some (FloatingMemrefBinding Binary32 dv) /\
    gp_dense_ready Index64 cfg (own thread) ReadAccess memory dv E a /\
    gp_base_of gplan (thread_block thread) e + ge_sz e <= E.

Let KP := gp_kgalloc_param settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized ids arguments attached.
Let Agree := gp_agree_case settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract zpos padw sbody source_check facts.
Let Sep := gp_kgalloc_sep settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract facts.
Let GInj := gp_galloc_injective settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract facts.
Let WGG := gp_wgalloc_global settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids ez erest ez_head arguments attached schema contract zpos padw sbody source_check facts.
Let NotWg := gp_arg_not_wg settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ez erest ez_head arguments attached schema contract zpos padw sbody source_check.
Let LvRO := gp_lvB_readonly settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm grid_is body_is ids ez erest ez_head arguments attached schema contract zpos padw sbody
  source_check facts.
Let ThZ := gp_th_z settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm grid_is ids ez erest ez_head arguments attached schema contract zpos padw sbody source_check facts.
Let Frame0 := gp_frame0 settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized arguments attached.
Let Kernel := gp_open_th_kernel_case settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm grid_is body_is valid ids ez erest ez_head arguments attached schema contract
  zpos padw sbody source_check facts rows.
Let Env0 := gp_env0_entry settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized.
Let KWT := gp_kwgalloc_thread settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized.
Let WT := gp_th_wt_case settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized.
Let Staged := gp_staged settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract facts.
Let AllocB := gp_alloc_holds params values arguments valid attached schema gplan Rm T grid facts sbody zpos padw source_check
  galloc goff Agree.
Let DistB := gp_distinct_holds params values arguments attached schema gplan Rm T grid facts Index64 cfg caller contract
  galloc goff Agree.

Lemma gp_M0_sub : forall id, M0 id <> None -> M0 id = memory id.
Proof.
  intros id N; destruct (M0 id) as [a|] eqn:Ma; [|contradiction].
  symmetry; exact (gp_caller_kept settings caller instances declarations capabilities body params values initial initialized id a Ma).
Qed.

Lemma gp_M0_cell : forall id z, M0 id <> None -> phase_cell M0 id z = phase_cell memory id z.
Proof. intros id z N; unfold phase_cell; rewrite (gp_M0_sub id N); reflexivity. Qed.

Lemma gp_M0_global : memory_global_domains M0.
Proof.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ initialized) as [Globals _].
  exact (caller_memory_global_domains _ Globals).
Qed.

Lemma gp_E0_present : forall v b d, E0 v = Some b -> runtime_view_layout b = Some d -> M0 (view_allocation d) <> None.
Proof.
  intros w b d Bw Lw.
  pose proof (gp_arg_in_values params values arguments w b attached Bw) as Ib.
  pose proof contract as Ct; destruct Ct as [_ [_ [_ [Callers _]]]]; rewrite Forall_forall in Callers.
  pose proof (Callers b Ib) as Vb.
  destruct b; cbn [runtime_view_layout] in Lw; try discriminate; injection Lw as <-; cbn [caller_binding_valid] in Vb;
    destruct Vb as [_ [_ [a [Fa _]]]]; rewrite Fa; discriminate.
Qed.

Lemma gp_ez_is : gp_ez gplan = ez.
Proof. unfold gp_ez; rewrite ez_head; reflexivity. Qed.

Lemma gp_dups_is : gpp_dupsA gplan = erest.
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [Dups _]]].
  rewrite Dups, ez_head; reflexivity.
Qed.

Lemma gp_wview_in : forall e, In e entries -> In (ge_wview e) (gp_wviews gplan).
Proof.
  intros e Ie; unfold gp_wviews; rewrite gp_ez_is, gp_dups_is; rewrite ez_head in Ie.
  destruct Ie as [<-|I]; [left; reflexivity|right; apply in_map; exact I].
Qed.

Lemma gp_written_out : forall w, In w outs -> In w (gp_written gplan).
Proof. intros w I; unfold gp_written; apply in_or_app; right; exact I. Qed.

Lemma gp_written_ts : forall w, In w (gpp_ts gplan) -> In w (gp_written gplan).
Proof. intros w I; unfold gp_written; apply in_or_app; left; exact I. Qed.

Lemma gp_outs_storesB : forall v, In v outs -> In v (gp_store_views (gkf_body2 F)).
Proof.
  intros v I; destruct (gp_phase_static _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [_ [_ [_ [_ Outs]]]]]]]]].
  rewrite Outs in I; exact (gp_dedup_sound _ _ I).
Qed.

(** The entries' source views are not output allocations. *)
Lemma gp_entry_not_out : forall e w, In e entries -> In w outs -> galloc (ge_view e) <> galloc w.
Proof.
  intros e w Ie Iw Eq; pose proof Ie as Ie'; rewrite ez_head in Ie'; destruct Ie' as [<-|Id].
  - rewrite (gp_ez_view _ _ _ _ _ _ _ _ _ source_check ez_head) in Eq.
    destruct (gp_check_views _ _ _ _ _ _ _ source_check) as [Nz _].
    apply (Sep w (gpp_z gplan) (gp_written_out w Iw));
      [unfold gp_accessed; apply gp_dedup_in; left; reflexivity| |symmetry; exact Eq].
    intro E; apply Nz; rewrite E; exact (gp_written_out w Iw).
  - rewrite <- gp_dups_is in Id.
    pose proof (gp_pass_dup_ts gplan T params grid Rm schema params sbody zpos padw source_check facts e Id) as Its.
    destruct (gp_check_views _ _ _ _ _ _ _ source_check) as [_ TO].
    pose proof (GInj _ _ (gp_written_ts _ Its) (gp_written_out w Iw) Eq) as Ev.
    apply (TO _ Its); rewrite Ev; exact Iw.
Qed.

Lemma gp_lvB_access : forall v, gp_lvB gplan v = true -> In v (gp_accessed gplan) /\ ~ In v (gp_written gplan).
Proof.
  intros v L; unfold gp_lvB in L; apply andb_true_iff in L as [M N']; split.
  - unfold gp_accessed; apply gp_dedup_in; right; apply in_or_app; right; apply in_or_app; right; exact (gp_memb_in _ _ M).
  - intro Iw; apply negb_true_iff in N'; unfold memb in N'.
    assert (Ex : existsb (Nat.eqb v) (gpp_z gplan :: gpp_ts gplan ++ gpp_outs gplan) = true)
      by (apply existsb_exists; exists v; split; [right; exact Iw|apply Nat.eqb_refl]).
    rewrite N' in Ex; discriminate.
Qed.

Lemma gp_lvB_not_out : forall v bv dv w, gp_lvB gplan v = true -> E0 v = Some bv -> runtime_view_layout bv = Some dv ->
  In w outs -> galloc w <> view_allocation dv.
Proof.
  intros v bv dv w L B Ly Iw E; destruct (LvRO v bv dv L B Ly) as [G _].
  exact (G w (gp_written_out w Iw) (eq_sym E)).
Qed.

(** Output words are owned in no phase below 2. *)
Lemma gp_out_unowned : forall b l p A c w, (p < 2)%nat -> In w outs -> A = galloc w -> ~ owns b l p A c.
Proof.
  intros b l p A c w Hp Iw -> [Bb [_ O]].
  destruct (gp_check_views _ _ _ _ _ _ _ source_check) as [_ TO].
  destruct O as [[_ [E _]]|[[_ [e [I [E _]]]]|[[_ [v [a [o [I [E _]]]]]]|[P _]]]].
  - apply (WGG b (ge_wview (gp_ez gplan)) w Bb); [left; reflexivity|exact (gp_written_out w Iw)|symmetry; exact E].
  - apply (WGG b (ge_wview e) w Bb); [right; apply in_map; exact I|exact (gp_written_out w Iw)|symmetry; exact E].
  - pose proof (GInj _ _ (gp_written_out w Iw) (gp_written_ts v I) E) as Ev; subst; exact (TO _ I Iw).
  - lia.
Qed.

(** A workgroup copy is bound in the entry environment and read-ready in any memory with the kernel's headers. *)
Lemma gp_wview_ready : forall index thread e, nth_error threads index = Some thread -> In e entries ->
  exists dW, env0 thread (ge_wview e) = Some (FloatingMemrefBinding Binary32 dW) /\
    view_allocation dW = wgalloc (thread_block thread) (ge_wview e) /\
    forall m, memory_headers_equal memory m ->
      exists a, gp_dense_ready Index64 cfg (own thread) ReadAccess m dW (ge_sz e) a /\ view_offset dW = 0.
Proof.
  intros index thread e Found Ie.
  destruct (Env0 index thread Found) as [_ [_ [_ [_ Copies]]]].
  destruct (Copies e Ie) as [instance [Lookup [Bind [_ [_ [Alloc View]]]]]].
  destruct (KWT index thread e Found Ie) as [instance' [Lookup' [W _]]].
  rewrite Lookup in Lookup'; injection Lookup' as <-.
  eexists; split; [exact Bind|split; [rewrite Alloc, W; reflexivity|]].
  intros m Hm; exact (gp_view_at_dense _ _ _ _ _ _ _ _ _ (view_at_headers _ _ _ _ _ _ _ _ _ _ (View ReadAccess) Hm)).
Qed.

(** Phase-B source iterations keep every allocation outside the outputs. *)
Lemma gp_states_keep : forall (states:nat -> byte_memory) local k0 A, (forall w, In w outs -> galloc w <> A) ->
  (forall k, (k < Z.to_nat KB)%nat ->
     eval_region_in_context sfuel Index64 scfg sctx YieldExit [] (gkf_body2 F) (Ls local (k0 + Z.of_nat k)) (states k) =
       Returned ([], states (S k)) /\ existing_bindings_preserved E0 (Ls local (k0 + Z.of_nat k))) ->
  forall k off, (k <= Z.to_nat KB)%nat -> phase_cell (states k) A off = phase_cell (states 0%nat) A off.
Proof.
  intros states local k0 A NA R k off; induction k as [|k IH]; intros Hk; [reflexivity|].
  destruct (R k ltac:(lia)) as [Run P].
  rewrite (gp_frB_run scfg sctx Sctx params sbody zpos Rm padw gplan source_check (gpf_source _ _ _ _ _ _ facts) E0 galloc goff
    (gp_views2_holds params values arguments valid attached schema gplan Rm T grid facts) AllocB DistB A NA sfuel _ _ _ _ P Run off).
  apply IH; lia.
Qed.

(** [gr_entry_ok] of every entry, for any pool thread. *)
Lemma gp_entry_okB : forall index thread envP, nth_error threads index = Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  forall e, In e entries -> gr_entry_ok Index64 E0 (EB envP thread) (gp_WrB E0 gplan)
    (gp_row_of gplan (thread_block thread)) (gp_col_of gplan (thread_block thread)) e.
Proof.
  intros index thread envP Found Env e Ie.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [Ranges [Rm0 [D0 _]]]]]].
  destruct (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found) as [_ [Hb _]].
  destruct (Kernel index thread envP Found Env) as [_ [Keep _]].
  destruct (gp_wt_EB threads gplan T params rows wgalloc (fun _ => 0) grid schema Rm facts WT index thread envP e Found Env Ie)
    as [bW [dW [BW [LW [AW _]]]]].
  assert (VZ : exists bZ dZ, E0 (ge_view e) = Some bZ /\ runtime_view_layout bZ = Some dZ).
  { pose proof Ie as Ie'; rewrite ez_head in Ie'; destruct Ie' as [<-|Id].
    - destruct Staged as [E [dz [az [_ [Bz _]]]]].
      rewrite (gp_ez_view _ _ _ _ _ _ _ _ _ source_check ez_head).
      exists (FloatingMemrefBinding Binary32 dz), dz; split; [exact Bz|reflexivity].
    - rewrite <- gp_dups_is in Id.
      destruct (AllocB (ge_view e) (gp_written_ts _ (gp_pass_dup_ts gplan T params grid Rm schema params sbody zpos padw
        source_check facts e Id))) as [bZ [dZ [E [BZ [LZ _]]]]].
      exists bZ, dZ; split; [exact BZ|exact LZ]. }
  destruct VZ as [bZ [dZ [BZ LZ]]].
  destruct (proj1 (Forall_forall _ _) Ranges e Ie) as [Cr [Cd [Sz Lim]]].
  destruct Env as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Bases _]]]]]]]]]]]].
  pose proof (Bases e Ie) as Be.
  assert (R0 : 0 <= thread_block thread / D < Rm)
    by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|rewrite grid_is in Hb; nia]]).
  assert (C0 : 0 <= thread_block thread mod D < D) by (apply Z.mod_pos_bound; lia).
  exists bZ, dZ, bW, dW.
  split; [exact BZ|split; [exact LZ|split]].
  { intros [v [bv [dv [Sv [Bv [Lv Av]]]]]].
    unfold gp_svB in Sv; apply memb_sound in Sv.
    destruct (KP v bv dv Bv Lv) as [Gv _]; destruct (KP (ge_view e) bZ dZ BZ LZ) as [Ge _].
    apply (gp_entry_not_out e v Ie Sv); rewrite Ge, Gv; symmetry; exact Av. }
  split; [exact BW|split; [exact LW|split]].
  { intros [v [bv [dv [_ [Bv [Lv Av]]]]]].
    apply (NotWg v bv dv (thread_block thread) (ge_wview e) Bv Lv Hb (gp_wview_in e Ie)); rewrite <- AW; symmetry; exact Av. }
  split.
  { rewrite (Keep _ ltac:(rewrite Be; discriminate)), Be; reflexivity. }
  change (scalar_half Index64 Index) with (2^63) in Lim.
  assert (M1 : ge_cr e * (thread_block thread / D) <= ge_cr e * Rm) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (M2 : ge_cd e * (thread_block thread mod D) <= ge_cd e * D) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (M3 : 0 <= ge_cr e * (thread_block thread / D)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M4 : 0 <= ge_cd e * (thread_block thread mod D)) by (apply Z.mul_nonneg_nonneg; lia).
  unfold ge_base_value, gp_row_of, gp_col_of; rewrite gp_modulus64; split; lia.
Qed.

(** PlanOpen.gp_open_srcB in the kernel setting. *)
Theorem gp_open_srcB_case : gp_open_srcB settings initial gplan grid T Rm rows params E0 serial_mid serial_end sfuel scfg sctx.
Proof.
  intros index thread envP fz Found Env ActB Ready Hfz.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [Ranges [Rm0 [D0 [_ [KB0 _]]]]]]]].
  destruct (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found) as [_ [Hb BoT]].
  pose proof ActB as Act; unfold gp_active_of, gp_row_of in Act; apply Z.ltb_lt in Act.
  assert (Q0 : 0 <= thread_block thread / D) by (apply Z.div_pos; lia).
  assert (Rr : 0 <= gp_row_of gplan (thread_block thread) < Rm) by (unfold gp_row_of; lia).
  assert (Bl : thread_block thread < rows * D).
  { pose proof (Z.div_mod (thread_block thread) D ltac:(lia)) as Dm;
    pose proof (Z.mod_pos_bound (thread_block thread) D D0) as Mb; nia. }
  set (o := Z.to_nat (thread_block thread)).
  assert (Bo : Z.of_nat o = thread_block thread) by (unfold o; apply Z2Nat.id; lia).
  assert (Ho : (o < Z.to_nat rows * Z.to_nat D)%nat) by (apply Nat2Z.inj_lt; rewrite Nat2Z.inj_mul, Bo, !Z2Nat.id; lia).
  destruct (gp_src_groupB_words scfg sctx Sctx params sbody zpos Rm padw gplan source_check (gpf_source _ _ _ _ _ _ facts)
    (gpf_injective _ _ _ _ _ _ facts) sfuel E0 M0 final rows s mid galloc goff Chain rows_le
    (gp_views1_holds params values arguments valid attached schema gplan Rm T grid facts)
    (gp_views2_holds params values arguments valid attached schema gplan Rm T grid facts) AllocB DistB
    (proj2 (gp_check_views _ _ _ _ _ _ _ source_check))
    (gp_rangeA_holds params schema gplan Rm T grid facts rows rows_le)
    (gp_rangeB_holds params schema gplan Rm T grid facts rows rows_le) o Ho)
    as [local [states [SrcL [Ni [S0 [SK [Iter Words]]]]]]].
  rewrite Bo in SrcL, Iter, Words.
  rewrite BoT in Ready; unfold gp_kready in Ready; cbv beta zeta in Ready; rewrite Z2N.id in Ready by lia.
  destruct Ready as [_ [Fz [_ [RZ [_ [RD _]]]]]].
  rewrite gp_ez_is in RZ.
  pose proof (proj1 (gp_thread_checked settings width caller instances declarations capabilities body params values initial
    initialized thread (nth_error_In _ _ Found))) as Kctx.
  assert (G0 : memory_global_domains (states 0%nat))
    by (rewrite S0; exact (proj2 (gp_chain_global scfg sctx Sctx params sbody zpos Rm padw gplan source_check
      (gpf_freeA _ _ _ _ _ _ facts) (gpf_freeB _ _ _ _ _ _ facts) sfuel E0 M0 final rows s mid Chain gp_M0_global o
      (Nat.lt_le_incl _ _ Ho)) Ho)).
  assert (H0 : memory_headers_equal M0 (states 0%nat))
    by (rewrite S0; exact (proj2 (gp_chain_headers scfg sctx params sbody zpos Rm padw gplan source_check sfuel E0 M0 final rows
      s mid Chain o (Nat.lt_le_incl _ _ Ho)) Ho)).
  assert (Runs : forall k, (k < Z.to_nat KB)%nat ->
    eval_region_in_context sfuel Index64 scfg sctx YieldExit [] (gkf_body2 F) (Ls local (KB * col thread + Z.of_nat k))
      (states k) = Returned ([], states (S k))) by (intros k Hk; exact (proj1 (Iter k Hk))).
  assert (PresL : forall k, (k < Z.to_nat KB)%nat -> existing_bindings_preserved local (Ls local (KB * col thread + Z.of_nat k)))
    by (intros k Hk; exact (proj1 (proj2 (proj2 (Iter k Hk))))).
  assert (Keep : forall A, (forall w, In w outs -> galloc w <> A) ->
    forall k off, (k <= Z.to_nat KB)%nat -> phase_cell (states k) A off = phase_cell (mid o) A off).
  { intros A NA k off Hk; rewrite <- S0.
    exact (gp_states_keep states local (KB * col thread) A NA
      (fun k Hk => conj (proj1 (Iter k Hk)) (proj1 (proj2 (Iter k Hk)))) k off Hk). }
  assert (Views : frame_views local (gp_Sa states) (gkf_body2 F)).
  { apply (gp_frame_views_of E0 local states M0 (gkf_body2 F) (gp_src_local_preserve _ _ _ _ _ _ SrcL) H0).
    intros v I; destruct (gp_views2_holds params values arguments valid attached schema gplan Rm T grid facts v I)
      as [bv [dv [Bv Lv]]].
    exists bv, dv; split; [exact Bv|split; [exact Lv|exact (gp_E0_present v bv dv Bv Lv)]]. }
  pose proof (fun k Hk => gp_sigB_spec scfg sctx (plan_context settings thread) Sctx Kctx sfuel (gkf_body2 F) (gkf_i2 F) local
    (KB * col thread) (Z.to_nat KB) states fz (gpf_freeB _ _ _ _ _ _ facts) Runs PresL G0 Views k Hk) as Spec.
  assert (SigCell : forall k id z, (k <= Z.to_nat KB)%nat -> gp_Sa states id ->
    phase_cell (gp_sigB scfg (plan_context settings thread) sfuel (gkf_body2 F) (gkf_i2 F) local (KB * col thread) states fz k)
      id z = phase_cell (states k) id z)
    by (intros k id z Hk Sa; exact (gp_frame_cell _ _ _ id z (proj1 (Spec k Hk)) Sa)).
  assert (SaM0 : forall id, M0 id <> None -> gp_Sa states id).
  { intros id N; unfold gp_Sa; intro E; apply N; pose proof (H0 id) as Hh; rewrite E in Hh.
    destruct (M0 id); [discriminate|reflexivity]. }
  assert (SigHdr : forall k, (k <= Z.to_nat KB)%nat -> memory_headers_equal memory
    (gp_sigB scfg (plan_context settings thread) sfuel (gkf_body2 F) (gkf_i2 F) local (KB * col thread) states fz k)).
  { intros k Hk id; symmetry.
    exact (gp_sig_hdr scfg sctx (plan_context settings thread) Sctx Kctx sfuel (gkf_body2 F) (gkf_i2 F) local (KB * col thread)
      (Z.to_nat KB) states fz (gpf_freeB _ _ _ _ _ _ facts) Runs PresL G0 Views memory M0 H0 gp_M0_sub Hfz k Hk id). }
  exists local, E0, (gp_ReadsB E0 gplan), (gp_WrB E0 gplan), (fun _ => False),
    (gp_sigB scfg (plan_context settings thread) sfuel (gkf_body2 F) (gkf_i2 F) local (KB * col thread) states fz).
  refine (gp_srcB_reduce settings memory gplan rows galloc goff serial_end Rm sfuel scfg sctx E0 M0 H_cfg Sctx
    (gpf_freeB _ _ _ _ _ _ facts) (gp_views2_holds params values arguments valid attached schema gplan Rm T grid facts)
    (fun v b d _ => gp_E0_present v b d) gp_outs_storesB thread envP fz local states Rr Kctx G0 H0 SrcL Ni
    (fun k Hk => conj (proj1 (Iter k Hk)) (proj2 (proj2 (Iter k Hk)))) KB0 _ _ _).
  - intros e Ie; exact (gp_entry_okB index thread envP Found Env e Ie).
  - (* rmem *)
    intros o' m Ho' Hm Hmf; split.
    + refine (gp_sig_mem_agree scfg sctx (plan_context settings thread) Sctx Kctx sfuel (gkf_body2 F) (gkf_i2 F) local
        (KB * col thread) (Z.to_nat KB) states fz (gpf_freeB _ _ _ _ _ _ facts) Runs PresL G0 Views memory M0
        (gp_ReadsB E0 gplan) H0 gp_M0_sub Hfz _ o' m ltac:(lia) Hm _).
      * intros k id z Hk [v [bv [dv [Lv [Bv [Ly <-]]]]]] _.
        rewrite (Keep _ (fun w Iw => gp_lvB_not_out v bv dv w Lv Bv Ly Iw) k z Hk).
        destruct (gp_lvB_access v Lv) as [Ia Nw].
        rewrite (proj2 (gp_param_cells params values arguments valid attached schema gplan Rm T grid facts sbody zpos padw
          source_check Index64 cfg caller contract scfg sctx Sctx sfuel M0 final rows s mid Chain v bv dv Ia Nw Bv Ly o
          (Nat.lt_le_incl _ _ Ho) z) Ho).
        rewrite (gp_M0_cell _ z (gp_E0_present v bv dv Bv Ly)).
        symmetry; apply Fz; intros l p c _ _ Own.
        exact (gp_kreadonly_unowned gplan T galloc goff wgalloc (fun _ => 0) grid _ _ l p c (LvRO v bv dv Lv Bv Ly) Own).
      * intros id z [v [bv [dv [Lv [Bv [Ly <-]]]]]]; apply Hmf; intros w Iw E.
        exact (gp_lvB_not_out v bv dv w Lv Bv Ly Iw (eq_sym E)).
    + apply (gp_zslice_dense Index64 cfg (plan_context settings thread) entries E0 (EB envP thread)
        (gp_row_of gplan (thread_block thread)) (gp_col_of gplan (thread_block thread)) _ m).
      intros e Ie bZ bW BZ BW.
      destruct (proj1 (Forall_forall _ _) Ranges e Ie) as [Cr [Cd [Sz _]]].
      assert (C0 : 0 <= thread_block thread mod D < D) by (apply Z.mod_pos_bound; lia).
      assert (Nn : 0 <= ge_base_value (gp_row_of gplan (thread_block thread)) (gp_col_of gplan (thread_block thread)) e).
      { unfold ge_base_value, gp_row_of, gp_col_of.
        assert (0 <= ge_cr e * (thread_block thread / D)) by (apply Z.mul_nonneg_nonneg; lia).
        assert (0 <= ge_cd e * (thread_block thread mod D)) by (apply Z.mul_nonneg_nonneg; lia). lia. }
      destruct (gp_wview_ready index thread e Found Ie) as [dW [EnvW [AW RW]]].
      rewrite (gp_EB_outer threads gplan T params rows grid schema Rm facts index thread envP Found Env (ge_wview e)
        ltac:(apply in_or_app; right; apply in_map; exact Ie)), EnvW in BW; injection BW as <-.
      destruct (RW m Hm) as [aW [RdW OW]].
      assert (Ws : forall t q, phase_cell m (view_allocation dW) (4 * (view_offset dW + t) + q) =
        phase_cell fz (wgalloc (thread_block thread) (ge_wview e)) (4 * (0 + t) + q)).
      { intros t q; rewrite OW, AW; apply Hmf; intros w Iw.
        exact (WGG _ _ w Hb (gp_wview_in e Ie) (gp_written_out w Iw)). }
      pose proof Ie as Ie'; rewrite ez_head in Ie'; destruct Ie' as [<-|Id].
      * (* the staged input z *)
        rewrite (gp_ez_view _ _ _ _ _ _ _ _ _ source_check ez_head) in BZ.
        destruct (ThZ index thread Found) as [dz [Ez [zdom [zbase [Bz0 [Za [Vz [Bnd _]]]]]]]].
        assert (Zp : In (gpp_z gplan) (map fst params))
          by (apply (gp_arg_param params values arguments attached); rewrite BZ; discriminate).
        rewrite (Frame0 index thread Found _ (gp_param_not_copy gplan params ids _ Zp)), BZ in Bz0; injection Bz0 as ->.
        destruct (gp_view_at_dense _ _ _ _ _ _ _ _ _ (view_at_headers _ _ _ _ _ _ _ _ _ _ Vz (SigHdr o' ltac:(lia))))
          as [aZ [RdZ OZ]].
        exists dz, Ez, aZ, dW, (ge_sz ez), aW.
        split; [reflexivity|split; [reflexivity|split; [exact RdZ|split; [exact RdW|]]]].
        split; [exact Nn|split; [exact Bnd|split; [lia|]]].
        intros t q Ht Hq; rewrite Ws, OZ.
        assert (PZ : M0 (view_allocation dz) <> None) by exact (gp_E0_present _ _ dz BZ eq_refl).
        assert (NAz : forall w, In w outs -> galloc w <> view_allocation dz).
        { intros w Iw E; apply (gp_entry_not_out ez w Ie Iw).
          rewrite (gp_ez_view _ _ _ _ _ _ _ _ _ source_check ez_head), <- Za; symmetry; exact E. }
        rewrite (SigCell o' _ _ ltac:(lia) (SaM0 _ PZ)), (Keep _ NAz o' _ ltac:(lia)).
        assert (Iaz : In (gpp_z gplan) (gp_accessed gplan)) by (unfold gp_accessed; apply gp_dedup_in; left; reflexivity).
        rewrite (proj2 (gp_param_cells params values arguments valid attached schema gplan Rm T grid facts sbody zpos padw
          source_check Index64 cfg caller contract scfg sctx Sctx sfuel M0 final rows s mid Chain (gpp_z gplan) _ dz Iaz
          (proj1 (gp_check_views _ _ _ _ _ _ _ source_check)) BZ eq_refl o (Nat.lt_le_incl _ _ Ho) _) Ho).
        rewrite (gp_M0_cell _ _ PZ), (RZ ltac:(lia) ActB t q Ht Hq), Za.
        f_equal; unfold ge_base_value, gp_base_of; ring.
      * (* a kept intermediate *)
        rewrite <- gp_dups_is in Id.
        destruct (th_dup_ready index thread e Found Id) as [dv [E [a [Bd [Rd Bnd]]]]].
        rewrite Bd in BZ; injection BZ as <-.
        destruct (gp_dense_ready_move _ _ _ _ _ _ _ _ _ Rd (SigHdr o' ltac:(lia))) as [a' Rd'].
        exists dv, E, a', dW, (ge_sz e), aW.
        split; [reflexivity|split; [reflexivity|split; [exact Rd'|split; [exact RdW|]]]].
        split; [exact Nn|split; [exact Bnd|split; [lia|]]].
        intros t q Ht Hq; rewrite Ws.
        destruct (KP (ge_view e) _ dv Bd eq_refl) as [Ga Go].
        assert (NAe : forall w, In w outs -> galloc w <> view_allocation dv).
        { intros w Iw E'; apply (gp_entry_not_out e w Ie Iw); rewrite Ga; symmetry; exact E'. }
        rewrite (SigCell o' _ _ ltac:(lia) (SaM0 _ (gp_E0_present _ _ dv Bd eq_refl))), (Keep _ NAe o' _ ltac:(lia)).
        rewrite (RD ltac:(lia) ActB e t q Id Ht Hq), Ga, Go.
        f_equal; unfold ge_base_value, gp_base_of; ring.
  - (* output words *)
    intros o' A c i Ho' W Hi.
    destruct W as [v [a [Iv [Av [Sa [Ro [Ec _]]]]]]].
    assert (Rg : 4 * (goff v + affine_value a (gp_row_of gplan (thread_block thread))
        (KB * gp_col_of gplan (thread_block thread) + Z.of_nat o')) <= 4 * c + i <
      4 * (goff v + affine_value a (gp_row_of gplan (thread_block thread))
        (KB * gp_col_of gplan (thread_block thread) + Z.of_nat o')) + 4)
      by (unfold gp_row_of, gp_col_of; rewrite Ec; lia).
    destruct (Words o' v a A (4 * c + i) Ho' Iv Sa Av Rg) as [K1 K2].
    assert (PA : M0 A <> None).
    { destruct (AllocB v ltac:(apply in_or_app; right; exact Iv)) as [bv [dv [E' [Bv [Lv [_ [Gv _]]]]]]].
      rewrite Av, Gv; exact (gp_E0_present v bv dv Bv Lv). }
    split.
    + cbv beta; change (Z.to_nat (thread_block thread)) with o; rewrite <- SK, K1.
      symmetry; apply SigCell; [lia|exact (SaM0 A PA)].
    + rewrite (SigCell o' A _ ltac:(lia) (SaM0 A PA)), K2, (gp_M0_cell A _ PA).
      symmetry; apply Fz; intros l p c' Hp _; exact (gp_out_unowned _ l p A c' v Hp Iv Av).
Qed.
End KernelBCase.
