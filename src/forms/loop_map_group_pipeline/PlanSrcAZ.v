(** * Phase A's [srcA], part 4 (#1639 step 4): [rmem] for PlanSrcA3.gp_srcA_reduce, and the assembled [srcA].
    In PlanHyps2's Threads2 context with a fuel-bounded chain [gp_chain_le] from [M0 = listed_memory caller]: the
    load-only parameter cells of every phase-A source state of the thread's group equal [fz]'s ([gp_RCells],
    for PlanSrcG2.gp_sig_mem_agree), and the staged slice of [z] equals the block's copy ([zslice]); the body-run
    frames [FrA1]/[FrB1] come from PlanSrcFrame. [gp_open_srcA_case] then assembles PlanOpen.gp_open_srcA from
    PlanSrcA4's group runs and word cells, PlanSrcA2's static facts and PlanSrcA3's reduction. *)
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
  PlanIterA2 PlanThreadA PlanFreshEnv PrefixX PlanStartX PlanThread12X PlanAssembleX PlanStep2X PlanThreadBX PlanHyps2 PlanOpen StageEnv PlanThreadA2 PlanKernelA Layout PlanSrcA2 PlanSrcB2 PlanSrcB3 PlanSrcB4 PlanSrcB5 PlanSrcG1 PlanSrcG2 PlanSrcG3 StageChainLe Frame.
From Kcert.Analyses.phases Require Import SegmentRun ScalarSteps PhaseViews PlanBuild WordCells.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import TypedStorage MemoryEquivalence.
From Kcert.Forms.row_scan_stage Require Import StagedViews.
From Kcert.Spec.machine Require Import AddressBinding ThreadStep AccessEvents PhaseAdmission.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexNestForm SameIndexLoop SameGroupRegion SameGroupSlice SameGroupKeepNest.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameGroupEffect.
From Kcert.Forms.loop_map_group_pipeline Require Import PlanSrcFrame PlanSrcA1 PlanSrcA3 PlanSrcA4.
Import ListNotations.
Open Scope Z_scope.

Section SrcAZ.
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
Local Notation F:=(gpp_F gplan).
Local Notation KA:=(gpp_KA gplan).
Local Notation dups:=(gpp_dupsA gplan).
Local Notation ts:=(gpp_ts gplan).
Local Notation col thread:=(gp_col_of gplan (thread_block thread)).
Local Notation act thread:=(gp_active_of gplan (thread_block thread) rows).
Local Notation EA envP thread:=
  (gp_envA gplan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).

Local Notation kparam := (gp_kgalloc_param settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized ids arguments attached).
Local Notation th_frame := (gp_frame0 settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized arguments attached).
Local Notation th_wt := (gp_th_wt_case settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized).

Variables (sfuel:nat) (scfg:byte_memory_config) (sctx:thread_execution_context).
Variables (M0 final:byte_memory) (s mid:nat -> byte_memory).
Hypothesis M0_is : M0 = listed_memory caller.
Hypothesis Chain : gp_chain_le Index64 scfg sctx gplan sfuel E0 M0 final rows s mid.
Hypothesis Sctx : check_execution_context Index64 sctx = Returned tt.
Local Notation Agree := (fun w (_:In w (gp_written gplan)) => conj (@eq_refl _ (gp_galloc E0 w)) (@eq_refl _ (gp_goff E0 w))).
Local Notation views1 := (gp_views1_holds params values arguments valid attached schema gplan Rm T grid facts).
Local Notation views2 := (gp_views2_holds params values arguments valid attached schema gplan Rm T grid facts).
Local Notation allocH := (gp_alloc_holds params values arguments valid attached schema gplan Rm T grid facts sbody zpos padw
  source_check _ _ Agree).
Local Notation distinctH := (gp_distinct_holds params values arguments attached schema gplan Rm T grid facts Index64 cfg caller
  contract _ _ Agree).

Lemma gp_NotW_galloc : forall A, (forall w bw dw, In w (gp_written gplan) -> E0 w = Some bw -> runtime_view_layout bw = Some dw ->
    view_allocation dw <> A) -> forall w, In w (gp_written gplan) -> gp_galloc E0 w <> A.
Proof.
  intros A NW w Iw.
  destruct (gp_written_bound settings grid T gplan caller params values Rm arguments attached schema contract zpos padw sbody
    source_check facts w Iw) as [bw [dw [Bw Lw]]].
  unfold gp_galloc, gp_arg_layout; rewrite Bw, Lw; exact (NW w bw dw Iw Bw Lw).
Qed.

(** Runs of either phase body leave every allocation that is no written parameter's (PlanSrcFrame). *)
Lemma FrA1 : forall A, (forall w bw dw, In w (gp_written gplan) -> E0 w = Some bw -> runtime_view_layout bw = Some dw ->
    view_allocation dw <> A) ->
  forall fuel env m vals m', existing_bindings_preserved E0 env ->
  eval_region_in_context fuel Index64 scfg sctx YieldExit [] (gkf_body1 F) env m = Returned (vals, m') ->
  forall off, phase_cell m' A off = phase_cell m A off.
Proof.
  intros A NW.
  exact (gp_frA_run scfg sctx Sctx params sbody zpos Rm padw gplan source_check (gpf_source _ _ _ _ _ _ facts) E0
    (gp_galloc E0) (gp_goff E0) views1 allocH distinctH A
    (fun w I => gp_NotW_galloc A NW w (in_or_app _ _ _ (or_introl I)))).
Qed.
Lemma FrB1 : forall A, (forall w bw dw, In w (gp_written gplan) -> E0 w = Some bw -> runtime_view_layout bw = Some dw ->
    view_allocation dw <> A) ->
  forall fuel env m vals m', existing_bindings_preserved E0 env ->
  eval_region_in_context fuel Index64 scfg sctx YieldExit [] (gkf_body2 F) env m = Returned (vals, m') ->
  forall off, phase_cell m' A off = phase_cell m A off.
Proof.
  intros A NW.
  exact (gp_frB_run scfg sctx Sctx params sbody zpos Rm padw gplan source_check (gpf_source _ _ _ _ _ _ facts) E0
    (gp_galloc E0) (gp_goff E0) views2 allocH distinctH A
    (fun w I => gp_NotW_galloc A NW w (in_or_app _ _ _ (or_intror I)))).
Qed.

Local Notation ready := (gp_kready gplan T rows memory galloc goff wgalloc (fun _ => 0) grid zalloc 0
  (fun b => mid (Z.to_nat b)) (fun b => s (S (Z.to_nat b)))).
Local Notation Ls local k := (gp_extend local (gkf_i1 F) (ScalarBinding (Bits Index k))).
Local Notation d_of thread := (gp_col_of gplan (thread_block thread)).

(** The caller memory is a sub-memory of the kernel's initial memory. *)
Lemma gp_Sub : forall id, M0 id <> None -> M0 id = memory id.
Proof.
  intros id N; rewrite M0_is in *; destruct (listed_memory caller id) as [a|] eqn:L; [|contradiction].
  symmetry; exact (gp_caller_kept settings caller instances declarations capabilities body params values initial initialized _ _ L).
Qed.

Lemma gp_arg_listed : forall w b d, E0 w = Some b -> runtime_view_layout b = Some d -> M0 (view_allocation d) <> None.
Proof.
  intros w b d Bw Lw; rewrite M0_is.
  pose proof (gp_arg_in_values params values arguments w b attached Bw) as Ib.
  pose proof contract as Ct; destruct Ct as [_ [_ [_ [Callers _]]]]; rewrite Forall_forall in Callers.
  pose proof (Callers b Ib) as Vb.
  destruct b; cbn [runtime_view_layout] in Lw; try discriminate; injection Lw as <-; cbn [caller_binding_valid] in Vb;
    destruct Vb as [_ [_ [a [Fa _]]]]; rewrite Fa; discriminate.
Qed.

(** A read-only (load-only or staged) parameter allocation is no written parameter's. *)
Lemma gp_ro_notW : forall A, (forall w, In w (gp_written gplan) -> A <> galloc w) ->
  forall w bw dw, In w (gp_written gplan) -> E0 w = Some bw -> runtime_view_layout bw = Some dw -> view_allocation dw <> A.
Proof.
  intros A Ro w bw dw Iw Bw Lw E; apply (Ro w Iw); rewrite <- E; symmetry; exact (proj1 (kparam w bw dw Bw Lw)).
Qed.

Section Thread.
Variables (index:nat) (thread:barrier_thread) (envP local:runtime_environment) (fz:byte_memory) (states:nat -> byte_memory).
Hypothesis Found : nth_error threads index = Some thread.
Hypothesis Env : gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP.
Local Notation b := (thread_block thread).
Local Notation o := (Z.to_nat (thread_block thread)).
Local Notation r := (gp_row_of gplan b).
Local Notation d := (gp_col_of gplan b).
Hypothesis Act : act thread = true.
Hypothesis Ready : ready (block_of_thread thread) 1 fz.
Hypothesis Hfz : memory_headers_equal memory fz.
Hypothesis Kctx : check_execution_context Index64 (plan_context settings thread) = Returned tt.
Hypothesis Ho : (o < Z.to_nat rows * Z.to_nat (gpp_D gplan))%nat.
Hypothesis St0 : states 0%nat = s o.
Hypothesis Iter : forall k, (k < Z.to_nat KA)%nat ->
  eval_region_in_context sfuel Index64 scfg sctx YieldExit [] (gkf_body1 F) (Ls local (KA * d + Z.of_nat k))
    (states k) = Returned ([], states (S k)) /\
  existing_bindings_preserved E0 (Ls local (KA * d + Z.of_nat k)) /\
  existing_bindings_preserved local (Ls local (KA * d + Z.of_nat k)).
Hypothesis G0 : memory_global_domains (states 0%nat).
Hypothesis Views : frame_views local (gp_Sa states) (gkf_body1 F).
Local Notation sig := (gp_sigB scfg (plan_context settings thread) sfuel (gkf_body1 F) (gkf_i1 F) local (KA * d) states fz).

Lemma gp_Hdr0 : memory_headers_equal M0 (states 0%nat).
Proof.
  rewrite St0; exact (proj1 (gp_chain_headers scfg sctx params sbody zpos Rm padw gplan source_check sfuel E0 M0 final rows s mid
    Chain o ltac:(lia))).
Qed.

Lemma gp_states_M0 : forall A, (forall w, In w (gp_written gplan) -> A <> galloc w) ->
  forall k, (k <= Z.to_nat KA)%nat -> forall off, phase_cell (states k) A off = phase_cell M0 A off.
Proof.
  intros A Ro k Hk off; pose proof (gp_ro_notW A Ro) as NW.
  rewrite (gp_states_cells states (Z.to_nat KA) A
    (fun j Hj off => let '(conj R (conj P _)) := Iter j Hj in FrA1 A NW _ _ _ _ _ P R off) k Hk off), St0.
  exact (proj1 (gp_chain_cells scfg sctx params sbody zpos Rm padw gplan source_check sfuel E0 M0 final rows s mid Chain A
    (FrA1 A NW) (FrB1 A NW) o ltac:(lia) off)).
Qed.

Lemma gp_cell_M0_mem : forall A off, M0 A <> None -> phase_cell M0 A off = phase_cell memory A off.
Proof. intros A off N; unfold phase_cell; rewrite (gp_Sub A N); reflexivity. Qed.

Lemma gp_Hb' : 0 <= b < grid.
Proof. exact (gp_blockA settings grid T grid_positive width_positive shape_is caller instances declarations capabilities body
  params values initial initialized index thread Found). Qed.

Lemma gp_block_is : Z.of_N (block_of_thread thread) = b.
Proof.
  destruct (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found) as [_ [Hb E]].
  rewrite E; apply Z2N.id; lia.
Qed.

(** A parameter allocation keeps its initial bytes in [fz]: the block owns no global cell in phase 0. *)
Lemma gp_fz_param : forall w bw dw off, E0 w = Some bw -> runtime_view_layout bw = Some dw ->
  phase_cell fz (view_allocation dw) off = phase_cell memory (view_allocation dw) off.
Proof.
  intros w bw dw off Bw Lw; destruct Ready as [_ [R0 _]].
  apply R0; intros l p c Hp _ Own; rewrite gp_block_is in Own.
  destruct Own as [_ [_ [[_ [A _]]|[[P _]|[[P _]|[P _]]]]]]; try lia.
  exact (gp_arg_not_wg settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ez erest ez_head arguments attached schema contract zpos padw sbody source_check
    w bw dw b (ge_wview (gp_ez gplan)) Bw Lw gp_Hb' ltac:(left; reflexivity) (eq_sym A)).
Qed.

Lemma gp_Sa_param : forall w bw dw, E0 w = Some bw -> runtime_view_layout bw = Some dw -> gp_Sa states (view_allocation dw).
Proof.
  intros w bw dw Bw Lw; unfold gp_Sa; pose proof (gp_Hdr0 (view_allocation dw)) as H.
  intro N; rewrite N in H; destruct (M0 (view_allocation dw)) eqn:E; [discriminate|exact (gp_arg_listed w bw dw Bw Lw E)].
Qed.

Lemma gp_RCells : forall k id z, (k <= Z.to_nat KA)%nat -> gp_ReadsA gplan arguments id -> gp_Sa states id ->
  phase_cell (states k) id z = phase_cell fz id z.
Proof.
  intros k id z Hk [v [bv [dv [L [Bv [Lv ->]]]]]] _.
  destruct (gp_lvA_readonly settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm grid_is body_is ids ez erest ez_head arguments attached schema contract zpos padw sbody
    source_check facts v bv dv L Bv Lv) as [Ro _].
  rewrite (gp_states_M0 _ (fun w Iw E => Ro w Iw E) k Hk z), (gp_cell_M0_mem _ z (gp_arg_listed v bv dv Bv Lv)).
  symmetry; exact (gp_fz_param v bv dv z Bv Lv).
Qed.

Lemma gp_agree_cell : forall m n id z, allocation_agree m n id -> phase_cell m id z = phase_cell n id z.
Proof.
  intros m n id z H; unfold allocation_agree in H; unfold phase_cell.
  destruct (m id), (n id); try contradiction; [destruct H as [_ C]; apply C|reflexivity].
Qed.

Local Notation FreeA := (gpf_freeA _ _ _ _ _ _ facts).
Lemma gp_sigA_spec : forall k, (k <= Z.to_nat KA)%nat ->
  frame_agree (gp_Sa states) (states k) (sig k) /\ (forall id, ~ gp_Sa states id -> sig k id = fz id) /\
  (forall id, ~ gp_Sa states id -> states k id = states 0%nat id) /\ memory_global_domains (states k) /\
  (forall j, (j < k)%nat -> eval_region_in_context sfuel Index64 scfg (plan_context settings thread) YieldExit []
     (gkf_body1 F) (Ls local (KA * d + Z.of_nat j)) (sig j) = Returned ([], sig (S j))).
Proof.
  exact (gp_sigB_spec scfg sctx (plan_context settings thread) Sctx Kctx sfuel (gkf_body1 F) (gkf_i1 F) local (KA * d)
    (Z.to_nat KA) states fz FreeA (fun k Hk => proj1 (Iter k Hk)) (fun k Hk => proj2 (proj2 (Iter k Hk))) G0 Views).
Qed.

Lemma gp_sig_headers : forall k, (k <= Z.to_nat KA)%nat -> memory_headers_equal memory (sig k).
Proof.
  intros k Hk id; symmetry.
  exact (gp_sig_hdr scfg sctx (plan_context settings thread) Sctx Kctx sfuel (gkf_body1 F) (gkf_i1 F) local (KA * d)
    (Z.to_nat KA) states fz FreeA (fun k Hk => proj1 (Iter k Hk)) (fun k Hk => proj2 (proj2 (Iter k Hk))) G0 Views
    memory M0 gp_Hdr0 gp_Sub Hfz k Hk id).
Qed.

Lemma gp_zsliceA : forall k m, (k <= Z.to_nat KA)%nat -> memory_headers_equal memory m ->
  (forall A off, (forall v, In v ts -> A <> galloc v) -> (forall e, In e dups -> A <> wgalloc b (ge_wview e)) ->
     phase_cell m A off = phase_cell fz A off) ->
  zslice Index64 cfg (plan_context settings thread) (gpp_entriesA gplan) E0 (EA envP thread) r d (sig k) m.
Proof.
  intros k m Hk Hm MC.
  apply gp_zslice_of; intros e Ie bZ bW BZ BW.
  rewrite (gp_entriesA_ez gplan params Rm ez erest ez_head zpos padw sbody source_check) in Ie; destruct Ie as [<-|[]].
  assert (Iez : In ez entries) by (rewrite ez_head; left; reflexivity).
  destruct (gp_staged settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract facts) as [E [dz [az [_ [Bz [_ [Za _]]]]]]].
  pose proof (gp_ez_view _ _ _ _ _ _ _ _ _ source_check ez_head) as Vz.
  rewrite Vz, Bz in BZ; injection BZ as <-.
  destruct (gp_copyA settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm schema facts rows index thread envP Found Env ez Iez) as [dW [wdom [wbase [BW' [AW View]]]]].
  rewrite BW' in BW; injection BW as <-.
  destruct (gp_th_z settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm grid_is ids ez erest ez_head arguments attached schema contract zpos padw sbody source_check facts
    index thread Found) as [dz' [Ez [zdom [zbase [Bz' [Za' [Vat [Bnd _]]]]]]]].
  rewrite (th_frame index thread Found _ (gp_param_not_copy gplan params ids _
    (gp_arg_param params values arguments attached _ ltac:(rewrite Bz; discriminate)))), Bz in Bz'.
  injection Bz' as <-.
  destruct (view_at_headers _ _ _ _ _ _ _ _ _ _ Vat (gp_sig_headers k Hk)) as [aZ [RZ _]].
  destruct (view_at_headers _ _ _ _ _ _ _ _ _ _ (View ReadAccess) Hm) as [aW [RW _]].
  destruct (gp_rd settings grid T grid_positive width_positive shape_is gplan caller instances declarations capabilities body
    params values initial initialized Rm grid_is zpos padw sbody source_check index thread Found) as [Rr Rd].
  pose proof (proj1 (Forall_forall _ _) (gp_entries_range_of _ _ _ _ _ _ source_check) ez Iez) as Rg; cbv beta in Rg.
  assert (Bv : ge_base_value r d ez = gp_base_of gplan b ez) by reflexivity.
  exists dz, Ez, aZ, dW, (ge_sz ez), aW.
  split; [reflexivity|split; [reflexivity|split; [exact RZ|split; [exact RW|]]]].
  split; [unfold ge_base_value; clear - Rg Rr Rd; nia|split; [rewrite Bv; exact Bnd|split; [lia|]]].
  intros t q Ht Hq.
  destruct (gp_sigA_spec k Hk) as [Fa _].
  assert (SaZ : gp_Sa states (view_allocation dz)) by (exact (gp_Sa_param _ _ dz Bz eq_refl)).
  rewrite <- (gp_agree_cell _ _ _ _ (Fa _ SaZ)).
  destruct (gp_z_readonly settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids ez erest ez_head arguments attached schema contract zpos padw sbody source_check facts)
    as [Ro _].
  rewrite (gp_states_M0 (view_allocation dz) ltac:(rewrite <- Za; exact Ro) k Hk),
    (gp_cell_M0_mem _ _ (gp_arg_listed _ _ dz Bz eq_refl)).
  pose proof gp_Hb' as Hb.
  rewrite AW, MC.
  - destruct Ready as [_ [_ [_ [Stg _]]]]; rewrite gp_block_is, (gp_ez_is gplan ez erest ez_head) in Stg.
    pose proof (Stg (le_n _) Act t q Ht Hq) as S; cbv beta in S.
    replace (4 * (0 + t) + q) with (4 * t + q) in S by lia; rewrite S, Za.
    f_equal; lia.
  - intros v Iv Ev.
    exact (gp_wgalloc_global settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids ez erest ez_head arguments attached schema contract zpos padw sbody source_check facts
      b (ge_wview ez) v Hb ltac:(left; rewrite (gp_ez_is gplan ez erest ez_head); reflexivity) (gp_ts_written gplan v Iv) Ev).
  - intros e Ie Ev.
    destruct (gp_wgalloc_injective settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ez erest ez_head zpos padw sbody source_check b b (ge_wview ez) (ge_wview e)
      Hb Hb ltac:(left; rewrite (gp_ez_is gplan ez erest ez_head); reflexivity) (gp_dup_wview gplan e Ie) Ev) as [_ Ew].
    exact (gp_wview_ez_not_dup gplan wviews_distinct params Rm ez erest ez_head zpos padw sbody source_check e Ie Ew).
Qed.

(** PlanSrcA3's [rmem] premise. *)
Theorem gp_rmemA : forall k m, (k <= Z.to_nat KA)%nat -> memory_headers_equal memory m ->
  (forall A off, (forall v, In v ts -> A <> galloc v) -> (forall e, In e dups -> A <> wgalloc b (ge_wview e)) ->
     phase_cell m A off = phase_cell fz A off) ->
  rmem Index64 cfg (plan_context settings thread) (gpp_entriesA gplan) E0 (EA envP thread) (gp_ReadsA gplan arguments) r d
    (sig k) m.
Proof.
  intros k m Hk Hm MC; split; [|exact (gp_zsliceA k m Hk Hm MC)].
  apply (gp_sig_mem_agree scfg sctx (plan_context settings thread) Sctx Kctx sfuel (gkf_body1 F) (gkf_i1 F) local (KA * d)
    (Z.to_nat KA) states fz FreeA (fun k Hk => proj1 (Iter k Hk)) (fun k Hk => proj2 (proj2 (Iter k Hk))) G0 Views
    memory M0 (gp_ReadsA gplan arguments) gp_Hdr0 gp_Sub Hfz gp_RCells k m Hk Hm).
  intros id z [v [bv [dv [L [Bv [Lv ->]]]]]].
  destruct (gp_lvA_readonly settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm grid_is body_is ids ez erest ez_head arguments attached schema contract zpos padw sbody
    source_check facts v bv dv L Bv Lv) as [Ro Wg].
  apply MC; [intros w Iw; exact (Ro w (gp_ts_written gplan w Iw))|].
  intros e Ie; exact (Wg b (ge_wview e) gp_Hb' (gp_dup_wview gplan e Ie)).
Qed.
End Thread.

(** ** srcA, assembled: PlanOpen.gp_open_srcA in this context (PlanSrcA4's group runs, PlanSrcA3's reduction). *)
Hypothesis rows_le : rows <= Rm.
Hypothesis Globals : caller_globalsb caller = true.
Hypothesis H_cfg : cfg = scfg.
Local Notation FreeA := (gpf_freeA _ _ _ _ _ _ facts).
Local Notation FreeB := (gpf_freeB _ _ _ _ _ _ facts).
Local Notation PE := (fun (id:nat) (_:In id (map fst params)) => @eq_refl _ (E0 id)).

Lemma gp_Ho_of : forall index thread, nth_error threads index = Some thread -> act thread = true ->
  (Z.to_nat (thread_block thread) < Z.to_nat rows * Z.to_nat (gpp_D gplan))%nat.
Proof.
  intros index thread Found Act.
  pose proof (gp_Hb' index thread Found) as Hb.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  unfold gp_active_of, gp_row_of in Act; apply Z.ltb_lt in Act.
  pose proof (Z.mul_div_le (thread_block thread) (gpp_D gplan) ltac:(lia)) as Le.
  pose proof (Z.mod_pos_bound (thread_block thread) (gpp_D gplan) ltac:(lia)) as Md.
  pose proof (Z.div_mod (thread_block thread) (gpp_D gplan) ltac:(lia)) as Dm.
  assert (Lt : thread_block thread < rows * gpp_D gplan) by (clear - Act Md Dm D0; nia).
  pose proof (Z.div_pos (thread_block thread) (gpp_D gplan) ltac:(lia) ltac:(lia)) as Dp.
  rewrite <- Z2Nat.inj_mul by (clear - Act Dp D0; lia); apply Z2Nat.inj_lt; clear - Hb Lt D0; lia.
Qed.

Theorem gp_open_srcA_case : gp_open_srcA settings initial gplan grid T Rm rows params E0
  (fun b => mid (Z.to_nat b)) (fun b => s (S (Z.to_nat b))) sfuel scfg sctx.
Proof.
  intros index thread envP fz Found Env Act Ready Hfz.
  pose proof (gp_Hb' index thread Found) as Hb.
  pose proof (gp_Ho_of index thread Found Act) as Ho.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  destruct (gp_check_views _ _ _ _ _ _ _ source_check) as [_ TsOuts].
  destruct (gp_src_groupA_words scfg sctx Sctx params sbody zpos Rm padw gplan source_check (gpf_source _ _ _ _ _ _ facts)
    (gpf_injective _ _ _ _ _ _ facts) sfuel E0 M0 final rows s mid (gp_galloc E0) (gp_goff E0) Chain rows_le
    views1 views2 allocH distinctH TsOuts
    (gp_rangeA_holds params schema gplan Rm T grid facts rows rows_le)
    (gp_rangeB_holds params schema gplan Rm T grid facts rows rows_le) _ Ho)
    as [local [states [SrcL [Ni [St0 [StN [Iter Words]]]]]]].
  rewrite (Z2Nat.id _ (proj1 Hb)) in SrcL, Iter, Words.
  pose proof (proj1 (gp_thread_checked settings width caller instances declarations capabilities body params values initial
    initialized thread (nth_error_In _ _ Found))) as Kctx.
  assert (MG : memory_global_domains M0) by (rewrite M0_is; exact (caller_memory_global_domains caller Globals)).
  assert (G0 : memory_global_domains (states 0%nat)).
  { rewrite St0; exact (proj1 (gp_chain_global scfg sctx Sctx params sbody zpos Rm padw gplan source_check FreeA FreeB
      sfuel E0 M0 final rows s mid Chain MG (Z.to_nat (thread_block thread)) ltac:(lia))). }
  assert (Iter3 : forall k, (k < Z.to_nat KA)%nat ->
    eval_region_in_context sfuel Index64 scfg sctx YieldExit [] (gkf_body1 F) (Ls local (KA * d_of thread + Z.of_nat k))
      (states k) = Returned ([], states (S k)) /\
    existing_bindings_preserved E0 (Ls local (KA * d_of thread + Z.of_nat k)) /\
    existing_bindings_preserved local (Ls local (KA * d_of thread + Z.of_nat k)))
    by (intros k Hk; destruct (Iter k Hk) as [R [P [L _]]]; exact (conj R (conj P L))).
  assert (Views : frame_views local (gp_Sa states) (gkf_body1 F)).
  { apply (gp_frame_views_of E0 local states M0 (gkf_body1 F) (gp_src_local_preserve _ _ _ _ _ _ SrcL)
      (gp_Hdr0 thread states Ho St0)).
    intros v Iv; destruct (views1 v Iv) as [bv [dv [Bv Lv]]].
    exists bv, dv; split; [exact Bv|split; [exact Lv|exact (gp_arg_listed v bv dv Bv Lv)]]. }
  exists local, E0, (gp_ReadsA gplan arguments), (gp_WrA gplan initial (thread_block thread)),
    (gp_DwA gplan initial (thread_block thread)),
    (gp_sigB scfg (plan_context settings thread) sfuel (gkf_body1 F) (gkf_i1 F) local (KA * d_of thread) states fz).
  apply (gp_srcA_reduce settings memory gplan rows galloc goff wgalloc (fun b => mid (Z.to_nat b)) Rm sfuel scfg sctx E0
    H_cfg Sctx FreeA thread envP fz local states).
  - unfold gp_row_of; split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia].
  - exact Kctx.
  - exact G0.
  - exact SrcL.
  - exact Ni.
  - exact Iter.
  - exact Views.
  - split; [exact (gp_loadA_in settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm valid arguments attached schema facts rows index thread envP E0 Found Env PE)|].
    split; [exact (gp_storeA_in settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract zpos padw sbody source_check facts thread E0 PE)|].
    split; [exact (gp_entryA_okA settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm grid_is ids ez erest ez_head arguments attached schema contract zpos padw sbody
      source_check facts rows index thread envP E0 Found Env PE)|].
    split; [exact (gp_dup_okA settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm grid_is ids ez erest ez_head arguments attached schema zpos padw sbody source_check facts
      rows index thread envP Found Env)|].
    split; [intro a; exact (gp_ReadsA_not_Dw settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ez erest ez_head arguments attached schema contract zpos padw sbody source_check
      (thread_block thread) a Hb)|].
    split; [exact (gp_dup_layoutsA settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm valid ids ez erest ez_head arguments attached schema contract zpos padw sbody
      source_check facts rows index thread envP E0 Found Env PE)|].
    split; [exact (gp_dups_views_nodup Index64 params sbody zpos Rm padw gplan source_check)|].
    split; [exact (gp_dup_sepA settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids ez erest ez_head arguments attached schema contract zpos padw sbody source_check
      facts rows index thread envP E0 Found Env PE)|].
    split; [exact (gp_store_sepA settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract zpos padw sbody source_check facts E0 PE)|].
    split; [exact (gp_storeA_not_Dw settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids ez erest ez_head arguments attached schema contract zpos padw sbody
      source_check facts index thread E0 Found PE)|].
    exact (gp_dup_storeA settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm valid flat ids ez erest ez_head arguments attached schema contract zpos padw sbody
      source_check facts rows index thread envP E0 Found Env PE).
  - intros k m Hk Hm MC.
    exact (gp_rmemA index thread envP local fz states Found Env Act Ready Hfz Kctx Ho St0 Iter3 G0 Views k m ltac:(lia) Hm MC).
  - exact (gp_dup_readableA settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ez erest ez_head arguments attached schema contract zpos padw sbody source_check facts
      rows index thread envP E0 Found Env PE).
  - intros k v a i Hk Iv Aff Hi; cbv zeta.
    destruct (gp_agree_case settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract zpos padw sbody source_check facts v
      (gp_ts_written gplan v Iv)) as [Ga Go].
    rewrite Ga, Go.
    destruct (gp_written_bound settings grid T gplan caller params values Rm arguments attached schema contract zpos padw sbody
      source_check facts v (gp_ts_written gplan v Iv)) as [bw [dw [Bw Lw]]].
    assert (Gv : gp_galloc E0 v = view_allocation dw) by (unfold gp_galloc, gp_arg_layout; rewrite Bw, Lw; reflexivity).
    destruct (Words k v a (gp_galloc E0 v) (4 * (gp_goff E0 v + affine_value a (gp_row_of gplan (thread_block thread))
      (KA * d_of thread + Z.of_nat k)) + i) Hk Iv Aff eq_refl ltac:(lia)) as [W1 W2].
    rewrite Gv in W1, W2 |- *.
    pose proof (gp_Sa_param thread states Ho St0 v bw dw Bw Lw) as SaV.
    destruct (gp_sigA_spec thread local fz states Kctx Iter3 G0 Views (S k) ltac:(lia)) as [FaS _].
    destruct (gp_sigA_spec thread local fz states Kctx Iter3 G0 Views k ltac:(lia)) as [Fa _].
    split.
    + rewrite <- (gp_agree_cell _ _ _ _ (FaS _ SaV)), <- W1, StN; reflexivity.
    + rewrite <- (gp_agree_cell _ _ _ _ (Fa _ SaV)), W2, (gp_cell_M0_mem _ _ (gp_arg_listed v bw dw Bw Lw)).
      symmetry; exact (gp_fz_param index thread fz Found Ready Ho v bw dw _ Bw Lw).
  - intros v Iv; exact (gp_ts_not_Dw settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids ez erest ez_head arguments attached schema contract zpos padw sbody
      source_check facts (thread_block thread) v Hb Iv).
  - exact (gp_dup_sameA settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm arguments attached schema zpos padw sbody source_check facts rows index thread envP E0 Found
      Env PE).
Qed.
End SrcAZ.
