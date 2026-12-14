(** * Phase A's [srcA], part 2 (#1639 step 4): the binding and allocation conjuncts of PlanIterA2.gp_srcA.
    In PlanHyps2's Section Threads2 context, for a thread with prefix environment [envP] and a source environment
    [local] that agrees with the arguments on the parameters, with the witnesses [Etop := local],
    [Reads := gp_ReadsA] (allocations of phase A's load-only parameters), [Dw := gp_DwA b] (the block's workgroup
    copies of the duplicated kept intermediates) and [Wr := gp_WrA b] (the kept intermediates' allocations and [Dw]). *)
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
  PlanIterA2 PlanThreadA PlanFreshEnv PrefixX PlanStartX PlanThread12X PlanAssembleX PlanStep2X PlanThreadBX PlanHyps2 PlanOpen StageEnv PlanThreadA2 PlanKernelA Layout.
From Kcert.Analyses.phases Require Import SegmentRun ScalarSteps PhaseViews PlanBuild WordCells.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import TypedStorage MemoryEquivalence.
From Kcert.Forms.row_scan_stage Require Import StagedViews.
From Kcert.Spec.machine Require Import AddressBinding ThreadStep AccessEvents PhaseAdmission.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexNestForm SameIndexLoop SameGroupRegion SameGroupSlice SameGroupKeepNest.
Import ListNotations.
Open Scope Z_scope.



(** ** The duplicated views are distinct: [gpp_dupsA] numbers the inferred slices of the deduplicated kept views. *)
Lemma gp_dedup_nodup : forall l, NoDup (gp_dedup l).
Proof.
  induction l as [|x rest IH]; cbn [gp_dedup]; [constructor|].
  destruct (memb x rest) eqn:M; [exact IH|constructor; [|exact IH]].
  intro I; apply gp_dedup_sound in I.
  assert (Ex : memb x rest = true) by (unfold memb; apply existsb_exists; exists x; split; [exact I|apply Nat.eqb_refl]).
  rewrite M in Ex; discriminate.
Qed.

Lemma gp_infer_all_views : forall iw Rm Dm factsA bodyA factsB bodyB views l,
  gp_infer_all iw Rm Dm factsA bodyA factsB bodyB views = Some l ->
  (forall x, In x (map fst l) -> In x views) /\ (NoDup views -> NoDup (map fst l)).
Proof.
  intros iw Rm Dm factsA bodyA factsB bodyB views; induction views as [|v rest IH]; intros l E; cbn [gp_infer_all] in E.
  - injection E as <-; split; [intros x []|intros _; constructor].
  - destruct (gp_infer_all iw Rm Dm factsA bodyA factsB bodyB rest) as [tail|] eqn:R;
      [|destruct (gr_collect iw Rm Dm v factsB bodyB); discriminate].
    destruct (IH tail eq_refl) as [Sub ND].
    destruct (gr_collect iw Rm Dm v factsB bodyB) as [|f fs].
    + injection E as <-; split; [intros x I; right; exact (Sub x I)|intros N; inversion N; exact (ND ltac:(assumption))].
    + destruct (gr_infer _) as [sl|]; [|discriminate]; injection E as <-; cbn [map fst].
      split; [intros x [<-|I]; [left; reflexivity|right; exact (Sub x I)]|].
      intros N; inversion N as [|? ? Nv Nr]; subst; constructor; [intro I; exact (Nv (Sub v I))|exact (ND Nr)].
Qed.

Lemma gp_number_views : forall fresh i l, map ge_view (gp_number fresh i l) = map fst l.
Proof.
  intros fresh i l; revert i; induction l as [|[v [[cr cd] sz]] rest IH]; intros i; [reflexivity|].
  cbn [gp_number map fst]; rewrite IH; reflexivity.
Qed.

Lemma gp_dups_views_nodup : forall iw params body zpos Rm padw plan,
  group_pipeline_check iw params body zpos Rm padw = Some plan -> NoDup (map ge_view (gpp_dupsA plan)).
Proof.
  intros iw params body zpos Rm padw plan C; unfold group_pipeline_check in C.
  destruct (group_pipeline_extract iw params body zpos Rm) as [p|] eqn:Ex; [|discriminate].
  destruct (group_pipeline_checkb iw Rm padw p); [|discriminate]; injection C as <-.
  unfold group_pipeline_extract in Ex.
  destruct (describe_group_keep_fused body) as [F|]; [|discriminate].
  destruct (nth_error (map fst params) zpos) as [z|]; [|discriminate].
  destruct (literal_of _ (gkf_dupper F)) as [zD|]; [|discriminate].
  destruct (affine_lookup _ (gkf_lo1 F)) as [e1|]; [|discriminate].
  destruct (affine_lookup _ (gkf_lo2 F)) as [e2|]; [|discriminate].
  destruct (gr_infer _) as [zs|]; [|discriminate].
  destruct (gp_infer_all _ _ _ _ _ _ _ _) as [tsl|] eqn:Inf; [|discriminate].
  destruct (gr_redirect _ _ _ (gkf_body1 F)) as [bA n1].
  destruct (gr_redirect _ _ n1 (gkf_body2 F)) as [bB n2].
  injection Ex as <-; cbn [gpp_dupsA]; rewrite gp_number_views.
  exact (proj2 (gp_infer_all_views _ _ _ _ _ _ _ _ _ Inf) (gp_dedup_nodup _)).
Qed.


Lemma gp_position_nth : forall params id p, gp_position params id = Some p -> exists ty, nth_error params p = Some (id, ty).
Proof.
  induction params as [|[x t] rest IH]; intros id p P; cbn in P; [discriminate|].
  destruct (Nat.eqb x id) eqn:E; [apply Nat.eqb_eq in E; subst; injection P as <-; exists t; reflexivity|].
  destruct (gp_position rest id) as [q|] eqn:Q; [|discriminate]; injection P as <-; exact (IH id q Q).
Qed.

Lemma gp_nodup_map_inj : forall (A:Type) (f:A -> nat) l x y, NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A f l; induction l as [|a rest IH]; intros x y N Ix Iy E; [destruct Ix|].
  cbn [map] in N; inversion N as [|? ? Na Nr]; subst.
  destruct Ix as [<-|Ix], Iy as [<-|Iy]; [reflexivity| | |exact (IH x y Nr Ix Iy E)].
  - exfalso; apply Na; rewrite E; apply in_map; exact Iy.
  - exfalso; apply Na; rewrite <- E; apply in_map; exact Ix.
Qed.

Lemma gp_hdr_readable : forall (m n:byte_memory) a x, m a = Some x -> allocation_readable x = true ->
  memory_headers_equal m n -> exists y, n a = Some y /\ allocation_readable y = true.
Proof.
  intros m n a x Mx Rx H; specialize (H a); rewrite Mx in H.
  destruct (n a) as [y|]; [|discriminate]; assert (Hh : allocation_header x = allocation_header y) by (cbn in H; congruence).
  exists y; split; [reflexivity|].
  destruct (header_fields _ _ Hh) as [_ [_ [_ [_ [R _]]]]]; rewrite <- R; exact Rx.
Qed.

Section SrcACase.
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

Definition gp_DwA (b:Z) (a:nat) : Prop := exists e, In e dups /\ a = wgalloc b (ge_wview e).
Definition gp_WrA (b:Z) (a:nat) : Prop := (exists v, In v ts /\ a = galloc v) \/ gp_DwA b a.
Definition gp_ReadsA (a:nat) : Prop := exists v bv dv, gp_lvA gplan v = true /\ E0 v = Some bv /\
  runtime_view_layout bv = Some dv /\ a = view_allocation dv.

Lemma gp_blockA : forall index thread, nth_error threads index = Some thread -> 0 <= thread_block thread < grid.
Proof.
  intros index thread Found.
  exact (proj1 (proj2 (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found))).
Qed.

Lemma gp_ts_written : forall v, In v ts -> In v (gp_written gplan).
Proof. intros v I; unfold gp_written; apply in_or_app; left; exact I. Qed.

Lemma gp_dup_wview : forall e, In e dups -> In (ge_wview e) (gp_wviews gplan).
Proof. intros e I; right; apply in_map; exact I. Qed.

(** A parameter's allocation is never one of the block's workgroup copies. *)
Lemma gp_param_not_Dw : forall b v bv dv, 0 <= b < grid -> E0 v = Some bv -> runtime_view_layout bv = Some dv ->
  ~ gp_DwA b (view_allocation dv).
Proof.
  intros b v bv dv Hb Bv Lv [e [Ie E]].
  exact (gp_arg_not_wg settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ez erest ez_head arguments attached schema contract zpos padw sbody source_check
    v bv dv b (ge_wview e) Bv Lv Hb (gp_dup_wview e Ie) (eq_sym E)).
Qed.

Lemma gp_ts_not_Dw : forall b v, 0 <= b < grid -> In v ts -> ~ gp_DwA b (galloc v).
Proof.
  intros b v Hb Iv [e [Ie E]].
  exact (gp_wgalloc_global settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids ez erest ez_head arguments attached schema contract zpos padw sbody source_check facts b (ge_wview e) v Hb (gp_dup_wview e Ie)
    (gp_ts_written v Iv) (eq_sym E)).
Qed.

Lemma gp_ReadsA_not_Dw : forall b a, 0 <= b < grid -> gp_ReadsA a -> ~ gp_DwA b a.
Proof. intros b a Hb [v [bv [dv [_ [Bv [Lv ->]]]]]]; exact (gp_param_not_Dw b v bv dv Hb Bv Lv). Qed.

Lemma gp_ts_bound : forall v, In v ts -> exists bv dv, E0 v = Some bv /\ runtime_view_layout bv = Some dv /\
  view_allocation dv = galloc v.
Proof.
  intros v Iv.
  destruct (gp_written_bound settings grid T gplan caller params values Rm arguments attached schema contract zpos padw sbody
    source_check facts v (gp_ts_written v Iv)) as [bv [dv [Bv Lv]]].
  exists bv, dv; split; [exact Bv|split; [exact Lv|symmetry; exact (proj1 (kparam v bv dv Bv Lv))]].
Qed.

Section Thread.
Variables (index:nat) (thread:barrier_thread) (envP local:runtime_environment).
Hypothesis Found : nth_error threads index = Some thread.
Hypothesis Env : gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP.
Hypothesis PE : forall id, In id (map fst params) -> local id = E0 id.
Local Notation b := (thread_block thread).

Lemma gp_Hb : 0 <= b < grid.
Proof. exact (gp_blockA index thread Found). Qed.

Lemma gp_loadA_in : forall v, gp_lvA gplan v = true -> gr_in local gp_ReadsA v.
Proof.
  intros v L.
  destruct (gp_body_EA threads gplan T params rows grid schema Rm values arguments facts valid attached th_frame index thread envP
    Found Env v (gp_lvA_body gplan v L)) as [bv [dv [_ [Lv Bv]]]].
  exists bv, dv; split; [rewrite PE; [exact Bv|exact (gp_body_param gplan T params grid schema Rm facts v (gp_lvA_body gplan v L))]|].
  split; [exact Lv|exists v, bv, dv; auto].
Qed.

Lemma gp_storeA_in : forall v, gp_svA gplan v = true -> gr_in local (gp_WrA b) v.
Proof.
  intros v S; unfold gp_svA in S; pose proof (gp_memb_in _ _ S) as Iv.
  destruct (gp_ts_bound v Iv) as [bv [dv [Bv [Lv A]]]].
  exists bv, dv; split; [rewrite PE; [exact Bv|apply (gp_arg_param params values arguments attached); rewrite Bv; discriminate]|].
  split; [exact Lv|left; exists v; split; [exact Iv|exact A]].
Qed.

Lemma gp_storeA_not_Dw : forall v b0 dv, gp_svA gplan v = true -> local v = Some b0 -> runtime_view_layout b0 = Some dv ->
  ~ gp_DwA b (view_allocation dv).
Proof.
  intros v b0 dv S Bv Lv; unfold gp_svA in S; pose proof (gp_memb_in _ _ S) as Iv.
  destruct (gp_ts_bound v Iv) as [bv [dv' [Bv' [Lv' A]]]].
  rewrite PE in Bv by (apply (gp_arg_param params values arguments attached); rewrite Bv'; discriminate).
  exact (gp_param_not_Dw b v b0 dv gp_Hb Bv Lv).
Qed.

Local Notation r := (gp_row_of gplan b).
Local Notation d := (gp_col_of gplan b).
Local Notation N := (gpp_next gplan).

Lemma gp_EA_frame : forall id, id <> gk_lo1 N -> id <> gk_hi1 N -> EA envP thread id = envP id.
Proof.
  intros id A B; unfold gp_envA, gp_extend.
  destruct (Nat.eqb_spec id (gk_hi1 N)); [contradiction|]; destruct (Nat.eqb_spec id (gk_lo1 N)); [contradiction|reflexivity].
Qed.

Lemma gp_EA_base : forall e, In e entries ->
  EA envP thread (ge_base e) = Some (ScalarBinding (Bits Index (gp_base_of gplan b e))).
Proof.
  intros e Ie; pose proof Env as En.
  destruct En as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Bases _]]]]]]]]]]]].
  destruct (gp_env_unbound params gplan values arguments (env0 thread) attached (th_frame index thread Found) ids
    (gpf_inds _ _ _ _ _ _ facts) _ _ _ _ envP Env) as [L1 [H1 _]].
  pose proof (Bases e Ie) as Be.
  rewrite gp_EA_frame; [exact Be|intro Q; rewrite Q, L1 in Be; discriminate|intro Q; rewrite Q, H1 in Be; discriminate].
Qed.

Lemma gp_rd : 0 <= r < Rm /\ 0 <= d < gpp_D gplan.
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  pose proof gp_Hb as Hb; rewrite grid_is in Hb; unfold gp_row_of, gp_col_of.
  split; [split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|clear - Hb D0; nia]]|apply Z.mod_pos_bound; lia].
Qed.

Lemma gp_base_range : forall e, In e entries ->
  0 <= ge_base_value r d e /\ ge_base_value r d e + ge_sz e <= scalar_modulus Index64 Index.
Proof.
  intros e Ie; pose proof (proj1 (Forall_forall _ _) (gp_entries_range_of _ _ _ _ _ _ source_check) e Ie) as R; cbv beta in R.
  destruct gp_rd as [Rr Rd]; unfold ge_base_value; change (scalar_modulus Index64 Index) with (2^64).
  clear - R Rr Rd; split; nia.
Qed.

Lemma gp_copyA : forall e, In e entries -> exists dW wdom wbase,
  EA envP thread (ge_wview e) = Some (FloatingMemrefBinding Binary32 dW) /\ view_allocation dW = wgalloc b (ge_wview e) /\
  forall mode, view_at Index64 cfg (own thread) mode memory dW (ge_sz e) wdom wbase.
Proof.
  intros e Ie.
  destruct (gp_env0_entry settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized index thread Found) as [_ [_ [_ [_ Copies]]]].
  destruct (Copies e Ie) as [instance [Lookup [Bind [_ [_ [Alloc View]]]]]].
  destruct (gp_kwgalloc_thread settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized index thread e Found Ie) as [instance' [Lookup' [W _]]].
  rewrite Lookup in Lookup'; injection Lookup' as <-.
  do 3 eexists; split; [|split; [rewrite Alloc, W; reflexivity|exact View]].
  rewrite (gp_EA_outer threads gplan T params rows grid schema Rm facts index thread envP Found Env (ge_wview e)
    (in_or_app _ _ _ (or_intror (in_map _ _ _ Ie)))); exact Bind.
Qed.

Lemma gp_dups_rest : dups = erest.
Proof. destruct (gp_soundA gplan params Rm sbody zpos padw source_check) as [_ [Dp _]]; rewrite Dp, ez_head; reflexivity. Qed.
Lemma gp_entriesA_ez : gpp_entriesA gplan = [ez].
Proof. destruct (gp_soundA gplan params Rm sbody zpos padw source_check) as [Ea _]; rewrite Ea, ez_head; reflexivity. Qed.
Lemma gp_ez_is : gp_ez gplan = ez.
Proof. unfold gp_ez; rewrite ez_head; reflexivity. Qed.
Lemma gp_dup_inB : forall e, In e dups -> In e entries.
Proof. intros e I; rewrite gp_dups_rest in I; rewrite ez_head; right; exact I. Qed.

Lemma gp_wview_ez_not_dup : forall e, In e dups -> ge_wview ez <> ge_wview e.
Proof.
  intros e Ie E; pose proof wviews_distinct as W; rewrite ez_head in W; cbn [map] in W.
  inversion W as [|? ? Nw _]; apply Nw; rewrite E; apply in_map; rewrite <- gp_dups_rest; exact Ie.
Qed.

Lemma gp_svA_dup : forall e, In e dups -> gp_svA gplan (ge_view e) = true.
Proof.
  intros e Ie; unfold gp_svA, memb; apply existsb_exists; exists (ge_view e); split; [|apply Nat.eqb_refl].
  exact (gp_pass_dup_ts gplan T params grid Rm schema params sbody zpos padw source_check facts e Ie).
Qed.

(** [gr_entry_ok] for the staged entry. *)
Lemma gp_entryA_okA : forall e, In e (gpp_entriesA gplan) -> gr_entry_ok Index64 local (EA envP thread) (gp_WrA b) r d e.
Proof.
  intros e Ie; rewrite gp_entriesA_ez in Ie; destruct Ie as [<-|[]].
  assert (Iez : In ez entries) by (rewrite ez_head; left; reflexivity).
  destruct (gp_staged settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract facts) as [E [dz [az [_ [Bz [_ [Za _]]]]]]].
  pose proof (gp_ez_view _ _ _ _ _ _ _ _ _ source_check ez_head) as Vz.
  assert (Zp : In (gpp_z gplan) (map fst params)) by (apply (gp_arg_param params values arguments attached); rewrite Bz; discriminate).
  destruct (gp_copyA ez Iez) as [dW [wdom [wbase [BW [AW _]]]]].
  pose proof gp_Hb as Hb; destruct (gp_base_range ez Iez) as [R0 R1].
  exists (FloatingMemrefBinding Binary32 dz), dz, (FloatingMemrefBinding Binary32 dW), dW.
  split; [rewrite Vz, PE by exact Zp; exact Bz|split; [reflexivity|split]].
  { intros [[v [Iv Ev]]|Dw].
    - destruct (gp_z_readonly settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids ez erest ez_head arguments attached schema contract zpos padw sbody source_check facts)
        as [Ro _].
      exact (Ro v (gp_ts_written v Iv) ltac:(rewrite Za; exact Ev)).
    - exact (gp_param_not_Dw b _ _ dz Hb Bz eq_refl Dw). }
  split; [exact BW|split; [reflexivity|split]].
  { rewrite AW; intros [[v [Iv Ev]]|[e' [Ie' Ev]]].
    - apply (gp_wgalloc_global settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids ez erest ez_head arguments attached schema contract zpos padw sbody source_check facts
        b (ge_wview ez) v Hb ltac:(left; rewrite gp_ez_is; reflexivity) (gp_ts_written v Iv) Ev).
    - destruct (gp_wgalloc_injective settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ez erest ez_head zpos padw sbody source_check b b (ge_wview ez) (ge_wview e')
        Hb Hb ltac:(left; rewrite gp_ez_is; reflexivity) (gp_dup_wview e' Ie') Ev) as [_ Ew].
      exact (gp_wview_ez_not_dup e' Ie' Ew). }
  split; [rewrite (gp_EA_base ez Iez); reflexivity|split; [exact R0|exact R1]].
Qed.

(** [gr_dup_ok] for the duplicated kept intermediates. *)
Lemma gp_dup_okA : forall e, In e dups -> gr_dup_ok Index64 (gp_svA gplan) (EA envP thread) (gp_WrA b) r d (gp_DwA b) e.
Proof.
  intros e Ie; pose proof (gp_dup_inB e Ie) as IeB.
  destruct (gp_copyA e IeB) as [dW [wdom [wbase [BW [AW _]]]]]; destruct (gp_base_range e IeB) as [R0 R1].
  split; [exact (gp_svA_dup e Ie)|].
  exists (FloatingMemrefBinding Binary32 dW), dW.
  assert (Dw : gp_DwA b (view_allocation dW)) by (exists e; split; [exact Ie|exact AW]).
  split; [exact BW|split; [reflexivity|split; [exact Dw|split; [right; exact Dw|]]]].
  split; [rewrite (gp_EA_base e IeB); reflexivity|split; [exact R0|exact R1]].
Qed.

Lemma gp_dup_T : forall e, In e dups -> exists bT dT, local (ge_view e) = Some bT /\ E0 (ge_view e) = Some bT /\
  runtime_view_layout bT = Some dT /\ view_allocation dT = galloc (ge_view e).
Proof.
  intros e Ie.
  pose proof (gp_pass_dup_ts gplan T params grid Rm schema params sbody zpos padw source_check facts e Ie) as It.
  destruct (gp_ts_bound _ It) as [bT [dT [BT [LT AT]]]].
  exists bT, dT; split; [rewrite PE; [exact BT|exact (gp_pass_dup_param gplan T params grid Rm schema params sbody zpos padw
    source_check facts e Ie)]|split; [exact BT|split; [exact LT|exact AT]]].
Qed.

Lemma gp_dup_layoutsA : forall e, In e dups ->
  exists bT dT bW dW, local (ge_view e) = Some bT /\ runtime_view_layout bT = Some dT /\ view_strides dT = [1] /\
    ~ gp_DwA b (view_allocation dT) /\ EA envP thread (ge_wview e) = Some bW /\ runtime_view_layout bW = Some dW /\
    view_strides dW = [1].
Proof.
  intros e Ie; destruct (gp_dup_T e Ie) as [bT [dT [LB [BT [LT _]]]]].
  destruct (gp_unit_stride_environment Index64 params values arguments (ge_view e) bT valid attached
    (gpf_unit _ _ _ _ _ _ facts e Ie) BT) as [dT' [LT' ST]]; rewrite LT in LT'; injection LT' as <-.
  destruct (gp_copyA e (gp_dup_inB e Ie)) as [dW [wdom [wbase [BW [_ View]]]]].
  destruct (View ReadAccess) as [a [Ready _]]; destruct (ready_flat _ _ _ _ _ _ _ _ Ready) as [_ [_ [_ SW]]].
  exists bT, dT, (FloatingMemrefBinding Binary32 dW), dW.
  split; [exact LB|split; [exact LT|split; [exact ST|split; [exact (gp_param_not_Dw b _ _ _ gp_Hb BT LT)|]]]].
  split; [exact BW|split; [reflexivity|exact SW]].
Qed.

Lemma gp_dup_sepA : forall e e' a a', In e dups -> In e' dups -> ge_view e <> ge_view e' ->
  (dup_alloc_T local e a -> dup_alloc_T local e' a' -> a <> a') /\
  (dup_alloc_W (EA envP thread) e a -> dup_alloc_W (EA envP thread) e' a' -> a <> a').
Proof.
  intros e e' a a' Ie Ie' Ne; split.
  - intros [b1 [d1 [B1 [L1 A1]]]] [b2 [d2 [B2 [L2 A2]]]] Ea.
    destruct (gp_dup_T e Ie) as [bT [dT [LB [_ [LT AT]]]]]; destruct (gp_dup_T e' Ie') as [bT' [dT' [LB' [_ [LT' AT']]]]].
    rewrite LB in B1; injection B1 as <-; rewrite LT in L1; injection L1 as <-.
    rewrite LB' in B2; injection B2 as <-; rewrite LT' in L2; injection L2 as <-.
    apply Ne; apply (gp_galloc_injective settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract facts);
      [exact (gp_ts_written _ (gp_pass_dup_ts gplan T params grid Rm schema params sbody zpos padw source_check facts e Ie))
      |exact (gp_ts_written _ (gp_pass_dup_ts gplan T params grid Rm schema params sbody zpos padw source_check facts e' Ie'))|].
    rewrite <- AT, <- AT', A1, A2; exact Ea.
  - intros [b1 [d1 [B1 [L1 A1]]]] [b2 [d2 [B2 [L2 A2]]]] Ea.
    destruct (gp_copyA e (gp_dup_inB e Ie)) as [dW [_ [_ [BW [AW _]]]]].
    destruct (gp_copyA e' (gp_dup_inB e' Ie')) as [dW' [_ [_ [BW' [AW' _]]]]].
    rewrite BW in B1; injection B1 as <-; injection L1 as <-.
    rewrite BW' in B2; injection B2 as <-; injection L2 as <-.
    rewrite <- A1, <- A2, AW, AW' in Ea.
    destruct (gp_wgalloc_injective settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ez erest ez_head zpos padw sbody source_check b b (ge_wview e) (ge_wview e')
      gp_Hb gp_Hb (gp_dup_wview e Ie) (gp_dup_wview e' Ie') Ea) as [_ Ew].
    apply Ne; f_equal; exact (gp_nodup_map_inj _ ge_wview entries e e' wviews_distinct (gp_dup_inB e Ie) (gp_dup_inB e' Ie') Ew).
Qed.

Lemma gp_store_sepA : forall v e a b0 dv, gp_svA gplan v = true -> gr_dfind dups v = None -> In e dups ->
  local v = Some b0 -> runtime_view_layout b0 = Some dv -> dup_alloc_T local e a -> view_allocation dv <> a.
Proof.
  intros v e a b0 dv S Nf Ie Bv Lv [b1 [d1 [B1 [L1 A1]]]] Ea.
  unfold gp_svA in S; pose proof (gp_memb_in _ _ S) as Iv.
  destruct (gp_ts_bound v Iv) as [bv [dv' [Bv' [Lv' Av]]]].
  rewrite PE in Bv by (apply (gp_arg_param params values arguments attached); rewrite Bv'; discriminate).
  rewrite Bv' in Bv; injection Bv as <-; rewrite Lv' in Lv; injection Lv as <-.
  destruct (gp_dup_T e Ie) as [bT [dT [LB [_ [LT AT]]]]].
  rewrite LB in B1; injection B1 as <-; rewrite LT in L1; injection L1 as <-.
  assert (Q : v = ge_view e).
  { apply (gp_galloc_injective settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized Rm ids arguments attached schema contract facts);
      [exact (gp_ts_written v Iv)
      |exact (gp_ts_written _ (gp_pass_dup_ts gplan T params grid Rm schema params sbody zpos padw source_check facts e Ie))|].
    rewrite <- Av, <- AT, Ea, A1; reflexivity. }
  unfold gr_dfind in Nf; pose proof (find_none _ _ Nf e Ie) as Fe; cbv beta in Fe.
  rewrite Q, Nat.eqb_refl in Fe; discriminate.
Qed.

Lemma gp_dup_sameA : forall e, In e dups -> EA envP thread (ge_view e) = local (ge_view e).
Proof.
  intros e Ie; pose proof (gp_pass_dup_param gplan T params grid Rm schema params sbody zpos padw source_check facts e Ie) as Vp.
  rewrite PE by exact Vp.
  exact (gp_param_E0 threads gplan T params rows grid schema Rm arguments facts (th_frame) index thread envP Found Env _ Vp).
Qed.

Lemma gp_dup_readableA : forall m, memory_headers_equal memory m -> dup_readable dups local (EA envP thread) m.
Proof.
  intros m H e Ie a [[bT [dT [B [L A]]]]|[bW [dW [B [L A]]]]]; subst a.
  - destruct (gp_contract_check_sound Index64 cfg (map snd params) schema values caller params gplan contract
      (gpf_contract _ _ _ _ _ _ facts)) as [Rd _].
    destruct (Rd e Ie) as [p [view [x [Pos [AV [LM RX]]]]]].
    rewrite PE in B by exact (gp_pass_dup_param gplan T params grid Rm schema params sbody zpos padw source_check facts e Ie).
    rewrite (gp_argument_lookup params values arguments _ p attached Pos) in B.
    unfold argument_view in AV; rewrite B in AV.
    assert (Vd : view = dT) by (destruct bT; cbn in AV, L; try discriminate; congruence).
    subst view.
    exact (gp_hdr_readable memory m _ x (gp_caller_kept settings caller instances declarations capabilities body params values
      initial initialized _ _ LM) RX H).
  - destruct (gp_copyA e (gp_dup_inB e Ie)) as [dW' [wdom [wbase [BW [_ View]]]]].
    rewrite BW in B; injection B as <-; injection L as <-.
    destruct (View ReadAccess) as [x [Ready _]].
    exact (gp_hdr_readable memory m _ x (ready_found _ _ _ _ _ _ _ _ Ready) (ready_permission _ _ _ _ _ _ _ _ Ready) H).
Qed.

(** [DupStore]: every value stored to a duplicated intermediate is a valid FP32 word, so the same store into the
    block's workgroup copy succeeds in any memory with the initial headers. *)
Lemma gp_dup_storeA : forall e m bT argsT v mT m' t, In e dups -> local (ge_view e) = Some bT ->
  eval_runtime_memref_store Index64 cfg (own thread) m bT argsT v = Returned mT -> 0 <= t < ge_sz e -> hdr_ok memory m' ->
  exists bW m'', EA envP thread (ge_wview e) = Some bW /\
    eval_runtime_memref_store Index64 cfg (own thread) m' bW [Bits Index t] v = Returned m''.
Proof.
  intros e m bT argsT v mT m' t Ie LBT St Ht Hm.
  destruct (gp_dup_T e Ie) as [bT' [dT [LB [BT [LT _]]]]]; rewrite LB in LBT; injection LBT as ->.
  destruct (gp_contract_check_sound Index64 cfg (map snd params) schema values caller params gplan contract
    (gpf_contract _ _ _ _ _ _ facts)) as [Rd _].
  destruct (Rd e Ie) as [p [_ [_ [Pos _]]]].
  destruct (gp_position_nth params _ p Pos) as [ty Np].
  assert (Nt : nth_error (map snd params) p = Some ty) by (rewrite nth_error_map, Np; reflexivity).
  pose proof BT as Nv; rewrite (gp_argument_lookup params values arguments _ p attached Pos) in Nv.
  pose proof (forall2_nth _ _ _ _ _ p ty bT valid Nt Nv) as Chk; cbv beta in Chk.
  pose proof (flat _ (nth_error_In _ _ Np)) as Fl; cbn [snd] in Fl.
  assert (Fm : bT = FloatingMemrefBinding Binary32 dT).
  { destruct ty as [s|c|f|f c]; cbn in Fl; try discriminate.
    - destruct bT; cbn in Chk, LT; discriminate.
    - destruct f; cbn in Fl; try discriminate; destruct bT as [?|?|?|f' d']; cbn in Chk, LT; try discriminate.
      destruct f'; cbn in Chk; try discriminate; congruence. }
  subst bT.
  unfold eval_runtime_memref_store, traced_runtime_memref_store in St.
  destruct (runtime_view_check (FloatingMemrefBinding Binary32 dT)); [|discriminate].
  cbn [runtime_view_layout] in St.
  destruct v as [?|?|[f raw|?]|? ?]; cbn [runtime_store_value] in St; try discriminate.
  destruct (floating_format_eqb f Binary32 && floating_raw_validb f raw) eqn:Ok; [|discriminate].
  apply andb_true_iff in Ok as [Ef Raw].
  destruct f; cbn in Ef; try discriminate.
  destruct (gp_copyA e (gp_dup_inB e Ie)) as [dW [wdom [wbase [BW [_ View]]]]].
  assert (Hm' : memory_headers_equal memory m') by (intro id; symmetry; exact (Hm id)).
  destruct (view_at_headers _ _ _ _ _ _ _ _ _ _ (View WriteAccess) Hm') as [x [Ready _]].
  assert (Wf : value_wfb Index64 (Bits (Integer W32) raw) = true).
  { unfold floating_raw_validb in Raw; apply andb_true_iff in Raw as [A B]; unfold value_wfb; rewrite A; exact B. }
  eexists; eexists; split; [exact BW|].
  unfold eval_runtime_memref_store; rewrite (flat_traced_store Index64 cfg (own thread) m' dW (ge_sz e) x t raw Ready Ht Raw Wf).
  reflexivity.
Qed.
End Thread.
End SrcACase.
