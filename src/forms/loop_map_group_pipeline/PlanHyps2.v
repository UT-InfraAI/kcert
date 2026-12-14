(** * Plan.v's hypotheses for the kernel instantiation, part 2 (#1639 step 3b; STATUS "PlanHyps agent").
    PlanHyps.v's [Section Threads] context plus the caller's attached arguments, input contract and pass facts.
    Proves PlanStart0's per-thread hypotheses [th_env], [th_z], [th_src] (with [zalloc := gp_kgalloc initial z],
    [zoff := 0]), the globals [z_readonly], [entries_range], [copy_distinct], and Plan.v's pool and ownership facts
    for [gp_kgalloc]/[gp_kgoff]/[gp_kwgalloc] (StageWorkgroup.v). *)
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
  PlanIterA2 PlanThreadA PlanFreshEnv PrefixX PlanStartX PlanThread12X PlanAssembleX PlanStep2X PlanThreadBX PlanStep1X.
From Kcert.Analyses.phases Require Import SegmentRun ScalarSteps PhaseViews PlanBuild WordCells.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import TypedStorage.
From Kcert.Forms.row_scan_stage Require Import StagedViews.
From Kcert.Spec.machine Require Import AddressBinding ThreadStep AccessEvents PhaseAdmission.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_entries_range_of : forall params body zpos Rm padw plan,
  group_pipeline_check Index64 params body zpos Rm padw=Some plan ->
  Forall (fun e => 0<=ge_cr e /\ 0<=ge_cd e /\ 0<ge_sz e /\ ge_cr e*Rm+ge_cd e*gpp_D plan+ge_sz e<=2^63) (gpp_entriesB plan).
Proof.
  intros params body zpos Rm padw plan C.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ C) as [_ [_ [_ [R _]]]];exact R.
Qed.

Lemma gp_arg_in_values : forall params values arguments id b, attach_arguments params values=Returned arguments ->
  argument_environment arguments id=Some b -> In b values.
Proof.
  induction params as [|[x ty] rest IH];intros values arguments id b Attach Found.
  - destruct values;cbn [attach_arguments] in Attach;[injection Attach as <-;discriminate|discriminate].
  - destruct values as [|v later];[discriminate|].
    cbn [attach_arguments] in Attach.
    destruct (attach_arguments rest later) as [args'| | | |] eqn:A';cbn [bind_execution] in Attach;try discriminate.
    injection Attach as <-;unfold argument_environment in Found;cbn [lookup_argument argument_identity argument_binding] in Found.
    destruct (Nat.eqb id x);[injection Found as <-;left;reflexivity|right;exact (IH later args' id b A' Found)].
Qed.

Lemma gp_nodup_map_inj : forall {A B} (f:A -> B) l x y,NoDup (map f l) -> In x l -> In y l -> f x=f y -> x=y.
Proof.
  intros A B f l;induction l as [|a l IH];intros x y Nd Ix Iy E;[destruct Ix|].
  cbn [map] in Nd;apply NoDup_cons_iff in Nd as [Na Nd].
  destruct Ix as [<-|Ix];destruct Iy as [<-|Iy];[reflexivity| | |exact (IH x y Nd Ix Iy E)];exfalso;apply Na.
  - rewrite E;apply in_map;exact Iy.
  - rewrite <-E;apply in_map;exact Ix.
Qed.

(** The kernel's fuel: phase 0, and phases A/B with segments of at most [gp_seg_bound (3 * sfuel)] steps
    (PlanSegLen; only reasoned about, never computed). *)
Definition gp_kfuel (plan:group_pipeline_plan) (T:Z) (sfuel:nat) : nat :=
  let L := gp_seg_bound (3 * sfuel) in
  Nat.max (gp_phase0_len plan T) (Nat.max (Z.to_nat (gpp_KA plan) * (L + 1) + 3) (Z.to_nat (gpp_KB plan) * (L + 1) + 4)).

(** A staged view is ready for loads in any memory that keeps its allocation. *)
Lemma gp_staged_view_at : forall iw cfg owner mem1 mem2 dz E az,
  gp_staged_facts iw cfg mem1 dz E az -> mem2 (view_allocation dz) = Some az -> config_alignment cfg Store32 = 4 ->
  view_at iw cfg owner ReadAccess mem2 dz E GlobalDomain (allocation_base az).
Proof.
  intros iw cfg owner mem1 mem2 dz E az F Found Align.
  exists az; split; [|split; [exact (gs_global _ _ _ _ _ _ F)|reflexivity]].
  pose proof (gs_admit _ _ _ _ _ _ F) as Ad.
  constructor; try exact Found.
  - exact (gs_flat _ _ _ _ _ _ F).
  - unfold admit_descriptor in *; destruct (descriptor_shape_check iw dz); [|discriminate].
    rewrite (gs_found _ _ _ _ _ _ F) in Ad; rewrite Found; exact Ad.
  - exact (gs_live _ _ _ _ _ _ F).
  - rewrite (gs_global _ _ _ _ _ _ F); exact I.
  - exact (gs_readable _ _ _ _ _ _ F).
  - exact Align.
  - exact (gs_base _ _ _ _ _ _ F).
  - exact (gs_extent _ _ _ _ _ _ F).
Qed.

Section Threads2.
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

Lemma gp_frame0 : forall index thread,nth_error threads index=Some thread ->
  forall id,~In id (map ge_wview entries) -> env0 thread id=argument_environment arguments id.
Proof.
  intros index thread Found id Out.
  destruct (entry_of index thread Found) as [arguments' [env [Attached [State [_ [_ [Frame _]]]]]]].
  rewrite attached in Attached;injection Attached as <-.
  assert (E:env0 thread=env) by (unfold coalesced_entry_environment;rewrite State;reflexivity).
  rewrite E;exact (Frame id Out).
Qed.

Lemma gp_param_not_copy : forall id,In id (map fst params) -> ~In id (map ge_wview entries).
Proof. intros id I J;unfold gp_all_ids in ids;exact (gp_nodup_disj _ _ id ids I (in_or_app _ _ _ (or_introl J))). Qed.

Lemma gp_arg_param : forall id,argument_environment arguments id<>None -> In id (map fst params).
Proof.
  intros id S;destruct (in_dec Nat.eq_dec id (map fst params)) as [I|Nn];[exact I|].
  exfalso;exact (S (gp_args_none params values arguments id attached Nn)).
Qed.

(** PlanStart0's [th_env]. *)
Theorem gp_th_env : forall index thread,nth_error threads index=Some thread ->
  gp_holds Index64 (env0 thread) (map gp_param_static params) /\
  env0 thread (gkf_upper (gpp_F gplan))=Some (ScalarBinding (Bits Index rows)) /\
  (forall id,In id (gp_prefix_ids gplan Index64) -> env0 thread id=None) /\
  (forall x,In x [gk_e N;gk_g N;gk_v N] -> env0 thread x=None /\ ~In x (gp_prefix_ids gplan Index64)).
Proof.
  intros index thread Found.
  pose proof (gp_frame0 index thread Found) as Frame.
  split;[|split;[|split]].
  - apply (gp_holds_preserve Index64 (argument_environment arguments));[exact (gp_params_hold params values arguments valid attached)|].
    intros id S;apply Frame,gp_param_not_copy,gp_arg_param;exact S.
  - rewrite Frame;[exact row_bound|apply gp_param_not_copy,gp_arg_param;rewrite row_bound;discriminate].
  - exact (gp_prefix_fresh params gplan values arguments (env0 thread) attached Frame ids).
  - exact (gp_copy_fresh params gplan values arguments (env0 thread) attached Frame ids).
Qed.

(** PlanStart0's [th_src] with [E0 := argument_environment arguments]. *)
Theorem gp_th_src : forall index thread,nth_error threads index=Some thread ->
  gp_src_env (argument_environment arguments) (env0 thread).
Proof.
  intros index thread Found;exact (gp_src_env_entry params gplan values arguments (env0 thread) attached (gp_frame0 index thread Found) ids).
Qed.

Lemma gp_threads_nonempty : threads<>[].
Proof.
  intros E;destruct (gp_pool_cover grid T grid_positive width_positive threads order 0 0 ltac:(lia) ltac:(lia))
    as [ix [thread [Found _]]];rewrite E in Found;destruct ix;discriminate.
Qed.

Lemma gp_kgalloc_param : forall w b d,argument_environment arguments w=Some b -> runtime_view_layout b=Some d ->
  galloc w=view_allocation d /\ gp_kgoff initial w=view_offset d.
Proof.
  intros w b d Bw Lw.
  assert (Out:~In w (map ge_wview entries)) by (apply gp_param_not_copy,gp_arg_param;rewrite Bw;discriminate).
  destruct (gp_kgalloc_frame settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes
    caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized
    gp_threads_nonempty arguments attached w Out) as [A O].
  unfold gp_env_layout in A,O;rewrite Bw,Lw in A,O;split;assumption.
Qed.

(** The staged input in every thread (PlanStart0's [th_z], [zalloc := gp_kgalloc initial z]). *)
Lemma gp_staged : exists E dz az,gp_param_flat params (gpp_z gplan)=Some E /\
  argument_environment arguments (gpp_z gplan)=Some (FloatingMemrefBinding Binary32 dz) /\
  gp_staged_facts Index64 cfg (listed_memory caller) dz E az /\ zalloc=view_allocation dz /\
  memory (view_allocation dz)=Some az.
Proof.
  destruct (gp_staged_input_facts Index64 cfg schema params values caller arguments gplan contract attached
    (gpf_staged _ _ _ _ _ _ facts)) as [E [dz [az [Flat [Bz St]]]]].
  exists E,dz,az;split;[exact Flat|split;[exact Bz|split;[exact St|split]]].
  - exact (proj1 (gp_kgalloc_param _ _ dz Bz eq_refl)).
  - exact (gp_caller_kept settings caller instances declarations capabilities body params values initial initialized _ _
      (gs_found _ _ _ _ _ _ St)).
Qed.

Theorem gp_th_z : forall index thread,nth_error threads index=Some thread ->
  exists dz Ez zdom zbase,env0 thread (gpp_z gplan)=Some (FloatingMemrefBinding Binary32 dz) /\
    view_allocation dz=zalloc /\ view_at Index64 cfg (own thread) ReadAccess memory dz Ez zdom zbase /\
    gp_base_of gplan (thread_block thread) ez+ge_sz ez<=Ez /\ Ez+T<2^62 /\
    (forall i,gp_base_of gplan (thread_block thread) ez<=i<gp_base_of gplan (thread_block thread) ez+ge_sz ez ->
       exists bytes,word_at memory zalloc i bytes).
Proof.
  intros index thread Found.
  destruct gp_staged as [E [dz [az [Flat [Bz [St [Za Kept]]]]]]].
  assert (Zp:In (gpp_z gplan) (map fst params)) by (apply gp_arg_param;rewrite Bz;discriminate).
  destruct (gp_copy_extent_sound params gplan Rm ez erest (gpf_extent _ _ _ _ _ _ facts) ez_head) as [E' [Flat' Ext]].
  rewrite (gp_ez_view _ _ _ _ _ _ _ _ _ source_check ez_head),Flat in Flat';injection Flat' as <-.
  destruct (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found) as [_ [Rb _]].
  rewrite grid_is in Rb.
  pose proof (gs_extent _ _ _ _ _ _ St) as Half;change (scalar_half Index64 Index) with (2^63) in Half.
  destruct (gpf_threads _ _ _ _ _ _ facts) as [Th _].
  assert (Iez:In ez entries) by (rewrite ez_head;left;reflexivity).
  pose proof (proj1 (Forall_forall _ _) (gp_entries_range_of _ _ _ _ _ _ source_check) ez Iez) as Rz;cbv beta in Rz.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  set (b:=thread_block thread) in *.
  assert (Rr:0<=b/gpp_D gplan<Rm) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[lia|clear - Rb D0;nia]]).
  assert (Rd:0<=b mod gpp_D gplan<gpp_D gplan) by (apply Z.mod_pos_bound;lia).
  assert (Last:0<=ge_cr ez*(b/gpp_D gplan)+ge_cd ez*(b mod gpp_D gplan)+(ge_sz ez-1)<E) by (apply Ext;lia).
  assert (First:0<=ge_cr ez*(b/gpp_D gplan)+ge_cd ez*(b mod gpp_D gplan)+0<E) by (apply Ext;lia).
  exists dz,E,GlobalDomain,(allocation_base az).
  split;[rewrite (gp_frame0 index thread Found _ (gp_param_not_copy _ Zp));exact Bz|].
  split;[symmetry;exact Za|].
  split;[exact (gp_staged_view_at _ _ _ _ _ _ _ _ St Kept alignment)|].
  unfold gp_base_of,gp_row_of,gp_col_of.
  split;[lia|split;[lia|]].
  intros i Ri;exists (word_bytes az i);rewrite Za.
  exact (gp_staged_word _ _ _ _ _ _ _ i St Kept ltac:(lia)).
Qed.

(** Allocations: the caller's argument views are global allocations of the initial memory; the workgroup copies
    are not. *)
Lemma gp_arg_global : forall w b d,argument_environment arguments w=Some b -> runtime_view_layout b=Some d ->
  exists a,memory (view_allocation d)=Some a /\ allocation_domain a=GlobalDomain.
Proof.
  intros w b d Bw Lw.
  pose proof (gp_arg_in_values params values arguments w b attached Bw) as Ib.
  destruct contract as [_ [_ [_ [Callers _]]]];rewrite Forall_forall in Callers.
  pose proof (Callers b Ib) as Vb.
  assert (Cv:exists a,listed_memory caller (view_allocation d)=Some a).
  { destruct b;cbn [runtime_view_layout] in Lw;try discriminate;injection Lw as <-;cbn [caller_binding_valid] in Vb;
      destruct Vb as [_ [_ [a [Fa _]]]];exists a;exact Fa. }
  destruct Cv as [a Fa];exists a;split.
  - exact (gp_caller_kept settings caller instances declarations capabilities body params values initial initialized _ _ Fa).
  - destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ initialized) as [Globals _].
    exact (checked_caller_global _ _ _ Globals Fa).
Qed.

Lemma gp_wviews_in : forall w,In w (gp_wviews gplan) -> In w (map ge_wview entries).
Proof.
  intros w Iw.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [Dups _]]].
  unfold gp_wviews,gp_ez in Iw;rewrite Dups,ez_head in Iw;rewrite ez_head;cbn [skipn] in Iw;exact Iw.
Qed.

Lemma gp_wg_local : forall b w,0<=b<grid -> In w (gp_wviews gplan) ->
  exists a,memory (wgalloc b w)=Some a /\ allocation_domain a<>GlobalDomain.
Proof.
  intros b w Hb Iw;apply gp_wviews_in,in_map_iff in Iw;destruct Iw as [e [<- Ie]].
  exact (gp_kwgalloc_domain settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes
    caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized
    b e Hb Ie).
Qed.

Lemma gp_arg_not_wg : forall v bv dv b w,argument_environment arguments v=Some bv -> runtime_view_layout bv=Some dv ->
  0<=b<grid -> In w (gp_wviews gplan) -> wgalloc b w<>view_allocation dv.
Proof.
  intros v bv dv b w Bv Lv Hb Iw E.
  destruct (gp_arg_global v bv dv Bv Lv) as [a [Fa Ga]];destruct (gp_wg_local b w Hb Iw) as [a' [Fa' Ga']].
  rewrite E,Fa in Fa';injection Fa' as <-;exact (Ga' Ga).
Qed.

(** The contract's separation for the concrete global maps. *)
Lemma gp_kgalloc_sep : forall w v,In w (gp_written gplan) -> In v (gp_accessed gplan) -> v<>w -> galloc w<>galloc v.
Proof.
  intros w v Iw Iv Ne E.
  destruct (gp_contract_check_sound _ _ _ _ _ _ _ _ contract (gpf_contract _ _ _ _ _ _ facts)) as [_ Sep].
  destruct (Sep w v Iw Iv Ne) as [p [q [lv [rv [Pw [Pv [Lw [Lv Diff]]]]]]]].
  destruct (gp_separated_environment params values arguments w v p q lv rv attached Pw Pv Lw Lv Diff)
    as [bw [bv [dw [dv [Ew [Ev [Lw' [Lv' Dd]]]]]]]].
  apply Dd;rewrite <-(proj1 (gp_kgalloc_param w bw dw Ew Lw')),<-(proj1 (gp_kgalloc_param v bv dv Ev Lv'));exact E.
Qed.

Lemma gp_written_bound : forall v,In v (gp_written gplan) -> exists bv dv,
  argument_environment arguments v=Some bv /\ runtime_view_layout bv=Some dv.
Proof.
  intros v Iv.
  destruct (gp_contract_check_sound _ _ _ _ _ _ _ _ contract (gpf_contract _ _ _ _ _ _ facts)) as [_ Sep].
  destruct (gp_check_views _ _ _ _ _ _ _ source_check) as [Zw _].
  assert (Iz:In (gpp_z gplan) (gp_accessed gplan)) by (unfold gp_accessed;apply gp_dedup_in;left;reflexivity).
  assert (Ne:gpp_z gplan<>v) by (intros E;apply Zw;rewrite E;exact Iv).
  destruct (Sep v (gpp_z gplan) Iv Iz Ne) as [p [q [lv [rv [Pw [Pv [Lw [Lv Diff]]]]]]]].
  destruct (gp_separated_environment params values arguments v (gpp_z gplan) p q lv rv attached Pw Pv Lw Lv Diff)
    as [bw [bv [dw [dv [Ew [_ [Lw' _]]]]]]].
  exists bw,dw;split;assumption.
Qed.

(** PlanKernel's [galloc_injective], [wgalloc_global]; PlanStart0's [z_readonly]. *)
Theorem gp_galloc_injective : forall v v',In v (gp_written gplan) -> In v' (gp_written gplan) -> galloc v=galloc v' -> v=v'.
Proof.
  intros v v' Iv Iv' E;destruct (Nat.eq_dec v' v) as [<-|Ne];[reflexivity|exfalso].
  assert (Ia:In v' (gp_accessed gplan)) by (unfold gp_accessed;apply gp_dedup_in;right;apply in_or_app;left;exact Iv').
  exact (gp_kgalloc_sep v v' Iv Ia Ne E).
Qed.

Theorem gp_wgalloc_global : forall b w v,0<=b<grid -> In w (gp_wviews gplan) -> In v (gp_written gplan) -> wgalloc b w<>galloc v.
Proof.
  intros b w v Hb Iw Iv;destruct (gp_written_bound v Iv) as [bv [dv [Bv Lv]]].
  rewrite (proj1 (gp_kgalloc_param v bv dv Bv Lv));exact (gp_arg_not_wg v bv dv b w Bv Lv Hb Iw).
Qed.

Theorem gp_z_readonly : gp_kreadonly gplan galloc wgalloc grid zalloc.
Proof.
  destruct gp_staged as [E [dz [az [_ [Bz [_ [Za _]]]]]]].
  destruct (gp_check_views _ _ _ _ _ _ _ source_check) as [Zw _].
  split.
  - intros v Iv E'.
    assert (Iz:In (gpp_z gplan) (gp_accessed gplan)) by (unfold gp_accessed;apply gp_dedup_in;left;reflexivity).
    assert (Ne:gpp_z gplan<>v) by (intros Q;apply Zw;rewrite Q;exact Iv).
    exact (gp_kgalloc_sep v (gpp_z gplan) Iv Iz Ne (eq_sym E')).
  - intros b w Hb Iw E';rewrite Za in E'.
    exact (gp_arg_not_wg (gpp_z gplan) _ dz b w Bz eq_refl Hb Iw (eq_sym E')).
Qed.

(** PlanKernel's [wgalloc_injective]: the copies of distinct (block, copy) pairs are distinct scratch reservations. *)
Lemma gp_wg_instance : forall b e,0<=b<grid -> In e entries -> exists instance,In instance instances /\
  wgalloc b (ge_wview e)=scratch_identity (instance_reservation instance) /\
  memory (scratch_identity (instance_reservation instance))=Some (scratch_allocation (instance_reservation instance)) /\
  scratch_domain (scratch_owner_id (instance_reservation instance))=WorkgroupDomain (Z.to_N b) /\
  instance_declaration instance=ge_wview e.
Proof.
  intros b e Hb Ie.
  destruct (gp_pool_cover grid T grid_positive width_positive threads order b 0 Hb ltac:(lia)) as [index [thread [Found [TB _]]]].
  destruct (gp_kwgalloc_thread settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes
    caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized
    index thread e Found Ie) as [instance [Lookup [W Scratch]]].
  destruct (entry_of index thread Found) as [arguments' [env [_ [_ [_ [_ [_ Copies]]]]]]].
  destruct (Copies e Ie) as [instance' [Lookup' [_ [_ [Domain _]]]]].
  rewrite Lookup in Lookup';injection Lookup' as <-.
  destruct (lookup_instance_in _ _ _ Lookup) as [Inside Key].
  exists instance;split;[exact Inside|split;[rewrite <-TB;exact W|split;[exact Scratch|split;[rewrite <-TB;exact Domain|]]]].
  unfold instance_key,attribution_key in Key;injection Key as Decl _;rewrite Decl;reflexivity.
Qed.

Theorem gp_wgalloc_injective : forall b b' w w',0<=b<grid -> 0<=b'<grid -> In w (gp_wviews gplan) -> In w' (gp_wviews gplan) ->
  wgalloc b w=wgalloc b' w' -> b=b' /\ w=w'.
Proof.
  intros b b' w w' Hb Hb' Iw Iw' E.
  apply gp_wviews_in,in_map_iff in Iw;destruct Iw as [e [<- Ie]].
  apply gp_wviews_in,in_map_iff in Iw';destruct Iw' as [e' [<- Ie']].
  destruct (gp_wg_instance b e Hb Ie) as [i [Ii [Wi [Si [Di Ki]]]]].
  destruct (gp_wg_instance b' e' Hb' Ie') as [i' [Ii' [Wi' [Si' [Di' Ki']]]]].
  rewrite Wi,Wi' in E.
  assert (Same:i=i').
  { destruct (gp_initial_origin settings caller instances declarations capabilities body params values initial initialized)
      as [Extension _].
    destruct (check_finite_memory_sound _ _ Extension) as [Nd _].
    unfold extended_entries,invocation_reservations in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
    rewrite !map_map in Nd;exact (gp_nodup_map_inj _ _ _ _ Nd Ii Ii' E). }
  subst i';split.
  - rewrite Di in Di';injection Di' as Bb;lia.
  - rewrite <-Ki,<-Ki';reflexivity.
Qed.

(** PlanStart0's [copy_distinct], [wgoff_ez]-free globals and Plan.v's pool facts. *)
Theorem gp_copy_distinct_hyp : gk_e N<>gk_g N /\ gk_e N<>gk_v N /\ gk_g N<>gk_v N /\
  gpp_z gplan<>gk_g N /\ gpp_z gplan<>gk_v N /\ gpp_z gplan<>gk_e N /\
  ge_wview ez<>gk_g N /\ ge_wview ez<>gk_v N /\ ge_wview ez<>gk_e N /\
  ge_base ez<>gk_e N /\ ge_base ez<>gk_g N /\ ge_base ez<>gk_v N.
Proof.
  destruct (gp_pool_cover grid T grid_positive width_positive threads order 0 0 ltac:(lia) ltac:(lia)) as [index [thread [Found _]]].
  destruct (gp_th_z index thread Found) as [dz [_ [_ [_ [Bz _]]]]].
  destruct (gp_th_w settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes
    caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized
    ez erest ez_head index thread Found) as [dW [_ [_ [Bw _]]]].
  exact (gp_copy_distinct params gplan values arguments (env0 thread) attached (gp_frame0 index thread Found) ids ez erest _ _
    ez_head Bz Bw).
Qed.

Theorem gp_wviews_nodup : NoDup (gp_wviews gplan).
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [Dups _]]].
  unfold gp_wviews,gp_ez;rewrite Dups,ez_head;cbn [skipn];rewrite ez_head in wviews_distinct;exact wviews_distinct.
Qed.

Theorem gp_pool_bound : forall thread,In thread threads ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread thread))=Returned tt.
Proof.
  intros thread Inside;exact (proj2 (gp_thread_checked settings width caller instances declarations capabilities body params values
    initial initialized thread Inside)).
Qed.

Theorem gp_pool_fresh : forall index thread,nth_error threads index=Some thread ->
  collective_wait thread=None /\ collective_generation thread=0%N.
Proof.
  intros index thread Found;destruct (entry_of index thread Found) as [a [env [_ [_ [W [G _]]]]]];exact (conj W G).
Qed.

Theorem gp_memory_disjoint : allocations_disjoint memory.
Proof. exact (proj2 (proj2 (proj2 (proj2 (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ initialized))))). Qed.

(** ** The assembly: StagePlan.gp_plan_hyps for the concrete maps, modulo the phase agents' open pieces. *)
Hypothesis rows_range:0<=rows<2^64.
Variables serial_mid serial_end:Z -> byte_memory.
Variables (sfuel:nat) (scfg:byte_memory_config) (sctx:thread_execution_context).
Local Notation E0:=(argument_environment arguments).
Local Notation goff:=(gp_kgoff initial).
Local Notation wgoff:=(fun _:nat => 0).
Local Notation L:=(gp_seg_bound (3 * sfuel)).
Local Notation F:=(gpp_F gplan).
Local Notation D:=(gpp_D gplan).
Local Notation KA:=(gpp_KA gplan).
Local Notation KB:=(gpp_KB gplan).
Local Notation iw:=(launch_index_width limits).
Local Notation owns:=(gp_kowns gplan T galloc goff wgalloc wgoff grid).
Local Notation readonly:=(gp_kreadonly gplan galloc wgalloc grid).
Local Notation start:=(gp_kstart' gplan T params rows scfg sctx E0).
Local Notation ready:=(gp_kready gplan T rows memory galloc goff wgalloc wgoff grid zalloc 0 serial_mid serial_end).
Local Notation event_ok:=(gp_event_ok readonly owns).
Local Notation idx v:=(Some (ScalarBinding (Bits Index v))).
Local Notation col thread:=(gp_col_of gplan (thread_block thread)).
Local Notation act thread:=(gp_active_of gplan (thread_block thread) rows).
Local Notation envA envP thread:=
  (gp_envA gplan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).
Local Notation envB envA thread:=
  (gp_envB gplan envA (thread_lane thread) (KB * col thread) (KB * col thread + KB) (act thread)).
Local Notation EB envP thread:=(envB (envA envP thread) thread).
Local Notation nA thread:=
  (gp_count (KA * col thread + thread_lane thread) (if act thread then KA * col thread + KA else KA * col thread) T).

(** Open: the phase environments' column bounds (phase-B agent: gp_kstart''). *)
Hypothesis th_phase_env:forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  gp_src_agree Index64 scfg sctx gplan E0 (thread_block thread) envP ->
  envP (gkf_lo1 F)=idx (KA * col thread) /\ envP (gkf_hi1 F)=idx (KA * col thread + KA) /\
  envP (gk_lo1 N)=None /\ envP (gk_hi1 N)=None /\ envA envP thread (gkf_i1 F)=None /\
  envA envP thread (gkf_lo2 F)=idx (KB * col thread) /\ envA envP thread (gkf_hi2 F)=idx (KB * col thread + KB) /\
  envA envP thread (gk_tid N)=idx (thread_lane thread) /\ envA envP thread (gk_cT N)=idx T /\
  envA envP thread (gk_active N)=Some (ScalarBinding (Bits (Integer W1) (flag_value (act thread)))) /\
  envA envP thread (gk_lo2 N)=None /\ envA envP thread (gk_hi2 N)=None /\
  envB (envA envP thread) thread (gkf_i2 F)=None.
Hypothesis th_phase_envB:forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  envA envP thread (gkf_lo2 F)=idx (KB * col thread) /\ envA envP thread (gkf_hi2 F)=idx (KB * col thread + KB) /\
  envA envP thread (gk_tid N)=idx (thread_lane thread) /\ envA envP thread (gk_cT N)=idx T /\
  envA envP thread (gk_active N)=Some (ScalarBinding (Bits (Integer W1) (flag_value (act thread)))) /\
  envA envP thread (gk_lo2 N)=None /\ envA envP thread (gk_hi2 N)=None /\
  envB (envA envP thread) thread (gkf_i2 F)=None.
(** Open: phase A (phase-A agent: PlanThreadA wrappers of PlanIterA2.gp_kiterA_inv and PlanStep1.gp_kready_step1). *)
Hypothesis iterA:forall index thread envP fz,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  environment_views gp_dense_view envP -> ready (block_of_thread thread) 1 fz -> memory_headers_equal memory fz ->
  gp_src_agree Index64 scfg sctx gplan E0 (thread_block thread) envP ->
  exists Inv:nat -> byte_memory -> Prop,Inv 0%nat fz /\ forall j m,(j < nA thread)%nat -> Inv j m ->
    exists m' stp local,
      segment_run Index64 cfg (plan_context settings thread) YieldExit [] (gpp_bodyA gplan)
        (gp_iter_env (envA envP thread) (gkf_i1 F) (KA * col thread + thread_lane thread) T j) m stp
        (RegionEnd YieldExit []) local m' /\
      ((forall e,In e (run_events stp) -> event_ok thread 1 e) /\ (length stp <= L)%nat) /\ Inv (S j) m'.
Hypothesis ready_step1:forall block fz fz' (starts:nat -> thread_control),
  (exists index thread,nth_error threads index=Some thread /\ block_of_thread thread=block) ->
  ready block 1 fz -> memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
  (forall index thread,nth_error threads index=Some thread -> block_of_thread thread=block -> start thread 1 (starts index)) ->
  (forall index thread steps stop final id offset,nth_error threads index=Some thread -> block_of_thread thread=block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop=true ->
    cell_writes id offset (run_events steps)<>[] -> phase_cell fz' id offset=phase_cell final id offset) ->
  (forall id offset,(forall index thread steps stop final,nth_error threads index=Some thread ->
    block_of_thread thread=block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop=true ->
    cell_writes id offset (run_events steps)=[]) -> phase_cell fz' id offset=phase_cell fz id offset) ->
  ready block 2 fz'.
(** Open: phase B (phase-B agent: PlanThreadB2); [scope_colB] is PlanScope.gp_scope_colB. *)
Hypothesis th_kernel:forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  EB envP thread (gkf_i2 F)=None /\
  (forall id,envP id<>None -> EB envP thread id=envP id) /\
  (forall k,gr_dfree (gp_extend (EB envP thread) (gkf_i2 F) (ScalarBinding (Bits Index k))) (gpp_bodyB gplan)) /\
  (forall v,In v (gp_load_views (gpp_bodyB gplan)) \/ In v (gp_store_views (gpp_bodyB gplan)) ->
     exists b dv,EB envP thread v=Some b /\ runtime_view_layout b=Some dv) /\
  (forall v,In v (gpp_outs gplan) -> exists b dv,EB envP thread v=Some b /\ runtime_view_layout b=Some dv /\
     view_allocation dv=galloc v /\ view_offset dv=goff v) /\
  (forall v b dv E i,In v (gp_load_views (gpp_bodyB gplan)) -> EB envP thread v=Some b -> runtime_view_layout b=Some dv ->
     gp_dense32 dv E -> 0<=i<E ->
     readonly (view_allocation dv) \/
     exists l p,(p < 2)%nat /\ owns (thread_block thread) l p (view_allocation dv) (view_offset dv+i)).
Hypothesis srcB:forall index thread envP fz,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  act thread=true -> ready (block_of_thread thread) 2 fz -> memory_headers_equal memory fz ->
  exists local Etop Reads Wr Dw sig,
    gp_srcB settings memory gplan rows galloc goff serial_end Rm sfuel scfg sctx E0
      thread envP fz local Etop Reads Wr Dw sig.

Theorem gp_plan_hyps_closed :
  gp_plan_hyps settings threads memory (gp_kfuel gplan T sfuel) readonly owns start ready (gp_ksite gplan) gp_kloops.
Proof.
  destruct (gpf_threads _ _ _ _ _ _ facts) as [Th _].
  destruct (gpf_grid _ _ _ _ _ _ facts) as [_ G31].
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  pose proof (gpf_cols _ _ _ _ _ _ facts) as Cols.
  destruct (gp_check_views _ _ _ _ _ _ _ source_check) as [_ TsOuts].
  assert (Ctx:forall index thread,nth_error threads index=Some thread ->
    check_execution_context Index64 (plan_context settings thread)=Returned tt /\
    gpu_identity_value (thread_context (collective_thread thread)) GpuThreadId AxisX=thread_lane thread /\
    gpu_identity_value (thread_context (collective_thread thread)) GpuBlockId AxisX=thread_block thread)
    by (intros i t Fd;split;[exact (proj1 (gp_thread_checked settings width caller instances declarations capabilities body params
      values initial initialized t (nth_error_In _ _ Fd)))|split;reflexivity]).
  assert (Rng:forall index thread,nth_error threads index=Some thread ->
    0<=thread_lane thread<T /\ 0<=thread_block thread<Rm * gpp_D gplan)
    by (intros i t Fd;destruct (gp_pool_ranges grid T grid_positive width_positive threads order i t Fd) as [A [B _]];
      rewrite <-grid_is;split;assumption).
  assert (Grd:forall index thread,nth_error threads index=Some thread -> thread_block thread<grid)
    by (intros i t Fd;destruct (gp_pool_ranges grid T grid_positive width_positive threads order i t Fd) as [_ [B _]];lia).
  assert (Blk:forall index thread,nth_error threads index=Some thread -> block_of_thread thread=Z.to_N (thread_block thread))
    by (intros i t Fd;exact (proj2 (proj2 (gp_pool_ranges grid T grid_positive width_positive threads order i t Fd)))).
  assert (Cov:forall index thread l,nth_error threads index=Some thread -> 0<=l<T ->
    exists index' thread',nth_error threads index'=Some thread' /\ thread_block thread'=thread_block thread /\
      thread_lane thread'=l)
    by (intros i t l Fd Hl;destruct (gp_pool_ranges grid T grid_positive width_positive threads order i t Fd) as [_ [B _]];
      exact (gp_pool_cover grid T grid_positive width_positive threads order (thread_block t) l B Hl)).
  assert (Uniq:forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
    thread_block left=thread_block right -> thread_lane left=thread_lane right -> first=second)
    by exact (gp_pool_unique grid T grid_positive width_positive threads order).
  assert (Ctx1:forall index thread,nth_error threads index=Some thread ->
    check_execution_context Index64 (plan_context settings thread)=Returned tt) by (intros;eapply Ctx;eassumption).
  assert (RngG:forall index thread,nth_error threads index=Some thread ->
    0<=thread_lane thread<T /\ 0<=thread_block thread<grid)
    by (intros i t Fd;destruct (Rng i t Fd) as [A B];split;[exact A|split;[lia|exact (Grd i t Fd)]]).
  assert (OwnsU:forall b l p b' l' p' A c,owns b l p A c -> owns b' l' p' A c -> b=b' /\ l=l' /\ p=p').
  { intros b l p b' l' p' A c O1 O2;eapply (gp_kowns_unique gplan T galloc goff wgalloc wgoff grid);
      [..|exact O1|exact O2];
      first [lia|exact D0|exact (gpf_injective _ _ _ _ _ _ facts)|exact gp_wviews_nodup|exact TsOuts|exact gp_galloc_injective
      |exact gp_wgalloc_injective|exact gp_wgalloc_global]. }
  assert (GoutsInj:forall v v',In v (gpp_outs gplan) -> In v' (gpp_outs gplan) -> galloc v=galloc v' -> v=v')
    by (intros v v' I I' E;apply gp_galloc_injective;[apply in_or_app;right;exact I|apply in_or_app;right;exact I'|exact E]).
  assert (IterB:=gp_kiterB_pass settings threads memory gplan T params rows galloc goff wgalloc wgoff grid zalloc 0 serial_mid
    serial_end Rm sfuel scfg sctx E0 schema params sbody zpos padw source_check facts GoutsInj (gp_scope_colB _ _ _ _ _ _ _ source_check) Ctx1 RngG th_kernel srcB).
  assert (Step2:=gp_kready_step2_pass settings threads memory gplan T params rows galloc goff wgalloc wgoff grid zalloc 0 serial_mid
    serial_end Rm sfuel scfg sctx E0 schema params sbody zpos padw source_check facts GoutsInj (gp_scope_colB _ _ _ _ _ _ _ source_check) Ctx1 RngG th_kernel srcB
    width (proj2 (gp_loop_ids gplan)) Blk Cov Uniq OwnsU th_phase_envB).
  refine (gp_plan_hyps_assembled settings threads memory (gp_kfuel gplan T sfuel) gplan T params rows Rm galloc goff wgalloc wgoff
    grid zalloc 0 serial_mid serial_end scfg sctx E0 ez erest ez_head width ltac:(lia) D0 ltac:(rewrite <-grid_is;lia) rows_range
    (gpf_total _ _ _ _ _ _ facts) (gp_entries_range_of _ _ _ _ _ _ source_check) (gp_prefix_distinct params gplan ids)
    gp_copy_distinct_hyp _ eq_refl gp_z_readonly (gpf_fixed _ _ _ _ _ _ facts)
    _ _ Ctx Rng Grd gp_th_env gp_th_z _ gp_th_src _ Blk Cov eq_refl Cols (gp_loop_ids gplan) th_phase_env L L _ _
    iterA _ Uniq gp_pool_bound gp_pool_fresh gp_memory_disjoint (gpf_injective _ _ _ _ _ _ facts) gp_wviews_nodup TsOuts
    gp_galloc_injective gp_wgalloc_injective gp_wgalloc_global ready_step1 Step2).
  - pose proof (sizes ez ltac:(rewrite ez_head;left;reflexivity));lia.
  - intros i t Fd;destruct (entry_of i t Fd) as [a [env [_ [State _]]]].
    assert (E:env0 t=env) by (unfold coalesced_entry_environment;rewrite State;reflexivity).
    rewrite E,State,body_is;reflexivity.
  - exact (gp_th_views settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized valid flat).
  - exact (gp_th_w settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized ez erest ez_head).
  - unfold gp_kfuel;cbv zeta;lia.
  - unfold gp_kfuel;cbv zeta;lia.
  - unfold gp_kfuel;cbv zeta;lia.
  - intros index thread envP fz Found Env Views Ready Headers Agree.
    exact (ex_intro _ _ (IterB index thread envP fz Found Env Views Ready Headers Agree)).
Qed.

(** ** With [start := gp_kstart''] (PlanStartX): phase A via PlanThreadA.gp_kiterA_pass, the ph=2 ready step via
    PlanThreadBX.gp_kready_step2_passX, and [th_phase_env] discharged from [gp_x_values] and PlanFreshEnv. *)
Local Notation startX:=(gp_kstart'' gplan T params rows scfg sctx E0).

Lemma gp_envA_off : forall envP thread id,id<>gk_lo1 N -> id<>gk_hi1 N -> envA envP thread id=envP id.
Proof.
  intros envP thread id N1 N2;unfold gp_envA,gp_extend.
  rewrite (proj2 (Nat.eqb_neq _ _) N2),(proj2 (Nat.eqb_neq _ _) N1);reflexivity.
Qed.

Theorem gp_th_unbound : forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  (envP (gk_lo1 N)=None /\ envP (gk_hi1 N)=None) /\
  (envA envP thread (gk_lo2 N)=None /\ envA envP thread (gk_hi2 N)=None) /\
  envB (envA envP thread) thread (gkf_i2 F)=None.
Proof.
  intros index thread envP Found Env.
  pose proof (gp_frame0 index thread Found) as Fr.
  pose proof (gpf_inds _ _ _ _ _ _ facts) as Inds.
  assert (U:envP (gk_lo1 N)=None /\ envP (gk_hi1 N)=None /\ envP (gk_lo2 N)=None /\ envP (gk_hi2 N)=None /\
    envP (gkf_i1 F)=None /\ envP (gkf_i2 F)=None) by (eapply gp_env_unbound;eassumption).
  assert (A:envA envP thread (gkf_i1 F)=None /\ envA envP thread (gk_lo2 N)=None /\ envA envP thread (gk_hi2 N)=None)
    by (eapply gp_envA_unbound;eassumption).
  assert (B:envB (envA envP thread) thread (gkf_i2 F)=None)
    by (eapply gp_envB_unbound;[eassumption..|exact (gp_envA_off envP thread)]).
  destruct U as [U1 [U2 _]];destruct A as [_ [A2 A3]].
  exact (conj (conj U1 U2) (conj (conj A2 A3) B)).
Qed.

Theorem gp_th_phase_envX : forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  gp_x_values gplan (thread_block thread) envP ->
  envP (gkf_lo1 F)=idx (KA * col thread) /\ envP (gkf_hi1 F)=idx (KA * col thread + KA) /\
  envP (gk_lo1 N)=None /\ envP (gk_hi1 N)=None /\ envA envP thread (gkf_i1 F)=None /\
  envA envP thread (gkf_lo2 F)=idx (KB * col thread) /\ envA envP thread (gkf_hi2 F)=idx (KB * col thread + KB) /\
  envA envP thread (gk_tid N)=idx (thread_lane thread) /\ envA envP thread (gk_cT N)=idx T /\
  envA envP thread (gk_active N)=Some (ScalarBinding (Bits (Integer W1) (flag_value (act thread)))) /\
  envA envP thread (gk_lo2 N)=None /\ envA envP thread (gk_hi2 N)=None /\
  envB (envA envP thread) thread (gkf_i2 F)=None.
Proof.
  intros index thread envP Found Env Xv.
  destruct (gp_th_unbound index thread envP Found Env) as [[U1 U2] [[A2 A3] B]].
  assert (Ai1:envA envP thread (gkf_i1 F)=None).
  { pose proof (gp_frame0 index thread Found) as Fr;pose proof (gpf_inds _ _ _ _ _ _ facts) as Inds.
    assert (A:envA envP thread (gkf_i1 F)=None /\ envA envP thread (gk_lo2 N)=None /\ envA envP thread (gk_hi2 N)=None)
      by (eapply gp_envA_unbound;eassumption).
    exact (proj1 A). }
  pose proof (gp_phase_envB_of gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP Env Xv
    (conj U1 U2) (conj A2 A3) B) as Bs;cbv zeta in Bs.
  pose proof Xv as Xv';unfold gp_x_values in Xv';cbv zeta in Xv';destruct Xv' as [Lo1 [Hi1 _]].
  exact (conj Lo1 (conj Hi1 (conj U1 (conj U2 (conj Ai1 Bs))))).
Qed.

(** Open (phase-A agent): PlanThreadA's [th_kernelA], [srcA]. The ph=1 ready step is PlanStep1X.gp_kready_step1X. *)
Hypothesis th_kernelA:forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  envA envP thread (gkf_i1 F)=None /\
  (forall id,envP id<>None -> envA envP thread id=envP id) /\
  (forall k,gr_dfree (gp_extend (envA envP thread) (gkf_i1 F) (ScalarBinding (Bits Index k))) (gpp_bodyA gplan)) /\
  (forall v,In v (gp_load_views (gpp_bodyA gplan)) \/ In v (gp_store_views (gpp_bodyA gplan)) ->
     exists b dv,envA envP thread v=Some b /\ runtime_view_layout b=Some dv) /\
  (forall v,In v (gpp_ts gplan) -> exists b dv,envA envP thread v=Some b /\ runtime_view_layout b=Some dv /\
     view_allocation dv=galloc v /\ view_offset dv=goff v) /\
  (forall e,In e (gpp_dupsA gplan) -> exists b dv,envA envP thread (ge_wview e)=Some b /\ runtime_view_layout b=Some dv /\
     view_allocation dv=wgalloc (thread_block thread) (ge_wview e) /\ view_offset dv=wgoff (ge_wview e)) /\
  (forall v b dv E i,In v (gp_load_views (gpp_bodyA gplan)) -> envA envP thread v=Some b -> runtime_view_layout b=Some dv ->
     gp_dense32 dv E -> 0<=i<E ->
     readonly (view_allocation dv) \/
     exists l p,(p < 1)%nat /\ owns (thread_block thread) l p (view_allocation dv) (view_offset dv+i)).
Hypothesis srcA:forall index thread envP fz,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  act thread=true -> ready (block_of_thread thread) 1 fz -> memory_headers_equal memory fz ->
  exists local Etop Reads Wr Dw sig,
    gp_srcA settings memory gplan rows galloc goff wgalloc serial_mid Rm sfuel scfg sctx E0
      thread envP fz local Etop Reads Wr Dw sig.

Theorem gp_plan_hyps_closedX :
  gp_plan_hyps settings threads memory (gp_kfuel gplan T sfuel) readonly owns startX ready (gp_ksite gplan) gp_kloops.
Proof.
  destruct (gpf_threads _ _ _ _ _ _ facts) as [Th _].
  destruct (gpf_grid _ _ _ _ _ _ facts) as [_ G31].
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  pose proof (gpf_cols _ _ _ _ _ _ facts) as Cols.
  destruct (gp_check_views _ _ _ _ _ _ _ source_check) as [_ TsOuts].
  assert (Ctx:forall index thread,nth_error threads index=Some thread ->
    check_execution_context Index64 (plan_context settings thread)=Returned tt /\
    gpu_identity_value (thread_context (collective_thread thread)) GpuThreadId AxisX=thread_lane thread /\
    gpu_identity_value (thread_context (collective_thread thread)) GpuBlockId AxisX=thread_block thread)
    by (intros i t Fd;split;[exact (proj1 (gp_thread_checked settings width caller instances declarations capabilities body params
      values initial initialized t (nth_error_In _ _ Fd)))|split;reflexivity]).
  assert (Rng:forall index thread,nth_error threads index=Some thread ->
    0<=thread_lane thread<T /\ 0<=thread_block thread<Rm * gpp_D gplan)
    by (intros i t Fd;destruct (gp_pool_ranges grid T grid_positive width_positive threads order i t Fd) as [A [B _]];
      rewrite <-grid_is;split;assumption).
  assert (Grd:forall index thread,nth_error threads index=Some thread -> thread_block thread<grid)
    by (intros i t Fd;destruct (gp_pool_ranges grid T grid_positive width_positive threads order i t Fd) as [_ [B _]];lia).
  assert (Blk:forall index thread,nth_error threads index=Some thread -> block_of_thread thread=Z.to_N (thread_block thread))
    by (intros i t Fd;exact (proj2 (proj2 (gp_pool_ranges grid T grid_positive width_positive threads order i t Fd)))).
  assert (Cov:forall index thread l,nth_error threads index=Some thread -> 0<=l<T ->
    exists index' thread',nth_error threads index'=Some thread' /\ thread_block thread'=thread_block thread /\
      thread_lane thread'=l)
    by (intros i t l Fd Hl;destruct (gp_pool_ranges grid T grid_positive width_positive threads order i t Fd) as [_ [B _]];
      exact (gp_pool_cover grid T grid_positive width_positive threads order (thread_block t) l B Hl)).
  assert (Uniq:forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
    thread_block left=thread_block right -> thread_lane left=thread_lane right -> first=second)
    by exact (gp_pool_unique grid T grid_positive width_positive threads order).
  assert (Ctx1:forall index thread,nth_error threads index=Some thread ->
    check_execution_context Index64 (plan_context settings thread)=Returned tt) by (intros;eapply Ctx;eassumption).
  assert (RngG:forall index thread,nth_error threads index=Some thread ->
    0<=thread_lane thread<T /\ 0<=thread_block thread<grid)
    by (intros i t Fd;destruct (Rng i t Fd) as [A B];split;[exact A|split;[lia|exact (Grd i t Fd)]]).
  assert (OwnsU:forall b l p b' l' p' A c,owns b l p A c -> owns b' l' p' A c -> b=b' /\ l=l' /\ p=p').
  { intros b l p b' l' p' A c O1 O2;eapply (gp_kowns_unique gplan T galloc goff wgalloc wgoff grid);
      [..|exact O1|exact O2];
      first [lia|exact D0|exact (gpf_injective _ _ _ _ _ _ facts)|exact gp_wviews_nodup|exact TsOuts|exact gp_galloc_injective
      |exact gp_wgalloc_injective|exact gp_wgalloc_global]. }
  assert (GoutsInj:forall v v',In v (gpp_outs gplan) -> In v' (gpp_outs gplan) -> galloc v=galloc v' -> v=v')
    by (intros v v' I I' E;apply gp_galloc_injective;[apply in_or_app;right;exact I|apply in_or_app;right;exact I'|exact E]).
  assert (TsInj:forall v v',In v (gpp_ts gplan) -> In v' (gpp_ts gplan) -> galloc v=galloc v' -> v=v')
    by (intros v v' I I' E;apply gp_galloc_injective;[apply in_or_app;left;exact I|apply in_or_app;left;exact I'|exact E]).
  assert (IterA:=gp_kiterA_pass settings threads memory gplan T params rows galloc goff wgalloc wgoff grid zalloc 0 serial_mid
    serial_end Rm sfuel scfg sctx E0 schema params sbody zpos padw source_check facts TsInj gp_wgalloc_injective gp_wgalloc_global
    Ctx1 RngG th_kernelA srcA).
  assert (IterB:=gp_kiterB_pass settings threads memory gplan T params rows galloc goff wgalloc wgoff grid zalloc 0 serial_mid
    serial_end Rm sfuel scfg sctx E0 schema params sbody zpos padw source_check facts GoutsInj (gp_scope_colB _ _ _ _ _ _ _ source_check) Ctx1 RngG th_kernel srcB).
  assert (Step1:=gp_kready_step1X settings threads memory gplan T params rows galloc goff wgalloc wgoff grid zalloc 0 serial_mid
    serial_end L scfg sctx E0 width (gp_pass_TA gplan T params grid Rm schema facts) D0 Cols (proj1 (gp_loop_ids gplan))
    (gp_pass_dup_sz gplan Rm params sbody zpos padw source_check) Ctx1 RngG Blk Cov Uniq OwnsU
    (fun index thread envP Found Env Xv =>
       let '(conj A1 (conj A2 (conj A3 (conj A4 (conj A5 _))))) :=
         gp_th_phase_envX index thread envP Found Env Xv in
       conj A1 (conj A2 (conj A3 (conj A4 A5))))
    IterA).
  assert (Step2:=gp_kready_step2_passX settings threads memory gplan T params rows galloc goff wgalloc wgoff grid zalloc 0 serial_mid
    serial_end Rm sfuel scfg sctx E0 schema params sbody zpos padw source_check facts GoutsInj (gp_scope_colB _ _ _ _ _ _ _ source_check) Ctx1 RngG th_kernel srcB
    width (proj2 (gp_loop_ids gplan)) Blk Cov Uniq OwnsU gp_th_unbound).
  refine (gp_plan_hyps_assembledX settings threads memory (gp_kfuel gplan T sfuel) gplan T params rows Rm galloc goff wgalloc wgoff
    grid zalloc 0 serial_mid serial_end scfg sctx E0 ez erest ez_head width ltac:(lia) D0 ltac:(rewrite <-grid_is;lia) rows_range
    (gpf_total _ _ _ _ _ _ facts) (gp_entries_range_of _ _ _ _ _ _ source_check) (gp_prefix_distinct params gplan ids)
    gp_copy_distinct_hyp _ eq_refl gp_z_readonly (gpf_fixed _ _ _ _ _ _ facts)
    _ _ Ctx Rng Grd gp_th_env gp_th_z _ gp_th_src params sbody zpos padw source_check _ Blk Cov eq_refl Cols (gp_loop_ids gplan) (fun i t e Fd Ev _ Xv => gp_th_phase_envX i t e Fd Ev Xv) L L _ _
    _ _ Uniq gp_pool_bound gp_pool_fresh gp_memory_disjoint (gpf_injective _ _ _ _ _ _ facts) gp_wviews_nodup TsOuts
    gp_galloc_injective gp_wgalloc_injective gp_wgalloc_global Step1 Step2).
  - pose proof (sizes ez ltac:(rewrite ez_head;left;reflexivity));lia.
  - intros i t Fd;destruct (entry_of i t Fd) as [a [env [_ [State _]]]].
    assert (E:env0 t=env) by (unfold coalesced_entry_environment;rewrite State;reflexivity).
    rewrite E,State,body_is;reflexivity.
  - exact (gp_th_views settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized valid flat).
  - exact (gp_th_w settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized ez erest ez_head).
  - unfold gp_kfuel;cbv zeta;lia.
  - unfold gp_kfuel;cbv zeta;lia.
  - unfold gp_kfuel;cbv zeta;lia.
  - intros index thread envP fz Found Env Views Ready Headers Agree.
    exact (ex_intro _ _ (IterA index thread envP fz Found Env Views Ready Headers Agree)).
  - intros index thread envP fz Found Env Views Ready Headers Agree.
    exact (ex_intro _ _ (IterB index thread envP fz Found Env Views Ready Headers Agree)).
Qed.
End Threads2.
