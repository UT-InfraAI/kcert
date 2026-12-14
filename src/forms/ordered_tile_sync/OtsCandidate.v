(** * Concurrent-machine phase certificate and refinement theorem for the
    synchronous double-buffered ordered FP32 tiled GEMM candidate
    (KCert #1649 Phase 1).

    Given an attributed invocation of [ots_structured_body plan] with workgroup
    scratch declarations [[ots_as_declaration t; ots_bs_declaration bt t]]:
    - [ots_plan_valid]: discharges all 8 obligations of [phase_plan_valid];
    - [ots_certificate]: constructs [phase_source_certificate initial];
    - [ots_finished_refines_ordered_tile_gemm]: for every finished concurrent
      execution, proves (1) [phase_ordered_trace events] (DRF), (2) every active
      output word [C[r * N + c]] equals [gt_output s A B kact r c], and (3) all
      other caller memory and out-of-range [C] bytes are framed. *)
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingBits FloatingMode FloatingCompute FloatingOps StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments
  LaunchContext CompactParticipants ThreadStep Interleaving Barrier Invocation StaticScratch
  StaticAttributions AttributedInvocation LaunchCoverage Trace PhaseAdmission MemoryEquivalence
  CollectiveRank Progress MemoryTotality FixedViews OrderedTileGemm NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts base.ContractArguments coalesce.CoalescedPoolCorrespondence
  coalesce.CoalescedPoolInitialization collective.SingleBarrierInitialization
  correspondence.SourceOwnedScratch correspondence.OwnedScratchConstruction
  publication.OwnedPublishedWordArray coalesce.CoalescedPoolStepFacts admission.MappedCollectiveAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan ViewAccess WordMemory WordCells PhaseCertificate.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Spec.machine Require Import OrderedTileConv.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.ordered_tile_sync Require Import OtsStaging OtsNormalized OtsLayout OtsStructured
  OtsPhaseSteps OtsEpRun OtsSetup OtsAddress OtsPrologue OtsPhases OtsViews OtsSeed OtsCells OtsPool.
Import ListNotations.
Open Scope Z_scope.

Definition view_facts iw cfg (memory : byte_memory) (view : memref_descriptor) capacity (allocation : byte_allocation) : Prop :=
  memory (view_allocation view) = Some allocation /\ allocation_live allocation = true /\
  allocation_domain allocation = GlobalDomain /\ admit_descriptor iw cfg memory view = Returned tt /\
  view_element view = Store32 /\ view_offset view = 0 /\
  view_extents view = [capacity] /\ view_strides view = [1] /\ allocation_base allocation mod 4 = 0.

Lemma view_facts_ready : forall iw cfg memory view capacity allocation owner mode,
  view_facts iw cfg memory view capacity allocation -> access_permission mode allocation = true ->
  config_alignment cfg Store32 = 4 -> 4 * capacity < scalar_half iw Index ->
  view_at iw cfg owner mode memory view capacity GlobalDomain (allocation_base allocation).
Proof.
  intros iw cfg memory view capacity allocation owner mode [Found [Live [Global [Admit [Element [Offset [Extents [Strides Base]]]]]]]]
    Permission Alignment Extent.
  exists allocation; split; [| split; [exact Global | reflexivity]].
  split; try assumption; [repeat split; assumption | rewrite Global; exact I].
Qed.

Definition word_bytes (allocation : byte_allocation) g :=
  match read_bytes (allocation_cells allocation) (4 * g) 4 with Returned bytes => bytes | _ => [] end.

Lemma initialized_words : forall memory id allocation capacity g,
  memory id = Some allocation -> initialized_bytes allocation 0 (4 * capacity) ->
  0 <= g < capacity -> word_at memory id g (word_bytes allocation g).
Proof.
  intros memory id allocation capacity g Found Initialized Range.
  destruct (initialized_bytes_readable 4 allocation 0 (4 * capacity) (4 * g) Initialized ltac:(lia) ltac:(change (Z.of_nat 4) with 4; lia)) as [bytes Read].
  exists allocation; split; [exact Found | unfold word_bytes; rewrite Read; reflexivity].
Qed.

Lemma ots_admit_same_allocation : forall iw cfg first second view,
  first (view_allocation view) = second (view_allocation view) ->
  admit_descriptor iw cfg first view = admit_descriptor iw cfg second view.
Proof. intros iw cfg first second view Same; unfold admit_descriptor; rewrite Same; reflexivity. Qed.

Lemma ots_listed_member : forall entries id allocation,
  listed_memory entries id = Some allocation ->
  exists entry, In entry entries /\ entry_identity entry = id /\ entry_allocation entry = allocation.
Proof.
  induction entries as [|entry entries IH]; intros id allocation Found; cbn in Found; [discriminate|].
  unfold listed_memory in Found; cbn in Found; destruct (Nat.eqb id (entry_identity entry)) eqn:Same.
  - injection Found as <-; apply Nat.eqb_eq in Same; exists entry; split; [left; reflexivity | split; [symmetry; exact Same | reflexivity]].
  - destruct (IH id allocation Found) as [other [Inside [Id Alloc]]]; exists other; split; [right; exact Inside | split; assumption].
Qed.

Lemma ots_nodup_map_same : forall (A B : Type) (f : A -> B) items first second,
  NoDup (map f items) -> In first items -> In second items -> f first = f second -> first = second.
Proof.
  intros A B f items; induction items as [|item items IH]; intros first second Unique First Second Same; [contradiction|].
  cbn [map] in Unique; inversion Unique as [|? ? Out Rest]; subst.
  destruct First as [<- | First]; destruct Second as [<- | Second]; [reflexivity | | | exact (IH _ _ Rest First Second Same)].
  - exfalso; apply Out; rewrite Same; apply in_map; exact Second.
  - exfalso; apply Out; rewrite <- Same; apply in_map; exact First.
Qed.

Lemma ots_nodup_app_apart : forall (A : Type) (first second : list A) item,
  NoDup (first ++ second) -> In item first -> ~ In item second.
Proof.
  intros A first second item; induction first as [|head first IH]; intros Unique Inside Other; [contradiction|].
  inversion Unique as [|? ? Out Rest]; subst; destruct Inside as [<- | Inside].
  - apply Out, in_or_app; right; exact Other.
  - exact (IH Rest Inside Other).
Qed.

Lemma ots_word_at_equiv : forall m1 m2 id pos bytes,
  byte_memory_equiv m1 m2 -> word_at m2 id pos bytes -> word_at m1 id pos bytes.
Proof.
  intros m1 m2 id pos bytes Heq [a2 [Hfound Hread]].
  pose proof (Heq id) as Hid; rewrite Hfound in Hid.
  destruct (m1 id) as [a1|] eqn:Hf1; [|contradiction].
  destruct Hid as [_ Hcells]; exists a1; split; [exact Hf1 |].
  pose proof (read_bytes_valid _ _ _ _ Hread) as [Hlen Hval].
  apply read_bytes_cells; [exact Hlen | exact Hval |].
  intros idx Hi; rewrite Hcells; exact (cells_read_bytes _ _ _ _ Hread idx Hi).
Qed.

Lemma ots_seed_views : forall plan values va vb vc vd rows kact spare instances owner as_inst bs_inst arguments env,
  values = ots_values plan va vb vc vd rows kact spare ->
  lookup_instance instances (attribution_key (ots_as_declaration (ots_tile plan)) owner) = Some as_inst ->
  lookup_instance instances (attribution_key (ots_bs_declaration (ots_btr plan) (ots_tile plan)) owner) = Some bs_inst ->
  descriptor_injective va -> descriptor_injective vb -> descriptor_injective vc ->
  (ots_ep_on plan <> None -> descriptor_injective vd) ->
  descriptor_injective (attribution_descriptor (ots_as_declaration (ots_tile plan)) (instance_reservation as_inst)) ->
  descriptor_injective (attribution_descriptor (ots_bs_declaration (ots_btr plan) (ots_tile plan)) (instance_reservation bs_inst)) ->
  attach_arguments (ots_signature plan) values = Returned arguments ->
  bind_attributions (argument_environment arguments) (ots_declarations (ots_btr plan) (ots_tile plan)) instances owner = Returned env ->
  environment_views descriptor_injective env.
Proof.
  intros plan values va vb vc vd rows kact spare instances owner as_inst bs_inst arguments env Hvals Has Hbs Hia Hib Hic Hid Hias Hibs Hatt Hbound.
  subst values; unfold ots_values, ots_signature in Hatt; revert Hatt.
  destruct (ots_conv plan) as [cs|]; [destruct (ots_ep_on plan) as [epc|] eqn:On|destruct (ots_wide plan)]; intros Hatt;
  try (assert (Hid' : descriptor_injective vd) by (apply Hid; first [discriminate | rewrite On; discriminate]));
  cbn [attach_arguments bind_execution] in Hatt; injection Hatt as <-;
  unfold ots_declarations in Hbound; cbn [bind_attributions] in Hbound;
  rewrite Has in Hbound; unfold attribution_binding in Hbound; cbn [attribution_format attribution_identity ots_as_declaration] in Hbound;
  match type of Hbound with context [argument_environment ?args] =>
    assert (Harg_none : forall id, (7 <= id)%nat -> argument_environment args id = None)
      by (intros id Hid0; unfold argument_environment, lookup_argument; cbn [argument_identity];
          unfold id_a, id_b, id_c, id_d, id_rows, id_c_ep, id_rows_ep, id_spare;
          repeat match goal with |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y); [lia|] end; reflexivity)
  end;
  rewrite bind_fresh_extend in Hbound by (apply Harg_none; unfold id_as; lia);
  cbn [bind_execution] in Hbound; rewrite Hbs in Hbound;
  unfold attribution_binding in Hbound; cbn [attribution_format attribution_identity ots_bs_declaration] in Hbound;
  rewrite bind_fresh_extend in Hbound by (rewrite extend_other by (unfold id_as, id_bs; lia); apply Harg_none; unfold id_bs; lia);
  cbn [bind_execution] in Hbound; injection Hbound as <-.
  all: intros id b Hb; destruct (Nat.eq_dec id id_bs) as [-> | Hnbs];
  [ rewrite extend_same in Hb; injection Hb as <-; exact Hibs
  | rewrite extend_other in Hb by exact Hnbs; destruct (Nat.eq_dec id id_as) as [-> | Hnas];
    [ rewrite extend_same in Hb; injection Hb as <-; exact Hias
    | rewrite extend_other in Hb by exact Hnas; unfold argument_environment, lookup_argument in Hb; cbn [argument_identity] in Hb;
      unfold id_a, id_b, id_c, id_d, id_rows, id_c_ep, id_rows_ep, id_spare in Hb;
      repeat match type of Hb with
      | (if Nat.eqb _ _ then _ else _) = Some _ => destruct (Nat.eqb _ _); [injection Hb as <-; cbn [binding_views]; try exact I; assumption |]
      end; discriminate ] ].
Qed.

Section Candidate.
Variable plan : ots_plan.
Variable limit : nat.
Let s := ots_shape plan.
Let t := ots_tile plan.
Let BM := gt_bm t.
Let BN := gt_bn t.
Let BT := ots_btr plan.
Let BP := ots_bp BT t.
Let BK := gt_bk t.
Let M := gt_rows_cap s.
Let N := gt_columns s.
Let P := gt_pitch s.
Let AP := gt_a_pitch t.
Let NL := ots_nl t.

Variable settings : interleaving_settings.
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Hypothesis width : launch_index_width limits = Index64.
Hypothesis alignment : config_alignment cfg Store32 = 4.

Hypothesis Hvalid : gt_validb s t = true.
Hypothesis Hprint : gt_print_tileb limit t = true.
Hypothesis Hops : ots_layout_ok plan.
Hypothesis Hmask : gt_mask s = GtMaskNone.
Hypothesis Harith : gt_arith s = GtFma \/ gt_arith s = GtMulAdd.
Hypothesis Hnl_bd : (NL <= 1024)%nat.
Hypothesis HM_bd : Z.of_nat M < 2^30.
Hypothesis HN_bd : Z.of_nat N < 2^30.
Hypothesis HP_bd : Z.of_nat P < 2^30.
Hypothesis Hgrid_bd : Z.of_nat (gt_grid s t) < 2^31.
Hypothesis Hshape_is : settings_shape settings = ots_launch (gt_grid s t) (gt_threads t).

Local Notation decl_as := (ots_as_declaration t).
Local Notation decl_bs := (ots_bs_declaration BT t).
Variables (caller : list allocation_entry) (instances : list attribution_instance).
Variable declarations : list static_attribution.
Hypothesis Hdecls_is : declarations = ots_declarations BT t.
Variable realization : owned_scratch_realization settings declarations caller.
Variable wplan : owned_workgroup_plan settings declarations.
Hypothesis Hinstances_is : instances = realized_owned_instances _ _ _ realization.
Variables (capabilities : barrier_capabilities) (values : list runtime_binding) (initial : barrier_state).
Hypothesis Hinitialized :
  initialize_attributed_invocation settings capabilities (ots_structured_body plan)
    (materialize_participants (settings_shape settings) CompleteLaunchParticipants)
    (ots_signature plan) values caller declarations instances = Returned initial.

Variables (va vb vc vd : memref_descriptor) (alloc_a alloc_b alloc_c alloc_d : byte_allocation).
Variables (rows kact : nat) (spare : Z).
Hypothesis Hvalues_shape : values = ots_values plan va vb vc vd rows kact spare.
Hypothesis Hcount : ots_count_ok plan kact.
Hypothesis Hrows_le : (rows <= M)%nat.
Hypothesis Hkact_le : (kact <= P)%nat.
Hypothesis Hea_ge : Z.of_nat (ots_a_words plan) <= ots_a_extent plan.
Hypothesis Heb_ge : Z.of_nat (ots_b_size plan kact) <= ots_b_extent plan.
Hypothesis Hec_ge : Z.of_nat (rows * N) <= ots_c_extent plan.
Hypothesis Hea_bd : 4 * ots_a_extent plan < 2^63.
Hypothesis Heb_bd : 4 * ots_b_extent plan < 2^63.
Hypothesis Hec_bd : 4 * ots_c_extent plan < 2^63.

Hypothesis Ha_facts : view_facts Index64 cfg (listed_memory caller) va (ots_a_extent plan) alloc_a.
Hypothesis Ha_readable : allocation_readable alloc_a = true.
Hypothesis Ha_init : initialized_bytes alloc_a 0 (4 * ots_a_extent plan).
Hypothesis Hb_facts : view_facts Index64 cfg (listed_memory caller) vb (ots_b_extent plan) alloc_b.
Hypothesis Hb_readable : allocation_readable alloc_b = true.
Hypothesis Hb_init : initialized_bytes alloc_b 0 (4 * ots_b_extent plan).
Hypothesis Hc_facts : view_facts Index64 cfg (listed_memory caller) vc (ots_c_extent plan) alloc_c.
Hypothesis Hc_writable : allocation_writable alloc_c = true.
Hypothesis Ha_neq_c : view_allocation va <> view_allocation vc.
Hypothesis Hb_neq_c : view_allocation vb <> view_allocation vc.
Hypothesis Hcaller_disjoint : allocations_disjoint (listed_memory caller).
(** The read-only epilogue view (#1700), constrained only when the epilogue is on. *)
Hypothesis Hed_ge : Z.of_nat (ots_d_words plan) <= ots_d_extent plan.
Hypothesis Hed_bd : 4 * ots_d_extent plan < 2^63.
Hypothesis Hd_facts : ots_ep_on plan <> None -> view_facts Index64 cfg (listed_memory caller) vd (ots_d_extent plan) alloc_d.
Hypothesis Hd_readable : ots_ep_on plan <> None -> allocation_readable alloc_d = true.
Hypothesis Hd_init : ots_ep_on plan <> None -> initialized_bytes alloc_d 0 (4 * ots_d_extent plan).
Hypothesis Hd_neq_c : ots_ep_on plan <> None -> view_allocation vd <> view_allocation vc.

Local Notation memory := (collective_memory initial).
Local Notation threads := (collective_threads initial).
Local Notation A_bytes := (fun i => word_bytes alloc_a (Z.of_nat i)).
Local Notation B_bytes := (fun i => word_bytes alloc_b (Z.of_nat (ots_b_phys plan i))).
Local Notation D_bytes := (fun i => word_bytes alloc_d (Z.of_nat i)).
Local Notation A_raw := (fun i => word_raw cfg (A_bytes i)).
Local Notation B_raw := (fun i => word_raw cfg (B_bytes i)).

Lemma ots_grid_pos : (0 < gt_grid s t)%nat.
Proof.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  pose proof (gg_rows s t G); pose proof (gg_columns s t G); pose proof (gg_bm0 s t G); pose proof (gg_bn0 s t G).
  unfold gt_grid, gt_tiles_m, gt_tiles_n; rewrite (ots_layout_shift plan Hops : gt_batch_shift (gt_operands s) = false); apply Nat.mul_pos_pos; apply Nat.div_str_pos; lia.
Qed.

Lemma ots_tpb_pos : (0 < gt_threads t)%nat.
Proof. pose proof (osg_threads_lo _ _ (ots_staging_geometry_of_valid s t limit Hvalid Hprint)); lia. Qed.

Lemma ots_initial_origin :
  check_scratch_extension cfg caller (invocation_reservations instances) = true /\
  memory = listed_memory (invocation_entries caller instances) /\
  collective_settings initial = settings /\
  launch_pool_complete initial.
Proof.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Hinitialized) as [_ [_ [Ext _]]].
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Hinitialized) as [Comp [Setts [Mem _]]].
  split; [exact Ext | split; [exact Mem | split; [exact Setts | exact Comp]]].
Qed.

Lemma ots_caller_kept : forall id allocation,
  listed_memory caller id = Some allocation -> memory id = Some allocation.
Proof.
  intros id allocation Found; destruct ots_initial_origin as [Ext [Mem _]].
  destruct (ots_listed_member caller id allocation Found) as [entry [Inside [<- <-]]].
  rewrite Mem; unfold invocation_entries; exact (checked_caller_lookup_preserved _ _ _ _ Ext Inside).
Qed.

Lemma ots_caller_view_kept : forall view extent allocation,
  view_facts Index64 cfg (listed_memory caller) view extent allocation ->
  view_facts Index64 cfg memory view extent allocation.
Proof.
  intros view extent allocation [Found [Live [Global [Admit Rest]]]].
  pose proof (ots_caller_kept _ _ Found) as Kept.
  split; [exact Kept | split; [exact Live | split; [exact Global | split; [| exact Rest]]]].
  rewrite <- Admit; apply ots_admit_same_allocation; rewrite Kept, Found; reflexivity.
Qed.

Definition ots_as_inst (tile : nat) := lookup_instance instances (id_as, WorkgroupDomain (Z.to_N (Z.of_nat tile))).
Definition ots_bs_inst (tile : nat) := lookup_instance instances (id_bs, WorkgroupDomain (Z.to_N (Z.of_nat tile))).

Definition ots_vas (tile : nat) : memref_descriptor :=
  match match ots_as_inst tile with Some inst => Some inst | None => ots_as_inst 0%nat end with
  | Some inst => attribution_descriptor decl_as (instance_reservation inst)
  | None => va end.

Definition ots_vbs (tile : nat) : memref_descriptor :=
  match match ots_bs_inst tile with Some inst => Some inst | None => ots_bs_inst 0%nat end with
  | Some inst => attribution_descriptor decl_bs (instance_reservation inst)
  | None => vb end.

Definition ots_bas (tile : nat) : Z :=
  match match ots_as_inst tile with Some inst => Some inst | None => ots_as_inst 0%nat end with
  | Some inst => scratch_abstract_base (instance_reservation inst) | None => 0 end.

Definition ots_bbs (tile : nat) : Z :=
  match match ots_bs_inst tile with Some inst => Some inst | None => ots_bs_inst 0%nat end with
  | Some inst => scratch_abstract_base (instance_reservation inst) | None => 0 end.

Definition ots_wg_dom (tile : nat) : memory_domain := WorkgroupDomain (Z.to_N (Z.of_nat tile)).

Lemma ots_pool_order : coalesced_pool_order (ots_launch (gt_grid s t) (gt_threads t)) threads.
Proof.
  pose proof (coalesced_attributed_pool_order _ _ _ _ _ _ _ _ _ Hinitialized) as Order.
  rewrite Hshape_is in Order; exact Order.
Qed.

Lemma ots_thread_owner_member : forall thread, In thread threads ->
  In (physical_access_context (thread_context (collective_thread thread)))
     (owned_workgroup_owners (settings_shape settings)).
Proof.
  intros thread Inside; unfold owned_workgroup_owners; rewrite Hshape_is, <- ots_pool_order, map_map.
  apply in_map_iff; exists thread; split; [reflexivity | exact Inside].
Qed.

Lemma ots_owner_declared : forall owner decl extent,
  In owner (owned_workgroup_owners (settings_shape settings)) -> In decl declarations ->
  attribution_kind_id decl = WorkgroupAttribution -> attribution_element decl = Store32 ->
  attribution_offset decl = 0 -> attribution_extents decl = [extent] -> attribution_strides decl = [1] ->
  exists instance,
    lookup_instance instances (attribution_key decl owner) = Some instance /\
    memory (scratch_identity (instance_reservation instance)) = Some (scratch_allocation (instance_reservation instance)) /\
    scratch_domain (scratch_owner_id (instance_reservation instance)) = WorkgroupDomain (context_block owner) /\
    dense_owned_word_access Index64 cfg owner memory (attribution_descriptor decl (instance_reservation instance)) extent.
Proof.
  intros owner decl extent Owner Decl Kind Elem Off Ext Str.
  destruct ots_initial_origin as [Extension [Memory _]].
  destruct (owned_dense_word_access_derived settings declarations caller wplan realization owner decl extent memory
    Owner Decl Kind Elem Off Ext Str alignment
    ltac:(rewrite Memory, <- Hinstances_is; apply memory_initialized_extension_refl)) as [inst [Lookup Dense]].
  rewrite <- Hinstances_is in Lookup; rewrite width in Dense.
  destruct (owned_workgroup_declared_layout _ _ wplan caller owner decl Owner Decl) as [other [Other [_ Domain]]].
  rewrite <- (realized_owned_generated _ _ _ realization), <- Hinstances_is, Lookup in Other; injection Other as <-.
  exists inst; split; [exact Lookup | split; [| split; [rewrite Domain; unfold attribution_domain; rewrite Kind; reflexivity | exact Dense]]].
  rewrite Memory; apply (checked_scratch_lookup _ _ _ _ Extension).
  unfold invocation_reservations; apply in_map; exact (proj1 (lookup_instance_in _ _ _ Lookup)).
Qed.

Lemma ots_dense_view_at : forall owner view extent allocation mode,
  dense_owned_word_access Index64 cfg owner memory view extent ->
  memory (view_allocation view) = Some allocation ->
  4 * extent < 2^63 ->
  view_at Index64 cfg owner mode memory view extent (allocation_domain allocation) (allocation_base allocation).
Proof.
  intros owner view extent allocation mode [Admit Elem Off Ext Str [actual [Found [Live [Read [Write [Vis Base]]]]]] Align] Alloc Bnd.
  rewrite Found in Alloc; injection Alloc as <-.
  exists actual; split; [| split; reflexivity].
  split; try assumption; [repeat split; assumption | destruct mode; assumption].
Qed.

Lemma ots_thread_checked : forall thread, In thread threads ->
  check_execution_context Index64 (plan_context settings thread) = Returned tt /\
  check_bound_launch_context limits (settings_shape settings) (thread_context (collective_thread thread)) = Returned tt.
Proof.
  intros thread Inside; destruct ots_initial_origin as [_ [_ [Setts [[Valid _] _]]]].
  destruct Valid as [_ [_ [Bound _]]]; cbn [project_collective machine_settings machine_threads] in Bound.
  rewrite Setts in Bound; unfold pool_bound in Bound; pose proof (proj1 (Forall_forall _ _) Bound) as B2; clear Bound.
  destruct (B2 (collective_thread thread) ltac:(apply in_map; exact Inside)) as [Sh Val].
  pose proof (coalesced_valid_bound_context _ _ _ Sh Val) as Chk.
  split; [unfold plan_context; rewrite <- width; exact (bound_context_execution _ _ _ Chk) | exact Chk].
Qed.

Lemma ots_bk_bd : (gt_bk t <= 1024 * 1024)%nat.
Proof.
  pose proof (ots_staging_geometry_of_valid s t limit Hvalid Hprint) as OSG.
  pose proof (gg_bm0 s t (osg_geom _ _ OSG)); pose proof (osg_acount_mul _ _ OSG); pose proof (osg_threads_hi _ _ OSG).
  unfold NL, ots_nl in Hnl_bd; clear -H H0 H1 Hnl_bd; nia.
Qed.

Lemma ots_as_scratch_bd : 4 * Z.of_nat (gt_a_scratch t) < 2^63.
Proof.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  pose proof (gg_rows s t G); pose proof ots_bk_bd.
  unfold gt_a_scratch, gt_a_pitch, gt_apad; fold M in H; clear -HM_bd H H0; nia.
Qed.

Lemma ots_bs_scratch_bd : 4 * Z.of_nat (ots_b_scratch BT t) < 2^63.
Proof.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  pose proof (gg_columns s t G); pose proof ots_bk_bd; pose proof (ots_bp_range BT t).
  unfold ots_b_scratch; fold N BN in H; fold BN BP in H1 |- *; fold BK in H0 |- *; clear -HN_bd H H0 H1; nia.
Qed.

Lemma ots_thread_scratch : forall index thread,
  nth_error threads index = Some thread ->
  let tile := Z.to_nat (ots_thread_tile thread) in
  exists as_i bs_i,
    ots_as_inst tile = Some as_i /\
    ots_bs_inst tile = Some bs_i /\
    lookup_instance instances (attribution_key decl_as (physical_access_context (thread_context (collective_thread thread)))) = Some as_i /\
    lookup_instance instances (attribution_key decl_bs (physical_access_context (thread_context (collective_thread thread)))) = Some bs_i /\
    memory (scratch_identity (instance_reservation as_i)) = Some (scratch_allocation (instance_reservation as_i)) /\
    memory (scratch_identity (instance_reservation bs_i)) = Some (scratch_allocation (instance_reservation bs_i)) /\
    scratch_domain (scratch_owner_id (instance_reservation as_i)) = ots_wg_dom tile /\
    scratch_domain (scratch_owner_id (instance_reservation bs_i)) = ots_wg_dom tile /\
    dense_owned_word_access Index64 cfg (physical_access_context (thread_context (collective_thread thread))) memory
      (attribution_descriptor decl_as (instance_reservation as_i)) (Z.of_nat (gt_a_scratch t)) /\
    dense_owned_word_access Index64 cfg (physical_access_context (thread_context (collective_thread thread))) memory
      (attribution_descriptor decl_bs (instance_reservation bs_i)) (Z.of_nat (ots_b_scratch BT t)).
Proof.
  intros index thread Found tile.
  destruct (ots_pool_ranges _ _ ots_grid_pos ots_tpb_pos threads ots_pool_order index thread Found) as [_ [_ [_ [Htl0 Hid]]]].
  assert (Hcb : context_block (physical_access_context (thread_context (collective_thread thread))) = Z.to_N (Z.of_nat tile)).
  { unfold tile; rewrite Z2Nat.id by exact Htl0; exact Hid. }
  destruct (ots_owner_declared _ decl_as (Z.of_nat (gt_a_scratch t))
    (ots_thread_owner_member thread (nth_error_In _ _ Found))
    ltac:(rewrite Hdecls_is; left; reflexivity) eq_refl eq_refl eq_refl eq_refl eq_refl)
    as [as_i [Las [Mas [Das Dda]]]].
  destruct (ots_owner_declared _ decl_bs (Z.of_nat (ots_b_scratch BT t))
    (ots_thread_owner_member thread (nth_error_In _ _ Found))
    ltac:(rewrite Hdecls_is; right; left; reflexivity) eq_refl eq_refl eq_refl eq_refl eq_refl)
    as [bs_i [Lbs [Mbs [Dbs Ddb]]]].
  rewrite Hcb in Das, Dbs.
  exists as_i, bs_i; split_and; try assumption.
  - unfold ots_as_inst; rewrite <- Las; unfold attribution_key; cbn [attribution_identity ots_as_declaration attribution_domain attribution_kind_id]; rewrite Hcb; reflexivity.
  - unfold ots_bs_inst; rewrite <- Lbs; unfold attribution_key; cbn [attribution_identity ots_bs_declaration attribution_domain attribution_kind_id]; rewrite Hcb; reflexivity.
Qed.

Lemma ots_scratch_not_caller : forall instance id allocation,
  In instance instances -> listed_memory caller id = Some allocation ->
  scratch_identity (instance_reservation instance) <> id.
Proof.
  intros instance id allocation Inside Found Same; destruct ots_initial_origin as [Ext _].
  destruct (check_finite_memory_sound _ _ Ext) as [Unique _].
  destruct (ots_listed_member caller id allocation Found) as [entry [Entry [Id _]]].
  unfold extended_entries in Unique; rewrite map_app in Unique.
  apply (ots_nodup_app_apart _ _ _ (entry_identity entry) Unique); [apply in_map; exact Entry|].
  rewrite map_map; apply in_map_iff; exists (instance_reservation instance); split; [cbn; congruence|].
  unfold invocation_reservations; apply in_map; exact Inside.
Qed.

Lemma ots_tile_instances : forall tile, (tile < gt_grid s t)%nat ->
  exists as_i bs_i,
    ots_as_inst tile = Some as_i /\ ots_bs_inst tile = Some bs_i /\
    In as_i instances /\ In bs_i instances /\
    ots_vas tile = attribution_descriptor decl_as (instance_reservation as_i) /\
    ots_vbs tile = attribution_descriptor decl_bs (instance_reservation bs_i) /\
    ots_bas tile = scratch_abstract_base (instance_reservation as_i) /\
    ots_bbs tile = scratch_abstract_base (instance_reservation bs_i) /\
    memory (scratch_identity (instance_reservation as_i)) = Some (scratch_allocation (instance_reservation as_i)) /\
    memory (scratch_identity (instance_reservation bs_i)) = Some (scratch_allocation (instance_reservation bs_i)) /\
    scratch_domain (scratch_owner_id (instance_reservation as_i)) = ots_wg_dom tile /\
    scratch_domain (scratch_owner_id (instance_reservation bs_i)) = ots_wg_dom tile /\
    scratch_byte_size (instance_reservation as_i) = 4 * Z.of_nat (gt_a_scratch t) /\
    scratch_byte_size (instance_reservation bs_i) = 4 * Z.of_nat (ots_b_scratch BT t).
Proof.
  intros tile Htile.
  destruct (ots_pool_cover _ _ ots_grid_pos ots_tpb_pos threads ots_pool_order tile 0%nat Htile ots_tpb_pos)
    as [idx [th [Found [Htl _]]]].
  destruct (ots_thread_scratch idx th Found) as [as_i [bs_i [Has [Hbs [Las [Lbs [Mas [Mbs [Das [Dbs _]]]]]]]]]].
  rewrite Htl, Nat2Z.id in Has, Hbs, Das, Dbs.
  exists as_i, bs_i; split_and; try assumption.
  - exact (proj1 (lookup_instance_in _ _ _ Has)).
  - exact (proj1 (lookup_instance_in _ _ _ Hbs)).
  - unfold ots_vas; rewrite Has; reflexivity.
  - unfold ots_vbs; rewrite Hbs; reflexivity.
  - unfold ots_bas; rewrite Has; reflexivity.
  - unfold ots_bbs; rewrite Hbs; reflexivity.
  - rewrite Hinstances_is in Las; rewrite (owned_workgroup_exact_capacity settings declarations wplan caller _ decl_as as_i
      ltac:(rewrite Hdecls_is; left; reflexivity) ltac:(rewrite <- (realized_owned_generated _ _ _ realization); exact Las)).
    unfold attribution_bytes, attribution_elements; cbn [attribution_element attribution_extents ots_as_declaration fold_right storage_bytes]; lia.
  - rewrite Hinstances_is in Lbs; rewrite (owned_workgroup_exact_capacity settings declarations wplan caller _ decl_bs bs_i
      ltac:(rewrite Hdecls_is; right; left; reflexivity) ltac:(rewrite <- (realized_owned_generated _ _ _ realization); exact Lbs)).
    unfold attribution_bytes, attribution_elements; cbn [attribution_element attribution_extents ots_bs_declaration fold_right storage_bytes]; lia.
Qed.

Lemma ots_as_neq_bs : forall tile, (tile < gt_grid s t)%nat ->
  view_allocation (ots_vas tile) <> view_allocation (ots_vbs tile).
Proof.
  intros tile Htile Same.
  destruct (ots_tile_instances tile Htile) as [as_i [bs_i [Has [Hbs [Ain [Bin [Vas [Vbs _]]]]]]]].
  rewrite Vas, Vbs in Same; cbn [view_allocation attribution_descriptor] in Same.
  destruct ots_initial_origin as [Ext _]; destruct (check_finite_memory_sound _ _ Ext) as [Unique _].
  unfold extended_entries in Unique; rewrite map_app in Unique; apply NoDup_app_remove_l in Unique.
  rewrite map_map in Unique; unfold invocation_reservations in Unique; rewrite map_map in Unique.
  pose proof (ots_nodup_map_same _ _ (fun inst => entry_identity (scratch_entry (instance_reservation inst))) instances
    as_i bs_i Unique Ain Bin Same) as Eq; subst bs_i.
  apply lookup_instance_in in Has as [_ Ka]; apply lookup_instance_in in Hbs as [_ Kb].
  rewrite Ka in Kb; injection Kb as E; unfold id_as, id_bs in E; lia.
Qed.

Lemma ots_scratch_apart : forall tile, (tile < gt_grid s t)%nat ->
  ots_bas tile + 4 * Z.of_nat (gt_a_scratch t) <= ots_bbs tile \/
  ots_bbs tile + 4 * Z.of_nat (ots_b_scratch BT t) <= ots_bas tile.
Proof.
  intros tile Htile.
  destruct (ots_tile_instances tile Htile) as [as_i [bs_i [_ [_ [Ain [Bin [Vas [Vbs [Bas [Bbs [_ [_ [Das [Dbs [Sa Sb]]]]]]]]]]]]]]].
  destruct ots_initial_origin as [Ext [Mem _]]; destruct (check_finite_memory_sound _ _ Ext) as [_ [_ [_ Disj]]].
  pose proof (ots_as_neq_bs tile Htile) as Apart; rewrite Vas, Vbs in Apart; cbn [view_allocation attribution_descriptor] in Apart.
  assert (Look : forall inst, In inst instances ->
    listed_memory (extended_entries caller (invocation_reservations instances)) (scratch_identity (instance_reservation inst)) =
    Some (scratch_allocation (instance_reservation inst))).
  { intros inst Inside; apply (checked_scratch_lookup _ _ _ _ Ext); unfold invocation_reservations; apply in_map; exact Inside. }
  destruct (Disj _ _ _ _ Apart (Look _ Ain) (Look _ Bin) eq_refl eq_refl) as [Bef | Aft].
  - cbn [allocation_domain scratch_allocation]; rewrite Das, Dbs; reflexivity.
  - cbn [allocation_base allocation_size scratch_allocation] in Bef; rewrite Bas, Bbs; left; lia.
  - cbn [allocation_base allocation_size scratch_allocation] in Aft; rewrite Bas, Bbs; right; lia.
Qed.

Lemma ots_view_size : forall view allocation mode extent,
  view_facts Index64 cfg (listed_memory caller) view extent allocation ->
  access_permission mode allocation = true -> 4 * extent < 2^63 ->
  4 * extent <= allocation_size allocation \/ extent <= 0.
Proof.
  intros view allocation mode extent Facts Perm Bnd.
  destruct (Z_le_gt_dec extent 0) as [Emp | Pos]; [right; exact Emp | left].
  pose proof (view_facts_ready _ _ _ _ _ _ {| context_block := 0; context_thread := 0 |} mode Facts Perm alignment
    ltac:(change (scalar_half Index64 Index) with (2^63); lia)) as [actual [Ready _]].
  destruct Facts as [Found _]; rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Found; injection Found as ->.
  pose proof (flat_bytes_inside _ _ _ _ _ _ _ _ (extent - 1) Ready ltac:(lia)); lia.
Qed.

Lemma ots_size_nonneg : forall view allocation extent,
  view_facts Index64 cfg (listed_memory caller) view extent allocation ->
  0 <= allocation_size allocation.
Proof.
  intros view allocation extent [Found [_ [_ [Admit _]]]]; unfold admit_descriptor in Admit.
  destruct (descriptor_shape_check _ _); [|discriminate]; rewrite Found in Admit.
  destruct (allocation_validb cfg allocation) eqn:V; [|discriminate].
  apply Bool.andb_true_iff in V as [[_ Sz]%Bool.andb_true_iff _]; apply Z.leb_le in Sz; exact Sz.
Qed.

Lemma ots_a_c_apart :
  allocation_base alloc_a + 4 * Z.of_nat (ots_a_words plan) <= allocation_base alloc_c \/
  allocation_base alloc_c + 4 * Z.of_nat (rows * N) <= allocation_base alloc_a.
Proof.
  pose proof (ots_view_size va alloc_a ReadAccess (ots_a_extent plan) Ha_facts Ha_readable Hea_bd).
  pose proof (ots_view_size vc alloc_c WriteAccess (ots_c_extent plan) Hc_facts Hc_writable Hec_bd).
  pose proof (ots_size_nonneg _ _ _ Ha_facts); pose proof (ots_size_nonneg _ _ _ Hc_facts).
  destruct Ha_facts as [Fa [La [Ga _]]]; destruct Hc_facts as [Fc [Lc [Gc _]]].
  destruct (Hcaller_disjoint _ _ _ _ Ha_neq_c Fa Fc La Lc ltac:(congruence)) as [B | A]; lia.
Qed.

Lemma ots_b_c_apart :
  allocation_base alloc_b + 4 * Z.of_nat (ots_b_size plan kact) <= allocation_base alloc_c \/
  allocation_base alloc_c + 4 * Z.of_nat (rows * N) <= allocation_base alloc_b.
Proof.
  pose proof (ots_view_size vb alloc_b ReadAccess (ots_b_extent plan) Hb_facts Hb_readable Heb_bd).
  pose proof (ots_view_size vc alloc_c WriteAccess (ots_c_extent plan) Hc_facts Hc_writable Hec_bd).
  pose proof (ots_size_nonneg _ _ _ Hb_facts); pose proof (ots_size_nonneg _ _ _ Hc_facts).
  destruct Hb_facts as [Fb [Lb [Gb _]]]; destruct Hc_facts as [Fc [Lc [Gc _]]].
  destruct (Hcaller_disjoint _ _ _ _ Hb_neq_c Fb Fc Lb Lc ltac:(congruence)) as [B | A]; lia.
Qed.

Lemma ots_A_len : forall i, (i < ots_a_words plan)%nat -> length (A_bytes i) = 4%nat.
Proof.
  intros i Hi; destruct (ots_caller_view_kept _ _ _ Ha_facts) as [Fa _].
  pose proof (initialized_words _ _ _ (ots_a_extent plan) (Z.of_nat i) Fa Ha_init ltac:(lia)) as [a [Hf Hr]].
  exact (proj1 (read_bytes_valid _ _ _ _ Hr)).
Qed.

Lemma ots_B_len : forall i, (i < ots_b_words plan kact)%nat -> length (B_bytes i) = 4%nat.
Proof.
  intros i Hi; apply (ots_b_phys_bound plan Hops) in Hi; destruct (ots_caller_view_kept _ _ _ Hb_facts) as [Fb _].
  pose proof (initialized_words _ _ _ (ots_b_extent plan) (Z.of_nat (ots_b_phys plan i)) Fb Hb_init ltac:(lia)) as [b [Hf Hr]].
  exact (proj1 (read_bytes_valid _ _ _ _ Hr)).
Qed.

Lemma ots_d_c_apart : ots_ep_on plan <> None ->
  allocation_base alloc_d + 4 * Z.of_nat (ots_d_words plan) <= allocation_base alloc_c \/
  allocation_base alloc_c + 4 * Z.of_nat (rows * N) <= allocation_base alloc_d.
Proof.
  intros On.
  pose proof (ots_view_size vd alloc_d ReadAccess (ots_d_extent plan) (Hd_facts On) (Hd_readable On) Hed_bd).
  pose proof (ots_view_size vc alloc_c WriteAccess (ots_c_extent plan) Hc_facts Hc_writable Hec_bd).
  pose proof (ots_size_nonneg _ _ _ (Hd_facts On)); pose proof (ots_size_nonneg _ _ _ Hc_facts).
  destruct (Hd_facts On) as [Fd [Ld [Gd _]]]; destruct Hc_facts as [Fc [Lc [Gc _]]].
  destruct (Hcaller_disjoint _ _ _ _ (Hd_neq_c On) Fd Fc Ld Lc ltac:(congruence)) as [B | A]; lia.
Qed.

Lemma ots_D_len : forall i, (i < ots_d_words plan)%nat -> length (D_bytes i) = 4%nat.
Proof.
  intros i Hi; pose proof (ots_d_words_on plan i Hi) as On.
  destruct (ots_caller_view_kept _ _ _ (Hd_facts On)) as [Fd _].
  pose proof (initialized_words _ _ _ (ots_d_extent plan) (Z.of_nat i) Fd (Hd_init On) ltac:(lia)) as [d [Hf Hr]].
  exact (proj1 (read_bytes_valid _ _ _ _ Hr)).
Qed.

Lemma ots_thread_pool_facts : forall index thread,
  nth_error threads index = Some thread ->
  ots_pool_thread plan settings memory rows kact va vb vc vd GlobalDomain GlobalDomain GlobalDomain GlobalDomain
    (allocation_base alloc_a) (allocation_base alloc_b) (allocation_base alloc_c) (allocation_base alloc_d)
    (ots_a_extent plan) (ots_b_extent plan) (ots_c_extent plan) (ots_d_extent plan) A_bytes B_bytes D_bytes
    ots_vas ots_vbs ots_wg_dom ots_wg_dom ots_bas ots_bbs
    (fun th => Z.to_nat (ots_thread_tid th)) (fun th => Z.to_nat (ots_thread_tile th)) thread.
Proof.
  intros index thread Found; pose proof (nth_error_In _ _ Found) as Inside.
  destruct (ots_pool_ranges _ _ ots_grid_pos ots_tpb_pos threads ots_pool_order index thread Found)
    as [Htd_lt [Htl_lt [Htd0 [Htl0 Hid]]]].
  destruct (ots_thread_scratch index thread Found)
    as [as_i [bs_i [Has [Hbs [Las [Lbs [Mas [Mbs [Das [Dbs [Dda Ddb]]]]]]]]]]].
  set (tl := Z.to_nat (ots_thread_tile thread)) in *.
  assert (Hvas : ots_vas tl = attribution_descriptor decl_as (instance_reservation as_i)) by (unfold ots_vas; rewrite Has; reflexivity).
  assert (Hvbs : ots_vbs tl = attribution_descriptor decl_bs (instance_reservation bs_i)) by (unfold ots_vbs; rewrite Hbs; reflexivity).
  assert (Hbas : ots_bas tl = scratch_abstract_base (instance_reservation as_i)) by (unfold ots_bas; rewrite Has; reflexivity).
  assert (Hbbs : ots_bbs tl = scratch_abstract_base (instance_reservation bs_i)) by (unfold ots_bbs; rewrite Hbs; reflexivity).
  constructor.
  - exact (proj1 (ots_thread_checked thread Inside)).
  - rewrite Z2Nat.id by exact Htd0; reflexivity.
  - unfold tl; rewrite Z2Nat.id by exact Htl0; reflexivity.
  - exact Htd_lt.
  - exact Htl_lt.
  - unfold tl; rewrite Z2Nat.id by exact Htl0; exact Hid.
  - destruct (coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ thread Hinitialized Inside)
      as [arguments [Hatt [Hbound [Hst _]]]].
    exists (coalesced_entry_environment thread); split; [rewrite Hst; reflexivity|].
    rewrite Hdecls_is in Hbound; fold tl; rewrite Hvas, Hvbs; split.
    + eapply ots_seed; [exact Hvalues_shape | exact Hcount | exact Las | exact Lbs | exact Hatt | exact Hbound].
    + eapply ots_seed_views; [exact Hvalues_shape | exact Las | exact Lbs | | | | | | | exact Hatt | exact Hbound].
      * apply (ots_flat_injective _ (ots_a_extent plan)); destruct Ha_facts as [_ [_ [_ [_ [H1 [H2 [H3 [H4 _]]]]]]]]; repeat split; assumption.
      * apply (ots_flat_injective _ (ots_b_extent plan)); destruct Hb_facts as [_ [_ [_ [_ [H1 [H2 [H3 [H4 _]]]]]]]]; repeat split; assumption.
      * apply (ots_flat_injective _ (ots_c_extent plan)); destruct Hc_facts as [_ [_ [_ [_ [H1 [H2 [H3 [H4 _]]]]]]]]; repeat split; assumption.
      * intros On; apply (ots_flat_injective _ (ots_d_extent plan)); destruct (Hd_facts On) as [_ [_ [_ [_ [H1 [H2 [H3 [H4 _]]]]]]]]; repeat split; assumption.
      * apply (ots_flat_injective _ (Z.of_nat (gt_a_scratch t))); repeat split; reflexivity.
      * apply (ots_flat_injective _ (Z.of_nat (ots_b_scratch BT t))); repeat split; reflexivity.
  - split.
    + apply view_facts_ready; [apply ots_caller_view_kept, Ha_facts | exact Ha_readable | exact alignment | change (scalar_half Index64 Index) with (2^63); lia].
    + intros i Hi; destruct (ots_caller_view_kept _ _ _ Ha_facts) as [Fa _].
      apply (initialized_words _ _ _ (ots_a_extent plan) (Z.of_nat i) Fa Ha_init); lia.
  - split.
    + apply view_facts_ready; [apply ots_caller_view_kept, Hb_facts | exact Hb_readable | exact alignment | change (scalar_half Index64 Index) with (2^63); lia].
    + intros i Hi; apply (ots_b_phys_bound plan Hops) in Hi; destruct (ots_caller_view_kept _ _ _ Hb_facts) as [Fb _].
      apply (initialized_words _ _ _ (ots_b_extent plan) (Z.of_nat (ots_b_phys plan i)) Fb Hb_init); lia.
  - apply view_facts_ready; [apply ots_caller_view_kept, Hc_facts | exact Hc_writable | exact alignment | change (scalar_half Index64 Index) with (2^63); lia].
  - unfold ots_d_ready; destruct (ots_ep_on plan) as [[ep cs]|] eqn:On; [|exact I].
    assert (On' : ots_ep_on plan <> None) by (rewrite On; discriminate).
    assert (On'' : Some (ep, cs) <> None) by discriminate.
    assert (Hoc : Z.of_nat (oc_out_channels cs) <= ots_d_extent plan) by (unfold ots_d_words in Hed_ge; rewrite On in Hed_ge; exact Hed_ge).
    split; [|split; [exact Hoc|]].
    + apply view_facts_ready; [apply ots_caller_view_kept, (Hd_facts ltac:(first [exact On' | exact On''])) | exact (Hd_readable ltac:(first [exact On' | exact On''])) | exact alignment | change (scalar_half Index64 Index) with (2^63); lia].
    + intros i Hi; destruct (ots_caller_view_kept _ _ _ (Hd_facts ltac:(first [exact On' | exact On'']))) as [Fd _].
      apply (initialized_words _ _ _ (ots_d_extent plan) (Z.of_nat i) Fd (Hd_init ltac:(first [exact On' | exact On'']))); lia.
  - cbv beta; fold tl; rewrite Hvas, Hvbs, Hbas, Hbbs; unfold ots_scratch_ready; split_and;
    [rewrite <- Das | rewrite <- Das | rewrite <- Dbs | rewrite <- Dbs];
    change (scratch_domain (scratch_owner_id (instance_reservation as_i))) with (allocation_domain (scratch_allocation (instance_reservation as_i)));
    change (scratch_abstract_base (instance_reservation as_i)) with (allocation_base (scratch_allocation (instance_reservation as_i)));
    change (scratch_domain (scratch_owner_id (instance_reservation bs_i))) with (allocation_domain (scratch_allocation (instance_reservation bs_i)));
    change (scratch_abstract_base (instance_reservation bs_i)) with (allocation_base (scratch_allocation (instance_reservation bs_i)));
    apply ots_dense_view_at; try assumption; first [exact ots_as_scratch_bd | exact ots_bs_scratch_bd].
Qed.

(** ** Main theorems: [ots_plan_valid], [ots_certificate], [ots_finished_refines_ordered_tile_gemm] *)

Local Notation plan_of := (ots_plan_of plan settings threads memory kact).
Local Notation seq_all := (ots_sequence plan settings threads memory kact).

Lemma ots_pool_cover_nat : forall tile tid, (tile < gt_grid s t)%nat -> (tid < gt_threads t)%nat ->
  exists idx th, nth_error threads idx = Some th /\
    Z.to_nat (ots_thread_tile th) = tile /\ Z.to_nat (ots_thread_tid th) = tid.
Proof.
  intros tile tid Htl Htd; destruct (ots_pool_cover _ _ ots_grid_pos ots_tpb_pos threads ots_pool_order tile tid Htl Htd)
    as [idx [th [F [B L]]]]; exists idx, th; rewrite B, L, !Nat2Z.id; auto.
Qed.

Lemma ots_pool_unique_nat : forall f1 f2 l1 l2,
  nth_error threads f1 = Some l1 -> nth_error threads f2 = Some l2 ->
  Z.to_nat (ots_thread_tile l1) = Z.to_nat (ots_thread_tile l2) ->
  Z.to_nat (ots_thread_tid l1) = Z.to_nat (ots_thread_tid l2) -> f1 = f2.
Proof.
  intros f1 f2 l1 l2 F1 F2 Et Ed.
  destruct (ots_pool_ranges _ _ ots_grid_pos ots_tpb_pos threads ots_pool_order f1 l1 F1) as [_ [_ [H1 [H2 _]]]].
  destruct (ots_pool_ranges _ _ ots_grid_pos ots_tpb_pos threads ots_pool_order f2 l2 F2) as [_ [_ [H3 [H4 _]]]].
  exact (ots_pool_unique _ _ ots_grid_pos ots_tpb_pos threads ots_pool_order f1 f2 l1 l2 F1 F2 ltac:(lia) ltac:(lia)).
Qed.

Lemma ots_as_neq_a : forall tile, (tile < gt_grid s t)%nat -> view_allocation (ots_vas tile) <> view_allocation va.
Proof. intros tile Htl; destruct (ots_tile_instances tile Htl) as [as_i [_ [_ [_ [Ain [_ [-> _]]]]]]]; destruct Ha_facts as [Fa _]; exact (ots_scratch_not_caller _ _ _ Ain Fa). Qed.

Lemma ots_as_neq_b : forall tile, (tile < gt_grid s t)%nat -> view_allocation (ots_vas tile) <> view_allocation vb.
Proof. intros tile Htl; destruct (ots_tile_instances tile Htl) as [as_i [_ [_ [_ [Ain [_ [-> _]]]]]]]; destruct Hb_facts as [Fb _]; exact (ots_scratch_not_caller _ _ _ Ain Fb). Qed.

Lemma ots_as_neq_c : forall tile, (tile < gt_grid s t)%nat -> view_allocation (ots_vas tile) <> view_allocation vc.
Proof. intros tile Htl; destruct (ots_tile_instances tile Htl) as [as_i [_ [_ [_ [Ain [_ [-> _]]]]]]]; destruct Hc_facts as [Fc _]; exact (ots_scratch_not_caller _ _ _ Ain Fc). Qed.

Lemma ots_bs_neq_a : forall tile, (tile < gt_grid s t)%nat -> view_allocation (ots_vbs tile) <> view_allocation va.
Proof. intros tile Htl; destruct (ots_tile_instances tile Htl) as [_ [bs_i [_ [_ [_ [Bin [_ [-> _]]]]]]]]; destruct Ha_facts as [Fa _]; exact (ots_scratch_not_caller _ _ _ Bin Fa). Qed.

Lemma ots_bs_neq_b : forall tile, (tile < gt_grid s t)%nat -> view_allocation (ots_vbs tile) <> view_allocation vb.
Proof. intros tile Htl; destruct (ots_tile_instances tile Htl) as [_ [bs_i [_ [_ [_ [Bin [_ [-> _]]]]]]]]; destruct Hb_facts as [Fb _]; exact (ots_scratch_not_caller _ _ _ Bin Fb). Qed.

Lemma ots_bs_neq_c : forall tile, (tile < gt_grid s t)%nat -> view_allocation (ots_vbs tile) <> view_allocation vc.
Proof. intros tile Htl; destruct (ots_tile_instances tile Htl) as [_ [bs_i [_ [_ [_ [Bin [_ [-> _]]]]]]]]; destruct Hc_facts as [Fc _]; exact (ots_scratch_not_caller _ _ _ Bin Fc). Qed.

Lemma ots_as_neq_d : forall tile, (tile < gt_grid s t)%nat -> ots_ep_on plan <> None -> view_allocation (ots_vas tile) <> view_allocation vd.
Proof. intros tile Htl On; destruct (ots_tile_instances tile Htl) as [as_i [_ [_ [_ [Ain [_ [-> _]]]]]]]; destruct (Hd_facts On) as [Fd _]; exact (ots_scratch_not_caller _ _ _ Ain Fd). Qed.

Lemma ots_bs_neq_d : forall tile, (tile < gt_grid s t)%nat -> ots_ep_on plan <> None -> view_allocation (ots_vbs tile) <> view_allocation vd.
Proof. intros tile Htl On; destruct (ots_tile_instances tile Htl) as [_ [bs_i [_ [_ [_ [Bin [_ [-> _]]]]]]]]; destruct (Hd_facts On) as [Fd _]; exact (ots_scratch_not_caller _ _ _ Bin Fd). Qed.

Lemma ots_scratch_present : forall tile, (tile < gt_grid s t)%nat ->
  memory (view_allocation (ots_vas tile)) <> None /\
  memory (view_allocation (ots_vbs tile)) <> None.
Proof.
  intros tile Htl; destruct (ots_tile_instances tile Htl) as [as_i [bs_i [_ [_ [_ [_ [-> [-> [_ [_ [Ma [Mb _]]]]]]]]]]]].
  cbn [view_allocation attribution_descriptor]; rewrite Ma, Mb; split; discriminate.
Qed.

Lemma ots_c_present : memory (view_allocation vc) <> None.
Proof. destruct (ots_caller_view_kept _ _ _ Hc_facts) as [Fc _]; rewrite Fc; discriminate. Qed.

Theorem ots_plan_valid : phase_plan_valid settings threads memory plan_of.
Proof.
  apply (ots_pool_plan_valid plan limit settings width threads memory rows kact
    Hvalid Hprint (conj Hops Hcount) Harith Hnl_bd Hrows_le Hkact_le HM_bd HN_bd HP_bd Hgrid_bd
    va vb vc vd GlobalDomain GlobalDomain GlobalDomain GlobalDomain
    (allocation_base alloc_a) (allocation_base alloc_b) (allocation_base alloc_c) (allocation_base alloc_d)
    (ots_a_extent plan) (ots_b_extent plan) (ots_c_extent plan) (ots_d_extent plan) Hea_ge Heb_ge Hec_ge
    A_bytes B_bytes D_bytes ots_A_len ots_B_len ots_vas ots_vbs ots_wg_dom ots_wg_dom ots_bas ots_bbs
    (fun th => Z.to_nat (ots_thread_tid th)) (fun th => Z.to_nat (ots_thread_tile th))
    ots_thread_pool_facts ots_pool_cover_nat ots_pool_unique_nat
    ots_as_neq_a ots_as_neq_b ots_bs_neq_a ots_bs_neq_b ots_as_neq_bs
    Ha_neq_c Hb_neq_c Hd_neq_c ots_as_neq_d ots_bs_neq_d eq_refl eq_refl eq_refl eq_refl (fun _ _ => eq_refl) (fun _ _ => eq_refl)
    ots_scratch_apart ots_a_c_apart ots_b_c_apart ots_d_c_apart ots_scratch_present).
  - intros th Inside; exact (proj2 (ots_thread_checked th Inside)).
  - intros idx th Found; destruct (coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ th Hinitialized (nth_error_In _ _ Found))
      as [_ [_ [_ [_ [Hw Hg]]]]]; split; assumption.
Qed.

Lemma ots_initial_valid_capable :
  collective_valid initial /\ barrier_capabilities_check (collective_capabilities initial) = true.
Proof. destruct ots_initial_origin as [_ [_ [_ [Valid _]]]]; split; [exact Valid | exact (proj2 (proj2 Valid))]. Qed.

Lemma ots_initial_positive : collective_positive initial.
Proof.
  apply (owned_collective_initial_positive settings declarations caller realization capabilities
    (ots_structured_body plan) (ots_signature plan) values initial).
  unfold initialize_owned_invocation; rewrite <- Hinstances_is; exact Hinitialized.
Qed.

Lemma ots_initial_plan_valid : phase_plan_valid (collective_settings initial) threads memory plan_of.
Proof. destruct ots_initial_origin as [_ [_ [Setts _]]]; rewrite Setts; exact ots_plan_valid. Qed.

Definition ots_certificate : phase_source_certificate initial :=
  plan_phase_certificate initial plan_of ots_initial_plan_valid
    (proj2 ots_initial_valid_capable) ots_initial_positive (proj1 ots_initial_valid_capable).

Theorem ots_finished_refines_ordered_tile_gemm : forall schedule final events,
  run_trace schedule initial = Returned (final, events) ->
  collective_finished final ->
  phase_ordered_trace events /\
  (forall r c, (r < rows)%nat -> (c < N)%nat ->
     word_at (collective_memory final) (view_allocation vc) (Z.of_nat (r * N + c))
       (flat_store_bytes cfg (ots_ep_out plan cfg D_bytes r (gt_output s A_raw B_raw kact r c)))) /\
  (forall id offset, id <> view_allocation vc ->
     (forall instance, In instance instances -> id <> scratch_identity (instance_reservation instance)) ->
     phase_cell (collective_memory final) id offset = phase_cell memory id offset) /\
  (forall offset, (offset < 0 \/ 4 * Z.of_nat (rows * N) <= offset) ->
     phase_cell (collective_memory final) (view_allocation vc) offset = phase_cell memory (view_allocation vc) offset).
Proof.
  intros schedule final events Hrun Hfin.
  pose proof (phase_source_order _ ots_certificate schedule final events Hrun) as Hdrf.
  pose proof (finished_memory initial plan_of ots_initial_plan_valid (proj2 ots_initial_valid_capable)
    schedule final events Hrun Hfin) as Hequiv.
  repeat split.
  - exact Hdrf.
  - intros r c Hr Hc; eapply ots_word_at_equiv; [exact Hequiv|].
    exact (ots_final_output_word plan limit settings width threads memory rows kact
      Hvalid Hprint (conj Hops Hcount) Hmask Harith Hnl_bd Hrows_le Hkact_le HM_bd HN_bd HP_bd Hgrid_bd
      va vb vc vd GlobalDomain GlobalDomain GlobalDomain GlobalDomain
      (allocation_base alloc_a) (allocation_base alloc_b) (allocation_base alloc_c) (allocation_base alloc_d)
      (ots_a_extent plan) (ots_b_extent plan) (ots_c_extent plan) (ots_d_extent plan) Hea_ge Heb_ge Hec_ge
      A_bytes B_bytes D_bytes ots_A_len ots_B_len ots_D_len ots_vas ots_vbs ots_wg_dom ots_wg_dom ots_bas ots_bbs
      (fun th => Z.to_nat (ots_thread_tid th)) (fun th => Z.to_nat (ots_thread_tile th))
      ots_thread_pool_facts ots_pool_cover_nat ots_pool_unique_nat
      ots_as_neq_a ots_as_neq_b ots_as_neq_c ots_bs_neq_a ots_bs_neq_b ots_bs_neq_c
      ots_as_neq_bs Ha_neq_c Hb_neq_c Hd_neq_c ots_as_neq_d ots_bs_neq_d ots_a_c_apart ots_b_c_apart ots_d_c_apart
      ots_scratch_present ots_c_present r c Hr Hc).
  - intros id offset Hnc Hnsc.
    rewrite (byte_memory_equiv_cells _ _ _ _ Hequiv).
    apply (ots_final_untouched plan limit settings width threads memory rows kact
      Hvalid Hprint (conj Hops Hcount) Harith Hnl_bd Hrows_le Hkact_le HM_bd HN_bd HP_bd Hgrid_bd
      va vb vc vd GlobalDomain GlobalDomain GlobalDomain GlobalDomain
      (allocation_base alloc_a) (allocation_base alloc_b) (allocation_base alloc_c) (allocation_base alloc_d)
      (ots_a_extent plan) (ots_b_extent plan) (ots_c_extent plan) (ots_d_extent plan) Hea_ge Heb_ge Hec_ge
      A_bytes B_bytes D_bytes ots_A_len ots_B_len ots_D_len ots_vas ots_vbs ots_wg_dom ots_wg_dom ots_bas ots_bbs
      (fun th => Z.to_nat (ots_thread_tid th)) (fun th => Z.to_nat (ots_thread_tile th))
      ots_thread_pool_facts ots_pool_cover_nat ots_pool_unique_nat
      ots_as_neq_a ots_as_neq_b ots_bs_neq_a ots_bs_neq_b
      ots_as_neq_bs Ha_neq_c Hb_neq_c Hd_neq_c ots_as_neq_d ots_bs_neq_d ots_a_c_apart ots_b_c_apart ots_d_c_apart
      ots_scratch_present id offset Hnc).
    intros tile Htl; destruct (ots_tile_instances tile Htl) as [as_i [bs_i [_ [_ [Ain [Bin [-> [-> _]]]]]]]];
      split; [exact (Hnsc as_i Ain) | exact (Hnsc bs_i Bin)].
  - intros offset Hout.
    rewrite (byte_memory_equiv_cells _ _ _ _ Hequiv).
    exact (ots_final_outside plan limit settings width threads memory rows kact
      Hvalid Hprint (conj Hops Hcount) Harith Hnl_bd Hrows_le Hkact_le HM_bd HN_bd HP_bd Hgrid_bd
      va vb vc vd GlobalDomain GlobalDomain GlobalDomain GlobalDomain
      (allocation_base alloc_a) (allocation_base alloc_b) (allocation_base alloc_c) (allocation_base alloc_d)
      (ots_a_extent plan) (ots_b_extent plan) (ots_c_extent plan) (ots_d_extent plan) Hea_ge Heb_ge Hec_ge
      A_bytes B_bytes D_bytes ots_A_len ots_B_len ots_D_len ots_vas ots_vbs ots_wg_dom ots_wg_dom ots_bas ots_bbs
      (fun th => Z.to_nat (ots_thread_tid th)) (fun th => Z.to_nat (ots_thread_tile th))
      ots_thread_pool_facts ots_pool_cover_nat ots_pool_unique_nat
      ots_as_neq_a ots_as_neq_b ots_as_neq_c ots_bs_neq_a ots_bs_neq_b ots_bs_neq_c
      ots_as_neq_bs Ha_neq_c Hb_neq_c Hd_neq_c ots_as_neq_d ots_bs_neq_d ots_a_c_apart ots_b_c_apart ots_d_c_apart
      ots_scratch_present offset Hout).
Qed.

End Candidate.

(** ** Parameter identities
    The candidate fixes the SSA identities of its caller parameters to
    [0 .. 4] ([A, B, C, rows, count]) or, in the wide layout, [0 .. 5]
    ([A, B, C, rows, n, count]) (OtsNormalized), whereas the printer
    (emit/OrderedTileGemmPrinter.v, [gt_native_plan_of]) takes [gtp_a ..
    gtp_count] from the recipe's decoded source parameters. The identities are
    not parameterized here: every internal identity of the candidate is a fixed
    literal in [10 .. 200000), and the decoding, seeding and per-phase step
    proofs discharge freshness and distinctness of all identities by [lia] on
    those literals; arbitrary source identities would need disjointness from
    every internal identity range threaded through all of them. The fixed
    identities are an alpha-renaming of the printed text (whose internal values
    are named [%kgt_*], a namespace apart from the source's parameters). *)

(** ** Module-level decoding and kernel selection
    [ots_candidate_module plan] decodes to a module whose only item is the
    GPU module [ots_module plan] holding exactly the function decoded by
    [ots_decode_function], and the selector [ots_module plan]/[ots_symbol plan]
    selects that function. *)
Definition ots_decoded_module (module : string) (decoded : decoded_function) : decoded_module :=
  {| decoded_module_symbol := None;
     decoded_module_properties := {| envelope_visibility := None; envelope_container := true |};
     decoded_module_items :=
       [DecodedGpuItem {| decoded_gpu_symbol := module;
                          decoded_gpu_properties := {| envelope_visibility := None; envelope_container := false |};
                          decoded_gpu_functions := [decoded] |}] |}.

Definition ots_selector (plan : ots_plan) : kernel_selector :=
  {| selector_module := ots_module plan; selector_function := ots_symbol plan |}.

Lemma ots_decode_module_of : forall plan decoded,
  ots_module plan <> ""%string ->
  decode_normalized_function Index64 (ots_candidate_function plan) = Some decoded ->
  decoded_function_role decoded = KernelFunction ->
  decode_normalized_module Index64 (ots_candidate_module plan) = Some (ots_decoded_module (ots_module plan) decoded).
Proof.
  intros plan decoded Hmodule Hdec Hrole.
  apply String.eqb_neq in Hmodule.
  unfold decode_normalized_module, ots_candidate_module.
  cbn [module_header module_symbol module_attributes module_items decode_module_items decode_module_item].
  unfold decode_normalized_gpu_module, ots_candidate_gpu_module.
  cbn [gpu_module_header gpu_module_symbol gpu_module_attributes gpu_module_functions decode_function_list].
  rewrite Hdec, Hrole.
  unfold decode_envelope_properties at 2; cbn -[String.eqb ots_module]; rewrite Hmodule; reflexivity.
Qed.

Lemma ots_select_decoded : forall plan decoded,
  decoded_function_symbol decoded = ots_symbol plan ->
  select_decoded_kernel (ots_decoded_module (ots_module plan) decoded) (ots_selector plan) = Some decoded.
Proof.
  intros plan decoded Hsym; unfold select_decoded_kernel, ots_decoded_module, ots_selector.
  cbn [decoded_module_items selector_module selector_function lookup_decoded_gpu_module decoded_gpu_symbol
    decoded_gpu_functions lookup_decoded_function].
  rewrite String.eqb_refl; cbn [decoded_gpu_functions lookup_decoded_function]; rewrite Hsym, String.eqb_refl; reflexivity.
Qed.

Theorem ots_decode_module : forall plan limit,
  let s := ots_shape plan in
  let t := ots_tile plan in
  gt_validb s t = true ->
  gt_print_tileb limit t = true ->
  ots_layout_ok plan ->
  gt_mask s = GtMaskNone ->
  (gt_arith s = GtFma \/ gt_arith s = GtMulAdd) ->
  ots_symbol plan <> ""%string ->
  ots_module plan <> ""%string ->
  0 <= ots_a_extent plan < 2^63 ->
  0 <= ots_b_extent plan < 2^63 ->
  0 <= ots_c_extent plan < 2^63 ->
  Z.of_nat (gt_rows_cap s) < 2^30 ->
  Z.of_nat (gt_columns s) < 2^30 ->
  Z.of_nat (gt_pitch s) < 2^30 ->
  Z.of_nat (gt_grid s t) < 2^31 ->
  (ots_nl t <= 1024)%nat ->
  exists decoded,
    decode_normalized_function Index64 (ots_candidate_function plan) = Some decoded /\
    decode_normalized_module Index64 (ots_candidate_module plan) = Some (ots_decoded_module (ots_module plan) decoded) /\
    select_decoded_kernel (ots_decoded_module (ots_module plan) decoded) (ots_selector plan) = Some decoded /\
    selected_kernel_corresponds Index64 (ots_candidate_module plan) (ots_decoded_module (ots_module plan) decoded) (ots_selector plan) decoded /\
    decoded_function_symbol decoded = ots_symbol plan /\
    decoded_function_role decoded = KernelFunction /\
    decoded_function_parameters decoded = ots_signature plan /\
    decoded_function_returns decoded = [] /\
    decoded_function_properties decoded = ots_properties s t /\
    decoded_function_body decoded = ots_structured_body plan /\
    decoded_function_workgroup decoded = [ots_as_declaration t; ots_bs_declaration (ots_btr plan) t].
Proof.
  intros plan limit s t Hv Hp Hops Hmask Harith Hsym Hmodule Ha Hb Hc HM HN HP Hgrid Hnl.
  destruct (ots_decode_function plan limit Hv Hp Hops Hmask Harith Hsym Ha Hb Hc HM HN HP Hgrid Hnl)
    as [decoded [Hdec [Hdsym [Hrole Rest]]]].
  pose proof (ots_decode_module_of plan decoded Hmodule Hdec Hrole) as Hmod.
  pose proof (ots_select_decoded plan decoded Hdsym) as Hsel.
  exists decoded; split; [exact Hdec | split; [exact Hmod | split; [exact Hsel | split]]].
  - apply (select_decoded_kernel_sound Index64 (ots_candidate_module plan)); [apply decode_normalized_module_sound; exact Hmod | exact Hsel].
  - split; [exact Hdsym | split; [exact Hrole | exact Rest]].
Qed.

(** ** Non-vacuity
    A concrete plan, [BM = BN = 128], [BK = 8], [WM = WN = 64], [LM = 4]
    ([128] threads, [TM = 16], [TN = 8], [NL = 16]) at [M = N = P = 256]
    ([2 x 2] grid), satisfies every plan- and shape-level hypothesis of
    [ots_finished_refines_ordered_tile_gemm] (with [rows = M], [kact = P] and
    the shared-memory limit [49152]) and every hypothesis of
    [ots_decode_function]; its candidate module therefore decodes. *)
Definition ots_example_tile : gt_tile :=
  {| gt_bm := 128; gt_bn := 128; gt_bk := 8; gt_wm := 64; gt_wn := 64; gt_lm := 4 |}.
Definition ots_example_shape : gt_shape :=
  {| gt_rows_cap := 256; gt_columns := 256; gt_pitch := 256; gt_arith := GtFma;
     gt_operands := gt_row_major; gt_mask := GtMaskNone |}.
Definition ots_example_plan : ots_plan :=
  {| ots_shape := ots_example_shape; ots_tile := ots_example_tile;
     ots_a_extent := 65536; ots_b_extent := 65536; ots_c_extent := 65536;
     ots_symbol := "ots_example"%string; ots_module := "kernels"%string; ots_wide := false; ots_late := false; ots_conv := None; ots_ep := None |}.
Definition ots_example_limit : nat := 49152.
Definition ots_example_rows : nat := 256.
Definition ots_example_kact : nat := 256.

Lemma ots_example_conditions :
  let plan := ots_example_plan in
  let s := ots_shape plan in
  let t := ots_tile plan in
  let M := gt_rows_cap s in let N := gt_columns s in let P := gt_pitch s in
  let rows := ots_example_rows in let kact := ots_example_kact in
  gt_validb s t = true /\
  gt_print_tileb ots_example_limit t = true /\
  ots_layout_ok plan /\
  gt_mask s = GtMaskNone /\
  (gt_arith s = GtFma \/ gt_arith s = GtMulAdd) /\
  (ots_nl t <= 1024)%nat /\
  Z.of_nat M < 2^30 /\ Z.of_nat N < 2^30 /\ Z.of_nat P < 2^30 /\
  Z.of_nat (gt_grid s t) < 2^31 /\
  (rows <= M)%nat /\ (kact <= P)%nat /\
  Z.of_nat (M * P) <= ots_a_extent plan /\
  Z.of_nat (kact * N) <= ots_b_extent plan /\
  Z.of_nat (rows * N) <= ots_c_extent plan /\
  4 * ots_a_extent plan < 2^63 /\ 4 * ots_b_extent plan < 2^63 /\ 4 * ots_c_extent plan < 2^63 /\
  ots_symbol plan <> ""%string /\
  0 <= ots_a_extent plan < 2^63 /\ 0 <= ots_b_extent plan < 2^63 /\ 0 <= ots_c_extent plan < 2^63.
Proof.
  cbv zeta.
  repeat split;
    first [ reflexivity | left; reflexivity | discriminate
          | apply Nat.leb_le; vm_compute; reflexivity
          | apply Z.leb_le; vm_compute; reflexivity
          | apply Z.ltb_lt; vm_compute; reflexivity ].
Qed.

Corollary ots_example_decodes :
  exists decoded,
    decode_normalized_module Index64 (ots_candidate_module ots_example_plan) = Some (ots_decoded_module (ots_module ots_example_plan) decoded) /\
    select_decoded_kernel (ots_decoded_module (ots_module ots_example_plan) decoded) (ots_selector ots_example_plan) = Some decoded /\
    decoded_function_parameters decoded = ots_signature ots_example_plan /\
    decoded_function_body decoded = ots_structured_body ots_example_plan.
Proof.
  destruct ots_example_conditions as [Hv [Hp [Hops [Hmask [Harith [Hnl [HM [HN [HP [Hgrid
    [_ [_ [_ [_ [_ [_ [_ [_ [Hsym [Ha [Hb Hc]]]]]]]]]]]]]]]]]]]]].
  destruct (ots_decode_module ots_example_plan ots_example_limit Hv Hp Hops Hmask Harith Hsym ltac:(cbn; discriminate) Ha Hb Hc HM HN HP Hgrid Hnl)
    as [decoded [_ [Hmod [Hsel [_ [_ [_ [Hparams [_ [_ [Hbody _]]]]]]]]]]].
  exists decoded; split; [exact Hmod | split; [exact Hsel | split; [exact Hparams | exact Hbody]]].
Qed.

(** The same tile and shape in the wide layout [(A, B, C, rows, n, count)]
    of a [gpu.module @device] (the bench sources' layout): its candidate
    module decodes too, with the six-parameter signature. *)
Definition ots_wide_example_plan : ots_plan :=
  {| ots_shape := ots_example_shape; ots_tile := ots_example_tile;
     ots_a_extent := 65536; ots_b_extent := 65536; ots_c_extent := 65536;
     ots_symbol := "ots_example"%string; ots_module := "device"%string; ots_wide := true; ots_late := false; ots_conv := None; ots_ep := None |}.

Corollary ots_wide_example_decodes :
  exists decoded,
    decode_normalized_module Index64 (ots_candidate_module ots_wide_example_plan) =
      Some (ots_decoded_module (ots_module ots_wide_example_plan) decoded) /\
    select_decoded_kernel (ots_decoded_module (ots_module ots_wide_example_plan) decoded) (ots_selector ots_wide_example_plan) = Some decoded /\
    decoded_function_parameters decoded = ots_signature ots_wide_example_plan /\
    length (ots_signature ots_wide_example_plan) = 6%nat /\
    decoded_function_body decoded = ots_structured_body ots_wide_example_plan.
Proof.
  destruct ots_example_conditions as [Hv [Hp [Hops [Hmask [Harith [Hnl [HM [HN [HP [Hgrid
    [_ [_ [_ [_ [_ [_ [_ [_ [Hsym [Ha [Hb Hc]]]]]]]]]]]]]]]]]]]]].
  destruct (ots_decode_module ots_wide_example_plan ots_example_limit Hv Hp Hops Hmask Harith Hsym ltac:(cbn; discriminate) Ha Hb Hc HM HN HP Hgrid Hnl)
    as [decoded [_ [Hmod [Hsel [_ [_ [_ [Hparams [_ [_ [Hbody _]]]]]]]]]]].
  exists decoded; split; [exact Hmod | split; [exact Hsel | split; [exact Hparams | split; [reflexivity | exact Hbody]]]].
Qed.

(** ** The peel split is clamped
    The setup computes the steady-loop bound [nm] by [sdb_split_bound]: an
    unsigned [full >= 2] compare, a wrapping [full - 2] and an [arith.select]
    that returns [0] when [full < 2].  The selected value is the natural
    [full - 2] (first conjunct, [ots_split_value]); when [full < 2] it is [0]
    and no iteration is a steady (unguarded) one, so the steady loop
    [for kt in [0, nm)] runs zero times and every k-tile goes through the
    guarded loop; when [full >= 2] it is the integer [full - 2]. *)
Lemma ots_steady_split_clamp : forall full : nat,
  Z.of_nat full < 2^64 ->
  (if (2 <=? Z.of_nat full) then (Z.of_nat full - 2) mod 2^64 else 0) = Z.of_nat (full - 2) /\
  ((full < 2)%nat -> (full - 2 = 0)%nat /\ forall kt, ots_steady_split full kt = false) /\
  ((2 <= full)%nat -> Z.of_nat (full - 2) = Z.of_nat full - 2 /\
                      forall kt, ots_steady_split full kt = Nat.ltb kt (full - 2)).
Proof.
  intros full Hf; split; [exact (ots_split_value full Hf) | split].
  - intros Hlt; assert (H0 : (full - 2 = 0)%nat) by lia; split; [exact H0|].
    intros kt; apply ots_steady_split_false; lia.
  - intros Hle; split; [lia | reflexivity].
Qed.

(** ** A tiny-shape instance with [FULL = kact / BK < 2]
    The tile ([BM = 16], [BN = 32], [BK = 8], [WM = 16], [WN = 32],
    [LM = 4]; [32] threads, [TM = TN = 4], [NL = 12]) at [M = P = 16],
    [N = 32] ([1 x 1] grid), with [rows = M] and any [kact < 2 * BK = 16]
    (so [kact <= P]) satisfies every plan- and shape-level hypothesis of
    [ots_finished_refines_ordered_tile_gemm] (the list of
    [ots_example_conditions]) while [FULL = kact / BK < 2]: [kact = 0, 4]
    give [FULL = 0] ([kact < BK]) and [kact = 8, 12] give [FULL = 1]
    ([kact = BK], [BK + 4]).  The steady loop is then empty and the candidate
    module decodes. *)
Definition ots_tiny_example_tile : gt_tile :=
  {| gt_bm := 16; gt_bn := 32; gt_bk := 8; gt_wm := 16; gt_wn := 32; gt_lm := 4 |}.
Definition ots_tiny_example_shape : gt_shape :=
  {| gt_rows_cap := 16; gt_columns := 32; gt_pitch := 16; gt_arith := GtFma;
     gt_operands := gt_row_major; gt_mask := GtMaskNone |}.
Definition ots_tiny_example_plan : ots_plan :=
  {| ots_shape := ots_tiny_example_shape; ots_tile := ots_tiny_example_tile;
     ots_a_extent := 256; ots_b_extent := 512; ots_c_extent := 512;
     ots_symbol := "ots_tiny_example"%string; ots_module := "kernels"%string; ots_wide := false; ots_late := false; ots_conv := None; ots_ep := None |}.
Definition ots_tiny_example_limit : nat := 49152.
Definition ots_tiny_example_rows : nat := 16.

Lemma ots_tiny_example_conditions : forall kact : nat,
  (kact < 2 * gt_bk (ots_tile ots_tiny_example_plan))%nat ->
  let plan := ots_tiny_example_plan in
  let s := ots_shape plan in
  let t := ots_tile plan in
  let M := gt_rows_cap s in let N := gt_columns s in let P := gt_pitch s in
  let rows := ots_tiny_example_rows in
  (kact / gt_bk t < 2)%nat /\
  gt_validb s t = true /\
  gt_print_tileb ots_tiny_example_limit t = true /\
  ots_layout_ok plan /\
  gt_mask s = GtMaskNone /\
  (gt_arith s = GtFma \/ gt_arith s = GtMulAdd) /\
  (ots_nl t <= 1024)%nat /\
  Z.of_nat M < 2^30 /\ Z.of_nat N < 2^30 /\ Z.of_nat P < 2^30 /\
  Z.of_nat (gt_grid s t) < 2^31 /\
  (rows <= M)%nat /\ (kact <= P)%nat /\
  Z.of_nat (M * P) <= ots_a_extent plan /\
  Z.of_nat (kact * N) <= ots_b_extent plan /\
  Z.of_nat (rows * N) <= ots_c_extent plan /\
  4 * ots_a_extent plan < 2^63 /\ 4 * ots_b_extent plan < 2^63 /\ 4 * ots_c_extent plan < 2^63 /\
  ots_symbol plan <> ""%string /\
  0 <= ots_a_extent plan < 2^63 /\ 0 <= ots_b_extent plan < 2^63 /\ 0 <= ots_c_extent plan < 2^63.
Proof.
  intros kact Hk; cbv zeta.
  change (gt_bk (ots_tile ots_tiny_example_plan)) with 8%nat in *.
  change (gt_pitch (ots_shape ots_tiny_example_plan)) with 16%nat.
  change (gt_columns (ots_shape ots_tiny_example_plan)) with 32%nat.
  change (ots_b_extent ots_tiny_example_plan) with 512.
  split; [apply Nat.Div0.div_lt_upper_bound; lia |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [unfold ots_layout_ok; simpl; split; simpl; first [reflexivity | exact I | intros Hbt; discriminate Hbt] |].
  split; [reflexivity |].
  split; [left; reflexivity |].
  split; [apply Nat.leb_le; vm_compute; reflexivity |].
  split; [apply Z.ltb_lt; vm_compute; reflexivity |].
  split; [apply Z.ltb_lt; vm_compute; reflexivity |].
  split; [apply Z.ltb_lt; vm_compute; reflexivity |].
  split; [apply Z.ltb_lt; vm_compute; reflexivity |].
  split; [apply Nat.leb_le; vm_compute; reflexivity |].
  split; [lia |].
  split; [apply Z.leb_le; vm_compute; reflexivity |].
  split; [lia |].
  repeat split;
    first [ discriminate
          | apply Z.leb_le; vm_compute; reflexivity
          | apply Z.ltb_lt; vm_compute; reflexivity ].
Qed.

(** The four representative counts and their full-tile counts. *)
Lemma ots_tiny_example_full_values :
  map (fun kact => (kact / gt_bk (ots_tile ots_tiny_example_plan))%nat) [0; 4; 8; 12]%nat = [0; 0; 1; 1]%nat.
Proof. reflexivity. Qed.

(** For every such [kact] the split bound is [0] and the steady loop is
    empty: every k-tile [kt < FULL] runs the guarded body. *)
Corollary ots_tiny_example_steady_empty : forall kact : nat,
  (kact < 2 * gt_bk (ots_tile ots_tiny_example_plan))%nat ->
  let full := (kact / gt_bk (ots_tile ots_tiny_example_plan))%nat in
  (full - 2 = 0)%nat /\
  (if (2 <=? Z.of_nat full) then (Z.of_nat full - 2) mod 2^64 else 0) = 0 /\
  forall kt, ots_steady_split full kt = false.
Proof.
  intros kact Hk full.
  destruct (ots_tiny_example_conditions kact Hk) as [Hfull _].
  fold full in Hfull.
  assert (Hf : Z.of_nat full < 2^64) by lia.
  destruct (ots_steady_split_clamp full Hf) as [Hsel [Hlt _]].
  destruct (Hlt Hfull) as [H0 Hsplit].
  split; [exact H0 | split; [rewrite Hsel, H0; reflexivity | exact Hsplit]].
Qed.

Corollary ots_tiny_example_decodes :
  exists decoded,
    decode_normalized_module Index64 (ots_candidate_module ots_tiny_example_plan) = Some (ots_decoded_module (ots_module ots_tiny_example_plan) decoded) /\
    select_decoded_kernel (ots_decoded_module (ots_module ots_tiny_example_plan) decoded) (ots_selector ots_tiny_example_plan) = Some decoded /\
    decoded_function_parameters decoded = ots_signature ots_tiny_example_plan /\
    decoded_function_body decoded = ots_structured_body ots_tiny_example_plan.
Proof.
  destruct (ots_tiny_example_conditions 0%nat ltac:(cbv; lia)) as [_ [Hv [Hp [Hops [Hmask [Harith [Hnl [HM [HN [HP [Hgrid
    [_ [_ [_ [_ [_ [_ [_ [_ [Hsym [Ha [Hb Hc]]]]]]]]]]]]]]]]]]]]]].
  destruct (ots_decode_module ots_tiny_example_plan ots_tiny_example_limit Hv Hp Hops Hmask Harith Hsym ltac:(cbn; discriminate) Ha Hb Hc HM HN HP Hgrid Hnl)
    as [decoded [_ [Hmod [Hsel [_ [_ [_ [Hparams [_ [_ [Hbody _]]]]]]]]]]].
  exists decoded; split; [exact Hmod | split; [exact Hsel | split; [exact Hparams | exact Hbody]]].
Qed.
