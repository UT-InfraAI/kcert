(** * Caller facts of the ordered-tile-sync contract (KCert #1649 Phase 1).
    A pass checks [ots_schema_ok plan schema]: the contract bounds the row
    count (parameter [3]) by [M] and the reduction count (parameter
    [ots_count_param plan]) by [P], makes [A] and [B] readable,
    word-aligned and fully initialized over their declared extents, makes [C]
    writable and word-aligned, and separates [C] from [A] and from [B]. Every
    caller accepted by such a contract then supplies exactly the invocation and
    memory facts the headline theorem
    [OtsCandidate.ots_finished_refines_ordered_tile_gemm] takes as hypotheses
    ([Hvalues_shape], [Hrows_le], [Hkact_le], [Ha_facts] .. [Hcaller_disjoint]).
    Mirrors [row_scan_stage.StagedContract.scan_caller_facts]. Nothing here
    depends on the candidate body. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits ExecutionOutcome RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref RankedLayout FiniteMemory KernelArguments TypedStorage TypedMemref
  OrderedTileGemm OrderedTileConv.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts base.ContractArguments base.ContractAlignment memory.RankOneAccess admission.ArgumentAdmission.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized OtsLayout OtsStructured OtsCandidate.
Import ListNotations.
Open Scope Z_scope.

Definition ots_parameters (plan : ots_plan) : list runtime_type :=
  match ots_conv plan with
  | Some _ =>
    match ots_ep_on plan with
    | Some _ =>
  [FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_b_extent plan));
   FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_a_extent plan));
   FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_d_extent plan));
   FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_c_extent plan));
   ScalarType Index]
    | None =>
  [FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_b_extent plan));
   FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_a_extent plan));
   FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_c_extent plan));
   ScalarType Index]
    end
  | None =>
  if ots_wide plan then
  [FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_a_extent plan));
   FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_b_extent plan));
   FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_c_extent plan));
   ScalarType Index; ScalarType Index; ScalarType Index]
  else
  [FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_a_extent plan));
   FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_b_extent plan));
   FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_c_extent plan));
   ScalarType Index; ScalarType Index]
  end.

Lemma ots_signature_parameters : forall plan, map snd (ots_signature plan) = ots_parameters plan.
Proof. intros plan; unfold ots_signature, ots_parameters; destruct (ots_conv plan); [destruct (ots_ep_on plan)|destruct (ots_wide plan)]; reflexivity. Qed.

(** The positions of [C] and of the row count: after the epilogue view
    (position [2]) when the epilogue is on. *)
Definition ots_c_pos (plan : ots_plan) : nat := match ots_ep_on plan with Some _ => 3%nat | None => 2%nat end.
Definition ots_rows_pos (plan : ots_plan) : nat := S (ots_c_pos plan).

Lemma ots_ep_on_conv_some : forall plan, ots_ep_on plan <> None -> exists cs, ots_conv plan = Some cs.
Proof.
  intros plan On; destruct (ots_ep_on plan) as [[ep cs]|] eqn:E; [|congruence].
  destruct (ots_ep_on_some plan ep cs E) as [_ [C _]]; exists cs; exact C.
Qed.

(** The parameter types at the positions the caller facts read. *)
Lemma ots_parameters_at : forall plan,
  nth_error (ots_parameters plan) (ots_view_a plan) = Some (FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_a_extent plan))) /\
  nth_error (ots_parameters plan) (ots_view_b plan) = Some (FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_b_extent plan))) /\
  nth_error (ots_parameters plan) (ots_c_pos plan) = Some (FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_c_extent plan))) /\
  nth_error (ots_parameters plan) (ots_rows_pos plan) = Some (ScalarType Index) /\
  (ots_conv plan = None -> nth_error (ots_parameters plan) (ots_count_param plan) = Some (ScalarType Index)) /\
  (ots_conv plan = None -> ots_wide plan = true -> nth_error (ots_parameters plan) 4 = Some (ScalarType Index)) /\
  (ots_ep_on plan <> None -> nth_error (ots_parameters plan) 2 = Some (FloatingMemrefType Binary32 (rank_one_constraints Store32 (ots_d_extent plan)))).
Proof.
  intros plan; unfold ots_parameters, ots_count_param, ots_view_a, ots_view_b, ots_rows_pos, ots_c_pos.
  destruct (ots_conv plan) eqn:Conv; [destruct (ots_ep_on plan) eqn:On|destruct (ots_wide plan)];
    try rewrite (ots_ep_on_gemm plan Conv);
    repeat split; first [reflexivity | intros _; reflexivity | intros _ _; reflexivity | intros W; discriminate W | intros _ W; discriminate W
      | intros W; exfalso; apply W; reflexivity
      | intros W; destruct (ots_ep_on_conv_some plan W) as [cs Cs]; rewrite Conv in Cs; discriminate Cs].
Qed.

(** ** The contract check *)
Definition ots_scalar_ok (schema : input_contract_schema) position upper :=
  match find_scalar_requirement (contract_scalars schema) position with
  | Some requirement => (0 <=? scalar_lower requirement) && (scalar_upper requirement <=? upper)
  | None => false end.
Definition ots_read_ok (schema : input_contract_schema) position extent :=
  match find_buffer_requirement (contract_buffers schema) position with
  | Some requirement => buffer_readable requirement && storage_alignment_compatibleb (buffer_alignment requirement) Store32 &&
      existsb (full_initialization_clause Store32 extent position) (buffer_initialized requirement)
  | None => false end.
Definition ots_write_ok (schema : input_contract_schema) position :=
  match find_buffer_requirement (contract_buffers schema) position with
  | Some requirement => buffer_writable requirement && storage_alignment_compatibleb (buffer_alignment requirement) Store32
  | None => false end.
Definition ots_apartb (schema : input_contract_schema) (i j : nat) :=
  existsb (fun pair => (Nat.eqb (fst pair) i && Nat.eqb (snd pair) j) || (Nat.eqb (fst pair) j && Nat.eqb (snd pair) i))
    (contract_separations schema).

(** The bounds are converted with [tc_fast_z] (equal to [Z.of_nat],
    [tc_fast_z_spec]): extracted [Z.of_nat] recurses once per unit, and a
    pitch of 2^19 overflows an 8 MiB stack (#1698). *)
Definition ots_schema_ok (plan : ots_plan) (schema : input_contract_schema) :=
  ots_scalar_ok schema (ots_rows_pos plan) (tc_fast_z (gt_rows_cap (ots_shape plan))) &&
  match ots_conv plan with
  | None => ots_scalar_ok schema (ots_count_param plan) (tc_fast_z (gt_pitch (ots_shape plan)))
  | Some cs => Nat.leb (oc_terms cs) (gt_pitch (ots_shape plan)) end &&
  ots_read_ok schema (ots_view_a plan) (ots_a_extent plan) && ots_read_ok schema (ots_view_b plan) (ots_b_extent plan) &&
  ots_write_ok schema (ots_c_pos plan) && ots_apartb schema (ots_view_a plan) (ots_c_pos plan) &&
  ots_apartb schema (ots_view_b plan) (ots_c_pos plan) &&
  match ots_ep_on plan with
  | None => true
  | Some _ => ots_read_ok schema 2 (ots_d_extent plan) && ots_apartb schema 2 (ots_c_pos plan)
  end.

Section Facts.
Variables (iw : index_width) (cfg : byte_memory_config).
Variables (plan : ots_plan) (schema : input_contract_schema) (values : list runtime_binding) (entries : list allocation_entry).
Hypothesis valid : input_contract_valid iw cfg (ots_parameters plan) schema values entries.
Hypothesis schema_ok : ots_schema_ok plan schema = true.

Lemma ots_buffer_view : forall position requirement view allocation,
  find_buffer_requirement (contract_buffers schema) position = Some requirement ->
  argument_view values position = Some view -> listed_memory entries (view_allocation view) = Some allocation -> view_offset view = 0 ->
  storage_alignment_compatibleb (buffer_alignment requirement) Store32 = true ->
  allocation_base allocation mod 4 = 0 /\ (buffer_readable requirement = true -> allocation_readable allocation = true) /\
  (buffer_writable requirement = true -> allocation_writable allocation = true) /\
  Forall (initialized_region_valid iw values allocation) (buffer_initialized requirement).
Proof.
  intros position requirement view allocation Found View Allocation Offset Compatible.
  destruct (find_buffer_requirement_sound _ _ _ Found) as [Inside Position].
  destruct (input_contract_buffer_fact _ _ _ _ _ _ _ valid Inside) as [view' [allocation' [View' [Allocation' [_ [Base [_ [Read [Write Init]]]]]]]]].
  rewrite Position in View'; rewrite View in View'; injection View' as <-.
  rewrite Allocation in Allocation'; injection Allocation' as <-.
  rewrite Offset, Z.mul_0_r, Z.add_0_r in Base.
  split; [exact (stronger_alignment_respects_storage _ Store32 _ Compatible Base) | split; [exact Read | split; [exact Write | exact Init]]].
Qed.

Lemma ots_scalar_bound : forall position upper value,
  ots_scalar_ok schema position upper = true ->
  nth_error (ots_parameters plan) position = Some (ScalarType Index) -> nth_error values position = Some value ->
  exists bits, value = ScalarBinding (Bits Index bits) /\ 0 <= bits <= upper.
Proof.
  intros position upper value Ok Typed Value.
  unfold ots_scalar_ok in Ok.
  destruct (find_scalar_requirement (contract_scalars schema) position) as [requirement|] eqn:Requirement; [|discriminate].
  apply Bool.andb_true_iff in Ok as [Lower Upper]; apply Z.leb_le in Lower; apply Z.leb_le in Upper.
  destruct (checked_argument_bound _ _ _ _ _ _ _ _ valid Requirement) as [number [Number Bounds]].
  destruct (input_contract_integer_argument _ _ _ _ _ _ position Index value valid Typed Value) as [bits [E Bits_ok]].
  unfold argument_integer in Number; rewrite Value, E in Number; rewrite (proj2 (value_wfb_spec _ _) Bits_ok) in Number.
  injection Number as Number.
  assert (Signed : signed_bits iw Index bits = bits) by (apply signed_nonnegative_canonical; [exact Bits_ok | lia]).
  rewrite Signed in Number; subst number.
  exists bits; split; [exact E | lia].
Qed.

Lemma ots_apart : forall i j vi vj,
  ots_apartb schema i j = true -> argument_view values i = Some vi -> argument_view values j = Some vj ->
  view_allocation vi <> view_allocation vj.
Proof.
  intros i j vi vj Apart Vi Vj.
  apply existsb_exists in Apart as [[first second] [Inside Pair]]; cbn [fst snd] in Pair.
  pose proof (input_contract_separation_fact _ _ _ _ _ _ _ valid Inside) as [left [right [Left [Right Different]]]].
  cbn [fst snd] in Left, Right.
  apply Bool.orb_true_iff in Pair as [Pair | Pair]; apply Bool.andb_true_iff in Pair as [F S];
    apply Nat.eqb_eq in F, S; subst first second.
  - rewrite Vi in Left; rewrite Vj in Right; injection Left as <-; injection Right as <-; exact Different.
  - rewrite Vj in Left; rewrite Vi in Right; injection Left as <-; injection Right as <-; intros E; exact (Different (eq_sym E)).
Qed.

(** The caller-facts lemma: every accepted caller supplies the headline's
    invocation and memory hypotheses. *)
Theorem ots_caller_facts : exists va vb vc vd alloc_a alloc_b alloc_c alloc_d rows kact spare,
  values = ots_values plan va vb vc vd rows kact spare /\
  (rows <= gt_rows_cap (ots_shape plan))%nat /\ (kact <= gt_pitch (ots_shape plan))%nat /\ ots_count_ok plan kact /\
  view_facts iw cfg (listed_memory entries) va (ots_a_extent plan) alloc_a /\ allocation_readable alloc_a = true /\
  initialized_bytes alloc_a 0 (4 * ots_a_extent plan) /\
  view_facts iw cfg (listed_memory entries) vb (ots_b_extent plan) alloc_b /\ allocation_readable alloc_b = true /\
  initialized_bytes alloc_b 0 (4 * ots_b_extent plan) /\
  view_facts iw cfg (listed_memory entries) vc (ots_c_extent plan) alloc_c /\ allocation_writable alloc_c = true /\
  view_allocation va <> view_allocation vc /\ view_allocation vb <> view_allocation vc /\
  allocations_disjoint (listed_memory entries) /\
  (ots_ep_on plan <> None -> view_facts iw cfg (listed_memory entries) vd (ots_d_extent plan) alloc_d) /\
  (ots_ep_on plan <> None -> allocation_readable alloc_d = true) /\
  (ots_ep_on plan <> None -> initialized_bytes alloc_d 0 (4 * ots_d_extent plan)) /\
  (ots_ep_on plan <> None -> view_allocation vd <> view_allocation vc).
Proof.
  pose proof valid as [Types _].
  destruct (ots_parameters_at plan) as [P0 [P1 [P2 [P3 [Pk [P4 Pd]]]]]].
  assert (Shape : exists v0 v1 v2 v3 vk vs vdd,
    nth_error values (ots_view_a plan) = Some v0 /\ nth_error values (ots_view_b plan) = Some v1 /\
    nth_error values (ots_c_pos plan) = Some v2 /\
    nth_error values (ots_rows_pos plan) = Some v3 /\ (ots_conv plan = None -> nth_error values (ots_count_param plan) = Some vk) /\
    (ots_conv plan = None -> ots_wide plan = true -> nth_error values 4 = Some vs) /\
    (ots_ep_on plan <> None -> nth_error values 2 = Some vdd) /\
    values = match ots_conv plan with
      | Some _ => match ots_ep_on plan with Some _ => [v1; v0; vdd; v2; v3] | None => [v1; v0; v2; v3] end
      | None => if ots_wide plan then [v0; v1; v2; v3; vs; vk] else [v0; v1; v2; v3; vk] end).
  { pose proof (Forall2_length Types) as L; clear -L; unfold ots_parameters in L;
      unfold ots_count_param, ots_view_a, ots_view_b, ots_rows_pos, ots_c_pos.
    destruct (ots_conv plan) eqn:Conv; [destruct (ots_ep_on plan) eqn:On|destruct (ots_wide plan)]; cbn in L;
      destruct values as [|v0 [|v1 [|v2 [|v3 [|v4 [|v5 [|]]]]]]]; cbn in L; try discriminate.
    - exists v1, v0, v3, v4, v4, v4, v2; repeat split; first [reflexivity | intros W; discriminate W | intros _; reflexivity].
    - exists v1, v0, v2, v3, v3, v3, v3; repeat split; first [reflexivity | intros W; discriminate W | intros W; exfalso; apply W; reflexivity].
    - assert (On : ots_ep_on plan = None) by (destruct (ots_ep_on plan) eqn:E; [|reflexivity];
        destruct (ots_ep_on_conv_some plan ltac:(rewrite E; discriminate)) as [cs Cs]; congruence).
      rewrite On; exists v0, v1, v2, v3, v5, v4, v4; repeat split; first [reflexivity | intros _; reflexivity | intros _ _; reflexivity | intros W; exfalso; apply W; reflexivity].
    - assert (On : ots_ep_on plan = None) by (destruct (ots_ep_on plan) eqn:E; [|reflexivity];
        destruct (ots_ep_on_conv_some plan ltac:(rewrite E; discriminate)) as [cs Cs]; congruence).
      rewrite On; exists v0, v1, v2, v3, v4, v4, v4; repeat split; first [reflexivity | intros _; reflexivity | intros _ W; discriminate W | intros W; exfalso; apply W; reflexivity]. }
  destruct Shape as [v0 [v1 [v2 [v3 [vk [vs [vdd [N0 [N1 [N2 [N3 [Nk [N4 [Nd Values]]]]]]]]]]]]]].
  destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ (ots_view_a plan) Binary32 Store32 (ots_a_extent plan) v0 valid P0 N0)
    as [va [alloc_a [E0 [View0 [Found0 [Live0 [Global0 [Admit0 [Element0 [_ [Offset0 [Extents0 [Strides0 _]]]]]]]]]]]]].
  destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ (ots_view_b plan) Binary32 Store32 (ots_b_extent plan) v1 valid P1 N1)
    as [vb [alloc_b [E1 [View1 [Found1 [Live1 [Global1 [Admit1 [Element1 [_ [Offset1 [Extents1 [Strides1 _]]]]]]]]]]]]].
  destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ (ots_c_pos plan) Binary32 Store32 (ots_c_extent plan) v2 valid P2 N2)
    as [vc [alloc_c [E2 [View2 [Found2 [Live2 [Global2 [Admit2 [Element2 [_ [Offset2 [Extents2 [Strides2 _]]]]]]]]]]]]].
  pose proof schema_ok as Schema; unfold ots_schema_ok in Schema; rewrite !tc_fast_z_spec, !Bool.andb_true_iff in Schema.
  destruct Schema as [[[[[[[Rows Count] Read0] Read1] Write2] Apart0] Apart1] DOk].
  destruct (ots_scalar_bound (ots_rows_pos plan) _ v3 Rows P3 N3) as [rows [E3 RowsRange]].
  assert (Counted : exists kact, (ots_conv plan = None -> vk = ScalarBinding (Bits Index kact)) /\
    0 <= kact <= Z.of_nat (gt_pitch (ots_shape plan)) /\ ots_count_ok plan (Z.to_nat kact)).
  { unfold ots_count_ok; destruct (ots_conv plan) as [cs|].
    - apply Nat.leb_le in Count; exists (Z.of_nat (oc_terms cs)); rewrite Nat2Z.id.
      split; [intros W; discriminate W | split; [lia | reflexivity]].
    - destruct (ots_scalar_bound (ots_count_param plan) _ vk Count (Pk eq_refl) (Nk eq_refl)) as [kact [Ek CountRange]].
      exists kact; split; [intros _; exact Ek | split; [exact CountRange | lia]]. }
  destruct Counted as [kact [Ek [CountRange CountOk]]].
  assert (Spare : exists spare, ots_conv plan = None -> ots_wide plan = true -> vs = ScalarBinding (Bits Index spare)).
  { destruct (ots_conv plan); [exists 0; intros W; discriminate W|]; destruct (ots_wide plan) eqn:Wide.
    - destruct (input_contract_integer_argument _ _ _ _ _ _ 4 Index vs valid (P4 eq_refl eq_refl) (N4 eq_refl eq_refl)) as [bits [E _]].
      exists bits; intros _ _; exact E.
    - exists 0; intros _ W; discriminate W. }
  destruct Spare as [spare Spare].
  unfold ots_read_ok in Read0, Read1; unfold ots_write_ok in Write2.
  destruct (find_buffer_requirement (contract_buffers schema) (ots_view_a plan)) as [r0|] eqn:R0; [|discriminate].
  destruct (find_buffer_requirement (contract_buffers schema) (ots_view_b plan)) as [r1|] eqn:R1; [|discriminate].
  destruct (find_buffer_requirement (contract_buffers schema) (ots_c_pos plan)) as [r2|] eqn:R2; [|discriminate].
  apply Bool.andb_true_iff in Read0 as [Read0 Clause0]; apply Bool.andb_true_iff in Read0 as [Readable0 Compatible0].
  apply Bool.andb_true_iff in Read1 as [Read1 Clause1]; apply Bool.andb_true_iff in Read1 as [Readable1 Compatible1].
  apply Bool.andb_true_iff in Write2 as [Writable2 Compatible2].
  destruct (ots_buffer_view (ots_view_a plan) r0 va alloc_a R0 View0 Found0 Offset0 Compatible0) as [Base0 [Rd0 [_ Init0]]].
  destruct (ots_buffer_view (ots_view_b plan) r1 vb alloc_b R1 View1 Found1 Offset1 Compatible1) as [Base1 [Rd1 [_ Init1]]].
  destruct (ots_buffer_view (ots_c_pos plan) r2 vc alloc_c R2 View2 Found2 Offset2 Compatible2) as [Base2 [_ [Wr2 _]]].
  pose proof (full_initialization_clause_sound _ _ _ Store32 (ots_a_extent plan) (ots_view_a plan) va _ View0 Offset0 Init0 Clause0) as Initialized0.
  pose proof (full_initialization_clause_sound _ _ _ Store32 (ots_b_extent plan) (ots_view_b plan) vb _ View1 Offset1 Init1 Clause1) as Initialized1.
  (* The epilogue view, when the epilogue is on. *)
  assert (DFacts : exists vd alloc_d,
    (ots_ep_on plan <> None -> vdd = FloatingMemrefBinding Binary32 vd) /\
    (ots_ep_on plan <> None -> view_facts iw cfg (listed_memory entries) vd (ots_d_extent plan) alloc_d) /\
    (ots_ep_on plan <> None -> allocation_readable alloc_d = true) /\
    (ots_ep_on plan <> None -> initialized_bytes alloc_d 0 (4 * ots_d_extent plan)) /\
    (ots_ep_on plan <> None -> view_allocation vd <> view_allocation vc)).
  { destruct (ots_ep_on plan) as [epc|] eqn:On.
    2: { exists vc, alloc_c; repeat (split; [intros W; exfalso; apply W; reflexivity|]); intros W; exfalso; apply W; reflexivity. }
    assert (On' : ots_ep_on plan <> None) by (rewrite On; discriminate).
    apply Bool.andb_true_iff in DOk as [Readd Apartd]; unfold ots_read_ok in Readd.
    destruct (find_buffer_requirement (contract_buffers schema) 2) as [rd|] eqn:Rd; [|discriminate].
    apply Bool.andb_true_iff in Readd as [Readd Claused]; apply Bool.andb_true_iff in Readd as [Readabled Compatibled].
    destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ 2 Binary32 Store32 (ots_d_extent plan) vdd valid (Pd ltac:(first [exact On' | discriminate])) (Nd ltac:(first [exact On' | discriminate])))
      as [vd [alloc_d [Ed [Viewd [Foundd [Lived [Globald [Admitd [Elementd [_ [Offsetd [Extentsd [Stridesd _]]]]]]]]]]]]].
    destruct (ots_buffer_view 2 rd vd alloc_d Rd Viewd Foundd Offsetd Compatibled) as [Based [Rdd [_ Initd]]].
    pose proof (full_initialization_clause_sound _ _ _ Store32 (ots_d_extent plan) 2 vd _ Viewd Offsetd Initd Claused) as Initializedd.
    exists vd, alloc_d; split; [intros _; exact Ed|]; split; [intros _; repeat split; assumption|].
    split; [intros _; exact (Rdd Readabled)|]; split; [intros _; exact Initializedd|].
    intros _; exact (ots_apart 2 (ots_c_pos plan) vd vc Apartd Viewd View2). }
  destruct DFacts as [vd [alloc_d [Ed [DF [DR [DI DC]]]]]].
  exists va, vb, vc, vd, alloc_a, alloc_b, alloc_c, alloc_d, (Z.to_nat rows), (Z.to_nat kact), spare.
  split.
  { rewrite Values; unfold ots_values; rewrite E0, E1, E2, E3, !Z2Nat.id by lia.
    destruct (ots_conv plan) as [cs|]; [destruct (ots_ep_on plan) eqn:On; [rewrite (Ed ltac:(first [discriminate | rewrite On; discriminate])) |]; reflexivity|].
    rewrite (Ek eq_refl).
    destruct (ots_wide plan); [rewrite (Spare eq_refl eq_refl)|]; reflexivity. }
  split; [lia|]; split; [lia|]; split; [exact CountOk|].
  split; [repeat split; assumption|]; split; [exact (Rd0 Readable0)|]; split; [exact Initialized0|].
  split; [repeat split; assumption|]; split; [exact (Rd1 Readable1)|]; split; [exact Initialized1|].
  split; [repeat split; assumption|]; split; [exact (Wr2 Writable2)|].
  split; [exact (ots_apart (ots_view_a plan) (ots_c_pos plan) va vc Apart0 View0 View2)|].
  split; [exact (ots_apart (ots_view_b plan) (ots_c_pos plan) vb vc Apart1 View1 View2)|].
  split; [exact (input_contract_memory_disjoint _ _ _ _ _ _ valid)|].
  split; [exact DF|]; split; [exact DR|]; split; [exact DI | exact DC].
Qed.
End Facts.
