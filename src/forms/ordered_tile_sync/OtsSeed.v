(** * Launch pool and initial seed environment for the ordered tiled GEMM
    candidate (KCert #1649 Phase 1).

    The candidate launches [blocks] workgroups of [tpb] threads each
    ([dim_x = Z.of_nat blocks], [dim_x = Z.of_nat tpb]). Thread [index] of the
    initial pool has [tid = index mod tpb] and [tile = index / tpb]. Every
    thread starts with the caller arguments ([ots_signature]) and its
    workgroup's two static scratch arrays ([id_as], [id_bs]). *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext CompactParticipants
  ThreadStep Interleaving Barrier KernelArguments Invocation StaticAttributions
  AttributedInvocation LaunchCoverage OrderedTileGemm.
From Kcert.Analyses Require Import base.InputFacts base.ContractArguments memory.RankOneAccess
  coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhasePlan.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized OtsLayout OtsStructured OtsPhaseSteps OtsSetup.
Import ListNotations.
Open Scope Z_scope.

Definition ots_declarations (bt : bool) (t : gt_tile) : list static_attribution :=
  [ots_as_declaration t; ots_bs_declaration bt t].

(* [ots_signature] is defined in [OtsStructured], where [ots_decode_function] reports it. *)

Definition ots_launch (blocks tpb : nat) : launch_shape :=
  {| launch_grid := {| dim_x := Z.of_nat blocks; dim_y := 1; dim_z := 1 |};
     launch_block := {| dim_x := Z.of_nat tpb; dim_y := 1; dim_z := 1 |} |}.

Definition ots_thread_tid (thread : barrier_thread) : Z :=
  gpu_identity_value (thread_context (collective_thread thread)) GpuThreadId AxisX.

Definition ots_thread_tile (thread : barrier_thread) : Z :=
  gpu_identity_value (thread_context (collective_thread thread)) GpuBlockId AxisX.

Section LaunchPool.
Variable blocks tpb : nat.
Hypothesis blocks_pos : (0 < blocks)%nat.
Hypothesis tpb_pos : (0 < tpb)%nat.
Local Notation shape := (ots_launch blocks tpb).

Lemma ots_participant_ids : forall ordinal,
  0 <= ordinal < Z.of_nat tpb * Z.of_nat blocks ->
  gpu_identity_value (launch_participant_context shape ordinal) GpuThreadId AxisX = ordinal mod Z.of_nat tpb /\
  gpu_identity_value (launch_participant_context shape ordinal) GpuBlockId AxisX = ordinal / Z.of_nat tpb /\
  physical_access_context (launch_participant_context shape ordinal) =
    {| context_block := Z.to_N (ordinal / Z.of_nat tpb);
       context_thread := Z.to_N (ordinal mod Z.of_nat tpb) |}.
Proof.
  intros ordinal Range.
  assert (Htpb : 0 < Z.of_nat tpb) by lia.
  assert (Hblk : 0 < Z.of_nat blocks) by lia.
  assert (Hblock : 0 <= ordinal / Z.of_nat tpb < Z.of_nat blocks).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (Hmod : 0 <= ordinal mod Z.of_nat tpb < Z.of_nat tpb) by (apply Z.mod_pos_bound; lia).
  unfold launch_participant_context, gpu_identity_value, physical_access_context,
    delinearize_coordinates, linearize_coordinates.
  unfold dimensions_volume; cbn [launch_block launch_grid dim_x dim_y dim_z axis_component
    context_block_coordinates context_thread_coordinates context_launch ots_launch].
  rewrite ?Z.mul_1_r, ?Z.mul_1_l, ?Z.div_1_r, ?Z.mod_1_r.
  rewrite (Z.mod_small (ordinal / Z.of_nat tpb) (Z.of_nat blocks)) by lia.
  replace ((ordinal mod Z.of_nat tpb) mod Z.of_nat tpb) with (ordinal mod Z.of_nat tpb)
    by (rewrite Z.mod_mod; lia).
  assert (Small1 : (ordinal / Z.of_nat tpb) / Z.of_nat blocks = 0) by (apply Z.div_small; lia).
  assert (Small2 : (ordinal mod Z.of_nat tpb) / Z.of_nat tpb = 0) by (apply Z.div_small; lia).
  rewrite Small1, Small2; split; [reflexivity | split; [reflexivity |]].
  f_equal; f_equal; lia.
Qed.

Variable threads : list barrier_thread.
Hypothesis order : coalesced_pool_order shape threads.

Lemma ots_pool_length : List.length threads = (tpb * blocks)%nat.
Proof.
  rewrite (coalesced_pool_order_length _ _ order); unfold launch_participant_count, dimensions_volume.
  cbn [launch_grid launch_block dim_x dim_y dim_z ots_launch].
  replace (Z.of_nat blocks * 1 * 1 * (Z.of_nat tpb * 1 * 1)) with (Z.of_nat (tpb * blocks)) by lia.
  apply Nat2Z.id.
Qed.

Theorem ots_pool_index_ids : forall index thread,
  nth_error threads index = Some thread ->
  ots_thread_tid thread = Z.of_nat (index mod tpb) /\
  ots_thread_tile thread = Z.of_nat (index / tpb) /\
  block_of_thread thread = Z.to_N (Z.of_nat (index / tpb)) /\
  (index < tpb * blocks)%nat.
Proof.
  intros index thread Found.
  assert (Below : (index < tpb * blocks)%nat)
    by (rewrite <- ots_pool_length; apply nth_error_Some; rewrite Found; discriminate).
  pose proof (coalesced_pool_order_context _ _ _ _ order Found) as Context.
  destruct (ots_participant_ids (Z.of_nat index) ltac:(lia)) as [Lane [Block Owner]].
  unfold ots_thread_tid, ots_thread_tile, block_of_thread.
  rewrite Context, Lane, Block, Owner.
  rewrite <- Nat2Z.inj_mod, <- Nat2Z.inj_div by lia.
  repeat split; try reflexivity; exact Below.
Qed.

Theorem ots_pool_cover : forall tile tid,
  (tile < blocks)%nat -> (tid < tpb)%nat ->
  exists index thread,
    nth_error threads index = Some thread /\
    ots_thread_tile thread = Z.of_nat tile /\
    ots_thread_tid thread = Z.of_nat tid.
Proof.
  intros tile tid Htile Htid.
  set (index := (tile * tpb + tid)%nat).
  assert (Below : (index < List.length threads)%nat).
  { rewrite ots_pool_length; unfold index; clear -Htile Htid; nia. }
  destruct (nth_error threads index) as [thread|] eqn:Found; [| apply nth_error_None in Found; lia].
  exists index, thread; split; [exact Found |].
  destruct (ots_pool_index_ids index thread Found) as [L [B _]].
  unfold index in L, B.
  assert (Hdiv : ((tile * tpb + tid) / tpb = tile)%nat).
  { symmetry; apply (Nat.div_unique (tile * tpb + tid) tpb tile tid); lia. }
  assert (Hmod : ((tile * tpb + tid) mod tpb = tid)%nat).
  { symmetry; apply (Nat.mod_unique (tile * tpb + tid) tpb tile tid); lia. }
  rewrite Hdiv in B; rewrite Hmod in L; split; assumption.
Qed.

Theorem ots_pool_unique : forall first second left right,
  nth_error threads first = Some left ->
  nth_error threads second = Some right ->
  ots_thread_tile left = ots_thread_tile right ->
  ots_thread_tid left = ots_thread_tid right ->
  first = second.
Proof.
  intros first second left right Left Right Tiles Tids.
  destruct (ots_pool_index_ids first left Left) as [L1 [B1 _]].
  destruct (ots_pool_index_ids second right Right) as [L2 [B2 _]].
  rewrite L1, L2 in Tids; rewrite B1, B2 in Tiles.
  assert (Hdm1 := Nat.div_mod_eq first tpb).
  assert (Hdm2 := Nat.div_mod_eq second tpb).
  lia.
Qed.

Lemma ots_pool_ranges : forall index thread,
  nth_error threads index = Some thread ->
  (Z.to_nat (ots_thread_tid thread) < tpb)%nat /\
  (Z.to_nat (ots_thread_tile thread) < blocks)%nat /\
  0 <= ots_thread_tid thread /\
  0 <= ots_thread_tile thread /\
  block_of_thread thread = Z.to_N (ots_thread_tile thread).
Proof.
  intros index thread Found.
  destruct (ots_pool_index_ids index thread Found) as [L [B [Id Below]]].
  rewrite L, B, Id, !Nat2Z.id.
  assert (Hmod : (index mod tpb < tpb)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hdiv : (index / tpb < blocks)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  repeat split; try lia; reflexivity.
Qed.

End LaunchPool.

Section Seed.
Variable plan : ots_plan.
Local Notation t := (ots_tile plan).
Variables (values : list runtime_binding) (va vb vc vd : memref_descriptor) (rows kact : nat) (spare : Z).
Hypothesis values_shape : values = ots_values plan va vb vc vd rows kact spare.
Hypothesis count_ok : ots_count_ok plan kact.
Variables (instances : list attribution_instance) (owner : access_context)
          (as_inst bs_inst : attribution_instance).
Hypothesis as_lookup :
  lookup_instance instances (attribution_key (ots_as_declaration t) owner) = Some as_inst.
Hypothesis bs_lookup :
  lookup_instance instances (attribution_key (ots_bs_declaration (ots_btr plan) t) owner) = Some bs_inst.
Local Notation vas := (attribution_descriptor (ots_as_declaration t) (instance_reservation as_inst)).
Local Notation vbs := (attribution_descriptor (ots_bs_declaration (ots_btr plan) t) (instance_reservation bs_inst)).

Theorem ots_seed : forall arguments env,
  attach_arguments (ots_signature plan) values = Returned arguments ->
  bind_attributions (argument_environment arguments) (ots_declarations (ots_btr plan) t) instances owner = Returned env ->
  ots_seed_env plan va vb vc vd vas vbs rows kact env.
Proof.
  intros arguments env Attached Bound; subst values.
  unfold ots_values, ots_signature in Attached; revert Attached.
  destruct (ots_conv plan) as [cs|] eqn:Conv; [destruct (ots_ep_on plan) as [epc|] eqn:On|destruct (ots_wide plan) eqn:Wide]; intros Attached;
  cbn [attach_arguments bind_execution] in Attached; injection Attached as <-;
  unfold ots_declarations in Bound; cbn [bind_attributions] in Bound;
  rewrite as_lookup in Bound;
  unfold attribution_binding in Bound; cbn [attribution_format attribution_identity ots_as_declaration] in Bound;
  match type of Bound with context [argument_environment ?args] =>
    assert (Harg_none : forall id, (7 <= id)%nat -> argument_environment args id = None)
      by (intros id Hid; unfold argument_environment, lookup_argument; cbn [argument_identity];
          unfold id_a, id_b, id_c, id_d, id_rows, id_c_ep, id_rows_ep, id_spare;
          repeat match goal with |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y); [lia|] end; reflexivity)
  end;
  rewrite bind_fresh_extend in Bound by (apply Harg_none; unfold id_as; lia);
  cbn [bind_execution] in Bound; rewrite bs_lookup in Bound;
  unfold attribution_binding in Bound; cbn [attribution_format attribution_identity ots_bs_declaration] in Bound;
  rewrite bind_fresh_extend in Bound by (rewrite extend_other by (unfold id_as, id_bs; lia); apply Harg_none; unfold id_bs; lia);
  cbn [bind_execution] in Bound; injection Bound as <-;
  constructor; unfold ots_view_a, ots_view_b; rewrite ?Conv.
  all: try (rewrite (ots_id_c_off plan) by first [exact On | exact (ots_ep_on_gemm plan Conv)]).
  all: try (rewrite (ots_id_c_on plan) by (rewrite On; discriminate)).
  all: try (rewrite (ots_id_rows_off plan) by first [exact On | exact (ots_ep_on_gemm plan Conv)]).
  all: try (rewrite (ots_id_rows_on plan) by (rewrite On; discriminate)).
  all: try (unfold ots_count_ok in count_ok; rewrite Conv in count_ok; exact count_ok).
  all: try (rewrite !extend_other by (unfold id_a, id_as, id_bs; lia); reflexivity).
  all: try (rewrite !extend_other by (unfold id_b, id_as, id_bs; lia); reflexivity).
  all: try (rewrite !extend_other by (unfold id_c, id_as, id_bs; lia); reflexivity).
  all: try (rewrite !extend_other by (unfold id_rows, id_as, id_bs; lia); reflexivity).
  all: try (rewrite !extend_other by (unfold id_c_ep, id_as, id_bs; lia); reflexivity).
  all: try (rewrite !extend_other by (unfold id_rows_ep, id_as, id_bs; lia); reflexivity).
  all: try (intros _; rewrite !extend_other by (unfold id_d, id_as, id_bs; lia); reflexivity).
  all: try (intros E; exfalso; apply E; exact On).
  all: try (intros E; exfalso; apply E; exact (ots_ep_on_gemm plan Conv)).
  all: try (unfold ots_count_param; rewrite Wide; rewrite !extend_other by (unfold id_as, id_bs; lia); reflexivity).
  all: try (rewrite extend_other by (unfold id_as, id_bs; lia); rewrite extend_same; reflexivity).
  all: try (rewrite extend_same; reflexivity).
  all: intros id Hge Hnas Hnbs; rewrite !extend_other by assumption; apply Harg_none; lia.
Qed.

End Seed.
