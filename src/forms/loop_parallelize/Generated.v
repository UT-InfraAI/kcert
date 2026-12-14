(** * Exact operational values from the seven generated instructions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep CompactParticipants.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LaunchAdmission affine.GridStride execution.IterationFootprints prefix.PurePrefix base.BoundedEnvironment prefix.PurePrefixCorrespondence.
From Kcert.Forms.loop_parallelize Require Import Rewrite Decoded.
Import ListNotations.
Open Scope Z_scope.

Lemma parallel_pure_query_binding : forall iw limits context kind id env local,
  eval_pure_instruction iw (PhysicalContext limits context) (parallel_decoded_identity kind id) env=Returned local ->
  bind_fresh env id (ScalarBinding (Bits Index (gpu_identity_value context kind AxisX)))=Returned local.
Proof.
  intros iw limits context kind id env local E;unfold eval_pure_instruction,parallel_decoded_identity in E.
  destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution lookup_scalars] in E;try discriminate.
  destruct (eval_gpu_identity _ _ _ _ _) as [value|r| |r|r] eqn:Equery;cbn [bind_execution] in E;try discriminate.
  destruct (eval_gpu_identity_exact _ _ _ _ _ _ Equery) as [_ [_ [_ [_ Evalue]]]].
  cbn [identity_kind identity_axis] in Evalue;subst value;exact E.
Qed.

Lemma parallel_generated_fresh_below : forall base,
  forallb (fresh_pure_instructionb base) (parallel_decoded_generated base)=true.
Proof.
  intros;unfold parallel_decoded_generated,parallel_decoded_identity,fresh_pure_instructionb,pure_instruction_result;
    cbn [forallb];repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.leb_le;lia.
Qed.
Theorem parallel_generated_preserves_original : forall base iw context first second,
  eval_pure_prefix iw context (parallel_decoded_generated base) first=Returned second ->
  environments_agree_below base first second.
Proof. intros;eapply pure_prefix_preserves_below;[apply parallel_generated_fresh_below|exact H]. Qed.
Lemma parallel_participant_count : forall grid block,
  launch_participant_count (parallel_shape grid block)=grid_stride grid block.
Proof. intros;unfold launch_participant_count,dimensions_volume,parallel_shape,grid_stride;cbn;ring. Qed.

Lemma parallel_pure_binary_binding : forall iw limits context kind id first second x y env local,
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  env first=Some (ScalarBinding (Bits Index x)) -> env second=Some (ScalarBinding (Bits Index y)) ->
  value_well_formed iw (Bits Index x) -> value_well_formed iw (Bits Index y) ->
  value_well_formed iw (Bits Index (index_arithmetic_value kind x y)) ->
  eval_pure_instruction iw (PhysicalContext limits context)
    (ScalarInstruction id (index_arithmetic_operation kind) [first;second]) env=Returned local ->
  bind_fresh env id (ScalarBinding (Bits Index (index_arithmetic_value kind x y)))=Returned local.
Proof.
  intros iw limits context kind id first second x y env local Hcontext Hfirst Hsecond Hx Hy Hvalue E.
  unfold eval_pure_instruction in E;rewrite Hcontext in E;cbn [bind_execution lookup_scalars] in E.
  rewrite Hfirst,Hsecond in E;cbn [bind_execution] in E.
  rewrite (index_arithmetic_eval _ _ _ _ Hx Hy) in E;cbn [bind_execution] in E.
  unfold make_bits in E;rewrite (normalize_bits_small _ _ _ Hvalue) in E;exact E.
Qed.

Theorem parallel_generated_bindings : forall base iw limits context grid block env local,
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  context_launch context=parallel_shape grid block -> 0<grid*block<scalar_half iw Index ->
  eval_pure_prefix iw (PhysicalContext limits context) (parallel_decoded_generated base) env=Returned local ->
  local (base+5)%nat=Some (ScalarBinding (Bits Index
    (grid_stride_start block (dim_x (context_block_coordinates context)) (dim_x (context_thread_coordinates context))))) /\
  local (base+6)%nat=Some (ScalarBinding (Bits Index (grid_stride grid block))).
Proof.
  intros base iw limits context grid block env local Hcontext Hshape Hstride E.
  pose (b:=dim_x (context_block_coordinates context));pose (t:=dim_x (context_thread_coordinates context)).
  destruct (check_physical_execution_context_sound _ _ _ Hcontext) as [Eiw [Hlimits [Hlaunch [Hb Ht]]]].
  pose proof (axis_coordinates_range _ _ AxisX Hb) as Hbrange.
  pose proof (axis_coordinates_range _ _ AxisX Ht) as Htrange.
  rewrite Hshape in Hbrange,Htrange,Hlaunch.
  destruct Hlaunch as [Hg [Hblock Hrest]].
  cbn [parallel_shape launch_grid launch_block axis_component] in Hbrange,Htrange.
  fold b in Hbrange;fold t in Htrange.
  assert (Hgrid:0<grid) by (exact (proj1 Hg)).
  assert (Hblockpositive:0<block) by (exact (proj1 Hblock)).
  assert (Hstart:0<=b*block+t<grid*block).
  { exact (grid_stride_start_range _ _ _ _ Hgrid Hblockpositive Hbrange Htrange). }
  assert (Hproduct:0<=b*block<grid*block) by nia.
  assert (Hvalid:forall value,0<=value<scalar_half iw Index -> value_well_formed iw (Bits Index value)).
  { intros value Hv;unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  cbn [parallel_decoded_generated eval_pure_prefix] in E.
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (parallel_decoded_identity GpuBlockId base) env)
    as [e1|r| |r|r] eqn:E0;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (parallel_decoded_identity GpuThreadId (base+1)%nat) e1)
    as [e2|r| |r|r] eqn:E1;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (parallel_decoded_identity GpuBlockDim (base+2)%nat) e2)
    as [e3|r| |r|r] eqn:E2;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (parallel_decoded_identity GpuGridDim (base+3)%nat) e3)
    as [e4|r| |r|r] eqn:E3;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  destruct (eval_pure_instruction iw (PhysicalContext limits context)
    (ScalarInstruction (base+4)%nat (index_arithmetic_operation IndexProduct) [base;(base+2)%nat]) e4)
    as [e5|r| |r|r] eqn:E4;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  destruct (eval_pure_instruction iw (PhysicalContext limits context)
    (ScalarInstruction (base+5)%nat (index_arithmetic_operation IndexSum) [(base+4)%nat;(base+1)%nat]) e5)
    as [e6|r| |r|r] eqn:E5;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  destruct (eval_pure_instruction iw (PhysicalContext limits context)
    (ScalarInstruction (base+6)%nat (index_arithmetic_operation IndexProduct) [(base+3)%nat;(base+2)%nat]) e6)
    as [e7|r| |r|r] eqn:E6;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  inversion E;subst local.
  pose proof (parallel_pure_query_binding _ _ _ _ _ _ _ E0) as B0.
  pose proof (parallel_pure_query_binding _ _ _ _ _ _ _ E1) as B1.
  pose proof (parallel_pure_query_binding _ _ _ _ _ _ _ E2) as B2.
  pose proof (parallel_pure_query_binding _ _ _ _ _ _ _ E3) as B3.
  unfold gpu_identity_value in B0,B1,B2,B3.
  cbn [axis_component] in B0,B1,B2,B3;fold b in B0;fold t in B1.
  rewrite Hshape in B2,B3;cbn [parallel_shape launch_grid launch_block dim_x] in B2,B3.
  assert (Eb:e4 base=Some (ScalarBinding (Bits Index b))).
  { eapply bind_fresh_preserves_existing;[exact B3|].
    eapply bind_fresh_preserves_existing;[exact B2|].
    eapply bind_fresh_preserves_existing;[exact B1|].
    eapply bind_fresh_lookup;exact B0. }
  assert (Eblock:e4 (base+2)%nat=Some (ScalarBinding (Bits Index block))).
  { eapply bind_fresh_preserves_existing;[exact B3|];eapply bind_fresh_lookup;exact B2. }
  assert (B4:bind_fresh e4 (base+4)%nat (ScalarBinding (Bits Index (b*block)))=Returned e5).
  { eapply (parallel_pure_binary_binding iw limits context IndexProduct);[exact Hcontext|exact Eb|exact Eblock|apply Hvalid;nia|apply Hvalid;nia|apply Hvalid;cbn [index_arithmetic_value];nia|exact E4]. }
  assert (Et:e5 (base+1)%nat=Some (ScalarBinding (Bits Index t))).
  { eapply bind_fresh_preserves_existing;[exact B4|].
    eapply bind_fresh_preserves_existing;[exact B3|].
    eapply bind_fresh_preserves_existing;[exact B2|].
    eapply bind_fresh_lookup;exact B1. }
  assert (B5:bind_fresh e5 (base+5)%nat (ScalarBinding (Bits Index (b*block+t)))=Returned e6).
  { eapply (parallel_pure_binary_binding iw limits context IndexSum);[exact Hcontext|eapply bind_fresh_lookup;exact B4|exact Et|
      apply Hvalid;nia|apply Hvalid;nia|apply Hvalid;cbn [index_arithmetic_value];nia|exact E5]. }
  assert (Eg:e6 (base+3)%nat=Some (ScalarBinding (Bits Index grid))).
  { eapply bind_fresh_preserves_existing;[exact B5|].
    eapply bind_fresh_preserves_existing;[exact B4|];eapply bind_fresh_lookup;exact B3. }
  assert (Ed:e6 (base+2)%nat=Some (ScalarBinding (Bits Index block))).
  { eapply bind_fresh_preserves_existing;[exact B5|].
    eapply bind_fresh_preserves_existing;[exact B4|].
    eapply bind_fresh_preserves_existing;[exact B3|];eapply bind_fresh_lookup;exact B2. }
  assert (B6:bind_fresh e6 (base+6)%nat (ScalarBinding (Bits Index (grid*block)))=Returned e7).
  { eapply (parallel_pure_binary_binding iw limits context IndexProduct);[exact Hcontext|exact Eg|exact Ed|apply Hvalid;nia|apply Hvalid;nia|
      apply Hvalid;cbn [index_arithmetic_value];nia|exact E6]. }
  split;unfold grid_stride_start,grid_stride;fold b t.
  - eapply bind_fresh_preserves_existing;[exact B6|];eapply bind_fresh_lookup;exact B5.
  - eapply bind_fresh_lookup;exact B6.
Qed.

Definition parallel_context_owner block context := grid_stride_start block
  (dim_x (context_block_coordinates context)) (dim_x (context_thread_coordinates context)).
Lemma parallel_generated_pure : forall base,forallb pure_prefix_instruction (parallel_decoded_generated base)=true.
Proof. intros;reflexivity. Qed.
Theorem parallel_context_owner_range : forall limits grid block context,
  check_bound_launch_context limits (parallel_shape grid block) context=Returned tt ->
  0<=parallel_context_owner block context<grid_stride grid block.
Proof.
  intros limits grid block context E;destruct (check_bound_launch_context_sound _ _ _ E) as [Eshape [_ [Hlaunch [Hb Ht]]]].
  pose proof (global_axis_index_bounds _ _ AxisX (check_launch_context_sound _ _
    ltac:(unfold check_bound_launch_context in E;destruct (launch_shape_eqb _ _) eqn:Es;[exact E|discriminate]))) as H.
  unfold gpu_identity_value in H;cbn [axis_component] in H;rewrite Eshape in H;exact H.
Qed.
Theorem parallel_context_owner_injective : forall limits grid block first second,
  check_bound_launch_context limits (parallel_shape grid block) first=Returned tt ->
  check_bound_launch_context limits (parallel_shape grid block) second=Returned tt ->
  parallel_context_owner block first=parallel_context_owner block second ->
  physical_access_context first=physical_access_context second.
Proof.
  intros limits grid block first second Hfirst Hsecond Eowner.
  destruct (check_bound_launch_context_sound _ _ _ Hfirst) as [Ef [_ [Hlaunch [Hbf Htf]]]].
  destruct (check_bound_launch_context_sound _ _ _ Hsecond) as [Es [_ [_ [Hbs Hts]]]].
  rewrite Ef in Hlaunch,Hbf,Htf;rewrite Es in Hbs,Hts.
  destruct Hlaunch as [Hg [Hb Hrest]].
  unfold coordinates_in_bounds in Hbf,Htf,Hbs,Hts;cbn [parallel_shape launch_grid launch_block dim_x dim_y dim_z] in Hbf,Htf,Hbs,Hts.
  unfold parallel_context_owner in Eowner.
  destruct (grid_stride_start_unique _ _ _ _ _ (proj1 Hb) (proj1 Htf) (proj1 Hts) Eowner) as [Eb Et].
  assert (Eybf:dim_y (context_block_coordinates first)=0) by lia.
  assert (Ezbf:dim_z (context_block_coordinates first)=0) by lia.
  assert (Eytf:dim_y (context_thread_coordinates first)=0) by lia.
  assert (Eztf:dim_z (context_thread_coordinates first)=0) by lia.
  assert (Eybs:dim_y (context_block_coordinates second)=0) by lia.
  assert (Ezbs:dim_z (context_block_coordinates second)=0) by lia.
  assert (Eyts:dim_y (context_thread_coordinates second)=0) by lia.
  assert (Ezts:dim_z (context_thread_coordinates second)=0) by lia.
  unfold physical_access_context,linearize_coordinates;rewrite Ef,Es;cbn [parallel_shape launch_grid launch_block dim_x dim_y dim_z].
  rewrite Eybf,Ezbf,Eytf,Eztf,Eybs,Ezbs,Eyts,Ezts,Eb,Et;reflexivity.
Qed.
Theorem parallel_full_prefix_bindings : forall prefix base iw limits context grid block env local,
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  context_launch context=parallel_shape grid block -> 0<grid*block<scalar_half iw Index ->
  eval_pure_prefix iw (PhysicalContext limits context) (prefix++parallel_decoded_generated base) env=Returned local ->
  local (base+5)%nat=Some (ScalarBinding (Bits Index (parallel_context_owner block context))) /\
  local (base+6)%nat=Some (ScalarBinding (Bits Index (grid_stride grid block))).
Proof.
  intros prefix base iw limits context grid block env local Hcontext Hshape Hstride E.
  rewrite pure_prefix_append in E;destruct (eval_pure_prefix _ _ prefix env) as [middle|r| |r|r] eqn:Emiddle;
    cbn [bind_execution] in E;try discriminate.
  eapply parallel_generated_bindings;eassumption.
Qed.

Theorem parallel_context_owner_ordinal : forall limits grid block context,
  launch_context_valid limits context -> context_launch context=parallel_shape grid block ->
  parallel_context_owner block context=launch_context_ordinal context.
Proof.
  intros limits grid block context [_ [_ [Hb Ht]]] Hshape;rewrite Hshape in Hb,Ht.
  unfold coordinates_in_bounds in Hb,Ht;cbn [parallel_shape launch_grid launch_block dim_x dim_y dim_z] in Hb,Ht.
  assert (Hby:dim_y (context_block_coordinates context)=0) by lia.
  assert (Hbz:dim_z (context_block_coordinates context)=0) by lia.
  assert (Hty:dim_y (context_thread_coordinates context)=0) by lia.
  assert (Htz:dim_z (context_thread_coordinates context)=0) by lia.
  unfold parallel_context_owner,grid_stride_start,launch_context_ordinal;rewrite Hshape;
    unfold linearize_coordinates,dimensions_volume;cbn [parallel_shape launch_grid launch_block dim_x dim_y dim_z];
    rewrite Hby,Hbz,Hty,Htz;ring.
Qed.
Theorem parallel_materialized_owners : forall limits grid block,
  check_launch limits (parallel_shape grid block)=Returned tt ->
  map (parallel_context_owner block) (materialize_participants (parallel_shape grid block) CompleteLaunchParticipants)=
    map Z.of_nat (seq 0 (Z.to_nat (grid_stride grid block))).
Proof.
  intros limits grid block Hcheck;destruct (check_launch_sound _ _ Hcheck) as [Hlimits Hlaunch].
  pose proof Hlaunch as [Hg [Hb Hrest]];pose proof (positive_dimensions_volume _ Hg) as Hgv;
    pose proof (positive_dimensions_volume _ Hb) as Hbv.
  assert (Hpositive:0<launch_participant_count (parallel_shape grid block)) by (unfold launch_participant_count;nia).
  unfold materialize_participants;rewrite map_map;rewrite parallel_participant_count;apply map_ext_in;intros ordinal Hin.
  apply in_seq in Hin.
  assert (Hordinal:0<=Z.of_nat ordinal<launch_participant_count (parallel_shape grid block)).
  { rewrite parallel_participant_count;pose proof (Z2Nat.id (launch_participant_count (parallel_shape grid block)) ltac:(lia)) as Ecount;
      rewrite parallel_participant_count in Ecount;lia. }
  rewrite (parallel_context_owner_ordinal limits grid block _
    (launch_participant_context_valid _ _ _ Hlimits Hlaunch Hordinal) eq_refl).
  apply launch_participant_lookup_unique;assumption.
Qed.
Theorem parallel_materialized_owners_unique : forall limits grid block,
  check_launch limits (parallel_shape grid block)=Returned tt ->
  NoDup (map (parallel_context_owner block) (materialize_participants (parallel_shape grid block) CompleteLaunchParticipants)).
Proof.
  intros;rewrite (parallel_materialized_owners _ _ _ H);apply nodup_map_on;[apply seq_NoDup|].
  intros x y Hx Hy E;apply Nat2Z.inj;exact E.
Qed.
Theorem parallel_materialized_owners_complete : forall limits grid block value,
  check_launch limits (parallel_shape grid block)=Returned tt -> 0<=value<grid_stride grid block ->
  In value (map (parallel_context_owner block) (materialize_participants (parallel_shape grid block) CompleteLaunchParticipants)).
Proof.
  intros limits grid block value Hlaunch Hvalue;rewrite (parallel_materialized_owners _ _ _ Hlaunch);apply in_map_iff.
  exists (Z.to_nat value);split;[apply Z2Nat.id;lia|apply in_seq;lia].
Qed.
