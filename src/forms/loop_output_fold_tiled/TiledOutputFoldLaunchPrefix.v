(** * Dynamic and checked literal launch dimensions share exact owner bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixFreshness prefix.PurePrefixCorrespondence base.BoundedEnvironment mapping.RectangularPrefixBindings mapping.RectangularLaunchGroups.
From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldLaunch TiledOutputFoldPrefix.
From Kcert.Analyses Require Import affine.LaunchDimensionConstants admission.MappedCollectiveAdmission memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.
Definition tiled_output_fold_static_prefix base grid block tiles :=
  [generated_identity_instruction GpuBlockId (base+4)%nat;
   ScalarInstruction (base+5)%nat (launch_index_constant (grid*tiles)) [];
   generated_identity_instruction GpuThreadId (base+6)%nat;
   ScalarInstruction (base+7)%nat (launch_index_constant block) []] ++
  skipn 4 (tiled_output_fold_generated_prefix base tiles).
Definition tiled_output_fold_dimension_instruction (static:bool) kind result value :=
  if static then ScalarInstruction result (launch_index_constant value) [] else generated_identity_instruction kind result.
Theorem tiled_output_fold_dimension_instruction_exact : forall static iw limits context kind result literal env,
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  gpu_identity_value context kind AxisX=literal -> value_well_formed iw (Bits Index literal) ->
  eval_pure_instruction iw (PhysicalContext limits context) (tiled_output_fold_dimension_instruction static kind result literal) env=
    eval_pure_instruction iw (PhysicalContext limits context) (generated_identity_instruction kind result) env.
Proof. intros;destruct static;[symmetry;eapply checked_identity_literal_correspondence;eassumption|reflexivity]. Qed.
Definition tiled_output_fold_launch_prefix base grid block tiles (static:(bool*bool)%type) :=
  [generated_identity_instruction GpuBlockId (base+4)%nat;
   tiled_output_fold_dimension_instruction (fst static) GpuGridDim (base+5)%nat (grid*tiles);
   generated_identity_instruction GpuThreadId (base+6)%nat;
   tiled_output_fold_dimension_instruction (snd static) GpuBlockDim (base+7)%nat block] ++
  skipn 4 (tiled_output_fold_generated_prefix base tiles).
Lemma tiled_output_fold_launch_prefix_pure : forall base grid block tiles static,
  forallb pure_prefix_instruction (tiled_output_fold_launch_prefix base grid block tiles static)=true.
Proof. intros;destruct static as [fixed_grid fixed_block];destruct fixed_grid;destruct fixed_block;reflexivity. Qed.
Lemma tiled_output_fold_launch_prefix_fresh : forall base grid block tiles static,
  forallb (fresh_pure_instructionb base) (tiled_output_fold_launch_prefix base grid block tiles static)=true.
Proof.
  intros;destruct static as [fixed_grid fixed_block];destruct fixed_grid;destruct fixed_block;
  unfold tiled_output_fold_launch_prefix,tiled_output_fold_dimension_instruction,tiled_output_fold_generated_prefix,
    rectangular_generated_prefix,rectangular_identity_queries,generated_identity_instruction,fresh_pure_instructionb,pure_instruction_result;
    cbn [fst snd map app skipn forallb];repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.leb_le;lia.
Qed.
Theorem tiled_output_fold_static_prefix_correspondence : forall base iw limits context grid block tiles initial,
  iw=launch_index_width limits ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) context=Returned tt ->
  0<grid -> 0<block -> 0<tiles -> grid*tiles<scalar_half iw Index -> block*tiles<scalar_half iw Index ->
  eval_pure_prefix iw (PhysicalContext limits context) (tiled_output_fold_static_prefix base grid block tiles) initial=
    eval_pure_prefix iw (PhysicalContext limits context) (tiled_output_fold_generated_prefix base tiles) initial.
Proof.
  intros base iw limits context grid block tiles initial Eiw Hcontext Hg Hb Ht Hgrid Hcolumns.
  assert (Hphysical:check_execution_context iw (PhysicalContext limits context)=Returned tt).
  { subst iw;eapply bound_context_execution;exact Hcontext. }
  destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hvalid].
  assert (Hgrid_value:value_well_formed iw (Bits Index (grid*tiles))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
  assert (Hblock_value:value_well_formed iw (Bits Index block)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
  assert (Egrid:gpu_identity_value context GpuGridDim AxisX=grid*tiles).
  { unfold gpu_identity_value;rewrite Hshape;reflexivity. }
  assert (Eblock:gpu_identity_value context GpuBlockDim AxisX=block).
  { unfold gpu_identity_value;rewrite Hshape;reflexivity. }
  unfold tiled_output_fold_static_prefix,tiled_output_fold_generated_prefix,rectangular_generated_prefix,rectangular_identity_queries.
  replace (base+4+1)%nat with (base+5)%nat by lia.
  replace (base+4+2)%nat with (base+6)%nat by lia.
  replace (base+4+3)%nat with (base+7)%nat by lia.
  cbn [map app skipn eval_pure_prefix].
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (generated_identity_instruction GpuBlockId (base+4)%nat) initial)
    as [first|r| |r|r];cbn [bind_execution];try reflexivity.
  rewrite <-(checked_identity_literal_correspondence _ _ _ _ _ _ first Hphysical Egrid Hgrid_value).
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (generated_identity_instruction GpuGridDim (base+5)%nat) first)
    as [second|r| |r|r];cbn [bind_execution];try reflexivity.
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (generated_identity_instruction GpuThreadId (base+6)%nat) second)
    as [third|r| |r|r];cbn [bind_execution];try reflexivity.
  rewrite <-(checked_identity_literal_correspondence _ _ _ _ _ _ third Hphysical Eblock Hblock_value);reflexivity.
Qed.
Theorem tiled_output_fold_launch_prefix_correspondence : forall base iw limits context grid block tiles static initial,
  iw=launch_index_width limits ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) context=Returned tt ->
  0<grid -> 0<block -> 0<tiles -> grid*tiles<scalar_half iw Index -> block*tiles<scalar_half iw Index ->
  eval_pure_prefix iw (PhysicalContext limits context) (tiled_output_fold_launch_prefix base grid block tiles static) initial=
    eval_pure_prefix iw (PhysicalContext limits context) (tiled_output_fold_generated_prefix base tiles) initial.
Proof.
  intros base iw limits context grid block tiles static initial Eiw Hcontext Hg Hb Ht Hgrid Hcolumns.
  assert (Hphysical:check_execution_context iw (PhysicalContext limits context)=Returned tt).
  { subst iw;eapply bound_context_execution;exact Hcontext. }
  destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hvalid].
  assert (Hgrid_value:value_well_formed iw (Bits Index (grid*tiles))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
  assert (Hblock_value:value_well_formed iw (Bits Index block)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
  assert (Egrid:gpu_identity_value context GpuGridDim AxisX=grid*tiles).
  { unfold gpu_identity_value;rewrite Hshape;reflexivity. }
  assert (Eblock:gpu_identity_value context GpuBlockDim AxisX=block).
  { unfold gpu_identity_value;rewrite Hshape;reflexivity. }
  unfold tiled_output_fold_launch_prefix,tiled_output_fold_generated_prefix,rectangular_generated_prefix,rectangular_identity_queries.
  replace (base+4+1)%nat with (base+5)%nat by lia.
  replace (base+4+2)%nat with (base+6)%nat by lia.
  replace (base+4+3)%nat with (base+7)%nat by lia.
  cbn [map app skipn eval_pure_prefix].
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (generated_identity_instruction GpuBlockId (base+4)%nat) initial)
    as [first|r| |r|r];cbn [bind_execution];try reflexivity.
  rewrite (tiled_output_fold_dimension_instruction_exact (fst static) _ _ _ _ _ _ first Hphysical Egrid Hgrid_value).
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (generated_identity_instruction GpuGridDim (base+5)%nat) first)
    as [second|r| |r|r];cbn [bind_execution];try reflexivity.
  destruct (eval_pure_instruction iw (PhysicalContext limits context) (generated_identity_instruction GpuThreadId (base+6)%nat) second)
    as [third|r| |r|r];cbn [bind_execution];try reflexivity.
  rewrite (tiled_output_fold_dimension_instruction_exact (snd static) _ _ _ _ _ _ third Hphysical Eblock Hblock_value);reflexivity.
Qed.
Theorem tiled_output_fold_full_launch_prefix_correspondence : forall prefix base iw limits context grid block tiles static initial,
  iw=launch_index_width limits ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) context=Returned tt ->
  0<grid -> 0<block -> 0<tiles -> grid*tiles<scalar_half iw Index -> block*tiles<scalar_half iw Index ->
  eval_pure_prefix iw (PhysicalContext limits context) (prefix++tiled_output_fold_launch_prefix base grid block tiles static) initial=
    eval_pure_prefix iw (PhysicalContext limits context) (prefix++tiled_output_fold_generated_prefix base tiles) initial.
Proof.
  intros prefix base iw limits context grid block tiles static initial Eiw Hcontext Hg Hb Ht Hgrid Hcolumns.
  rewrite !pure_prefix_append.
  destruct (eval_pure_prefix iw (PhysicalContext limits context) prefix initial) as [first|r| |r|r];
    cbn [bind_execution];try reflexivity.
  apply tiled_output_fold_launch_prefix_correspondence;assumption.
Qed.
Theorem tiled_output_fold_full_launch_prefix_values : forall prefix base iw limits context grid block tiles static first final,
  iw=launch_index_width limits ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) context=Returned tt ->
  0<grid -> 0<block -> 0<tiles -> grid*tiles<scalar_half iw Index -> block*tiles<scalar_half iw Index ->
  eval_pure_prefix iw (PhysicalContext limits context) (prefix++tiled_output_fold_launch_prefix base grid block tiles static) first=Returned final ->
  tiled_output_fold_generated_bindings base grid block tiles context final.
Proof.
  intros;rewrite (tiled_output_fold_full_launch_prefix_correspondence _ _ _ _ _ _ _ _ _ _ H H0 H1 H2 H3 H4 H5) in H6.
  eapply tiled_output_fold_full_prefix_values;eassumption.
Qed.
Definition tiled_output_fold_launch_prefix_environment iw limits prefix base grid block tiles static initial context :=
  match eval_pure_prefix iw (PhysicalContext limits context) (prefix++tiled_output_fold_launch_prefix base grid block tiles static) initial with
  | Returned local=>local | _=>initial end.
Theorem tiled_output_fold_launch_prefix_environment_correct : forall prefix base limits source_context context grid block tiles static initial first,
  check_execution_context (launch_index_width limits) source_context=Returned tt ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) context=Returned tt ->
  forallb (bounded_scalar_prefix_instructionb base) prefix=true ->
  0<grid -> 0<block -> 0<tiles -> grid*tiles<scalar_half (launch_index_width limits) Index ->
  block*tiles<scalar_half (launch_index_width limits) Index ->
  eval_pure_prefix (launch_index_width limits) source_context prefix initial=Returned first ->
  (exists final,eval_pure_prefix (launch_index_width limits) (PhysicalContext limits context)
    (prefix++tiled_output_fold_launch_prefix base grid block tiles static) initial=Returned final) ->
  let final:=tiled_output_fold_launch_prefix_environment (launch_index_width limits) limits prefix base grid block tiles static initial context in
  eval_pure_prefix (launch_index_width limits) (PhysicalContext limits context)
    (prefix++tiled_output_fold_launch_prefix base grid block tiles static) initial=Returned final /\
  environments_agree_below base first final /\ tiled_output_fold_generated_bindings base grid block tiles context final.
Proof.
  intros prefix base limits source_context context grid block tiles static initial first Hsource Hcontext Hbounded Hg Hb Ht Hgrid Hcolumns Efirst Htotal.
  pose proof (tiled_output_fold_full_launch_prefix_correspondence prefix base (launch_index_width limits) limits context grid block tiles static initial
    eq_refl Hcontext Hg Hb Ht Hgrid Hcolumns) as E.
  cbn zeta;unfold tiled_output_fold_launch_prefix_environment;rewrite E;rewrite E in Htotal.
  exact (tiled_output_fold_prefix_environment_correct prefix base limits source_context context grid block tiles initial first
    Hsource Hcontext Hbounded Hg Hb Ht Hgrid Hcolumns Efirst Htotal).
Qed.
