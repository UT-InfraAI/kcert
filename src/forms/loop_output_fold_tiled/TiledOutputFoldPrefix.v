(** * Exact physical GPU queries and column-tile arithmetic.
    Prefix facts prove totality; these laws bind successful execution to the
    row and column owners used by collective admission and refinement. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixFreshness prefix.PurePrefixCorrespondence base.BoundedEnvironment prefix.ConstantPrefixBindings prefix.PurePrefixBindings mapping.RectangularPrefixBindings mapping.RectangularLaunchGroups mapping.RectangularLaunchFacts.
From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldLaunch.
From Kcert.Analyses Require Import admission.LaunchAdmission admission.IndexQuotientAdmission admission.IndexRemainderAdmission admission.MappedCollectiveAdmission memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Definition tiled_output_fold_constant value : scalar_operation :=
  {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition tiled_output_fold_binary code : scalar_operation :=
  {|scalar_instruction:=Binary code;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition tiled_output_fold_generated_prefix base tiles := rectangular_generated_prefix (base+4)%nat ++
  [ScalarInstruction (base+8)%nat (tiled_output_fold_constant tiles) [];
   ScalarInstruction base (tiled_output_fold_binary DivU) [(base+4)%nat;(base+8)%nat];
   ScalarInstruction (base+1)%nat (tiled_output_fold_binary DivU) [(base+5)%nat;(base+8)%nat];
   ScalarInstruction (base+9)%nat (tiled_output_fold_binary RemU) [(base+4)%nat;(base+8)%nat];
   ScalarInstruction (base+10)%nat (tiled_output_fold_binary Mul) [(base+9)%nat;(base+7)%nat];
   ScalarInstruction (base+2)%nat (tiled_output_fold_binary Add) [(base+10)%nat;(base+6)%nat];
   ScalarInstruction (base+3)%nat (tiled_output_fold_binary Mul) [(base+7)%nat;(base+8)%nat]].
Lemma tiled_output_fold_generated_pure : forall base tiles,
  forallb pure_prefix_instruction (tiled_output_fold_generated_prefix base tiles)=true.
Proof. intros;reflexivity. Qed.
Lemma tiled_output_fold_generated_fresh : forall base tiles,
  forallb (fresh_pure_instructionb base) (tiled_output_fold_generated_prefix base tiles)=true.
Proof.
  intros;unfold tiled_output_fold_generated_prefix,rectangular_generated_prefix,rectangular_identity_queries,
    generated_identity_instruction,fresh_pure_instructionb,pure_instruction_result;
    cbn [map app forallb];repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.leb_le;lia.
Qed.
Theorem tiled_output_fold_generated_preserves_original : forall base tiles iw context first final,
  eval_pure_prefix iw context (tiled_output_fold_generated_prefix base tiles) first=Returned final ->
  environments_agree_below base first final.
Proof. intros;eapply pure_prefix_preserves_below;[apply tiled_output_fold_generated_fresh|exact H]. Qed.

Lemma pure_prefix_index_binary_binding : forall prefix iw context first final result code left right x y value,
  In (ScalarInstruction result (tiled_output_fold_binary code) [left;right]) prefix ->
  eval_pure_prefix iw context prefix first=Returned final ->
  final left=Some (ScalarBinding (Bits Index x)) -> final right=Some (ScalarBinding (Bits Index y)) ->
  value_well_formed iw (Bits Index value) ->
  eval_scalar iw (tiled_output_fold_binary code) [Bits Index x;Bits Index y]=Returned (make_bits iw Index value) ->
  final result=Some (ScalarBinding (Bits Index value)).
Proof.
  intros prefix iw context first final result code left right x y value Hin E Ex Ey Hvalue Evalue.
  assert (Enormal:make_bits iw Index value=Bits Index value).
  { unfold make_bits;rewrite (normalize_bits_small _ _ _ Hvalue);reflexivity. }
  rewrite Enormal in Evalue.
  eapply pure_prefix_scalar_binding;[exact Hin|exact E| |exact Evalue].
  cbn [lookup_scalars];rewrite Ex,Ey;reflexivity.
Qed.
Definition tiled_output_fold_generated_bindings base grid block tiles context env :=
  env base=Some (ScalarBinding (Bits Index (tiled_output_fold_row_owner tiles context))) /\
  env (base+1)%nat=Some (ScalarBinding (Bits Index grid)) /\
  env (base+2)%nat=Some (ScalarBinding (Bits Index (tiled_output_fold_column_owner block tiles context))) /\
  env (base+3)%nat=Some (ScalarBinding (Bits Index (block*tiles))).
Theorem tiled_output_fold_generated_values : forall base iw limits context grid block tiles first final,
  iw=launch_index_width limits ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) context=Returned tt ->
  0<grid -> 0<block -> 0<tiles -> grid*tiles<scalar_half iw Index -> block*tiles<scalar_half iw Index ->
  eval_pure_prefix iw (PhysicalContext limits context) (tiled_output_fold_generated_prefix base tiles) first=Returned final ->
  tiled_output_fold_generated_bindings base grid block tiles context final.
Proof.
  intros base iw limits context grid block tiles first final Eiw Hcontext Hg Hb Ht Hgrid Hcolumns E.
  assert (Hphysical:check_execution_context iw (PhysicalContext limits context)=Returned tt).
  { subst iw;eapply bound_context_execution;exact Hcontext. }
  destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hvalid].
  destruct (rectangular_launch_owner_ranges _ _ _ _ Hcontext) as [Hr Hc].
  assert (V0:final (base+4)%nat=Some (ScalarBinding (Bits Index (rectangular_row_owner context)))).
  { eapply (pure_prefix_identity_binding _ iw limits context first final GpuBlockId _);[exact Hphysical| |exact E];cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];auto 20. }
  assert (V1:final (base+5)%nat=Some (ScalarBinding (Bits Index (grid*tiles)))).
  { change (grid*tiles) with (gpu_identity_value (rectangular_context (grid*tiles) block 0 0) GpuGridDim AxisX).
    replace (gpu_identity_value (rectangular_context (grid*tiles) block 0 0) GpuGridDim AxisX)
      with (gpu_identity_value context GpuGridDim AxisX) by (unfold gpu_identity_value;rewrite Hshape;reflexivity).
    eapply (pure_prefix_identity_binding _ iw limits context first final GpuGridDim _);[exact Hphysical| |exact E];cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];right;left;f_equal;lia. }
  assert (V2:final (base+6)%nat=Some (ScalarBinding (Bits Index (rectangular_column_owner context)))).
  { eapply (pure_prefix_identity_binding _ iw limits context first final GpuThreadId _);[exact Hphysical| |exact E];cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];right;right;left;f_equal;lia. }
  assert (V3:final (base+7)%nat=Some (ScalarBinding (Bits Index block))).
  { replace block with (gpu_identity_value context GpuBlockDim AxisX) by (unfold gpu_identity_value;rewrite Hshape;reflexivity).
    eapply (pure_prefix_identity_binding _ iw limits context first final GpuBlockDim _);[exact Hphysical| |exact E];cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];right;right;right;left;f_equal;lia. }
  assert (Htile:value_well_formed iw (Bits Index tiles)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
  assert (V4:final (base+8)%nat=Some (ScalarBinding (Bits Index tiles))).
  { replace (Bits Index tiles) with (make_bits iw Index tiles) by (unfold make_bits;rewrite (normalize_bits_small _ _ _ Htile);reflexivity).
    eapply index_prefix_constant_runtime;[|exact E];cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries
      generated_identity_instruction map app index_prefix_constants index_constant_binding tiled_output_fold_constant scalar_instruction scalar_result In];auto. }
  assert (Hrow:value_well_formed iw (Bits Index (rectangular_row_owner context))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Hthread:value_well_formed iw (Bits Index (rectangular_column_owner context))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
  assert (Hphysical_grid:value_well_formed iw (Bits Index (grid*tiles))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
  assert (Hblock:value_well_formed iw (Bits Index block)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
  assert (Hmod:0<=rectangular_row_owner context mod tiles<tiles) by (apply Z.mod_pos_bound;exact Ht).
  assert (Hquot:0<=rectangular_row_owner context/tiles<grid).
  { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
  unfold tiled_output_fold_generated_bindings,tiled_output_fold_row_owner,tiled_output_fold_column_owner;repeat split.
  - eapply pure_prefix_index_binary_binding with (code:=DivU);[|exact E|exact V0|exact V4| |].
    + cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];auto 20.
    + unfold value_well_formed;pose proof (index_half_modulus iw);nia.
    + apply index_quotient_eval;assumption.
  - assert (Eq:(grid*tiles)/tiles=grid) by (rewrite Z.div_mul;lia).
    rewrite <-Eq;eapply pure_prefix_index_binary_binding with (code:=DivU);[|exact E|exact V1|exact V4| |].
    + cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];auto 20.
    + rewrite Eq;unfold value_well_formed;pose proof (index_half_modulus iw);nia.
    + apply index_quotient_eval;assumption.
  - assert (Vm:final (base+9)%nat=Some (ScalarBinding (Bits Index (rectangular_row_owner context mod tiles)))).
    { eapply pure_prefix_index_binary_binding with (code:=RemU);[|exact E|exact V0|exact V4| |].
      - cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];auto 20.
      - unfold value_well_formed;pose proof (index_half_modulus iw);nia.
      - apply index_remainder_eval;assumption. }
    assert (Vp:final (base+10)%nat=Some (ScalarBinding (Bits Index ((rectangular_row_owner context mod tiles)*block)))).
    { eapply pure_prefix_index_binary_binding with (code:=Mul);[|exact E|exact Vm|exact V3| |].
      - cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];auto 20.
      - unfold value_well_formed;pose proof (index_half_modulus iw);nia.
      - apply (index_arithmetic_eval iw IndexProduct);[|exact Hblock].
        unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
    eapply pure_prefix_index_binary_binding with (code:=Add);[|exact E|exact Vp|exact V2| |].
    + cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];auto 20.
    + unfold value_well_formed;pose proof (index_half_modulus iw);nia.
    + apply (index_arithmetic_eval iw IndexSum);[|exact Hthread].
      unfold value_well_formed;pose proof (index_half_modulus iw);nia.
  - eapply pure_prefix_index_binary_binding with (code:=Mul);[|exact E|exact V3|exact V4| |].
    + cbn [tiled_output_fold_generated_prefix rectangular_generated_prefix rectangular_identity_queries map app In];auto 20.
    + unfold value_well_formed;pose proof (index_half_modulus iw);nia.
    + apply (index_arithmetic_eval iw IndexProduct);assumption.
Qed.
Theorem tiled_output_fold_full_prefix_values : forall prefix base iw limits context grid block tiles first final,
  iw=launch_index_width limits ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) context=Returned tt ->
  0<grid -> 0<block -> 0<tiles -> grid*tiles<scalar_half iw Index -> block*tiles<scalar_half iw Index ->
  eval_pure_prefix iw (PhysicalContext limits context) (prefix++tiled_output_fold_generated_prefix base tiles) first=Returned final ->
  tiled_output_fold_generated_bindings base grid block tiles context final.
Proof.
  intros prefix base iw limits context grid block tiles first final Eiw Hcontext Hg Hb Ht Hgrid Hcolumns E.
  rewrite pure_prefix_append in E;destruct (eval_pure_prefix _ _ prefix first) as [middle|r| |r|r];
    cbn [bind_execution] in E;try discriminate.
  eapply tiled_output_fold_generated_values;eassumption.
Qed.
Definition tiled_output_fold_prefix_environment iw limits prefix base tiles initial context :=
  match eval_pure_prefix iw (PhysicalContext limits context) (prefix++tiled_output_fold_generated_prefix base tiles) initial with
  | Returned local=>local | _=>initial end.
Theorem tiled_output_fold_prefix_agrees : forall prefix base iw limits source_context context tiles initial first final,
  check_execution_context iw source_context=Returned tt ->
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  forallb (bounded_scalar_prefix_instructionb base) prefix=true ->
  eval_pure_prefix iw source_context prefix initial=Returned first ->
  eval_pure_prefix iw (PhysicalContext limits context) (prefix++tiled_output_fold_generated_prefix base tiles) initial=Returned final ->
  environments_agree_below base first final.
Proof.
  intros prefix base iw limits source_context context tiles initial first final Hsource Hphysical Hbounded Efirst E.
  rewrite pure_prefix_append in E;destruct (eval_pure_prefix iw (PhysicalContext limits context) prefix initial) as [middle|r| |r|r] eqn:Emiddle;
    cbn [bind_execution] in E;try discriminate.
  destruct (bounded_scalar_prefix_correspondence prefix base iw source_context (PhysicalContext limits context) initial initial first
    Hsource Hphysical (environments_agree_below_refl _ _) Hbounded Efirst) as [actual [Eactual Hagree]].
  rewrite Emiddle in Eactual;inversion Eactual;subst actual.
  eapply environments_agree_below_trans;[exact Hagree|eapply tiled_output_fold_generated_preserves_original;exact E].
Qed.

Theorem tiled_output_fold_prefix_environment_correct : forall prefix base limits source_context context grid block tiles initial first,
  check_execution_context (launch_index_width limits) source_context=Returned tt ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) context=Returned tt ->
  forallb (bounded_scalar_prefix_instructionb base) prefix=true ->
  0<grid -> 0<block -> 0<tiles -> grid*tiles<scalar_half (launch_index_width limits) Index ->
  block*tiles<scalar_half (launch_index_width limits) Index ->
  eval_pure_prefix (launch_index_width limits) source_context prefix initial=Returned first ->
  (exists final,eval_pure_prefix (launch_index_width limits) (PhysicalContext limits context)
    (prefix++tiled_output_fold_generated_prefix base tiles) initial=Returned final) ->
  let final:=tiled_output_fold_prefix_environment (launch_index_width limits) limits prefix base tiles initial context in
  eval_pure_prefix (launch_index_width limits) (PhysicalContext limits context)
    (prefix++tiled_output_fold_generated_prefix base tiles) initial=Returned final /\
  environments_agree_below base first final /\ tiled_output_fold_generated_bindings base grid block tiles context final.
Proof.
  intros prefix base limits source_context context grid block tiles initial first Hsource Hcontext Hbounded Hg Hb Ht Hgrid Hcolumns Efirst [final E].
  cbn zeta;unfold tiled_output_fold_prefix_environment;rewrite E;split;[reflexivity|];split.
  - eapply tiled_output_fold_prefix_agrees;[exact Hsource|eapply bound_context_execution;exact Hcontext|exact Hbounded|exact Efirst|exact E].
  - eapply tiled_output_fold_full_prefix_values;eauto.
Qed.
