(** * Source-derived rectangular access plans.
    The inner bound supplies the pitch. The source arithmetic must agree with
    that pitch at every element access. Caller-layout evidence supplies widths
    and extents through the shared footprint query. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.IterationFootprints memory.RankOneAccess mapping.NestedOwnership memory.IndexProvenance mapping.NestedIndexOwnership affine.AffineAccessFootprints execution.ParameterFactFrame.
Import ListNotations.
Open Scope Z_scope.
Definition affine_index_eqb lhs rhs :=
  (affine_row lhs=?affine_row rhs) && (affine_column lhs=?affine_column rhs) && (affine_constant lhs=?affine_constant rhs).
Lemma affine_index_eqb_sound : forall lhs rhs,affine_index_eqb lhs rhs=true -> lhs=rhs.
Proof.
  intros [lr lc lk] [rr rc rk] H;unfold affine_index_eqb in H;cbn in H.
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[Hr Hc] Hk].
  apply Z.eqb_eq in Hr;apply Z.eqb_eq in Hc;apply Z.eqb_eq in Hk;subst;reflexivity.
Qed.
Definition row_major_affine pitch := {|affine_row:=pitch;affine_column:=1;affine_constant:=0|}.
Lemma row_major_affine_value : forall pitch row column,
  affine_value (row_major_affine pitch) row column=row*pitch+column.
Proof. intros;change (pitch*row+1*column+0=row*pitch+column);ring. Qed.
Definition rectangular_pitch iw facts upper := match affine_lookup facts upper with
  | Some expression=>if affine_constantb expression && (0<?affine_constant expression) && (affine_constant expression<?scalar_half iw Index)
      then Some (affine_constant expression) else None
  | None=>None end.
Theorem rectangular_pitch_sound : forall iw facts upper pitch,
  rectangular_pitch iw facts upper=Some pitch ->
  0<pitch<scalar_half iw Index /\ affine_lookup facts upper=Some (affine_literal pitch).
Proof.
  intros iw facts upper pitch E;unfold rectangular_pitch in E.
  destruct (affine_lookup facts upper) as [[row column constant]|] eqn:Hlookup;[|discriminate].
  cbn [affine_constant] in E.
  destruct (affine_constantb {|affine_row:=row;affine_column:=column;affine_constant:=constant|} &&
    (0<?constant) && (constant<?scalar_half iw Index)) eqn:Hbounds;[|discriminate].
  inversion E;subst pitch;unfold affine_constantb in Hbounds;cbn in Hbounds.
  repeat rewrite Bool.andb_true_iff in Hbounds;destruct Hbounds as [[[Hr Hc] Hp] Hlimit].
  apply Z.eqb_eq in Hr;apply Z.eqb_eq in Hc;apply Z.ltb_lt in Hp;apply Z.ltb_lt in Hlimit;subst row column;auto.
Qed.
Definition rectangular_row_accessb footprint :=
  match iteration_mode (affine_access_slot footprint) with
  | ReadAccess=>affine_index_eqb (affine_access_expression footprint) affine_row_index
  | _=>false end.
Definition rectangular_element_accessb pitch footprint :=
  affine_index_eqb (affine_access_expression footprint) (row_major_affine pitch).
Record rectangular_access_plan := {
  rectangular_plan_pitch:Z;
  rectangular_plan_row_accesses:list affine_access_footprint;
  rectangular_plan_element_accesses:list affine_access_footprint
}.
Definition check_rectangular_access_plan iw parameters ids prefix setup body :=
  match rectangular_pitch iw (nested_row_affine ids prefix setup) (nested_column_upper ids),
    region_affine_footprints parameters (nested_row_seed ids prefix) (fold_right RegionDo (RegionEnd YieldExit []) setup),
    region_affine_footprints parameters (nested_column_seed ids prefix setup) body with
  | Some pitch,Some rows,Some elements=>
      if forallb rectangular_row_accessb rows && forallb (rectangular_element_accessb pitch) elements then Some
        {|rectangular_plan_pitch:=pitch;rectangular_plan_row_accesses:=rows;rectangular_plan_element_accesses:=elements|}
      else None
  | _,_,_=>None end.
Theorem checked_rectangular_access_plan : forall iw parameters ids prefix setup body plan,
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan ->
  0<rectangular_plan_pitch plan<scalar_half iw Index /\
  affine_lookup (nested_row_affine ids prefix setup) (nested_column_upper ids)=Some (affine_literal (rectangular_plan_pitch plan)) /\
  region_affine_footprints parameters (nested_row_seed ids prefix) (fold_right RegionDo (RegionEnd YieldExit []) setup)=
    Some (rectangular_plan_row_accesses plan) /\
  region_affine_footprints parameters (nested_column_seed ids prefix setup) body=Some (rectangular_plan_element_accesses plan) /\
  (forall footprint,In footprint (rectangular_plan_row_accesses plan) ->
    iteration_mode (affine_access_slot footprint)=ReadAccess /\ affine_access_expression footprint=affine_row_index) /\
  (forall footprint,In footprint (rectangular_plan_element_accesses plan) ->
    affine_access_expression footprint=row_major_affine (rectangular_plan_pitch plan)).
Proof.
  intros iw parameters ids prefix setup body plan E;unfold check_rectangular_access_plan in E.
  destruct (rectangular_pitch _ _ _) as [pitch|] eqn:Hpitch;[|discriminate].
  destruct (region_affine_footprints parameters (nested_row_seed ids prefix) (fold_right RegionDo (RegionEnd YieldExit []) setup))
    as [rows|] eqn:Hrows;[|discriminate].
  destruct (region_affine_footprints parameters (nested_column_seed ids prefix setup) body) as [elements|] eqn:Helements;[|discriminate].
  destruct (forallb rectangular_row_accessb rows && forallb (rectangular_element_accessb pitch) elements) eqn:Hcheck;[|discriminate].
  inversion E;subst plan;cbn.
  destruct (rectangular_pitch_sound _ _ _ _ Hpitch) as [Hrange Hliteral].
  apply Bool.andb_true_iff in Hcheck as [Hrowcheck Helementcheck].
  split;[exact Hrange|];split;[exact Hliteral|];split;[reflexivity|];split;[reflexivity|];split.
  - intros footprint Hin;apply forallb_forall with (x:=footprint) in Hrowcheck;[|exact Hin].
    unfold rectangular_row_accessb in Hrowcheck.
    destruct (iteration_mode (affine_access_slot footprint)) eqn:Hmode;[|discriminate].
    split;[reflexivity|apply affine_index_eqb_sound;exact Hrowcheck].
  - intros footprint Hin;apply forallb_forall with (x:=footprint) in Helementcheck;[|exact Hin].
    apply affine_index_eqb_sound;exact Helementcheck.
Qed.
Theorem rectangular_plan_inner_upper_binding : forall iw parameters ids prefix setup body plan row env,
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan ->
  affine_environment_models iw row 0 (nested_row_affine ids prefix setup) env ->
  env (nested_column_upper ids)=Some (ScalarBinding (Bits Index (rectangular_plan_pitch plan))).
Proof.
  intros iw parameters ids prefix setup body plan row env Hplan Henv.
  destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan) as [Hrange [Hliteral Hrest]].
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ Henv Hliteral) as Hindex.
  change (affine_value (affine_literal (rectangular_plan_pitch plan)) row 0) with
    (0*row+0*0+rectangular_plan_pitch plan) in Hindex.
  replace (0*row+0*0+rectangular_plan_pitch plan) with (rectangular_plan_pitch plan) in Hindex by ring.
  apply Hindex;pose proof (index_half_modulus iw);lia.
Qed.

(** The source-bound upper value is the value cached by the actual loop entry.
    ResumeLoop retains that value when another participant changes memory. *)
Theorem rectangular_plan_cached_inner_bound : forall iw context parameters ids prefix initial setup body plan suffix local inner outer,
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan ->
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] suffix local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  loop_upper inner=rectangular_plan_pitch plan.
Proof.
  intros iw context parameters ids prefix initial setup body plan suffix local inner outer Hplan Howned.
  destruct (nested_active_element_affine_facts iw context ids prefix initial setup body suffix local inner outer Howned)
    as [done [row [column [parent [Hbody [Hrowcoordinate [Hcolumncoordinate [Hrow [Hcached Hlocal]]]]]]]]].
  destruct Hcached as [ty [raw [Eupper Ehigh]]].
  rewrite (rectangular_plan_inner_upper_binding _ _ _ _ _ _ _ _ _ Hplan Hrow) in Eupper.
  inversion Eupper;subst ty raw.
  rewrite Ehigh;apply signed_nonnegative_index.
  destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan) as [Hrange Hrest];lia.
Qed.

Definition rectangular_index_capacity_check iw facts upper plan := match admission_lookup facts upper with
  | Some (AdmissionIndex lower high)=>
      (0<=?lower) && (0<=?high-1) && ((high-1)*rectangular_plan_pitch plan<=?scalar_half iw Index)
  | _=>false end.
Theorem rectangular_index_capacity_from_known_facts : forall iw cfg ctx base facts env upper plan,
  rectangular_index_capacity_check iw facts upper plan=true -> admission_known_facts_models iw cfg ctx base facts env ->
  exists bound actual,env upper=Some (ScalarBinding (Bits Index actual)) /\
    0<=actual<=bound /\ bound*rectangular_plan_pitch plan<=scalar_modulus iw Index.
Proof.
  intros iw cfg ctx base facts env upper plan Hcheck Henv;unfold rectangular_index_capacity_check in Hcheck.
  destruct (admission_lookup facts upper) as [[ty|lower high|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|]
    eqn:Elookup;try discriminate.
  repeat rewrite Bool.andb_true_iff in Hcheck;destruct Hcheck as [[Hlower Hbound] Hcapacity].
  apply Z.leb_le in Hlower,Hbound,Hcapacity.
  specialize (Henv upper (AdmissionIndex lower high) Elookup).
  destruct Henv as [binding [Eenv [actual [Ebinding [Hvalid Hrange]]]]];subst binding.
  exists (high-1),actual;split;[exact Eenv|];split;[lia|].
  pose proof (index_half_modulus iw);lia.
Qed.

Theorem rectangular_index_capacity_from_source_facts : forall iw cfg ctx base facts env upper plan,
  rectangular_index_capacity_check iw facts upper plan=true -> admission_environment_models iw cfg ctx base facts env ->
  exists bound actual,env upper=Some (ScalarBinding (Bits Index actual)) /\
    0<=actual<=bound /\ bound*rectangular_plan_pitch plan<=scalar_modulus iw Index.
Proof. intros;eapply rectangular_index_capacity_from_known_facts;[exact H|apply closed_admission_known_facts;exact H0]. Qed.
