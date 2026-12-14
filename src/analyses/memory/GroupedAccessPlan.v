(** * Checked grouped output stores and arbitrary readonly caller accesses.
    Source SSA analysis derives store positions. The caller contract supplies
    read/write separation. Different rows own disjoint output spans. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory AddressBinding LaunchContext ThreadStep AccessEvents Trace Ordering.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts execution.IterationFootprints execution.IterationIndependence execution.IterationControl memory.IndexProvenance affine.AffineAccessFootprints memory.GroupedIndexOwnership mapping.NestedOwnership mapping.OutputFoldAccess execution.StructuredFootprints execution.FoldAccessIndependence execution.ParameterFactFrame publication.NestedCapacity.
Import ListNotations.
Open Scope Z_scope.
Record grouped_access_plan := {
  grouped_plan_width:Z;
  grouped_plan_writes:list affine_access_footprint;
  grouped_plan_callers:list iteration_footprint;
}.
Definition grouped_write_positionb width footprint :=
  let expression:=affine_access_expression footprint in
  (affine_row expression=?width) && (affine_column expression=?0) &&
  (0<=?affine_constant expression) && (affine_constant expression<?width).
Definition check_grouped_access_plan parameters induction prefix body : option grouped_access_plan :=
  if nested_leaf_regionb body then
    match output_fold_writes parameters (grouped_row_seed induction prefix) body,caller_region_footprints parameters body with
    | Some (first::rest),Some callers=>let width:=affine_row (affine_access_expression first) in
        if (0<?width) && (width<=?1024) && forallb (grouped_write_positionb width) (first::rest) then
          Some {|grouped_plan_width:=width;grouped_plan_writes:=first::rest;grouped_plan_callers:=callers|}
        else None
    | _,_=>None end
  else None.
Theorem checked_grouped_access_plan : forall parameters induction prefix body plan,
  check_grouped_access_plan parameters induction prefix body=Some plan ->
  nested_leaf_regionb body=true /\ 0<grouped_plan_width plan<=1024 /\
  output_fold_writes parameters (grouped_row_seed induction prefix) body=Some (grouped_plan_writes plan) /\
  caller_region_footprints parameters body=Some (grouped_plan_callers plan) /\
  (forall footprint,In footprint (grouped_plan_writes plan) ->
    affine_row (affine_access_expression footprint)=grouped_plan_width plan /\
    affine_column (affine_access_expression footprint)=0 /\
    0<=affine_constant (affine_access_expression footprint)<grouped_plan_width plan).
Proof.
  intros parameters induction prefix body plan E;unfold check_grouped_access_plan in E.
  destruct (nested_leaf_regionb body) eqn:Hbody;[|discriminate].
  destruct (output_fold_writes _ _ _) as [[|first rest]|] eqn:Ewrites;try discriminate.
  destruct (caller_region_footprints _ _) as [callers|] eqn:Ecallers;[|discriminate].
  destruct ((0<?_) && (_<=?1024) && forallb _ _) eqn:H;[|discriminate].
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[Hpositive Hwidth] Hpositions].
  apply Z.ltb_lt in Hpositive;apply Z.leb_le in Hwidth;inversion E;subst plan;cbn.
  split;[reflexivity|];split;[lia|];split;[reflexivity|];split;[reflexivity|].
  intros footprint Hin;apply forallb_forall with (x:=footprint) in Hpositions;[|exact Hin].
  unfold grouped_write_positionb in Hpositions;repeat rewrite Bool.andb_true_iff in Hpositions.
  destruct Hpositions as [[[Hr Hc] Hl] Hu];apply Z.eqb_eq in Hr,Hc;apply Z.leb_le in Hl;apply Z.ltb_lt in Hu;auto.
Qed.
Definition grouped_capacity_check iw facts upper plan := match admission_lookup facts upper with
  | Some (AdmissionIndex lower high)=>(0<=?lower) && (0<=?high-1) && ((high-1)*grouped_plan_width plan<=?scalar_half iw Index)
  | _=>false end.
Theorem grouped_cached_capacity : forall iw cfg ctx base facts env upper plan high,
  grouped_capacity_check iw facts upper plan=true -> admission_known_facts_models iw cfg ctx base facts env ->
  grouped_cached_bound iw upper env high -> 0<grouped_plan_width plan<=1024 -> high*grouped_plan_width plan<=scalar_modulus iw Index.
Proof.
  intros iw cfg ctx base facts env upper plan high Hcheck Hfacts [ty [raw [Eraw Ehigh]]] Hwidth.
  unfold grouped_capacity_check in Hcheck.
  destruct (admission_lookup facts upper) as [[t|lower last|w extent readable writable|f|f extent readable writable|w literal|range_width range_lower range_upper]|] eqn:Ef;
    try discriminate.
  repeat rewrite Bool.andb_true_iff in Hcheck;destruct Hcheck as [[Hl Hlast] Hcap].
  apply Z.leb_le in Hl,Hlast,Hcap.
  destruct (Hfacts upper (AdmissionIndex lower last) Ef) as [binding [Eenv [actual [Ebinding [Hvalid Hrange]]]]];subst binding.
  rewrite Eenv in Eraw;inversion Eraw;subst ty raw.
  pose proof (nonnegative_signed_index_le iw actual ltac:(lia)).
  assert (Hroom:scalar_half iw Index+grouped_plan_width plan<=scalar_modulus iw Index).
  { destruct iw;[change (2147483648+grouped_plan_width plan<=4294967296)|
      change (9223372036854775808+grouped_plan_width plan<=18446744073709551616)];lia. }
  rewrite Ehigh;nia.
Qed.
Theorem grouped_write_range : forall parameters induction prefix body plan footprint row high iw,
  check_grouped_access_plan parameters induction prefix body=Some plan -> In footprint (grouped_plan_writes plan) ->
  0<=row<high -> high*grouped_plan_width plan<=scalar_modulus iw Index ->
  0<=affine_value (affine_access_expression footprint) row 0<scalar_modulus iw Index.
Proof.
  intros parameters induction prefix body plan footprint row high iw Hplan Hin Hrow Hcap.
  destruct (checked_grouped_access_plan _ _ _ _ _ Hplan) as [Hbody [Hwidth [Hwrites [Hcallers Hpositions]]]].
  destruct (Hpositions footprint Hin) as [Hr [Hc Hl]];unfold affine_value;rewrite Hr,Hc;nia.
Qed.
Theorem grouped_distinct_row_slots : forall parameters induction prefix body plan first second row other_row,
  check_grouped_access_plan parameters induction prefix body=Some plan ->
  In first (grouped_plan_writes plan) -> In second (grouped_plan_writes plan) -> row<>other_row ->
  affine_value (affine_access_expression first) row 0<>affine_value (affine_access_expression second) other_row 0.
Proof.
  intros parameters induction prefix body plan first second row other_row Hplan Hfirst Hsecond Hrows.
  destruct (checked_grouped_access_plan _ _ _ _ _ Hplan) as [Hbody [Hwidth [Hwrites [Hcallers Hpositions]]]].
  destruct (Hpositions first Hfirst) as [Hr [Hc Hl]];destruct (Hpositions second Hsecond) as [Hother_r [Hother_c Hother_l]].
  unfold affine_value;rewrite Hr,Hc,Hother_r,Hother_c;nia.
Qed.
Definition grouped_independence_check schema plan :=
  fold_caller_pairs_check schema (grouped_plan_callers plan) && fold_write_pairs_check schema (grouped_plan_writes plan).
Theorem grouped_write_events_nonconflicting : forall iw cfg parameters schema values entries induction prefix body plan first second row other_row a b,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  check_grouped_access_plan parameters induction prefix body=Some plan -> grouped_independence_check schema plan=true ->
  In first (grouped_plan_writes plan) -> In second (grouped_plan_writes plan) -> row<>other_row ->
  iteration_event_matches values (affine_value (affine_access_expression first) row 0) (affine_access_slot first) a ->
  iteration_event_matches values (affine_value (affine_access_expression second) other_row 0) (affine_access_slot second) b ->
  event_within_memory (listed_memory entries) a -> event_within_memory (listed_memory entries) b -> ~byte_conflict a b.
Proof.
  intros iw cfg parameters schema values entries induction prefix body plan first second row other_row a b
    Hi Hplan Hcheck Hfirst Hsecond Hrows Ha Hb Hma Hmb.
  unfold grouped_independence_check in Hcheck;apply Bool.andb_true_iff in Hcheck as [_ Hcheck].
  pose proof (iteration_footprints_check_sound parameters schema _ Hcheck) as Hsound.
  eapply Hsound;[exact Hi|apply in_map;exact Hfirst|apply in_map;exact Hsecond| |exact Ha|exact Hb|exact Hma|exact Hmb].
  eapply grouped_distinct_row_slots;eassumption.
Qed.
