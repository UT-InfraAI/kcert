(** * Rectangular coordinates, owner identity, and byte-slot independence.
    The pitch and column bounds are explicit. A source checker must derive
    these values from the index arithmetic and inner loop bound. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents Ordering.
From Kcert.Analyses Require Import base.InputFacts execution.IterationFootprints execution.IterationIndependence.
Open Scope Z_scope.

Theorem rectangular_linear_index_injective : forall pitch row column other_row other_column,
  0<pitch -> 0<=column<pitch -> 0<=other_column<pitch ->
  row*pitch+column=other_row*pitch+other_column -> row=other_row /\ column=other_column.
Proof.
  intros pitch row column other_row other_column Hpitch Hcolumn Hother E.
  assert (Er:row=other_row).
  { destruct (Z_lt_ge_dec row other_row);[nia|].
    destruct (Z_lt_ge_dec other_row row);[nia|lia]. }
  subst other_row;split;[reflexivity|lia].
Qed.
Theorem rectangular_owner_coordinates_injective : forall row_stride column_stride
    row_owner row_round column_owner column_round other_row_owner other_row_round other_column_owner other_column_round,
  0<row_stride -> 0<column_stride ->
  0<=row_owner<row_stride -> 0<=other_row_owner<row_stride ->
  0<=column_owner<column_stride -> 0<=other_column_owner<column_stride ->
  row_owner+row_round*row_stride=other_row_owner+other_row_round*row_stride ->
  column_owner+column_round*column_stride=other_column_owner+other_column_round*column_stride ->
  row_owner=other_row_owner /\ column_owner=other_column_owner.
Proof.
  intros rs cs ro rr co cr oro orr oco ocr Hrs Hcs Hro Horo Hco Hoco Er Ec;split.
  - assert (E:((ro+rr*rs) mod rs)=((oro+orr*rs) mod rs)) by (rewrite Er;reflexivity).
    rewrite !Z.mod_add in E by lia;rewrite (Z.mod_small ro rs Hro),(Z.mod_small oro rs Horo) in E;exact E.
  - assert (E:((co+cr*cs) mod cs)=((oco+ocr*cs) mod cs)) by (rewrite Ec;reflexivity).
    rewrite !Z.mod_add in E by lia;rewrite (Z.mod_small co cs Hco),(Z.mod_small oco cs Hoco) in E;exact E.
Qed.
Theorem rectangular_slots_of_distinct_owners : forall pitch row_stride column_stride
    row_owner row_round column_owner column_round other_row_owner other_row_round other_column_owner other_column_round,
  0<pitch -> 0<row_stride -> 0<column_stride ->
  0<=row_owner<row_stride -> 0<=other_row_owner<row_stride ->
  0<=column_owner<column_stride -> 0<=other_column_owner<column_stride ->
  0<=column_owner+column_round*column_stride<pitch ->
  0<=other_column_owner+other_column_round*column_stride<pitch ->
  (row_owner<>other_row_owner \/ column_owner<>other_column_owner) ->
  (row_owner+row_round*row_stride)*pitch+(column_owner+column_round*column_stride)<>
    (other_row_owner+other_row_round*row_stride)*pitch+(other_column_owner+other_column_round*column_stride).
Proof.
  intros pitch rs cs ro rr co cr oro orr oco ocr Hp Hrs Hcs Hro Horo Hco Hoco Hcolumn Hother Howners E.
  destruct (rectangular_linear_index_injective pitch _ _ _ _ Hp Hcolumn Hother E) as [Er Ec].
  destruct (rectangular_owner_coordinates_injective rs cs ro rr co cr oro orr oco ocr Hrs Hcs Hro Horo Hco Hoco Er Ec) as [-> ->].
  destruct Howners;contradiction.
Qed.
Theorem rectangular_same_argument_events_nonconflicting : forall memory values first second pitch row column other_row other_column a b,
  iteration_argument first=iteration_argument second -> iteration_width first=iteration_width second ->
  iteration_indexed first=true -> iteration_indexed second=true ->
  0<pitch -> 0<=column<pitch -> 0<=other_column<pitch -> (row<>other_row \/ column<>other_column) ->
  iteration_event_matches values (row*pitch+column) first a ->
  iteration_event_matches values (other_row*pitch+other_column) second b ->
  event_within_memory memory a -> event_within_memory memory b -> ~byte_conflict a b.
Proof.
  intros memory values first second pitch row column other_row other_column a b Hargument Hwidth Hindexa Hindexb Hpitch Hcolumn Hother Hcoordinates Ha Hb Hma Hmb.
  eapply same_argument_iteration_events_do_not_conflict;try eassumption.
  intros E;destruct (rectangular_linear_index_injective pitch row column other_row other_column Hpitch Hcolumn Hother E) as [-> ->].
  destruct Hcoordinates;contradiction.
Qed.

Theorem rectangular_linear_index_range : forall pitch rows row column,
  0<pitch -> 0<=row<rows -> 0<=column<pitch -> 0<=row*pitch+column<rows*pitch.
Proof. intros;nia. Qed.
