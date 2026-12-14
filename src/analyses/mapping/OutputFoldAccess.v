(** * Affine output addresses around readonly scalar folds.
    Source-derived scalar facts survive a completed structured instruction.
    The output query visits the enclosing sequence and checks readonly nested
    folds. Nested reads use the separate caller provenance query. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace Ordering.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl memory.IndexProvenance affine.AffineAccessFootprints mapping.RectangularAccessPlan mapping.RectangularOwnership base.InputFacts execution.StructuredBindingFrame execution.StructuredControlFrame execution.StructuredFootprints readonly.ReadonlyRegion.
Import ListNotations.
Open Scope Z_scope.

Theorem structured_affine_instruction_facts_sound : forall instruction iw cfg context fuel run row column facts env memory local final,
  affine_environment_models iw row column facts env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  affine_environment_models iw row column (affine_instruction_facts facts instruction) local.
Proof.
  intros instruction iw cfg context fuel run row column facts env memory local final Henv E.
  destruct instruction;try (eapply affine_environment_preserved;[exact Henv|eapply structured_instruction_preserves_existing;exact E]).
  eapply affine_instruction_facts_sound;[reflexivity|exact Henv|exact E].
Qed.
Theorem affine_environment_frame_property : forall iw row column facts,
  environment_frame_property (affine_environment_models iw row column facts).
Proof. intros iw row column facts before after Hframe Henv;eapply affine_environment_preserved;eassumption. Qed.

Theorem readonly_region_part : forall child root,
  structured_region_part child root -> readonly_regionb root=true -> readonly_regionb child=true.
Proof.
  intros child root H;induction H;intros E;[exact E|..];apply Bool.andb_true_iff in E as [Hhead Htail].
  - auto.
  - apply IHstructured_region_part;exact Hhead.
  - apply IHstructured_region_part;apply Bool.andb_true_iff in Hhead as [Hyes Hno];exact Hyes.
  - apply IHstructured_region_part;apply Bool.andb_true_iff in Hhead as [Hyes Hno];exact Hno.
Qed.
Theorem readonly_control_access_mode : forall root iw cfg context control memory event,
  readonly_regionb root=true -> structured_control_frame root (fun _=>True) control ->
  thread_access iw cfg context control memory=Returned (Some event) -> event_mode event=ReadAccess.
Proof.
  intros root iw cfg context control memory event Hread Hframe E.
  destruct control as [expected types region env rest|];[|discriminate].
  destruct region as [kind ids|instruction following];[discriminate|].
  destruct Hframe as [Hpart [Henv Hrest]].
  pose proof (readonly_region_part _ _ Hpart Hread) as Hlocal.
  destruct instruction;cbn [thread_access] in E;try discriminate.
  - destruct (lookup_runtime_view env view) as [binding|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    destruct (lookup_scalars env indices) as [arguments|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    destruct (traced_runtime_memref_load _ _ _ _ _ _) as [[value actual]|reason| |reason|reason] eqn:Eevent;
      cbn [bind_execution] in E;try discriminate.
    inversion E;subst actual.
    destruct (traced_runtime_load_origin _ _ _ _ _ _ _ _ Eevent) as [layout [container [Hlayout [Etrace Hvalue]]]].
    destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Etrace) as [_ [[Hmode Hrestmode] Hremaining]];exact Hmode.
Qed.

Definition output_fold_instruction_writes parameters facts instruction : option (list affine_access_footprint) :=
  match instruction with
  | StoreInstruction view value indices=>instruction_affine_footprints parameters facts (StoreInstruction view value indices)
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _=>Some []
  | ForInstruction _ _ _ _ _ _ _ _ body=>if readonly_regionb body then Some [] else None
  | _=>None end.
Fixpoint output_fold_writes parameters facts region : option (list affine_access_footprint) := match region with
  | RegionEnd YieldExit []=>Some []
  | RegionDo instruction following=>match output_fold_instruction_writes parameters facts instruction,
      output_fold_writes parameters (affine_instruction_facts facts instruction) following with
      | Some head,Some tail=>Some (head++tail) | _,_=>None end
  | _=>None end.
Lemma output_fold_instruction_writes_indexed : forall parameters facts instruction writes,
  output_fold_instruction_writes parameters facts instruction=Some writes ->
  forall footprint,In footprint writes -> iteration_indexed (affine_access_slot footprint)=true.
Proof.
  intros parameters facts instruction writes H footprint Hin.
  destruct instruction;cbn [output_fold_instruction_writes] in H;try discriminate;
    try (inversion H;subst;contradiction).
  - cbn [instruction_affine_footprints] in H.
    destruct (affine_access_certificate _ _ _ _ _) as [actual|] eqn:E;[|discriminate].
    inversion H;subst;destruct Hin as [<-|Hin];[|contradiction].
    eapply affine_access_certificate_indexed;exact E.
  - destruct (readonly_regionb body);inversion H;subst;contradiction.
Qed.
Theorem output_fold_writes_indexed : forall parameters facts region writes,
  output_fold_writes parameters facts region=Some writes ->
  forall footprint,In footprint writes -> iteration_indexed (affine_access_slot footprint)=true.
Proof.
  intros parameters facts region;revert facts;induction region as [kind values|instruction next IH];
    intros facts writes H footprint Hin.
  - destruct kind;destruct values;cbn in H;try discriminate;inversion H;subst;contradiction.
  - cbn [output_fold_writes] in H.
    destruct (output_fold_instruction_writes _ _ _) as [head|] eqn:Ehead;[|discriminate].
    destruct (output_fold_writes _ _ _) as [tail|] eqn:Etail;[|discriminate].
    inversion H;subst;apply in_app_or in Hin as [Hin|Hin].
    + eapply output_fold_instruction_writes_indexed;eassumption.
    + eapply IH;eassumption.
Qed.
Theorem output_fold_writes_suffix : forall done suffix parameters facts footprints,
  output_fold_writes parameters facts (fold_right RegionDo suffix done)=Some footprints ->
  exists tail,output_fold_writes parameters (affine_prefix_facts facts done) suffix=Some tail /\ incl tail footprints.
Proof.
  induction done as [|instruction following IH];intros suffix parameters facts footprints E.
  - exists footprints;split;[exact E|intros item Hin;exact Hin].
  - cbn [fold_right output_fold_writes] in E.
    destruct (output_fold_instruction_writes _ _ _) as [head|] eqn:Ehead;[|discriminate].
    destruct (output_fold_writes _ _ _) as [next|] eqn:Enext;[|discriminate].
    inversion E;subst footprints;destruct (IH _ _ _ _ Enext) as [tail [Etail Hin]].
    exists tail;split;[exact Etail|];intros item Hitem;apply in_or_app;right;auto.
Qed.
Theorem output_fold_store_event_at_prefix : forall done iw cfg parameters schema values entries row column facts body footprints
    view value indices following context expected types env rest memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  body=fold_right RegionDo (RegionDo (StoreInstruction view value indices) following) done ->
  output_fold_writes parameters facts body=Some footprints -> parameter_environment parameters values env ->
  affine_environment_models iw row column (affine_prefix_facts facts done) env ->
  (forall footprint,In footprint footprints -> 0<=affine_value (affine_access_expression footprint) row column<scalar_modulus iw Index) ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo (StoreInstruction view value indices) following) env rest)
    memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\ iteration_event_matches values
    (affine_value (affine_access_expression footprint) row column) (affine_access_slot footprint) event.
Proof.
  intros done iw cfg parameters schema values entries row column facts body footprints view value indices following context expected types
    env rest memory event Hi Hbody Hquery Hparameters Hfacts Hrange Eevent.
  rewrite Hbody in Hquery;destruct (output_fold_writes_suffix _ _ _ _ _ Hquery) as [tail [Etail Hin]].
  cbn [output_fold_writes output_fold_instruction_writes] in Etail.
  destruct (instruction_affine_footprints parameters (affine_prefix_facts facts done) (StoreInstruction view value indices))
    as [head|] eqn:Ehead;[|discriminate].
  destruct (output_fold_writes parameters (affine_instruction_facts (affine_prefix_facts facts done) (StoreInstruction view value indices)) following)
    as [next|] eqn:Enext;[|discriminate].
  inversion Etail;subst tail.
  assert (Hmember:incl head footprints).
  { intros item Hitem;apply Hin;apply in_or_app;auto. }
  destruct (instruction_affine_event iw cfg parameters schema values entries row column
    (affine_prefix_facts facts done) (StoreInstruction view value indices) head context expected types following env rest memory event
    Hi Hparameters Hfacts Ehead
    ltac:(intros item Hitem;apply Hrange;apply Hmember;exact Hitem) Eevent) as [footprint [Hfootprint Hmatch]].
  exists footprint;split;[apply Hmember;exact Hfootprint|exact Hmatch].
Qed.
Definition output_fold_row_majorb pitch footprint :=
  affine_index_eqb (affine_access_expression footprint) (row_major_affine pitch).
Definition check_output_fold_writes parameters facts pitch region :=
  match output_fold_writes parameters facts region with
  | Some writes=>if (0<?pitch) && forallb (output_fold_row_majorb pitch) writes then Some writes else None
  | None=>None end.
Theorem checked_output_fold_writes : forall parameters facts pitch region writes,
  check_output_fold_writes parameters facts pitch region=Some writes ->
  0<pitch /\ output_fold_writes parameters facts region=Some writes /\
  (forall footprint,In footprint writes -> affine_access_expression footprint=row_major_affine pitch).
Proof.
  intros parameters facts pitch region writes E;unfold check_output_fold_writes in E.
  destruct (output_fold_writes parameters facts region) as [found|] eqn:Ewrites;[|discriminate].
  destruct ((0<?pitch) && forallb (output_fold_row_majorb pitch) found) eqn:Echeck;[|discriminate].
  inversion E;subst;apply Bool.andb_true_iff in Echeck as [Hpositive Hcheck];apply Z.ltb_lt in Hpositive.
  split;[exact Hpositive|];split;[reflexivity|];intros footprint Hin.
  apply forallb_forall with (x:=footprint) in Hcheck;[|exact Hin].
  apply affine_index_eqb_sound;exact Hcheck.
Qed.

Theorem output_fold_same_argument_writes_nonconflicting : forall parameters facts pitch region writes memory values
    first second row column other_row other_column a b,
  check_output_fold_writes parameters facts pitch region=Some writes -> In first writes -> In second writes ->
  iteration_argument (affine_access_slot first)=iteration_argument (affine_access_slot second) ->
  iteration_width (affine_access_slot first)=iteration_width (affine_access_slot second) ->
  0<=column<pitch -> 0<=other_column<pitch -> (row<>other_row \/ column<>other_column) ->
  iteration_event_matches values (affine_value (affine_access_expression first) row column) (affine_access_slot first) a ->
  iteration_event_matches values (affine_value (affine_access_expression second) other_row other_column) (affine_access_slot second) b ->
  event_within_memory memory a -> event_within_memory memory b -> ~byte_conflict a b.
Proof.
  intros parameters facts pitch region writes memory values first second row column other_row other_column a b
    Hquery Hfirst Hsecond Hargument Hwidth Hcolumn Hother Hcoordinates Ha Hb Hma Hmb.
  destruct (checked_output_fold_writes _ _ _ _ _ Hquery) as [Hpitch [Ewrites Hexpressions]].
  rewrite (Hexpressions first Hfirst) in Ha;rewrite (Hexpressions second Hsecond) in Hb.
  assert (Efirst:affine_value (row_major_affine pitch) row column=row*pitch+column)
    by (change (pitch*row+1*column+0=row*pitch+column);ring).
  assert (Esecond:affine_value (row_major_affine pitch) other_row other_column=other_row*pitch+other_column)
    by (change (pitch*other_row+1*other_column+0=other_row*pitch+other_column);ring).
  rewrite Efirst in Ha;rewrite Esecond in Hb.
  eapply rectangular_same_argument_events_nonconflicting with (first:=affine_access_slot first) (second:=affine_access_slot second)
    (pitch:=pitch) (row:=row) (column:=column) (other_row:=other_row) (other_column:=other_column);try eassumption;
      eapply output_fold_writes_indexed;eassumption.
Qed.
