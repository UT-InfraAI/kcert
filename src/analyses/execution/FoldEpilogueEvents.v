(** Locate each admitted in-place read at the executing owner's epilogue. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl prefix.PurePrefix
  mapping.NestedOwnership mapping.NestedIndexOwnership memory.IndexProvenance affine.AffineAccessFootprints
  mapping.RectangularAccessPlan admission.ArgumentAdmission execution.StructuredControlFrame execution.StructuredFootprints
  execution.ScopedFoldFrame mapping.OutputFoldAccess mapping.OutputFoldStridedAccess mapping.OutputFoldEpilogue
  execution.FoldControlOwnership execution.FoldIndexOwnership execution.FoldStridedAccessEvents.
Import ListNotations.
Open Scope Z_scope.

Definition fold_current_footprints parameters control :=
  match control with
  | ThreadRunning _ _ (RegionDo instruction _) _ _=>caller_instruction_footprints parameters instruction
  | _=>Some []
  end.

Lemma fold_current_caller_event : forall iw cfg parameters schema values entries root footprints context control memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  caller_region_footprints parameters root=Some footprints ->
  structured_control_frame root (parameter_environment parameters values) control ->
  thread_access iw cfg context control memory=Returned (Some event) ->
  exists access,fold_current_footprints parameters control=Some [access] /\
    In access footprints /\ caller_event_matches values access event.
Proof.
  intros iw cfg parameters schema values entries root footprints context control memory event Hi Hquery Hframe E.
  destruct control as [kind types [exit names|instruction following] env continuation|];try discriminate.
  destruct Hframe as [Hpart [Henv Hrest]].
  destruct (caller_region_footprints_member _ _ _ _ _ Hquery Hpart) as [local [Elocal Hin]].
  destruct (caller_instruction_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Elocal Henv E) as [access [Hmember Hmatch]].
  assert (Hsingle:local=[access]).
  { destruct instruction;cbn [thread_access] in E;try discriminate;
      cbn [caller_instruction_footprints] in Elocal;
      destruct (direct_caller_footprint _ _ _ _) as [found|];[|discriminate| |discriminate];
      injection Elocal as <-;destruct Hmember as [<-|[]];reflexivity. }
  exists access;split;[exact (eq_trans Elocal (f_equal Some Hsingle))|auto].
Qed.

Lemma fold_suffix_prefix : forall suffix body,
  iteration_suffix suffix body -> exists done,body=fold_right RegionDo suffix done.
Proof.
  intros suffix body H;induction H.
  - exists [];reflexivity.
  - destruct IHiteration_suffix as [done ->];eexists (_::done);reflexivity.
Qed.

Lemma fold_nested_no_output_read : forall iw context parameters values ids prefix initial setup body
    ro rs co cs writes footprints reads lower upper step induction arguments initial_values results carried
    nested following entry inner outer control caller,
  fold_epilogue_reads parameters writes footprints (nested_column_seed ids prefix setup) body=Some reads ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] (RegionDo (ForInstruction lower upper step induction arguments initial_values results carried nested) following)
      entry (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  scoped_fold_active nested (existing_bindings_preserved entry) YieldExit [] following
    (ResumeLoop inner (ResumeLoop outer FinishThread)) control ->
  fold_current_footprints parameters control=Some [caller] ->
  iteration_mode caller=ReadAccess ->
  fold_output_argument writes (iteration_argument caller)=false.
Proof.
  intros iw context parameters values ids prefix initial setup body ro rs co cs writes footprints reads
    lower upper step induction arguments initial_values results carried nested following entry inner outer control caller
    Hreads Hentry Hscoped Hcaller Hmode.
  remember (ThreadRunning YieldExit [] (RegionDo (ForInstruction lower upper step induction arguments initial_values results carried nested) following)
    entry (ResumeLoop inner (ResumeLoop outer FinishThread))) as active eqn:Eactive in Hentry.
  destruct Hentry as [|remaining|parent row_parent suffix| | |];try discriminate.
  inversion Eactive;subst suffix.
  match goal with
  | Hsuffix:iteration_suffix _ body |- _=false=>
      destruct (fold_suffix_prefix _ _ Hsuffix) as [done Ebody]
  end.
  rewrite Ebody in Hreads;apply fold_epilogue_nested_reads in Hreads.
  destruct Hscoped as [kind types [exit names|instruction rest] env continuation Hpart Henv Hcontinuation];[discriminate|].
  eapply fold_no_output_reads_member;[exact Hreads| |exact Hcaller|exact Hmode].
  eapply structured_region_part_instructions;[exact Hpart|left;reflexivity].
Qed.

Theorem fold_epilogue_actual_read : forall iw cfg context parameters schema values entries facts ids prefix initial setup body
    ro rs co cs control memory event pitch_plan stride writes footprints reads caller,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup (RegionEnd YieldExit [])=Some pitch_plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) (strided_output_capacity_plan pitch_plan stride)=true ->
  check_output_fold_strided_writes parameters (nested_column_seed ids prefix setup) (rectangular_plan_pitch pitch_plan) body=Some (stride,writes) ->
  forallb pure_prefix_instruction prefix=true ->
  fold_no_output_reads parameters writes setup=true ->
  fold_epilogue_reads parameters writes footprints (nested_column_seed ids prefix setup) body=Some reads ->
  0<=ro -> 0<rs -> 0<=co -> 0<cs ->
  nested_fold_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  nested_fold_indices iw context ids prefix initial setup body control ->
  fold_current_footprints parameters control=Some [caller] ->
  iteration_mode caller=ReadAccess ->
  fold_output_argument writes (iteration_argument caller)=true ->
  thread_access iw cfg context control memory=Returned (Some event) ->
  exists rr cr access,0<=rr /\ 0<=cr /\ 0<=co+cr*cs<rectangular_plan_pitch pitch_plan /\ In access reads /\
    iteration_event_matches values (affine_value (affine_access_expression access) (ro+rr*rs) (co+cr*cs))
      (affine_access_slot access) event.
Proof.
  intros iw cfg context parameters schema values entries facts ids prefix initial setup body
    ro rs co cs control memory event pitch_plan stride writes footprints reads caller
    Hi Ederive Hplan Hcapacity Hwrites Hprefix Hsetup Hreads Hro Hrs Hco Hcs Howned Hindices Hcaller Hmode Houtput Eevent.
  destruct Howned as [control Howned|].
  2:{ assert (Hno:fold_output_argument writes (iteration_argument caller)=false) by
        (eapply fold_nested_no_output_read;eassumption).
      congruence. }
  destruct Hindices as [control Hindices|lower upper step induction arguments initial_values results carried nested following entry inner outer control Hreadonly Hentry Hscoped].
  2:{ destruct (nested_active_element_affine_facts iw context ids prefix initial setup body
        (RegionDo (ForInstruction lower upper step induction arguments initial_values results carried nested) following)
        entry inner outer Hentry) as [done [row [column [parent [Hbody _]]]]].
      assert (Hno:fold_no_output_reads parameters writes (structured_instructions nested)=true).
      { rewrite Hbody in Hreads;eapply fold_epilogue_nested_reads;exact Hreads. }
      destruct Hscoped as [kind types [exit names|instruction rest] env continuation Hpart Henv Hcontinuation];[discriminate|].
      assert (Hother:fold_output_argument writes (iteration_argument caller)=false).
      { eapply fold_no_output_reads_member;[exact Hno| |exact Hcaller|exact Hmode].
        eapply structured_region_part_instructions;[exact Hpart|left;reflexivity]. }
      congruence. }
  pose proof Howned as Hactive.
  destruct Howned as [done remaining env Ep Eenv|
    remaining parent local rr high [done Esetup] Hrr Hrbound Hp Hm Hrow|
    parent row_parent suffix local rr high cr column_high Hrr Hcr Hrbound Hcbound Hp Hm Hsuffix Hrow Hlocal|
    parent local rr high Hrr Hrbound Hp Hm Hrow|env|].
  - destruct remaining as [|instruction rest].
    + cbn [nested_top_region iteration_loop_region fold_right thread_access] in Eevent;discriminate.
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply andb_true_iff in Hprefix as [_ Htail];cbn in Htail;
        apply andb_true_iff in Htail as [Hpure _];exact Hpure. }
      cbn [nested_top_region fold_right thread_access] in Eevent.
      destruct instruction;cbn in Hpure,Eevent;try discriminate.
  - destruct remaining as [|instruction rest].
    + cbn [nested_row_region nested_inner_region fold_right thread_access] in Eevent;discriminate.
    + assert (Hno:fold_output_argument writes (iteration_argument caller)=false).
      { eapply fold_no_output_reads_member;[exact Hsetup| |exact Hcaller|exact Hmode].
        rewrite Esetup;apply in_or_app;right;left;reflexivity. }
      congruence.
  - destruct suffix as [kind names|instruction following];[discriminate|].
    destruct instruction;cbn [thread_access] in Eevent;try discriminate.
    2:{ cbn [fold_current_footprints caller_instruction_footprints] in Hcaller.
        destruct (direct_caller_footprint _ _ _ _) as [found|] eqn:Efound;[|discriminate].
        injection Hcaller as <-;destruct (direct_caller_footprint_sound _ _ _ _ _ Efound) as [Hwrite _];
        rewrite Hwrite in Hmode;discriminate. }
    cbn [fold_current_footprints caller_instruction_footprints] in Hcaller.
    destruct (direct_caller_footprint _ _ _ _) as [found|] eqn:Ecaller;[|discriminate].
    injection Hcaller as <-.
    destruct (output_fold_strided_active_affine_context iw cfg context parameters schema values entries facts ids prefix initial setup body
      ro rs co cs (LoadInstruction result view indices) following local _ _ pitch_plan stride writes
      Hi Ederive Hplan Hcapacity Hwrites Hro Hrs Hco Hcs Hactive Hindices)
      as [row_round [column_round [done [Hrr' [Hcr' [Hcolumn [Hbody [Hparameters [Haffine Hrange]]]]]]]]].
    destruct (fold_epilogue_read_at done parameters writes footprints (nested_column_seed ids prefix setup)
      result view indices following reads found ltac:(rewrite <-Hbody;exact Hreads) Ecaller Houtput)
      as [access [Haccess Eaccess]].
    assert (Haccess_range:0<=affine_value (affine_access_expression access) (ro+row_round*rs) (co+column_round*cs)<scalar_modulus iw Index).
    { destruct (checked_output_fold_strided_writes _ _ _ _ _ _ Hwrites) as [_ [_ [Ewrites _]]].
      destruct (fold_epilogue_reads_match_writes _ _ _ _ _ _ Ewrites Hreads access Haccess) as [write [Hwrite ->]].
      apply Hrange;exact Hwrite. }
    assert (Hinstruction:instruction_affine_footprints parameters (affine_prefix_facts (nested_column_seed ids prefix setup) done)
        (LoadInstruction result view indices)=Some [access]) by (cbn [instruction_affine_footprints];rewrite Eaccess;reflexivity).
    destruct (instruction_affine_event iw cfg parameters schema values entries (ro+row_round*rs) (co+column_round*cs)
      (affine_prefix_facts (nested_column_seed ids prefix setup) done) (LoadInstruction result view indices)
      [access] context YieldExit [] following local FinishThread memory event Hi Hparameters Haffine Hinstruction
      ltac:(intros item [<-|[]];exact Haccess_range) Eevent) as [actual [[<-|[]] Hactual]].
    exists row_round,column_round,access;auto.
  - discriminate.
  - discriminate.
  - discriminate.
Qed.
