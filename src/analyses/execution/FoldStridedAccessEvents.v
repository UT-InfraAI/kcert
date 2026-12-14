(** * Actual strided output-store events from fold-aware ownership.
    The owner may store several elements. Each store retains the strided
    address [(S*P)*row + column + k*P] derived from its enclosing source
    prefix; the row-stride capacity check bounds every such address. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep AccessEvents Trace Ordering.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationFootprints execution.IterationControl prefix.PurePrefix readonly.ReadonlySetup mapping.NestedOwnership mapping.NestedIndexOwnership memory.IndexProvenance affine.AffineAccessFootprints mapping.RectangularAccessPlan mapping.RectangularOwnership publication.NestedCapacity admission.ArgumentAdmission execution.ParameterFactFrame execution.StructuredControlFrame readonly.ReadonlyRegion execution.ScopedFoldFrame mapping.OutputFoldAccess mapping.OutputFoldStridedAccess execution.FoldControlOwnership execution.FoldIndexOwnership execution.FoldAccessEvents.
Import ListNotations.
Open Scope Z_scope.

Theorem output_fold_strided_active_affine_context : forall iw cfg context parameters schema values entries facts ids prefix initial setup body
    ro rs co cs instruction following local inner outer pitch_plan stride writes,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup (RegionEnd YieldExit [])=Some pitch_plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) (strided_output_capacity_plan pitch_plan stride)=true ->
  check_output_fold_strided_writes parameters (nested_column_seed ids prefix setup) (rectangular_plan_pitch pitch_plan) body=Some (stride,writes) ->
  0<=ro -> 0<rs -> 0<=co -> 0<cs ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  exists rr cr done,0<=rr /\ 0<=cr /\ 0<=co+cr*cs<rectangular_plan_pitch pitch_plan /\
    body=fold_right RegionDo (RegionDo instruction following) done /\
    parameter_environment parameters values local /\
    affine_environment_models iw (ro+rr*rs) (co+cr*cs) (affine_prefix_facts (nested_column_seed ids prefix setup) done) local /\
    (forall footprint,In footprint writes ->
      0<=affine_value (affine_access_expression footprint) (ro+rr*rs) (co+cr*cs)<scalar_modulus iw Index).
Proof.
  intros iw cfg context parameters schema values entries facts ids prefix initial setup body ro rs co cs instruction following local inner outer
    pitch_plan stride writes Hi Ederive Hplan Hcapacity Hquery Hro Hrs Hco Hcs Howned Hindices.
  destruct (nested_active_owner_coordinates iw context parameters values ids prefix initial setup body ro rs co cs
    (RegionDo instruction following) local inner outer Hro Hrs Hco Hcs Howned)
    as [rr [cr [Hrr [Hcr [Hrowbound [Hcolumnbound [Erow [Ecolumn Hparameters]]]]]]]].
  destruct (nested_active_element_affine_facts iw context ids prefix initial setup body
    (RegionDo instruction following) local inner outer Hindices)
    as [done [row [column [parent [Hbody [Erowindex [Ecolumnindex [Hrow [Hcached Hlocal]]]]]]]]].
  assert (Er:row=ro+rr*rs) by lia;assert (Ec:column=co+cr*cs) by lia;rewrite Er,Ec in Hlocal.
  assert (Eupper:loop_upper inner=rectangular_plan_pitch pitch_plan).
  { destruct Hcached as [ty [raw [Ebinding Ehigh]]].
    rewrite (rectangular_plan_inner_upper_binding _ _ _ _ _ _ _ _ _ Hplan Hrow) in Ebinding.
    inversion Ebinding;subst ty raw;rewrite Ehigh;apply signed_nonnegative_index.
    destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan) as [Hpitch Hrest];lia. }
  rewrite Eupper in Hcolumnbound.
  assert (Hfullcapacity:loop_upper outer*rectangular_plan_pitch (strided_output_capacity_plan pitch_plan stride)<=scalar_modulus iw Index).
  { pose proof (nested_owned_outer_parameters iw context parameters values ids prefix initial setup body ro rs co cs _ Howned) as Hparent.
    change (parameter_environment parameters values (resume_environment (loop_parent outer))) in Hparent.
    pose proof (nested_index_outer_cache iw context ids prefix initial setup body _ Hindices) as Hcache.
    change (nested_cached_row_bound iw ids (resume_environment (loop_parent outer)) (loop_upper outer)) in Hcache.
    eapply rectangular_cached_outer_capacity with (cfg:=cfg) (ctx:=execution_access_context context)
      (base:=listed_memory entries) (facts:=facts) (env:=resume_environment (loop_parent outer));
      [exact Hcapacity| |exact Hcache|].
    - eapply caller_parameter_facts_frame;[exact Hi|exact Ederive|exact Hparent].
    - destruct (checked_output_fold_strided_writes _ _ _ _ _ _ Hquery) as [Hpitch [Hstride Hrest]];cbn;nia. }
  cbn [rectangular_plan_pitch strided_output_capacity_plan] in Hfullcapacity.
  destruct (checked_output_fold_strided_writes _ _ _ _ _ _ Hquery) as [Hpitch [Hstride [Ewrites Hexpressions]]].
  assert (Hrange:forall footprint,In footprint writes ->
    0<=affine_value (affine_access_expression footprint) (ro+rr*rs) (co+cr*cs)<scalar_modulus iw Index).
  { intros footprint Hin;destruct (Hexpressions footprint Hin) as [slot [Hslot Eexpression]].
    rewrite Eexpression,strided_output_affine_value.
    pose proof (strided_output_index_range (rectangular_plan_pitch pitch_plan) stride (loop_upper outer)
      (ro+rr*rs) (co+cr*cs) slot Hpitch Hstride Hrowbound Hcolumnbound Hslot);lia. }
  exists rr,cr,done;split;[exact Hrr|];split;[exact Hcr|];split;[exact Hcolumnbound|];split;[exact Hbody|];split;[exact Hparameters|];split;assumption.
Qed.

Theorem output_fold_strided_active_store_event : forall iw cfg context parameters schema values entries facts ids prefix initial setup body
    ro rs co cs view value indices following local inner outer memory event pitch_plan stride writes,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup (RegionEnd YieldExit [])=Some pitch_plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) (strided_output_capacity_plan pitch_plan stride)=true ->
  check_output_fold_strided_writes parameters (nested_column_seed ids prefix setup) (rectangular_plan_pitch pitch_plan) body=Some (stride,writes) ->
  0<=ro -> 0<rs -> 0<=co -> 0<cs ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] (RegionDo (StoreInstruction view value indices) following) local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] (RegionDo (StoreInstruction view value indices) following) local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  thread_access iw cfg context
    (ThreadRunning YieldExit [] (RegionDo (StoreInstruction view value indices) following) local (ResumeLoop inner (ResumeLoop outer FinishThread))) memory=
    Returned (Some event) ->
  exists rr cr footprint,0<=rr /\ 0<=cr /\ 0<=co+cr*cs<rectangular_plan_pitch pitch_plan /\ In footprint writes /\
    iteration_event_matches values (affine_value (affine_access_expression footprint) (ro+rr*rs) (co+cr*cs))
      (affine_access_slot footprint) event.
Proof.
  intros iw cfg context parameters schema values entries facts ids prefix initial setup body ro rs co cs view value indices following local inner outer
    memory event pitch_plan stride writes Hi Ederive Hplan Hcapacity Hquery Hro Hrs Hco Hcs Howned Hindices Eevent.
  destruct (output_fold_strided_active_affine_context iw cfg context parameters schema values entries facts ids prefix initial setup body
    ro rs co cs (StoreInstruction view value indices) following local inner outer pitch_plan stride writes
    Hi Ederive Hplan Hcapacity Hquery Hro Hrs Hco Hcs Howned Hindices)
    as [rr [cr [done [Hrr [Hcr [Hcolumnbound [Hbody [Hparameters [Hlocal Hrange]]]]]]]]].
  destruct (checked_output_fold_strided_writes _ _ _ _ _ _ Hquery) as [_ [_ [Ewrites _]]].
  destruct (output_fold_store_event_at_prefix done iw cfg parameters schema values entries (ro+rr*rs) (co+cr*cs)
    (nested_column_seed ids prefix setup) body writes view value indices following context YieldExit [] local
    (ResumeLoop inner (ResumeLoop outer FinishThread)) memory event Hi Hbody Ewrites Hparameters Hlocal Hrange Eevent)
    as [footprint [Hin Hmatch]].
  exists rr,cr,footprint;auto.
Qed.

Theorem output_fold_strided_actual_write_event : forall iw cfg context parameters schema values entries facts ids prefix initial setup body
    ro rs co cs control memory event pitch_plan stride writes,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup (RegionEnd YieldExit [])=Some pitch_plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) (strided_output_capacity_plan pitch_plan stride)=true ->
  check_output_fold_strided_writes parameters (nested_column_seed ids prefix setup) (rectangular_plan_pitch pitch_plan) body=Some (stride,writes) ->
  forallb pure_prefix_instruction prefix=true -> forallb readonly_setup_instructionb setup=true ->
  0<=ro -> 0<rs -> 0<=co -> 0<cs ->
  nested_fold_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  nested_fold_indices iw context ids prefix initial setup body control ->
  event_mode event=WriteAccess -> thread_access iw cfg context control memory=Returned (Some event) ->
  exists rr cr footprint,0<=rr /\ 0<=cr /\ 0<=co+cr*cs<rectangular_plan_pitch pitch_plan /\ In footprint writes /\
    iteration_event_matches values (affine_value (affine_access_expression footprint) (ro+rr*rs) (co+cr*cs))
      (affine_access_slot footprint) event.
Proof.
  intros iw cfg context parameters schema values entries facts ids prefix initial setup body ro rs co cs control memory event pitch_plan stride writes
    Hi Ederive Hplan Hcapacity Hquery Hprefix Hsetup Hro Hrs Hco Hcs Howned Hindices Hwrite Eevent.
  destruct Hindices as [control Hindices|];
    [|pose proof (scoped_readonly_fold_access _ _ _ _ _ _ _ _ _ _ _ _ H H1 Eevent);congruence].
  destruct Howned as [control Howned|];
    [|pose proof (scoped_readonly_fold_access _ _ _ _ _ _ _ _ _ _ _ _ H H1 Eevent);congruence].
  pose proof Howned as Hkeep.
  destruct Howned as [done remaining env Ep Eenv|
    remaining parent local rr high [done Esetup] Hrr Hrbound Hp Hm Hrow|
    parent row_parent suffix local rr high cr column_high Hrr Hcr Hrbound Hcbound Hp Hm Hsuffix Hrow Hlocal|
    parent local rr high Hrr Hrbound Hp Hm Hrow|env|].
  - destruct remaining as [|instruction rest].
    + unfold nested_top_region,iteration_loop_region in Eevent;cbn [fold_right thread_access] in Eevent;discriminate.
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hr];cbn in Hr;apply Bool.andb_true_iff in Hr;exact (proj1 Hr). }
      unfold nested_top_region in Eevent;cbn [fold_right thread_access] in Eevent.
      destruct instruction;cbn in Hpure,Eevent;try discriminate.
  - destruct remaining as [|instruction rest].
    + unfold nested_row_region,nested_inner_region in Eevent;cbn [fold_right thread_access] in Eevent;discriminate.
    + assert (Hread:readonly_instructionb instruction=true).
      { rewrite Esetup,forallb_app in Hsetup;apply Bool.andb_true_iff in Hsetup as [_ Hr];cbn in Hr;
        apply Bool.andb_true_iff in Hr as [Hhead Htail];destruct instruction;cbn in Hhead|-*;try discriminate;reflexivity. }
      cbn [nested_row_region fold_right] in Eevent.
      pose proof (readonly_instruction_access_mode _ _ _ _ _ _ _ _ _ _ _ Hread Eevent);congruence.
  - destruct suffix as [kind names|instruction following];[cbn [thread_access] in Eevent;discriminate|].
    destruct instruction;cbn [thread_access] in Eevent;try discriminate.
    + assert (Hread:readonly_instructionb (LoadInstruction result view indices)=true) by reflexivity.
      pose proof (readonly_instruction_access_mode iw cfg context YieldExit [] (LoadInstruction result view indices) following local FinishThread memory event Hread Eevent);congruence.
    + eapply output_fold_strided_active_store_event;eassumption.
  - cbn [thread_access] in Eevent;discriminate.
  - cbn [thread_access] in Eevent;discriminate.
  - cbn [thread_access] in Eevent;discriminate.
Qed.
