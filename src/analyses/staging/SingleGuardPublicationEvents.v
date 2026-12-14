(** Real singleton guard events have the exact private member coordinates;
    oversized inactive starts and later guard rounds cannot publish. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace AccessEvents FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import affine.AffineAccessFootprints execution.IterationFootprints admission.ArgumentAdmission execution.ParameterFactFrame memory.RankOneAccess
 mapping.NestedOwnership mapping.NestedIndexOwnership mapping.NestedAccessEvents mapping.RectangularAccessPlan
 mapping.RectangularIndependence staging.DenseMemberBounds.
Import ListNotations.
Open Scope Z_scope.

Lemma private_axis_upper_from_known_facts : forall iw cfg ctx base facts environment upper count stride maximum,
 private_axis_capacity_check iw facts upper count stride maximum=true->
 admission_known_facts_models iw cfg ctx base facts environment->
 exists actual,environment upper=Some(ScalarBinding(Bits Index actual))/\0<=actual<=maximum/\actual<scalar_half iw Index.
Proof.
 intros iw cfg ctx base facts environment upper count stride maximum Checked Models.
 unfold private_axis_capacity_check in Checked.
 destruct(admission_lookup facts upper)as[[ty|lower high|width extent readable writable|format|format extent readable writable|width literal|width lower high]|]
  eqn:Upper;try discriminate.
 repeat rewrite Bool.andb_true_iff in Checked;repeat rewrite Z.leb_le in Checked;repeat rewrite Z.ltb_lt in Checked.
 destruct(Models upper(AdmissionIndex lower high)Upper)as[binding[Lookup[actual[Value[Valid Range]]]]];subst binding.
 exists actual;split;[exact Lookup|];split;[lia|lia].
Qed.

Theorem singleton_guard_element_event : forall iw cfg context parameters schema values entries facts ids prefix initial setup body
 ro co maximum_rows maximum_columns count owner_stride instruction following local inner outer memory event plan,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 derive_parameter_facts iw cfg schema 0 parameters=Some facts->
 private_axis_capacity_check iw facts(nested_row_upper ids)count owner_stride maximum_rows=true->
 check_rectangular_access_plan iw parameters ids prefix setup body=Some plan->
 0<=ro->0<=co->0<=maximum_rows->0<=maximum_columns->
 rectangular_plan_pitch plan<=maximum_columns->
 nested_control_owned iw context parameters values ids prefix initial setup body ro(maximum_rows+1)co(maximum_columns+1)
  (ThreadRunning YieldExit[](RegionDo instruction following)local(ResumeLoop inner(ResumeLoop outer FinishThread)))->
 nested_index_owned iw context ids prefix initial setup body
  (ThreadRunning YieldExit[](RegionDo instruction following)local(ResumeLoop inner(ResumeLoop outer FinishThread)))->
 nested_access_capacity iw plan(ThreadRunning YieldExit[](RegionDo instruction following)local(ResumeLoop inner(ResumeLoop outer FinishThread)))->
 thread_access iw cfg context(ThreadRunning YieldExit[](RegionDo instruction following)local(ResumeLoop inner(ResumeLoop outer FinishThread)))memory=Returned(Some event)->
 exists footprint,In footprint(rectangular_plan_element_accesses plan)/\
 0<=ro<=maximum_rows/\0<=co<rectangular_plan_pitch plan/\
 iteration_event_matches values(ro*rectangular_plan_pitch plan+co)(affine_access_slot footprint)event.
Proof.
 intros iw cfg context parameters schema values entries facts ids prefix initial setup body ro co maximum_rows maximum_columns count owner_stride
 instruction following local inner outer memory event plan Caller Facts UpperCheck Plan Row Column Rows Columns Pitch Owned Indices Capacity Access.
 pose proof(nested_owned_outer_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owned)as Parameters.
 pose proof(nested_index_outer_cache _ _ _ _ _ _ _ _ Indices)as Cache.
 cbn[nested_outer_parameter_frame nested_outer_cache]in Parameters,Cache.
 destruct Cache as[ty[raw[Upper Cached]]].
 destruct(private_axis_upper_from_known_facts iw cfg(execution_access_context context)(listed_memory entries)facts
  (resume_environment(loop_parent outer))(nested_row_upper ids)count owner_stride maximum_rows UpperCheck
  ltac:(eapply caller_parameter_facts_frame;[exact Caller|exact Facts|exact Parameters]))as[high[High[Bound HighRange]]].
 rewrite High in Upper;injection Upper as <- <-.
 rewrite signed_nonnegative_index in Cached by lia.
 destruct(rectangular_active_element_event iw cfg context parameters schema values entries ids prefix initial setup body
  ro(maximum_rows+1)co(maximum_columns+1)instruction following local inner outer memory event plan
  Caller Plan Row ltac:(lia)Column ltac:(lia)Owned Indices Capacity Access)
  as[rr[cr[footprint[Round[ColumnRound[RowBound[ColumnBound[Member Match]]]]]]]].
 assert(RowZero:rr=0)by(rewrite Cached in RowBound;nia).
 assert(ColumnZero:cr=0)by nia.
 subst rr cr;replace(ro+0*(maximum_rows+1))with ro in Match,RowBound by ring.
 replace(co+0*(maximum_columns+1))with co in Match,ColumnBound by ring.
 exists footprint;split;[exact Member|];split;[rewrite Cached in RowBound;lia|];split;assumption.
Qed.

Theorem singleton_guard_actual_event : forall iw cfg context parameters schema values entries facts ids prefix initial setup body
 ro co maximum_rows maximum_columns count owner_stride control memory event plan,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 derive_parameter_facts iw cfg schema 0 parameters=Some facts->
 private_axis_capacity_check iw facts(nested_row_upper ids)count owner_stride maximum_rows=true->
 check_rectangular_access_plan iw parameters ids prefix setup body=Some plan->
 forallb prefix.PurePrefix.pure_prefix_instruction prefix=true->forallb prefix.PurePrefix.pure_prefix_instruction setup=true->
 0<=ro->0<=co->0<=maximum_rows->0<=maximum_columns->rectangular_plan_pitch plan<=maximum_columns->
 nested_control_owned iw context parameters values ids prefix initial setup body ro(maximum_rows+1)co(maximum_columns+1)control->
 nested_index_owned iw context ids prefix initial setup body control->nested_access_capacity iw plan control->
 thread_access iw cfg context control memory=Returned(Some event)->
 exists footprint,In footprint(rectangular_plan_element_accesses plan)/\
 0<=ro<=maximum_rows/\0<=co<rectangular_plan_pitch plan/\
 iteration_event_matches values(ro*rectangular_plan_pitch plan+co)(affine_access_slot footprint)event.
Proof.
 intros iw cfg context parameters schema values entries facts ids prefix initial setup body ro co maximum_rows maximum_columns count owner_stride
 control memory event plan Caller Facts Upper Plan PrefixPure SetupPure Row Column Rows Columns Pitch Owned Indices Capacity Access.
 pose proof Owned as Keep.
 destruct Owned as[done remaining local Prefix Execute|remaining parent local rr high[done Suffix]Round Bound Parameters Mapping RowEnv|
 parent row_parent suffix local rr high cr column_high Round ColumnRound RowBound ColumnBound Parameters Mapping Suffix RowEnv Element|
 parent local rr high Round Bound Parameters Mapping RowEnv|local|].
 - destruct remaining as[|instruction remaining].
   + unfold nested_top_region,execution.IterationControl.iteration_loop_region in Access;discriminate.
   + assert(Pure:prefix.PurePrefix.pure_prefix_instruction instruction=true).
     { rewrite Prefix,forallb_app in PrefixPure;apply Bool.andb_true_iff in PrefixPure as[_ Tail].
       cbn[forallb]in Tail;apply Bool.andb_true_iff in Tail;exact(proj1 Tail). }
     unfold nested_top_region in Access;cbn[fold_right]in Access.
     destruct instruction;cbn[prefix.PurePrefix.pure_prefix_instruction thread_access]in Pure,Access;try discriminate.
 - destruct remaining as[|instruction remaining].
   + unfold nested_row_region,nested_inner_region in Access;discriminate.
   + assert(Pure:prefix.PurePrefix.pure_prefix_instruction instruction=true).
     { rewrite Suffix,forallb_app in SetupPure;apply Bool.andb_true_iff in SetupPure as[_ Tail].
       cbn[forallb]in Tail;apply Bool.andb_true_iff in Tail;exact(proj1 Tail). }
     unfold nested_row_region in Access;cbn[fold_right]in Access.
     destruct instruction;cbn[prefix.PurePrefix.pure_prefix_instruction thread_access]in Pure,Access;try discriminate.
 - destruct suffix as[kind operands|instruction following];[discriminate|].
   eapply singleton_guard_element_event with(maximum_rows:=maximum_rows)(maximum_columns:=maximum_columns)(count:=count)(owner_stride:=owner_stride)(facts:=facts)(schema:=schema)(entries:=entries);eassumption.
 - discriminate.
 - discriminate.
 - discriminate.
Qed.
