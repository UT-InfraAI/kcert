(** * The exchanges a thread has not passed yet
    Ordinary steps keep the list; passing an exchange drops its head. So a run
    of one thread is at each exchange at most once. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR RuntimeTypes RuntimeBinding Structured
  RuntimeStructured WarpProgram.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import phases.PhaseRun warpexchange.WarpFill.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.

Section Pending.
Variable exchanges:list wp_exchange.
Local Notation at_:=(wf_at exchanges).
Fixpoint wf_region_pending region := match region with
  | RegionDo (ScalarInstruction result _ _) next=>match wf_find exchanges result with
    | Some exchange=>exchange::wf_region_pending next | None=>wf_region_pending next end
  | RegionDo _ next=>wf_region_pending next | RegionEnd _ _=>[] end.
Definition wf_top_pending expected (types:list runtime_type) region := match expected,types with
  | ReturnExit,[]=>wf_region_pending region | _,_=>[] end.
Definition wf_parent_pending parent := wf_top_pending (resume_exit parent) (resume_types parent) (resume_region parent).
Fixpoint wf_continuation_pending k := match k with
  | FinishThread=>[]
  | ResumeBranch parent rest=>match rest with FinishThread=>wf_parent_pending parent | _=>wf_continuation_pending rest end
  | ResumeLoop loop rest=>match rest with FinishThread=>wf_parent_pending (loop_parent loop) | _=>wf_continuation_pending rest end end.
Definition wf_pending control := match control with
  | ThreadRunning expected types region env k=>match k with
    | FinishThread=>wf_top_pending expected types region | _=>wf_continuation_pending k end
  | ThreadFinished=>[] end.

Lemma wf_resume_parent_pending : forall parent k values next, resume_parent parent k values=Returned next ->
  wf_pending next=wf_continuation_pending (ResumeBranch parent k).
Proof.
  intros parent k values next Run;unfold resume_parent in Run;destruct (bind_runtime_values _ _ _);try discriminate.
  injection Run as <-;destruct k;reflexivity.
Qed.
Lemma wf_enter_loop_pending : forall iw parent induction arguments types body iv upper step values k next,
  enter_loop iw parent induction arguments types body iv upper step values k=Returned next ->
  wf_pending next=wf_continuation_pending (ResumeBranch parent k).
Proof.
  intros iw parent induction arguments types body iv upper step values k next Run;unfold enter_loop in Run.
  destruct (runtime_arguments_check _ _ _);[|discriminate].
  destruct (Z.ltb iv upper);[|eapply wf_resume_parent_pending;exact Run].
  destruct (signed_index_rangeb _ _);[|discriminate];destruct (bind_runtime_values _ _ _);try discriminate.
  injection Run as <-;destruct k;reflexivity.
Qed.

Theorem wf_pending_step : forall iw cfg context control memory next final, at_ control=None ->
  step_thread iw cfg context control memory=Returned (next,final) -> wf_pending next=wf_pending control.
Proof.
  intros iw cfg context [expected types region env k|] memory next final At Step;unfold step_thread in Step;
    destruct (check_execution_context _ _) as [[]|r| |r|r];try discriminate;cbn [bind_execution] in Step.
  destruct region as [kind ids|instruction following].
  - destruct (exit_eqb kind expected);[|discriminate];destruct (lookup_bindings _ _) as [values|r| |r|r];try discriminate.
    cbn [bind_execution] in Step;destruct (runtime_arguments_check _ _ _);[|discriminate].
    destruct (resume_continuation iw k values) as [after|r| |r|r] eqn:Resume;try discriminate;injection Step as <- _.
    destruct k as [|parent k|loop k];cbn [resume_continuation] in Resume.
    + destruct values;[injection Resume as <-|discriminate];destruct expected,types;reflexivity.
    + exact (wf_resume_parent_pending _ _ _ _ Resume).
    + exact (wf_enter_loop_pending _ _ _ _ _ _ _ _ _ _ _ _ Resume).
  - assert (Keep:forall local,wf_pending (ThreadRunning expected types following local k)=
      wf_pending (ThreadRunning expected types (RegionDo instruction following) env k)).
    { intros local;destruct k;try reflexivity;destruct expected,types;try reflexivity.
      cbn [wf_pending wf_top_pending wf_region_pending];destruct instruction;try reflexivity.
      cbn [wf_at] in At;destruct (wf_find exchanges result);[discriminate|reflexivity]. }
    assert (Branch:forall results,wf_continuation_pending (ResumeBranch {|resume_exit:=expected;resume_types:=types;resume_results:=results;
        resume_region:=following;resume_environment:=env|} k)=wf_pending (ThreadRunning expected types following env k))
      by (intros;destruct k;reflexivity).
    destruct instruction;
      try (destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local m]|r| |r|r];try discriminate;injection Step as <- _;apply Keep).
    + destruct (lookup_scalar _ _) as [value|r| |r|r];try discriminate;cbn [bind_execution] in Step;unfold begin_branch in Step.
      destruct (scalar_arguments_check _ _ _);[|discriminate];destruct value;[|discriminate];injection Step as <- _.
      cbn [wf_pending];rewrite Branch;apply Keep.
    + destruct (lookup_scalar env lower) as [lo|r| |r|r];try discriminate;cbn [bind_execution] in Step.
      destruct (lookup_scalar env upper) as [hi|r| |r|r];try discriminate;cbn [bind_execution] in Step.
      destruct (lookup_scalar env step) as [delta|r| |r|r];try discriminate;cbn [bind_execution] in Step.
      destruct (lookup_bindings _ _) as [values|r| |r|r];try discriminate;cbn [bind_execution] in Step;unfold begin_loop in Step.
      destruct (_&&_);[|discriminate];destruct (_&&_);[|discriminate].
      destruct lo;[|discriminate];destruct hi;[|discriminate];destruct delta;[|discriminate].
      cbv zeta in Step;destruct (Z.ltb 0 _);[|discriminate].
      destruct (enter_loop _ _ _ _ _ _ _ _ _ _ _) as [after|r| |r|r] eqn:Enter;try discriminate;injection Step as <- _.
      rewrite (wf_enter_loop_pending _ _ _ _ _ _ _ _ _ _ _ _ Enter),Branch;apply Keep.
Qed.

Lemma wf_at_shape : forall control exchange env next, at_ control=Some (exchange,env,next) -> exists result operation operands,
  control=ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction result operation operands) next) env FinishThread /\
  wf_find exchanges result=Some exchange /\ wpx_result exchange=result /\ In exchange exchanges.
Proof.
  intros [expected types region env k|] exchange local next At;[|discriminate].
  destruct expected,types,region as [|instruction following];try discriminate.
  destruct instruction;try discriminate;destruct k;try discriminate;cbn [wf_at] in At.
  destruct (wf_find exchanges result) as [found|] eqn:Find;[|discriminate];injection At as <- <- <-.
  exists result,operation,operands;pose proof Find as Origin;unfold wf_find in Origin;apply find_some in Origin as [Member Same].
  apply Nat.eqb_eq in Same;auto.
Qed.
Lemma wf_pending_at : forall control exchange env next, at_ control=Some (exchange,env,next) ->
  wf_pending control=exchange::wf_region_pending next.
Proof.
  intros control exchange env next At;destruct (wf_at_shape _ _ _ _ At) as [result [operation [operands [-> [Find _]]]]].
  cbn [wf_pending wf_top_pending wf_region_pending];rewrite Find;reflexivity.
Qed.
Lemma wf_pending_pass : forall iw cfg context control memory exchange env next after final,
  at_ control=Some (exchange,env,next) -> step_thread iw cfg context control memory=Returned (after,final) ->
  wf_pending control=exchange::wf_pending after.
Proof.
  intros iw cfg context control memory exchange env next after final At Step;rewrite (wf_pending_at _ _ _ _ At).
  destruct (wf_at_shape _ _ _ _ At) as [result [operation [operands [-> _]]]];unfold step_thread in Step.
  destruct (check_execution_context _ _);try discriminate;cbn [bind_execution] in Step.
  destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local m]|r| |r|r];try discriminate;injection Step as <- _;reflexivity.
Qed.
Theorem wf_pending_run : forall iw cfg context control memory steps final final_memory,
  phase_run iw cfg context control memory steps final final_memory -> exists passed,wf_pending control=passed++wf_pending final.
Proof.
  intros iw cfg context control memory steps final final_memory Run;induction Run;[exists [];reflexivity|].
  destruct IHRun as [passed IH];destruct (at_ control) as [[[exchange env] following]|] eqn:At.
  - exists (exchange::passed);rewrite (wf_pending_pass _ _ _ _ _ _ _ _ _ _ At H),IH;reflexivity.
  - exists passed;rewrite <-(wf_pending_step _ _ _ _ _ _ _ At H);exact IH.
Qed.
Theorem wf_at_once : forall iw cfg context control memory steps final final_memory exchange env next env' next',
  NoDup (wf_pending control) -> phase_run iw cfg context control memory steps final final_memory ->
  at_ control=Some (exchange,env,next) -> at_ final=Some (exchange,env',next') -> steps=[].
Proof.
  intros iw cfg context control memory steps final final_memory exchange env next env' next' Distinct Run At Final.
  destruct Run as [|control memory middle middle_memory observation rest final final_memory Step _ Rest];[reflexivity|exfalso].
  rewrite (wf_pending_pass _ _ _ _ _ _ _ _ _ _ At Step) in Distinct;apply NoDup_cons_iff in Distinct as [Fresh _];apply Fresh.
  destruct (wf_pending_run _ _ _ _ _ _ _ _ Rest) as [passed Split];rewrite Split,(wf_pending_at _ _ _ _ Final).
  apply in_or_app;right;left;reflexivity.
Qed.
(** Two prefixes of one run that are at the same exchange are equal. *)
Theorem wf_prefix_unique : forall iw cfg context control memory first second rest rest' a am b bm exchange env next env' next',
  NoDup (wf_pending control) -> first++rest=second++rest' ->
  phase_run iw cfg context control memory first a am -> phase_run iw cfg context control memory second b bm ->
  at_ a=Some (exchange,env,next) -> at_ b=Some (exchange,env',next') -> a=b.
Proof.
  assert (Ordered:forall iw cfg context control memory first more a am b bm exchange env next env' next',
    NoDup (wf_pending control) -> phase_run iw cfg context control memory first a am ->
    phase_run iw cfg context control memory (first++more) b bm ->
    at_ a=Some (exchange,env,next) -> at_ b=Some (exchange,env',next') -> a=b).
  { intros iw cfg context control memory first more a am b bm exchange env next env' next' Distinct First Second A B.
    apply phase_run_app in Second as [middle [middle_memory [Same More]]].
    destruct (phase_run_deterministic _ _ _ _ _ _ _ _ _ _ First Same) as [<- <-].
    destruct (wf_pending_run _ _ _ _ _ _ _ _ First) as [passed Split];rewrite Split in Distinct.
    apply NoDup_app_remove_l in Distinct;pose proof (wf_at_once _ _ _ _ _ _ _ _ _ _ _ _ _ Distinct More A B) as ->.
    symmetry;exact (proj1 (phase_run_nil_inv _ _ _ _ _ _ _ More)). }
  intros iw cfg context control memory first second rest rest' a am b bm exchange env next env' next' Distinct Split First Second A B.
  destruct (Nat.le_ge_cases (List.length first) (List.length second)) as [Less|Less].
  - assert (Prefix:second=first++skipn (List.length first) second).
    { rewrite <-(firstn_skipn (List.length first) second) at 1;f_equal.
      apply (f_equal (firstn (List.length first))) in Split;rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r in Split.
      rewrite firstn_app in Split;replace (List.length first-List.length second) with 0 in Split by lia.
      rewrite firstn_O,app_nil_r in Split;symmetry;exact Split. }
    rewrite Prefix in Second;eapply Ordered;eassumption.
  - assert (Prefix:first=second++skipn (List.length second) first).
    { rewrite <-(firstn_skipn (List.length second) first) at 1;f_equal.
      apply (f_equal (firstn (List.length second))) in Split;rewrite (firstn_app _ second),firstn_all,Nat.sub_diag,firstn_O,app_nil_r in Split.
      rewrite firstn_app in Split;replace (List.length second-List.length first) with 0 in Split by lia.
      rewrite firstn_O,app_nil_r in Split;exact Split. }
    rewrite Prefix in First;symmetry;eapply Ordered;eassumption.
Qed.

(** Filling keeps the exchanges of a control. *)
Section Filled.
Variable answer:wp_exchange->Z.
Lemma wf_region_pending_fill : forall region, wf_region_pending (wf_region exchanges answer region)=wf_region_pending region.
Proof.
  fix IH 1;intros [kind ids|instruction next];[reflexivity|].
  destruct instruction;cbn [wf_region wf_instruction wf_region_pending];try apply IH.
  destruct (wf_find exchanges result) eqn:Find;cbn [wf_region_pending];rewrite Find;[f_equal|];apply IH.
Qed.
Lemma wf_top_pending_fill : forall expected types region,
  wf_top_pending expected types (wf_top exchanges answer expected types region)=wf_top_pending expected types region.
Proof. intros [] [] region;try reflexivity;apply wf_region_pending_fill. Qed.
Lemma wf_continuation_pending_fill : forall k, wf_continuation_pending (wf_continuation exchanges answer k)=wf_continuation_pending k.
Proof.
  induction k as [|parent k IH|loop k IH];[reflexivity| |].
  - rewrite wf_continuation_branch;destruct k;[apply wf_top_pending_fill| |];
      (rewrite wf_continuation_branch in * || rewrite wf_continuation_loop in *);exact IH.
  - rewrite wf_continuation_loop;destruct k;[apply wf_top_pending_fill| |];
      (rewrite wf_continuation_branch in * || rewrite wf_continuation_loop in *);exact IH.
Qed.
Theorem wf_pending_fill : forall control, wf_pending (wf_control exchanges answer control)=wf_pending control.
Proof.
  intros [expected types region env k|];[|reflexivity];rewrite wf_control_running.
  pose proof (wf_continuation_pending_fill k) as K;destruct k;[apply wf_top_pending_fill| |];
    (rewrite wf_continuation_branch in * || rewrite wf_continuation_loop in *);exact K.
Qed.
Theorem wf_at_fill : forall control, wf_at exchanges (wf_control exchanges answer control)=
  option_map (fun '(exchange,env,next)=>(exchange,env,wf_region exchanges answer next)) (wf_at exchanges control).
Proof.
  intros [expected types region env k|];[|reflexivity];rewrite wf_control_running.
  destruct k;[|destruct expected,types,region as [|[]];try reflexivity;rewrite wf_continuation_branch;reflexivity
    |destruct expected,types,region as [|[]];try reflexivity;rewrite wf_continuation_loop;reflexivity].
  destruct expected,types;try (destruct region as [|[]];reflexivity).
  destruct region as [|instruction next];[reflexivity|];destruct instruction;try reflexivity.
  cbn [wf_top wf_region wf_instruction wf_at];destruct (wf_find exchanges result) eqn:Find;cbn [wf_at wf_continuation];rewrite Find;reflexivity.
Qed.
(** A filled exchange is one ordinary step that binds the answer. *)
Theorem wf_step_exchange : forall iw cfg context control exchange env next memory, 
  (0<=answer exchange<4294967296)%Z -> check_execution_context iw context=Returned tt ->
  wf_at exchanges control=Some (exchange,env,next) ->
  step_thread iw cfg context (wf_control exchanges answer control) memory=
  bind_execution (bind_fresh env (wpx_result exchange) (ScalarBinding (Bits (Integer W32) (answer exchange)))) (fun local=>
    Returned (wf_control exchanges answer (ThreadRunning ReturnExit [] next local FinishThread),memory)).
Proof.
  intros iw cfg context control exchange env next memory Range Checked At.
  destruct (wf_at_shape _ _ _ _ At) as [result [operation [operands [-> [Find [Result _]]]]]];subst result.
  cbn [wf_control wf_top wf_region wf_instruction];rewrite Find;unfold step_thread;rewrite Checked;cbn [bind_execution].
  unfold eval_instruction_in_context;rewrite Checked;cbn [bind_execution lookup_scalars].
  replace (eval_scalar iw (wf_constant (answer exchange)) []) with (Returned (Bits (Integer W32) (answer exchange))).
  - cbn [bind_execution];destruct (bind_fresh _ _ _);reflexivity.
  - unfold eval_scalar,validate_scalar_operation,literal_check,wf_constant;cbn [scalar_instruction scalar_operands scalar_result scalar_properties].
    replace (value_wfb iw (Bits (Integer W32) (answer exchange))) with true.
    + destruct iw;cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by (cbn;lia);reflexivity.
    + symmetry;destruct iw;unfold value_wfb;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt|apply Z.leb_le|apply Z.ltb_lt];cbn;lia.
Qed.
End Filled.
End Pending.
