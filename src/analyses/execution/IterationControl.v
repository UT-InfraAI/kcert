(** * Actual iteration ownership in a pure-prefix elementwise loop.
    The invariant follows successful machine steps and saved continuations.
    Admission supplies progress separately. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace KernelArguments.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationFootprints prefix.PurePrefix.
Import ListNotations.
Open Scope Z_scope.

Definition parameter_environment (parameters:list (nat*runtime_type)) values (env:runtime_environment) :=
  forall position id ty,nth_error parameters position=Some (id,ty) ->
    exists value,nth_error values position=Some value /\ env id=Some value.
Lemma parameter_environment_preserved : forall parameters values before after,
  existing_bindings_preserved before after -> parameter_environment parameters values before ->
  parameter_environment parameters values after.
Proof. intros parameters values before after Hframe Henv position id ty E.
  destruct (Henv _ _ _ E) as [value [Hv He]];exists value;auto. Qed.

Inductive iteration_suffix : structured_region -> structured_region -> Prop :=
  | IterationSuffixSelf : forall body,iteration_suffix body body
  | IterationSuffixNext : forall head rest suffix,iteration_suffix suffix rest ->
      iteration_suffix suffix (RegionDo head rest).
Lemma iteration_suffix_next : forall instruction following body,
  iteration_suffix (RegionDo instruction following) body -> iteration_suffix following body.
Proof. intros instruction following body H;remember (RegionDo instruction following) as suffix eqn:E in H.
  induction H;[subst body;constructor 2;constructor|constructor 2;apply IHiteration_suffix;exact E]. Qed.
Lemma iteration_suffix_member : forall instruction following body,
  iteration_suffix (RegionDo instruction following) body -> iteration_instruction_in instruction body.
Proof. intros instruction following body H;remember (RegionDo instruction following) as suffix eqn:E in H.
  induction H;[subst body;left;reflexivity|right;apply IHiteration_suffix;exact E]. Qed.
Lemma iteration_suffix_end : forall parameters induction body footprints kind ids,
  region_iteration_footprints parameters induction body=Some footprints ->
  iteration_suffix (RegionEnd kind ids) body -> kind=YieldExit /\ ids=[].
Proof.
  intros parameters induction body footprints kind ids E H;remember (RegionEnd kind ids) as suffix eqn:Ekind in H.
  revert footprints E;induction H;intros footprints E.
  - subst body;destruct kind;destruct ids;cbn in E;try discriminate;auto.
  - cbn in E;destruct (instruction_iteration_footprints _ _ _) as [local|];[|discriminate].
    destruct (region_iteration_footprints _ _ _) as [tail|] eqn:Et;[|discriminate].
    eapply IHiteration_suffix;[exact Ekind|reflexivity].
Qed.
Definition iteration_loop_region lower upper step induction body :=
  RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd ReturnExit []).
Definition iteration_prefix_region prefix lower upper step induction body :=
  fold_right RegionDo (iteration_loop_region lower upper step induction body) prefix.
Definition iteration_parent env := {|resume_exit:=ReturnExit;resume_types:=[];resume_results:=[];
  resume_region:=RegionEnd ReturnExit [];resume_environment:=env|}.
Definition iteration_resume env induction body index upper stride :=
  {|loop_parent:=iteration_parent env;loop_induction:=induction;loop_arguments:=[];loop_types:=[];
    loop_region:=body;loop_next_index:=index+stride;loop_upper:=upper;loop_step:=stride|}.

Inductive iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride : thread_control->Prop :=
  | IterationOwnedPrefix : forall done remaining env,
      prefix=done++remaining -> eval_pure_prefix iw context done initial=Returned env ->
      iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride
        (ThreadRunning ReturnExit [] (iteration_prefix_region remaining lower upper step induction body) env FinishThread)
  | IterationOwnedBody : forall parent suffix local round bound,
      0<=round -> parameter_environment parameters values parent -> iteration_suffix suffix body ->
      iteration_environment parameters values induction (owner+round*stride) local ->
      iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride
        (ThreadRunning YieldExit [] suffix local
          (ResumeLoop (iteration_resume parent induction body (owner+round*stride) bound stride) FinishThread))
  | IterationOwnedReturn : forall env,
      iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride
        (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) env FinishThread)
  | IterationOwnedFinished :
      iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride ThreadFinished.

Lemma iteration_enter_owned : forall iw context parameters values prefix initial lower upper step induction body owner stride
    parent round bound active,
  0<=owner -> 0<stride -> 0<=round -> parameter_environment parameters values parent ->
  enter_loop iw (iteration_parent parent) induction [] [] body (owner+round*stride) bound stride [] FinishThread=Returned active ->
  iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride active.
Proof.
  intros iw context parameters values prefix initial lower upper step induction body owner stride parent round bound active
    Ho Hs Hr Hp E;unfold enter_loop in E;cbn [runtime_arguments_check] in E.
  destruct (owner+round*stride <? bound) eqn:Eactive.
  - destruct (signed_index_rangeb iw (owner+round*stride+stride)) eqn:Eupdate;[|discriminate].
    apply signed_index_rangeb_spec in Eupdate;unfold signed_index_range in Eupdate.
    assert (Hvalid:value_well_formed iw (Bits Index (owner+round*stride))).
    { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
    cbn [iteration_parent resume_environment bind_runtime_values] in E.
    unfold make_bits in E;rewrite (normalize_bits_small _ _ _ Hvalid) in E.
    destruct (bind_fresh parent induction (ScalarBinding (Bits Index (owner+round*stride))))
      as [local|r| |r|r] eqn:Ebind;cbn [bind_execution bind_runtime_values] in E;try discriminate.
    inversion E;subst active;eapply IterationOwnedBody;[exact Hr|exact Hp|constructor|].
    split;[eapply parameter_environment_preserved;[eapply bind_fresh_preserves_existing;exact Ebind|exact Hp]|].
    eapply bind_fresh_lookup;exact Ebind.
  - unfold resume_parent in E;cbn [iteration_parent bind_runtime_values resume_environment resume_results
      resume_exit resume_types resume_region bind_execution] in E.
    inversion E;subst;constructor.
Qed.

Theorem iteration_control_step_preserves : forall iw cfg context parameters values prefix initial lower upper step induction body
    owner stride footprints control memory active final,
  check_execution_context iw context=Returned tt ->
  forallb pure_prefix_instruction prefix=true -> region_iteration_footprints parameters induction body=Some footprints ->
  parameter_environment parameters values initial -> 0<=owner<stride -> 0<stride<scalar_half iw Index ->
  (forall env,eval_pure_prefix iw context prefix initial=Returned env ->
    env lower=Some (ScalarBinding (Bits Index owner)) /\ env step=Some (ScalarBinding (Bits Index stride))) ->
  iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride active.
Proof.
  intros iw cfg context parameters values prefix initial lower upper step induction body owner stride footprints control memory active final
    Hcontext Hprefix Hbody Hinitial Howner Hstride Hmapping Howned E.
  destruct Howned as [done remaining env Ep Eenv|parent suffix local round bound Hround Hparent Hsuffix Hlocal|env|].
  - destruct remaining as [|instruction rest].
    + unfold iteration_prefix_region,iteration_loop_region in E;cbn [fold_right] in E.
      assert (Efull:eval_pure_prefix iw context prefix initial=Returned env).
      { rewrite Ep,app_nil_r;exact Eenv. }
      destruct (Hmapping env Efull) as [Elower Estep].
      unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution iteration_prefix_region iteration_loop_region fold_right] in E.
      assert (Elo:lookup_scalar env lower=Returned (Bits Index owner)) by (unfold lookup_scalar;rewrite Elower;reflexivity).
      rewrite Elo in E;cbn [bind_execution] in E.
      destruct (lookup_scalar env upper) as [high|r| |r|r] eqn:Eupper;cbn [bind_execution] in E;try discriminate.
      assert (Estride:lookup_scalar env step=Returned (Bits Index stride)) by (unfold lookup_scalar;rewrite Estep;reflexivity).
      rewrite Estride in E;cbn [lookup_bindings bind_execution] in E.
      unfold begin_loop in E;cbn [length resume_results Nat.eqb andb runtime_arguments_check] in E.
      destruct (scalar_arguments_check iw [Index;Index;Index] [Bits Index owner;high;Bits Index stride]) eqn:Earguments;
        cbn [andb bind_execution] in E;[|discriminate].
      destruct high as [ty bits|ty];cbn [bind_execution] in E;[|discriminate].
      rewrite (signed_nonnegative_index iw owner ltac:(lia)),(signed_nonnegative_index iw stride ltac:(lia)) in E.
      rewrite (proj2 (Z.ltb_lt _ _) (proj1 Hstride)) in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      replace owner with (owner+0*stride) in Eenter by ring.
      eapply (iteration_enter_owned iw context parameters values prefix initial lower upper step induction body owner stride env 0 (signed_bits iw Index bits));[lia|lia|lia| |exact Eenter].
      eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Efull|exact Hinitial].
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep in Hprefix;rewrite forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hremaining];cbn in Hremaining.
        apply Bool.andb_true_iff in Hremaining;exact (proj1 Hremaining). }
      assert (Hprimitive:primitive_instruction instruction=true) by (destruct instruction;cbn in Hpure;try discriminate;reflexivity).
      unfold iteration_prefix_region in E;cbn [fold_right] in E.
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),
        (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hpure) in E.
      destruct (eval_pure_instruction iw context instruction env) as [local|r| |r|r] eqn:Einstruction;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply (IterationOwnedPrefix _ _ _ _ _ _ _ _ _ _ _ _ _ (done++[instruction]) rest local).
      * rewrite Ep,<-app_assoc;reflexivity.
      * rewrite pure_prefix_append,Eenv;cbn [bind_execution eval_pure_prefix];rewrite Einstruction;reflexivity.
  - destruct suffix as [kind ids|instruction following].
    + destruct (iteration_suffix_end _ _ _ _ _ _ Hbody Hsuffix) as [-> ->].
      unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
        resume_continuation iteration_resume loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
        loop_upper loop_step bind_execution] in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      replace (owner+round*stride+stride) with (owner+(round+1)*stride) in Eenter by ring.
      eapply (iteration_enter_owned iw context parameters values prefix initial lower upper step induction body owner stride parent (round+1) bound);[lia|lia|lia|exact Hparent|exact Eenter].
    + pose proof (iteration_suffix_member _ _ _ Hsuffix) as Hmember.
      destruct (region_iteration_footprints_member _ _ _ _ _ Hbody Hmember) as [localfoot [Einstruction Hin]].
      assert (Hprimitive:primitive_instruction instruction=true).
      { destruct instruction;cbn in Einstruction;try discriminate;reflexivity. }
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
        as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply IterationOwnedBody;[exact Hround|exact Hparent|eapply iteration_suffix_next;exact Hsuffix|].
      eapply iteration_environment_preserved;[eapply iteration_instruction_preserves_existing;[exact Einstruction|exact Estep]|exact Hlocal].
  - unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check resume_continuation bind_execution] in E.
    inversion E;subst;constructor.
  - unfold step_thread in E;rewrite Hcontext in E;discriminate.
Qed.

Theorem iteration_owned_access_origin : forall iw cfg context parameters values prefix initial lower upper step induction body
    owner stride control memory event,
  forallb pure_prefix_instruction prefix=true ->
  iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride control ->
  thread_access iw cfg context control memory=Returned (Some event) ->
  exists round local instruction following continuation,
    0<=round /\ iteration_environment parameters values induction (owner+round*stride) local /\
    iteration_instruction_in instruction body /\
    control=ThreadRunning YieldExit [] (RegionDo instruction following) local continuation.
Proof.
  intros iw cfg context parameters values prefix initial lower upper step induction body owner stride control memory event
    Hprefix Howned E.
  destruct Howned as [done remaining env Ep Eenv|parent suffix local round bound Hr Hp Hsuffix Hlocal|env|].
  - destruct remaining as [|instruction rest].
    + unfold iteration_prefix_region,iteration_loop_region in E;cbn [fold_right thread_access] in E;discriminate.
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hrest];cbn in Hrest.
        apply Bool.andb_true_iff in Hrest;exact (proj1 Hrest). }
      unfold iteration_prefix_region in E;cbn [fold_right thread_access] in E.
      destruct instruction;cbn in Hpure,E;try discriminate.
  - destruct suffix as [kind ids|instruction following];[cbn [thread_access] in E;discriminate|].
    exists round,local,instruction,following,(ResumeLoop (iteration_resume parent induction body (owner+round*stride) bound stride) FinishThread).
    split;[exact Hr|];split;[exact Hlocal|];split;[eapply iteration_suffix_member;exact Hsuffix|reflexivity].
  - cbn [thread_access] in E;discriminate.
  - cbn [thread_access] in E;discriminate.
Qed.

Theorem attached_parameter_environment : forall parameters values arguments,
  NoDup (map fst parameters) -> attach_arguments parameters values=Returned arguments ->
  parameter_environment parameters values (argument_environment arguments).
Proof.
  intros parameters values arguments Hids Hattach position id ty Hparameter.
  destruct (attach_arguments_exact _ _ _ Hattach) as [Hsignature Hvalues].
  assert (Hargument_ids:NoDup (argument_ids arguments)).
  { rewrite <-Hsignature in Hids;unfold argument_signature in Hids;rewrite map_map in Hids;exact Hids. }
  rewrite <-Hsignature in Hparameter;unfold argument_signature in Hparameter.
  rewrite nth_error_map in Hparameter;destruct (nth_error arguments position) as [argument|] eqn:Eargument;[|discriminate].
  inversion Hparameter;subst id ty;exists (argument_binding argument);split.
  - rewrite <-Hvalues,nth_error_map,Eargument;reflexivity.
  - apply lookup_argument_member;[exact Hargument_ids|eapply nth_error_In;exact Eargument].
Qed.
