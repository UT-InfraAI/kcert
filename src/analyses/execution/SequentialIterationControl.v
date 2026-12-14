(** * Actual ownership in consecutive empty-result flat loops.
    Each loop retains its own start, upper bound, body, and induction name.
    Successful body steps preserve existing bindings and saved parents. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationFootprints prefix.PurePrefix execution.IterationControl correspondence.SerialIterationContinuation.
Import ListNotations.
Open Scope Z_scope.

Record sequential_iteration_loop := {
  sequential_loop_lower:nat;
  sequential_loop_upper:nat;
  sequential_loop_step:nat;
  sequential_loop_induction:nat;
  sequential_loop_body:structured_region;
  sequential_loop_start:Z;
  sequential_loop_limit:Z
}.
Definition sequential_loop_instruction loop :=
  ForInstruction (sequential_loop_lower loop) (sequential_loop_upper loop) (sequential_loop_step loop)
    (sequential_loop_induction loop) [] [] [] [] (sequential_loop_body loop).
Fixpoint sequential_loop_region loops := match loops with
  | []=>RegionEnd ReturnExit []
  | loop::following=>RegionDo (sequential_loop_instruction loop) (sequential_loop_region following)
  end.
Definition sequential_prefix_region prefix loops := fold_right RegionDo (sequential_loop_region loops) prefix.

Fixpoint primitive_iteration_region body : Prop := match body with
  | RegionEnd YieldExit []=>True
  | RegionDo instruction following=>primitive_instruction instruction=true /\ primitive_iteration_region following
  | _=>False end.
Lemma primitive_iteration_suffix_end : forall body kind ids,
  primitive_iteration_region body -> iteration_suffix (RegionEnd kind ids) body -> kind=YieldExit /\ ids=[].
Proof.
  intros body kind ids Hbody Hsuffix;remember (RegionEnd kind ids) as suffix eqn:E in Hsuffix.
  revert Hbody;induction Hsuffix;intros Hbody.
  - subst body;destruct kind,ids;cbn in Hbody;try contradiction;auto.
  - cbn in Hbody;destruct Hbody as [_ Htail];apply IHHsuffix;assumption.
Qed.
Lemma primitive_iteration_suffix_head : forall body instruction following,
  primitive_iteration_region body -> iteration_suffix (RegionDo instruction following) body ->
  primitive_instruction instruction=true.
Proof.
  intros body instruction following Hbody Hsuffix;remember (RegionDo instruction following) as suffix eqn:E in Hsuffix.
  revert Hbody;induction Hsuffix;intros Hbody.
  - subst body;exact (proj1 Hbody).
  - cbn in Hbody;destruct Hbody as [_ Htail];apply IHHsuffix;assumption.
Qed.

Definition sequential_loop_headers (iw:index_width) stride loops (env:runtime_environment) :=
  forall loop,In loop loops ->
    env (sequential_loop_lower loop)=Some (ScalarBinding (Bits Index (sequential_loop_start loop))) /\
    env (sequential_loop_upper loop)=Some (ScalarBinding (Bits Index (sequential_loop_limit loop))) /\
    env (sequential_loop_step loop)=Some (ScalarBinding (Bits Index stride)).
Definition sequential_loop_bounds iw loops :=
  forall loop,In loop loops ->
    0<=sequential_loop_start loop<scalar_half iw Index /\
    0<=sequential_loop_limit loop<scalar_half iw Index.
Definition sequential_body_bindings_preserved iw cfg context loops :=
  forall loop instruction env memory after final,
    In loop loops -> iteration_instruction_in instruction (sequential_loop_body loop) ->
    eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory=Returned (after,final) ->
    existing_bindings_preserved env after.

Inductive sequential_iteration_control_owned iw context parameters values prefix initial loops stride : thread_control->Prop :=
  | SequentialOwnedPrefix : forall done remaining env,
      prefix=done++remaining -> eval_pure_prefix iw context done initial=Returned env ->
      sequential_iteration_control_owned iw context parameters values prefix initial loops stride
        (ThreadRunning ReturnExit [] (sequential_prefix_region remaining loops) env FinishThread)
  | SequentialOwnedBoundary : forall done remaining parent,
      loops=done++remaining -> eval_pure_prefix iw context prefix initial=Returned parent ->
      sequential_iteration_control_owned iw context parameters values prefix initial loops stride
        (ThreadRunning ReturnExit [] (sequential_loop_region remaining) parent FinishThread)
  | SequentialOwnedBody : forall done loop remaining parent suffix local round,
      loops=done++loop::remaining -> eval_pure_prefix iw context prefix initial=Returned parent ->
      0<=round -> sequential_loop_start loop+round*stride<sequential_loop_limit loop ->
      iteration_suffix suffix (sequential_loop_body loop) ->
      iteration_environment parameters values (sequential_loop_induction loop)
        (sequential_loop_start loop+round*stride) local ->
      sequential_iteration_control_owned iw context parameters values prefix initial loops stride
        (ThreadRunning YieldExit [] suffix local
          (ResumeLoop (iteration_resume_continuation parent (sequential_loop_region remaining)
            (sequential_loop_induction loop) (sequential_loop_body loop)
            (sequential_loop_start loop+round*stride) (sequential_loop_limit loop) stride) FinishThread))
  | SequentialOwnedFinished :
      sequential_iteration_control_owned iw context parameters values prefix initial loops stride ThreadFinished.

Lemma sequential_iteration_loop_member : forall (loops done:list sequential_iteration_loop) loop remaining,
  loops=done++loop::remaining -> In loop loops.
Proof. intros;subst loops;apply in_or_app;right;left;reflexivity. Qed.

