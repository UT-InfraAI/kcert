(** * Ownership for arbitrary primitive grouped-output bodies.
    Source admission supplies execution validity. Ownership follows the same
    actual saved loop controls for every straight primitive body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryTotality AddressBinding LaunchContext ThreadStep Interleaving Barrier
  FixedViews AccessEvents Trace Ordering OperationalCommutation BlockCommutation Progress CollectiveRank OperationalFork PhaseAdmission SingleThread.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationFootprints execution.IterationControl collective.IterationCollective mapping.NestedOwnership prefix.PurePrefix admission.MappedCollectiveAdmission base.LaunchInitialization.
Import ListNotations.
Open Scope Z_scope.

Theorem grouped_iteration_control_step_preserves : forall iw cfg context parameters values prefix initial lower upper step induction body
    owner stride control memory active final,
  check_execution_context iw context=Returned tt ->
  forallb pure_prefix_instruction prefix=true -> nested_leaf_regionb body=true ->
  parameter_environment parameters values initial -> 0<=owner<stride -> 0<stride<scalar_half iw Index ->
  (forall env,eval_pure_prefix iw context prefix initial=Returned env ->
    env lower=Some (ScalarBinding (Bits Index owner)) /\ env step=Some (ScalarBinding (Bits Index stride))) ->
  iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride control ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride active.
Proof.
  intros iw cfg context parameters values prefix initial lower upper step induction body owner stride control memory active final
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
    + destruct (nested_leaf_end _ _ (nested_leaf_suffix _ _ Hsuffix Hbody)) as [-> ->].
      unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check
        resume_continuation iteration_resume loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
        loop_upper loop_step bind_execution] in E.
      destruct (enter_loop iw _ _ _ _ _ _ _ _ _ _) as [next|r| |r|r] eqn:Eenter;
        cbn [bind_execution] in E;try discriminate;inversion E;subst active.
      replace (owner+round*stride+stride) with (owner+(round+1)*stride) in Eenter by ring.
      eapply (iteration_enter_owned iw context parameters values prefix initial lower upper step induction body owner stride parent (round+1) bound);[lia|lia|lia|exact Hparent|exact Eenter].
    + pose proof (iteration_suffix_member _ _ _ Hsuffix) as Hmember.
      assert (Hleaf:nested_leaf_instructionb instruction=true).
      { pose proof (nested_leaf_suffix _ _ Hsuffix Hbody) as H;cbn in H;
        apply Bool.andb_true_iff in H;exact (proj1 H). }
      pose proof (nested_leaf_primitive _ Hleaf) as Hprimitive.
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction local memory)
        as [[after next_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst active final.
      eapply IterationOwnedBody;[exact Hround|exact Hparent|eapply iteration_suffix_next;exact Hsuffix|].
      eapply iteration_environment_preserved;[eapply nested_leaf_preserves_existing;[exact Hleaf|exact Estep]|exact Hlocal].
  - unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check resume_continuation bind_execution] in E.
    inversion E;subst;constructor.
  - unfold step_thread in E;rewrite Hcontext in E;discriminate.
Qed.
