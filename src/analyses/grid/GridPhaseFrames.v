(** * Two thread controls that differ only in their outer frames step alike

    A persistent grid kernel and the collective launch that runs one of its phases execute the same instructions
    with the same environments and memory. They differ in what surrounds those instructions: the grid kernel's
    segment ends with the grid barrier and returns into the loop frame, the phase launch's segment ends with
    [return] and finishes the thread. [frames_rel] relates two thread positions that agree everywhere except in a
    top-level correspondence [top] and in the two base continuations [left_base] and [right_base]; nested regions
    entered from the top level are identical on both sides, only their frames point back to related positions.

    [frames_step]: if one side takes a thread step from a position that is not [top]-special, the other side takes
    the same step with the same memory effect and the same recorded access ([frames_access]), and the results are
    related again. The relation is stated for any [top]; the proof is done once and used in both directions by
    flipping the relation ([frames_flip]). *)

From Stdlib Require Import Strings.String Lists.List NArith.NArith ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome StructuredIR RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace Barrier.
From Kcert.Analyses Require Import grid.GridStructure.
Import ListNotations.

(** A top-level correspondence: grid-side exit, types and region against the phase side's. *)
Definition top_relation := region_exit -> list runtime_type -> structured_region ->
  region_exit -> list runtime_type -> structured_region -> Prop.

Section Frames.
Variables (top : top_relation) (left_base right_base : thread_continuation).

Inductive frames_rel : region_exit -> list runtime_type -> structured_region ->
    region_exit -> list runtime_type -> structured_region -> runtime_environment ->
    thread_continuation -> thread_continuation -> Prop :=
| FramesTop : forall e ty r e' ty' r' env, top e ty r e' ty' r' -> frames_rel e ty r e' ty' r' env left_base right_base
| FramesBranch : forall e ty r env p k p' k', region_barrier_free r ->
    resume_results p = resume_results p' -> resume_environment p = resume_environment p' ->
    (forall env', frames_rel (resume_exit p) (resume_types p) (resume_region p)
       (resume_exit p') (resume_types p') (resume_region p') env' k k') ->
    frames_rel e ty r e ty r env (ResumeBranch p k) (ResumeBranch p' k')
| FramesLoop : forall e ty r env l k l' k', region_barrier_free r -> region_barrier_free (loop_region l) ->
    resume_results (loop_parent l) = resume_results (loop_parent l') ->
    resume_environment (loop_parent l) = resume_environment (loop_parent l') ->
    loop_induction l = loop_induction l' -> loop_arguments l = loop_arguments l' -> loop_types l = loop_types l' ->
    loop_region l = loop_region l' -> loop_next_index l = loop_next_index l' -> loop_upper l = loop_upper l' ->
    loop_step l = loop_step l' ->
    (forall env', frames_rel (resume_exit (loop_parent l)) (resume_types (loop_parent l)) (resume_region (loop_parent l))
       (resume_exit (loop_parent l')) (resume_types (loop_parent l')) (resume_region (loop_parent l')) env' k k') ->
    frames_rel e ty r e ty r env (ResumeLoop l k) (ResumeLoop l' k').

(** The generic top-level positions: the same non-barrier instruction on both sides, followed by related
    positions. Every other top-level position is special and handled by the caller. *)
Definition top_generic e ty r e' ty' r' : Prop :=
  exists i next next', r = RegionDo i next /\ r' = RegionDo i next' /\ barrier_instructionb i = false /\
    instruction_barrier_sites i = [] /\ top e ty next e' ty' next'.
End Frames.

Lemma frames_flip : forall top lb rb e ty r e' ty' r' env k k',
  frames_rel top lb rb e ty r e' ty' r' env k k' ->
  frames_rel (fun e' ty' r' e ty r => top e ty r e' ty' r') rb lb e' ty' r' e ty r env k' k.
Proof.
  intros top lb rb; fix IH 10; intros e ty r e' ty' r' env k k' H; destruct H.
  - apply FramesTop; assumption.
  - apply FramesBranch; try (symmetry; assumption); try assumption; intros env1; apply IH; auto.
  - apply FramesLoop; try (symmetry; assumption); try assumption; [congruence|intros env1; apply IH; auto].
Qed.

(** ** One thread step *)
Lemma step_thread_context : forall iw cfg context c m out,
  step_thread iw cfg context c m = Returned out -> check_execution_context iw context = Returned tt.
Proof.
  intros iw cfg context c m out H; unfold step_thread in H.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn in H; try discriminate; reflexivity.
Qed.

Lemma step_thread_do : forall iw cfg context e ty i next env k m,
  check_execution_context iw context = Returned tt ->
  step_thread iw cfg context (ThreadRunning e ty (RegionDo i next) env k) m =
  match i with
  | IfInstruction condition results branch_types yes no =>
      bind_execution (lookup_scalar env condition) (fun v =>
        bind_execution (begin_branch iw
          {| resume_exit := e; resume_types := ty; resume_results := results;
             resume_region := next; resume_environment := env |} branch_types yes no v env k)
          (fun active => Returned (active, m)))
  | ForInstruction lower upper delta induction args initial results carried_types body =>
      bind_execution (lookup_scalar env lower) (fun lo =>
        bind_execution (lookup_scalar env upper) (fun hi =>
          bind_execution (lookup_scalar env delta) (fun s =>
            bind_execution (lookup_bindings env initial) (fun values =>
              bind_execution (begin_loop iw
                {| resume_exit := e; resume_types := ty; resume_results := results;
                   resume_region := next; resume_environment := env |}
                induction args carried_types body lo hi s values k)
                (fun active => Returned (active, m))))))
  | _ => bind_execution (eval_instruction_in_context iw cfg context 0 no_nested_runner i env m)
      (fun '(local, m') => Returned (ThreadRunning e ty next local k, m'))
  end.
Proof. intros; unfold step_thread; rewrite H; reflexivity. Qed.

Lemma step_thread_end : forall iw cfg context e ty kind ids env k m,
  check_execution_context iw context = Returned tt ->
  step_thread iw cfg context (ThreadRunning e ty (RegionEnd kind ids) env k) m =
  if exit_eqb kind e then
    bind_execution (lookup_bindings env ids) (fun values =>
      if runtime_arguments_check iw ty values then
        bind_execution (resume_continuation iw k values) (fun next => Returned (next, m))
      else Unsupported "region result types or values")
  else Unsupported "wrong region terminator".
Proof. intros; unfold step_thread; rewrite H; reflexivity. Qed.

Definition control_rel top lb rb (c c' : thread_control) : Prop :=
  exists e ty r env k e' ty' r' k', c = ThreadRunning e ty r env k /\ c' = ThreadRunning e' ty' r' env k' /\
    frames_rel top lb rb e ty r e' ty' r' env k k'.

(** ** Control transfer between related frames *)
Lemma resume_parent_transfer : forall p p' k k' values c,
  resume_results p = resume_results p' -> resume_environment p = resume_environment p' ->
  resume_parent p k values = Returned c -> exists env, c = ThreadRunning (resume_exit p) (resume_types p) (resume_region p) env k /\
    resume_parent p' k' values = Returned (ThreadRunning (resume_exit p') (resume_types p') (resume_region p') env k').
Proof.
  intros p p' k k' values c Hr He H; unfold resume_parent in *; rewrite <- Hr, <- He.
  destruct (bind_runtime_values _ _ _) as [env|r| |r|r]; cbn [bind_execution] in *; try discriminate.
  injection H as <-; exists env; split; reflexivity.
Qed.

Definition loop_with (l : loop_resume) (p : region_resume) (k : thread_continuation) := ResumeLoop
  {| loop_parent := p; loop_induction := loop_induction l; loop_arguments := loop_arguments l;
     loop_types := loop_types l; loop_region := loop_region l; loop_next_index := loop_next_index l;
     loop_upper := loop_upper l; loop_step := loop_step l |} k.

Lemma enter_loop_transfer : forall iw p p' induction arguments types body iv upper step values k k' c,
  resume_results p = resume_results p' -> resume_environment p = resume_environment p' ->
  enter_loop iw p induction arguments types body iv upper step values k = Returned c ->
  (exists env, c = ThreadRunning YieldExit types body env
     (ResumeLoop {| loop_parent := p; loop_induction := induction; loop_arguments := arguments;
        loop_types := types; loop_region := body; loop_next_index := iv + step; loop_upper := upper; loop_step := step |} k) /\
   enter_loop iw p' induction arguments types body iv upper step values k' = Returned (ThreadRunning YieldExit types body env
     (ResumeLoop {| loop_parent := p'; loop_induction := induction; loop_arguments := arguments;
        loop_types := types; loop_region := body; loop_next_index := iv + step; loop_upper := upper; loop_step := step |} k'))) \/
  (exists env, c = ThreadRunning (resume_exit p) (resume_types p) (resume_region p) env k /\
   enter_loop iw p' induction arguments types body iv upper step values k' =
     Returned (ThreadRunning (resume_exit p') (resume_types p') (resume_region p') env k')).
Proof.
  intros iw p p' induction arguments types body iv upper step values k k' c Hr He H; unfold enter_loop in *.
  destruct (runtime_arguments_check _ _ _); [|discriminate].
  destruct (iv <? upper)%Z.
  - destruct (signed_index_rangeb _ _); [|discriminate]. left. rewrite <- He.
    destruct (bind_runtime_values _ _ _) as [env|r| |r|r]; cbn [bind_execution] in *; try discriminate.
    injection H as <-; exists env; split; reflexivity.
  - right; exact (resume_parent_transfer p p' k k' values c Hr He H).
Qed.

Lemma begin_loop_transfer : forall iw p p' induction arguments types body lo hi s values k k' c,
  resume_results p = resume_results p' -> resume_environment p = resume_environment p' ->
  begin_loop iw p induction arguments types body lo hi s values k = Returned c ->
  exists c', begin_loop iw p' induction arguments types body lo hi s values k' = Returned c' /\
  ((exists env iv upper step, c = ThreadRunning YieldExit types body env
     (ResumeLoop {| loop_parent := p; loop_induction := induction; loop_arguments := arguments;
        loop_types := types; loop_region := body; loop_next_index := iv; loop_upper := upper; loop_step := step |} k) /\
   c' = ThreadRunning YieldExit types body env
     (ResumeLoop {| loop_parent := p'; loop_induction := induction; loop_arguments := arguments;
        loop_types := types; loop_region := body; loop_next_index := iv; loop_upper := upper; loop_step := step |} k')) \/
  (exists env, c = ThreadRunning (resume_exit p) (resume_types p) (resume_region p) env k /\
   c' = ThreadRunning (resume_exit p') (resume_types p') (resume_region p') env k')).
Proof.
  intros iw p p' induction arguments types body lo hi s values k k' c Hr He H; unfold begin_loop in *.
  rewrite <- Hr. destruct (_ && _); [|discriminate]. destruct (_ && _); [|discriminate].
  destruct lo as [tl zl|]; [|discriminate]; destruct hi as [tu zu|]; [|discriminate]; destruct s as [ts zs|]; [|discriminate].
  destruct (0 <? signed_bits iw Index zs)%Z; [|discriminate].
  destruct (enter_loop_transfer _ _ _ _ _ _ _ _ _ _ _ _ k' _ Hr He H) as [(env & -> & E)|(env & -> & E)];
    eexists; (split; [exact E|]); [left; do 4 eexists; split; reflexivity|right; eexists; split; reflexivity].
Qed.

Lemma begin_branch_transfer : forall iw p p' types yes no v env k k' c,
  begin_branch iw p types yes no v env k = Returned c ->
  exists region, (region = yes \/ region = no) /\ c = ThreadRunning YieldExit types region env (ResumeBranch p k) /\
    begin_branch iw p' types yes no v env k' = Returned (ThreadRunning YieldExit types region env (ResumeBranch p' k')).
Proof.
  intros iw p p' types yes no v env k k' c H; unfold begin_branch in *.
  destruct (scalar_arguments_check _ _ _); [|discriminate].
  destruct v as [t z|t]; [|discriminate]. injection H as <-.
  exists (if (z =? 0)%Z then no else yes); split; [destruct (z =? 0)%Z; auto|split; reflexivity].
Qed.

Lemma barrier_free_parts : forall i next, region_barrier_free (RegionDo i next) ->
  instruction_barrier_sites i = [] /\ region_barrier_free next.
Proof. exact barrier_free_next. Qed.

Lemma if_sites : forall condition results types yes no,
  instruction_barrier_sites (IfInstruction condition results types yes no) = [] ->
  region_barrier_free yes /\ region_barrier_free no.
Proof.
  intros condition results types yes no H; cbn in H; apply app_eq_nil in H.
  unfold region_barrier_free; exact H.
Qed.
Lemma for_sites : forall lower upper step induction args initial results types body,
  instruction_barrier_sites (ForInstruction lower upper step induction args initial results types body) = [] ->
  region_barrier_free body.
Proof. intros; cbn in H; exact H. Qed.
Lemma barrier_instruction_sites : forall o operands, instruction_barrier_sites (BarrierInstruction o operands) <> [].
Proof. intros; cbn; discriminate. Qed.


Section Step.
Variables (top : top_relation) (lb rb : thread_continuation).
Variables (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context).
Local Notation frel := (frames_rel top lb rb).

Lemma frames_same_head : forall i next next' e ty e' ty' env k k' m,
  thread_access iw cfg context (ThreadRunning e ty (RegionDo i next) env k) m =
  thread_access iw cfg context (ThreadRunning e' ty' (RegionDo i next') env k') m.
Proof. intros; destruct i; reflexivity. Qed.

(** The step of a nested position, given how its frames resume. *)
Theorem frames_step : forall e ty r e' ty' r' env k k' m c m1,
  frel e ty r e' ty' r' env k k' ->
  (top e ty r e' ty' r' -> k = lb -> k' = rb -> top_generic top e ty r e' ty' r') ->
  step_thread iw cfg context (ThreadRunning e ty r env k) m = Returned (c, m1) ->
  exists c', step_thread iw cfg context (ThreadRunning e' ty' r' env k') m = Returned (c', m1) /\
    control_rel top lb rb c c' /\
    thread_access iw cfg context (ThreadRunning e ty r env k) m =
    thread_access iw cfg context (ThreadRunning e' ty' r' env k') m.
Proof.
  intros e ty r e' ty' r' env k k' m c m1 H Hgen Step.
  pose proof (step_thread_context _ _ _ _ _ _ Step) as Ctx.
  (* The nested case shared by both nested constructors. *)
  assert (Nested : forall (rebuild : forall r2 env2, region_barrier_free r2 -> frel e ty r2 e ty r2 env2 k k'),
      e' = e -> ty' = ty -> r' = r -> region_barrier_free r ->
      (forall values c0, resume_continuation iw k values = Returned c0 ->
         exists c0', resume_continuation iw k' values = Returned c0' /\ control_rel top lb rb c0 c0') ->
      exists c', step_thread iw cfg context (ThreadRunning e' ty' r' env k') m = Returned (c', m1) /\
        control_rel top lb rb c c' /\
        thread_access iw cfg context (ThreadRunning e ty r env k) m =
        thread_access iw cfg context (ThreadRunning e' ty' r' env k') m).
  { intros rebuild -> -> -> Free Resume.
    destruct r as [kind ids|i next].
    - rewrite step_thread_end in Step |- * by exact Ctx.
      destruct (exit_eqb kind e); [|discriminate].
      destruct (lookup_bindings env ids) as [values|x| |x|x]; cbn [bind_execution] in *; try discriminate.
      destruct (runtime_arguments_check iw ty values); [|discriminate].
      destruct (resume_continuation iw k values) as [c0|x| |x|x] eqn:R; cbn [bind_execution] in *; try discriminate.
      injection Step as <- <-. destruct (Resume values c0 R) as (c0' & -> & Rel).
      exists c0'; split; [reflexivity|split; [exact Rel|reflexivity]].
    - destruct (barrier_free_parts _ _ Free) as [Fi Fn].
      rewrite step_thread_do in Step |- * by exact Ctx.
      destruct i;
        try (destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[env1 m2]|x| |x|x]; cbn [bind_execution] in *;
          try discriminate; injection Step as <- <-; eexists; split; [reflexivity|];
          split; [do 9 eexists; split; [reflexivity|split; [reflexivity|apply rebuild; exact Fn]]|reflexivity]).
      + exfalso; exact (barrier_instruction_sites _ _ Fi).
      + destruct (lookup_scalar env condition) as [v|x| |x|x]; cbn [bind_execution] in *; try discriminate.
        destruct (begin_branch _ _ _ _ _ _ _ _) as [c0|x| |x|x] eqn:B; cbn [bind_execution] in *; try discriminate.
        injection Step as <- <-.
        destruct (begin_branch_transfer _ _ {| resume_exit := e; resume_types := ty; resume_results := results;
          resume_region := next; resume_environment := env |} _ _ _ _ _ _ k' _ B) as (region & Which & -> & B').
        rewrite B'; cbn [bind_execution]. eexists; split; [reflexivity|split; [|reflexivity]].
        do 9 eexists; split; [reflexivity|split; [reflexivity|]].
        destruct (if_sites _ _ _ _ _ Fi) as [Fy Fno].
        apply FramesBranch; [destruct Which as [->| ->]; assumption|reflexivity|reflexivity|].
        intros env'; apply rebuild; exact Fn.
      + destruct (lookup_scalar env lower) as [vl|x| |x|x]; cbn [bind_execution] in *; try discriminate.
        destruct (lookup_scalar env upper) as [vu|x| |x|x]; cbn [bind_execution] in *; try discriminate.
        destruct (lookup_scalar env step) as [vs|x| |x|x]; cbn [bind_execution] in *; try discriminate.
        destruct (lookup_bindings env initial) as [values|x| |x|x]; cbn [bind_execution] in *; try discriminate.
        destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [c0|x| |x|x] eqn:B; cbn [bind_execution] in *; try discriminate.
        injection Step as <- <-.
        destruct (begin_loop_transfer _ _ {| resume_exit := e; resume_types := ty; resume_results := results;
          resume_region := next; resume_environment := env |} _ _ _ _ _ _ _ _ _ k' _ eq_refl eq_refl B)
          as (c0' & B' & [(env1 & iv & up & st & -> & ->)|(env1 & -> & ->)]);
          rewrite B'; cbn [bind_execution]; eexists; (split; [reflexivity|split; [|reflexivity]]);
          do 9 eexists; (split; [reflexivity|split; [reflexivity|]]); cbn [resume_exit resume_types resume_region].
        * pose proof (for_sites _ _ _ _ _ _ _ _ _ Fi) as Fb.
          apply FramesLoop; cbn; try reflexivity; [assumption|assumption|]. intros env'; apply rebuild; exact Fn.
        * apply rebuild; exact Fn. }
  destruct H as [e ty r e' ty' r' env Top|e ty r env p k0 p' k0' Free Hr He Parent|
    e ty r env l k0 l' k0' Free Fl Hr He Hi Ha Ht Hb Hn Hu Hs Parent].
  - (* top level: the same instruction, generic *)
    destruct (Hgen Top eq_refl eq_refl) as (i & next & next' & -> & -> & NotBarrier & Fi & Next).
    rewrite step_thread_do in Step |- * by exact Ctx.
    destruct i;
      try (destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[env1 m2]|x| |x|x]; cbn [bind_execution] in *;
        try discriminate; injection Step as <- <-; eexists; split; [reflexivity|];
        split; [do 9 eexists; split; [reflexivity|split; [reflexivity|apply FramesTop; exact Next]]|reflexivity]).
    + discriminate NotBarrier.
    + destruct (lookup_scalar env condition) as [v|x| |x|x]; cbn [bind_execution] in *; try discriminate.
      destruct (begin_branch _ _ _ _ _ _ _ _) as [c0|x| |x|x] eqn:B; cbn [bind_execution] in *; try discriminate.
      injection Step as <- <-.
      destruct (begin_branch_transfer _ _ {| resume_exit := e'; resume_types := ty'; resume_results := results;
        resume_region := next'; resume_environment := env |} _ _ _ _ _ _ rb _ B) as (region & Which & -> & B').
      rewrite B'; cbn [bind_execution]. eexists; split; [reflexivity|split; [|reflexivity]].
      do 9 eexists; split; [reflexivity|split; [reflexivity|]].
      destruct (if_sites _ _ _ _ _ Fi) as [Fy Fno].
      apply FramesBranch; [destruct Which as [->| ->]; assumption|reflexivity|reflexivity|].
      intros env'; apply FramesTop; exact Next.
    + destruct (lookup_scalar env lower) as [vl|x| |x|x]; cbn [bind_execution] in *; try discriminate.
      destruct (lookup_scalar env upper) as [vu|x| |x|x]; cbn [bind_execution] in *; try discriminate.
      destruct (lookup_scalar env step) as [vs|x| |x|x]; cbn [bind_execution] in *; try discriminate.
      destruct (lookup_bindings env initial) as [values|x| |x|x]; cbn [bind_execution] in *; try discriminate.
      destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [c0|x| |x|x] eqn:B; cbn [bind_execution] in *; try discriminate.
      injection Step as <- <-.
      destruct (begin_loop_transfer _ {| resume_exit := e; resume_types := ty; resume_results := results; resume_region := next; resume_environment := env |} {| resume_exit := e'; resume_types := ty'; resume_results := results;
        resume_region := next'; resume_environment := env |} _ _ _ _ _ _ _ _ _ rb _ eq_refl eq_refl B)
        as (c0' & B' & [(env1 & iv & up & st & -> & ->)|(env1 & -> & ->)]);
        rewrite B'; cbn [bind_execution]; eexists; (split; [reflexivity|split; [|reflexivity]]);
        do 9 eexists; (split; [reflexivity|split; [reflexivity|]]); cbn [resume_exit resume_types resume_region].
      * pose proof (for_sites _ _ _ _ _ _ _ _ _ Fi) as Fb.
        apply FramesLoop; cbn; try reflexivity; [assumption|assumption|]. intros env'; apply FramesTop; exact Next.
      * apply FramesTop; exact Next.
  - apply Nested; auto.
    + intros r2 env2 F2; apply FramesBranch; auto.
    + intros values c0 R; cbn [resume_continuation] in *.
      destruct (resume_parent_transfer p p' k0 k0' values c0 Hr He R) as (env1 & -> & R').
      exists (ThreadRunning (resume_exit p') (resume_types p') (resume_region p') env1 k0'); split; [exact R'|].
      do 9 eexists; split; [reflexivity|split; [reflexivity|apply Parent]].
  - apply Nested; auto.
    + intros r2 env2 F2; apply FramesLoop; auto.
    + intros values c0 R; cbn [resume_continuation] in *.
      rewrite <- Hi, <- Ha, <- Ht, <- Hb, <- Hn, <- Hu, <- Hs.
      destruct (enter_loop_transfer _ _ _ _ _ _ _ _ _ _ _ k0 k0' _ Hr He R) as [(env1 & -> & R')|(env1 & -> & R')];
        eexists; (split; [exact R'|]); do 9 eexists; (split; [reflexivity|split; [reflexivity|]]).
      * apply FramesLoop; cbn; auto.
      * apply Parent.
Qed.
End Step.
