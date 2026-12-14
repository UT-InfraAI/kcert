(** * Grid-barrier launches from source structure ([grid_structure_launch_ok])

    The persistent pass emits one kernel shape ([persistent_body]):

        prologue;                          (no barrier anywhere inside, nested regions included)
        lower = c_lo; upper = c_hi; step = c_st;   (constants, immediately before the loop)
        scf.for %t = lower to upper step step {    (no carried values; the kernel ends after it)
          segment;                         (top level: block barriers and barrier-free instructions)
          grid barrier                     (the only grid barrier of the kernel, last in the body)
        }

    The trip count is launch-uniform (the bounds are constants), the grid barrier is at the top level of the
    loop body, nothing exits before it (the kernel ends with the loop), and every block barrier of a phase is at
    the top level of the body, so every thread passes the same block barriers in the same order.

    [grid_occurrences_aligned_structure] proves the alignment hypothesis of the premise P1 for such a body, on
    the model and with no premise: in every reachable state of the grid machine, two grid waiters wait at the
    same occurrence (site, loop index, generation), and no thread has finished while another waits at a grid
    occurrence. The invariant ([grid_ok]) counts the grid releases G of the run: every thread is in iteration G
    of the loop (or before it when G = 0, or after it when the trip count is at most G), its generation is
    G·(m+1) plus the block barriers it has passed in the iteration, m the block barriers of the segment.

    [grid_structure_launch_ok] combines it with the runtime contract (one-dimensional full grid, n < 2^31, a
    zeroed, 128-byte-aligned counter in its own allocation; runtime/launch/cooperative.py) into
    [grid_barrier_launch_ok], the hypothesis of [grid_barrier_conformance]. *)

From Stdlib Require Import Strings.String Lists.List NArith.NArith ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR RuntimeStructured.
From Kcert.Spec.target Require Import Launch Barrier GridBarrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier GridRelease.
Import ListNotations.
Open Scope list_scope.

(** ** The emitted shape *)
Record persistent_spec := {
  persistent_prologue : list structured_instruction;
  persistent_lower : nat;
  persistent_upper : nat;
  persistent_step : nat;
  persistent_lower_operation : scalar_operation;
  persistent_upper_operation : scalar_operation;
  persistent_step_operation : scalar_operation;
  persistent_induction : nat;
  persistent_segment : list structured_instruction;
  persistent_grid : barrier_operation;
}.

Section Shape.
Variable spec : persistent_spec.
Local Notation seg := (persistent_segment spec).
Definition grid_tail := RegionDo (BarrierInstruction (persistent_grid spec) []) (RegionEnd YieldExit []).
Definition segment_at (n : nat) := fold_right RegionDo grid_tail (skipn n seg).
Definition persistent_loop_body := segment_at 0.
Definition persistent_loop := ForInstruction (persistent_lower spec) (persistent_upper spec) (persistent_step spec)
  (persistent_induction spec) [] [] [] [] persistent_loop_body.
Definition persistent_tail3 := RegionDo persistent_loop (RegionEnd ReturnExit []).
Definition persistent_tail2 :=
  RegionDo (ScalarInstruction (persistent_step spec) (persistent_step_operation spec) []) persistent_tail3.
Definition persistent_tail1 :=
  RegionDo (ScalarInstruction (persistent_upper spec) (persistent_upper_operation spec) []) persistent_tail2.
Definition persistent_lower_instruction := ScalarInstruction (persistent_lower spec) (persistent_lower_operation spec) [].
Definition prologue_list := persistent_prologue spec ++ [persistent_lower_instruction].
Definition prologue_at (n : nat) := fold_right RegionDo persistent_tail1 (skipn n prologue_list).
Definition persistent_body := prologue_at 0.
End Shape.

(** ** The structural check *)
Definition barrier_instructionb (i : structured_instruction) : bool :=
  match i with BarrierInstruction _ _ => true | _ => false end.
Definition barrier_count (l : list structured_instruction) : nat := length (filter barrier_instructionb l).
(** No barrier at all, nested regions included. *)
Definition plain_instructionb (i : structured_instruction) : bool :=
  match i with BarrierInstruction _ _ => false
  | _ => match instruction_barrier_sites i with [] => true | _ => false end end.
(** At the top level of the segment: a block barrier without operands at a non-grid site, or a plain instruction. *)
Definition segment_instructionb (grid_site : N) (i : structured_instruction) : bool :=
  match i with
  | BarrierInstruction o operands => barrier_declaration_check o &&
      match operands with [] => true | _ => false end && negb (N.eqb (barrier_site o) grid_site)
  | _ => plain_instructionb i end.
Definition persistent_spec_check (spec : persistent_spec) : bool :=
  let grid_site := barrier_site (persistent_grid spec) in
  forallb plain_instructionb (persistent_prologue spec) &&
  forallb (segment_instructionb grid_site) (persistent_segment spec) &&
  grid_barrier_declaration_check (persistent_grid spec) &&
  match region_grid_sites (persistent_body spec) with [site] => N.eqb site grid_site | _ => false end.

(** ** List facts *)
Lemma skipn_cons_nth : forall (A : Type) (l : list A) n, (n < length l)%nat ->
  exists i, nth_error l n = Some i /\ skipn n l = i :: skipn (S n) l.
Proof.
  intros A l; induction l as [|x l IH]; intros n Bound; cbn in Bound; [lia|].
  destruct n as [|n]; [exists x; split; reflexivity|].
  destruct (IH n ltac:(lia)) as (i & Nth & Skip); exists i; split; [exact Nth|exact Skip].
Qed.
Lemma skipn_length_nil : forall (A : Type) (l : list A), skipn (length l) l = [].
Proof. intros A l; apply skipn_all. Qed.
Lemma barrier_count_firstn_succ : forall l n i, nth_error l n = Some i ->
  barrier_count (firstn (S n) l) = (barrier_count (firstn n l) + if barrier_instructionb i then 1 else 0)%nat.
Proof.
  intros l; induction l as [|x l IH]; intros n i Nth; [destruct n; discriminate|].
  destruct n as [|n]; cbn in Nth.
  - injection Nth as <-; unfold barrier_count; cbn. destruct (barrier_instructionb x); cbn; lia.
  - specialize (IH n i Nth). unfold barrier_count in *.
    change (firstn (S (S n)) (x :: l)) with (x :: firstn (S n) l); change (firstn (S n) (x :: l)) with (x :: firstn n l).
    cbn [filter]; destruct (barrier_instructionb x); cbn [length]; lia.
Qed.
Lemma forallb_nth : forall (A : Type) (f : A -> bool) l n i, forallb f l = true -> nth_error l n = Some i -> f i = true.
Proof.
  intros A f l n i All Nth; apply nth_error_In in Nth; exact (proj1 (forallb_forall f l) All i Nth).
Qed.
Lemma in_replace_collective : forall threads index next t,
  In t (replace_collective index next threads) -> t = next \/ In t threads.
Proof.
  induction threads as [|first rest IH]; intros [|index] next t Member; cbn in Member; try contradiction.
  - destruct Member as [<-|Member]; [left; reflexivity|right; right; exact Member].
  - destruct Member as [<-|Member]; [right; left; reflexivity|].
    destruct (IH index next t Member) as [E|E]; [left; exact E|right; right; exact E].
Qed.

(** ** Thread steps, characterized *)
Lemma bind_fresh_spec : forall env id value next, bind_fresh env id value = Returned next ->
  next id = Some value /\ forall other b, env other = Some b -> next other = Some b.
Proof.
  intros env id value next H; unfold bind_fresh in H; destruct (env id) eqn:E; [discriminate|].
  injection H as <-; split; [rewrite Nat.eqb_refl; reflexivity|].
  intros other b Bound; destruct (Nat.eqb_spec other id) as [->|_]; [congruence|exact Bound].
Qed.
Lemma eval_constant_instruction : forall iw cfg context fuel run id op env memory next next_memory,
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction id op []) env memory =
    Returned (next, next_memory) ->
  next_memory = memory /\ exists v, eval_scalar iw op [] = Returned v /\ bind_fresh env id (ScalarBinding v) = Returned next.
Proof.
  intros iw cfg context fuel run id op env memory next next_memory H; unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn [bind_execution lookup_scalars] in H; try discriminate.
  destruct (eval_scalar iw op []) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  destruct (bind_fresh env id (ScalarBinding v)) as [e|r| |r|r] eqn:B; cbn [bind_execution] in H; try discriminate.
  injection H as <- <-; split; [reflexivity|exists v; split; [reflexivity|exact B]].
Qed.

Lemma resume_parent_spec : forall p k values c, resume_parent p k values = Returned c ->
  exists env, c = ThreadRunning (resume_exit p) (resume_types p) (resume_region p) env k.
Proof.
  intros p k values c H; unfold resume_parent in H.
  destruct (bind_runtime_values _ _ _) as [env|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  injection H as <-; exists env; reflexivity.
Qed.
Lemma enter_loop_spec : forall iw p induction arguments types body iv upper step values k c,
  enter_loop iw p induction arguments types body iv upper step values k = Returned c ->
  ((iv < upper)%Z /\ exists env, c = ThreadRunning YieldExit types body env
     (ResumeLoop {| loop_parent := p; loop_induction := induction; loop_arguments := arguments;
        loop_types := types; loop_region := body; loop_next_index := iv + step;
        loop_upper := upper; loop_step := step |} k)) \/
  ((upper <= iv)%Z /\ exists env, c = ThreadRunning (resume_exit p) (resume_types p) (resume_region p) env k).
Proof.
  intros iw p induction arguments types body iv upper step values k c H; unfold enter_loop in H.
  destruct (runtime_arguments_check _ _ _); [|discriminate].
  destruct (Z.ltb_spec iv upper) as [Lt|Ge].
  - destruct (signed_index_rangeb _ _); [|discriminate].
    destruct (bind_runtime_values _ _ _) as [env|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    injection H as <-; left; split; [exact Lt|exists env; reflexivity].
  - right; split; [exact Ge|exact (resume_parent_spec _ _ _ _ H)].
Qed.
Lemma begin_loop_spec : forall iw p induction arguments types body lower upper step values k c,
  begin_loop iw p induction arguments types body lower upper step values k = Returned c ->
  exists tl zl tu zu ts zs, lower = Bits tl zl /\ upper = Bits tu zu /\ step = Bits ts zs /\
    (0 < signed_bits iw Index zs)%Z /\
    enter_loop iw p induction arguments types body (signed_bits iw Index zl) (signed_bits iw Index zu)
      (signed_bits iw Index zs) values k = Returned c.
Proof.
  intros iw p induction arguments types body lower upper step values k c H; unfold begin_loop in H.
  destruct (_ && _); [|discriminate]. destruct (_ && _); [|discriminate].
  destruct lower as [tl zl|]; [|discriminate]; destruct upper as [tu zu|]; [|discriminate];
    destruct step as [ts zs|]; [|discriminate].
  destruct (Z.ltb_spec 0 (signed_bits iw Index zs)) as [Pos|]; [|discriminate].
  exists tl, zl, tu, zu, ts, zs; repeat split; assumption.
Qed.
Lemma begin_branch_spec : forall iw p types yes no condition env k c,
  begin_branch iw p types yes no condition env k = Returned c ->
  exists region, (region = yes \/ region = no) /\ c = ThreadRunning YieldExit types region env (ResumeBranch p k).
Proof.
  intros iw p types yes no condition env k c H; unfold begin_branch in H.
  destruct (scalar_arguments_check _ _ _); [|discriminate].
  destruct condition as [t z|t]; [|discriminate]. injection H as <-.
  exists (if (z =? 0)%Z then no else yes); split; [destruct (z =? 0)%Z; auto|reflexivity].
Qed.

Inductive running_step iw cfg context e ty env k memory : structured_region -> thread_control -> byte_memory -> Prop :=
| StepEnd : forall kind ids values c, exit_eqb kind e = true -> lookup_bindings env ids = Returned values ->
    resume_continuation iw k values = Returned c -> running_step iw cfg context e ty env k memory (RegionEnd kind ids) c memory
| StepPrimitive : forall i next env' memory', primitive_instruction i = true ->
    eval_instruction_in_context iw cfg context 0 no_nested_runner i env memory = Returned (env', memory') ->
    running_step iw cfg context e ty env k memory (RegionDo i next) (ThreadRunning e ty next env' k) memory'
| StepIf : forall condition results types yes no next v c, lookup_scalar env condition = Returned v ->
    begin_branch iw {| resume_exit := e; resume_types := ty; resume_results := results; resume_region := next;
      resume_environment := env |} types yes no v env k = Returned c ->
    running_step iw cfg context e ty env k memory (RegionDo (IfInstruction condition results types yes no) next) c memory
| StepFor : forall lower upper step induction args initial results types body next vl vu vs values c,
    lookup_scalar env lower = Returned vl -> lookup_scalar env upper = Returned vu -> lookup_scalar env step = Returned vs ->
    lookup_bindings env initial = Returned values ->
    begin_loop iw {| resume_exit := e; resume_types := ty; resume_results := results; resume_region := next;
      resume_environment := env |} induction args types body vl vu vs values k = Returned c ->
    running_step iw cfg context e ty env k memory
      (RegionDo (ForInstruction lower upper step induction args initial results types body) next) c memory.

Lemma step_thread_running : forall iw cfg context e ty r env k memory c memory',
  step_thread iw cfg context (ThreadRunning e ty r env k) memory = Returned (c, memory') ->
  running_step iw cfg context e ty env k memory r c memory'.
Proof.
  intros iw cfg context e ty r env k memory c memory' H; unfold step_thread in H.
  destruct (check_execution_context _ _) as [[]|reason| |reason|reason]; cbn [bind_execution] in H; try discriminate.
  destruct r as [kind ids|i next].
  - destruct (exit_eqb kind e) eqn:Exit; [|discriminate].
    destruct (lookup_bindings env ids) as [values|reason| |reason|reason] eqn:Lookup; cbn [bind_execution] in H; try discriminate.
    destruct (runtime_arguments_check _ _ _); [|discriminate].
    destruct (resume_continuation iw k values) as [next|reason| |reason|reason] eqn:Resume; cbn [bind_execution] in H;
      try discriminate.
    injection H as <- <-; econstructor; eassumption.
  - destruct i; try (destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[env' m]|reason| |reason|reason] eqn:Eval;
      cbn [bind_execution] in H; try discriminate; injection H as <- <-; econstructor; [reflexivity|exact Eval]).
    + destruct (lookup_scalar env condition) as [v|reason| |reason|reason] eqn:Lookup; cbn [bind_execution] in H;
        try discriminate.
      destruct (begin_branch _ _ _ _ _ _ _ _) as [c'|reason| |reason|reason] eqn:Branch; cbn [bind_execution] in H;
        try discriminate.
      injection H as <- <-; econstructor; eassumption.
    + destruct (lookup_scalar env lower) as [vl|reason| |reason|reason] eqn:L; cbn [bind_execution] in H; try discriminate.
      destruct (lookup_scalar env upper) as [vu|reason| |reason|reason] eqn:U; cbn [bind_execution] in H; try discriminate.
      destruct (lookup_scalar env step) as [vs|reason| |reason|reason] eqn:S; cbn [bind_execution] in H; try discriminate.
      destruct (lookup_bindings env initial) as [values|reason| |reason|reason] eqn:I; cbn [bind_execution] in H;
        try discriminate.
      destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [c'|reason| |reason|reason] eqn:Loop; cbn [bind_execution] in H;
        try discriminate.
      injection H as <- <-; econstructor; eassumption.
Qed.

Lemma running_step_primitive : forall iw cfg context e ty env k memory i next c memory',
  running_step iw cfg context e ty env k memory (RegionDo i next) c memory' -> primitive_instruction i = true ->
  exists env', eval_instruction_in_context iw cfg context 0 no_nested_runner i env memory = Returned (env', memory') /\
    c = ThreadRunning e ty next env' k.
Proof. intros; inversion H; subst; try discriminate; eauto. Qed.
Lemma running_step_for : forall iw cfg context e ty env k memory lower upper step induction args initial results types body
    next c memory',
  running_step iw cfg context e ty env k memory
    (RegionDo (ForInstruction lower upper step induction args initial results types body) next) c memory' ->
  memory' = memory /\ exists vl vu vs values, lookup_scalar env lower = Returned vl /\ lookup_scalar env upper = Returned vu /\
    lookup_scalar env step = Returned vs /\ lookup_bindings env initial = Returned values /\
    begin_loop iw {| resume_exit := e; resume_types := ty; resume_results := results; resume_region := next;
      resume_environment := env |} induction args types body vl vu vs values k = Returned c.
Proof. intros; inversion H; subst; try discriminate; split; [reflexivity|eauto 10]. Qed.
Lemma running_step_end : forall iw cfg context e ty env k memory kind ids c memory',
  running_step iw cfg context e ty env k memory (RegionEnd kind ids) c memory' ->
  memory' = memory /\ exists values, lookup_bindings env ids = Returned values /\ resume_continuation iw k values = Returned c.
Proof. intros; inversion H; subst; split; [reflexivity|eauto]. Qed.
Lemma eval_barrier_unsupported : forall iw cfg context fuel run o operands env memory result,
  eval_instruction_in_context iw cfg context fuel run (BarrierInstruction o operands) env memory = Returned result -> False.
Proof.
  intros iw cfg context fuel run o operands env memory result H; unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn [bind_execution] in H; discriminate.
Qed.

(** ** Barrier-free nested execution
    A thread runs at the top level of a region family [top] over the continuation [base], or inside nested
    barrier-free regions whose frames return to it. *)
Definition region_barrier_free (r : structured_region) : Prop := region_barrier_sites r = [].
Definition position := region_exit -> list runtime_type -> structured_region -> runtime_environment -> Prop.

Inductive within (top : position) (base : thread_continuation) :
    region_exit -> list runtime_type -> structured_region -> runtime_environment -> thread_continuation -> Prop :=
| WithinTop : forall e ty r env, top e ty r env -> within top base e ty r env base
| WithinBranch : forall e ty r env p k, region_barrier_free r ->
    (forall env', within top base (resume_exit p) (resume_types p) (resume_region p) env' k) ->
    within top base e ty r env (ResumeBranch p k)
| WithinLoop : forall e ty r env l k, region_barrier_free r -> region_barrier_free (loop_region l) ->
    (forall env', within top base (resume_exit (loop_parent l)) (resume_types (loop_parent l))
       (resume_region (loop_parent l)) env' k) ->
    within top base e ty r env (ResumeLoop l k).

Lemma barrier_free_next : forall i next, region_barrier_free (RegionDo i next) ->
  instruction_barrier_sites i = [] /\ region_barrier_free next.
Proof. intros i next H; unfold region_barrier_free in *; cbn in H; apply app_eq_nil in H; exact H. Qed.
Lemma barrier_free_head : forall o operands next, ~ region_barrier_free (RegionDo (BarrierInstruction o operands) next).
Proof. intros o operands next H; unfold region_barrier_free in H; cbn in H; discriminate. Qed.

Section Within.
Variables (iw : index_width) (cfg : byte_memory_config) (top out : position) (base : thread_continuation).
Hypothesis top_primitive : forall context e ty i next env env' memory memory', top e ty (RegionDo i next) env ->
  primitive_instruction i = true ->
  eval_instruction_in_context iw cfg context 0 no_nested_runner i env memory = Returned (env', memory') ->
  top e ty next env' \/ out e ty next env'.
Hypothesis top_control : forall e ty i next env, top e ty (RegionDo i next) env -> primitive_instruction i = false ->
  instruction_barrier_sites i = [] /\ forall env', top e ty next env'.
Hypothesis top_not_end : forall e ty kind ids env, ~ top e ty (RegionEnd kind ids) env.

Lemma within_control_next : forall e ty i next env k, within top base e ty (RegionDo i next) env k ->
  primitive_instruction i = false -> instruction_barrier_sites i = [] /\ forall env', within top base e ty next env' k.
Proof.
  intros e ty i next env k W NotPrim; inversion W; subst.
  - destruct (top_control _ _ _ _ _ H NotPrim) as [Free Next]; split; [exact Free|intros env'; constructor; apply Next].
  - destruct (barrier_free_next _ _ H) as [Free Next]; split; [exact Free|intros env'; constructor; assumption].
  - destruct (barrier_free_next _ _ H) as [Free Next]; split; [exact Free|intros env'; constructor; assumption].
Qed.

Theorem within_step : forall context e ty r env k memory c memory', within top base e ty r env k ->
  step_thread iw cfg context (ThreadRunning e ty r env k) memory = Returned (c, memory') ->
  exists e' ty' r' env' k', c = ThreadRunning e' ty' r' env' k' /\
    (within top base e' ty' r' env' k' \/ (k' = base /\ out e' ty' r' env')).
Proof.
  intros context e ty r env k memory c memory' W Step.
  pose proof (step_thread_running _ _ _ _ _ _ _ _ _ _ _ Step) as Run; clear Step.
  inversion Run as [kind ids values c' Exit Lookup Resume|i next env'' memory'' Prim Eval|
    condition results types yes no next v c' Lookup Branch|
    lower upper step induction args initial results types body next vl vu vs values c' L U S I Loop]; subst.
  - (* region end: only nested frames *)
    inversion W; subst.
    + exfalso; eapply top_not_end; eassumption.
    + cbn in Resume. destruct (resume_parent_spec _ _ _ _ Resume) as [env' ->].
      do 5 eexists; split; [reflexivity|left; auto].
    + cbn in Resume. destruct (enter_loop_spec _ _ _ _ _ _ _ _ _ _ _ _ Resume) as [[_ [env' ->]]|[_ [env' ->]]].
      * do 5 eexists; split; [reflexivity|left]. apply WithinLoop; cbn; assumption.
      * do 5 eexists; split; [reflexivity|left; auto].
  - (* primitive *)
    destruct i; try (exfalso; eapply eval_barrier_unsupported; exact Eval); try discriminate;
    (inversion W; subst;
     [ destruct (top_primitive _ _ _ _ _ _ _ _ _ H Prim Eval) as [T|O];
       [do 5 eexists; split; [reflexivity|left; constructor; exact T]
       |do 5 eexists; split; [reflexivity|right; split; [reflexivity|exact O]]]
     | destruct (barrier_free_next _ _ H) as [_ Free]; do 5 eexists; split; [reflexivity|left; constructor; assumption]
     | destruct (barrier_free_next _ _ H) as [_ Free]; do 5 eexists; split; [reflexivity|left; constructor; assumption]]).
  - (* branch *)
    destruct (within_control_next _ _ _ _ _ _ W eq_refl) as [Free Next]; cbn in Free; apply app_eq_nil in Free.
    destruct (begin_branch_spec _ _ _ _ _ _ _ _ _ Branch) as (region & Which & ->).
    do 5 eexists; split; [reflexivity|left]. apply WithinBranch; [|cbn; exact Next].
    destruct Which as [->| ->]; apply Free.
  - (* loop *)
    destruct (within_control_next _ _ _ _ _ _ W eq_refl) as [Free Next]; cbn in Free.
    destruct (begin_loop_spec _ _ _ _ _ _ _ _ _ _ _ _ Loop) as (tl & zl & tu & zu & ts & zs & _ & _ & _ & _ & Enter).
    destruct (enter_loop_spec _ _ _ _ _ _ _ _ _ _ _ _ Enter) as [[_ [env' ->]]|[_ [env' ->]]].
    + do 5 eexists; split; [reflexivity|left]. apply WithinLoop; cbn; [exact Free|exact Free|exact Next].
    + do 5 eexists; split; [reflexivity|left; cbn; apply Next].
Qed.
End Within.

(** ** The invariant *)
Section Invariant.
Variables (spec : persistent_spec) (settings : interleaving_settings).
Hypothesis Check : persistent_spec_check spec = true.
Local Open Scope nat_scope.
Local Notation iw := (launch_index_width (settings_limits settings)).
Local Notation cfg := (settings_memory settings).
Local Notation seg := (persistent_segment spec).
Local Notation m := (barrier_count (persistent_segment spec)).
Local Notation gsite := (barrier_site (persistent_grid spec)).
Local Notation PL := (prologue_list spec).
Local Notation lower := (persistent_lower spec).
Local Notation upper := (persistent_upper spec).
Local Notation step := (persistent_step spec).

Lemma check_parts : forallb plain_instructionb (persistent_prologue spec) = true /\
  forallb (segment_instructionb gsite) seg = true /\ grid_barrier_declaration_check (persistent_grid spec) = true /\
  region_grid_sites (persistent_body spec) = [gsite].
Proof.
  pose proof Check as C; unfold persistent_spec_check in C; cbv zeta in C.
  apply andb_true_iff in C as [C Sites]; apply andb_true_iff in C as [C Grid]; apply andb_true_iff in C as [Pro Seg].
  repeat split; try assumption.
  destruct (region_grid_sites (persistent_body spec)) as [|site [|other rest]]; try discriminate.
  apply N.eqb_eq in Sites; rewrite Sites; reflexivity.
Qed.
Lemma plain_spec : forall i, plain_instructionb i = true -> barrier_instructionb i = false /\ instruction_barrier_sites i = [].
Proof.
  intros i H; split; [destruct i; try reflexivity; discriminate|].
  destruct i; cbn [plain_instructionb] in H; try discriminate; revert H;
    destruct (instruction_barrier_sites _); intros H; first [reflexivity|discriminate].
Qed.
Lemma length_prologue_list : length PL = S (length (persistent_prologue spec)).
Proof. unfold prologue_list; rewrite length_app; cbn; lia. Qed.
Lemma prologue_nth : forall n i, nth_error PL n = Some i ->
  (n < length (persistent_prologue spec) /\ plain_instructionb i = true) \/
  (n = length (persistent_prologue spec) /\ i = persistent_lower_instruction spec).
Proof.
  intros n i Nth; unfold prologue_list in Nth.
  destruct (Nat.lt_ge_cases n (length (persistent_prologue spec))) as [Lt|Ge].
  - left; split; [exact Lt|]. rewrite nth_error_app1 in Nth by exact Lt.
    exact (forallb_nth _ _ _ _ _ (proj1 check_parts) Nth).
  - right. rewrite nth_error_app2 in Nth by exact Ge.
    destruct (n - length (persistent_prologue spec))%nat as [|k] eqn:E; cbn in Nth; [|destruct k; discriminate].
    injection Nth as <-; split; [lia|reflexivity].
Qed.
Lemma segment_nth : forall n i, nth_error seg n = Some i -> segment_instructionb gsite i = true.
Proof. intros n i Nth; exact (forallb_nth _ _ _ _ _ (proj1 (proj2 check_parts)) Nth). Qed.
Lemma segment_at_shape : forall n, (n <= length seg)%nat ->
  (exists i, (n < length seg)%nat /\ nth_error seg n = Some i /\ segment_at spec n = RegionDo i (segment_at spec (S n))) \/
  (n = length seg /\ segment_at spec n = grid_tail spec).
Proof.
  intros n Bound; destruct (Nat.lt_ge_cases n (length seg)) as [Lt|Ge].
  - left; destruct (skipn_cons_nth _ _ _ Lt) as (i & Nth & Skip); exists i; repeat split; [exact Lt|exact Nth|].
    unfold segment_at; rewrite Skip; reflexivity.
  - right; assert (n = length seg) as -> by lia; split; [reflexivity|]. unfold segment_at; rewrite skipn_length_nil; reflexivity.
Qed.
Lemma prologue_at_shape : forall n, (n < length PL)%nat -> exists i, nth_error PL n = Some i /\
  prologue_at spec n = RegionDo i (if Nat.eqb (S n) (length PL) then persistent_tail1 spec else prologue_at spec (S n)) /\
  ((S n < length PL)%nat \/ S n = length PL).
Proof.
  intros n Bound; destruct (skipn_cons_nth _ _ _ Bound) as (i & Nth & Skip); exists i; split; [exact Nth|split; [|lia]].
  unfold prologue_at at 1; rewrite Skip; cbn [fold_right]; f_equal.
  destruct (Nat.eqb_spec (S n) (length PL)) as [E|E]; [|reflexivity].
  unfold prologue_at; rewrite E, skipn_length_nil; reflexivity.
Qed.

Definition top_prologue : position := fun e ty r env =>
  e = ReturnExit /\ ty = [] /\ exists n, (n < length PL)%nat /\ r = prologue_at spec n.
Definition out_prologue : position := fun e ty r env => e = ReturnExit /\ ty = [] /\ r = persistent_tail1 spec /\
  exists v, eval_scalar iw (persistent_lower_operation spec) [] = Returned v /\ env lower = Some (ScalarBinding v).
Definition top_loop (j : nat) : position := fun e ty r env => e = YieldExit /\ ty = [] /\
  exists n, (n <= length seg)%nat /\ r = segment_at spec n /\ j = barrier_count (firstn n seg).
Definition no_position : position := fun _ _ _ _ => False.

Definition tail_state (c : thread_control) : Prop :=
  exists env vl, eval_scalar iw (persistent_lower_operation spec) [] = Returned vl /\ env lower = Some (ScalarBinding vl) /\
  (c = ThreadRunning ReturnExit [] (persistent_tail1 spec) env FinishThread \/
   exists vu, eval_scalar iw (persistent_upper_operation spec) [] = Returned vu /\ env upper = Some (ScalarBinding vu) /\
   (c = ThreadRunning ReturnExit [] (persistent_tail2 spec) env FinishThread \/
    exists vs, eval_scalar iw (persistent_step_operation spec) [] = Returned vs /\ env step = Some (ScalarBinding vs) /\
    c = ThreadRunning ReturnExit [] (persistent_tail3 spec) env FinishThread)).
Definition prologue_control (c : thread_control) : Prop :=
  (exists e ty r env k, c = ThreadRunning e ty r env k /\ within top_prologue FinishThread e ty r env k) \/ tail_state c.

Definition persistent_bounds : option (Z * Z * Z) :=
  match eval_scalar iw (persistent_lower_operation spec) [], eval_scalar iw (persistent_upper_operation spec) [],
    eval_scalar iw (persistent_step_operation spec) [] with
  | Returned (Bits _ a), Returned (Bits _ b), Returned (Bits _ c) =>
      Some (signed_bits iw Index a, signed_bits iw Index b, signed_bits iw Index c)
  | _, _, _ => None end.
Definition loop_frame_ok (lo hi s : Z) (g : nat) (l : loop_resume) : Prop :=
  resume_exit (loop_parent l) = ReturnExit /\ resume_types (loop_parent l) = [] /\
  resume_region (loop_parent l) = RegionEnd ReturnExit [] /\ loop_types l = [] /\
  loop_region l = persistent_loop_body spec /\ loop_next_index l = (lo + (Z.of_nat g + 1) * s)%Z /\
  loop_upper l = hi /\ loop_step l = s.
Definition iteration (lo hi s : Z) (g : nat) : Prop := (lo + Z.of_nat g * s < hi)%Z.

Definition loop_running (G : nat) (t : barrier_thread) : Prop :=
  exists lo hi s j e ty r env k l, persistent_bounds = Some (lo, hi, s) /\ iteration lo hi s G /\ loop_frame_ok lo hi s G l /\
    thread_state (collective_thread t) = ThreadRunning e ty r env k /\
    within (top_loop j) (ResumeLoop l FinishThread) e ty r env k /\
    collective_generation t = N.of_nat (G * S m + j).
Definition loop_end (G : nat) (t : barrier_thread) : Prop :=
  exists lo hi s g env l, G = S g /\ persistent_bounds = Some (lo, hi, s) /\ iteration lo hi s g /\ loop_frame_ok lo hi s g l /\
    thread_state (collective_thread t) = ThreadRunning YieldExit [] (RegionEnd YieldExit []) env (ResumeLoop l FinishThread) /\
    collective_generation t = N.of_nat (g * S m + S m).
Definition after_loop (G : nat) (t : barrier_thread) : Prop :=
  exists lo hi s, persistent_bounds = Some (lo, hi, s) /\ (hi <= lo + Z.of_nat G * s)%Z /\
    (thread_state (collective_thread t) = ThreadFinished \/
     exists env, thread_state (collective_thread t) = ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) env FinishThread).
Definition waiting (G : nat) (t : barrier_thread) (w : barrier_wait) : Prop :=
  exists lo hi s n o next env l, persistent_bounds = Some (lo, hi, s) /\ iteration lo hi s G /\ loop_frame_ok lo hi s G l /\
    w = {| wait_occurrence := {| occurrence_site := barrier_site o;
             occurrence_loops := active_loop_indices (ResumeLoop l FinishThread);
             occurrence_generation := N.of_nat (G * S m + barrier_count (firstn n seg)) |};
           wait_resume := ThreadRunning YieldExit [] next env (ResumeLoop l FinishThread) |} /\
    collective_generation t = N.of_nat (G * S m + barrier_count (firstn n seg)) /\
    thread_finishedb (collective_thread t) = false /\
    (((n < length seg)%nat /\ nth_error seg n = Some (BarrierInstruction o []) /\ next = segment_at spec (S n) /\
      barrier_site o <> gsite) \/
     (n = length seg /\ o = persistent_grid spec /\ next = RegionEnd YieldExit [])).
Definition thread_ok (G : nat) (t : barrier_thread) : Prop :=
  match collective_wait t with
  | None => (G = 0%nat /\ collective_generation t = 0%N /\ prologue_control (thread_state (collective_thread t))) \/
      loop_running G t \/ loop_end G t \/ after_loop G t
  | Some w => waiting G t w end.
Definition grid_ok (s : grid_state) : Prop :=
  collective_settings (grid_collective s) = settings /\ grid_sites s = [gsite] /\
  forall t, In t (collective_threads (grid_collective s)) -> thread_ok (length (grid_publications s)) t.

(** ** Alignment from the invariant *)
Lemma grid_siteb_single : forall site, grid_siteb [gsite] site = true <-> site = gsite.
Proof.
  intros site; unfold grid_siteb; cbn; rewrite orb_false_r, N.eqb_eq; tauto.
Qed.
Lemma waiting_grid_site : forall G t w, waiting G t w -> occurrence_site (wait_occurrence w) = gsite ->
  exists lo hi s env l, persistent_bounds = Some (lo, hi, s) /\ iteration lo hi s G /\ loop_frame_ok lo hi s G l /\
    w = {| wait_occurrence := {| occurrence_site := gsite;
             occurrence_loops := active_loop_indices (ResumeLoop l FinishThread);
             occurrence_generation := N.of_nat (G * S m + m) |};
           wait_resume := ThreadRunning YieldExit [] (RegionEnd YieldExit []) env (ResumeLoop l FinishThread) |} /\
    collective_generation t = N.of_nat (G * S m + m).
Proof.
  intros G t w (lo & hi & s & n & o & next & env & l & B & I & F & -> & Gen & _ & Which) Site; cbn in Site.
  destruct Which as [(_ & _ & _ & Ne)|(-> & -> & ->)]; [contradiction|].
  rewrite firstn_all in Gen |- *. exists lo, hi, s, env, l; split; [exact B|split; [exact I|split; [exact F|split; [reflexivity|exact Gen]]]].
Qed.

Theorem grid_ok_aligned : forall state, grid_ok state -> grid_occurrences_aligned_at state.
Proof.
  intros state (_ & Sites & Threads) t u T U Wt; rewrite Sites in Wt |- *.
  pose proof (Threads t T) as Okt; unfold thread_ok in Okt; unfold grid_waitingb in Wt.
  destruct (collective_wait t) as [wt|] eqn:Waitt; [|discriminate]. apply grid_siteb_single in Wt.
  destruct (waiting_grid_site _ _ _ Okt Wt) as (lo & hi & s & envt & lt & Bt & It & Ft & -> & _).
  split.
  - intros Wu; unfold grid_waitingb in Wu; pose proof (Threads u U) as Oku; unfold thread_ok in Oku.
    destruct (collective_wait u) as [wu|] eqn:Waitu; [|discriminate]. apply grid_siteb_single in Wu.
    destruct (waiting_grid_site _ _ _ Oku Wu) as (lo' & hi' & s' & envu & lu & Bu & _ & Fu & -> & _).
    rewrite Bt in Bu; injection Bu as <- <- <-. cbn.
    destruct Ft as (_ & _ & _ & _ & _ & Nt & _ & St); destruct Fu as (_ & _ & _ & _ & _ & Nu & _ & Su).
    rewrite Nt, St, Nu, Su; reflexivity.
  - pose proof (Threads u U) as Oku; unfold thread_ok in Oku.
    destruct (collective_wait u) as [wu|]; [destruct Oku as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & Fin & x14); exact Fin|].
    unfold thread_finishedb; destruct Oku as [(_ & _ & [(e & ty & r & env & k & -> & _)|(env & vl & _ & _ & Tail)])|
      [(lo' & hi' & s' & j & e & ty & r & env & k & l & _ & _ & _ & -> & _)|
      [(lo' & hi' & s' & g & env & l & _ & _ & _ & _ & -> & _)|(lo' & hi' & s' & Bu & Done & [Fin|(env & ->)])]]];
      try reflexivity.
    + destruct Tail as [->|(vu & _ & _ & [->|(vs & _ & _ & ->)])]; reflexivity.
    + rewrite Bt in Bu; injection Bu as <- <- <-. unfold iteration in It; lia.
Qed.
(** ** One thread step keeps a thread in its place *)
Lemma bounds_of_values : forall vl vu vs tl zl tu zu ts zs,
  eval_scalar iw (persistent_lower_operation spec) [] = Returned vl ->
  eval_scalar iw (persistent_upper_operation spec) [] = Returned vu ->
  eval_scalar iw (persistent_step_operation spec) [] = Returned vs ->
  vl = Bits tl zl -> vu = Bits tu zu -> vs = Bits ts zs ->
  persistent_bounds = Some (signed_bits iw Index zl, signed_bits iw Index zu, signed_bits iw Index zs).
Proof. intros; subst; unfold persistent_bounds; rewrite H, H0, H1; reflexivity. Qed.

Lemma prologue_primitive : forall context e ty i next env env' memory memory', top_prologue e ty (RegionDo i next) env ->
  primitive_instruction i = true ->
  eval_instruction_in_context iw cfg context 0 no_nested_runner i env memory = Returned (env', memory') ->
  top_prologue e ty next env' \/ out_prologue e ty next env'.
Proof.
  intros context e ty i next env env' memory memory' (-> & -> & n & Bound & R) Prim Eval.
  destruct (prologue_at_shape n Bound) as (i' & Nth & Shape & Next).
  destruct (Nat.eqb_spec (S n) (length PL)) as [E|E]; rewrite Shape in R; injection R as <- ->.
  - right; split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
    rewrite length_prologue_list in E.
    destruct (prologue_nth n i Nth) as [(Lt & _)|(_ & ->)]; [lia|].
    destruct (eval_constant_instruction _ _ _ _ _ _ _ _ _ _ _ Eval) as (_ & v & Ev & Bind).
    exists v; split; [exact Ev|exact (proj1 (bind_fresh_spec _ _ _ _ Bind))].
  - left; split; [reflexivity|split; [reflexivity|]]; exists (S n); split; [lia|reflexivity].
Qed.
Lemma prologue_control_step : forall e ty i next env, top_prologue e ty (RegionDo i next) env ->
  primitive_instruction i = false -> instruction_barrier_sites i = [] /\ forall env', top_prologue e ty next env'.
Proof.
  intros e ty i next env (-> & -> & n & Bound & R) Prim.
  destruct (prologue_at_shape n Bound) as (i' & Nth & Shape & Next).
  destruct (prologue_nth n i' Nth) as [(Lt & Plain)|(_ & El)];
    [|rewrite Shape, El in R; injection R as Ei _; rewrite Ei in Prim; cbn in Prim; discriminate].
  pose proof length_prologue_list as LenPL.
  destruct (Nat.eqb_spec (S n) (length PL)) as [E|E]; [lia|]. rewrite Shape in R; injection R as <- ->.
  split; [exact (proj2 (plain_spec _ Plain))|].
  intros env'; split; [reflexivity|split; [reflexivity|]]; exists (S n); split; [lia|reflexivity].
Qed.
Lemma prologue_not_end : forall e ty kind ids env, ~ top_prologue e ty (RegionEnd kind ids) env.
Proof.
  intros e ty kind ids env (_ & _ & n & Bound & R).
  destruct (prologue_at_shape n Bound) as (i' & _ & Shape & _); rewrite Shape in R; discriminate.
Qed.

Lemma loop_primitive : forall j context e ty i next env env' memory memory', top_loop j e ty (RegionDo i next) env ->
  primitive_instruction i = true ->
  eval_instruction_in_context iw cfg context 0 no_nested_runner i env memory = Returned (env', memory') ->
  top_loop j e ty next env' \/ no_position e ty next env'.
Proof.
  intros j context e ty i next env env' memory memory' (-> & -> & n & Bound & R & J) Prim Eval.
  destruct (segment_at_shape n Bound) as [(i' & Lt & Nth & Shape)|(_ & Shape)]; rewrite Shape in R.
  - injection R as <- ->. left; repeat split; exists (S n); repeat split; [lia|].
    rewrite (barrier_count_firstn_succ _ _ _ Nth), J.
    destruct i; try (exfalso; eapply eval_barrier_unsupported; exact Eval); cbn; lia.
  - unfold grid_tail in R; injection R as Ei _; rewrite Ei in Eval. exfalso; eapply eval_barrier_unsupported; exact Eval.
Qed.
Lemma loop_control_step : forall j e ty i next env, top_loop j e ty (RegionDo i next) env ->
  primitive_instruction i = false -> instruction_barrier_sites i = [] /\ forall env', top_loop j e ty next env'.
Proof.
  intros j e ty i next env (-> & -> & n & Bound & R & J) Prim.
  destruct (segment_at_shape n Bound) as [(i' & Lt & Nth & Shape)|(_ & Shape)]; rewrite Shape in R.
  - injection R as <- ->. pose proof (segment_nth _ _ Nth) as Seg.
    destruct i; try discriminate; cbn [segment_instructionb] in Seg; destruct (plain_spec _ Seg) as [NotBarrier Free];
      (split; [exact Free|intros env'; repeat split; exists (S n); repeat split; [lia|];
       rewrite (barrier_count_firstn_succ _ _ _ Nth), J; cbn; lia]).
  - unfold grid_tail in R; injection R as Ei _; rewrite Ei in Prim; cbn in Prim; discriminate.
Qed.
Lemma loop_not_end : forall j e ty kind ids env, ~ top_loop j e ty (RegionEnd kind ids) env.
Proof.
  intros j e ty kind ids env (_ & _ & n & Bound & R & _).
  destruct (segment_at_shape n Bound) as [(i' & _ & _ & Shape)|(_ & Shape)]; rewrite Shape in R; discriminate.
Qed.

Lemma lookup_bound : forall env id v r, env id = Some (ScalarBinding v) -> lookup_scalar env id = Returned r -> r = v.
Proof. intros env id v r E L; unfold lookup_scalar in L; rewrite E in L; injection L as <-; reflexivity. Qed.

Lemma prologue_step : forall context c memory c' memory', prologue_control c ->
  step_thread iw cfg context c memory = Returned (c', memory') ->
  prologue_control c' \/
  (exists lo hi s env l, persistent_bounds = Some (lo, hi, s) /\ iteration lo hi s 0 /\ loop_frame_ok lo hi s 0 l /\
     c' = ThreadRunning YieldExit [] (persistent_loop_body spec) env (ResumeLoop l FinishThread)) \/
  (exists lo hi s env, persistent_bounds = Some (lo, hi, s) /\ (hi <= lo + Z.of_nat 0 * s)%Z /\
     c' = ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) env FinishThread).
Proof.
  intros context c memory c' memory' [(e & ty & r & env & k & -> & W)|Tail] Step.
  - left. destruct (within_step iw cfg top_prologue out_prologue FinishThread prologue_primitive prologue_control_step
      prologue_not_end context e ty r env k memory c' memory' W Step) as (e' & ty' & r' & env' & k' & -> & [W'|[-> O]]).
    + left; exists e', ty', r', env', k'; split; [reflexivity|exact W'].
    + right; destruct O as (-> & -> & -> & v & Ev & Env); exists env', v; repeat split; [exact Ev|exact Env|left; reflexivity].
  - destruct Tail as (env & vl & Evl & Envl & [->|(vu & Evu & Envu & [->|(vs & Evs & Envs & ->)])]).
    + apply step_thread_running in Step; unfold persistent_tail1 in Step.
      destruct (running_step_primitive _ _ _ _ _ _ _ _ _ _ _ _ Step eq_refl) as (env' & Eval & ->).
      destruct (eval_constant_instruction _ _ _ _ _ _ _ _ _ _ _ Eval) as (_ & v & Ev & Bind).
      destruct (bind_fresh_spec _ _ _ _ Bind) as [Here Keep].
      left; right; exists env', vl; split; [exact Evl|split; [exact (Keep _ _ Envl)|right]].
      exists v; split; [exact Ev|split; [exact Here|left; reflexivity]].
    + apply step_thread_running in Step; unfold persistent_tail2 in Step.
      destruct (running_step_primitive _ _ _ _ _ _ _ _ _ _ _ _ Step eq_refl) as (env' & Eval & ->).
      destruct (eval_constant_instruction _ _ _ _ _ _ _ _ _ _ _ Eval) as (_ & v & Ev & Bind).
      destruct (bind_fresh_spec _ _ _ _ Bind) as [Here Keep].
      left; right; exists env', vl; split; [exact Evl|split; [exact (Keep _ _ Envl)|right]].
      exists vu; split; [exact Evu|split; [exact (Keep _ _ Envu)|right]].
      exists v; split; [exact Ev|split; [exact Here|reflexivity]].
    + apply step_thread_running in Step; unfold persistent_tail3, persistent_loop in Step.
      destruct (running_step_for _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step) as (_ & vl' & vu' & vs' & values & L & U & S & I & Loop).
      rewrite (lookup_bound _ _ _ _ Envl L), (lookup_bound _ _ _ _ Envu U), (lookup_bound _ _ _ _ Envs S) in Loop.
      cbn in I; injection I as <-.
      destruct (begin_loop_spec _ _ _ _ _ _ _ _ _ _ _ _ Loop) as (tl & zl & tu & zu & ts & zs & El & Eu & Es & Pos & Enter).
      pose proof (bounds_of_values _ _ _ _ _ _ _ _ _ Evl Evu Evs El Eu Es) as B.
      destruct (enter_loop_spec _ _ _ _ _ _ _ _ _ _ _ _ Enter) as [[Lt [env' ->]]|[Ge [env' ->]]].
      * right; left. do 5 eexists; refine (conj B (conj _ (conj _ eq_refl))); [unfold iteration; lia|].
        unfold loop_frame_ok; cbn -[Z.mul Z.add Z.of_nat]; repeat split; lia.
      * right; right. do 4 eexists; split; [exact B|split; [lia|reflexivity]].
Qed.

Lemma thread_step_ok : forall G t t' context memory memory', thread_ok G t ->
  collective_wait t = None -> collective_wait t' = None -> collective_generation t' = collective_generation t ->
  step_thread iw cfg context (thread_state (collective_thread t)) memory =
    Returned (thread_state (collective_thread t'), memory') -> thread_ok G t'.
Proof.
  intros G t t' context memory memory' Ok Wait Wait' Gen Step; unfold thread_ok in *; rewrite Wait in Ok; rewrite Wait'.
  destruct Ok as [(-> & Gen0 & Pro)|[Run|[End|After]]].
  - destruct (prologue_step _ _ _ _ _ Pro Step) as [Pro'|[(lo & hi & s & env & l & B & I & F & E)|(lo & hi & s & env & B & Le & E)]].
    + left; split; [reflexivity|split; [congruence|exact Pro']].
    + right; left. exists lo, hi, s, 0, YieldExit, [], (persistent_loop_body spec), env, (ResumeLoop l FinishThread), l.
      refine (conj B (conj I (conj F (conj E (conj _ _))))).
      * constructor; split; [reflexivity|split; [reflexivity|]]; exists 0; repeat split; lia.
      * rewrite Gen, Gen0; reflexivity.
    + right; right; right; exists lo, hi, s; split; [exact B|split; [exact Le|right; exists env; exact E]].
  - destruct Run as (lo & hi & s & j & e & ty & r & env & k & l & B & I & F & State & W & GenR).
    rewrite State in Step.
    destruct (within_step iw cfg (top_loop j) no_position (ResumeLoop l FinishThread) (loop_primitive j) (loop_control_step j)
      (loop_not_end j) context e ty r env k memory _ memory' W Step) as (e' & ty' & r' & env' & k' & E & [W'|[_ []]]).
    right; left; exists lo, hi, s, j, e', ty', r', env', k', l; refine (conj B (conj I (conj F (conj E (conj W' _))))).
    congruence.
  - destruct End as (lo & hi & s & g & env & l & -> & B & I & F & State & GenE).
    rewrite State in Step; apply step_thread_running in Step.
    destruct (running_step_end _ _ _ _ _ _ _ _ _ _ _ _ Step) as (_ & values & Lookup & Resume). cbn in Lookup; injection Lookup as <-.
    cbn [resume_continuation] in Resume.
    destruct F as (Pe & Pt & Pr & Lt & Lr & Ln & Lu & Ls).
    destruct (enter_loop_spec _ _ _ _ _ _ _ _ _ _ _ _ Resume) as [[Less [env' E]]|[Ge [env' E]]].
    + right; left. rewrite Lt, Lr, Ln, Lu, Ls in E.
      set (l' := {| loop_parent := loop_parent l;
        loop_induction := loop_induction l; loop_arguments := loop_arguments l; loop_types := []; loop_region := persistent_loop_body spec;
        loop_next_index := (lo + (Z.of_nat g + 1) * s + s)%Z; loop_upper := hi; loop_step := s |}).
      exists lo, hi, s, 0, YieldExit, [], (persistent_loop_body spec), env', (ResumeLoop l' FinishThread), l'.
      refine (conj B (conj _ (conj _ (conj E (conj _ _))))).
      * unfold iteration; rewrite Lu, Ln in Less; lia.
      * unfold loop_frame_ok; cbn -[Z.mul Z.add Z.of_nat]; refine (conj Pe (conj Pt (conj Pr (conj eq_refl (conj eq_refl _)))));
          split; [lia|split; reflexivity].
      * constructor; split; [reflexivity|split; [reflexivity|]]; exists 0; repeat split; lia.
      * rewrite Gen, GenE; f_equal; lia.
    + right; right; right. exists lo, hi, s; split; [exact B|split; [rewrite Ln, Lu in Ge; lia|right]].
      rewrite Pe, Pt, Pr in E; exists env'; exact E.
  - destruct After as (lo & hi & s & B & Le & [Fin|(env & State)]).
    + rewrite Fin in Step; exfalso. unfold step_thread in Step.
      destruct (check_execution_context _ _) as [[]|reason| |reason|reason]; cbn [bind_execution] in Step; discriminate.
    + rewrite State in Step; apply step_thread_running in Step.
      destruct (running_step_end _ _ _ _ _ _ _ _ _ _ _ _ Step) as (_ & values & Lookup & Resume). cbn in Lookup; injection Lookup as <-.
      cbn in Resume; injection Resume as E.
      right; right; right; exists lo, hi, s; split; [exact B|split; [exact Le|left; symmetry; exact E]].
Qed.

(** ** Arrivals and releases *)
Lemma barrier_head : forall G t e ty o ops nx env k, thread_ok G t -> collective_wait t = None ->
  thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o ops) nx) env k ->
  exists lo hi s n l, persistent_bounds = Some (lo, hi, s) /\ iteration lo hi s G /\ loop_frame_ok lo hi s G l /\
    e = YieldExit /\ ty = [] /\ k = ResumeLoop l FinishThread /\ n <= length seg /\
    RegionDo (BarrierInstruction o ops) nx = segment_at spec n /\
    collective_generation t = N.of_nat (G * S m + barrier_count (firstn n seg)).
Proof.
  intros G t e ty o ops nx env k Ok Wait State; unfold thread_ok in Ok; rewrite Wait in Ok.
  destruct Ok as [(_ & _ & [(e' & ty' & r & env' & k' & E & W)|Tail])|[Run|[End|After]]].
  - rewrite State in E; injection E as <- <- <- <- <-. inversion W; subst.
    + destruct H as (_ & _ & n & Bound & R). destruct (prologue_at_shape n Bound) as (i & Nth & Shape & _).
      rewrite Shape in R; injection R as Ei _; subst i.
      destruct (prologue_nth _ _ Nth) as [(_ & Plain)|(_ & E')]; [cbn in Plain; discriminate|discriminate].
    + exfalso; eapply barrier_free_head; eassumption.
    + exfalso; eapply barrier_free_head; eassumption.
  - destruct Tail as (env' & vl & _ & _ & [E|(vu & _ & _ & [E|(vs & _ & _ & E)])]); rewrite State in E; discriminate.
  - destruct Run as (lo & hi & s & j & e' & ty' & r & env' & k' & l & B & I & F & E & W & Gen).
    rewrite State in E; injection E as <- <- <- <- <-. inversion W; subst.
    + destruct H as (-> & -> & n & Bound & R & ->). exists lo, hi, s, n, l.
      exact (conj B (conj I (conj F (conj eq_refl (conj eq_refl (conj eq_refl (conj Bound (conj R Gen)))))))).
    + exfalso; eapply barrier_free_head; eassumption.
    + exfalso; eapply barrier_free_head; eassumption.
  - destruct End as (lo & hi & s & g & env' & l & _ & _ & _ & _ & E & _); rewrite State in E; discriminate.
  - destruct After as (lo & hi & s & _ & _ & [E|(env' & E)]); rewrite State in E; discriminate.
Qed.

Definition arrived (t : barrier_thread) (o : barrier_operation) e ty nx env k : barrier_thread :=
  {| collective_thread := collective_thread t; collective_generation := collective_generation t;
     collective_wait := Some {| wait_occurrence := {| occurrence_site := barrier_site o;
       occurrence_loops := active_loop_indices k; occurrence_generation := collective_generation t |};
       wait_resume := ThreadRunning e ty nx env k |} |}.

Lemma arrival_ok : forall G t e ty o nx env k, thread_ok G t -> collective_wait t = None ->
  thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o []) nx) env k ->
  (barrier_declaration_check o = true \/ grid_barrier_declaration_check o = true) ->
  thread_ok G (arrived t o e ty nx env k).
Proof.
  intros G t e ty o nx env k Ok Wait State Decl.
  destruct (barrier_head _ _ _ _ _ _ _ _ _ Ok Wait State) as (lo & hi & s & n & l & B & I & F & -> & -> & -> & Bound & R & Gen).
  pose proof (proj1 (proj2 (proj2 check_parts))) as GridDecl.
  unfold thread_ok, arrived; cbn [collective_wait].
  destruct (segment_at_shape n Bound) as [(i & Lt & Nth & Shape)|(En & Shape)]; rewrite Shape in R.
  - injection R as Ei En; subst i nx. pose proof (segment_nth _ _ Nth) as Seg; cbn in Seg.
    apply andb_true_iff in Seg as [SegD Ne]; apply andb_true_iff in SegD as [BlockDecl _].
    apply negb_true_iff, N.eqb_neq in Ne.
    exists lo, hi, s, n, o, (segment_at spec (S n)), env, l.
    refine (conj B (conj I (conj F (conj _ (conj Gen (conj _ _)))))).
    + rewrite Gen; reflexivity.
    + unfold thread_finishedb; cbn [collective_thread]; rewrite State; reflexivity.
    + left; repeat split; assumption.
  - unfold grid_tail in R; injection R as Eo En'; subst o nx.
    destruct Decl as [Decl|_]; [rewrite (grid_barrier_not_block _ GridDecl) in Decl; discriminate|].
    exists lo, hi, s, n, (persistent_grid spec), (RegionEnd YieldExit []), env, l.
    refine (conj B (conj I (conj F (conj _ (conj Gen (conj _ _)))))).
    + rewrite Gen; reflexivity.
    + unfold thread_finishedb; cbn [collective_thread]; rewrite State; reflexivity.
    + right; repeat split; assumption.
Qed.
Lemma grid_arrival_not_segment : forall G t e ty o nx env k, thread_ok G t -> collective_wait t = None ->
  thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o []) nx) env k ->
  barrier_declaration_check o = true -> barrier_site o <> gsite.
Proof.
  intros G t e ty o nx env k Ok Wait State Decl.
  destruct (barrier_head _ _ _ _ _ _ _ _ _ Ok Wait State) as (lo & hi & s & n & l & _ & _ & _ & _ & _ & _ & Bound & R & _).
  destruct (segment_at_shape n Bound) as [(i & Lt & Nth & Shape)|(En & Shape)]; rewrite Shape in R.
  - injection R as Ei _; subst i. pose proof (segment_nth _ _ Nth) as Seg; cbn in Seg.
    apply andb_true_iff in Seg as [_ Ne]; apply negb_true_iff, N.eqb_neq in Ne; exact Ne.
  - unfold grid_tail in R; injection R as Eo _; subst o.
    rewrite (grid_barrier_not_block _ (proj1 (proj2 (proj2 check_parts)))) in Decl; discriminate.
Qed.

Lemma block_release_ok : forall G u w, thread_ok G u -> collective_wait u = Some w ->
  occurrence_site (wait_occurrence w) <> gsite ->
  thread_ok G {| collective_thread := {| thread_context := thread_context (collective_thread u);
    thread_state := wait_resume w |}; collective_generation := N.succ (collective_generation u); collective_wait := None |}.
Proof.
  intros G u w Ok Wait Site; unfold thread_ok in Ok; rewrite Wait in Ok.
  destruct Ok as (lo & hi & s & n & o & next & env & l & B & I & F & -> & Gen & _ & Which); cbn in Site.
  destruct Which as [(Lt & Nth & -> & Ne)|(_ & -> & _)]; [|contradiction (Site eq_refl)].
  unfold thread_ok; cbn [collective_wait wait_resume collective_thread thread_state collective_generation].
  right; left. exists lo, hi, s, (barrier_count (firstn (S n) seg)), YieldExit, [], (segment_at spec (S n)), env,
    (ResumeLoop l FinishThread), l.
  refine (conj B (conj I (conj F (conj eq_refl (conj _ _))))).
  - constructor; split; [reflexivity|split; [reflexivity|]]; exists (S n); split; [lia|split; reflexivity].
  - cbn [collective_generation]; rewrite Gen, (barrier_count_firstn_succ _ _ _ Nth).
    change (if barrier_instructionb (BarrierInstruction o []) then 1 else 0) with 1.
    rewrite <- Nat2N.inj_succ; f_equal; lia.
Qed.
Lemma grid_release_ok : forall G u w, thread_ok G u -> collective_wait u = Some w ->
  occurrence_site (wait_occurrence w) = gsite -> thread_ok (S G) (grid_release_thread u).
Proof.
  intros G u w Ok Wait Site; unfold thread_ok in Ok; rewrite Wait in Ok.
  destruct (waiting_grid_site _ _ _ Ok Site) as (lo & hi & s & env & l & B & I & F & -> & Gen).
  unfold grid_release_thread; rewrite Wait; unfold thread_ok; cbn [collective_wait wait_resume collective_thread thread_state
    collective_generation wait_resume].
  right; right; left. exists lo, hi, s, G, env, l.
  refine (conj eq_refl (conj B (conj I (conj F (conj eq_refl _))))). cbn [collective_generation].
  rewrite Gen, <- Nat2N.inj_succ; f_equal; lia.
Qed.

(** ** Actions *)
Lemma step_collective_cases : forall capabilities t memory next memory',
  step_collective_thread settings capabilities t memory = Returned (next, memory') -> collective_wait t = None /\
  ((exists e ty o nx env k, thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o []) nx) env k /\
     barrier_declaration_check o = true /\ next = arrived t o e ty nx env k) \/
   (collective_wait next = None /\ collective_generation next = collective_generation t /\ exists context,
     step_thread iw cfg context (thread_state (collective_thread t)) memory = Returned (thread_state (collective_thread next), memory'))).
Proof.
  intros capabilities t memory next memory' H; unfold step_collective_thread in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  destruct (collective_wait t) eqn:W; [discriminate|]. split; [reflexivity|].
  destruct (thread_state (collective_thread t)) as [e ty r env k|] eqn:State.
  - destruct r as [kind ids|i nx]; [|destruct i].
    all: try (cbn -[step_thread] in H;
      destruct (step_thread _ _ _ _ _) as [[c m']|r'| |r'|r'] eqn:Step; cbn [bind_execution] in H; try discriminate;
      injection H as <- <-; right; split; [reflexivity|split; [reflexivity|]]; eexists; cbn; exact Step).
    cbn -[step_thread] in H. destruct (barrier_capabilities_check capabilities && barrier_declaration_check operation) eqn:D;
      [|discriminate]. destruct operands; [|discriminate]. injection H as <- <-.
    left; exists e, ty, operation, nx, env, k; split; [reflexivity|split; [apply andb_true_iff in D; tauto|reflexivity]].
  - cbn -[step_thread] in H.
    destruct (step_thread _ _ _ _ _) as [[c m']|r'| |r'|r'] eqn:Step; cbn [bind_execution] in H; try discriminate.
    injection H as <- <-; right; split; [reflexivity|split; [reflexivity|]]; eexists; cbn; exact Step.
Qed.
Lemma grid_arrive_cases : forall t next, grid_arrive settings t = Some next -> collective_wait t = None /\
  exists e ty o nx env k, thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o []) nx) env k /\
    grid_barrier_declaration_check o = true /\ next = arrived t o e ty nx env k.
Proof.
  intros t next H; unfold grid_arrive in H; destruct (collective_wait t) eqn:W; [discriminate|]; split; [reflexivity|].
  destruct (thread_state (collective_thread t)) as [e ty r env k|]; [|discriminate].
  destruct r as [|i nx]; [discriminate|]. destruct i; try discriminate. destruct operands; [|discriminate].
  destruct (grid_barrier_declaration_check operation) eqn:G; [|discriminate].
  destruct (check_bound_launch_context _ _ _); try discriminate. injection H as <-.
  exists e, ty, operation, nx, env, k; split; [reflexivity|split; [exact G|reflexivity]].
Qed.

Theorem grid_step_ok : forall action s s', grid_ok s -> grid_step action s = Returned s' -> grid_ok s'.
Proof.
  intros action s s' (Settings & Sites & Threads) H. destruct action as [index|index|]; cbn [grid_step] in H.
  - unfold advance_grid in H. destruct (nth_error (collective_threads (grid_collective s)) index) as [t|] eqn:Nth; [|discriminate].
    pose proof (Threads t (nth_error_In _ _ Nth)) as Okt.
    destruct (grid_arrive (collective_settings (grid_collective s)) t) as [next|] eqn:Arrive.
    + injection H as <-. split; [exact Settings|split; [exact Sites|]]. cbn. intros u Mem.
      destruct (in_replace_collective _ _ _ _ Mem) as [->|Old]; [|exact (Threads u Old)].
      rewrite Settings in Arrive. destruct (grid_arrive_cases _ _ Arrive) as (Wait & e & ty & o & nx & env & k & State & Decl & ->).
      exact (arrival_ok _ _ _ _ _ _ _ _ Okt Wait State (or_intror Decl)).
    + destruct (advance_collective index (grid_collective s)) as [c'|r| |r|r] eqn:Adv; cbn [bind_execution] in H; try discriminate.
      injection H as <-. unfold advance_collective in Adv; rewrite Nth in Adv.
      destruct (step_collective_thread _ _ t _) as [[next memory']|r| |r|r] eqn:Step; cbn [bind_execution] in Adv; try discriminate.
      injection Adv as <-. split; [exact Settings|split; [exact Sites|]]. cbn. intros u Mem.
      destruct (in_replace_collective _ _ _ _ Mem) as [->|Old]; [|exact (Threads u Old)].
      rewrite Settings in Step.
      destruct (step_collective_cases _ _ _ _ _ Step) as [Wait [(e & ty & o & nx & env & k & State & Decl & ->)|(Wait' & Gen & context & Run)]].
      * exact (arrival_ok _ _ _ _ _ _ _ _ Okt Wait State (or_introl Decl)).
      * exact (thread_step_ok _ _ _ _ _ _ Okt Wait Wait' Gen Run).
  - unfold release_block_grid in H. destruct (nth_error (collective_threads (grid_collective s)) index) as [t|] eqn:Nth; [|discriminate].
    destruct (grid_waitingb (grid_sites s) t) eqn:GW; [discriminate|].
    destruct (release_block index (grid_collective s)) as [c'|r| |r|r] eqn:Rel; cbn [bind_execution] in H; try discriminate.
    injection H as <-. unfold release_block in Rel; rewrite Nth in Rel.
    destruct (collective_wait t) as [w|] eqn:Wt; [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (forallb _ _) eqn:All; [|discriminate]. injection Rel as <-.
    split; [exact Settings|split; [exact Sites|]]. cbn. intros u Mem. apply in_map_iff in Mem as (u0 & <- & Mem).
    unfold release_thread. destruct (N.eqb _ _) eqn:Bu; [|exact (Threads u0 Mem)].
    destruct (collective_wait u0) as [w0|] eqn:Wu; [|exact (Threads u0 Mem)].
    assert (Part : In u0 (block_participants (block_of_thread t) (collective_threads (grid_collective s))))
      by (apply filter_In; split; assumption).
    destruct (waiting_matches_sound _ _ (proj1 (forallb_forall _ _) All u0 Part)) as (w' & Wu' & Occ & _).
    rewrite Wu in Wu'; injection Wu' as <-.
    apply (block_release_ok _ _ _ (Threads u0 Mem) Wu). rewrite Occ.
    unfold grid_waitingb in GW; rewrite Wt, Sites in GW. intros E; rewrite (proj2 (grid_siteb_single _) E) in GW; discriminate.
  - unfold release_grid in H. destruct (collective_threads (grid_collective s)) as [|first rest] eqn:Ths; [discriminate|].
    destruct (collective_wait first) as [w|] eqn:Wf; [|discriminate].
    destruct (grid_siteb (grid_sites s) _) eqn:Site; [|discriminate].
    destruct (forallb _ _) eqn:All; [|discriminate]. injection H as <-.
    split; [exact Settings|split; [exact Sites|]]. cbn [grid_collective grid_publications collective_threads with_collective length].
    intros u Mem. change (In u (map grid_release_thread (first :: rest))) in Mem.
    apply in_map_iff in Mem as (u0 & <- & Mem).
    destruct (waiting_matches_sound _ _ (proj1 (forallb_forall _ _) All u0 Mem)) as (w0 & Wu & Occ & _).
    apply (grid_release_ok _ _ _ (Threads u0 Mem) Wu). rewrite Occ.
    rewrite Sites in Site; exact (proj1 (grid_siteb_single _) Site).
Qed.

Theorem run_grid_ok : forall schedule s s', grid_ok s -> run_grid_schedule schedule s = Returned s' -> grid_ok s'.
Proof.
  induction schedule as [|action rest IH]; intros s s' Ok Run; cbn in Run; [injection Run as <-; exact Ok|].
  destruct (grid_step action s) as [mid|r| |r|r] eqn:Step; cbn [bind_execution] in Run; try discriminate.
  exact (IH _ _ (grid_step_ok _ _ _ Ok Step) Run).
Qed.

Theorem initialize_grid_ok : forall capabilities participants init s,
  initialize_grid settings capabilities (persistent_body spec) participants init = Returned s -> grid_ok s.
Proof.
  intros capabilities participants init s H; unfold initialize_grid in H.
  destruct (_ && _ && _); [|discriminate].
  destruct (initialize_interleaving _ _ _) as [initial|r| |r|r] eqn:Init; cbn [bind_execution] in H; try discriminate.
  destruct (full_blocksb _ _); [|discriminate]. injection H as <-.
  split; [reflexivity|split; [exact (proj2 (proj2 (proj2 check_parts)))|]].
  unfold initialize_interleaving in Init.
  destruct (check_launch _ _) as [[]|r| |r|r]; cbn [bind_execution] in Init; try discriminate.
  destruct (check_pool _ _) as [[]|r| |r|r]; cbn [bind_execution] in Init; try discriminate.
  destruct (owners_distinctb _); [|discriminate]. injection Init as <-.
  cbn [grid_collective collective_threads machine_threads grid_publications length]. intros t Mem.
  apply in_map_iff in Mem as (pt & <- & Mem); apply in_map_iff in Mem as (seed & <- & Mem);
    apply in_map_iff in Mem as (p & <- & _).
  unfold thread_ok; cbn. left; split; [reflexivity|split; [reflexivity|left]].
  exists ReturnExit, [], (persistent_body spec), (participant_environment p), FinishThread; split; [reflexivity|].
  constructor; split; [reflexivity|split; [reflexivity|]]. exists 0; split; [rewrite length_prologue_list; lia|reflexivity].
Qed.
End Invariant.

(** ** The gate *)
Theorem grid_occurrences_aligned_structure : forall spec l init, persistent_spec_check spec = true ->
  grid_launch_body l = persistent_body spec -> grid_occurrences_aligned l init.
Proof.
  intros spec l init Check Body initial Init state [schedule Run].
  unfold grid_launch_initial in Init; rewrite Body in Init.
  exact (grid_ok_aligned spec (grid_launch_settings l) state
    (run_grid_ok spec _ Check _ _ _ (initialize_grid_ok spec _ Check _ _ _ _ Init) Run)).
Qed.

(** The runtime contract of a cooperative launch is [Kcert.Spec.target.GridBarrier.grid_runtime_contract]
    (moved there unchanged on 2026-11-18 so the trusted grid outcome can name it); re-exported here (the record name as a constant equal to it, so the audit entry
    [GridStructure.grid_runtime_contract] still resolves; its constructor and fields as notations). *)
Definition grid_runtime_contract := Kcert.Spec.target.GridBarrier.grid_runtime_contract.
Notation Build_grid_runtime_contract := Kcert.Spec.target.GridBarrier.Build_grid_runtime_contract (only parsing).
Notation contract_grid_y := Kcert.Spec.target.GridBarrier.contract_grid_y (only parsing).
Notation contract_grid_z := Kcert.Spec.target.GridBarrier.contract_grid_z (only parsing).
Notation contract_block_y := Kcert.Spec.target.GridBarrier.contract_block_y (only parsing).
Notation contract_block_z := Kcert.Spec.target.GridBarrier.contract_block_z (only parsing).
Notation contract_blocks := Kcert.Spec.target.GridBarrier.contract_blocks (only parsing).
Notation contract_full_grid := Kcert.Spec.target.GridBarrier.contract_full_grid (only parsing).
Notation contract_counter_zero := Kcert.Spec.target.GridBarrier.contract_counter_zero (only parsing).
Notation contract_counter_aligned := Kcert.Spec.target.GridBarrier.contract_counter_aligned (only parsing).
Notation contract_counter_separated := Kcert.Spec.target.GridBarrier.contract_counter_separated (only parsing).

(** [grid_structure_launch_ok]: every kernel of the persistent shape, launched under the runtime contract,
    meets [grid_barrier_launch_ok], the hypothesis of [grid_barrier_conformance]. *)
Theorem grid_structure_launch_ok : forall spec l init, persistent_spec_check spec = true ->
  grid_launch_body l = persistent_body spec -> grid_runtime_contract l init -> grid_barrier_launch_ok l init.
Proof.
  intros spec l init Check Body Contract; destruct Contract as [Cy Cz Cby Cbz Cb Cf C0 Ca Cs].
  exact (conj Cy (conj Cz (conj Cby (conj Cbz (conj Cb (conj Cf
    (conj C0 (conj Ca (conj Cs
      (grid_occurrences_aligned_structure spec l init Check Body)))))))))).

Qed.
