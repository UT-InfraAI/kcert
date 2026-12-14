(** * The phases of a persistent grid kernel are collective launches

    A persistent kernel ([persistent_body], [analyses/grid/GridStructure.v]) runs its segment once per loop
    iteration, each iteration ending with the grid barrier. Phase [G] of the grid run (iteration [G]) is simulated
    by the ordinary collective launch [phase_body G]:

        prologue; lower = c_lo; upper = c_hi; step = c_st;   (the grid kernel's own instructions)
        t = c_G;                                             ([phase_op G] evaluates to lo + G * step)
        segment;
        return

    The two run the same instructions on the same environments and the same memory. A grid thread in iteration
    [G] at segment position [n] corresponds to the phase thread at the same position ([segment_top]); the grid
    kernel's loop frame ([phase_base]) corresponds to the phase launch's [FinishThread]; arriving at the grid
    barrier corresponds to finishing. In phase 0 the prologue runs in lock step on both sides ([prologue_top]).
    In a later phase the grid thread resumes its loop frame, whose environment holds the prologue's values from
    phase 0, while the phase thread has already rerun its prologue from the phase-start memory: both then hold the
    environment [Ep i] (a hypothesis the kernel discharges from its own phase-0 run and the read-only words the
    prologue loads).

    [phase_rel] relates a grid state of phase [G] to a phase-launch state: same memory, same settings, each thread
    related by [thread_rel], block-barrier generations shifted by a uniform offset. Each grid action other than the
    grid release corresponds to exactly one phase-launch action and conversely ([phase_forward],
    [phase_backward]); related states make the same memory accesses ([phase_frontier]). *)

From Stdlib Require Import Strings.String Lists.List NArith.NArith ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR RuntimeStructured.
From Kcert.Spec.target Require Import Launch Barrier GridBarrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier GridRelease Trace
  OperationalFork AccessEvents Progress.
From Kcert.Analyses Require Import grid.GridStructure grid.GridConfluence grid.GridPhaseFrames phases.PhaseRun.
Import ListNotations.
Open Scope list_scope.

Section Phases.
Variables (spec : persistent_spec) (settings : interleaving_settings) (capabilities : barrier_capabilities).
Hypothesis Check : persistent_spec_check spec = true.
Local Open Scope nat_scope.
Local Notation iw := (launch_index_width (settings_limits settings)).
Local Notation cfg := (settings_memory settings).
Local Notation seg := (persistent_segment spec).
Local Notation gsite := (barrier_site (persistent_grid spec)).
Local Notation PL := (prologue_list spec).
Local Notation lower := (persistent_lower spec).
Local Notation upper := (persistent_upper spec).
Local Notation step := (persistent_step spec).
Local Notation ind := (persistent_induction spec).

(** The loop bounds, the phase constants and the prologue environments. *)
Variables (lo hi s : Z) (phase_op : nat -> scalar_operation) (Ep : nat -> runtime_environment).
Hypothesis Bounds : persistent_bounds spec settings = Some (lo, hi, s).
(** The trip count, the overflow check of the induction update, the phase constants, and the loop-entry checks. *)
Variables (trip : nat) (vl vu vs : scalar_value).
Hypothesis Trip : forall G, G < trip <-> (lo + Z.of_nat G * s < hi)%Z.
Hypothesis Range : forall G, G < trip -> signed_index_rangeb iw (lo + (Z.of_nat G + 1) * s)%Z = true.
Hypothesis PhaseOp : forall G, eval_scalar iw (phase_op G) [] = Returned (make_bits iw Index (lo + Z.of_nat G * s)%Z).
Hypothesis EvalLower : eval_scalar iw (persistent_lower_operation spec) [] = Returned vl.
Hypothesis EvalUpper : eval_scalar iw (persistent_upper_operation spec) [] = Returned vu.
Hypothesis EvalStep : eval_scalar iw (persistent_step_operation spec) [] = Returned vs.
Hypothesis ArgsCheck : scalar_arguments_check iw [Index; Index; Index] [vl; vu; vs] = true.
Hypothesis StepPositive : (0 < s)%Z.
Definition bounds_bound (env : runtime_environment) : Prop :=
  env lower = Some (ScalarBinding vl) /\ env upper = Some (ScalarBinding vu) /\ env step = Some (ScalarBinding vs).

(** ** The phase launch *)
Definition step_tail := RegionEnd ReturnExit [].
Definition step_at (n : nat) := fold_right RegionDo step_tail (skipn n seg).
Definition phase_instruction (G : nat) := ScalarInstruction ind (phase_op G) [].
Definition phase_tail3 (G : nat) := RegionDo (phase_instruction G) (step_at 0).
Definition phase_tail2 (G : nat) :=
  RegionDo (ScalarInstruction step (persistent_step_operation spec) []) (phase_tail3 G).
Definition phase_tail1 (G : nat) :=
  RegionDo (ScalarInstruction upper (persistent_upper_operation spec) []) (phase_tail2 G).
Definition phase_at (G n : nat) := fold_right RegionDo (phase_tail1 G) (skipn n PL).
Definition phase_body (G : nat) := phase_at G 0.

(** The grid kernel's loop frame of iteration [G], over the prologue environment [env]. *)
Definition phase_parent (env : runtime_environment) :=
  {| resume_exit := ReturnExit; resume_types := []; resume_results := []; resume_region := RegionEnd ReturnExit [];
     resume_environment := env |}.
Definition phase_frame (G : nat) (env : runtime_environment) :=
  {| loop_parent := phase_parent env; loop_induction := ind; loop_arguments := []; loop_types := [];
     loop_region := persistent_loop_body spec; loop_next_index := (lo + (Z.of_nat G + 1) * s)%Z; loop_upper := hi;
     loop_step := s |}.
Definition phase_base (G : nat) (env : runtime_environment) := ResumeLoop (phase_frame G env) FinishThread.

(** ** Corresponding positions *)
Definition prologue_top (G : nat) : top_relation := fun e ty r e' ty' r' =>
  e = ReturnExit /\ ty = [] /\ e' = ReturnExit /\ ty' = [] /\
  ((exists n, n < length PL /\ r = prologue_at spec n /\ r' = phase_at G n) \/
   (r = persistent_tail1 spec /\ r' = phase_tail1 G) \/ (r = persistent_tail2 spec /\ r' = phase_tail2 G) \/
   (r = persistent_tail3 spec /\ r' = phase_tail3 G)).
Definition segment_top : top_relation := fun e ty r e' ty' r' =>
  e = YieldExit /\ ty = [] /\ e' = ReturnExit /\ ty' = [] /\
  exists n, n <= length seg /\ r = segment_at spec n /\ r' = step_at n.

Definition thread_rel (G : nat) (off : N) (E : runtime_environment) (t u : barrier_thread) : Prop :=
  thread_context (collective_thread t) = thread_context (collective_thread u) /\
  collective_generation t = (off + collective_generation u)%N /\
  match collective_wait t, collective_wait u with
  | None, None =>
      (G = 0 /\ control_rel (prologue_top 0) FinishThread FinishThread
         (thread_state (collective_thread t)) (thread_state (collective_thread u))) \/
      (0 < G /\ (exists env, thread_state (collective_thread t) =
          ThreadRunning YieldExit [] (RegionEnd YieldExit []) env (phase_base (G - 1) E)) /\
       thread_state (collective_thread u) = ThreadRunning ReturnExit [] (phase_tail3 G) E FinishThread /\
       collective_generation u = 0%N) \/
      control_rel segment_top (phase_base G E) FinishThread
        (thread_state (collective_thread t)) (thread_state (collective_thread u))
  | Some wt, None =>
      thread_state (collective_thread u) = ThreadFinished /\
      occurrence_site (wait_occurrence wt) = gsite /\
      occurrence_loops (wait_occurrence wt) = active_loop_indices (phase_base G E) /\
      occurrence_generation (wait_occurrence wt) = collective_generation t /\
      exists env, wait_resume wt = ThreadRunning YieldExit [] (RegionEnd YieldExit []) env (phase_base G E)
  | Some wt, Some wu =>
      occurrence_site (wait_occurrence wt) = occurrence_site (wait_occurrence wu) /\
      occurrence_site (wait_occurrence wu) <> gsite /\
      occurrence_loops (wait_occurrence wt) = active_loop_indices (phase_base G E) /\
      occurrence_loops (wait_occurrence wu) = [] /\
      occurrence_generation (wait_occurrence wt) = (off + occurrence_generation (wait_occurrence wu))%N /\
      exists env n, n <= length seg /\
        wait_resume wt = ThreadRunning YieldExit [] (segment_at spec n) env (phase_base G E) /\
        wait_resume wu = ThreadRunning ReturnExit [] (step_at n) env FinishThread
  | None, Some _ => False
  end.

Definition phase_rel (G : nat) (off : N) (st : grid_state) (c : barrier_state) : Prop :=
  collective_settings (grid_collective st) = settings /\ collective_capabilities (grid_collective st) = capabilities /\
  collective_settings c = settings /\ collective_capabilities c = capabilities /\
  grid_sites st = [gsite] /\
  collective_memory (grid_collective st) = collective_memory c /\
  length (collective_threads (grid_collective st)) = length (collective_threads c) /\
  forall i t u, nth_error (collective_threads (grid_collective st)) i = Some t ->
    nth_error (collective_threads c) i = Some u -> thread_rel G off (Ep i) t u.

(** ** Shapes of corresponding positions *)
Lemma step_at_shape : forall n, n <= length seg ->
  (exists i, n < length seg /\ nth_error seg n = Some i /\ step_at n = RegionDo i (step_at (S n))) \/
  (n = length seg /\ step_at n = step_tail).
Proof.
  intros n Bound; destruct (Nat.lt_ge_cases n (length seg)) as [Lt|Ge].
  - left; destruct (skipn_cons_nth _ _ _ Lt) as (i & Nth & Skip); exists i; repeat split; [exact Lt|exact Nth|].
    unfold step_at; rewrite Skip; reflexivity.
  - right; assert (n = length seg) as -> by lia; split; [reflexivity|]. unfold step_at; rewrite skipn_length_nil; reflexivity.
Qed.
Lemma phase_at_shape : forall G n, n < length PL -> exists i, nth_error PL n = Some i /\
  phase_at G n = RegionDo i (if Nat.eqb (S n) (length PL) then phase_tail1 G else phase_at G (S n)).
Proof.
  intros G n Bound; destruct (skipn_cons_nth _ _ _ Bound) as (i & Nth & Skip); exists i; split; [exact Nth|].
  unfold phase_at at 1; rewrite Skip; cbn [fold_right]; f_equal.
  destruct (Nat.eqb_spec (S n) (length PL)) as [E|E]; [|reflexivity].
  unfold phase_at; rewrite E, skipn_length_nil; reflexivity.
Qed.

(** Segment positions: a block barrier, the grid barrier against [return], or the same plain instruction. *)
Lemma segment_top_cases : forall e ty r e' ty' r', segment_top e ty r e' ty' r' ->
  e = YieldExit /\ ty = [] /\ e' = ReturnExit /\ ty' = [] /\
  ((exists n o, n < length seg /\ nth_error seg n = Some (BarrierInstruction o []) /\ barrier_declaration_check o = true /\
      barrier_site o <> gsite /\ r = RegionDo (BarrierInstruction o []) (segment_at spec (S n)) /\
      r' = RegionDo (BarrierInstruction o []) (step_at (S n))) \/
   (r = grid_tail spec /\ r' = step_tail) \/
   top_generic segment_top e ty r e' ty' r').
Proof.
  intros e ty r e' ty' r' (-> & -> & -> & -> & n & Bound & -> & ->).
  do 4 (split; [reflexivity|]).
  destruct (segment_at_shape spec n Bound) as [(i & Lt & Nth & Shape)|(Eq & Shape)].
  - destruct (step_at_shape n Bound) as [(i' & _ & Nth' & Shape')|(Eq & _)]; [|lia].
    rewrite Nth in Nth'; injection Nth' as <-.
    pose proof (segment_nth spec Check n i Nth) as Seg.
    rewrite Shape, Shape'.
    destruct (barrier_instructionb i) eqn:IsBarrier.
    + destruct i; try discriminate IsBarrier.
      cbn [segment_instructionb] in Seg; apply andb_true_iff in Seg as [Seg Site]; apply andb_true_iff in Seg as [Decl Ops].
      destruct operands; [|discriminate].
      left; exists n, operation; split; [exact Lt|split; [exact Nth|split; [exact Decl|split; [|split; reflexivity]]]].
      apply negb_true_iff, N.eqb_neq in Site; exact Site.
    + assert (Plain : plain_instructionb i = true) by (destruct i; try discriminate IsBarrier; exact Seg).
      right; right; do 3 eexists; split; [reflexivity|split; [reflexivity|]].
      destruct (plain_spec _ Plain) as [Nb Free]; split; [exact Nb|split; [exact Free|]].
      do 4 (split; [reflexivity|]); exists (S n); split; [lia|split; reflexivity].
  - destruct (step_at_shape n Bound) as [(i' & Lt & _)|(_ & Shape')]; [lia|].
    rewrite Shape, Shape'; right; left; split; reflexivity.
Qed.

Lemma prologue_top_cases : forall G e ty r e' ty' r', prologue_top G e ty r e' ty' r' ->
  e = ReturnExit /\ ty = [] /\ e' = ReturnExit /\ ty' = [] /\
  ((r = persistent_tail3 spec /\ r' = phase_tail3 G) \/ top_generic (prologue_top G) e ty r e' ty' r').
Proof.
  intros G e ty r e' ty' r' (-> & -> & -> & -> & Pos).
  do 4 (split; [reflexivity|]).
  destruct Pos as [(n & Bound & -> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
  - right. destruct (prologue_at_shape spec n Bound) as (i & Nth & Shape & _).
    destruct (phase_at_shape G n Bound) as (i' & Nth' & Shape'). rewrite Nth in Nth'; injection Nth' as <-.
    rewrite Shape, Shape'. do 3 eexists; split; [reflexivity|split; [reflexivity|]].
    assert (Plain : plain_instructionb i = true).
    { destruct (prologue_nth spec Check n i Nth) as [(_ & P)|(_ & ->)]; [exact P|reflexivity]. }
    destruct (plain_spec _ Plain) as [Nb Free]; split; [exact Nb|split; [exact Free|]].
    do 4 (split; [reflexivity|]).
    destruct (Nat.eqb_spec (S n) (length PL)) as [E|E].
    + right; left; split; reflexivity.
    + left; exists (S n); split; [lia|split; reflexivity].
  - right; do 3 eexists; split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
    do 4 (split; [reflexivity|]); right; right; left; split; reflexivity.
  - right; do 3 eexists; split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
    do 4 (split; [reflexivity|]); right; right; right; split; reflexivity.
  - left; split; reflexivity.
Qed.

(** ** Collective thread steps by head *)
Definition barrier_headb (c : thread_control) : bool :=
  match c with ThreadRunning _ _ (RegionDo (BarrierInstruction _ _) _) _ _ => true | _ => false end.
Definition advance_thread (t : barrier_thread) (c : thread_control) : barrier_thread :=
  {| collective_thread := {| thread_context := thread_context (collective_thread t); thread_state := c |};
     collective_generation := collective_generation t; collective_wait := None |}.
Definition arrived_thread (t : barrier_thread) (o : barrier_operation) e ty next env k : barrier_thread :=
  {| collective_thread := collective_thread t; collective_generation := collective_generation t;
     collective_wait := Some {| wait_occurrence := {| occurrence_site := barrier_site o;
       occurrence_loops := active_loop_indices k; occurrence_generation := collective_generation t |};
       wait_resume := ThreadRunning e ty next env k |} |}.
Local Notation pctx t := (PhysicalContext (settings_limits settings) (thread_context (collective_thread t))).
Local Notation bound_ok t := (check_bound_launch_context (settings_limits settings) (settings_shape settings)
  (thread_context (collective_thread t)) = Returned tt).

Lemma step_collective_plain_spec : forall t m t1 m1, barrier_headb (thread_state (collective_thread t)) = false ->
  step_collective_thread settings capabilities t m = Returned (t1, m1) ->
  bound_ok t /\ collective_wait t = None /\ exists c, step_thread iw cfg (pctx t) (thread_state (collective_thread t)) m =
    Returned (c, m1) /\ t1 = advance_thread t c.
Proof.
  intros t m t1 m1 Hb H; unfold step_collective_thread in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  destruct (collective_wait t); [discriminate|].
  split; [reflexivity|split; [reflexivity|]].
  destruct (thread_state (collective_thread t)) as [e ty [kind ids|[] next] env k|] eqn:St;
    try discriminate Hb;
    (destruct (step_thread _ _ _ _ _) as [[c m2]|r| |r|r] eqn:E; cbn [bind_execution] in H; try discriminate;
     injection H as <- <-; exists c; split; reflexivity).
Qed.
Lemma step_collective_plain_intro : forall t m c m1, barrier_headb (thread_state (collective_thread t)) = false ->
  bound_ok t -> collective_wait t = None ->
  step_thread iw cfg (pctx t) (thread_state (collective_thread t)) m = Returned (c, m1) ->
  step_collective_thread settings capabilities t m = Returned (advance_thread t c, m1).
Proof.
  intros t m c m1 Hb Hc Hw H; unfold step_collective_thread; rewrite Hc; cbn [bind_execution]; rewrite Hw.
  destruct (thread_state (collective_thread t)) as [e ty [kind ids|[] next] env k|] eqn:St;
    try discriminate Hb; rewrite H; reflexivity.
Qed.
Lemma step_collective_barrier_spec : forall t m t1 m1 e ty o ops next env k,
  thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o ops) next) env k ->
  step_collective_thread settings capabilities t m = Returned (t1, m1) ->
  bound_ok t /\ collective_wait t = None /\ barrier_capabilities_check capabilities = true /\
  barrier_declaration_check o = true /\ ops = [] /\ m1 = m /\ t1 = arrived_thread t o e ty next env k.
Proof.
  intros t m t1 m1 e ty o ops next env k Hs H; unfold step_collective_thread in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  destruct (collective_wait t); [discriminate|]. rewrite Hs in H.
  destruct (barrier_capabilities_check capabilities) eqn:Cap; [|discriminate].
  destruct (barrier_declaration_check o) eqn:Decl; [|discriminate].
  destruct ops; [|discriminate]. injection H as <- <-. repeat split; reflexivity.
Qed.
Lemma step_collective_barrier_intro : forall t m e ty o next env k,
  thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o []) next) env k ->
  bound_ok t -> collective_wait t = None -> barrier_capabilities_check capabilities = true ->
  barrier_declaration_check o = true ->
  step_collective_thread settings capabilities t m = Returned (arrived_thread t o e ty next env k, m).
Proof.
  intros t m e ty o next env k Hs Hc Hw Cap Decl; unfold step_collective_thread; rewrite Hc; cbn [bind_execution].
  rewrite Hw, Hs, Cap, Decl; reflexivity.
Qed.
Lemma step_thread_plain_head : forall context c m out, step_thread iw cfg context c m = Returned out ->
  barrier_headb c = false.
Proof.
  intros context c m out H. destruct c as [e ty [kind ids|i next] env k|]; try reflexivity.
  destruct i; try reflexivity. exfalso.
  rewrite step_thread_do in H by exact (step_thread_context _ _ _ _ _ _ H).
  destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[env' m']|r| |r|r] eqn:E; cbn in H; try discriminate.
  exact (eval_barrier_unsupported _ _ _ _ _ _ _ _ _ _ E).
Qed.
Lemma barrier_access : forall context e ty o ops next env k m,
  thread_access iw cfg context (ThreadRunning e ty (RegionDo (BarrierInstruction o ops) next) env k) m = Returned None.
Proof. reflexivity. Qed.

(** ** Barrier-free positions *)
Lemma fold_sites : forall (l : list structured_instruction) r,
  region_barrier_sites (fold_right RegionDo r l) = flat_map instruction_barrier_sites l ++ region_barrier_sites r.
Proof. intros l r; induction l as [|i l IH]; [reflexivity|cbn [fold_right flat_map region_barrier_sites]; rewrite IH, app_assoc; reflexivity]. Qed.
Lemma segment_at_not_free : forall n, ~ region_barrier_free (segment_at spec n).
Proof.
  intros n H; unfold region_barrier_free, segment_at in H; rewrite fold_sites in H.
  apply app_eq_nil in H as [_ H]; cbn in H; discriminate.
Qed.
Lemma tail3_not_free : ~ region_barrier_free (persistent_tail3 spec).
Proof.
  intros H; unfold region_barrier_free in H; cbn [persistent_tail3 region_barrier_sites] in H.
  apply app_eq_nil in H as [H _]. exact (segment_at_not_free 0 H).
Qed.
Lemma barrier_head_not_free : forall o ops next, ~ region_barrier_free (RegionDo (BarrierInstruction o ops) next).
Proof. intros o ops next H; unfold region_barrier_free in H; cbn in H; discriminate. Qed.

(** A related position whose region starts with a barrier is a top-level position. *)
Lemma frames_barrier_top : forall top lb rb e ty o ops next e' ty' r' env k k',
  frames_rel top lb rb e ty (RegionDo (BarrierInstruction o ops) next) e' ty' r' env k k' ->
  k = lb /\ k' = rb /\ top e ty (RegionDo (BarrierInstruction o ops) next) e' ty' r'.
Proof.
  intros top lb rb e ty o ops next e' ty' r' env k k' H; inversion H; subst;
    [auto|exfalso; eapply barrier_head_not_free; eassumption|exfalso; eapply barrier_head_not_free; eassumption].
Qed.

(** Splitting a related position: special top-level, or one where [frames_step] applies. One of the two bases
    is [FinishThread], which no nested position has. *)
Lemma frames_split : forall (top : top_relation) (special : top_relation) lb rb e ty r e' ty' r' env k k',
  lb = FinishThread \/ rb = FinishThread ->
  (forall e ty r e' ty' r', top e ty r e' ty' r' -> special e ty r e' ty' r' \/ top_generic top e ty r e' ty' r') ->
  frames_rel top lb rb e ty r e' ty' r' env k k' ->
  (k = lb /\ k' = rb /\ special e ty r e' ty' r') \/
  (top e ty r e' ty' r' -> k = lb -> k' = rb -> top_generic top e ty r e' ty' r').
Proof.
  intros top special lb rb e ty r e' ty' r' env k k' Fin Cases H; destruct H as [e ty r e' ty' r' env Top|e ty r env p k p' k' Free|
    e ty r env l k l' k' Free].
  - destruct (Cases _ _ _ _ _ _ Top) as [Sp|Gen]; [left; auto|right; auto].
  - right; intros _ Hk Hk'; destruct Fin as [->| ->]; discriminate.
  - right; intros _ Hk Hk'; destruct Fin as [->| ->]; discriminate.
Qed.
Lemma top_generic_flip : forall (top : top_relation) e ty r e' ty' r', top_generic top e ty r e' ty' r' ->
  top_generic (fun e' ty' r' e ty r => top e ty r e' ty' r') e' ty' r' e ty r.
Proof. intros top e ty r e' ty' r' (i & next & next' & -> & -> & Nb & Fi & Next); exists i, next', next; auto. Qed.

(** ** The four control transitions where the two sides differ *)
Lemma bounds_bits : exists tl zl tu zu ts zs, vl = Bits tl zl /\ vu = Bits tu zu /\ vs = Bits ts zs /\
  lo = signed_bits iw Index zl /\ hi = signed_bits iw Index zu /\ s = signed_bits iw Index zs.
Proof.
  pose proof Bounds as B; unfold persistent_bounds in B; rewrite EvalLower, EvalUpper, EvalStep in B.
  destruct vl as [tl zl|]; [|discriminate]; destruct vu as [tu zu|]; [|discriminate]; destruct vs as [ts zs|]; [|discriminate].
  injection B as <- <- <-; exists tl, zl, tu, zu, ts, zs; repeat split.
Qed.
Lemma lookup_scalar_some : forall env id v, env id = Some (ScalarBinding v) -> lookup_scalar env id = Returned v.
Proof. intros env id v H; unfold lookup_scalar; rewrite H; reflexivity. Qed.
Lemma bind_one : forall env id b, bind_runtime_values env [id] [b] = bind_fresh env id b.
Proof. intros; cbn; destruct (bind_fresh env id b); reflexivity. Qed.
Lemma phase_frame_next : forall G E,
  {| loop_parent := phase_parent E; loop_induction := ind; loop_arguments := []; loop_types := [];
     loop_region := persistent_loop_body spec; loop_next_index := (lo + Z.of_nat G * s + s)%Z; loop_upper := hi;
     loop_step := s |} = phase_frame G E.
Proof. intros; unfold phase_frame; f_equal; lia. Qed.

(** Phase 0, grid side: the loop instruction enters iteration 0. *)
Lemma tail3_enter : forall context env m c m1, 0 < trip -> bounds_bound env ->
  step_thread iw cfg context (ThreadRunning ReturnExit [] (persistent_tail3 spec) env FinishThread) m = Returned (c, m1) ->
  exists env1, bind_fresh env ind (ScalarBinding (make_bits iw Index (lo + Z.of_nat 0 * s)%Z)) = Returned env1 /\
    c = ThreadRunning YieldExit [] (segment_at spec 0) env1 (phase_base 0 env) /\ m1 = m.
Proof.
  intros context env m c m1 Pos (Bl & Bu & Bs) H. unfold persistent_tail3 in H.
  rewrite step_thread_do in H by exact (step_thread_context _ _ _ _ _ _ H). cbn [persistent_loop] in H.
  rewrite (lookup_scalar_some _ _ _ Bl), (lookup_scalar_some _ _ _ Bu), (lookup_scalar_some _ _ _ Bs) in H.
  cbn [bind_execution lookup_bindings] in H.
  destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [c0|r| |r|r] eqn:B; cbn [bind_execution] in H; try discriminate.
  injection H as <- <-.
  destruct bounds_bits as (tl & zl & tu & zu & ts & zs & -> & -> & -> & Elo & Ehi & Es).
  unfold begin_loop in B; cbn [length Nat.eqb andb resume_results] in B. rewrite ArgsCheck in B; cbn [andb runtime_arguments_check] in B.
  rewrite <- Es, (proj2 (Z.ltb_lt 0 s) StepPositive), <- Elo, <- Ehi in B.
  unfold enter_loop in B; cbn [runtime_arguments_check] in B.
  rewrite (proj2 (Z.ltb_lt lo hi)) in B by (pose proof (proj1 (Trip 0) Pos); lia).
  destruct (signed_index_rangeb iw (lo + s)); [|discriminate].
  rewrite bind_one in B. cbn [resume_environment] in B.
  replace (lo + Z.of_nat 0 * s)%Z with lo by lia.
  destruct (bind_fresh env ind _) as [env1|r| |r|r]; cbn [bind_execution] in B; try discriminate.
  injection B as <-; exists env1; split; [reflexivity|split; [|reflexivity]].
  unfold phase_base; rewrite <- (phase_frame_next 0 env); replace (lo + Z.of_nat 0 * s + s)%Z with (lo + s)%Z by lia.
  reflexivity.
Qed.
Lemma tail3_enter_intro : forall context env m env1, 0 < trip -> bounds_bound env ->
  check_execution_context iw context = Returned tt ->
  bind_fresh env ind (ScalarBinding (make_bits iw Index (lo + Z.of_nat 0 * s)%Z)) = Returned env1 ->
  step_thread iw cfg context (ThreadRunning ReturnExit [] (persistent_tail3 spec) env FinishThread) m =
    Returned (ThreadRunning YieldExit [] (segment_at spec 0) env1 (phase_base 0 env), m).
Proof.
  intros context env m env1 Pos (Bl & Bu & Bs) Ctx Bind. unfold persistent_tail3.
  rewrite step_thread_do by exact Ctx. cbn [persistent_loop].
  rewrite (lookup_scalar_some _ _ _ Bl), (lookup_scalar_some _ _ _ Bu), (lookup_scalar_some _ _ _ Bs).
  cbn [bind_execution lookup_bindings].
  destruct bounds_bits as (tl & zl & tu & zu & ts & zs & -> & -> & -> & Elo & Ehi & Es).
  unfold begin_loop; cbn [length Nat.eqb andb resume_results]. rewrite ArgsCheck; cbn [andb runtime_arguments_check].
  rewrite <- Es, (proj2 (Z.ltb_lt 0 s) StepPositive), <- Elo, <- Ehi.
  unfold enter_loop; cbn [runtime_arguments_check].
  rewrite (proj2 (Z.ltb_lt lo hi)) by (pose proof (proj1 (Trip 0) Pos); lia).
  pose proof (Range 0 Pos) as R; replace (lo + (Z.of_nat 0 + 1) * s)%Z with (lo + s)%Z in R by lia; rewrite R.
  rewrite bind_one; cbn [resume_environment].
  replace (lo + Z.of_nat 0 * s)%Z with lo in Bind by lia. rewrite Bind; cbn [bind_execution].
  unfold phase_base; rewrite <- (phase_frame_next 0 env); replace (lo + Z.of_nat 0 * s + s)%Z with (lo + s)%Z by lia.
  reflexivity.
Qed.

(** Phase side: the phase constant binds the induction variable. *)
Lemma phase_instruction_step : forall context G env m c m1,
  step_thread iw cfg context (ThreadRunning ReturnExit [] (phase_tail3 G) env FinishThread) m = Returned (c, m1) ->
  exists env1, bind_fresh env ind (ScalarBinding (make_bits iw Index (lo + Z.of_nat G * s)%Z)) = Returned env1 /\
    c = ThreadRunning ReturnExit [] (step_at 0) env1 FinishThread /\ m1 = m.
Proof.
  intros context G env m c m1 H. unfold phase_tail3 in H.
  rewrite step_thread_do in H by exact (step_thread_context _ _ _ _ _ _ H). unfold phase_instruction in H.
  destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[env1 m2]|r| |r|r] eqn:E; cbn [bind_execution] in H;
    try discriminate.
  injection H as <- <-. destruct (eval_constant_instruction _ _ _ _ _ _ _ _ _ _ _ E) as (-> & v & Ev & Bind).
  rewrite PhaseOp in Ev; injection Ev as <-. exists env1; auto.
Qed.
Lemma phase_instruction_intro : forall context G env m env1, check_execution_context iw context = Returned tt ->
  bind_fresh env ind (ScalarBinding (make_bits iw Index (lo + Z.of_nat G * s)%Z)) = Returned env1 ->
  step_thread iw cfg context (ThreadRunning ReturnExit [] (phase_tail3 G) env FinishThread) m =
    Returned (ThreadRunning ReturnExit [] (step_at 0) env1 FinishThread, m).
Proof.
  intros context G env m env1 Ctx Bind. unfold phase_tail3. rewrite step_thread_do by exact Ctx. unfold phase_instruction.
  unfold eval_instruction_in_context; rewrite Ctx; cbn [bind_execution lookup_scalars]. rewrite PhaseOp.
  cbn [bind_execution]. rewrite Bind. reflexivity.
Qed.

(** Later phases, grid side: the loop frame resumes into iteration [G]. *)
Lemma resume_enter : forall context G E env0 m c m1, 0 < G -> G < trip ->
  step_thread iw cfg context (ThreadRunning YieldExit [] (RegionEnd YieldExit []) env0 (phase_base (G - 1) E)) m =
    Returned (c, m1) ->
  exists env1, bind_fresh E ind (ScalarBinding (make_bits iw Index (lo + Z.of_nat G * s)%Z)) = Returned env1 /\
    c = ThreadRunning YieldExit [] (segment_at spec 0) env1 (phase_base G E) /\ m1 = m.
Proof.
  intros context G E env0 m c m1 Pos Lt H.
  rewrite step_thread_end in H by exact (step_thread_context _ _ _ _ _ _ H). cbn [exit_eqb lookup_bindings bind_execution] in H.
  cbn [runtime_arguments_check] in H.
  destruct (resume_continuation _ _ _) as [c0|r| |r|r] eqn:R; cbn [bind_execution] in H; try discriminate.
  injection H as <- <-. unfold phase_base, phase_frame in R; cbn [resume_continuation loop_parent loop_induction
    loop_arguments loop_types loop_region loop_next_index loop_upper loop_step] in R.
  replace (Z.of_nat (G - 1) + 1)%Z with (Z.of_nat G) in R by lia.
  unfold enter_loop in R; cbn [runtime_arguments_check] in R.
  rewrite (proj2 (Z.ltb_lt _ hi) (proj1 (Trip G) Lt)) in R.
  destruct (signed_index_rangeb _ _); [|discriminate].
  rewrite bind_one in R; cbn [resume_environment phase_parent] in R.
  destruct (bind_fresh E ind _) as [env1|r| |r|r]; cbn [bind_execution] in R; try discriminate.
  injection R as <-; exists env1; split; [reflexivity|split; [|reflexivity]].
  unfold phase_base; rewrite <- (phase_frame_next G E); reflexivity.
Qed.
Lemma resume_enter_intro : forall context G E env0 m env1, 0 < G -> G < trip ->
  check_execution_context iw context = Returned tt ->
  bind_fresh E ind (ScalarBinding (make_bits iw Index (lo + Z.of_nat G * s)%Z)) = Returned env1 ->
  step_thread iw cfg context (ThreadRunning YieldExit [] (RegionEnd YieldExit []) env0 (phase_base (G - 1) E)) m =
    Returned (ThreadRunning YieldExit [] (segment_at spec 0) env1 (phase_base G E), m).
Proof.
  intros context G E env0 m env1 Pos Lt Ctx Bind.
  rewrite step_thread_end by exact Ctx. cbn [exit_eqb lookup_bindings bind_execution runtime_arguments_check].
  unfold phase_base at 1, phase_frame; cbn [resume_continuation loop_parent loop_induction
    loop_arguments loop_types loop_region loop_next_index loop_upper loop_step].
  replace (Z.of_nat (G - 1) + 1)%Z with (Z.of_nat G) by lia.
  unfold enter_loop; cbn [runtime_arguments_check].
  rewrite (proj2 (Z.ltb_lt _ hi) (proj1 (Trip G) Lt)).
  pose proof (Range G Lt) as R; replace (lo + (Z.of_nat G + 1) * s)%Z with (lo + Z.of_nat G * s + s)%Z in R by ring.
  rewrite R, bind_one; cbn [resume_environment phase_parent]. rewrite Bind; cbn [bind_execution].
  unfold phase_base; rewrite <- (phase_frame_next G E); reflexivity.
Qed.

(** Phase side: [return] finishes the thread. *)
Lemma step_tail_finish : forall context env m c m1,
  step_thread iw cfg context (ThreadRunning ReturnExit [] step_tail env FinishThread) m = Returned (c, m1) ->
  c = ThreadFinished /\ m1 = m.
Proof.
  intros context env m c m1 H. unfold step_tail in H. rewrite step_thread_end in H by exact (step_thread_context _ _ _ _ _ _ H).
  cbn in H. injection H as <- <-; split; reflexivity.
Qed.
Lemma step_tail_intro : forall context env m, check_execution_context iw context = Returned tt ->
  step_thread iw cfg context (ThreadRunning ReturnExit [] step_tail env FinishThread) m = Returned (ThreadFinished, m).
Proof. intros context env m Ctx. unfold step_tail. rewrite step_thread_end by exact Ctx. reflexivity. Qed.

(** ** Special positions *)
Definition prologue_special (G : nat) : top_relation := fun e ty r e' ty' r' =>
  e = ReturnExit /\ ty = [] /\ e' = ReturnExit /\ ty' = [] /\ r = persistent_tail3 spec /\ r' = phase_tail3 G.
Definition segment_special : top_relation := fun e ty r e' ty' r' =>
  e = YieldExit /\ ty = [] /\ e' = ReturnExit /\ ty' = [] /\
  ((exists n o, n < length seg /\ barrier_declaration_check o = true /\ barrier_site o <> gsite /\
      r = RegionDo (BarrierInstruction o []) (segment_at spec (S n)) /\
      r' = RegionDo (BarrierInstruction o []) (step_at (S n))) \/
   (r = grid_tail spec /\ r' = step_tail)).
Lemma prologue_split_cases : forall G e ty r e' ty' r', prologue_top G e ty r e' ty' r' ->
  prologue_special G e ty r e' ty' r' \/ top_generic (prologue_top G) e ty r e' ty' r'.
Proof.
  intros G e ty r e' ty' r' Top; destruct (prologue_top_cases G e ty r e' ty' r' Top) as (-> & -> & -> & -> & [(-> & ->)|Gen]).
  - left; repeat split.
  - right; exact Gen.
Qed.
Lemma segment_split_cases : forall e ty r e' ty' r', segment_top e ty r e' ty' r' ->
  segment_special e ty r e' ty' r' \/ top_generic segment_top e ty r e' ty' r'.
Proof.
  intros e ty r e' ty' r' Top; destruct (segment_top_cases e ty r e' ty' r' Top) as (-> & -> & -> & -> & [B|[T|Gen]]).
  - left; do 4 (split; [reflexivity|]); left. destruct B as (n & o & Lt & _ & Decl & Site & Er & Er'); exists n, o; auto.
  - left; do 4 (split; [reflexivity|]); right; exact T.
  - right; exact Gen.
Qed.
Lemma prologue_split_flip : forall G e' ty' r' e ty r,
  (fun e' ty' r' e ty r => prologue_top G e ty r e' ty' r') e' ty' r' e ty r ->
  (fun e' ty' r' e ty r => prologue_special G e ty r e' ty' r') e' ty' r' e ty r \/
  top_generic (fun e' ty' r' e ty r => prologue_top G e ty r e' ty' r') e' ty' r' e ty r.
Proof.
  intros G e' ty' r' e ty r Top; destruct (prologue_split_cases G e ty r e' ty' r' Top) as [Sp|Gen];
    [left; exact Sp|right; exact (top_generic_flip _ _ _ _ _ _ _ Gen)].
Qed.
Lemma segment_split_flip : forall e' ty' r' e ty r,
  (fun e' ty' r' e ty r => segment_top e ty r e' ty' r') e' ty' r' e ty r ->
  (fun e' ty' r' e ty r => segment_special e ty r e' ty' r') e' ty' r' e ty r \/
  top_generic (fun e' ty' r' e ty r => segment_top e ty r e' ty' r') e' ty' r' e ty r.
Proof.
  intros e' ty' r' e ty r Top; destruct (segment_split_cases e ty r e' ty' r' Top) as [Sp|Gen];
    [left; exact Sp|right; exact (top_generic_flip _ _ _ _ _ _ _ Gen)].
Qed.
Lemma control_rel_flip : forall top lb rb c c', control_rel top lb rb c c' ->
  control_rel (fun e' ty' r' e ty r => top e ty r e' ty' r') rb lb c' c.
Proof.
  intros top lb rb c c' (e & ty & r & env & k & e' & ty' & r' & k' & -> & -> & F).
  exists e', ty', r', env, k', e, ty, r, k; split; [reflexivity|split; [reflexivity|exact (frames_flip _ _ _ _ _ _ _ _ _ _ _ _ F)]].
Qed.
Lemma control_rel_unflip : forall top lb rb c' c,
  control_rel (fun e' ty' r' e ty r => top e ty r e' ty' r') rb lb c' c -> control_rel top lb rb c c'.
Proof. intros top lb rb c' c H; exact (control_rel_flip _ _ _ _ _ H). Qed.

Lemma grid_decl_not_block : barrier_declaration_check (persistent_grid spec) = false.
Proof. apply grid_barrier_not_block; exact (proj1 (proj2 (proj2 (check_parts spec Check)))). Qed.
Lemma block_not_grid : forall o, barrier_declaration_check o = true -> grid_barrier_declaration_check o = false.
Proof.
  intros o H; destruct (grid_barrier_declaration_check o) eqn:G; [|reflexivity].
  rewrite (grid_barrier_not_block o G) in H; discriminate.
Qed.
Lemma grid_arrive_plain : forall t, barrier_headb (thread_state (collective_thread t)) = false -> grid_arrive settings t = None.
Proof.
  intros t H; unfold grid_arrive; destruct (collective_wait t); [reflexivity|].
  destruct (thread_state (collective_thread t)) as [e ty [kind ids|[] next] env k|]; try reflexivity; discriminate.
Qed.
Lemma grid_arrive_block : forall t e ty o next env k,
  thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o []) next) env k ->
  barrier_declaration_check o = true -> grid_arrive settings t = None.
Proof.
  intros t e ty o next env k Hs Decl; unfold grid_arrive; destruct (collective_wait t); [reflexivity|].
  rewrite Hs, (block_not_grid o Decl); reflexivity.
Qed.
Lemma grid_arrive_intro : forall t e ty o next env k, collective_wait t = None ->
  thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o []) next) env k ->
  grid_barrier_declaration_check o = true -> bound_ok t ->
  grid_arrive settings t = Some (arrived_thread t o e ty next env k).
Proof. intros t e ty o next env k Hw Hs G Hc; unfold grid_arrive; rewrite Hw, Hs, G, Hc; reflexivity. Qed.
Lemma grid_arrive_spec : forall t t1, grid_arrive settings t = Some t1 -> collective_wait t = None /\ bound_ok t /\
  exists e ty o next env k, thread_state (collective_thread t) = ThreadRunning e ty (RegionDo (BarrierInstruction o []) next) env k /\
    grid_barrier_declaration_check o = true /\ t1 = arrived_thread t o e ty next env k.
Proof.
  intros t t1 H; unfold grid_arrive in H; destruct (collective_wait t) eqn:W; [discriminate|]; split; [reflexivity|].
  destruct (thread_state (collective_thread t)) as [e ty r env k|] eqn:St; [|discriminate].
  destruct r as [|i nx]; [discriminate|]. destruct i; try discriminate. destruct operands; [|discriminate].
  destruct (grid_barrier_declaration_check operation) eqn:G; [|discriminate].
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; try discriminate. injection H as <-.
  split; [reflexivity|]. exists e, ty, operation, nx, env, k; auto.
Qed.
Lemma step_collective_waiting_fails : forall t m out w, collective_wait t = Some w ->
  step_collective_thread settings capabilities t m = Returned out -> False.
Proof.
  intros t m out w Hw H; unfold step_collective_thread in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  rewrite Hw in H; discriminate.
Qed.
Lemma step_collective_waiting_fails' : forall st cp t m out w, collective_wait t = Some w ->
  step_collective_thread st cp t m = Returned out -> False.
Proof.
  intros st cp t m out w Hw H; unfold step_collective_thread in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  rewrite Hw in H; discriminate.
Qed.
Lemma step_collective_finished_fails : forall t m out, thread_state (collective_thread t) = ThreadFinished ->
  step_collective_thread settings capabilities t m = Returned out -> False.
Proof.
  intros t m out Hs H; unfold step_collective_thread in H; rewrite Hs in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  destruct (collective_wait t); [discriminate|]. unfold step_thread in H.
  destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn in H; discriminate.
Qed.
Lemma bound_same : forall t u, thread_context (collective_thread t) = thread_context (collective_thread u) ->
  bound_ok t -> bound_ok u.
Proof. intros t u Ctx H; rewrite <- Ctx; exact H. Qed.

(** ** One thread, grid side to phase side *)
Definition prelude_ok (G : nat) (E : runtime_environment) (u : barrier_thread) : Prop :=
  G = 0 -> forall env, thread_state (collective_thread u) = ThreadRunning ReturnExit [] (phase_tail3 0) env FinishThread -> env = E.
Definition tail_ok (t : barrier_thread) : Prop :=
  forall env, collective_wait t = None ->
    thread_state (collective_thread t) = ThreadRunning ReturnExit [] (persistent_tail3 spec) env FinishThread ->
    bounds_bound env.

Theorem thread_forward : forall G off E t u m t1 m1, G < trip -> thread_rel G off E t u -> prelude_ok G E u -> tail_ok t ->
  step_collective_thread settings capabilities t m = Returned (t1, m1) ->
  exists u1, step_collective_thread settings capabilities u m = Returned (u1, m1) /\ thread_rel G off E t1 u1 /\
    thread_access iw cfg (pctx t) (thread_state (collective_thread t)) m =
    thread_access iw cfg (pctx u) (thread_state (collective_thread u)) m.
Proof.
  intros G off E t u m t1 m1 Lt (Ctx & Gen & W) Pre Tail Step.
  destruct (collective_wait t) as [wt|] eqn:Wt; [exfalso; exact (step_collective_waiting_fails _ _ _ _ Wt Step)|].
  destruct (collective_wait u) as [wu|] eqn:Wu; [contradiction|].
  assert (Pc : pctx u = pctx t) by (rewrite Ctx; reflexivity).
  destruct (barrier_headb (thread_state (collective_thread t))) eqn:Hb.
  - (* a barrier: only a block barrier of the segment *)
    destruct (thread_state (collective_thread t)) as [e ty [kind ids|[] next] env k|] eqn:St; try discriminate Hb.
    destruct (step_collective_barrier_spec _ _ _ _ _ _ _ _ _ _ _ St Step) as (Bt & _ & Cap & Decl & -> & -> & ->).
    destruct W as [(G0 & CR)|[(Pos & (env0 & St') & _)|CR]].
    + exfalso; destruct CR as (e0 & ty0 & r0 & env1 & k0 & e0' & ty0' & r0' & k0' & Sc & Su & F).
      injection Sc as <- <- <- <- <-.
      destruct (frames_barrier_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ F) as (_ & _ & Top).
      destruct (prologue_split_cases 0 _ _ _ _ _ _ Top) as [(_ & _ & _ & _ & E3 & _)|(i & nx & nx' & Ei & _ & Nb & _)];
        [discriminate E3|injection Ei as <- _; discriminate Nb].
    + exfalso; discriminate St'.
    + destruct CR as (e0 & ty0 & r0 & env1 & k0 & e0' & ty0' & r0' & k0' & Sc & Su & F).
      injection Sc as <- <- <- <- <-.
      destruct (frames_barrier_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ F) as (-> & -> & Top).
      destruct (segment_split_cases _ _ _ _ _ _ Top) as [(-> & -> & -> & -> & [(n & o & Ln & D & Site & Er & ->)|(Er & _)])|
        (i & nx & nx' & Ei & _ & Nb & _)].
      * injection Er as -> ->.
        exists (arrived_thread u o ReturnExit [] (step_at (S n)) env FinishThread); split;
          [exact (step_collective_barrier_intro _ _ _ _ _ _ _ _ Su (bound_same _ _ Ctx Bt) Wu Cap Decl)|].
        split; [|rewrite Su; reflexivity].
        split; [exact Ctx|split; [exact Gen|]]. cbn [arrived_thread collective_wait wait_occurrence occurrence_site
          occurrence_loops occurrence_generation wait_resume collective_generation].
        split; [reflexivity|split; [exact Site|split; [reflexivity|split; [reflexivity|split; [exact Gen|]]]]].
        exists env, (S n); split; [lia|split; reflexivity].
      * exfalso; injection Er as Eo _; rewrite Eo, grid_decl_not_block in Decl; discriminate.
      * exfalso; injection Ei as <- _; discriminate Nb.
  - (* a plain step *)
    destruct (step_collective_plain_spec _ _ _ _ Hb Step) as (Bt & _ & c & Sc & ->).
    pose proof (step_thread_context _ _ _ _ _ _ Sc) as Cx.
    destruct W as [(G0 & CR)|[(Pos & (env0 & St) & Su & Gu)|CR]].
    + subst G. destruct CR as (e & ty & r & env & k & e' & ty' & r' & k' & St & Su & F).
      destruct (frames_split _ (prologue_special 0) _ _ _ _ _ _ _ _ _ _ _ (or_introl eq_refl) (prologue_split_cases 0) F)
        as [(-> & -> & (-> & -> & -> & -> & -> & ->))|Hgen].
      * rewrite St in Sc. destruct (tail3_enter _ _ _ _ _ ltac:(lia) (Tail env Wt St) Sc) as (env1 & Bind & -> & ->).
        pose proof (Pre eq_refl env Su) as Ee; subst env.
        exists (advance_thread u (ThreadRunning ReturnExit [] (step_at 0) env1 FinishThread)); split.
        { apply step_collective_plain_intro; [rewrite Su; reflexivity|exact (bound_same _ _ Ctx Bt)|exact Wu|].
          rewrite Su, Pc; exact (phase_instruction_intro _ _ _ _ _ Cx Bind). }
        split; [|rewrite St, Su; reflexivity].
        split; [exact Ctx|split; [exact Gen|]]. cbn [advance_thread collective_wait thread_state collective_thread].
        right; right. do 9 eexists; split; [reflexivity|split; [reflexivity|]].
        apply FramesTop; do 4 (split; [reflexivity|]); exists 0; split; [lia|split; reflexivity].
      * rewrite St in Sc. destruct (frames_step _ _ _ iw cfg (pctx t) _ _ _ _ _ _ _ _ _ _ _ _ F Hgen Sc) as (c' & Sc' & CR' & Acc).
        exists (advance_thread u c'); split.
        { apply step_collective_plain_intro; [rewrite Su; exact (step_thread_plain_head _ _ _ _ Sc')|
            exact (bound_same _ _ Ctx Bt)|exact Wu|rewrite Su, Pc; exact Sc']. }
        split; [|rewrite St, Su, Pc; exact Acc].
        split; [exact Ctx|split; [exact Gen|]]. cbn [advance_thread collective_wait thread_state collective_thread].
        left; split; [reflexivity|exact CR'].
    + rewrite St in Sc. destruct (resume_enter _ _ _ _ _ _ _ Pos Lt Sc) as (env1 & Bind & -> & ->).
      exists (advance_thread u (ThreadRunning ReturnExit [] (step_at 0) env1 FinishThread)); split.
      { apply step_collective_plain_intro; [rewrite Su; reflexivity|exact (bound_same _ _ Ctx Bt)|exact Wu|].
        rewrite Su, Pc; exact (phase_instruction_intro _ _ _ _ _ Cx Bind). }
      split; [|rewrite St, Su; reflexivity].
      split; [exact Ctx|split; [exact Gen|]]. cbn [advance_thread collective_wait thread_state collective_thread].
      right; right. do 9 eexists; split; [reflexivity|split; [reflexivity|]].
      apply FramesTop; do 4 (split; [reflexivity|]); exists 0; split; [lia|split; reflexivity].
    + destruct CR as (e & ty & r & env & k & e' & ty' & r' & k' & St & Su & F).
      destruct (frames_split _ segment_special _ _ _ _ _ _ _ _ _ _ _ (or_intror eq_refl) segment_split_cases F)
        as [(-> & -> & (-> & -> & -> & -> & [(n & o & _ & _ & _ & -> & _)|(-> & _)]))|Hgen];
        [exfalso; rewrite St in Hb; discriminate Hb|exfalso; rewrite St in Hb; discriminate Hb|].
      rewrite St in Sc. destruct (frames_step _ _ _ iw cfg (pctx t) _ _ _ _ _ _ _ _ _ _ _ _ F Hgen Sc) as (c' & Sc' & CR' & Acc).
      exists (advance_thread u c'); split.
      { apply step_collective_plain_intro; [rewrite Su; exact (step_thread_plain_head _ _ _ _ Sc')|
          exact (bound_same _ _ Ctx Bt)|exact Wu|rewrite Su, Pc; exact Sc']. }
      split; [|rewrite St, Su, Pc; exact Acc].
      split; [exact Ctx|split; [exact Gen|]]. cbn [advance_thread collective_wait thread_state collective_thread].
      right; right; exact CR'.
Qed.

Lemma bound_context : forall t, bound_ok t -> check_execution_context iw (pctx t) = Returned tt.
Proof.
  intros t H; unfold check_bound_launch_context in H; unfold check_execution_context.
  rewrite (proj2 (index_width_eqb_spec iw iw) eq_refl).
  destruct (launch_shape_eqb _ _); [exact H|discriminate].
Qed.

(** The grid arrival corresponds to the phase thread's [return]. *)
Theorem thread_arrive_forward : forall G off E t u m t1, thread_rel G off E t u -> grid_arrive settings t = Some t1 ->
  exists u1, step_collective_thread settings capabilities u m = Returned (u1, m) /\ thread_rel G off E t1 u1.
Proof.
  intros G off E t u m t1 (Ctx & Gen & W) Arr.
  destruct (grid_arrive_spec _ _ Arr) as (Wt & Bt & e & ty & o & next & env & k & St & Gd & ->).
  rewrite Wt in W. destruct (collective_wait u) as [wu|] eqn:Wu; [contradiction|]. rewrite St in W.
  destruct W as [(G0 & CR)|[(Pos & (env0 & St') & _)|CR]].
  - exfalso; destruct CR as (e0 & ty0 & r0 & env1 & k0 & e0' & ty0' & r0' & k0' & Sc & Su & F).
    injection Sc as <- <- <- <- <-.
    destruct (frames_barrier_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ F) as (_ & _ & Top).
    destruct (prologue_split_cases 0 _ _ _ _ _ _ Top) as [(_ & _ & _ & _ & E3 & _)|(i & nx & nx' & Ei & _ & Nb & _)];
      [discriminate E3|injection Ei as <- _; discriminate Nb].
  - exfalso; discriminate St'.
  - destruct CR as (e0 & ty0 & r0 & env1 & k0 & e0' & ty0' & r0' & k0' & Sc & Su & F).
    injection Sc as <- <- <- <- <-.
    destruct (frames_barrier_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ F) as (-> & -> & Top).
    destruct (segment_split_cases _ _ _ _ _ _ Top) as [(-> & -> & -> & -> & [(n & o' & Ln & D & Site & Er & ->)|(Er & ->)])|
      (i & nx & nx' & Ei & _ & Nb & _)].
    + exfalso; injection Er as -> _; rewrite (block_not_grid _ D) in Gd; discriminate.
    + unfold grid_tail in Er; injection Er as -> ->.
      exists (advance_thread u ThreadFinished); split.
      { apply step_collective_plain_intro; [rewrite Su; reflexivity|exact (bound_same _ _ Ctx Bt)|exact Wu|].
        rewrite Su; exact (step_tail_intro _ _ _ (bound_context _ (bound_same _ _ Ctx Bt))). }
      split; [exact Ctx|split; [exact Gen|]]. cbn [arrived_thread advance_thread collective_wait wait_occurrence
        occurrence_site occurrence_loops occurrence_generation wait_resume collective_generation thread_state collective_thread].
      split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]. exists env; reflexivity.
    + exfalso; injection Ei as <- _; discriminate Nb.
Qed.

(** ** One thread, phase side to grid side *)
Theorem thread_backward : forall G off E t u m u1 m1, G < trip -> thread_rel G off E t u -> prelude_ok G E u -> tail_ok t ->
  step_collective_thread settings capabilities u m = Returned (u1, m1) ->
  exists t1, ((grid_arrive settings t = Some t1 /\ m1 = m) \/
    (grid_arrive settings t = None /\ step_collective_thread settings capabilities t m = Returned (t1, m1))) /\
    thread_rel G off E t1 u1.
Proof.
  intros G off E t u m u1 m1 Lt (Ctx & Gen & W) Pre Tail Step.
  destruct (collective_wait u) as [wu|] eqn:Wu; [exfalso; exact (step_collective_waiting_fails _ _ _ _ Wu Step)|].
  destruct (collective_wait t) as [wt|] eqn:Wt.
  { exfalso; destruct W as (Fin & _); exact (step_collective_finished_fails _ _ _ Fin Step). }
  assert (Pc : pctx t = pctx u) by (rewrite Ctx; reflexivity).
  destruct (barrier_headb (thread_state (collective_thread u))) eqn:Hb.
  - destruct (thread_state (collective_thread u)) as [e' ty' [kind ids|[] next'] env k'|] eqn:Su; try discriminate Hb.
    destruct (step_collective_barrier_spec _ _ _ _ _ _ _ _ _ _ _ Su Step) as (Bu & _ & Cap & Decl & -> & -> & ->).
    destruct W as [(G0 & CR)|[(Pos & _ & Su' & _)|CR]].
    + exfalso; destruct CR as (e0 & ty0 & r0 & env1 & k0 & e0' & ty0' & r0' & k0' & St & Sc & F).
      injection Sc as <- <- <- <- <-.
      destruct (frames_barrier_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ (frames_flip _ _ _ _ _ _ _ _ _ _ _ _ F)) as (_ & _ & Top).
      destruct (prologue_split_cases 0 _ _ _ _ _ _ Top) as [(_ & _ & _ & _ & _ & E3)|(i & nx & nx' & _ & Ei & Nb & _)];
        [discriminate E3|injection Ei as <- _; discriminate Nb].
    + exfalso; discriminate Su'.
    + destruct CR as (e0 & ty0 & r0 & env1 & k0 & e0' & ty0' & r0' & k0' & St & Sc & F).
      injection Sc as <- <- <- <- <-.
      destruct (frames_barrier_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ (frames_flip _ _ _ _ _ _ _ _ _ _ _ _ F)) as (-> & -> & Top).
      destruct (segment_split_cases _ _ _ _ _ _ Top) as [(-> & -> & -> & -> & [(n & o & Ln & D & Site & -> & Er)|(_ & Er)])|
        (i & nx & nx' & _ & Ei & Nb & _)].
      * injection Er as -> ->.
        exists (arrived_thread t o YieldExit [] (segment_at spec (S n)) env (phase_base G E)); split.
        { right; split; [exact (grid_arrive_block _ _ _ _ _ _ _ St D)|].
          exact (step_collective_barrier_intro _ _ _ _ _ _ _ _ St (bound_same _ _ (eq_sym Ctx) Bu) Wt Cap D). }
        split; [exact Ctx|split; [exact Gen|]]. cbn [arrived_thread collective_wait wait_occurrence occurrence_site
          occurrence_loops occurrence_generation wait_resume collective_generation].
        split; [reflexivity|split; [exact Site|split; [reflexivity|split; [reflexivity|split; [exact Gen|]]]]].
        exists env, (S n); split; [lia|split; reflexivity].
      * exfalso; unfold step_tail in Er; discriminate Er.
      * exfalso; injection Ei as <- _; discriminate Nb.
  - destruct (step_collective_plain_spec _ _ _ _ Hb Step) as (Bu & _ & c' & Sc' & ->).
    pose proof (step_thread_context _ _ _ _ _ _ Sc') as Cx.
    destruct W as [(G0 & CR)|[(Pos & (env0 & St) & Su & Gu)|CR]].
    + subst G. destruct CR as (e & ty & r & env & k & e' & ty' & r' & k' & St & Su & F).
      pose proof (frames_flip _ _ _ _ _ _ _ _ _ _ _ _ F) as F'.
      destruct (frames_split _ (fun e' ty' r' e ty r => prologue_special 0 e ty r e' ty' r') _ _ _ _ _ _ _ _ _ _ _
        (or_introl eq_refl) (prologue_split_flip 0) F') as [(-> & -> & (-> & -> & -> & -> & -> & ->))|Hgen].
      * rewrite Su in Sc'. destruct (phase_instruction_step _ _ _ _ _ _ Sc') as (env1 & Bind & -> & ->).
        pose proof (Pre eq_refl env Su) as Ee; subst env.
        exists (advance_thread t (ThreadRunning YieldExit [] (segment_at spec 0) env1 (phase_base 0 E))); split.
        { right; split; [apply grid_arrive_plain; rewrite St; reflexivity|].
          apply step_collective_plain_intro; [rewrite St; reflexivity|exact (bound_same _ _ (eq_sym Ctx) Bu)|exact Wt|].
          rewrite St, Pc. exact (tail3_enter_intro _ _ _ _ ltac:(lia) (Tail E Wt St) Cx Bind). }
        split; [exact Ctx|split; [exact Gen|]]. cbn [advance_thread collective_wait thread_state collective_thread].
        right; right. do 9 eexists; split; [reflexivity|split; [reflexivity|]].
        apply FramesTop; do 4 (split; [reflexivity|]); exists 0; split; [lia|split; reflexivity].
      * rewrite Su in Sc'.
        destruct (frames_step _ _ _ iw cfg (pctx u) _ _ _ _ _ _ _ _ _ _ _ _ F' Hgen Sc') as (c & Sc & CR' & _).
        exists (advance_thread t c); split.
        { right; split; [apply grid_arrive_plain; rewrite St; exact (step_thread_plain_head _ _ _ _ Sc)|].
          apply step_collective_plain_intro; [rewrite St; exact (step_thread_plain_head _ _ _ _ Sc)|
            exact (bound_same _ _ (eq_sym Ctx) Bu)|exact Wt|rewrite St, Pc; exact Sc]. }
        split; [exact Ctx|split; [exact Gen|]]. cbn [advance_thread collective_wait thread_state collective_thread].
        left; split; [reflexivity|exact (control_rel_unflip _ _ _ _ _ CR')].
    + rewrite Su in Sc'. destruct (phase_instruction_step _ _ _ _ _ _ Sc') as (env1 & Bind & -> & ->).
      exists (advance_thread t (ThreadRunning YieldExit [] (segment_at spec 0) env1 (phase_base G E))); split.
      { right; split; [apply grid_arrive_plain; rewrite St; reflexivity|].
        apply step_collective_plain_intro; [rewrite St; reflexivity|exact (bound_same _ _ (eq_sym Ctx) Bu)|exact Wt|].
        rewrite St, Pc. exact (resume_enter_intro _ _ _ _ _ _ Pos Lt Cx Bind). }
      split; [exact Ctx|split; [exact Gen|]]. cbn [advance_thread collective_wait thread_state collective_thread].
      right; right. do 9 eexists; split; [reflexivity|split; [reflexivity|]].
      apply FramesTop; do 4 (split; [reflexivity|]); exists 0; split; [lia|split; reflexivity].
    + destruct CR as (e & ty & r & env & k & e' & ty' & r' & k' & St & Su & F).
      pose proof (frames_flip _ _ _ _ _ _ _ _ _ _ _ _ F) as F'.
      destruct (frames_split _ (fun e' ty' r' e ty r => segment_special e ty r e' ty' r') _ _ _ _ _ _ _ _ _ _ _
        (or_introl eq_refl) segment_split_flip F')
        as [(-> & -> & (-> & -> & -> & -> & [(n & o & _ & _ & _ & _ & ->)|(-> & ->)]))|Hgen].
      * exfalso; rewrite Su in Hb; discriminate Hb.
      * rewrite Su in Sc'. destruct (step_tail_finish _ _ _ _ _ Sc') as (-> & ->).
        exists (arrived_thread t (persistent_grid spec) YieldExit [] (RegionEnd YieldExit []) env (phase_base G E)); split.
        { left; split; [|reflexivity]. apply grid_arrive_intro; [exact Wt|exact St|
            exact (proj1 (proj2 (proj2 (check_parts spec Check))))|exact (bound_same _ _ (eq_sym Ctx) Bu)]. }
        split; [exact Ctx|split; [exact Gen|]]. cbn [arrived_thread advance_thread collective_wait wait_occurrence
          occurrence_site occurrence_loops occurrence_generation wait_resume collective_generation thread_state collective_thread].
        split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]. exists env; reflexivity.
      * rewrite Su in Sc'.
        destruct (frames_step _ _ _ iw cfg (pctx u) _ _ _ _ _ _ _ _ _ _ _ _ F' Hgen Sc') as (c & Sc & CR' & _).
        exists (advance_thread t c); split.
        { right; split; [apply grid_arrive_plain; rewrite St; exact (step_thread_plain_head _ _ _ _ Sc)|].
          apply step_collective_plain_intro; [rewrite St; exact (step_thread_plain_head _ _ _ _ Sc)|
            exact (bound_same _ _ (eq_sym Ctx) Bu)|exact Wt|rewrite St, Pc; exact Sc]. }
        split; [exact Ctx|split; [exact Gen|]]. cbn [advance_thread collective_wait thread_state collective_thread].
        right; right; exact (control_rel_unflip _ _ _ _ _ CR').
Qed.

(** ** Lists of related threads *)
Lemma nth_replace_same : forall (l : list barrier_thread) i x, i < length l -> nth_error (replace_collective i x l) i = Some x.
Proof. induction l as [|y l IH]; intros [|i] x H; cbn in *; try lia; [reflexivity|apply IH; lia]. Qed.
Lemma nth_replace_other : forall (l : list barrier_thread) i j x, j <> i ->
  nth_error (replace_collective i x l) j = nth_error l j.
Proof. induction l as [|y l IH]; intros [|i] [|j] x H; cbn; try reflexivity; try lia; apply IH; lia. Qed.
Lemma length_replace : forall (l : list barrier_thread) i x, length (replace_collective i x l) = length l.
Proof. induction l as [|y l IH]; intros [|i] x; cbn; try reflexivity; rewrite IH; reflexivity. Qed.
Lemma nth_some_lt : forall (l : list barrier_thread) i x, nth_error l i = Some x -> i < length l.
Proof. intros l i x H; apply nth_error_Some; rewrite H; discriminate. Qed.
Lemma nth_pair : forall (ts us : list barrier_thread) i t, length ts = length us -> nth_error ts i = Some t ->
  exists u, nth_error us i = Some u.
Proof.
  intros ts us i t L H; destruct (nth_error us i) as [u|] eqn:E; [exists u; reflexivity|].
  apply nth_error_None in E; pose proof (nth_some_lt _ _ _ H); lia.
Qed.
Lemma nth_pair_rev : forall (ts us : list barrier_thread) i u, length ts = length us -> nth_error us i = Some u ->
  exists t, nth_error ts i = Some t.
Proof. intros ts us i u L H; apply (nth_pair us ts i u); [symmetry; exact L|exact H]. Qed.

Definition rel_lists (G : nat) (off : N) (ts us : list barrier_thread) : Prop :=
  length ts = length us /\ forall i t u, nth_error ts i = Some t -> nth_error us i = Some u -> thread_rel G off (Ep i) t u.
Lemma rel_lists_replace : forall G off ts us i t1 u1, rel_lists G off ts us -> i < length ts ->
  thread_rel G off (Ep i) t1 u1 -> rel_lists G off (replace_collective i t1 ts) (replace_collective i u1 us).
Proof.
  intros G off ts us i t1 u1 (L & R) Lt Rel; split; [rewrite !length_replace; exact L|].
  intros j t u Ht Hu; destruct (Nat.eq_dec j i) as [->|Ne].
  - rewrite nth_replace_same in Ht, Hu by lia; injection Ht as <-; injection Hu as <-; exact Rel.
  - rewrite nth_replace_other in Ht, Hu by exact Ne; exact (R j t u Ht Hu).
Qed.
Lemma rel_lists_map : forall G off G' off' (f g : barrier_thread -> barrier_thread) ts us,
  rel_lists G off ts us -> (forall i t u, nth_error ts i = Some t -> nth_error us i = Some u ->
    thread_rel G off (Ep i) t u -> thread_rel G' off' (Ep i) (f t) (g u)) -> rel_lists G' off' (map f ts) (map g us).
Proof.
  intros G off G' off' f g ts us (L & R) H; split; [rewrite !length_map; exact L|].
  intros i t u Ht Hu; rewrite nth_error_map in Ht, Hu.
  destruct (nth_error ts i) as [t0|] eqn:E1; [|discriminate]; destruct (nth_error us i) as [u0|] eqn:E2; [|discriminate].
  injection Ht as <-; injection Hu as <-; exact (H i t0 u0 E1 E2 (R i t0 u0 E1 E2)).
Qed.
Lemma rel_lists_owners : forall G off ts us, rel_lists G off ts us -> collective_owners ts = collective_owners us.
Proof.
  intros G off ts us (L & R); unfold collective_owners, pool_owners; rewrite !map_map.
  apply nth_error_ext; intros i; rewrite !nth_error_map.
  destruct (nth_error ts i) as [t|] eqn:E1; destruct (nth_error us i) as [u|] eqn:E2.
  - destruct (R i t u E1 E2) as (Ctx & _); cbn; rewrite Ctx; reflexivity.
  - apply nth_error_None in E2; pose proof (nth_some_lt _ _ _ E1); lia.
  - apply nth_error_None in E1; pose proof (nth_some_lt _ _ _ E2); lia.
  - reflexivity.
Qed.
Lemma thread_rel_block : forall G off E t u, thread_rel G off E t u -> block_of_thread t = block_of_thread u.
Proof. intros G off E t u (Ctx & _); unfold block_of_thread; rewrite Ctx; reflexivity. Qed.

(** Every member of a block satisfies [Q] on one side if every member satisfies [P] on the other. *)
Lemma block_forallb_transfer : forall (R : nat -> barrier_thread -> barrier_thread -> Prop) (P Q : barrier_thread -> bool) b ts us,
  length ts = length us -> (forall i t u, nth_error ts i = Some t -> nth_error us i = Some u -> R i t u) ->
  (forall i t u, R i t u -> block_of_thread t = block_of_thread u) ->
  (forall i t u, R i t u -> block_of_thread u = b -> P t = true -> Q u = true) ->
  forallb P (block_participants b ts) = true -> forallb Q (block_participants b us) = true.
Proof.
  intros R P Q b ts; revert R; induction ts as [|t ts IH]; intros R us L Rel Blk Imp All; destruct us as [|u us]; try discriminate;
    [reflexivity|].
  cbn in L; injection L as L.
  assert (R0 : R 0 t u) by exact (Rel 0 t u eq_refl eq_refl).
  unfold block_participants in *; cbn [filter] in *. rewrite <- (Blk _ _ _ R0) in *.
  destruct (N.eqb (block_of_thread t) b) eqn:Eb; cbn [forallb] in *.
  - apply andb_true_iff in All as [Pt All]; apply andb_true_iff; split.
    + apply (Imp 0 t u R0); [rewrite <- (Blk _ _ _ R0); apply N.eqb_eq; exact Eb|exact Pt].
    + exact (IH (fun i => R (S i)) us L (fun i => Rel (S i)) (fun i => Blk (S i)) (fun i => Imp (S i)) All).
  - exact (IH (fun i => R (S i)) us L (fun i => Rel (S i)) (fun i => Blk (S i)) (fun i => Imp (S i)) All).
Qed.

(** ** Block releases on both sides *)
Lemma waiting_matches_intro : forall token t w, collective_wait t = Some w -> wait_occurrence w = token ->
  collective_generation t = occurrence_generation token -> waiting_matches token t = true.
Proof.
  intros token t w Hw Ho Hg; unfold waiting_matches; rewrite Hw, Ho, Hg.
  rewrite (proj2 (occurrence_eqb_spec token token) eq_refl), N.eqb_refl; reflexivity.
Qed.
Lemma occurrence_ext : forall a b, occurrence_site a = occurrence_site b -> occurrence_loops a = occurrence_loops b ->
  occurrence_generation a = occurrence_generation b -> a = b.
Proof. intros [x y z] [x' y' z']; cbn; intros -> -> ->; reflexivity. Qed.
Lemma loops_phase_base : forall G E E', active_loop_indices (phase_base G E) = active_loop_indices (phase_base G E').
Proof. reflexivity. Qed.

Lemma match_forward : forall G off E E' t u t' u' wt wu, thread_rel G off E t u -> collective_wait t = Some wt ->
  collective_wait u = Some wu -> thread_rel G off E' t' u' -> waiting_matches (wait_occurrence wt) t' = true ->
  waiting_matches (wait_occurrence wu) u' = true /\ exists wt' wu', collective_wait t' = Some wt' /\ collective_wait u' = Some wu'.
Proof.
  intros G off E E' t u t' u' wt wu (_ & _ & W) Wt Wu (_ & Gen' & W') M.
  rewrite Wt, Wu in W. destruct W as (Site & NG & _ & Lu & Og & _).
  destruct (waiting_matches_sound _ _ M) as (wt' & Wt' & Ot & Gt). rewrite Wt' in W'.
  destruct (collective_wait u') as [wu'|] eqn:Wu'.
  - destruct W' as (Site' & _ & _ & Lu' & Og' & _). split; [|exists wt', wu'; auto].
    apply (waiting_matches_intro _ _ wu' Wu').
    + apply occurrence_ext; [rewrite <- Site', Ot; exact Site|rewrite Lu, Lu'; reflexivity|].
      rewrite Ot in Og'; rewrite Og in Og'; apply N.add_cancel_l in Og'; symmetry; exact Og'.
    + rewrite Og in Gt; rewrite Gt in Gen'; apply N.add_cancel_l in Gen'; symmetry; exact Gen'.
  - exfalso; destruct W' as (_ & S' & _). rewrite Ot, Site in S'. exact (NG S').
Qed.
Lemma match_backward : forall G off E E' t u t' u' wt wu, thread_rel G off E t u -> collective_wait t = Some wt ->
  collective_wait u = Some wu -> thread_rel G off E' t' u' -> waiting_matches (wait_occurrence wu) u' = true ->
  waiting_matches (wait_occurrence wt) t' = true /\ exists wt' wu', collective_wait t' = Some wt' /\ collective_wait u' = Some wu'.
Proof.
  intros G off E E' t u t' u' wt wu (_ & _ & W) Wt Wu (_ & Gen' & W') M.
  rewrite Wt, Wu in W. destruct W as (Site & NG & Lt & _ & Og & _).
  destruct (waiting_matches_sound _ _ M) as (wu' & Wu' & Ou & Gu). rewrite Wu' in W'.
  destruct (collective_wait t') as [wt'|] eqn:Wt'; [|contradiction].
  destruct W' as (Site' & _ & Lt' & _ & Og' & _). split; [|exists wt', wu'; auto].
  apply (waiting_matches_intro _ _ wt' Wt').
  - apply occurrence_ext; [rewrite Site', Ou; symmetry; exact Site|rewrite Lt, Lt'; reflexivity|].
    rewrite Og', Og, Ou; reflexivity.
  - rewrite Gen', Gu, Og; reflexivity.
Qed.
Lemma release_pair : forall G off E t u b, thread_rel G off E t u ->
  (block_of_thread t = b -> exists wt wu, collective_wait t = Some wt /\ collective_wait u = Some wu) ->
  thread_rel G off E (release_thread b t) (release_thread b u).
Proof.
  intros G off E t u b Rel Both. pose proof (thread_rel_block _ _ _ _ _ Rel) as Blk.
  unfold release_thread; rewrite <- Blk.
  destruct (N.eqb_spec (block_of_thread t) b) as [Eb|Nb]; [|exact Rel].
  destruct (Both Eb) as (wt & wu & Wt & Wu). rewrite Wt, Wu.
  destruct Rel as (Ctx & Gen & W). rewrite Wt, Wu in W.
  destruct W as (_ & _ & _ & _ & _ & env & n & Ln & Rt & Ru).
  split; [exact Ctx|split; [cbn; rewrite Gen; lia|]]. cbn [collective_wait thread_state collective_thread].
  right; right. rewrite Rt, Ru. do 9 eexists; split; [reflexivity|split; [reflexivity|]].
  apply FramesTop; do 4 (split; [reflexivity|]); exists n; auto.
Qed.

(** ** Whole states *)
Lemma phase_rel_lists : forall G off st c, phase_rel G off st c ->
  rel_lists G off (collective_threads (grid_collective st)) (collective_threads c).
Proof. intros G off st c (_ & _ & _ & _ & _ & _ & L & R); split; [exact L|exact R]. Qed.
Lemma in_block_participants : forall b ts i t, nth_error ts i = Some t -> block_of_thread t = b ->
  In t (block_participants b ts).
Proof.
  intros b ts i t Nt Bt; unfold block_participants; apply filter_In; split; [exact (nth_error_In _ _ Nt)|].
  apply N.eqb_eq; exact Bt.
Qed.
Lemma release_lists_forward : forall G off ts us i t u wt wu, rel_lists G off ts us ->
  nth_error ts i = Some t -> nth_error us i = Some u -> collective_wait t = Some wt -> collective_wait u = Some wu ->
  forallb (waiting_matches (wait_occurrence wt)) (block_participants (block_of_thread t) ts) = true ->
  forallb (waiting_matches (wait_occurrence wu)) (block_participants (block_of_thread u) us) = true /\
  rel_lists G off (map (release_thread (block_of_thread t)) ts) (map (release_thread (block_of_thread u)) us).
Proof.
  intros G off ts us i t u wt wu (L & R) Nt Nu Wt Wu All. pose proof (R i t u Nt Nu) as Rtu.
  rewrite <- (thread_rel_block _ _ _ _ _ Rtu). split.
  - apply (block_forallb_transfer (fun j t' u' => thread_rel G off (Ep j) t' u') (waiting_matches (wait_occurrence wt))
      (waiting_matches (wait_occurrence wu)) (block_of_thread t) ts us L R
      (fun j t' u' H => thread_rel_block _ _ _ _ _ H)); [|exact All].
    intros j t' u' Rel _ M; exact (proj1 (match_forward _ _ _ _ _ _ _ _ _ _ Rtu Wt Wu Rel M)).
  - apply (rel_lists_map G off G off _ _ ts us (conj L R)).
    intros j t' u' Nt' Nu' Rel; apply release_pair; [exact Rel|]. intros Bt'.
    exact (proj2 (match_forward _ _ _ _ _ _ _ _ _ _ Rtu Wt Wu Rel
      (proj1 (forallb_forall _ _) All t' (in_block_participants _ _ _ _ Nt' Bt')))).
Qed.
Lemma release_lists_backward : forall G off ts us i t u wt wu, rel_lists G off ts us ->
  nth_error ts i = Some t -> nth_error us i = Some u -> collective_wait t = Some wt -> collective_wait u = Some wu ->
  forallb (waiting_matches (wait_occurrence wu)) (block_participants (block_of_thread u) us) = true ->
  forallb (waiting_matches (wait_occurrence wt)) (block_participants (block_of_thread t) ts) = true /\
  rel_lists G off (map (release_thread (block_of_thread t)) ts) (map (release_thread (block_of_thread u)) us).
Proof.
  intros G off ts us i t u wt wu (L & R) Nt Nu Wt Wu All. pose proof (R i t u Nt Nu) as Rtu.
  rewrite (thread_rel_block _ _ _ _ _ Rtu). split.
  - apply (block_forallb_transfer (fun j u' t' => thread_rel G off (Ep j) t' u') (waiting_matches (wait_occurrence wu))
      (waiting_matches (wait_occurrence wt)) (block_of_thread u) us ts (eq_sym L)
      (fun j u' t' Hu Ht => R j t' u' Ht Hu) (fun j u' t' H => eq_sym (thread_rel_block _ _ _ _ _ H))); [|exact All].
    intros j u' t' Rel _ M; exact (proj1 (match_backward _ _ _ _ _ _ _ _ _ _ Rtu Wt Wu Rel M)).
  - apply (rel_lists_map G off G off _ _ ts us (conj L R)).
    intros j t' u' Nt' Nu' Rel; apply release_pair; [exact Rel|]. intros Bt'.
    rewrite (thread_rel_block _ _ _ _ _ Rel) in Bt'.
    exact (proj2 (match_backward _ _ _ _ _ _ _ _ _ _ Rtu Wt Wu Rel
      (proj1 (forallb_forall _ _) All u' (in_block_participants _ _ _ _ Nu' Bt')))).
Qed.

Definition preludes_ok (G : nat) (c : barrier_state) : Prop :=
  forall i u, nth_error (collective_threads c) i = Some u -> prelude_ok G (Ep i) u.
Definition tails_ok (st : grid_state) : Prop := forall t, In t (collective_threads (grid_collective st)) -> tail_ok t.

Theorem phase_forward : forall G off st c a st1, G < trip -> phase_rel G off st c -> preludes_ok G c -> tails_ok st ->
  grid_step a st = Returned st1 -> a <> ReleaseGrid ->
  exists a' c1, collective_action a' c = Returned c1 /\ phase_rel G off st1 c1.
Proof.
  intros G off st c a st1 Lt Rel Pre Tail Step NotRelease.
  pose proof (phase_rel_lists _ _ _ _ Rel) as (L & R).
  destruct Rel as (Sg & Cg & Sc & Cc & Sites & Mem & _).
  destruct a as [i|i|]; [| |contradiction]; cbn [grid_step] in Step.
  - unfold advance_grid in Step.
    destruct (nth_error (collective_threads (grid_collective st)) i) as [t|] eqn:Nt; [|discriminate].
    destruct (nth_pair _ _ _ _ L Nt) as (u & Nu).
    destruct (grid_arrive (collective_settings (grid_collective st)) t) as [t1|] eqn:Ga.
    + injection Step as <-. rewrite Sg in Ga.
      destruct (thread_arrive_forward _ _ _ _ _ (collective_memory c) _ (R i t u Nt Nu) Ga) as (u1 & Su & Rel1).
      exists (AdvanceThread i), (with_collective c (replace_collective i u1 (collective_threads c)) (collective_memory c)
        (collective_publications c)).
      split; [cbn [collective_action]; unfold advance_collective; rewrite Nu, Sc, Cc, Su; reflexivity|].
      destruct (rel_lists_replace _ _ _ _ _ t1 u1 (conj L R) (nth_some_lt _ _ _ Nt) Rel1) as (L1 & R1).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj L1 R1))))))); cbn; first [assumption|reflexivity].
    + destruct (advance_collective i (grid_collective st)) as [next|r| |r|r] eqn:Ac; cbn [bind_execution] in Step;
        try discriminate. injection Step as <-.
      unfold advance_collective in Ac; rewrite Nt in Ac.
      destruct (step_collective_thread _ _ t _) as [[t1 m1]|r| |r|r] eqn:St; cbn [bind_execution] in Ac; try discriminate.
      injection Ac as <-. rewrite Sg, Cg in St.
      destruct (thread_forward _ _ _ _ _ _ _ _ Lt (R i t u Nt Nu) (Pre i u Nu) (Tail t (nth_error_In _ _ Nt)) St)
        as (u1 & Su & Rel1 & _).
      exists (AdvanceThread i), (with_collective c (replace_collective i u1 (collective_threads c)) m1
        (collective_publications c)).
      split; [cbn [collective_action]; unfold advance_collective; rewrite Nu, Sc, Cc, <- Mem, Su; reflexivity|].
      destruct (rel_lists_replace _ _ _ _ _ t1 u1 (conj L R) (nth_some_lt _ _ _ Nt) Rel1) as (L1 & R1).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj L1 R1))))))); cbn; first [assumption|reflexivity].
  - unfold release_block_grid in Step.
    destruct (nth_error (collective_threads (grid_collective st)) i) as [t|] eqn:Nt; [|discriminate].
    destruct (nth_pair _ _ _ _ L Nt) as (u & Nu).
    destruct (grid_waitingb (grid_sites st) t) eqn:Gw; [discriminate|].
    destruct (release_block i (grid_collective st)) as [next|r| |r|r] eqn:Rb; cbn [bind_execution] in Step; try discriminate.
    injection Step as <-. unfold release_block in Rb; rewrite Nt in Rb.
    destruct (collective_wait t) as [wt|] eqn:Wt; [|discriminate].
    destruct (barrier_capabilities_check _ && block_completeb _ _ _) eqn:Cap; [|discriminate].
    destruct (forallb _ _) eqn:All; [|discriminate]. injection Rb as <-.
    pose proof (R i t u Nt Nu) as Rtu. destruct (collective_wait u) as [wu|] eqn:Wu.
    2:{ exfalso; destruct Rtu as (_ & _ & W); rewrite Wt, Wu in W; destruct W as (_ & Site & _).
        unfold grid_waitingb in Gw; rewrite Wt, Sites, Site in Gw; cbn in Gw; rewrite N.eqb_refl in Gw; discriminate. }
    destruct (release_lists_forward _ _ _ _ _ _ _ _ _ (conj L R) Nt Nu Wt Wu All) as (All' & L1 & R1).
    exists (ReleaseBlock i), (with_collective c (map (release_thread (block_of_thread u)) (collective_threads c))
      (collective_memory c) ({| publication_block := block_of_thread u; publication_occurrence := wait_occurrence wu;
        publication_participants := collective_owners (block_participants (block_of_thread u) (collective_threads c)) |}
        :: collective_publications c)).
    split.
    + cbn [collective_action]; unfold release_block; rewrite Nu, Wu, Cc, Sc.
      rewrite <- (thread_rel_block _ _ _ _ _ Rtu), <- (rel_lists_owners _ _ _ _ (conj L R)).
      rewrite Cg, Sg in Cap; rewrite Cap. rewrite (thread_rel_block _ _ _ _ _ Rtu), All'; reflexivity.
    + refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj L1 R1))))))); cbn; first [assumption|reflexivity].
Qed.

Theorem phase_backward : forall G off st c a c1, G < trip -> phase_rel G off st c -> preludes_ok G c -> tails_ok st ->
  collective_action a c = Returned c1 -> exists a' st1, a' <> ReleaseGrid /\ grid_step a' st = Returned st1 /\
    phase_rel G off st1 c1.
Proof.
  intros G off st c a c1 Lt Rel Pre Tail Step.
  pose proof (phase_rel_lists _ _ _ _ Rel) as (L & R).
  destruct Rel as (Sg & Cg & Sc & Cc & Sites & Mem & _).
  destruct a as [i|i]; cbn [collective_action] in Step.
  - unfold advance_collective in Step.
    destruct (nth_error (collective_threads c) i) as [u|] eqn:Nu; [|discriminate].
    destruct (nth_pair_rev _ _ _ _ L Nu) as (t & Nt).
    destruct (step_collective_thread _ _ u _) as [[u1 m1]|r| |r|r] eqn:Su; cbn [bind_execution] in Step; try discriminate.
    injection Step as <-. rewrite Sc, Cc in Su.
    destruct (thread_backward _ _ _ _ _ _ _ _ Lt (R i t u Nt Nu) (Pre i u Nu) (Tail t (nth_error_In _ _ Nt)) Su)
      as (t1 & [(Ga & ->)|(Ga & St)] & Rel1);
      destruct (rel_lists_replace _ _ _ _ _ t1 u1 (conj L R) (nth_some_lt _ _ _ Nt) Rel1) as (L1 & R1).
    + exists (GridAdvance i), (with_grid_collective st (with_collective (grid_collective st)
        (replace_collective i t1 (collective_threads (grid_collective st))) (collective_memory (grid_collective st))
        (collective_publications (grid_collective st)))).
      split; [discriminate|]. split; [cbn [grid_step]; unfold advance_grid; rewrite Nt, Sg, Ga; reflexivity|].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj L1 R1))))))); cbn; first [assumption|reflexivity].
    + exists (GridAdvance i), (with_grid_collective st (with_collective (grid_collective st)
        (replace_collective i t1 (collective_threads (grid_collective st))) m1
        (collective_publications (grid_collective st)))).
      split; [discriminate|]. split; [cbn [grid_step]; unfold advance_grid; rewrite Nt, Sg, Ga; unfold advance_collective; rewrite Nt, Sg, Cg, Mem, St;
        reflexivity|].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj L1 R1))))))); cbn; first [assumption|reflexivity].
  - unfold release_block in Step.
    destruct (nth_error (collective_threads c) i) as [u|] eqn:Nu; [|discriminate].
    destruct (nth_pair_rev _ _ _ _ L Nu) as (t & Nt).
    destruct (collective_wait u) as [wu|] eqn:Wu; [|discriminate].
    destruct (barrier_capabilities_check _ && block_completeb _ _ _) eqn:Cap; [|discriminate].
    destruct (forallb _ _) eqn:All; [|discriminate]. injection Step as <-.
    pose proof (R i t u Nt Nu) as Rtu. destruct (collective_wait t) as [wt|] eqn:Wt.
    2:{ exfalso; destruct Rtu as (_ & _ & W); rewrite Wt, Wu in W; exact W. }
    destruct (release_lists_backward _ _ _ _ _ _ _ _ _ (conj L R) Nt Nu Wt Wu All) as (All' & L1 & R1).
    assert (Gw : grid_waitingb (grid_sites st) t = false).
    { destruct Rtu as (_ & _ & W); rewrite Wt, Wu in W; destruct W as (Site & NG & _).
      unfold grid_waitingb; rewrite Wt, Sites, Site; cbn. rewrite orb_false_r. apply N.eqb_neq; intros E; exact (NG E). }
    exists (GridReleaseBlock i), (with_grid_collective st (with_collective (grid_collective st)
      (map (release_thread (block_of_thread t)) (collective_threads (grid_collective st)))
      (collective_memory (grid_collective st))
      ({| publication_block := block_of_thread t; publication_occurrence := wait_occurrence wt;
          publication_participants := collective_owners (block_participants (block_of_thread t)
            (collective_threads (grid_collective st))) |} :: collective_publications (grid_collective st)))).
    split; [discriminate|]. split.
    + cbn [grid_step]; unfold release_block_grid; rewrite Nt, Gw. unfold release_block; rewrite Nt, Wt, Cg, Sg.
      rewrite (thread_rel_block _ _ _ _ _ Rtu) at 1. rewrite (rel_lists_owners _ _ _ _ (conj L R)).
      rewrite Cc, Sc in Cap; rewrite Cap, All'; reflexivity.
    + refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj L1 R1))))))); cbn; first [assumption|reflexivity].
Qed.

(** Related states make the same accesses, so the grid state's frontier is the phase state's. *)
Lemma traced_advance_transfer : forall G off st c i left events, G < trip -> phase_rel G off st c -> preludes_ok G c ->
  tails_ok st -> traced_action (AdvanceThread i) (grid_collective st) = Returned (left, events) ->
  exists left', traced_action (AdvanceThread i) c = Returned (left', events).
Proof.
  intros G off st c i left events Lt Rel Pre Tail Tr.
  pose proof (phase_rel_lists _ _ _ _ Rel) as (L & R).
  destruct Rel as (Sg & Cg & Sc & Cc & Sites & Mem & _).
  unfold traced_action in Tr; cbn [collective_action] in Tr.
  destruct (advance_collective i (grid_collective st)) as [next|r| |r|r] eqn:Ac; cbn [bind_execution] in Tr; try discriminate.
  unfold advance_collective in Ac.
  destruct (nth_error (collective_threads (grid_collective st)) i) as [t|] eqn:Nt; [|discriminate].
  destruct (nth_pair _ _ _ _ L Nt) as (u & Nu).
  destruct (step_collective_thread _ _ t _) as [[t1 m1]|r| |r|r] eqn:St; cbn [bind_execution] in Ac; try discriminate.
  injection Ac as <-. rewrite Sg, Cg in St.
  destruct (thread_forward _ _ _ _ _ _ _ _ Lt (R i t u Nt Nu) (Pre i u Nu) (Tail t (nth_error_In _ _ Nt)) St)
    as (u1 & Su & _ & Acc).
  unfold action_events in Tr; rewrite Nt, Sg in Tr.
  destruct (thread_access iw cfg (pctx t) (thread_state (collective_thread t)) (collective_memory (grid_collective st)))
    as [acc|r| |r|r] eqn:A; cbn [bind_execution] in Tr; try discriminate. injection Tr as _ <-.
  exists (with_collective c (replace_collective i u1 (collective_threads c)) m1 (collective_publications c)).
  unfold traced_action; cbn [collective_action]; unfold advance_collective; rewrite Nu, Sc, Cc, <- Mem, Su.
  cbn [bind_execution]. unfold action_events; rewrite Nu, Sc, <- Mem, <- Acc. reflexivity.
Qed.
Theorem phase_frontier : forall G off st c, G < trip -> phase_rel G off st c -> preludes_ok G c -> tails_ok st ->
  frontier_nonconflicting c -> frontier_nonconflicting (grid_collective st).
Proof.
  intros G off st c Lt Rel Pre Tail F first second left right fe se Ne T1 T2 a b Ia Ib.
  destruct (traced_advance_transfer _ _ _ _ _ _ _ Lt Rel Pre Tail T1) as (left' & T1').
  destruct (traced_advance_transfer _ _ _ _ _ _ _ Lt Rel Pre Tail T2) as (right' & T2').
  exact (F first second left' right' fe se Ne T1' T2' a b Ia Ib).
Qed.

(** ** Launch shapes *)
Variable participants : list kernel_participant.
Definition seed_of (body : structured_region) (p : kernel_participant) :=
  {| seed_context := participant_context p; seed_body := body; seed_environment := participant_environment p |}.
Definition start_of (body : structured_region) (p : kernel_participant) := start_collective (start_thread (seed_of body p)).

Lemma check_pool_bound : forall pool, check_pool settings pool = Returned tt -> forall t, In t pool ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context t) = Returned tt.
Proof.
  induction pool as [|t pool IH]; intros H x In; [contradiction|cbn in H].
  destruct (check_bound_launch_context _ _ (thread_context t)) as [[]|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct In as [<-|In]; [exact E|exact (IH H x In)].
Qed.
Lemma init_interleaving_shape : forall body memory init,
  initialize_interleaving settings (map (seed_of body) participants) memory = Returned init ->
  machine_threads init = map start_thread (map (seed_of body) participants) /\
  forall t, In t (machine_threads init) -> check_bound_launch_context (settings_limits settings) (settings_shape settings)
    (thread_context t) = Returned tt.
Proof.
  intros body memory init H; unfold initialize_interleaving in H.
  destruct (check_launch _ _) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  destruct (check_pool _ _) as [[]|r| |r|r] eqn:P; cbn [bind_execution] in H; try discriminate.
  destruct (owners_distinctb _); [|discriminate]. injection H as <-; split; [reflexivity|].
  exact (check_pool_bound _ P).
Qed.
Lemma init_barriers_shape : forall body memory c0,
  initialize_barriers settings capabilities body participants memory = Returned c0 ->
  collective_settings c0 = settings /\ collective_capabilities c0 = capabilities /\ collective_memory c0 = memory /\
  collective_threads c0 = map (start_of body) participants /\
  forall t, In t (collective_threads c0) -> bound_ok t.
Proof.
  intros body memory c0 H; unfold initialize_barriers in H.
  destruct (_ && _ && _); [|discriminate].
  destruct (initialize_interleaving _ _ _) as [init|r| |r|r] eqn:I; cbn [bind_execution] in H; try discriminate.
  destruct (init_interleaving_shape _ _ _ I) as (Th & B).
  destruct (full_blocksb _ _); [|discriminate]. injection H as <-; cbn.
  repeat split; [rewrite Th; unfold start_of; rewrite !map_map; reflexivity|].
  intros t In; apply in_map_iff in In as (x & <- & In); exact (B x In).
Qed.
Lemma init_grid_shape : forall memory st0,
  initialize_grid settings capabilities (persistent_body spec) participants memory = Returned st0 ->
  collective_settings (grid_collective st0) = settings /\ collective_capabilities (grid_collective st0) = capabilities /\
  collective_memory (grid_collective st0) = memory /\ grid_sites st0 = [gsite] /\ grid_publications st0 = [] /\
  collective_threads (grid_collective st0) = map (start_of (persistent_body spec)) participants /\
  forall t, In t (collective_threads (grid_collective st0)) -> bound_ok t.
Proof.
  intros memory st0 H; unfold initialize_grid in H.
  destruct (_ && _ && _); [|discriminate].
  destruct (initialize_interleaving _ _ _) as [init|r| |r|r] eqn:I; cbn [bind_execution] in H; try discriminate.
  destruct (init_interleaving_shape _ _ _ I) as (Th & B).
  destruct (full_blocksb _ _); [|discriminate]. injection H as <-; cbn.
  repeat split; [exact (proj2 (proj2 (proj2 (check_parts spec Check))))|rewrite Th; unfold start_of; rewrite !map_map; reflexivity|].
  intros t In; apply in_map_iff in In as (x & <- & In); exact (B x In).
Qed.

(** The first phase starts related. *)
Theorem phase_start_zero : forall memory st0 c0,
  initialize_grid settings capabilities (persistent_body spec) participants memory = Returned st0 ->
  initialize_barriers settings capabilities (phase_body 0) participants memory = Returned c0 -> phase_rel 0 0 st0 c0.
Proof.
  intros memory st0 c0 Hg Hc.
  destruct (init_grid_shape _ _ Hg) as (Sg & Cg & Mg & Sites & _ & Tg & _).
  destruct (init_barriers_shape _ _ _ Hc) as (Sc & Cc & Mc & Tc & _).
  refine (conj Sg (conj Cg (conj Sc (conj Cc (conj Sites (conj _ (conj _ _))))))).
  - rewrite Mg, Mc; reflexivity.
  - rewrite Tg, Tc, !length_map; reflexivity.
  - intros i t u Ht Hu. rewrite Tg, nth_error_map in Ht; rewrite Tc, nth_error_map in Hu.
    destruct (nth_error participants i) as [p|]; [|discriminate]. injection Ht as <-; injection Hu as <-.
    split; [reflexivity|split; [reflexivity|]]. cbn. left; split; [reflexivity|].
    do 9 eexists; split; [reflexivity|split; [reflexivity|]]. apply FramesTop.
    do 4 (split; [reflexivity|]). left; exists 0; split; [rewrite length_prologue_list; lia|split; reflexivity].
Qed.

(** Contexts never change. *)
Definition contexts (ts : list barrier_thread) := map (fun t => thread_context (collective_thread t)) ts.
Lemma reachable_contexts : forall c0 c, reachable_collective c0 c ->
  contexts (collective_threads c) = contexts (collective_threads c0) /\
  collective_settings c = collective_settings c0 /\ collective_capabilities c = collective_capabilities c0.
Proof.
  intros c0 c H; induction H as [|c next action events _ IH Tr]; [auto|].
  destruct IH as (IHc & IHs & IHk). pose proof (traced_collective _ _ _ _ Tr) as A.
  destruct action as [i|i]; cbn [collective_action] in A.
  - destruct (advance_collective_local _ _ _ A) as (S & K & Cx & _); unfold contexts in *; rewrite Cx, S, K; auto.
  - destruct (release_block_contexts_memory _ _ _ A) as (S & K & Cx & _); unfold contexts in *; rewrite Cx, S, K; auto.
Qed.
Lemma contexts_nth : forall ts us i t u, contexts ts = contexts us -> nth_error ts i = Some t -> nth_error us i = Some u ->
  thread_context (collective_thread t) = thread_context (collective_thread u).
Proof.
  intros ts us i t u E Ht Hu. assert (H := f_equal (fun l => nth_error l i) E); cbn in H. unfold contexts in H.
  rewrite !nth_error_map, Ht, Hu in H; injection H as H; exact H.
Qed.
Lemma contexts_length : forall ts us, contexts ts = contexts us -> length ts = length us.
Proof. intros ts us E; apply (f_equal (@length _)) in E; unfold contexts in E; rewrite !length_map in E; exact E. Qed.

(** A grid release needs every phase thread finished. *)
Theorem release_all_finished : forall G off st c st1, phase_rel G off st c -> release_grid st = Returned st1 ->
  collective_finished c.
Proof.
  intros G off st c st1 Rel Hr.
  pose proof (phase_rel_lists _ _ _ _ Rel) as (L & R). destruct Rel as (_ & _ & _ & _ & Sites & _).
  destruct (release_grid_all_waiting _ _ Hr) as (token & Site & All & _).
  unfold collective_finished; apply Forall_forall; intros u In.
  destruct (In_nth_error _ _ In) as (i & Nu). destruct (nth_pair_rev _ _ _ _ L Nu) as (t & Nt).
  destruct (waiting_matches_sound _ _ (All t (nth_error_In _ _ Nt))) as (wt & Wt & Ot & _).
  destruct (R i t u Nt Nu) as (_ & _ & W). rewrite Wt in W.
  rewrite Sites in Site; apply grid_siteb_single in Site.
  destruct (collective_wait u) as [wu|] eqn:Wu.
  - destruct W as (S1 & S2 & _). rewrite Ot, Site in S1. exfalso; exact (S2 (eq_sym S1)).
  - destruct W as (Fin & _); split; [exact Fin|reflexivity].
Qed.

Lemma release_grid_settings : forall st st1, release_grid st = Returned st1 ->
  collective_settings (grid_collective st1) = collective_settings (grid_collective st) /\
  collective_capabilities (grid_collective st1) = collective_capabilities (grid_collective st) /\
  grid_sites st1 = grid_sites st.
Proof.
  intros st st1 H; unfold release_grid in H.
  destruct (collective_threads (grid_collective st)) as [|first rest]; [discriminate|].
  destruct (collective_wait first) as [w|]; [|discriminate].
  destruct (grid_siteb _ _); [|discriminate]. destruct (forallb _ _); [|discriminate].
  injection H as <-; repeat split.
Qed.

(** After the release, the next phase starts related to the phase state whose threads have run their prologue. *)
Theorem phase_next : forall G off st c st1 c', phase_rel G off st c -> release_grid st = Returned st1 ->
  collective_settings c' = settings -> collective_capabilities c' = capabilities ->
  collective_memory c' = collective_memory (grid_collective st) ->
  contexts (collective_threads c') = contexts (collective_threads c) ->
  (forall i u, nth_error (collective_threads c') i = Some u ->
     thread_state (collective_thread u) = ThreadRunning ReturnExit [] (phase_tail3 (S G)) (Ep i) FinishThread /\
     collective_wait u = None /\ collective_generation u = 0%N) ->
  exists off', phase_rel (S G) off' st1 c'.
Proof.
  intros G off st c st1 c' Rel Hr Sc' Cc' Mc' Cx Start.
  pose proof (phase_rel_lists _ _ _ _ Rel) as (L & R). destruct Rel as (Sg & Cg & _ & _ & Sites & Mem & _).
  destruct (release_grid_all_waiting _ _ Hr) as (token & Site & All & Mr & Tr & _).
  exists (N.succ (occurrence_generation token)).
  assert (Lc : length (collective_threads c) = length (collective_threads c')) by (symmetry; exact (contexts_length _ _ Cx)).
  destruct (release_grid_settings _ _ Hr) as (Sr & Kr & Gr).
  refine (conj _ (conj _ (conj Sc' (conj Cc' (conj _ (conj _ (conj _ _))))))).
  - rewrite Sr; exact Sg.
  - rewrite Kr; exact Cg.
  - rewrite Gr; exact Sites.
  - rewrite Mr, Mc'; reflexivity.
  - rewrite Tr, length_map, L, Lc; reflexivity.
  - intros i t' u Ht Hu. rewrite Tr, nth_error_map in Ht.
    destruct (nth_error (collective_threads (grid_collective st)) i) as [t|] eqn:Nt; [|discriminate]. injection Ht as <-.
    destruct (nth_pair _ _ _ _ L Nt) as (u0 & Nu0).
    destruct (waiting_matches_sound _ _ (All t (nth_error_In _ _ Nt))) as (wt & Wt & Ot & Gt).
    destruct (R i t u0 Nt Nu0) as (Ctx & _ & W). rewrite Wt in W.
    rewrite Sites in Site; apply grid_siteb_single in Site.
    destruct (collective_wait u0) as [wu|] eqn:Wu.
    { exfalso; destruct W as (S1 & S2 & _). rewrite Ot, Site in S1. exact (S2 (eq_sym S1)). }
    destruct W as (_ & _ & _ & _ & env & Res).
    destruct (Start i u Hu) as (Su & Wu' & Gu).
    split; [unfold grid_release_thread; rewrite Wt; cbn; rewrite Ctx; exact (contexts_nth _ _ _ _ _ (eq_sym Cx) Nu0 Hu)|].
    split; [unfold grid_release_thread; rewrite Wt; cbn; rewrite Gu, Gt; lia|].
    unfold grid_release_thread; rewrite Wt, Wu'; cbn [collective_wait thread_state collective_thread].
    right; left. split; [lia|split; [exists env; rewrite Res, Nat.sub_succ, Nat.sub_0_r; reflexivity|split; [exact Su|exact Gu]]].
Qed.

(** ** Running every thread's prologue first *)
Lemma reachable_trans : forall a b c, reachable_collective a b -> reachable_collective b c -> reachable_collective a c.
Proof. intros a b c Hab Hbc; induction Hbc as [|x y action events _ IH Tr]; [exact Hab|exact (ReachAction _ _ _ _ _ IH Tr)]. Qed.
Lemma reachable_action : forall a b action c, reachable_collective a b -> collective_action action b = Returned c ->
  reachable_collective a c.
Proof.
  intros a b action c R A; destruct (collective_action_traced _ _ _ A) as (events & T); exact (ReachAction _ _ _ _ _ R T).
Qed.

Lemma lift_phase_run : forall ctxp control m steps final m', phase_run iw cfg ctxp control m steps final m' ->
  forall c i t, nth_error (collective_threads c) i = Some t -> collective_wait t = None ->
  thread_state (collective_thread t) = control -> pctx t = ctxp -> bound_ok t -> collective_memory c = m ->
  collective_settings c = settings -> collective_capabilities c = capabilities ->
  exists c', reachable_collective c c' /\ collective_settings c' = settings /\ collective_capabilities c' = capabilities /\
    collective_memory c' = m' /\ length (collective_threads c') = length (collective_threads c) /\
    (forall j, j <> i -> nth_error (collective_threads c') j = nth_error (collective_threads c) j) /\
    exists u, nth_error (collective_threads c') i = Some u /\ thread_state (collective_thread u) = final /\
      collective_wait u = None /\ collective_generation u = collective_generation t /\
      thread_context (collective_thread u) = thread_context (collective_thread t).
Proof.
  intros ctxp control m steps final m' Run; induction Run as [control m|control m next nm obs rest final fm St Acc Run IH];
    intros c i t Nt Wt Ct Pt Bt Mc Sc Cc.
  - exists c; split; [constructor|]. do 5 (split; [auto|]). exists t; auto.
  - set (t1 := advance_thread t next).
    set (c1 := with_collective c (replace_collective i t1 (collective_threads c)) nm (collective_publications c)).
    assert (A : collective_action (AdvanceThread i) c = Returned c1).
    { cbn [collective_action]; unfold advance_collective; rewrite Nt, Sc, Cc, Mc.
      rewrite (step_collective_plain_intro t m next nm); [reflexivity| |exact Bt|exact Wt|].
      - rewrite Ct; exact (step_thread_plain_head _ _ _ _ St).
      - rewrite Ct, Pt; exact St. }
    assert (Lt : i < length (collective_threads c)) by exact (nth_some_lt _ _ _ Nt).
    destruct (IH c1 i t1) as (c' & R' & S' & K' & M' & L' & F' & u & Nu & Su & Wu & Gu & Xu);
      [unfold c1; cbn; apply nth_replace_same; exact Lt|reflexivity|reflexivity|exact Pt|exact Bt|reflexivity|
       exact Sc|exact Cc|].
    exists c'; split; [exact (reachable_trans _ _ _ (reachable_action _ _ _ _ (ReachInitial c) A) R')|].
    do 3 (split; [assumption|]). split; [rewrite L'; unfold c1; cbn; apply length_replace|].
    split; [intros j Ne; rewrite (F' j Ne); unfold c1; cbn; exact (nth_replace_other _ _ _ _ Ne)|].
    exists u; auto.
Qed.

Theorem lift_preludes : forall G M c0, initialize_barriers settings capabilities (phase_body G) participants M = Returned c0 ->
  (forall i p, nth_error participants i = Some p -> exists steps,
     phase_run iw cfg (PhysicalContext (settings_limits settings) (participant_context p))
       (initial_thread_control (phase_body G) (participant_environment p)) M steps
       (ThreadRunning ReturnExit [] (phase_tail3 G) (Ep i) FinishThread) M) ->
  exists c', reachable_collective c0 c' /\ collective_settings c' = settings /\ collective_capabilities c' = capabilities /\
    collective_memory c' = M /\ contexts (collective_threads c') = contexts (collective_threads c0) /\
    forall i u, nth_error (collective_threads c') i = Some u ->
      thread_state (collective_thread u) = ThreadRunning ReturnExit [] (phase_tail3 G) (Ep i) FinishThread /\
      collective_wait u = None /\ collective_generation u = 0%N.
Proof.
  intros G M c0 Init Runs. destruct (init_barriers_shape _ _ _ Init) as (S0 & K0 & M0' & T0 & B0).
  assert (Strong : forall k, exists c', reachable_collective c0 c' /\ collective_settings c' = settings /\
    collective_capabilities c' = capabilities /\ collective_memory c' = M /\
    length (collective_threads c') = length (collective_threads c0) /\
    forall i u, nth_error (collective_threads c') i = Some u ->
      (i < k -> thread_state (collective_thread u) = ThreadRunning ReturnExit [] (phase_tail3 G) (Ep i) FinishThread /\
         collective_wait u = None /\ collective_generation u = 0%N /\
         exists u0, nth_error (collective_threads c0) i = Some u0 /\
           thread_context (collective_thread u) = thread_context (collective_thread u0)) /\
      (k <= i -> nth_error (collective_threads c0) i = Some u)).
  { induction k as [|k IH].
    - exists c0; split; [constructor|]. do 4 (split; [auto|]). intros i u Nu; split; [lia|auto].
    - destruct IH as (c' & R' & S' & K' & M' & L' & P').
      destruct (nth_error (collective_threads c') k) as [t|] eqn:Nt.
      2:{ exists c'; split; [exact R'|]. do 4 (split; [auto|]). intros i u Nu.
          assert (i < k). { pose proof (nth_some_lt _ _ _ Nu). apply nth_error_None in Nt. lia. }
          split; [intros _; exact (proj1 (P' i u Nu) ltac:(lia))|lia]. }
      pose proof (proj2 (P' k t Nt) (le_n k)) as N0. rewrite T0, nth_error_map in N0.
      destruct (nth_error participants k) as [p|] eqn:Np; [|discriminate]. injection N0 as Et.
      destruct (Runs k p Np) as (steps & Run).
      assert (Bt : bound_ok t). { apply B0. rewrite T0, <- Et. apply in_map, (nth_error_In _ _ Np). }
      destruct (lift_phase_run _ _ _ _ _ _ Run c' k t Nt) as (c'' & R'' & S'' & K'' & M'' & L'' & F'' & u & Nu & Su & Wu & Gu & Xu);
        [rewrite <- Et; reflexivity|rewrite <- Et; reflexivity|rewrite <- Et; reflexivity|exact Bt|exact M'|exact S'|exact K'|].
      exists c''; split; [exact (reachable_trans _ _ _ R' R'')|]. do 3 (split; [assumption|]). split; [rewrite L''; exact L'|].
      intros i u' Nu'. destruct (Nat.eq_dec i k) as [->|Ne].
      + rewrite Nu in Nu'; injection Nu' as <-. split; [|lia]. intros _.
        split; [exact Su|split; [exact Wu|split; [rewrite Gu, <- Et; reflexivity|]]].
        exists t; split; [rewrite T0, nth_error_map, Np, <- Et; reflexivity|exact Xu].
      + rewrite (F'' i Ne) in Nu'. destruct (P' i u' Nu') as (Lo & Hi). split; [intros Lt; apply Lo; lia|intros Le; apply Hi; lia]. }
  destruct (Strong (length (collective_threads c0))) as (c' & R' & S' & K' & M' & L' & P').
  exists c'; split; [exact R'|]. do 3 (split; [assumption|]). split.
  - apply nth_error_ext; intros i; unfold contexts; rewrite !nth_error_map.
    destruct (nth_error (collective_threads c') i) as [u|] eqn:Nu.
    + destruct (proj1 (P' i u Nu) (eq_ind _ (fun n => i < n) (nth_some_lt _ _ _ Nu) _ L')) as (_ & _ & _ & u0 & N0 & X).
      rewrite N0; cbn; rewrite X; reflexivity.
    + apply nth_error_None in Nu. destruct (nth_error (collective_threads c0) i) eqn:N0; [|reflexivity].
      pose proof (nth_some_lt _ _ _ N0); lia.
  - intros i u Nu. destruct (proj1 (P' i u Nu) (eq_ind _ (fun n => i < n) (nth_some_lt _ _ _ Nu) _ L')) as (A & B & C & _).
    auto.
Qed.

(** ** Facts from [grid_ok] *)
Lemma loop_not_plain : plain_instructionb (persistent_loop spec) = false.
Proof.
  unfold plain_instructionb, persistent_loop; cbn [instruction_barrier_sites].
  destruct (region_barrier_sites (persistent_loop_body spec)) eqn:E; [|reflexivity].
  exfalso; exact (segment_at_not_free 0 E).
Qed.
Theorem tails_from_grid_ok : forall st, grid_ok spec settings st -> tails_ok st.
Proof.
  intros st (_ & _ & Ok) t In env Wt St. specialize (Ok t In). unfold thread_ok in Ok. rewrite Wt in Ok.
  destruct Ok as [(_ & _ & [(e & ty & r & env' & k & Ec & Wi)|Ts])|
    [(lo' & hi' & s' & j & e & ty & r & env' & k & l & _ & _ & _ & Ec & Wi & _)|
     [(lo' & hi' & s' & g & env' & l & _ & _ & _ & _ & Ec & _)|(lo' & hi' & s' & _ & _ & [Ec|(env' & Ec)])]]];
    try rewrite St in Ec.
  - injection Ec as <- <- <- <- <-. inversion Wi as [e0 ty0 r0 env0 Top| |]; subst.
    destruct Top as (_ & _ & n & Bn & Er). destruct (prologue_at_shape spec n Bn) as (i & Nth & Shape & _).
    rewrite Shape in Er. unfold persistent_tail3 in Er. injection Er as Ei _.
    destruct (prologue_nth spec Check n i Nth) as [(_ & Plain)|(_ & El)].
    + rewrite <- Ei, loop_not_plain in Plain; discriminate.
    + rewrite El in Ei; discriminate.
  - destruct Ts as (env0 & vl0 & Evl & Bl & [Ec|(vu0 & Evu & Bu & [Ec|(vs0 & Evs & Bs & Ec)])]);
      rewrite St in Ec; unfold persistent_tail1, persistent_tail2, persistent_tail3 in Ec; try discriminate.
    injection Ec as <-. rewrite EvalLower in Evl; injection Evl as <-. rewrite EvalUpper in Evu; injection Evu as <-.
    rewrite EvalStep in Evs; injection Evs as <-. exact (conj Bl (conj Bu Bs)).
  - injection Ec as <- <- <- <- <-. inversion Wi.
  - unfold persistent_tail3 in Ec; discriminate.
  - discriminate.
  - unfold persistent_tail3 in Ec; discriminate.
Qed.

Lemma traced_advance_events : forall c i left events, traced_action (AdvanceThread i) c = Returned (left, events) ->
  exists t, nth_error (collective_threads c) i = Some t /\ collective_wait t = None /\
    (thread_access (launch_index_width (settings_limits (collective_settings c))) (settings_memory (collective_settings c))
      (PhysicalContext (settings_limits (collective_settings c)) (thread_context (collective_thread t)))
      (thread_state (collective_thread t)) (collective_memory c) = Returned None -> events = []).
Proof.
  intros c i left events Tr. unfold traced_action in Tr; cbn [collective_action] in Tr.
  destruct (advance_collective i c) as [next|r| |r|r] eqn:Ac; cbn [bind_execution] in Tr; try discriminate.
  unfold advance_collective in Ac. destruct (nth_error (collective_threads c) i) as [t|] eqn:Nt; [|discriminate].
  exists t; split; [reflexivity|].
  destruct (collective_wait t) as [w|] eqn:Wt.
  { destruct (step_collective_thread _ _ t _) as [[t1 m1]|r| |r|r] eqn:St; cbn [bind_execution] in Ac; try discriminate.
    exfalso; exact (step_collective_waiting_fails' _ _ _ _ _ _ Wt St). }
  split; [reflexivity|]. intros None'. unfold action_events in Tr; rewrite Nt, None' in Tr; cbn in Tr.
  injection Tr as _ <-; reflexivity.
Qed.

(** After the last iteration no thread accesses memory. *)
Theorem post_silent : forall st, 0 < trip -> grid_ok spec settings st -> trip <= length (grid_publications st) ->
  frontier_nonconflicting (grid_collective st).
Proof.
  intros st Pos (Sg & _ & Ok) Ge first second left right fe se Ne T1 T2 a b Ia Ib. exfalso.
  destruct (traced_advance_events _ _ _ _ T1) as (t & Nt & Wt & Silent).
  rewrite Silent in Ia; [exact Ia|].
  pose proof (Ok t (nth_error_In _ _ Nt)) as Th. unfold thread_ok in Th. rewrite Wt in Th.
  destruct Th as [(G0 & _)|[(lo' & hi' & s' & j & e & ty & r & env & k & l & B & It & _)|
    [(lo' & hi' & s' & g & env & l & _ & _ & _ & _ & Ec & _)|(lo' & hi' & s' & _ & _ & [Ec|(env & Ec)])]]].
  - lia.
  - rewrite Bounds in B; injection B as <- <- <-. unfold iteration in It. apply Trip in It. lia.
  - rewrite Ec; reflexivity.
  - rewrite Ec; reflexivity.
  - rewrite Ec; reflexivity.
Qed.

(** Grid steps keep every thread's context. *)
Lemma grid_arrive_thread : forall st t t1, grid_arrive st t = Some t1 -> collective_thread t1 = collective_thread t.
Proof.
  intros st t t1 H; unfold grid_arrive in H. destruct (collective_wait t); [discriminate|].
  destruct (thread_state (collective_thread t)) as [e ty [kind ids|[] next] env k|]; try discriminate.
  destruct operands; [|discriminate]. destruct (grid_barrier_declaration_check _); [|discriminate].
  destruct (check_bound_launch_context _ _ _); try discriminate. injection H as <-; reflexivity.
Qed.
Lemma grid_step_contexts : forall a st st1, grid_step a st = Returned st1 ->
  contexts (collective_threads (grid_collective st1)) = contexts (collective_threads (grid_collective st)).
Proof.
  intros [i|i|] st st1 H; cbn [grid_step] in H.
  - unfold advance_grid in H. destruct (nth_error _ i) as [t|] eqn:Nt; [|discriminate].
    destruct (grid_arrive _ t) as [t1|] eqn:Ga.
    + injection H as <-; cbn. unfold contexts; apply (replace_collective_contexts _ _ t); [exact Nt|].
      rewrite (grid_arrive_thread _ _ _ Ga); reflexivity.
    + destruct (advance_collective i _) as [next|r| |r|r] eqn:Ac; cbn [bind_execution] in H; try discriminate.
      injection H as <-; cbn. exact (proj1 (proj2 (proj2 (advance_collective_local _ _ _ Ac)))).
  - unfold release_block_grid in H. destruct (nth_error _ i) as [t|]; [|discriminate].
    destruct (grid_waitingb _ t); [discriminate|].
    destruct (release_block i _) as [next|r| |r|r] eqn:Rb; cbn [bind_execution] in H; try discriminate.
    injection H as <-; cbn. exact (proj1 (proj2 (proj2 (release_block_contexts_memory _ _ _ Rb)))).
  - destruct (release_grid_all_waiting _ _ H) as (_ & _ & _ & _ & Tr & _). rewrite Tr. unfold contexts; rewrite map_map.
    apply map_ext; intros t; unfold grid_release_thread; destruct (collective_wait t); reflexivity.
Qed.
Lemma run_grid_contexts : forall sched st st1, run_grid_schedule sched st = Returned st1 ->
  contexts (collective_threads (grid_collective st1)) = contexts (collective_threads (grid_collective st)).
Proof.
  induction sched as [|a sched IH]; intros st st1 H; cbn in H; [injection H as <-; reflexivity|].
  destruct (grid_step a st) as [mid|r| |r|r] eqn:E; cbn [bind_execution] in H; try discriminate.
  rewrite (IH _ _ H); exact (grid_step_contexts _ _ _ E).
Qed.

(** ** The grid launch and its phases *)
Variables (M0 : byte_memory) (st0 : grid_state) (Ok : nat -> byte_memory -> Prop).
Hypothesis GridInit : initialize_grid settings capabilities (persistent_body spec) participants M0 = Returned st0.
Hypothesis TripPositive : 0 < trip.
Hypothesis Nonempty : participants <> [].
Hypothesis OkStart : Ok 0 M0.
Hypothesis PhaseInit : forall G M, G < trip ->
  exists c0, initialize_barriers settings capabilities (phase_body G) participants M = Returned c0.
Hypothesis PhaseRace : forall G M c0 c, G < trip -> Ok G M ->
  initialize_barriers settings capabilities (phase_body G) participants M = Returned c0 ->
  reachable_collective c0 c -> frontier_nonconflicting c.
Hypothesis PhaseStep : forall G M c0 c, G < trip -> Ok G M ->
  initialize_barriers settings capabilities (phase_body G) participants M = Returned c0 ->
  reachable_collective c0 c -> collective_finished c -> Ok (S G) (collective_memory c).
Hypothesis PhaseProgress : forall G M c0, G < trip -> Ok G M ->
  initialize_barriers settings capabilities (phase_body G) participants M = Returned c0 -> inhabited (progress_certificate c0).
Hypothesis PreludeFirst : forall c0 c,
  initialize_barriers settings capabilities (phase_body 0) participants M0 = Returned c0 ->
  reachable_collective c0 c -> preludes_ok 0 c.
Hypothesis PreludeLater : forall G M, 0 < G -> G < trip -> Ok G M -> forall i p, nth_error participants i = Some p ->
  exists steps, phase_run iw cfg (PhysicalContext (settings_limits settings) (participant_context p))
    (initial_thread_control (phase_body G) (participant_environment p)) M steps
    (ThreadRunning ReturnExit [] (phase_tail3 G) (Ep i) FinishThread) M.

Lemma grid_ok_reachable : forall sched st, run_grid_schedule sched st0 = Returned st -> grid_ok spec settings st.
Proof.
  intros sched st H; exact (run_grid_ok spec settings Check sched st0 st
    (initialize_grid_ok spec settings Check capabilities participants M0 st0 GridInit) H).
Qed.
Lemma grid_bound_reachable : forall sched st, run_grid_schedule sched st0 = Returned st ->
  forall t, In t (collective_threads (grid_collective st)) -> bound_ok t.
Proof.
  intros sched st H t In. destruct (init_grid_shape _ _ GridInit) as (_ & _ & _ & _ & _ & _ & B).
  destruct (In_nth_error _ _ In) as (i & Nt). pose proof (run_grid_contexts _ _ _ H) as Cx.
  destruct (nth_pair _ _ _ _ (contexts_length _ _ Cx) Nt) as (t0 & N0).
  rewrite (contexts_nth _ _ _ _ _ Cx Nt N0). exact (B t0 (nth_error_In _ _ N0)).
Qed.

(** Phase contexts are the participants'. *)
Lemma phase_contexts : forall G M c0 c, initialize_barriers settings capabilities (phase_body G) participants M = Returned c0 ->
  reachable_collective c0 c -> contexts (collective_threads c) = map participant_context participants.
Proof.
  intros G M c0 c Init R. rewrite (proj1 (reachable_contexts _ _ R)).
  destruct (init_barriers_shape _ _ _ Init) as (_ & _ & _ & T0 & _). rewrite T0; unfold contexts; rewrite map_map; reflexivity.
Qed.

(** ** Race freedom of the grid kernel *)
Definition phase_invariant (st : grid_state) : Prop :=
  grid_ok spec settings st /\
  (length (grid_publications st) < trip -> exists off M c0 c, Ok (length (grid_publications st)) M /\
     (length (grid_publications st) = 0 -> M = M0) /\
     initialize_barriers settings capabilities (phase_body (length (grid_publications st))) participants M = Returned c0 /\
     reachable_collective c0 c /\ phase_rel (length (grid_publications st)) off st c).

Lemma preludes_reachable : forall G M c0 c, (G = 0 -> M = M0) ->
  initialize_barriers settings capabilities (phase_body G) participants M = Returned c0 -> reachable_collective c0 c ->
  preludes_ok G c.
Proof.
  intros G M c0 c HM Init R i u Nu G0. subst G. rewrite (HM eq_refl) in Init. exact (PreludeFirst _ _ Init R i u Nu eq_refl).
Qed.

(** The next phase, started after a release from a related state. *)
Lemma next_phase_start : forall G off st c M c0 st1, G < trip -> S G < trip -> Ok G M ->
  initialize_barriers settings capabilities (phase_body G) participants M = Returned c0 -> reachable_collective c0 c ->
  phase_rel G off st c -> release_grid st = Returned st1 ->
  exists off' c0' c', Ok (S G) (collective_memory (grid_collective st1)) /\
    initialize_barriers settings capabilities (phase_body (S G)) participants (collective_memory (grid_collective st1)) =
      Returned c0' /\ reachable_collective c0' c' /\ phase_rel (S G) off' st1 c'.
Proof.
  intros G off st c M c0 st1 Lt Lt' HOk Init R Rel Hr.
  pose proof (release_all_finished _ _ _ _ _ Rel Hr) as Fin.
  pose proof (PhaseStep _ _ _ _ Lt HOk Init R Fin) as Ok1.
  destruct (release_grid_all_waiting _ _ Hr) as (_ & _ & _ & Mr & _).
  assert (Mc : collective_memory (grid_collective st1) = collective_memory c).
  { rewrite Mr; destruct Rel as (_ & _ & _ & _ & _ & Mem & _); exact Mem. }
  rewrite Mc in *.
  destruct (PhaseInit (S G) (collective_memory c) Lt') as (c0' & Init').
  destruct (lift_preludes _ _ _ Init' (PreludeLater (S G) (collective_memory c) ltac:(lia) Lt' Ok1)) as (c' & R' & S' & K' & M' & Cx & Start).
  destruct (phase_next _ _ _ _ _ c' Rel Hr S' K') as (off' & Rel'); [rewrite M'; destruct Rel as (_ & _ & _ & _ & _ & Mem & _);
    rewrite Mem; reflexivity| |exact Start|].
  - rewrite Cx, (phase_contexts _ _ _ _ Init' (ReachInitial _)), (phase_contexts _ _ _ _ Init R); reflexivity.
  - exists off', c0', c'; auto.
Qed.

Lemma phase_invariant_step : forall a st st1, phase_invariant st -> grid_step a st = Returned st1 -> phase_invariant st1.
Proof.
  intros a st st1 (Gok & Inv) Step. split; [exact (grid_step_ok spec settings Check _ _ _ Gok Step)|].
  pose proof (grid_step_publications _ _ _ Step) as Pub. intros Lt1.
  destruct a as [i|i|].
  - assert (Lt : length (grid_publications st) < trip) by (rewrite Pub in Lt1; exact Lt1).
    destruct (Inv Lt) as (off & M & c0 & c & HOk & HM & Init & R & Rel).
    destruct (phase_forward _ _ _ _ _ _ Lt Rel (preludes_reachable _ _ _ _ HM Init R) (tails_from_grid_ok _ Gok) Step
      ltac:(discriminate)) as (a' & c1 & A & Rel1).
    rewrite Pub; cbn [Nat.add]. exists off, M, c0, c1.
    split; [exact HOk|split; [exact HM|split; [exact Init|split; [exact (reachable_action _ _ _ _ R A)|exact Rel1]]]].
  - assert (Lt : length (grid_publications st) < trip) by (rewrite Pub in Lt1; exact Lt1).
    destruct (Inv Lt) as (off & M & c0 & c & HOk & HM & Init & R & Rel).
    destruct (phase_forward _ _ _ _ _ _ Lt Rel (preludes_reachable _ _ _ _ HM Init R) (tails_from_grid_ok _ Gok) Step
      ltac:(discriminate)) as (a' & c1 & A & Rel1).
    rewrite Pub; cbn [Nat.add]. exists off, M, c0, c1.
    split; [exact HOk|split; [exact HM|split; [exact Init|split; [exact (reachable_action _ _ _ _ R A)|exact Rel1]]]].
  - cbn [Nat.add] in Pub. rewrite Pub in Lt1 |- *.
    destruct (Inv ltac:(lia)) as (off & M & c0 & c & HOk & HM & Init & R & Rel).
    destruct (next_phase_start (length (grid_publications st)) _ _ _ _ _ _ ltac:(lia) Lt1 HOk Init R Rel Step) as (off' & c0' & c' & Ok1 & Init' & R' & Rel').
    exists off', (collective_memory (grid_collective st1)), c0', c'.
    split; [exact Ok1|split; [intros; lia|split; [exact Init'|split; [exact R'|exact Rel']]]].
Qed.

Lemma phase_invariant_start : phase_invariant st0.
Proof.
  destruct (init_grid_shape _ _ GridInit) as (_ & _ & _ & _ & P0 & _).
  split; [exact (initialize_grid_ok spec settings Check capabilities participants M0 st0 GridInit)|].
  rewrite P0; cbn [length]. intros _. destruct (PhaseInit 0 M0 TripPositive) as (c0 & Init).
  exists 0%N, M0, c0, c0.
  split; [exact OkStart|split; [auto|split; [exact Init|split; [constructor|exact (phase_start_zero _ _ _ GridInit Init)]]]].
Qed.
Lemma phase_invariant_run : forall sched st, run_grid_schedule sched st0 = Returned st -> phase_invariant st.
Proof.
  assert (Gen : forall sched x st, phase_invariant x -> run_grid_schedule sched x = Returned st -> phase_invariant st).
  { induction sched as [|a sched IH]; intros x st Inv H; cbn in H; [injection H as <-; exact Inv|].
    destruct (grid_step a x) as [mid|r| |r|r] eqn:E; cbn [bind_execution] in H; try discriminate.
    exact (IH _ _ (phase_invariant_step _ _ _ Inv E) H). }
  intros sched st H; exact (Gen sched st0 st phase_invariant_start H).
Qed.

Theorem grid_phases_race_free : grid_frontier_race_free st0.
Proof.
  intros st (sched & H). destruct (phase_invariant_run _ _ H) as (Gok & Inv).
  destruct (Nat.lt_ge_cases (length (grid_publications st)) trip) as [Lt|Ge].
  - destruct (Inv Lt) as (off & M & c0 & c & HOk & HM & Init & R & Rel).
    exact (phase_frontier _ _ _ _ Lt Rel (preludes_reachable _ _ _ _ HM Init R) (tails_from_grid_ok _ Gok)
      (PhaseRace _ _ _ _ Lt HOk Init R)).
  - exact (post_silent _ TripPositive Gok Ge).
Qed.

(** ** The canonical run *)
Lemma backward_run : forall G off M c0, G < trip -> (G = 0 -> M = M0) ->
  initialize_barriers settings capabilities (phase_body G) participants M = Returned c0 ->
  forall sched c c_fin events gs st, run_trace sched c = Returned (c_fin, events) -> reachable_collective c0 c ->
  run_grid_schedule gs st0 = Returned st -> phase_rel G off st c ->
  exists gs' st', run_grid_schedule gs' st0 = Returned st' /\ phase_rel G off st' c_fin /\ reachable_collective c0 c_fin /\
    length (grid_publications st') = length (grid_publications st).
Proof.
  intros G off M c0 Lt HM Init sched; induction sched as [|a sched IH]; intros c c_fin events gs st Tr R Gs Rel.
  - cbn in Tr; injection Tr as <- _. exists gs, st; auto.
  - cbn in Tr. destruct (traced_action a c) as [[c1 e1]|r| |r|r] eqn:T; cbn [bind_execution] in Tr; try discriminate.
    destruct (run_trace sched c1) as [[cf later]|r| |r|r] eqn:Tr'; cbn [bind_execution] in Tr; try discriminate.
    injection Tr as <- _.
    destruct (phase_backward _ _ _ _ _ _ Lt Rel (preludes_reachable _ _ _ _ HM Init R)
      (tails_from_grid_ok _ (grid_ok_reachable _ _ Gs)) (traced_collective _ _ _ _ T)) as (a' & st1 & NR & Step & Rel1).
    destruct (IH c1 cf later (gs ++ [a']) st1 Tr' (ReachAction _ _ _ _ _ R T)) as (gs' & st' & Run & Rel' & R' & P');
      [rewrite run_grid_schedule_app, Gs; cbn [bind_execution run_grid_schedule]; rewrite Step; reflexivity|exact Rel1|].
    exists gs', st'; split; [exact Run|split; [exact Rel'|split; [exact R'|]]].
    rewrite P', (grid_step_publications _ _ _ Step); destruct a'; [reflexivity|reflexivity|contradiction].
Qed.

Definition grid_token (G : nat) :=
  {| occurrence_site := gsite; occurrence_loops := [(lo + (Z.of_nat G + 1) * s - s)%Z];
     occurrence_generation := N.of_nat (G * S (barrier_count seg) + barrier_count (firstn (length seg) seg)) |}.
Lemma waiting_grid_token : forall st t w, grid_ok spec settings st -> In t (collective_threads (grid_collective st)) ->
  collective_wait t = Some w -> occurrence_site (wait_occurrence w) = gsite ->
  wait_occurrence w = grid_token (length (grid_publications st)) /\
  collective_generation t = occurrence_generation (grid_token (length (grid_publications st))).
Proof.
  intros st t w (_ & _ & Oks) In Wt Site. pose proof (Oks t In) as Th; unfold thread_ok in Th; rewrite Wt in Th.
  destruct Th as (lo' & hi' & s' & n & o & next & env & l & B & _ & Fr & -> & Gt & _ & Cases).
  rewrite Bounds in B; injection B as <- <- <-. cbn in Site.
  destruct Cases as [(_ & _ & _ & NG)|(-> & _ & _)]; [contradiction|].
  destruct Fr as (_ & _ & _ & _ & _ & Next & _ & Step).
  unfold grid_token; cbn. rewrite Site, Next, Step. split; [reflexivity|exact Gt].
Qed.
Lemma finished_rel : forall G off E t u, thread_rel G off E t u -> thread_state (collective_thread u) = ThreadFinished ->
  collective_wait u = None -> exists wt, collective_wait t = Some wt /\ occurrence_site (wait_occurrence wt) = gsite /\
    exists env, wait_resume wt = ThreadRunning YieldExit [] (RegionEnd YieldExit []) env (phase_base G E).
Proof.
  intros G off E t u (_ & _ & W) Fin Wu. rewrite Wu in W. destruct (collective_wait t) as [wt|] eqn:Wt.
  - destruct W as (_ & Site & _ & _ & Res); exists wt; auto.
  - exfalso; destruct W as [(_ & (e & ty & r & env & k & e' & ty' & r' & k' & _ & Su & _))|
      [(_ & _ & Su & _)|(e & ty & r & env & k & e' & ty' & r' & k' & _ & Su & _)]]; rewrite Fin in Su; discriminate.
Qed.
Lemma release_succeeds : forall G off st c, phase_rel G off st c -> collective_finished c -> grid_ok spec settings st ->
  collective_threads (grid_collective st) <> [] -> exists st1, release_grid st = Returned st1.
Proof.
  intros G off st c Rel Fin Gok Ne.
  pose proof (phase_rel_lists _ _ _ _ Rel) as (L & R). destruct Rel as (_ & _ & _ & _ & Sites & _).
  assert (Each : forall t, In t (collective_threads (grid_collective st)) -> exists wt, collective_wait t = Some wt /\
    wait_occurrence wt = grid_token (length (grid_publications st)) /\
    collective_generation t = occurrence_generation (grid_token (length (grid_publications st)))).
  { intros t In. destruct (In_nth_error _ _ In) as (i & Nt). destruct (nth_pair _ _ _ _ L Nt) as (u & Nu).
    unfold collective_finished in Fin; rewrite Forall_forall in Fin. destruct (Fin u (nth_error_In _ _ Nu)) as (Fu & Wu).
    destruct (finished_rel _ _ _ _ _ (R i t u Nt Nu) Fu Wu) as (wt & Wt & Site & _).
    destruct (waiting_grid_token _ _ _ Gok In Wt Site) as (O & Gt); exists wt; auto. }
  unfold release_grid. destruct (collective_threads (grid_collective st)) as [|first rest] eqn:Th; [contradiction|].
  destruct (Each first (or_introl eq_refl)) as (w & Wf & Of & _). rewrite Wf, Of, Sites; cbn [grid_token occurrence_site].
  cbn [grid_siteb existsb]. rewrite N.eqb_refl; cbn [orb].
  replace (forallb _ _) with true; [eexists; reflexivity|]. symmetry; apply forallb_forall; intros t In.
  destruct (Each t In) as (wt & Wt & Ot & Gt). exact (waiting_matches_intro _ _ _ Wt Ot Gt).
Qed.
Lemma release_last_shape : forall G off st c st1, phase_rel G off st c -> collective_finished c ->
  release_grid st = Returned st1 -> forall i t', nth_error (collective_threads (grid_collective st1)) i = Some t' ->
  collective_wait t' = None /\ exists env, thread_state (collective_thread t') =
    ThreadRunning YieldExit [] (RegionEnd YieldExit []) env (phase_base G (Ep i)).
Proof.
  intros G off st c st1 Rel Fin Hr i t' Nt'.
  pose proof (phase_rel_lists _ _ _ _ Rel) as (L & R).
  destruct (release_grid_all_waiting _ _ Hr) as (_ & _ & _ & _ & Tr & _). rewrite Tr, nth_error_map in Nt'.
  destruct (nth_error (collective_threads (grid_collective st)) i) as [t|] eqn:Nt; [|discriminate]. injection Nt' as <-.
  destruct (nth_pair _ _ _ _ L Nt) as (u & Nu).
  unfold collective_finished in Fin; rewrite Forall_forall in Fin. destruct (Fin u (nth_error_In _ _ Nu)) as (Fu & Wu).
  destruct (finished_rel _ _ _ _ _ (R i t u Nt Nu) Fu Wu) as (wt & Wt & _ & env & Res).
  unfold grid_release_thread; rewrite Wt; cbn. split; [reflexivity|exists env; exact Res].
Qed.

(** After the last iteration every thread leaves the loop and finishes. *)
Lemma loop_exit_step : forall context env E m, check_execution_context iw context = Returned tt ->
  step_thread iw cfg context (ThreadRunning YieldExit [] (RegionEnd YieldExit []) env (phase_base (trip - 1) E)) m =
    Returned (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) E FinishThread, m).
Proof.
  intros context env E m Ctx. rewrite step_thread_end by exact Ctx. cbn [exit_eqb lookup_bindings bind_execution runtime_arguments_check].
  unfold phase_base at 1, phase_frame; cbn [resume_continuation loop_parent loop_induction
    loop_arguments loop_types loop_region loop_next_index loop_upper loop_step].
  replace (Z.of_nat (trip - 1) + 1)%Z with (Z.of_nat trip) by lia.
  unfold enter_loop; cbn [runtime_arguments_check].
  destruct (Z.ltb_spec (lo + Z.of_nat trip * s) hi) as [Lt|Ge]; [apply Trip in Lt; lia|].
  reflexivity.
Qed.
Lemma finish_one : forall st i t env E, run_grid_schedule [] st = Returned st ->
  nth_error (collective_threads (grid_collective st)) i = Some t -> collective_wait t = None ->
  thread_state (collective_thread t) = ThreadRunning YieldExit [] (RegionEnd YieldExit []) env (phase_base (trip - 1) E) ->
  bound_ok t -> collective_settings (grid_collective st) = settings -> collective_capabilities (grid_collective st) = capabilities ->
  exists st', run_grid_schedule [GridAdvance i; GridAdvance i] st = Returned st' /\
    collective_settings (grid_collective st') = settings /\ collective_capabilities (grid_collective st') = capabilities /\
    collective_memory (grid_collective st') = collective_memory (grid_collective st) /\
    length (collective_threads (grid_collective st')) = length (collective_threads (grid_collective st)) /\
    (forall j, j <> i -> nth_error (collective_threads (grid_collective st')) j = nth_error (collective_threads (grid_collective st)) j) /\
    exists t', nth_error (collective_threads (grid_collective st')) i = Some t' /\
      thread_state (collective_thread t') = ThreadFinished /\ collective_wait t' = None.
Proof.
  intros st i t env E _ Nt Wt St Bt Sg Cg.
  set (t1 := advance_thread t (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) E FinishThread)).
  set (t2 := advance_thread t1 ThreadFinished).
  assert (Lt : i < length (collective_threads (grid_collective st))) by exact (nth_some_lt _ _ _ Nt).
  exists (with_grid_collective (with_grid_collective st (with_collective (grid_collective st)
      (replace_collective i t1 (collective_threads (grid_collective st))) (collective_memory (grid_collective st))
      (collective_publications (grid_collective st))))
    (with_collective (with_collective (grid_collective st)
      (replace_collective i t1 (collective_threads (grid_collective st))) (collective_memory (grid_collective st))
      (collective_publications (grid_collective st)))
    (replace_collective i t2 (replace_collective i t1 (collective_threads (grid_collective st))))
    (collective_memory (grid_collective st)) (collective_publications (grid_collective st)))).
  split.
  - cbn [run_grid_schedule grid_step]. unfold advance_grid at 1. rewrite Nt, Sg, (grid_arrive_plain t) by (rewrite St; reflexivity).
    unfold advance_collective; rewrite Nt, Sg, Cg.
    rewrite (step_collective_plain_intro t _ (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) E FinishThread) _)
      by first [rewrite St; reflexivity|exact Bt|exact Wt|rewrite St; exact (loop_exit_step _ _ _ _ (bound_context _ Bt))].
    cbn [bind_execution run_grid_schedule grid_step]. unfold advance_grid; cbn [with_grid_collective grid_collective with_collective collective_threads
      collective_settings collective_capabilities collective_memory].
    rewrite (nth_replace_same _ _ _ Lt), Sg, (grid_arrive_plain _) by reflexivity.
    unfold advance_collective; cbn [with_grid_collective grid_collective with_collective collective_threads
      collective_settings collective_capabilities collective_memory].
    rewrite (nth_replace_same _ _ _ Lt), Sg, Cg.
    rewrite (step_collective_plain_intro _ _ ThreadFinished _) by first [reflexivity|exact Bt|
      exact (step_tail_intro _ _ _ (bound_context _ Bt))].
    reflexivity.
  - cbn. split; [exact Sg|split; [exact Cg|split; [reflexivity|split; [rewrite !length_replace; reflexivity|split]]]].
    + intros j Ne; rewrite !nth_replace_other by exact Ne; reflexivity.
    + exists t2; split; [apply nth_replace_same; rewrite length_replace; exact Lt|split; reflexivity].
Qed.

Lemma finish_all : forall gs st, run_grid_schedule gs st0 = Returned st ->
  collective_settings (grid_collective st) = settings -> collective_capabilities (grid_collective st) = capabilities ->
  (forall i t, nth_error (collective_threads (grid_collective st)) i = Some t -> collective_wait t = None /\
     exists env, thread_state (collective_thread t) = ThreadRunning YieldExit [] (RegionEnd YieldExit []) env
       (phase_base (trip - 1) (Ep i))) ->
  exists gs' st', run_grid_schedule gs' st = Returned st' /\ grid_finishedb st' = true /\
    collective_memory (grid_collective st') = collective_memory (grid_collective st).
Proof.
  intros gs st Run Sg Cg Shape.
  assert (Strong : forall k, exists gs' st', run_grid_schedule gs' st = Returned st' /\
    collective_settings (grid_collective st') = settings /\ collective_capabilities (grid_collective st') = capabilities /\
    collective_memory (grid_collective st') = collective_memory (grid_collective st) /\
    length (collective_threads (grid_collective st')) = length (collective_threads (grid_collective st)) /\
    forall i t', nth_error (collective_threads (grid_collective st')) i = Some t' ->
      (i < k -> thread_state (collective_thread t') = ThreadFinished /\ collective_wait t' = None) /\
      (k <= i -> nth_error (collective_threads (grid_collective st)) i = Some t')).
  { induction k as [|k IH].
    - exists [], st; split; [reflexivity|]. do 4 (split; [auto|]). intros i t' N; split; [lia|auto].
    - destruct IH as (gs' & st' & R' & S' & K' & M' & L' & P').
      destruct (nth_error (collective_threads (grid_collective st')) k) as [t|] eqn:Nt.
      2:{ exists gs', st'; split; [exact R'|]. do 4 (split; [auto|]). intros i u N.
          assert (i < k). { pose proof (nth_some_lt _ _ _ N). apply nth_error_None in Nt. lia. }
          split; [intros _; exact (proj1 (P' i u N) ltac:(lia))|lia]. }
      pose proof (proj2 (P' k t Nt) (le_n k)) as N0. destruct (Shape k t N0) as (Wt & env & St).
      assert (Bt : bound_ok t) by exact (grid_bound_reachable _ _ Run t (nth_error_In _ _ N0)).
      destruct (finish_one st' k t env (Ep k) eq_refl Nt Wt St Bt S' K') as
        (st'' & R'' & S'' & K'' & M'' & L'' & F'' & t' & N' & Ft & Wt').
      exists (gs' ++ [GridAdvance k; GridAdvance k]), st''.
      split; [rewrite run_grid_schedule_app, R'; exact R''|]. do 2 (split; [assumption|]).
      split; [rewrite M''; exact M'|split; [rewrite L''; exact L'|]].
      intros i u N. destruct (Nat.eq_dec i k) as [->|Ne].
      + rewrite N' in N; injection N as <-. split; [intros _; auto|lia].
      + rewrite (F'' i Ne) in N. destruct (P' i u N) as (Lo & Hi). split; [intros; apply Lo; lia|intros; apply Hi; lia]. }
  destruct (Strong (length (collective_threads (grid_collective st)))) as (gs' & st' & R' & _ & _ & M' & L' & P').
  exists gs', st'; split; [exact R'|split; [|exact M']].
  unfold grid_finishedb; apply forallb_forall; intros t In. destruct (In_nth_error _ _ In) as (i & N).
  pose proof (nth_some_lt _ _ _ N) as Li. rewrite L' in Li. destruct (proj1 (P' i t N) Li) as (Ft & Wt).
  unfold thread_finishedb; rewrite Ft, Wt; reflexivity.
Qed.

(** One phase, completed: the phase launch's complete run, mapped to the grid, and the grid release. *)
Lemma phase_complete : forall gs st off M c0 c, length (grid_publications st) < trip ->
  run_grid_schedule gs st0 = Returned st -> Ok (length (grid_publications st)) M ->
  (length (grid_publications st) = 0 -> M = M0) ->
  initialize_barriers settings capabilities (phase_body (length (grid_publications st))) participants M = Returned c0 ->
  reachable_collective c0 c -> phase_rel (length (grid_publications st)) off st c ->
  exists gs' st_fin c_fin st_rel, run_grid_schedule gs' st0 = Returned st_rel /\ release_grid st_fin = Returned st_rel /\
    phase_rel (length (grid_publications st)) off st_fin c_fin /\ reachable_collective c0 c_fin /\
    collective_finished c_fin /\ length (grid_publications st_rel) = S (length (grid_publications st)).
Proof.
  intros gs st off M c0 c Lt Run HOk HM Init R Rel.
  destruct (PhaseProgress _ _ _ Lt HOk Init) as [Cert].
  destruct (progress_complete_run_exists c0 Cert c R) as (sched & c_fin & events & Tr & Fin & _).
  destruct (backward_run _ _ _ _ Lt HM Init _ _ _ _ _ _ Tr R Run Rel) as (gs1 & st_fin & Run1 & Rel1 & R1 & P1).
  assert (Ne : collective_threads (grid_collective st_fin) <> []).
  { destruct (init_grid_shape _ _ GridInit) as (_ & _ & _ & _ & _ & T0 & _).
    pose proof (contexts_length _ _ (run_grid_contexts _ _ _ Run1)) as Lc. rewrite T0, length_map in Lc.
    intros E; rewrite E in Lc; destruct participants; [contradiction|discriminate]. }
  destruct (release_succeeds _ _ _ _ Rel1 Fin (grid_ok_reachable _ _ Run1) Ne) as (st_rel & Hr).
  exists (gs1 ++ [ReleaseGrid]), st_fin, c_fin, st_rel.
  split; [rewrite run_grid_schedule_app, Run1; cbn; rewrite Hr; reflexivity|].
  split; [exact Hr|]. split; [exact Rel1|split; [exact R1|split; [exact Fin|]]].
  pose proof (grid_step_publications ReleaseGrid _ _ Hr) as Pr; cbn [Nat.add] in Pr. rewrite Pr, P1; reflexivity.
Qed.

Lemma phases_upto : forall G, G < trip -> exists gs st off M c0 c, run_grid_schedule gs st0 = Returned st /\
  length (grid_publications st) = G /\ Ok G M /\ (G = 0 -> M = M0) /\
  initialize_barriers settings capabilities (phase_body G) participants M = Returned c0 /\
  reachable_collective c0 c /\ phase_rel G off st c.
Proof.
  induction G as [|G IH]; intros Lt.
  - destruct (init_grid_shape _ _ GridInit) as (_ & _ & _ & _ & P0 & _).
    destruct (PhaseInit 0 M0 TripPositive) as (c0 & Init).
    exists [], st0, 0%N, M0, c0, c0. split; [reflexivity|split; [rewrite P0; reflexivity|split; [exact OkStart|]]].
    split; [auto|split; [exact Init|split; [constructor|exact (phase_start_zero _ _ _ GridInit Init)]]].
  - destruct (IH ltac:(lia)) as (gs & st & off & M & c0 & c & Run & P & HOk & HM & Init & R & Rel). subst G.
    destruct (phase_complete gs st off M c0 c ltac:(lia) Run HOk HM Init R Rel)
      as (gs' & st_fin & c_fin & st_rel & Run' & Hr & Rel' & R' & Fin & P').
    destruct (next_phase_start (length (grid_publications st)) off st_fin c_fin M c0 st_rel ltac:(lia) Lt HOk Init R' Rel' Hr) as (off' & c0' & c' & Ok1 & Init' & R'' & Rel'').
    exists gs', st_rel, off', (collective_memory (grid_collective st_rel)), c0', c'.
    split; [exact Run'|split; [exact P'|split; [exact Ok1|]]].
    split; [intros; lia|split; [exact Init'|split; [exact R''|exact Rel'']]].
Qed.

(** A finished run of the grid kernel whose final memory satisfies the kernel invariant after [trip] phases. *)
Theorem grid_phases_canonical : exists schedule final,
  execute_grid settings capabilities (persistent_body spec) participants M0 schedule = Returned final /\
  Ok trip (collective_memory (grid_collective final)).
Proof.
  destruct (phases_upto (trip - 1) ltac:(lia)) as (gs & st & off & M & c0 & c & Run & P & HOk & HM & Init & R & Rel).
  rewrite <- P in HOk, HM, Init, Rel.
  destruct (phase_complete gs st off M c0 c ltac:(lia) Run HOk HM Init R Rel)
    as (gs' & st_fin & c_fin & st_rel & Run' & Hr & Rel' & R' & Fin & P').
  pose proof (PhaseStep (length (grid_publications st)) M c0 c_fin ltac:(lia) HOk Init R' Fin) as OkT. rewrite P in OkT.
  replace (S (trip - 1)) with trip in OkT by lia.
  destruct (release_grid_all_waiting _ _ Hr) as (_ & _ & _ & Mr & _).
  destruct (release_grid_settings _ _ Hr) as (Sr & Kr & _).
  destruct (init_grid_shape _ _ GridInit) as (Sg0 & Kg0 & _).
  pose proof (run_grid_schedule_sites gs' st0 st_rel Run') as _.
  assert (Sfin : collective_settings (grid_collective st_fin) = settings) by (destruct Rel' as (S1 & _); exact S1).
  assert (Kfin : collective_capabilities (grid_collective st_fin) = capabilities) by (destruct Rel' as (_ & K1 & _); exact K1).
  destruct (finish_all gs' st_rel Run' ltac:(rewrite Sr; exact Sfin) ltac:(rewrite Kr; exact Kfin)) as (gs'' & st' & Run'' & Fin' & M'').
  { intros i t Nt. rewrite P in Rel'. replace (trip - 1) with (trip - 1) by reflexivity.
    exact (release_last_shape _ _ _ _ _ Rel' Fin Hr i t Nt). }
  exists (gs' ++ gs''), st'. split.
  - unfold execute_grid; rewrite GridInit; cbn [bind_execution]. unfold execute_grid_schedule.
    rewrite run_grid_schedule_app, Run'; cbn [bind_execution]; rewrite Run''; cbn [bind_execution]; rewrite Fin'; reflexivity.
  - rewrite M'', Mr. destruct Rel' as (_ & _ & _ & _ & _ & Mem & _). rewrite Mem; exact OkT.
Qed.
End Phases.
