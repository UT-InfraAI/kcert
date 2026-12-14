(** * Canonical phase plans for barrier programs with repeated block barriers.
    A plan gives every thread one barrier-free run per block phase. Each run starts
    from the block's frozen memory: the initial memory with every earlier phase's
    writes of that block applied. Progress records each block's generation and the
    steps every thread has completed in its current phase. The progress sequence
    lists the completed events phase by phase, so its covering writes determine
    each memory cell. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  MemoryEquivalence AddressBinding PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun.
Import ListNotations.

Fixpoint pool_events (select:nat->barrier_thread->list byte_access_event) (start:nat) (pool:list barrier_thread) :=
  match pool with []=>[] | thread::rest=>select start thread++pool_events select (S start) rest end.

Lemma pool_events_cell_writes : forall id offset select start pool,
  cell_writes id offset (pool_events select start pool)=
  pool_events (fun index thread=>cell_writes id offset (select index thread)) start pool.
Proof.
  intros id offset select start pool;revert start;induction pool as [|thread pool IH];intros start;[reflexivity|].
  cbn [pool_events];rewrite cell_writes_app,IH;reflexivity.
Qed.
Lemma pool_events_ext : forall first second start pool,
  (forall index thread,nth_error pool index=Some thread -> first (start+index)%nat thread=second (start+index)%nat thread) ->
  pool_events first start pool=pool_events second start pool.
Proof.
  intros first second start pool;revert start;induction pool as [|thread pool IH];intros start Same;[reflexivity|].
  cbn [pool_events];f_equal.
  - specialize (Same 0%nat thread eq_refl);rewrite Nat.add_0_r in Same;exact Same.
  - apply IH;intros index other Found;specialize (Same (S index) other Found);
      rewrite Nat.add_succ_r in Same;exact Same.
Qed.
Lemma pool_events_nil : forall select start pool,
  (forall index thread,nth_error pool index=Some thread -> select (start+index)%nat thread=[]) ->
  pool_events select start pool=[].
Proof.
  intros select start pool Empty;rewrite (pool_events_ext select (fun _ _=>[]) start pool Empty).
  clear;revert start;induction pool;intros;cbn;[reflexivity|apply IHpool].
Qed.
Lemma pool_events_single : forall select start pool selected chosen,
  nth_error pool selected=Some chosen ->
  (forall index thread,nth_error pool index=Some thread -> index<>selected -> select (start+index)%nat thread=[]) ->
  pool_events select start pool=select (start+selected)%nat chosen.
Proof.
  intros select start pool;revert start;induction pool as [|thread pool IH];intros start [|selected] chosen Found Empty;
    cbn in Found;try discriminate;cbn [pool_events].
  - injection Found as <-;rewrite Nat.add_0_r,(pool_events_nil select (S start) pool);[apply app_nil_r|].
    intros index other Other;specialize (Empty (S index) other Other ltac:(lia));rewrite Nat.add_succ_r in Empty;exact Empty.
  - specialize (Empty 0%nat thread eq_refl ltac:(lia)) as Head;rewrite Nat.add_0_r in Head;rewrite Head;cbn [app].
    rewrite (IH (S start) selected chosen Found);[rewrite Nat.add_succ_r;reflexivity|].
    intros index other Other Different;specialize (Empty (S index) other Other ltac:(lia));rewrite Nat.add_succ_r in Empty;exact Empty.
Qed.
Lemma pool_events_member : forall select start pool event,
  In event (pool_events select start pool) -> exists index thread,
    nth_error pool index=Some thread /\ In event (select (start+index)%nat thread).
Proof.
  intros select start pool event;revert start;induction pool as [|thread pool IH];intros start Member;[contradiction|].
  cbn [pool_events] in Member;apply in_app_or in Member as [Here|There].
  - exists 0%nat,thread;rewrite Nat.add_0_r;auto.
  - destruct (IH (S start) There) as [index [other [Found Inside]]];exists (S index),other;
      rewrite Nat.add_succ_r;auto.
Qed.

Lemma run_events_firstn_skipn : forall count steps,
  run_events (firstn count steps)++run_events (skipn count steps)=run_events steps.
Proof. intros;rewrite <-run_events_app,firstn_skipn;reflexivity. Qed.
Lemma cell_writes_nil_prefix : forall id offset count steps,
  cell_writes id offset (run_events steps)=[] -> cell_writes id offset (run_events (firstn count steps))=[].
Proof.
  intros id offset count steps Empty;rewrite <-(run_events_firstn_skipn count steps),cell_writes_app in Empty.
  apply app_eq_nil in Empty;exact (proj1 Empty).
Qed.
Lemma run_events_firstn_member : forall count steps event,
  In event (run_events (firstn count steps)) -> In event (run_events steps).
Proof.
  intros count steps event Member;rewrite <-(run_events_firstn_skipn count steps);apply in_or_app;left;exact Member.
Qed.

Lemma flat_map_seq_split : forall (f:nat->list byte_access_event) count before,
  (before<count)%nat -> flat_map f (seq 0 count)=flat_map f (seq 0 before)++f before++flat_map f (seq (S before) (count-S before)).
Proof.
  intros f count before Less.
  assert (Split:seq 0 count=seq 0 before++before::seq (S before) (count-S before)).
  { replace count with (before+S (count-S before))%nat at 1 by lia.
    rewrite seq_app;cbn [Nat.add seq];reflexivity. }
  rewrite Split,flat_map_app;reflexivity.
Qed.
Lemma flat_map_cell_writes_nil : forall id offset (f:nat->list byte_access_event) values,
  (forall value,In value values -> cell_writes id offset (f value)=[]) -> cell_writes id offset (flat_map f values)=[].
Proof.
  intros id offset f values Empty;induction values as [|value values IH];[reflexivity|].
  cbn [flat_map];rewrite cell_writes_app,(Empty value (or_introl eq_refl)),IH;[reflexivity|].
  intros other Member;apply Empty;right;exact Member.
Qed.
Lemma flat_map_cell_writes_ext : forall id offset (f g:nat->list byte_access_event) values,
  (forall value,In value values -> cell_writes id offset (f value)=cell_writes id offset (g value)) ->
  cell_writes id offset (flat_map f values)=cell_writes id offset (flat_map g values).
Proof.
  intros id offset f g values Same;induction values as [|value values IH];[reflexivity|].
  cbn [flat_map];rewrite !cell_writes_app,(Same value (or_introl eq_refl)),IH;[reflexivity|].
  intros other Member;apply Same;right;exact Member.
Qed.

Section Plan.
Variable settings:interleaving_settings.
Variable threads:list barrier_thread.
Variable memory:byte_memory.
Local Notation iw:=(launch_index_width (settings_limits settings)).
Local Notation cfg:=(settings_memory settings).

Definition plan_context (thread:barrier_thread) :=
  PhysicalContext (settings_limits settings) (thread_context (collective_thread thread)).

Record phase_plan := {
  plan_phases:N->nat;
  plan_site:N->nat->N;
  plan_loops:N->nat->list Z;
  plan_start:nat->nat->thread_control;
  plan_steps:nat->nat->list (option byte_access_event);
  plan_stop:nat->nat->thread_control;
}.

Variable plan:phase_plan.
Local Notation phases thread:=(plan_phases plan (block_of_thread thread)).

Definition block_events block phase := pool_events (fun index thread=>
  if N.eqb (block_of_thread thread) block then run_events (plan_steps plan index phase) else []) 0 threads.
Fixpoint frozen block phase := match phase with
  | O=>memory | S earlier=>apply_writes (frozen block earlier) (block_events block earlier) end.
Definition plan_bound := S (fold_right (fun thread bound=>Nat.max (phases thread) bound) 0%nat threads).

Lemma plan_bound_above : forall index thread,nth_error threads index=Some thread -> (phases thread<plan_bound)%nat.
Proof.
  intros index thread Found;apply nth_error_In in Found;unfold plan_bound.
  induction threads as [|head rest IH];[contradiction|cbn [fold_right]].
  destruct Found as [<-|Member];[lia|specialize (IH Member);lia].
Qed.

Definition control_layouts control : Prop := match control with
  | ThreadRunning _ _ _ env _=>forall id descriptor,env id=Some (MemrefBinding descriptor) -> descriptor_injective descriptor
  | ThreadFinished=>True end.

Record phase_plan_valid := {
  plan_bound_contexts:forall thread,In thread threads ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread thread))=Returned tt;
  plan_initial:forall index thread,nth_error threads index=Some thread ->
    plan_start plan index 0=thread_state (collective_thread thread) /\ collective_wait thread=None /\ collective_generation thread=0%N;
  plan_run:forall index thread phase,nth_error threads index=Some thread -> (phase<=phases thread)%nat ->
    exists final_memory,phase_run iw cfg (plan_context thread) (plan_start plan index phase)
      (frozen (block_of_thread thread) phase) (plan_steps plan index phase) (plan_stop plan index phase) final_memory;
  plan_barrier:forall index thread phase,nth_error threads index=Some thread -> (phase<phases thread)%nat ->
    exists expected types operation following env continuation,
      plan_stop plan index phase=ThreadRunning expected types (RegionDo (BarrierInstruction operation []) following) env continuation /\
      barrier_declaration_check operation=true /\
      plan_start plan index (S phase)=ThreadRunning expected types following env continuation /\
      barrier_site operation=plan_site plan (block_of_thread thread) phase /\
      active_loop_indices continuation=plan_loops plan (block_of_thread thread) phase;
  plan_finish:forall index thread,nth_error threads index=Some thread -> plan_stop plan index (phases thread)=ThreadFinished;
  plan_local:forall first second left right phase a b,first<>second ->
    nth_error threads first=Some left -> nth_error threads second=Some right ->
    block_of_thread left=block_of_thread right -> (phase<=phases left)%nat ->
    In a (run_events (plan_steps plan first phase)) -> In b (run_events (plan_steps plan second phase)) -> ~byte_conflict a b;
  plan_cross:forall first second left right phase other a b,
    nth_error threads first=Some left -> nth_error threads second=Some right ->
    block_of_thread left<>block_of_thread right -> (phase<=phases left)%nat -> (other<=phases right)%nat ->
    In a (run_events (plan_steps plan first phase)) -> In b (run_events (plan_steps plan second other)) -> ~byte_conflict a b;
  plan_layouts:forall index thread phase steps rest control control_memory,
    nth_error threads index=Some thread -> (phase<=phases thread)%nat -> plan_steps plan index phase=steps++rest ->
    phase_run iw cfg (plan_context thread) (plan_start plan index phase) (frozen (block_of_thread thread) phase) steps control control_memory ->
    control_layouts control;
}.

Record phase_progress := { progress_generation:N->nat; progress_done:nat->nat }.
Definition progress_slice progress phase index thread :=
  let current:=progress_generation progress (block_of_thread thread) in
  if Nat.ltb phase current then run_events (plan_steps plan index phase)
  else if Nat.eqb phase current then run_events (firstn (progress_done progress index) (plan_steps plan index phase)) else [].
Definition progress_phase progress phase := pool_events (progress_slice progress phase) 0 threads.
Definition progress_sequence progress := flat_map (progress_phase progress) (seq 0 plan_bound).
Definition progress_bounded progress := forall index thread,nth_error threads index=Some thread ->
  (progress_generation progress (block_of_thread thread)<=phases thread)%nat.

Lemma progress_slice_member : forall progress phase index thread event,
  progress_bounded progress -> nth_error threads index=Some thread -> In event (progress_slice progress phase index thread) ->
  (phase<=phases thread)%nat /\ In event (run_events (plan_steps plan index phase)).
Proof.
  intros progress phase index thread event Bounded Found Member;specialize (Bounded index thread Found).
  unfold progress_slice in Member.
  destruct (Nat.ltb_spec phase (progress_generation progress (block_of_thread thread)));[split;[lia|exact Member]|].
  destruct (Nat.eqb_spec phase (progress_generation progress (block_of_thread thread)));[|contradiction].
  split;[lia|eapply run_events_firstn_member;exact Member].
Qed.

Lemma frozen_writes : forall block phase,
  frozen block phase=apply_writes memory (flat_map (block_events block) (seq 0 phase)).
Proof.
  intros block phase;induction phase as [|phase IH];[reflexivity|].
  rewrite seq_S,flat_map_app,apply_writes_app;cbn [frozen flat_map];rewrite app_nil_r,IH;reflexivity.
Qed.

(** The covering writes of a cell in the progress sequence, when only one
    thread of the current phase and no other block touches it. *)
Theorem progress_cell_writes_current : forall progress index thread id offset,
  progress_bounded progress -> nth_error threads index=Some thread ->
  (forall other right phase,nth_error threads other=Some right -> block_of_thread right<>block_of_thread thread ->
    (phase<=phases right)%nat -> cell_writes id offset (run_events (plan_steps plan other phase))=[]) ->
  (forall other right,nth_error threads other=Some right -> other<>index -> block_of_thread right=block_of_thread thread ->
    cell_writes id offset (run_events (plan_steps plan other (progress_generation progress (block_of_thread thread))))=[]) ->
  cell_writes id offset (progress_sequence progress)=
  cell_writes id offset (flat_map (block_events (block_of_thread thread)) (seq 0 (progress_generation progress (block_of_thread thread)))++
    run_events (firstn (progress_done progress index) (plan_steps plan index (progress_generation progress (block_of_thread thread))))).
Proof.
  intros progress index thread id offset Bounded Found Others Peers.
  set (block:=block_of_thread thread) in *;set (current:=progress_generation progress block) in *.
  assert (Less:(current<plan_bound)%nat) by (pose proof (plan_bound_above index thread Found);pose proof (Bounded index thread Found);
    unfold current,block;lia).
  unfold progress_sequence;rewrite (flat_map_seq_split _ plan_bound current Less),!cell_writes_app.
  assert (Other_slice:forall phase other right,nth_error threads other=Some right -> block_of_thread right<>block ->
    cell_writes id offset (progress_slice progress phase other right)=[]).
  { intros phase other right Right Different;unfold progress_slice.
    pose proof (Bounded other right Right) as Bound.
    destruct (Nat.ltb_spec phase (progress_generation progress (block_of_thread right))).
    - apply (Others other right phase Right Different);lia.
    - destruct (Nat.eqb_spec phase (progress_generation progress (block_of_thread right)));[|reflexivity].
      apply cell_writes_nil_prefix;apply (Others other right phase Right Different);lia. }
  f_equal.
  - unfold progress_phase;rewrite <-(flat_map_cell_writes_ext id offset (block_events block)
      (fun phase=>pool_events (progress_slice progress phase) 0 threads));[reflexivity|].
    intros phase Member;apply in_seq in Member.
    unfold block_events;rewrite !pool_events_cell_writes;apply pool_events_ext;intros other right Right;cbn [Nat.add].
    destruct (N.eqb_spec (block_of_thread right) block) as [Same|Different].
    + unfold progress_slice;rewrite Same;fold current.
      destruct (Nat.ltb_spec phase current);[reflexivity|lia].
    + symmetry;apply Other_slice with (1:=Right);exact Different.
  - rewrite <-app_nil_r;f_equal.
    + unfold progress_phase;rewrite pool_events_cell_writes.
      rewrite (pool_events_single _ 0 threads index thread Found);[unfold progress_slice;fold block current;
        rewrite Nat.ltb_irrefl,Nat.eqb_refl;reflexivity|].
      intros other right Right Different;cbn [Nat.add].
      destruct (N.eqb_spec (block_of_thread right) block) as [Same|Different_block].
      * unfold progress_slice;rewrite Same;fold current;rewrite Nat.ltb_irrefl,Nat.eqb_refl.
        apply cell_writes_nil_prefix;apply (Peers other right Right Different Same).
      * apply Other_slice with (1:=Right);exact Different_block.
    + apply flat_map_cell_writes_nil;intros phase Member;apply in_seq in Member.
      unfold progress_phase;rewrite pool_events_cell_writes;apply pool_events_nil;intros other right Right;cbn [Nat.add].
      destruct (N.eqb_spec (block_of_thread right) block) as [Same|Different].
      * unfold progress_slice;rewrite Same;fold current.
        destruct (Nat.ltb_spec phase current);[lia|];destruct (Nat.eqb_spec phase current);[lia|reflexivity].
      * apply Other_slice with (1:=Right);exact Different.
Qed.

(** The same sequence with one more completed step of the selected thread. *)
Definition advance_progress progress selected := {|
  progress_generation:=progress_generation progress;
  progress_done:=fun index=>if Nat.eqb index selected then S (progress_done progress index) else progress_done progress index |}.

Lemma run_events_firstn_succ : forall count steps observation,
  nth_error steps count=Some observation ->
  run_events (firstn (S count) steps)=run_events (firstn count steps)++observation_list observation.
Proof.
  assert (Succ:forall (values:list (option byte_access_event)) count value,nth_error values count=Some value ->
    firstn (S count) values=firstn count values++[value]).
  { induction values as [|head values IH];intros [|count] value Found;cbn in Found;try discriminate.
    - injection Found as <-;reflexivity.
    - cbn [firstn app];f_equal;exact (IH count value Found). }
  intros count steps observation Found;rewrite (Succ _ _ _ Found).
  rewrite run_events_app;cbn [run_events flat_map];rewrite app_nil_r;reflexivity.
Qed.

Theorem advance_cell_writes : forall progress index thread observation id offset,
  progress_bounded progress -> nth_error threads index=Some thread ->
  nth_error (plan_steps plan index (progress_generation progress (block_of_thread thread))) (progress_done progress index)=Some observation ->
  (cell_writes id offset (observation_list observation)=[] \/
   ((forall other right phase,nth_error threads other=Some right -> block_of_thread right<>block_of_thread thread ->
      (phase<=phases right)%nat -> cell_writes id offset (run_events (plan_steps plan other phase))=[]) /\
    (forall other right,nth_error threads other=Some right -> other<>index -> block_of_thread right=block_of_thread thread ->
      cell_writes id offset (run_events (plan_steps plan other (progress_generation progress (block_of_thread thread))))=[]))) ->
  cell_writes id offset (progress_sequence (advance_progress progress index))=
  cell_writes id offset (progress_sequence progress++observation_list observation).
Proof.
  intros progress index thread observation id offset Bounded Found Next Cases.
  assert (Slice:forall phase other right,nth_error threads other=Some right ->
    progress_slice (advance_progress progress index) phase other right=
    if Nat.eqb other index then
      (if Nat.eqb phase (progress_generation progress (block_of_thread right))
       then progress_slice progress phase other right++observation_list observation else progress_slice progress phase other right)
    else progress_slice progress phase other right).
  { intros phase other right Right;unfold progress_slice,advance_progress;cbn [progress_generation progress_done].
    destruct (Nat.eqb_spec other index) as [->|Different];[|reflexivity].
    rewrite Found in Right;injection Right as <-.
    destruct (Nat.ltb_spec phase (progress_generation progress (block_of_thread thread)));
      [destruct (Nat.eqb_spec phase (progress_generation progress (block_of_thread thread)));[lia|reflexivity]|].
    destruct (Nat.eqb_spec phase (progress_generation progress (block_of_thread thread))) as [->|];[|reflexivity].
    apply run_events_firstn_succ;exact Next. }
  set (current:=progress_generation progress (block_of_thread thread)) in *.
  assert (Less:(current<plan_bound)%nat) by (pose proof (plan_bound_above index thread Found);pose proof (Bounded index thread Found);
    unfold current;lia).
  destruct Cases as [Silent|[Others Peers]].
  - rewrite cell_writes_app,Silent,app_nil_r.
    unfold progress_sequence;apply flat_map_cell_writes_ext;intros phase _.
    unfold progress_phase;rewrite !pool_events_cell_writes;apply pool_events_ext;intros other right Right;cbn [Nat.add].
    rewrite (Slice phase other right Right).
    destruct (Nat.eqb other index),(Nat.eqb phase (progress_generation progress (block_of_thread right)));
      rewrite ?cell_writes_app,?Silent,?app_nil_r;reflexivity.
  - unfold progress_sequence;rewrite !(flat_map_seq_split _ plan_bound current Less),!cell_writes_app.
    assert (Other_slice:forall phase other right,nth_error threads other=Some right -> block_of_thread right<>block_of_thread thread ->
      cell_writes id offset (progress_slice (advance_progress progress index) phase other right)=[] /\
      cell_writes id offset (progress_slice progress phase other right)=[]).
    { intros phase other right Right Different.
      assert (Base:cell_writes id offset (progress_slice progress phase other right)=[]).
      { unfold progress_slice;pose proof (Bounded other right Right) as Bound.
        destruct (Nat.ltb_spec phase (progress_generation progress (block_of_thread right))).
        - apply (Others other right phase Right Different);lia.
        - destruct (Nat.eqb_spec phase (progress_generation progress (block_of_thread right)));[|reflexivity].
          apply cell_writes_nil_prefix;apply (Others other right phase Right Different);lia. }
      split;[|exact Base].
      rewrite (Slice phase other right Right);destruct (Nat.eqb_spec other index) as [->|];[|exact Base].
      rewrite Found in Right;injection Right as ->;contradiction. }
    assert (Before:forall phase,In phase (seq 0 current) ->
      cell_writes id offset (progress_phase (advance_progress progress index) phase)=cell_writes id offset (progress_phase progress phase)).
    { intros phase Member;apply in_seq in Member.
      unfold progress_phase;rewrite !pool_events_cell_writes;apply pool_events_ext;intros other right Right;cbn [Nat.add].
      rewrite (Slice phase other right Right);destruct (Nat.eqb_spec other index) as [->|];[|reflexivity].
      rewrite Found in Right;injection Right as <-;fold current;destruct (Nat.eqb_spec phase current);[lia|reflexivity]. }
    rewrite (flat_map_cell_writes_ext id offset _ _ (seq 0 current) Before);rewrite <-!app_assoc;f_equal.
    assert (After:forall phase,In phase (seq (S current) (plan_bound-S current)) ->
      cell_writes id offset (progress_phase (advance_progress progress index) phase)=[] /\
      cell_writes id offset (progress_phase progress phase)=[]).
    { intros phase Member;apply in_seq in Member;unfold progress_phase;rewrite !pool_events_cell_writes.
      split;apply pool_events_nil;intros other right Right;cbn [Nat.add];
        (destruct (N.eqb_spec (block_of_thread right) (block_of_thread thread)) as [Same|Different];
         [|apply (Other_slice phase other right Right Different)]).
      all: try (rewrite (Slice phase other right Right);destruct (Nat.eqb other index)).
      all: unfold progress_slice;rewrite ?Same;fold current;
        destruct (Nat.ltb_spec phase current);try lia;destruct (Nat.eqb_spec phase current);try lia;reflexivity. }
    rewrite (flat_map_cell_writes_nil id offset _ _ (fun phase Member=>proj1 (After phase Member))).
    rewrite (flat_map_cell_writes_nil id offset _ _ (fun phase Member=>proj2 (After phase Member))).
    rewrite !app_nil_r.
    unfold progress_phase;rewrite !pool_events_cell_writes.
    assert (Single:forall progress',progress_generation progress'=progress_generation progress ->
      (forall other,other<>index -> progress_done progress' other=progress_done progress other) ->
      pool_events (fun other right=>cell_writes id offset (progress_slice progress' current other right)) 0 threads=
      cell_writes id offset (progress_slice progress' current index thread)).
    { intros progress' Generation Done;rewrite (pool_events_single _ 0 threads index thread Found);[reflexivity|].
      intros other right Right Different;cbn [Nat.add].
      destruct (N.eqb_spec (block_of_thread right) (block_of_thread thread)) as [Same|Different_block].
      - unfold progress_slice;rewrite Generation,Same;fold current;rewrite Nat.ltb_irrefl,Nat.eqb_refl.
        apply cell_writes_nil_prefix;exact (Peers other right Right Different Same).
      - unfold progress_slice;rewrite Generation;rewrite (Done other Different).
        change (cell_writes id offset (progress_slice progress current other right)=[]).
        exact (proj2 (Other_slice current other right Right Different_block)). }
    rewrite (Single (advance_progress progress index) eq_refl);[|intros other Different;cbn;
      apply Nat.eqb_neq in Different;rewrite Different;reflexivity].
    rewrite (Single progress eq_refl (fun _ _=>eq_refl)).
    rewrite (Slice current index thread Found),Nat.eqb_refl;fold current;rewrite Nat.eqb_refl,cell_writes_app;reflexivity.
Qed.
End Plan.
