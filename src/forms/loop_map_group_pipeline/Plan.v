(** * The phase plan of [loop.map_group_pipeline] (#1639 part B, step 3b; STATUS "Plan agent").
    The kernel runs, per thread, three barrier-free phases: copy | barrier | phase A | barrier | phase B.
    [gp_plan] is the plan computed from the threads' actual runs ([PlanBuild.built_plan], two barriers per
    block); [gp_plan_valid] proves [PhasePlan.phase_plan_valid] for it from per-thread run facts.
    Footprints ([gp_event_ok]): every recorded event of thread (block, lane) in phase [ph] is
    - a read of a read-only allocation (z, load-only views), or
    - a 4-byte word access at word [c] of an allocation, which, for a write, the thread itself owns in [ph]
      ([gp_owns block lane ph alloc c]: global T/out cells by injective affine stores, workgroup copy cells by the
      striped owner lane), and, for a read, some lane of the SAME block owns in an EARLIER phase.
    Ownership is unique ([gp_owns_unique]), so writes of different threads never meet, a read never meets a write
    of the same phase or of another block, and [plan_local]/[plan_cross] follow. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace Ordering MemoryEquivalence AddressBinding ReferenceVisibility PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild PhaseViews PhaseInvariant.
From Kcert.Analyses.groupmap Require Import EventFree.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
Import ListNotations.
Open Scope Z_scope.

Section Plan.
Variable settings:interleaving_settings.
Variable threads:list barrier_thread.
Variable memory:byte_memory.
Variable fuel:nat.
Local Notation iw:=(launch_index_width (settings_limits settings)).
Local Notation cfg:=(settings_memory settings).

(** ** Threads: one per (block, lane), lanes distinct within a block. *)
Hypothesis pool_ranges:forall index thread,nth_error threads index=Some thread ->
  0<=thread_block thread /\ block_of_thread thread=Z.to_N (thread_block thread).
Hypothesis pool_unique:forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
  thread_block left=thread_block right -> thread_lane left=thread_lane right -> first=second.
Hypothesis pool_bound_contexts:forall thread,In thread threads ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread thread))=Returned tt.
Hypothesis pool_fresh:forall index thread,nth_error threads index=Some thread ->
  collective_wait thread=None /\ collective_generation thread=0%N.
Hypothesis disjoint:allocations_disjoint memory.

(** ** Footprints *)
Variable gp_readonly:nat -> Prop.
Variable gp_owns:Z -> Z -> nat -> nat -> Z -> Prop.   (* block lane phase allocation word *)
Hypothesis gp_owns_unique:forall b l p b' l' p' a c,gp_owns b l p a c -> gp_owns b' l' p' a c -> b=b' /\ l=l' /\ p=p'.
Hypothesis gp_readonly_unowned:forall a b l p c,gp_readonly a -> ~gp_owns b l p a c.

Definition gp_event_ok thread (ph:nat) (e:byte_access_event) : Prop :=
  (event_mode e=ReadAccess /\ gp_readonly (event_allocation e)) \/
  (exists c,event_width e=Store32 /\ event_offset e=4*c /\
    ((event_mode e=WriteAccess /\ gp_owns (thread_block thread) (thread_lane thread) ph (event_allocation e) c) \/
     (event_mode e=ReadAccess /\ exists l p,(p<ph)%nat /\ gp_owns (thread_block thread) l p (event_allocation e) c))).

(** ** Per-thread run facts (the stage instantiates them from RunSpec P1-P4). *)
Variable gp_start:barrier_thread -> nat -> thread_control -> Prop.   (* the control a thread starts phase [ph] with *)
Variable gp_ready:N -> nat -> byte_memory -> Prop.                    (* the block's frozen memory at phase [ph] *)
Variable gp_site:nat -> N.
Variable gp_loops:nat -> list Z.

Definition gp_barrier_stop ph stop next : Prop :=
  exists expected types operation following env continuation,
    stop=ThreadRunning expected types (RegionDo (BarrierInstruction operation []) following) env continuation /\
    barrier_declaration_check operation=true /\ barrier_site operation=gp_site ph /\
    active_loop_indices continuation=gp_loops ph /\ next=ThreadRunning expected types following env continuation.

Hypothesis gp_start_initial:forall index thread,nth_error threads index=Some thread ->
  gp_start thread 0 (thread_state (collective_thread thread)).
Hypothesis gp_start_views:forall index thread ph control,nth_error threads index=Some thread -> (ph<=2)%nat ->
  gp_start thread ph control -> phase_control_views descriptor_injective control.
Hypothesis gp_ready_initial:forall index thread,nth_error threads index=Some thread -> gp_ready (block_of_thread thread) 0 memory.
Hypothesis gp_thread_phase:forall index thread ph control fz,nth_error threads index=Some thread -> (ph<=2)%nat ->
  gp_start thread ph control -> gp_ready (block_of_thread thread) ph fz -> memory_headers_equal memory fz ->
  exists steps stop final,phase_run iw cfg (plan_context settings thread) control fz steps stop final /\
    at_stop stop=true /\ (length steps<=fuel)%nat /\ (forall e,In e (run_events steps) -> gp_event_ok thread ph e) /\
    ((ph<2)%nat -> exists next,gp_barrier_stop ph stop next /\ gp_start thread (S ph) next) /\
    (ph=2%nat -> stop=ThreadFinished).
(** The next frozen memory: every cell a thread of the block writes holds that thread's phase result; every
    other cell is unchanged. ([start]: the controls the block's threads start the phase with.) *)
Hypothesis gp_ready_step:forall block ph fz fz' (start:nat->thread_control),(ph<=2)%nat ->
  (exists index thread,nth_error threads index=Some thread /\ block_of_thread thread=block) -> gp_ready block ph fz ->
  memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
  (forall index thread,nth_error threads index=Some thread -> block_of_thread thread=block -> gp_start thread ph (start index)) ->
  (forall index thread steps stop final id offset,nth_error threads index=Some thread -> block_of_thread thread=block ->
    phase_run iw cfg (plan_context settings thread) (start index) fz steps stop final -> at_stop stop=true ->
    cell_writes id offset (run_events steps)<>[] -> phase_cell fz' id offset=phase_cell final id offset) ->
  (forall id offset,(forall index thread steps stop final,nth_error threads index=Some thread -> block_of_thread thread=block ->
    phase_run iw cfg (plan_context settings thread) (start index) fz steps stop final -> at_stop stop=true ->
    cell_writes id offset (run_events steps)=[]) -> phase_cell fz' id offset=phase_cell fz id offset) ->
  gp_ready block (S ph) fz'.

Definition gp_plan := built_plan settings threads memory fuel (fun _=>2%nat) (fun _ ph=>gp_site ph) (fun _ ph=>gp_loops ph).

(** ** Footprints never conflict across threads of a phase or across blocks *)
Lemma store32_bytes : Z.of_nat (storage_bytes Store32)=4.
Proof. reflexivity. Qed.

Lemma conflict_owners : forall t1 t2 p1 p2 e1 e2 m1 m2,
  memory_headers_equal memory m1 -> memory_headers_equal memory m2 ->
  event_valid iw cfg m1 e1 -> event_valid iw cfg m2 e2 ->
  gp_event_ok t1 p1 e1 -> gp_event_ok t2 p2 e2 -> byte_conflict e1 e2 ->
  exists a c l1 q1 l2 q2,gp_owns (thread_block t1) l1 q1 a c /\ gp_owns (thread_block t2) l2 q2 a c /\
    ((event_mode e1=WriteAccess /\ l1=thread_lane t1 /\ q1=p1) \/ (event_mode e1=ReadAccess /\ (q1<p1)%nat)) /\
    ((event_mode e2=WriteAccess /\ l2=thread_lane t2 /\ q2=p2) \/ (event_mode e2=ReadAccess /\ (q2<p2)%nat)) /\
    (event_mode e1=WriteAccess \/ event_mode e2=WriteAccess).
Proof.
  intros t1 t2 p1 p2 e1 e2 m1 m2 H1 H2 V1 V2 Ok1 Ok2 Conflict.
  destruct (Nat.eq_dec (event_allocation e1) (event_allocation e2)) as [Same|Diff];
    [|exfalso;exact (distinct_allocations_free iw cfg memory m1 m2 e1 e2 disjoint H1 H2 V1 V2 Diff Conflict)].
  pose proof Conflict as [_ [Overlap Mode]].
  destruct Ok1 as [[R1 RO1]|[c1 [W1 [O1 K1]]]].
  - exfalso;destruct Mode as [M|M];[congruence|].
    destruct Ok2 as [[R2 _]|[c2 [_ [_ [[_ Own]|[R2 _]]]]]];[congruence| |congruence].
    rewrite <-Same in Own;exact (gp_readonly_unowned _ _ _ _ _ RO1 Own).
  - destruct Ok2 as [[R2 RO2]|[c2 [W2 [O2 K2]]]].
    + exfalso;destruct Mode as [M|M];[|congruence].
      destruct K1 as [[_ Own]|[R1 _]];[|congruence].
      rewrite Same in Own;exact (gp_readonly_unowned _ _ _ _ _ RO2 Own).
    + destruct (Z.eq_dec c1 c2) as [<-|Ne].
      * exists (event_allocation e1),c1.
        destruct K1 as [[M1 Own1]|[M1 [l1 [q1 [Q1 Own1]]]]];destruct K2 as [[M2 Own2]|[M2 [l2 [q2 [Q2 Own2]]]]];
          rewrite <-?Same in Own2.
        -- exists (thread_lane t1),p1,(thread_lane t2),p2;repeat split;auto.
        -- exists (thread_lane t1),p1,l2,q2;repeat split;auto.
        -- exists l1,q1,(thread_lane t2),p2;repeat split;auto.
        -- exfalso;destruct Mode;congruence.
      * exfalso;apply (same_allocation_cells_free iw cfg m1 m2 e1 e2 4 0 c1 c2
          (memory_headers_equal_trans' _ _ _ (memory_headers_equal_sym _ _ H1) H2) V1 V2 Same ltac:(congruence)
          ltac:(rewrite W1;reflexivity) ltac:(rewrite O1;ring) ltac:(rewrite O2;ring) Ne Overlap).
Qed.

Theorem gp_local_free : forall t1 t2 ph e1 e2 m1 m2,
  thread_block t1=thread_block t2 -> thread_lane t1<>thread_lane t2 ->
  memory_headers_equal memory m1 -> memory_headers_equal memory m2 ->
  event_valid iw cfg m1 e1 -> event_valid iw cfg m2 e2 ->
  gp_event_ok t1 ph e1 -> gp_event_ok t2 ph e2 -> ~byte_conflict e1 e2.
Proof.
  intros t1 t2 ph e1 e2 m1 m2 Block Lane H1 H2 V1 V2 Ok1 Ok2 Conflict.
  destruct (conflict_owners t1 t2 ph ph e1 e2 m1 m2 H1 H2 V1 V2 Ok1 Ok2 Conflict)
    as [a [c [l1 [q1 [l2 [q2 [Own1 [Own2 [K1 [K2 Mode]]]]]]]]]].
  destruct (gp_owns_unique _ _ _ _ _ _ _ _ Own1 Own2) as [_ [<- <-]].
  destruct K1 as [[M1 [-> ->]]|[M1 Q1]];destruct K2 as [[M2 [L2 Q2]]|[M2 Q2]].
  - exact (Lane L2).
  - lia.
  - lia.
  - destruct Mode;congruence.
Qed.

Theorem gp_cross_free : forall t1 t2 p1 p2 e1 e2 m1 m2,
  thread_block t1<>thread_block t2 ->
  memory_headers_equal memory m1 -> memory_headers_equal memory m2 ->
  event_valid iw cfg m1 e1 -> event_valid iw cfg m2 e2 ->
  gp_event_ok t1 p1 e1 -> gp_event_ok t2 p2 e2 -> ~byte_conflict e1 e2.
Proof.
  intros t1 t2 p1 p2 e1 e2 m1 m2 Block H1 H2 V1 V2 Ok1 Ok2 Conflict.
  destruct (conflict_owners t1 t2 p1 p2 e1 e2 m1 m2 H1 H2 V1 V2 Ok1 Ok2 Conflict)
    as [a [c [l1 [q1 [l2 [q2 [Own1 [Own2 _]]]]]]]].
  exact (Block (proj1 (gp_owns_unique _ _ _ _ _ _ _ _ Own1 Own2))).
Qed.

Lemma same_block_ids : forall i1 i2 t1 t2,nth_error threads i1=Some t1 -> nth_error threads i2=Some t2 ->
  (block_of_thread t1=block_of_thread t2 <-> thread_block t1=thread_block t2).
Proof.
  intros i1 i2 t1 t2 F1 F2;destruct (pool_ranges _ _ F1) as [P1 E1];destruct (pool_ranges _ _ F2) as [P2 E2].
  rewrite E1,E2;split;[intros E;apply (f_equal Z.of_N) in E;rewrite !Z2N.id in E by lia;exact E|intros ->;reflexivity].
Qed.

(** ** Stopped runs are unique *)
Lemma stopped_same : forall context control m s1 t1 f1 s2 t2 f2,
  phase_run iw cfg context control m s1 t1 f1 -> at_stop t1=true ->
  phase_run iw cfg context control m s2 t2 f2 -> at_stop t2=true -> s1=s2 /\ t1=t2 /\ f1=f2.
Proof.
  intros context control m s1 t1 f1 s2 t2 f2 R1 S1 R2 S2.
  pose proof (run_to_stop_complete _ _ _ _ _ _ _ _ (Nat.max (length s1) (length s2)) R1 S1 ltac:(lia)) as E1.
  pose proof (run_to_stop_complete _ _ _ _ _ _ _ _ (Nat.max (length s1) (length s2)) R2 S2 ltac:(lia)) as E2.
  rewrite E1 in E2;injection E2 as -> -> ->;auto.
Qed.

(** ** The computed plan follows the canonical phases *)
Local Notation bstart:=(built_start settings threads memory fuel).
Local Notation bfrozen:=(built_frozen settings threads memory fuel).
Local Notation bresult ph index:=(run_result settings threads fuel (fst (built settings threads memory fuel ph))
  (snd (built settings threads memory fuel ph)) index).

Lemma built_frozen_succ : forall block ph,
  bfrozen block (S ph)=apply_writes (bfrozen block ph)
    (built_events settings threads fuel (fst (built settings threads memory fuel ph)) (snd (built settings threads memory fuel ph)) block).
Proof. intros block ph;unfold built_frozen;cbn [built];destruct (built settings threads memory fuel ph);reflexivity. Qed.

Lemma built_headers : forall ph block,memory_headers_equal memory (bfrozen block ph).
Proof.
  induction ph as [|ph IH];intros block;[intros id;reflexivity|].
  rewrite built_frozen_succ;eapply memory_headers_equal_trans';[exact (IH block)|apply apply_writes_headers].
Qed.

Definition phase_facts ph index thread steps stop final : Prop :=
  bresult ph index=Some (steps,stop,final) /\
  phase_run iw cfg (plan_context settings thread) (bstart index ph) (bfrozen (block_of_thread thread) ph) steps stop final /\
  at_stop stop=true /\ (forall e,In e (run_events steps) -> gp_event_ok thread ph e) /\
  ((ph<2)%nat -> exists next,gp_barrier_stop ph stop next /\ gp_start thread (S ph) next) /\ (ph=2%nat -> stop=ThreadFinished).

Lemma phase_result : forall ph,(ph<=2)%nat ->
  (forall index thread,nth_error threads index=Some thread -> gp_start thread ph (bstart index ph)) ->
  (forall index thread,nth_error threads index=Some thread -> gp_ready (block_of_thread thread) ph (bfrozen (block_of_thread thread) ph)) ->
  forall index thread,nth_error threads index=Some thread -> exists steps stop final,phase_facts ph index thread steps stop final.
Proof.
  intros ph Bound Starts Readys index thread Found.
  destruct (gp_thread_phase index thread ph (bstart index ph) (bfrozen (block_of_thread thread) ph) Found Bound
    (Starts index thread Found) (Readys index thread Found) (built_headers ph _))
    as [steps [stop [final [Run [Stop [Length [Events [Next Last]]]]]]]].
  exists steps,stop,final;split;[|auto].
  unfold run_result;rewrite (context_at_found settings threads _ _ Found),(block_at_found threads _ _ Found).
  apply run_to_stop_complete;[exact Run|exact Stop|exact Length].
Qed.

Lemma built_events_cell : forall ph block id offset events,
  (forall index thread,nth_error threads index=Some thread -> block_of_thread thread=block ->
    cell_writes id offset (run_events (result_steps (bresult ph index)))=events index) ->
  forall selected,
  (forall index thread,nth_error threads index=Some thread -> block_of_thread thread=block -> index<>selected -> events index=[]) ->
  cell_writes id offset (built_events settings threads fuel (fst (built settings threads memory fuel ph))
    (snd (built settings threads memory fuel ph)) block)=
  match nth_error threads selected with Some thread=>if N.eqb (block_of_thread thread) block then events selected else [] | None=>[] end.
Proof.
  intros ph block id offset events Each selected Others.
  unfold built_events;rewrite pool_events_cell_writes.
  destruct (nth_error threads selected) as [chosen|] eqn:Chosen.
  - rewrite (pool_events_single _ 0 threads selected chosen Chosen);cbn [Nat.add].
    + destruct (N.eqb_spec (block_of_thread chosen) block) as [B|];[exact (Each _ _ Chosen B)|reflexivity].
    + intros index thread Found Diff;cbn [Nat.add].
      destruct (N.eqb_spec (block_of_thread thread) block) as [B|];[|reflexivity].
      rewrite (Each _ _ Found B);exact (Others _ _ Found B Diff).
  - apply pool_events_nil;intros index thread Found;cbn [Nat.add].
    destruct (N.eqb_spec (block_of_thread thread) block) as [B|];[|reflexivity].
    rewrite (Each _ _ Found B);apply (Others _ _ Found B);intros ->;congruence.
Qed.

(** The frozen memory of the next phase (also after the last phase, [ph = 2]). *)
Lemma ready_succ : forall ph,(ph<=2)%nat ->
  (forall index thread,nth_error threads index=Some thread -> gp_start thread ph (bstart index ph)) ->
  (forall index thread,nth_error threads index=Some thread -> gp_ready (block_of_thread thread) ph (bfrozen (block_of_thread thread) ph)) ->
  forall index thread,nth_error threads index=Some thread -> gp_ready (block_of_thread thread) (S ph) (bfrozen (block_of_thread thread) (S ph)).
Proof.
  intros ph Bound Starts Readys.
  pose proof (phase_result ph Bound Starts Readys) as Run.
  intros index thread Found;set (block:=block_of_thread thread).
  rewrite built_frozen_succ.
  apply (gp_ready_step block ph (bfrozen block ph) _ (fun i=>bstart i ph) Bound
    (ex_intro _ index (ex_intro _ thread (conj Found eq_refl))) (Readys index thread Found)
    (built_headers ph block) (apply_writes_headers _ _)).
  * intros i th F _;exact (Starts i th F).
  * intros i th steps stop final id offset F B R S W.
    destruct (Run i th F) as [steps' [stop' [final' [Result [R' [S' [Ok _]]]]]]].
    rewrite B in R';destruct (stopped_same _ _ _ _ _ _ _ _ _ R S R' S') as [<- [<- <-]].
    rewrite (phase_run_memory _ _ _ _ _ _ _ _ R);apply apply_writes_same_cell_writes.
    rewrite (built_events_cell ph block id offset (fun j=>cell_writes id offset (run_events (result_steps (bresult ph j))))
      (fun _ _ _ _=>eq_refl) i).
    -- rewrite F,B,N.eqb_refl,Result;reflexivity.
    -- intros j tj Fj Bj Dj.
       destruct (Run j tj Fj) as [sj [stj [fj [Rj [RRj [Sj [Okj _]]]]]]];rewrite Rj;cbn [result_steps].
       destruct (cell_writes id offset (run_events sj)) as [|b rest] eqn:Wj;[reflexivity|exfalso].
       destruct (cell_writes id offset (run_events steps)) as [|a rest'] eqn:Wi;[congruence|].
       assert (Ia:In a (cell_writes id offset (run_events steps))) by (rewrite Wi;left;reflexivity).
       assert (Ib:In b (cell_writes id offset (run_events sj))) by (rewrite Wj;left;reflexivity).
       unfold cell_writes in Ia,Ib;apply filter_In in Ia as [Ma Xa];apply filter_In in Ib as [Mb Xb].
       unfold writes_cell in Xa,Xb;apply andb_true_iff in Xa as [Aa Ca];apply andb_true_iff in Xb as [_ Cb].
       rewrite Bj in RRj.
       pose proof (phase_run_events_valid _ _ _ _ _ _ _ _ _ R Ma) as Va.
       pose proof (phase_run_events_valid _ _ _ _ _ _ _ _ _ RRj Mb) as Vb.
       pose proof (covering_events_conflict _ _ _ _ _ _ _ Va Vb Ca Cb (or_introl (proj1 (access_writes_spec a) Aa))) as Conflict.
       assert (Blocks:thread_block th=thread_block tj) by (apply (proj1 (same_block_ids i j th tj F Fj));congruence).
       refine (gp_local_free th tj ph a b _ _ Blocks _ (built_headers ph block) (built_headers ph block) Va Vb
         (Ok a Ma) (Okj b Mb) Conflict).
       intros Lanes;exact (Dj (eq_sym (pool_unique i j th tj F Fj Blocks Lanes))).
  * intros id offset Hyp.
    rewrite (apply_writes_same_cell_writes _ [] _ id offset);[reflexivity|].
    unfold built_events;rewrite pool_events_cell_writes;apply pool_events_nil;intros j tj Fj;cbn [Nat.add].
    destruct (N.eqb_spec (block_of_thread tj) block) as [Bj|];[|reflexivity].
    destruct (Run j tj Fj) as [sj [stj [fj [Rj [RRj [Sj _]]]]]];rewrite Rj;cbn [result_steps].
    rewrite Bj in RRj;exact (Hyp j tj sj stj fj Fj Bj RRj Sj).
Qed.

Theorem built_follows : forall ph,(ph<=2)%nat ->
  (forall index thread,nth_error threads index=Some thread -> gp_start thread ph (bstart index ph)) /\
  (forall index thread,nth_error threads index=Some thread -> gp_ready (block_of_thread thread) ph (bfrozen (block_of_thread thread) ph)).
Proof.
  induction ph as [|ph IH];intros Bound.
  - split.
    + intros index thread Found;unfold built_start;cbn [built fst];unfold initial_at,thread_at;rewrite Found.
      exact (gp_start_initial index thread Found).
    + intros index thread Found;unfold built_frozen;cbn [built snd];exact (gp_ready_initial index thread Found).
  - destruct (IH ltac:(lia)) as [Starts Readys].
    pose proof (phase_result ph ltac:(lia) Starts Readys) as Run.
    split.
    + intros index thread Found;destruct (Run index thread Found) as [steps [stop [final [Result [_ [_ [_ [Next _]]]]]]]].
      destruct (Next ltac:(lia)) as [next [Barrier Spec]].
      rewrite built_start_succ;unfold built_stop;rewrite Result;cbn [result_stop].
      destruct Barrier as [expected [types [operation [following [env [continuation [-> [_ [_ [_ ->]]]]]]]]]];exact Spec.
    + exact (ready_succ ph ltac:(lia) Starts Readys).
Qed.

Theorem built_thread_facts : forall index thread ph,nth_error threads index=Some thread -> (ph<=2)%nat ->
  exists steps stop final,phase_facts ph index thread steps stop final.
Proof.
  intros index thread ph Found Bound;destruct (built_follows ph Bound) as [Starts Readys].
  exact (phase_result ph Bound Starts Readys index thread Found).
Qed.

Lemma facts_steps : forall index thread ph steps stop final,phase_facts ph index thread steps stop final ->
  built_steps settings threads memory fuel index ph=steps /\ built_stop settings threads memory fuel index ph=stop.
Proof. intros index thread ph steps stop final [Result _];unfold built_steps,built_stop;rewrite Result;auto. Qed.

Theorem start_views : forall ph index thread,(ph<=2)%nat -> nth_error threads index=Some thread ->
  phase_control_views descriptor_injective (bstart index ph).
Proof.
  intros ph index thread Bound Found;exact (gp_start_views index thread ph _ Found Bound (proj1 (built_follows ph Bound) index thread Found)).
Qed.

Lemma views_layouts : forall control,phase_control_views descriptor_injective control -> control_layouts control.
Proof.
  intros [expected types region env continuation|] Views;[|exact I].
  destruct Views as [_ [Env _]];intros id descriptor Found;exact (Env id _ Found).
Qed.

(** ** The plan is valid *)
Theorem gp_plan_valid : phase_plan_valid settings threads memory gp_plan.
Proof.
  split.
  - exact pool_bound_contexts.
  - intros index thread Found;split;[|exact (pool_fresh index thread Found)].
    cbn [plan_start gp_plan built_plan];unfold built_start;cbn [built fst];unfold initial_at,thread_at;rewrite Found;reflexivity.
  - intros index thread phase Found Bound;cbn [plan_phases gp_plan built_plan] in Bound.
    apply built_run;[|exact Found|exact Bound].
    intros i th ph Found' Bound';destruct (built_thread_facts i th ph Found' Bound') as [steps [stop [final [Result _]]]].
    exists steps,stop,final;exact Result.
  - intros index thread phase Found Bound;cbn [plan_phases plan_start plan_stop plan_site plan_loops gp_plan built_plan] in *.
    destruct (built_thread_facts index thread phase Found ltac:(lia)) as [steps [stop [final Facts]]].
    pose proof (facts_steps _ _ _ _ _ _ Facts) as [_ Stop].
    destruct Facts as [_ [_ [_ [_ [Next _]]]]].
    destruct (Next Bound) as [next [[expected [types [operation [following [env [continuation [-> [Check [Site [Loops ->]]]]]]]]]] _]].
    exists expected,types,operation,following,env,continuation.
    split;[exact Stop|split;[exact Check|split;[|split;[exact Site|exact Loops]]]].
    rewrite built_start_succ,Stop;reflexivity.
  - intros index thread Found;cbn [plan_phases plan_stop gp_plan built_plan].
    destruct (built_thread_facts index thread 2 Found (le_n _)) as [steps [stop [final Facts]]].
    pose proof (facts_steps _ _ _ _ _ _ Facts) as [_ Stop];destruct Facts as [_ [_ [_ [_ [_ Last]]]]].
    rewrite Stop;exact (Last eq_refl).
  - intros first second left right phase a b Different Left Right Same Bound A B.
    cbn [plan_phases plan_steps gp_plan built_plan] in *.
    destruct (built_thread_facts first left phase Left Bound) as [s1 [t1 [f1 F1]]].
    destruct (built_thread_facts second right phase Right Bound) as [s2 [t2 [f2 F2]]].
    rewrite (proj1 (facts_steps _ _ _ _ _ _ F1)) in A;rewrite (proj1 (facts_steps _ _ _ _ _ _ F2)) in B.
    destruct F1 as [_ [R1 [_ [Ok1 _]]]];destruct F2 as [_ [R2 [_ [Ok2 _]]]].
    assert (Blocks:thread_block left=thread_block right) by exact (proj1 (same_block_ids first second left right Left Right) Same).
    apply (gp_local_free left right phase a b (bfrozen (block_of_thread left) phase) (bfrozen (block_of_thread right) phase) Blocks).
    + intros Lanes;exact (Different (pool_unique first second left right Left Right Blocks Lanes)).
    + apply built_headers.
    + apply built_headers.
    + exact (phase_run_events_valid _ _ _ _ _ _ _ _ _ R1 A).
    + exact (phase_run_events_valid _ _ _ _ _ _ _ _ _ R2 B).
    + exact (Ok1 a A).
    + exact (Ok2 b B).
  - intros first second left right phase other a b Left Right Different Bound Other A B.
    cbn [plan_phases plan_steps gp_plan built_plan] in *.
    destruct (built_thread_facts first left phase Left Bound) as [s1 [t1 [f1 F1]]].
    destruct (built_thread_facts second right other Right Other) as [s2 [t2 [f2 F2]]].
    rewrite (proj1 (facts_steps _ _ _ _ _ _ F1)) in A;rewrite (proj1 (facts_steps _ _ _ _ _ _ F2)) in B.
    destruct F1 as [_ [R1 [_ [Ok1 _]]]];destruct F2 as [_ [R2 [_ [Ok2 _]]]].
    apply (gp_cross_free left right phase other a b (bfrozen (block_of_thread left) phase) (bfrozen (block_of_thread right) other)).
    + intros Blocks;exact (Different (proj2 (same_block_ids first second left right Left Right) Blocks)).
    + apply built_headers.
    + apply built_headers.
    + exact (phase_run_events_valid _ _ _ _ _ _ _ _ _ R1 A).
    + exact (phase_run_events_valid _ _ _ _ _ _ _ _ _ R2 B).
    + exact (Ok1 a A).
    + exact (Ok2 b B).
  - intros index thread phase steps rest control control_memory Found Bound Split Run.
    cbn [plan_phases plan_start gp_plan built_plan] in *.
    apply views_layouts;eapply phase_run_views;[exact Run|].
    exact (start_views phase index thread Bound Found).
Qed.

(** ** Exports for the stage *)
Theorem gp_plan_ready : forall index thread ph,
  nth_error threads index=Some thread -> (ph<=2)%nat ->
  gp_start thread ph (plan_start gp_plan index ph) /\
  gp_ready (block_of_thread thread) ph (frozen threads memory gp_plan (block_of_thread thread) ph) /\
  memory_headers_equal memory (frozen threads memory gp_plan (block_of_thread thread) ph).
Proof.
  intros index thread ph Found Bound;unfold gp_plan;rewrite built_frozen_agrees.
  destruct (built_follows ph Bound) as [Starts Readys].
  split;[exact (Starts index thread Found)|split;[exact (Readys index thread Found)|apply built_headers]].
Qed.

(** The block's frozen memory after the last phase (phase B) satisfies [gp_ready] at phase 3. *)
Theorem gp_plan_final : forall index thread,nth_error threads index=Some thread ->
  gp_ready (block_of_thread thread) 3 (frozen threads memory gp_plan (block_of_thread thread) 3) /\
  memory_headers_equal memory (frozen threads memory gp_plan (block_of_thread thread) 3).
Proof.
  intros index thread Found;unfold gp_plan;rewrite built_frozen_agrees.
  destruct (built_follows 2 (le_n 2)) as [Starts Readys].
  split;[exact (ready_succ 2 (le_n 2) Starts Readys index thread Found)|apply built_headers].
Qed.

Theorem gp_plan_events : forall index thread ph e,
  nth_error threads index=Some thread -> (ph<=2)%nat ->
  In e (run_events (plan_steps gp_plan index ph)) -> gp_event_ok thread ph e.
Proof.
  intros index thread ph e Found Bound Member;cbn [plan_steps gp_plan built_plan] in Member.
  destruct (built_thread_facts index thread ph Found Bound) as [steps [stop [final F]]].
  rewrite (proj1 (facts_steps _ _ _ _ _ _ F)) in Member;destruct F as [_ [_ [_ [Ok _]]]];exact (Ok e Member).
Qed.
End Plan.
