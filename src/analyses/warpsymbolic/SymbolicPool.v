(** * Every run of a launched pool of a symbolic warp program
    Each thread runs its filled body to the end, reaches every exchange with its
    word, reads only outside the output, and writes only the source stores it
    owns, done under its own name. [sp_runs] applies [warp_runs] to the plan of
    all threads: every maximal run ends with the memory of the source stores.
    (Follows SubgroupPool.v, with the per-thread facts as hypotheses.) *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR WarpProgram.
From Kcert.Spec.target Require Import Launch Barrier PtxShflSync.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence AddressBinding FixedViews LaunchContext ThreadStep
  Interleaving Barrier AccessEvents Trace Ordering Progress LaunchCoverage CollectiveRank PhaseAdmission WarpExchange.
From Kcert.Analyses Require Import phases.PhaseRun phases.PhasePlan phases.PhaseCertificate phases.PhaseViews
  warpexchange.WarpFill warpexchange.WarpPending warpexchange.WarpRuns warpsymbolic.SymbolicGeometry warpsymbolic.SymbolicStores.
Import ListNotations.
Open Scope Z_scope.

(** ** Generic facts *)
Lemma sp_aligned : forall n a b,0<n -> a mod n=0 -> b mod n=0 -> a<b+n -> b<a+n -> a=b.
Proof.
  intros n a b Positive A B One Two;pose proof (Z.div_mod a n ltac:(lia)) as SplitA;pose proof (Z.div_mod b n ltac:(lia)) as SplitB.
  rewrite A in SplitA;rewrite B in SplitB;set (x:=a/n) in *;set (y:=b/n) in *.
  assert (x<=y) by (destruct (Z.le_gt_cases x y);[assumption|nia]).
  assert (y<=x) by (destruct (Z.le_gt_cases y x);[assumption|nia]).
  assert (Same:x=y) by lia;rewrite SplitA,SplitB,Same;reflexivity.
Qed.
Lemma sp_apart : forall iw cfg memory a b,allocations_disjoint memory -> event_valid iw cfg memory a -> event_valid iw cfg memory b ->
  event_allocation a<>event_allocation b -> ~byte_conflict a b.
Proof.
  intros iw cfg memory a b Disjoint [x [X [DomainA [BaseA [_ [[LiveA [_ [_ [LowA [HighA _]]]]] _]]]]]] [y [Y [DomainB [BaseB [_ [[LiveB [_ [_ [LowB [HighB _]]]]] _]]]]]]
    Different [Domain [[First Second] _]].
  rewrite DomainA,DomainB in Domain;unfold event_end,event_address in First,Second;rewrite BaseA,BaseB in First,Second.
  destruct (Disjoint _ _ _ _ Different X Y LiveA LiveB Domain);lia.
Qed.
Lemma sp_choice : forall A B (P:nat->A->B->Prop) (default:B) values,(forall index value,nth_error values index=Some value -> exists result,P index value result) ->
  exists choice,forall index value,nth_error values index=Some value -> P index value (choice index).
Proof.
  intros A B P default values;revert P;induction values as [|value values IH];intros P All.
  - exists (fun _=>default);intros [|index] value Found;discriminate.
  - destruct (All 0%nat value eq_refl) as [first First];destruct (IH (fun index=>P (S index)) (fun index other Found=>All (S index) other Found)) as [choice Choice].
    exists (fun index=>match index with O=>first | S earlier=>choice earlier end);intros [|index] other Found;[injection Found as <-;exact First|exact (Choice _ _ Found)].
Qed.
Lemma sp_pool_member : forall select start pool index thread event,nth_error pool index=Some thread -> In event (select (start+index)%nat thread) ->
  In event (pool_events select start pool).
Proof.
  intros select start pool;revert start;induction pool as [|head pool IH];intros start [|index] thread event Found Member;try discriminate;cbn [pool_events];apply in_or_app.
  - injection Found as <-;rewrite Nat.add_0_r in Member;left;exact Member.
  - right;apply (IH (S start) index thread);[exact Found|rewrite Nat.add_succ_r in Member;exact Member].
Qed.
Lemma sp_launch_checked : forall limits context,launch_context_valid limits context -> check_launch_context limits context=Returned tt.
Proof.
  intros limits context [Limits [Shape [Block Thread]]];unfold check_launch_context,check_launch.
  rewrite (proj2 (launch_limits_check_spec _) Limits),(proj2 (launch_validb_spec _ _) Shape);cbn [bind_execution].
  rewrite (proj2 (coordinates_check_spec _ _) Block),(proj2 (coordinates_check_spec _ _) Thread);reflexivity.
Qed.
Lemma sp_run_views : forall P iw cfg context control memory steps next next_memory,
  phase_run iw cfg context control memory steps next next_memory -> phase_control_views P control -> phase_control_views P next.
Proof.
  intros P iw cfg context control memory steps next next_memory Run;induction Run;intros Views;[exact Views|].
  apply IHRun;eapply phase_step_thread_views;eassumption.
Qed.
Lemma sp_fill_views : forall exchanges answer region,phase_fixed_views_region (wf_region exchanges answer region)=phase_fixed_views_region region.
Proof.
  intros exchanges answer region;induction region as [kind ids|instruction next IH];[reflexivity|].
  cbn [wf_region phase_fixed_views_region];rewrite IH;f_equal.
  destruct instruction;try reflexivity;cbn [wf_instruction];match goal with |- context [wf_find _ ?r]=>destruct (wf_find exchanges r) end;reflexivity.
Qed.

Section Pool.
Variable initial:barrier_state.
Local Notation threads:=(collective_threads initial).
Local Notation settings:=(collective_settings initial).
Local Notation limits:=(settings_limits settings).
Local Notation cfg:=(settings_memory settings).
Local Notation snapshot:=(collective_memory initial).
Local Notation context thread:=(PhysicalContext limits (thread_context (collective_thread thread))).
Hypothesis width:launch_index_width limits=Index64.
Hypothesis complete:launch_pool_complete initial.
Variables grid size:Z.
Hypothesis size_range:0<size.
Hypothesis size_warps:size mod 32=0.
Hypothesis shape:settings_shape settings={|launch_grid:={|dim_x:=grid;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=size;dim_y:=1;dim_z:=1|}|}.

Variable exchanges:list wp_exchange.
Hypothesis distinct:NoDup (map wpx_result exchanges).
Hypothesis deltas:forall exchange,In exchange exchanges -> In (wpx_delta exchange) shfl_deltas.
Variables answer word:nat->wp_exchange->Z.
Hypothesis range:forall index exchange,0<=answer index exchange<4294967296.
Hypothesis answers:forall index thread peer partner exchange,In exchange exchanges ->
  nth_error threads index=Some thread -> nth_error threads peer=Some partner -> wx_same_warpb thread partner=true ->
  wx_lane partner=Nat.lxor (wx_lane thread) (wpx_delta exchange) -> answer index exchange=word peer exchange.

Variable native:structured_region.
Variable entry:runtime_environment.
Hypothesis started:forall thread,In thread threads -> collective_wait thread=None /\ collective_generation thread=0%N /\
  thread_state (collective_thread thread)=ThreadRunning ReturnExit [] native entry FinishThread.
Hypothesis views:phase_fixed_views_region native=true.
Hypothesis injective:environment_views descriptor_injective entry.
Hypothesis pending:wf_region_pending exchanges native=exchanges.
Hypothesis disjoint:allocations_disjoint snapshot.

(** The source stores: writes of one width, aligned, into [forbidden]; one value per offset. *)
Variable forbidden:nat.
Variable store:storage_width.
Variable stores:list byte_access_event.
Hypothesis stores_valid:forall e,In e stores -> event_valid Index64 cfg snapshot e.
Hypothesis stores_shape:forall e,In e stores -> event_mode e=WriteAccess /\ event_allocation e=forbidden /\ event_width e=store /\
  event_offset e mod Z.of_nat (storage_bytes store)=0.
Hypothesis stores_functional:forall a b,In a stores -> In b stores -> event_offset a=event_offset b -> event_bytes a=event_bytes b.
Variable final:byte_memory.
Hypothesis source_final:byte_memory_equiv (apply_writes snapshot stores) final.
Variable owns:nat->byte_access_event->Prop.
Hypothesis owns_unique:forall first second a b,owns first a -> owns second b -> In a stores -> In b stores -> event_offset a=event_offset b -> first=second.
Hypothesis owns_cover:forall e,In e stores -> exists index thread,nth_error threads index=Some thread /\ owns index e.

Local Notation body index:=(ThreadRunning ReturnExit [] (wf_region exchanges (answer index) native) entry FinishThread).
Definition sp_thread_run index thread steps :=
  (exists memory,phase_run Index64 cfg (context thread) (body index) snapshot steps ThreadFinished memory) /\
  (forall exchange,In exchange exchanges -> exists first rest control memory env next,steps=first++rest /\
    phase_run Index64 cfg (context thread) (body index) snapshot first control memory /\ wf_at exchanges control=Some (exchange,env,next) /\
    env (wpx_word exchange)=Some (ScalarBinding (Bits (Integer W32) (word index exchange)))) /\
  (forall event,In event (run_events steps) -> (event_mode event=ReadAccess /\ event_allocation event<>forbidden) \/
    exists owner e,In e stores /\ owns index e /\ event=sy_rehome owner e) /\
  (forall e,In e stores -> owns index e -> exists owner,In (sy_rehome owner e) (run_events steps)).
Hypothesis thread_runs:forall index thread,nth_error threads index=Some thread -> exists steps,sp_thread_run index thread steps.

Lemma sp_store_overlap : forall a b,In a stores -> In b stores -> intervals_overlap a b -> event_offset a=event_offset b.
Proof.
  intros a b A B [One Two];destruct (stores_shape _ A) as [_ [PlaceA [WidthA AlignA]]],(stores_shape _ B) as [_ [PlaceB [WidthB AlignB]]].
  destruct (stores_valid _ A) as [x [X [_ [BaseA _]]]],(stores_valid _ B) as [y [Y [_ [BaseB _]]]].
  rewrite PlaceA in X;rewrite PlaceB in Y;rewrite X in Y;injection Y as <-.
  unfold event_end,event_address in One,Two;rewrite BaseA,BaseB,WidthA,WidthB in *.
  apply (sp_aligned (Z.of_nat (storage_bytes store)));[destruct store;cbn;lia|exact AlignA|exact AlignB|lia|lia].
Qed.
Lemma sp_store_cover : forall a b id offset,In a stores -> In b stores -> covers_cell a id offset=true -> covers_cell b id offset=true ->
  event_offset a=event_offset b.
Proof.
  intros a b id offset A B CoverA CoverB;unfold covers_cell in CoverA,CoverB;rewrite !Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in CoverA,CoverB.
  destruct CoverA as [[_ LowA] HighA],CoverB as [[_ LowB] HighB].
  destruct (stores_shape _ A) as [_ [_ [WidthA AlignA]]],(stores_shape _ B) as [_ [_ [WidthB AlignB]]].
  destruct (stores_valid _ A) as [x [_ [_ [_ [_ [_ [_ [_ [LengthA _]]]]]]]]],(stores_valid _ B) as [y [_ [_ [_ [_ [_ [_ [_ [LengthB _]]]]]]]]].
  rewrite LengthA,WidthA in HighA;rewrite LengthB,WidthB in HighB.
  apply (sp_aligned (Z.of_nat (storage_bytes store)));[destruct store;cbn;lia|exact AlignA|exact AlignB|lia|lia].
Qed.

Lemma sp_checked : forall thread,In thread threads -> check_execution_context Index64 (context thread)=Returned tt /\
  check_bound_launch_context limits (settings_shape settings) (thread_context (collective_thread thread))=Returned tt.
Proof.
  intros thread Member;pose proof (sgm_thread initial complete grid size size_range shape _ Member) as Placed.
  assert (Check:check_launch_context limits (thread_context (collective_thread thread))=Returned tt) by (apply sp_launch_checked,(placed_context _ _ _ _ Placed)).
  split;[cbn [check_execution_context];rewrite width;exact Check|].
  unfold check_bound_launch_context;rewrite (placed_launch _ _ _ _ Placed),(proj2 (launch_shape_eqb_spec _ _) eq_refl);exact Check.
Qed.

Section Plan.
Variable steps:nat->list (option byte_access_event).
Hypothesis runs:forall index thread,nth_error threads index=Some thread -> sp_thread_run index thread (steps index).
Local Notation start:=(wf_state exchanges answer initial).
Definition sp_plan := {|plan_phases:=fun _=>0%nat;plan_site:=fun _ _=>0%N;plan_loops:=fun _ _=>[];
  plan_start:=fun index _=>match nth_error threads index with Some _=>body index | None=>ThreadFinished end;
  plan_steps:=fun index _=>steps index;plan_stop:=fun _ _=>ThreadFinished|}.

Lemma sp_filled_thread : forall index thread,nth_error (collective_threads start) index=Some thread -> exists origin,
  nth_error threads index=Some origin /\ thread=wf_thread exchanges (answer index) origin /\
  thread_state (collective_thread thread)=body index /\ thread_context (collective_thread thread)=thread_context (collective_thread origin) /\
  collective_wait thread=None /\ collective_generation thread=0%N.
Proof.
  intros index thread Found;cbn [wf_state with_collective collective_threads] in Found;rewrite wf_threads_nth in Found;cbn [Nat.add] in Found.
  destruct (nth_error threads index) as [origin|] eqn:Origin;[|discriminate];injection Found as <-.
  destruct (started _ (nth_error_In _ _ Origin)) as [Wait [Generation State]].
  exists origin;split;[reflexivity|split;[reflexivity|]];unfold wf_thread;cbn [collective_thread thread_state thread_context collective_wait collective_generation].
  rewrite Wait,State;split;[reflexivity|auto].
Qed.

Lemma sp_event : forall index thread event,nth_error threads index=Some thread -> In event (run_events (steps index)) ->
  event_valid Index64 cfg snapshot event /\ ((event_mode event=ReadAccess /\ event_allocation event<>forbidden) \/
    exists owner e,In e stores /\ owns index e /\ event=sy_rehome owner e).
Proof.
  intros index thread event Found Member;destruct (runs _ _ Found) as [[memory Run] [_ [Events _]]].
  split;[exact (phase_run_events_valid _ _ _ _ _ _ _ _ _ Run Member)|exact (Events _ Member)].
Qed.
Lemma sp_no_conflict : forall first second left right a b,first<>second -> nth_error threads first=Some left -> nth_error threads second=Some right ->
  In a (run_events (steps first)) -> In b (run_events (steps second)) -> ~byte_conflict a b.
Proof.
  intros first second left right a b Different Left Right A B;destruct (sp_event _ _ _ Left A) as [ValidA CaseA],(sp_event _ _ _ Right B) as [ValidB CaseB].
  destruct CaseA as [[ModeA FarA]|[oa [ea [InA [OwnsA ->]]]]],CaseB as [[ModeB FarB]|[ob [eb [InB [OwnsB ->]]]]].
  - intros [_ [_ [Bad|Bad]]];congruence.
  - apply (sp_apart _ _ _ _ _ disjoint ValidA ValidB);cbn [sy_rehome event_allocation];rewrite (proj1 (proj2 (stores_shape _ InB)));exact FarA.
  - apply (sp_apart _ _ _ _ _ disjoint ValidA ValidB);cbn [sy_rehome event_allocation];rewrite (proj1 (proj2 (stores_shape _ InA))).
    intros Same;apply FarB;symmetry;exact Same.
  - intros [_ [Overlap _]];apply Different;apply (owns_unique _ _ _ _ OwnsA OwnsB InA InB);apply sp_store_overlap;[exact InA|exact InB|exact Overlap].
Qed.

Lemma sp_plan_valid : phase_plan_valid (collective_settings start) (collective_threads start) (collective_memory start) sp_plan.
Proof.
  split.
  - intros thread Member;apply In_nth_error in Member as [index Found];destruct (sp_filled_thread _ _ Found) as [origin [Origin [_ [_ [Context _]]]]].
    rewrite Context;exact (proj2 (sp_checked _ (nth_error_In _ _ Origin))).
  - intros index thread Found;destruct (sp_filled_thread _ _ Found) as [origin [Origin [_ [State [_ [Wait Generation]]]]]].
    cbn [plan_start sp_plan];rewrite Origin,State;auto.
  - intros index thread phase Found Bound;cbn [plan_phases sp_plan] in Bound;assert (phase=0%nat) by lia;subst phase.
    destruct (sp_filled_thread _ _ Found) as [origin [Origin [_ [_ [Context _]]]]];destruct (runs _ _ Origin) as [[memory Run] _].
    exists memory;cbn [plan_start plan_steps plan_stop sp_plan frozen];unfold plan_context;rewrite Origin,Context;cbn [wf_state with_collective collective_settings collective_memory].
    rewrite width;exact Run.
  - intros index thread phase _ Bound;cbn [plan_phases sp_plan] in Bound;lia.
  - reflexivity.
  - intros first second left right phase a b Different Left Right _ _ A B;cbn [plan_steps sp_plan] in A,B.
    destruct (sp_filled_thread _ _ Left) as [l [Left' _]],(sp_filled_thread _ _ Right) as [r [Right' _]].
    exact (sp_no_conflict _ _ _ _ _ _ Different Left' Right' A B).
  - intros first second left right phase other a b Left Right Blocks _ _ A B;cbn [plan_steps sp_plan] in A,B.
    destruct (sp_filled_thread _ _ Left) as [l [Left' _]],(sp_filled_thread _ _ Right) as [r [Right' _]].
    refine (sp_no_conflict _ _ _ _ _ _ _ Left' Right' A B);intros Same;subst second;rewrite Left in Right;injection Right as <-;apply Blocks;reflexivity.
  - intros index thread phase prefix rest control memory Found Bound Steps Run;cbn [plan_start sp_plan] in Run.
    destruct (sp_filled_thread _ _ Found) as [origin [Origin _]];rewrite Origin in Run.
    pose proof (sp_run_views descriptor_injective _ _ _ _ _ _ _ _ Run) as Views.
    assert (Control:phase_control_views descriptor_injective control)
      by (apply Views;split;[rewrite sp_fill_views;exact views|split;[exact injective|exact I]]).
    destruct control as [expected types region env continuation|];[|exact I];destruct Control as [_ [Env _]];intros id descriptor Has;exact (Env id _ Has).
Qed.

Lemma sp_sequence : forall event,In event (plan_sequence start sp_plan) <->
  exists index thread,nth_error threads index=Some thread /\ In event (run_events (steps index)).
Proof.
  intros event;unfold plan_sequence;rewrite in_flat_map;split.
  - intros [phase [_ Member]];apply pool_events_member in Member as [index [thread [Found Member]]];cbn [Nat.add] in Member.
    destruct (Nat.leb phase _);[|destruct Member];destruct (sp_filled_thread _ _ Found) as [origin [Origin _]];exists index,origin;auto.
  - intros [index [thread [Found Member]]];exists 0%nat;split;[apply in_seq;unfold plan_bound;lia|].
    apply sp_pool_member with (index:=index) (thread:=wf_thread exchanges (answer index) thread);[|exact Member].
    cbn [wf_state with_collective collective_threads];rewrite wf_threads_nth,Found;reflexivity.
Qed.

Lemma sp_memory : byte_memory_equiv (apply_writes snapshot (plan_sequence start sp_plan)) (apply_writes snapshot stores).
Proof.
  set (events:=plan_sequence start sp_plan).
  assert (Native:forall event id offset,In event events -> writes_cell event id offset=true -> exists e,In e stores /\ writes_cell e id offset=true /\
    event_offset event=event_offset e /\ event_bytes event=event_bytes e).
  { intros event id offset Member Writes;apply sp_sequence in Member as [index [thread [Found Member]]].
    destruct (sp_event _ _ _ Found Member) as [_ [[Read _]|[owner [e [Store [_ ->]]]]]].
    - unfold writes_cell,access_writes in Writes;rewrite Read in Writes;discriminate.
    - exists e;auto. }
  apply cells_byte_memory_equiv.
  - eapply memory_headers_equal_trans';[intros id;symmetry;exact (apply_writes_headers events snapshot id)|exact (apply_writes_headers stores snapshot)].
  - intros id offset;destruct (snapshot id) as [allocation|] eqn:Present.
    + set (value:=match find (fun e=>writes_cell e id offset) stores with
        | Some e=>nth_error (event_bytes e) (Z.to_nat (offset-event_offset e)) | None=>None end).
      assert (Agree:forall e,In e stores -> writes_cell e id offset=true -> nth_error (event_bytes e) (Z.to_nat (offset-event_offset e))=value).
      { intros e Member Writes;unfold value;destruct (find _ stores) as [f|] eqn:Found.
        - apply find_some in Found as [Other Writes'].
          unfold writes_cell in Writes,Writes';apply Bool.andb_true_iff in Writes as [_ Cover],Writes' as [_ Cover'].
          pose proof (sp_store_cover _ _ _ _ Member Other Cover Cover') as Same.
          rewrite Same,(stores_functional _ _ Member Other Same);reflexivity.
        - exfalso;pose proof (find_none _ _ Found e Member) as No;cbn beta in No;congruence. }
      rewrite (sy_written_cell id offset value events snapshot),(sy_written_cell id offset value stores snapshot).
      * replace (existsb (fun event=>writes_cell event id offset) events) with (existsb (fun e=>writes_cell e id offset) stores);[reflexivity|].
        apply Bool.eq_iff_eq_true;rewrite !existsb_exists;split.
        -- intros [e [Member Writes]];destruct (owns_cover _ Member) as [index [thread [Found Owns]]].
           destruct (runs _ _ Found) as [_ [_ [_ Cover]]];destruct (Cover _ Member Owns) as [owner Done].
           exists (sy_rehome owner e);split;[apply sp_sequence;exists index,thread;auto|exact Writes].
        -- intros [event [Member Writes]];destruct (Native _ _ _ Member Writes) as [e [Store [Writes' _]]];exists e;auto.
      * rewrite Present;discriminate.
      * exact Agree.
      * rewrite Present;discriminate.
      * intros event Member Writes;destruct (Native _ _ _ Member Writes) as [e [Store [Writes' [Offset Bytes]]]];rewrite Offset,Bytes;exact (Agree _ Store Writes').
    + assert (Far:forall e,In e stores -> writes_cell e id offset=false).
      { intros e Member;destruct (stores_valid _ Member) as [x [X _]];unfold writes_cell,covers_cell.
        destruct (Nat.eqb_spec (event_allocation e) id) as [Same|_];[rewrite Same,Present in X;discriminate|cbn [andb];apply Bool.andb_false_r]. }
      rewrite (sy_written_cell_other id offset events snapshot),(sy_written_cell_other id offset stores snapshot);[reflexivity|exact Far|].
      intros event Member;destruct (writes_cell event id offset) eqn:Writes;[|reflexivity].
      destruct (Native _ _ _ Member Writes) as [e [Store [Writes' _]]];rewrite (Far _ Store) in Writes';discriminate.
Qed.
End Plan.

Theorem sp_runs : forall device,ptx_shfl_sync_bfly device ->
  (exists schedule state events,wx_run device exchanges schedule initial=Returned (state,events) /\ collective_finished state) /\
  forall schedule state events,wx_run device exchanges schedule initial=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,wx_action device exchanges step state<>Undefined reason) /\
    ((forall step next,wx_action device exchanges step state<>Returned next) -> collective_finished state /\ byte_memory_equiv (collective_memory state) final).
Proof.
  intros device Premise;destruct (sp_choice _ _ (fun index thread steps=>sp_thread_run index thread steps) [] threads thread_runs) as [steps Runs].
  destruct (warp_runs device Premise exchanges) with (answer:=answer) (word:=word) (initial:=initial) (plan:=sp_plan steps) as [Finish All].
  - exact distinct.
  - exact deltas.
  - exact range.
  - exact (sp_plan_valid steps Runs).
  - destruct complete as [[_ [_ Capable]] _];exact Capable.
  - reflexivity.
  - apply Forall_forall;intros thread Member;apply In_nth_error in Member as [index Found];destruct (sp_filled_thread _ _ Found) as [origin [_ [_ [State [_ [Wait _]]]]]].
    unfold barrier_thread_positive;rewrite Wait,State;exact I.
  - intros thread Member;destruct (started _ Member) as [_ [_ State]];rewrite State;cbn [wf_pending wf_top_pending];exact pending.
  - intros leader Member;exact (sgm_warps initial complete grid size size_range size_warps shape leader Member).
  - intros index thread exchange Found Member;destruct (Runs _ _ Found) as [_ [Arrivals _]].
    destruct (Arrivals _ Member) as [first [rest [control [memory [env [next [Split [Run [At Word]]]]]]]]].
    exists first,rest,control,memory,env,next;split;[exact Split|split;[cbn [plan_start sp_plan];rewrite Found,width;exact Run|split;[exact At|exact Word]]].
  - exact answers.
  - split;[exact Finish|intros schedule state events Run;destruct (All _ _ _ Run) as [Order [Defined Stuck]];split;[exact Order|split;[exact Defined|]]].
    intros Maximal;destruct (Stuck Maximal) as [Finished Memory];split;[exact Finished|].
    eapply byte_memory_equiv_trans;[exact Memory|eapply byte_memory_equiv_trans;[exact (sp_memory steps Runs)|exact source_final]].
Qed.
End Pool.
