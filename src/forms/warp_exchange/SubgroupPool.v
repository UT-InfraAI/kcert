(** * Every run of a launched pool of the subgroup warp program
    Each warp adds the words of one output. The exchange answers are the tree
    sums [subgroup_values] of the warp's partial sums, so lane 0 ends with the
    serial sum. [wsp_runs] applies [warp_runs] to the plan of all threads. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Sorting.Permutation Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR NormalizedDeclarations WarpProgram.
From Kcert.Spec.target Require Import Launch Barrier PtxShflSync.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence AddressBinding FixedViews LaunchContext ThreadStep Interleaving Barrier
  AccessEvents Trace Ordering Progress LaunchCoverage CollectiveRank PhaseAdmission I32Subgroup I32SubgroupLaunch WarpExchange.
From Kcert.Analyses Require Import prefix.PurePrefix phases.PhaseRun phases.PhasePlan phases.PhaseCertificate phases.PhaseViews phases.ScalarSteps
  integer.SubgroupSourceExecution integer.SubgroupNativeRecipe integer.NormalizedI32Subgroup integer.I32SubgroupEpilogue integer.I32SubgroupArithmetic
  integer.I32SubgroupExecution integer.I32SubgroupMemory integer.I32SubgroupRefinement warpexchange.CodeTransport warpexchange.WarpFill warpexchange.WarpPending warpexchange.WarpRuns.
From Kcert.Forms Require Import row_scan_stage.StagedViews warp_exchange.SubgroupBody warp_exchange.SubgroupSource warp_exchange.SubgroupSteps
  warp_exchange.SubgroupFold warp_exchange.SubgroupHead warp_exchange.SubgroupTail warp_exchange.SubgroupThread warp_exchange.SubgroupGeometry
  warp_exchange.SubgroupFilled.
Import ListNotations.
Open Scope Z_scope.

(** ** Tree sums *)
Lemma wsp_values_range : forall partials stage lane,0<=subgroup_values partials stage lane<subgroup_i32_modulus.
Proof. intros partials [|stage] lane;apply Z.mod_pos_bound;reflexivity. Qed.
Lemma wsp_word_values : forall partials lane k,0<=partials lane<subgroup_i32_modulus ->
  wsx_word (fun k=>subgroup_values partials k (subgroup_peer k lane)) (partials lane) k=subgroup_values partials k lane.
Proof.
  intros partials lane k Range;induction k as [|k IH];[cbn;symmetry;apply Z.mod_small;exact Range|].
  cbn [wsx_word subgroup_values];rewrite IH;reflexivity.
Qed.

(** ** Conflicts and written cells *)
Lemma wsp_apart : forall iw cfg memory a b,allocations_disjoint memory -> event_valid iw cfg memory a -> event_valid iw cfg memory b ->
  event_allocation a<>event_allocation b -> ~byte_conflict a b.
Proof.
  intros iw cfg memory a b Disjoint [x [X [DomainA [BaseA [_ [[LiveA [_ [_ [LowA [HighA _]]]]] _]]]]]] [y [Y [DomainB [BaseB [_ [[LiveB [_ [_ [LowB [HighB _]]]]] _]]]]]]
    Different [Domain [[First Second] _]].
  rewrite DomainA,DomainB in Domain;unfold event_end,event_address in First,Second;rewrite BaseA,BaseB in First,Second.
  destruct (Disjoint _ _ _ _ Different X Y LiveA LiveB Domain);lia.
Qed.
Lemma wsp_written_cell : forall id offset value events memory,memory id<>None ->
  (forall event,In event events -> writes_cell event id offset=true -> nth_error (event_bytes event) (Z.to_nat (offset-event_offset event))=value) ->
  phase_cell (apply_writes memory events) id offset=if existsb (fun event=>writes_cell event id offset) events then value else phase_cell memory id offset.
Proof.
  intros id offset value;induction events as [|event events IH];intros memory Present Same;[reflexivity|].
  change (apply_writes memory (event::events)) with (apply_writes (write_event memory event) events);cbn [existsb].
  rewrite IH;[|intros Bad;apply Present,write_event_presence with (event:=event);exact Bad|intros other Member;apply Same;right;exact Member].
  rewrite write_event_cell;destruct (writes_cell event id offset) eqn:Writes;[|reflexivity].
  rewrite (Same _ (or_introl eq_refl) Writes);destruct (memory id);[destruct (existsb _ events);reflexivity|contradiction].
Qed.
Lemma wsp_reference_cell : forall payload cells address outputs,(forall output,List.length (payload output)=4%nat) ->
  subgroup_reference_cells payload outputs cells address=
  if (0<=?address) && existsb (Nat.eqb (Z.to_nat (address/4))) outputs then nth_error (payload (Z.to_nat (address/4))) (Z.to_nat (address mod 4)) else cells address.
Proof.
  intros payload cells address outputs Length;induction outputs as [|output outputs IH];cbn [subgroup_reference_cells existsb];[rewrite Bool.andb_false_r;reflexivity|].
  unfold write_bytes at 1;rewrite IH,Length;pose proof (Z.div_mod address 4 ltac:(lia)) as Split;pose proof (Z.mod_pos_bound address 4 ltac:(lia)) as Byte.
  destruct (Z.leb_spec 0 address) as [Low|Low];cbn [andb].
  - destruct (Nat.eqb_spec (Z.to_nat (address/4)) output) as [Same|Other];cbn [orb].
    + assert (Place:address/4=Z.of_nat output) by (pose proof (Z.div_pos address 4 Low ltac:(lia));lia).
      replace (4*Z.of_nat output<=?address) with true by (symmetry;apply Z.leb_le;lia).
      replace (address<?4*Z.of_nat output+Z.of_nat 4) with true by (symmetry;apply Z.ltb_lt;lia);cbn [andb].
      rewrite Same;do 2 f_equal;lia.
    + destruct (Z.leb_spec (4*Z.of_nat output) address);destruct (Z.ltb_spec address (4*Z.of_nat output+Z.of_nat 4));cbn [andb];try reflexivity.
      exfalso;apply Other;assert (address/4=Z.of_nat output) by (symmetry;apply Z.div_unique with (address-4*Z.of_nat output);lia);lia.
  - destruct (Z.leb_spec (4*Z.of_nat output) address);[lia|reflexivity].
Qed.

Lemma wsp_written_cell_other : forall id offset events memory,(forall event,In event events -> writes_cell event id offset=false) ->
  phase_cell (apply_writes memory events) id offset=phase_cell memory id offset.
Proof.
  intros id offset;induction events as [|event events IH];intros memory None_;[reflexivity|].
  change (apply_writes memory (event::events)) with (apply_writes (write_event memory event) events).
  rewrite IH by (intros other Member;apply None_;right;exact Member);rewrite write_event_cell,(None_ _ (or_introl eq_refl));reflexivity.
Qed.

(** ** One choice per thread *)
Lemma wsp_choice : forall A B (P:nat->A->B->Prop) (default:B) values,(forall index value,nth_error values index=Some value -> exists result,P index value result) ->
  exists choice,forall index value,nth_error values index=Some value -> P index value (choice index).
Proof.
  intros A B P default values;revert P;induction values as [|value values IH];intros P All.
  - exists (fun _=>default);intros [|index] value Found;discriminate.
  - destruct (All 0%nat value eq_refl) as [first First];destruct (IH (fun index=>P (S index)) (fun index other Found=>All (S index) other Found)) as [choice Choice].
    exists (fun index=>match index with O=>first | S earlier=>choice earlier end);intros [|index] other Found;[injection Found as <-;exact First|exact (Choice _ _ Found)].
Qed.
Lemma wsp_pool_member : forall select start pool index thread event,nth_error pool index=Some thread -> In event (select (start+index)%nat thread) ->
  In event (pool_events select start pool).
Proof.
  intros select start pool;revert start;induction pool as [|head pool IH];intros start [|index] thread event Found Member;try discriminate;cbn [pool_events];apply in_or_app.
  - injection Found as <-;rewrite Nat.add_0_r in Member;left;exact Member.
  - right;apply (IH (S start) index thread);[exact Found|rewrite Nat.add_succ_r in Member;exact Member].
Qed.

Lemma wsp_launch_checked : forall limits context,launch_context_valid limits context -> check_launch_context limits context=Returned tt.
Proof.
  intros limits context [Limits [Shape [Block Thread]]];unfold check_launch_context,check_launch.
  rewrite (proj2 (launch_limits_check_spec _) Limits),(proj2 (launch_validb_spec _ _) Shape);cbn [bind_execution].
  rewrite (proj2 (coordinates_check_spec _ _) Block),(proj2 (coordinates_check_spec _ _) Thread);reflexivity.
Qed.

Section Pool.
Variable initial:barrier_state.
Local Notation threads:=(collective_threads initial).
Local Notation settings:=(collective_settings initial).
Local Notation limits:=(settings_limits settings).
Local Notation cfg:=(settings_memory settings).
Local Notation snapshot:=(collective_memory initial).
Variable plan:i32_subgroup_plan.
Variable recipe:subgroup_native_recipe.
Variable source_context:thread_execution_context.
Hypothesis source_checked:check_execution_context Index64 source_context=Returned tt.
Variables entry root:runtime_environment.
Variable view:memref_descriptor.
Variable base:nat.
Local Notation syntax:=(subgroup_recipe_source recipe).
Local Notation ids:=(source_epilogue syntax).
Local Notation forbidden:=(view_allocation view).
Local Notation count:=(wso_count plan).
Local Notation columns:=(subgroup_column_count plan).
Local Notation modulus:=(scalar_modulus Index64 Index).
Hypothesis syntax_checked:wsb_syntaxb base recipe=true.
Hypothesis global:forall id allocation,snapshot id=Some allocation -> allocation_domain allocation=GlobalDomain.
Hypothesis flat:view_element view=Store32 /\ view_offset view=0 /\ view_strides view=[1].
Hypothesis closed:forall id,~In id (map fst (wsb_parameters recipe)) -> entry id=None.
Hypothesis readable:ct_views forbidden (wsb_views recipe) entry.
Hypothesis root_run:eval_pure_prefix Index64 source_context (source_root_prefix syntax) entry=Returned root.
Hypothesis root_pure:forallb pure_prefix_instruction (source_root_prefix syntax)=true.
Hypothesis row_pure:forallb pure_prefix_instruction (source_row_prefix syntax)=true.
Hypothesis column_pure:forallb pure_prefix_instruction (source_column_prefix syntax)=true.
Variable groups:Z.
Hypothesis groups_range:0<=groups<modulus.
Hypothesis columns_range:0<columns<modulus.
Hypothesis count_range:Z.of_nat count+32<scalar_half Index64 Index.
Hypothesis initial_range:0<=subgroup_native_initial_bits plan<subgroup_i32_modulus.
Hypothesis root_zero:root (source_zero syntax)=Some (ScalarBinding (Bits Index 0)).
Hypothesis root_groups:root (source_groups syntax)=Some (ScalarBinding (Bits Index groups)).
Hypothesis root_columns:root (source_columns syntax)=Some (ScalarBinding (Bits Index columns)).
Hypothesis root_count:root (source_count syntax)=Some (ScalarBinding (Bits Index (Z.of_nat count))).
Hypothesis root_initial:root (source_initial syntax)=Some (ScalarBinding (Bits (Integer W32) (subgroup_native_initial_bits plan))).
Hypothesis root_output:root (epi_output ids)=Some (FloatingMemrefBinding Binary32 view).
Hypothesis source:forall output,Z.of_nat output<groups*columns -> wso_output plan recipe cfg source_context root snapshot view output.

Hypothesis width:launch_index_width limits=Index64.
Hypothesis complete:launch_pool_complete initial.
Variable grid:Z.
Hypothesis shape:settings_shape settings={|launch_grid:={|dim_x:=grid;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=128;dim_y:=1;dim_z:=1|}|}.
Hypothesis grid_bound:grid<=2147483648.
Hypothesis grid_outputs:groups*columns<=4*grid.
Hypothesis started:forall thread,In thread threads -> collective_wait thread=None /\ collective_generation thread=0%N /\
  thread_state (collective_thread thread)=ThreadRunning ReturnExit [] (wsb_body base syntax) entry FinishThread.
Hypothesis injective:environment_views descriptor_injective entry.
Hypothesis disjoint:allocations_disjoint snapshot.
Variable allocation:byte_allocation.
Hypothesis present:snapshot forbidden=Some allocation.
Hypothesis payload_length:forall output,List.length (wso_payload plan recipe cfg source_context root snapshot output)=4%nat.

Local Notation exchanges:=(wsp_exchanges base).
Definition wsp_output thread := Z.to_nat (wsg_block thread*4+wx_thread_x thread/32).
Definition wsp_partials output := wsx_partial plan recipe cfg source_context root snapshot groups output.
Definition wsp_word index exchange := match nth_error threads index with
  | Some thread=>subgroup_values (wsp_partials (wsp_output thread)) (wsp_stage base exchange) (wx_lane thread) | None=>0 end.
Definition wsp_answer index exchange := match nth_error threads index with
  | Some thread=>subgroup_values (wsp_partials (wsp_output thread)) (wsp_stage base exchange) (subgroup_peer (wsp_stage base exchange) (wx_lane thread)) | None=>0 end.
Definition wsp_answers thread k := subgroup_values (wsp_partials (wsp_output thread)) k (subgroup_peer k (wx_lane thread)).
Definition wsp_writer thread := (Z.of_nat (wsp_output thread)<?groups*columns) && (wx_thread_x thread mod 32=?0).
Local Notation context thread:=(PhysicalContext limits (thread_context (collective_thread thread))).
Local Notation body thread:=(ThreadRunning ReturnExit [] (wsx_body recipe base (wsp_answers thread)) entry FinishThread).

Lemma wsp_partials_range : forall output lane,0<=wsp_partials output lane<subgroup_i32_modulus.
Proof. intros output lane;apply wsx_partial_range. Qed.
Lemma wsp_position : forall thread,In thread threads -> Z.of_nat (wsp_output thread)=wsg_block thread*4+wx_thread_x thread/32 /\ 0<=wx_thread_x thread/32<4.
Proof.
  intros thread Member;pose proof (wsg_thread initial complete grid shape _ Member) as Placed;pose proof (placed_x _ _ _ Placed);pose proof (placed_block _ _ _ Placed).
  assert (Warp:0<=wx_thread_x thread/32<4) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  unfold wsp_output;rewrite Z2Nat.id by lia;auto.
Qed.
Lemma wsp_checked : forall thread,In thread threads -> check_execution_context Index64 (context thread)=Returned tt /\
  check_bound_launch_context limits (settings_shape settings) (thread_context (collective_thread thread))=Returned tt.
Proof.
  intros thread Member;pose proof (wsg_thread initial complete grid shape _ Member) as Placed.
  assert (Check:check_launch_context limits (thread_context (collective_thread thread))=Returned tt) by (apply wsp_launch_checked,(placed_context _ _ _ Placed)).
  split;[cbn [check_execution_context];rewrite width;exact Check|].
  unfold check_bound_launch_context;rewrite (placed_launch _ _ _ Placed),(proj2 (launch_shape_eqb_spec _ _) eq_refl);exact Check.
Qed.

Definition wsp_thread_run thread steps := exists final,
  phase_run Index64 cfg (context thread) (body thread) snapshot steps ThreadFinished final /\
  (forall k,(k<5)%nat -> wsx_arrival plan recipe cfg source_context entry root snapshot base groups limits (thread_context (collective_thread thread))
    (wx_thread_x thread) (wsp_output thread) (wsp_answers thread) steps k) /\
  wsx_events plan recipe cfg source_context root snapshot view groups (wx_thread_x thread) (wsp_output thread) steps.
Lemma wsp_thread : forall thread,In thread threads -> exists steps,wsp_thread_run thread steps.
Proof.
  intros thread Member;pose proof (wsg_thread initial complete grid shape _ Member) as Placed;destruct (wsp_position _ Member) as [Position Warp].
  pose proof (placed_block _ _ _ Placed) as Block.
  destruct (wsx_thread plan recipe cfg source_context source_checked entry root snapshot view base syntax_checked global flat closed readable root_run root_pure row_pure column_pure
    groups (subgroup_native_initial_bits plan) groups_range columns_range ltac:(change modulus with 18446744073709551616;lia) count_range initial_range
    root_zero root_groups root_columns root_count root_initial root_output limits (thread_context (collective_thread thread)) (proj1 (wsp_checked _ Member)) width
    (wsg_block thread) (wx_thread_x thread) (wsp_output thread) eq_refl eq_refl ltac:(lia) (placed_x _ _ _ Placed) Position
    (fun Active=>source _ (proj1 (Z.ltb_lt _ _) Active)) (wsp_answers thread) (fun k=>wsp_values_range _ _ _)) as [steps [final Run]];[|exists steps,final;exact Run].
  intros Writer;apply Bool.andb_true_iff in Writer as [Active Lane];apply Z.eqb_eq in Lane.
  assert (Word:wsx_word (wsp_answers thread) (wsx_partial plan recipe cfg source_context root snapshot groups (wsp_output thread) (Z.to_nat (wx_thread_x thread mod 32))) 5=
    subgroup_values (wsp_partials (wsp_output thread)) 5 (Z.to_nat (wx_thread_x thread mod 32)))
    by exact (wsp_word_values (wsp_partials (wsp_output thread)) (wx_lane thread) 5 (wsp_partials_range _ _)).
  rewrite Word,Lane;change (Z.to_nat 0) with 0%nat;rewrite subgroup_tree_exact.
  unfold wso_total;rewrite <-subgroup_partitioned_value_exact;unfold subgroup_i32_add at 1 2;rewrite Z.add_comm;do 3 f_equal.
  apply map_ext;intros lane;unfold wsp_partials,wsx_partial;rewrite Active;reflexivity.
Qed.

Section Plan.
Variable steps:nat->list (option byte_access_event).
Hypothesis runs:forall index thread,nth_error threads index=Some thread -> wsp_thread_run thread (steps index).
Local Notation start:=(wf_state exchanges wsp_answer initial).
Definition wsp_plan := {|plan_phases:=fun _=>0%nat;plan_site:=fun _ _=>0%N;plan_loops:=fun _ _=>[];
  plan_start:=fun index _=>match nth_error threads index with Some thread=>body thread | None=>ThreadFinished end;
  plan_steps:=fun index _=>steps index;plan_stop:=fun _ _=>ThreadFinished|}.

Lemma wsp_filled_thread : forall index thread,nth_error (collective_threads start) index=Some thread -> exists origin,
  nth_error threads index=Some origin /\ thread=wf_thread exchanges (wsp_answer index) origin /\
  thread_state (collective_thread thread)=body origin /\ thread_context (collective_thread thread)=thread_context (collective_thread origin) /\
  collective_wait thread=None /\ collective_generation thread=0%N.
Proof.
  intros index thread Found;cbn [wf_state with_collective collective_threads] in Found;rewrite wf_threads_nth in Found;cbn [Nat.add] in Found.
  destruct (nth_error threads index) as [origin|] eqn:Origin;[|discriminate];injection Found as <-.
  destruct (started _ (nth_error_In _ _ Origin)) as [Wait [Generation State]].
  exists origin;split;[reflexivity|split;[reflexivity|]];unfold wf_thread;cbn [collective_thread thread_state thread_context collective_wait collective_generation].
  rewrite Wait,State;split;[|auto];cbn [wf_control wf_top];f_equal;apply wsp_filled;[exact syntax_checked|].
  intros k Small;unfold wsp_answer,wsp_answers;rewrite Origin.
  replace (wsp_stage base (wsp_exchange base k)) with k;[reflexivity|unfold wsp_stage,wsp_exchange,wsb_peer;cbn [wpx_result];lia].
Qed.

(** An event of a thread is a read outside the output or the thread's one store. *)
Lemma wsp_event : forall index thread event,nth_error threads index=Some thread -> In event (run_events (steps index)) ->
  event_valid Index64 cfg snapshot event /\ ((event_mode event=ReadAccess /\ event_allocation event<>forbidden) \/
    (wsp_writer thread=true /\ wsx_write plan recipe cfg source_context root snapshot view (wsp_output thread) event)).
Proof.
  intros index thread event Found Member;destruct (runs _ _ Found) as [final [Run [_ [reads [Reads Events]]]]].
  split;[exact (phase_run_events_valid _ _ _ _ _ _ _ _ _ Run Member)|].
  change (if wsp_writer thread then exists written,run_events (steps index)=reads++[written] /\
    wsx_write plan recipe cfg source_context root snapshot view (wsp_output thread) written else run_events (steps index)=reads) in Events.
  destruct (wsp_writer thread);[|rewrite Events in Member;left;exact (Reads _ Member)].
  destruct Events as [written [Events Written]];rewrite Events in Member;apply in_app_or in Member as [Member|[<-|[]]];[left;exact (Reads _ Member)|right;auto].
Qed.
Lemma wsp_no_conflict : forall first second left right a b,first<>second -> nth_error threads first=Some left -> nth_error threads second=Some right ->
  In a (run_events (steps first)) -> In b (run_events (steps second)) -> ~byte_conflict a b.
Proof.
  intros first second left right a b Different Left Right A B;destruct (wsp_event _ _ _ Left A) as [ValidA CaseA],(wsp_event _ _ _ Right B) as [ValidB CaseB].
  destruct CaseA as [[ModeA FarA]|[WriterA [ModeA [PlaceA [OffsetA BytesA]]]]],CaseB as [[ModeB FarB]|[WriterB [ModeB [PlaceB [OffsetB BytesB]]]]].
  - intros [_ [_ [Bad|Bad]]];congruence.
  - apply (wsp_apart _ _ _ _ _ disjoint ValidA ValidB);congruence.
  - apply (wsp_apart _ _ _ _ _ disjoint ValidA ValidB);congruence.
  - intros [_ [[One Two] _]];apply Different;unfold event_end,event_address in One,Two.
    destruct ValidA as [x [X [_ [BaseA [_ [_ [_ [_ [LengthA _]]]]]]]]],ValidB as [y [Y [_ [BaseB [_ [_ [_ [_ [LengthB _]]]]]]]]].
    rewrite PlaceA in X;rewrite PlaceB in Y;rewrite X in Y;injection Y as <-.
    rewrite BytesA,payload_length in LengthA;rewrite BytesB,payload_length in LengthB;rewrite BaseA,BaseB,OffsetA,OffsetB,<-LengthA,<-LengthB in *.
    assert (Same:wsp_output left=wsp_output right) by lia.
    destruct (wsp_position _ (nth_error_In _ _ Left)) as [PositionA WarpA],(wsp_position _ (nth_error_In _ _ Right)) as [PositionB WarpB].
    unfold wsp_writer in WriterA,WriterB;apply Bool.andb_true_iff in WriterA as [_ LaneA],WriterB as [_ LaneB];apply Z.eqb_eq in LaneA,LaneB.
    pose proof (Z.div_mod (wx_thread_x left) 32 ltac:(lia));pose proof (Z.div_mod (wx_thread_x right) 32 ltac:(lia)).
    apply (wsg_unique initial complete grid shape first second left right Left Right);lia.
Qed.

Lemma wsp_plan_valid : phase_plan_valid (collective_settings start) (collective_threads start) (collective_memory start) wsp_plan.
Proof.
  split.
  - intros thread Member;apply In_nth_error in Member as [index Found];destruct (wsp_filled_thread _ _ Found) as [origin [Origin [_ [_ [Context _]]]]].
    rewrite Context;exact (proj2 (wsp_checked _ (nth_error_In _ _ Origin))).
  - intros index thread Found;destruct (wsp_filled_thread _ _ Found) as [origin [Origin [_ [State [_ [Wait Generation]]]]]].
    cbn [plan_start wsp_plan];rewrite Origin,State;auto.
  - intros index thread phase Found Bound;cbn [plan_phases wsp_plan] in Bound;assert (phase=0%nat) by lia;subst phase.
    destruct (wsp_filled_thread _ _ Found) as [origin [Origin [_ [_ [Context _]]]]];destruct (runs _ _ Origin) as [final [Run _]].
    exists final;cbn [plan_start plan_steps plan_stop wsp_plan frozen];unfold plan_context;rewrite Origin,Context;cbn [wf_state with_collective collective_settings collective_memory].
    rewrite width;exact Run.
  - intros index thread phase _ Bound;cbn [plan_phases wsp_plan] in Bound;lia.
  - reflexivity.
  - intros first second left right phase a b Different Left Right _ _ A B;cbn [plan_steps wsp_plan] in A,B.
    destruct (wsp_filled_thread _ _ Left) as [l [Left' _]],(wsp_filled_thread _ _ Right) as [r [Right' _]].
    exact (wsp_no_conflict _ _ _ _ _ _ Different Left' Right' A B).
  - intros first second left right phase other a b Left Right Blocks _ _ A B;cbn [plan_steps wsp_plan] in A,B.
    destruct (wsp_filled_thread _ _ Left) as [l [Left' _]],(wsp_filled_thread _ _ Right) as [r [Right' _]].
    refine (wsp_no_conflict _ _ _ _ _ _ _ Left' Right' A B);intros Same;subst second;rewrite Left in Right;injection Right as <-;apply Blocks;reflexivity.
  - intros index thread phase prefix rest control memory Found Bound Steps Run;cbn [plan_start wsp_plan] in Run.
    destruct (wsp_filled_thread _ _ Found) as [origin [Origin _]];rewrite Origin in Run.
    pose proof (phase_run_views descriptor_injective _ _ _ _ _ _ _ _ Run) as Views.
    assert (Control:phase_control_views descriptor_injective control) by (apply Views;split;[apply wsp_body_views;exact syntax_checked|split;[exact injective|exact I]]).
    destruct control as [expected types region env continuation|];[|exact I];destruct Control as [_ [Env _]];intros id descriptor Has;exact (Env id _ Has).
Qed.

Lemma wsp_sequence : forall event,In event (plan_sequence start wsp_plan) <->
  exists index thread,nth_error threads index=Some thread /\ In event (run_events (steps index)).
Proof.
  intros event;unfold plan_sequence;rewrite in_flat_map;split.
  - intros [phase [_ Member]];apply pool_events_member in Member as [index [thread [Found Member]]];cbn [Nat.add] in Member.
    destruct (Nat.leb phase _);[|destruct Member];destruct (wsp_filled_thread _ _ Found) as [origin [Origin _]];exists index,origin;auto.
  - intros [index [thread [Found Member]]];exists 0%nat;split;[apply in_seq;unfold plan_bound;lia|].
    apply wsp_pool_member with (index:=index) (thread:=wf_thread exchanges (wsp_answer index) thread);[|exact Member].
    cbn [wf_state with_collective collective_threads];rewrite wf_threads_nth,Found;reflexivity.
Qed.

Definition wsp_final := subgroup_output_memory snapshot forbidden allocation
  (subgroup_reference_cells (wso_payload plan recipe cfg source_context root snapshot) (seq 0 (Z.to_nat (groups*columns))) (allocation_cells allocation)).
Lemma wsp_memory : byte_memory_equiv (apply_writes snapshot (plan_sequence start wsp_plan)) wsp_final.
Proof.
  set (events:=plan_sequence start wsp_plan).
  apply cells_byte_memory_equiv.
  - eapply memory_headers_equal_trans';[|].
    + intros id;symmetry;exact (apply_writes_headers events snapshot id).
    + intros id;unfold wsp_final,subgroup_output_memory,replace_allocation;destruct (Nat.eqb_spec id forbidden) as [->|_];[rewrite present|];reflexivity.
  - intros id offset;destruct (Nat.eq_dec id forbidden) as [->|Other].
    + set (payload:=wso_payload plan recipe cfg source_context root snapshot).
      assert (Covered:forall event index thread,nth_error threads index=Some thread -> In event (run_events (steps index)) -> writes_cell event forbidden offset=true ->
        wsx_write plan recipe cfg source_context root snapshot view (wsp_output thread) event /\ wsp_writer thread=true /\ 4*Z.of_nat (wsp_output thread)<=offset<4*Z.of_nat (wsp_output thread)+4).
      { intros event index thread Found Member Writes;unfold writes_cell,covers_cell in Writes;repeat rewrite Bool.andb_true_iff in Writes.
        destruct Writes as [Mode [[_ Low] High]];apply Z.leb_le in Low;apply Z.ltb_lt in High.
        destruct (wsp_event _ _ _ Found Member) as [_ [[Read _]|[Writer Written]]];[unfold access_writes in Mode;rewrite Read in Mode;discriminate|].
        pose proof Written as [_ [_ [Offset Bytes]]];rewrite Offset in Low,High;rewrite Bytes,payload_length in High;split;[exact Written|split;[exact Writer|lia]]. }
      rewrite (wsp_written_cell _ _ (nth_error (payload (Z.to_nat (offset/4))) (Z.to_nat (offset mod 4)))).
      * unfold wsp_final,subgroup_output_memory,phase_cell at 2,replace_allocation;rewrite Nat.eqb_refl;cbn [allocation_cells with_cells].
        rewrite wsp_reference_cell by exact payload_length;unfold phase_cell;rewrite present.
        match goal with |- (if ?p then _ else _)=(if ?q then _ else _)=>assert (Same:p=q);[|rewrite Same;reflexivity] end.
        apply Bool.eq_iff_eq_true;rewrite Bool.andb_true_iff,Z.leb_le,!existsb_exists;split.
        -- intros [event [Member Writes]];apply wsp_sequence in Member as [index [thread [Found Member]]].
           destruct (Covered _ _ _ Found Member Writes) as [_ [Writer Range]];unfold wsp_writer in Writer;apply Bool.andb_true_iff in Writer as [Active _];apply Z.ltb_lt in Active.
           split;[lia|exists (wsp_output thread);split;[apply in_seq;lia|apply Nat.eqb_eq]].
           assert (offset/4=Z.of_nat (wsp_output thread)) by (symmetry;apply Z.div_unique with (offset-4*Z.of_nat (wsp_output thread));lia);lia.
        -- intros [Low [output [Member Same]]];apply Nat.eqb_eq in Same;apply in_seq in Member.
           pose proof (Z.div_mod offset 4 ltac:(lia)) as Split;pose proof (Z.mod_pos_bound offset 4 ltac:(lia)) as Byte;pose proof (Z.div_pos offset 4 Low ltac:(lia)) as Nonnegative.
           pose proof (Z.div_mod (offset/4) 4 ltac:(lia)) as BlockSplit;pose proof (Z.mod_pos_bound (offset/4) 4 ltac:(lia)) as WarpByte.
           pose proof (Z.div_pos (offset/4) 4 Nonnegative ltac:(lia)) as BlockLow.
           destruct (wsg_cover initial complete grid shape (offset/4/4) (32*((offset/4) mod 4)) ltac:(lia) ltac:(lia)) as [thread [InPool [Block Place]]].
           assert (Output:wsp_output thread=output).
           { unfold wsp_output;rewrite Block,Place,(Z.mul_comm 32),Z.div_mul by lia;lia. }
           apply In_nth_error in InPool as [index Found];destruct (runs _ _ Found) as [final [_ [_ [reads [_ Events]]]]].
           change (if wsp_writer thread then exists written,run_events (steps index)=reads++[written] /\
             wsx_write plan recipe cfg source_context root snapshot view (wsp_output thread) written else run_events (steps index)=reads) in Events.
           replace (wsp_writer thread) with true in Events.
           2:{ symmetry;unfold wsp_writer;apply Bool.andb_true_iff;split;[apply Z.ltb_lt;rewrite Output;lia|apply Z.eqb_eq;rewrite Place,Z.mul_comm,Z.mod_mul by lia;reflexivity]. }
           destruct Events as [event [Events [Mode [Where [Offset Bytes]]]]];exists event;split.
           ++ apply wsp_sequence;exists index,thread;split;[exact Found|rewrite Events;apply in_or_app;right;left;reflexivity].
           ++ unfold writes_cell,covers_cell,access_writes;rewrite Mode,Where,Nat.eqb_refl,Offset,Bytes,payload_length,Output;cbn [andb].
              apply Bool.andb_true_iff;split;[apply Z.leb_le;lia|apply Z.ltb_lt;lia].
      * rewrite present;discriminate.
      * intros event Member Writes;apply wsp_sequence in Member as [index [thread [Found Member]]];destruct (Covered _ _ _ Found Member Writes) as [[_ [_ [Offset Bytes]]] [_ Range]].
        rewrite Offset,Bytes;assert (Place:offset/4=Z.of_nat (wsp_output thread)) by (symmetry;apply Z.div_unique with (offset-4*Z.of_nat (wsp_output thread));lia).
        pose proof (Z.div_mod offset 4 ltac:(lia)) as Split;unfold payload;rewrite Place,Nat2Z.id;f_equal;lia.
    + rewrite (wsp_written_cell_other id offset).
      * unfold wsp_final,subgroup_output_memory,phase_cell,replace_allocation;destruct (Nat.eqb_spec id forbidden);[contradiction|reflexivity].
      * intros event Member;apply wsp_sequence in Member as [index [thread [Found Member]]].
        destruct (wsp_event _ _ _ Found Member) as [_ [[Read _]|[_ [_ [Where _]]]]];unfold writes_cell,covers_cell,access_writes;[rewrite Read;reflexivity|].
        rewrite Where;destruct (Nat.eqb_spec forbidden id);[congruence|apply Bool.andb_false_r].
Qed.
End Plan.

Theorem wsp_runs : forall device,ptx_shfl_sync_bfly device ->
  (exists schedule state events,wx_run device exchanges schedule initial=Returned (state,events) /\ collective_finished state) /\
  forall schedule state events,wx_run device exchanges schedule initial=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,wx_action device exchanges step state<>Undefined reason) /\
    ((forall step next,wx_action device exchanges step state<>Returned next) -> collective_finished state /\ byte_memory_equiv (collective_memory state) wsp_final).
Proof.
  intros device Premise;destruct (wsp_choice _ _ (fun _ thread steps=>wsp_thread_run thread steps) [] threads
    (fun index thread Found=>wsp_thread thread (nth_error_In _ _ Found))) as [steps Runs].
  destruct (warp_runs device Premise exchanges) with (answer:=wsp_answer) (word:=wsp_word) (initial:=initial) (plan:=wsp_plan steps) as [Finish All].
  - unfold wsp_exchanges;rewrite map_map;cbn;unfold wsb_peer;repeat constructor;cbn;lia.
  - intros exchange Member;destruct (wsp_member _ _ Member) as [k [Small [-> _]]];do 5 (destruct k as [|k];[cbn;tauto|]);lia.
  - intros index exchange;unfold wsp_answer;destruct (nth_error threads index);[apply wsp_values_range|lia].
  - exact (wsp_plan_valid steps Runs).
  - destruct complete as [[_ [_ Capable]] _];exact Capable.
  - reflexivity.
  - apply Forall_forall;intros thread Member;apply In_nth_error in Member as [index Found];destruct (wsp_filled_thread _ _ Found) as [origin [_ [_ [State [_ [Wait _]]]]]].
    unfold barrier_thread_positive;rewrite Wait,State;exact I.
  - intros thread Member;destruct (started _ Member) as [_ [_ State]];rewrite State;cbn [wf_pending wf_top_pending];apply wsp_body_pending;exact syntax_checked.
  - intros leader Member;exact (wsg_warps initial complete grid shape leader Member).
  - intros index thread exchange Found Member;destruct (wsp_member _ _ Member) as [k [Small [-> Stage]]];destruct (Runs _ _ Found) as [final [_ [Arrivals _]]].
    destruct (Arrivals k Small) as [first [rest [env [next [Split [Run Word]]]]]].
    exists first,rest,(ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction (wsb_peer base k) (wf_constant (wsp_answers thread k)) []) next) env FinishThread),snapshot,env,next.
    split;[exact Split|split;[cbn [plan_start wsp_plan];rewrite Found,width;exact Run|split]].
    + cbn [wf_at];rewrite (wsp_find_peer _ _ Small);reflexivity.
    + cbn [wpx_word wsp_exchange];rewrite Word;do 3 f_equal;unfold wsp_word;rewrite Found,Stage.
      exact (wsp_word_values (wsp_partials (wsp_output thread)) (wx_lane thread) k (wsp_partials_range _ _)).
  - intros index thread peer partner exchange Member Found Peer Same Lane;destruct (wsp_member _ _ Member) as [k [Small [-> Stage]]].
    unfold wsp_answer,wsp_word;rewrite Found,Peer,Stage;apply (wsg_same_warp initial complete grid shape) in Same as [Block Warp];
      [|exact (nth_error_In _ _ Found)|exact (nth_error_In _ _ Peer)].
    unfold wsp_output;rewrite Block,Warp,Lane;reflexivity.
  - split;[exact Finish|intros schedule state events Run;destruct (All _ _ _ Run) as [Order [Defined Stuck]];split;[exact Order|split;[exact Defined|]]].
    intros Maximal;destruct (Stuck Maximal) as [Finished Memory];split;[exact Finished|eapply byte_memory_equiv_trans;[exact Memory|exact (wsp_memory steps Runs)]].
Qed.
End Pool.
