(** * Filling the exchanges of a warp program with known words
    [wf_state answer] replaces every exchange placeholder at the top level of a
    thread by a constant. A thread that is not at an exchange steps exactly as
    its filled copy, so the filled state runs on the general machine. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR RuntimeTypes RuntimeBinding Structured
  RuntimeStructured WarpProgram.
From Kcert.Spec.target Require Import Launch Barrier PtxShflSync.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace WarpExchange.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.

Definition wf_map {A B} (f:A->B) (o:execution_outcome A) : execution_outcome B := bind_execution o (fun value=>Returned (f value)).

Section Fill.
Variable exchanges:list wp_exchange.
Definition wf_find result := find (fun exchange=>Nat.eqb (wpx_result exchange) result) exchanges.
Definition wf_constant word := {|scalar_instruction:=Constant word;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}.

Section Thread.
Variable answer:wp_exchange->Z.
Definition wf_instruction instruction := match instruction with
  | ScalarInstruction result _ _=>match wf_find result with
    | Some exchange=>ScalarInstruction result (wf_constant (answer exchange)) [] | None=>instruction end
  | _=>instruction end.
Fixpoint wf_region region := match region with
  | RegionDo instruction next=>RegionDo (wf_instruction instruction) (wf_region next) | RegionEnd kind ids=>RegionEnd kind ids end.
Definition wf_top expected (types:list runtime_type) region := match expected,types with
  | ReturnExit,[]=>wf_region region | _,_=>region end.
Definition wf_resume parent := {|resume_exit:=resume_exit parent;resume_types:=resume_types parent;resume_results:=resume_results parent;
  resume_region:=wf_top (resume_exit parent) (resume_types parent) (resume_region parent);resume_environment:=resume_environment parent|}.
Definition wf_loop loop := {|loop_parent:=wf_resume (loop_parent loop);loop_induction:=loop_induction loop;loop_arguments:=loop_arguments loop;
  loop_types:=loop_types loop;loop_region:=loop_region loop;loop_next_index:=loop_next_index loop;loop_upper:=loop_upper loop;loop_step:=loop_step loop|}.
Fixpoint wf_continuation k := match k with
  | FinishThread=>FinishThread
  | ResumeBranch parent rest=>match rest with FinishThread=>ResumeBranch (wf_resume parent) rest | _=>ResumeBranch parent (wf_continuation rest) end
  | ResumeLoop loop rest=>match rest with FinishThread=>ResumeLoop (wf_loop loop) rest | _=>ResumeLoop loop (wf_continuation rest) end end.
Definition wf_control control := match control with
  | ThreadRunning expected types region env k=>match k with
    | FinishThread=>ThreadRunning expected types (wf_top expected types region) env k
    | _=>ThreadRunning expected types region env (wf_continuation k) end
  | ThreadFinished=>ThreadFinished end.

(** The exchange a control is at. [wx_at] is this for a thread that does not wait. *)
Definition wf_at control := match control with
  | ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction result _ _) next) env FinishThread=>
    option_map (fun exchange=>(exchange,env,next)) (wf_find result)
  | _=>None end.

Definition wf_parent_of k parent := match k with FinishThread=>wf_resume parent | _=>parent end.
Lemma wf_continuation_branch : forall parent k,
  wf_continuation (ResumeBranch parent k)=ResumeBranch (wf_parent_of k parent) (wf_continuation k).
Proof. intros parent [|p r|l r];reflexivity. Qed.
Lemma wf_continuation_loop : forall loop k,
  wf_continuation (ResumeLoop loop k)=ResumeLoop (match k with FinishThread=>wf_loop loop | _=>loop end) (wf_continuation k).
Proof. intros loop [|p r|l r];reflexivity. Qed.

Lemma wf_resume_parent : forall parent k values,
  resume_parent (wf_parent_of k parent) (wf_continuation k) values=wf_map wf_control (resume_parent parent k values).
Proof.
  intros parent k values;unfold resume_parent,wf_map.
  destruct k as [|p r|l r];cbn [wf_parent_of wf_resume resume_environment resume_results resume_exit resume_types resume_region];
    destruct (bind_runtime_values _ _ _);reflexivity.
Qed.
Lemma wf_enter_loop : forall iw parent induction arguments types body iv upper step values k,
  enter_loop iw (wf_parent_of k parent) induction arguments types body iv upper step values (wf_continuation k)=
  wf_map wf_control (enter_loop iw parent induction arguments types body iv upper step values k).
Proof.
  intros;unfold enter_loop;destruct (runtime_arguments_check iw types values);[|reflexivity].
  destruct (Z.ltb iv upper);[|apply wf_resume_parent].
  destruct (signed_index_rangeb iw (iv+step));[|reflexivity].
  replace (resume_environment (wf_parent_of k parent)) with (resume_environment parent) by (destruct k;reflexivity).
  destruct (bind_runtime_values _ _ _);try reflexivity.
  destruct k;reflexivity.
Qed.
Lemma wf_resume_continuation : forall iw k values,
  resume_continuation iw (wf_continuation k) values=wf_map wf_control (resume_continuation iw k values).
Proof.
  intros iw [|parent k|loop k] values.
  - destruct values;reflexivity.
  - rewrite wf_continuation_branch;apply wf_resume_parent.
  - rewrite wf_continuation_loop;cbn [resume_continuation].
    rewrite <-wf_enter_loop;destruct k;reflexivity.
Qed.

Lemma wf_control_running : forall expected types region env k,
  wf_control (ThreadRunning expected types region env k)=
  ThreadRunning expected types (match k with FinishThread=>wf_top expected types region | _=>region end) env (wf_continuation k).
Proof. intros expected types region env [|p r|l r];reflexivity. Qed.

(** The head instruction of a control that is not at an exchange is unchanged. *)
Lemma wf_top_head : forall expected types instruction next env k,
  wf_at (ThreadRunning expected types (RegionDo instruction next) env k)=None ->
  match k with FinishThread=>wf_top expected types (RegionDo instruction next) | _=>RegionDo instruction next end=
  RegionDo instruction (match k with FinishThread=>wf_top expected types next | _=>next end).
Proof.
  intros expected types instruction next env k At;destruct k;[|reflexivity|reflexivity].
  destruct expected,types;try reflexivity;cbn [wf_top wf_region];f_equal.
  destruct instruction;try reflexivity;cbn [wf_at] in At;cbn [wf_instruction].
  destruct (wf_find result);[discriminate|reflexivity].
Qed.
Lemma wf_top_end : forall expected types kind ids, wf_top expected types (RegionEnd kind ids)=RegionEnd kind ids.
Proof. intros [] [];reflexivity. Qed.

Definition wf_pair {B} (pair:thread_control*B) := (wf_control (fst pair),snd pair).
Theorem wf_step : forall iw cfg context control memory, wf_at control=None ->
  step_thread iw cfg context (wf_control control) memory=wf_map wf_pair (step_thread iw cfg context control memory).
Proof.
  intros iw cfg context [expected types region env k|] memory At;[|unfold step_thread;destruct (check_execution_context _ _);reflexivity].
  rewrite wf_control_running;unfold step_thread;destruct (check_execution_context iw context) as [[]|r| |r|r];try reflexivity;cbn [bind_execution].
  destruct region as [kind ids|instruction next].
  - replace (match k with FinishThread=>wf_top expected types (RegionEnd kind ids) | _=>RegionEnd kind ids end) with (RegionEnd kind ids)
      by (destruct k;rewrite ?wf_top_end;reflexivity).
    destruct (exit_eqb kind expected);[|reflexivity].
    destruct (lookup_bindings env ids) as [values|r| |r|r];try reflexivity;cbn [bind_execution].
    destruct (runtime_arguments_check iw types values);[|reflexivity].
    rewrite wf_resume_continuation;destruct (resume_continuation iw k values);reflexivity.
  - rewrite (wf_top_head _ _ _ _ _ _ At).
    assert (Parent:forall results, {|resume_exit:=expected;resume_types:=types;resume_results:=results;
        resume_region:=match k with FinishThread=>wf_top expected types next | _=>next end;resume_environment:=env|}=
      wf_parent_of k {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|})
      by (intros;destruct k;reflexivity).
    assert (Next:forall local m, Returned (ThreadRunning expected types (match k with FinishThread=>wf_top expected types next | _=>next end)
        local (wf_continuation k),m:byte_memory)=Returned (wf_pair (ThreadRunning expected types next local k,m)))
      by (intros;unfold wf_pair;cbn [fst snd];rewrite wf_control_running;reflexivity).
    destruct instruction;
      try (match goal with |- context [eval_instruction_in_context ?a ?b ?c ?d ?e ?f ?g ?h]=>
        destruct (eval_instruction_in_context a b c d e f g h) as [[local m]|r| |r|r] end;
        try reflexivity;cbn [bind_execution wf_map];apply Next).
    + rewrite Parent;destruct (lookup_scalar env condition) as [value|r| |r|r];try reflexivity;cbn [bind_execution].
      unfold begin_branch;destruct (scalar_arguments_check _ _ _);[|reflexivity].
      destruct value;[|reflexivity];cbn [bind_execution wf_map];unfold wf_pair;cbn [fst snd].
      rewrite wf_control_running,wf_continuation_branch;reflexivity.
    + rewrite Parent.
      destruct (lookup_scalar env lower) as [lo|r| |r|r];try reflexivity;cbn [bind_execution].
      destruct (lookup_scalar env upper) as [hi|r| |r|r];try reflexivity;cbn [bind_execution].
      destruct (lookup_scalar env step) as [delta|r| |r|r];try reflexivity;cbn [bind_execution].
      destruct (lookup_bindings env initial) as [values|r| |r|r];try reflexivity;cbn [bind_execution].
      unfold begin_loop.
      replace (resume_results (wf_parent_of k {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|}))
        with results by (destruct k;reflexivity);cbn [resume_results].
      destruct (_&&_);[|reflexivity];destruct (_&&_);[|reflexivity].
      destruct lo;[|reflexivity];destruct hi;[|reflexivity];destruct delta;[|reflexivity].
      cbv zeta;destruct (Z.ltb _ _);[|reflexivity].
      rewrite wf_enter_loop;destruct (enter_loop _ _ _ _ _ _ _ _ _ _ _);reflexivity.
Qed.

Theorem wf_access : forall iw cfg context control memory,
  thread_access iw cfg context (wf_control control) memory=thread_access iw cfg context control memory.
Proof.
  intros iw cfg context [expected types region env k|] memory;[|reflexivity].
  rewrite wf_control_running;destruct k;[|reflexivity|reflexivity].
  destruct expected,types;try reflexivity;destruct region as [|instruction next];[reflexivity|].
  cbn [wf_top wf_region];destruct instruction;try reflexivity;cbn [wf_instruction];destruct (wf_find result);reflexivity.
Qed.
End Thread.

Definition wf_thread answer thread := {|
  collective_thread:={|thread_context:=thread_context (collective_thread thread);
    thread_state:=wf_control answer (thread_state (collective_thread thread))|};
  collective_generation:=collective_generation thread;
  collective_wait:=option_map (fun wait=>{|wait_occurrence:=wait_occurrence wait;wait_resume:=wf_control answer (wait_resume wait)|})
    (collective_wait thread)|}.
Lemma wx_at_fill : forall thread, wx_at exchanges thread=match collective_wait thread with
  | None=>wf_at (thread_state (collective_thread thread)) | Some _=>None end.
Proof. intros thread;unfold wx_at,wf_at,wf_find;destruct (collective_wait thread);reflexivity. Qed.

Lemma wf_loop_indices : forall answer k, active_loop_indices (wf_continuation answer k)=active_loop_indices k.
Proof.
  intros answer k;induction k as [|parent k IH|loop k IH];[reflexivity| |].
  - rewrite wf_continuation_branch;exact IH.
  - rewrite wf_continuation_loop;cbn [active_loop_indices];rewrite IH;destruct k;reflexivity.
Qed.

Theorem wf_step_thread : forall answer settings capabilities thread memory, wx_at exchanges thread=None ->
  step_collective_thread settings capabilities (wf_thread answer thread) memory=
  wf_map (fun pair=>(wf_thread answer (fst pair),snd pair)) (step_collective_thread settings capabilities thread memory).
Proof.
  intros answer settings capabilities [[context control] generation wait] memory At;rewrite wx_at_fill in At;cbn in At.
  unfold step_collective_thread;cbn [wf_thread collective_thread thread_context collective_wait thread_state collective_generation].
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r];try reflexivity;cbn [bind_execution].
  destruct wait;[reflexivity|cbn [option_map]].
  destruct control as [expected types region env k|];[|cbn [wf_control];unfold step_thread;destruct (check_execution_context _ _);reflexivity].
  pose proof (wf_step answer (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) _ memory At) as Step.
  pose proof (wf_control_running answer expected types region env k) as Running.
  destruct region as [kind ids|instruction next].
  - replace (match k with FinishThread=>wf_top answer expected types (RegionEnd kind ids) | _=>RegionEnd kind ids end) with (RegionEnd kind ids)
      in Running by (destruct k;rewrite ?wf_top_end;reflexivity).
    rewrite Running in *;rewrite Step;clear Step;destruct (step_thread _ _ _ _ _) as [[c m]|r| |r|r];reflexivity.
  - rewrite (wf_top_head answer _ _ _ _ _ _ At) in Running;rewrite Running in *.
    destruct instruction;try (rewrite Step;clear Step;destruct (step_thread _ _ _ _ _) as [[c m]|r| |r|r];reflexivity).
    destruct (_&&_);[|reflexivity];destruct operands;[|reflexivity].
    unfold wf_map,wf_thread;cbn [bind_execution fst snd collective_thread collective_wait collective_generation option_map wait_occurrence wait_resume
      thread_context thread_state].
    rewrite Running,wf_control_running,wf_loop_indices;reflexivity.
Qed.

(** ** States *)
Section State.
Variable answer:nat->wp_exchange->Z.
Fixpoint wf_threads start threads := match threads with
  | []=>[] | thread::rest=>wf_thread (answer start) thread::wf_threads (S start) rest end.
Definition wf_state s := with_collective s (wf_threads 0 (collective_threads s)) (collective_memory s) (collective_publications s).
Lemma wf_threads_nth : forall threads start index,
  nth_error (wf_threads start threads) index=option_map (wf_thread (answer (start+index))) (nth_error threads index).
Proof.
  induction threads as [|thread threads IH];intros start [|index];try reflexivity;cbn [wf_threads nth_error].
  - rewrite Nat.add_0_r;reflexivity.
  - rewrite IH;replace (S start+index) with (start+S index) by lia;reflexivity.
Qed.
Lemma wf_threads_length : forall threads start, List.length (wf_threads start threads)=List.length threads.
Proof. induction threads;intros;cbn;[reflexivity|f_equal;auto]. Qed.
Lemma wf_threads_replace : forall threads start index thread, index<List.length threads ->
  replace_collective index (wf_thread (answer (start+index)) thread) (wf_threads start threads)=
  wf_threads start (replace_collective index thread threads).
Proof.
  induction threads as [|first threads IH];intros start [|index] thread Bound;cbn in Bound |- *;try lia.
  - rewrite Nat.add_0_r;reflexivity.
  - f_equal;replace (start+S index) with (S start+index) by lia;apply IH;lia.
Qed.
Lemma wf_threads_app : forall first second start,
  wf_threads start (first++second)=wf_threads start first++wf_threads (start+List.length first) second.
Proof.
  induction first as [|thread first IH];intros second start;cbn [app wf_threads List.length].
  - rewrite Nat.add_0_r;reflexivity.
  - rewrite IH;replace (S start+List.length first) with (start+S (List.length first)) by lia;reflexivity.
Qed.

Theorem wf_advance : forall index s thread, nth_error (collective_threads s) index=Some thread -> wx_at exchanges thread=None ->
  traced_action (AdvanceThread index) (wf_state s)=
  wf_map (fun pair=>(wf_state (fst pair),snd pair)) (traced_action (AdvanceThread index) s).
Proof.
  intros index s thread Found At;unfold traced_action,collective_action,advance_collective,action_events.
  cbn [wf_state with_collective collective_threads collective_settings collective_capabilities collective_memory].
  rewrite wf_threads_nth,Found;cbn [option_map Nat.add].
  rewrite (wf_step_thread _ _ _ _ _ At);destruct (step_collective_thread _ _ _ _) as [[next m]|r| |r|r];try reflexivity.
  cbn [wf_map bind_execution fst snd wf_thread collective_thread thread_context thread_state];rewrite wf_access.
  destruct (thread_access _ _ _ _ _) as [event|r| |r|r];try reflexivity;cbn [bind_execution fst snd].
  unfold wf_state,with_collective;cbn;do 3 f_equal.
  apply (wf_threads_replace (collective_threads s) 0 index next);apply nth_error_Some;rewrite Found;discriminate.
Qed.
End State.
End Fill.
