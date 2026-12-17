(** * The general concurrent machine with one more action (#1701)

    The state, the thread steps and the [gpu.barrier] release are those of
    spec/machine/Barrier.v. A thread whose next instruction is the placeholder
    of an exchange cannot advance. [WarpExchangeAction] lets one warp (or an
    entire 1D block of [2^k] threads, [1 <= k <= 4], in partial mode) pass the
    exchange when all active lanes are at the same dynamic instance
    [(result, active_loop_indices k)]: each lane binds the word the device
    returns for the call (either [Bits (Integer W32)] for [WpxI32] or bit-exact
    [FloatBits Binary32] for [WpxF32]). An exchange changes no memory and
    publishes no event, so it orders no memory accesses. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue ExecutionOutcome StructuredIR
  RuntimeBinding RuntimeStructured WarpProgram NestedWarpProgram.
From Kcert.Spec.target Require Import Launch PtxShflSync PtxReduxSync.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace.
Import ListNotations.
Open Scope string_scope.

Section Exchange.
Variable device:shfl_device.
Variable exchanges:list wp_exchange.

(** The exchange a thread is at. [FinishThread]: the instruction is at the top level of the body. *)
Definition wx_at (t:barrier_thread) : option (wp_exchange*runtime_environment*structured_region) :=
  match collective_wait t,thread_state (collective_thread t) with
  | None,ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction result _ _) next) env FinishThread=>
    option_map (fun exchange=>(exchange,env,next)) (find (fun exchange=>Nat.eqb (wpx_result exchange) result) exchanges)
  | _,_=>None end.
Definition wx_thread_x (t:barrier_thread) := dim_x (context_thread_coordinates (thread_context (collective_thread t))).
(** [wx_lane] and [wx_same_warpb] read only the x coordinate, so an exchange refuses any other thread. *)
Definition wx_linearb (t:barrier_thread) := let tid:=context_thread_coordinates (thread_context (collective_thread t)) in
  Z.eqb (dim_y tid) 0 && Z.eqb (dim_z tid) 0.
Definition wx_lane t := Z.to_nat (wx_thread_x t mod 32).
Definition wx_same_warpb a b := N.eqb (block_of_thread a) (block_of_thread b) && Z.eqb (wx_thread_x a/32) (wx_thread_x b/32).
Definition wx_word (t:barrier_thread) : option Z := match wx_at t with
  | Some (exchange,env,_)=>match env (wpx_word exchange) with
    | Some (ScalarBinding (Bits (Integer W32) word))=>Some word | _=>None end
  | None=>None end.
Definition wx_ready exchange t := match wx_at t with
  | Some (other,_,_)=>Nat.eqb (wpx_result other) (wpx_result exchange) | None=>false end.
Definition wx_words members lane : Z := match find (fun t=>Nat.eqb (wx_lane t) lane) members with
  | Some t=>match wx_word t with Some word=>word | None=>0%Z end | None=>0%Z end.

Definition wx_receive exchange words (t:barrier_thread) : execution_outcome barrier_thread := match wx_at t with
  | Some (_,env,next)=>match device (shfl_full_call (wpx_delta exchange) words) (wx_lane t) with
    | Some word=>bind_execution (bind_fresh env (wpx_result exchange) (ScalarBinding (Bits (Integer W32) word))) (fun local=>
        Returned {|collective_thread:={|thread_context:=thread_context (collective_thread t);
            thread_state:=ThreadRunning ReturnExit [] next local FinishThread|};
          collective_generation:=collective_generation t;collective_wait:=None|})
    | None=>Undefined "shuffle result" end
  | None=>Unsupported "thread not at an exchange" end.
Fixpoint wx_receive_warp exchange words leader (threads:list barrier_thread) : execution_outcome (list barrier_thread) :=
  match threads with
  | []=>Returned []
  | t::rest=>bind_execution (if wx_same_warpb leader t then wx_receive exchange words t else Returned t) (fun next=>
      bind_execution (wx_receive_warp exchange words leader rest) (fun others=>Returned (next::others))) end.

Definition wx_exchange_warp index (s:barrier_state) : execution_outcome barrier_state :=
  match nth_error (collective_threads s) index with
  | None=>Unsupported "exchange participant out of range"
  | Some leader=>match wx_at leader with
    | None=>Unsupported "exchange participant not at an exchange"
    | Some (exchange,_,_)=>
      let members:=filter (wx_same_warpb leader) (collective_threads s) in
      if negb (forallb wx_linearb members) then Unsupported "exchange in a multidimensional block" else
      if forallb (fun lane=>existsb (fun t=>Nat.eqb (wx_lane t) lane) members) (seq 0 32) && Nat.eqb (List.length members) 32 then
        if forallb (wx_ready exchange) members then
          if forallb (fun t=>match wx_word t with Some _=>true | None=>false end) members then
            bind_execution (wx_receive_warp exchange (wx_words members) leader (collective_threads s)) (fun threads=>
              Returned (with_collective s threads (collective_memory s) (collective_publications s)))
          else Undefined "exchanged word is poison or not i32"
        else Blocked "warp not at the exchange"
      else Unsupported "incomplete warp" end end.

Inductive warp_action := GeneralAction (action:barrier_action) | WarpExchangeAction (index:nat).
Definition wx_action action (s:barrier_state) : execution_outcome (barrier_state*list machine_event) := match action with
  | GeneralAction (AdvanceThread index)=>
    match option_map wx_at (nth_error (collective_threads s) index) with
    | Some (Some _)=>Blocked "thread waiting at an exchange"
    | _=>traced_action (AdvanceThread index) s end
  | GeneralAction release=>traced_action release s
  | WarpExchangeAction index=>bind_execution (wx_exchange_warp index s) (fun next=>Returned (next,[])) end.
Fixpoint wx_run schedule s : execution_outcome (barrier_state*list machine_event) := match schedule with
  | []=>Returned (s,[])
  | action::rest=>bind_execution (wx_action action s) (fun '(next,events)=>
      bind_execution (wx_run rest next) (fun '(final,later)=>Returned (final,(events++later)%list))) end.
End Exchange.

(** ** Generalized nested, [f32], and partial-mask warp exchanges (#1701 G1/G2) *)
Record wx_spec := {
  wxs_result : nat;
  wxs_word_id : nat;
  wxs_delta : nat;
  wxs_kind : wpx_kind;
  wxs_scope : wpx_scope;
}.

Definition wx_of_wp (e : wp_exchange) : wx_spec :=
  {| wxs_result := wpx_result e;
     wxs_word_id := wpx_word e;
     wxs_delta := wpx_delta e;
     wxs_kind := WpxI32;
     wxs_scope := WpxFull |}.

Definition wx_of_nwp (e : nwp_exchange) : wx_spec :=
  {| wxs_result := nwpx_result e;
     wxs_word_id := nwpx_word e;
     wxs_delta := nwpx_delta e;
     wxs_kind := nwpx_kind e;
     wxs_scope := nwpx_scope e |}.

Definition wx_same_blockb (a b : barrier_thread) : bool :=
  N.eqb (block_of_thread a) (block_of_thread b).

Section NestedExchange.
Variable device : shfl_device.
Variable specs : list wx_spec.

(** Match an exchange placeholder at any nesting depth [(expected, exit_types, k)]
    for both [WpxI32] ([ScalarInstruction]) and [WpxF32] ([FloatingInstruction]). *)
Definition wxs_at (t : barrier_thread)
    : option (wx_spec * region_exit * list runtime_type * runtime_environment * structured_region * thread_continuation) :=
  match collective_wait t, thread_state (collective_thread t) with
  | None, ThreadRunning expected exit_types (RegionDo (ScalarInstruction result _ _) next) env k =>
      match find (fun ex => Nat.eqb (wxs_result ex) result) specs with
      | Some ex => match wxs_kind ex with WpxI32 => Some (ex, expected, exit_types, env, next, k) | WpxF32 => None end
      | None => None
      end
  | None, ThreadRunning expected exit_types (RegionDo (FloatingInstruction result _ _) next) env k =>
      match find (fun ex => Nat.eqb (wxs_result ex) result) specs with
      | Some ex => match wxs_kind ex with WpxF32 => Some (ex, expected, exit_types, env, next, k) | WpxI32 => None end
      | None => None
      end
  | _, _ => None
  end.

Definition wxs_instance (ex : wx_spec) (k : thread_continuation) : nat * list Z :=
  (wxs_result ex, active_loop_indices k).

Definition wxs_word (t : barrier_thread) : option Z :=
  match wxs_at t with
  | Some (ex, _, _, env, _, _) =>
      match wxs_kind ex, env (wxs_word_id ex) with
      | WpxI32, Some (ScalarBinding (Bits (Integer W32) word)) => Some word
      | WpxF32, Some (FloatingBinding (FloatBits Binary32 word)) => Some word
      | _, _ => None
      end
  | None => None
  end.

Definition wxs_ready (ex : wx_spec) (loops : list Z) (t : barrier_thread) : bool :=
  match wxs_at t with
  | Some (other, _, _, _, _, k) =>
      Nat.eqb (wxs_result other) (wxs_result ex) && integers_eqb (active_loop_indices k) loops
  | None => false
  end.

Definition wxs_words (members : list barrier_thread) (lane : nat) : Z :=
  match find (fun t => Nat.eqb (wx_lane t) lane) members with
  | Some t => match wxs_word t with Some word => word | None => 0%Z end
  | None => 0%Z
  end.

Definition wxs_call (ex : wx_spec) (words : nat -> Z) : shfl_call :=
  match wxs_scope ex with
  | WpxFull => shfl_full_call (wxs_delta ex) words
  | WpxPartial k => shfl_partial_call k (wxs_delta ex) words
  end.

Definition wxs_binding (kind : wpx_kind) (word : Z) : option runtime_binding :=
  match kind with
  | WpxI32 => Some (ScalarBinding (Bits (Integer W32) word))
  | WpxF32 => if floating_raw_validb Binary32 word then Some (FloatingBinding (FloatBits Binary32 word)) else None
  end.

Definition wxs_receive (ex : wx_spec) (words : nat -> Z) (t : barrier_thread) : execution_outcome barrier_thread :=
  match wxs_at t with
  | Some (_, expected, exit_types, env, next, k) =>
      match device (wxs_call ex words) (wx_lane t) with
      | Some word =>
          match wxs_binding (wxs_kind ex) word with
          | Some binding =>
              bind_execution (bind_fresh env (wxs_result ex) binding) (fun local =>
                Returned {| collective_thread :=
                              {| thread_context := thread_context (collective_thread t);
                                 thread_state := ThreadRunning expected exit_types next local k |};
                            collective_generation := collective_generation t;
                            collective_wait := None |})
          | None => Undefined "shuffle floating bits"
          end
      | None => Undefined "shuffle result"
      end
  | None => Unsupported "thread not at an exchange"
  end.

Fixpoint wxs_receive_warp (ex : wx_spec) (words : nat -> Z) (same : barrier_thread -> bool)
    (threads : list barrier_thread) : execution_outcome (list barrier_thread) :=
  match threads with
  | [] => Returned []
  | t :: rest =>
      bind_execution (if same t then wxs_receive ex words t else Returned t) (fun next =>
        bind_execution (wxs_receive_warp ex words same rest) (fun others => Returned (next :: others)))
  end.

(** Full-warp mode checks the 32 lanes of the leader's warp.
    Partial-warp mode ([WpxPartial k], [1 <= k <= 4]) checks the ENTIRE block
    ([filter (wx_same_blockb leader) ...]) has length [2^k] with [wx_thread_x]
    covering [0 .. 2^k - 1] (no other warps in the block). *)
Definition wxs_exchange_warp (index : nat) (s : barrier_state) : execution_outcome barrier_state :=
  match nth_error (collective_threads s) index with
  | None => Unsupported "exchange participant out of range"
  | Some leader =>
      match wxs_at leader with
      | None => Unsupported "exchange participant not at an exchange"
      | Some (ex, _, _, _, _, leader_k) =>
          let loops := active_loop_indices leader_k in
          match wxs_scope ex with
          | WpxFull =>
              let members := filter (wx_same_warpb leader) (collective_threads s) in
              if negb (forallb wx_linearb members) then Unsupported "exchange in a multidimensional block" else
              if forallb (fun lane => existsb (fun t => Nat.eqb (wx_lane t) lane) members) (seq 0 32) &&
                 Nat.eqb (List.length members) 32 then
                if forallb (wxs_ready ex loops) members then
                  if forallb (fun t => match wxs_word t with Some _ => true | None => false end) members then
                    bind_execution (wxs_receive_warp ex (wxs_words members) (wx_same_warpb leader) (collective_threads s))
                      (fun threads => Returned (with_collective s threads (collective_memory s) (collective_publications s)))
                  else Undefined (match wxs_kind ex with WpxI32 => "exchanged word is poison or not i32" | WpxF32 => "exchanged word is poison or not f32" end)
                else Blocked "warp not at the exchange"
              else Unsupported "incomplete warp"
          | WpxPartial k =>
              if negb (Nat.leb 1 k && Nat.leb k 4) then Unsupported "invalid partial warp width" else
              let width := Nat.pow 2 k in
              let block_members := filter (wx_same_blockb leader) (collective_threads s) in
              if negb (forallb wx_linearb block_members) then Unsupported "exchange in a multidimensional block" else
              if forallb (fun x => existsb (fun t => Z.eqb (wx_thread_x t) (Z.of_nat x)) block_members) (seq 0 width) &&
                 Nat.eqb (List.length block_members) width then
                if forallb (wxs_ready ex loops) block_members then
                  if forallb (fun t => match wxs_word t with Some _ => true | None => false end) block_members then
                    bind_execution (wxs_receive_warp ex (wxs_words block_members) (wx_same_blockb leader) (collective_threads s))
                      (fun threads => Returned (with_collective s threads (collective_memory s) (collective_publications s)))
                  else Undefined (match wxs_kind ex with WpxI32 => "exchanged word is poison or not i32" | WpxF32 => "exchanged word is poison or not f32" end)
                else Blocked "warp not at the exchange"
              else Unsupported "incomplete partial warp block"
          end
      end
  end.

Definition wxs_action (action : warp_action) (s : barrier_state)
    : execution_outcome (barrier_state * list machine_event) :=
  match action with
  | GeneralAction (AdvanceThread index) =>
      match option_map wxs_at (nth_error (collective_threads s) index) with
      | Some (Some _) => Blocked "thread waiting at an exchange"
      | _ => traced_action (AdvanceThread index) s
      end
  | GeneralAction release => traced_action release s
  | WarpExchangeAction index =>
      bind_execution (wxs_exchange_warp index s) (fun next => Returned (next, []))
  end.

Fixpoint wxs_run (schedule : list warp_action) (s : barrier_state)
    : execution_outcome (barrier_state * list machine_event) :=
  match schedule with
  | [] => Returned (s, [])
  | action :: rest =>
      bind_execution (wxs_action action s) (fun '(next, events) =>
        bind_execution (wxs_run rest next) (fun '(final, later) => Returned (final, (events ++ later)%list)))
  end.
End NestedExchange.

(** Top-level equivalence: on states where every exchange result ID appears only
    at top-level [(ReturnExit, [], FinishThread)], [wxs_action] on [map wx_of_wp]
    agrees identically with [wx_action]. *)
Definition wx_top_level_thread (exchanges : list wp_exchange) (t : barrier_thread) : Prop :=
  match collective_wait t, thread_state (collective_thread t) with
  | None, ThreadRunning expected exit_types (RegionDo (ScalarInstruction result _ _) _) _ k =>
      find (fun ex => Nat.eqb (wpx_result ex) result) exchanges <> None ->
      expected = ReturnExit /\ exit_types = [] /\ k = FinishThread
  | _, _ => True
  end.

Lemma find_wx_of_wp : forall exchanges result,
  find (fun ex => Nat.eqb (wxs_result ex) result) (map wx_of_wp exchanges) =
  option_map wx_of_wp (find (fun ex => Nat.eqb (wpx_result ex) result) exchanges).
Proof.
  induction exchanges as [|e rest IH]; intros result; cbn; [reflexivity|].
  destruct (Nat.eqb (wpx_result e) result); [reflexivity | apply IH].
Qed.

Lemma wxs_at_top_level : forall exchanges t,
  wx_top_level_thread exchanges t ->
  wxs_at (map wx_of_wp exchanges) t =
  option_map (fun '(ex, env, next) => (wx_of_wp ex, ReturnExit, [], env, next, FinishThread))
    (wx_at exchanges t).
Proof.
  intros exchanges t Htop; unfold wxs_at, wx_at, wx_top_level_thread in *.
  destruct (collective_wait t); [reflexivity|].
  destruct (thread_state (collective_thread t)) as [expected exit_types region env k|]; [|reflexivity].
  destruct region as [kind ids | instr next]; [destruct expected, exit_types, k; reflexivity|].
  destruct instr; try (destruct expected, exit_types, k; reflexivity).
  - rewrite find_wx_of_wp.
    destruct (find (fun ex => Nat.eqb (wpx_result ex) result) exchanges) as [ex|] eqn:Ef.
    + destruct (Htop ltac:(discriminate)) as [-> [-> ->]]; reflexivity.
    + destruct expected, exit_types, k; reflexivity.
  - rewrite find_wx_of_wp.
    destruct (find (fun ex => Nat.eqb (wpx_result ex) result) exchanges) as [ex|];
      destruct expected, exit_types, k; reflexivity.
Qed.

Local Lemma wx_forallb_ext : forall A (f g : A -> bool) (l : list A),
  (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  intros A f g; induction l as [|x xs IH]; intros H; cbn; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), (IH (fun y Hy => H y (or_intror Hy))); reflexivity.
Qed.

Theorem wxs_top_level_action_eq : forall device exchanges action s,
  (forall d f g lane, (forall l, f l = g l) ->
    device (shfl_full_call d f) lane = device (shfl_full_call d g) lane) ->
  Forall (wx_top_level_thread exchanges) (collective_threads s) ->
  wxs_action device (map wx_of_wp exchanges) action s = wx_action device exchanges action s.
Proof.
  intros device exchanges action s Hdev Hall; rewrite Forall_forall in Hall.
  destruct action as [[index | index] | index]; cbn [wxs_action wx_action].
  - destruct (nth_error (collective_threads s) index) as [t|] eqn:Ef; [|reflexivity].
    cbn [option_map]; rewrite (wxs_at_top_level _ _ (Hall t (nth_error_In _ _ Ef))).
    destruct (wx_at exchanges t) as [[[ex env] next]|]; reflexivity.
  - reflexivity.
  - f_equal; unfold wxs_exchange_warp, wx_exchange_warp.
    destruct (nth_error (collective_threads s) index) as [leader|] eqn:Ef; [|reflexivity].
    rewrite (wxs_at_top_level _ _ (Hall leader (nth_error_In _ _ Ef))).
    destruct (wx_at exchanges leader) as [[[ex env] next]|] eqn:Eat; [|reflexivity].
    cbn [option_map wxs_scope wx_of_wp active_loop_indices].
    set (members := filter (wx_same_warpb leader) (collective_threads s)).
    destruct (negb (forallb wx_linearb members)); [reflexivity|].
    destruct (_ && _); [|reflexivity].
    assert (Hready : forallb (wxs_ready (map wx_of_wp exchanges) (wx_of_wp ex) []) members =
                     forallb (wx_ready exchanges ex) members).
    { apply wx_forallb_ext; intros t Ht; apply filter_In in Ht as [Hin _].
      unfold wxs_ready, wx_ready; rewrite (wxs_at_top_level _ _ (Hall t Hin)).
      destruct (wx_at exchanges t) as [[[o e] n]|]; [cbn; rewrite Bool.andb_true_r; reflexivity | reflexivity]. }
    rewrite Hready; destruct (forallb (wx_ready exchanges ex) members); [|reflexivity].
    assert (Hword : forall t, In t (collective_threads s) ->
      wxs_word (map wx_of_wp exchanges) t = wx_word exchanges t).
    { intros t Hin; unfold wxs_word, wx_word; rewrite (wxs_at_top_level _ _ (Hall t Hin)).
      destruct (wx_at exchanges t) as [[[o e] n]|]; [cbn; destruct (e (wpx_word o)) as [[[]| | |]|]; reflexivity | reflexivity]. }
    assert (Hwords_ok : forallb (fun t => match wxs_word (map wx_of_wp exchanges) t with Some _ => true | None => false end) members =
                        forallb (fun t => match wx_word exchanges t with Some _ => true | None => false end) members).
    { apply wx_forallb_ext; intros t Ht; apply filter_In in Ht as [Hin _]; rewrite (Hword t Hin); reflexivity. }
    rewrite Hwords_ok; destruct (forallb (fun t => match wx_word exchanges t with Some _ => true | None => false end) members); [|reflexivity].
    assert (Hfn : forall lane, wxs_words (map wx_of_wp exchanges) members lane = wx_words exchanges members lane).
    { intros lane; unfold wxs_words, wx_words.
      destruct (find (fun t => Nat.eqb (wx_lane t) lane) members) as [t|] eqn:F; [|reflexivity].
      apply find_some in F as [Hm _]; apply filter_In in Hm as [Hin _]; rewrite (Hword t Hin); reflexivity. }
    assert (Hrecv : forall pool, (forall t, In t pool -> wx_top_level_thread exchanges t) ->
      wxs_receive_warp device (map wx_of_wp exchanges) (wx_of_wp ex) (wxs_words (map wx_of_wp exchanges) members) (wx_same_warpb leader) pool =
      wx_receive_warp device exchanges ex (wx_words exchanges members) leader pool).
    { intros pool; induction pool as [|t rest IH]; intros Hpool; cbn; [reflexivity|].
      rewrite (IH (fun u Hu => Hpool u (or_intror Hu))).
      destruct (wx_same_warpb leader t); [|reflexivity].
      unfold wxs_receive, wx_receive; rewrite (wxs_at_top_level _ _ (Hpool t (or_introl eq_refl))).
      destruct (wx_at exchanges t) as [[[o e] n]|]; [|reflexivity].
      cbn [option_map wxs_call wxs_scope wxs_delta wxs_kind wxs_result wx_of_wp wxs_binding].
      rewrite (Hdev (wpx_delta ex) _ _ (wx_lane t) Hfn).
      destruct (device (shfl_full_call (wpx_delta ex) (wx_words exchanges members)) (wx_lane t)); reflexivity. }
    rewrite (Hrecv (collective_threads s) Hall); reflexivity.
Qed.

(** ** Top-level [redux.sync] warp reduction machine *)
Section ReduxExchange.
Variable device : redux_device.
Variable reduxes : list wp_redux.

Definition wxr_at (t : barrier_thread) : option (wp_redux * runtime_environment * structured_region) :=
  match collective_wait t, thread_state (collective_thread t) with
  | None, ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction result _ _) next) env FinishThread =>
      option_map (fun r => (r, env, next)) (find (fun r => Nat.eqb (wpr_result r) result) reduxes)
  | _, _ => None
  end.

Definition wxr_word (t : barrier_thread) : option Z :=
  match wxr_at t with
  | Some (r, env, _) =>
      match env (wpr_word r) with
      | Some (ScalarBinding (Bits (Integer W32) word)) => Some word
      | _ => None
      end
  | None => None
  end.

Definition wxr_ready (r : wp_redux) (t : barrier_thread) : bool :=
  match wxr_at t with
  | Some (other, _, _) => Nat.eqb (wpr_result other) (wpr_result r)
  | None => false
  end.

Definition wxr_words (members : list barrier_thread) (lane : nat) : Z :=
  match find (fun t => Nat.eqb (wx_lane t) lane) members with
  | Some t => match wxr_word t with Some word => word | None => 0%Z end
  | None => 0%Z
  end.

Definition wxr_receive (r : wp_redux) (words : nat -> Z) (t : barrier_thread)
    : execution_outcome barrier_thread :=
  match wxr_at t with
  | Some (_, env, next) =>
      match device (redux_full_call (wpr_op r) words) (wx_lane t) with
      | Some word =>
          bind_execution (bind_fresh env (wpr_result r) (ScalarBinding (Bits (Integer W32) word)))
            (fun local =>
              Returned {| collective_thread :=
                            {| thread_context := thread_context (collective_thread t);
                               thread_state := ThreadRunning ReturnExit [] next local FinishThread |};
                          collective_generation := collective_generation t;
                          collective_wait := None |})
      | None => Undefined "redux result"
      end
  | None => Unsupported "thread not at a redux"
  end.

Fixpoint wxr_receive_warp (r : wp_redux) (words : nat -> Z) (leader : barrier_thread)
    (threads : list barrier_thread) : execution_outcome (list barrier_thread) :=
  match threads with
  | [] => Returned []
  | t :: rest =>
      bind_execution (if wx_same_warpb leader t then wxr_receive r words t else Returned t)
        (fun next =>
          bind_execution (wxr_receive_warp r words leader rest)
            (fun others => Returned (next :: others)))
  end.

Definition wxr_exchange_warp (index : nat) (s : barrier_state) : execution_outcome barrier_state :=
  match nth_error (collective_threads s) index with
  | None => Unsupported "redux participant out of range"
  | Some leader =>
      match wxr_at leader with
      | None => Unsupported "redux participant not at a redux"
      | Some (r, _, _) =>
          let members := filter (wx_same_warpb leader) (collective_threads s) in
          if negb (forallb wx_linearb members) then Unsupported "redux in a multidimensional block" else
          if forallb (fun lane => existsb (fun t => Nat.eqb (wx_lane t) lane) members) (seq 0 32) &&
             Nat.eqb (List.length members) 32 then
            if forallb (wxr_ready r) members then
              if forallb (fun t => match wxr_word t with Some _ => true | None => false end) members then
                bind_execution (wxr_receive_warp r (wxr_words members) leader (collective_threads s))
                  (fun threads =>
                    Returned (with_collective s threads (collective_memory s) (collective_publications s)))
              else Undefined "redux word is poison or not i32"
            else Blocked "warp not at the redux"
          else Unsupported "incomplete warp"
      end
  end.

Definition wxr_action (action : warp_action) (s : barrier_state)
    : execution_outcome (barrier_state * list machine_event) :=
  match action with
  | GeneralAction (AdvanceThread index) =>
      match option_map wxr_at (nth_error (collective_threads s) index) with
      | Some (Some _) => Blocked "thread waiting at a redux"
      | _ => traced_action (AdvanceThread index) s
      end
  | GeneralAction release => traced_action release s
  | WarpExchangeAction index =>
      bind_execution (wxr_exchange_warp index s) (fun next => Returned (next, []))
  end.

Fixpoint wxr_run (schedule : list warp_action) (s : barrier_state)
    : execution_outcome (barrier_state * list machine_event) :=
  match schedule with
  | [] => Returned (s, [])
  | action :: rest =>
      bind_execution (wxr_action action s) (fun '(next, events) =>
        bind_execution (wxr_run rest next) (fun '(final, later) =>
          Returned (final, (events ++ later)%list)))
  end.
End ReduxExchange.
