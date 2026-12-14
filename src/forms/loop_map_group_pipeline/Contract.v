(** * Input-contract facts for [loop.map_group_pipeline] (#1639, STATUS gaps (i) and (iii)).
    The pass checks two families of contract entries of the decoded source stage and turns them into
    allocation facts of every valid caller input:
    - every kept intermediate duplicated in phase A ([gpp_dupsA]) is a buffer argument with a [buffer_readable]
      requirement, so its allocation is readable (needed by [GroupPairing.runtime_store_then_load]);
    - every view the stage writes is separated from every other view it accesses (the staged input [z], the
      other kept intermediates, the outputs and the load-only views), so their allocations are distinct.
    Views are stage parameters, found by identifier ([gp_position]: the first position); the argument
    environment of an invocation binds that identifier to the caller value at that position
    ([gp_argument_lookup]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref KernelArguments FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form.
Import ListNotations.

Fixpoint gp_position (params:list (nat*runtime_type)) (id:nat) : option nat :=
  match params with
  | [] => None
  | (x, _) :: rest => if Nat.eqb x id then Some 0%nat else option_map S (gp_position rest id)
  end.

Lemma gp_position_sound : forall params id p, gp_position params id = Some p -> nth_error (map fst params) p = Some id.
Proof.
  induction params as [|[x ty] rest IH]; intros id p E; cbn [gp_position] in E; [discriminate|].
  destruct (Nat.eqb x id) eqn:Ex.
  - injection E as <-; apply Nat.eqb_eq in Ex; subst; reflexivity.
  - destruct (gp_position rest id) as [q|] eqn:Eq; cbn [option_map] in E; [|discriminate].
    injection E as <-; exact (IH _ _ Eq).
Qed.

(** The argument environment binds a parameter identifier to the caller value at its first position. *)
Lemma gp_argument_lookup : forall params values arguments id p,
  attach_arguments params values = Returned arguments -> gp_position params id = Some p ->
  argument_environment arguments id = nth_error values p.
Proof.
  induction params as [|[x ty] rest IH]; intros values arguments id p A E; cbn [gp_position] in E; [discriminate|].
  destruct values as [|v later]; cbn [attach_arguments] in A; [discriminate|].
  destruct (attach_arguments rest later) as [tail|r| |r|r] eqn:At; cbn [bind_execution] in A; try discriminate.
  injection A as <-; unfold argument_environment; cbn [lookup_argument argument_identity argument_binding].
  destruct (Nat.eqb id x) eqn:Eid; destruct (Nat.eqb x id) eqn:Ex.
  - injection E as <-; reflexivity.
  - apply Nat.eqb_eq in Eid; subst; rewrite Nat.eqb_refl in Ex; discriminate.
  - apply Nat.eqb_eq in Ex; subst; rewrite Nat.eqb_refl in Eid; discriminate.
  - destruct (gp_position rest id) as [q|] eqn:Eq; cbn [option_map] in E; [|discriminate].
    injection E as <-; exact (IH _ _ _ _ At Eq).
Qed.

Definition gp_readableb (schema:input_contract_schema) params id : bool :=
  match gp_position params id with
  | Some p => existsb (fun req => Nat.eqb (buffer_argument req) p && buffer_readable req) (contract_buffers schema)
  | None => false end.

Definition gp_separatedb (schema:input_contract_schema) params a b : bool :=
  match gp_position params a, gp_position params b with
  | Some p, Some q =>
      existsb (fun pr => (Nat.eqb (fst pr) p && Nat.eqb (snd pr) q) || (Nat.eqb (fst pr) q && Nat.eqb (snd pr) p))
        (contract_separations schema)
  | _, _ => false end.

Theorem gp_readable_sound : forall iw cfg signature schema values entries params id,
  input_contract_valid iw cfg signature schema values entries -> gp_readableb schema params id = true ->
  exists p view allocation, gp_position params id = Some p /\ argument_view values p = Some view /\
    listed_memory entries (view_allocation view) = Some allocation /\ allocation_readable allocation = true.
Proof.
  intros iw cfg signature schema values entries params id Valid R; unfold gp_readableb in R.
  destruct (gp_position params id) as [p|] eqn:Ep; [|discriminate].
  apply existsb_exists in R as [req [In Req]]; apply andb_true_iff in Req as [Arg Rd]; apply Nat.eqb_eq in Arg.
  destruct Valid as [_ [_ [_ [_ [_ [Buffers _]]]]]].
  rewrite Forall_forall in Buffers.
  destruct (Buffers req In) as [view [allocation [Av [Al [_ [_ [_ [Readable _]]]]]]]].
  exists p, view, allocation; rewrite <- Arg; repeat split; auto.
Qed.

Theorem gp_separated_sound : forall iw cfg signature schema values entries params a b,
  input_contract_valid iw cfg signature schema values entries -> gp_separatedb schema params a b = true ->
  exists p q left right, gp_position params a = Some p /\ gp_position params b = Some q /\
    argument_view values p = Some left /\ argument_view values q = Some right /\
    view_allocation left <> view_allocation right.
Proof.
  intros iw cfg signature schema values entries params a b Valid S; unfold gp_separatedb in S.
  destruct (gp_position params a) as [p|] eqn:Ea; [|discriminate].
  destruct (gp_position params b) as [q|] eqn:Eb; [|discriminate].
  apply existsb_exists in S as [[x y] [In Pr]]; cbn [fst snd] in Pr.
  destruct Valid as [_ [_ [_ [_ [_ [_ Seps]]]]]]; rewrite Forall_forall in Seps.
  destruct (Seps (x, y) In) as [left [right [Lx [Ry Diff]]]]; cbn [fst snd] in Lx, Ry.
  apply orb_true_iff in Pr as [Pr|Pr]; apply andb_true_iff in Pr as [Px Py]; apply Nat.eqb_eq in Px, Py; subst x y.
  - exists p, q, left, right; auto.
  - exists p, q, right, left; repeat split; auto.
Qed.

(** ** The plan-level contract check. *)
Definition gp_written (plan:group_pipeline_plan) : list nat := gpp_ts plan ++ gpp_outs plan.

(** Every view the stage accesses: the staged input, the written views and the load-only views of both phases. *)
Definition gp_accessed (plan:group_pipeline_plan) : list nat :=
  gp_dedup (gpp_z plan :: gp_written plan ++ gp_load_views (gkf_body1 (gpp_F plan)) ++
            gp_load_views (gkf_body2 (gpp_F plan))).

Definition gp_contract_checkb (schema:input_contract_schema) params (plan:group_pipeline_plan) : bool :=
  forallb (fun e => gp_readableb schema params (ge_view e)) (gpp_dupsA plan) &&
  forallb (fun w => forallb (fun v => Nat.eqb v w || gp_separatedb schema params w v) (gp_accessed plan))
    (gp_written plan).

Theorem gp_contract_check_sound : forall iw cfg signature schema values entries params plan,
  input_contract_valid iw cfg signature schema values entries -> gp_contract_checkb schema params plan = true ->
  (forall e, In e (gpp_dupsA plan) ->
     exists p view allocation, gp_position params (ge_view e) = Some p /\ argument_view values p = Some view /\
       listed_memory entries (view_allocation view) = Some allocation /\ allocation_readable allocation = true) /\
  (forall w v, In w (gp_written plan) -> In v (gp_accessed plan) -> v <> w ->
     exists p q left right, gp_position params w = Some p /\ gp_position params v = Some q /\
       argument_view values p = Some left /\ argument_view values q = Some right /\
       view_allocation left <> view_allocation right).
Proof.
  intros iw cfg signature schema values entries params plan Valid C; unfold gp_contract_checkb in C.
  apply andb_true_iff in C as [R S]; rewrite forallb_forall in R, S; split.
  - intros e In; exact (gp_readable_sound _ _ _ _ _ _ _ _ Valid (R e In)).
  - intros w v Iw Iv Ne; specialize (S w Iw); rewrite forallb_forall in S; specialize (S v Iv).
    apply orb_true_iff in S as [Eq|Sep]; [apply Nat.eqb_eq in Eq; contradiction|].
    exact (gp_separated_sound _ _ _ _ _ _ _ _ _ Valid Sep).
Qed.

(** Separated parameter views bound in an argument environment have distinct allocations. *)
Corollary gp_separated_environment : forall params values arguments w v p q left right,
  attach_arguments params values = Returned arguments ->
  gp_position params w = Some p -> gp_position params v = Some q ->
  argument_view values p = Some left -> argument_view values q = Some right ->
  view_allocation left <> view_allocation right ->
  exists bw bv dw dv, argument_environment arguments w = Some bw /\ argument_environment arguments v = Some bv /\
    runtime_view_layout bw = Some dw /\ runtime_view_layout bv = Some dv /\ view_allocation dw <> view_allocation dv.
Proof.
  intros params values arguments w v p q left right A Pw Pv Lw Lv Diff.
  rewrite (gp_argument_lookup _ _ _ _ _ A Pw), (gp_argument_lookup _ _ _ _ _ A Pv).
  unfold argument_view in Lw, Lv.
  destruct (nth_error values p) as [[s|dw|f|fmt dw]|]; try discriminate; injection Lw as <-;
  destruct (nth_error values q) as [[s'|dv|f'|fmt' dv]|]; try discriminate; injection Lv as <-;
  do 4 eexists; repeat split; cbn; eauto.
Qed.
