(** * Straight-line FP32 bodies as thread runs (milestone 7, generic part)

    The gate and cell bodies of the kernel ([rd_act], [rd_cell]) are the layer source's own straight-line
    floating instruction lists (milestone 10). Their words are defined by evaluating the lists on bindings
    ([bd_eval], a restatement of M10's [RnnStep.rs_eval], which lives on branch [claude/rnn-persistent-source]):

    - [bd_update], [bd_bind], [bd_word], [bd_eval], [bd_body_word] are, clause for clause, M10's [rs_update],
      [rs_bind], [rs_word], [rs_eval], [rs_body_word] (with [wordb] for [rs_word_binding], the same term);
      [bd_closed] is M10's [rs_closed] (operand membership by [existsb (Nat.eqb x)], M10's [tc_wf_inb]);
      [bd_results] is [map rs_result]. **Link M9 must prove** (each by induction on the body / the inputs,
      no semantics): [bd_eval = RnnStep.rs_eval], [bd_bind = rs_bind], [bd_body_word = rs_body_word],
      [bd_closed = rs_closed], [bd_results = map rs_result].

    [body_run]: if the body evaluates ([bd_eval hw penv body = Some penv'] with [hw = config_hardware cfg])
    from bindings [penv] that agree with the thread environment [env] on the body's input scope, and the
    body's results are distinct and unbound in [env], then the thread runs the body silently (one [None]
    observation per instruction, memory unchanged) from [env] to [senv (bval penv') env (bd_results body)],
    which agrees with [penv'] on the scope and the results.

    [body_ok hw body ins outs]: the facts M9 must establish of each kernel body (from the source template's
    check): closed over its inputs [ins], distinct results, all of tag [body_tag] (127: fresh against every
    kernel id, see [RnnKernel]), every output an input or result, and for all valid FP32 input words the
    evaluation succeeds with valid FP32 words at the outputs. [body_run_ok] is [body_run] for such a body
    from an environment that binds the inputs to words and nothing of tag 127. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold.
From Kcert.Forms.row_scan_stage Require Import StagedThread.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun2.
Import ListNotations.
Open Scope Z_scope.

(** ** The evaluator (M10's [rs_*], restated) *)
Definition bd_update (env : runtime_environment) id value : runtime_environment :=
  fun n => if Nat.eqb n id then Some value else env n.
Definition bd_bind (inputs : list (nat * Z)) : runtime_environment :=
  fold_left (fun env entry => bd_update env (fst entry) (wordb (snd entry))) inputs (fun _ => None).
Definition bd_word (env : runtime_environment) id : Z :=
  match env id with Some (FloatingBinding (FloatBits Binary32 w)) => w | _ => 0%Z end.
Fixpoint bd_eval hw (env : runtime_environment) (body : list structured_instruction) : option runtime_environment :=
  match body with
  | [] => Some env
  | FloatingInstruction id op operands :: rest =>
    match lookup_bindings env operands with
    | Returned args => match eval_floating_in hw Index64 op args with
      | Returned value => bd_eval hw (bd_update env id value) rest | _ => None end
    | _ => None end
  | _ :: _ => None end.
Definition bd_body_word hw body inputs out : Z :=
  match bd_eval hw (bd_bind inputs) body with Some env => bd_word env out | None => 0%Z end.
Fixpoint bd_closed (scope : list nat) (body : list structured_instruction) : bool :=
  match body with
  | [] => true
  | FloatingInstruction id _ operands :: rest =>
      forallb (fun operand => existsb (Nat.eqb operand) scope) operands && bd_closed (id :: scope) rest
  | _ :: _ => false end.
Definition bd_result (i : structured_instruction) : nat :=
  match i with FloatingInstruction id _ _ => id | _ => 0%nat end.
Definition bd_results (body : list structured_instruction) : list nat := map bd_result body.

(** The binding a body leaves at [id] (a default where it leaves none). *)
Definition bval (penv : runtime_environment) (id : nat) : runtime_binding :=
  match penv id with Some b => b | None => wordb 0 end.

Lemma bd_lookup_agree : forall env penv operands scope,
  forallb (fun operand => existsb (Nat.eqb operand) scope) operands = true -> (forall id, In id scope -> env id = penv id) ->
  lookup_bindings env operands = lookup_bindings penv operands.
Proof.
  induction operands as [|operand rest IH]; intros scope Scoped Agree; [reflexivity|].
  cbn [forallb] in Scoped; apply andb_true_iff in Scoped as [Here Rest].
  apply existsb_exists in Here as [x [Member E]]; apply Nat.eqb_eq in E; subst x.
  cbn [lookup_bindings]; rewrite (Agree _ Member), (IH _ Rest Agree); reflexivity.
Qed.

Lemma senv_cons : forall V env r ids, senv V env (r :: ids) = senv V (extend env r (V r)) ids.
Proof. reflexivity. Qed.

(** ** The body as a thread run *)
Section Body.
Variables (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.

Theorem body_run : forall expected types body scope env penv penv' M,
  bd_closed scope body = true -> (forall id, In id scope -> env id = penv id) ->
  NoDup (bd_results body) -> (forall r, In r (bd_results body) -> env r = None) ->
  bd_eval (config_hardware cfg) penv body = Some penv' ->
  code_run Index64 cfg context expected types body env M (map (fun _ => None) body) (senv (bval penv') env (bd_results body)) M /\
  (forall id, In id (scope ++ bd_results body) -> senv (bval penv') env (bd_results body) id = penv' id).
Proof.
  intros expected types body; induction body as [|i rest IH]; intros scope env penv penv' M Closed Agree Unique Fresh Eval.
  - cbn in Eval; injection Eval as <-; split; [apply code_run_nil|].
    intros id Inside; rewrite app_nil_r in Inside; exact (Agree _ Inside).
  - destruct i as [| | | | | | | | | |r op operands|]; try discriminate.
    cbn [bd_closed] in Closed; apply andb_true_iff in Closed as [Scoped Closed].
    cbn [bd_eval] in Eval.
    destruct (lookup_bindings penv operands) as [args| | | |] eqn:L; try discriminate.
    destruct (eval_floating_in (config_hardware cfg) Index64 op args) as [v| | | |] eqn:Ev; try discriminate.
    cbn [bd_results map bd_result] in Unique, Fresh |- *; fold (bd_results rest) in Unique, Fresh |- *.
    inversion Unique as [|? ? Out Unique']; subst.
    assert (Fr : env r = None) by (apply Fresh; left; reflexivity).
    assert (Agree1 : forall id, In id (r :: scope) -> extend env r v id = bd_update penv r v id).
    { intros id [<-|Member]; unfold extend, bd_update; [rewrite Nat.eqb_refl; reflexivity|].
      destruct (Nat.eqb id r); [reflexivity|exact (Agree _ Member)]. }
    assert (Fresh1 : forall r', In r' (bd_results rest) -> extend env r v r' = None).
    { intros r' Member; unfold extend; destruct (Nat.eqb_spec r' r) as [->|_]; [contradiction|apply Fresh; right; exact Member]. }
    destruct (IH (r :: scope) (extend env r v) (bd_update penv r v) penv' M Closed Agree1 Unique' Fresh1 Eval) as [Run Part].
    assert (Vr : bval penv' r = v).
    { assert (Here := Part r ltac:(apply in_or_app; left; left; reflexivity)).
      rewrite senv_out in Here by exact Out; unfold extend in Here; rewrite Nat.eqb_refl in Here.
      unfold bval; rewrite <- Here; reflexivity. }
    rewrite senv_cons, Vr; split.
    + apply (code_run_cons Index64 cfg context expected types (FloatingInstruction r op operands) rest env M [None] (extend env r v) M);
        [|exact Run]; intros tail.
      apply segment_primitive; [reflexivity|exact checked| |intros; reflexivity].
      unfold eval_instruction_in_context; rewrite checked; cbn [bind_execution].
      rewrite (bd_lookup_agree env penv operands scope Scoped Agree), L; cbn [bind_execution]; rewrite Ev; cbn [bind_execution].
      rewrite bind_fresh_extend by exact Fr; reflexivity.
    + intros id Inside; apply Part; apply in_app_or in Inside as [M1|[<-|M1]]; apply in_or_app;
        [left; right; exact M1|left; left; reflexivity|right; exact M1].
Qed.
End Body.

(** ** Inputs *)
Lemma bd_bind_keep : forall l id start, ~ In id (map fst l) ->
  fold_left (fun env entry => bd_update env (fst entry) (wordb (snd entry))) l start id = start id.
Proof.
  induction l as [|[a b] l IH]; intros id start Out; [reflexivity|]; cbn [fold_left fst snd].
  rewrite IH by (intros M; apply Out; right; exact M); unfold bd_update.
  destruct (Nat.eqb_spec id a) as [->|_]; [exfalso; apply Out; left; reflexivity|reflexivity].
Qed.
Lemma bd_bind_lookup : forall inputs id w, NoDup (map fst inputs) -> In (id, w) inputs -> bd_bind inputs id = Some (wordb w).
Proof.
  intros inputs id w; unfold bd_bind; generalize (fun _ : nat => @None runtime_binding) as start.
  induction inputs as [|[i x] rest IH]; intros start Distinct Member; [destruct Member|].
  cbn [fold_left fst snd]; inversion Distinct as [|? ? Out Distinct']; subst.
  destruct Member as [E|Member].
  - injection E as -> ->; rewrite bd_bind_keep by exact Out; unfold bd_update; rewrite Nat.eqb_refl; reflexivity.
  - apply IH; assumption.
Qed.
Lemma bd_bind_agree : forall inputs env, NoDup (map fst inputs) ->
  (forall id w, In (id, w) inputs -> env id = Some (wordb w)) ->
  forall id, In id (map fst inputs) -> env id = bd_bind inputs id.
Proof.
  intros inputs env Distinct Bound id Member; apply in_map_iff in Member as [[i w] [E Member]]; cbn in E; subst i.
  rewrite (Bound _ _ Member), (bd_bind_lookup _ _ _ Distinct Member); reflexivity.
Qed.
Lemma map_fst_combine : forall (A B : Type) (l : list A) (m : list B), length l = length m -> map fst (combine l m) = l.
Proof. intros A B l; induction l as [|a l IH]; intros [|b m] Len; cbn in *; try discriminate; [reflexivity|]; rewrite IH by lia; reflexivity. Qed.

(** ** The facts of a kernel body *)
Definition body_ok hw (body : list structured_instruction) (ins outs : list nat) : Prop :=
  bd_closed ins body = true /\ NoDup ins /\ NoDup (bd_results body) /\
  (forall r, In r (bd_results body) -> id_tag r = body_tag) /\
  (forall o, In o outs -> In o (ins ++ bd_results body)) /\
  (forall ws, length ws = length ins -> (forall w, In w ws -> word_valid w) ->
    exists penv', bd_eval hw (bd_bind (combine ins ws)) body = Some penv' /\
      forall o, In o outs -> exists w, penv' o = Some (wordb w) /\ word_valid w).

Section BodyOk.
Variables (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.

(** A kernel body from an environment that binds its inputs to the words [ws] and nothing of tag 127: the run,
    the words at its outputs ([bd_body_word]), valid, and the final environment, which keeps every id
    outside the results. *)
Theorem body_run_ok : forall expected types body ins outs ws env M,
  body_ok (config_hardware cfg) body ins outs -> length ws = length ins -> (forall w, In w ws -> word_valid w) ->
  (forall id w, In (id, w) (combine ins ws) -> env id = Some (wordb w)) ->
  (forall r, id_tag r = body_tag -> env r = None) ->
  exists final, code_run Index64 cfg context expected types body env M (map (fun _ => None) body) final M /\
    (forall o, In o outs -> final o = Some (wordb (bd_body_word (config_hardware cfg) body (combine ins ws) o)) /\
      word_valid (bd_body_word (config_hardware cfg) body (combine ins ws) o)) /\
    (forall id, ~ In id (bd_results body) -> final id = env id).
Proof.
  intros expected types body ins outs ws env M [Closed [UniqueIns [Unique [Tags [Outs Evals]]]]] Len Valid Bound Fresh.
  destruct (Evals ws Len Valid) as [penv' [Eval Words]].
  assert (Distinct : NoDup (map fst (combine ins ws))) by (rewrite map_fst_combine by lia; exact UniqueIns).
  assert (Agree : forall id, In id ins -> env id = bd_bind (combine ins ws) id).
  { intros id Member; apply bd_bind_agree; [exact Distinct|exact Bound|rewrite map_fst_combine by lia; exact Member]. }
  assert (Fresh1 : forall r, In r (bd_results body) -> env r = None) by (intros r Member; apply Fresh, Tags, Member).
  destruct (body_run cfg context checked expected types body ins env (bd_bind (combine ins ws)) penv' M Closed Agree Unique Fresh1 Eval)
    as [Run Part].
  - exists (senv (bval penv') env (bd_results body)); split; [exact Run|split].
    + intros o Member; destruct (Words o Member) as [w [Wo Vw]].
      unfold bd_body_word; rewrite Eval; unfold bd_word; rewrite Wo; split; [|exact Vw].
      rewrite (Part o (Outs o Member)); exact Wo.
    + intros id Out; apply senv_out; exact Out.
Qed.
End BodyOk.
