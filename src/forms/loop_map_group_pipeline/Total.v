(** * Total straight-line code (#1639 step 3b, the kernel prefix).
    Every thread of the [loop.map_group_pipeline] kernel runs the source's prefix, row setup and column
    setup ([gkf_prefix], [gkf_setup], [gkf_X]) for its group [(r, d)], also when the block is inactive
    ([r >= rows]), where the serial source never ran them. [gp_totalb] is a static check that such code
    cannot fail: each instruction is a scalar or floating instruction whose zero-operand result is
    computed at check time ([GpKnown]), or a scalar operation on statically typed operands whose payload
    cannot be undefined (no signed division or remainder; unsigned division and remainder only by a
    known nonzero constant). [gp_total_run]: from any environment that holds the static facts and leaves
    the result identifiers unbound, the code runs as actual thread steps without memory events, binds
    exactly its result identifiers and holds the extended static facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold.
Import ListNotations.
Open Scope Z_scope.

Inductive gp_static := GpKnown (b:runtime_binding) | GpScalar (t:scalar_type) | GpOther.
Definition gp_senv := list (nat * gp_static).

Fixpoint gp_slookup (s:gp_senv) (id:nat) : option gp_static :=
  match s with [] => None | (x, k) :: rest => if Nat.eqb x id then Some k else gp_slookup rest id end.

Definition gp_result (i:structured_instruction) : list nat :=
  match i with ScalarInstruction id _ _ | FloatingInstruction id _ _ => [id] | _ => [] end.
Definition gp_results (code:list structured_instruction) : list nat := flat_map gp_result code.

Section Total.
Variable iw:index_width.

Definition gp_stype (s:gp_senv) id : option scalar_type :=
  match gp_slookup s id with
  | Some (GpKnown (ScalarBinding v)) => if value_wfb iw v then Some (value_type v) else None
  | Some (GpScalar t) => Some t
  | _ => None end.

Fixpoint gp_typesb (s:gp_senv) (ids:list nat) (types:list scalar_type) : bool :=
  match ids, types with
  | [], [] => true
  | id :: ids', t :: types' =>
      match gp_stype s id with Some t' => scalar_type_eqb t' t && gp_typesb s ids' types' | None => false end
  | _, _ => false end.

Definition gp_nonzero (s:gp_senv) id : bool :=
  match gp_slookup s id with Some (GpKnown (ScalarBinding (Bits _ y))) => negb (y =? 0) | _ => false end.

Definition gp_payload_okb (s:gp_senv) (op:scalar_operation) (operands:list nat) : bool :=
  match scalar_instruction op, operands with
  | Binary c, [_; b] => match c with DivS | RemS => false | DivU | RemU => gp_nonzero s b | _ => true end
  | Compare _, [_; _] => true
  | Cast _, [_] => true
  | Select, [_; _; _] => true
  | _, _ => false end.

Definition gp_hardware (op:floating_operation) : bool :=
  match op with FloatHardwareUnary _ | FloatHardwareBinary _ => true | _ => false end.

Definition gp_total_step (s:gp_senv) (i:structured_instruction) : option gp_static :=
  match i with
  | ScalarInstruction _ op [] =>
      match eval_scalar iw op [] with Returned v => Some (GpKnown (ScalarBinding v)) | _ => None end
  | ScalarInstruction _ op operands =>
      if validate_scalar_operation iw op && gp_typesb s operands (scalar_operands op) && gp_payload_okb s op operands
      then Some (GpScalar (scalar_result op)) else None
  | FloatingInstruction _ op [] =>
      if gp_hardware op then None else
      match eval_floating iw op [] with Returned b => Some (GpKnown b) | _ => None end
  | _ => None end.

Fixpoint gp_totalb (s:gp_senv) (code:list structured_instruction) : option gp_senv :=
  match code with
  | [] => Some s
  | i :: rest =>
      match gp_result i, gp_total_step s i with
      | [id], Some k => match gp_slookup s id with None => gp_totalb ((id, k) :: s) rest | Some _ => None end
      | _, _ => None end
  end.

Definition gp_holds (env:runtime_environment) (s:gp_senv) : Prop :=
  forall id k, gp_slookup s id = Some k ->
    match k with
    | GpKnown b => env id = Some b
    | GpScalar t => exists v, env id = Some (ScalarBinding v) /\ value_type v = t /\ value_wfb iw v = true
    | GpOther => env id <> None
    end.

Definition gp_extend (env:runtime_environment) id value : runtime_environment :=
  fun other => if Nat.eqb other id then Some value else env other.

Lemma gp_holds_typed : forall env s id t, gp_holds env s -> gp_stype s id = Some t ->
  exists v, env id = Some (ScalarBinding v) /\ value_type v = t /\ value_wfb iw v = true.
Proof.
  intros env s id t H T; unfold gp_stype in T.
  destruct (gp_slookup s id) as [[b|t'|]|] eqn:L; try discriminate.
  - destruct b as [v| | |]; try discriminate.
    destruct (value_wfb iw v) eqn:W; [|discriminate]; injection T as <-.
    exists v; split; [exact (H id _ L)|split; [reflexivity|exact W]].
  - injection T as <-; exact (H id _ L).
Qed.

Lemma gp_typesb_lookup : forall env s ids types, gp_holds env s -> gp_typesb s ids types = true ->
  exists args, lookup_scalars env ids = Returned args /\ scalar_arguments_check iw types args = true /\
    Forall2 (fun id a => env id = Some (ScalarBinding a)) ids args.
Proof.
  intros env s ids; induction ids as [|id ids IH]; intros types H T; destruct types as [|t types];
    cbn [gp_typesb] in T; try discriminate.
  - exists []; split; [reflexivity|split; [reflexivity|constructor]].
  - destruct (gp_stype s id) as [t'|] eqn:St; [|discriminate].
    apply andb_true_iff in T as [Te Tr].
    destruct (gp_holds_typed env s id t' H St) as [v [Ev [Tv Wv]]].
    destruct (IH types H Tr) as [args [La [Ca Fa]]].
    exists (v :: args); cbn [lookup_scalars]; rewrite Ev, La; split; [reflexivity|split; [|constructor; assumption]].
    cbn [scalar_arguments_check]; rewrite Tv, Te, Wv, Ca; reflexivity.
Qed.

Lemma gp_payload_returns : forall env s op operands args,
  gp_holds env s -> gp_payload_okb s op operands = true ->
  Forall2 (fun id a => env id = Some (ScalarBinding a)) operands args ->
  exists p, eval_scalar_payload iw op args = Returned p.
Proof.
  intros env s op operands args H P F; unfold gp_payload_okb in P; unfold eval_scalar_payload.
  destruct (scalar_instruction op) as [z|c|pr|c| |nm]; try discriminate.
  - destruct operands as [|a [|b [|? ?]]]; try discriminate.
    inversion F as [|? x ? ? Fa F1]; subst; inversion F1 as [|? y ? ? Fb F2]; subst; inversion F2; subst.
    unfold eval_binary_payload.
    destruct (payload_of y) as [yv|] eqn:Py; [|eexists; reflexivity].
    assert (Nz : match c with DivS | DivU | RemS | RemU => yv =? 0 | _ => false end = false).
    { destruct c; try reflexivity; try discriminate.
      all: unfold gp_nonzero in P; destruct (gp_slookup s b) as [kb|] eqn:Lb; [|discriminate].
      all: destruct kb as [bb|t|]; try discriminate; destruct bb as [sv| | |]; try discriminate.
      all: destruct sv as [t y'|t]; [|discriminate].
      all: pose proof (H b _ Lb) as Eb; cbn in Eb; rewrite Fb in Eb; injection Eb as Eb; subst y.
      all: cbn in Py; injection Py as <-; apply negb_true_iff in P; exact P. }
    rewrite Nz; destruct (payload_of x) as [xv|]; [|eexists; reflexivity].
    destruct c; cbn in P; try discriminate; try (eexists; reflexivity); destruct (_ <? _); eexists; reflexivity.
  - destruct operands as [|a [|b [|? ?]]]; try discriminate.
    inversion F as [|? x ? ? Fa F1]; subst; inversion F1 as [|? y ? ? Fb F2]; subst; inversion F2; subst.
    unfold eval_compare_payload; destruct (payload_of x), (payload_of y); eexists; reflexivity.
  - destruct operands as [|a [|? ?]]; try discriminate.
    inversion F as [|? x ? ? Fa F1]; subst; inversion F1; subst.
    unfold eval_cast_payload; destruct (payload_of x); eexists; reflexivity.
  - destruct operands as [|a [|b [|c' [|? ?]]]]; try discriminate.
    inversion F as [|? x ? ? Fa F1]; subst; inversion F1 as [|? y ? ? Fb F2]; subst;
      inversion F2 as [|? w ? ? Fc F3]; subst; inversion F3; subst.
    unfold eval_select_payload; destruct (payload_of x); eexists; reflexivity.
Qed.

Section Run.
Variables (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.

Lemma gp_bind_fresh : forall env id value, env id = None -> bind_fresh env id value = Returned (gp_extend env id value).
Proof. intros env id value F; unfold bind_fresh; rewrite F; reflexivity. Qed.

Lemma gp_holds_extend : forall env s id k value, gp_holds env s -> gp_slookup s id = None ->
  match k with
  | GpKnown b => value = b
  | GpScalar t => exists v, value = ScalarBinding v /\ value_type v = t /\ value_wfb iw v = true
  | GpOther => True
  end ->
  gp_holds (gp_extend env id value) ((id, k) :: s).
Proof.
  intros env s id k value H N V x kx L; cbn [gp_slookup] in L; unfold gp_extend.
  destruct (Nat.eqb id x) eqn:E.
  - apply Nat.eqb_eq in E; subst x; rewrite Nat.eqb_refl; injection L as <-.
    destruct k as [b|t|]; [rewrite V; reflexivity| |discriminate].
    destruct V as [v [-> [Tv Wv]]]; exists v; auto.
  - assert (Ex : Nat.eqb x id = false) by (apply Nat.eqb_neq; apply Nat.eqb_neq in E; congruence).
    rewrite Ex; exact (H x kx L).
Qed.

(** One total instruction: one thread step without events. *)
Lemma gp_total_step_run : forall expected types s i id k env memory,
  gp_result i = [id] -> gp_total_step s i = Some k -> gp_holds env s -> env id = None ->
  exists value observation,
    (forall rest, segment_run iw cfg context expected types (RegionDo i rest) env memory [observation] rest
       (gp_extend env id value) memory) /\
    observation_list observation = [] /\
    match k with
    | GpKnown b => value = b
    | GpScalar t => exists v, value = ScalarBinding v /\ value_type v = t /\ value_wfb iw v = true
    | GpOther => True
    end.
Proof.
  intros expected types s i id k env memory R T H F.
  destruct i as [x op operands| | | | | | | | | |x op operands|]; cbn [gp_result] in R; try discriminate;
    injection R as ->; cbn [gp_total_step] in T.
  - destruct operands as [|o os].
    + destruct (eval_scalar iw op []) as [v| | | |] eqn:Ev; try discriminate; injection T as <-.
      exists (ScalarBinding v), None; split; [|split; [reflexivity|reflexivity]].
      intros rest; apply segment_primitive; [reflexivity|exact Context| |intros; reflexivity].
      unfold eval_instruction_in_context; rewrite Context; cbn [bind_execution lookup_scalars]; rewrite Ev;
        cbn [bind_execution]; rewrite (gp_bind_fresh env id _ F); reflexivity.
    + destruct (validate_scalar_operation iw op && gp_typesb s (o :: os) (scalar_operands op) &&
        gp_payload_okb s op (o :: os)) eqn:C; [|discriminate]; injection T as <-.
      apply andb_true_iff in C as [C P]; apply andb_true_iff in C as [V Ty].
      destruct (gp_typesb_lookup env s (o :: os) (scalar_operands op) H Ty) as [args [La [Ca Fa]]].
      destruct (gp_payload_returns env s op (o :: os) args H P Fa) as [p Ep].
      assert (Ev : eval_scalar iw op args = Returned (pack_scalar iw (scalar_result op) p))
        by (unfold eval_scalar; rewrite V, Ca, Ep; reflexivity).
      pose proof (eval_scalar_return_typed iw op args _ Ev) as [Tv Wv].
      exists (ScalarBinding (pack_scalar iw (scalar_result op) p)), None; split; [|split; [reflexivity|]].
      * intros rest; apply segment_primitive; [reflexivity|exact Context| |intros; reflexivity].
        unfold eval_instruction_in_context; rewrite Context; cbn [bind_execution]; rewrite La; cbn [bind_execution];
          rewrite Ev; cbn [bind_execution]; rewrite (gp_bind_fresh env id _ F); reflexivity.
      * exists (pack_scalar iw (scalar_result op) p); split; [reflexivity|split; [exact Tv|]].
        apply value_wfb_spec; exact Wv.
  - destruct operands as [|o os]; [|discriminate].
    destruct (gp_hardware op) eqn:Hw; [discriminate|].
    destruct (eval_floating iw op []) as [b| | | |] eqn:Ev; try discriminate; injection T as <-.
    exists b, None; split; [|split; [reflexivity|reflexivity]].
    intros rest; apply segment_primitive; [reflexivity|exact Context| |intros; reflexivity].
    assert (Ein : eval_floating_in (config_hardware cfg) iw op [] = Returned b)
      by (unfold eval_floating_in; destruct op; try discriminate; exact Ev).
    unfold eval_instruction_in_context; rewrite Context; cbn [bind_execution lookup_bindings]; rewrite Ein;
      cbn [bind_execution]; rewrite (gp_bind_fresh env id _ F); reflexivity.
Qed.

Lemma gp_totalb_extends : forall code s s', gp_totalb s code = Some s' ->
  forall id k, gp_slookup s id = Some k -> gp_slookup s' id = Some k.
Proof.
  induction code as [|i rest IH]; intros s s' T id k L; cbn [gp_totalb] in T; [injection T as <-; exact L|].
  destruct (gp_result i) as [|x [|? ?]]; try discriminate.
  destruct (gp_total_step s i) as [kx|]; [|discriminate].
  destruct (gp_slookup s x) eqn:Lx; [discriminate|].
  apply (IH _ _ T); cbn [gp_slookup].
  destruct (Nat.eqb x id) eqn:E; [apply Nat.eqb_eq in E; subst; rewrite Lx in L; discriminate|exact L].
Qed.

Theorem gp_total_run : forall code expected types s s' env memory,
  gp_totalb s code = Some s' -> gp_holds env s ->
  (forall id, In id (gp_results code) -> env id = None) ->
  exists steps local,
    code_run iw cfg context expected types code env memory steps local memory /\
    run_events steps = [] /\ length steps = length code /\
    gp_holds local s' /\
    (forall id, ~ In id (gp_results code) -> local id = env id) /\
    (forall id, In id (gp_results code) -> gp_slookup s id = None /\ gp_slookup s' id <> None).
Proof.
  induction code as [|i rest IH]; intros expected types s s' env memory T H F; cbn [gp_totalb] in T.
  - injection T as <-; exists [], env; split; [apply code_run_nil|split; [reflexivity|split; [reflexivity|]]].
    split; [exact H|split; [reflexivity|intros id []]].
  - destruct (gp_result i) as [|id [|? ?]] eqn:R; try discriminate.
    destruct (gp_total_step s i) as [k|] eqn:Ts; [|discriminate].
    destruct (gp_slookup s id) eqn:Ls; [discriminate|].
    assert (Fid : env id = None) by (apply F; cbn [gp_results flat_map]; rewrite R; left; reflexivity).
    destruct (gp_total_step_run expected types s i id k env memory R Ts H Fid) as [value [observation [Seg [Obs Val]]]].
    pose proof (gp_holds_extend env s id k value H Ls Val) as H1.
    assert (Notin : ~ In id (gp_results rest)).
    { clear - T.
      assert (Gen : forall code s s', gp_totalb s code = Some s' -> forall y, gp_slookup s y <> None ->
        ~ In y (gp_results code)).
      { induction code as [|j code IHc]; intros s0 s0' T0 y Y Iy; [exact Iy|].
        cbn [gp_totalb] in T0; destruct (gp_result j) as [|z [|? ?]] eqn:Rj; try discriminate.
        destruct (gp_total_step s0 j) as [kz|]; [|discriminate].
        destruct (gp_slookup s0 z) eqn:Lz; [discriminate|].
        cbn [gp_results flat_map] in Iy; rewrite Rj in Iy; destruct Iy as [<-|Iy]; [contradiction|].
        apply (IHc _ _ T0 y); [cbn [gp_slookup]; destruct (Nat.eqb z y); [discriminate|exact Y]|exact Iy]. }
      apply (Gen rest _ _ T id); cbn [gp_slookup]; rewrite Nat.eqb_refl; discriminate. }
    assert (F1 : forall x, In x (gp_results rest) -> gp_extend env id value x = None).
    { intros x Ix; unfold gp_extend.
      destruct (Nat.eqb x id) eqn:E; [apply Nat.eqb_eq in E; subst x; contradiction|].
      apply F; cbn [gp_results flat_map]; rewrite R; right; exact Ix. }
    destruct (IH expected types _ _ _ memory T H1 F1) as [steps [local [Run [Ev [Len [Hl [Fr Nw]]]]]]].
    exists (observation :: steps), local; split.
    { change (observation :: steps) with ([observation] ++ steps).
      apply code_run_cons with (middle:=gp_extend env id value) (middle_memory:=memory); [exact Seg|exact Run]. }
    split; [cbn [run_events flat_map]; fold (run_events steps); rewrite Obs, Ev; reflexivity|].
    split; [cbn [length]; rewrite Len; reflexivity|].
    split; [exact Hl|split].
    + intros x Nx; cbn [gp_results flat_map] in Nx; rewrite R in Nx.
      rewrite Fr by (intro Ix; apply Nx; right; exact Ix).
      unfold gp_extend; destruct (Nat.eqb x id) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply Nx; left; reflexivity|reflexivity].
    + intros x Ix; cbn [gp_results flat_map] in Ix; rewrite R in Ix; destruct Ix as [<-|Ix].
      * split; [exact Ls|].
        rewrite (gp_totalb_extends rest _ _ T id k) by (cbn [gp_slookup]; rewrite Nat.eqb_refl; reflexivity); discriminate.
      * destruct (Nw x Ix) as [L1 L2]; split; [|exact L2].
        cbn [gp_slookup] in L1; destruct (Nat.eqb id x); [discriminate|exact L1].
Qed.
End Run.
End Total.
