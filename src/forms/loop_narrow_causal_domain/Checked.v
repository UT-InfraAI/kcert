(** * Certified semantic equivalence for [loop.narrow_causal_domain].
    Proves exact [eval_region_in_context] joint completion for causal upper-bound
    narrowing and guard removal on void and arbitrarily carried [scf.for] loops
    at arbitrary enclosing void-loop depth, for all 4 signed guard polarities
    (both operand orders) and both clamped (mode 0) and direct (mode 1) forms. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome
  RuntimeBinding RuntimeTypes StaticTypes RuntimeMemory MixedOperands
  Structured RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.LoopAdmission
  admission.MappedLoopAdmission admission.ProgramAdmission admission.PreciseContextualAdmission
  contextual.ContextualAdmission contextual.ContextualValueAdmission execution.StructuredEquality execution.StructuredFuelMonotonicity
  execution.OrdinaryLoopResults execution.TerminalValueLoopExecution
  execution.StructuredBindingFrame execution.RuntimeResultReadFrames
  execution.IterationFootprints rewrite.AdmittedReplacement rewrite.AdmittedLoopContext.
From Kcert.Forms.loop_narrow_causal_domain Require Import Rewrite.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Nonnegative signed index arithmetic helpers *)

Lemma scalar_half_modulus_relation : forall iw,
  1 < scalar_half iw Index /\ 2 * scalar_half iw Index = scalar_modulus iw Index.
Proof. destruct iw; unfold scalar_half, scalar_modulus; cbn; lia. Qed.

Lemma signed_bits_index_nonneg : forall iw x,
  0 <= x < scalar_half iw Index ->
  value_well_formed iw (Bits Index x) /\ signed_bits iw Index x = x.
Proof.
  intros iw x Hx. pose proof (scalar_half_modulus_relation iw) as [Hpos Hmod].
  assert (Hwf : value_well_formed iw (Bits Index x)) by (cbn; lia).
  split; [exact Hwf|].
  unfold signed_bits; rewrite (normalize_bits_small iw Index x Hwf).
  destruct (x >=? scalar_half iw Index) eqn:E; [apply Z.geb_le in E; lia | reflexivity].
Qed.

Lemma make_bits_index_nonneg : forall iw x,
  0 <= x < scalar_half iw Index ->
  make_bits iw Index x = Bits Index x.
Proof.
  intros iw x Hx; unfold make_bits.
  destruct (signed_bits_index_nonneg iw x Hx) as [Hwf _].
  rewrite (normalize_bits_small iw Index x Hwf); reflexivity.
Qed.

(** ** 2. Unconditional initialization preservation for completed regions *)

Lemma eval_runtime_store_initialized_extension : forall iw cfg ctx memory source args value final,
  eval_runtime_memref_store iw cfg ctx memory source args value = Returned final ->
  memory_initialized_extension memory final.
Proof.
  intros iw cfg ctx memory source args value final H.
  rewrite runtime_store_erasure_equation in H.
  destruct (runtime_view_check source); [|discriminate].
  destruct (runtime_view_layout source) as [view|]; [|discriminate].
  destruct (runtime_store_value source value) as [scalar|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  eapply memref_store_initialized_extension; exact H.
Qed.

Lemma eval_instruction_initialized_extension : forall iw cfg context fuel run instruction env memory local final,
  (forall expected types region e m vs m',
    run expected types region e m = Returned (vs, m') -> memory_initialized_extension m m') ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
  memory_initialized_extension memory final.
Proof.
  intros iw cfg context fuel run instruction env memory local final Hrun H.
  destruct instruction; unfold eval_instruction_in_context in H;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  - destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (eval_scalar _ _ _) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh _ _ _) as [n|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_runtime_view _ _) as [d|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh _ _ _) as [n|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_runtime_view _ _) as [d|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_binding _ _) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [m'|r| |r|r] eqn:Est; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; eapply eval_runtime_store_initialized_extension; exact Est.
  - destruct (lookup_runtime_view _ _) as [d|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalar _ _) as [dim|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh _ _ _) as [n|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - pose proof (bind_binding_result_memory _ _ _ _ _ _ H) as ->; apply memory_initialized_extension_refl.
  - pose proof (bind_binding_result_memory _ _ _ _ _ _ H) as ->; apply memory_initialized_extension_refl.
  - destruct context; [discriminate|].
    destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh _ _ _) as [n|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_scalar _ _) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in H.
    destruct (scalar_arguments_check _ _ _); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    unfold check_typed_region_result in H.
    destruct (bits =? 0).
    + destruct (run YieldExit types no env memory) as [[vs m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in H; try discriminate.
      destruct (runtime_arguments_check _ _ _); cbn [bind_execution] in H; [|discriminate].
      destruct (bind_runtime_values _ _ _) as [n|r| |r|r]; cbn [bind_execution] in H; try discriminate.
      inversion H; subst; eapply Hrun; exact Ebr.
    + destruct (run YieldExit types yes env memory) as [[vs m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in H; try discriminate.
      destruct (runtime_arguments_check _ _ _); cbn [bind_execution] in H; [|discriminate].
      destruct (bind_runtime_values _ _ _) as [n|r| |r|r]; cbn [bind_execution] in H; try discriminate.
      inversion H; subst; eapply Hrun; exact Ebr.
  - destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalar env step) as [delta|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_bindings env initial) as [values|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in H.
    destruct (scalar_arguments_check _ _ _ && runtime_arguments_check _ _ _); [|discriminate].
    destruct lo, hi, delta; try discriminate.
    destruct (0 <? signed_bits iw Index bits1); [|discriminate].
    destruct (run_typed_for fuel iw (runtime_arguments_check iw types) _ _ _ _ _ _) as [[vs m']|r| |r|r] eqn:Efor;
      cbn [bind_execution] in H; try discriminate.
    destruct (bind_runtime_values _ _ _) as [n|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    inversion H; subst m' n.
    eapply run_typed_for_preserves_memory_predicate with (P := memory_initialized_extension memory);
      [| apply memory_initialized_extension_refl | exact Efor].
    intros i carried cur ys nxt Hcur Hstep; cbn beta in Hstep.
    destruct (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index i) :: carried))
      as [loc|r| |r|r]; cbn [bind_execution] in Hstep; try discriminate.
    eapply memory_initialized_extension_trans; [exact Hcur | eapply Hrun; exact Hstep].
  - destruct (lookup_bindings _ _) as [args|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (eval_floating_in _ _ _ _) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh _ _ _) as [n|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
Qed.

Theorem eval_region_initialized_extension : forall fuel iw cfg context expected types region env memory values final,
  eval_region_in_context fuel iw cfg context expected types region env memory = Returned (values, final) ->
  memory_initialized_extension memory final.
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context expected types region env memory values final H;
    cbn [eval_region_in_context] in H;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  destruct region as [kind ids|inst next].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in H.
    destruct (lookup_bindings _ _) as [vs|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (runtime_arguments_check _ _ _); [|discriminate].
    inversion H; subst; apply memory_initialized_extension_refl.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) inst env memory)
      as [[loc mid]|r| |r|r] eqn:Einst; cbn [bind_execution] in H; try discriminate.
    eapply memory_initialized_extension_trans.
    + eapply eval_instruction_initialized_extension; [|exact Einst].
      intros; eapply IH; eassumption.
    + eapply IH; exact H.
Qed.

(** ** 3. Exact environment agreement outside avoided fresh identifiers *)

Definition in_nat_listb (xs : list nat) (id : nat) : bool :=
  existsb (Nat.eqb id) xs.

Definition ids_disjoint_from (avoid : nat -> bool) (ids : list nat) : bool :=
  forallb (fun id => negb (avoid id)) ids.

Definition index_operand_disjoint (avoid : nat -> bool) (op : index_operand) : bool :=
  match op with
  | StaticIndex _ => true
  | DynamicIndex id => negb (avoid id)
  end.

Fixpoint region_disjoint_from (avoid : nat -> bool) (region : structured_region) {struct region} : bool :=
  match region with
  | RegionEnd _ ids => ids_disjoint_from avoid ids
  | RegionDo inst next => instruction_disjoint_from avoid inst && region_disjoint_from avoid next
  end
with instruction_disjoint_from (avoid : nat -> bool) (inst : structured_instruction) {struct inst} : bool :=
  match inst with
  | ScalarInstruction res _ ops => negb (avoid res) && ids_disjoint_from avoid ops
  | LoadInstruction res view idxs => negb (avoid res) && negb (avoid view) && ids_disjoint_from avoid idxs
  | StoreInstruction view val idxs => negb (avoid view) && negb (avoid val) && ids_disjoint_from avoid idxs
  | DimInstruction res view dim => negb (avoid res) && negb (avoid view) && negb (avoid dim)
  | CastInstruction res src _ => negb (avoid res) && negb (avoid src)
  | SubViewInstruction res src os ns ss _ =>
      negb (avoid res) && negb (avoid src) &&
      forallb (index_operand_disjoint avoid) os &&
      forallb (index_operand_disjoint avoid) ns &&
      forallb (index_operand_disjoint avoid) ss
  | GpuIdentityInstruction res _ ops => negb (avoid res) && ids_disjoint_from avoid ops
  | BarrierInstruction _ ops => ids_disjoint_from avoid ops
  | IfInstruction cond res _ yes no =>
      negb (avoid cond) && ids_disjoint_from avoid res &&
      region_disjoint_from avoid yes && region_disjoint_from avoid no
  | ForInstruction lo hi step iv args init res _ body =>
      negb (avoid lo) && negb (avoid hi) && negb (avoid step) && negb (avoid iv) &&
      ids_disjoint_from avoid args && ids_disjoint_from avoid init && ids_disjoint_from avoid res &&
      region_disjoint_from avoid body
  | FloatingInstruction res _ ops => negb (avoid res) && ids_disjoint_from avoid ops
  | UnsupportedInstruction _ => true
  end.

Definition envs_agree_outside (avoid : nat -> bool) (e1 e2 : runtime_environment) : Prop :=
  forall id, avoid id = false -> e1 id = e2 id.

Lemma negb_true_false : forall b, negb b = true -> b = false.
Proof. intros []; auto; discriminate. Qed.

Lemma lookup_scalar_agree : forall avoid e1 e2 id,
  envs_agree_outside avoid e1 e2 -> avoid id = false ->
  lookup_scalar e1 id = lookup_scalar e2 id.
Proof. intros avoid e1 e2 id H Ha; unfold lookup_scalar; rewrite (H id Ha); reflexivity. Qed.

Lemma lookup_binding_agree : forall avoid e1 e2 id,
  envs_agree_outside avoid e1 e2 -> avoid id = false ->
  lookup_binding e1 id = lookup_binding e2 id.
Proof. intros avoid e1 e2 id H Ha; unfold lookup_binding; rewrite (H id Ha); reflexivity. Qed.

Lemma lookup_runtime_view_agree : forall avoid e1 e2 id,
  envs_agree_outside avoid e1 e2 -> avoid id = false ->
  lookup_runtime_view e1 id = lookup_runtime_view e2 id.
Proof. intros avoid e1 e2 id H Ha; unfold lookup_runtime_view; rewrite (H id Ha); reflexivity. Qed.

Lemma lookup_scalars_agree : forall avoid ids e1 e2,
  envs_agree_outside avoid e1 e2 -> ids_disjoint_from avoid ids = true ->
  lookup_scalars e1 ids = lookup_scalars e2 ids.
Proof.
  intros avoid; induction ids as [|id rest IH]; intros e1 e2 H Hd; [reflexivity|].
  cbn [ids_disjoint_from forallb] in Hd; apply Bool.andb_true_iff in Hd as [H1 H2].
  cbn [lookup_scalars]; rewrite (H id (negb_true_false _ H1)), (IH e1 e2 H H2); reflexivity.
Qed.

Lemma lookup_bindings_agree : forall avoid ids e1 e2,
  envs_agree_outside avoid e1 e2 -> ids_disjoint_from avoid ids = true ->
  lookup_bindings e1 ids = lookup_bindings e2 ids.
Proof.
  intros avoid; induction ids as [|id rest IH]; intros e1 e2 H Hd; [reflexivity|].
  cbn [ids_disjoint_from forallb] in Hd; apply Bool.andb_true_iff in Hd as [H1 H2].
  cbn [lookup_bindings]; rewrite (H id (negb_true_false _ H1)), (IH e1 e2 H H2); reflexivity.
Qed.

Lemma resolve_index_operands_agree : forall avoid iw ops e1 e2,
  envs_agree_outside avoid e1 e2 -> forallb (index_operand_disjoint avoid) ops = true ->
  resolve_index_operands iw e1 ops = resolve_index_operands iw e2 ops.
Proof.
  intros avoid iw; induction ops as [|op rest IH]; intros e1 e2 H Hd; [reflexivity|].
  cbn [forallb] in Hd; apply Bool.andb_true_iff in Hd as [H1 H2].
  cbn [resolve_index_operands].
  assert (Hop : resolve_index_operand iw e1 op = resolve_index_operand iw e2 op).
  { destruct op as [z|id]; cbn in H1 |- *; [reflexivity|].
    rewrite (H id (negb_true_false _ H1)); reflexivity. }
  rewrite Hop, (IH e1 e2 H H2); reflexivity.
Qed.

Lemma bind_fresh_agree_returned : forall avoid e1 e2 id v l1,
  envs_agree_outside avoid e1 e2 -> avoid id = false ->
  bind_fresh e1 id v = Returned l1 ->
  exists l2, bind_fresh e2 id v = Returned l2 /\ envs_agree_outside avoid l1 l2.
Proof.
  intros avoid e1 e2 id v l1 H Ha Hb.
  unfold bind_fresh in Hb |- *. rewrite <- (H id Ha).
  destruct (e1 id); [discriminate|].
  inversion Hb; subst l1.
  eexists; split; [reflexivity|].
  intros other Ho; destruct (Nat.eqb other id); [reflexivity | apply H; exact Ho].
Qed.

Lemma bind_runtime_values_agree_returned : forall avoid ids vals e1 e2 l1,
  envs_agree_outside avoid e1 e2 -> ids_disjoint_from avoid ids = true ->
  bind_runtime_values e1 ids vals = Returned l1 ->
  exists l2, bind_runtime_values e2 ids vals = Returned l2 /\ envs_agree_outside avoid l1 l2.
Proof.
  intros avoid; induction ids as [|id rest IH]; intros [|v vs] e1 e2 l1 H Hd Hb;
    cbn [bind_runtime_values] in Hb |- *; try discriminate.
  - inversion Hb; subst; exists e2; auto.
  - cbn [ids_disjoint_from forallb] in Hd; apply Bool.andb_true_iff in Hd as [H1 H2].
    destruct (bind_fresh e1 id v) as [m1|r| |r|r] eqn:Ef; cbn [bind_execution] in Hb; try discriminate.
    destruct (bind_fresh_agree_returned _ _ _ _ _ _ H (negb_true_false _ H1) Ef) as [m2 [Ef2 Hm]].
    rewrite Ef2; cbn [bind_execution]; eapply IH; eassumption.
Qed.

Lemma run_typed_for_transport_pointwise : forall A fuel iw check (b1 b2 : typed_loop_body A)
    iv upper step vals mem out final,
  (forall i v m r, b1 i v m = Returned r -> b2 i v m = Returned r) ->
  run_typed_for fuel iw check b1 iv upper step vals mem = Returned (out, final) ->
  run_typed_for fuel iw check b2 iv upper step vals mem = Returned (out, final).
Proof.
  intros A fuel; induction fuel as [|fuel IH]; intros iw check b1 b2 iv upper step vals mem out final Hb H;
    cbn [run_typed_for] in H |- *; destruct (iv <? upper); try exact H; try discriminate.
  destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
  unfold check_typed_region_result in H |- *.
  destruct (b1 iv vals mem) as [[nv nm]|r| |r|r] eqn:Estep; cbn [bind_execution] in H; try discriminate.
  rewrite (Hb _ _ _ _ Estep); cbn [bind_execution].
  destruct (check nv); cbn [bind_execution] in H |- *; [|discriminate].
  eapply IH; eassumption.
Qed.

Lemma eval_instruction_env_agree : forall avoid iw cfg context fuel run inst e1 e2 mem l1 final,
  envs_agree_outside avoid e1 e2 ->
  instruction_disjoint_from avoid inst = true ->
  (forall expected types r a b m out m',
    envs_agree_outside avoid a b -> region_disjoint_from avoid r = true ->
    run expected types r a m = Returned (out, m') -> run expected types r b m = Returned (out, m')) ->
  eval_instruction_in_context iw cfg context fuel run inst e1 mem = Returned (l1, final) ->
  exists l2, eval_instruction_in_context iw cfg context fuel run inst e2 mem = Returned (l2, final) /\
    envs_agree_outside avoid l1 l2.
Proof.
  intros avoid iw cfg context fuel run inst e1 e2 mem l1 final H Hd Hrun E.
  destruct inst; cbn [instruction_disjoint_from] in Hd;
    unfold eval_instruction_in_context in E |- *;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
  - apply Bool.andb_true_iff in Hd as [Hr Hops].
    rewrite <- (lookup_scalars_agree _ _ _ _ H Hops).
    destruct (lookup_scalars e1 operands) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_scalar iw operation args) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh e1 result (ScalarBinding v)) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    inversion E; subst l1 final.
    destruct (bind_fresh_agree_returned _ _ _ _ _ _ H (negb_true_false _ Hr) Eb) as [n2 [Eb2 Hn]].
    rewrite Eb2; cbn [bind_execution]; exists n2; auto.
  - repeat rewrite Bool.andb_true_iff in Hd; destruct Hd as [[Hr Hv] Hidxs].
    rewrite <- (lookup_runtime_view_agree _ _ _ _ H (negb_true_false _ Hv)),
            <- (lookup_scalars_agree _ _ _ _ H Hidxs).
    destruct (lookup_runtime_view e1 view) as [d|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars e1 indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh e1 result v) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    inversion E; subst l1 final.
    destruct (bind_fresh_agree_returned _ _ _ _ _ _ H (negb_true_false _ Hr) Eb) as [n2 [Eb2 Hn]].
    rewrite Eb2; cbn [bind_execution]; exists n2; auto.
  - repeat rewrite Bool.andb_true_iff in Hd; destruct Hd as [[Hv Hval] Hidxs].
    rewrite <- (lookup_runtime_view_agree _ _ _ _ H (negb_true_false _ Hv)),
            <- (lookup_binding_agree _ _ _ _ H (negb_true_false _ Hval)),
            <- (lookup_scalars_agree _ _ _ _ H Hidxs).
    destruct (lookup_runtime_view e1 view) as [d|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_binding e1 value) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars e1 indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [m'|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    inversion E; subst l1 final; exists e2; auto.
  - repeat rewrite Bool.andb_true_iff in Hd; destruct Hd as [[Hr Hv] Hdim].
    rewrite <- (lookup_runtime_view_agree _ _ _ _ H (negb_true_false _ Hv)),
            <- (lookup_scalar_agree _ _ _ _ H (negb_true_false _ Hdim)).
    destruct (lookup_runtime_view e1 view) as [d|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar e1 dimension) as [dim|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh e1 result (ScalarBinding v)) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    inversion E; subst l1 final.
    destruct (bind_fresh_agree_returned _ _ _ _ _ _ H (negb_true_false _ Hr) Eb) as [n2 [Eb2 Hn]].
    rewrite Eb2; cbn [bind_execution]; exists n2; auto.
  - apply Bool.andb_true_iff in Hd as [Hr Hs].
    unfold bind_binding_result, eval_runtime_view_cast in E |- *.
    rewrite <- (lookup_runtime_view_agree _ _ _ _ H (negb_true_false _ Hs)).
    destruct (lookup_runtime_view e1 source) as [d|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_cast iw d ty) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh e1 result v) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    inversion E; subst l1 final.
    destruct (bind_fresh_agree_returned _ _ _ _ _ _ H (negb_true_false _ Hr) Eb) as [n2 [Eb2 Hn]].
    rewrite Eb2; cbn [bind_execution]; exists n2; auto.
  - repeat rewrite Bool.andb_true_iff in Hd; destruct Hd as [[[[Hr Hs] Hos] Hns] Hss].
    unfold bind_binding_result, eval_runtime_view_subview in E |- *.
    rewrite <- (lookup_runtime_view_agree _ _ _ _ H (negb_true_false _ Hs)),
            <- (resolve_index_operands_agree _ _ _ _ _ H Hos),
            <- (resolve_index_operands_agree _ _ _ _ _ H Hns),
            <- (resolve_index_operands_agree _ _ _ _ _ H Hss).
    destruct (lookup_runtime_view e1 source) as [d|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (resolve_index_operands iw e1 offsets) as [os|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (resolve_index_operands iw e1 sizes) as [ns|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (resolve_index_operands iw e1 steps) as [ss|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_subview iw d os ns ss ty) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh e1 result v) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    inversion E; subst l1 final.
    destruct (bind_fresh_agree_returned _ _ _ _ _ _ H (negb_true_false _ Hr) Eb) as [n2 [Eb2 Hn]].
    rewrite Eb2; cbn [bind_execution]; exists n2; auto.
  - apply Bool.andb_true_iff in Hd as [Hr Hops].
    destruct context; [discriminate|].
    rewrite <- (lookup_scalars_agree _ _ _ _ H Hops).
    destruct (lookup_scalars e1 operands) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh e1 result (ScalarBinding v)) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    inversion E; subst l1 final.
    destruct (bind_fresh_agree_returned _ _ _ _ _ _ H (negb_true_false _ Hr) Eb) as [n2 [Eb2 Hn]].
    rewrite Eb2; cbn [bind_execution]; exists n2; auto.
  - repeat rewrite Bool.andb_true_iff in Hd; destruct Hd as [[[Hc Hres] Hyes] Hno].
    rewrite <- (lookup_scalar_agree _ _ _ _ H (negb_true_false _ Hc)).
    destruct (lookup_scalar e1 condition) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E |- *.
    destruct (scalar_arguments_check _ _ _); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    unfold check_typed_region_result in E |- *.
    destruct (bits =? 0).
    + destruct (run YieldExit types no e1 mem) as [[vs m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in E; try discriminate.
      rewrite (Hrun YieldExit types no e1 e2 mem vs m' H Hno Ebr); cbn [bind_execution].
      destruct (runtime_arguments_check _ _ _); cbn [bind_execution] in E |- *; [|discriminate].
      destruct (bind_runtime_values e1 results vs) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
      inversion E; subst l1 final.
      destruct (bind_runtime_values_agree_returned _ _ _ _ _ _ H Hres Eb) as [n2 [Eb2 Hn]].
      rewrite Eb2; cbn [bind_execution]; exists n2; auto.
    + destruct (run YieldExit types yes e1 mem) as [[vs m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in E; try discriminate.
      rewrite (Hrun YieldExit types yes e1 e2 mem vs m' H Hyes Ebr); cbn [bind_execution].
      destruct (runtime_arguments_check _ _ _); cbn [bind_execution] in E |- *; [|discriminate].
      destruct (bind_runtime_values e1 results vs) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
      inversion E; subst l1 final.
      destruct (bind_runtime_values_agree_returned _ _ _ _ _ _ H Hres Eb) as [n2 [Eb2 Hn]].
      rewrite Eb2; cbn [bind_execution]; exists n2; auto.
  - repeat rewrite Bool.andb_true_iff in Hd; destruct Hd as [[[[[[[Hlo Hhi] Hst] Hiv] Hargs] Hinit] Hres] Hbody].
    rewrite <- (lookup_scalar_agree _ _ _ _ H (negb_true_false _ Hlo)),
            <- (lookup_scalar_agree _ _ _ _ H (negb_true_false _ Hhi)),
            <- (lookup_scalar_agree _ _ _ _ H (negb_true_false _ Hst)),
            <- (lookup_bindings_agree _ _ _ _ H Hinit).
    destruct (lookup_scalar e1 lower) as [lo|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar e1 upper) as [hi|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar e1 step) as [delta|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_bindings e1 initial) as [vals|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in E |- *.
    destruct (scalar_arguments_check _ _ _ && runtime_arguments_check _ _ _); [|discriminate].
    destruct lo, hi, delta; try discriminate.
    cbv zeta in E |- *.
    destruct (0 <? signed_bits iw Index bits1); [|discriminate].
    match type of E with
    | context [run_typed_for fuel iw (runtime_arguments_check iw types) ?b1
                 (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) vals mem] =>
      destruct (run_typed_for fuel iw (runtime_arguments_check iw types) b1
        (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) vals mem)
        as [[out m']|r| |r|r] eqn:Efor; cbn [bind_execution] in E; try discriminate
    end.
    match goal with
    | |- context [run_typed_for fuel iw (runtime_arguments_check iw types) ?b2
                    (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) vals mem] =>
      assert (Efor2 : run_typed_for fuel iw (runtime_arguments_check iw types) b2
        (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) vals mem = Returned (out, m'))
    end.
    { eapply run_typed_for_transport_pointwise; [|exact Efor].
      intros i carried cur [vs nxt] Hstep.
      destruct (bind_runtime_values e1 (induction :: arguments) (ScalarBinding (make_bits iw Index i) :: carried))
        as [loc1|r| |r|r] eqn:Eb1; cbn [bind_execution] in Hstep; try discriminate.
      assert (Hia : ids_disjoint_from avoid (induction :: arguments) = true).
      { unfold ids_disjoint_from in Hargs |- *; cbn [forallb]; rewrite Hiv, Hargs; reflexivity. }
      destruct (bind_runtime_values_agree_returned _ _ _ _ _ _ H Hia Eb1) as [loc2 [Eb2 Hloc]].
      rewrite Eb2; cbn [bind_execution]; eapply Hrun; eassumption. }
    rewrite Efor2; cbn [bind_execution].
    destruct (bind_runtime_values e1 results out) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    inversion E; subst l1 final.
    destruct (bind_runtime_values_agree_returned _ _ _ _ _ _ H Hres Eb) as [n2 [Eb2 Hn]].
    rewrite Eb2; cbn [bind_execution]; exists n2; auto.
  - apply Bool.andb_true_iff in Hd as [Hr Hops].
    rewrite <- (lookup_bindings_agree _ _ _ _ H Hops).
    destruct (lookup_bindings e1 operands) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_floating_in _ _ _ _) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh e1 result v) as [n1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    inversion E; subst l1 final.
    destruct (bind_fresh_agree_returned _ _ _ _ _ _ H (negb_true_false _ Hr) Eb) as [n2 [Eb2 Hn]].
    rewrite Eb2; cbn [bind_execution]; exists n2; auto.
Qed.

Theorem eval_region_env_agree : forall fuel avoid iw cfg context expected types region e1 e2 mem out final,
  envs_agree_outside avoid e1 e2 ->
  region_disjoint_from avoid region = true ->
  eval_region_in_context fuel iw cfg context expected types region e1 mem = Returned (out, final) ->
  eval_region_in_context fuel iw cfg context expected types region e2 mem = Returned (out, final).
Proof.
  induction fuel as [|fuel IH]; intros avoid iw cfg context expected types region e1 e2 mem out final H Hd E;
    cbn [eval_region_in_context] in E |- *;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
  destruct region as [kind ids|inst next]; cbn [region_disjoint_from] in Hd.
  - destruct (exit_eqb kind expected); [|discriminate].
    rewrite <- (lookup_bindings_agree _ _ _ _ H Hd); exact E.
  - apply Bool.andb_true_iff in Hd as [Hinst Hnext].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) inst e1 mem)
      as [[l1 m1]|r| |r|r] eqn:Einst; cbn [bind_execution] in E; try discriminate.
    destruct (eval_instruction_env_agree avoid iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      inst e1 e2 mem l1 m1 H Hinst
      (fun exp ts reg a b m o m' Ha Hr Er => IH avoid iw cfg context exp ts reg a b m o m' Ha Hr Er)
      Einst) as [l2 [Einst2 Hl]].
    rewrite Einst2; cbn [bind_execution]; eapply IH; eassumption.
Qed.

Lemma eval_region_env_agree_joint : forall avoid iw cfg context expected types region e1 e2 mem f1 f2 out1 final1 out2 final2,
  envs_agree_outside avoid e1 e2 ->
  region_disjoint_from avoid region = true ->
  eval_region_in_context f1 iw cfg context expected types region e1 mem = Returned (out1, final1) ->
  eval_region_in_context f2 iw cfg context expected types region e2 mem = Returned (out2, final2) ->
  out1 = out2 /\ final1 = final2.
Proof.
  intros avoid iw cfg context expected types region e1 e2 mem f1 f2 out1 final1 out2 final2 H Hd E1 E2.
  pose proof (eval_region_env_agree f1 avoid iw cfg context expected types region e1 e2 mem out1 final1 H Hd E1) as E1'.
  eapply completed_region_unique; [exact E1' | exact E2].
Qed.

Lemma lookup_bindings_preserved : forall ids e1 e2 vals,
  existing_bindings_preserved e1 e2 ->
  lookup_bindings e1 ids = Returned vals ->
  lookup_bindings e2 ids = Returned vals.
Proof.
  induction ids as [|id rest IH]; intros e1 e2 vals H E; cbn [lookup_bindings] in E |- *; [exact E|].
  destruct (e1 id) as [v|] eqn:Ev; [|discriminate].
  rewrite (H id v Ev).
  destruct (lookup_bindings e1 rest) as [tail|r| |r|r] eqn:Et; cbn [bind_execution] in E; try discriminate.
  rewrite (IH e1 e2 tail H Et); exact E.
Qed.

(** ** 4. Core loop upper-bound narrowing lemma *)

Lemma run_typed_for_noop_suffix : forall f1 iw types body iv upper step values memory out final,
  0 < step ->
  (forall i vals m nv nm, iv <= i < upper -> body i vals m = Returned (nv, nm) -> nv = vals /\ nm = m) ->
  run_runtime_for f1 iw types body iv upper step values memory = Returned (out, final) ->
  out = values /\ final = memory.
Proof.
  induction f1 as [|f1 IH]; intros iw types body iv upper step values memory out final Hstep Hnoop H;
    cbn [run_runtime_for run_typed_for] in H; destruct (iv <? upper) eqn:Elt.
  - discriminate.
  - inversion H; auto.
  - apply Z.ltb_lt in Elt.
    destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
    unfold check_typed_region_result in H.
    destruct (body iv values memory) as [[nv nm]|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    destruct (Hnoop iv values memory nv nm ltac:(lia) Eb) as [-> ->].
    destruct (runtime_arguments_check iw types values); cbn [bind_execution] in H; [|discriminate].
    eapply (IH iw types body (iv + step) upper step values memory out final Hstep _ H).
    Unshelve. intros i vals m n1 n2 Hi Hb; exact (Hnoop i vals m n1 n2 ltac:(lia) Hb).
  - inversion H; auto.
Qed.

Theorem run_typed_for_narrow_upper_joint : forall f1 f2 iw types src_body cand_body
    iv hi B step values memory out1 mem1 out2 mem2,
  0 < step ->
  (forall i vals m v1 m1 v2 m2,
    iv <= i < hi -> i < B ->
    src_body i vals m = Returned (v1, m1) ->
    cand_body i vals m = Returned (v2, m2) ->
    v1 = v2 /\ m1 = m2) ->
  (forall i vals m v1 m1,
    iv <= i < hi -> B <= i ->
    src_body i vals m = Returned (v1, m1) ->
    v1 = vals /\ m1 = m) ->
  run_runtime_for f1 iw types src_body iv hi step values memory = Returned (out1, mem1) ->
  run_runtime_for f2 iw types cand_body iv (Z.min hi B) step values memory = Returned (out2, mem2) ->
  out1 = out2 /\ mem1 = mem2.
Proof.
  induction f1 as [|f1 IH]; intros f2 iw types src_body cand_body iv hi B step values memory out1 mem1 out2 mem2
    Hstep Hactive Hnoop H1 H2.
  - destruct (iv <? Z.min hi B) eqn:Emin.
    + apply Z.ltb_lt in Emin.
      cbn [run_runtime_for run_typed_for] in H1; rewrite (proj2 (Z.ltb_lt iv hi) ltac:(lia)) in H1; discriminate.
    + apply Z.ltb_ge in Emin.
      unfold run_runtime_for in H2; rewrite (run_typed_for_zero_iterations _ _ f2 iw cand_body iv (Z.min hi B) step values memory Emin) in H2.
      inversion H2; subst out2 mem2.
      destruct (Z_le_gt_dec hi iv) as [Hdone|Hrem].
      * unfold run_runtime_for in H1; rewrite (run_typed_for_zero_iterations _ _ 0 iw src_body iv hi step values memory Hdone) in H1.
        inversion H1; auto.
      * assert (HB : B <= iv) by lia.
        exact (run_typed_for_noop_suffix _ iw types src_body iv hi step values memory out1 mem1 Hstep
          (fun i vals m n1 n2 Hi Hb => Hnoop i vals m n1 n2 Hi ltac:(lia) Hb) H1).
  - destruct (iv <? Z.min hi B) eqn:Emin.
    + apply Z.ltb_lt in Emin.
      destruct f2 as [|f2]; cbn [run_runtime_for run_typed_for] in H2;
        rewrite (proj2 (Z.ltb_lt _ _) Emin) in H2; [discriminate|].
      cbn [run_runtime_for run_typed_for] in H1; rewrite (proj2 (Z.ltb_lt iv hi) ltac:(lia)) in H1.
      destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
      unfold check_typed_region_result in H1, H2.
      destruct (src_body iv values memory) as [[v1 m1]|r| |r|r] eqn:Eb1; cbn [bind_execution] in H1; try discriminate.
      destruct (cand_body iv values memory) as [[v2 m2]|r| |r|r] eqn:Eb2; cbn [bind_execution] in H2; try discriminate.
      destruct (Hactive iv values memory v1 m1 v2 m2 ltac:(lia) ltac:(lia) Eb1 Eb2) as [<- <-].
      destruct (runtime_arguments_check iw types v1); cbn [bind_execution] in H1, H2; [|discriminate].
      eapply (IH f2 iw types src_body cand_body (iv + step) hi B step v1 m1 out1 mem1 out2 mem2 Hstep _ _ H1 H2).
      Unshelve.
      * intros i vals m a1 b1 a2 b2 Hi HiB Ha Hb; exact (Hactive i vals m a1 b1 a2 b2 ltac:(lia) HiB Ha Hb).
      * intros i vals m a1 b1 Hi HiB Ha; exact (Hnoop i vals m a1 b1 ltac:(lia) HiB Ha).
    + apply Z.ltb_ge in Emin.
      unfold run_runtime_for in H2; rewrite (run_typed_for_zero_iterations _ _ f2 iw cand_body iv (Z.min hi B) step values memory Emin) in H2.
      inversion H2; subst out2 mem2.
      destruct (Z_le_gt_dec hi iv) as [Hdone|Hrem].
      * unfold run_runtime_for in H1; rewrite (run_typed_for_zero_iterations _ _ (S f1) iw src_body iv hi step values memory Hdone) in H1.
        inversion H1; auto.
      * assert (HB : B <= iv) by lia.
        exact (run_typed_for_noop_suffix _ iw types src_body iv hi step values memory out1 mem1 Hstep
          (fun i vals m n1 n2 Hi Hb => Hnoop i vals m n1 n2 Hi ltac:(lia) Hb) H1).
Qed.

(** ** 5. Decoded causal guard and prefix scalar evaluation *)

Definition op_const_one : scalar_operation :=
  {| scalar_instruction := Constant 1; scalar_operands := []; scalar_result := Index; scalar_properties := [] |}.
Definition op_index_add : scalar_operation :=
  {| scalar_instruction := Binary Add; scalar_operands := [Index; Index]; scalar_result := Index; scalar_properties := [] |}.
Definition op_index_slt : scalar_operation :=
  {| scalar_instruction := Compare SLt; scalar_operands := [Index; Index]; scalar_result := Integer W1; scalar_properties := [] |}.
Definition op_index_select : scalar_operation :=
  {| scalar_instruction := Select; scalar_operands := [Integer W1; Index; Index]; scalar_result := Index; scalar_properties := [] |}.

Definition decode_causal_cmp (iv : nat) (inst : structured_instruction)
    : option (nat * causal_guard_info) :=
  match inst with
  | ScalarInstruction cond
      {| scalar_instruction := Compare pred;
         scalar_operands := [Index; Index];
         scalar_result := Integer W1;
         scalar_properties := [] |}
      [lhs; rhs] =>
      match classify_causal_cmp iv pred lhs rhs with
      | Some info => Some (cond, info)
      | None => None
      end
  | _ => None
  end.

Lemma causal_cmp_eval_sound : forall iw cfg context fuel run iv cmp_inst cond info env_iter m env_cmp m' iv_val b_val,
  decode_causal_cmp iv cmp_inst = Some (cond, info) ->
  0 <= iv_val < scalar_half iw Index ->
  0 <= b_val < scalar_half iw Index ->
  env_iter iv = Some (ScalarBinding (Bits Index iv_val)) ->
  env_iter (guard_bound info) = Some (ScalarBinding (Bits Index b_val)) ->
  eval_instruction_in_context iw cfg context fuel run cmp_inst env_iter m = Returned (env_cmp, m') ->
  let B := if guard_inclusive info then b_val + 1 else b_val in
  m' = m /\
  existing_bindings_preserved env_iter env_cmp /\
  (forall other, other <> cond -> env_cmp other = env_iter other) /\
  exists c_bits,
    env_cmp cond = Some (ScalarBinding (Bits (Integer W1) c_bits)) /\
    value_well_formed iw (Bits (Integer W1) c_bits) /\
    (iv_val < B -> (c_bits =? 0) = negb (guard_then_active info)) /\
    (B <= iv_val -> (c_bits =? 0) = guard_then_active info).
Proof.
  intros iw cfg context fuel run iv cmp_inst cond info env_iter m env_cmp m' iv_val b_val
    Hdec Hiv Hb Eiv Eb Eeval.
  destruct cmp_inst as [res [opcode inputs output props] ops| | | | | | | | | | |];
    cbn [decode_causal_cmp] in Hdec; try discriminate.
  destruct opcode as [| |pred| | |]; try discriminate.
  destruct inputs as [|[|] [|[|] [|]]]; try discriminate.
  destruct output as [[| | | |]|]; try discriminate.
  destruct props; try discriminate.
  destruct ops as [|lhs [|rhs [|]]]; try discriminate.
  destruct (classify_causal_cmp iv pred lhs rhs) as [info0|] eqn:Hcls; [|discriminate].
  inversion Hdec; subst res info0; clear Hdec.
  unfold eval_instruction_in_context in Eeval.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Eeval; try discriminate.
  destruct (signed_bits_index_nonneg iw iv_val Hiv) as [Hiv_wf Hiv_sgn].
  destruct (signed_bits_index_nonneg iw b_val Hb) as [Hb_wf Hb_sgn].
  set (x := if Nat.eqb lhs iv then iv_val else b_val).
  set (y := if Nat.eqb lhs iv then b_val else iv_val).
  assert (Hcmp :
    lookup_scalars env_iter [lhs; rhs] = Returned [Bits Index x; Bits Index y] /\
    eval_scalar iw {| scalar_instruction := Compare pred; scalar_operands := [Index; Index];
                      scalar_result := Integer W1; scalar_properties := [] |}
      [Bits Index x; Bits Index y] = Returned (Bits (Integer W1) (if compare_bits iw Index pred x y then 1 else 0)) /\
    (iv_val < (if guard_inclusive info then b_val + 1 else b_val) -> compare_bits iw Index pred x y = guard_then_active info) /\
    ((if guard_inclusive info then b_val + 1 else b_val) <= iv_val -> compare_bits iw Index pred x y = negb (guard_then_active info))).
  { unfold classify_causal_cmp in Hcls; subst x y.
    destruct (Nat.eqb lhs iv) eqn:Elhs.
    - apply Nat.eqb_eq in Elhs; subst lhs.
      destruct (Nat.eqb rhs iv) eqn:Erhs; [discriminate|].
      destruct pred; try discriminate; inversion Hcls; subst info;
      cbn [guard_bound guard_inclusive guard_then_active] in Eb |- *;
      (split; [cbn [lookup_scalars]; rewrite Eiv, Eb; reflexivity|]);
      (split; [unfold eval_scalar; cbn [validate_scalar_operation scalar_shape_check properties_check literal_check
                 scalar_arguments_check scalar_operands scalar_type_eqb value_type andb];
               rewrite (proj2 (value_wfb_spec _ _) Hiv_wf), (proj2 (value_wfb_spec _ _) Hb_wf);
               cbn [andb bind_execution eval_scalar_payload scalar_instruction scalar_result value_type payload_of
                    eval_compare_payload pack_scalar make_bits];
               destruct (compare_bits _ _ _ _ _); reflexivity |]);
      cbn [compare_bits]; rewrite Hiv_sgn, Hb_sgn;
      split; intros Hord; first [apply Z.ltb_lt; lia | apply Z.leb_le; lia | apply Z.ltb_ge; lia | apply Z.leb_gt; lia].
    - destruct (Nat.eqb rhs iv) eqn:Erhs; [|discriminate].
      apply Nat.eqb_eq in Erhs; subst rhs.
      destruct pred; try discriminate; inversion Hcls; subst info;
      cbn [guard_bound guard_inclusive guard_then_active] in Eb |- *;
      (split; [cbn [lookup_scalars]; rewrite Eb, Eiv; reflexivity|]);
      (split; [unfold eval_scalar; cbn [validate_scalar_operation scalar_shape_check properties_check literal_check
                 scalar_arguments_check scalar_operands scalar_type_eqb value_type andb];
               rewrite (proj2 (value_wfb_spec _ _) Hb_wf), (proj2 (value_wfb_spec _ _) Hiv_wf);
               cbn [andb bind_execution eval_scalar_payload scalar_instruction scalar_result value_type payload_of
                    eval_compare_payload pack_scalar make_bits];
               destruct (compare_bits _ _ _ _ _); reflexivity |]);
      cbn [compare_bits]; rewrite Hb_sgn, Hiv_sgn;
      split; intros Hord; first [apply Z.ltb_lt; lia | apply Z.leb_le; lia | apply Z.ltb_ge; lia | apply Z.leb_gt; lia]. }
  set (bv := compare_bits iw Index pred x y) in *.
  destruct Hcmp as [Elookup [Escalar [Hact Hinact]]].
  rewrite Elookup in Eeval; cbn [bind_execution] in Eeval.
  rewrite Escalar in Eeval; cbn [bind_execution] in Eeval.
  destruct (bind_fresh env_iter cond (ScalarBinding (Bits (Integer W1) (if bv then 1 else 0))))
    as [nxt|r| |r|r] eqn:Ebind; cbn [bind_execution] in Eeval; try discriminate.
  inversion Eeval; subst nxt m'.
  split; [reflexivity|]; split; [eapply bind_fresh_preserves_existing; exact Ebind|];
  split; [intros other Hne; eapply bind_fresh_frame; [exact Ebind | exact Hne]|].
  exists (if bv then 1 else 0).
  split; [eapply bind_fresh_lookup; exact Ebind|];
  split; [destruct bv; cbn; lia|];
  split; [intros Hlt; rewrite (Hact Hlt); destruct (guard_then_active info); reflexivity
        | intros Hge; rewrite (Hinact Hge); destruct (guard_then_active info); reflexivity].
Qed.

Lemma eval_const_one_sound : forall iw cfg context fuel run c1 env m local m',
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction c1 op_const_one []) env m = Returned (local, m') ->
  m' = m /\
  local c1 = Some (ScalarBinding (Bits Index 1)) /\
  (forall other, other <> c1 -> local other = env other) /\
  existing_bindings_preserved env local.
Proof.
  intros iw cfg context fuel run c1 env m local m' E.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  assert (Hsc : eval_scalar iw op_const_one [] = Returned (Bits Index 1)) by (destruct iw; reflexivity).
  cbn [lookup_scalars bind_execution] in E; rewrite Hsc in E; cbn [bind_execution] in E.
  destruct (bind_fresh env c1 (ScalarBinding (Bits Index 1))) as [nxt|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
  inversion E; subst nxt m'; split; [reflexivity|]; split; [|split].
  - eapply bind_fresh_lookup; exact Eb.
  - intros other Hne; eapply bind_fresh_frame; eassumption.
  - eapply bind_fresh_preserves_existing; exact Eb.
Qed.

Lemma eval_index_add_sound : forall iw cfg context fuel run res a b x y env m local m',
  0 <= x < scalar_half iw Index ->
  0 <= y < scalar_half iw Index ->
  x + y < scalar_half iw Index ->
  env a = Some (ScalarBinding (Bits Index x)) ->
  env b = Some (ScalarBinding (Bits Index y)) ->
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction res op_index_add [a; b]) env m = Returned (local, m') ->
  m' = m /\
  local res = Some (ScalarBinding (Bits Index (x + y))) /\
  (forall other, other <> res -> local other = env other) /\
  existing_bindings_preserved env local.
Proof.
  intros iw cfg context fuel run res a b x y env m local m' Hx Hy Hxy Ea Eb E.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  cbn [lookup_scalars] in E; rewrite Ea, Eb in E; cbn [bind_execution] in E.
  destruct (signed_bits_index_nonneg iw x Hx) as [Hxwf _].
  destruct (signed_bits_index_nonneg iw y Hy) as [Hywf _].
  destruct (signed_bits_index_nonneg iw (x + y) ltac:(lia)) as [Hxywf _].
  assert (Hsc : eval_scalar iw op_index_add [Bits Index x; Bits Index y] = Returned (Bits Index (x + y))).
  { unfold eval_scalar, op_index_add; cbn [validate_scalar_operation scalar_shape_check properties_check literal_check
      scalar_arguments_check scalar_operands scalar_type_eqb value_type andb].
    rewrite (proj2 (value_wfb_spec _ _) Hxwf), (proj2 (value_wfb_spec _ _) Hywf).
    cbn [andb bind_execution eval_scalar_payload scalar_instruction scalar_result payload_of
         eval_binary_payload]; unfold pack_scalar, make_bits.
    rewrite (normalize_bits_small iw Index (x + y) Hxywf); reflexivity. }
  rewrite Hsc in E; cbn [bind_execution] in E.
  destruct (bind_fresh env res (ScalarBinding (Bits Index (x + y)))) as [nxt|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
  inversion E; subst nxt m'; split; [reflexivity|]; split; [|split].
  - eapply bind_fresh_lookup; exact Ebind.
  - intros other Hne; eapply bind_fresh_frame; eassumption.
  - eapply bind_fresh_preserves_existing; exact Ebind.
Qed.

Lemma eval_index_slt_sound : forall iw cfg context fuel run res a b x y env m local m',
  0 <= x < scalar_half iw Index ->
  0 <= y < scalar_half iw Index ->
  env a = Some (ScalarBinding (Bits Index x)) ->
  env b = Some (ScalarBinding (Bits Index y)) ->
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction res op_index_slt [a; b]) env m = Returned (local, m') ->
  m' = m /\
  local res = Some (ScalarBinding (Bits (Integer W1) (if x <? y then 1 else 0))) /\
  (forall other, other <> res -> local other = env other) /\
  existing_bindings_preserved env local.
Proof.
  intros iw cfg context fuel run res a b x y env m local m' Hx Hy Ea Eb E.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  cbn [lookup_scalars] in E; rewrite Ea, Eb in E; cbn [bind_execution] in E.
  destruct (signed_bits_index_nonneg iw x Hx) as [Hxwf Hxs].
  destruct (signed_bits_index_nonneg iw y Hy) as [Hywf Hys].
  assert (Hsc : eval_scalar iw op_index_slt [Bits Index x; Bits Index y] =
    Returned (Bits (Integer W1) (if x <? y then 1 else 0))).
  { unfold eval_scalar, op_index_slt; cbn [validate_scalar_operation scalar_shape_check properties_check literal_check
      scalar_arguments_check scalar_operands scalar_type_eqb value_type andb].
    rewrite (proj2 (value_wfb_spec _ _) Hxwf), (proj2 (value_wfb_spec _ _) Hywf).
    cbn [andb bind_execution eval_scalar_payload scalar_instruction scalar_result value_type payload_of
         eval_compare_payload compare_bits pack_scalar make_bits].
    rewrite Hxs, Hys; destruct (x <? y); reflexivity. }
  rewrite Hsc in E; cbn [bind_execution] in E.
  destruct (bind_fresh env res (ScalarBinding (Bits (Integer W1) (if x <? y then 1 else 0))))
    as [nxt|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
  inversion E; subst nxt m'; split; [reflexivity|]; split; [|split].
  - eapply bind_fresh_lookup; exact Ebind.
  - intros other Hne; eapply bind_fresh_frame; eassumption.
  - eapply bind_fresh_preserves_existing; exact Ebind.
Qed.

Lemma eval_index_select_min_sound : forall iw cfg context fuel run res p a b x y env m local m',
  0 <= x < scalar_half iw Index ->
  0 <= y < scalar_half iw Index ->
  env p = Some (ScalarBinding (Bits (Integer W1) (if x <? y then 1 else 0))) ->
  env a = Some (ScalarBinding (Bits Index x)) ->
  env b = Some (ScalarBinding (Bits Index y)) ->
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction res op_index_select [p; a; b]) env m = Returned (local, m') ->
  m' = m /\
  local res = Some (ScalarBinding (Bits Index (Z.min x y))) /\
  (forall other, other <> res -> local other = env other) /\
  existing_bindings_preserved env local.
Proof.
  intros iw cfg context fuel run res p a b x y env m local m' Hx Hy Ep Ea Eb E.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  cbn [lookup_scalars] in E; rewrite Ep, Ea, Eb in E; cbn [bind_execution] in E.
  destruct (signed_bits_index_nonneg iw x Hx) as [Hxwf _].
  destruct (signed_bits_index_nonneg iw y Hy) as [Hywf _].
  assert (Hsc : eval_scalar iw op_index_select
    [Bits (Integer W1) (if x <? y then 1 else 0); Bits Index x; Bits Index y] =
    Returned (Bits Index (Z.min x y))).
  { unfold eval_scalar, op_index_select; cbn [validate_scalar_operation scalar_shape_check properties_check literal_check
      scalar_arguments_check scalar_operands scalar_type_eqb integer_width_eqb value_type andb].
    assert (Hcwf : value_well_formed iw (Bits (Integer W1) (if x <? y then 1 else 0))) by (destruct (x <? y); cbn; lia).
    rewrite (proj2 (value_wfb_spec _ _) Hcwf), (proj2 (value_wfb_spec _ _) Hxwf), (proj2 (value_wfb_spec _ _) Hywf).
    cbn [andb bind_execution eval_scalar_payload scalar_instruction scalar_result payload_of
         eval_select_payload]; unfold pack_scalar, make_bits.
    destruct (x <? y) eqn:Elt; cbn [Z.eqb].
    - apply Z.ltb_lt in Elt; rewrite Z.min_l by lia; rewrite (normalize_bits_small iw Index x Hxwf); reflexivity.
    - apply Z.ltb_ge in Elt; rewrite Z.min_r by lia; rewrite (normalize_bits_small iw Index y Hywf); reflexivity. }
  rewrite Hsc in E; cbn [bind_execution] in E.
  destruct (bind_fresh env res (ScalarBinding (Bits Index (Z.min x y))))
    as [nxt|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
  inversion E; subst nxt m'; split; [reflexivity|]; split; [|split].
  - eapply bind_fresh_lookup; exact Ebind.
  - intros other Hne; eapply bind_fresh_frame; eassumption.
  - eapply bind_fresh_preserves_existing; exact Ebind.
Qed.

(** ** 6. Unified local causal loop narrowing theorem *)

Lemma narrow_causal_local_core_joint :
  forall iw cfg context expected out_types
    lo hi hi_new step iv args init results types
    cmp_inst cond info if_res yes no active_body following
    prefix_ids env env_cand mem f1 f2 out1 final1 out2 final2
    lo_val hi_val b_val,
  let B_val := if guard_inclusive info then b_val + 1 else b_val in
  check_execution_context iw context = Returned tt ->
  envs_agree_outside (in_nat_listb prefix_ids) env env_cand ->
  0 <= lo_val < scalar_half iw Index ->
  0 <= hi_val < scalar_half iw Index ->
  0 <= b_val < scalar_half iw Index ->
  (guard_inclusive info = true -> b_val + 1 < scalar_half iw Index) ->
  env lo = Some (ScalarBinding (Bits Index lo_val)) ->
  env hi = Some (ScalarBinding (Bits Index hi_val)) ->
  env (guard_bound info) = Some (ScalarBinding (Bits Index b_val)) ->
  env_cand hi_new = Some (ScalarBinding (Bits Index (Z.min hi_val B_val))) ->
  decode_causal_cmp iv cmp_inst = Some (cond, info) ->
  active_body = (if guard_then_active info then yes else no) ->
  (if guard_then_active info then no else yes) = RegionEnd YieldExit args ->
  ids_disjoint_from (in_nat_listb prefix_ids) (lo :: step :: iv :: args ++ init ++ results) = true ->
  region_disjoint_from (in_nat_listb (cond :: prefix_ids)) active_body = true ->
  region_disjoint_from (in_nat_listb prefix_ids) following = true ->
  eval_region_in_context f1 iw cfg context expected out_types
    (RegionDo (ForInstruction lo hi step iv args init results types
      (RegionDo cmp_inst (RegionDo (IfInstruction cond if_res types yes no) (RegionEnd YieldExit if_res))))
      following) env mem = Returned (out1, final1) ->
  eval_region_in_context f2 iw cfg context expected out_types
    (RegionDo (ForInstruction lo hi_new step iv args init results types active_body)
      following) env_cand mem = Returned (out2, final2) ->
  out1 = out2 /\ final1 = final2.
Proof.
  intros iw cfg context expected out_types
    lo hi hi_new step iv args init results types
    cmp_inst cond info if_res yes no active_body following
    prefix_ids env env_cand mem f1 f2 out1 final1 out2 final2
    lo_val hi_val b_val B_val
    Hctx Hagree Hlo Hhi Hb Hb_inc Elo Ehi Eb Ehi_new Hcmp Hact Hnoop Hids Hbody_disj Hfol_disj E1 E2.
  destruct f1 as [|f1]; cbn [eval_region_in_context] in E1; rewrite Hctx in E1; cbn [bind_execution] in E1; [discriminate|].
  destruct f2 as [|f2]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
    (ForInstruction lo hi step iv args init results types
      (RegionDo cmp_inst (RegionDo (IfInstruction cond if_res types yes no) (RegionEnd YieldExit if_res)))) env mem)
    as [[local1 m1]|r| |r|r] eqn:Efor1; cbn [bind_execution] in E1; try discriminate.
  destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
    (ForInstruction lo hi_new step iv args init results types active_body) env_cand mem)
    as [[local2 m2]|r| |r|r] eqn:Efor2; cbn [bind_execution] in E2; try discriminate.
  cbn [ids_disjoint_from forallb] in Hids; repeat rewrite Bool.andb_true_iff in Hids.
  destruct Hids as [Hlo_d [Hst_d [Hiv_d Hrest_d]]].
  rewrite !forallb_app, !Bool.andb_true_iff in Hrest_d.
  destruct Hrest_d as [Hargs_d [Hinit_d Hres_d]].
  assert (Hstep_init : exists step_bits init_vals,
    env step = Some (ScalarBinding (Bits Index step_bits)) /\
    0 < signed_bits iw Index step_bits /\
    lookup_bindings env init = Returned init_vals).
  { unfold eval_instruction_in_context in Efor1; rewrite Hctx in Efor1; cbn [bind_execution] in Efor1.
    unfold lookup_scalar in Efor1; rewrite Elo, Ehi in Efor1; cbn [bind_execution] in Efor1.
    destruct (env step) as [[sv| | |]|] eqn:Est; cbn [bind_execution] in Efor1; try discriminate.
    destruct (lookup_bindings env init) as [ivs|r| |r|r] eqn:Einit; cbn [bind_execution] in Efor1; try discriminate.
    destruct (Nat.eqb _ _ && Nat.eqb _ _); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in Efor1.
    destruct (scalar_arguments_check _ _ _ && runtime_arguments_check _ _ _) eqn:Hchk; [|discriminate].
    destruct sv as [st sb|st]; try discriminate.
    destruct st; [cbn in Hchk; rewrite !Bool.andb_false_r in Hchk; discriminate|].
    destruct (0 <? signed_bits iw Index sb) eqn:Hpos; [|discriminate].
    apply Z.ltb_lt in Hpos; exists sb, ivs; auto. }
  destruct Hstep_init as [step_bits [init_vals [Estep [Hstep_pos Einit]]]].
  assert (Elo2 : env_cand lo = Some (ScalarBinding (Bits Index lo_val)))
    by (rewrite <- (Hagree lo (negb_true_false _ Hlo_d)); exact Elo).
  assert (Estep2 : env_cand step = Some (ScalarBinding (Bits Index step_bits)))
    by (rewrite <- (Hagree step (negb_true_false _ Hst_d)); exact Estep).
  assert (Einit2 : lookup_bindings env_cand init = Returned init_vals)
    by (rewrite <- (lookup_bindings_agree _ _ _ _ Hagree Hinit_d); exact Einit).
  destruct (actual_loop_runtime_result f1 iw cfg context lo hi step iv args init results types _
    env mem local1 m1 lo_val hi_val step_bits init_vals Hctx Elo Ehi Estep Einit Efor1)
    as [loop_out1 [Hrun1 Hbind1]].
  destruct (actual_loop_runtime_result f2 iw cfg context lo hi_new step iv args init results types active_body
    env_cand mem local2 m2 lo_val (Z.min hi_val B_val) step_bits init_vals Hctx Elo2 Ehi_new Estep2 Einit2 Efor2)
    as [loop_out2 [Hrun2 Hbind2]].
  assert (HB_range : 0 <= B_val < scalar_half iw Index).
  { unfold B_val; destruct (guard_inclusive info) eqn:Einc; [specialize (Hb_inc eq_refl); lia | lia]. }
  rewrite (proj2 (signed_bits_index_nonneg iw lo_val Hlo)) in Hrun1, Hrun2.
  rewrite (proj2 (signed_bits_index_nonneg iw hi_val Hhi)) in Hrun1.
  rewrite (proj2 (signed_bits_index_nonneg iw (Z.min hi_val B_val) ltac:(lia))) in Hrun2.
  assert (Hloop_eq : loop_out1 = loop_out2 /\ m1 = m2).
  { eapply run_typed_for_narrow_upper_joint;
      [exact Hstep_pos | | | exact Hrun1 | exact Hrun2].
    - (* Active iteration: lo_val <= i < hi_val and i < B_val *)
      intros i vals cur v1 mm1 v2 mm2 Hi HiB Hs Hc.
      unfold ordinary_terminal_loop_body in Hs, Hc.
      destruct (bind_runtime_values env (iv :: args) (ScalarBinding (make_bits iw Index i) :: vals))
        as [iter1|r| |r|r] eqn:Eiter1; cbn [bind_execution] in Hs; try discriminate.
      destruct (bind_runtime_values env_cand (iv :: args) (ScalarBinding (make_bits iw Index i) :: vals))
        as [iter2|r| |r|r] eqn:Eiter2; cbn [bind_execution] in Hc; try discriminate.
      assert (Hiter_agree : envs_agree_outside (in_nat_listb prefix_ids) iter1 iter2).
      { assert (Hia : ids_disjoint_from (in_nat_listb prefix_ids) (iv :: args) = true)
          by (unfold ids_disjoint_from in Hargs_d |- *; cbn [forallb]; rewrite Hiv_d, Hargs_d; reflexivity).
        destruct (bind_runtime_values_agree_returned _ _ _ _ _ _ Hagree Hia Eiter1) as [iter2' [Eiter2' Ha]].
        rewrite Eiter2 in Eiter2'; inversion Eiter2'; subst iter2'; exact Ha. }
      destruct f1 as [|f1']; cbn [eval_region_in_context] in Hs; rewrite Hctx in Hs; cbn [bind_execution] in Hs; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f1' (eval_region_in_context f1' iw cfg context) cmp_inst iter1 cur)
        as [[env_cmp m_cmp]|r| |r|r] eqn:Ecmp; cbn [bind_execution] in Hs; try discriminate.
      assert (Eiter1_iv : iter1 iv = Some (ScalarBinding (Bits Index i))).
      { rewrite <- (make_bits_index_nonneg iw i ltac:(lia)); eapply bind_runtime_head_lookup; exact Eiter1. }
      assert (Eiter1_b : iter1 (guard_bound info) = Some (ScalarBinding (Bits Index b_val))).
      { eapply bind_runtime_values_preserves_existing; [exact Eiter1 | exact Eb]. }
      destruct (causal_cmp_eval_sound iw cfg context f1' (eval_region_in_context f1' iw cfg context)
        iv cmp_inst cond info iter1 cur env_cmp m_cmp i b_val Hcmp ltac:(lia) Hb Eiter1_iv Eiter1_b Ecmp)
        as [-> [Hcmp_pres [Hcmp_frame [c_bits [Ec_lookup [Ec_wf [Hc_act _]]]]]]].
      destruct f1' as [|f1'']; cbn [eval_region_in_context] in Hs; rewrite Hctx in Hs; cbn [bind_execution] in Hs; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f1'' (eval_region_in_context f1'' iw cfg context)
        (IfInstruction cond if_res types yes no) env_cmp cur)
        as [[env_if m_if]|r| |r|r] eqn:Eif; cbn [bind_execution] in Hs; try discriminate.
      unfold eval_instruction_in_context in Eif; rewrite Hctx in Eif; cbn [bind_execution] in Eif.
      unfold lookup_scalar in Eif; rewrite Ec_lookup in Eif; cbn [bind_execution] in Eif.
      unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Eif.
      cbn [scalar_arguments_check value_type scalar_type_eqb integer_width_eqb] in Eif.
      rewrite (proj2 (value_wfb_spec _ _) Ec_wf) in Eif; cbn [andb] in Eif.
      specialize (Hc_act HiB); rewrite Hc_act in Eif.
      assert (Henv_cmp_agree : envs_agree_outside (in_nat_listb (cond :: prefix_ids)) env_cmp iter2).
      { intros x Hx; cbn [in_nat_listb existsb] in Hx; apply Bool.orb_false_iff in Hx as [Hx_c Hx_p].
        apply Nat.eqb_neq in Hx_c; rewrite (Hcmp_frame x Hx_c); apply Hiter_agree; exact Hx_p. }
      assert (Hif_res : exists v_if,
        eval_region_in_context f1'' iw cfg context YieldExit types active_body env_cmp cur = Returned (v_if, m_if) /\
        bind_runtime_values env_cmp if_res v_if = Returned env_if).
      { destruct (guard_then_active info); subst active_body; cbn [negb] in Eif;
        unfold check_typed_region_result in Eif;
        match type of Eif with
        | context [eval_region_in_context f1'' iw cfg context YieldExit types ?br env_cmp cur] =>
            destruct (eval_region_in_context f1'' iw cfg context YieldExit types br env_cmp cur)
              as [[v_if m_br]|r| |r|r] eqn:Ebr; cbn [bind_execution] in Eif; try discriminate
        end;
        destruct (runtime_arguments_check iw types v_if); cbn [bind_execution] in Eif; try discriminate;
        destruct (bind_runtime_values env_cmp if_res v_if) as [nf|r| |r|r] eqn:Ebf; cbn [bind_execution] in Eif; try discriminate;
        inversion Eif; subst nf m_br; exists v_if; auto. }
      destruct Hif_res as [v_if [Eact_src Ebind_if]].
      destruct f1'' as [|f1''']; cbn [eval_region_in_context] in Hs; rewrite Hctx in Hs; cbn [bind_execution] in Hs; [discriminate|].
      cbn [exit_eqb] in Hs; unfold check_runtime_region_result, check_typed_region_result in Hs.
      rewrite (successful_runtime_results_readback _ _ _ _ Ebind_if) in Hs; cbn [bind_execution] in Hs.
      destruct (runtime_arguments_check iw types v_if); [|discriminate]; inversion Hs; subst v1 mm1.
      eapply eval_region_env_agree_joint; [exact Henv_cmp_agree | exact Hbody_disj | exact Eact_src | exact Hc].
    - (* Inactive iteration: lo_val <= i < hi_val and B_val <= i *)
      intros i vals cur v1 mm1 Hi HiB Hs.
      unfold ordinary_terminal_loop_body in Hs.
      destruct (bind_runtime_values env (iv :: args) (ScalarBinding (make_bits iw Index i) :: vals))
        as [iter1|r| |r|r] eqn:Eiter1; cbn [bind_execution] in Hs; try discriminate.
      destruct f1 as [|f1']; cbn [eval_region_in_context] in Hs; rewrite Hctx in Hs; cbn [bind_execution] in Hs; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f1' (eval_region_in_context f1' iw cfg context) cmp_inst iter1 cur)
        as [[env_cmp m_cmp]|r| |r|r] eqn:Ecmp; cbn [bind_execution] in Hs; try discriminate.
      assert (Eiter1_iv : iter1 iv = Some (ScalarBinding (Bits Index i))).
      { rewrite <- (make_bits_index_nonneg iw i ltac:(lia)); eapply bind_runtime_head_lookup; exact Eiter1. }
      assert (Eiter1_b : iter1 (guard_bound info) = Some (ScalarBinding (Bits Index b_val))).
      { eapply bind_runtime_values_preserves_existing; [exact Eiter1 | exact Eb]. }
      destruct (causal_cmp_eval_sound iw cfg context f1' (eval_region_in_context f1' iw cfg context)
        iv cmp_inst cond info iter1 cur env_cmp m_cmp i b_val Hcmp ltac:(lia) Hb Eiter1_iv Eiter1_b Ecmp)
        as [-> [Hcmp_pres [_ [c_bits [Ec_lookup [Ec_wf [_ Hc_inact]]]]]]].
      assert (Elookup_args : lookup_bindings env_cmp args = Returned vals).
      { cbn [bind_runtime_values] in Eiter1.
        destruct (bind_fresh env iv (ScalarBinding (make_bits iw Index i))) as [eiv|r| |r|r];
          cbn [bind_execution] in Eiter1; try discriminate.
        eapply lookup_bindings_preserved; [exact Hcmp_pres | eapply successful_runtime_results_readback; exact Eiter1]. }
      destruct f1' as [|f1'']; cbn [eval_region_in_context] in Hs; rewrite Hctx in Hs; cbn [bind_execution] in Hs; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f1'' (eval_region_in_context f1'' iw cfg context)
        (IfInstruction cond if_res types yes no) env_cmp cur)
        as [[env_if m_if]|r| |r|r] eqn:Eif; cbn [bind_execution] in Hs; try discriminate.
      unfold eval_instruction_in_context in Eif; rewrite Hctx in Eif; cbn [bind_execution] in Eif.
      unfold lookup_scalar in Eif; rewrite Ec_lookup in Eif; cbn [bind_execution] in Eif.
      unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Eif.
      cbn [scalar_arguments_check value_type scalar_type_eqb integer_width_eqb] in Eif.
      rewrite (proj2 (value_wfb_spec _ _) Ec_wf) in Eif; cbn [andb] in Eif.
      specialize (Hc_inact HiB); rewrite Hc_inact in Eif.
      assert (Enoop_if : m_if = cur /\ bind_runtime_values env_cmp if_res vals = Returned env_if).
      { destruct (guard_then_active info); [rewrite Hnoop in Eif | rewrite Hnoop in Eif];
        destruct f1'' as [|f1''']; cbn [eval_region_in_context] in Eif; rewrite Hctx in Eif;
        cbn [bind_execution exit_eqb] in Eif; try discriminate;
        unfold check_runtime_region_result, check_typed_region_result in Eif;
        rewrite Elookup_args in Eif; cbn [bind_execution] in Eif;
        destruct (runtime_arguments_check iw types vals) eqn:Ert; cbn [bind_execution] in Eif; try discriminate;
        rewrite Ert in Eif; cbn [bind_execution] in Eif;
        destruct (bind_runtime_values env_cmp if_res vals) as [nf|r| |r|r] eqn:Ebf;
        cbn [bind_execution] in Eif; try discriminate;
        inversion Eif; subst nf m_if; auto. }
      destruct Enoop_if as [-> Ebind_if].
      destruct f1'' as [|f1''']; cbn [eval_region_in_context] in Hs; rewrite Hctx in Hs; cbn [bind_execution] in Hs; [discriminate|].
      cbn [exit_eqb] in Hs; unfold check_runtime_region_result, check_typed_region_result in Hs.
      rewrite (successful_runtime_results_readback _ _ _ _ Ebind_if) in Hs; cbn [bind_execution] in Hs.
      destruct (runtime_arguments_check iw types vals); [|discriminate]; inversion Hs; auto. }
  destruct Hloop_eq as [<- <-].
  destruct (bind_runtime_values_agree_returned _ _ _ _ _ _ Hagree Hres_d Hbind1) as [local2' [Hbind2' Hloc_agree]].
  rewrite Hbind2 in Hbind2'; inversion Hbind2'; subst local2'.
  eapply eval_region_env_agree_joint; [exact Hloc_agree | exact Hfol_disj | exact E1 | exact E2].
Qed.

(** ** 7. Certificate record and decidable local + path checkers *)

Record narrow_causal_region_refinement (iw : index_width) (expected : region_exit)
    (facts : admission_facts) (types : list runtime_type)
    (source candidate : structured_region) := {
  narrow_causal_joint :
    forall cfg context base env memory first_fuel second_fuel out1 final1 out2 final2,
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types source env memory = Returned (out1, final1) ->
      eval_region_in_context second_fuel iw cfg context expected types candidate env memory = Returned (out2, final2) ->
      out1 = out2 /\ final1 = final2
}.

Definition lookup_index_fact (facts : admission_facts) (id : nat) : option (Z * Z) :=
  match admission_lookup facts id with
  | Some (AdmissionIndex lo hi) => Some (lo, hi)
  | _ => None
  end.

Lemma lookup_index_fact_models : forall iw cfg ctx base facts env id lo hi,
  admission_environment_models iw cfg ctx base facts env ->
  lookup_index_fact facts id = Some (lo, hi) ->
  hi <= scalar_half iw Index ->
  exists x, env id = Some (ScalarBinding (Bits Index x)) /\ 0 <= x < scalar_half iw Index /\ lo <= x < hi.
Proof.
  intros iw cfg ctx base facts env id lo hi Henv Elook Hhi.
  unfold lookup_index_fact in Elook; specialize (Henv id).
  destruct (admission_lookup facts id) as [f|]; [destruct f|]; try discriminate.
  inversion Elook; subst.
  destruct Henv as [binding [Eb [x [-> [Hwf Hrng]]]]].
  cbn [value_well_formed] in Hwf; exists x; repeat split; try assumption; lia.
Qed.

Definition scalar_op_eq_dec : forall a b : scalar_operation, {a = b} + {a <> b}.
Proof.
  intros [i1 o1 r1 p1] [i2 o2 r2 p2].
  assert (Hb : forall x y : binary_opcode, {x = y} + {x <> y}) by decide equality.
  assert (Hp : forall x y : integer_predicate, {x = y} + {x <> y}) by decide equality.
  assert (Hc : forall x y : cast_opcode, {x = y} + {x <> y}) by decide equality.
  assert (Hsc : forall x y : scalar_opcode, {x = y} + {x <> y}).
  { decide equality; try apply Z.eq_dec; try apply Strings.String.string_dec; auto. }
  assert (Hw : forall x y : integer_width, {x = y} + {x <> y}) by decide equality.
  assert (Ht : forall x y : scalar_type, {x = y} + {x <> y}) by decide equality.
  assert (Hpr : forall x y : scalar_property, {x = y} + {x <> y}).
  { decide equality; try apply Bool.bool_dec; try apply Strings.String.string_dec. }
  decide equality; try apply list_eq_dec; auto.
Defined.

Lemma region_disjoint_from_nil : forall r, region_disjoint_from (in_nat_listb []) r = true.
Proof.
  assert (Hboth : (forall r, region_disjoint_from (in_nat_listb []) r = true) /\
                  (forall i, instruction_disjoint_from (in_nat_listb []) i = true)).
  { split.
    - fix IHr 1; intros [k ids|i next]; cbn.
      + apply forallb_forall; intros; reflexivity.
      + apply Bool.andb_true_iff; split; [|apply IHr].
        revert i; fix IHi 1; intros []; cbn; repeat (apply Bool.andb_true_iff; split);
          try reflexivity; try (apply forallb_forall; intros []; reflexivity);
          try (apply forallb_forall; intros; reflexivity); apply IHr.
    - fix IHi 1; intros []; cbn; repeat (apply Bool.andb_true_iff; split);
        try reflexivity; try (apply forallb_forall; intros []; reflexivity);
        try (apply forallb_forall; intros; reflexivity);
        match goal with |- region_disjoint_from _ ?r = true =>
          revert r; fix IHr 1; intros [k ids|i next]; cbn;
          [apply forallb_forall; intros; reflexivity | apply Bool.andb_true_iff; split; [apply IHi | apply IHr]]
        end. }
  exact (proj1 Hboth).
Qed.

Definition certify_narrow_causal_local (iw : index_width) (expected : region_exit)
    (facts : admission_facts) (out_types : list runtime_type)
    (source candidate : structured_region)
    : option (narrow_causal_region_refinement iw expected facts out_types source candidate).
Proof.
  destruct source as [kind ids | for_inst following]; [exact None|].
  destruct for_inst as [| | | | | | | | |lo hi step iv args init results types body0| |];
    [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
  destruct body0 as [|cmp_inst tail0]; [exact None|].
  destruct tail0 as [|if0 tail1]; [exact None|].
  destruct if0 as [| | | | | | | |if_cond if_res if_types yes no| | |];
    [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None|exact None].
  destruct tail1 as [[] yield_ids|]; [|exact None|exact None].
  destruct (decode_causal_cmp iv cmp_inst) as [[cond info]|] eqn:Hcmp; [|exact None].
  destruct (Nat.eqb if_cond cond && list_equalb runtime_type_eqb if_types types &&
            list_equalb Nat.eqb yield_ids if_res &&
            structured_region_equalb (if guard_then_active info then no else yes) (RegionEnd YieldExit args)) eqn:Hguard;
    [|exact None].
  destruct (lookup_index_fact facts lo) as [[lo_lo lo_hi]|] eqn:Hlo_f; [|exact None].
  destruct (lookup_index_fact facts hi) as [[hi_lo hi_hi]|] eqn:Hhi_f; [|exact None].
  destruct (lookup_index_fact facts (guard_bound info)) as [[b_lo b_hi]|] eqn:Hb_f; [|exact None].
  destruct ((lo_hi <=? scalar_half iw Index) && (hi_hi <=? scalar_half iw Index)) eqn:Hlohi_b; [|exact None].
  destruct (guard_inclusive info) eqn:Hinc.
  - (* Inclusive: B = row + 1; requires b_hi < scalar_half iw Index *)
    destruct (b_hi <? scalar_half iw Index) eqn:Hb_half; [|exact None].
    (* Candidate starts with c1 = 1; b_id = row + c1 *)
    destruct candidate as [|inst_c1 rest1]; [exact None|].
    destruct inst_c1 as [c1 op1 ops1| | | | | | | | | | |];
      [|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None].
    destruct (scalar_op_eq_dec op1 op_const_one) as [->|]; [|exact None].
    destruct ops1; [|exact None].
    destruct rest1 as [|inst_add rest2]; [exact None|].
    destruct inst_add as [b_id op2 ops2| | | | | | | | | | |];
      [|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None].
    destruct (scalar_op_eq_dec op2 op_index_add) as [->|]; [|exact None].
    destruct (list_eq_dec Nat.eq_dec ops2 [guard_bound info; c1]) as [->|]; [|exact None].
    (* Branch on Mode 0 (cmpi slt + select + for) vs Mode 1 (for directly with b_id) *)
    destruct rest2 as [|inst3 rest3]; [exact None|].
    destruct inst3 as [cmp_hi op3 ops3| | | | | | | | |lo' hi' step' iv' args' init' results' types' body'| |];
      [|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
    + (* Mode 0 inclusive: cmp_hi = slt hi b_id; hi_clamped = select cmp_hi hi b_id; for *)
      destruct (scalar_op_eq_dec op3 op_index_slt) as [->|]; [|exact None].
      destruct (list_eq_dec Nat.eq_dec ops3 [hi; b_id]) as [->|]; [|exact None].
      destruct rest3 as [|inst4 rest4]; [exact None|].
      destruct inst4 as [hi_clamped op4 ops4| | | | | | | | | | |];
        [|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None].
      destruct (scalar_op_eq_dec op4 op_index_select) as [->|]; [|exact None].
      destruct (list_eq_dec Nat.eq_dec ops4 [cmp_hi; hi; b_id]) as [->|]; [|exact None].
      destruct rest4 as [|inst_for cand_following]; [exact None|].
      set (expected_for := ForInstruction lo hi_clamped step iv args init results types
                             (if guard_then_active info then yes else no)).
      destruct (structured_instruction_eq_dec inst_for expected_for) as [->|]; [|exact None].
      destruct (structured_region_eq_dec following cand_following) as [<-|]; [|exact None].
      set (pids := [c1; b_id; cmp_hi; hi_clamped]).
      destruct (ids_disjoint_from (in_nat_listb pids) (lo :: step :: iv :: args ++ init ++ results))
        eqn:Hids; [|exact None].
      destruct (region_disjoint_from (in_nat_listb (cond :: pids)) (if guard_then_active info then yes else no))
        eqn:Hbody_d; [|exact None].
      destruct (region_disjoint_from (in_nat_listb pids) following) eqn:Hfol_d; [|exact None].
      refine (Some {| narrow_causal_joint := _ |}).
      intros cfg context base env memory f1 f2 out1 final1 out2 final2 Hctx Henv _ E1 E2.
      repeat rewrite Bool.andb_true_iff in Hguard; destruct Hguard as [[[Hif_c Hif_t] Hy_id] Hnoop_eq].
      apply Nat.eqb_eq in Hif_c; subst if_cond.
      apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Hif_t; subst if_types.
      apply (list_equalb_spec _ _ Nat.eqb_eq) in Hy_id; subst yield_ids.
      apply structured_region_equalb_spec in Hnoop_eq.
      apply Bool.andb_true_iff in Hlohi_b as [Hlo_half Hhi_half]; apply Z.leb_le in Hlo_half, Hhi_half.
      apply Z.ltb_lt in Hb_half.
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hlo_f Hlo_half) as [lo_v [Elo [Hlo_r _]]].
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hhi_f Hhi_half) as [hi_v [Ehi [Hhi_r _]]].
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hb_f ltac:(lia)) as [b_v [Eb [Hb_r [_ Hb_lt]]]].
      destruct f2 as [|f2a]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
      destruct (eval_instruction_in_context _ _ _ _ _ (ScalarInstruction c1 op_const_one []) env memory)
        as [[env1 m1]|r| |r|r] eqn:Ec1; cbn [bind_execution] in E2; try discriminate.
      destruct (eval_const_one_sound _ _ _ _ _ _ _ _ _ _ Ec1) as [-> [Ec1_l [Ec1_f Ec1_p]]].
      destruct f2a as [|f2b]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
      destruct (eval_instruction_in_context _ _ _ _ _ (ScalarInstruction b_id op_index_add [guard_bound info; c1]) env1 memory)
        as [[env2 m2]|r| |r|r] eqn:Eadd; cbn [bind_execution] in E2; try discriminate.
      assert (H1_r : 0 <= 1 < scalar_half iw Index) by (pose proof (scalar_half_modulus_relation iw); lia).
      destruct (eval_index_add_sound _ _ _ _ _ _ _ _ b_v 1 env1 memory env2 m2 Hb_r H1_r ltac:(lia)
        (Ec1_p _ _ Eb) Ec1_l Eadd) as [-> [Eadd_l [Eadd_f Eadd_p]]].
      destruct f2b as [|f2c]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
      destruct (eval_instruction_in_context _ _ _ _ _ (ScalarInstruction cmp_hi op_index_slt [hi; b_id]) env2 memory)
        as [[env3 m3]|r| |r|r] eqn:Eslt; cbn [bind_execution] in E2; try discriminate.
      assert (Ehi2 : env2 hi = Some (ScalarBinding (Bits Index hi_v))) by (apply Eadd_p, Ec1_p; exact Ehi).
      destruct (eval_index_slt_sound _ _ _ _ _ _ _ _ hi_v (b_v + 1) env2 memory env3 m3 Hhi_r ltac:(lia)
        Ehi2 Eadd_l Eslt) as [-> [Eslt_l [Eslt_f Eslt_p]]].
      destruct f2c as [|f2d]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
      destruct (eval_instruction_in_context _ _ _ _ _ (ScalarInstruction hi_clamped op_index_select [cmp_hi; hi; b_id]) env3 memory)
        as [[env4 m4]|r| |r|r] eqn:Esel; cbn [bind_execution] in E2; try discriminate.
      destruct (eval_index_select_min_sound _ _ _ _ _ _ _ _ _ hi_v (b_v + 1) env3 memory env4 m4 Hhi_r ltac:(lia)
        Eslt_l (Eslt_p _ _ Ehi2) (Eslt_p _ _ Eadd_l) Esel) as [-> [Esel_l [Esel_f _]]].
      assert (Hagree : envs_agree_outside (in_nat_listb pids) env env4).
      { intros x Hx; unfold pids, in_nat_listb in Hx; cbn [existsb] in Hx; repeat rewrite Bool.orb_false_iff in Hx.
        destruct Hx as [H1 [H2 [H3 [H4 _]]]]; apply Nat.eqb_neq in H1, H2, H3, H4.
        rewrite (Esel_f x H4), (Eslt_f x H3), (Eadd_f x H2), (Ec1_f x H1); reflexivity. }
      eapply (narrow_causal_local_core_joint iw cfg context expected out_types
        lo hi hi_clamped step iv args init results types cmp_inst cond info if_res yes no
        (if guard_then_active info then yes else no) following pids env env4 memory f1 f2d out1 final1 out2 final2
        lo_v hi_v b_v Hctx Hagree Hlo_r Hhi_r Hb_r ltac:(intros _; lia) Elo Ehi Eb);
        try assumption; try reflexivity.
      rewrite Hinc; exact Esel_l.
    + (* Mode 1 inclusive: for directly with b_id; requires b_hi <= hi_lo *)
      destruct (b_hi <=? hi_lo) eqn:Hdirect; [|exact None].
      set (expected_for := ForInstruction lo b_id step iv args init results types
                             (if guard_then_active info then yes else no)).
      destruct (structured_instruction_eq_dec
        (ForInstruction lo' hi' step' iv' args' init' results' types' body') expected_for) as [Hfor_eq|]; [|exact None].
      rewrite Hfor_eq; clear Hfor_eq.
      destruct (structured_region_eq_dec following rest3) as [<-|]; [|exact None].
      set (pids := [c1; b_id]).
      destruct (ids_disjoint_from (in_nat_listb pids) (lo :: step :: iv :: args ++ init ++ results))
        eqn:Hids; [|exact None].
      destruct (region_disjoint_from (in_nat_listb (cond :: pids)) (if guard_then_active info then yes else no))
        eqn:Hbody_d; [|exact None].
      destruct (region_disjoint_from (in_nat_listb pids) following) eqn:Hfol_d; [|exact None].
      refine (Some {| narrow_causal_joint := _ |}).
      intros cfg context base env memory f1 f2 out1 final1 out2 final2 Hctx Henv _ E1 E2.
      repeat rewrite Bool.andb_true_iff in Hguard; destruct Hguard as [[[Hif_c Hif_t] Hy_id] Hnoop_eq].
      apply Nat.eqb_eq in Hif_c; subst if_cond.
      apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Hif_t; subst if_types.
      apply (list_equalb_spec _ _ Nat.eqb_eq) in Hy_id; subst yield_ids.
      apply structured_region_equalb_spec in Hnoop_eq.
      apply Bool.andb_true_iff in Hlohi_b as [Hlo_half Hhi_half]; apply Z.leb_le in Hlo_half, Hhi_half.
      apply Z.ltb_lt in Hb_half; apply Z.leb_le in Hdirect.
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hlo_f Hlo_half) as [lo_v [Elo [Hlo_r _]]].
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hhi_f Hhi_half) as [hi_v [Ehi [Hhi_r [Hhi_ge _]]]].
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hb_f ltac:(lia)) as [b_v [Eb [Hb_r [_ Hb_lt]]]].
      destruct f2 as [|f2a]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
      destruct (eval_instruction_in_context _ _ _ _ _ (ScalarInstruction c1 op_const_one []) env memory)
        as [[env1 m1]|r| |r|r] eqn:Ec1; cbn [bind_execution] in E2; try discriminate.
      destruct (eval_const_one_sound _ _ _ _ _ _ _ _ _ _ Ec1) as [-> [Ec1_l [Ec1_f Ec1_p]]].
      destruct f2a as [|f2b]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
      destruct (eval_instruction_in_context _ _ _ _ _ (ScalarInstruction b_id op_index_add [guard_bound info; c1]) env1 memory)
        as [[env2 m2]|r| |r|r] eqn:Eadd; cbn [bind_execution] in E2; try discriminate.
      assert (H1_r : 0 <= 1 < scalar_half iw Index) by (pose proof (scalar_half_modulus_relation iw); lia).
      destruct (eval_index_add_sound _ _ _ _ _ _ _ _ b_v 1 env1 memory env2 m2 Hb_r H1_r ltac:(lia)
        (Ec1_p _ _ Eb) Ec1_l Eadd) as [-> [Eadd_l [Eadd_f _]]].
      assert (Hagree : envs_agree_outside (in_nat_listb pids) env env2).
      { intros x Hx; unfold pids, in_nat_listb in Hx; cbn [existsb] in Hx; repeat rewrite Bool.orb_false_iff in Hx.
        destruct Hx as [H1 [H2 _]]; apply Nat.eqb_neq in H1, H2.
        rewrite (Eadd_f x H2), (Ec1_f x H1); reflexivity. }
      eapply (narrow_causal_local_core_joint iw cfg context expected out_types
        lo hi b_id step iv args init results types cmp_inst cond info if_res yes no
        (if guard_then_active info then yes else no) following pids env env2 memory f1 f2b out1 final1 out2 final2
        lo_v hi_v b_v Hctx Hagree Hlo_r Hhi_r Hb_r ltac:(intros _; lia) Elo Ehi Eb);
        try assumption; try reflexivity.
      rewrite Hinc, Z.min_r by lia; exact Eadd_l.
  - (* Strict: B = bound; requires b_hi <= scalar_half iw Index *)
    destruct (b_hi <=? scalar_half iw Index) eqn:Hb_half; [|exact None].
    destruct candidate as [|inst1 rest1]; [exact None|].
    destruct inst1 as [cmp_hi op1 ops1| | | | | | | | |lo' hi' step' iv' args' init' results' types' body'| |];
      [|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
    + (* Mode 0 strict: cmp_hi = slt hi bound; hi_clamped = select cmp_hi hi bound; for *)
      destruct (scalar_op_eq_dec op1 op_index_slt) as [->|]; [|exact None].
      destruct (list_eq_dec Nat.eq_dec ops1 [hi; guard_bound info]) as [->|]; [|exact None].
      destruct rest1 as [|inst2 rest2]; [exact None|].
      destruct inst2 as [hi_clamped op2 ops2| | | | | | | | | | |];
        [|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None].
      destruct (scalar_op_eq_dec op2 op_index_select) as [->|]; [|exact None].
      destruct (list_eq_dec Nat.eq_dec ops2 [cmp_hi; hi; guard_bound info]) as [->|]; [|exact None].
      destruct rest2 as [|inst_for cand_following]; [exact None|].
      set (expected_for := ForInstruction lo hi_clamped step iv args init results types
                             (if guard_then_active info then yes else no)).
      destruct (structured_instruction_eq_dec inst_for expected_for) as [->|]; [|exact None].
      destruct (structured_region_eq_dec following cand_following) as [<-|]; [|exact None].
      set (pids := [cmp_hi; hi_clamped]).
      destruct (ids_disjoint_from (in_nat_listb pids) (lo :: step :: iv :: args ++ init ++ results))
        eqn:Hids; [|exact None].
      destruct (region_disjoint_from (in_nat_listb (cond :: pids)) (if guard_then_active info then yes else no))
        eqn:Hbody_d; [|exact None].
      destruct (region_disjoint_from (in_nat_listb pids) following) eqn:Hfol_d; [|exact None].
      refine (Some {| narrow_causal_joint := _ |}).
      intros cfg context base env memory f1 f2 out1 final1 out2 final2 Hctx Henv _ E1 E2.
      repeat rewrite Bool.andb_true_iff in Hguard; destruct Hguard as [[[Hif_c Hif_t] Hy_id] Hnoop_eq].
      apply Nat.eqb_eq in Hif_c; subst if_cond.
      apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Hif_t; subst if_types.
      apply (list_equalb_spec _ _ Nat.eqb_eq) in Hy_id; subst yield_ids.
      apply structured_region_equalb_spec in Hnoop_eq.
      apply Bool.andb_true_iff in Hlohi_b as [Hlo_half Hhi_half]; apply Z.leb_le in Hlo_half, Hhi_half.
      apply Z.leb_le in Hb_half.
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hlo_f Hlo_half) as [lo_v [Elo [Hlo_r _]]].
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hhi_f Hhi_half) as [hi_v [Ehi [Hhi_r _]]].
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hb_f Hb_half) as [b_v [Eb [Hb_r _]]].
      destruct f2 as [|f2a]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
      destruct (eval_instruction_in_context _ _ _ _ _ (ScalarInstruction cmp_hi op_index_slt [hi; guard_bound info]) env memory)
        as [[env1 m1]|r| |r|r] eqn:Eslt; cbn [bind_execution] in E2; try discriminate.
      destruct (eval_index_slt_sound _ _ _ _ _ _ _ _ hi_v b_v env memory env1 m1 Hhi_r Hb_r Ehi Eb Eslt)
        as [-> [Eslt_l [Eslt_f Eslt_p]]].
      destruct f2a as [|f2b]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
      destruct (eval_instruction_in_context _ _ _ _ _ (ScalarInstruction hi_clamped op_index_select [cmp_hi; hi; guard_bound info]) env1 memory)
        as [[env2 m2]|r| |r|r] eqn:Esel; cbn [bind_execution] in E2; try discriminate.
      destruct (eval_index_select_min_sound _ _ _ _ _ _ _ _ _ hi_v b_v env1 memory env2 m2 Hhi_r Hb_r
        Eslt_l (Eslt_p _ _ Ehi) (Eslt_p _ _ Eb) Esel) as [-> [Esel_l [Esel_f _]]].
      assert (Hagree : envs_agree_outside (in_nat_listb pids) env env2).
      { intros x Hx; unfold pids, in_nat_listb in Hx; cbn [existsb] in Hx; repeat rewrite Bool.orb_false_iff in Hx.
        destruct Hx as [H1 [H2 _]]; apply Nat.eqb_neq in H1, H2.
        rewrite (Esel_f x H2), (Eslt_f x H1); reflexivity. }
      eapply (narrow_causal_local_core_joint iw cfg context expected out_types
        lo hi hi_clamped step iv args init results types cmp_inst cond info if_res yes no
        (if guard_then_active info then yes else no) following pids env env2 memory f1 f2b out1 final1 out2 final2
        lo_v hi_v b_v Hctx Hagree Hlo_r Hhi_r Hb_r ltac:(intro Hcontra; rewrite Hinc in Hcontra; discriminate) Elo Ehi Eb);
        try assumption; try reflexivity.
      rewrite Hinc; exact Esel_l.
    + (* Mode 1 strict: for directly with bound; requires bound = hi or b_hi - 1 <= hi_lo *)
      destruct (Nat.eqb (guard_bound info) hi || (b_hi - 1 <=? hi_lo))%bool eqn:Hdirect; [|exact None].
      set (expected_for := ForInstruction lo (guard_bound info) step iv args init results types
                             (if guard_then_active info then yes else no)).
      destruct (structured_instruction_eq_dec
        (ForInstruction lo' hi' step' iv' args' init' results' types' body') expected_for) as [Hfor_eq|]; [|exact None].
      rewrite Hfor_eq; clear Hfor_eq.
      destruct (structured_region_eq_dec following rest1) as [<-|]; [|exact None].
      destruct (region_disjoint_from (in_nat_listb [cond]) (if guard_then_active info then yes else no))
        eqn:Hbody_d; [|exact None].
      refine (Some {| narrow_causal_joint := _ |}).
      intros cfg context base env memory f1 f2 out1 final1 out2 final2 Hctx Henv _ E1 E2.
      repeat rewrite Bool.andb_true_iff in Hguard; destruct Hguard as [[[Hif_c Hif_t] Hy_id] Hnoop_eq].
      apply Nat.eqb_eq in Hif_c; subst if_cond.
      apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Hif_t; subst if_types.
      apply (list_equalb_spec _ _ Nat.eqb_eq) in Hy_id; subst yield_ids.
      apply structured_region_equalb_spec in Hnoop_eq.
      apply Bool.andb_true_iff in Hlohi_b as [Hlo_half Hhi_half]; apply Z.leb_le in Hlo_half, Hhi_half.
      apply Z.leb_le in Hb_half.
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hlo_f Hlo_half) as [lo_v [Elo [Hlo_r _]]].
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hhi_f Hhi_half) as [hi_v [Ehi [Hhi_r [Hhi_ge _]]]].
      destruct (lookup_index_fact_models _ _ _ _ _ _ _ _ _ Henv Hb_f Hb_half) as [b_v [Eb [Hb_r [_ Hb_lt]]]].
      assert (Hb_le_hi : b_v <= hi_v).
      { apply Bool.orb_true_iff in Hdirect as [Heq|Hle].
        - apply Nat.eqb_eq in Heq; rewrite Heq in Eb; rewrite Eb in Ehi; inversion Ehi; lia.
        - apply Z.leb_le in Hle; lia. }
      assert (Hids' : ids_disjoint_from (in_nat_listb []) (lo :: step :: iv :: args ++ init ++ results) = true).
      { unfold ids_disjoint_from; apply forallb_forall; intros; reflexivity. }
      assert (Hfol_d : region_disjoint_from (in_nat_listb []) following = true) by apply region_disjoint_from_nil.
      eapply (narrow_causal_local_core_joint iw cfg context expected out_types
        lo hi (guard_bound info) step iv args init results types cmp_inst cond info if_res yes no
        (if guard_then_active info then yes else no) following [] env env memory f1 f2 out1 final1 out2 final2
        lo_v hi_v b_v Hctx (fun _ _ => eq_refl) Hlo_r Hhi_r Hb_r ltac:(intro Hcontra; rewrite Hinc in Hcontra; discriminate) Elo Ehi Eb);
        try assumption; try reflexivity.
      rewrite Hinc, Z.min_r by lia; exact Eb.
Defined.

Definition narrow_causal_primitive_checker (iw : index_width) (facts : admission_facts)
    (instruction : structured_instruction)
    : option (contextual_instruction_admission iw (fun _ => True) facts instruction) :=
  match certify_registered_instruction default_admission_rules iw facts instruction with
  | Some checked => Some (lift_instruction_admission iw (fun _ => True) facts instruction checked)
  | None => None
  end.

Lemma void_for_stepped_initialized_joint_completion :
  forall first_fuel second_fuel iw (first second : typed_loop_body runtime_binding)
    lower upper step index memory out final other last (invariant : byte_memory -> Prop),
    0 < step ->
    (exists k, 0 <= k /\ index = lower + k * step) ->
    invariant memory ->
    (forall i current next written,
      lower <= i < upper ->
      (exists k, 0 <= k /\ i = lower + k * step) ->
      invariant current ->
      first i [] current = Returned (next, written) ->
      next = [] /\ invariant written) ->
    (forall i current first_out first_memory second_out second_memory,
      lower <= i < upper ->
      (exists k, 0 <= k /\ i = lower + k * step) ->
      invariant current ->
      first i [] current = Returned (first_out, first_memory) ->
      second i [] current = Returned (second_out, second_memory) ->
      first_out = second_out /\ first_memory = second_memory) ->
    run_runtime_for first_fuel iw [] first index upper step [] memory = Returned (out, final) ->
    run_runtime_for second_fuel iw [] second index upper step [] memory = Returned (other, last) ->
    out = other /\ final = last.
Proof.
  intros first_fuel; induction first_fuel as [|first_fuel IH];
    intros second_fuel iw first second lower upper step index memory out final other last invariant
      Hpos [k [Hk Hlo]] Hinv Hpres Hbodies First Second;
    unfold run_runtime_for in First, Second;
    destruct (index <? upper) eqn:Active.
  - cbn [run_typed_for] in First; rewrite Active in First; discriminate.
  - rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) 0 iw first index upper step [] memory (proj1 (Z.ltb_ge _ _) Active)) in First.
    rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) second_fuel iw second index upper step [] memory (proj1 (Z.ltb_ge _ _) Active)) in Second.
    injection First as <- <-; injection Second as <- <-; auto.
  - destruct second_fuel as [|second_fuel]; cbn [run_typed_for] in Second; rewrite Active in Second; [discriminate|].
    cbn [run_typed_for] in First; rewrite Active in First.
    destruct (signed_index_rangeb iw (index + step)); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in First, Second.
    destruct (first index [] memory) as [[next written]|r| |r|r] eqn:Head; cbn [bind_execution] in First; try discriminate.
    destruct (Hpres index memory next written ltac:(apply Z.ltb_lt in Active; nia) ltac:(exists k; split; assumption) Hinv Head) as [-> Written].
    cbn [runtime_arguments_check bind_execution] in First.
    destruct (second index [] memory) as [[after changed]|r| |r|r] eqn:Other; cbn [bind_execution] in Second; try discriminate.
    destruct (Hbodies index memory [] written after changed ltac:(apply Z.ltb_lt in Active; nia) ltac:(exists k; split; assumption) Hinv Head Other) as [<- <-].
    cbn [runtime_arguments_check bind_execution] in Second.
    eapply (IH second_fuel iw first second lower upper step (index + step) written out final other last invariant);
      try assumption; exists (k + 1); nia.
  - rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) (S first_fuel) iw first index upper step [] memory (proj1 (Z.ltb_ge _ _) Active)) in First.
    rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) second_fuel iw second index upper step [] memory (proj1 (Z.ltb_ge _ _) Active)) in Second.
    injection First as <- <-; injection Second as <- <-; auto.
Qed.

Fixpoint certify_narrow_causal_domain (iw : index_width) (expected : region_exit)
    (facts : admission_facts) (types : list runtime_type) (path : list nat)
    (source candidate : structured_region) {struct source}
    : option (narrow_causal_region_refinement iw expected facts types source candidate).
Proof.
  destruct path as [|position rest]; [exact None|].
  destruct position as [|position].
  - destruct rest as [|pos rest].
    + exact (certify_narrow_causal_local iw expected facts types source candidate).
    + destruct source as [|inst following]; [exact None|].
      destruct candidate as [|replaced next]; [exact None|].
      destruct inst as [| | | | | | | | |lo hi step iv args init res ltypes body| |];
        [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
      destruct args; [|exact None]; destruct init; [|exact None]; destruct res; [|exact None]; destruct ltypes; [|exact None].
      destruct replaced as [| | | | | | | | |lo' hi' step' iv' args' init' res' ltypes' nextbody| |];
        [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
      destruct (structured_instruction_eq_dec
        (ForInstruction lo hi step iv [] [] [] [] body)
        (ForInstruction lo' hi' step' iv' args' init' res' ltypes' body)) as [Hhdr|]; [|exact None].
      injection Hhdr as <- <- <- <- <- <- <- <-.
      destruct (structured_region_eq_dec following next) as [<-|]; [|exact None].
      destruct (derive_loop_geometry facts lo hi step) as [geometry|]; [|exact None].
      destruct (check_mapped_loop_geometry iw facts lo hi step geometry) eqn:Hgeom; [|exact None].
      destruct (admission_bind facts iv (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts lo geometry)))
        as [localfacts|] eqn:Eind; [|exact None].
      destruct (certify_narrow_causal_domain iw YieldExit localfacts [] (pos :: rest) body nextbody)
        as [nested|]; [|exact None].
      refine (Some {| narrow_causal_joint := _ |}).
      intros cfg context base env memory f1 f2 out1 final1 out2 final2 Hctx Henv Hinit E1 E2.
      destruct f1 as [|f1]; cbn [eval_region_in_context] in E1; rewrite Hctx in E1; cbn [bind_execution] in E1; [discriminate|].
      destruct f2 as [|f2]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
        (ForInstruction lo hi step iv [] [] [] [] body) env memory)
        as [[loc1 m1]|r| |r|r] eqn:Efor1; cbn [bind_execution] in E1; try discriminate.
      destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
        (ForInstruction lo hi step iv [] [] [] [] nextbody) env memory)
        as [[loc2 m2]|r| |r|r] eqn:Efor2; cbn [bind_execution] in E2; try discriminate.
      destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeom Henv)
        as [lo_v [hi_v [Elo [Ehi [Estep [_ [_ [_ [Hlo_b [Hlo_h [Hhi_b [Hst_b Hlast]]]]]]]]]]]].
      destruct (actual_loop_runtime_result f1 iw cfg context lo hi step iv [] [] [] [] body
        env memory loc1 m1 lo_v hi_v (geometry_step geometry) [] Hctx Elo Ehi Estep eq_refl Efor1)
        as [left [Hleft Hbind1]].
      destruct (actual_loop_runtime_result f2 iw cfg context lo hi step iv [] [] [] [] nextbody
        env memory loc2 m2 lo_v hi_v (geometry_step geometry) [] Hctx Elo Ehi Estep eq_refl Efor2)
        as [right [Hright Hbind2]].
      rewrite (proj2 (signed_bits_index_nonneg iw lo_v ltac:(lia))),
              (proj2 (signed_bits_index_nonneg iw hi_v ltac:(lia))),
              (proj2 (signed_bits_index_nonneg iw (geometry_step geometry) ltac:(lia))) in Hleft, Hright.
      assert (Hentry : forall i, lo_v <= i < hi_v ->
        (exists k, 0 <= k /\ i = lo_v + k * geometry_step geometry) ->
        exists bound, bind_runtime_values env [iv] [ScalarBinding (make_bits iw Index i)] = Returned bound /\
          admission_environment_models iw cfg (execution_access_context context) base localfacts bound).
      { intros i Hrng Hstep_k.
        pose proof (loop_induction_upper_bound_stepped _ _ _ _ _ _ _ _ _ _ lo_v hi_v i Hgeom Henv Elo (proj2 Hhi_b) Hrng Hstep_k) as Htight.
        pose proof (loop_induction_upper_bound_le facts lo geometry) as Hle_ub.
        destruct (signed_bits_index_nonneg iw i ltac:(lia)) as [Hiwf _].
        assert (Hval : admission_binding_models iw cfg (execution_access_context context) base
          (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts lo geometry))
          (ScalarBinding (make_bits iw Index i))).
        { exists i; unfold make_bits; rewrite (normalize_bits_small _ _ _ Hiwf); split; [reflexivity|]; split; [exact Hiwf | exact Htight]. }
        destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Eind Henv Hval) as [bound [Eb Hb]].
        exists bound; split; [cbn [bind_runtime_values]; rewrite Eb; reflexivity | exact Hb]. }
      assert (Hpres : forall i cur nxt wr, lo_v <= i < hi_v ->
        (exists k, 0 <= k /\ i = lo_v + k * geometry_step geometry) ->
        memory_initialized_extension base cur ->
        ordinary_terminal_loop_body f1 iw cfg context env iv [] [] body i [] cur = Returned (nxt, wr) ->
        nxt = [] /\ memory_initialized_extension base wr).
      { intros i cur nxt wr Hrng Hstep_k Hcur Hrun.
        destruct (Hentry i Hrng Hstep_k) as [bound [Eb _]].
        unfold ordinary_terminal_loop_body in Hrun; rewrite Eb in Hrun; cbn [bind_execution] in Hrun.
        pose proof (eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Hrun) as Hty.
        destruct nxt; [|discriminate].
        split; [reflexivity | eapply memory_initialized_extension_trans; [exact Hcur | eapply eval_region_initialized_extension; exact Hrun]]. }
      assert (Hbodies : forall i cur o1 m1' o2 m2', lo_v <= i < hi_v ->
        (exists k, 0 <= k /\ i = lo_v + k * geometry_step geometry) ->
        memory_initialized_extension base cur ->
        ordinary_terminal_loop_body f1 iw cfg context env iv [] [] body i [] cur = Returned (o1, m1') ->
        ordinary_terminal_loop_body f2 iw cfg context env iv [] [] nextbody i [] cur = Returned (o2, m2') ->
        o1 = o2 /\ m1' = m2').
      { intros i cur o1 m1' o2 m2' Hrng Hstep_k Hcur Hr1 Hr2.
        destruct (Hentry i Hrng Hstep_k) as [bound [Eb Hbm]].
        unfold ordinary_terminal_loop_body in Hr1, Hr2; rewrite Eb in Hr1, Hr2; cbn [bind_execution] in Hr1, Hr2.
        eapply (narrow_causal_joint _ _ _ _ _ _ nested); eassumption. }
      destruct (void_for_stepped_initialized_joint_completion f1 f2 iw _ _
        lo_v hi_v (geometry_step geometry) lo_v memory left m1 right m2
        (memory_initialized_extension base) ltac:(lia) ltac:(exists 0; lia) Hinit Hpres Hbodies Hleft Hright)
        as [<- <-].
      rewrite Hbind1 in Hbind2; inversion Hbind2; subst loc2.
      eapply completed_region_unique; [exact E1 | exact E2].
  - destruct source as [|inst following]; [exact None|].
    destruct candidate as [|replaced next]; [exact None|].
    destruct (structured_instruction_eq_dec inst replaced) as [<-|]; [|exact None].
    destruct (certify_precise_contextual_instruction iw (fun _ => True) (narrow_causal_primitive_checker iw) facts inst)
      as [checked|]; [|exact None].
    destruct (certify_narrow_causal_domain iw expected (contextual_instruction_next _ _ _ _ checked) types
      (position :: rest) following next) as [tail|]; [|exact None].
    refine (Some {| narrow_causal_joint := _ |}).
    intros cfg context base env memory f1 f2 out1 final1 out2 final2 Hctx Henv Hinit E1 E2.
    destruct f1 as [|f1]; cbn [eval_region_in_context] in E1; rewrite Hctx in E1; cbn [bind_execution] in E1; [discriminate|].
    destruct f2 as [|f2]; cbn [eval_region_in_context] in E2; rewrite Hctx in E2; cbn [bind_execution] in E2; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) inst env memory)
      as [[l1 m1]|r| |r|r] eqn:Ei1; cbn [bind_execution] in E1; try discriminate.
    destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) inst env memory)
      as [[l2 m2]|r| |r|r] eqn:Ei2; cbn [bind_execution] in E2; try discriminate.
    destruct (completed_instruction_unique _ _ _ _ _ _ _ _ _ _ _ _ Ei1 Ei2) as [<- <-].
    destruct (completed_instruction_models _ _ _ _ checked _ _ _ _ _ _ _ _ I Hctx Henv Hinit Ei1) as [Hloc Hm1].
    eapply (narrow_causal_joint _ _ _ _ _ _ tail); eassumption.
Defined.
