(** * Decidable equivalence checker for [pipeline.fuse_tile_stages] (Layer 5).

    Certifies intra-function fusion of two adjacent void [scf.for] loops
    [ForA; ForB] over the same domain [(lo, hi, step)] at an arbitrary
    enclosing void-loop path [path], preserving [eval_region_in_context] up to
    [byte_memory_equiv].

    Covers BOTH:
    - Producer-consumer tile fusion (arbitrary number of tile-slice-owned
      intermediates in [W_A ∩ (R_B ∪ W_B)] or [R_A ∩ W_B], supporting all 3
      NKIBench indexing patterns: direct 1D, flat row-major, multi-dim).
    - Sibling horizontal tile fusion ([W_A ∩ R_B = ∅], e.g. SwiGLU gate+up,
      LoRA base+low-rank) with arbitrary nested [For]/[If]/[Load]/[Store]/
      [Floating]/[Scalar] bodies.

    Zero [Reals], zero [Flocq], zero axioms ([Closed under the global context]). *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome
  RuntimeBinding RuntimeTypes Structured RuntimeStructured StructuredIR
  StaticStructured RuntimeMemory SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence
  MemoryTotality FiniteMemory KernelArguments LaunchContext ThreadStep
  OperationalMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments
  admission.AdmissionCertificate admission.LoopAdmission
  admission.ProgramAdmission
  admission.MappedLoopAdmission admission.PreciseContextualAdmission
  contextual.ContextualAdmission contextual.ContextualValueAdmission
  execution.StoreViewFrame execution.IterationFootprints
  execution.StructuredBindingFrame execution.ScopedStructuredRenaming
  execution.StructuredEquality execution.StructuredFuelMonotonicity
  execution.RegionComparison execution.OrdinaryLoopResults
  execution.TerminalValueLoopExecution
  rewrite.AdmittedReplacement reindex.RegionMemoryEquiv
  samefusion.SameIndexMemory samefusion.SameIndexLoop samefusion.SameIndexForm
  fusion.TileStageFusion.
Import ListNotations.
Open Scope list_scope.
Open Scope Z_scope.

(** ** 1. Contract Environment, Environment Bound, and Initialization Extension *)

Definition contract_environment (iw : index_width) (parameters : list (nat * runtime_type))
    (schema : input_contract_schema) (cfg : byte_memory_config) (env : runtime_environment) : Prop :=
  exists values entries arguments,
    input_contract_valid iw cfg (map snd parameters) schema values entries /\
    attach_arguments parameters values = Returned arguments /\
    existing_bindings_preserved (argument_environment arguments) env.

Lemma contract_environment_preserved : forall iw parameters schema cfg env local,
  contract_environment iw parameters schema cfg env ->
  existing_bindings_preserved env local ->
  contract_environment iw parameters schema cfg local.
Proof.
  intros iw parameters schema cfg env local [values [entries [arguments [Contract [Attach Preserve]]]]] Later.
  exists values, entries, arguments; split; [exact Contract | split; [exact Attach|]].
  intros id value Bound; apply Later, Preserve, Bound.
Qed.

Definition env_bounded_by (bound : list nat) (env : runtime_environment) : Prop :=
  forall id, ~ In id bound -> env id = None.

Lemma bind_fresh_bounded_by : forall bound env id v next,
  env_bounded_by bound env ->
  bind_fresh env id v = Returned next ->
  env_bounded_by (id :: bound) next.
Proof.
  intros bound env id v next Hb E x Hnot.
  assert (Hne : x <> id) by (intro Heq; apply Hnot; left; symmetry; exact Heq).
  assert (Hnb : ~ In x bound) by (intro Hin; apply Hnot; right; exact Hin).
  rewrite (bind_fresh_frame _ _ _ _ x E Hne); apply Hb; exact Hnb.
Qed.

Lemma eval_instruction_bounded_by : forall iw cfg ctx fuel run instr bound env m local fin,
  env_bounded_by bound env ->
  eval_instruction_in_context iw cfg ctx fuel run instr env m = Returned (local, fin) ->
  env_bounded_by (instruction_result_ids instr ++ bound) local.
Proof.
  intros iw cfg ctx fuel run instr bound env m local fin Hb E x Hnot.
  assert (Hnr : ~ In x (instruction_result_ids instr)) by (intro H; apply Hnot; apply in_or_app; left; exact H).
  assert (Hnb : ~ In x bound) by (intro H; apply Hnot; apply in_or_app; right; exact H).
  rewrite (eval_instruction_outside_results _ _ _ _ _ _ _ _ _ _ _ E Hnr); apply Hb; exact Hnb.
Qed.

Lemma argument_environment_bounded_by : forall parameters values arguments,
  attach_arguments parameters values = Returned arguments ->
  env_bounded_by (map fst parameters) (argument_environment arguments).
Proof.
  intros parameters values arguments E id Hnot.
  apply lookup_argument_absent.
  destruct (attach_arguments_exact _ _ _ E) as [Hsig _].
  unfold argument_ids, argument_signature in *.
  rewrite <- Hsig, map_map in Hnot; exact Hnot.
Qed.

Lemma eval_region_returns_nil : forall fuel iw cfg ctx expected body env m vs fin,
  eval_region_in_context fuel iw cfg ctx expected [] body env m = Returned (vs, fin) ->
  vs = [].
Proof.
  induction fuel as [|fuel IH]; intros iw cfg ctx expected body env m vs fin E;
    cbn [eval_region_in_context] in E;
    destruct (check_execution_context iw ctx) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  destruct body as [kind ids|instr next].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E.
    destruct (lookup_bindings env ids) as [bs|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct bs; [|cbn [runtime_arguments_check] in E; discriminate].
    injection E as <- _; reflexivity.
  - destruct (eval_instruction_in_context iw cfg ctx fuel (eval_region_in_context fuel iw cfg ctx) instr env m)
      as [[local mid]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    eapply IH; exact E.
Qed.

Lemma runtime_memref_store_initialized_extension : forall iw cfg ctx m b args v m',
  eval_runtime_memref_store iw cfg ctx m b args v = Returned m' ->
  memory_initialized_extension m m'.
Proof.
  intros iw cfg ctx m b args v m' E.
  rewrite runtime_store_erasure_equation in E.
  destruct (runtime_view_check b); [|discriminate].
  destruct (runtime_view_layout b) as [d|]; [|discriminate].
  destruct (runtime_store_value b v) as [sv|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  eapply memref_store_initialized_extension; exact E.
Qed.

Lemma run_typed_for_initialized_extension :
  forall A fuel iw check (body : typed_loop_body A) idx upper step init m out fin,
    (forall i c m0 vs m1, body i c m0 = Returned (vs, m1) -> memory_initialized_extension m0 m1) ->
    run_typed_for fuel iw check body idx upper step init m = Returned (out, fin) ->
    memory_initialized_extension m fin.
Proof.
  intros A fuel; induction fuel as [|fuel IH];
    intros iw check body idx upper step init m out fin Hbody E;
    cbn [run_typed_for] in E; destruct (idx <? upper); try discriminate;
    try (injection E as <- <-; apply memory_initialized_extension_refl).
  destruct (signed_index_rangeb iw (idx + step)); [|discriminate].
  unfold check_typed_region_result in E.
  destruct (body idx init m) as [[next written]|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
  destruct (check next); cbn [bind_execution] in E; [|discriminate].
  eapply memory_initialized_extension_trans; [eapply Hbody; exact Eb | eapply IH; [exact Hbody | exact E]].
Qed.

Lemma bind_binding_result_memory : forall env id outcome m local mid,
  bind_binding_result env id outcome m = Returned (local, mid) -> mid = m.
Proof.
  intros env id outcome m local mid E; unfold bind_binding_result in E.
  destruct outcome; cbn [bind_execution] in E; try discriminate.
  destruct (bind_fresh env id _); cbn [bind_execution] in E; try discriminate.
  injection E as _ <-; reflexivity.
Qed.

Lemma eval_region_initialized_extension : forall fuel iw cfg ctx expected types body env m out fin,
  eval_region_in_context fuel iw cfg ctx expected types body env m = Returned (out, fin) ->
  memory_initialized_extension m fin.
Proof.
  induction fuel as [|fuel IH]; intros iw cfg ctx expected types body env m out fin E;
    cbn [eval_region_in_context] in E;
    destruct (check_execution_context iw ctx) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  destruct body as [kind ids|instr next].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E.
    destruct (lookup_bindings env ids); cbn [bind_execution] in E; try discriminate.
    destruct (runtime_arguments_check iw types _); [|discriminate].
    injection E as <- <-; apply memory_initialized_extension_refl.
  - destruct (eval_instruction_in_context iw cfg ctx fuel (eval_region_in_context fuel iw cfg ctx) instr env m)
      as [[local mid]|r| |r|r] eqn:Estep; cbn [bind_execution] in E; try discriminate.
    eapply memory_initialized_extension_trans; [|eapply IH; exact E].
    clear E.
    destruct instr; unfold eval_instruction_in_context in Estep;
      destruct (check_execution_context iw ctx) as [[]|r| |r|r]; cbn [bind_execution] in Estep; try discriminate.
    + destruct (lookup_scalars env operands); cbn [bind_execution] in Estep; try discriminate.
      destruct (eval_scalar iw operation _); cbn [bind_execution] in Estep; try discriminate.
      destruct (bind_fresh env result _); cbn [bind_execution] in Estep; try discriminate.
      injection Estep as <- <-; apply memory_initialized_extension_refl.
    + destruct (lookup_runtime_view env view); cbn [bind_execution] in Estep; try discriminate.
      destruct (lookup_scalars env indices); cbn [bind_execution] in Estep; try discriminate.
      destruct (eval_runtime_memref_load iw cfg _ m _ _); cbn [bind_execution] in Estep; try discriminate.
      destruct (bind_fresh env result _); cbn [bind_execution] in Estep; try discriminate.
      injection Estep as <- <-; apply memory_initialized_extension_refl.
    + destruct (lookup_runtime_view env view); cbn [bind_execution] in Estep; try discriminate.
      destruct (lookup_binding env value); cbn [bind_execution] in Estep; try discriminate.
      destruct (lookup_scalars env indices); cbn [bind_execution] in Estep; try discriminate.
      destruct (eval_runtime_memref_store iw cfg _ m _ _ _) as [st|r| |r|r] eqn:Est; cbn [bind_execution] in Estep; try discriminate.
      injection Estep as <- <-; eapply runtime_memref_store_initialized_extension; exact Est.
    + destruct (lookup_runtime_view env view); cbn [bind_execution] in Estep; try discriminate.
      destruct (lookup_scalar env dimension); cbn [bind_execution] in Estep; try discriminate.
      destruct (eval_runtime_memref_dim iw _ _); cbn [bind_execution] in Estep; try discriminate.
      destruct (bind_fresh env result _); cbn [bind_execution] in Estep; try discriminate.
      injection Estep as <- <-; apply memory_initialized_extension_refl.
    + pose proof (bind_binding_result_memory _ _ _ _ _ _ Estep) as ->; apply memory_initialized_extension_refl.
    + pose proof (bind_binding_result_memory _ _ _ _ _ _ Estep) as ->; apply memory_initialized_extension_refl.
    + destruct ctx; [discriminate|].
      destruct (lookup_scalars env operands); cbn [bind_execution] in Estep; try discriminate.
      destruct (eval_gpu_identity iw _ _ operation _); cbn [bind_execution] in Estep; try discriminate.
      destruct (bind_fresh env result _); cbn [bind_execution] in Estep; try discriminate.
      injection Estep as <- <-; apply memory_initialized_extension_refl.
    + destruct (lookup_scalar env condition) as [v|r| |r|r]; cbn [bind_execution] in Estep; try discriminate.
      unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Estep.
      destruct (scalar_arguments_check iw [Integer W1] _); [|discriminate].
      destruct v as [ty bits|ty]; [|discriminate].
      destruct (bits =? 0); unfold check_typed_region_result in Estep.
      * destruct (eval_region_in_context fuel iw cfg ctx YieldExit types0 no env m) as [[vs sm]|r| |r|r] eqn:Eb;
          cbn [bind_execution] in Estep; try discriminate.
        destruct (runtime_arguments_check iw types0 vs); cbn [bind_execution] in Estep; [|discriminate].
        destruct (bind_runtime_values env results vs); cbn [bind_execution] in Estep; try discriminate.
        injection Estep as <- <-; eapply IH; exact Eb.
      * destruct (eval_region_in_context fuel iw cfg ctx YieldExit types0 yes env m) as [[vs sm]|r| |r|r] eqn:Eb;
          cbn [bind_execution] in Estep; try discriminate.
        destruct (runtime_arguments_check iw types0 vs); cbn [bind_execution] in Estep; [|discriminate].
        destruct (bind_runtime_values env results vs); cbn [bind_execution] in Estep; try discriminate.
        injection Estep as <- <-; eapply IH; exact Eb.
    + destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in Estep; try discriminate.
      destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in Estep; try discriminate.
      destruct (lookup_scalar env step) as [st|r| |r|r]; cbn [bind_execution] in Estep; try discriminate.
      destruct (lookup_bindings env initial) as [vs|r| |r|r]; cbn [bind_execution] in Estep; try discriminate.
      destruct (Nat.eqb (length arguments) (length types0) && Nat.eqb (length results) (length types0)); [|discriminate].
      unfold bind_instruction_results, eval_runtime_for, eval_typed_for in Estep.
      destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; st] && runtime_arguments_check iw types0 vs); [|discriminate].
      destruct lo, hi, st; try discriminate.
      destruct (0 <? signed_bits iw Index bits1); [|discriminate].
      destruct (run_typed_for fuel iw (runtime_arguments_check iw types0) _ _ _ _ vs m) as [[out0 fin0]|r| |r|r] eqn:Efor;
        cbn [bind_execution] in Estep; try discriminate.
      destruct (bind_runtime_values env results out0); cbn [bind_execution] in Estep; try discriminate.
      injection Estep as <- <-.
      eapply run_typed_for_initialized_extension; [|exact Efor].
      intros i c m0 vs0 m1 Hiter; cbn beta in Hiter.
      destruct (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index i) :: c));
        cbn [bind_execution] in Hiter; try discriminate.
      eapply IH; exact Hiter.
    + destruct (lookup_bindings env operands); cbn [bind_execution] in Estep; try discriminate.
      destruct (eval_floating_in (config_hardware cfg) iw operation _); cbn [bind_execution] in Estep; try discriminate.
      destruct (bind_fresh env result _); cbn [bind_execution] in Estep; try discriminate.
      injection Estep as <- <-; apply memory_initialized_extension_refl.
Qed.

(** ** 2. Equivalence Region Rewrite Certificate & Enclosing Void-Loop Lifting *)

Record equiv_region_rewrite (iw : index_width) (scope : thread_execution_context -> Prop)
    (parameters : list (nat * runtime_type)) (schema : input_contract_schema)
    (expected : region_exit) (facts : admission_facts) (bound : list nat)
    (types : list runtime_type) (source candidate : structured_region) := {
  equiv_region_joint :
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      contract_environment iw parameters schema cfg env ->
      env_bounded_by bound env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types source env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types candidate env memory = Returned (other, last) ->
      out = other /\ byte_memory_equiv final last
}.

Lemma void_for_equiv_joint_completion :
  forall first_fuel second_fuel iw (first second : typed_loop_body runtime_binding)
         lower upper step index m1 m2 out final other last (invariant : byte_memory -> Prop),
    0 < step ->
    (exists k, 0 <= k /\ index = lower + k * step) ->
    invariant m1 ->
    byte_memory_equiv m1 m2 ->
    (forall i current next written,
       lower <= i < upper ->
       (exists k, 0 <= k /\ i = lower + k * step) ->
       invariant current ->
       first i [] current = Returned (next, written) ->
       next = [] /\ invariant written) ->
    (forall i c1 c2 vs w2,
       byte_memory_equiv c1 c2 ->
       second i [] c2 = Returned (vs, w2) ->
       exists w1, second i [] c1 = Returned (vs, w1) /\ byte_memory_equiv w2 w1) ->
    (forall i current first_out first_memory second_out second_memory,
       lower <= i < upper ->
       (exists k, 0 <= k /\ i = lower + k * step) ->
       invariant current ->
       first i [] current = Returned (first_out, first_memory) ->
       second i [] current = Returned (second_out, second_memory) ->
       first_out = second_out /\ byte_memory_equiv first_memory second_memory) ->
    run_runtime_for first_fuel iw [] first index upper step [] m1 = Returned (out, final) ->
    run_runtime_for second_fuel iw [] second index upper step [] m2 = Returned (other, last) ->
    out = other /\ byte_memory_equiv final last.
Proof.
  intros first_fuel; induction first_fuel as [|first_fuel IH];
    intros second_fuel iw first second lower upper step index m1 m2 out final other last invariant
      Hpos [k [Hk Hlo]] Hinv Heq Hpres Htrans Hbodies First Second;
    unfold run_runtime_for in First, Second;
    destruct (index <? upper) eqn:Active.
  - cbn [run_typed_for] in First; rewrite Active in First; discriminate.
  - rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) 0 iw first index upper step [] m1 (proj1 (Z.ltb_ge _ _) Active)) in First.
    rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) second_fuel iw second index upper step [] m2 (proj1 (Z.ltb_ge _ _) Active)) in Second.
    injection First as <- <-; injection Second as <- <-; auto.
  - destruct second_fuel as [|second_fuel]; cbn [run_typed_for] in Second; rewrite Active in Second; [discriminate|].
    cbn [run_typed_for] in First; rewrite Active in First.
    destruct (signed_index_rangeb iw (index + step)); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in First, Second.
    destruct (first index [] m1) as [[next written]|r| |r|r] eqn:Head; cbn [bind_execution] in First; try discriminate.
    destruct (Hpres index m1 next written ltac:(apply Z.ltb_lt in Active; nia) ltac:(exists k; split; assumption) Hinv Head) as [-> Written].
    cbn [runtime_arguments_check bind_execution] in First.
    destruct (second index [] m2) as [[after changed]|r| |r|r] eqn:Other; cbn [bind_execution] in Second; try discriminate.
    destruct (Htrans index m1 m2 after changed Heq Other) as [shifted [Shifted EqShift]].
    destruct (Hbodies index m1 [] written after shifted ltac:(apply Z.ltb_lt in Active; nia) ltac:(exists k; split; assumption) Hinv Head Shifted) as [<- EqBody].
    cbn [runtime_arguments_check bind_execution] in Second.
    eapply (IH second_fuel iw first second lower upper step (index + step) written changed out final other last invariant);
      try assumption; [exists (k + 1); nia|].
    eapply byte_memory_equiv_trans; [exact EqBody | apply byte_memory_equiv_sym; exact EqShift].
  - rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) (S first_fuel) iw first index upper step [] m1 (proj1 (Z.ltb_ge _ _) Active)) in First.
    rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) second_fuel iw second index upper step [] m2 (proj1 (Z.ltb_ge _ _) Active)) in Second.
    injection First as <- <-; injection Second as <- <-; auto.
Qed.

Definition equiv_enclosing_void_loop iw scope parameters schema expected facts bound types
    lower upper step induction body candidate following geometry localfacts
    (Geometry : check_mapped_loop_geometry iw facts lower upper step geometry = true)
    (Induction : admission_bind facts induction
                   (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts lower geometry)) = Some localfacts)
    (nested : equiv_region_rewrite iw scope parameters schema YieldExit localfacts (induction :: bound) [] body candidate) :
    equiv_region_rewrite iw scope parameters schema expected facts bound types
      (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following)
      (RegionDo (ForInstruction lower upper step induction [] [] [] [] candidate) following).
Proof.
  constructor.
  intros cfg context base env memory [|first_fuel] [|second_fuel] out final other last
    Scope Context Models Caller Bounded Init First Second;
    cbn [eval_region_in_context] in First, Second; rewrite Context in First, Second;
    cbn [bind_execution] in First, Second; try discriminate.
  destruct (eval_instruction_in_context iw cfg context first_fuel (eval_region_in_context first_fuel iw cfg context)
              (ForInstruction lower upper step induction [] [] [] [] body) env memory)
    as [[localA mA]|r| |r|r] eqn:LoopA; cbn [bind_execution] in First; try discriminate.
  destruct (eval_instruction_in_context iw cfg context second_fuel (eval_region_in_context second_fuel iw cfg context)
              (ForInstruction lower upper step induction [] [] [] [] candidate) env memory)
    as [[localB mB]|r| |r|r] eqn:LoopB; cbn [bind_execution] in Second; try discriminate.
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Geometry Models)
    as [lo [hi [Lo [Hi [Step [LoBits [HiBits [StepBits [Lower [LoBound [Upper [Positive Last]]]]]]]]]]]].
  destruct (actual_loop_runtime_result first_fuel iw cfg context lower upper step induction [] [] [] [] body
              env memory localA mA lo hi (geometry_step geometry) [] Context Lo Hi Step eq_refl LoopA)
    as [left [Left BindLeft]].
  destruct (actual_loop_runtime_result second_fuel iw cfg context lower upper step induction [] [] [] [] candidate
              env memory localB mB lo hi (geometry_step geometry) [] Context Lo Hi Step eq_refl LoopB)
    as [right [Right BindRight]].
  rewrite (signed_nonnegative_index iw lo ltac:(lia)),
          (signed_nonnegative_index iw hi ltac:(lia)),
          (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)) in Left, Right.
  assert (Entry : forall i, lo <= i < hi ->
    (exists k, 0 <= k /\ i = lo + k * geometry_step geometry) ->
    exists benv,
      bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index i)] = Returned benv /\
      admission_environment_models iw cfg (execution_access_context context) base localfacts benv /\
      contract_environment iw parameters schema cfg benv /\
      env_bounded_by (induction :: bound) benv).
  { intros i Hrng Hstep_k.
    pose proof (loop_induction_upper_bound_stepped _ _ _ _ _ _ _ _ _ _ lo hi i Geometry Models Lo (proj2 Upper) Hrng Hstep_k) as Htight.
    pose proof (loop_induction_upper_bound_le facts lower geometry) as Hle_ub.
    assert (Valid : value_well_formed iw (Bits Index i)) by (unfold value_well_formed; pose proof (index_half_modulus iw); lia).
    assert (Value : admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts lower geometry))
      (ScalarBinding (make_bits iw Index i))).
    { exists i; unfold make_bits; rewrite (normalize_bits_small _ _ _ Valid); split; [reflexivity | split; [exact Valid | exact Htight]]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Induction Models Value) as [benv [Bind Bound]].
    exists benv; repeat split.
    - cbn [bind_runtime_values]; rewrite Bind; reflexivity.
    - exact Bound.
    - eapply contract_environment_preserved; [exact Caller | eapply bind_fresh_preserves_existing; exact Bind].
    - eapply bind_fresh_bounded_by; [exact Bounded | exact Bind]. }
  assert (Hpres : forall i current next written,
    lo <= i < hi ->
    (exists k, 0 <= k /\ i = lo + k * geometry_step geometry) ->
    memory_initialized_extension base current ->
    ordinary_terminal_loop_body first_fuel iw cfg context env induction [] [] body i [] current = Returned (next, written) ->
    next = [] /\ memory_initialized_extension base written).
  { intros i current next written Hrng Hstep_k Hinit Run.
    destruct (Entry i Hrng Hstep_k) as [benv [Bind _]].
    unfold ordinary_terminal_loop_body in Run; rewrite Bind in Run; cbn [bind_execution] in Run.
    split.
    - eapply eval_region_returns_nil; exact Run.
    - eapply memory_initialized_extension_trans; [exact Hinit | eapply eval_region_initialized_extension; exact Run]. }
  assert (Htrans : forall i c1 c2 vs w2,
    byte_memory_equiv c1 c2 ->
    ordinary_terminal_loop_body second_fuel iw cfg context env induction [] [] candidate i [] c2 = Returned (vs, w2) ->
    exists w1,
      ordinary_terminal_loop_body second_fuel iw cfg context env induction [] [] candidate i [] c1 = Returned (vs, w1) /\
      byte_memory_equiv w2 w1).
  { intros i c1 c2 vs w2 Heqc Run.
    unfold ordinary_terminal_loop_body in Run |- *.
    destruct (bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index i)]) as [benv|r| |r|r];
      cbn [bind_execution] in Run |- *; try discriminate.
    eapply region_memory_equiv; [apply byte_memory_equiv_sym; exact Heqc | exact Run]. }
  assert (Hbodies : forall i current first_out first_memory second_out second_memory,
    lo <= i < hi ->
    (exists k, 0 <= k /\ i = lo + k * geometry_step geometry) ->
    memory_initialized_extension base current ->
    ordinary_terminal_loop_body first_fuel iw cfg context env induction [] [] body i [] current = Returned (first_out, first_memory) ->
    ordinary_terminal_loop_body second_fuel iw cfg context env induction [] [] candidate i [] current = Returned (second_out, second_memory) ->
    first_out = second_out /\ byte_memory_equiv first_memory second_memory).
  { intros i current first_out first_memory second_out second_memory Hrng Hstep_k Hinit RunA RunB.
    destruct (Entry i Hrng Hstep_k) as [benv [Bind [Bmodels [Bcaller Bbound]]]].
    unfold ordinary_terminal_loop_body in RunA, RunB; rewrite Bind in RunA, RunB; cbn [bind_execution] in RunA, RunB.
    eapply (equiv_region_joint _ _ _ _ _ _ _ _ _ _ nested); eassumption. }
  destruct (void_for_equiv_joint_completion first_fuel second_fuel iw _ _
              lo hi (geometry_step geometry) lo memory memory
              left mA right mB (memory_initialized_extension base)
              ltac:(lia) ltac:(exists 0; lia) Init (byte_memory_equiv_refl memory) Hpres Htrans Hbodies Left Right)
    as [Hlr HeqAB].
  subst right; rewrite BindLeft in BindRight; injection BindRight as <-.
  destruct (region_memory_equiv iw cfg context first_fuel expected types following localA mA mB out final HeqAB First)
    as [moved [Moved Equiv]].
  destruct (completed_region_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Moved Second) as [<- <-].
  auto.
Defined.

Definition equiv_same_then_rewrite iw scope parameters schema expected facts bound types
    instruction following next
    (checked : contextual_instruction_admission iw scope facts instruction)
    (tail : equiv_region_rewrite iw scope parameters schema expected
              (contextual_instruction_next _ _ _ _ checked)
              (instruction_result_ids instruction ++ bound) types following next) :
    equiv_region_rewrite iw scope parameters schema expected facts bound types
      (RegionDo instruction following) (RegionDo instruction next).
Proof.
  constructor.
  intros cfg context base env memory [|first_fuel] [|second_fuel] out final other last
    Scope Context Models Caller Bounded Init First Second;
    cbn [eval_region_in_context] in First, Second; rewrite Context in First, Second;
    cbn [bind_execution] in First, Second; try discriminate.
  destruct (eval_instruction_in_context iw cfg context first_fuel (eval_region_in_context first_fuel iw cfg context)
              instruction env memory) as [[local state]|r| |r|r] eqn:Head;
    cbn [bind_execution] in First; try discriminate.
  destruct (eval_instruction_in_context iw cfg context second_fuel (eval_region_in_context second_fuel iw cfg context)
              instruction env memory) as [[after written]|r| |r|r] eqn:Candidate;
    cbn [bind_execution] in Second; try discriminate.
  destruct (completed_instruction_unique _ _ _ _ _ _ _ _ _ _ _ _ Head Candidate) as [<- <-].
  destruct (completed_instruction_models _ _ _ _ checked _ _ _ _ _ _ _ _ Scope Context Models Init Head)
    as [NextModels NextInit].
  eapply (equiv_region_joint _ _ _ _ _ _ _ _ _ _ tail); try eassumption.
  - eapply contract_environment_preserved; [exact Caller | eapply structured_instruction_preserves_existing; exact Head].
  - eapply eval_instruction_bounded_by; [exact Bounded | exact Head].
Defined.

(** ** 3. Facts-to-[tile_env] Translation and Parameter Helpers *)

Definition tile_env_of_facts (iw : index_width) (facts : admission_facts) : tile_env :=
  let half := scalar_half iw Index in
  flat_map (fun '(id, _) =>
    match admission_lookup facts id with
    | Some (AdmissionIndex lo hi) =>
        if (0 <=? lo) && (lo <? hi) && (hi <=? half) then
          if Z.eqb hi (lo + 1) then [(id, TiConst lo)]
          else [(id, TiBounded lo (hi - 1))]
        else []
    | _ => []
    end) facts.

Lemma tile_env_lookup_in : forall tenv id info,
  tile_env_lookup tenv id = Some info -> In (id, info) tenv.
Proof.
  induction tenv as [|[k v] rest IH]; intros id info H; cbn in H; [discriminate|].
  destruct (Nat.eqb id k) eqn:Ek.
  - apply Nat.eqb_eq in Ek; injection H as <-; subst; left; reflexivity.
  - right; apply IH; exact H.
Qed.

Lemma tile_env_of_facts_models : forall iw cfg ctx base facts env t,
  admission_environment_models iw cfg ctx base facts env ->
  tile_env_models iw t (tile_env_of_facts iw facts) env.
Proof.
  intros iw cfg ctx base facts env t Hmodels id info Hlk.
  apply tile_env_lookup_in in Hlk.
  unfold tile_env_of_facts in Hlk; apply in_flat_map in Hlk as [[k f] [_ Hin]].
  destruct (admission_lookup facts k) as [fact|] eqn:Efact; [|contradiction].
  destruct fact as [|lo hi| | | | |]; try contradiction.
  destruct ((0 <=? lo) && (lo <? hi) && (hi <=? scalar_half iw Index)) eqn:Hrng; [|contradiction].
  apply Bool.andb_true_iff in Hrng as [Hrng1 Hhi]; apply Bool.andb_true_iff in Hrng1 as [Hlo Hlt].
  apply Z.leb_le in Hlo; apply Z.ltb_lt in Hlt; apply Z.leb_le in Hhi.
  pose proof (Hmodels k) as Hmk; rewrite Efact in Hmk.
  destruct Hmk as [b [Eb [z [Ez [Hwf Hz]]]]]; subst b.
  destruct (hi =? lo + 1) eqn:Eeq; cbn in Hin; destruct Hin as [Hp|[]]; injection Hp as <- <-.
  - apply Z.eqb_eq in Eeq; assert (z = lo) by lia; subst z.
    exists (ScalarBinding (Bits Index lo)); split; [exact Eb | cbn [tile_info_models]; split; [exact Hwf | repeat split; lia]].
  - exists (ScalarBinding (Bits Index z)); split; [exact Eb | cbn [tile_info_models]; split; [exact Hwf | repeat split; lia]].
Qed.

Definition same_fact_boundb (facts : admission_facts) (a b : nat) : bool :=
  Nat.eqb a b ||
  match admission_lookup facts a, admission_lookup facts b with
  | Some (AdmissionIndex va va_hi), Some (AdmissionIndex vb vb_hi) =>
      Z.eqb va_hi (va + 1) && Z.eqb vb_hi (vb + 1) && Z.eqb va vb
  | _, _ => false
  end.

Lemma same_fact_boundb_sound : forall iw cfg ctx base facts env a b,
  same_fact_boundb facts a b = true ->
  admission_environment_models iw cfg ctx base facts env ->
  lookup_scalar env a = lookup_scalar env b.
Proof.
  intros iw cfg ctx base facts env a b Hsame Hmodels.
  unfold same_fact_boundb in Hsame; apply Bool.orb_true_iff in Hsame as [Heq | Hconst].
  - apply Nat.eqb_eq in Heq; subst; reflexivity.
  - destruct (admission_lookup facts a) as [fa|] eqn:Ea; [|discriminate].
    destruct fa; try discriminate.
    destruct (admission_lookup facts b) as [fb|] eqn:Eb; [|discriminate].
    destruct fb; try discriminate.
    apply Bool.andb_true_iff in Hconst as [H1 H2]; apply Bool.andb_true_iff in H1 as [H1a H1b].
    apply Z.eqb_eq in H1a, H1b, H2.
    pose proof (Hmodels a) as Hma; rewrite Ea in Hma; destruct Hma as [ba [Eba [za [Eza [_ Hza]]]]].
    pose proof (Hmodels b) as Hmb; rewrite Eb in Hmb; destruct Hmb as [bb [Ebb [zb [Ezb [_ Hzb]]]]].
    subst ba bb; assert (za = zb) by lia; subst zb.
    unfold lookup_scalar; rewrite Eba, Ebb; reflexivity.
Qed.

Fixpoint rename_or_id (tab : list (nat * nat)) (id : nat) : nat :=
  match tab with
  | [] => id
  | (k, v) :: rest => if Nat.eqb id k then v else rename_or_id rest id
  end.

Fixpoint nodup_nat (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: rest => if memb x rest then nodup_nat rest else x :: nodup_nat rest
  end.

Fixpoint nodup_natb (xs : list nat) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (memb x rest) && nodup_natb rest
  end.

Lemma memb_spec : forall x xs, memb x xs = true <-> In x xs.
Proof.
  intros x xs; induction xs as [|h t IH]; cbn; [split; [discriminate | intros []]|].
  destruct (Nat.eqb x h) eqn:Eh.
  - apply Nat.eqb_eq in Eh; subst; split; auto.
  - apply Nat.eqb_neq in Eh; rewrite IH; split; [right; assumption | intros [->|Hin]; [contradiction | exact Hin]].
Qed.

Lemma nodup_natb_sound : forall xs, nodup_natb xs = true -> NoDup xs.
Proof.
  induction xs as [|x rest IH]; intros H; cbn in H; [constructor|].
  apply Bool.andb_true_iff in H as [Hnot Hrest]; constructor; [|apply IH; exact Hrest].
  intro Hin; apply memb_spec in Hin; rewrite Hin in Hnot; discriminate.
Qed.

Lemma find_position_nth_param : forall (parameters : list (nat * runtime_type)) v p,
  find_position v (map fst parameters) = Some p ->
  exists ty, nth_error parameters p = Some (v, ty).
Proof.
  intros parameters v p Hfind.
  pose proof (find_position_sound _ _ _ Hfind) as Hnth.
  rewrite nth_error_map in Hnth.
  destruct (nth_error parameters p) as [[id ty]|] eqn:Ep; cbn in Hnth; [|discriminate].
  injection Hnth as ->; exists ty; reflexivity.
Qed.

Lemma attach_nth_binding : forall parameters values arguments,
  NoDup (map fst parameters) ->
  attach_arguments parameters values = Returned arguments ->
  forall p v ty,
    nth_error parameters p = Some (v, ty) ->
    exists b, nth_error values p = Some b /\ argument_environment arguments v = Some b.
Proof.
  induction parameters as [|[id0 ty0] rest IH]; intros [|val0 vrest] arguments Hdup Hatt p v ty Hp;
    cbn [attach_arguments] in Hatt; try discriminate.
  - destruct p; discriminate.
  - destruct (attach_arguments rest vrest) as [at_rest|r| |r|r] eqn:Eat; cbn [bind_execution] in Hatt; try discriminate.
    injection Hatt as <-.
    cbn [map fst] in Hdup; inversion Hdup as [|? ? Hnot Hdup_rest]; subst.
    destruct p as [|p']; cbn [nth_error] in Hp.
    + injection Hp as <- <-; exists val0; split; [reflexivity|].
      cbn [argument_environment lookup_argument argument_identity argument_binding]; rewrite Nat.eqb_refl; reflexivity.
    + destruct (IH vrest at_rest Hdup_rest Eat p' v ty Hp) as [b [Hv Henv]].
      exists b; split; [exact Hv|].
      cbn [argument_environment lookup_argument argument_identity argument_binding].
      destruct (Nat.eqb v id0) eqn:Ev; [|exact Henv].
      apply Nat.eqb_eq in Ev; subst v.
      exfalso; apply Hnot; apply in_map_iff; exists (id0, ty); split; [reflexivity | eapply nth_error_In; exact Hp].
Qed.

Lemma lookup_owned_view_in : forall owned v k,
  lookup_owned_view owned v = Some k -> In (v, k) owned.
Proof.
  induction owned as [|[v0 k0] rest IH]; intros v k H; cbn in H; [discriminate|].
  destruct (Nat.eqb v v0) eqn:Ev.
  - apply Nat.eqb_eq in Ev; injection H as <-; subst; left; reflexivity.
  - right; apply IH; exact H.
Qed.

(** ** 4. Leaf Checker for Adjacent Void Loop Fusion ([ForA; ForB] -> [ForF]) *)

Fixpoint infer_shared_owned (parameters : list (nat * runtime_type))
    (tenvA tenvB : tile_env) (iw : index_width) (max_t : Z)
    (bodyA bodyB : structured_region) (vs : list nat) : list (nat * tile_view_kind) :=
  match vs with
  | [] => []
  | v :: rest =>
      let kopt :=
        match infer_param_tile_kind parameters v tenvA iw max_t bodyA with
        | Some k => Some k
        | None => infer_param_tile_kind parameters v tenvB iw max_t bodyB
        end in
      match kopt with
      | Some k => (v, k) :: infer_shared_owned parameters tenvA tenvB iw max_t bodyA bodyB rest
      | None => infer_shared_owned parameters tenvA tenvB iw max_t bodyA bodyB rest
      end
  end.

Definition owned_views_validb (parameters : list (nat * runtime_type))
    (owned : list (nat * tile_view_kind)) : bool :=
  forallb (fun '(v, k) =>
    (0 <? tile_view_stride k) &&
    match find_position v (map fst parameters) with
    | Some p =>
        match nth_error parameters p with
        | Some (_, ty) => param_matches_tile_kindb ty k
        | None => false
        end
    | None => false
    end) owned.

Definition intra_pair_safeb (ids : list nat) (separations : list (nat * nat))
    (owned : list (nat * tile_view_kind)) (vA vB : nat) : bool :=
  match find_position vA ids, find_position vB ids with
  | Some pA, Some pB =>
      (Nat.eqb vA vB &&
       match lookup_owned_view owned vA with Some _ => true | None => false end) ||
      separatedb separations pA pB
  | _, _ => false
  end.

Definition all_pairsb (f : nat -> nat -> bool) (xs ys : list nat) : bool :=
  forallb (fun x => forallb (f x) ys) xs.

Lemma void_for_preserves_env : forall iw cfg ctx fuel lo hi st iv body env m local fin,
  eval_instruction_in_context iw cfg ctx fuel (eval_region_in_context fuel iw cfg ctx)
    (ForInstruction lo hi st iv [] [] [] [] body) env m = Returned (local, fin) ->
  local = env.
Proof.
  intros iw cfg ctx fuel lo hi st iv body env m local fin E.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw ctx) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  destruct (lookup_scalar env lo); cbn [bind_execution] in E; try discriminate.
  destruct (lookup_scalar env hi); cbn [bind_execution] in E; try discriminate.
  destruct (lookup_scalar env st); cbn [bind_execution] in E; try discriminate.
  cbn [lookup_bindings length Nat.eqb andb bind_execution] in E; unfold bind_instruction_results in E.
  destruct (eval_runtime_for fuel iw [] _ _ _ _ [] m) as [[[|? ?] sm]|r| |r|r];
    cbn [bind_runtime_values bind_execution] in E; try discriminate.
  injection E as <- _; reflexivity.
Qed.

Definition certify_fuse_tile_stages (iw : index_width) (scope : thread_execution_context -> Prop)
    (parameters : list (nat * runtime_type)) (schema : input_contract_schema)
    (expected : region_exit) (facts : admission_facts) (bound : list nat)
    (types : list runtime_type)
    (loA hiA stA ivA : nat) (bodyA : structured_region)
    (loB hiB stB ivB : nat) (bodyB : structured_region)
    (rest : structured_region)
    (loF hiF stF ivF : nat) (bodyF : structured_region)
    (restF : structured_region) :
    option (equiv_region_rewrite iw scope parameters schema expected facts bound types
              (RegionDo (ForInstruction loA hiA stA ivA [] [] [] [] bodyA)
                (RegionDo (ForInstruction loB hiB stB ivB [] [] [] [] bodyB) rest))
              (RegionDo (ForInstruction loF hiF stF ivF [] [] [] [] bodyF) restF)).
Proof.
  (* 1. Structural & loop-header equality checks *)
  destruct (structured_region_eq_dec rest restF) as [<-|]; [|exact None].
  destruct (Nat.eq_dec loF loA) as [->|]; [|exact None].
  destruct (Nat.eq_dec hiF hiA) as [->|]; [|exact None].
  destruct (Nat.eq_dec stF stA) as [->|]; [|exact None].
  destruct (Nat.eq_dec ivF ivA) as [->|]; [|exact None].
  destruct (region_ends_yield_emptyb bodyA) eqn:HyA; [|exact None].
  destruct (region_ends_yield_emptyb bodyB) eqn:HyB; [|exact None].
  destruct (nodup_natb (map fst parameters)) eqn:Hdup_params; [|exact None].
  (* 2. Bound facts for loA, hiA, stA and equality with loB, hiB, stB *)
  destruct (admission_lookup facts loA) as [flo|] eqn:EloA; [|exact None].
  destruct flo as [|lo_lo lo_hi| | | | |]; [exact None | | exact None | exact None | exact None | exact None | exact None].
  destruct (admission_lookup facts hiA) as [fhi|] eqn:EhiA; [|exact None].
  destruct fhi as [|hi_lo hi_hi| | | | |]; [exact None | | exact None | exact None | exact None | exact None | exact None].
  destruct (admission_lookup facts stA) as [fst0|] eqn:EstA; [|exact None].
  destruct fst0 as [|st_c st_hi| | | | |]; [exact None | | exact None | exact None | exact None | exact None | exact None].
  destruct ((0 <=? lo_lo) && (lo_lo <? lo_hi) && (lo_hi <=? scalar_half iw Index)) eqn:Hlo_rng; [|exact None].
  destruct ((0 <=? hi_lo) && (hi_lo <? hi_hi) && (hi_hi <=? scalar_half iw Index)) eqn:Hhi_rng; [|exact None].
  destruct ((0 <? st_c) && (st_c <? scalar_half iw Index) && (st_hi =? st_c + 1)) eqn:Hst_rng; [|exact None].
  destruct (same_fact_boundb facts loA loB) eqn:Hsame_lo; [|exact None].
  destruct (same_fact_boundb facts hiA hiB) eqn:Hsame_hi; [|exact None].
  destruct (same_fact_boundb facts stA stB) eqn:Hsame_st; [|exact None].
  (* 3. Fused body split & alpha-renaming certification *)
  destruct (split_region_at (region_length bodyA) bodyF) as [[FA FB]|] eqn:Esplit; [|exact None].
  destruct (structured_region_eq_dec FA bodyA) as [->|]; [|exact None].
  destruct (infer_region_rename bodyB FB) as [rB_tab|] eqn:ErenB; [|exact None].
  set (rho := rename_or_id ((ivB, ivA) :: rB_tab)).
  set (suppB := ivB :: bound ++ region_defined_ids bodyB).
  destruct (certify_scoped_structured_region suppB rho bodyB FB) as [HscopedB|]; [|exact None].
  destruct (scoped_injectiveb suppB rho) eqn:HinjB; [|exact None].
  destruct (Nat.eqb (rho ivB) ivA) eqn:Hrho_iv; [|exact None].
  destruct (forallb (fun id => Nat.eqb (rho id) id) bound) eqn:Hrho_bound; [|exact None].
  destruct (negb (memb ivA bound)) eqn:HivA_fresh; [|exact None].
  destruct (negb (memb ivB bound)) eqn:HivB_fresh; [|exact None].
  destruct (forallb (fun id => negb (memb id bound)) (region_top_result_ids bodyA)) eqn:HtopA_bound; [|exact None].
  destruct (forallb (fun id => negb (memb (rho id) (region_top_result_ids bodyA))) (region_defined_ids bodyB)) eqn:HtopA_defB; [|exact None].
  (* 4. Footprint, shared tile-owned intermediates, and buffer separation *)
  set (tenv0 := tile_env_of_facts iw facts).
  set (tenvA := (ivA, TiOuterOff 0 0) :: tenv0).
  set (tenvB := (ivB, TiOuterOff 0 0) :: tenv0).
  set (rA := region_load_views bodyA).
  set (wA := region_store_views bodyA).
  set (rB := region_load_views bodyB).
  set (wB := region_store_views bodyB).
  set (shared_raw := filter (fun v => (memb v wA && (memb v rB || memb v wB)) || (memb v rA && memb v wB)) (wA ++ rA)).
  set (owned := infer_shared_owned parameters tenvA tenvB iw (hi_hi - 1) bodyA bodyB (nodup_nat shared_raw)).
  destruct (forallb (view_is_memrefb parameters) (rA ++ wA ++ rB ++ wB)) eqn:Hall_mem; [|exact None].
  destruct (owned_views_validb parameters owned) eqn:Howned_ok; [|exact None].
  destruct (check_region_tile_footprint iw (hi_hi - 1) st_c owned tenvA bodyA) eqn:HfpA; [|exact None].
  destruct (check_region_tile_footprint iw (hi_hi - 1) st_c owned tenvB bodyB) eqn:HfpB; [|exact None].
  destruct (all_pairsb (intra_pair_safeb (map fst parameters) (contract_separations schema) owned) wA (rB ++ wB)) eqn:Hsep1; [|exact None].
  destruct (all_pairsb (intra_pair_safeb (map fst parameters) (contract_separations schema) owned) rA wB) eqn:Hsep2; [|exact None].
  (* 5. Build the equivalence proof *)
  refine (Some {| equiv_region_joint := _ |}).
  intros cfg context base env memory [|first_fuel] [|second_fuel] out final other last
    Scope Context Models Caller Bounded Init First Second;
    cbn [eval_region_in_context] in First, Second; rewrite Context in First, Second;
    cbn [bind_execution] in First, Second; try discriminate.
  destruct (eval_instruction_in_context iw cfg context first_fuel (eval_region_in_context first_fuel iw cfg context)
              (ForInstruction loA hiA stA ivA [] [] [] [] bodyA) env memory)
    as [[localA mA]|r| |r|r] eqn:EforA; cbn [bind_execution] in First; try discriminate.
  pose proof (void_for_preserves_env _ _ _ _ _ _ _ _ _ _ _ _ _ EforA) as ->.
  destruct first_fuel as [|first_fuel']; cbn [eval_region_in_context] in First; rewrite Context in First;
    cbn [bind_execution] in First; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context first_fuel' (eval_region_in_context first_fuel' iw cfg context)
              (ForInstruction loB hiB stB ivB [] [] [] [] bodyB) env mA)
    as [[localB mAB]|r| |r|r] eqn:EforB; cbn [bind_execution] in First; try discriminate.
  pose proof (void_for_preserves_env _ _ _ _ _ _ _ _ _ _ _ _ _ EforB) as ->.
  destruct (eval_instruction_in_context iw cfg context second_fuel (eval_region_in_context second_fuel iw cfg context)
              (ForInstruction loA hiA stA ivA [] [] [] [] bodyF) env memory)
    as [[localF mF2]|r| |r|r] eqn:EforF2; cbn [bind_execution] in Second; try discriminate.
  pose proof (void_for_preserves_env _ _ _ _ _ _ _ _ _ _ _ _ _ EforF2) as ->.
  (* Unpack numeric bounds *)
  apply Bool.andb_true_iff in Hlo_rng as [Hlo_rng1 Hlo_hi]; apply Bool.andb_true_iff in Hlo_rng1 as [Hlo_nn Hlo_lt].
  apply Z.leb_le in Hlo_nn, Hlo_hi; apply Z.ltb_lt in Hlo_lt.
  apply Bool.andb_true_iff in Hhi_rng as [Hhi_rng1 Hhi_hi]; apply Bool.andb_true_iff in Hhi_rng1 as [Hhi_nn Hhi_lt].
  apply Z.leb_le in Hhi_nn, Hhi_hi; apply Z.ltb_lt in Hhi_lt.
  apply Bool.andb_true_iff in Hst_rng as [Hst_rng1 Hst_eq]; apply Bool.andb_true_iff in Hst_rng1 as [Hst_pos Hst_lt].
  apply Z.ltb_lt in Hst_pos, Hst_lt; apply Z.eqb_eq in Hst_eq.
  pose proof (Models loA) as Hmlo; rewrite EloA in Hmlo; destruct Hmlo as [blo [Eblo [lo_z [Eloz [Hlo_wf Hlo_z]]]]]; subst blo.
  pose proof (Models hiA) as Hmhi; rewrite EhiA in Hmhi; destruct Hmhi as [bhi [Ebhi [hi_z [Ehiz [Hhi_wf Hhi_z]]]]]; subst bhi.
  pose proof (Models stA) as Hmst; rewrite EstA in Hmst; destruct Hmst as [bst [Ebst [st_z [Estz [Hst_wf Hst_z]]]]]; subst bst.
  assert (Hst_val : st_z = st_c) by lia; subst st_z.
  assert (Hlk_loA : lookup_scalar env loA = Returned (Bits Index lo_z)) by (unfold lookup_scalar; rewrite Eblo; reflexivity).
  assert (Hlk_hiA : lookup_scalar env hiA = Returned (Bits Index hi_z)) by (unfold lookup_scalar; rewrite Ebhi; reflexivity).
  assert (Hlk_stA : lookup_scalar env stA = Returned (Bits Index st_c)) by (unfold lookup_scalar; rewrite Ebst; reflexivity).
  assert (Hlk_loB : lookup_scalar env loB = Returned (Bits Index lo_z)).
  { rewrite <- (same_fact_boundb_sound _ _ _ _ _ _ _ _ Hsame_lo Models); exact Hlk_loA. }
  assert (Hlk_hiB : lookup_scalar env hiB = Returned (Bits Index hi_z)).
  { rewrite <- (same_fact_boundb_sound _ _ _ _ _ _ _ _ Hsame_hi Models); exact Hlk_hiA. }
  assert (Hlk_stB : lookup_scalar env stB = Returned (Bits Index st_c)).
  { rewrite <- (same_fact_boundb_sound _ _ _ _ _ _ _ _ Hsame_st Models); exact Hlk_stA. }
  assert (Hlv_lo : loop_value iw (Bits Index lo_z) = lo_z) by (cbn; apply signed_nonnegative_index; lia).
  assert (Hlv_hi : loop_value iw (Bits Index hi_z) = hi_z) by (cbn; apply signed_nonnegative_index; lia).
  assert (Hlv_st : loop_value iw (Bits Index st_c) = st_c) by (cbn; apply signed_nonnegative_index; lia).
  (* Unpack contract_environment once for all view checks *)
  destruct Caller as [values [entries [arguments [Hcont [Hatt Hpres]]]]].
  pose proof (nodup_natb_sound _ Hdup_params) as HdupP.
  assert (Hview_ok : forall v, In v (rA ++ wA ++ rB ++ wB) ->
    exists p ty b d,
      find_position v (map fst parameters) = Some p /\
      nth_error parameters p = Some (v, ty) /\
      nth_error values p = Some b /\
      env v = Some b /\
      runtime_view_layout b = Some d /\
      argument_view values p = Some d /\
      match lookup_owned_view owned v with
      | Some kind => view_matches_tile_kind d kind /\ 0 < tile_view_stride kind
      | None => True
      end).
  { intros v HinV.
    rewrite forallb_forall in Hall_mem; pose proof (Hall_mem v HinV) as Hvm.
    unfold view_is_memrefb in Hvm.
    destruct (find_position v (map fst parameters)) as [p|] eqn:Epos; [|discriminate].
    destruct (find_position_nth_param _ _ _ Epos) as [ty HnthP]; rewrite HnthP in Hvm.
    destruct (attach_nth_binding _ _ _ HdupP Hatt p v ty HnthP) as [b [HnthV HargE]].
    pose proof (Hpres v b HargE) as HenvV.
    destruct (param_is_memref_view _ _ _ _ _ _ _ _ _ _ Hcont HnthP HnthV Hvm) as [d [Hlay Harg]].
    exists p, ty, b, d; repeat split; try assumption.
    destruct (lookup_owned_view owned v) as [kind|] eqn:Eown; [|exact I].
    apply lookup_owned_view_in in Eown.
    unfold owned_views_validb in Howned_ok; rewrite forallb_forall in Howned_ok.
    specialize (Howned_ok (v, kind) Eown); cbn in Howned_ok.
    apply Bool.andb_true_iff in Howned_ok as [Hstr Hm_own]; apply Z.ltb_lt in Hstr.
    rewrite Epos, HnthP in Hm_own.
    destruct (param_matches_tile_kindb_sound _ _ _ _ _ _ _ _ _ _ _ Hcont HnthP HnthV Hm_own) as [d' [Hlay' [_ Hmatch]]].
    rewrite Hlay in Hlay'; injection Hlay' as <-; auto. }
  assert (Hvb : forall vs, (forall v, In v vs -> In v (rA ++ wA ++ rB ++ wB)) -> views_bound_in vs owned env).
  { intros vs Hsub v Hv.
    destruct (Hview_ok v (Hsub v Hv)) as [p [ty [b [d [_ [_ [_ [Hev [Hlay [_ Hown]]]]]]]]]].
    exists b, d; repeat split; try assumption.
    destruct (lookup_owned_view owned v); [exact (proj1 Hown) | exact I]. }
  assert (HrA_vb : views_bound_in rA owned env) by (apply Hvb; intros v Hv; apply in_or_app; left; exact Hv).
  assert (HwA_vb : views_bound_in wA owned env) by (apply Hvb; intros v Hv; apply in_or_app; right; apply in_or_app; left; exact Hv).
  assert (HrB_vb : views_bound_in rB owned env) by (apply Hvb; intros v Hv; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Hv).
  assert (HwB_vb : views_bound_in wB owned env) by (apply Hvb; intros v Hv; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact Hv).
  (* Cross-stage separation / tile-ownership *)
  destruct Hcont as [_ [_ [_ [_ [_ [_ Hseps]]]]]].
  assert (Hdisj : forall vA vB bA dA bB dB,
    ((In vA wA /\ In vB rB) \/ (In vA rA /\ In vB wB) \/ (In vA wA /\ In vB wB)) ->
    env vA = Some bA -> runtime_view_layout bA = Some dA ->
    env vB = Some bB -> runtime_view_layout bB = Some dB ->
    view_allocation dA <> view_allocation dB \/
    (exists kA kB,
       lookup_owned_view owned vA = Some kA /\
       lookup_owned_view owned vB = Some kB /\
       storage_bytes (view_element dA) = storage_bytes (view_element dB) /\
       view_offset dA = view_offset dB /\
       tile_view_stride kA = tile_view_stride kB /\
       0 < tile_view_stride kA)).
  { intros vA vB bA dA bB dB Hcase EbA ElA EbB ElB.
    assert (Hsafeb : intra_pair_safeb (map fst parameters) (contract_separations schema) owned vA vB = true).
    { unfold all_pairsb in Hsep1, Hsep2.
      destruct Hcase as [[Hw Hr] | [[Hr Hw] | [Hw1 Hw2]]].
      - rewrite forallb_forall in Hsep1; specialize (Hsep1 vA Hw); rewrite forallb_forall in Hsep1; apply Hsep1, in_or_app; left; exact Hr.
      - rewrite forallb_forall in Hsep2; specialize (Hsep2 vA Hr); rewrite forallb_forall in Hsep2; apply Hsep2; exact Hw.
      - rewrite forallb_forall in Hsep1; specialize (Hsep1 vA Hw1); rewrite forallb_forall in Hsep1; apply Hsep1, in_or_app; right; exact Hw2. }
    assert (HinA : In vA (rA ++ wA ++ rB ++ wB)) by (destruct Hcase as [[H _] | [[H _] | [H _]]]; [apply in_or_app; right; apply in_or_app; left; exact H | apply in_or_app; left; exact H | apply in_or_app; right; apply in_or_app; left; exact H]).
    assert (HinB : In vB (rA ++ wA ++ rB ++ wB)) by (destruct Hcase as [[_ H] | [[_ H] | [_ H]]]; [apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact H | apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact H | apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact H]).
    destruct (Hview_ok vA HinA) as [pA [tyA [bA0 [dA0 [EpA [_ [_ [EvA0 [ElA0 [HargA HownA]]]]]]]]]].
    destruct (Hview_ok vB HinB) as [pB [tyB [bB0 [dB0 [EpB [_ [_ [EvB0 [ElB0 [HargB HownB]]]]]]]]]].
    rewrite EbA in EvA0; injection EvA0 as <-; rewrite ElA in ElA0; injection ElA0 as <-.
    rewrite EbB in EvB0; injection EvB0 as <-; rewrite ElB in ElB0; injection ElB0 as <-.
    unfold intra_pair_safeb in Hsafeb; rewrite EpA, EpB in Hsafeb.
    apply Bool.orb_true_iff in Hsafeb as [Hown_same | Hsep_pair].
    - apply Bool.andb_true_iff in Hown_same as [Hv_eq Hhas_own]; apply Nat.eqb_eq in Hv_eq; subst vB.
      rewrite EbA in EbB; injection EbB as <-; rewrite ElA in ElB; injection ElB as <-.
      destruct (lookup_owned_view owned vA) as [k|] eqn:Ek; [|discriminate].
      right; exists k, k; repeat split; try reflexivity; exact (proj2 HownA).
    - left.
      destruct (separatedb_sound _ _ _ _ Hseps Hsep_pair) as [lv [rv [Hlv [Hrv Hne]]]].
      rewrite HargA in Hlv; injection Hlv as <-; rewrite HargB in Hrv; injection Hrv as <-; exact Hne. }
  (* Single-iteration body composition: bodyA(t) ; bodyB(t) -> bodyF(t) *)
  destruct (split_region_at_sound _ _ _ _ Esplit) as [_ EbodyF].
  apply scoped_injectiveb_sound in HinjB; apply Nat.eqb_eq in Hrho_iv.
  assert (Hbody_comp : forall t a0 a1 a2,
    loop_value iw (Bits Index lo_z) <= t < loop_value iw (Bits Index hi_z) ->
    flat_loop_body iw (eval_region_in_context (S first_fuel') iw cfg context) env ivA bodyA t [] a0 = Returned ([], a1) ->
    flat_loop_body iw (eval_region_in_context first_fuel' iw cfg context) env ivB bodyB t [] a1 = Returned ([], a2) ->
    exists aF,
      flat_loop_body iw (eval_region_in_context (S first_fuel' + first_fuel')%nat iw cfg context) env ivA bodyF t [] a0 = Returned ([], aF) /\
      byte_memory_equiv a2 aF).
  { intros t a0 a1 a2 _ HrunA HrunB.
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ HrunA) as [locA [HbindA HregA]].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ HrunB) as [locB [HbindB HregB]].
    destruct (eval_append_yield_region bodyA FB (S first_fuel') first_fuel' iw cfg context YieldExit [] locA a0 a1
                Context HyA HregA) as [env_mid [Hpres_mid [Hframe_mid Hcomb]]].
    assert (Hagree : scoped_renamed_environment (fun id => In id suppB) rho locB env_mid).
    { intros id HinS.
      destruct (Nat.eq_dec id ivB) as [->|Hne_ivB].
      - rewrite Hrho_iv, (bind_fresh_lookup _ _ _ _ HbindB).
        symmetry; apply Hpres_mid; eapply bind_fresh_lookup; exact HbindA.
      - destruct (in_dec Nat.eq_dec id bound) as [HinB|HnotB].
        + rewrite forallb_forall in Hrho_bound; pose proof (proj1 (Nat.eqb_eq _ _) (Hrho_bound id HinB)) as Hrid; rewrite Hrid.
          assert (Hne_ivA : id <> ivA).
          { intro E; subst id; apply memb_spec in HinB; rewrite HinB in HivA_fresh; discriminate. }
          assert (Hnot_topA : ~ In id (region_top_result_ids bodyA)).
          { intro Htop; rewrite forallb_forall in HtopA_bound; specialize (HtopA_bound id Htop).
            apply memb_spec in HinB; rewrite HinB in HtopA_bound; discriminate. }
          rewrite (bind_fresh_frame _ _ _ _ id HbindB Hne_ivB), (Hframe_mid id Hnot_topA),
                  (bind_fresh_frame _ _ _ _ id HbindA Hne_ivA); reflexivity.
        + assert (HinD : In id (region_defined_ids bodyB)).
          { destruct HinS as [E|HinR]; [exfalso; apply Hne_ivB; symmetry; exact E|].
            apply in_app_or in HinR as [HinB|HinD]; [contradiction | exact HinD]. }
          assert (Hnot_topA : ~ In (rho id) (region_top_result_ids bodyA)).
          { intro Htop; rewrite forallb_forall in HtopA_defB; specialize (HtopA_defB id HinD).
            apply memb_spec in Htop; rewrite Htop in HtopA_defB; discriminate. }
          assert (Hne_ivA : rho id <> ivA).
          { intro E; apply Hne_ivB; apply HinjB; [exact HinS | left; reflexivity | rewrite Hrho_iv; exact E]. }
          assert (Hrho_notB : ~ In (rho id) bound).
          { intro Hrb; apply HnotB.
            rewrite forallb_forall in Hrho_bound; pose proof (proj1 (Nat.eqb_eq _ _) (Hrho_bound (rho id) Hrb)) as Hfix.
            assert (Heq : id = rho id).
            { apply HinjB; [exact HinS | right; apply in_or_app; left; exact Hrb | symmetry; exact Hfix]. }
            rewrite Heq; exact Hrb. }
          rewrite (bind_fresh_frame _ _ _ _ id HbindB Hne_ivB), (Hframe_mid (rho id) Hnot_topA),
                  (bind_fresh_frame _ _ _ _ (rho id) HbindA Hne_ivA),
                  (Bounded id HnotB), (Bounded (rho id) Hrho_notB); reflexivity. }
    pose proof (scoped_structured_region_execution first_fuel' (fun id => In id suppB) rho iw cfg context
                  YieldExit [] bodyB FB locB env_mid a1 [] a2 Context HinjB Hagree HscopedB HregB) as HregFB.
    pose proof (Hcomb [] a2 HregFB) as HregF.
    rewrite EbodyF in HregF.
    exists a2; split; [|apply byte_memory_equiv_refl].
    unfold flat_loop_body; cbn [bind_runtime_values]; rewrite HbindA; cbn [bind_execution]; exact HregF. }
  (* Apply tile_stage_loop_fusion_sound! *)
  destruct (tile_stage_loop_fusion_sound iw cfg context (hi_hi - 1)
              loA hiA stA ivA bodyA loB hiB stB ivB bodyB loA hiA stA ivA bodyF
              env env env (S first_fuel') first_fuel' (S first_fuel' + first_fuel')%nat
              memory mA mA mAB (Bits Index lo_z) (Bits Index hi_z) (Bits Index st_c)
              owned owned tenv0 tenv0
              Context Hlk_loA Hlk_hiA Hlk_stA Hlk_loB Hlk_hiB Hlk_stB Hlk_loA Hlk_hiA Hlk_stA
              ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(rewrite Hlv_st; repeat split; try assumption;
                    intros t _; eapply tile_env_of_facts_models; exact Models)
              Hbody_comp (byte_memory_equiv_refl mA) EforA EforB)
    as [fuelF_loop [mF [EforF HeqF]]].
  destruct (completed_instruction_unique _ _ _ _ _ _ _ _ _ _ _ _ EforF EforF2) as [_ <-].
  destruct (region_memory_equiv iw cfg context first_fuel' expected types rest env mAB mF out final HeqF First)
    as [moved [Moved Equiv]].
  destruct (completed_region_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Moved Second) as [<- <-].
  auto.
Defined.

(** ** 5. Recursive Path Certifier Through Arbitrary Enclosing Void Loops *)

Fixpoint certify_fuse_tile_stages_path (iw : index_width) (scope : thread_execution_context -> Prop)
    (parameters : list (nat * runtime_type)) (schema : input_contract_schema)
    (checker : forall facts instruction, option (contextual_instruction_admission iw scope facts instruction))
    (expected : region_exit) (facts : admission_facts) (bound : list nat)
    (types : list runtime_type) (path : list nat)
    (source candidate : structured_region) {struct source} :
    option (equiv_region_rewrite iw scope parameters schema expected facts bound types source candidate).
Proof.
  destruct source as [k1 ids1 | instrA followingA]; [exact None|].
  destruct candidate as [k2 ids2 | instrF followingF]; [exact None|].
  destruct path as [|pos rest_path]; [exact None|].
  destruct pos as [|pos'].
  - destruct rest_path as [|sub_hd sub_tl].
    + (* Leaf [0]: adjacent void loops ForA; ForB -> ForF *)
      refine (match instrA, followingA, instrF with
              | ForInstruction loA hiA stA ivA [] [] [] [] bodyA,
                RegionDo (ForInstruction loB hiB stB ivB [] [] [] [] bodyB) rest,
                ForInstruction loF hiF stF ivF [] [] [] [] bodyF =>
                  certify_fuse_tile_stages iw scope parameters schema expected facts bound types
                    loA hiA stA ivA bodyA loB hiB stB ivB bodyB rest loF hiF stF ivF bodyF followingF
              | _, _, _ => None
              end).
    + (* Descending into enclosing void loop: 0 :: sub_hd :: sub_tl *)
      refine (match instrA, instrF with
              | ForInstruction loA hiA stA ivA [] [] [] [] bodyA,
                ForInstruction loF hiF stF ivF [] [] [] [] bodyF => _
              | _, _ => None
              end).
      destruct (Nat.eq_dec loA loF) as [<-|]; [|exact None].
      destruct (Nat.eq_dec hiA hiF) as [<-|]; [|exact None].
      destruct (Nat.eq_dec stA stF) as [<-|]; [|exact None].
      destruct (Nat.eq_dec ivA ivF) as [<-|]; [|exact None].
      destruct (structured_region_eq_dec followingA followingF) as [<-|]; [|exact None].
      destruct (derive_loop_geometry facts loA hiA stA) as [geometry|]; [|exact None].
      destruct (check_mapped_loop_geometry iw facts loA hiA stA geometry) eqn:Hgeom; [|exact None].
      destruct (admission_bind facts ivA (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts loA geometry)))
        as [localfacts|] eqn:Hind; [|exact None].
      destruct (certify_fuse_tile_stages_path iw scope parameters schema checker
                  YieldExit localfacts (ivA :: bound) [] (sub_hd :: sub_tl) bodyA bodyF)
        as [nested|]; [|exact None].
      exact (Some (equiv_enclosing_void_loop iw scope parameters schema expected facts bound types
                     loA hiA stA ivA bodyA bodyF followingA geometry localfacts Hgeom Hind nested)).
  - (* S pos' :: rest_path: unchanged admitted instruction followed by tail *)
    destruct (structured_instruction_eq_dec instrA instrF) as [<-|]; [|exact None].
    destruct (certify_precise_contextual_instruction iw scope checker facts instrA) as [checked|]; [|exact None].
    destruct (certify_fuse_tile_stages_path iw scope parameters schema checker expected
                (contextual_instruction_next _ _ _ _ checked)
                (instruction_result_ids instrA ++ bound) types (pos' :: rest_path) followingA followingF)
      as [tail|]; [|exact None].
    exact (Some (equiv_same_then_rewrite iw scope parameters schema expected facts bound types
                   instrA followingA followingF checked tail)).
Defined.
