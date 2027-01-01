(** * Multi-stage tile loop fusion, tile-slice ownership, and scratchpad demotion.

    Provides an axiom-free operational theory (Layer 1, 0 TCB, zero [Reals],
    zero [Flocq]) for fusing two sequential void outer loops [ForA; ForB] over
    the same domain [(lo, hi, step)] ([step > 0]) with arbitrary nested
    [For]/[If]/[Load]/[Store]/[Floating]/[Scalar] bodies:

    1. **Cell-level memory footprint & commutation**:
       General operational locality ([region_footprint_ok]) and pairwise
       commutation ([tile_stage_regions_commute]) for arbitrary nested regions,
       allowing intra-stage self-reads/accumulators ([R_A ∩ W_A <> ∅] and
       [R_B ∩ W_B <> ∅]).

    2. **Tile-slice ownership (all 3 NKIBench indexing patterns)**:
       Unified byte-slice predicate [tile_byte_slice B base S s t addr] with
       decidable syntactic index provenance checking:
       - Pattern 1: direct 1D index [T[iv]] / [T[iv + r]] ([0 <= r < s])
       - Pattern 2: flat row-major [T[row * C + col]] ([t <= row < t + s], [0 <= col < C])
       - Pattern 3: multi-dimensional [T[row, ...]] with non-overlapping leading stride

    3. **Loop fusion ([tile_stage_loop_fusion_sound])**:
       By induction on the iteration list (bubbling [B(t_0)] left past
       [A(t_1); ...; A(t_{n-1})]), proves exact [byte_memory_equiv] for BOTH
       producer-consumer fusion ([W_A ∩ R_B <> ∅]) and sibling horizontal
       fusion ([W_A ∩ R_B = ∅]).

    4. **Dead-intermediate tile scratchpad demotion ([tile_scratchpad_demotion_sound])**:
       Proves that replacing a dead HBM intermediate [T] (or a pair [T1, T2]
       for 3-stage sibling pipelines) with tile-sized
       [WorkgroupAttribution]/[PrivateAttribution] scratchpad reservation(s)
       (backed by [StaticAttributions.attribution_descriptor], with shifted
       tile-local indices) preserves exact byte memory on all caller
       allocations outside [T] ([byte_memory_equiv_outside (view_allocation T)]).

    5. **Decidable 2-kernel and 3-kernel fusion checks**:
       [tile_stage_kernel_check] / [tile_stage_kernel_fusion] and
       [tile_stage_sibling_kernel_check] / [tile_stage_sibling_kernel_fusion]. *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome
  RuntimeBinding RuntimeTypes Structured RuntimeStructured StructuredIR StaticStructured
  RuntimeMemory SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref RankedLayout
  MemoryEquivalence OperationalMemory KernelArguments LaunchContext FiniteMemory
  StaticScratch StaticAttributions Invocation NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses.base Require Import ContractArguments Deciders.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import StoreViewFrame IterationFootprints
  StructuredBindingFrame ScopedStructuredRenaming StructuredEquality
  StructuredFuelMonotonicity RegionComparison.
From Kcert.Analyses.reindex Require Import RegionMemoryEquiv.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexLoop
  SameIndexTransport SameIndexIteration SameIndexForm.
Import ListNotations.
Open Scope list_scope.
Open Scope Z_scope.

(** ** 1. Region Load Views, Identifiers, and Yield-Region Concatenation *)

Fixpoint region_load_views (region : structured_region) : list nat :=
  match region with
  | RegionEnd _ _ => []
  | RegionDo instruction next => instruction_load_views instruction ++ region_load_views next
  end
with instruction_load_views (instruction : structured_instruction) : list nat :=
  match instruction with
  | LoadInstruction _ view _ => [view]
  | IfInstruction _ _ _ yes no => region_load_views yes ++ region_load_views no
  | ForInstruction _ _ _ _ _ _ _ _ body => region_load_views body
  | _ => []
  end.

Fixpoint region_top_result_ids (region : structured_region) : list nat :=
  match region with
  | RegionEnd _ _ => []
  | RegionDo instruction next => instruction_result_ids instruction ++ region_top_result_ids next
  end.

Fixpoint region_defined_ids (region : structured_region) : list nat :=
  match region with
  | RegionEnd _ _ => []
  | RegionDo instruction next => instruction_defined_ids instruction ++ region_defined_ids next
  end
with instruction_defined_ids (instruction : structured_instruction) : list nat :=
  match instruction with
  | IfInstruction _ results _ yes no => results ++ region_defined_ids yes ++ region_defined_ids no
  | ForInstruction _ _ _ induction arguments _ results _ body =>
      results ++ induction :: arguments ++ region_defined_ids body
  | _ => instruction_result_ids instruction
  end.

Fixpoint region_ends_yield_emptyb (region : structured_region) : bool :=
  match region with
  | RegionEnd YieldExit [] => true
  | RegionEnd _ _ => false
  | RegionDo _ next => region_ends_yield_emptyb next
  end.

Fixpoint append_yield_region (first second : structured_region) : structured_region :=
  match first with
  | RegionEnd YieldExit [] => second
  | RegionEnd kind ids => RegionEnd kind ids
  | RegionDo instruction next => RegionDo instruction (append_yield_region next second)
  end.

Fixpoint region_length (region : structured_region) : nat :=
  match region with
  | RegionEnd _ _ => O
  | RegionDo _ next => S (region_length next)
  end.

Fixpoint split_region_at (n : nat) (region : structured_region) : option (structured_region * structured_region) :=
  match n with
  | O => Some (RegionEnd YieldExit [], region)
  | S k =>
      match region with
      | RegionDo instr next =>
          match split_region_at k next with
          | Some (pref, suff) => Some (RegionDo instr pref, suff)
          | None => None
          end
      | RegionEnd _ _ => None
      end
  end.

Lemma split_region_at_sound : forall n region pref suff,
  split_region_at n region = Some (pref, suff) ->
  region_ends_yield_emptyb pref = true /\ append_yield_region pref suff = region.
Proof.
  induction n as [|n IH]; intros region pref suff H; cbn in H.
  - injection H as <- <-. split; reflexivity.
  - destruct region as [kind ids|instr next]; [discriminate|].
    destruct (split_region_at n next) as [[p s]|] eqn:Es; [|discriminate].
    injection H as <- <-.
    destruct (IH next p s Es) as [Hy Happ].
    cbn; split; [exact Hy | rewrite Happ; reflexivity].
Qed.

Lemma split_region_at_append : forall first second,
  region_ends_yield_emptyb first = true ->
  split_region_at (region_length first) (append_yield_region first second) = Some (first, second).
Proof.
  induction first as [kind ids|instr next IH]; intros second Hy; cbn in *.
  - destruct kind, ids; try discriminate; reflexivity.
  - rewrite (IH second Hy); reflexivity.
Qed.

Lemma eval_instruction_outside_results : forall iw cfg context fuel run instr env memory local final id,
  eval_instruction_in_context iw cfg context fuel run instr env memory = Returned (local, final) ->
  ~ In id (instruction_result_ids instr) ->
  local id = env id.
Proof.
  intros iw cfg context fuel run instr env memory local final id E Hnot.
  destruct instr; unfold eval_instruction_in_context in E;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  - destruct (lookup_scalars env operands) as [args|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (eval_scalar iw operation args) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result (ScalarBinding v)) as [nxt|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hnot; left; symmetry; exact Heq].
  - destruct (lookup_runtime_view env view) as [d|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) memory d args) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result v) as [nxt|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hnot; left; symmetry; exact Heq].
  - destruct (lookup_runtime_view env view) as [d|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_binding env value) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) memory d args v) as [m'|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; reflexivity.
  - destruct (lookup_runtime_view env view) as [d|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env dimension) as [dim|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_dim iw d dim) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result (ScalarBinding v)) as [nxt|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hnot; left; symmetry; exact Heq].
  - eapply bind_binding_result_frame; [exact E | intro Heq; apply Hnot; left; symmetry; exact Heq].
  - eapply bind_binding_result_frame; [exact E | intro Heq; apply Hnot; left; symmetry; exact Heq].
  - destruct context as [|limits physical]; [discriminate|].
    destruct (lookup_scalars env operands) as [args|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (eval_gpu_identity iw limits physical operation args) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result (ScalarBinding v)) as [nxt|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hnot; left; symmetry; exact Heq].
  - destruct (lookup_scalar env condition) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    unfold bind_instruction_results in E.
    destruct (eval_runtime_if iw types v _ _ memory) as [[vs m']|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (bind_runtime_values env results vs) as [nxt|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; eapply bind_runtime_values_frame; [exact Eb | exact Hnot].
  - destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env step) as [st|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_bindings env initial) as [vs|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); [|discriminate].
    unfold bind_instruction_results in E.
    destruct (eval_runtime_for fuel iw types _ lo hi st vs memory) as [[out m']|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (bind_runtime_values env results out) as [nxt|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; eapply bind_runtime_values_frame; [exact Eb | exact Hnot].
  - destruct (lookup_bindings env operands) as [args|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (eval_floating_in (config_hardware cfg) iw operation args) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result v) as [nxt|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hnot; left; symmetry; exact Heq].
Qed.

Theorem eval_append_yield_region :
  forall bodyA bodyB fuelA fuelB iw cfg context expected types env m0 m1,
    check_execution_context iw context = Returned tt ->
    region_ends_yield_emptyb bodyA = true ->
    eval_region_in_context fuelA iw cfg context YieldExit [] bodyA env m0 = Returned ([], m1) ->
    exists env_after,
      existing_bindings_preserved env env_after /\
      (forall id, ~ In id (region_top_result_ids bodyA) -> env_after id = env id) /\
      (forall vals m2,
         eval_region_in_context fuelB iw cfg context expected types bodyB env_after m1 = Returned (vals, m2) ->
         eval_region_in_context (fuelA + fuelB)%nat iw cfg context expected types
           (append_yield_region bodyA bodyB) env m0 = Returned (vals, m2)).
Proof.
  induction bodyA as [kind ids|instr next IH];
    intros bodyB fuelA fuelB iw cfg context expected types env m0 m1 Hctx Hy HrunA.
  - destruct kind, ids; cbn in Hy; try discriminate.
    destruct fuelA as [|fuelA']; cbn [eval_region_in_context] in HrunA; rewrite Hctx in HrunA;
      cbn [bind_execution] in HrunA; [discriminate|].
    unfold check_runtime_region_result, check_typed_region_result in HrunA; cbn in HrunA.
    injection HrunA as <-.
    exists env; split; [intros id v E; exact E | split; [intros id _; reflexivity|]].
    intros vals m2 HrunB.
    eapply region_complete_more_fuel; [|exact HrunB]; lia.
  - destruct fuelA as [|fuelA']; cbn [eval_region_in_context] in HrunA; rewrite Hctx in HrunA;
      cbn [bind_execution] in HrunA; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuelA'
                (eval_region_in_context fuelA' iw cfg context) instr env m0)
      as [[local mid]|r| |r|r] eqn:Estep; cbn [bind_execution] in HrunA; try discriminate.
    cbn [region_ends_yield_emptyb] in Hy.
    destruct (IH bodyB fuelA' fuelB iw cfg context expected types local mid m1 Hctx Hy HrunA)
      as [env_after [Hpres [Hframe Hcomb]]].
    exists env_after; repeat split.
    + intros id v Ev; apply Hpres; eapply structured_instruction_preserves_existing; eassumption.
    + intros id Hnot; cbn [region_top_result_ids] in Hnot.
      rewrite Hframe by (intro Hin; apply Hnot; apply in_or_app; right; exact Hin).
      eapply eval_instruction_outside_results;
        [exact Estep | intro Hin; apply Hnot; apply in_or_app; left; exact Hin].
    + intros vals m2 HrunB.
      cbn [Nat.add append_yield_region eval_region_in_context]; rewrite Hctx; cbn [bind_execution].
      pose proof (instruction_complete_more_fuel iw cfg context fuelA' (fuelA' + fuelB)%nat
        (eval_region_in_context fuelA' iw cfg context)
        (eval_region_in_context (fuelA' + fuelB)%nat iw cfg context)
        instr env m0 local mid ltac:(lia)
        (fun e ts b en m vs n H => region_complete_more_fuel fuelA' (fuelA' + fuelB)%nat iw cfg context e ts b en m vs n ltac:(lia) H)
        Estep) as Estep'.
      rewrite Estep'; cbn [bind_execution].
      apply Hcomb; exact HrunB.
Qed.

Theorem eval_append_yield_region_inv :
  forall bodyA bodyB fuel iw cfg context expected types env m0 vals m2,
    check_execution_context iw context = Returned tt ->
    region_ends_yield_emptyb bodyA = true ->
    eval_region_in_context fuel iw cfg context expected types
      (append_yield_region bodyA bodyB) env m0 = Returned (vals, m2) ->
    exists fuelA fuelB env_after m1,
      (fuelA <= fuel)%nat /\ (fuelB <= fuel)%nat /\
      existing_bindings_preserved env env_after /\
      (forall id, ~ In id (region_top_result_ids bodyA) -> env_after id = env id) /\
      eval_region_in_context fuelA iw cfg context YieldExit [] bodyA env m0 = Returned ([], m1) /\
      eval_region_in_context fuelB iw cfg context expected types bodyB env_after m1 = Returned (vals, m2).
Proof.
  induction bodyA as [kind ids|instr next IH];
    intros bodyB fuel iw cfg context expected types env m0 vals m2 Hctx Hy Hrun.
  - destruct kind, ids; cbn in Hy; try discriminate.
    cbn [append_yield_region] in Hrun.
    destruct fuel as [|fuel']; [cbn in Hrun; rewrite Hctx in Hrun; discriminate|].
    exists 1%nat, (S fuel'), env, m0.
    split; [lia | split; [lia | split; [intros id v E; exact E | split; [intros id _; reflexivity | split; [| exact Hrun]]]]].
    cbn [eval_region_in_context]; rewrite Hctx; reflexivity.
  - destruct fuel as [|fuel']; cbn [append_yield_region eval_region_in_context] in Hrun;
      rewrite Hctx in Hrun; cbn [bind_execution] in Hrun; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel'
                (eval_region_in_context fuel' iw cfg context) instr env m0)
      as [[local mid]|r| |r|r] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
    cbn [region_ends_yield_emptyb] in Hy.
    destruct (IH bodyB fuel' iw cfg context expected types local mid vals m2 Hctx Hy Hrun)
      as [fuelA [fuelB [env_after [m1 [HfA [HfB [Hpres [Hframe [HrunA HrunB]]]]]]]]].
    exists (S fuel'), fuelB, env_after, m1; repeat split; try lia.
    + intros id v Ev; apply Hpres; eapply structured_instruction_preserves_existing; eassumption.
    + intros id Hnot; cbn [region_top_result_ids] in Hnot.
      rewrite Hframe by (intro Hin; apply Hnot; apply in_or_app; right; exact Hin).
      eapply eval_instruction_outside_results;
        [exact Estep | intro Hin; apply Hnot; apply in_or_app; left; exact Hin].
    + cbn [eval_region_in_context]; rewrite Hctx; cbn [bind_execution].
      rewrite Estep; cbn [bind_execution].
      eapply region_complete_more_fuel; [exact HfA | exact HrunA].
    + exact HrunB.
Qed.

(** ** 2. Cell-Level Memory Footprint & General Commutation Theory *)

Definition memory_headers_eq (m n : byte_memory) : Prop :=
  forall id,
    match m id, n id with
    | None, None => True
    | Some a, Some b => allocation_header a = allocation_header b
    | _, _ => False
    end.

Definition cells_eq (m n : byte_memory) (id : nat) (addr : Z) : Prop :=
  match m id, n id with
  | None, None => True
  | Some a, Some b => allocation_cells a addr = allocation_cells b addr
  | _, _ => False
  end.

Definition memory_agree_on (P : nat -> Z -> Prop) (m n : byte_memory) : Prop :=
  memory_headers_eq m n /\ forall id addr, P id addr -> cells_eq m n id addr.

Definition same_memory_effect (W : nat -> Z -> Prop) (m1 m1' m2 m2' : byte_memory) : Prop :=
  memory_headers_eq m1 m1' /\
  memory_headers_eq m2 m2' /\
  memory_headers_eq m1 m2 /\
  forall id addr,
    (cells_eq m1' m2' id addr /\ W id addr) \/
    (cells_eq m1' m1 id addr /\ cells_eq m2' m2 id addr).

Lemma memory_headers_eq_refl : forall m, memory_headers_eq m m.
Proof. intros m id; destruct (m id); [reflexivity | exact I]. Qed.

Lemma memory_headers_eq_sym : forall m n, memory_headers_eq m n -> memory_headers_eq n m.
Proof.
  intros m n H id; specialize (H id); destruct (m id), (n id); try contradiction; auto.
Qed.

Lemma memory_headers_eq_trans : forall m n p,
  memory_headers_eq m n -> memory_headers_eq n p -> memory_headers_eq m p.
Proof.
  intros m n p H1 H2 id; specialize (H1 id); specialize (H2 id);
    destruct (m id), (n id), (p id); try contradiction; try exact I; congruence.
Qed.

Lemma cells_eq_refl : forall m id addr, cells_eq m m id addr.
Proof. intros m id addr; unfold cells_eq; destruct (m id); [reflexivity | exact I]. Qed.

Lemma cells_eq_sym : forall m n id addr, cells_eq m n id addr -> cells_eq n m id addr.
Proof.
  intros m n id addr H; unfold cells_eq in *; destruct (m id), (n id); try contradiction; auto.
Qed.

Lemma cells_eq_trans : forall m n p id addr,
  cells_eq m n id addr -> cells_eq n p id addr -> cells_eq m p id addr.
Proof.
  intros m n p id addr H1 H2; unfold cells_eq in *;
    destruct (m id), (n id), (p id); try contradiction; try exact I; congruence.
Qed.

Lemma byte_memory_equiv_of_headers_cells : forall m n,
  memory_headers_eq m n ->
  (forall id addr, cells_eq m n id addr) ->
  byte_memory_equiv m n.
Proof.
  intros m n Hh Hc id; specialize (Hh id);
    destruct (m id) as [a|] eqn:Em, (n id) as [b|] eqn:En; try contradiction; [|exact I].
  split; [exact Hh | intro addr; pose proof (Hc id addr) as Hca; unfold cells_eq in Hca; rewrite Em, En in Hca; exact Hca].
Qed.

Lemma memory_agree_on_refl : forall P m, memory_agree_on P m m.
Proof. intros P m; split; [apply memory_headers_eq_refl | intros; apply cells_eq_refl]. Qed.

Lemma same_memory_effect_refl : forall W m1 m2,
  memory_headers_eq m1 m2 -> same_memory_effect W m1 m1 m2 m2.
Proof.
  intros W m1 m2 Hh; repeat split; try apply memory_headers_eq_refl; try exact Hh.
  intros id addr; right; split; apply cells_eq_refl.
Qed.

Lemma same_memory_effect_trans : forall W m1 m1m m1' m2 m2m m2',
  same_memory_effect W m1 m1m m2 m2m ->
  same_memory_effect W m1m m1' m2m m2' ->
  same_memory_effect W m1 m1' m2 m2'.
Proof.
  intros W m1 m1m m1' m2 m2m m2' [H1a [H2a [H12a Ha]]] [H1b [H2b [H12b Hb]]].
  repeat split.
  - eapply memory_headers_eq_trans; [exact H1a | exact H1b].
  - eapply memory_headers_eq_trans; [exact H2a | exact H2b].
  - exact H12a.
  - intros id addr.
    destruct (Hb id addr) as [[Heqb Hwb] | [H1eq H2eq]].
    + left; split; assumption.
    + destruct (Ha id addr) as [[Heqa Hwa] | [H1a' H2a']].
      * left; split; [|exact Hwa].
        eapply cells_eq_trans; [exact H1eq | eapply cells_eq_trans; [exact Heqa | apply cells_eq_sym; exact H2eq]].
      * right; split; [eapply cells_eq_trans; [exact H1eq | exact H1a'] | eapply cells_eq_trans; [exact H2eq | exact H2a']].
Qed.

Lemma memory_agree_after_same_effect : forall R W m1 m1' m2 m2',
  memory_agree_on R m1 m2 ->
  same_memory_effect W m1 m1' m2 m2' ->
  memory_agree_on R m1' m2'.
Proof.
  intros R W m1 m1' m2 m2' [Hh Hr] [H1 [H2 [H12 Heff]]].
  split.
  - eapply memory_headers_eq_trans; [apply memory_headers_eq_sym; exact H1|].
    eapply memory_headers_eq_trans; [exact H12 | exact H2].
  - intros id addr Haddr.
    destruct (Heff id addr) as [[Heq _] | [H1e H2e]].
    + exact Heq.
    + eapply cells_eq_trans; [exact H1e|].
      eapply cells_eq_trans; [apply Hr; exact Haddr | apply cells_eq_sym; exact H2e].
Qed.

Lemma same_memory_effect_weaken : forall (W1 W2 : nat -> Z -> Prop) m1 m1' m2 m2',
  (forall id addr, W1 id addr -> W2 id addr) ->
  same_memory_effect W1 m1 m1' m2 m2' ->
  same_memory_effect W2 m1 m1' m2 m2'.
Proof.
  intros W1 W2 m1 m1' m2 m2' Hsub [H1 [H2 [H12 Heff]]].
  repeat split; try assumption.
  intros id addr; destruct (Heff id addr) as [[Heq Hw] | Hkeep]; [left; split; auto | right; exact Hkeep].
Qed.

(** Semantic cell-level footprint compliance for arbitrary structured regions. *)
Definition region_footprint_ok iw cfg context (R W : nat -> Z -> Prop)
    expected types body env : Prop :=
  forall fuel m1 m2 vals m1',
    memory_agree_on R m1 m2 ->
    eval_region_in_context fuel iw cfg context expected types body env m1 = Returned (vals, m1') ->
    exists m2',
      eval_region_in_context fuel iw cfg context expected types body env m2 = Returned (vals, m2') /\
      same_memory_effect W m1 m1' m2 m2'.

Lemma region_footprint_ok_weaken : forall iw cfg context (R1 R2 W1 W2 : nat -> Z -> Prop)
    expected types body env,
  (forall id addr, R1 id addr -> R2 id addr) ->
  (forall id addr, W1 id addr -> W2 id addr) ->
  region_footprint_ok iw cfg context R1 W1 expected types body env ->
  region_footprint_ok iw cfg context R2 W2 expected types body env.
Proof.
  intros iw cfg context R1 R2 W1 W2 expected types body env HR HW Hok fuel m1 m2 vals m1' [Hh Hag] Hrun.
  destruct (Hok fuel m1 m2 vals m1' (conj Hh (fun id addr H => Hag id addr (HR id addr H))) Hrun)
    as [m2' [Hrun2 Heff]].
  exists m2'; split; [exact Hrun2 | eapply same_memory_effect_weaken; eassumption].
Qed.

(** Load and store cell-level transport lemmas. *)
Lemma eval_memref_load_agree_slice : forall iw cfg ctx m1 m2 d args offset,
  memory_headers_eq m1 m2 ->
  resolve_memref_access iw d args = Returned offset ->
  (forall addr, offset <= addr < offset + Z.of_nat (storage_bytes (view_element d)) ->
     cells_eq m1 m2 (view_allocation d) addr) ->
  eval_memref_load iw cfg ctx m1 d args = eval_memref_load iw cfg ctx m2 d args.
Proof.
  intros iw cfg ctx m1 m2 d args offset Hh Hres Hcells.
  unfold eval_memref_load, admit_descriptor, eval_byte_load.
  pose proof (Hh (view_allocation d)) as Hd.
  destruct (descriptor_shape_check iw d); cbn [bind_execution]; [|reflexivity].
  destruct (m1 (view_allocation d)) as [a|] eqn:Em1, (m2 (view_allocation d)) as [b|] eqn:Em2;
    try contradiction; [|reflexivity].
  destruct (allocation_header_checks cfg ctx ReadAccess offset (view_element d) a b Hd) as [Hval Hacc].
  rewrite Hval, (descriptor_allocation_header_check iw a b d Hd).
  destruct (allocation_validb cfg b); cbn [bind_execution]; [|reflexivity].
  destruct (descriptor_allocation_check iw b d); cbn [bind_execution]; [|reflexivity].
  rewrite Hres; cbn [bind_execution]; rewrite Hacc.
  destruct (byte_access_check cfg ctx ReadAccess b offset (view_element d)); [|reflexivity].
  rewrite (read_bytes_extensional (storage_bytes (view_element d)) (allocation_cells a) (allocation_cells b) offset).
  - reflexivity.
  - intros addr Hrange; pose proof (Hcells addr Hrange) as Hc;
      unfold cells_eq in Hc; rewrite Em1, Em2 in Hc; exact Hc.
Qed.

Lemma eval_runtime_load_agree_slice : forall iw cfg ctx m1 m2 binding d args offset,
  runtime_view_layout binding = Some d ->
  memory_headers_eq m1 m2 ->
  resolve_memref_access iw d args = Returned offset ->
  (forall addr, offset <= addr < offset + Z.of_nat (storage_bytes (view_element d)) ->
     cells_eq m1 m2 (view_allocation d) addr) ->
  eval_runtime_memref_load iw cfg ctx m1 binding args =
  eval_runtime_memref_load iw cfg ctx m2 binding args.
Proof.
  intros iw cfg ctx m1 m2 binding d args offset Hlay Hh Hres Hcells.
  rewrite !runtime_load_erasure_equation, Hlay.
  destruct (runtime_view_check binding); [|reflexivity].
  rewrite (eval_memref_load_agree_slice iw cfg ctx m1 m2 d args offset Hh Hres Hcells); reflexivity.
Qed.

Lemma eval_runtime_store_same_effect : forall iw cfg ctx (W : nat -> Z -> Prop) m1 m2 binding d args value m1' offset,
  runtime_view_layout binding = Some d ->
  memory_headers_eq m1 m2 ->
  resolve_memref_access iw d args = Returned offset ->
  (forall addr, offset <= addr < offset + Z.of_nat (storage_bytes (view_element d)) ->
     W (view_allocation d) addr) ->
  eval_runtime_memref_store iw cfg ctx m1 binding args value = Returned m1' ->
  exists m2',
    eval_runtime_memref_store iw cfg ctx m2 binding args value = Returned m2' /\
    same_memory_effect W m1 m1' m2 m2'.
Proof.
  intros iw cfg ctx W m1 m2 binding d args value m1' offset Hlay Hh Hres Hw Hstore.
  rewrite runtime_store_erasure_equation, Hlay in Hstore.
  destruct (runtime_view_check binding) eqn:Hvc; [|discriminate].
  destruct (runtime_store_value binding value) as [scalar|r| |r|r] eqn:Hsv;
    cbn [bind_execution] in Hstore; try discriminate.
  unfold eval_memref_store, admit_descriptor, eval_byte_store in Hstore.
  destruct (descriptor_shape_check iw d) eqn:Hsh; cbn [bind_execution] in Hstore; [|discriminate].
  pose proof (Hh (view_allocation d)) as Hd.
  destruct (m1 (view_allocation d)) as [a|] eqn:Em1; [|discriminate].
  destruct (m2 (view_allocation d)) as [b|] eqn:Em2; [|contradiction].
  destruct (allocation_header_checks cfg ctx WriteAccess offset (view_element d) a b Hd) as [Hval Hacc].
  destruct (allocation_validb cfg a) eqn:Hva; cbn [bind_execution] in Hstore; [|discriminate].
  destruct (descriptor_allocation_check iw a d) eqn:Hda; cbn [bind_execution] in Hstore; [|discriminate].
  rewrite Hres in Hstore; cbn [bind_execution] in Hstore.
  destruct scalar as [ty bits|ty]; [|discriminate].
  destruct (scalar_type_eqb ty (storage_type (view_element d)) && value_wfb iw (Bits ty bits)) eqn:Hty;
    [|discriminate].
  destruct (byte_access_check cfg ctx WriteAccess a offset (view_element d)) eqn:Hba; [|discriminate].
  injection Hstore as <-.
  set (bs := encode_integer (config_byte_order cfg) (view_element d) bits).
  set (m2' := replace_allocation m2 (view_allocation d) (with_cells b (write_bytes (allocation_cells b) offset bs))).
  exists m2'; split.
  - assert (Hvb : allocation_validb cfg b = true) by congruence.
    assert (Hdb : descriptor_allocation_check iw b d = true) by (rewrite <- (descriptor_allocation_header_check iw a b d Hd); exact Hda).
    assert (Hbb : byte_access_check cfg ctx WriteAccess b offset (view_element d) = true) by congruence.
    rewrite runtime_store_erasure_equation, Hvc, Hlay, Hsv; cbn.
    unfold eval_memref_store, admit_descriptor, eval_byte_store.
    rewrite Hsh, Em2, Hvb, Hdb; cbn [bind_execution]; rewrite Hres; cbn [bind_execution]; rewrite Hty, Hbb; reflexivity.
  - repeat split; try exact Hh.
    + intro id; unfold replace_allocation; destruct (Nat.eqb id (view_allocation d)) eqn:Eid.
      * apply Nat.eqb_eq in Eid; subst id; rewrite Em1; reflexivity.
      * destruct (m1 id); [reflexivity | exact I].
    + intro id; unfold m2', replace_allocation; destruct (Nat.eqb id (view_allocation d)) eqn:Eid.
      * apply Nat.eqb_eq in Eid; subst id; rewrite Em2; reflexivity.
      * destruct (m2 id); [reflexivity | exact I].
    + intros id addr.
      destruct (Nat.eq_dec id (view_allocation d)) as [->|Hne].
      * unfold cells_eq, m2'; rewrite !replace_allocation_same, Em1, Em2; cbn [with_cells allocation_cells].
        unfold write_bytes.
        destruct ((offset <=? addr) && (addr <? offset + Z.of_nat (length bs))) eqn:Hin.
        -- left; split; [reflexivity | apply Hw].
           apply Bool.andb_true_iff in Hin as [Hlo Hhi]; apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi.
           unfold bs in Hhi; rewrite encode_integer_length in Hhi; lia.
        -- right; split; reflexivity.
      * right; unfold cells_eq, m2'; rewrite !replace_allocation_other by exact Hne; split; apply cells_eq_refl.
Qed.

(** ** Core Pairwise Commutation Theorem for Arbitrary Nested Regions *)
Theorem tile_stage_regions_commute :
  forall iw cfg context (RA WA RB WB : nat -> Z -> Prop)
         bodyA bodyB envA envB fuelA fuelB m0 mA mAB,
    region_footprint_ok iw cfg context RA WA YieldExit [] bodyA envA ->
    region_footprint_ok iw cfg context RB WB YieldExit [] bodyB envB ->
    (forall id addr, WA id addr -> ~ RB id addr) ->
    (forall id addr, WB id addr -> ~ RA id addr) ->
    (forall id addr, WA id addr -> ~ WB id addr) ->
    eval_region_in_context fuelA iw cfg context YieldExit [] bodyA envA m0 = Returned ([], mA) ->
    eval_region_in_context fuelB iw cfg context YieldExit [] bodyB envB mA = Returned ([], mAB) ->
    exists mB mBA,
      eval_region_in_context fuelB iw cfg context YieldExit [] bodyB envB m0 = Returned ([], mB) /\
      eval_region_in_context fuelA iw cfg context YieldExit [] bodyA envA mB = Returned ([], mBA) /\
      byte_memory_equiv mAB mBA.
Proof.
  intros iw cfg context RA WA RB WB bodyA bodyB envA envB fuelA fuelB m0 mA mAB
    HokA HokB Hraw Hwar Hwaw HrunA HrunB.
  destruct (HokA fuelA m0 m0 [] mA (memory_agree_on_refl RA m0) HrunA) as [mA' [HrunA' HeffA0]].
  rewrite HrunA in HrunA'; injection HrunA' as <-.
  assert (HagreeB : memory_agree_on RB mA m0).
  { destruct HeffA0 as [HhA [_ [_ HcA]]].
    split; [apply memory_headers_eq_sym; exact HhA|].
    intros id addr Hrb.
    destruct (HcA id addr) as [[_ Hwa] | [Hce _]]; [exfalso; exact (Hraw id addr Hwa Hrb) | exact Hce]. }
  destruct (HokB fuelB mA m0 [] mAB HagreeB HrunB) as [mB [HrunB0 HeffB]].
  assert (HagreeA : memory_agree_on RA m0 mB).
  { destruct HeffB as [_ [HhB [_ HcB]]].
    split; [exact HhB|].
    intros id addr Hra.
    destruct (HcB id addr) as [[_ Hwb] | [_ Hce]]; [exfalso; exact (Hwar id addr Hwb Hra) | apply cells_eq_sym; exact Hce]. }
  destruct (HokA fuelA m0 mB [] mA HagreeA HrunA) as [mBA [HrunAB HeffA]].
  exists mB, mBA; split; [exact HrunB0 | split; [exact HrunAB|]].
  apply byte_memory_equiv_of_headers_cells.
  - destruct HeffB as [HhAB [HhB [HhA0 _]]].
    destruct HeffA as [_ [HhBA _]].
    eapply memory_headers_eq_trans; [apply memory_headers_eq_sym; exact HhAB|].
    eapply memory_headers_eq_trans; [exact HhA0|].
    eapply memory_headers_eq_trans; [exact HhB | exact HhBA].
  - intros id addr.
    destruct HeffB as [_ [_ [_ HcB]]].
    destruct HeffA as [_ [_ [_ HcA]]].
    destruct (HcB id addr) as [[Hbm Hwb] | [Hba Hb0]];
    destruct (HcA id addr) as [[Ham Hwa] | [Ha0 Hba']].
    + exfalso; exact (Hwaw id addr Hwa Hwb).
    + eapply cells_eq_trans; [exact Hbm | apply cells_eq_sym; exact Hba'].
    + eapply cells_eq_trans; [exact Hba | exact Ham].
    + eapply cells_eq_trans; [exact Hba|].
      eapply cells_eq_trans; [exact Ha0|].
      eapply cells_eq_trans; [apply cells_eq_sym; exact Hb0 | apply cells_eq_sym; exact Hba'].
Qed.

(** ** 3. Tile-Slice Ownership & Decidable Syntactic Footprint Analysis *)

(** Unified byte-slice predicate for iteration [t] with outer step [s > 0],
    element byte width [B > 0], descriptor base offset [base], and leading
    row stride [S > 0]:
    - Pattern 1 (direct 1D [T[iv]] / [T[iv + r]]): [base = 0, S = 1]
    - Pattern 2 (flat row-major [T[row * C + col]]): [base = 0, S = C]
    - Pattern 3 (multi-dim [T[row, ...]]): [base = view_offset d, S = stride0] *)
Definition tile_byte_slice (B base S s t : Z) (addr : Z) : Prop :=
  B * (base + t * S) <= addr < B * (base + (t + s) * S).

Theorem tile_byte_slice_disjoint : forall B base S s t1 t2 addr,
  0 < B -> 0 < S -> 0 < s ->
  (t1 + s <= t2 \/ t2 + s <= t1) ->
  tile_byte_slice B base S s t1 addr ->
  ~ tile_byte_slice B base S s t2 addr.
Proof.
  intros B base S s t1 t2 addr HB HS Hs Hsep H1 H2.
  unfold tile_byte_slice in H1, H2; nia.
Qed.

Lemma storage_bytes_positive : forall w, 0 < Z.of_nat (storage_bytes w).
Proof. intros []; cbn; lia. Qed.

(** Pattern 1 & Pattern 2 resolution into [tile_byte_slice]. *)
Theorem resolve_flat_row_major_in_slice : forall iw d C s t row col offset,
  view_offset d = 0 ->
  view_strides d = [1] ->
  0 < C -> 0 < s ->
  t <= row < t + s ->
  0 <= col < C ->
  resolve_memref_access iw d [Bits Index (row * C + col)] = Returned offset ->
  forall addr,
    offset <= addr < offset + Z.of_nat (storage_bytes (view_element d)) ->
    tile_byte_slice (Z.of_nat (storage_bytes (view_element d))) 0 C s t addr.
Proof.
  intros iw d C s t row col offset Ho Hstr HC Hs Hrow Hcol Hres addr Haddr.
  pose proof (successful_direct_iteration_offset iw d (row * C + col) offset Ho Hstr Hres) as Eoff.
  pose proof (storage_bytes_positive (view_element d)) as HB.
  assert (Hidx : t * C <= row * C + col /\ row * C + col + 1 <= (t + s) * C) by nia.
  unfold tile_byte_slice; nia.
Qed.

Theorem resolve_direct_1d_in_slice : forall iw d s t idx offset,
  view_offset d = 0 ->
  view_strides d = [1] ->
  0 < s ->
  t <= idx < t + s ->
  resolve_memref_access iw d [Bits Index idx] = Returned offset ->
  forall addr,
    offset <= addr < offset + Z.of_nat (storage_bytes (view_element d)) ->
    tile_byte_slice (Z.of_nat (storage_bytes (view_element d))) 0 1 s t addr.
Proof.
  intros iw d s t idx offset Ho Hstr Hs Hidx Hres addr Haddr.
  replace idx with (idx * 1 + 0) in Hres by ring.
  exact (resolve_flat_row_major_in_slice iw d 1 s t idx 0 offset Ho Hstr ltac:(lia) Hs Hidx ltac:(lia) Hres addr Haddr).
Qed.

(** Non-overlapping trailing dimensions lemma for Pattern 3 (multi-dimensional views). *)
Lemma dot_indices_le_view_span : forall es ss is_,
  length es = length ss ->
  Forall (fun st => 0 < st) ss ->
  Forall2 (fun e i => 0 <= i < e) es is_ ->
  0 <= dot_indices is_ ss <= view_span es ss.
Proof.
  intros es ss is_ Hlen Hpos Hfit.
  revert ss Hlen Hpos; induction Hfit as [|e i es is_ Hei Hfit IH]; intros [|s ss] Hlen Hpos;
    cbn in Hlen; try discriminate; cbn [dot_indices view_span].
  - lia.
  - inversion Hpos as [|? ? Hs Hss]; subst.
    specialize (IH ss ltac:(lia) Hss); nia.
Qed.

Lemma row_major_span_plus_one : forall es,
  Forall (fun e => 0 < e) es ->
  view_span es (row_major_strides es) + 1 = extent_product es.
Proof.
  induction es as [|e es IH]; intro Hpos; cbn [view_span row_major_strides extent_product].
  - lia.
  - inversion Hpos as [|? ? He Hes]; subst.
    specialize (IH Hes); nia.
Qed.

Definition view_leading_nonoverlapping (d : memref_descriptor) (S : Z) : Prop :=
  0 < S /\
  match view_extents d, view_strides d with
  | _ :: tail_exts, stride0 :: tail_strs =>
      stride0 = S /\
      length tail_exts = length tail_strs /\
      Forall (fun st => 0 < st) tail_strs /\
      view_span tail_exts tail_strs + 1 <= S
  | _, _ => False
  end.

(** Pattern 3 resolution into [tile_byte_slice]. *)
Theorem resolve_multidim_in_slice : forall iw d S s t row tail_args offset,
  view_leading_nonoverlapping d S ->
  0 < s ->
  t <= row < t + s ->
  resolve_memref_access iw d (Bits Index row :: tail_args) = Returned offset ->
  forall addr,
    offset <= addr < offset + Z.of_nat (storage_bytes (view_element d)) ->
    tile_byte_slice (Z.of_nat (storage_bytes (view_element d))) (view_offset d) S s t addr.
Proof.
  intros iw d S s t row tail_args offset [HS Hlay] Hs Hrow Hres addr Haddr.
  destruct (view_extents d) as [|ext0 tail_exts] eqn:Eext; [contradiction|].
  destruct (view_strides d) as [|stride0 tail_strs] eqn:Estr; [contradiction|].
  destruct Hlay as [<- [Hlen [Hpos Hspan]]].
  unfold resolve_memref_access in Hres; cbn [decode_indices] in Hres.
  destruct (value_wfb iw (Bits Index row)); [|discriminate].
  destruct (decode_indices iw tail_args) as [tail_is|] eqn:Edec; [|discriminate].
  rewrite Eext in Hres.
  destruct (indices_check (ext0 :: tail_exts) (row :: tail_is)) eqn:Echk; [|discriminate].
  destruct (nonnegative_indexb iw (view_offset d + dot_indices (row :: tail_is) (view_strides d)));
    [|discriminate].
  injection Hres as <-.
  unfold memref_byte_offset in Haddr; rewrite Estr in Haddr; cbn [dot_indices] in Haddr.
  apply indices_check_sound in Echk; inversion Echk as [|? ? ? ? _ Htail]; subst.
  pose proof (dot_indices_le_view_span tail_exts tail_strs tail_is Hlen Hpos Htail) as Hdot.
  pose proof (storage_bytes_positive (view_element d)) as HB.
  assert (Hidx : view_offset d + t * stride0 <= view_offset d + (row * stride0 + dot_indices tail_is tail_strs) /\
                 view_offset d + (row * stride0 + dot_indices tail_is tail_strs) + 1 <= view_offset d + (t + s) * stride0) by nia.
  unfold tile_byte_slice; nia.
Qed.

(** View layout kind for a tile-owned view with row stride [S]. *)
Inductive tile_view_kind :=
  | TvFlat (stride : Z)      (* rank-1 unit-stride: Pattern 1 (S=1) or Pattern 2 (S=C) *)
  | TvMultiDim (stride : Z). (* rank >= 2 non-overlapping leading stride S: Pattern 3 *)

Definition tile_view_stride (k : tile_view_kind) : Z :=
  match k with TvFlat s | TvMultiDim s => s end.

Definition view_matches_tile_kind (d : memref_descriptor) (k : tile_view_kind) : Prop :=
  match k with
  | TvFlat st => 0 < st /\ view_offset d = 0 /\ view_strides d = [1]
  | TvMultiDim st => view_leading_nonoverlapping d st
  end.

(** Symbolic tile-index provenance environment for decidable checking of
    arbitrary nested [For]/[If]/[Scalar] bodies. *)
Inductive tile_index_info :=
  | TiConst (c : Z)
  | TiBounded (lo hi : Z)
  | TiOuterOff (lo_off hi_off : Z)
  | TiRowMajor (stride rlo rhi clo chi : Z).

Definition tile_env := list (nat * tile_index_info).

Fixpoint tile_env_lookup (tenv : tile_env) (id : nat) : option tile_index_info :=
  match tenv with
  | [] => None
  | (k, info) :: rest => if Nat.eqb id k then Some info else tile_env_lookup rest id
  end.

Definition tile_info_models (iw : index_width) (t : Z) (info : tile_index_info) (v : runtime_binding) : Prop :=
  match v with
  | ScalarBinding (Bits Index z) =>
      value_well_formed iw (Bits Index z) /\
      match info with
      | TiConst c => z = c /\ 0 <= c < scalar_half iw Index
      | TiBounded lo hi => lo <= z <= hi /\ 0 <= lo /\ hi < scalar_half iw Index
      | TiOuterOff rlo rhi => t + rlo <= z <= t + rhi /\ 0 <= t + rlo /\ t + rhi < scalar_half iw Index
      | TiRowMajor C rlo rhi clo chi =>
          0 < C /\ 0 <= clo /\ chi < C /\
          exists row col,
            z = row * C + col /\
            t + rlo <= row <= t + rhi /\
            clo <= col <= chi /\
            0 <= z < scalar_half iw Index
      end
  | _ => False
  end.

Definition tile_env_models (iw : index_width) (t : Z) (tenv : tile_env) (env : runtime_environment) : Prop :=
  forall id info, tile_env_lookup tenv id = Some info ->
    exists v, env id = Some v /\ tile_info_models iw t info v.

Lemma tile_env_models_preserved : forall iw t tenv env local,
  existing_bindings_preserved env local ->
  tile_env_models iw t tenv env ->
  tile_env_models iw t tenv local.
Proof.
  intros iw t tenv env local Hpres Hm id info Hlk.
  destruct (Hm id info Hlk) as [v [Ev Hv]]; exists v; split; [apply Hpres; exact Ev | exact Hv].
Qed.

Lemma tile_env_models_cons : forall iw t id info tenv env v,
  env id = Some v ->
  tile_info_models iw t info v ->
  tile_env_models iw t tenv env ->
  tile_env_models iw t ((id, info) :: tenv) env.
Proof.
  intros iw t id info tenv env v Ev Hv Hm q iq Hlk.
  cbn [tile_env_lookup] in Hlk; destruct (Nat.eqb q id) eqn:Eq.
  - apply Nat.eqb_eq in Eq; subst q; injection Hlk as <-; exists v; auto.
  - apply Hm; exact Hlk.
Qed.

(** Extract interval bounds from [tile_index_info] for inner loop bounds. *)
Definition tile_info_bounded (info : tile_index_info) : option (Z * Z) :=
  match info with
  | TiConst c => Some (c, c)
  | TiBounded lo hi => Some (lo, hi)
  | _ => None
  end.

(** Abstract transfer for index [Add] and [Mul]. *)
Definition tile_add_info (half max_t : Z) (a b : tile_index_info) : option tile_index_info :=
  match a, b with
  | TiConst c1, TiConst c2 =>
      if (0 <=? c1 + c2) && (c1 + c2 <? half) then Some (TiConst (c1 + c2)) else None
  | TiOuterOff rlo rhi, TiConst c | TiConst c, TiOuterOff rlo rhi =>
      if (0 <=? rlo + c) && (max_t + rhi + c <? half)
      then Some (TiOuterOff (rlo + c) (rhi + c)) else None
  | TiOuterOff rlo rhi, TiBounded blo bhi | TiBounded blo bhi, TiOuterOff rlo rhi =>
      if (0 <=? rlo + blo) && (max_t + rhi + bhi <? half)
      then Some (TiOuterOff (rlo + blo) (rhi + bhi)) else None
  | TiRowMajor C rlo rhi clo chi, TiConst c | TiConst c, TiRowMajor C rlo rhi clo chi =>
      if (0 <? C) && (0 <=? clo + c) && (chi + c <? C) && (0 <=? rlo) && ((max_t + rhi) * C + (chi + c) <? half)
      then Some (TiRowMajor C rlo rhi (clo + c) (chi + c)) else None
  | TiRowMajor C rlo rhi clo chi, TiBounded blo bhi | TiBounded blo bhi, TiRowMajor C rlo rhi clo chi =>
      if (0 <? C) && (0 <=? clo + blo) && (chi + bhi <? C) && (0 <=? rlo) && ((max_t + rhi) * C + (chi + bhi) <? half)
      then Some (TiRowMajor C rlo rhi (clo + blo) (chi + bhi)) else None
  | TiBounded lo1 hi1, TiBounded lo2 hi2 =>
      if (0 <=? lo1 + lo2) && (hi1 + hi2 <? half) then Some (TiBounded (lo1 + lo2) (hi1 + hi2)) else None
  | TiBounded lo1 hi1, TiConst c | TiConst c, TiBounded lo1 hi1 =>
      if (0 <=? lo1 + c) && (hi1 + c <? half) then Some (TiBounded (lo1 + c) (hi1 + c)) else None
  | _, _ => None
  end.

Definition tile_mul_info (half max_t : Z) (a b : tile_index_info) : option tile_index_info :=
  match a, b with
  | TiConst c1, TiConst c2 =>
      if (0 <=? c1 * c2) && (c1 * c2 <? half) then Some (TiConst (c1 * c2)) else None
  | TiOuterOff rlo rhi, TiConst C | TiConst C, TiOuterOff rlo rhi =>
      if (0 <? C) && (0 <=? rlo) && ((max_t + rhi) * C <? half)
      then Some (TiRowMajor C rlo rhi 0 0) else None
  | TiBounded lo1 hi1, TiConst c | TiConst c, TiBounded lo1 hi1 =>
      if (0 <=? lo1) && (0 <=? c) && (hi1 * c <? half) then Some (TiBounded (lo1 * c) (hi1 * c)) else None
  | TiBounded lo1 hi1, TiBounded lo2 hi2 =>
      if (0 <=? lo1) && (0 <=? lo2) && (hi1 * hi2 <? half) then Some (TiBounded (lo1 * lo2) (hi1 * hi2)) else None
  | _, _ => None
  end.

Definition tile_scalar_transfer (iw : index_width) (max_t : Z) (tenv : tile_env)
    (op : scalar_operation) (operands : list nat) : option tile_index_info :=
  let half := scalar_half iw Index in
  match scalar_instruction op, scalar_result op, operands with
  | Constant c, Index, [] =>
      if (0 <=? c) && (c <? half) then Some (TiConst c) else None
  | Binary Add, Index, [x; y] =>
      match tile_env_lookup tenv x, tile_env_lookup tenv y with
      | Some ix, Some iy => tile_add_info half max_t ix iy
      | _, _ => None
      end
  | Binary Mul, Index, [x; y] =>
      match tile_env_lookup tenv x, tile_env_lookup tenv y with
      | Some ix, Some iy => tile_mul_info half max_t ix iy
      | _, _ => None
      end
  | _, _, _ => None
  end.

Lemma index_half_modulus : forall iw,
  0 < scalar_half iw Index /\ scalar_modulus iw Index = 2 * scalar_half iw Index.
Proof.
  intro iw; pose proof (index_modulus_twice iw); pose proof (scalar_modulus_positive iw Index); lia.
Qed.

Lemma tile_add_info_sound : forall iw max_t t a b info va vb,
  0 <= t <= max_t ->
  tile_add_info (scalar_half iw Index) max_t a b = Some info ->
  tile_info_models iw t a (ScalarBinding (Bits Index va)) ->
  tile_info_models iw t b (ScalarBinding (Bits Index vb)) ->
  tile_info_models iw t info (ScalarBinding (make_bits iw Index (va + vb))).
Proof.
  intros iw max_t t a b info va vb Ht Hadd Ha Hb.
  pose proof (index_half_modulus iw) as Hhalf.
  destruct Ha as [Hwfa Ha]; destruct Hb as [Hwfb Hb].
  assert (Hnorm : forall z, 0 <= z < scalar_half iw Index ->
    make_bits iw Index z = Bits Index z /\ value_well_formed iw (Bits Index z)).
  { intros z Hz; assert (Hwf : value_well_formed iw (Bits Index z)) by (unfold value_well_formed; lia).
    unfold make_bits; rewrite normalize_bits_small by exact Hwf; split; [reflexivity | exact Hwf]. }
  destruct a, b; cbn [tile_add_info] in Hadd; try discriminate.
  - (* Const + Const *)
    destruct ((0 <=? c + c0) && (c + c0 <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Hadd as <-; destruct Ha as [-> _], Hb as [-> _].
    destruct (Hnorm (c + c0) ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - (* Const + Bounded *)
    destruct ((0 <=? lo + c) && (hi + c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Hadd as <-; destruct Ha as [-> _], Hb as [Hb1 [Hb2 Hb3]].
    destruct (Hnorm (c + vb) ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - (* Const + OuterOff *)
    destruct ((0 <=? lo_off + c) && (max_t + hi_off + c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Hadd as <-; destruct Ha as [-> _], Hb as [Hb1 [Hb2 Hb3]].
    destruct (Hnorm (c + vb) ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - (* Const + RowMajor *)
    destruct ((0 <? stride) && (0 <=? clo + c) && (chi + c <? stride) && (0 <=? rlo) && ((max_t + rhi) * stride + (chi + c) <? scalar_half iw Index)) eqn:Eall; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Eall.
    destruct Eall as [[[[Hst Hclo] Hchi] Hrlo] Hmax].
    apply Z.ltb_lt in Hst, Hchi, Hmax; apply Z.leb_le in Hclo, Hrlo.
    injection Hadd as <-.
    destruct Ha as [-> _]; destruct Hb as [_ [_ [_ [row [col [-> [Hrow [Hcol _]]]]]]]].
    assert (Hz : 0 <= c + (row * stride + col) < scalar_half iw Index) by nia.
    destruct (Hnorm _ Hz) as [-> Hwf]; cbn; repeat split; try assumption; try lia.
    exists row, (col + c); repeat split; lia.
  - (* Bounded + Const *)
    destruct ((0 <=? lo + c) && (hi + c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Hadd as <-; destruct Ha as [Ha1 [Ha2 Ha3]], Hb as [-> _].
    destruct (Hnorm (va + c) ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - (* Bounded + Bounded *)
    destruct ((0 <=? lo + lo0) && (hi + hi0 <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Hadd as <-; destruct Ha as [Ha1 [Ha2 Ha3]], Hb as [Hb1 [Hb2 Hb3]].
    destruct (Hnorm (va + vb) ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - (* Bounded + OuterOff *)
    destruct ((0 <=? lo_off + lo) && (max_t + hi_off + hi <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Hadd as <-; destruct Ha as [Ha1 [Ha2 Ha3]], Hb as [Hb1 [Hb2 Hb3]].
    destruct (Hnorm (va + vb) ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - (* Bounded + RowMajor *)
    destruct ((0 <? stride) && (0 <=? clo + lo) && (chi + hi <? stride) && (0 <=? rlo) && ((max_t + rhi) * stride + (chi + hi) <? scalar_half iw Index)) eqn:Eall; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Eall.
    destruct Eall as [[[[Hst Hclo] Hchi] Hrlo] Hmax].
    apply Z.ltb_lt in Hst, Hchi, Hmax; apply Z.leb_le in Hclo, Hrlo.
    injection Hadd as <-.
    destruct Ha as [Ha1 [Ha2 Ha3]]; destruct Hb as [_ [_ [_ [row [col [-> [Hrow [Hcol _]]]]]]]].
    assert (Hz : 0 <= va + (row * stride + col) < scalar_half iw Index) by nia.
    destruct (Hnorm _ Hz) as [-> Hwf]; cbn; repeat split; try assumption; try lia.
    exists row, (col + va); repeat split; lia.
  - (* OuterOff + Const *)
    destruct ((0 <=? lo_off + c) && (max_t + hi_off + c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Hadd as <-; destruct Ha as [Ha1 [Ha2 Ha3]], Hb as [-> _].
    destruct (Hnorm (va + c) ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - (* OuterOff + Bounded *)
    destruct ((0 <=? lo_off + lo) && (max_t + hi_off + hi <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Hadd as <-; destruct Ha as [Ha1 [Ha2 Ha3]], Hb as [Hb1 [Hb2 Hb3]].
    destruct (Hnorm (va + vb) ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - (* RowMajor + Const *)
    destruct ((0 <? stride) && (0 <=? clo + c) && (chi + c <? stride) && (0 <=? rlo) && ((max_t + rhi) * stride + (chi + c) <? scalar_half iw Index)) eqn:Eall; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Eall.
    destruct Eall as [[[[Hst Hclo] Hchi] Hrlo] Hmax].
    apply Z.ltb_lt in Hst, Hchi, Hmax; apply Z.leb_le in Hclo, Hrlo.
    injection Hadd as <-.
    destruct Ha as [_ [_ [_ [row [col [-> [Hrow [Hcol _]]]]]]]]; destruct Hb as [-> _].
    assert (Hz : 0 <= (row * stride + col) + c < scalar_half iw Index) by nia.
    destruct (Hnorm _ Hz) as [-> Hwf]; cbn; repeat split; try assumption; try lia.
    exists row, (col + c); repeat split; lia.
  - (* RowMajor + Bounded *)
    destruct ((0 <? stride) && (0 <=? clo + lo) && (chi + hi <? stride) && (0 <=? rlo) && ((max_t + rhi) * stride + (chi + hi) <? scalar_half iw Index)) eqn:Eall; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Eall.
    destruct Eall as [[[[Hst Hclo] Hchi] Hrlo] Hmax].
    apply Z.ltb_lt in Hst, Hchi, Hmax; apply Z.leb_le in Hclo, Hrlo.
    injection Hadd as <-.
    destruct Ha as [_ [_ [_ [row [col [-> [Hrow [Hcol _]]]]]]]]; destruct Hb as [Hb1 [Hb2 Hb3]].
    assert (Hz : 0 <= (row * stride + col) + vb < scalar_half iw Index) by nia.
    destruct (Hnorm _ Hz) as [-> Hwf]; cbn; repeat split; try assumption; try lia.
    exists row, (col + vb); repeat split; lia.
Qed.

Lemma tile_mul_info_sound : forall iw max_t t a b info va vb,
  0 <= t <= max_t ->
  tile_mul_info (scalar_half iw Index) max_t a b = Some info ->
  tile_info_models iw t a (ScalarBinding (Bits Index va)) ->
  tile_info_models iw t b (ScalarBinding (Bits Index vb)) ->
  tile_info_models iw t info (ScalarBinding (make_bits iw Index (va * vb))).
Proof.
  intros iw max_t t a b info va vb Ht Hmul Ha Hb.
  pose proof (index_half_modulus iw) as Hhalf.
  destruct Ha as [Hwfa Ha]; destruct Hb as [Hwfb Hb].
  assert (Hnorm : forall z, 0 <= z < scalar_half iw Index ->
    make_bits iw Index z = Bits Index z /\ value_well_formed iw (Bits Index z)).
  { intros z Hz; assert (Hwf : value_well_formed iw (Bits Index z)) by (unfold value_well_formed; lia).
    unfold make_bits; rewrite normalize_bits_small by exact Hwf; split; [reflexivity | exact Hwf]. }
  destruct a, b; cbn [tile_mul_info] in Hmul; try discriminate.
  - (* Const * Const *)
    destruct ((0 <=? c * c0) && (c * c0 <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Hmul as <-; destruct Ha as [-> _], Hb as [-> _].
    destruct (Hnorm (c * c0) ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - (* Const * Bounded *)
    destruct ((0 <=? lo) && (0 <=? c) && (hi * c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Ec; destruct Ec as [[E1 E2] E3].
    apply Z.leb_le in E1, E2; apply Z.ltb_lt in E3.
    injection Hmul as <-; destruct Ha as [-> _], Hb as [Hb1 [Hb2 Hb3]].
    assert (Hz : 0 <= c * vb < scalar_half iw Index) by nia.
    destruct (Hnorm _ Hz) as [-> Hwf]; cbn; repeat split; nia.
  - (* Const * OuterOff *)
    destruct ((0 <? c) && (0 <=? lo_off) && ((max_t + hi_off) * c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Ec; destruct Ec as [[E1 E2] E3].
    apply Z.ltb_lt in E1, E3; apply Z.leb_le in E2.
    injection Hmul as <-; destruct Ha as [-> _], Hb as [Hb1 [Hb2 Hb3]].
    assert (Hz : 0 <= c * vb < scalar_half iw Index) by nia.
    destruct (Hnorm _ Hz) as [-> Hwf]; cbn; repeat split; try assumption; try lia.
    exists vb, 0; repeat split; nia.
  - (* Bounded * Const *)
    destruct ((0 <=? lo) && (0 <=? c) && (hi * c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Ec; destruct Ec as [[E1 E2] E3].
    apply Z.leb_le in E1, E2; apply Z.ltb_lt in E3.
    injection Hmul as <-; destruct Ha as [Ha1 [Ha2 Ha3]], Hb as [-> _].
    assert (Hz : 0 <= va * c < scalar_half iw Index) by nia.
    destruct (Hnorm _ Hz) as [-> Hwf]; cbn; repeat split; nia.
  - (* Bounded * Bounded *)
    destruct ((0 <=? lo) && (0 <=? lo0) && (hi * hi0 <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Ec; destruct Ec as [[E1 E2] E3].
    apply Z.leb_le in E1, E2; apply Z.ltb_lt in E3.
    injection Hmul as <-; destruct Ha as [Ha1 [Ha2 Ha3]], Hb as [Hb1 [Hb2 Hb3]].
    assert (Hz : 0 <= va * vb < scalar_half iw Index) by nia.
    destruct (Hnorm _ Hz) as [-> Hwf]; cbn; repeat split; nia.
  - (* OuterOff * Const *)
    destruct ((0 <? c) && (0 <=? lo_off) && ((max_t + hi_off) * c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Ec; destruct Ec as [[E1 E2] E3].
    apply Z.ltb_lt in E1, E3; apply Z.leb_le in E2.
    injection Hmul as <-; destruct Ha as [Ha1 [Ha2 Ha3]], Hb as [-> _].
    assert (Hz : 0 <= va * c < scalar_half iw Index) by nia.
    destruct (Hnorm _ Hz) as [-> Hwf]; cbn; repeat split; try assumption; try lia.
    exists va, 0; repeat split; nia.
Qed.

Lemma tile_scalar_transfer_sound : forall iw cfg context fuel run max_t t tenv env memory id op operands info local final,
  0 <= t <= max_t ->
  tile_env_models iw t tenv env ->
  tile_scalar_transfer iw max_t tenv op operands = Some info ->
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction id op operands) env memory = Returned (local, final) ->
  final = memory /\ tile_env_models iw t ((id, info) :: tenv) local.
Proof.
  intros iw cfg context fuel run max_t t tenv env memory id op operands info local final Ht Hm Htr E.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  destruct (lookup_scalars env operands) as [args|r| |r|r] eqn:Elook; cbn [bind_execution] in E; try discriminate.
  destruct (eval_scalar iw op args) as [val|r| |r|r] eqn:Eeval; cbn [bind_execution] in E; try discriminate.
  destruct (bind_fresh env id (ScalarBinding val)) as [nxt|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
  injection E as <- <-; split; [reflexivity|].
  eapply tile_env_models_cons; [eapply bind_fresh_lookup; exact Ebind | | eapply tile_env_models_preserved; [eapply bind_fresh_preserves_existing; exact Ebind | exact Hm]].
  unfold tile_scalar_transfer in Htr.
  destruct (scalar_instruction op) as [c|bop| | | |] eqn:Eop; try discriminate;
    [destruct (scalar_result op) eqn:Eres; try discriminate
    |destruct bop; try discriminate; destruct (scalar_result op) eqn:Eres; try discriminate].
  - (* Constant *)
    destruct operands; [|discriminate].
    destruct ((0 <=? c) && (c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    injection Htr as <-.
    cbn [lookup_scalars] in Elook; injection Elook as <-.
    unfold eval_scalar, eval_scalar_payload in Eeval; rewrite Eop, Eres in Eeval.
    destruct (validate_scalar_operation iw op); [|discriminate].
    destruct (scalar_arguments_check iw (scalar_operands op) []); [|discriminate].
    cbn [bind_execution pack_scalar] in Eeval; injection Eeval as <-.
    pose proof (index_half_modulus iw).
    assert (Hwf : value_well_formed iw (Bits Index c)) by (unfold value_well_formed; lia).
    unfold make_bits; rewrite normalize_bits_small by exact Hwf; cbn; repeat split; lia.
  - (* Binary Add *)
    destruct operands as [|x [|y [|? ?]]]; try discriminate.
    destruct (tile_env_lookup tenv x) as [ix|] eqn:Ex; [|discriminate].
    destruct (tile_env_lookup tenv y) as [iy|] eqn:Ey; [|discriminate].
    destruct (Hm x ix Ex) as [vx [Evx Hvx]]; destruct (Hm y iy Ey) as [vy [Evy Hvy]].
    destruct vx as [[tx zx|tx]| | |]; try contradiction. destruct tx; try contradiction.
    destruct vy as [[ty zy|ty]| | |]; try contradiction. destruct ty; try contradiction.
    cbn [lookup_scalars] in Elook; rewrite Evx, Evy in Elook; cbn [bind_execution] in Elook; injection Elook as <-.
    unfold eval_scalar, eval_scalar_payload, eval_binary_payload in Eeval; rewrite Eop, Eres in Eeval.
    destruct (validate_scalar_operation iw op); [|discriminate].
    destruct (scalar_arguments_check iw (scalar_operands op) _); [|discriminate].
    cbn [bind_execution pack_scalar payload_of] in Eeval; injection Eeval as <-.
    eapply tile_add_info_sound; eassumption.
  - (* Binary Mul *)
    destruct operands as [|x [|y [|? ?]]]; try discriminate.
    destruct (tile_env_lookup tenv x) as [ix|] eqn:Ex; [|discriminate].
    destruct (tile_env_lookup tenv y) as [iy|] eqn:Ey; [|discriminate].
    destruct (Hm x ix Ex) as [vx [Evx Hvx]]; destruct (Hm y iy Ey) as [vy [Evy Hvy]].
    destruct vx as [[tx zx|tx]| | |]; try contradiction. destruct tx; try contradiction.
    destruct vy as [[ty zy|ty]| | |]; try contradiction. destruct ty; try contradiction.
    cbn [lookup_scalars] in Elook; rewrite Evx, Evy in Elook; cbn [bind_execution] in Elook; injection Elook as <-.
    unfold eval_scalar, eval_scalar_payload, eval_binary_payload in Eeval; rewrite Eop, Eres in Eeval.
    destruct (validate_scalar_operation iw op); [|discriminate].
    destruct (scalar_arguments_check iw (scalar_operands op) _); [|discriminate].
    cbn [bind_execution pack_scalar payload_of] in Eeval; injection Eeval as <-.
    eapply tile_mul_info_sound; eassumption.
Qed.

(** Decidable check that an access [view[indices]] lies in the tile slice of
    an owned view [(view, kind)] with outer step [step]. *)
Definition check_owned_access (step : Z) (tenv : tile_env) (kind : tile_view_kind)
    (indices : list nat) : bool :=
  match kind, indices with
  | TvFlat st, [idx] =>
      match tile_env_lookup tenv idx with
      | Some (TiOuterOff rlo rhi) =>
          (st =? 1) && (0 <=? rlo) && (rhi <? step)
      | Some (TiRowMajor C rlo rhi clo chi) =>
          (C =? st) && (0 <? C) && (0 <=? rlo) && (rhi <? step) && (0 <=? clo) && (chi <? C)
      | _ => false
      end
  | TvMultiDim st, row_id :: _ :: _ =>
      match tile_env_lookup tenv row_id with
      | Some (TiOuterOff rlo rhi) => (0 <=? rlo) && (rhi <? step)
      | _ => false
      end
  | _, _ => false
  end.

Lemma check_owned_access_sound : forall iw step t tenv env (view : nat) d kind indices args offset,
  0 < step ->
  tile_env_models iw t tenv env ->
  view_matches_tile_kind d kind ->
  check_owned_access step tenv kind indices = true ->
  lookup_scalars env indices = Returned args ->
  resolve_memref_access iw d args = Returned offset ->
  forall addr,
    offset <= addr < offset + Z.of_nat (storage_bytes (view_element d)) ->
    tile_byte_slice (Z.of_nat (storage_bytes (view_element d))) (view_offset d)
      (tile_view_stride kind) step t addr.
Proof.
  intros iw step t tenv env view d kind indices args offset Hstep Hm Hlay Hchk Hargs Hres addr Haddr.
  destruct kind as [S|S]; cbn [check_owned_access tile_view_stride] in *.
  - destruct indices as [|idx [|? ?]]; try discriminate.
    destruct (tile_env_lookup tenv idx) as [info|] eqn:Einfo; [|discriminate].
    destruct (Hm idx info Einfo) as [v [Ev Hv]].
    destruct v as [[ty z|ty]| | |]; try contradiction; destruct ty; try contradiction.
    cbn [lookup_scalars] in Hargs; rewrite Ev in Hargs; cbn [bind_execution] in Hargs; injection Hargs as <-.
    destruct Hlay as [HS [Ho Hstr]]; rewrite Ho.
    destruct info; try discriminate.
    + repeat rewrite Bool.andb_true_iff in Hchk; destruct Hchk as [[HS1 Hrlo] Hrhi].
      apply Z.eqb_eq in HS1; apply Z.leb_le in Hrlo; apply Z.ltb_lt in Hrhi; subst S.
      destruct Hv as [_ [Hz _]].
      exact (resolve_direct_1d_in_slice iw d step t z offset Ho Hstr Hstep ltac:(lia) Hres addr Haddr).
    + repeat rewrite Bool.andb_true_iff in Hchk; destruct Hchk as [[[[[HCS HC] Hrlo] Hrhi] Hclo] Hchi].
      apply Z.eqb_eq in HCS; apply Z.ltb_lt in HC, Hrhi, Hchi; apply Z.leb_le in Hrlo, Hclo; subst stride.
      destruct Hv as [_ [_ [_ [_ [row [col [-> [Hrow [Hcol _]]]]]]]]].
      exact (resolve_flat_row_major_in_slice iw d S step t row col offset Ho Hstr HC Hstep ltac:(lia) ltac:(lia) Hres addr Haddr).
  - destruct indices as [|row_id [|i2 rest]]; try discriminate.
    destruct (tile_env_lookup tenv row_id) as [info|] eqn:Einfo; [|discriminate].
    destruct info; try discriminate.
    apply Bool.andb_true_iff in Hchk as [Hrlo Hrhi]; apply Z.leb_le in Hrlo; apply Z.ltb_lt in Hrhi.
    destruct (Hm row_id _ Einfo) as [v [Ev Hv]].
    destruct v as [[ty z|ty]| | |]; try contradiction; destruct ty; try contradiction.
    destruct Hv as [_ [Hz _]].
    remember (i2 :: rest) as tail_ids eqn:Etail; cbn [lookup_scalars] in Hargs; rewrite Ev in Hargs.
    destruct (lookup_scalars env tail_ids) as [tail_args|r| |r|r]; cbn [bind_execution] in Hargs; try discriminate.
    injection Hargs as <-.
    exact (resolve_multidim_in_slice iw d S step t z tail_args offset Hlay Hstep ltac:(lia) Hres addr Haddr).
Qed.

(** Lookup an owned view kind in an association list. *)
Fixpoint lookup_owned_view (owned : list (nat * tile_view_kind)) (v : nat) : option tile_view_kind :=
  match owned with
  | [] => None
  | (k, kind) :: rest => if Nat.eqb v k then Some kind else lookup_owned_view rest v
  end.

Definition inner_loop_iv_info (half max_t : Z) (tenv : tile_env) (lo hi st : nat) : option tile_index_info :=
  match tile_env_lookup tenv lo, tile_env_lookup tenv hi with
  | Some ilo, Some ihi =>
      match ilo, tile_info_bounded ihi, tile_env_lookup tenv st with
      | TiConst l1, Some (_, h2), Some (TiConst s) =>
          if (0 <=? l1) && (h2 <=? half) then
            if (l1 <? h2) && (0 <? s) then
              Some (TiBounded l1 (l1 + ((h2 - 1 - l1) / s) * s))
            else Some (TiBounded l1 (h2 - 1))
          else None
      | _, _, _ =>
          match tile_info_bounded ilo, tile_info_bounded ihi with
          | Some (l1, _), Some (_, h2) =>
              if (0 <=? l1) && (h2 <=? half) then Some (TiBounded l1 (h2 - 1)) else None
          | _, _ =>
              match ilo, ihi with
              | TiOuterOff rlo _, TiOuterOff _ rhi =>
                  if (0 <=? rlo) && (max_t + rhi <=? half) then Some (TiOuterOff rlo (rhi - 1)) else None
              | _, _ => None
              end
          end
      end
  | _, _ => None
  end.

(** Decidable checker verifying that every access to an owned view inside an
    arbitrary nested [For]/[If]/[Load]/[Store]/[Floating]/[Scalar] region lies
    within iteration [t]'s tile slice (and no dynamic view aliasing occurs via
    [Cast]/[SubView] on owned views). *)
Fixpoint check_region_tile_footprint (iw : index_width) (max_t step : Z)
    (owned : list (nat * tile_view_kind)) (tenv : tile_env) (body : structured_region) : bool :=
  match body with
  | RegionEnd _ _ => true
  | RegionDo instr next =>
      check_instr_tile_footprint iw max_t step owned tenv instr &&
      let tenv' :=
        match instr with
        | ScalarInstruction id op ops =>
            match tile_scalar_transfer iw max_t tenv op ops with
            | Some info => (id, info) :: tenv
            | None => tenv
            end
        | _ => tenv
        end in
      check_region_tile_footprint iw max_t step owned tenv' next
  end
with check_instr_tile_footprint (iw : index_width) (max_t step : Z)
    (owned : list (nat * tile_view_kind)) (tenv : tile_env) (instr : structured_instruction) : bool :=
  match instr with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | DimInstruction _ _ _ | GpuIdentityInstruction _ _ _ => true
  | LoadInstruction _ view indices =>
      match lookup_owned_view owned view with
      | Some kind => check_owned_access step tenv kind indices
      | None => true
      end
  | StoreInstruction view _ indices =>
      match lookup_owned_view owned view with
      | Some kind => check_owned_access step tenv kind indices
      | None => true
      end
  | IfInstruction _ _ _ yes no =>
      check_region_tile_footprint iw max_t step owned tenv yes &&
      check_region_tile_footprint iw max_t step owned tenv no
  | ForInstruction lo hi st iv _ _ _ _ body =>
      let tenv_body :=
        match inner_loop_iv_info (scalar_half iw Index) max_t tenv lo hi st with
        | Some info => (iv, info) :: tenv
        | None => tenv
        end in
      check_region_tile_footprint iw max_t step owned tenv_body body
  | CastInstruction _ _ _ | SubViewInstruction _ _ _ _ _ _ | BarrierInstruction _ _ | UnsupportedInstruction _ => false
  end.

(** Footprint predicate built from the view list and owned tile-slice map. *)
Definition views_tile_footprint (views : list nat) (owned : list (nat * tile_view_kind))
    (env : runtime_environment) (step t : Z) (id : nat) (addr : Z) : Prop :=
  exists v b d,
    In v views /\
    env v = Some b /\
    runtime_view_layout b = Some d /\
    view_allocation d = id /\
    match lookup_owned_view owned v with
    | Some kind =>
        tile_byte_slice (Z.of_nat (storage_bytes (view_element d))) (view_offset d)
          (tile_view_stride kind) step t addr
    | None => True
    end.

Definition views_bound_in (views : list nat) (owned : list (nat * tile_view_kind))
    (env : runtime_environment) : Prop :=
  forall v, In v views ->
    exists b d,
      env v = Some b /\
      runtime_view_layout b = Some d /\
      match lookup_owned_view owned v with
      | Some kind => view_matches_tile_kind d kind
      | None => True
      end.

Lemma views_bound_in_preserved : forall views owned env local,
  existing_bindings_preserved env local ->
  views_bound_in views owned env ->
  views_bound_in views owned local.
Proof.
  intros views owned env local Hpres Hb v Hv.
  destruct (Hb v Hv) as [b [d [Eb [El Hm]]]]; exists b, d; split; [apply Hpres; exact Eb | auto].
Qed.

Lemma views_bound_in_app : forall v1 v2 owned env,
  views_bound_in (v1 ++ v2) owned env ->
  views_bound_in v1 owned env /\ views_bound_in v2 owned env.
Proof.
  intros v1 v2 owned env H; split; intros v Hv; apply H, in_or_app; [left | right]; exact Hv.
Qed.

Lemma views_tile_footprint_sub : forall v1 v2 owned env1 env2 step t id addr,
  (forall v, In v v1 -> In v v2) ->
  existing_bindings_preserved env1 env2 ->
  views_bound_in v1 owned env1 ->
  views_tile_footprint v1 owned env2 step t id addr ->
  views_tile_footprint v2 owned env1 step t id addr.
Proof.
  intros v1 v2 owned env1 env2 step t id addr Hsub Hpres Hb1 [v [b [d [Hv [Eb [El [Hid Hsl]]]]]]].
  destruct (Hb1 v Hv) as [b1 [d1 [Eb1 [El1 _]]]].
  pose proof (Hpres v b1 Eb1) as Eb1'.
  rewrite Eb1' in Eb; injection Eb as <-.
  rewrite El1 in El; injection El as <-.
  exists v, b1, d1; repeat split; auto.
Qed.

Lemma signed_nonnegative_index : forall iw z,
  0 <= z < scalar_half iw Index ->
  signed_bits iw Index z = z.
Proof.
  intros iw z Hz; unfold signed_bits, normalize_bits; pose proof (index_half_modulus iw).
  rewrite Z.mod_small by lia; destruct (z >=? scalar_half iw Index) eqn:Eg;
    [rewrite Z.geb_leb in Eg; apply Z.leb_le in Eg; lia | reflexivity].
Qed.

Lemma inner_loop_iv_info_sound : forall iw max_t t tenv env lo hi st info lo_v hi_v st_v iv,
  0 <= t <= max_t ->
  tile_env_models iw t tenv env ->
  inner_loop_iv_info (scalar_half iw Index) max_t tenv lo hi st = Some info ->
  lookup_scalar env lo = Returned (Bits Index lo_v) ->
  lookup_scalar env hi = Returned (Bits Index hi_v) ->
  lookup_scalar env st = Returned (Bits Index st_v) ->
  signed_bits iw Index lo_v <= iv < signed_bits iw Index hi_v ->
  (exists k, 0 <= k /\ iv = signed_bits iw Index lo_v + k * signed_bits iw Index st_v) ->
  tile_info_models iw t info (ScalarBinding (make_bits iw Index iv)).
Proof.
  intros iw max_t t tenv env lo hi st info lo_v hi_v st_v iv Ht Hm Hinfo Hlo Hhi Hst Hiv [k [Hk Hstep_eq]].
  pose proof (index_half_modulus iw) as Hhalf.
  unfold inner_loop_iv_info in Hinfo.
  destruct (tile_env_lookup tenv lo) as [ilo|] eqn:Elo; [|discriminate].
  destruct (tile_env_lookup tenv hi) as [ihi|] eqn:Ehi; [|discriminate].
  destruct (Hm lo ilo Elo) as [vlo [Evlo Hmlo]].
  destruct (Hm hi ihi Ehi) as [vhi [Evhi Hmhi]].
  unfold lookup_scalar in Hlo, Hhi, Hst; rewrite Evlo in Hlo; rewrite Evhi in Hhi.
  destruct vlo as [[ty1 z1|ty1]| | |]; try contradiction; destruct ty1; try contradiction.
  destruct vhi as [[ty2 z2|ty2]| | |]; try contradiction; destruct ty2; try contradiction.
  injection Hlo as ->; injection Hhi as ->.
  destruct Hmlo as [Hwf1 Hmlo]; destruct Hmhi as [Hwf2 Hmhi].
  assert (Hnorm : forall z, 0 <= z < scalar_half iw Index ->
    make_bits iw Index z = Bits Index z /\ value_well_formed iw (Bits Index z)).
  { intros z Hz; assert (Hwf : value_well_formed iw (Bits Index z)) by (unfold value_well_formed; lia).
    unfold make_bits; rewrite normalize_bits_small by exact Hwf; split; [reflexivity | exact Hwf]. }
  assert (Hstep_const : forall l h s,
    0 <= l -> h <= scalar_half iw Index ->
    lo_v = l -> hi_v <= h -> 0 <= lo_v < scalar_half iw Index -> 0 <= hi_v < scalar_half iw Index ->
    tile_env_lookup tenv st = Some (TiConst s) ->
    (if (l <? h) && (0 <? s) then Some (TiBounded l (l + ((h - 1 - l) / s) * s))
     else Some (TiBounded l (h - 1))) = Some info ->
    tile_info_models iw t info (ScalarBinding (make_bits iw Index iv))).
  { intros l h s Hl Hh Hz1 Hz2 Hz1r Hz2r Est_lk Hcase.
    destruct (Hm st (TiConst s) Est_lk) as [vst [Evst Hmst]].
    rewrite Evst in Hst; destruct vst as [[ty3 z3|ty3]| | |]; try contradiction; destruct ty3; try contradiction.
    injection Hst as ->; destruct Hmst as [Hwf3 [Hz3 Hs_r]]; subst lo_v st_v.
    rewrite !signed_nonnegative_index in Hiv, Hstep_eq by lia.
    destruct ((l <? h) && (0 <? s)) eqn:Estep.
    - apply Bool.andb_true_iff in Estep as [Hlh Hspos]; apply Z.ltb_lt in Hlh, Hspos.
      injection Hcase as <-.
      pose proof (Z.div_mod (h - 1 - l) s ltac:(lia)) as Hdm.
      pose proof (Z.mod_pos_bound (h - 1 - l) s ltac:(lia)) as Hmod.
      assert (Hkle : k <= (h - 1 - l) / s) by nia.
      assert (Hhi_lt : l + ((h - 1 - l) / s) * s < scalar_half iw Index) by nia.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; nia.
    - injection Hcase as <-.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia. }
  destruct ilo, ihi; cbn [tile_info_bounded] in Hinfo; try discriminate.
  - destruct (tile_env_lookup tenv st) as [[s| | |]|] eqn:Est_lk.
    + destruct ((0 <=? c) && (c0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2.
      destruct Hmlo as [-> Hc1], Hmhi as [-> Hc2].
      eapply Hstep_const with (l := c) (h := c0) (s := s); try assumption; try reflexivity; lia.
    + destruct ((0 <=? c) && (c0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
      destruct Hmlo as [-> Hc1], Hmhi as [-> Hc2].
      rewrite !signed_nonnegative_index in Hiv by lia.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
    + destruct ((0 <=? c) && (c0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
      destruct Hmlo as [-> Hc1], Hmhi as [-> Hc2].
      rewrite !signed_nonnegative_index in Hiv by lia.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
    + destruct ((0 <=? c) && (c0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
      destruct Hmlo as [-> Hc1], Hmhi as [-> Hc2].
      rewrite !signed_nonnegative_index in Hiv by lia.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
    + destruct ((0 <=? c) && (c0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
      destruct Hmlo as [-> Hc1], Hmhi as [-> Hc2].
      rewrite !signed_nonnegative_index in Hiv by lia.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - destruct (tile_env_lookup tenv st) as [[s| | |]|] eqn:Est_lk.
    + destruct ((0 <=? c) && (hi0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2.
      destruct Hmlo as [-> Hc1], Hmhi as [Hb1 [Hb2 Hb3]].
      eapply Hstep_const with (l := c) (h := hi0) (s := s); try assumption; try reflexivity; lia.
    + destruct ((0 <=? c) && (hi0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
      destruct Hmlo as [-> Hc1], Hmhi as [Hb1 [Hb2 Hb3]].
      rewrite !signed_nonnegative_index in Hiv by lia.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
    + destruct ((0 <=? c) && (hi0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
      destruct Hmlo as [-> Hc1], Hmhi as [Hb1 [Hb2 Hb3]].
      rewrite !signed_nonnegative_index in Hiv by lia.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
    + destruct ((0 <=? c) && (hi0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
      destruct Hmlo as [-> Hc1], Hmhi as [Hb1 [Hb2 Hb3]].
      rewrite !signed_nonnegative_index in Hiv by lia.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
    + destruct ((0 <=? c) && (hi0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
      destruct Hmlo as [-> Hc1], Hmhi as [Hb1 [Hb2 Hb3]].
      rewrite !signed_nonnegative_index in Hiv by lia.
      destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - destruct ((0 <=? lo0) && (c <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
    destruct Hmlo as [Ha1 [Ha2 Ha3]], Hmhi as [-> Hc2].
    rewrite !signed_nonnegative_index in Hiv by lia.
    destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - destruct ((0 <=? lo0) && (hi1 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
    destruct Hmlo as [Ha1 [Ha2 Ha3]], Hmhi as [Hb1 [Hb2 Hb3]].
    rewrite !signed_nonnegative_index in Hiv by lia.
    destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
  - destruct ((0 <=? lo_off) && (max_t + hi_off0 <=? scalar_half iw Index)) eqn:Ec; [|discriminate].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1, E2; injection Hinfo as <-.
    destruct Hmlo as [Ha1 [Ha2 Ha3]], Hmhi as [Hb1 [Hb2 Hb3]].
    rewrite !signed_nonnegative_index in Hiv by lia.
    destruct (Hnorm iv ltac:(lia)) as [-> Hwf]; cbn; repeat split; lia.
Qed.

Lemma run_typed_for_footprint_ok_from :
  forall fuel iw types (R W : nat -> Z -> Prop) (body : typed_loop_body runtime_binding)
         base_lo lo_val upper step carried m1 m2 out m1',
    (forall iv vals c1 c2 res s1,
       base_lo <= iv < upper ->
       (exists k, 0 <= k /\ iv = base_lo + k * step) ->
       memory_agree_on R c1 c2 ->
       body iv vals c1 = Returned (res, s1) ->
       exists s2, body iv vals c2 = Returned (res, s2) /\ same_memory_effect W c1 s1 c2 s2) ->
    0 < step ->
    (exists k, 0 <= k /\ lo_val = base_lo + k * step) ->
    memory_agree_on R m1 m2 ->
    run_typed_for fuel iw (runtime_arguments_check iw types) body lo_val upper step carried m1 = Returned (out, m1') ->
    exists m2',
      run_typed_for fuel iw (runtime_arguments_check iw types) body lo_val upper step carried m2 = Returned (out, m2') /\
      same_memory_effect W m1 m1' m2 m2'.
Proof.
  induction fuel as [|fuel IH]; intros iw types R W body base_lo lo_val upper step carried m1 m2 out m1'
    Hbody Hstep [k [Hk Hlo]] Hag Hrun; cbn [run_typed_for] in Hrun |- *.
  - destruct (lo_val <? upper); [discriminate|].
    injection Hrun as <- <-; exists m2; split; [reflexivity | apply same_memory_effect_refl; exact (proj1 Hag)].
  - destruct (lo_val <? upper) eqn:Elt.
    + destruct (signed_index_rangeb iw (lo_val + step)); [|discriminate].
      unfold check_typed_region_result in Hrun |- *.
      destruct (body lo_val carried m1) as [[vs mid1]|r| |r|r] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
      destruct (Hbody lo_val carried m1 m2 vs mid1 ltac:(apply Z.ltb_lt in Elt; nia) ltac:(exists k; split; assumption) Hag Estep)
        as [mid2 [Estep2 Heff1]].
      rewrite Estep2; cbn [bind_execution].
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in Hrun |- *; [|discriminate].
      pose proof (memory_agree_after_same_effect _ _ _ _ _ _ Hag Heff1) as Hag'.
      destruct (IH iw types R W body base_lo (lo_val + step) upper step vs mid1 mid2 out m1'
                  Hbody Hstep ltac:(exists (k + 1); nia) Hag' Hrun)
        as [m2' [Hrun2 Heff2]].
      exists m2'; split; [exact Hrun2 | eapply same_memory_effect_trans; eassumption].
    + injection Hrun as <- <-; exists m2; split; [reflexivity | apply same_memory_effect_refl; exact (proj1 Hag)].
Qed.

Lemma run_typed_for_footprint_ok :
  forall fuel iw types (R W : nat -> Z -> Prop) (body : typed_loop_body runtime_binding)
         lo_val upper step carried m1 m2 out m1',
    (forall iv vals c1 c2 res s1,
       lo_val <= iv < upper ->
       (exists k, 0 <= k /\ iv = lo_val + k * step) ->
       memory_agree_on R c1 c2 ->
       body iv vals c1 = Returned (res, s1) ->
       exists s2, body iv vals c2 = Returned (res, s2) /\ same_memory_effect W c1 s1 c2 s2) ->
    0 < step ->
    memory_agree_on R m1 m2 ->
    run_typed_for fuel iw (runtime_arguments_check iw types) body lo_val upper step carried m1 = Returned (out, m1') ->
    exists m2',
      run_typed_for fuel iw (runtime_arguments_check iw types) body lo_val upper step carried m2 = Returned (out, m2') /\
      same_memory_effect W m1 m1' m2 m2'.
Proof.
  intros fuel iw types R W body lo_val upper step carried m1 m2 out m1' Hbody Hstep Hag Hrun.
  eapply run_typed_for_footprint_ok_from; [exact Hbody | exact Hstep | exists 0; lia | exact Hag | exact Hrun].
Qed.

(** Main soundness theorem for the decidable tile-footprint checker over
    arbitrary nested [For]/[If]/[Load]/[Store]/[Floating]/[Scalar] regions! *)
Theorem check_region_tile_footprint_sound :
  forall fuel iw cfg context max_t step t owned tenv expected types body env m1 m2 vals m1',
    check_execution_context iw context = Returned tt ->
    0 < step ->
    0 <= t <= max_t ->
    check_region_tile_footprint iw max_t step owned tenv body = true ->
    tile_env_models iw t tenv env ->
    views_bound_in (region_load_views body) owned env ->
    views_bound_in (region_store_views body) owned env ->
    memory_agree_on (views_tile_footprint (region_load_views body) owned env step t) m1 m2 ->
    eval_region_in_context fuel iw cfg context expected types body env m1 = Returned (vals, m1') ->
    exists m2',
      eval_region_in_context fuel iw cfg context expected types body env m2 = Returned (vals, m2') /\
      same_memory_effect (views_tile_footprint (region_store_views body) owned env step t) m1 m1' m2 m2'.
Proof.
  induction fuel as [|fuel IH];
    intros iw cfg context max_t step t owned tenv expected types body env m1 m2 vals m1'
      Hctx Hstep Ht Hchk Hm Hrbound Hwbound Hag Hrun;
    cbn [eval_region_in_context] in Hrun |- *; rewrite Hctx in Hrun |- *; cbn [bind_execution] in Hrun |- *;
    [discriminate|].
  destruct body as [kind ids|instr next].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in Hrun |- *.
    destruct (lookup_bindings env ids) as [bs|r| |r|r]; cbn [bind_execution] in Hrun |- *; try discriminate.
    destruct (runtime_arguments_check iw types bs); [|discriminate].
    injection Hrun as <- <-; exists m2; split; [reflexivity | apply same_memory_effect_refl; exact (proj1 Hag)].
  - cbn [check_region_tile_footprint] in Hchk; apply Bool.andb_true_iff in Hchk as [Hichk Hnchk].
    cbn [region_load_views] in Hrbound, Hag; cbn [region_store_views] in Hwbound |- *.
    apply views_bound_in_app in Hrbound as [Hrb_i Hrb_n].
    apply views_bound_in_app in Hwbound as [Hwb_i Hwb_n].
    destruct (eval_instruction_in_context iw cfg context fuel
                (eval_region_in_context fuel iw cfg context) instr env m1)
      as [[local mid1]|r| |r|r] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
    (* First prove instruction step *)
    assert (Hstep_ok :
      exists mid2,
        eval_instruction_in_context iw cfg context fuel
          (eval_region_in_context fuel iw cfg context) instr env m2 = Returned (local, mid2) /\
        same_memory_effect (views_tile_footprint (instruction_store_views instr) owned env step t) m1 mid1 m2 mid2).
    { destruct instr; cbn [check_instr_tile_footprint] in Hichk; try discriminate.
      - (* Scalar *)
        unfold eval_instruction_in_context in Estep |- *; rewrite Hctx in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct (lookup_scalars env operands); cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (eval_scalar iw operation _); cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (bind_fresh env result _); cbn [bind_execution] in Estep |- *; try discriminate.
        injection Estep as <- <-; exists m2; split; [reflexivity | apply same_memory_effect_refl; exact (proj1 Hag)].
      - (* Load *)
        unfold eval_instruction_in_context in Estep |- *; rewrite Hctx in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct (Hrb_i view (or_introl eq_refl)) as [b [d [Eb [El Hmlay]]]].
        rewrite (lookup_runtime_view_layout env view b d Eb El) in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct (lookup_scalars env indices) as [args|r| |r|r] eqn:Eargs; cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (eval_runtime_memref_load iw cfg (execution_access_context context) m1 b args)
          as [val|r| |r|r] eqn:Eload; cbn [bind_execution] in Estep; try discriminate.
        assert (Eload_eq : eval_runtime_memref_load iw cfg (execution_access_context context) m1 b args =
                           eval_runtime_memref_load iw cfg (execution_access_context context) m2 b args).
        { rewrite runtime_load_erasure_equation, El in Eload.
          destruct (runtime_view_check b) eqn:Hvc; [|discriminate].
          unfold eval_memref_load in Eload.
          destruct (admit_descriptor iw cfg m1 d) as [[]|r| |r|r]; cbn [bind_execution] in Eload; try discriminate.
          destruct (resolve_memref_access iw d args) as [off|r| |r|r] eqn:Eoff; cbn [bind_execution] in Eload; try discriminate.
          eapply eval_runtime_load_agree_slice; [exact El | exact (proj1 Hag) | exact Eoff|].
          intros addr Hrange; apply (proj2 Hag).
          exists view, b, d; repeat split; [apply in_or_app; left; left; reflexivity | exact Eb | exact El|].
          destruct (lookup_owned_view owned view) as [kind|] eqn:Eown; [|exact I].
          eapply check_owned_access_sound; eassumption. }
        rewrite <- Eload_eq, Eload; cbn [bind_execution].
        destruct (bind_fresh env result val); cbn [bind_execution] in Estep |- *; try discriminate.
        injection Estep as <- <-; exists m2; split; [reflexivity | apply same_memory_effect_refl; exact (proj1 Hag)].
      - (* Store *)
        unfold eval_instruction_in_context in Estep |- *; rewrite Hctx in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct (Hwb_i view (or_introl eq_refl)) as [b [d [Eb [El Hmlay]]]].
        rewrite (lookup_runtime_view_layout env view b d Eb El) in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct (lookup_binding env value) as [sv|r| |r|r]; cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (lookup_scalars env indices) as [args|r| |r|r] eqn:Eargs; cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (eval_runtime_memref_store iw cfg (execution_access_context context) m1 b args sv)
          as [st1|r| |r|r] eqn:Estore; cbn [bind_execution] in Estep; try discriminate.
        injection Estep as <- <-.
        destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ El Estore) as [off [_ [_ [_ [Eoff _]]]]].
        assert (Hwin : forall addr,
          off <= addr < off + Z.of_nat (storage_bytes (view_element d)) ->
          views_tile_footprint [view] owned env step t (view_allocation d) addr).
        { intros addr Hrange; exists view, b, d; repeat split; try (left; reflexivity); try assumption.
          destruct (lookup_owned_view owned view) as [kind|] eqn:Eo; [|exact I].
          eapply check_owned_access_sound; eassumption. }
        destruct (eval_runtime_store_same_effect iw cfg (execution_access_context context)
                    (views_tile_footprint [view] owned env step t) m1 m2 b d args sv st1 off
                    El (proj1 Hag) Eoff Hwin Estore) as [st2 [Estore2 Heff]].
        rewrite Estore2; cbn [bind_execution]; exists st2; split; [reflexivity | exact Heff].
      - (* Dim *)
        unfold eval_instruction_in_context in Estep |- *; rewrite Hctx in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct (lookup_runtime_view env view); cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (lookup_scalar env dimension); cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (eval_runtime_memref_dim iw _ _); cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (bind_fresh env result _); cbn [bind_execution] in Estep |- *; try discriminate.
        injection Estep as <- <-; exists m2; split; [reflexivity | apply same_memory_effect_refl; exact (proj1 Hag)].
      - (* GpuIdentity *)
        unfold eval_instruction_in_context in Estep |- *; rewrite Hctx in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct context as [|limits physical]; [discriminate|].
        destruct (lookup_scalars env operands); cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (eval_gpu_identity iw limits physical operation _); cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (bind_fresh env result _); cbn [bind_execution] in Estep |- *; try discriminate.
        injection Estep as <- <-; exists m2; split; [reflexivity | apply same_memory_effect_refl; exact (proj1 Hag)].
      - (* If *)
        apply Bool.andb_true_iff in Hichk as [Hyes Hno].
        cbn [instruction_load_views] in Hrb_i; apply views_bound_in_app in Hrb_i as [Hrby Hrbn].
        cbn [instruction_store_views] in Hwb_i |- *; apply views_bound_in_app in Hwb_i as [Hwby Hwbn].
        unfold eval_instruction_in_context in Estep |- *; rewrite Hctx in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct (lookup_scalar env condition) as [cv|r| |r|r]; cbn [bind_execution] in Estep |- *; try discriminate.
        unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Estep |- *.
        destruct (scalar_arguments_check iw [Integer W1] [cv]); [|discriminate].
        destruct cv as [cty cbits|cty]; [|discriminate].
        destruct (cbits =? 0); unfold check_typed_region_result in Estep |- *.
        + destruct (eval_region_in_context fuel iw cfg context YieldExit types0 no env m1)
            as [[bvals bm1]|r| |r|r] eqn:Ebr; cbn [bind_execution] in Estep; try discriminate.
          assert (Hag_no : memory_agree_on (views_tile_footprint (region_load_views no) owned env step t) m1 m2).
          { split; [exact (proj1 Hag)|].
            intros id addr [v [b [d [Hv Rest]]]]; apply (proj2 Hag); exists v, b, d;
              split; [apply in_or_app; left; apply in_or_app; right; exact Hv | exact Rest]. }
          destruct (IH iw cfg context max_t step t owned tenv YieldExit types0 no env m1 m2 bvals bm1
                      Hctx Hstep Ht Hno Hm Hrbn Hwbn Hag_no Ebr) as [bm2 [Ebr2 Heffb]].
          rewrite Ebr2; cbn [bind_execution].
          destruct (runtime_arguments_check iw types0 bvals); cbn [bind_execution] in Estep |- *; [|discriminate].
          destruct (bind_runtime_values env results bvals); cbn [bind_execution] in Estep |- *; try discriminate.
          injection Estep as <- <-; exists bm2; split; [reflexivity|].
          eapply same_memory_effect_weaken; [|exact Heffb].
          intros id addr [v [b [d [Hv Rest]]]]; exists v, b, d; split; [apply in_or_app; right; exact Hv | exact Rest].
        + destruct (eval_region_in_context fuel iw cfg context YieldExit types0 yes env m1)
            as [[bvals bm1]|r| |r|r] eqn:Ebr; cbn [bind_execution] in Estep; try discriminate.
          assert (Hag_yes : memory_agree_on (views_tile_footprint (region_load_views yes) owned env step t) m1 m2).
          { split; [exact (proj1 Hag)|].
            intros id addr [v [b [d [Hv Rest]]]]; apply (proj2 Hag); exists v, b, d;
              split; [apply in_or_app; left; apply in_or_app; left; exact Hv | exact Rest]. }
          destruct (IH iw cfg context max_t step t owned tenv YieldExit types0 yes env m1 m2 bvals bm1
                      Hctx Hstep Ht Hyes Hm Hrby Hwby Hag_yes Ebr) as [bm2 [Ebr2 Heffb]].
          rewrite Ebr2; cbn [bind_execution].
          destruct (runtime_arguments_check iw types0 bvals); cbn [bind_execution] in Estep |- *; [|discriminate].
          destruct (bind_runtime_values env results bvals); cbn [bind_execution] in Estep |- *; try discriminate.
          injection Estep as <- <-; exists bm2; split; [reflexivity|].
          eapply same_memory_effect_weaken; [|exact Heffb].
          intros id addr [v [b [d [Hv Rest]]]]; exists v, b, d; split; [apply in_or_app; left; exact Hv | exact Rest].
      - (* For *)
        cbn [instruction_load_views] in Hrb_i; cbn [instruction_store_views] in Hwb_i |- *.
        unfold eval_instruction_in_context in Estep |- *; rewrite Hctx in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct (lookup_scalar env lower) as [lo|r| |r|r] eqn:Elo; cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (lookup_scalar env upper) as [hi|r| |r|r] eqn:Ehi; cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (lookup_scalar env step0) as [st|r| |r|r] eqn:Est; cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (lookup_bindings env initial) as [init_vs|r| |r|r]; cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (Nat.eqb (length arguments) (length types0) && Nat.eqb (length results) (length types0)); [|discriminate].
        unfold bind_instruction_results, eval_runtime_for, eval_typed_for in Estep |- *.
        destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; st] && runtime_arguments_check iw types0 init_vs) eqn:Eargs;
          [|discriminate].
        destruct lo as [tlo vlo|tlo], hi as [thi vhi|thi], st as [tst vst|tst]; try discriminate.
        destruct (0 <? signed_bits iw Index vst) eqn:Hpos; [|discriminate].
        apply Z.ltb_lt in Hpos.
        assert (Hty_idx : tlo = Index /\ thi = Index /\ tst = Index).
        { apply Bool.andb_true_iff in Eargs as [Esc _]; unfold scalar_arguments_check in Esc; destruct tlo, thi, tst; cbn in Esc; repeat rewrite Bool.andb_true_iff in Esc; intuition congruence. }
        destruct Hty_idx as [-> [-> ->]].
        destruct (run_typed_for fuel iw (runtime_arguments_check iw types0) _
                    (signed_bits iw Index vlo) (signed_bits iw Index vhi) (signed_bits iw Index vst)
                    init_vs m1) as [[out fm1]|r| |r|r] eqn:Efor; cbn [bind_execution] in Estep; try discriminate.
        assert (Hag_body : memory_agree_on (views_tile_footprint (region_load_views body) owned env step t) m1 m2).
        { split; [exact (proj1 Hag)|].
          intros id addr [v [b [d [Hv Rest]]]]; apply (proj2 Hag); exists v, b, d;
            split; [apply in_or_app; left; exact Hv | exact Rest]. }
        assert (Hbody_ok : forall iv carried c1 c2 res s1,
          signed_bits iw Index vlo <= iv < signed_bits iw Index vhi ->
          (exists k, 0 <= k /\ iv = signed_bits iw Index vlo + k * signed_bits iw Index vst) ->
          memory_agree_on (views_tile_footprint (region_load_views body) owned env step t) c1 c2 ->
          bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
            (fun local0 => eval_region_in_context fuel iw cfg context YieldExit types0 body local0 c1) = Returned (res, s1) ->
          exists s2,
            bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
              (fun local0 => eval_region_in_context fuel iw cfg context YieldExit types0 body local0 c2) = Returned (res, s2) /\
            same_memory_effect (views_tile_footprint (region_store_views body) owned env step t) c1 s1 c2 s2).
        { intros iv carried c1 c2 res s1 Hrng Hstep_k Hcag Hiter.
          destruct (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
            as [benv|r| |r|r] eqn:Ebrv; cbn [bind_execution] in Hiter |- *; try discriminate.
          pose proof (bind_runtime_values_preserves_existing _ _ _ _ Ebrv) as Hbenv_pres.
          assert (Hbm : tile_env_models iw t
            (match inner_loop_iv_info (scalar_half iw Index) max_t tenv lower upper step0 with
             | Some info => (induction, info) :: tenv
             | None => tenv end) benv).
          { destruct (inner_loop_iv_info (scalar_half iw Index) max_t tenv lower upper step0) as [info|] eqn:Eii.
            - eapply tile_env_models_cons.
              + cbn [bind_runtime_values] in Ebrv.
                destruct (bind_fresh env induction (ScalarBinding (make_bits iw Index iv))) as [m_env|r| |r|r] eqn:Ebf;
                  cbn [bind_execution] in Ebrv; try discriminate.
                eapply bind_runtime_values_preserves_existing; [exact Ebrv | eapply bind_fresh_lookup; exact Ebf].
              + eapply inner_loop_iv_info_sound; [exact Ht | exact Hm | exact Eii | exact Elo | exact Ehi | exact Est | exact Hrng | exact Hstep_k].
              + eapply tile_env_models_preserved; [exact Hbenv_pres | exact Hm].
            - eapply tile_env_models_preserved; [exact Hbenv_pres | exact Hm]. }
          assert (Hcag' : memory_agree_on (views_tile_footprint (region_load_views body) owned benv step t) c1 c2).
          { split; [exact (proj1 Hcag)|].
            intros id addr Hfp; apply (proj2 Hcag).
            eapply views_tile_footprint_sub; [intros v Hv; exact Hv | exact Hbenv_pres | exact Hrb_i | exact Hfp]. }
          destruct (IH iw cfg context max_t step t owned _ YieldExit types0 body benv c1 c2 res s1
                      Hctx Hstep Ht Hichk Hbm
                      (views_bound_in_preserved _ _ _ _ Hbenv_pres Hrb_i)
                      (views_bound_in_preserved _ _ _ _ Hbenv_pres Hwb_i)
                      Hcag' Hiter) as [s2 [Hs2 Heffs]].
          exists s2; split; [exact Hs2|].
          eapply same_memory_effect_weaken; [|exact Heffs].
          intros id addr Hfp; eapply views_tile_footprint_sub; [intros v Hv; exact Hv | exact Hbenv_pres | exact Hwb_i | exact Hfp]. }
        destruct (run_typed_for_footprint_ok fuel iw types0
                    (views_tile_footprint (region_load_views body) owned env step t)
                    (views_tile_footprint (region_store_views body) owned env step t)
                    _ (signed_bits iw Index vlo) (signed_bits iw Index vhi) (signed_bits iw Index vst)
                    init_vs m1 m2 out fm1 Hbody_ok Hpos Hag_body Efor) as [fm2 [Efor2 Heff_for]].
        rewrite Efor2; cbn [bind_execution].
        destruct (bind_runtime_values env results out); cbn [bind_execution] in Estep |- *; try discriminate.
        injection Estep as <- <-; exists fm2; split; [reflexivity | exact Heff_for].
      - (* Floating *)
        unfold eval_instruction_in_context in Estep |- *; rewrite Hctx in Estep |- *; cbn [bind_execution] in Estep |- *.
        destruct (lookup_bindings env operands); cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (eval_floating_in (config_hardware cfg) iw operation _); cbn [bind_execution] in Estep |- *; try discriminate.
        destruct (bind_fresh env result _); cbn [bind_execution] in Estep |- *; try discriminate.
        injection Estep as <- <-; exists m2; split; [reflexivity | apply same_memory_effect_refl; exact (proj1 Hag)]. }
    destruct Hstep_ok as [mid2 [Estep2 Heff1]].
    rewrite Estep2; cbn [bind_execution].
    pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Estep) as Hpres.
    assert (Hm' : tile_env_models iw t
      (match instr with
       | ScalarInstruction id op ops =>
           match tile_scalar_transfer iw max_t tenv op ops with
           | Some info => (id, info) :: tenv
           | None => tenv
           end
       | _ => tenv
       end) local).
    { destruct instr; try (eapply tile_env_models_preserved; [exact Hpres | exact Hm]).
      destruct (tile_scalar_transfer iw max_t tenv operation operands) as [info|] eqn:Etr.
      - exact (proj2 (tile_scalar_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hm Etr Estep)).
      - eapply tile_env_models_preserved; [exact Hpres | exact Hm]. }
    assert (Hag_next : memory_agree_on (views_tile_footprint (region_load_views next) owned local step t) mid1 mid2).
    { assert (Hag_all : memory_agree_on (views_tile_footprint (instruction_load_views instr ++ region_load_views next) owned env step t) mid1 mid2).
      { eapply memory_agree_after_same_effect; [exact Hag | exact Heff1]. }
      split; [exact (proj1 Hag_all)|].
      intros id addr Hfp; apply (proj2 Hag_all).
      eapply views_tile_footprint_sub; [intros v Hv; apply in_or_app; right; exact Hv | exact Hpres | exact Hrb_n | exact Hfp]. }
    destruct (IH iw cfg context max_t step t owned _ expected types next local mid1 mid2 vals m1'
                Hctx Hstep Ht Hnchk Hm'
                (views_bound_in_preserved _ _ _ _ Hpres Hrb_n)
                (views_bound_in_preserved _ _ _ _ Hpres Hwb_n)
                Hag_next Hrun) as [m2' [Hrun2 Heff2]].
    exists m2'; split; [exact Hrun2|].
    eapply same_memory_effect_trans.
    + eapply same_memory_effect_weaken; [|exact Heff1].
      intros id addr [v [b [d [Hv Rest]]]]; exists v, b, d; split; [apply in_or_app; left; exact Hv | exact Rest].
    + eapply same_memory_effect_weaken; [|exact Heff2].
      intros id addr Hfp; eapply views_tile_footprint_sub;
        [intros v Hv; apply in_or_app; right; exact Hv | exact Hpres | exact Hwb_n | exact Hfp].
Qed.

(** Syntactic commutation theorem for distinct tile iterations [tA <> tB]
    ([tA + step <= tB \/ tB + step <= tA]). *)
Theorem tile_stage_iterations_commute :
  forall iw cfg context max_t step tA tB
         ownedA ownedB tenvA tenvB bodyA bodyB envA envB fuelA fuelB m0 mA mAB,
    check_execution_context iw context = Returned tt ->
    0 < step ->
    0 <= tA <= max_t ->
    0 <= tB <= max_t ->
    (tA + step <= tB \/ tB + step <= tA) ->
    check_region_tile_footprint iw max_t step ownedA tenvA bodyA = true ->
    check_region_tile_footprint iw max_t step ownedB tenvB bodyB = true ->
    tile_env_models iw tA tenvA envA ->
    tile_env_models iw tB tenvB envB ->
    views_bound_in (region_load_views bodyA) ownedA envA ->
    views_bound_in (region_store_views bodyA) ownedA envA ->
    views_bound_in (region_load_views bodyB) ownedB envB ->
    views_bound_in (region_store_views bodyB) ownedB envB ->
    (* Every pair of potentially conflicting views across A and B is either
       allocation-disjoint OR both tile-owned on the same descriptor layout! *)
    (forall vA vB bA dA bB dB,
       ((In vA (region_store_views bodyA) /\ In vB (region_load_views bodyB)) \/
        (In vA (region_load_views bodyA) /\ In vB (region_store_views bodyB)) \/
        (In vA (region_store_views bodyA) /\ In vB (region_store_views bodyB))) ->
       envA vA = Some bA -> runtime_view_layout bA = Some dA ->
       envB vB = Some bB -> runtime_view_layout bB = Some dB ->
       view_allocation dA <> view_allocation dB \/
       (exists kA kB,
          lookup_owned_view ownedA vA = Some kA /\
          lookup_owned_view ownedB vB = Some kB /\
          storage_bytes (view_element dA) = storage_bytes (view_element dB) /\
          view_offset dA = view_offset dB /\
          tile_view_stride kA = tile_view_stride kB /\
          0 < tile_view_stride kA)) ->
    eval_region_in_context fuelA iw cfg context YieldExit [] bodyA envA m0 = Returned ([], mA) ->
    eval_region_in_context fuelB iw cfg context YieldExit [] bodyB envB mA = Returned ([], mAB) ->
    exists mB mBA,
      eval_region_in_context fuelB iw cfg context YieldExit [] bodyB envB m0 = Returned ([], mB) /\
      eval_region_in_context fuelA iw cfg context YieldExit [] bodyA envA mB = Returned ([], mBA) /\
      byte_memory_equiv mAB mBA.
Proof.
  intros iw cfg context max_t step tA tB ownedA ownedB tenvA tenvB bodyA bodyB envA envB fuelA fuelB m0 mA mAB
    Hctx Hstep HtA HtB Hsep HchkA HchkB HmA HmB HrA HwA HrB HwB Hdisj HrunA HrunB.
  assert (HokA : region_footprint_ok iw cfg context
    (views_tile_footprint (region_load_views bodyA) ownedA envA step tA)
    (views_tile_footprint (region_store_views bodyA) ownedA envA step tA)
    YieldExit [] bodyA envA).
  { intros f m1 m2 vs m1' Hag Hrun; eapply check_region_tile_footprint_sound; eassumption. }
  assert (HokB : region_footprint_ok iw cfg context
    (views_tile_footprint (region_load_views bodyB) ownedB envB step tB)
    (views_tile_footprint (region_store_views bodyB) ownedB envB step tB)
    YieldExit [] bodyB envB).
  { intros f m1 m2 vs m1' Hag Hrun; eapply check_region_tile_footprint_sound; eassumption. }
  assert (Hconflict : forall vsA vsB,
    (forall vA vB, In vA vsA -> In vB vsB ->
      (In vA (region_store_views bodyA) /\ In vB (region_load_views bodyB)) \/
      (In vA (region_load_views bodyA) /\ In vB (region_store_views bodyB)) \/
      (In vA (region_store_views bodyA) /\ In vB (region_store_views bodyB))) ->
    forall id addr,
      views_tile_footprint vsA ownedA envA step tA id addr ->
      ~ views_tile_footprint vsB ownedB envB step tB id addr).
  { intros vsA vsB Hcond id addr [vA [bA [dA [HvA [EbA [ElA [HidA HslA]]]]]]]
                                 [vB [bB [dB [HvB [EbB [ElB [HidB HslB]]]]]]].
    destruct (Hdisj vA vB bA dA bB dB (Hcond vA vB HvA HvB) EbA ElA EbB ElB) as [Hne | [kA [kB [HkA [HkB [HB [Ho [HS Hpos]]]]]]]].
    - congruence.
    - rewrite HkA in HslA; rewrite HkB in HslB; rewrite HB, Ho, HS in HslA.
      assert (HposB : 0 < tile_view_stride kB) by lia;
      exact (tile_byte_slice_disjoint _ _ _ _ _ _ _ (storage_bytes_positive (view_element dB)) HposB Hstep Hsep HslA HslB). }
  eapply tile_stage_regions_commute; [exact HokA | exact HokB | | | | exact HrunA | exact HrunB].
  - apply Hconflict; auto.
  - intros id addr Hwb Hra; eapply (Hconflict (region_load_views bodyA) (region_store_views bodyB)); [auto | exact Hra | exact Hwb].
  - apply Hconflict; auto.
Qed.

(** ** 4. Iteration-List Bubbling & General Loop Fusion Theorem *)

Fixpoint iter_list (start step : Z) (count : nat) : list Z :=
  match count with
  | O => []
  | S n => start :: iter_list (start + step) step n
  end.

Fixpoint run_iters (ts : list Z) (f : Z -> byte_memory -> execution_outcome byte_memory)
    (m : byte_memory) : execution_outcome byte_memory :=
  match ts with
  | [] => Returned m
  | t :: rest => bind_execution (f t m) (fun m' => run_iters rest f m')
  end.

Fixpoint pairwise_rel (P : Z -> Z -> Prop) (ts : list Z) : Prop :=
  match ts with
  | [] => True
  | t :: rest => Forall (P t) rest /\ pairwise_rel P rest
  end.

Lemma iter_list_in : forall count start step t,
  In t (iter_list start step count) ->
  exists k, (k < count)%nat /\ t = start + Z.of_nat k * step.
Proof.
  induction count as [|n IH]; intros start step t Hin; cbn in Hin; [contradiction|].
  destruct Hin as [<- | Hin].
  - exists O; split; [lia | ring].
  - destruct (IH (start + step) step t Hin) as [k [Hk ->]].
    exists (S k); split; [lia | rewrite Nat2Z.inj_succ; ring].
Qed.

Lemma iter_list_pairwise_step : forall count start step,
  0 < step ->
  pairwise_rel (fun t1 t2 => t1 + step <= t2) (iter_list start step count).
Proof.
  induction count as [|n IH]; intros start step Hstep; cbn; [exact I|].
  split; [|apply IH; exact Hstep].
  apply Forall_forall; intros t2 Hin.
  destruct (iter_list_in n (start + step) step t2 Hin) as [k [_ ->]].
  nia.
Qed.

Lemma run_iters_equiv : forall ts f m1 m2 m1',
  (forall t a b a', In t ts -> byte_memory_equiv a b -> f t a = Returned a' ->
     exists b', f t b = Returned b' /\ byte_memory_equiv a' b') ->
  byte_memory_equiv m1 m2 ->
  run_iters ts f m1 = Returned m1' ->
  exists m2', run_iters ts f m2 = Returned m2' /\ byte_memory_equiv m1' m2'.
Proof.
  induction ts as [|t rest IH]; intros f m1 m2 m1' Hcompat Heq Hrun; cbn in Hrun |- *.
  - injection Hrun as <-; exists m2; auto.
  - destruct (f t m1) as [mid1|r| |r|r] eqn:E1; cbn [bind_execution] in Hrun; try discriminate.
    destruct (Hcompat t m1 m2 mid1 (or_introl eq_refl) Heq E1) as [mid2 [E2 Heq_mid]].
    rewrite E2; cbn [bind_execution].
    eapply IH; [intros x a b a' Hx; apply Hcompat; right; exact Hx | exact Heq_mid | exact Hrun].
Qed.

Lemma bubble_B_left_past_A :
  forall (P : Z -> Z -> Prop) (stepA stepB : Z -> byte_memory -> execution_outcome byte_memory)
         ts t0 m0 mA mB1,
    Forall (P t0) ts ->
    (forall t a b a', In t ts -> byte_memory_equiv a b -> stepA t a = Returned a' ->
       exists b', stepA t b = Returned b' /\ byte_memory_equiv a' b') ->
    (forall tA a0 a1 a2, In tA ts -> P t0 tA ->
       stepA tA a0 = Returned a1 -> stepB t0 a1 = Returned a2 ->
       exists b1 b2, stepB t0 a0 = Returned b1 /\ stepA tA b1 = Returned b2 /\ byte_memory_equiv a2 b2) ->
    run_iters ts stepA m0 = Returned mA ->
    stepB t0 mA = Returned mB1 ->
    exists mB0 mA',
      stepB t0 m0 = Returned mB0 /\
      run_iters ts stepA mB0 = Returned mA' /\
      byte_memory_equiv mB1 mA'.
Proof.
  intros P stepA stepB ts; induction ts as [|t1 rest IH];
    intros t0 m0 mA mB1 Hall Hcompat Hcomm HrunA HrunB; cbn in HrunA.
  - injection HrunA as <-; exists mB1, mB1; repeat split; [exact HrunB | apply byte_memory_equiv_refl].
  - inversion Hall as [|? ? Hp1 Hrest]; subst.
    destruct (stepA t1 m0) as [m1|r| |r|r] eqn:EA1; cbn [bind_execution] in HrunA; try discriminate.
    destruct (IH t0 m1 mA mB1 Hrest
                (fun t a b a' Hx => Hcompat t a b a' (or_intror Hx))
                (fun tA a0 a1 a2 Hx => Hcomm tA a0 a1 a2 (or_intror Hx))
                HrunA HrunB) as [mB_mid [mA_mid [EB_mid [EA_rest Heq1]]]].
    destruct (Hcomm t1 m0 m1 mB_mid (or_introl eq_refl) Hp1 EA1 EB_mid)
      as [mB0 [m1' [EB0 [EA1' Heq_mid]]]].
    destruct (run_iters_equiv rest stepA mB_mid m1' mA_mid
                (fun t a b a' Hx => Hcompat t a b a' (or_intror Hx))
                Heq_mid EA_rest) as [mA' [EA_rest' Heq2]].
    exists mB0, mA'; split; [exact EB0 | split].
    + cbn [run_iters]; rewrite EA1'; cbn [bind_execution]; exact EA_rest'.
    + eapply byte_memory_equiv_trans; eassumption.
Qed.

Theorem fuse_iter_list_sound :
  forall (P : Z -> Z -> Prop)
         (stepA stepB stepF : Z -> byte_memory -> execution_outcome byte_memory)
         ts m0 mA mAB,
    pairwise_rel P ts ->
    (forall t a b a', In t ts -> byte_memory_equiv a b -> stepA t a = Returned a' ->
       exists b', stepA t b = Returned b' /\ byte_memory_equiv a' b') ->
    (forall t a b a', In t ts -> byte_memory_equiv a b -> stepB t a = Returned a' ->
       exists b', stepB t b = Returned b' /\ byte_memory_equiv a' b') ->
    (forall t a b a', In t ts -> byte_memory_equiv a b -> stepF t a = Returned a' ->
       exists b', stepF t b = Returned b' /\ byte_memory_equiv a' b') ->
    (forall tA tB a0 a1 a2, In tA ts -> In tB ts -> P tB tA ->
       stepA tA a0 = Returned a1 -> stepB tB a1 = Returned a2 ->
       exists b1 b2, stepB tB a0 = Returned b1 /\ stepA tA b1 = Returned b2 /\ byte_memory_equiv a2 b2) ->
    (forall t a0 a1 a2, In t ts ->
       stepA t a0 = Returned a1 -> stepB t a1 = Returned a2 ->
       exists aF, stepF t a0 = Returned aF /\ byte_memory_equiv a2 aF) ->
    run_iters ts stepA m0 = Returned mA ->
    run_iters ts stepB mA = Returned mAB ->
    exists mF,
      run_iters ts stepF m0 = Returned mF /\
      byte_memory_equiv mAB mF.
Proof.
  intros P stepA stepB stepF ts; induction ts as [|t0 rest IH];
    intros m0 mA mAB Hpw HcA HcB HcF Hcomm Hmatch HrunA HrunB; cbn in HrunA, HrunB.
  - injection HrunA as <-; injection HrunB as <-; exists m0; split; [reflexivity | apply byte_memory_equiv_refl].
  - destruct Hpw as [Hall Hpw_rest].
    destruct (stepA t0 m0) as [mA1|r| |r|r] eqn:EA0; cbn [bind_execution] in HrunA; try discriminate.
    destruct (stepB t0 mA) as [mB1|r| |r|r] eqn:EB0; cbn [bind_execution] in HrunB; try discriminate.
    destruct (bubble_B_left_past_A P stepA stepB rest t0 mA1 mA mB1 Hall
                (fun t a b a' Hx => HcA t a b a' (or_intror Hx))
                (fun tA a0 a1 a2 Hx Hp => Hcomm tA t0 a0 a1 a2 (or_intror Hx) (or_introl eq_refl) Hp)
                HrunA EB0) as [mB0 [mA' [EB_mA1 [EA_rest Heq_B1]]]].
    destruct (Hmatch t0 m0 mA1 mB0 (or_introl eq_refl) EA0 EB_mA1) as [mF1 [EF0 Heq_F1]].
    destruct (run_iters_equiv rest stepB mB1 mA' mAB
                (fun t a b a' Hx => HcB t a b a' (or_intror Hx))
                Heq_B1 HrunB) as [mAB' [EB_rest Heq_AB]].
    destruct (IH mB0 mA' mAB' Hpw_rest
                (fun t a b a' Hx => HcA t a b a' (or_intror Hx))
                (fun t a b a' Hx => HcB t a b a' (or_intror Hx))
                (fun t a b a' Hx => HcF t a b a' (or_intror Hx))
                (fun tA tB a0 a1 a2 Hx Hy => Hcomm tA tB a0 a1 a2 (or_intror Hx) (or_intror Hy))
                (fun t a0 a1 a2 Hx => Hmatch t a0 a1 a2 (or_intror Hx))
                EA_rest EB_rest) as [mF_mid [EF_rest Heq_mid]].
    destruct (run_iters_equiv rest stepF mB0 mF1 mF_mid
                (fun t a b a' Hx => HcF t a b a' (or_intror Hx))
                Heq_F1 EF_rest) as [mF [EF_rest' Heq_F]].
    exists mF; split.
    + cbn [run_iters]; rewrite EF0; cbn [bind_execution]; exact EF_rest'.
    + eapply byte_memory_equiv_trans; [exact Heq_AB | eapply byte_memory_equiv_trans; eassumption].
Qed.

(** Bridge between [run_typed_for] (void loop) and [run_iters]. *)
Definition void_body_step (g : typed_loop_body runtime_binding) (t : Z) (m : byte_memory)
    : execution_outcome byte_memory :=
  bind_execution (g t [] m) (fun '(vs, m') =>
    match vs with [] => Returned m' | _ => Unsupported ("non-void loop body"%string) end).

Lemma loop_run_to_run_iters : forall iw g start step upper count states,
  loop_run iw g start step upper count states ->
  run_iters (iter_list start step count) (void_body_step g) (states O) = Returned (states count).
Proof.
  intros iw g start step upper count; revert start.
  induction count as [|n IH]; intros start states Hrun; cbn [iter_list run_iters].
  - reflexivity.
  - destruct (loop_run_steps _ _ _ _ _ _ _ Hrun O ltac:(lia)) as [_ Hstep0].
    replace (start + Z.of_nat 0 * step) with start in Hstep0 by ring.
    unfold void_body_step; rewrite Hstep0; cbn [bind_execution].
    assert (Hshift : loop_run iw g (start + step) step upper n (fun k => states (S k))).
    { split.
      - intros k Hk; destruct (loop_run_steps _ _ _ _ _ _ _ Hrun (S k) ltac:(lia)) as [Hlt Hst].
        replace (start + step + Z.of_nat k * step) with (start + Z.of_nat (S k) * step) by (rewrite Nat2Z.inj_succ; ring).
        auto.
      - intros k Hk; pose proof (loop_run_next _ _ _ _ _ _ _ Hrun (S k) ltac:(lia)) as Hnx.
        replace (start + step + Z.of_nat (S k) * step) with (start + Z.of_nat (S (S k)) * step) by (rewrite !Nat2Z.inj_succ; ring).
        exact Hnx.
      - pose proof (loop_run_stop _ _ _ _ _ _ _ Hrun) as Hst.
        rewrite Nat2Z.inj_succ in Hst; lia. }
    exact (IH (start + step) (fun k => states (S k)) Hshift).
Qed.

Lemma run_iters_to_run_typed_for : forall count fuel iw g start step upper m final,
  (count <= fuel)%nat ->
  (forall k, (k < count)%nat -> start + Z.of_nat k * step < upper) ->
  (forall k, (k < count)%nat -> signed_index_range iw (start + Z.of_nat (S k) * step)) ->
  upper <= start + Z.of_nat count * step ->
  run_iters (iter_list start step count) (void_body_step g) m = Returned final ->
  run_typed_for fuel iw (runtime_arguments_check iw []) g start upper step [] m = Returned ([], final).
Proof.
  induction count as [|n IH]; intros fuel iw g start step upper m final Hfuel Hlt Hrng Hstop Hrun;
    cbn [iter_list run_iters] in Hrun.
  - injection Hrun as <-; apply run_typed_for_zero_iterations; cbn in Hstop; lia.
  - destruct fuel as [|fuel']; [lia|].
    unfold void_body_step in Hrun.
    destruct (g start [] m) as [[[|? ?] mid]|r| |r|r] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
    cbn [run_typed_for].
    assert (Hlt0 : start < upper) by (pose proof (Hlt O ltac:(lia)); lia).
    assert (Hrng0 : signed_index_range iw (start + step)) by (pose proof (Hrng O ltac:(lia)) as H0; replace (start + step) with (start + Z.of_nat 1 * step) by lia; exact H0).
    rewrite (proj2 (Z.ltb_lt _ _) Hlt0), (proj2 (signed_index_rangeb_spec _ _) Hrng0).
    unfold check_typed_region_result; rewrite Estep; cbn [runtime_arguments_check bind_execution].
    apply IH; try lia; try exact Hrun.
    + intros k Hk; pose proof (Hlt (S k) ltac:(lia)); rewrite Nat2Z.inj_succ in *; lia.
    + intros k Hk; pose proof (Hrng (S k) ltac:(lia)) as H; rewrite !Nat2Z.inj_succ in *;
        replace (start + step + Z.succ (Z.of_nat k) * step) with (start + Z.succ (Z.succ (Z.of_nat k)) * step) by lia; exact H.
Qed.

(** ** General Void Loop Fusion Theorem ([tile_stage_loop_fusion_sound]) *)
Theorem tile_stage_loop_fusion_sound :
  forall iw cfg context max_t
         loA hiA stA ivA bodyA
         loB hiB stB ivB bodyB
         loF hiF stF ivF bodyF
         envA envB envF fuelA fuelB fuelF
         m0 mA mB0 mAB lo_v hi_v st_v ownedA ownedB tenvA0 tenvB0,
    check_execution_context iw context = Returned tt ->
    lookup_scalar envA loA = Returned lo_v ->
    lookup_scalar envA hiA = Returned hi_v ->
    lookup_scalar envA stA = Returned st_v ->
    lookup_scalar envB loB = Returned lo_v ->
    lookup_scalar envB hiB = Returned hi_v ->
    lookup_scalar envB stB = Returned st_v ->
    lookup_scalar envF loF = Returned lo_v ->
    lookup_scalar envF hiF = Returned hi_v ->
    lookup_scalar envF stF = Returned st_v ->
    0 <= loop_value iw lo_v ->
    loop_value iw hi_v <= max_t + 1 ->
    0 < loop_value iw st_v ->
    (let step := loop_value iw st_v in
     check_region_tile_footprint iw max_t step ownedA ((ivA, TiOuterOff 0 0) :: tenvA0) bodyA = true /\
     check_region_tile_footprint iw max_t step ownedB ((ivB, TiOuterOff 0 0) :: tenvB0) bodyB = true /\
     (forall t, 0 <= t <= max_t -> tile_env_models iw t tenvA0 envA) /\
     (forall t, 0 <= t <= max_t -> tile_env_models iw t tenvB0 envB) /\
     views_bound_in (region_load_views bodyA) ownedA envA /\
     views_bound_in (region_store_views bodyA) ownedA envA /\
     views_bound_in (region_load_views bodyB) ownedB envB /\
     views_bound_in (region_store_views bodyB) ownedB envB /\
     (forall vA vB bA dA bB dB,
        ((In vA (region_store_views bodyA) /\ In vB (region_load_views bodyB)) \/
         (In vA (region_load_views bodyA) /\ In vB (region_store_views bodyB)) \/
         (In vA (region_store_views bodyA) /\ In vB (region_store_views bodyB))) ->
        envA vA = Some bA -> runtime_view_layout bA = Some dA ->
        envB vB = Some bB -> runtime_view_layout bB = Some dB ->
        view_allocation dA <> view_allocation dB \/
        (exists kA kB,
           lookup_owned_view ownedA vA = Some kA /\
           lookup_owned_view ownedB vB = Some kB /\
           storage_bytes (view_element dA) = storage_bytes (view_element dB) /\
           view_offset dA = view_offset dB /\
           tile_view_stride kA = tile_view_stride kB /\
           0 < tile_view_stride kA))) ->
    (* Single-iteration body composition: running [bodyA(t)] then [bodyB(t)] matches [bodyF(t)] *)
    (forall t a0 a1 a2,
       loop_value iw lo_v <= t < loop_value iw hi_v ->
       flat_loop_body iw (eval_region_in_context fuelA iw cfg context) envA ivA bodyA t [] a0 = Returned ([], a1) ->
       flat_loop_body iw (eval_region_in_context fuelB iw cfg context) envB ivB bodyB t [] a1 = Returned ([], a2) ->
       exists aF,
         flat_loop_body iw (eval_region_in_context fuelF iw cfg context) envF ivF bodyF t [] a0 = Returned ([], aF) /\
         byte_memory_equiv a2 aF) ->
    byte_memory_equiv mA mB0 ->
    eval_instruction_in_context iw cfg context fuelA (eval_region_in_context fuelA iw cfg context)
      (ForInstruction loA hiA stA ivA [] [] [] [] bodyA) envA m0 = Returned (envA, mA) ->
    eval_instruction_in_context iw cfg context fuelB (eval_region_in_context fuelB iw cfg context)
      (ForInstruction loB hiB stB ivB [] [] [] [] bodyB) envB mB0 = Returned (envB, mAB) ->
    exists fuelF_loop mF,
      eval_instruction_in_context iw cfg context fuelF_loop (eval_region_in_context fuelF_loop iw cfg context)
        (ForInstruction loF hiF stF ivF [] [] [] [] bodyF) envF m0 = Returned (envF, mF) /\
      byte_memory_equiv mAB mF.
Proof.
  intros iw cfg context max_t loA hiA stA ivA bodyA loB hiB stB ivB bodyB loF hiF stF ivF bodyF
    envA envB envF fuelA fuelB fuelF m0 mA mB0 mAB lo_v hi_v st_v ownedA ownedB tenvA0 tenvB0
    Hctx HloA HhiA HstA HloB HhiB HstB HloF HhiF HstF Hlo_nn Hhi_max Hst_pos
    [HchkA [HchkB [HmA0 [HmB0 [HrA [HwA [HrB [HwB Hdisj]]]]]]]] HbodyF HeqAB HrunA HrunB.
  (* Unpack ForA and ForB *)
  unfold eval_instruction_in_context in HrunA, HrunB; rewrite Hctx in HrunA, HrunB; cbn [bind_execution] in HrunA, HrunB.
  rewrite HloA, HhiA, HstA in HrunA; rewrite HloB, HhiB, HstB in HrunB;
    cbn [lookup_bindings length Nat.eqb andb bind_execution] in HrunA, HrunB.
  unfold bind_instruction_results in HrunA, HrunB.
  match type of HrunA with context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
    change g with (flat_loop_body iw (eval_region_in_context fuelA iw cfg context) envA ivA bodyA) in HrunA end.
  match type of HrunB with context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
    change g with (flat_loop_body iw (eval_region_in_context fuelB iw cfg context) envB ivB bodyB) in HrunB end.
  destruct (eval_runtime_for fuelA iw [] (flat_loop_body iw (eval_region_in_context fuelA iw cfg context) envA ivA bodyA)
              lo_v hi_v st_v [] m0) as [[[|? ?] mA']|r| |r|r] eqn:EforA; cbn [bind_runtime_values bind_execution] in HrunA; try discriminate.
  injection HrunA as ->.
  destruct (eval_runtime_for fuelB iw [] (flat_loop_body iw (eval_region_in_context fuelB iw cfg context) envB ivB bodyB)
              lo_v hi_v st_v [] mB0) as [[[|? ?] mAB']|r| |r|r] eqn:EforB; cbn [bind_runtime_values bind_execution] in HrunB; try discriminate.
  injection HrunB as ->.
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ EforA) as [HposA [HloRngA HrunLoopA]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ EforB) as [_ [_ HrunLoopB]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ HrunLoopA) as [_ [count [sA [FsA [LsA LA]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ HrunLoopB) as [_ [countB [sB [FsB [LsB LB]]]]].
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ LA LB) as <-.
  set (start := loop_value iw lo_v) in *.
  set (upper := loop_value iw hi_v) in *.
  set (step := loop_value iw st_v) in *.
  set (gA := flat_loop_body iw (eval_region_in_context fuelA iw cfg context) envA ivA bodyA).
  set (gB := flat_loop_body iw (eval_region_in_context fuelB iw cfg context) envB ivB bodyB).
  set (gF := flat_loop_body iw (eval_region_in_context (Nat.max fuelF count) iw cfg context) envF ivF bodyF).
  pose proof (loop_run_to_run_iters _ _ _ _ _ _ _ LA) as HitersA; rewrite FsA, LsA in HitersA.
  pose proof (loop_run_to_run_iters _ _ _ _ _ _ _ LB) as HitersB; rewrite FsB, LsB in HitersB.
  (* Transport HitersB from mB0 back to mA *)
  assert (Hcompat : forall f_fuel env iv body t a b a',
    byte_memory_equiv a b ->
    void_body_step (flat_loop_body iw (eval_region_in_context f_fuel iw cfg context) env iv body) t a = Returned a' ->
    exists b', void_body_step (flat_loop_body iw (eval_region_in_context f_fuel iw cfg context) env iv body) t b = Returned b' /\
      byte_memory_equiv a' b').
  { intros f_fuel env iv body t a b a' Heq Hstep.
    unfold void_body_step, flat_loop_body in Hstep |- *; cbn [bind_runtime_values] in Hstep |- *.
    destruct (bind_fresh env iv (ScalarBinding (make_bits iw Index t))) as [loc|r| |r|r]; cbn [bind_execution] in Hstep |- *; try discriminate.
    destruct (eval_region_in_context f_fuel iw cfg context YieldExit [] body loc a)
      as [[[|? ?] fin1]|r| |r|r] eqn:Er1; cbn [bind_execution] in Hstep; try discriminate.
    injection Hstep as <-.
    destruct (region_memory_equiv iw cfg context f_fuel YieldExit [] body loc a b [] fin1 Heq Er1) as [fin2 [Er2 Heq2]].
    rewrite Er2; cbn [bind_execution]; exists fin2; auto. }
  destruct (run_iters_equiv (iter_list start step count) (void_body_step gB) mB0 mA mAB
              (fun t a b a' _ => Hcompat fuelB envB ivB bodyB t a b a')
              (byte_memory_equiv_sym _ _ HeqAB) HitersB) as [mAB_from_mA [HitersB_mA Heq_AB_shift]].
  (* Apply fuse_iter_list_sound! *)
  assert (Hiter_bounds : forall t, In t (iter_list start step count) -> start <= t < upper).
  { intros t Hin; destruct (iter_list_in _ _ _ _ Hin) as [k [Hk ->]].
    destruct (loop_run_steps _ _ _ _ _ _ _ LA k Hk) as [Hlt _]; nia. }
  assert (Hcomm : forall tA tB a0 a1 a2,
    In tA (iter_list start step count) -> In tB (iter_list start step count) ->
    tB + step <= tA ->
    void_body_step gA tA a0 = Returned a1 ->
    void_body_step gB tB a1 = Returned a2 ->
    exists b1 b2,
      void_body_step gB tB a0 = Returned b1 /\
      void_body_step gA tA b1 = Returned b2 /\
      byte_memory_equiv a2 b2).
  { intros tA tB a0 a1 a2 HinA HinB Hlt HstA' HstB'.
    pose proof (Hiter_bounds tA HinA) as HbA; pose proof (Hiter_bounds tB HinB) as HbB.
    unfold void_body_step in HstA', HstB' |- *.
    destruct (gA tA [] a0) as [[[|? ?] r1]|r| |r|r] eqn:EgA; cbn [bind_execution] in HstA'; try discriminate; injection HstA' as ->.
    destruct (gB tB [] a1) as [[[|? ?] r2]|r| |r|r] eqn:EgB; cbn [bind_execution] in HstB'; try discriminate; injection HstB' as ->.
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgA) as [locA [HbindA HregA]].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgB) as [locB [HbindB HregB]].
    pose proof (bind_fresh_preserves_existing _ _ _ _ HbindA) as HpresA.
    pose proof (bind_fresh_preserves_existing _ _ _ _ HbindB) as HpresB.
    pose proof (index_half_modulus iw) as Hhalf.
    assert (Hwf_t : forall z, 0 <= z < upper ->
      make_bits iw Index z = Bits Index z /\ value_well_formed iw (Bits Index z)).
    { intros z Hz.
      assert (Hupper_half : upper <= scalar_half iw Index).
      { destruct hi_v as [? hbits|]; [|cbn in *; lia].
        unfold upper, loop_value; pose proof (signed_bits_index_range iw hbits) as [_ Hh]; lia. }
      assert (Hwf : value_well_formed iw (Bits Index z)) by (unfold value_well_formed; lia).
      unfold make_bits; rewrite normalize_bits_small by exact Hwf; auto. }
    assert (HtmA : tile_env_models iw tA ((ivA, TiOuterOff 0 0) :: tenvA0) locA).
    { eapply tile_env_models_cons; [eapply bind_fresh_lookup; exact HbindA| |eapply tile_env_models_preserved; [exact HpresA | apply HmA0; lia]].
      destruct (Hwf_t tA ltac:(lia)) as [-> Hwf]; cbn [tile_info_models]; split; [exact Hwf|].
      assert (Hupper_half : upper <= scalar_half iw Index) by (destruct hi_v as [? hbits|]; [unfold upper, loop_value; pose proof (signed_bits_index_range iw hbits) as [_ Hh]; lia | cbn in *; lia]).
      lia. }
    assert (HtmB : tile_env_models iw tB ((ivB, TiOuterOff 0 0) :: tenvB0) locB).
    { eapply tile_env_models_cons; [eapply bind_fresh_lookup; exact HbindB| |eapply tile_env_models_preserved; [exact HpresB | apply HmB0; lia]].
      destruct (Hwf_t tB ltac:(lia)) as [-> Hwf]; cbn [tile_info_models]; split; [exact Hwf|].
      assert (Hupper_half : upper <= scalar_half iw Index) by (destruct hi_v as [? hbits|]; [unfold upper, loop_value; pose proof (signed_bits_index_range iw hbits) as [_ Hh]; lia | cbn in *; lia]).
      lia. }
    destruct (tile_stage_iterations_commute iw cfg context max_t step tA tB
                ownedA ownedB ((ivA, TiOuterOff 0 0) :: tenvA0) ((ivB, TiOuterOff 0 0) :: tenvB0)
                bodyA bodyB locA locB fuelA fuelB a0 a1 a2
                Hctx Hst_pos ltac:(lia) ltac:(lia) (or_intror Hlt) HchkA HchkB HtmA HtmB
                (views_bound_in_preserved _ _ _ _ HpresA HrA)
                (views_bound_in_preserved _ _ _ _ HpresA HwA)
                (views_bound_in_preserved _ _ _ _ HpresB HrB)
                (views_bound_in_preserved _ _ _ _ HpresB HwB)
                (fun vA vB bA dA bB dB Hcond EbA ElA EbB ElB =>
                   ltac:(
                     assert (Hva_in : In vA (region_load_views bodyA) \/ In vA (region_store_views bodyA)) by tauto;
                     assert (Hvb_in : In vB (region_load_views bodyB) \/ In vB (region_store_views bodyB)) by tauto;
                     assert (EbA0 : envA vA = Some bA) by (
                       destruct Hva_in as [Hv|Hv]; [destruct (HrA vA Hv) as [b0 [d0 [E0 _]]] | destruct (HwA vA Hv) as [b0 [d0 [E0 _]]]];
                       pose proof (HpresA vA b0 E0) as E0'; rewrite E0' in EbA; injection EbA as <-; exact E0);
                     assert (EbB0 : envB vB = Some bB) by (
                       destruct Hvb_in as [Hv|Hv]; [destruct (HrB vB Hv) as [b0 [d0 [E0 _]]] | destruct (HwB vB Hv) as [b0 [d0 [E0 _]]]];
                       pose proof (HpresB vB b0 E0) as E0'; rewrite E0' in EbB; injection EbB as <-; exact E0);
                     exact (Hdisj vA vB bA dA bB dB Hcond EbA0 ElA EbB0 ElB)))
                HregA HregB) as [b1 [b2 [HregB0 [HregAB Heqb]]]].
    exists b1, b2; repeat split; try exact Heqb.
    - unfold gB, flat_loop_body; cbn [bind_runtime_values]; rewrite HbindB; cbn [bind_execution]; rewrite HregB0; reflexivity.
    - unfold gA, flat_loop_body; cbn [bind_runtime_values]; rewrite HbindA; cbn [bind_execution]; rewrite HregAB; reflexivity. }
  assert (Hmatch : forall t a0 a1 a2,
    In t (iter_list start step count) ->
    void_body_step gA t a0 = Returned a1 ->
    void_body_step gB t a1 = Returned a2 ->
    exists aF, void_body_step gF t a0 = Returned aF /\ byte_memory_equiv a2 aF).
  { intros t a0 a1 a2 Hin HstA' HstB'.
    unfold void_body_step in HstA', HstB' |- *.
    destruct (gA t [] a0) as [[[|? ?] r1]|r| |r|r] eqn:EgA; cbn [bind_execution] in HstA'; try discriminate; injection HstA' as ->.
    destruct (gB t [] a1) as [[[|? ?] r2]|r| |r|r] eqn:EgB; cbn [bind_execution] in HstB'; try discriminate; injection HstB' as ->.
    destruct (HbodyF t a0 a1 a2 (Hiter_bounds t Hin) EgA EgB) as [aF [EgF HeqF]].
    exists aF; split; [|exact HeqF].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgF) as [locF [HbindF HregF]].
    unfold gF, flat_loop_body; cbn [bind_runtime_values]; rewrite HbindF; cbn [bind_execution].
    rewrite (region_complete_more_fuel fuelF (Nat.max fuelF count) iw cfg context YieldExit [] bodyF locF a0 [] aF (Nat.le_max_l _ _) HregF).
    reflexivity. }
  destruct (fuse_iter_list_sound (fun t1 t2 => t1 + step <= t2)
              (void_body_step gA) (void_body_step gB) (void_body_step gF)
              (iter_list start step count) m0 mA mAB_from_mA
              (iter_list_pairwise_step count start step Hst_pos)
              (fun t a b a' _ => Hcompat fuelA envA ivA bodyA t a b a')
              (fun t a b a' _ => Hcompat fuelB envB ivB bodyB t a b a')
              (fun t a b a' _ => Hcompat (Nat.max fuelF count) envF ivF bodyF t a b a')
              Hcomm Hmatch HitersA HitersB_mA) as [mF [HitersF Heq_final]].
  exists (Nat.max fuelF count), mF; split.
  - unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution].
    rewrite HloF, HhiF, HstF; cbn [lookup_bindings length Nat.eqb andb bind_execution].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for.
    unfold eval_runtime_for, eval_typed_for in EforA.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo_v; hi_v; st_v] && runtime_arguments_check iw [] []);
      [|discriminate].
    destruct lo_v, hi_v, st_v; try discriminate.
    destruct (0 <? signed_bits iw Index bits1); [|discriminate].
    change (signed_bits iw Index bits) with start; change (signed_bits iw Index bits0) with upper;
      change (signed_bits iw Index bits1) with step.
    match goal with |- context [run_typed_for _ _ _ ?g _ _ _ _ _] => change g with gF end.
    rewrite (run_iters_to_run_typed_for count (Nat.max fuelF count) iw gF start step upper m0 mF
               (Nat.le_max_r _ _)
               (fun k Hk => proj1 (loop_run_steps _ _ _ _ _ _ _ LA k Hk))
               (loop_run_next _ _ _ _ _ _ _ LA)
               (loop_run_stop _ _ _ _ _ _ _ LA)
               HitersF).
    reflexivity.
  - eapply byte_memory_equiv_trans; [exact Heq_AB_shift | exact Heq_final].
Qed.

(** ** 5. Dead-Intermediate Tile Scratchpad Demotion ([StaticAttributions]) *)

(** Specification of a demoted intermediate buffer [T -> S_tile] whose tile
    slice at iteration [t] is shifted by [shift t] bytes into [S_tile]. *)
Record tile_scratchpad_entry := {
  tse_views_H : list nat;
  tse_view_S : nat;
  tse_desc_T : memref_descriptor;
  tse_desc_S : memref_descriptor;
  tse_shift : Z -> Z;
}.

Definition demoted_allocs (entries : list tile_scratchpad_entry) : list nat :=
  flat_map (fun e => [view_allocation (tse_desc_T e); view_allocation (tse_desc_S e)]) entries.

(** Intra-tile memory simulation invariant between HBM-fused memory [mH] and
    scratchpad-demoted memory [mS] at iteration [t] with written-byte mask
    [written : nat -> Z -> Prop] (indexed by scratch allocation ID and local
    byte offset). *)
Definition scratchpad_tile_mem_rel
    (entries : list tile_scratchpad_entry)
    (t : Z)
    (written : nat -> Z -> Prop)
    (mH mS : byte_memory) : Prop :=
  (forall id, ~ In id (demoted_allocs entries) -> allocation_agree mH mS id) /\
  Forall (fun e =>
    exists aT aS,
      mH (view_allocation (tse_desc_T e)) = Some aT /\
      mS (view_allocation (tse_desc_S e)) = Some aS /\
      view_element (tse_desc_S e) = view_element (tse_desc_T e) /\
      forall off,
        written (view_allocation (tse_desc_S e)) off ->
        allocation_cells aS off = allocation_cells aT (off + tse_shift e t)) entries.

Lemma scratchpad_tile_mem_rel_init : forall entries t mH mS,
  (forall id, ~ In id (demoted_allocs entries) -> allocation_agree mH mS id) ->
  Forall (fun e =>
    exists aT aS,
      mH (view_allocation (tse_desc_T e)) = Some aT /\
      mS (view_allocation (tse_desc_S e)) = Some aS /\
      view_element (tse_desc_S e) = view_element (tse_desc_T e)) entries ->
  scratchpad_tile_mem_rel entries t (fun _ _ => False) mH mS.
Proof.
  intros entries t mH mS Hout Hall; split; [exact Hout|].
  eapply Forall_impl; [|exact Hall].
  intros e [aT [aS [HT [HS He]]]]; exists aT, aS; repeat split; try assumption; intros off [].
Qed.

Lemma nth_error_map_unique : forall {A B : Type} (f : A -> B) (xs : list A) (i j : nat) (x y : A),
  NoDup (map f xs) ->
  nth_error xs i = Some x ->
  nth_error xs j = Some y ->
  f x = f y ->
  i = j /\ x = y.
Proof.
  intros A B f xs; induction xs as [|h t IH]; intros [|i] [|j] x y Hdup Hi Hj Heq; cbn in Hi, Hj; try discriminate.
  - injection Hi as <-; injection Hj as <-; auto.
  - inversion Hdup as [|? ? Hnot _]; subst; injection Hi as <-.
    exfalso; apply Hnot; rewrite Heq; apply in_map; eapply nth_error_In; exact Hj.
  - inversion Hdup as [|? ? Hnot _]; subst; injection Hj as <-.
    exfalso; apply Hnot; rewrite <- Heq; apply in_map; eapply nth_error_In; exact Hi.
  - inversion Hdup as [|? ? _ Htail]; subst.
    destruct (IH i j x y Htail Hi Hj Heq) as [-> ->]; auto.
Qed.

Definition bindings_same_view_kind (bT bS : runtime_binding) : Prop :=
  (exists dT dS, bT = MemrefBinding dT /\ bS = MemrefBinding dS) \/
  (exists fmt dT dS, bT = FloatingMemrefBinding fmt dT /\ bS = FloatingMemrefBinding fmt dS).

(** Single-store preservation of [scratchpad_tile_mem_rel] when a store to [T]
    at [offT] is replaced by a store to [S_tile] at [offS = offT - shift t]. *)
Lemma scratchpad_demoted_store_step :
  forall iw cfg ctx entries idx e t written mH mS bT bS argsT argsS val mH' mS' offT offS,
    nth_error entries idx = Some e ->
    NoDup (map (fun x => view_allocation (tse_desc_T x)) entries) ->
    NoDup (map (fun x => view_allocation (tse_desc_S x)) entries) ->
    runtime_view_layout bT = Some (tse_desc_T e) ->
    runtime_view_layout bS = Some (tse_desc_S e) ->
    bindings_same_view_kind bT bS ->
    resolve_memref_access iw (tse_desc_T e) argsT = Returned offT ->
    resolve_memref_access iw (tse_desc_S e) argsS = Returned offS ->
    offT = offS + tse_shift e t ->
    scratchpad_tile_mem_rel entries t written mH mS ->
    eval_runtime_memref_store iw cfg ctx mH bT argsT val = Returned mH' ->
    eval_runtime_memref_store iw cfg ctx mS bS argsS val = Returned mS' ->
    scratchpad_tile_mem_rel entries t
      (fun id off => written id off \/
        (id = view_allocation (tse_desc_S e) /\
         offS <= off < offS + Z.of_nat (storage_bytes (view_element (tse_desc_S e)))))
      mH' mS'.
Proof.
  intros iw cfg ctx entries idx e t written mH mS bT bS argsT argsS val mH' mS' offT offS
    Hnth HdupT HdupS HlayT HlayS Hkind HoffT HoffS Hshift [Hout Hall] HstH HstS.
  pose proof (nth_error_In _ _ Hnth) as Hin.
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ HlayT HstH)
    as [oT [aT [tT [bitsT [EoT [EaT [EvT [EtyT [_ ->]]]]]]]]].
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ HlayS HstS)
    as [oS [aS [tS [bitsS [EoS [EaS [EvS [EtyS [_ ->]]]]]]]]].
  rewrite HoffT in EoT; injection EoT as <-.
  rewrite HoffS in EoS; injection EoS as <-.
  assert (Hbits : bitsT = bitsS /\ view_element (tse_desc_S e) = view_element (tse_desc_T e)).
  { rewrite Forall_forall in Hall; destruct (Hall e Hin) as [_ [_ [_ [_ [He _]]]]].
    split; [|exact He].
    destruct Hkind as [[d1 [d2 [-> ->]]] | [fmt [d1 [d2 [-> ->]]]]];
      cbn [runtime_store_value] in EvT, EvS; rewrite EvT in EvS; injection EvS; congruence. }
  destruct Hbits as [<- He_eq].
  split.
  - intros id Hnot.
    assert (HneT : id <> view_allocation (tse_desc_T e)).
    { intro E; apply Hnot; unfold demoted_allocs; apply in_flat_map; exists e; split; [exact Hin | left; symmetry; exact E]. }
    assert (HneS : id <> view_allocation (tse_desc_S e)).
    { intro E; apply Hnot; unfold demoted_allocs; apply in_flat_map; exists e; split; [exact Hin | right; left; symmetry; exact E]. }
    unfold allocation_agree; rewrite !replace_allocation_other by assumption; apply Hout; exact Hnot.
  - rewrite Forall_forall in Hall |- *; intros e' Hin'.
    destruct (In_nth_error _ _ Hin') as [idx' Hnth'].
    destruct (Hall e' Hin') as [aT' [aS' [EaT' [EaS' [He' Hcells']]]]].
    destruct (Nat.eq_dec (view_allocation (tse_desc_S e')) (view_allocation (tse_desc_S e))) as [EsameS|HneS].
    + destruct (nth_error_map_unique (fun x => view_allocation (tse_desc_S x)) entries idx' idx e' e HdupS Hnth' Hnth EsameS)
        as [_ ->].
      rewrite EaT in EaT'; injection EaT' as <-.
      rewrite EaS in EaS'; injection EaS' as <-.
      eexists _, _; rewrite !replace_allocation_same; repeat split; try exact He_eq.
      intros off [Hw | [_ Hrng]]; cbn [with_cells allocation_cells]; unfold write_bytes.
      * rewrite !encode_integer_length, He_eq in *.
        destruct ((offS <=? off) && (off <? offS + Z.of_nat (storage_bytes (view_element (tse_desc_T e))))) eqn:Eb1;
        destruct ((offT <=? off + tse_shift e t) && (off + tse_shift e t <? offT + Z.of_nat (storage_bytes (view_element (tse_desc_T e))))) eqn:Eb2.
        -- f_equal; lia.
        -- apply Bool.andb_true_iff in Eb1 as [L1 H1]; apply Z.leb_le in L1; apply Z.ltb_lt in H1.
           apply Bool.andb_false_iff in Eb2 as [L2|H2]; [apply Z.leb_gt in L2 | apply Z.ltb_ge in H2]; lia.
        -- apply Bool.andb_true_iff in Eb2 as [L2 H2]; apply Z.leb_le in L2; apply Z.ltb_lt in H2.
           apply Bool.andb_false_iff in Eb1 as [L1|H1]; [apply Z.leb_gt in L1 | apply Z.ltb_ge in H1]; lia.
        -- apply Hcells'; exact Hw.
      * rewrite !encode_integer_length, He_eq in *.
        assert (Eb1 : (offS <=? off) && (off <? offS + Z.of_nat (storage_bytes (view_element (tse_desc_T e)))) = true).
        { apply Bool.andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
        assert (Eb2 : (offT <=? off + tse_shift e t) && (off + tse_shift e t <? offT + Z.of_nat (storage_bytes (view_element (tse_desc_T e)))) = true).
        { apply Bool.andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
        rewrite Eb1, Eb2; f_equal; lia.
    + assert (HneT : view_allocation (tse_desc_T e') <> view_allocation (tse_desc_T e)).
      { intro EsameT.
        destruct (nth_error_map_unique (fun x => view_allocation (tse_desc_T x)) entries idx' idx e' e HdupT Hnth' Hnth EsameT)
          as [_ ->]; contradiction. }
      exists aT', aS'; rewrite !replace_allocation_other by assumption; repeat split; try assumption.
      intros off [Hw | [Hbad _]]; [apply Hcells'; exact Hw | contradiction].
Qed.

Lemma read_bytes_shifted : forall n cellsS cellsT offS shift,
  (forall off, offS <= off < offS + Z.of_nat n -> cellsS off = cellsT (off + shift)) ->
  read_bytes cellsS offS n = read_bytes cellsT (offS + shift) n.
Proof.
  induction n as [|n IH]; intros cellsS cellsT offS shift H; cbn [read_bytes]; [reflexivity|].
  rewrite H by lia.
  destruct (cellsT (offS + shift)) as [b|]; [|reflexivity].
  destruct (byte_validb b); [|reflexivity].
  replace (offS + shift + 1) with ((offS + 1) + shift) by ring.
  rewrite (IH cellsS cellsT (offS + 1) shift (fun off Ho => H off ltac:(rewrite Nat2Z.inj_succ; lia))).
  reflexivity.
Qed.

(** Single-load equality when loading from demoted [S_tile] at [offS = offT - shift t]
    for a cell written earlier in the SAME iteration [t] (write-before-read). *)
Lemma scratchpad_demoted_load_step :
  forall iw cfg ctx entries e t written mH mS bT bS argsT argsS offT offS valH valS,
    In e entries ->
    runtime_view_layout bT = Some (tse_desc_T e) ->
    runtime_view_layout bS = Some (tse_desc_S e) ->
    bindings_same_view_kind bT bS ->
    resolve_memref_access iw (tse_desc_T e) argsT = Returned offT ->
    resolve_memref_access iw (tse_desc_S e) argsS = Returned offS ->
    offT = offS + tse_shift e t ->
    scratchpad_tile_mem_rel entries t written mH mS ->
    (forall off, offS <= off < offS + Z.of_nat (storage_bytes (view_element (tse_desc_S e))) ->
       written (view_allocation (tse_desc_S e)) off) ->
    eval_runtime_memref_load iw cfg ctx mH bT argsT = Returned valH ->
    eval_runtime_memref_load iw cfg ctx mS bS argsS = Returned valS ->
    valH = valS.
Proof.
  intros iw cfg ctx entries e t written mH mS bT bS argsT argsS offT offS valH valS
    Hin HlayT HlayS Hkind HoffT HoffS Hshift [_ Hall] Hwr HldH HldS.
  rewrite Forall_forall in Hall; destruct (Hall e Hin) as [aT [aS [EaT [EaS [He Hcells]]]]].
  rewrite runtime_load_erasure_equation, HlayT in HldH.
  rewrite runtime_load_erasure_equation, HlayS in HldS.
  destruct (runtime_view_check bT); [|discriminate].
  destruct (runtime_view_check bS); [|discriminate].
  unfold eval_memref_load, eval_byte_load in HldH, HldS.
  destruct (admit_descriptor iw cfg mH (tse_desc_T e)) as [[]|r| |r|r]; cbn [bind_execution] in HldH; try discriminate.
  destruct (admit_descriptor iw cfg mS (tse_desc_S e)) as [[]|r| |r|r]; cbn [bind_execution] in HldS; try discriminate.
  rewrite HoffT in HldH; rewrite HoffS in HldS; cbn [bind_execution] in HldH, HldS.
  rewrite EaT in HldH; rewrite EaS in HldS.
  destruct (allocation_validb cfg aT); [|discriminate].
  destruct (allocation_validb cfg aS); [|discriminate].
  destruct (byte_access_check cfg ctx ReadAccess aT offT (view_element (tse_desc_T e))); [|discriminate].
  destruct (byte_access_check cfg ctx ReadAccess aS offS (view_element (tse_desc_S e))); [|discriminate].
  assert (Hrb : read_bytes (allocation_cells aS) offS (storage_bytes (view_element (tse_desc_S e))) =
                read_bytes (allocation_cells aT) offT (storage_bytes (view_element (tse_desc_T e)))).
  { rewrite Hshift, <- He; apply read_bytes_shifted; intros off Ho; apply Hcells, Hwr; exact Ho. }
  rewrite Hrb in HldS; rewrite He in HldS.
  destruct (read_bytes (allocation_cells aT) offT (storage_bytes (view_element (tse_desc_T e))))
    as [bs|r| |r|r]; cbn [bind_execution] in HldH, HldS; try discriminate.
  destruct Hkind as [[dT [dS [-> ->]]] | [fmt [dT [dS [-> ->]]]]];
    cbn [runtime_load_value] in HldH, HldS; congruence.
Qed.

(** Non-demoted store step preserves [scratchpad_tile_mem_rel]. *)
Lemma scratchpad_other_store_step :
  forall iw cfg ctx entries t written mH mS b d args val mH' mS',
    runtime_view_layout b = Some d ->
    ~ In (view_allocation d) (demoted_allocs entries) ->
    scratchpad_tile_mem_rel entries t written mH mS ->
    eval_runtime_memref_store iw cfg ctx mH b args val = Returned mH' ->
    eval_runtime_memref_store iw cfg ctx mS b args val = Returned mS' ->
    scratchpad_tile_mem_rel entries t written mH' mS'.
Proof.
  intros iw cfg ctx entries t written mH mS b d args val mH' mS' Hlay Hnot [Hout Hall] HstH HstS.
  split.
  - intros id Hid.
    destruct (Nat.eq_dec id (view_allocation d)) as [->|Hne].
    + destruct (runtime_store_agree _ _ _ _ _ _ _ _ _ _ Hlay (Hout _ Hnot) HstH) as [mS'' [HstS'' Hag]].
      rewrite HstS in HstS''; injection HstS'' as <-; exact Hag.
    + eapply allocation_agree_trans; [apply allocation_agree_eq; eapply runtime_store_other; [exact Hlay | exact HstH | exact Hne]|].
      eapply allocation_agree_trans; [apply Hout; exact Hid|].
      apply allocation_agree_eq; symmetry; eapply runtime_store_other; [exact Hlay | exact HstS | exact Hne].
  - rewrite Forall_forall in Hall |- *; intros e Hin.
    destruct (Hall e Hin) as [aT [aS [EaT [EaS [He Hcells]]]]].
    assert (HneT : view_allocation (tse_desc_T e) <> view_allocation d).
    { intro E; apply Hnot; rewrite <- E; unfold demoted_allocs; apply in_flat_map; exists e; split; [exact Hin | left; reflexivity]. }
    assert (HneS : view_allocation (tse_desc_S e) <> view_allocation d).
    { intro E; apply Hnot; rewrite <- E; unfold demoted_allocs; apply in_flat_map; exists e; split; [exact Hin | right; left; reflexivity]. }
    exists aT, aS; repeat split; try assumption.
    + rewrite (runtime_store_other _ _ _ _ _ _ _ _ _ _ Hlay HstH HneT); exact EaT.
    + rewrite (runtime_store_other _ _ _ _ _ _ _ _ _ _ Hlay HstS HneS); exact EaS.
Qed.

(** Multi-intermediate scratchpad demotion loop theorem:
    handles 0, 1 (single-stage producer-consumer), 2 (3-stage SwiGLU/LoRA sibling),
    or any number of demoted intermediates! *)
Theorem tile_scratchpad_demotion_multi_sound :
  forall iw cfg context entries loH hiH stH ivH bodyH loS hiS stS ivS bodyS
         envH envS fuelH fuelS mH0 mS0 finalH finalS lo_v hi_v st_v,
    check_execution_context iw context = Returned tt ->
    lookup_scalar envH loH = Returned lo_v ->
    lookup_scalar envH hiH = Returned hi_v ->
    lookup_scalar envH stH = Returned st_v ->
    lookup_scalar envS loS = Returned lo_v ->
    lookup_scalar envS hiS = Returned hi_v ->
    lookup_scalar envS stS = Returned st_v ->
    (forall id, ~ In id (demoted_allocs entries) -> allocation_agree mH0 mS0 id) ->
    Forall (fun e =>
      exists aT aS,
        mH0 (view_allocation (tse_desc_T e)) = Some aT /\
        mS0 (view_allocation (tse_desc_S e)) = Some aS /\
        view_element (tse_desc_S e) = view_element (tse_desc_T e)) entries ->
    (* Per-iteration lockstep scratchpad demotion simulation *)
    (forall t cH cS cH' cS',
       loop_value iw lo_v <= t < loop_value iw hi_v ->
       scratchpad_tile_mem_rel entries t (fun _ _ => False) cH cS ->
       flat_loop_body iw (eval_region_in_context fuelH iw cfg context) envH ivH bodyH t [] cH = Returned ([], cH') ->
       flat_loop_body iw (eval_region_in_context fuelS iw cfg context) envS ivS bodyS t [] cS = Returned ([], cS') ->
       exists w', scratchpad_tile_mem_rel entries t w' cH' cS') ->
    eval_instruction_in_context iw cfg context fuelH (eval_region_in_context fuelH iw cfg context)
      (ForInstruction loH hiH stH ivH [] [] [] [] bodyH) envH mH0 = Returned (envH, finalH) ->
    eval_instruction_in_context iw cfg context fuelS (eval_region_in_context fuelS iw cfg context)
      (ForInstruction loS hiS stS ivS [] [] [] [] bodyS) envS mS0 = Returned (envS, finalS) ->
    forall id, ~ In id (demoted_allocs entries) -> allocation_agree finalH finalS id.
Proof.
  intros iw cfg context entries loH hiH stH ivH bodyH loS hiS stS ivS bodyS
    envH envS fuelH fuelS mH0 mS0 finalH finalS lo_v hi_v st_v
    Hctx HloH HhiH HstH HloS HhiS HstS Hinit_out Hinit_pres Hiter HrunH HrunS.
  unfold eval_instruction_in_context in HrunH, HrunS; rewrite Hctx in HrunH, HrunS; cbn [bind_execution] in HrunH, HrunS.
  rewrite HloH, HhiH, HstH in HrunH; rewrite HloS, HhiS, HstS in HrunS;
    cbn [lookup_bindings length Nat.eqb andb bind_execution] in HrunH, HrunS.
  unfold bind_instruction_results in HrunH, HrunS.
  match type of HrunH with context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
    change g with (flat_loop_body iw (eval_region_in_context fuelH iw cfg context) envH ivH bodyH) in HrunH end.
  match type of HrunS with context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
    change g with (flat_loop_body iw (eval_region_in_context fuelS iw cfg context) envS ivS bodyS) in HrunS end.
  destruct (eval_runtime_for fuelH iw [] (flat_loop_body iw (eval_region_in_context fuelH iw cfg context) envH ivH bodyH)
              lo_v hi_v st_v [] mH0) as [[[|? ?] fH]|r| |r|r] eqn:EforH; cbn [bind_runtime_values bind_execution] in HrunH; try discriminate.
  injection HrunH as ->.
  destruct (eval_runtime_for fuelS iw [] (flat_loop_body iw (eval_region_in_context fuelS iw cfg context) envS ivS bodyS)
              lo_v hi_v st_v [] mS0) as [[[|? ?] fS]|r| |r|r] eqn:EforS; cbn [bind_runtime_values bind_execution] in HrunS; try discriminate.
  injection HrunS as ->.
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ EforH) as [Hpos [_ HloopH]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ EforS) as [_ [_ HloopS]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ HloopH) as [_ [count [sH [FsH [LsH LH]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ HloopS) as [_ [countS [sS [FsS [LsS LS]]]]].
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ LH LS) as <-.
  assert (Hinv : forall k, (k <= count)%nat ->
    (forall id, ~ In id (demoted_allocs entries) -> allocation_agree (sH k) (sS k) id) /\
    Forall (fun e =>
      exists aT aS,
        sH k (view_allocation (tse_desc_T e)) = Some aT /\
        sS k (view_allocation (tse_desc_S e)) = Some aS /\
        view_element (tse_desc_S e) = view_element (tse_desc_T e)) entries).
  { induction k as [|k IH]; intro Hk.
    - rewrite FsH, FsS; auto.
    - destruct (IH ltac:(lia)) as [Houtk Hpresk].
      destruct (loop_run_steps _ _ _ _ _ _ _ LH k ltac:(lia)) as [Hlt HstHk].
      destruct (loop_run_steps _ _ _ _ _ _ _ LS k ltac:(lia)) as [_ HstSk].
      set (tk := loop_value iw lo_v + Z.of_nat k * loop_value iw st_v) in *.
      assert (Htk : loop_value iw lo_v <= tk < loop_value iw hi_v) by (unfold tk; nia).
      destruct (Hiter tk (sH k) (sS k) (sH (S k)) (sS (S k)) Htk
                  (scratchpad_tile_mem_rel_init entries tk (sH k) (sS k) Houtk Hpresk)
                  HstHk HstSk) as [w' [Hout' Hhall']].
      split; [exact Hout'|].
      eapply Forall_impl; [|exact Hhall']; intros e [aT [aS [HT [HS [He _]]]]]; exists aT, aS; auto. }
  destruct (Hinv count (le_n count)) as [Hfinal _]; rewrite LsH, LsS in Hfinal; exact Hfinal.
Qed.

(** ** Single-Intermediate [StaticAttributions] Tile Scratchpad Demotion Theorem *)
Theorem tile_scratchpad_demotion_sound :
  forall iw cfg context
         (attr : static_attribution) (res : scratch_reservation)
         (caller_entries : list allocation_entry) (inputH inputS : normalized_invocation_input)
         (viewsH : list nat) (dT : memref_descriptor) (shift : Z -> Z)
         loH hiH stH ivH bodyH loS hiS stS ivS bodyS
         envH envS fuelH fuelS finalH finalS lo_v hi_v st_v,
    check_execution_context iw context = Returned tt ->
    check_attribution iw cfg attr res = true ->
    check_scratch_extension cfg caller_entries [res] = true ->
    input_caller inputH = caller_entries ->
    input_caller inputS = caller_entries ->
    view_element (attribution_descriptor attr res) = view_element dT ->
    (exists aT, listed_memory caller_entries (view_allocation dT) = Some aT) ->
    lookup_scalar envH loH = Returned lo_v ->
    lookup_scalar envH hiH = Returned hi_v ->
    lookup_scalar envH stH = Returned st_v ->
    lookup_scalar envS loS = Returned lo_v ->
    lookup_scalar envS hiS = Returned hi_v ->
    lookup_scalar envS stS = Returned st_v ->
    let dS := attribution_descriptor attr res in
    let entry := {| tse_views_H := viewsH; tse_view_S := attribution_identity attr;
                    tse_desc_T := dT; tse_desc_S := dS; tse_shift := shift |} in
    let mH0 := listed_memory caller_entries in
    let mS0 := listed_memory (extended_entries caller_entries [res]) in
    (forall t cH cS cH' cS',
       loop_value iw lo_v <= t < loop_value iw hi_v ->
       scratchpad_tile_mem_rel [entry] t (fun _ _ => False) cH cS ->
       flat_loop_body iw (eval_region_in_context fuelH iw cfg context) envH ivH bodyH t [] cH = Returned ([], cH') ->
       flat_loop_body iw (eval_region_in_context fuelS iw cfg context) envS ivS bodyS t [] cS = Returned ([], cS') ->
       exists w', scratchpad_tile_mem_rel [entry] t w' cH' cS') ->
    eval_instruction_in_context iw cfg context fuelH (eval_region_in_context fuelH iw cfg context)
      (ForInstruction loH hiH stH ivH [] [] [] [] bodyH) envH mH0 = Returned (envH, finalH) ->
    eval_instruction_in_context iw cfg context fuelS (eval_region_in_context fuelS iw cfg context)
      (ForInstruction loS hiS stS ivS [] [] [] [] bodyS) envS mS0 = Returned (envS, finalS) ->
    (forall id, id <> view_allocation dT -> id <> scratch_identity res -> allocation_agree finalH finalS id) /\
    byte_memory_equiv_outside (view_allocation dT)
      (caller_result inputH finalH)
      (caller_result inputS finalS).
Proof.
  intros iw cfg context attr res caller_entries inputH inputS viewsH dT shift
    loH hiH stH ivH bodyH loS hiS stS ivS bodyS envH envS fuelH fuelS finalH finalS lo_v hi_v st_v
    Hctx Hattr Hext HinH HinS Helem [aT HaT] HloH HhiH HstH HloS HhiS HstS dS entry mH0 mS0 Hiter HrunH HrunS.
  pose proof (checked_scratch_fresh cfg caller_entries [res] res Hext (or_introl eq_refl)) as Hfresh.
  pose proof (checked_scratch_lookup cfg caller_entries [res] res Hext (or_introl eq_refl)) as Hslook.
  assert (Hout0 : forall id, ~ In id (demoted_allocs [entry]) -> allocation_agree mH0 mS0 id).
  { intros id Hnot.
    assert (HneS : id <> scratch_identity res).
    { intro E; apply Hnot; cbn [demoted_allocs flat_map entry tse_desc_S]; unfold dS;
        rewrite attribution_keeps_reservation_identity; right; left; symmetry; exact E. }
    unfold allocation_agree, mH0, mS0, extended_entries, listed_memory; cbn [map].
    destruct (lookup_allocation caller_entries id) as [a|] eqn:Ecall.
    - destruct (lookup_allocation_entry _ _ _ Ecall) as [en [Hen [Eid Ea]]].
      pose proof (checked_caller_lookup_preserved cfg caller_entries [res] en Hext Hen) as Hpres.
      unfold extended_entries, listed_memory in Hpres; cbn [map] in Hpres.
      rewrite Eid in Hpres; rewrite Hpres, Ea; apply allocation_equiv_refl.
    - destruct (lookup_allocation (caller_entries ++ [scratch_entry res]) id) as [a|] eqn:Eext; [|exact I].
      destruct (lookup_allocation_entry _ _ _ Eext) as [en [Hen [Eid _]]].
      apply in_app_or in Hen as [Hinc | [<- | []]].
      + pose proof (check_finite_memory_sound _ _ Hext) as [Hdup _].
        unfold extended_entries in Hdup; rewrite map_app in Hdup.
        assert (Hdup_call : NoDup (map entry_identity caller_entries)).
        { clear - Hdup; induction (map entry_identity caller_entries) as [|x xs IH]; cbn in *; [constructor|].
          inversion Hdup as [|? ? Hn Ht]; subst; constructor; [intro Hin; apply Hn, in_or_app; left; exact Hin | apply IH; exact Ht]. }
        pose proof (lookup_allocation_member _ _ Hdup_call Hinc) as Hm.
        rewrite Eid in Hm; rewrite Hm in Ecall; discriminate.
      + cbn [entry_identity scratch_entry] in Eid; congruence. }
  assert (Hpres0 : Forall (fun e =>
    exists aT0 aS0,
      mH0 (view_allocation (tse_desc_T e)) = Some aT0 /\
      mS0 (view_allocation (tse_desc_S e)) = Some aS0 /\
      view_element (tse_desc_S e) = view_element (tse_desc_T e)) [entry]).
  { constructor; [|constructor].
    exists aT, (scratch_allocation res); repeat split; [exact HaT | | exact Helem].
    cbn [entry tse_desc_S]; unfold dS; rewrite attribution_keeps_reservation_identity; exact Hslook. }
  pose proof (tile_scratchpad_demotion_multi_sound iw cfg context [entry]
                loH hiH stH ivH bodyH loS hiS stS ivS bodyS envH envS fuelH fuelS
                mH0 mS0 finalH finalS lo_v hi_v st_v
                Hctx HloH HhiH HstH HloS HhiS HstS Hout0 Hpres0 Hiter HrunH HrunS) as Hmain.
  assert (Hout_final : forall id, id <> view_allocation dT -> id <> scratch_identity res -> allocation_agree finalH finalS id).
  { intros id HneT HneS; apply Hmain; cbn [demoted_allocs flat_map entry tse_desc_T tse_desc_S]; unfold dS;
      rewrite attribution_keeps_reservation_identity; intros [E | [E | []]]; congruence. }
  split; [exact Hout_final|].
  intros id HneT; unfold allocation_agree, caller_result; rewrite HinH, HinS.
  destruct (existsb (fun en => Nat.eqb id (entry_identity en)) caller_entries) eqn:Eex; [|exact I].
  apply existsb_exists in Eex as [en [Hen Eid]]; apply Nat.eqb_eq in Eid.
  assert (HneS : id <> scratch_identity res).
  { intro E; apply Hfresh; rewrite <- E, Eid; apply in_map; exact Hen. }
  apply Hout_final; assumption.
Qed.

(** ** 6. Constructive Decidable Scratchpad Body & Write-Before-Read Checker *)

Lemma resolve_shifted_flat : forall iw dT dS S t zT zS offT offS,
  view_offset dT = 0 ->
  view_strides dT = [1] ->
  view_offset dS = 0 ->
  view_strides dS = [1] ->
  view_element dS = view_element dT ->
  zT = zS + S * t ->
  resolve_memref_access iw dT [Bits Index zT] = Returned offT ->
  resolve_memref_access iw dS [Bits Index zS] = Returned offS ->
  offT = offS + Z.of_nat (storage_bytes (view_element dT)) * (S * t).
Proof.
  intros iw dT dS st t zT zS offT offS HoT HsT HoS HsS He Hz HrT HrS.
  pose proof (successful_direct_iteration_offset iw dT zT offT HoT HsT HrT) as ET.
  pose proof (successful_direct_iteration_offset iw dS zS offS HoS HsS HrS) as ES.
  rewrite He in ES; subst; ring.
Qed.

Lemma resolve_shifted_multidim : forall iw dT dS st tail_strs t rowT rowS tail_args offT offS,
  view_offset dT = view_offset dS ->
  view_strides dT = st :: tail_strs ->
  view_strides dS = st :: tail_strs ->
  view_element dS = view_element dT ->
  rowT = rowS + t ->
  resolve_memref_access iw dT (Bits Index rowT :: tail_args) = Returned offT ->
  resolve_memref_access iw dS (Bits Index rowS :: tail_args) = Returned offS ->
  offT = offS + Z.of_nat (storage_bytes (view_element dT)) * (st * t).
Proof.
  intros iw dT dS st tail_strs t rowT rowS tail_args offT offS Ho HsT HsS He Hrow HrT HrS.
  unfold resolve_memref_access in HrT, HrS; cbn [decode_indices] in HrT, HrS.
  destruct (value_wfb iw (Bits Index rowT)); [|discriminate].
  destruct (value_wfb iw (Bits Index rowS)); [|discriminate].
  destruct (decode_indices iw tail_args) as [tail_is|]; [|discriminate].
  destruct (indices_check (view_extents dT) (rowT :: tail_is)); [|discriminate].
  destruct (indices_check (view_extents dS) (rowS :: tail_is)); [|discriminate].
  destruct (nonnegative_indexb iw (view_offset dT + dot_indices (rowT :: tail_is) (view_strides dT))); [|discriminate].
  destruct (nonnegative_indexb iw (view_offset dS + dot_indices (rowS :: tail_is) (view_strides dS))); [|discriminate].
  injection HrT as <-; injection HrS as <-.
  unfold memref_byte_offset; rewrite HsT, HsS, Ho, He, Hrow; cbn [dot_indices]; ring.
Qed.

(** Shared boolean deciders for lockstep instruction checks. *)
Definition scalar_operation_eqb (a b : scalar_operation) : bool :=
  if scalar_operation_kdec a b then true else false.

Lemma scalar_operation_eqb_sound : forall a b, scalar_operation_eqb a b = true -> a = b.
Proof. intros a b H; unfold scalar_operation_eqb in H; destruct (scalar_operation_kdec a b); [assumption | discriminate]. Qed.

Definition floating_operation_eq_dec : forall a b : floating_operation, {a = b} + {a <> b}.
Proof. kdec. Defined.

Definition floating_operation_eqb (a b : floating_operation) : bool :=
  if floating_operation_eq_dec a b then true else false.

Lemma floating_operation_eqb_sound : forall a b, floating_operation_eqb a b = true -> a = b.
Proof. intros a b H; unfold floating_operation_eqb in H; destruct (floating_operation_eq_dec a b); [assumption | discriminate]. Qed.

Definition gpu_identity_operation_eq_dec : forall a b : gpu_identity_operation, {a = b} + {a <> b}.
Proof. kdec. Defined.

Definition gpu_identity_operation_eqb (a b : gpu_identity_operation) : bool :=
  if gpu_identity_operation_eq_dec a b then true else false.

Lemma gpu_identity_operation_eqb_sound : forall a b, gpu_identity_operation_eqb a b = true -> a = b.
Proof. intros a b H; unfold gpu_identity_operation_eqb in H; destruct (gpu_identity_operation_eq_dec a b); [assumption | discriminate]. Qed.

Definition runtime_type_list_eqb (a b : list runtime_type) : bool :=
  if list_eq_dec runtime_type_eq_dec a b then true else false.

Lemma runtime_type_list_eqb_sound : forall a b, runtime_type_list_eqb a b = true -> a = b.
Proof. intros a b H; unfold runtime_type_list_eqb in H; destruct (list_eq_dec runtime_type_eq_dec a b); [assumption | discriminate]. Qed.

Definition list_Z_eqb (a b : list Z) : bool :=
  if list_eq_dec Z.eq_dec a b then true else false.

Lemma list_Z_eqb_sound : forall a b, list_Z_eqb a b = true -> a = b.
Proof. intros a b H; unfold list_Z_eqb in H; destruct (list_eq_dec Z.eq_dec a b); [assumption | discriminate]. Qed.

(** Affine index expressions in terms of the outer tile induction variable [t]
    and canonically numbered inner loop induction variables [0 .. lvl-1]. *)
Record aff_expr := {
  aff_const : Z;
  aff_t_coeff : Z;
  aff_terms : list (nat * Z);
}.

Definition aff_const_expr (c : Z) : aff_expr :=
  {| aff_const := c; aff_t_coeff := 0; aff_terms := [] |}.

Definition aff_t_expr (ct : Z) : aff_expr :=
  {| aff_const := 0; aff_t_coeff := ct; aff_terms := [] |}.

Definition aff_var_expr (k : nat) : aff_expr :=
  {| aff_const := 0; aff_t_coeff := 0; aff_terms := [(k, 1)] |}.

Fixpoint aff_merge_terms (f : Z -> Z -> Z) (a b : list (nat * Z)) : list (nat * Z) :=
  match a with
  | [] => flat_map (fun '(k, v) => let r := f 0 v in if r =? 0 then [] else [(k, r)]) b
  | (ka, va) :: ra =>
      (fix go (b0 : list (nat * Z)) : list (nat * Z) :=
         match b0 with
         | [] => flat_map (fun '(k, v) => let r := f v 0 in if r =? 0 then [] else [(k, r)]) ((ka, va) :: ra)
         | (kb, vb) :: rb =>
             if Nat.ltb ka kb then
               let r := f va 0 in
               if r =? 0 then aff_merge_terms f ra ((kb, vb) :: rb)
               else (ka, r) :: aff_merge_terms f ra ((kb, vb) :: rb)
             else if Nat.ltb kb ka then
               let r := f 0 vb in
               if r =? 0 then go rb
               else (kb, r) :: go rb
             else
               let r := f va vb in
               if r =? 0 then aff_merge_terms f ra rb
               else (ka, r) :: aff_merge_terms f ra rb
         end) b
  end.

Definition aff_add (a b : aff_expr) : aff_expr :=
  {| aff_const := aff_const a + aff_const b;
     aff_t_coeff := aff_t_coeff a + aff_t_coeff b;
     aff_terms := aff_merge_terms Z.add (aff_terms a) (aff_terms b) |}.

Definition aff_sub (a b : aff_expr) : aff_expr :=
  {| aff_const := aff_const a - aff_const b;
     aff_t_coeff := aff_t_coeff a - aff_t_coeff b;
     aff_terms := aff_merge_terms Z.sub (aff_terms a) (aff_terms b) |}.

Definition aff_scale (s : Z) (a : aff_expr) : aff_expr :=
  if s =? 0 then aff_const_expr 0
  else {| aff_const := s * aff_const a;
          aff_t_coeff := s * aff_t_coeff a;
          aff_terms := flat_map (fun '(k, c) => let r := s * c in if r =? 0 then [] else [(k, r)]) (aff_terms a) |}.

Definition aff_is_zero (e : aff_expr) : bool :=
  (aff_const e =? 0) && (aff_t_coeff e =? 0) &&
  match aff_terms e with [] => true | _ => false end.

Definition aff_eqb (a b : aff_expr) : bool :=
  aff_is_zero (aff_sub a b).

Definition aff_const_value (e : aff_expr) : option Z :=
  if (aff_t_coeff e =? 0) && match aff_terms e with [] => true | _ => false end
  then Some (aff_const e)
  else None.

Fixpoint eval_terms (ivar : nat -> Z) (ts : list (nat * Z)) : Z :=
  match ts with
  | [] => 0
  | (k, c) :: rest => c * ivar k + eval_terms ivar rest
  end.

Definition aff_eval (t : Z) (ivar : nat -> Z) (e : aff_expr) : Z :=
  aff_const e + aff_t_coeff e * t + eval_terms ivar (aff_terms e).

Lemma eval_terms_app : forall ivar a b,
  eval_terms ivar (a ++ b) = eval_terms ivar a + eval_terms ivar b.
Proof.
  intros ivar a b; induction a as [|[k v] r IH]; cbn; [ring | rewrite IH; ring].
Qed.

Lemma eval_terms_flat_map_left : forall (f : Z -> Z -> Z) ivar ts,
  (forall x y z, f x y * z = f (x * z) (y * z)) ->
  (forall x1 x2 y1 y2, f (x1 + x2) (y1 + y2) = f x1 y1 + f x2 y2) ->
  f 0 0 = 0 ->
  eval_terms ivar (flat_map (fun '(k, v) => let r := f v 0 in if r =? 0 then [] else [(k, r)]) ts) =
  f (eval_terms ivar ts) 0.
Proof.
  intros f ivar ts Hmul Hadd Hz; induction ts as [|[k v] rest IH]; [cbn; symmetry; exact Hz|].
  set (g := fun '(k0, v0) => let r := f v0 0 in if r =? 0 then [] else [(k0, r)]) in *.
  change (flat_map g ((k, v) :: rest)) with (g (k, v) ++ flat_map g rest).
  rewrite eval_terms_app, IH; cbn [eval_terms]; unfold g.
  assert (Hs : f (v * ivar k + eval_terms ivar rest) 0 = f v 0 * ivar k + f (eval_terms ivar rest) 0).
  { rewrite Hmul, Z.mul_0_l, <- (Z.add_0_l 0) at 1; rewrite Hadd; ring. }
  rewrite Hs; destruct (f v 0 =? 0) eqn:Er; cbn [eval_terms]; [apply Z.eqb_eq in Er; rewrite Er |]; ring.
Qed.

Lemma eval_terms_flat_map_right : forall (f : Z -> Z -> Z) ivar ts,
  (forall x y z, f x y * z = f (x * z) (y * z)) ->
  (forall x1 x2 y1 y2, f (x1 + x2) (y1 + y2) = f x1 y1 + f x2 y2) ->
  f 0 0 = 0 ->
  eval_terms ivar (flat_map (fun '(k, v) => let r := f 0 v in if r =? 0 then [] else [(k, r)]) ts) =
  f 0 (eval_terms ivar ts).
Proof.
  intros f ivar ts Hmul Hadd Hz; induction ts as [|[k v] rest IH]; [cbn; symmetry; exact Hz|].
  set (g := fun '(k0, v0) => let r := f 0 v0 in if r =? 0 then [] else [(k0, r)]) in *.
  change (flat_map g ((k, v) :: rest)) with (g (k, v) ++ flat_map g rest).
  rewrite eval_terms_app, IH; cbn [eval_terms]; unfold g.
  assert (Hs : f 0 (v * ivar k + eval_terms ivar rest) = f 0 v * ivar k + f 0 (eval_terms ivar rest)).
  { rewrite Hmul, Z.mul_0_l, <- (Z.add_0_l 0) at 1; rewrite Hadd; ring. }
  rewrite Hs; destruct (f 0 v =? 0) eqn:Er; cbn [eval_terms]; [apply Z.eqb_eq in Er; rewrite Er |]; ring.
Qed.

Lemma aff_merge_terms_cons : forall f ka va ra kb vb rb,
  aff_merge_terms f ((ka, va) :: ra) ((kb, vb) :: rb) =
  if Nat.ltb ka kb then
    if f va 0 =? 0 then aff_merge_terms f ra ((kb, vb) :: rb) else (ka, f va 0) :: aff_merge_terms f ra ((kb, vb) :: rb)
  else if Nat.ltb kb ka then
    if f 0 vb =? 0 then aff_merge_terms f ((ka, va) :: ra) rb else (kb, f 0 vb) :: aff_merge_terms f ((ka, va) :: ra) rb
  else
    if f va vb =? 0 then aff_merge_terms f ra rb else (ka, f va vb) :: aff_merge_terms f ra rb.
Proof. reflexivity. Qed.

Lemma eval_terms_merge : forall (f : Z -> Z -> Z) a b ivar,
  (forall x y z, f x y * z = f (x * z) (y * z)) ->
  (forall x1 x2 y1 y2, f (x1 + x2) (y1 + y2) = f x1 y1 + f x2 y2) ->
  f 0 0 = 0 ->
  eval_terms ivar (aff_merge_terms f a b) = f (eval_terms ivar a) (eval_terms ivar b).
Proof.
  intros f a; induction a as [|[ka va] ra IHa]; intros b ivar Hmul Hadd Hz.
  - cbn [aff_merge_terms eval_terms]; apply eval_terms_flat_map_right; assumption.
  - induction b as [|[kb vb] rb IHb].
    + cbn [aff_merge_terms eval_terms]; apply eval_terms_flat_map_left; assumption.
    + rewrite aff_merge_terms_cons; destruct (Nat.ltb ka kb) eqn:Hlt1.
      * assert (Hs : f (eval_terms ivar ((ka, va) :: ra)) (eval_terms ivar ((kb, vb) :: rb)) =
                     f va 0 * ivar ka + f (eval_terms ivar ra) (eval_terms ivar ((kb, vb) :: rb))).
        { cbn [eval_terms]; rewrite Hmul, Z.mul_0_l, <- (Z.add_0_l (vb * ivar kb + eval_terms ivar rb)) at 1; rewrite Hadd; ring. }
        rewrite Hs; destruct (f va 0 =? 0) eqn:Er;
          [apply Z.eqb_eq in Er; rewrite IHa by assumption; rewrite Er; ring
          |cbn [eval_terms]; rewrite IHa by assumption; cbn [eval_terms]; ring].
      * destruct (Nat.ltb kb ka) eqn:Hlt2.
        -- assert (Hs : f (eval_terms ivar ((ka, va) :: ra)) (eval_terms ivar ((kb, vb) :: rb)) =
                        f 0 vb * ivar kb + f (eval_terms ivar ((ka, va) :: ra)) (eval_terms ivar rb)).
           { cbn [eval_terms]; rewrite Hmul, Z.mul_0_l, <- (Z.add_0_l (va * ivar ka + eval_terms ivar ra)) at 1; rewrite Hadd; ring. }
           rewrite Hs; destruct (f 0 vb =? 0) eqn:Er;
             [apply Z.eqb_eq in Er; rewrite IHb; rewrite Er; ring
             |cbn [eval_terms]; rewrite IHb; cbn [eval_terms]; ring].
        -- assert (Heq : ka = kb) by (apply Nat.ltb_ge in Hlt1; apply Nat.ltb_ge in Hlt2; lia); subst kb.
           assert (Hs : f (eval_terms ivar ((ka, va) :: ra)) (eval_terms ivar ((ka, vb) :: rb)) =
                        f va vb * ivar ka + f (eval_terms ivar ra) (eval_terms ivar rb)).
           { cbn [eval_terms]; rewrite Hadd, <- Hmul; ring. }
           rewrite Hs; destruct (f va vb =? 0) eqn:Er;
             [apply Z.eqb_eq in Er; rewrite IHa by assumption; rewrite Er; ring
             |cbn [eval_terms]; rewrite IHa by assumption; ring].
Qed.

Lemma aff_eval_add : forall t ivar a b,
  aff_eval t ivar (aff_add a b) = aff_eval t ivar a + aff_eval t ivar b.
Proof.
  intros t ivar a b; unfold aff_eval, aff_add; cbn.
  rewrite eval_terms_merge by (intros; ring); ring.
Qed.

Lemma aff_eval_sub : forall t ivar a b,
  aff_eval t ivar (aff_sub a b) = aff_eval t ivar a - aff_eval t ivar b.
Proof.
  intros t ivar a b; unfold aff_eval, aff_sub; cbn.
  rewrite eval_terms_merge by (intros; ring); ring.
Qed.

Lemma eval_terms_scale : forall s ivar ts,
  eval_terms ivar (flat_map (fun '(k, c) => let r := s * c in if r =? 0 then [] else [(k, r)]) ts) =
  s * eval_terms ivar ts.
Proof.
  intros s ivar ts; induction ts as [|[k c] rest IH]; [cbn; ring|].
  set (g := fun '(k0, c0) => let r := s * c0 in if r =? 0 then [] else [(k0, r)]) in *.
  change (flat_map g ((k, c) :: rest)) with (g (k, c) ++ flat_map g rest).
  rewrite eval_terms_app, IH; cbn [eval_terms]; unfold g.
  replace (s * (c * ivar k + eval_terms ivar rest)) with ((s * c) * ivar k + s * eval_terms ivar rest) by ring.
  destruct (s * c =? 0) eqn:Er; cbn [eval_terms]; [apply Z.eqb_eq in Er; rewrite Er |]; ring.
Qed.

Lemma aff_eval_scale : forall t ivar s a,
  aff_eval t ivar (aff_scale s a) = s * aff_eval t ivar a.
Proof.
  intros t ivar s a; unfold aff_scale; destruct (s =? 0) eqn:Es.
  - apply Z.eqb_eq in Es; subst; unfold aff_eval, aff_const_expr; cbn; ring.
  - unfold aff_eval; cbn; rewrite eval_terms_scale; ring.
Qed.

Lemma aff_eval_const : forall t ivar c, aff_eval t ivar (aff_const_expr c) = c.
Proof. intros; unfold aff_eval, aff_const_expr; cbn; ring. Qed.

Lemma aff_eval_t : forall t ivar c, aff_eval t ivar (aff_t_expr c) = c * t.
Proof. intros; unfold aff_eval, aff_t_expr; cbn; ring. Qed.

Lemma aff_eqb_sound : forall a b, aff_eqb a b = true ->
  forall t ivar, aff_eval t ivar a = aff_eval t ivar b.
Proof.
  intros a b H t ivar; unfold aff_eqb, aff_is_zero in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[Hc Ht] Hts].
  apply Z.eqb_eq in Hc, Ht.
  pose proof (aff_eval_sub t ivar a b) as Hsub; unfold aff_eval in Hsub.
  destruct (aff_terms (aff_sub a b)); [|discriminate].
  rewrite Hc, Ht in Hsub; cbn [eval_terms] in Hsub; unfold aff_eval; lia.
Qed.

Lemma aff_const_value_sound : forall e c, aff_const_value e = Some c ->
  forall t ivar, aff_eval t ivar e = c.
Proof.
  intros e c H t ivar; unfold aff_const_value in H.
  destruct ((aff_t_coeff e =? 0) && match aff_terms e with [] => true | _ => false end) eqn:Ec; [|discriminate].
  injection H as <-; apply Bool.andb_true_iff in Ec as [Ht Hts]; apply Z.eqb_eq in Ht.
  unfold aff_eval; rewrite Ht; destruct (aff_terms e); [cbn; ring | discriminate].
Qed.

(** Variable-depth freshness invariant for inner loops. *)
Definition terms_lt (lvl : nat) (ts : list (nat * Z)) : Prop :=
  forall k c, In (k, c) ts -> (k < lvl)%nat.

Definition aff_lt (lvl : nat) (e : aff_expr) : Prop :=
  terms_lt lvl (aff_terms e).

Lemma terms_lt_weaken : forall l1 l2 ts, (l1 <= l2)%nat -> terms_lt l1 ts -> terms_lt l2 ts.
Proof. intros l1 l2 ts Hle H k c Hin; specialize (H k c Hin); lia. Qed.

Lemma aff_lt_weaken : forall l1 l2 e, (l1 <= l2)%nat -> aff_lt l1 e -> aff_lt l2 e.
Proof. intros l1 l2 e Hle H; eapply terms_lt_weaken; eassumption. Qed.

Lemma terms_lt_merge : forall lvl f a b,
  terms_lt lvl a -> terms_lt lvl b -> terms_lt lvl (aff_merge_terms f a b).
Proof.
  intros lvl f a; induction a as [|[ka va] ra IHa]; intros b Ha Hb.
  - intros k c Hin; cbn [aff_merge_terms] in Hin; apply in_flat_map in Hin as [[k0 v0] [Hin0 Hk]].
    destruct (f 0 v0 =? 0); cbn in Hk; [contradiction | destruct Hk as [Hk|[]]; injection Hk as <- <-; eapply Hb; exact Hin0].
  - revert Hb; induction b as [|[kb vb] rb IHb]; intro Hb.
    + intros k c Hin; cbn [aff_merge_terms] in Hin; apply in_flat_map in Hin as [[k0 v0] [Hin0 Hk]].
      destruct (f v0 0 =? 0); cbn in Hk; [contradiction | destruct Hk as [Hk|[]]; injection Hk as <- <-; eapply Ha; exact Hin0].
    + assert (Hra : terms_lt lvl ra) by (intros k c Hin; eapply Ha; right; exact Hin).
      assert (Hrb : terms_lt lvl rb) by (intros k c Hin; eapply Hb; right; exact Hin).
      assert (Hka : (ka < lvl)%nat) by (eapply Ha; left; reflexivity).
      assert (Hkb : (kb < lvl)%nat) by (eapply Hb; left; reflexivity).
      intros k c Hin; rewrite aff_merge_terms_cons in Hin.
      destruct (Nat.ltb ka kb).
      * destruct (f va 0 =? 0); [eapply (IHa _ Hra Hb); exact Hin | destruct Hin as [Heq|Hin]; [injection Heq as <- _; exact Hka | eapply (IHa _ Hra Hb); exact Hin]].
      * destruct (Nat.ltb kb ka).
        -- destruct (f 0 vb =? 0); [eapply (IHb Hrb); exact Hin | destruct Hin as [Heq|Hin]; [injection Heq as <- _; exact Hkb | eapply (IHb Hrb); exact Hin]].
        -- destruct (f va vb =? 0); [eapply (IHa _ Hra Hrb); exact Hin | destruct Hin as [Heq|Hin]; [injection Heq as <- _; exact Hka | eapply (IHa _ Hra Hrb); exact Hin]].
Qed.

Lemma aff_lt_add : forall lvl a b, aff_lt lvl a -> aff_lt lvl b -> aff_lt lvl (aff_add a b).
Proof. intros lvl a b Ha Hb; apply terms_lt_merge; assumption. Qed.

Lemma aff_lt_sub : forall lvl a b, aff_lt lvl a -> aff_lt lvl b -> aff_lt lvl (aff_sub a b).
Proof. intros lvl a b Ha Hb; apply terms_lt_merge; assumption. Qed.

Lemma aff_lt_scale : forall lvl s a, aff_lt lvl a -> aff_lt lvl (aff_scale s a).
Proof.
  intros lvl s a Ha; unfold aff_lt, aff_scale; destruct (s =? 0); [intros k c []|].
  cbn [aff_terms]; intros k c Hin; apply in_flat_map in Hin as [[k0 c0] [Hin0 Hk]].
  destruct (s * c0 =? 0); cbn in Hk; [contradiction | destruct Hk as [Hk|[]]; injection Hk as <- _; eapply Ha; exact Hin0].
Qed.

Lemma eval_terms_ext_lt : forall lvl ts ivar1 ivar2,
  terms_lt lvl ts ->
  (forall k, (k < lvl)%nat -> ivar1 k = ivar2 k) ->
  eval_terms ivar1 ts = eval_terms ivar2 ts.
Proof.
  intros lvl ts ivar1 ivar2 Hlt Hext; induction ts as [|[k c] rest IH]; cbn; [reflexivity|].
  rewrite Hext by (eapply Hlt; left; reflexivity).
  rewrite IH by (intros k0 c0 Hin; eapply Hlt; right; exact Hin); reflexivity.
Qed.

Lemma aff_eval_ext_lt : forall lvl e t ivar1 ivar2,
  aff_lt lvl e ->
  (forall k, (k < lvl)%nat -> ivar1 k = ivar2 k) ->
  aff_eval t ivar1 e = aff_eval t ivar2 e.
Proof.
  intros lvl e t ivar1 ivar2 Hlt Hext; unfold aff_eval; rewrite (eval_terms_ext_lt lvl _ _ _ Hlt Hext); reflexivity.
Qed.

(** Static interval bounds for [aff_expr] over [0 <= t <= max_t] and inner loop bounds. *)
Fixpoint iv_bounds_lookup (bnds : list (nat * (Z * Z))) (k : nat) : option (Z * Z) :=
  match bnds with
  | [] => None
  | (v, rng) :: rest => if Nat.eqb k v then Some rng else iv_bounds_lookup rest k
  end.

Definition iv_bounds_models (bnds : list (nat * (Z * Z))) (ivar : nat -> Z) : Prop :=
  forall k lo hi, iv_bounds_lookup bnds k = Some (lo, hi) -> lo <= ivar k <= hi.

Definition iv_bounds_lt (lvl : nat) (bnds : list (nat * (Z * Z))) : Prop :=
  forall k rng, iv_bounds_lookup bnds k = Some rng -> (k < lvl)%nat.

Definition scale_interval (c lo hi : Z) : Z * Z :=
  if 0 <=? c then (c * lo, c * hi) else (c * hi, c * lo).

Lemma scale_interval_sound : forall c lo hi x,
  lo <= x <= hi ->
  let '(slo, shi) := scale_interval c lo hi in
  slo <= c * x <= shi.
Proof.
  intros c lo hi x Hx; unfold scale_interval; destruct (0 <=? c) eqn:Ec;
    [apply Z.leb_le in Ec | apply Z.leb_gt in Ec]; nia.
Qed.

Fixpoint terms_bounds (bnds : list (nat * (Z * Z))) (ts : list (nat * Z)) : option (Z * Z) :=
  match ts with
  | [] => Some (0, 0)
  | (k, c) :: rest =>
      match iv_bounds_lookup bnds k, terms_bounds bnds rest with
      | Some (lo, hi), Some (rlo, rhi) =>
          let '(tlo, thi) := scale_interval c lo hi in
          Some (tlo + rlo, thi + rhi)
      | _, _ => None
      end
  end.

Definition aff_bounds (max_t : Z) (bnds : list (nat * (Z * Z))) (e : aff_expr) : option (Z * Z) :=
  match terms_bounds bnds (aff_terms e) with
  | Some (rlo, rhi) =>
      let '(tlo, thi) := scale_interval (aff_t_coeff e) 0 max_t in
      Some (aff_const e + tlo + rlo, aff_const e + thi + rhi)
  | None => None
  end.

Lemma terms_bounds_sound : forall bnds ivar ts lo hi,
  iv_bounds_models bnds ivar ->
  terms_bounds bnds ts = Some (lo, hi) ->
  lo <= eval_terms ivar ts <= hi.
Proof.
  intros bnds ivar ts; induction ts as [|[k c] rest IH]; intros lo hi Hm Hb; cbn in Hb |- *.
  - injection Hb as <- <-; lia.
  - destruct (iv_bounds_lookup bnds k) as [[klo khi]|] eqn:Ek; [|discriminate].
    destruct (terms_bounds bnds rest) as [[rlo rhi]|] eqn:Er; [|discriminate].
    destruct (scale_interval c klo khi) as [tlo thi] eqn:Es; injection Hb as <- <-.
    pose proof (Hm k klo khi Ek) as Hk.
    pose proof (scale_interval_sound c klo khi (ivar k) Hk) as Hsc; rewrite Es in Hsc.
    specialize (IH rlo rhi Hm eq_refl); lia.
Qed.

Lemma aff_bounds_sound : forall max_t bnds t ivar e lo hi,
  0 <= t <= max_t ->
  iv_bounds_models bnds ivar ->
  aff_bounds max_t bnds e = Some (lo, hi) ->
  lo <= aff_eval t ivar e <= hi.
Proof.
  intros max_t bnds t ivar e lo hi Ht Hm Hb; unfold aff_bounds in Hb.
  destruct (terms_bounds bnds (aff_terms e)) as [[rlo rhi]|] eqn:Er; [|discriminate].
  destruct (scale_interval (aff_t_coeff e) 0 max_t) as [tlo thi] eqn:Es; injection Hb as <- <-.
  pose proof (scale_interval_sound (aff_t_coeff e) 0 max_t t Ht) as Hsc; rewrite Es in Hsc.
  pose proof (terms_bounds_sound bnds ivar (aff_terms e) rlo rhi Hm Er) as Hts.
  unfold aff_eval; lia.
Qed.

Definition aff_ge_constb (max_t : Z) (bnds : list (nat * (Z * Z))) (e : aff_expr) (bound : Z) : bool :=
  match aff_bounds max_t bnds e with
  | Some (lo, _) => bound <=? lo
  | None => false
  end.

Lemma aff_ge_constb_sound : forall max_t bnds t ivar e bound,
  0 <= t <= max_t ->
  iv_bounds_models bnds ivar ->
  aff_ge_constb max_t bnds e bound = true ->
  bound <= aff_eval t ivar e.
Proof.
  intros max_t bnds t ivar e bound Ht Hm H; unfold aff_ge_constb in H.
  destruct (aff_bounds max_t bnds e) as [[lo hi]|] eqn:Eb; [|discriminate].
  apply Z.leb_le in H; pose proof (aff_bounds_sound max_t bnds t ivar e lo hi Ht Hm Eb); lia.
Qed.

(** Splitting out a single canonical loop variable [lvl] for range lifting. *)
Fixpoint split_term (lvl : nat) (ts : list (nat * Z)) : Z * list (nat * Z) :=
  match ts with
  | [] => (0, [])
  | (k, c) :: rest =>
      let '(cl, rest') := split_term lvl rest in
      if Nat.eqb k lvl then (c + cl, rest')
      else (cl, (k, c) :: rest')
  end.

Definition aff_split_var (lvl : nat) (e : aff_expr) : Z * aff_expr :=
  let '(cl, ts') := split_term lvl (aff_terms e) in
  (cl, {| aff_const := aff_const e; aff_t_coeff := aff_t_coeff e; aff_terms := ts' |}).

Lemma split_term_sound : forall lvl ts ivar,
  eval_terms ivar ts = eval_terms ivar (snd (split_term lvl ts)) + fst (split_term lvl ts) * ivar lvl.
Proof.
  intros lvl ts ivar; induction ts as [|[k c] rest IH]; cbn; [ring|].
  destruct (split_term lvl rest) as [cl rest'] eqn:Es; cbn in IH |- *.
  destruct (Nat.eqb k lvl) eqn:Ek; cbn.
  - apply Nat.eqb_eq in Ek; subst k; lia.
  - lia.
Qed.

Lemma split_term_lt : forall lvl ts,
  terms_lt (S lvl) ts -> terms_lt lvl (snd (split_term lvl ts)).
Proof.
  intros lvl ts; induction ts as [|[k c] rest IH]; intro Hlt; cbn; [intros ? ? []|].
  destruct (split_term lvl rest) as [cl rest'] eqn:Es; cbn in *.
  assert (Hrest : terms_lt (S lvl) rest) by (intros k0 c0 Hin; eapply Hlt; right; exact Hin).
  assert (Hk : (k < S lvl)%nat) by (eapply Hlt; left; reflexivity).
  destruct (Nat.eqb k lvl) eqn:Ek; cbn; [apply IH; exact Hrest|].
  apply Nat.eqb_neq in Ek; intros k0 c0 [Heq | Hin].
  - injection Heq as <- _; lia.
  - eapply IH; [exact Hrest | exact Hin].
Qed.

Lemma aff_split_var_sound : forall lvl e t ivar,
  let '(c, base) := aff_split_var lvl e in
  aff_eval t ivar e = aff_eval t ivar base + c * ivar lvl.
Proof.
  intros lvl e t ivar; unfold aff_split_var; destruct (split_term lvl (aff_terms e)) as [cl ts'] eqn:Es.
  pose proof (split_term_sound lvl (aff_terms e) ivar) as H; rewrite Es in H; cbn in H.
  unfold aff_eval; cbn; lia.
Qed.

Lemma aff_split_var_lt : forall lvl e,
  aff_lt (S lvl) e -> aff_lt lvl (snd (aff_split_var lvl e)).
Proof.
  intros lvl e Hlt; unfold aff_split_var; destruct (split_term lvl (aff_terms e)) as [cl ts'] eqn:Es; cbn.
  pose proof (split_term_lt lvl (aff_terms e) Hlt) as H; rewrite Es in H; exact H.
Qed.

(** Symbolic affine index environment and abstract transfer. *)
Definition aff_env := list (nat * aff_expr).

Fixpoint aff_lookup (aenv : aff_env) (id : nat) : option aff_expr :=
  match aenv with
  | [] => None
  | (k, e) :: rest => if Nat.eqb id k then Some e else aff_lookup rest id
  end.

Definition aff_env_models (iw : index_width) (t : Z) (ivar : nat -> Z)
    (aenv : aff_env) (env : runtime_environment) : Prop :=
  forall id e, aff_lookup aenv id = Some e ->
    env id = Some (ScalarBinding (Bits Index (aff_eval t ivar e))) /\
    value_well_formed iw (Bits Index (aff_eval t ivar e)).

Definition aff_env_lt (lvl : nat) (aenv : aff_env) : Prop :=
  forall id e, aff_lookup aenv id = Some e -> aff_lt lvl e.

Lemma aff_env_models_preserved : forall iw t ivar aenv env local,
  existing_bindings_preserved env local ->
  aff_env_models iw t ivar aenv env ->
  aff_env_models iw t ivar aenv local.
Proof.
  intros iw t ivar aenv env local Hpres Hm id e Hlk.
  destruct (Hm id e Hlk) as [Ev Hwf]; split; [apply Hpres; exact Ev | exact Hwf].
Qed.

Lemma aff_env_models_cons : forall iw t ivar id e aenv env,
  env id = Some (ScalarBinding (Bits Index (aff_eval t ivar e))) ->
  value_well_formed iw (Bits Index (aff_eval t ivar e)) ->
  aff_env_models iw t ivar aenv env ->
  aff_env_models iw t ivar ((id, e) :: aenv) env.
Proof.
  intros iw t ivar id e aenv env Ev Hwf Hm q eq Hlk; cbn [aff_lookup] in Hlk.
  destruct (Nat.eqb q id) eqn:Eq; [apply Nat.eqb_eq in Eq; subst q; injection Hlk as <-; auto | apply Hm; exact Hlk].
Qed.

Lemma aff_env_lt_cons : forall lvl id e aenv,
  aff_lt lvl e -> aff_env_lt lvl aenv -> aff_env_lt lvl ((id, e) :: aenv).
Proof.
  intros lvl id e aenv He Henv q eq Hlk; cbn [aff_lookup] in Hlk.
  destruct (Nat.eqb q id) eqn:Eq; [injection Hlk as <-; exact He | eapply Henv; exact Hlk].
Qed.

Lemma aff_env_lt_weaken : forall l1 l2 aenv,
  (l1 <= l2)%nat -> aff_env_lt l1 aenv -> aff_env_lt l2 aenv.
Proof.
  intros l1 l2 aenv Hle H id e Hlk; eapply aff_lt_weaken; [exact Hle | eapply H; exact Hlk].
Qed.

Lemma aff_env_models_ext_lt : forall iw lvl t ivar1 ivar2 aenv env,
  aff_env_lt lvl aenv ->
  (forall k, (k < lvl)%nat -> ivar1 k = ivar2 k) ->
  aff_env_models iw t ivar1 aenv env ->
  aff_env_models iw t ivar2 aenv env.
Proof.
  intros iw lvl t ivar1 ivar2 aenv env Hlt Hext Hm id e Hlk.
  rewrite <- (aff_eval_ext_lt lvl e t ivar1 ivar2 (Hlt id e Hlk) Hext); apply Hm; exact Hlk.
Qed.

Definition aff_check_bounds (iw : index_width) (max_t : Z) (bnds : list (nat * (Z * Z)))
    (e : aff_expr) : option aff_expr :=
  match aff_bounds max_t bnds e with
  | Some (lo, hi) =>
      if (0 <=? lo) && (hi <? scalar_half iw Index) then Some e else None
  | None => None
  end.

Definition aff_transfer (iw : index_width) (max_t : Z) (bnds : list (nat * (Z * Z)))
    (aenv : aff_env) (op : scalar_operation) (operands : list nat) : option aff_expr :=
  match scalar_instruction op, scalar_result op, operands with
  | Constant c, Index, [] =>
      if (0 <=? c) && (c <? scalar_half iw Index) then Some (aff_const_expr c) else None
  | Binary Add, Index, [x; y] =>
      match aff_lookup aenv x, aff_lookup aenv y with
      | Some ex, Some ey => aff_check_bounds iw max_t bnds (aff_add ex ey)
      | _, _ => None
      end
  | Binary Sub, Index, [x; y] =>
      match aff_lookup aenv x, aff_lookup aenv y with
      | Some ex, Some ey => aff_check_bounds iw max_t bnds (aff_sub ex ey)
      | _, _ => None
      end
  | Binary Mul, Index, [x; y] =>
      match aff_lookup aenv x, aff_lookup aenv y with
      | Some ex, Some ey =>
          match aff_const_value ex with
          | Some cx => aff_check_bounds iw max_t bnds (aff_scale cx ey)
          | None =>
              match aff_const_value ey with
              | Some cy => aff_check_bounds iw max_t bnds (aff_scale cy ex)
              | None => None
              end
          end
      | _, _ => None
      end
  | _, _, _ => None
  end.

Lemma aff_check_bounds_sound : forall iw max_t bnds t ivar e e',
  0 <= t <= max_t ->
  iv_bounds_models bnds ivar ->
  aff_check_bounds iw max_t bnds e = Some e' ->
  e' = e /\ 0 <= aff_eval t ivar e < scalar_half iw Index.
Proof.
  intros iw max_t bnds t ivar e e' Ht Hm H; unfold aff_check_bounds in H.
  destruct (aff_bounds max_t bnds e) as [[lo hi]|] eqn:Eb; [|discriminate].
  destruct ((0 <=? lo) && (hi <? scalar_half iw Index)) eqn:Ec; [|discriminate].
  injection H as <-; apply Bool.andb_true_iff in Ec as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2.
  pose proof (aff_bounds_sound max_t bnds t ivar e lo hi Ht Hm Eb); split; [reflexivity | lia].
Qed.

Lemma aff_transfer_lt : forall iw max_t bnds lvl aenv op ops e,
  aff_env_lt lvl aenv ->
  aff_transfer iw max_t bnds aenv op ops = Some e ->
  aff_lt lvl e.
Proof.
  intros iw max_t bnds lvl aenv op ops e Hlt Htr; unfold aff_transfer in Htr.
  destruct (scalar_instruction op) as [c|bop| | | |]; try discriminate;
    [destruct (scalar_result op); try discriminate; destruct ops; try discriminate
    |destruct bop; try discriminate; destruct (scalar_result op); try discriminate;
     destruct ops as [|x [|y [|? ?]]]; try discriminate].
  - destruct ((0 <=? c) && (c <? scalar_half iw Index)); [injection Htr as <-; intros ? ? [] | discriminate].
  - destruct (aff_lookup aenv x) as [ex|] eqn:Ex, (aff_lookup aenv y) as [ey|] eqn:Ey; try discriminate.
    unfold aff_check_bounds in Htr; destruct (aff_bounds max_t bnds _ ) as [[lo hi]|]; [|discriminate].
    destruct ((0 <=? lo) && (hi <? scalar_half iw Index)); [injection Htr as <- | discriminate].
    apply aff_lt_add; [eapply Hlt; exact Ex | eapply Hlt; exact Ey].
  - destruct (aff_lookup aenv x) as [ex|] eqn:Ex, (aff_lookup aenv y) as [ey|] eqn:Ey; try discriminate.
    unfold aff_check_bounds in Htr; destruct (aff_bounds max_t bnds _ ) as [[lo hi]|]; [|discriminate].
    destruct ((0 <=? lo) && (hi <? scalar_half iw Index)); [injection Htr as <- | discriminate].
    apply aff_lt_sub; [eapply Hlt; exact Ex | eapply Hlt; exact Ey].
  - destruct (aff_lookup aenv x) as [ex|] eqn:Ex, (aff_lookup aenv y) as [ey|] eqn:Ey; try discriminate.
    destruct (aff_const_value ex) as [cx|].
    + unfold aff_check_bounds in Htr; destruct (aff_bounds max_t bnds _ ) as [[lo hi]|]; [|discriminate].
      destruct ((0 <=? lo) && (hi <? scalar_half iw Index)); [injection Htr as <- | discriminate].
      apply aff_lt_scale; eapply Hlt; exact Ey.
    + destruct (aff_const_value ey) as [cy|]; [|discriminate].
      unfold aff_check_bounds in Htr; destruct (aff_bounds max_t bnds _ ) as [[lo hi]|]; [|discriminate].
      destruct ((0 <=? lo) && (hi <? scalar_half iw Index)); [injection Htr as <- | discriminate].
      apply aff_lt_scale; eapply Hlt; exact Ex.
Qed.

Lemma aff_transfer_sound : forall iw cfg context fuel run max_t bnds t ivar aenv env m id op ops e local fin,
  0 <= t <= max_t ->
  iv_bounds_models bnds ivar ->
  aff_env_models iw t ivar aenv env ->
  aff_transfer iw max_t bnds aenv op ops = Some e ->
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction id op ops) env m = Returned (local, fin) ->
  fin = m /\ existing_bindings_preserved env local /\ aff_env_models iw t ivar ((id, e) :: aenv) local.
Proof.
  intros iw cfg context fuel run max_t bnds t ivar aenv env m id op ops e local fin Ht Hb Hm Htr E.
  pose proof (index_half_modulus iw) as Hhalf.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  destruct (lookup_scalars env ops) as [args|r| |r|r] eqn:Elook; cbn [bind_execution] in E; try discriminate.
  destruct (eval_scalar iw op args) as [val|r| |r|r] eqn:Eeval; cbn [bind_execution] in E; try discriminate.
  destruct (bind_fresh env id (ScalarBinding val)) as [nxt|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
  injection E as <- <-.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Ebind) as Hpres.
  split; [reflexivity | split; [exact Hpres|]].
  assert (Hnorm : forall z, 0 <= z < scalar_half iw Index ->
    make_bits iw Index z = Bits Index z /\ value_well_formed iw (Bits Index z)).
  { intros z Hz; assert (Hwf : value_well_formed iw (Bits Index z)) by (unfold value_well_formed; lia).
    unfold make_bits; rewrite normalize_bits_small by exact Hwf; auto. }
  assert (Hval : val = Bits Index (aff_eval t ivar e) /\ value_well_formed iw (Bits Index (aff_eval t ivar e))).
  { unfold aff_transfer in Htr.
    destruct (scalar_instruction op) as [c|bop| | | |] eqn:Eop; try discriminate;
      [destruct (scalar_result op) eqn:Eres; try discriminate; destruct ops; try discriminate
      |destruct bop; try discriminate; destruct (scalar_result op) eqn:Eres; try discriminate;
       destruct ops as [|x [|y [|? ?]]]; try discriminate].
    - destruct ((0 <=? c) && (c <? scalar_half iw Index)) eqn:Ec; [|discriminate].
      apply Bool.andb_true_iff in Ec as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2; injection Htr as <-.
      cbn [lookup_scalars] in Elook; injection Elook as <-.
      unfold eval_scalar, eval_scalar_payload in Eeval; rewrite Eop, Eres in Eeval.
      destruct (validate_scalar_operation iw op); [|discriminate].
      destruct (scalar_arguments_check iw (scalar_operands op) []); [|discriminate].
      cbn [bind_execution pack_scalar] in Eeval; injection Eeval as <-.
      unfold aff_eval, aff_const_expr; cbn; replace (c + 0 + 0) with c by ring; apply Hnorm; lia.
    - destruct (aff_lookup aenv x) as [ex|] eqn:Ex, (aff_lookup aenv y) as [ey|] eqn:Ey; try discriminate.
      destruct (aff_check_bounds_sound iw max_t bnds t ivar _ e Ht Hb Htr) as [-> Hrng].
      destruct (Hm x ex Ex) as [Evx _]; destruct (Hm y ey Ey) as [Evy _].
      cbn [lookup_scalars] in Elook; rewrite Evx, Evy in Elook; cbn [bind_execution] in Elook; injection Elook as <-.
      unfold eval_scalar, eval_scalar_payload, eval_binary_payload in Eeval; rewrite Eop, Eres in Eeval.
      destruct (validate_scalar_operation iw op); [|discriminate].
      destruct (scalar_arguments_check iw (scalar_operands op) _); [|discriminate].
      cbn [bind_execution pack_scalar payload_of] in Eeval; injection Eeval as <-.
      rewrite aff_eval_add in Hrng |- *; apply Hnorm; exact Hrng.
    - destruct (aff_lookup aenv x) as [ex|] eqn:Ex, (aff_lookup aenv y) as [ey|] eqn:Ey; try discriminate.
      destruct (aff_check_bounds_sound iw max_t bnds t ivar _ e Ht Hb Htr) as [-> Hrng].
      destruct (Hm x ex Ex) as [Evx _]; destruct (Hm y ey Ey) as [Evy _].
      cbn [lookup_scalars] in Elook; rewrite Evx, Evy in Elook; cbn [bind_execution] in Elook; injection Elook as <-.
      unfold eval_scalar, eval_scalar_payload, eval_binary_payload in Eeval; rewrite Eop, Eres in Eeval.
      destruct (validate_scalar_operation iw op); [|discriminate].
      destruct (scalar_arguments_check iw (scalar_operands op) _); [|discriminate].
      cbn [bind_execution pack_scalar payload_of] in Eeval; injection Eeval as <-.
      rewrite aff_eval_sub in Hrng |- *; apply Hnorm; exact Hrng.
    - destruct (aff_lookup aenv x) as [ex|] eqn:Ex, (aff_lookup aenv y) as [ey|] eqn:Ey; try discriminate.
      destruct (Hm x ex Ex) as [Evx _]; destruct (Hm y ey Ey) as [Evy _].
      cbn [lookup_scalars] in Elook; rewrite Evx, Evy in Elook; cbn [bind_execution] in Elook; injection Elook as <-.
      unfold eval_scalar, eval_scalar_payload, eval_binary_payload in Eeval; rewrite Eop, Eres in Eeval.
      destruct (validate_scalar_operation iw op); [|discriminate].
      destruct (scalar_arguments_check iw (scalar_operands op) _); [|discriminate].
      cbn [bind_execution pack_scalar payload_of] in Eeval; injection Eeval as <-.
      destruct (aff_const_value ex) as [cx|] eqn:Ecx.
      + destruct (aff_check_bounds_sound iw max_t bnds t ivar _ e Ht Hb Htr) as [-> Hrng].
        rewrite (aff_const_value_sound _ _ Ecx t ivar); rewrite aff_eval_scale in Hrng |- *; apply Hnorm; exact Hrng.
      + destruct (aff_const_value ey) as [cy|] eqn:Ecy; [|discriminate].
        destruct (aff_check_bounds_sound iw max_t bnds t ivar _ e Ht Hb Htr) as [-> Hrng].
        rewrite (aff_const_value_sound _ _ Ecy t ivar); rewrite aff_eval_scale in Hrng |- *.
        rewrite Z.mul_comm; apply Hnorm; exact Hrng. }
  destruct Hval as [-> Hwf].
  eapply aff_env_models_cons; [eapply bind_fresh_lookup; exact Ebind | exact Hwf | eapply aff_env_models_preserved; eassumption].
Qed.

(** Syntactic specification of a demoted intermediate view and its scratchpad. *)
Record scratchpad_view_spec := {
  svs_views_H : list nat;
  svs_view_S : nat;
  svs_kind : tile_view_kind;
  svs_offset_S : Z;
  svs_strides_S : list Z;
}.

Definition entry_matches_spec (envH envS : runtime_environment)
    (spec : scratchpad_view_spec) (e : tile_scratchpad_entry) : Prop :=
  tse_views_H e = svs_views_H spec /\
  tse_view_S e = svs_view_S spec /\
  view_element (tse_desc_S e) = view_element (tse_desc_T e) /\
  view_offset (tse_desc_S e) = svs_offset_S spec /\
  view_strides (tse_desc_S e) = svs_strides_S spec /\
  (forall t, tse_shift e t =
    Z.of_nat (storage_bytes (view_element (tse_desc_T e))) * (tile_view_stride (svs_kind spec) * t)) /\
  match svs_kind spec with
  | TvFlat _ =>
      view_offset (tse_desc_T e) = 0 /\ view_strides (tse_desc_T e) = [1] /\
      svs_offset_S spec = 0 /\ svs_strides_S spec = [1]
  | TvMultiDim st =>
      view_offset (tse_desc_T e) = svs_offset_S spec /\
      match svs_strides_S spec with
      | s0 :: tail_strs => s0 = st /\ view_strides (tse_desc_T e) = st :: tail_strs
      | [] => False
      end
  end /\
  exists bS,
    envS (svs_view_S spec) = Some bS /\
    runtime_view_layout bS = Some (tse_desc_S e) /\
    Forall (fun vH =>
      exists bT,
        envH vH = Some bT /\
        runtime_view_layout bT = Some (tse_desc_T e) /\
        bindings_same_view_kind bT bS) (svs_views_H spec).

Lemma entry_matches_spec_preserved : forall envH envS locH locS spec e,
  existing_bindings_preserved envH locH ->
  existing_bindings_preserved envS locS ->
  entry_matches_spec envH envS spec e ->
  entry_matches_spec locH locS spec e.
Proof.
  intros envH envS locH locS spec e HpH HpS [H1 [H2 [H3 [H4 [H5 [H6 [H7 [bS [EbS [ElS Hfor]]]]]]]]]].
  repeat split; try assumption; exists bS; split; [apply HpS; exact EbS | split; [exact ElS|]].
  eapply Forall_impl; [|exact Hfor]; intros vH [bT [EbT [ElT Hk]]]; exists bT; split; [apply HpH; exact EbT | auto].
Qed.

Fixpoint find_demoted_spec_aux (idx : nat) (specs : list scratchpad_view_spec) (vH : nat)
    : option (nat * scratchpad_view_spec) :=
  match specs with
  | [] => None
  | sp :: rest =>
      if memb vH (svs_views_H sp) then Some (idx, sp)
      else find_demoted_spec_aux (S idx) rest vH
  end.

Definition find_demoted_spec (specs : list scratchpad_view_spec) (vH : nat)
    : option (nat * scratchpad_view_spec) :=
  find_demoted_spec_aux 0 specs vH.

Lemma find_demoted_spec_aux_sound : forall specs base vH idx sp,
  find_demoted_spec_aux base specs vH = Some (idx, sp) ->
  (base <= idx)%nat /\ nth_error specs (idx - base) = Some sp /\ In vH (svs_views_H sp).
Proof.
  induction specs as [|h rest IH]; intros base vH idx sp H; cbn in H; [discriminate|].
  destruct (memb vH (svs_views_H h)) eqn:Em.
  - injection H as <- <-; rewrite Nat.sub_diag; split; [lia | split; [reflexivity | apply memb_sound; exact Em]].
  - destruct (IH (S base) vH idx sp H) as [Hle [Hnth Hin]].
    split; [lia | split; [|exact Hin]].
    replace (idx - base)%nat with (S (idx - S base)) by lia; exact Hnth.
Qed.

Lemma find_demoted_spec_sound : forall specs vH idx sp,
  find_demoted_spec specs vH = Some (idx, sp) ->
  nth_error specs idx = Some sp /\ In vH (svs_views_H sp).
Proof.
  intros specs vH idx sp H; destruct (find_demoted_spec_aux_sound specs 0 vH idx sp H) as [_ [Hnth Hin]].
  rewrite Nat.sub_0_r in Hnth; auto.
Qed.

Lemma Forall2_nth_error_l : forall {A B : Type} (P : A -> B -> Prop) xs ys i x,
  Forall2 P xs ys -> nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ P x y.
Proof.
  intros A B P xs ys i x H; revert i x; induction H; intros [|i] a Hn; cbn in Hn; try discriminate.
  - injection Hn as <-; exists y; auto.
  - apply IHForall2; exact Hn.
Qed.

Lemma Forall2_nth_error_r : forall {A B : Type} (P : A -> B -> Prop) xs ys i y,
  Forall2 P xs ys -> nth_error ys i = Some y ->
  exists x, nth_error xs i = Some x /\ P x y.
Proof.
  intros A B P xs ys i y H; revert i y; induction H; intros [|i] b Hn; cbn in Hn; try discriminate.
  - injection Hn as <-; exists x; auto.
  - apply IHForall2; exact Hn.
Qed.

(** Value-equality relation between [envH] and [envS]. *)
Fixpoint pair_inb (a b : nat) (ps : list (nat * nat)) : bool :=
  match ps with
  | [] => false
  | (x, y) :: rest => (Nat.eqb a x && Nat.eqb b y) || pair_inb a b rest
  end.

Lemma pair_inb_sound : forall a b ps, pair_inb a b ps = true -> In (a, b) ps.
Proof.
  intros a b ps; induction ps as [|[x y] rest IH]; intro H; cbn in H; [discriminate|].
  apply Bool.orb_true_iff in H as [Heq | Hrest].
  - apply Bool.andb_true_iff in Heq as [Hx Hy]; apply Nat.eqb_eq in Hx, Hy; subst; left; reflexivity.
  - right; apply IH; exact Hrest.
Qed.

Definition eq_env_models (eq_env : list (nat * nat)) (envH envS : runtime_environment) : Prop :=
  forall idH idS, In (idH, idS) eq_env ->
    exists v, envH idH = Some v /\ envS idS = Some v.

Lemma eq_env_models_preserved : forall eq_env envH envS locH locS,
  existing_bindings_preserved envH locH ->
  existing_bindings_preserved envS locS ->
  eq_env_models eq_env envH envS ->
  eq_env_models eq_env locH locS.
Proof.
  intros eq_env envH envS locH locS HpH HpS Hm idH idS Hin.
  destruct (Hm idH idS Hin) as [v [EH ES]]; exists v; split; [apply HpH; exact EH | apply HpS; exact ES].
Qed.

Lemma eq_env_models_cons : forall eq_env envH envS idH idS v,
  envH idH = Some v -> envS idS = Some v ->
  eq_env_models eq_env envH envS ->
  eq_env_models ((idH, idS) :: eq_env) envH envS.
Proof.
  intros eq_env envH envS idH idS v EH ES Hm a b [Heq | Hin].
  - injection Heq as <- <-; exists v; auto.
  - apply Hm; exact Hin.
Qed.

Lemma bind_runtime_values_preserves_existing : forall ids env vs next,
  bind_runtime_values env ids vs = Returned next ->
  existing_bindings_preserved env next.
Proof.
  induction ids as [|id rest IH]; intros env [|v vs] next H; cbn in H; try discriminate.
  - injection H as <-; intros x b Ex; exact Ex.
  - destruct (bind_fresh env id v) as [mid|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    intros x b Ex; eapply IH; [exact H | eapply bind_fresh_preserves_existing; eassumption].
Qed.

Lemma bind_runtime_values_eq_env : forall idsH idsS vs envH envS locH locS eq_env,
  length idsH = length idsS ->
  eq_env_models eq_env envH envS ->
  bind_runtime_values envH idsH vs = Returned locH ->
  bind_runtime_values envS idsS vs = Returned locS ->
  existing_bindings_preserved envH locH /\
  existing_bindings_preserved envS locS /\
  eq_env_models (combine idsH idsS ++ eq_env) locH locS.
Proof.
  induction idsH as [|hH rH IH]; intros [|hS rS] [|v vs] envH envS locH locS eq_env Hlen Hm EH ES;
    cbn in Hlen, EH, ES; try discriminate.
  - injection EH as <-; injection ES as <-; repeat split; try exact Hm; intros x b E; exact E.
  - destruct (bind_fresh envH hH v) as [mH|r| |r|r] eqn:EbH; cbn [bind_execution] in EH; try discriminate.
    destruct (bind_fresh envS hS v) as [mS|r| |r|r] eqn:EbS; cbn [bind_execution] in ES; try discriminate.
    assert (Hm' : eq_env_models ((hH, hS) :: eq_env) mH mS).
    { eapply eq_env_models_cons; [eapply bind_fresh_lookup; exact EbH | eapply bind_fresh_lookup; exact EbS|].
      eapply eq_env_models_preserved; [eapply bind_fresh_preserves_existing; exact EbH | eapply bind_fresh_preserves_existing; exact EbS | exact Hm]. }
    destruct (IH rS vs mH mS locH locS ((hH, hS) :: eq_env) ltac:(lia) Hm' EH ES) as [HpH [HpS Hmeq]].
    repeat split.
    + intros x b E; apply HpH; eapply bind_fresh_preserves_existing; eassumption.
    + intros x b E; apply HpS; eapply bind_fresh_preserves_existing; eassumption.
    + intros a b Hin; apply Hmeq; cbn [combine app] in Hin.
      destruct Hin as [Heq | Hin]; [apply in_or_app; right; left; exact Heq|].
      apply in_app_or in Hin as [H1 | H2]; apply in_or_app; [left; exact H1 | right; right; exact H2].
Qed.

Definition ids_equalb (eq_env : list (nat * nat)) (affH affS : aff_env) (idH idS : nat) : bool :=
  pair_inb idH idS eq_env ||
  match aff_lookup affH idH, aff_lookup affS idS with
  | Some eH, Some eS => aff_eqb eH eS
  | _, _ => false
  end.

Fixpoint ids_list_equalb (eq_env : list (nat * nat)) (affH affS : aff_env) (xs ys : list nat) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => ids_equalb eq_env affH affS x y && ids_list_equalb eq_env affH affS xr yr
  | _, _ => false
  end.

Lemma ids_equalb_sound : forall iw t ivar eq_env affH affS envH envS idH idS,
  eq_env_models eq_env envH envS ->
  aff_env_models iw t ivar affH envH ->
  aff_env_models iw t ivar affS envS ->
  ids_equalb eq_env affH affS idH idS = true ->
  exists v, envH idH = Some v /\ envS idS = Some v.
Proof.
  intros iw t ivar eq_env affH affS envH envS idH idS Heq HaH HaS H.
  unfold ids_equalb in H; apply Bool.orb_true_iff in H as [Hp | Ha].
  - apply Heq, pair_inb_sound; exact Hp.
  - destruct (aff_lookup affH idH) as [eH|] eqn:EH; [|discriminate].
    destruct (aff_lookup affS idS) as [eS|] eqn:ES; [|discriminate].
    pose proof (aff_eqb_sound _ _ Ha t ivar) as Eeval.
    destruct (HaH idH eH EH) as [EvH _]; destruct (HaS idS eS ES) as [EvS _].
    rewrite Eeval in EvH; eexists; split; eassumption.
Qed.

Lemma ids_equalb_lookup_scalar : forall iw t ivar eq_env affH affS envH envS idH idS,
  eq_env_models eq_env envH envS ->
  aff_env_models iw t ivar affH envH ->
  aff_env_models iw t ivar affS envS ->
  ids_equalb eq_env affH affS idH idS = true ->
  lookup_scalar envH idH = lookup_scalar envS idS.
Proof.
  intros iw t ivar eq_env affH affS envH envS idH idS Heq HaH HaS H.
  destruct (ids_equalb_sound _ _ _ _ _ _ _ _ _ _ Heq HaH HaS H) as [v [EH ES]].
  unfold lookup_scalar; rewrite EH, ES; reflexivity.
Qed.

Lemma ids_equalb_lookup_binding : forall iw t ivar eq_env affH affS envH envS idH idS,
  eq_env_models eq_env envH envS ->
  aff_env_models iw t ivar affH envH ->
  aff_env_models iw t ivar affS envS ->
  ids_equalb eq_env affH affS idH idS = true ->
  lookup_binding envH idH = lookup_binding envS idS.
Proof.
  intros iw t ivar eq_env affH affS envH envS idH idS Heq HaH HaS H.
  destruct (ids_equalb_sound _ _ _ _ _ _ _ _ _ _ Heq HaH HaS H) as [v [EH ES]].
  unfold lookup_binding; rewrite EH, ES; reflexivity.
Qed.

Lemma ids_equalb_lookup_runtime_view : forall iw t ivar eq_env affH affS envH envS idH idS,
  eq_env_models eq_env envH envS ->
  aff_env_models iw t ivar affH envH ->
  aff_env_models iw t ivar affS envS ->
  ids_equalb eq_env affH affS idH idS = true ->
  lookup_runtime_view envH idH = lookup_runtime_view envS idS.
Proof.
  intros iw t ivar eq_env affH affS envH envS idH idS Heq HaH HaS H.
  destruct (ids_equalb_sound _ _ _ _ _ _ _ _ _ _ Heq HaH HaS H) as [v [EH ES]].
  unfold lookup_runtime_view; rewrite EH, ES; reflexivity.
Qed.

Lemma ids_list_equalb_lookup_scalars : forall iw t ivar eq_env affH affS envH envS xs ys,
  eq_env_models eq_env envH envS ->
  aff_env_models iw t ivar affH envH ->
  aff_env_models iw t ivar affS envS ->
  ids_list_equalb eq_env affH affS xs ys = true ->
  lookup_scalars envH xs = lookup_scalars envS ys.
Proof.
  intros iw t ivar eq_env affH affS envH envS xs; induction xs as [|x xr IH]; intros [|y yr] Heq HaH HaS H;
    cbn in H |- *; try discriminate; [reflexivity|].
  apply Bool.andb_true_iff in H as [Hxy Hrest].
  destruct (ids_equalb_sound _ _ _ _ _ _ _ _ _ _ Heq HaH HaS Hxy) as [v [EH ES]].
  rewrite EH, ES, (IH yr Heq HaH HaS Hrest); reflexivity.
Qed.

Lemma ids_list_equalb_lookup_bindings : forall iw t ivar eq_env affH affS envH envS xs ys,
  eq_env_models eq_env envH envS ->
  aff_env_models iw t ivar affH envH ->
  aff_env_models iw t ivar affS envS ->
  ids_list_equalb eq_env affH affS xs ys = true ->
  lookup_bindings envH xs = lookup_bindings envS ys.
Proof.
  intros iw t ivar eq_env affH affS envH envS xs; induction xs as [|x xr IH]; intros [|y yr] Heq HaH HaS H;
    cbn in H |- *; try discriminate; [reflexivity|].
  apply Bool.andb_true_iff in H as [Hxy Hrest].
  destruct (ids_equalb_sound _ _ _ _ _ _ _ _ _ _ Heq HaH HaS Hxy) as [v [EH ES]].
  rewrite EH, ES, (IH yr Heq HaH HaS Hrest); reflexivity.
Qed.

(** Covered element ranges on demoted scratchpad views (unified representation
    for direct single-element writes and loop-lifted tile-slice writes). *)
Record covered_range := {
  cr_spec : nat;
  cr_lo : aff_expr;
  cr_hi : aff_expr;
}.

Definition covered_range_models (entries : list tile_scratchpad_entry)
    (t : Z) (ivar : nat -> Z) (w : nat -> Z -> Prop) (r : covered_range) : Prop :=
  forall e,
    nth_error entries (cr_spec r) = Some e ->
    forall off,
      Z.of_nat (storage_bytes (view_element (tse_desc_S e))) * aff_eval t ivar (cr_lo r) <= off <
      Z.of_nat (storage_bytes (view_element (tse_desc_S e))) * aff_eval t ivar (cr_hi r) ->
      w (view_allocation (tse_desc_S e)) off.

Definition covered_ranges_models (entries : list tile_scratchpad_entry)
    (t : Z) (ivar : nat -> Z) (w : nat -> Z -> Prop) (wr : list covered_range) : Prop :=
  Forall (covered_range_models entries t ivar w) wr.

Definition wr_lt (lvl : nat) (wr : list covered_range) : Prop :=
  Forall (fun r => aff_lt lvl (cr_lo r) /\ aff_lt lvl (cr_hi r)) wr.

Lemma covered_ranges_models_mono : forall entries t ivar (w1 w2 : nat -> Z -> Prop) wr,
  (forall id off, w1 id off -> w2 id off) ->
  covered_ranges_models entries t ivar w1 wr ->
  covered_ranges_models entries t ivar w2 wr.
Proof.
  intros entries t ivar w1 w2 wr Hsub H; eapply Forall_impl; [|exact H].
  intros r Hr e He off Ho; apply Hsub; eapply Hr; eassumption.
Qed.

Lemma covered_ranges_models_ext_lt : forall lvl entries t ivar1 ivar2 w wr,
  wr_lt lvl wr ->
  (forall k, (k < lvl)%nat -> ivar1 k = ivar2 k) ->
  covered_ranges_models entries t ivar1 w wr ->
  covered_ranges_models entries t ivar2 w wr.
Proof.
  intros lvl entries t ivar1 ivar2 w wr Hlt Hext Hm.
  unfold wr_lt, covered_ranges_models in *; rewrite Forall_forall in Hlt, Hm |- *; intros r Hin e He off Ho.
  destruct (Hlt r Hin) as [Hlo Hhi].
  rewrite <- (aff_eval_ext_lt lvl _ t ivar1 ivar2 Hlo Hext),
          <- (aff_eval_ext_lt lvl _ t ivar1 ivar2 Hhi Hext) in Ho.
  eapply Hm; eassumption.
Qed.

Lemma wr_lt_weaken : forall l1 l2 wr, (l1 <= l2)%nat -> wr_lt l1 wr -> wr_lt l2 wr.
Proof.
  intros l1 l2 wr Hle H; eapply Forall_impl; [|exact H]; intros r [H1 H2]; split; eapply aff_lt_weaken; eassumption.
Qed.

Definition check_written_covered (max_t : Z) (bnds : list (nat * (Z * Z)))
    (wr : list covered_range) (idx : nat) (lin : aff_expr) : bool :=
  existsb (fun r =>
    Nat.eqb (cr_spec r) idx &&
    aff_ge_constb max_t bnds (aff_sub lin (cr_lo r)) 0 &&
    aff_ge_constb max_t bnds (aff_sub (cr_hi r) lin) 1) wr.

Lemma check_written_covered_sound : forall max_t bnds entries t ivar w wr idx e lin,
  0 <= t <= max_t ->
  iv_bounds_models bnds ivar ->
  covered_ranges_models entries t ivar w wr ->
  nth_error entries idx = Some e ->
  check_written_covered max_t bnds wr idx lin = true ->
  let B := Z.of_nat (storage_bytes (view_element (tse_desc_S e))) in
  let offS := B * aff_eval t ivar lin in
  forall off, offS <= off < offS + B -> w (view_allocation (tse_desc_S e)) off.
Proof.
  intros max_t bnds entries t ivar w wr idx e lin Ht Hb Hwr Hnth Hchk B offS off Hoff.
  unfold check_written_covered in Hchk; apply existsb_exists in Hchk as [r [Hin Hc]].
  repeat rewrite Bool.andb_true_iff in Hc; destruct Hc as [[Hidx Hlo] Hhi].
  apply Nat.eqb_eq in Hidx.
  pose proof (aff_ge_constb_sound max_t bnds t ivar _ 0 Ht Hb Hlo) as Hlo'.
  pose proof (aff_ge_constb_sound max_t bnds t ivar _ 1 Ht Hb Hhi) as Hhi'.
  rewrite aff_eval_sub in Hlo', Hhi'.
  unfold covered_ranges_models in Hwr; rewrite Forall_forall in Hwr; specialize (Hwr r Hin e ltac:(rewrite Hidx; exact Hnth)).
  apply Hwr; pose proof (storage_bytes_positive (view_element (tse_desc_S e))) as HB;
    unfold B, offS in *; nia.
Qed.

Definition lift_covered_range (lvl : nat) (L H : Z) (r : covered_range) : option covered_range :=
  let '(c, base) := aff_split_var lvl (cr_lo r) in
  if (0 <? c) && aff_eqb (cr_hi r) (aff_add (cr_lo r) (aff_const_expr c)) then
    Some {| cr_spec := cr_spec r;
            cr_lo := aff_add base (aff_const_expr (c * L));
            cr_hi := aff_add base (aff_const_expr (c * H)) |}
  else None.

Definition lift_covered_ranges (lvl : nat) (L H : Z) (wr : list covered_range) : list covered_range :=
  flat_map (fun r => match lift_covered_range lvl L H r with Some r' => [r'] | None => [] end) wr.

Lemma lift_covered_ranges_lt : forall lvl L H wr,
  wr_lt (S lvl) wr -> wr_lt lvl (lift_covered_ranges lvl L H wr).
Proof.
  intros lvl L H wr Hlt; unfold wr_lt, lift_covered_ranges in *; rewrite Forall_forall in Hlt |- *.
  intros r' Hin; apply in_flat_map in Hin as [r [Hr Hlift]].
  unfold lift_covered_range in Hlift; destruct (aff_split_var lvl (cr_lo r)) as [c base] eqn:Esp.
  destruct ((0 <? c) && aff_eqb (cr_hi r) (aff_add (cr_lo r) (aff_const_expr c))); cbn in Hlift; [|contradiction].
  destruct Hlift as [<- | []]; cbn.
  pose proof (aff_split_var_lt lvl (cr_lo r) (proj1 (Hlt r Hr))) as Hbase; rewrite Esp in Hbase; cbn in Hbase.
  split; apply aff_lt_add; try exact Hbase; intros ? ? [].
Qed.

(** Linearize multi-dim scratchpad indices into a single affine element offset. *)
Fixpoint linearize_indices (strides : list Z) (es : list aff_expr) : option aff_expr :=
  match strides, es with
  | [], [] => Some (aff_const_expr 0)
  | s :: ss, e :: rest =>
      match linearize_indices ss rest with
      | Some tail => Some (aff_add (aff_scale s e) tail)
      | None => None
      end
  | _, _ => None
  end.

Fixpoint lookup_aff_list (aenv : aff_env) (ids : list nat) : option (list aff_expr) :=
  match ids with
  | [] => Some []
  | id :: rest =>
      match aff_lookup aenv id, lookup_aff_list aenv rest with
      | Some e, Some es => Some (e :: es)
      | _, _ => None
      end
  end.

Lemma linearize_indices_sound : forall strides es lin t ivar,
  linearize_indices strides es = Some lin ->
  aff_eval t ivar lin = dot_indices (map (aff_eval t ivar) es) strides.
Proof.
  induction strides as [|s ss IH]; intros [|e rest] lin t ivar H; cbn in H; try discriminate.
  - injection H as <-; unfold aff_eval, aff_const_expr; cbn; ring.
  - destruct (linearize_indices ss rest) as [tail|] eqn:Et; [|discriminate]; injection H as <-.
    rewrite aff_eval_add, aff_eval_scale, (IH rest tail t ivar Et); cbn; ring.
Qed.

Lemma linearize_indices_lt : forall lvl strides es lin,
  Forall (aff_lt lvl) es ->
  linearize_indices strides es = Some lin ->
  aff_lt lvl lin.
Proof.
  intros lvl strides; induction strides as [|s ss IH]; intros [|e rest] lin Hlt H; cbn in H; try discriminate.
  - injection H as <-; intros ? ? [].
  - inversion Hlt as [|? ? He Hrest]; subst.
    destruct (linearize_indices ss rest) as [tail|] eqn:Et; [|discriminate]; injection H as <-.
    apply aff_lt_add; [apply aff_lt_scale; exact He | eapply IH; eassumption].
Qed.

Lemma lookup_aff_list_lt : forall lvl aenv ids es,
  aff_env_lt lvl aenv ->
  lookup_aff_list aenv ids = Some es ->
  Forall (aff_lt lvl) es.
Proof.
  intros lvl aenv ids; induction ids as [|id rest IH]; intros es Hlt H; cbn in H.
  - injection H as <-; constructor.
  - destruct (aff_lookup aenv id) as [e|] eqn:Eid; [|discriminate].
    destruct (lookup_aff_list aenv rest) as [tl|] eqn:Etl; [|discriminate].
    injection H as <-; constructor; [eapply Hlt; exact Eid | eapply IH; [exact Hlt | reflexivity]].
Qed.

Lemma lookup_aff_list_scalars : forall iw t ivar aenv env ids es args,
  aff_env_models iw t ivar aenv env ->
  lookup_aff_list aenv ids = Some es ->
  lookup_scalars env ids = Returned args ->
  args = map (fun e => Bits Index (aff_eval t ivar e)) es /\
  decode_indices iw args = Some (map (aff_eval t ivar) es).
Proof.
  intros iw t ivar aenv env ids; induction ids as [|id rest IH]; intros es args Hm Hl Hs; cbn in Hl, Hs.
  - injection Hl as <-; injection Hs as <-; auto.
  - destruct (aff_lookup aenv id) as [e|] eqn:Eid; [|discriminate].
    destruct (lookup_aff_list aenv rest) as [tl|] eqn:Etl; [|discriminate].
    injection Hl as <-; destruct (Hm id e Eid) as [Ev Hwf]; rewrite Ev in Hs.
    destruct (lookup_scalars env rest) as [targs|r| |r|r] eqn:Ets; cbn [bind_execution] in Hs; try discriminate.
    injection Hs as <-; destruct (IH tl targs Hm eq_refl eq_refl) as [-> Hdec].
    split; [reflexivity | cbn [decode_indices]; rewrite (proj2 (value_wfb_spec _ _) Hwf), Hdec; reflexivity].
Qed.

(** Decidable shifted-access check for a demoted view (both [TvFlat] and [TvMultiDim]). *)
Definition check_demoted_access (eq_env : list (nat * nat)) (affH affS : aff_env)
    (spec : scratchpad_view_spec) (idxsH idxsS : list nat) : option aff_expr :=
  match svs_kind spec with
  | TvFlat st =>
      match idxsH, idxsS with
      | [iH], [iS] =>
          match aff_lookup affH iH, aff_lookup affS iS with
          | Some eH, Some eS =>
              if aff_eqb (aff_sub eH (aff_t_expr st)) eS then Some eS else None
          | _, _ => None
          end
      | _, _ => None
      end
  | TvMultiDim st =>
      match idxsH, idxsS with
      | rH :: tailH, rS :: tailS =>
          match aff_lookup affH rH, aff_lookup affS rS with
          | Some eH, Some eS =>
              if aff_eqb (aff_sub eH (aff_t_expr 1)) eS &&
                 ids_list_equalb eq_env affH affS tailH tailS then
                match lookup_aff_list affS tailS with
                | Some tail_es =>
                    match linearize_indices (svs_strides_S spec) (eS :: tail_es) with
                    | Some lin => Some (aff_add (aff_const_expr (svs_offset_S spec)) lin)
                    | None => None
                    end
                | None => None
                end
              else None
          | _, _ => None
          end
      | _, _ => None
      end
  end.

Lemma check_demoted_access_lt : forall lvl eq_env affH affS spec idxsH idxsS lin,
  aff_env_lt lvl affS ->
  check_demoted_access eq_env affH affS spec idxsH idxsS = Some lin ->
  aff_lt lvl lin.
Proof.
  intros lvl eq_env affH affS spec idxsH idxsS lin Hlt Hchk; unfold check_demoted_access in Hchk.
  destruct (svs_kind spec) as [S|S].
  - destruct idxsH as [|iH [|? ?]], idxsS as [|iS [|? ?]]; try discriminate.
    destruct (aff_lookup affH iH), (aff_lookup affS iS) as [eS|] eqn:ES; try discriminate.
    destruct (aff_eqb _ _); [injection Hchk as <-; eapply Hlt; exact ES | discriminate].
  - destruct idxsH as [|rH tailH], idxsS as [|rS tailS]; try discriminate.
    destruct (aff_lookup affH rH), (aff_lookup affS rS) as [eS|] eqn:ES; try discriminate.
    destruct (aff_eqb _ _ && ids_list_equalb _ _ _ _ _); [|discriminate].
    destruct (lookup_aff_list affS tailS) as [tail_es|] eqn:Etl; [|discriminate].
    destruct (linearize_indices (svs_strides_S spec) (eS :: tail_es)) as [l0|] eqn:Elin; [|discriminate].
    injection Hchk as <-; apply aff_lt_add; [intros ? ? []|].
    eapply linearize_indices_lt; [constructor; [eapply Hlt; exact ES | eapply lookup_aff_list_lt; eassumption] | exact Elin].
Qed.

Lemma check_demoted_access_sound :
  forall iw t ivar eq_env affH affS envH envS spec e idxsH idxsS argsH argsS offT offS lin,
    eq_env_models eq_env envH envS ->
    aff_env_models iw t ivar affH envH ->
    aff_env_models iw t ivar affS envS ->
    entry_matches_spec envH envS spec e ->
    check_demoted_access eq_env affH affS spec idxsH idxsS = Some lin ->
    lookup_scalars envH idxsH = Returned argsH ->
    lookup_scalars envS idxsS = Returned argsS ->
    resolve_memref_access iw (tse_desc_T e) argsH = Returned offT ->
    resolve_memref_access iw (tse_desc_S e) argsS = Returned offS ->
    offT = offS + tse_shift e t /\
    offS = Z.of_nat (storage_bytes (view_element (tse_desc_S e))) * aff_eval t ivar lin.
Proof.
  intros iw t ivar eq_env affH affS envH envS spec e idxsH idxsS argsH argsS offT offS lin
    Heq HaH HaS [_ [_ [Helem [HoS [HstrS [Hsh [Hkind _]]]]]]] Hchk HlkH HlkS HresT HresS.
  unfold check_demoted_access in Hchk; rewrite Hsh.
  destruct (svs_kind spec) as [st|st]; cbn [tile_view_stride] in *.
  - destruct Hkind as [HoT [HstrT [HoS0 HstrS0]]].
    destruct idxsH as [|iH [|? ?]], idxsS as [|iS [|? ?]]; try discriminate.
    destruct (aff_lookup affH iH) as [eH|] eqn:EH, (aff_lookup affS iS) as [eS|] eqn:ES; try discriminate.
    destruct (aff_eqb (aff_sub eH (aff_t_expr st)) eS) eqn:Eeq; [|discriminate]; injection Hchk as <-.
    pose proof (aff_eqb_sound _ _ Eeq t ivar) as Eev; rewrite aff_eval_sub, aff_eval_t in Eev.
    destruct (HaH iH eH EH) as [EvH _]; destruct (HaS iS eS ES) as [EvS _].
    cbn [lookup_scalars] in HlkH, HlkS; rewrite EvH in HlkH; rewrite EvS in HlkS;
      cbn [bind_execution] in HlkH, HlkS; injection HlkH as <-; injection HlkS as <-.
    rewrite HoS0 in HoS; rewrite HstrS0 in HstrS.
    split.
    + exact (resolve_shifted_flat iw (tse_desc_T e) (tse_desc_S e) st t (aff_eval t ivar eH) (aff_eval t ivar eS) offT offS HoT HstrT HoS HstrS Helem ltac:(lia) HresT HresS).
    + exact (successful_direct_iteration_offset iw (tse_desc_S e) (aff_eval t ivar eS) offS HoS HstrS HresS).
  - destruct Hkind as [HoT HstrM]; destruct (svs_strides_S spec) as [|s0 tail_strs] eqn:Esvs; [contradiction|].
    destruct HstrM as [-> HstrT].
    destruct idxsH as [|rH tailH], idxsS as [|rS tailS]; try discriminate.
    destruct (aff_lookup affH rH) as [eH|] eqn:EH, (aff_lookup affS rS) as [eS|] eqn:ES; try discriminate.
    destruct (aff_eqb (aff_sub eH (aff_t_expr 1)) eS && ids_list_equalb eq_env affH affS tailH tailS) eqn:Eand; [|discriminate].
    apply Bool.andb_true_iff in Eand as [Eeq Etail].
    destruct (lookup_aff_list affS tailS) as [tail_es|] eqn:Etl; [|discriminate].
    destruct (linearize_indices (st :: tail_strs) (eS :: tail_es)) as [l0|] eqn:Elin; [|discriminate]; injection Hchk as <-.
    pose proof (aff_eqb_sound _ _ Eeq t ivar) as Eev; rewrite aff_eval_sub, aff_eval_t in Eev.
    destruct (HaH rH eH EH) as [EvH _]; destruct (HaS rS eS ES) as [EvS HwfS].
    cbn [lookup_scalars] in HlkH, HlkS; rewrite EvH in HlkH; rewrite EvS in HlkS.
    destruct (lookup_scalars envH tailH) as [tH|r| |r|r] eqn:EtH; cbn [bind_execution] in HlkH; try discriminate; injection HlkH as <-.
    destruct (lookup_scalars envS tailS) as [tS|r| |r|r] eqn:EtS; cbn [bind_execution] in HlkS; try discriminate; injection HlkS as <-.
    pose proof (ids_list_equalb_lookup_scalars _ _ _ _ _ _ _ _ _ _ Heq HaH HaS Etail) as HtEq.
    rewrite EtH, EtS in HtEq; injection HtEq as <-.
    split.
    + exact (resolve_shifted_multidim iw (tse_desc_T e) (tse_desc_S e) st tail_strs t (aff_eval t ivar eH) (aff_eval t ivar eS) tH offT offS ltac:(congruence) HstrT HstrS Helem ltac:(lia) HresT HresS).
    + destruct (lookup_aff_list_scalars _ _ _ _ _ _ _ _ HaS Etl EtS) as [_ Hdec].
      unfold resolve_memref_access in HresS; cbn [decode_indices] in HresS.
      rewrite (proj2 (value_wfb_spec _ _) HwfS), Hdec in HresS.
      destruct (indices_check (view_extents (tse_desc_S e)) _); [|discriminate].
      destruct (nonnegative_indexb iw _); [|discriminate]; injection HresS as <-.
      unfold memref_byte_offset; rewrite HoS, HstrS, aff_eval_add, aff_eval_const, (linearize_indices_sound _ _ _ t ivar Elin); cbn; ring.
Qed.

Definition static_for_bounds (iw : index_width) (affH : aff_env) (loH hiH stH : nat)
    : option (Z * Z * Z) :=
  let half := scalar_half iw Index in
  match aff_lookup affH loH, aff_lookup affH hiH, aff_lookup affH stH with
  | Some eLo, Some eHi, Some eSt =>
      match aff_const_value eLo, aff_const_value eHi, aff_const_value eSt with
      | Some L, Some H, Some st =>
          if (0 <=? L) && (L <? half) && (0 <=? H) && (H <? half) && (0 <? st) && (st <? half)
          then Some (L, H, st) else None
      | _, _, _ => None
      end
  | _, _, _ => None
  end.

(** Decidable lockstep scratchpad-demotion body checker:
    - Peels pure affine index arithmetic [ScalarInstruction]s independently on H and S.
    - Matches demoted [Store]/[Load] instructions with shifted index checks
      ([TvFlat] and [TvMultiDim]) and enforces write-before-read coverage.
    - Tracks direct element writes AND lifts unit-step inner-loop writes into
      tile-wide [covered_range]s (handling 1D, 2D row-major, and multi-dim loops).
    - Handles arbitrary nested [For] (with carried [args]/[results]), [If],
      [Floating], [Scalar], [Dim], [GpuIdentity], and non-demoted [Load]/[Store]. *)
Fixpoint check_sp_region (iw : index_width) (max_t : Z)
    (specs : list scratchpad_view_spec)
    (lvl : nat) (bnds : list (nat * (Z * Z)))
    (eq_env : list (nat * nat)) (affH affS : aff_env) (wr : list covered_range)
    (bodyH bodyS : structured_region) {struct bodyH}
    : option (list covered_range) :=
  match bodyH with
  | RegionDo (ScalarInstruction rH opH opsH) nextH =>
      match aff_transfer iw max_t bnds affH opH opsH with
      | Some eH =>
          check_sp_region iw max_t specs lvl bnds eq_env ((rH, eH) :: affH) affS wr nextH bodyS
      | None =>
          (fix go_S (aS : aff_env) (bS : structured_region) {struct bS} : option (list covered_range) :=
             match bS with
             | RegionDo (ScalarInstruction rS opS opsS) nextS =>
                 match aff_transfer iw max_t bnds aS opS opsS with
                 | Some eS => go_S ((rS, eS) :: aS) nextS
                 | None =>
                     if scalar_operation_eqb opH opS && ids_list_equalb eq_env affH aS opsH opsS then
                       check_sp_region iw max_t specs lvl bnds ((rH, rS) :: eq_env) affH aS wr nextH nextS
                     else None
                 end
             | _ => None
             end) affS bodyS
      end
  | RegionEnd kH vsH =>
      (fix go_S (aS : aff_env) (bS : structured_region) {struct bS} : option (list covered_range) :=
         match bS with
         | RegionDo (ScalarInstruction rS opS opsS) nextS =>
             match aff_transfer iw max_t bnds aS opS opsS with
             | Some eS => go_S ((rS, eS) :: aS) nextS
             | None => None
             end
         | RegionEnd kS vsS =>
             if exit_eqb kH kS && ids_list_equalb eq_env affH aS vsH vsS then Some wr else None
         | _ => None
         end) affS bodyS
  | RegionDo iH nextH =>
      (fix go_S (aS : aff_env) (bS : structured_region) {struct bS} : option (list covered_range) :=
         match bS with
         | RegionDo (ScalarInstruction rS opS opsS) nextS =>
             match aff_transfer iw max_t bnds aS opS opsS with
             | Some eS => go_S ((rS, eS) :: aS) nextS
             | None => None
             end
         | RegionDo iS nextS =>
             match iH, iS with
             | FloatingInstruction rH opH opsH, FloatingInstruction rS opS opsS =>
                 if floating_operation_eqb opH opS && ids_list_equalb eq_env affH aS opsH opsS then
                   check_sp_region iw max_t specs lvl bnds ((rH, rS) :: eq_env) affH aS wr nextH nextS
                 else None
             | DimInstruction rH vH dH, DimInstruction rS vS dS =>
                 if ids_equalb eq_env affH aS vH vS && ids_equalb eq_env affH aS dH dS then
                   check_sp_region iw max_t specs lvl bnds ((rH, rS) :: eq_env) affH aS wr nextH nextS
                 else None
             | GpuIdentityInstruction rH opH opsH, GpuIdentityInstruction rS opS opsS =>
                 if gpu_identity_operation_eqb opH opS && ids_list_equalb eq_env affH aS opsH opsS then
                   check_sp_region iw max_t specs lvl bnds ((rH, rS) :: eq_env) affH aS wr nextH nextS
                 else None
             | LoadInstruction rH vH idxsH, LoadInstruction rS vS idxsS =>
                 match find_demoted_spec specs vH with
                 | Some (idx, sp) =>
                     if Nat.eqb vS (svs_view_S sp) then
                       match check_demoted_access eq_env affH aS sp idxsH idxsS with
                       | Some lin =>
                           if check_written_covered max_t bnds wr idx lin then
                             check_sp_region iw max_t specs lvl bnds ((rH, rS) :: eq_env) affH aS wr nextH nextS
                           else None
                       | None => None
                       end
                     else None
                 | None =>
                     if ids_equalb eq_env affH aS vH vS && ids_list_equalb eq_env affH aS idxsH idxsS then
                       check_sp_region iw max_t specs lvl bnds ((rH, rS) :: eq_env) affH aS wr nextH nextS
                     else None
                 end
             | StoreInstruction vH valH idxsH, StoreInstruction vS valS idxsS =>
                 match find_demoted_spec specs vH with
                 | Some (idx, sp) =>
                     if Nat.eqb vS (svs_view_S sp) && ids_equalb eq_env affH aS valH valS then
                       match check_demoted_access eq_env affH aS sp idxsH idxsS with
                       | Some lin =>
                           let cr := {| cr_spec := idx; cr_lo := lin; cr_hi := aff_add lin (aff_const_expr 1) |} in
                           check_sp_region iw max_t specs lvl bnds eq_env affH aS (cr :: wr) nextH nextS
                       | None => None
                       end
                     else None
                 | None =>
                     if ids_equalb eq_env affH aS vH vS &&
                        ids_equalb eq_env affH aS valH valS &&
                        ids_list_equalb eq_env affH aS idxsH idxsS then
                       check_sp_region iw max_t specs lvl bnds eq_env affH aS wr nextH nextS
                     else None
                 end
             | IfInstruction cH resH tysH yH nH, IfInstruction cS resS tysS yS nS =>
                 if ids_equalb eq_env affH aS cH cS &&
                    Nat.eqb (length resH) (length resS) &&
                    runtime_type_list_eqb tysH tysS then
                   match check_sp_region iw max_t specs lvl bnds eq_env affH aS wr yH yS,
                         check_sp_region iw max_t specs lvl bnds eq_env affH aS wr nH nS with
                   | Some _, Some _ =>
                       check_sp_region iw max_t specs lvl bnds (combine resH resS ++ eq_env) affH aS wr nextH nextS
                   | _, _ => None
                   end
                 else None
             | ForInstruction loH hiH stH ivH argsH initH resH tysH bH,
               ForInstruction loS hiS stS ivS argsS initS resS tysS bS =>
                 if ids_equalb eq_env affH aS loH loS &&
                    ids_equalb eq_env affH aS hiH hiS &&
                    ids_equalb eq_env affH aS stH stS &&
                    Nat.eqb (length argsH) (length argsS) &&
                    Nat.eqb (length resH) (length resS) &&
                    runtime_type_list_eqb tysH tysS &&
                    ids_list_equalb eq_env affH aS initH initS then
                   let eq_in := (ivH, ivS) :: combine argsH argsS ++ eq_env in
                   match static_for_bounds iw affH loH hiH stH with
                   | Some (L, H, st) =>
                       match check_sp_region iw max_t specs (S lvl) ((lvl, (L, H - 1)) :: bnds)
                               eq_in ((ivH, aff_var_expr lvl) :: affH) ((ivS, aff_var_expr lvl) :: aS) wr bH bS with
                       | Some wr_body =>
                           let wr_next :=
                             if st =? 1 then wr ++ lift_covered_ranges lvl L H wr_body else wr in
                           check_sp_region iw max_t specs lvl bnds (combine resH resS ++ eq_env) affH aS wr_next nextH nextS
                       | None => None
                       end
                   | None =>
                       match check_sp_region iw max_t specs lvl bnds eq_in affH aS wr bH bS with
                       | Some _ =>
                           check_sp_region iw max_t specs lvl bnds (combine resH resS ++ eq_env) affH aS wr nextH nextS
                       | None => None
                       end
                   end
                 else None
             | _, _ => None
             end
         | _ => None
         end) affS bodyS
  end.

Definition check_scratchpad_body (iw : index_width) (max_t : Z)
    (specs : list scratchpad_view_spec)
    (init_eq : list (nat * nat))
    (init_affH init_affS : aff_env)
    (ivH ivS : nat)
    (bodyH bodyS : structured_region) : bool :=
  match check_sp_region iw max_t specs 0 []
          ((ivH, ivS) :: init_eq)
          ((ivH, aff_t_expr 1) :: init_affH)
          ((ivS, aff_t_expr 1) :: init_affS)
          [] bodyH bodyS with
  | Some _ => true
  | None => false
  end.

Definition views_disjoint_from_demoted (specs : list scratchpad_view_spec)
    (entries : list tile_scratchpad_entry) (envH : runtime_environment)
    (views : list nat) : Prop :=
  forall v, In v views -> find_demoted_spec specs v = None ->
    exists b d,
      envH v = Some b /\
      runtime_view_layout b = Some d /\
      ~ In (view_allocation d) (demoted_allocs entries).

Lemma views_disjoint_from_demoted_preserved : forall specs entries envH locH views,
  existing_bindings_preserved envH locH ->
  views_disjoint_from_demoted specs entries envH views ->
  views_disjoint_from_demoted specs entries locH views.
Proof.
  intros specs entries envH locH views Hpres Hd v Hv Hnd.
  destruct (Hd v Hv Hnd) as [b [d [Eb [El Hnot]]]]; exists b, d; split; [apply Hpres; exact Eb | auto].
Qed.

Lemma views_disjoint_from_demoted_app : forall specs entries envH v1 v2,
  views_disjoint_from_demoted specs entries envH (v1 ++ v2) ->
  views_disjoint_from_demoted specs entries envH v1 /\
  views_disjoint_from_demoted specs entries envH v2.
Proof.
  intros specs entries envH v1 v2 H; split; intros v Hv Hnd; apply H; [apply in_or_app; left | exact Hnd | apply in_or_app; right | exact Hnd]; exact Hv.
Qed.

Fixpoint region_nodes (r : structured_region) : nat :=
  match r with
  | RegionEnd _ _ => 1%nat
  | RegionDo i next => S (instr_nodes i + region_nodes next)
  end
with instr_nodes (i : structured_instruction) : nat :=
  match i with
  | IfInstruction _ _ _ yes no => S (region_nodes yes + region_nodes no)
  | ForInstruction _ _ _ _ _ _ _ _ body => S (region_nodes body)
  | _ => 1%nat
  end.

Lemma check_sp_region_wr_lt_aux : forall n iw max_t specs bodyH lvl bnds eq_env affH affS wr bodyS wr_out,
  (region_nodes bodyH <= n)%nat ->
  aff_env_lt lvl affS ->
  wr_lt lvl wr ->
  check_sp_region iw max_t specs lvl bnds eq_env affH affS wr bodyH bodyS = Some wr_out ->
  wr_lt lvl wr_out.
Proof.
  induction n as [|n IH]; intros iw max_t specs bodyH lvl bnds eq_env affH affS wr bodyS wr_out Hsz HltS Hwr Hchk.
  - destruct bodyH; cbn in Hsz; lia.
  - destruct bodyH as [kH vsH | iH nextH]; cbn [region_nodes] in Hsz.
    + revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn [check_sp_region] in Hchk.
      * destruct (exit_eqb kH kS && ids_list_equalb eq_env affH aS vsH vsS); [injection Hchk as <-; exact Hwr | discriminate].
      * destruct iS; try discriminate.
        destruct (aff_transfer iw max_t bnds aS operation operands) as [eS|] eqn:Etr; [|discriminate].
        eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
    + destruct iH; cbn [check_sp_region instr_nodes] in Hchk, Hsz.
      * (* Scalar *)
        destruct (aff_transfer iw max_t bnds affH operation operands) as [eH|] eqn:EtrH.
        -- eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
        -- revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
           destruct iS; try discriminate.
           destruct (aff_transfer iw max_t bnds aS operation0 operands0) as [eS|] eqn:EtrS.
           ++ eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
           ++ destruct (scalar_operation_eqb operation operation0 && ids_list_equalb eq_env affH aS operands operands0); [|discriminate].
              eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
      * (* Load *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds aS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
        -- destruct (find_demoted_spec specs view) as [[idx sp]|].
           ++ destruct (Nat.eqb view0 (svs_view_S sp)); [|discriminate].
              destruct (check_demoted_access eq_env affH aS sp indices indices0) as [lin|]; [|discriminate].
              destruct (check_written_covered max_t bnds wr idx lin); [|discriminate].
              eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
           ++ destruct (ids_equalb eq_env affH aS view view0 && ids_list_equalb eq_env affH aS indices indices0); [|discriminate].
              eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
      * (* Store *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds aS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
        -- destruct (find_demoted_spec specs view) as [[idx sp]|].
           ++ destruct (Nat.eqb view0 (svs_view_S sp) && ids_equalb eq_env affH aS value value0); [|discriminate].
              destruct (check_demoted_access eq_env affH aS sp indices indices0) as [lin|] eqn:Eacc; [|discriminate].
              pose proof (check_demoted_access_lt lvl _ _ _ _ _ _ _ HltS Eacc) as Hlin.
              eapply IH with (bodyH := nextH); [lia | exact HltS | | exact Hchk].
              constructor; [cbn; split; [exact Hlin | apply aff_lt_add; [exact Hlin | intros ? ? []]] | exact Hwr].
           ++ destruct (ids_equalb eq_env affH aS view view0 && ids_equalb eq_env affH aS value value0 && ids_list_equalb eq_env affH aS indices indices0); [|discriminate].
              eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
      * (* Dim *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds aS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
        -- destruct (ids_equalb eq_env affH aS view view0 && ids_equalb eq_env affH aS dimension dimension0); [|discriminate].
           eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
      * (* Cast *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate; destruct (aff_transfer iw max_t bnds aS operation operands) as [eS|] eqn:EtrS; [|discriminate].
        eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
      * (* SubView *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate; destruct (aff_transfer iw max_t bnds aS operation operands) as [eS|] eqn:EtrS; [|discriminate].
        eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
      * (* GpuIdentity *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds aS operation0 operands0) as [eS|] eqn:EtrS; [|discriminate].
           eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
        -- destruct (gpu_identity_operation_eqb operation operation0 && ids_list_equalb eq_env affH aS operands operands0); [|discriminate].
           eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
      * (* Barrier *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate; destruct (aff_transfer iw max_t bnds aS operation0 operands0) as [eS|] eqn:EtrS; [|discriminate].
        eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
      * (* If *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds aS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
        -- destruct (ids_equalb eq_env affH aS condition condition0 && Nat.eqb (length results) (length results0) && runtime_type_list_eqb types types0); [|discriminate].
           destruct (check_sp_region iw max_t specs lvl bnds eq_env affH aS wr yes yes0); [|discriminate].
           destruct (check_sp_region iw max_t specs lvl bnds eq_env affH aS wr no no0); [|discriminate].
           eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
      * (* For *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds aS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
        -- destruct (ids_equalb eq_env affH aS lower lower0 && ids_equalb eq_env affH aS upper upper0 &&
                    ids_equalb eq_env affH aS step step0 && Nat.eqb (length arguments) (length arguments0) &&
                    Nat.eqb (length results) (length results0) && runtime_type_list_eqb types types0 &&
                    ids_list_equalb eq_env affH aS initial initial0); [|discriminate].
           destruct (static_for_bounds iw affH lower upper step) as [[[L H] st]|].
           ++ destruct (check_sp_region iw max_t specs (S lvl) ((lvl, (L, H - 1)) :: bnds)
                          ((induction, induction0) :: combine arguments arguments0 ++ eq_env)
                          ((induction, aff_var_expr lvl) :: affH)
                          ((induction0, aff_var_expr lvl) :: aS) wr body body0) as [wr_body|] eqn:Eb; [|discriminate].
              assert (Hlt_in : aff_env_lt (S lvl) ((induction0, aff_var_expr lvl) :: aS)).
              { eapply aff_env_lt_cons; [intros k c [Heq|[]]; injection Heq as <- _; lia | eapply aff_env_lt_weaken; [| exact HltS]; lia]. }
              pose proof (IH iw max_t specs body (S lvl) _ _ _ _ _ _ _ ltac:(lia) Hlt_in (wr_lt_weaken lvl (S lvl) wr ltac:(lia) Hwr) Eb) as Hwr_body.
              assert (Hwr_next : wr_lt lvl (if st =? 1 then wr ++ lift_covered_ranges lvl L H wr_body else wr)).
              { destruct (st =? 1); [|exact Hwr].
                unfold wr_lt in *; rewrite Forall_app; split; [exact Hwr | apply lift_covered_ranges_lt; exact Hwr_body]. }
              eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr_next | exact Hchk].
           ++ destruct (check_sp_region iw max_t specs lvl bnds _ affH aS wr body body0); [|discriminate].
              eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
      * (* Floating *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds aS operation0 operands0) as [eS|] eqn:EtrS; [|discriminate].
           eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
        -- destruct (floating_operation_eqb operation operation0 && ids_list_equalb eq_env affH aS operands operands0); [|discriminate].
           eapply IH with (bodyH := nextH); [lia | exact HltS | exact Hwr | exact Hchk].
      * (* Unsupported *)
        revert affS HltS Hchk; induction bodyS as [kS vsS | iS nextS IHs]; intros aS HltS Hchk; cbn in Hchk; [discriminate|].
        destruct iS; try discriminate; destruct (aff_transfer iw max_t bnds aS operation operands) as [eS|] eqn:EtrS; [|discriminate].
        eapply IHs; [eapply aff_env_lt_cons; [eapply aff_transfer_lt; eassumption | exact HltS] | exact Hchk].
Qed.

Lemma check_sp_region_wr_lt : forall iw max_t specs bodyH lvl bnds eq_env affH affS wr bodyS wr_out,
  aff_env_lt lvl affS ->
  wr_lt lvl wr ->
  check_sp_region iw max_t specs lvl bnds eq_env affH affS wr bodyH bodyS = Some wr_out ->
  wr_lt lvl wr_out.
Proof.
  intros; eapply check_sp_region_wr_lt_aux; [apply le_n | eassumption | eassumption | eassumption].
Qed.

(** Lockstep loop simulation helpers for [ForInstruction] (plain & unit-step range-lifting). *)
Lemma run_typed_for_sp_sim_plain :
  forall fuelH fuelS iw types entries t (bodyH bodyS : typed_loop_body runtime_binding)
         cur upper step carried w0 mH mS outH finH outS finS,
    0 < step ->
    scratchpad_tile_mem_rel entries t w0 mH mS ->
    (forall j vs w cH cS vsH cH' vsS cS',
       cur <= j < upper ->
       (forall id off, w0 id off -> w id off) ->
       scratchpad_tile_mem_rel entries t w cH cS ->
       bodyH j vs cH = Returned (vsH, cH') ->
       bodyS j vs cS = Returned (vsS, cS') ->
       vsH = vsS /\ exists w',
         (forall id off, w id off -> w' id off) /\
         scratchpad_tile_mem_rel entries t w' cH' cS') ->
    run_typed_for fuelH iw (runtime_arguments_check iw types) bodyH cur upper step carried mH = Returned (outH, finH) ->
    run_typed_for fuelS iw (runtime_arguments_check iw types) bodyS cur upper step carried mS = Returned (outS, finS) ->
    outH = outS /\ exists w',
      (forall id off, w0 id off -> w' id off) /\
      scratchpad_tile_mem_rel entries t w' finH finS.
Proof.
  induction fuelH as [|fuelH IH]; intros fuelS iw types entries t bodyH bodyS cur upper step carried w0 mH mS outH finH outS finS
    Hst Hrel Hbody E1 E2; cbn [run_typed_for] in E1; destruct (cur <? upper) eqn:Elt; try discriminate.
  - rewrite (run_typed_for_zero_iterations _ _ fuelS iw bodyS cur upper step carried mS (proj1 (Z.ltb_ge _ _) Elt)) in E2.
    injection E1 as <- <-; injection E2 as <- <-; split; [reflexivity | exists w0; auto].
  - destruct fuelS as [|fuelS]; cbn [run_typed_for] in E2; rewrite Elt in E2; [discriminate|].
    destruct (signed_index_rangeb iw (cur + step)); [|discriminate].
    unfold check_typed_region_result in E1, E2.
    destruct (bodyH cur carried mH) as [[vsH midH]|r| |r|r] eqn:EbH; cbn [bind_execution] in E1; try discriminate.
    destruct (bodyS cur carried mS) as [[vsS midS]|r| |r|r] eqn:EbS; cbn [bind_execution] in E2; try discriminate.
    destruct (Hbody cur carried w0 mH mS vsH midH vsS midS ltac:(apply Z.ltb_lt in Elt; lia) (fun _ _ H => H) Hrel EbH EbS)
      as [<- [w1 [Hmono1 Hrel1]]].
    destruct (runtime_arguments_check iw types vsH); cbn [bind_execution] in E1, E2; [|discriminate].
    destruct (IH fuelS iw types entries t bodyH bodyS (cur + step) upper step vsH w1 midH midS outH finH outS finS
                Hst Hrel1
                (fun j vs w cH cS v1 c1 v2 c2 Hrng Hm => Hbody j vs w cH cS v1 c1 v2 c2 ltac:(lia) (fun id off H => Hm id off (Hmono1 id off H)))
                E1 E2) as [<- [w2 [Hmono2 Hrel2]]].
    split; [reflexivity | exists w2; split; [intros id off H; apply Hmono2, Hmono1; exact H | exact Hrel2]].
  - rewrite (run_typed_for_zero_iterations _ _ fuelS iw bodyS cur upper step carried mS (proj1 (Z.ltb_ge _ _) Elt)) in E2.
    injection E1 as <- <-; injection E2 as <- <-; split; [reflexivity | exists w0; auto].
Qed.

Definition update_ivar (ivar : nat -> Z) (lvl : nat) (j : Z) : nat -> Z :=
  fun k => if Nat.eqb k lvl then j else ivar k.

Definition lifted_progress (entries : list tile_scratchpad_entry) (t : Z)
    (ivar : nat -> Z) (lvl : nat) (L cur : Z)
    (wr_body : list covered_range) (w : nat -> Z -> Prop) : Prop :=
  forall r r',
    In r wr_body ->
    lift_covered_range lvl L cur r = Some r' ->
    covered_range_models entries t ivar w r'.

Lemma lifted_progress_init : forall entries t ivar lvl L wr_body w,
  lifted_progress entries t ivar lvl L L wr_body w.
Proof.
  intros entries t ivar lvl L wr_body w r r' _ Hlift e He off Ho.
  unfold lift_covered_range in Hlift; destruct (aff_split_var lvl (cr_lo r)) as [c base].
  destruct ((0 <? c) && aff_eqb (cr_hi r) (aff_add (cr_lo r) (aff_const_expr c))); [|discriminate].
  injection Hlift as <-; cbn in Ho; lia.
Qed.

Lemma lifted_progress_empty : forall entries t ivar lvl L H wr_body w,
  H <= L -> lifted_progress entries t ivar lvl L H wr_body w.
Proof.
  intros entries t ivar lvl L H wr_body w Hle r r' _ Hlift e He off Ho.
  unfold lift_covered_range in Hlift; destruct (aff_split_var lvl (cr_lo r)) as [c base].
  destruct ((0 <? c) && aff_eqb (cr_hi r) (aff_add (cr_lo r) (aff_const_expr c))) eqn:Ec; [|discriminate].
  apply Bool.andb_true_iff in Ec as [Hc _]; apply Z.ltb_lt in Hc.
  injection Hlift as <-; cbn [cr_lo cr_hi cr_spec] in Ho; rewrite !aff_eval_add, !aff_eval_const in Ho.
  pose proof (storage_bytes_positive (view_element (tse_desc_S e))) as HB.
  assert (Hcl : c * H <= c * L) by nia; nia.
Qed.

Lemma lifted_progress_step : forall entries t ivar lvl L cur wr_body w w',
  wr_lt (S lvl) wr_body ->
  (forall id off, w id off -> w' id off) ->
  lifted_progress entries t ivar lvl L cur wr_body w ->
  covered_ranges_models entries t (update_ivar ivar lvl cur) w' wr_body ->
  lifted_progress entries t ivar lvl L (cur + 1) wr_body w'.
Proof.
  intros entries t ivar lvl L cur wr_body w w' Hwlt Hmono Hprog Hcov r r' Hin Hlift e He off Ho.
  unfold lift_covered_range in Hlift; destruct (aff_split_var lvl (cr_lo r)) as [c base] eqn:Esp.
  destruct ((0 <? c) && aff_eqb (cr_hi r) (aff_add (cr_lo r) (aff_const_expr c))) eqn:Ec; [|discriminate].
  injection Hlift as <-; cbn [cr_spec cr_lo cr_hi] in *.
  apply Bool.andb_true_iff in Ec as [Hc Hhi_eq]; apply Z.ltb_lt in Hc.
  set (B := Z.of_nat (storage_bytes (view_element (tse_desc_S e)))) in *.
  rewrite !aff_eval_add, !aff_eval_const in Ho.
  destruct (Z_lt_ge_dec off (B * (aff_eval t ivar base + c * cur))) as [Hlt | Hge].
  - apply Hmono; eapply (Hprog r {| cr_spec := cr_spec r; cr_lo := aff_add base (aff_const_expr (c * L)); cr_hi := aff_add base (aff_const_expr (c * cur)) |} Hin).
    + unfold lift_covered_range; rewrite Esp, (proj2 (Z.ltb_lt _ _) Hc), Hhi_eq; reflexivity.
    + exact He.
    + cbn [cr_lo cr_hi cr_spec]; rewrite !aff_eval_add, !aff_eval_const; unfold B in *; lia.
  - unfold covered_ranges_models, wr_lt in Hcov, Hwlt; rewrite Forall_forall in Hcov, Hwlt.
    pose proof (Hcov r Hin e He off) as Hcov_r; apply Hcov_r.
    pose proof (aff_split_var_lt lvl (cr_lo r) (proj1 (Hwlt r Hin))) as Hblt; rewrite Esp in Hblt; cbn in Hblt.
    pose proof (aff_split_var_sound lvl (cr_lo r) t (update_ivar ivar lvl cur)) as Hsp; rewrite Esp in Hsp.
    pose proof (aff_eqb_sound _ _ Hhi_eq t (update_ivar ivar lvl cur)) as Hhiev.
    rewrite aff_eval_add, aff_eval_const in Hhiev.
    assert (Hext : aff_eval t (update_ivar ivar lvl cur) base = aff_eval t ivar base).
    { eapply aff_eval_ext_lt; [exact Hblt | intros k Hk; unfold update_ivar; destruct (Nat.eqb k lvl) eqn:Ek; [apply Nat.eqb_eq in Ek; lia | reflexivity]]. }
    assert (Hu : update_ivar ivar lvl cur lvl = cur) by (unfold update_ivar; rewrite Nat.eqb_refl; reflexivity).
    rewrite Hext, Hu in Hsp.
    assert (Hcc : c * (cur + 1) = c * cur + c) by ring.
    rewrite Hcc in Ho; unfold B in *; lia.
Qed.

Lemma run_typed_for_sp_sim_lifted :
  forall fuelH fuelS iw types entries t ivar lvl L cur upper wr_body
         (bodyH bodyS : typed_loop_body runtime_binding)
         carried w0 mH mS outH finH outS finS,
    wr_lt (S lvl) wr_body ->
    L <= cur ->
    cur <= upper ->
    scratchpad_tile_mem_rel entries t w0 mH mS ->
    lifted_progress entries t ivar lvl L cur wr_body w0 ->
    (forall j vs w cH cS vsH cH' vsS cS',
       L <= j < upper ->
       (forall id off, w0 id off -> w id off) ->
       scratchpad_tile_mem_rel entries t w cH cS ->
       bodyH j vs cH = Returned (vsH, cH') ->
       bodyS j vs cS = Returned (vsS, cS') ->
       vsH = vsS /\ exists w',
         (forall id off, w id off -> w' id off) /\
         scratchpad_tile_mem_rel entries t w' cH' cS' /\
         covered_ranges_models entries t (update_ivar ivar lvl j) w' wr_body) ->
    run_typed_for fuelH iw (runtime_arguments_check iw types) bodyH cur upper 1 carried mH = Returned (outH, finH) ->
    run_typed_for fuelS iw (runtime_arguments_check iw types) bodyS cur upper 1 carried mS = Returned (outS, finS) ->
    outH = outS /\ exists w',
      (forall id off, w0 id off -> w' id off) /\
      scratchpad_tile_mem_rel entries t w' finH finS /\
      lifted_progress entries t ivar lvl L upper wr_body w'.
Proof.
  induction fuelH as [|fuelH IH]; intros fuelS iw types entries t ivar lvl L cur upper wr_body bodyH bodyS
    carried w0 mH mS outH finH outS finS Hwlt HL Hcur Hrel Hprog Hbody E1 E2;
    cbn [run_typed_for] in E1; destruct (cur <? upper) eqn:Elt; try discriminate.
  - apply Z.ltb_ge in Elt; assert (Heq : cur = upper) by lia; subst cur.
    rewrite (run_typed_for_zero_iterations _ _ fuelS iw bodyS upper upper 1 carried mS ltac:(lia)) in E2.
    injection E1 as <- <-; injection E2 as <- <-; split; [reflexivity | exists w0; split; [intros ? ? H; exact H | split; [exact Hrel | exact Hprog]]].
  - destruct fuelS as [|fuelS]; cbn [run_typed_for] in E2; rewrite Elt in E2; [discriminate|].
    destruct (signed_index_rangeb iw (cur + 1)); [|discriminate].
    unfold check_typed_region_result in E1, E2.
    destruct (bodyH cur carried mH) as [[vsH midH]|r| |r|r] eqn:EbH; cbn [bind_execution] in E1; try discriminate.
    destruct (bodyS cur carried mS) as [[vsS midS]|r| |r|r] eqn:EbS; cbn [bind_execution] in E2; try discriminate.
    apply Z.ltb_lt in Elt.
    destruct (Hbody cur carried w0 mH mS vsH midH vsS midS ltac:(lia) (fun _ _ H => H) Hrel EbH EbS)
      as [<- [w1 [Hmono1 [Hrel1 Hcov1]]]].
    destruct (runtime_arguments_check iw types vsH); cbn [bind_execution] in E1, E2; [|discriminate].
    pose proof (lifted_progress_step entries t ivar lvl L cur wr_body w0 w1 Hwlt Hmono1 Hprog Hcov1) as Hprog1.
    destruct (IH fuelS iw types entries t ivar lvl L (cur + 1) upper wr_body bodyH bodyS vsH w1 midH midS outH finH outS finS
                Hwlt ltac:(lia) ltac:(lia) Hrel1 Hprog1
                (fun j vs w cH cS v1 c1 v2 c2 Hrng Hm => Hbody j vs w cH cS v1 c1 v2 c2 Hrng (fun id off H => Hm id off (Hmono1 id off H)))
                E1 E2) as [<- [w2 [Hmono2 [Hrel2 Hprog2]]]].
    split; [reflexivity | exists w2; split; [intros id off H; apply Hmono2, Hmono1; exact H | split; [exact Hrel2 | exact Hprog2]]].
  - apply Z.ltb_ge in Elt; assert (Heq : cur = upper) by lia; subst cur.
    rewrite (run_typed_for_zero_iterations _ _ fuelS iw bodyS upper upper 1 carried mS ltac:(lia)) in E2.
    injection E1 as <- <-; injection E2 as <- <-; split; [reflexivity | exists w0; split; [intros ? ? H; exact H | split; [exact Hrel | exact Hprog]]].
Qed.

Lemma lifted_progress_to_covered_ranges : forall entries t ivar lvl L H wr_body w,
  lifted_progress entries t ivar lvl L H wr_body w ->
  covered_ranges_models entries t ivar w (lift_covered_ranges lvl L H wr_body).
Proof.
  intros entries t ivar lvl L H wr_body w Hprog.
  unfold covered_ranges_models, lift_covered_ranges; rewrite Forall_forall; intros r' Hin.
  apply in_flat_map in Hin as [r [Hr Hlift]].
  destruct (lift_covered_range lvl L H r) as [r0|] eqn:El; cbn in Hlift; [|contradiction].
  destruct Hlift as [<- | []]; eapply Hprog; eassumption.
Qed.

(** Extract [resolve_memref_access] offset from a successful [eval_runtime_memref_load]. *)
Lemma runtime_load_resolve_offset : forall iw cfg ctx m b d args val,
  runtime_view_layout b = Some d ->
  eval_runtime_memref_load iw cfg ctx m b args = Returned val ->
  exists off, resolve_memref_access iw d args = Returned off.
Proof.
  intros iw cfg ctx m b d args val Hlay Hld.
  rewrite runtime_load_erasure_equation, Hlay in Hld.
  destruct (runtime_view_check b); [|discriminate].
  unfold eval_memref_load in Hld.
  destruct (admit_descriptor iw cfg m d) as [[]|r| |r|r]; cbn [bind_execution] in Hld; try discriminate.
  destruct (resolve_memref_access iw d args) as [off|r| |r|r] eqn:Eoff; cbn [bind_execution] in Hld; try discriminate.
  exists off; reflexivity.
Qed.

(** Main soundness theorem for the constructive decidable scratchpad checker [check_sp_region]. *)
Theorem check_sp_region_sound :
  forall n iw cfg context max_t specs entries t,
    check_execution_context iw context = Returned tt ->
    0 <= t <= max_t ->
    NoDup (map (fun x => view_allocation (tse_desc_T x)) entries) ->
    NoDup (map (fun x => view_allocation (tse_desc_S x)) entries) ->
    forall fuelH fuelS lvl bnds ivar eq_env affH affS wr
           expected types bodyH bodyS envH envS w0 mH mS vsH finH vsS finS wr_out,
      (fuelH + fuelS <= n)%nat ->
      iv_bounds_lt lvl bnds ->
      iv_bounds_models bnds ivar ->
      aff_env_lt lvl affH ->
      aff_env_lt lvl affS ->
      wr_lt lvl wr ->
      eq_env_models eq_env envH envS ->
      aff_env_models iw t ivar affH envH ->
      aff_env_models iw t ivar affS envS ->
      Forall2 (entry_matches_spec envH envS) specs entries ->
      views_disjoint_from_demoted specs entries envH (region_load_views bodyH ++ region_store_views bodyH) ->
      scratchpad_tile_mem_rel entries t w0 mH mS ->
      covered_ranges_models entries t ivar w0 wr ->
      check_sp_region iw max_t specs lvl bnds eq_env affH affS wr bodyH bodyS = Some wr_out ->
      eval_region_in_context fuelH iw cfg context expected types bodyH envH mH = Returned (vsH, finH) ->
      eval_region_in_context fuelS iw cfg context expected types bodyS envS mS = Returned (vsS, finS) ->
      vsH = vsS /\
      exists w',
        (forall id off, w0 id off -> w' id off) /\
        scratchpad_tile_mem_rel entries t w' finH finS /\
        covered_ranges_models entries t ivar w' wr_out.
Proof.
  induction n as [|n IH];
    intros iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
      fuelH fuelS lvl bnds ivar eq_env affH affS wr expected types bodyH bodyS envH envS
      w0 mH mS vsH finH vsS finS wr_out Hfuel Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt Heq_m HaH_m HaS_m
      Hspecs Hdisj Hrel Hcov Hchk ErunH ErunS.
  - destruct fuelH, fuelS; try lia; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; discriminate.
  - destruct bodyH as [kH idsH | iH nextH].
    + (* bodyH = RegionEnd kH idsH *)
      destruct bodyS as [kS idsS | iS nextS].
      * cbn [check_sp_region] in Hchk.
        destruct (exit_eqb kH kS && ids_list_equalb eq_env affH affS idsH idsS) eqn:Eend; [|discriminate].
        injection Hchk as <-.
        apply Bool.andb_true_iff in Eend as [Hk Hids].
        destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
        destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
        destruct (exit_eqb kH expected); [|discriminate].
        destruct (exit_eqb kS expected); [|discriminate].
        unfold check_runtime_region_result, check_typed_region_result in ErunH, ErunS.
        rewrite (ids_list_equalb_lookup_bindings _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hids) in ErunH.
        destruct (lookup_bindings envS idsS) as [bs|r| |r|r]; cbn [bind_execution] in ErunH, ErunS; try discriminate.
        destruct (runtime_arguments_check iw types bs); [|discriminate].
        injection ErunH as <- <-; injection ErunS as <- <-.
        split; [reflexivity | exists w0; split; [intros ? ? H; exact H | split; [exact Hrel | exact Hcov]]].
      * (* Peel S ScalarInstruction before RegionEnd *)
        cbn [check_sp_region] in Hchk; destruct iS; try discriminate.
        destruct (aff_transfer iw max_t bnds affS operation operands) as [eS|] eqn:EtrS; [|discriminate].
        destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
        destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                    (ScalarInstruction result operation operands) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
          cbn [bind_execution] in ErunS; try discriminate.
        destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
        eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                  fuelH fS' lvl bnds ivar eq_env affH ((result, eS) :: affS) wr
                  expected types (RegionEnd kH idsH) nextS envH locS w0 mH mS vsH finH vsS finS wr_out
                  ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
        -- eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
        -- eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
        -- eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
    + (* bodyH = RegionDo iH nextH *)
      (* First handle Peel H for aff_transfer-able ScalarInstruction *)
      destruct iH; cbn [check_sp_region] in Hchk.
      * (* iH = ScalarInstruction *)
        destruct (aff_transfer iw max_t bnds affH operation operands) as [eH|] eqn:EtrH.
        -- destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fH' (eval_region_in_context fH' iw cfg context)
                       (ScalarInstruction result operation operands) envH mH) as [[locH midH]|r| |r|r] eqn:EsH;
             cbn [bind_execution] in ErunH; try discriminate.
           destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaH_m EtrH EsH) as [-> [HpH HaH']].
           cbn [region_load_views instruction_load_views region_store_views instruction_store_views app] in Hdisj.
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fH' fuelS lvl bnds ivar eq_env ((result, eH) :: affH) affS wr
                     expected types nextH bodyS locH envS w0 mH mS vsH finH vsS finS wr_out
                     ltac:(lia) Hb_lt Hb_m); try assumption.
           ++ eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaH_lt | exact EtrH] | exact HaH_lt].
           ++ eapply eq_env_models_preserved; [exact HpH | intros ? ? E; exact E | exact Heq_m].
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [exact HpH | intros ? ? E; exact E | exact Hsp].
           ++ eapply views_disjoint_from_demoted_preserved; [exact HpH | exact Hdisj].
        -- (* Non-affine ScalarInstruction on H: match or peel S *)
           destruct bodyS as [kS idsS | iS nextS]; [discriminate|].
           destruct iS; try discriminate.
           destruct (aff_transfer iw max_t bnds affS operation0 operands0) as [eS|] eqn:EtrS.
           ++ destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
              destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                          (ScalarInstruction result0 operation0 operands0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
                cbn [bind_execution] in ErunS; try discriminate.
              destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
              eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                        fuelH fS' lvl bnds ivar eq_env affH ((result0, eS) :: affS) wr
                        expected types (RegionDo (ScalarInstruction result operation operands) nextH) nextS envH locS
                        w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
              ** eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
              ** eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
              ** eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
              ** cbn [check_sp_region]; rewrite EtrH; exact Hchk.
           ++ destruct (scalar_operation_eqb operation operation0 && ids_list_equalb eq_env affH affS operands operands0) eqn:Em; [|discriminate].
              apply Bool.andb_true_iff in Em as [Hop Hops]; apply scalar_operation_eqb_sound in Hop; subst operation0.
              destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
              destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
              destruct (eval_instruction_in_context iw cfg context fH' (eval_region_in_context fH' iw cfg context)
                          (ScalarInstruction result operation operands) envH mH) as [[locH midH]|r| |r|r] eqn:EsH;
                cbn [bind_execution] in ErunH; try discriminate.
              destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                          (ScalarInstruction result0 operation operands0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
                cbn [bind_execution] in ErunS; try discriminate.
              unfold eval_instruction_in_context in EsH, EsS; rewrite Hctx in EsH, EsS; cbn [bind_execution] in EsH, EsS.
              rewrite (ids_list_equalb_lookup_scalars _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hops) in EsH.
              destruct (lookup_scalars envS operands0) as [args|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
              destruct (eval_scalar iw operation args) as [val|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
              destruct (bind_fresh envH result (ScalarBinding val)) as [lH|r| |r|r] eqn:EbH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
              destruct (bind_fresh envS result0 (ScalarBinding val)) as [lS|r| |r|r] eqn:EbS; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
              pose proof (bind_fresh_preserves_existing _ _ _ _ EbH) as HpH.
              pose proof (bind_fresh_preserves_existing _ _ _ _ EbS) as HpS.
              cbn [region_load_views instruction_load_views region_store_views instruction_store_views app] in Hdisj.
              eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                        fH' fS' lvl bnds ivar ((result, result0) :: eq_env) affH affS wr
                        expected types nextH nextS lH lS w0 mH mS vsH finH vsS finS wr_out
                        ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt); try assumption.
              ** eapply eq_env_models_cons; [eapply bind_fresh_lookup; exact EbH | eapply bind_fresh_lookup; exact EbS | eapply eq_env_models_preserved; eassumption].
              ** eapply aff_env_models_preserved; eassumption.
              ** eapply aff_env_models_preserved; eassumption.
              ** eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption.
              ** eapply views_disjoint_from_demoted_preserved; eassumption.
      * (* iH = LoadInstruction *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|].
        destruct iS; try discriminate.
        -- (* Peel S ScalarInstruction *)
           destruct (aff_transfer iw max_t bnds affS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (ScalarInstruction result0 operation operands) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fuelH fS' lvl bnds ivar eq_env affH ((result0, eS) :: affS) wr
                     expected types (RegionDo (LoadInstruction result view indices) nextH) nextS envH locS
                     w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
           ++ eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
           ++ eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
        -- (* Lockstep LoadInstruction *)
           destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fH' (eval_region_in_context fH' iw cfg context)
                       (LoadInstruction result view indices) envH mH) as [[locH midH]|r| |r|r] eqn:EsH;
             cbn [bind_execution] in ErunH; try discriminate.
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (LoadInstruction result0 view0 indices0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           unfold eval_instruction_in_context in EsH, EsS; rewrite Hctx in EsH, EsS; cbn [bind_execution] in EsH, EsS.
           assert (Hdisj_next : views_disjoint_from_demoted specs entries envH (region_load_views nextH ++ region_store_views nextH)).
           { intros v Hv Hnd; apply Hdisj; [|exact Hnd].
             cbn [region_load_views instruction_load_views region_store_views instruction_store_views];
               apply in_app_or in Hv as [Hv | Hv]; apply in_or_app; [left; right; exact Hv | right; exact Hv]. }
           destruct (find_demoted_spec specs view) as [[idx sp]|] eqn:Efind.
           ++ (* Demoted Load *)
              destruct (Nat.eqb view0 (svs_view_S sp)) eqn:EvS; [|discriminate]; apply Nat.eqb_eq in EvS; subst view0.
              destruct (check_demoted_access eq_env affH affS sp indices indices0) as [lin|] eqn:Eacc; [|discriminate].
              destruct (check_written_covered max_t bnds wr idx lin) eqn:Ecov; [|discriminate].
              destruct (find_demoted_spec_sound _ _ _ _ Efind) as [Hnth_sp Hin_vH].
              destruct (Forall2_nth_error_l _ _ _ _ _ Hspecs Hnth_sp) as [e [Hnth_e Hms]].
              destruct Hms as [Hms1 [Hms2 [Hms3 [Hms4 [Hms5 [Hms6 [Hms7 [bS [EbS [ElS HforH]]]]]]]]]].
              rewrite Forall_forall in HforH; destruct (HforH view Hin_vH) as [bT [EbT [ElT Hkind]]].
              rewrite (lookup_runtime_view_layout envH view bT (tse_desc_T e) EbT ElT) in EsH.
              rewrite (lookup_runtime_view_layout envS (svs_view_S sp) bS (tse_desc_S e) EbS ElS) in EsS.
              cbn [bind_execution] in EsH, EsS.
              destruct (lookup_scalars envH indices) as [argsH|r| |r|r] eqn:EaH; cbn [bind_execution] in EsH; try discriminate.
              destruct (lookup_scalars envS indices0) as [argsS|r| |r|r] eqn:EaS; cbn [bind_execution] in EsS; try discriminate.
              destruct (eval_runtime_memref_load iw cfg (execution_access_context context) mH bT argsH) as [valH|r| |r|r] eqn:EldH; cbn [bind_execution] in EsH; try discriminate.
              destruct (eval_runtime_memref_load iw cfg (execution_access_context context) mS bS argsS) as [valS|r| |r|r] eqn:EldS; cbn [bind_execution] in EsS; try discriminate.
              destruct (runtime_load_resolve_offset _ _ _ _ _ _ _ _ ElT EldH) as [offT HoffT].
              destruct (runtime_load_resolve_offset _ _ _ _ _ _ _ _ ElS EldS) as [offS HoffS].
              assert (Hms_full : entry_matches_spec envH envS sp e) by (repeat split; try assumption; exists bS; repeat split; try assumption; rewrite Forall_forall; exact HforH).
              destruct (check_demoted_access_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hms_full Eacc EaH EaS HoffT HoffS) as [Hshift HoffS_eq].
              assert (Hval_eq : valH = valS).
              { eapply scratchpad_demoted_load_step; [eapply nth_error_In; exact Hnth_e | exact ElT | exact ElS | exact Hkind | exact HoffT | exact HoffS | exact Hshift | exact Hrel | | exact EldH | exact EldS].
                rewrite HoffS_eq; eapply check_written_covered_sound; eassumption. }
              subst valS.
              destruct (bind_fresh envH result valH) as [lH|r| |r|r] eqn:EbH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
              destruct (bind_fresh envS result0 valH) as [lS|r| |r|r] eqn:EbS'; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
              pose proof (bind_fresh_preserves_existing _ _ _ _ EbH) as HpH.
              pose proof (bind_fresh_preserves_existing _ _ _ _ EbS') as HpS.
              eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                        fH' fS' lvl bnds ivar ((result, result0) :: eq_env) affH affS wr
                        expected types nextH nextS lH lS w0 mH mS vsH finH vsS finS wr_out
                        ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt); try assumption.
              ** eapply eq_env_models_cons; [eapply bind_fresh_lookup; exact EbH | eapply bind_fresh_lookup; exact EbS' | eapply eq_env_models_preserved; eassumption].
              ** eapply aff_env_models_preserved; eassumption.
              ** eapply aff_env_models_preserved; eassumption.
              ** eapply Forall2_impl; [|exact Hspecs]; intros sp' e' Hsp'; eapply entry_matches_spec_preserved; eassumption.
              ** eapply views_disjoint_from_demoted_preserved; eassumption.
           ++ (* Non-demoted Load *)
              destruct (ids_equalb eq_env affH affS view view0 && ids_list_equalb eq_env affH affS indices indices0) eqn:Em; [|discriminate].
              apply Bool.andb_true_iff in Em as [Hv Hidxs].
              destruct (Hdisj view ltac:(cbn; left; reflexivity) Efind) as [b [d [Eb [El Hnot]]]].
              destruct (ids_equalb_sound _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hv) as [b' [EbH EbS]].
              rewrite Eb in EbH; injection EbH as <-.
              rewrite (lookup_runtime_view_layout envH view b d Eb El) in EsH.
              rewrite (lookup_runtime_view_layout envS view0 b d EbS El) in EsS.
              cbn [bind_execution] in EsH, EsS.
              rewrite (ids_list_equalb_lookup_scalars _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hidxs) in EsH.
              destruct (lookup_scalars envS indices0) as [args|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
              rewrite (runtime_load_agree iw cfg (execution_access_context context) mH mS b d args El (proj1 Hrel _ Hnot)) in EsH.
              destruct (eval_runtime_memref_load iw cfg (execution_access_context context) mS b args) as [val|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
              destruct (bind_fresh envH result val) as [lH|r| |r|r] eqn:EbH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
              destruct (bind_fresh envS result0 val) as [lS|r| |r|r] eqn:EbS'; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
              pose proof (bind_fresh_preserves_existing _ _ _ _ EbH) as HpH.
              pose proof (bind_fresh_preserves_existing _ _ _ _ EbS') as HpS.
              eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                        fH' fS' lvl bnds ivar ((result, result0) :: eq_env) affH affS wr
                        expected types nextH nextS lH lS w0 mH mS vsH finH vsS finS wr_out
                        ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt); try assumption.
              ** eapply eq_env_models_cons; [eapply bind_fresh_lookup; exact EbH | eapply bind_fresh_lookup; exact EbS' | eapply eq_env_models_preserved; eassumption].
              ** eapply aff_env_models_preserved; eassumption.
              ** eapply aff_env_models_preserved; eassumption.
              ** eapply Forall2_impl; [|exact Hspecs]; intros sp' e' Hsp'; eapply entry_matches_spec_preserved; eassumption.
              ** eapply views_disjoint_from_demoted_preserved; eassumption.
      * (* iH = StoreInstruction *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|].
        destruct iS; try discriminate.
        -- (* Peel S ScalarInstruction *)
           destruct (aff_transfer iw max_t bnds affS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (ScalarInstruction result operation operands) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fuelH fS' lvl bnds ivar eq_env affH ((result, eS) :: affS) wr
                     expected types (RegionDo (StoreInstruction view value indices) nextH) nextS envH locS
                     w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
           ++ eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
           ++ eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
        -- (* Lockstep StoreInstruction *)
           destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fH' (eval_region_in_context fH' iw cfg context)
                       (StoreInstruction view value indices) envH mH) as [[locH midH]|r| |r|r] eqn:EsH;
             cbn [bind_execution] in ErunH; try discriminate.
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (StoreInstruction view0 value0 indices0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           unfold eval_instruction_in_context in EsH, EsS; rewrite Hctx in EsH, EsS; cbn [bind_execution] in EsH, EsS.
           assert (Hdisj_next : views_disjoint_from_demoted specs entries envH (region_load_views nextH ++ region_store_views nextH)).
           { intros v Hv Hnd; apply Hdisj; [|exact Hnd].
             cbn [region_load_views instruction_load_views region_store_views instruction_store_views];
               apply in_app_or in Hv as [Hv | Hv]; apply in_or_app; [left; exact Hv | right; right; exact Hv]. }
           destruct (find_demoted_spec specs view) as [[idx sp]|] eqn:Efind.
           ++ (* Demoted Store *)
              destruct (Nat.eqb view0 (svs_view_S sp) && ids_equalb eq_env affH affS value value0) eqn:Em; [|discriminate].
              apply Bool.andb_true_iff in Em as [EvS Hval]; apply Nat.eqb_eq in EvS; subst view0.
              destruct (check_demoted_access eq_env affH affS sp indices indices0) as [lin|] eqn:Eacc; [|discriminate].
              destruct (find_demoted_spec_sound _ _ _ _ Efind) as [Hnth_sp Hin_vH].
              destruct (Forall2_nth_error_l _ _ _ _ _ Hspecs Hnth_sp) as [e [Hnth_e Hms]].
              destruct Hms as [Hms1 [Hms2 [Hms3 [Hms4 [Hms5 [Hms6 [Hms7 [bS [EbS [ElS HforH]]]]]]]]]].
              rewrite Forall_forall in HforH; destruct (HforH view Hin_vH) as [bT [EbT [ElT Hkind]]].
              rewrite (lookup_runtime_view_layout envH view bT (tse_desc_T e) EbT ElT) in EsH.
              rewrite (lookup_runtime_view_layout envS (svs_view_S sp) bS (tse_desc_S e) EbS ElS) in EsS.
              cbn [bind_execution] in EsH, EsS.
              rewrite (ids_equalb_lookup_binding _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hval) in EsH.
              destruct (lookup_binding envS value0) as [val|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
              destruct (lookup_scalars envH indices) as [argsH|r| |r|r] eqn:EaH; cbn [bind_execution] in EsH; try discriminate.
              destruct (lookup_scalars envS indices0) as [argsS|r| |r|r] eqn:EaS; cbn [bind_execution] in EsS; try discriminate.
              destruct (eval_runtime_memref_store iw cfg (execution_access_context context) mH bT argsH val) as [stH|r| |r|r] eqn:EstH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
              destruct (eval_runtime_memref_store iw cfg (execution_access_context context) mS bS argsS val) as [stS|r| |r|r] eqn:EstS; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
              destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ ElT EstH) as [offT [_ [_ [_ [HoffT _]]]]].
              destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ ElS EstS) as [offS [_ [_ [_ [HoffS _]]]]].
              assert (Hms_full : entry_matches_spec envH envS sp e) by (repeat split; try assumption; exists bS; repeat split; try assumption; rewrite Forall_forall; exact HforH).
              destruct (check_demoted_access_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hms_full Eacc EaH EaS HoffT HoffS) as [Hshift HoffS_eq].
              set (w1 := fun id off => w0 id off \/ (id = view_allocation (tse_desc_S e) /\ offS <= off < offS + Z.of_nat (storage_bytes (view_element (tse_desc_S e))))).
              pose proof (scratchpad_demoted_store_step iw cfg (execution_access_context context) entries idx e t w0 mH mS bT bS argsH argsS val stH stS offT offS
                            Hnth_e HdupT HdupS ElT ElS Hkind HoffT HoffS Hshift Hrel EstH EstS) as Hrel1.
              set (cr := {| cr_spec := idx; cr_lo := lin; cr_hi := aff_add lin (aff_const_expr 1) |}).
              assert (Hcov1 : covered_ranges_models entries t ivar w1 (cr :: wr)).
              { constructor; [|eapply covered_ranges_models_mono; [intros ? ? H; left; exact H | exact Hcov]].
                intros e' He' off Ho; unfold cr in He', Ho; cbn [cr_spec cr_lo cr_hi] in He', Ho; rewrite Hnth_e in He'; injection He' as <-.
                right; split; [reflexivity|].
                rewrite aff_eval_add, aff_eval_const in Ho; rewrite HoffS_eq; lia. }
              assert (Hwr_lt1 : wr_lt lvl (cr :: wr)).
              { pose proof (check_demoted_access_lt lvl _ _ _ _ _ _ _ HaS_lt Eacc) as Hlin.
                constructor; [unfold cr; cbn [cr_lo cr_hi]; split; [exact Hlin | apply aff_lt_add; [exact Hlin | intros ? ? []]] | exact Hwr_lt]. }
              destruct (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                          fH' fS' lvl bnds ivar eq_env affH affS (cr :: wr)
                          expected types nextH nextS envH envS w1 stH stS vsH finH vsS finS wr_out
                          ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt1 Heq_m HaH_m HaS_m Hspecs Hdisj_next Hrel1 Hcov1 Hchk ErunH ErunS)
                as [<- [w' [Hmono' [Hrel' Hcov']]]].
              split; [reflexivity | exists w'; split; [intros id off H; apply Hmono'; left; exact H | split; [exact Hrel' | exact Hcov']]].
           ++ (* Non-demoted Store *)
              destruct (ids_equalb eq_env affH affS view view0 && ids_equalb eq_env affH affS value value0 && ids_list_equalb eq_env affH affS indices indices0) eqn:Em; [|discriminate].
              repeat rewrite Bool.andb_true_iff in Em; destruct Em as [[Hv Hval] Hidxs].
              destruct (Hdisj view ltac:(cbn; apply in_or_app; right; left; reflexivity) Efind) as [b [d [Eb [El Hnot]]]].
              destruct (ids_equalb_sound _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hv) as [b' [EbH EbS]].
              rewrite Eb in EbH; injection EbH as <-.
              rewrite (lookup_runtime_view_layout envH view b d Eb El) in EsH.
              rewrite (lookup_runtime_view_layout envS view0 b d EbS El) in EsS.
              cbn [bind_execution] in EsH, EsS.
              rewrite (ids_equalb_lookup_binding _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hval) in EsH.
              destruct (lookup_binding envS value0) as [val|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
              rewrite (ids_list_equalb_lookup_scalars _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hidxs) in EsH.
              destruct (lookup_scalars envS indices0) as [args|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
              destruct (eval_runtime_memref_store iw cfg (execution_access_context context) mH b args val) as [stH|r| |r|r] eqn:EstH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
              destruct (eval_runtime_memref_store iw cfg (execution_access_context context) mS b args val) as [stS|r| |r|r] eqn:EstS; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
              pose proof (scratchpad_other_store_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ El Hnot Hrel EstH EstS) as Hrel1.
              eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                        fH' fS' lvl bnds ivar eq_env affH affS wr
                        expected types nextH nextS envH envS w0 stH stS vsH finH vsS finS wr_out
                        ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt Heq_m HaH_m HaS_m Hspecs Hdisj_next Hrel1 Hcov Hchk ErunH ErunS).
      * (* iH = DimInstruction *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|].
        destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds affS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (ScalarInstruction result0 operation operands) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fuelH fS' lvl bnds ivar eq_env affH ((result0, eS) :: affS) wr
                     expected types (RegionDo (DimInstruction result view dimension) nextH) nextS envH locS
                     w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
           ++ eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
           ++ eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
        -- destruct (ids_equalb eq_env affH affS view view0 && ids_equalb eq_env affH affS dimension dimension0) eqn:Em; [|discriminate].
           apply Bool.andb_true_iff in Em as [Hv Hd].
           destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fH' (eval_region_in_context fH' iw cfg context)
                       (DimInstruction result view dimension) envH mH) as [[locH midH]|r| |r|r] eqn:EsH;
             cbn [bind_execution] in ErunH; try discriminate.
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (DimInstruction result0 view0 dimension0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           unfold eval_instruction_in_context in EsH, EsS; rewrite Hctx in EsH, EsS; cbn [bind_execution] in EsH, EsS.
           rewrite (ids_equalb_lookup_runtime_view _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hv) in EsH.
           rewrite (ids_equalb_lookup_scalar _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hd) in EsH.
           destruct (lookup_runtime_view envS view0); cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (lookup_scalar envS dimension0); cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (eval_runtime_memref_dim iw _ _) as [val|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (bind_fresh envH result (ScalarBinding val)) as [lH|r| |r|r] eqn:EbH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
           destruct (bind_fresh envS result0 (ScalarBinding val)) as [lS|r| |r|r] eqn:EbS; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
           pose proof (bind_fresh_preserves_existing _ _ _ _ EbH) as HpH.
           pose proof (bind_fresh_preserves_existing _ _ _ _ EbS) as HpS.
           cbn [region_load_views instruction_load_views region_store_views instruction_store_views app] in Hdisj.
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fH' fS' lvl bnds ivar ((result, result0) :: eq_env) affH affS wr
                     expected types nextH nextS lH lS w0 mH mS vsH finH vsS finS wr_out
                     ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt); try assumption.
           ++ eapply eq_env_models_cons; [eapply bind_fresh_lookup; exact EbH | eapply bind_fresh_lookup; exact EbS | eapply eq_env_models_preserved; eassumption].
           ++ eapply aff_env_models_preserved; eassumption.
           ++ eapply aff_env_models_preserved; eassumption.
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption.
           ++ eapply views_disjoint_from_demoted_preserved; eassumption.
      * (* Cast: only S peel possible, then fail *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|]; destruct iS; try discriminate.
        destruct (aff_transfer iw max_t bnds affS operation operands) as [eS|] eqn:EtrS; [|discriminate].
        destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
        destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                    (ScalarInstruction result0 operation operands) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
          cbn [bind_execution] in ErunS; try discriminate.
        destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
        eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                  fuelH fS' lvl bnds ivar eq_env affH ((result0, eS) :: affS) wr
                  expected types (RegionDo (CastInstruction result source ty) nextH) nextS envH locS
                  w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
        -- eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
        -- eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
        -- eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
      * (* SubView *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|]; destruct iS; try discriminate.
        destruct (aff_transfer iw max_t bnds affS operation operands) as [eS|] eqn:EtrS; [|discriminate].
        destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
        destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                    (ScalarInstruction result0 operation operands) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
          cbn [bind_execution] in ErunS; try discriminate.
        destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
        eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                  fuelH fS' lvl bnds ivar eq_env affH ((result0, eS) :: affS) wr
                  expected types (RegionDo (SubViewInstruction result source offsets sizes steps ty) nextH) nextS envH locS
                  w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
        -- eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
        -- eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
        -- eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
      * (* GpuIdentity *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|]; destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds affS operation0 operands0) as [eS|] eqn:EtrS; [|discriminate].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (ScalarInstruction result0 operation0 operands0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fuelH fS' lvl bnds ivar eq_env affH ((result0, eS) :: affS) wr
                     expected types (RegionDo (GpuIdentityInstruction result operation operands) nextH) nextS envH locS
                     w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
           ++ eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
           ++ eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
        -- destruct (gpu_identity_operation_eqb operation operation0 && ids_list_equalb eq_env affH affS operands operands0) eqn:Em; [|discriminate].
           apply Bool.andb_true_iff in Em as [Hop Hops]; apply gpu_identity_operation_eqb_sound in Hop; subst operation0.
           destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fH' (eval_region_in_context fH' iw cfg context)
                       (GpuIdentityInstruction result operation operands) envH mH) as [[locH midH]|r| |r|r] eqn:EsH;
             cbn [bind_execution] in ErunH; try discriminate.
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (GpuIdentityInstruction result0 operation operands0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           unfold eval_instruction_in_context in EsH, EsS; rewrite Hctx in EsH, EsS; cbn [bind_execution] in EsH, EsS.
           destruct context as [|limits physical]; [discriminate|].
           rewrite (ids_list_equalb_lookup_scalars _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hops) in EsH.
           destruct (lookup_scalars envS operands0) as [args|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (eval_gpu_identity iw limits physical operation args) as [val|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (bind_fresh envH result (ScalarBinding val)) as [lH|r| |r|r] eqn:EbH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
           destruct (bind_fresh envS result0 (ScalarBinding val)) as [lS|r| |r|r] eqn:EbS; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
           pose proof (bind_fresh_preserves_existing _ _ _ _ EbH) as HpH.
           pose proof (bind_fresh_preserves_existing _ _ _ _ EbS) as HpS.
           cbn [region_load_views instruction_load_views region_store_views instruction_store_views app] in Hdisj.
           eapply (IH iw cfg (PhysicalContext limits physical) max_t specs entries t Hctx Ht HdupT HdupS
                     fH' fS' lvl bnds ivar ((result, result0) :: eq_env) affH affS wr
                     expected types nextH nextS lH lS w0 mH mS vsH finH vsS finS wr_out
                     ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt); try assumption.
           ++ eapply eq_env_models_cons; [eapply bind_fresh_lookup; exact EbH | eapply bind_fresh_lookup; exact EbS | eapply eq_env_models_preserved; eassumption].
           ++ eapply aff_env_models_preserved; eassumption.
           ++ eapply aff_env_models_preserved; eassumption.
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption.
           ++ eapply views_disjoint_from_demoted_preserved; eassumption.
      * (* Barrier *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|]; destruct iS; try discriminate.
        destruct (aff_transfer iw max_t bnds affS operation0 operands0) as [eS|] eqn:EtrS; [|discriminate].
        destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
        destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                    (ScalarInstruction result operation0 operands0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
          cbn [bind_execution] in ErunS; try discriminate.
        destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
        eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                  fuelH fS' lvl bnds ivar eq_env affH ((result, eS) :: affS) wr
                  expected types (RegionDo (BarrierInstruction operation operands) nextH) nextS envH locS
                  w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
        -- eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
        -- eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
        -- eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
      * (* IfInstruction *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|]; destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds affS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (ScalarInstruction result operation operands) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fuelH fS' lvl bnds ivar eq_env affH ((result, eS) :: affS) wr
                     expected types (RegionDo (IfInstruction condition results types0 yes no) nextH) nextS envH locS
                     w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
           ++ eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
           ++ eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
        -- destruct (ids_equalb eq_env affH affS condition condition0 && Nat.eqb (length results) (length results0) && runtime_type_list_eqb types0 types1) eqn:Em; [|discriminate].
           repeat rewrite Bool.andb_true_iff in Em; destruct Em as [[Hcond HlenR] Htys].
           apply Nat.eqb_eq in HlenR; apply runtime_type_list_eqb_sound in Htys; subst types1.
           destruct (check_sp_region iw max_t specs lvl bnds eq_env affH affS wr yes yes0) as [wy|] eqn:Ecy; [|discriminate].
           destruct (check_sp_region iw max_t specs lvl bnds eq_env affH affS wr no no0) as [wn|] eqn:Ecn; [|discriminate].
           destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fH' (eval_region_in_context fH' iw cfg context)
                       (IfInstruction condition results types0 yes no) envH mH) as [[locH midH]|r| |r|r] eqn:EsH;
             cbn [bind_execution] in ErunH; try discriminate.
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (IfInstruction condition0 results0 types0 yes0 no0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           unfold eval_instruction_in_context in EsH, EsS; rewrite Hctx in EsH, EsS; cbn [bind_execution] in EsH, EsS.
           rewrite (ids_equalb_lookup_scalar _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hcond) in EsH.
           destruct (lookup_scalar envS condition0) as [cv|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
           unfold bind_instruction_results, eval_runtime_if, eval_typed_if in EsH, EsS.
           destruct (scalar_arguments_check iw [Integer W1] [cv]); [|discriminate].
           destruct cv as [ct bits|ct]; [|discriminate].
           assert (Hdisj_y : views_disjoint_from_demoted specs entries envH (region_load_views yes ++ region_store_views yes)).
           { intros v Hv Hnd; apply Hdisj; [|exact Hnd]; cbn; apply in_app_or in Hv as [Hv|Hv]; apply in_or_app;
               [left; apply in_or_app; left; apply in_or_app; left; exact Hv
               |right; apply in_or_app; left; apply in_or_app; left; exact Hv]. }
           assert (Hdisj_n : views_disjoint_from_demoted specs entries envH (region_load_views no ++ region_store_views no)).
           { intros v Hv Hnd; apply Hdisj; [|exact Hnd]; cbn; apply in_app_or in Hv as [Hv|Hv]; apply in_or_app;
               [left; apply in_or_app; left; apply in_or_app; right; exact Hv
               |right; apply in_or_app; left; apply in_or_app; right; exact Hv]. }
           assert (Hdisj_nx : views_disjoint_from_demoted specs entries envH (region_load_views nextH ++ region_store_views nextH)).
           { intros v Hv Hnd; apply Hdisj; [|exact Hnd]; cbn; apply in_app_or in Hv as [Hv|Hv]; apply in_or_app;
               [left; apply in_or_app; right; exact Hv | right; apply in_or_app; right; exact Hv]. }
           assert (Hbranch : exists bv w1,
             bind_runtime_values envH results bv = Returned locH /\
             bind_runtime_values envS results0 bv = Returned locS /\
             (forall id off, w0 id off -> w1 id off) /\
             scratchpad_tile_mem_rel entries t w1 midH midS).
           { unfold check_typed_region_result in EsH, EsS; destruct (bits =? 0).
             - destruct (eval_region_in_context fH' iw cfg context YieldExit types0 no envH mH) as [[vH1 mH1]|r| |r|r] eqn:EbH; cbn [bind_execution] in EsH; try discriminate.
               destruct (eval_region_in_context fS' iw cfg context YieldExit types0 no0 envS mS) as [[vS1 mS1]|r| |r|r] eqn:EbS; cbn [bind_execution] in EsS; try discriminate.
               destruct (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                           fH' fS' lvl bnds ivar eq_env affH affS wr YieldExit types0 no no0 envH envS
                           w0 mH mS vH1 mH1 vS1 mS1 wn ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt Heq_m HaH_m HaS_m Hspecs Hdisj_n Hrel Hcov Ecn EbH EbS)
                 as [<- [w1 [Hm1 [Hr1 _]]]].
               destruct (runtime_arguments_check iw types0 vH1); cbn [bind_execution] in EsH, EsS; [|discriminate].
               destruct (bind_runtime_values envH results vH1) as [lH|r| |r|r] eqn:BrH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
               destruct (bind_runtime_values envS results0 vH1) as [lS|r| |r|r] eqn:BrS; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
               exists vH1, w1; split; [exact BrH | split; [exact BrS | split; [exact Hm1 | exact Hr1]]].
             - destruct (eval_region_in_context fH' iw cfg context YieldExit types0 yes envH mH) as [[vH1 mH1]|r| |r|r] eqn:EbH; cbn [bind_execution] in EsH; try discriminate.
               destruct (eval_region_in_context fS' iw cfg context YieldExit types0 yes0 envS mS) as [[vS1 mS1]|r| |r|r] eqn:EbS; cbn [bind_execution] in EsS; try discriminate.
               destruct (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                           fH' fS' lvl bnds ivar eq_env affH affS wr YieldExit types0 yes yes0 envH envS
                           w0 mH mS vH1 mH1 vS1 mS1 wy ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt Heq_m HaH_m HaS_m Hspecs Hdisj_y Hrel Hcov Ecy EbH EbS)
                 as [<- [w1 [Hm1 [Hr1 _]]]].
               destruct (runtime_arguments_check iw types0 vH1); cbn [bind_execution] in EsH, EsS; [|discriminate].
               destruct (bind_runtime_values envH results vH1) as [lH|r| |r|r] eqn:BrH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
               destruct (bind_runtime_values envS results0 vH1) as [lS|r| |r|r] eqn:BrS; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
               exists vH1, w1; split; [exact BrH | split; [exact BrS | split; [exact Hm1 | exact Hr1]]]. }
           destruct Hbranch as [bv [w1 [BrH [BrS [Hm1 Hr1]]]]].
           destruct (bind_runtime_values_eq_env _ _ _ _ _ _ _ _ HlenR Heq_m BrH BrS) as [HpH [HpS Heq']].
           destruct (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                       fH' fS' lvl bnds ivar (combine results results0 ++ eq_env) affH affS wr
                       expected types nextH nextS locH locS w1 midH midS vsH finH vsS finS wr_out
                       ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt Heq'
                       (aff_env_models_preserved _ _ _ _ _ _ HpH HaH_m)
                       (aff_env_models_preserved _ _ _ _ _ _ HpS HaS_m)
                       ltac:(eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption)
                       (views_disjoint_from_demoted_preserved _ _ _ _ _ HpH Hdisj_nx)
                       Hr1 (covered_ranges_models_mono _ _ _ _ _ _ Hm1 Hcov) Hchk ErunH ErunS)
             as [<- [w2 [Hm2 [Hr2 Hc2]]]].
           split; [reflexivity | exists w2; split; [intros id off H; apply Hm2, Hm1; exact H | split; [exact Hr2 | exact Hc2]]].
      * (* ForInstruction *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|]; destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds affS operation operands) as [eS|] eqn:EtrS; [|discriminate].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (ScalarInstruction result operation operands) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fuelH fS' lvl bnds ivar eq_env affH ((result, eS) :: affS) wr
                     expected types (RegionDo (ForInstruction lower upper step induction arguments initial results types0 body) nextH) nextS envH locS
                     w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
           ++ eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
           ++ eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
        -- destruct (ids_equalb eq_env affH affS lower lower0 && ids_equalb eq_env affH affS upper upper0 &&
                    ids_equalb eq_env affH affS step step0 && Nat.eqb (length arguments) (length arguments0) &&
                    Nat.eqb (length results) (length results0) && runtime_type_list_eqb types0 types1 &&
                    ids_list_equalb eq_env affH affS initial initial0) eqn:Em; [|discriminate].
           repeat rewrite Bool.andb_true_iff in Em; destruct Em as [[[[[[Hlo Hhi] Hst] HlenA] HlenR] Htys] Hinit].
           apply Nat.eqb_eq in HlenA, HlenR; apply runtime_type_list_eqb_sound in Htys; subst types1.
           destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fH' (eval_region_in_context fH' iw cfg context)
                       (ForInstruction lower upper step induction arguments initial results types0 body) envH mH) as [[locH midH]|r| |r|r] eqn:EsH;
             cbn [bind_execution] in ErunH; try discriminate.
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (ForInstruction lower0 upper0 step0 induction0 arguments0 initial0 results0 types0 body0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           unfold eval_instruction_in_context in EsH, EsS; rewrite Hctx in EsH, EsS; cbn [bind_execution] in EsH, EsS.
           rewrite (ids_equalb_lookup_scalar _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hlo) in EsH.
           rewrite (ids_equalb_lookup_scalar _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hhi) in EsH.
           rewrite (ids_equalb_lookup_scalar _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hst) in EsH.
           rewrite (ids_list_equalb_lookup_bindings _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hinit) in EsH.
           destruct (lookup_scalar envS lower0) as [vlo|r| |r|r] eqn:EloS; cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (lookup_scalar envS upper0) as [vhi|r| |r|r] eqn:EhiS; cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (lookup_scalar envS step0) as [vst|r| |r|r] eqn:EstS; cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (lookup_bindings envS initial0) as [ivs|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
           rewrite HlenA, HlenR in EsH.
           destruct (Nat.eqb (length arguments0) (length types0) && Nat.eqb (length results0) (length types0)); [|discriminate].
           unfold bind_instruction_results, eval_runtime_for, eval_typed_for in EsH, EsS.
           destruct (scalar_arguments_check iw [Index; Index; Index] [vlo; vhi; vst] && runtime_arguments_check iw types0 ivs); [|discriminate].
           destruct vlo, vhi, vst; try discriminate.
           destruct (0 <? signed_bits iw Index bits1) eqn:Hst_pos; [|discriminate]; apply Z.ltb_lt in Hst_pos.
           destruct (run_typed_for fH' iw (runtime_arguments_check iw types0) _ _ _ _ ivs mH) as [[outH fmH]|r| |r|r] eqn:EforH; cbn [bind_execution] in EsH; try discriminate.
           destruct (run_typed_for fS' iw (runtime_arguments_check iw types0) _ _ _ _ ivs mS) as [[outS fmS]|r| |r|r] eqn:EforS; cbn [bind_execution] in EsS; try discriminate.
           destruct (bind_runtime_values envH results outH) as [lH|r| |r|r] eqn:BrH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
           destruct (bind_runtime_values envS results0 outS) as [lS|r| |r|r] eqn:BrS; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
           assert (Hdisj_b : views_disjoint_from_demoted specs entries envH (region_load_views body ++ region_store_views body)).
           { intros v Hv Hnd; apply Hdisj; [|exact Hnd]; cbn; apply in_app_or in Hv as [Hv|Hv]; apply in_or_app;
               [left; apply in_or_app; left; exact Hv | right; apply in_or_app; left; exact Hv]. }
           assert (Hdisj_nx : views_disjoint_from_demoted specs entries envH (region_load_views nextH ++ region_store_views nextH)).
           { intros v Hv Hnd; apply Hdisj; [|exact Hnd]; cbn; apply in_app_or in Hv as [Hv|Hv]; apply in_or_app;
               [left; apply in_or_app; right; exact Hv | right; apply in_or_app; right; exact Hv]. }
           destruct (static_for_bounds iw affH lower upper step) as [[[L H] st]|] eqn:Estb.
           ++ (* Static bounded inner loop *)
              destruct (check_sp_region iw max_t specs (S lvl) ((lvl, (L, H - 1)) :: bnds)
                          ((induction, induction0) :: combine arguments arguments0 ++ eq_env)
                          ((induction, aff_var_expr lvl) :: affH)
                          ((induction0, aff_var_expr lvl) :: affS) wr body body0) as [wr_body|] eqn:Ecb; [|discriminate].
              unfold static_for_bounds in Estb.
              destruct (aff_lookup affH lower) as [eLo|] eqn:EeLo; [|discriminate].
              destruct (aff_lookup affH upper) as [eHi|] eqn:EeHi; [|discriminate].
              destruct (aff_lookup affH step) as [eSt|] eqn:EeSt; [|discriminate].
              destruct (aff_const_value eLo) as [L0|] eqn:EcLo; [|discriminate].
              destruct (aff_const_value eHi) as [H0|] eqn:EcHi; [|discriminate].
              destruct (aff_const_value eSt) as [st0|] eqn:EcSt; [|discriminate].
              destruct ((0 <=? L0) && (L0 <? scalar_half iw Index) && (0 <=? H0) && (H0 <? scalar_half iw Index) && (0 <? st0) && (st0 <? scalar_half iw Index)) eqn:Ecr; [|discriminate].
              injection Estb as -> -> ->; repeat rewrite Bool.andb_true_iff in Ecr; destruct Ecr as [[[[[HL0 HL1] HH0] HH1] HS0] HS1].
              apply Z.leb_le in HL0, HH0; apply Z.ltb_lt in HL1, HH1, HS0, HS1.
              (* Unify bits = L, bits0 = H, bits1 = st *)
              assert (Hbits_eq : signed_bits iw Index bits = L /\ signed_bits iw Index bits0 = H /\ signed_bits iw Index bits1 = st).
              { destruct (HaH_m lower eLo EeLo) as [EvLo _]; destruct (HaH_m upper eHi EeHi) as [EvHi _]; destruct (HaH_m step eSt EeSt) as [EvSt _].
                rewrite (aff_const_value_sound _ _ EcLo t ivar) in EvLo.
                rewrite (aff_const_value_sound _ _ EcHi t ivar) in EvHi.
                rewrite (aff_const_value_sound _ _ EcSt t ivar) in EvSt.
                pose proof (ids_equalb_lookup_scalar _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hlo) as Lq.
                pose proof (ids_equalb_lookup_scalar _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hhi) as Hq.
                pose proof (ids_equalb_lookup_scalar _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hst) as Sq.
                rewrite EloS in Lq; unfold lookup_scalar in Lq; rewrite EvLo in Lq; injection Lq as _ <-.
                rewrite EhiS in Hq; unfold lookup_scalar in Hq; rewrite EvHi in Hq; injection Hq as _ <-.
                rewrite EstS in Sq; unfold lookup_scalar in Sq; rewrite EvSt in Sq; injection Sq as _ <-.
                rewrite !signed_nonnegative_index by lia; auto. }
              destruct Hbits_eq as [EbLo [EbHi EbSt]]; rewrite EbLo, EbHi, EbSt in EforH, EforS.
              assert (Hb_in_lt : iv_bounds_lt (S lvl) ((lvl, (L, H - 1)) :: bnds)).
              { intros k rng Hk; cbn in Hk; destruct (Nat.eqb k lvl) eqn:Ek; [apply Nat.eqb_eq in Ek; lia | pose proof (Hb_lt k rng Hk); lia]. }
              assert (HaH_in_lt : aff_env_lt (S lvl) ((induction, aff_var_expr lvl) :: affH)).
              { eapply aff_env_lt_cons; [intros k c [Eq|[]]; injection Eq as <- _; lia | eapply aff_env_lt_weaken; [| exact HaH_lt]; lia]. }
              assert (HaS_in_lt : aff_env_lt (S lvl) ((induction0, aff_var_expr lvl) :: affS)).
              { eapply aff_env_lt_cons; [intros k c [Eq|[]]; injection Eq as <- _; lia | eapply aff_env_lt_weaken; [| exact HaS_lt]; lia]. }
              assert (Hwr_in_lt : wr_lt (S lvl) wr) by (eapply wr_lt_weaken; [| exact Hwr_lt]; lia).
              pose proof (check_sp_region_wr_lt iw max_t specs body (S lvl) _ _ _ _ _ _ _ HaS_in_lt Hwr_in_lt Ecb) as Hwr_body_lt.
              assert (Hiter_ok : forall j vs w cH cS vH1 cH' vS1 cS',
                L <= j < H ->
                (forall id off, w0 id off -> w id off) ->
                scratchpad_tile_mem_rel entries t w cH cS ->
                bind_execution (bind_runtime_values envH (induction :: arguments) (ScalarBinding (make_bits iw Index j) :: vs))
                  (fun local => eval_region_in_context fH' iw cfg context YieldExit types0 body local cH) = Returned (vH1, cH') ->
                bind_execution (bind_runtime_values envS (induction0 :: arguments0) (ScalarBinding (make_bits iw Index j) :: vs))
                  (fun local => eval_region_in_context fS' iw cfg context YieldExit types0 body0 local cS) = Returned (vS1, cS') ->
                vH1 = vS1 /\ exists w',
                  (forall id off, w id off -> w' id off) /\
                  scratchpad_tile_mem_rel entries t w' cH' cS' /\
                  covered_ranges_models entries t (update_ivar ivar lvl j) w' wr_body).
              { intros j vs w cH cS vH1 cH' vS1 cS' Hj Hmw Hrw EbH EbS.
                cbn [bind_runtime_values] in EbH, EbS.
                destruct (bind_fresh envH induction (ScalarBinding (make_bits iw Index j))) as [eH1|r| |r|r] eqn:BivH; cbn [bind_execution] in EbH; try discriminate.
                destruct (bind_runtime_values eH1 arguments vs) as [lH_in|r| |r|r] eqn:BargsH; cbn [bind_execution] in EbH; try discriminate.
                destruct (bind_fresh envS induction0 (ScalarBinding (make_bits iw Index j))) as [eS1|r| |r|r] eqn:BivS; cbn [bind_execution] in EbS; try discriminate.
                destruct (bind_runtime_values eS1 arguments0 vs) as [lS_in|r| |r|r] eqn:BargsS; cbn [bind_execution] in EbS; try discriminate.
                pose proof (bind_fresh_preserves_existing _ _ _ _ BivH) as HpH1.
                pose proof (bind_fresh_preserves_existing _ _ _ _ BivS) as HpS1.
                pose proof (bind_runtime_values_preserves_existing _ _ _ _ BargsH) as HpH2.
                pose proof (bind_runtime_values_preserves_existing _ _ _ _ BargsS) as HpS2.
                assert (HpH_all : existing_bindings_preserved envH lH_in) by (intros x b E; apply HpH2, HpH1; exact E).
                assert (HpS_all : existing_bindings_preserved envS lS_in) by (intros x b E; apply HpS2, HpS1; exact E).
                assert (Heq_in : eq_env_models ((induction, induction0) :: combine arguments arguments0 ++ eq_env) lH_in lS_in).
                { destruct (bind_runtime_values_eq_env arguments arguments0 vs eH1 eS1 lH_in lS_in eq_env HlenA
                              (eq_env_models_preserved _ _ _ _ _ HpH1 HpS1 Heq_m) BargsH BargsS) as [_ [_ Heq_args]].
                  eapply eq_env_models_cons; [apply HpH2; eapply bind_fresh_lookup; exact BivH | apply HpS2; eapply bind_fresh_lookup; exact BivS | exact Heq_args]. }
                assert (Hext_lt : forall k, (k < lvl)%nat -> ivar k = update_ivar ivar lvl j k).
                { intros k Hk; unfold update_ivar; destruct (Nat.eqb k lvl) eqn:Ek; [apply Nat.eqb_eq in Ek; lia | reflexivity]. }
                assert (Hb_in_m : iv_bounds_models ((lvl, (L, H - 1)) :: bnds) (update_ivar ivar lvl j)).
                { intros k lo0 hi0 Hk; cbn in Hk; destruct (Nat.eqb k lvl) eqn:Ek.
                  - apply Nat.eqb_eq in Ek; subst k; injection Hk as <- <-; unfold update_ivar; rewrite Nat.eqb_refl; lia.
                  - rewrite <- Hext_lt by (eapply Hb_lt; exact Hk); eapply Hb_m; exact Hk. }
                pose proof (index_half_modulus iw).
                assert (Hwf_j : value_well_formed iw (Bits Index j)) by (unfold value_well_formed; lia).
                assert (Hmk_j : make_bits iw Index j = Bits Index j) by (unfold make_bits; rewrite normalize_bits_small by exact Hwf_j; reflexivity).
                assert (Hvar_j : aff_eval t (update_ivar ivar lvl j) (aff_var_expr lvl) = j)
                  by (unfold aff_eval, aff_var_expr, update_ivar; cbn [aff_const aff_t_coeff aff_terms eval_terms]; rewrite Nat.eqb_refl; ring).
                assert (HaH_in_m : aff_env_models iw t (update_ivar ivar lvl j) ((induction, aff_var_expr lvl) :: affH) lH_in).
                { eapply aff_env_models_cons; [rewrite Hvar_j, <- Hmk_j; apply HpH2; eapply bind_fresh_lookup; exact BivH | rewrite Hvar_j; exact Hwf_j|].
                  eapply aff_env_models_preserved; [exact HpH_all | eapply aff_env_models_ext_lt; [exact HaH_lt | exact Hext_lt | exact HaH_m]]. }
                assert (HaS_in_m : aff_env_models iw t (update_ivar ivar lvl j) ((induction0, aff_var_expr lvl) :: affS) lS_in).
                { eapply aff_env_models_cons; [rewrite Hvar_j, <- Hmk_j; apply HpS2; eapply bind_fresh_lookup; exact BivS | rewrite Hvar_j; exact Hwf_j|].
                  eapply aff_env_models_preserved; [exact HpS_all | eapply aff_env_models_ext_lt; [exact HaS_lt | exact Hext_lt | exact HaS_m]]. }
                eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                          fH' fS' (S lvl) ((lvl, (L, H - 1)) :: bnds) (update_ivar ivar lvl j)
                          ((induction, induction0) :: combine arguments arguments0 ++ eq_env)
                          ((induction, aff_var_expr lvl) :: affH) ((induction0, aff_var_expr lvl) :: affS) wr
                          YieldExit types0 body body0 lH_in lS_in w cH cS vH1 cH' vS1 cS' wr_body
                          ltac:(lia) Hb_in_lt Hb_in_m HaH_in_lt HaS_in_lt Hwr_in_lt Heq_in HaH_in_m HaS_in_m
                          ltac:(eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption)
                          (views_disjoint_from_demoted_preserved _ _ _ _ _ HpH_all Hdisj_b)
                          Hrw
                          (covered_ranges_models_ext_lt lvl entries t ivar (update_ivar ivar lvl j) w wr Hwr_lt Hext_lt
                             (covered_ranges_models_mono _ _ _ _ _ _ Hmw Hcov))
                          Ecb EbH EbS). }
              assert (Hfor_res : outH = outS /\ exists w1,
                (forall id off, w0 id off -> w1 id off) /\
                scratchpad_tile_mem_rel entries t w1 fmH fmS /\
                covered_ranges_models entries t ivar w1 (if st =? 1 then wr ++ lift_covered_ranges lvl L H wr_body else wr) /\
                wr_lt lvl (if st =? 1 then wr ++ lift_covered_ranges lvl L H wr_body else wr)).
              { destruct (st =? 1) eqn:ES1.
                - apply Z.eqb_eq in ES1; subst st.
                  destruct (Z_le_gt_dec L H) as [HLH | Hgt].
                  + destruct (run_typed_for_sp_sim_lifted fH' fS' iw types0 entries t ivar lvl L L H wr_body _ _ ivs w0 mH mS outH fmH outS fmS
                                Hwr_body_lt ltac:(lia) HLH Hrel (lifted_progress_init _ _ _ _ _ _ _) Hiter_ok EforH EforS)
                      as [<- [w1 [Hm1 [Hr1 Hpr1]]]].
                    split; [reflexivity | exists w1; split; [exact Hm1 | split; [exact Hr1 | split]]].
                    * unfold covered_ranges_models; rewrite Forall_app; split;
                        [eapply covered_ranges_models_mono; [exact Hm1 | exact Hcov] | apply lifted_progress_to_covered_ranges; exact Hpr1].
                    * unfold wr_lt; rewrite Forall_app; split; [exact Hwr_lt | apply lift_covered_ranges_lt; exact Hwr_body_lt].
                  + rewrite (run_typed_for_zero_iterations _ _ fH' iw _ L H 1 ivs mH ltac:(lia)) in EforH.
                    rewrite (run_typed_for_zero_iterations _ _ fS' iw _ L H 1 ivs mS ltac:(lia)) in EforS.
                    injection EforH as <- <-; injection EforS as <- <-.
                    split; [reflexivity | exists w0; split; [intros ? ? Hw; exact Hw | split; [exact Hrel | split]]].
                    * unfold covered_ranges_models; rewrite Forall_app; split;
                        [exact Hcov | apply lifted_progress_to_covered_ranges, lifted_progress_empty; lia].
                    * unfold wr_lt; rewrite Forall_app; split; [exact Hwr_lt | apply lift_covered_ranges_lt; exact Hwr_body_lt].
                - destruct (run_typed_for_sp_sim_plain fH' fS' iw types0 entries t _ _ L H st ivs w0 mH mS outH fmH outS fmS
                              HS0 Hrel
                              (fun j vs w cH cS v1 c1 v2 c2 Hrng Hm Hrw E1 E2 =>
                                 match Hiter_ok j vs w cH cS v1 c1 v2 c2 Hrng Hm Hrw E1 E2 with
                                 | conj Heq (ex_intro _ w' (conj H1 (conj H2 _))) =>
                                     conj Heq (ex_intro _ w' (conj H1 H2))
                                 end)
                              EforH EforS) as [<- [w1 [Hm1 Hr1]]].
                  split; [reflexivity | exists w1; split; [exact Hm1 | split; [exact Hr1 | split; [eapply covered_ranges_models_mono; eassumption | exact Hwr_lt]]]]. }
              destruct Hfor_res as [<- [w1 [Hm1 [Hr1 [Hcov1 Hwr1]]]]].
              destruct (bind_runtime_values_eq_env _ _ _ _ _ _ _ _ HlenR Heq_m BrH BrS) as [HpH [HpS Heq']].
              destruct (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                          fH' fS' lvl bnds ivar (combine results results0 ++ eq_env) affH affS
                          (if st =? 1 then wr ++ lift_covered_ranges lvl L H wr_body else wr)
                          expected types nextH nextS lH lS w1 fmH fmS vsH finH vsS finS wr_out
                          ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr1 Heq'
                          (aff_env_models_preserved _ _ _ _ _ _ HpH HaH_m)
                          (aff_env_models_preserved _ _ _ _ _ _ HpS HaS_m)
                          ltac:(eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption)
                          (views_disjoint_from_demoted_preserved _ _ _ _ _ HpH Hdisj_nx)
                          Hr1 Hcov1 Hchk ErunH ErunS)
                as [<- [w2 [Hm2 [Hr2 Hc2]]]].
              split; [reflexivity | exists w2; split; [intros id off Hw; apply Hm2, Hm1; exact Hw | split; [exact Hr2 | exact Hc2]]].
           ++ (* Dynamic-bound inner loop *)
              destruct (check_sp_region iw max_t specs lvl bnds
                          ((induction, induction0) :: combine arguments arguments0 ++ eq_env)
                          affH affS wr body body0) as [wr_body|] eqn:Ecb; [|discriminate].
              assert (Hiter_ok : forall j vs w cH cS vH1 cH' vS1 cS',
                signed_bits iw Index bits <= j < signed_bits iw Index bits0 ->
                (forall id off, w0 id off -> w id off) ->
                scratchpad_tile_mem_rel entries t w cH cS ->
                bind_execution (bind_runtime_values envH (induction :: arguments) (ScalarBinding (make_bits iw Index j) :: vs))
                  (fun local => eval_region_in_context fH' iw cfg context YieldExit types0 body local cH) = Returned (vH1, cH') ->
                bind_execution (bind_runtime_values envS (induction0 :: arguments0) (ScalarBinding (make_bits iw Index j) :: vs))
                  (fun local => eval_region_in_context fS' iw cfg context YieldExit types0 body0 local cS) = Returned (vS1, cS') ->
                vH1 = vS1 /\ exists w',
                  (forall id off, w id off -> w' id off) /\
                  scratchpad_tile_mem_rel entries t w' cH' cS').
              { intros j vs w cH cS vH1 cH' vS1 cS' _ Hmw Hrw EbH EbS.
                cbn [bind_runtime_values] in EbH, EbS.
                destruct (bind_fresh envH induction (ScalarBinding (make_bits iw Index j))) as [eH1|r| |r|r] eqn:BivH; cbn [bind_execution] in EbH; try discriminate.
                destruct (bind_runtime_values eH1 arguments vs) as [lH_in|r| |r|r] eqn:BargsH; cbn [bind_execution] in EbH; try discriminate.
                destruct (bind_fresh envS induction0 (ScalarBinding (make_bits iw Index j))) as [eS1|r| |r|r] eqn:BivS; cbn [bind_execution] in EbS; try discriminate.
                destruct (bind_runtime_values eS1 arguments0 vs) as [lS_in|r| |r|r] eqn:BargsS; cbn [bind_execution] in EbS; try discriminate.
                pose proof (bind_fresh_preserves_existing _ _ _ _ BivH) as HpH1.
                pose proof (bind_fresh_preserves_existing _ _ _ _ BivS) as HpS1.
                pose proof (bind_runtime_values_preserves_existing _ _ _ _ BargsH) as HpH2.
                pose proof (bind_runtime_values_preserves_existing _ _ _ _ BargsS) as HpS2.
                assert (HpH_all : existing_bindings_preserved envH lH_in) by (intros x b E; apply HpH2, HpH1; exact E).
                assert (HpS_all : existing_bindings_preserved envS lS_in) by (intros x b E; apply HpS2, HpS1; exact E).
                assert (Heq_in : eq_env_models ((induction, induction0) :: combine arguments arguments0 ++ eq_env) lH_in lS_in).
                { destruct (bind_runtime_values_eq_env arguments arguments0 vs eH1 eS1 lH_in lS_in eq_env HlenA
                              (eq_env_models_preserved _ _ _ _ _ HpH1 HpS1 Heq_m) BargsH BargsS) as [_ [_ Heq_args]].
                  eapply eq_env_models_cons; [apply HpH2; eapply bind_fresh_lookup; exact BivH | apply HpS2; eapply bind_fresh_lookup; exact BivS | exact Heq_args]. }
                destruct (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                            fH' fS' lvl bnds ivar ((induction, induction0) :: combine arguments arguments0 ++ eq_env)
                            affH affS wr YieldExit types0 body body0 lH_in lS_in w cH cS vH1 cH' vS1 cS' wr_body
                            ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt Heq_in
                            (aff_env_models_preserved _ _ _ _ _ _ HpH_all HaH_m)
                            (aff_env_models_preserved _ _ _ _ _ _ HpS_all HaS_m)
                            ltac:(eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption)
                            (views_disjoint_from_demoted_preserved _ _ _ _ _ HpH_all Hdisj_b)
                            Hrw (covered_ranges_models_mono _ _ _ _ _ _ Hmw Hcov) Ecb EbH EbS)
                  as [<- [w' [Hm' [Hr' _]]]]; split; [reflexivity | exists w'; split; [exact Hm' | exact Hr']]. }
              destruct (run_typed_for_sp_sim_plain fH' fS' iw types0 entries t _ _
                          (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1)
                          ivs w0 mH mS outH fmH outS fmS Hst_pos Hrel Hiter_ok EforH EforS) as [<- [w1 [Hm1 Hr1]]].
              destruct (bind_runtime_values_eq_env _ _ _ _ _ _ _ _ HlenR Heq_m BrH BrS) as [HpH [HpS Heq']].
              destruct (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                          fH' fS' lvl bnds ivar (combine results results0 ++ eq_env) affH affS wr
                          expected types nextH nextS lH lS w1 fmH fmS vsH finH vsS finS wr_out
                          ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt Heq'
                          (aff_env_models_preserved _ _ _ _ _ _ HpH HaH_m)
                          (aff_env_models_preserved _ _ _ _ _ _ HpS HaS_m)
                          ltac:(eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption)
                          (views_disjoint_from_demoted_preserved _ _ _ _ _ HpH Hdisj_nx)
                          Hr1 (covered_ranges_models_mono _ _ _ _ _ _ Hm1 Hcov) Hchk ErunH ErunS)
                as [<- [w2 [Hm2 [Hr2 Hc2]]]].
              split; [reflexivity | exists w2; split; [intros id off Hw; apply Hm2, Hm1; exact Hw | split; [exact Hr2 | exact Hc2]]].
      * (* FloatingInstruction *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|]; destruct iS; try discriminate.
        -- destruct (aff_transfer iw max_t bnds affS operation0 operands0) as [eS|] eqn:EtrS; [|discriminate].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (ScalarInstruction result0 operation0 operands0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fuelH fS' lvl bnds ivar eq_env affH ((result0, eS) :: affS) wr
                     expected types (RegionDo (FloatingInstruction result operation operands) nextH) nextS envH locS
                     w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
           ++ eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
           ++ eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
        -- destruct (floating_operation_eqb operation operation0 && ids_list_equalb eq_env affH affS operands operands0) eqn:Em; [|discriminate].
           apply Bool.andb_true_iff in Em as [Hop Hops]; apply floating_operation_eqb_sound in Hop; subst operation0.
           destruct fuelH as [|fH']; cbn [eval_region_in_context] in ErunH; rewrite Hctx in ErunH; cbn [bind_execution] in ErunH; [discriminate|].
           destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
           destruct (eval_instruction_in_context iw cfg context fH' (eval_region_in_context fH' iw cfg context)
                       (FloatingInstruction result operation operands) envH mH) as [[locH midH]|r| |r|r] eqn:EsH;
             cbn [bind_execution] in ErunH; try discriminate.
           destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                       (FloatingInstruction result0 operation operands0) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
             cbn [bind_execution] in ErunS; try discriminate.
           unfold eval_instruction_in_context in EsH, EsS; rewrite Hctx in EsH, EsS; cbn [bind_execution] in EsH, EsS.
           rewrite (ids_list_equalb_lookup_bindings _ _ _ _ _ _ _ _ _ _ Heq_m HaH_m HaS_m Hops) in EsH.
           destruct (lookup_bindings envS operands0) as [args|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (eval_floating_in (config_hardware cfg) iw operation args) as [val|r| |r|r]; cbn [bind_execution] in EsH, EsS; try discriminate.
           destruct (bind_fresh envH result val) as [lH|r| |r|r] eqn:EbH; cbn [bind_execution] in EsH; try discriminate; injection EsH as <- <-.
           destruct (bind_fresh envS result0 val) as [lS|r| |r|r] eqn:EbS; cbn [bind_execution] in EsS; try discriminate; injection EsS as <- <-.
           pose proof (bind_fresh_preserves_existing _ _ _ _ EbH) as HpH.
           pose proof (bind_fresh_preserves_existing _ _ _ _ EbS) as HpS.
           cbn [region_load_views instruction_load_views region_store_views instruction_store_views app] in Hdisj.
           eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                     fH' fS' lvl bnds ivar ((result, result0) :: eq_env) affH affS wr
                     expected types nextH nextS lH lS w0 mH mS vsH finH vsS finS wr_out
                     ltac:(lia) Hb_lt Hb_m HaH_lt HaS_lt Hwr_lt); try assumption.
           ++ eapply eq_env_models_cons; [eapply bind_fresh_lookup; exact EbH | eapply bind_fresh_lookup; exact EbS | eapply eq_env_models_preserved; eassumption].
           ++ eapply aff_env_models_preserved; eassumption.
           ++ eapply aff_env_models_preserved; eassumption.
           ++ eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption.
           ++ eapply views_disjoint_from_demoted_preserved; eassumption.
      * (* Unsupported *)
        destruct bodyS as [kS idsS | iS nextS]; [discriminate|]; destruct iS; try discriminate.
        destruct (aff_transfer iw max_t bnds affS operation operands) as [eS|] eqn:EtrS; [|discriminate].
        destruct fuelS as [|fS']; cbn [eval_region_in_context] in ErunS; rewrite Hctx in ErunS; cbn [bind_execution] in ErunS; [discriminate|].
        destruct (eval_instruction_in_context iw cfg context fS' (eval_region_in_context fS' iw cfg context)
                    (ScalarInstruction result operation operands) envS mS) as [[locS midS]|r| |r|r] eqn:EsS;
          cbn [bind_execution] in ErunS; try discriminate.
        destruct (aff_transfer_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb_m HaS_m EtrS EsS) as [-> [HpS HaS']].
        eapply (IH iw cfg context max_t specs entries t Hctx Ht HdupT HdupS
                  fuelH fS' lvl bnds ivar eq_env affH ((result, eS) :: affS) wr
                  expected types (RegionDo (UnsupportedInstruction name) nextH) nextS envH locS
                  w0 mH mS vsH finH vsS finS wr_out ltac:(lia) Hb_lt Hb_m HaH_lt); try assumption.
        -- eapply aff_env_lt_cons; [eapply aff_transfer_lt; [exact HaS_lt | exact EtrS] | exact HaS_lt].
        -- eapply eq_env_models_preserved; [intros ? ? E; exact E | exact HpS | exact Heq_m].
        -- eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; [intros ? ? E; exact E | exact HpS | exact Hsp].
Qed.

(** Top-level constructive discharge of the per-iteration scratchpad simulation
    obligation [Hsim] from [check_scratchpad_body = true]. *)
Theorem check_scratchpad_body_sound :
  forall iw cfg context max_t specs entries init_eq init_affH init_affS
         ivH ivS bodyH bodyS envH envS fuelH fuelS t cH cS cH' cS',
    check_execution_context iw context = Returned tt ->
    0 <= t <= max_t ->
    max_t < scalar_half iw Index ->
    NoDup (map (fun x => view_allocation (tse_desc_T x)) entries) ->
    NoDup (map (fun x => view_allocation (tse_desc_S x)) entries) ->
    aff_env_lt 0 init_affH ->
    aff_env_lt 0 init_affS ->
    eq_env_models init_eq envH envS ->
    aff_env_models iw t (fun _ => 0) init_affH envH ->
    aff_env_models iw t (fun _ => 0) init_affS envS ->
    Forall2 (entry_matches_spec envH envS) specs entries ->
    views_disjoint_from_demoted specs entries envH (region_load_views bodyH ++ region_store_views bodyH) ->
    check_scratchpad_body iw max_t specs init_eq init_affH init_affS ivH ivS bodyH bodyS = true ->
    scratchpad_tile_mem_rel entries t (fun _ _ => False) cH cS ->
    flat_loop_body iw (eval_region_in_context fuelH iw cfg context) envH ivH bodyH t [] cH = Returned ([], cH') ->
    flat_loop_body iw (eval_region_in_context fuelS iw cfg context) envS ivS bodyS t [] cS = Returned ([], cS') ->
    exists w', scratchpad_tile_mem_rel entries t w' cH' cS'.
Proof.
  intros iw cfg context max_t specs entries init_eq init_affH init_affS
    ivH ivS bodyH bodyS envH envS fuelH fuelS t cH cS cH' cS'
    Hctx Ht Hmax HdupT HdupS HaH_lt HaS_lt Heq_m HaH_m HaS_m Hspecs Hdisj Hchk Hrel EgH EgS.
  unfold check_scratchpad_body in Hchk.
  destruct (check_sp_region iw max_t specs 0 []
              ((ivH, ivS) :: init_eq)
              ((ivH, aff_t_expr 1) :: init_affH)
              ((ivS, aff_t_expr 1) :: init_affS)
              [] bodyH bodyS) as [wr_out|] eqn:Echk; [|discriminate].
  destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgH) as [locH [HbH ErH]].
  destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgS) as [locS [HbS ErS]].
  pose proof (bind_fresh_preserves_existing _ _ _ _ HbH) as HpH.
  pose proof (bind_fresh_preserves_existing _ _ _ _ HbS) as HpS.
  pose proof (index_half_modulus iw).
  assert (Hwf_t : value_well_formed iw (Bits Index t)) by (unfold value_well_formed; lia).
  assert (Hmk_t : make_bits iw Index t = Bits Index t) by (unfold make_bits; rewrite normalize_bits_small by exact Hwf_t; reflexivity).
  assert (Hteval : aff_eval t (fun _ => 0) (aff_t_expr 1) = t)
    by (unfold aff_eval, aff_t_expr; cbn [aff_const aff_t_coeff aff_terms eval_terms]; ring).
  destruct (check_sp_region_sound (fuelH + fuelS)%nat iw cfg context max_t specs entries t
              Hctx Ht HdupT HdupS fuelH fuelS 0 [] (fun _ => 0)
              ((ivH, ivS) :: init_eq)
              ((ivH, aff_t_expr 1) :: init_affH)
              ((ivS, aff_t_expr 1) :: init_affS)
              [] YieldExit [] bodyH bodyS locH locS (fun _ _ => False) cH cS [] cH' [] cS' wr_out
              (le_n _)
              (fun _ _ H => ltac:(discriminate))
              (fun _ _ _ H => ltac:(discriminate))
              (aff_env_lt_cons 0 ivH (aff_t_expr 1) init_affH (fun _ _ H => ltac:(contradiction)) HaH_lt)
              (aff_env_lt_cons 0 ivS (aff_t_expr 1) init_affS (fun _ _ H => ltac:(contradiction)) HaS_lt)
              (Forall_nil _)
              (eq_env_models_cons init_eq locH locS ivH ivS (ScalarBinding (make_bits iw Index t))
                 (bind_fresh_lookup _ _ _ _ HbH) (bind_fresh_lookup _ _ _ _ HbS)
                 (eq_env_models_preserved _ _ _ _ _ HpH HpS Heq_m))
              (aff_env_models_cons iw t (fun _ => 0) ivH (aff_t_expr 1) init_affH locH
                 ltac:(rewrite Hteval, <- Hmk_t; eapply bind_fresh_lookup; exact HbH)
                 ltac:(rewrite Hteval; exact Hwf_t)
                 (aff_env_models_preserved _ _ _ _ _ _ HpH HaH_m))
              (aff_env_models_cons iw t (fun _ => 0) ivS (aff_t_expr 1) init_affS locS
                 ltac:(rewrite Hteval, <- Hmk_t; eapply bind_fresh_lookup; exact HbS)
                 ltac:(rewrite Hteval; exact Hwf_t)
                 (aff_env_models_preserved _ _ _ _ _ _ HpS HaS_m))
              ltac:(eapply Forall2_impl; [|exact Hspecs]; intros sp e Hsp; eapply entry_matches_spec_preserved; eassumption)
              (views_disjoint_from_demoted_preserved _ _ _ _ _ HpH Hdisj)
              Hrel (Forall_nil _) Echk ErH ErS) as [_ [w' [_ [Hrel' _]]]].
  exists w'; exact Hrel'.
Qed.

(** Multi-intermediate checked scratchpad demotion theorem: ZERO [Hsim] premise! *)
Theorem tile_scratchpad_checked_demotion_multi_sound :
  forall iw cfg context max_t specs entries init_eq init_affH init_affS
         loH hiH stH ivH bodyH loS hiS stS ivS bodyS
         envH envS fuelH fuelS mH0 mS0 finalH finalS lo_v hi_v st_v,
    check_execution_context iw context = Returned tt ->
    lookup_scalar envH loH = Returned lo_v ->
    lookup_scalar envH hiH = Returned hi_v ->
    lookup_scalar envH stH = Returned st_v ->
    lookup_scalar envS loS = Returned lo_v ->
    lookup_scalar envS hiS = Returned hi_v ->
    lookup_scalar envS stS = Returned st_v ->
    0 <= loop_value iw lo_v ->
    loop_value iw hi_v <= max_t + 1 ->
    max_t < scalar_half iw Index ->
    NoDup (map (fun x => view_allocation (tse_desc_T x)) entries) ->
    NoDup (map (fun x => view_allocation (tse_desc_S x)) entries) ->
    aff_env_lt 0 init_affH ->
    aff_env_lt 0 init_affS ->
    eq_env_models init_eq envH envS ->
    (forall t, 0 <= t <= max_t -> aff_env_models iw t (fun _ => 0) init_affH envH) ->
    (forall t, 0 <= t <= max_t -> aff_env_models iw t (fun _ => 0) init_affS envS) ->
    Forall2 (entry_matches_spec envH envS) specs entries ->
    views_disjoint_from_demoted specs entries envH (region_load_views bodyH ++ region_store_views bodyH) ->
    check_scratchpad_body iw max_t specs init_eq init_affH init_affS ivH ivS bodyH bodyS = true ->
    (forall id, ~ In id (demoted_allocs entries) -> allocation_agree mH0 mS0 id) ->
    Forall (fun e =>
      exists aT aS,
        mH0 (view_allocation (tse_desc_T e)) = Some aT /\
        mS0 (view_allocation (tse_desc_S e)) = Some aS /\
        view_element (tse_desc_S e) = view_element (tse_desc_T e)) entries ->
    eval_instruction_in_context iw cfg context fuelH (eval_region_in_context fuelH iw cfg context)
      (ForInstruction loH hiH stH ivH [] [] [] [] bodyH) envH mH0 = Returned (envH, finalH) ->
    eval_instruction_in_context iw cfg context fuelS (eval_region_in_context fuelS iw cfg context)
      (ForInstruction loS hiS stS ivS [] [] [] [] bodyS) envS mS0 = Returned (envS, finalS) ->
    forall id, ~ In id (demoted_allocs entries) -> allocation_agree finalH finalS id.
Proof.
  intros iw cfg context max_t specs entries init_eq init_affH init_affS
    loH hiH stH ivH bodyH loS hiS stS ivS bodyS envH envS fuelH fuelS mH0 mS0 finalH finalS lo_v hi_v st_v
    Hctx HloH HhiH HstH HloS HhiS HstS Hlo_nn Hhi_max Hmax HdupT HdupS HaH_lt HaS_lt Heq_m HaH_m HaS_m
    Hspecs Hdisj Hchk Hout0 Hpres0 HrunH HrunS.
  eapply (tile_scratchpad_demotion_multi_sound iw cfg context entries
            loH hiH stH ivH bodyH loS hiS stS ivS bodyS envH envS fuelH fuelS
            mH0 mS0 finalH finalS lo_v hi_v st_v
            Hctx HloH HhiH HstH HloS HhiS HstS Hout0 Hpres0); [|exact HrunH | exact HrunS].
  intros t cH cS cH' cS' Htr Hrel EgH EgS.
  exact (check_scratchpad_body_sound iw cfg context max_t specs entries init_eq init_affH init_affS
           ivH ivS bodyH bodyS envH envS fuelH fuelS t cH cS cH' cS'
           Hctx ltac:(lia) Hmax HdupT HdupS HaH_lt HaS_lt Heq_m
           (HaH_m t ltac:(lia)) (HaS_m t ltac:(lia)) Hspecs Hdisj Hchk Hrel EgH EgS).
Qed.

(** ** 7. Decidable 2-Kernel & 3-Kernel Tile-Stage Fusion Form *)

Record tile_stage_loop := {
  tsl_prefix : list structured_instruction;
  tsl_lower : nat;
  tsl_upper : nat;
  tsl_step : nat;
  tsl_induction : nat;
  tsl_body : structured_region;
}.

Fixpoint describe_tile_stage_loop (region : structured_region) : option tile_stage_loop :=
  match region with
  | RegionDo (ForInstruction lo hi st iv [] [] [] [] body) (RegionEnd ReturnExit []) =>
      if region_ends_yield_emptyb body then
        Some {| tsl_prefix := []; tsl_lower := lo; tsl_upper := hi; tsl_step := st;
                tsl_induction := iv; tsl_body := body |}
      else None
  | RegionDo instr next =>
      if fusion_primitiveb instr then
        match describe_tile_stage_loop next with
        | Some l => Some {| tsl_prefix := instr :: tsl_prefix l; tsl_lower := tsl_lower l;
                            tsl_upper := tsl_upper l; tsl_step := tsl_step l;
                            tsl_induction := tsl_induction l; tsl_body := tsl_body l |}
        | None => None
        end
      else None
  | _ => None
  end.

Definition flat_region (prefix : list structured_instruction) (lo hi st iv : nat) (body : structured_region) : structured_region :=
  fold_right RegionDo (RegionDo (ForInstruction lo hi st iv [] [] [] [] body) (RegionEnd ReturnExit [])) prefix.

Theorem describe_tile_stage_loop_sound : forall region loop,
  describe_tile_stage_loop region = Some loop ->
  region_ends_yield_emptyb (tsl_body loop) = true /\
  forallb fusion_primitiveb (tsl_prefix loop) = true /\
  region = flat_region (tsl_prefix loop) (tsl_lower loop) (tsl_upper loop)
             (tsl_step loop) (tsl_induction loop) (tsl_body loop).
Proof.
  induction region as [kind ids|instr next IH]; intros loop H; cbn in H; [discriminate|].
  destruct instr; cbn [fusion_primitiveb] in H; try discriminate.
  - destruct (describe_tile_stage_loop next) as [l|] eqn:En; [|discriminate]; injection H as <-; cbn.
    destruct (IH l eq_refl) as [Hy [Hp ->]]; repeat split; assumption.
  - destruct (describe_tile_stage_loop next) as [l|] eqn:En; [|discriminate]; injection H as <-; cbn.
    destruct (IH l eq_refl) as [Hy [Hp ->]]; repeat split; assumption.
  - destruct arguments, initial, results, types; try discriminate.
    destruct next as [[] [|? ?]|]; try discriminate.
    destruct (region_ends_yield_emptyb body) eqn:Hy; [|discriminate].
    injection H as <-; cbn; repeat split; assumption.
  - destruct (describe_tile_stage_loop next) as [l|] eqn:En; [|discriminate]; injection H as <-; cbn.
    destruct (IH l eq_refl) as [Hy [Hp ->]]; repeat split; assumption.
Qed.

(** Infer a structural SSA renaming table from two isomorphic structured regions. *)
Fixpoint infer_region_rename (r1 r2 : structured_region) : option (list (nat * nat)) :=
  match r1, r2 with
  | RegionEnd k1 ids1, RegionEnd k2 ids2 =>
      if exit_eqb k1 k2 && Nat.eqb (length ids1) (length ids2)
      then Some (combine ids1 ids2) else None
  | RegionDo i1 n1, RegionDo i2 n2 =>
      match infer_instr_rename i1 i2, infer_region_rename n1 n2 with
      | Some t1, Some t2 => Some (t1 ++ t2)
      | _, _ => None
      end
  | _, _ => None
  end
with infer_instr_rename (i1 i2 : structured_instruction) : option (list (nat * nat)) :=
  match i1, i2 with
  | ScalarInstruction r1 _ o1, ScalarInstruction r2 _ o2 =>
      if Nat.eqb (length o1) (length o2) then Some ((r1, r2) :: combine o1 o2) else None
  | FloatingInstruction r1 _ o1, FloatingInstruction r2 _ o2 =>
      if Nat.eqb (length o1) (length o2) then Some ((r1, r2) :: combine o1 o2) else None
  | LoadInstruction r1 v1 idx1, LoadInstruction r2 v2 idx2 =>
      if Nat.eqb (length idx1) (length idx2) then Some ((r1, r2) :: (v1, v2) :: combine idx1 idx2) else None
  | StoreInstruction v1 val1 idx1, StoreInstruction v2 val2 idx2 =>
      if Nat.eqb (length idx1) (length idx2) then Some ((v1, v2) :: (val1, val2) :: combine idx1 idx2) else None
  | DimInstruction r1 v1 d1, DimInstruction r2 v2 d2 =>
      Some [(r1, r2); (v1, v2); (d1, d2)]
  | GpuIdentityInstruction r1 _ o1, GpuIdentityInstruction r2 _ o2 =>
      if Nat.eqb (length o1) (length o2) then Some ((r1, r2) :: combine o1 o2) else None
  | IfInstruction c1 res1 _ y1 n1, IfInstruction c2 res2 _ y2 n2 =>
      if Nat.eqb (length res1) (length res2) then
        match infer_region_rename y1 y2, infer_region_rename n1 n2 with
        | Some ty, Some tn => Some ((c1, c2) :: combine res1 res2 ++ ty ++ tn)
        | _, _ => None
        end
      else None
  | ForInstruction lo1 hi1 st1 iv1 args1 init1 res1 _ b1,
    ForInstruction lo2 hi2 st2 iv2 args2 init2 res2 _ b2 =>
      if Nat.eqb (length args1) (length args2) &&
         Nat.eqb (length init1) (length init2) &&
         Nat.eqb (length res1) (length res2) then
        match infer_region_rename b1 b2 with
        | Some tb =>
            Some ((lo1, lo2) :: (hi1, hi2) :: (st1, st2) :: (iv1, iv2) ::
                  combine args1 args2 ++ combine init1 init2 ++ combine res1 res2 ++ tb)
        | None => None
        end
      else None
  | _, _ => None
  end.

(** Build initial [tile_env] from constants in a prefix instruction list. *)
Fixpoint prefix_tile_env (iw : index_width) (prefix : list structured_instruction) : tile_env :=
  match prefix with
  | [] => []
  | ScalarInstruction id op [] :: rest =>
      match scalar_instruction op, scalar_result op with
      | Constant c, Index =>
          if (0 <=? c) && (c <? scalar_half iw Index)
          then (id, TiConst c) :: prefix_tile_env iw rest
          else prefix_tile_env iw rest
      | _, _ => prefix_tile_env iw rest
      end
  | _ :: rest => prefix_tile_env iw rest
  end.

Lemma prefix_tile_env_models : forall iw cfg context fuel prefix env0 memory rem local final t,
  eval_instruction_prefix fuel iw cfg context prefix env0 memory = Returned (rem, (local, final)) ->
  tile_env_models iw t (prefix_tile_env iw prefix) local.
Proof.
  intros iw cfg context fuel prefix; revert fuel; induction prefix as [|instr rest IH];
    intros fuel env0 memory rem local final t Hrun; cbn [prefix_tile_env].
  - intros id info Hlk; discriminate.
  - cbn [eval_instruction_prefix] in Hrun.
    destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ectx; cbn [bind_execution] in Hrun; try discriminate.
    destruct fuel as [|fuel']; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) instr env0 memory)
      as [[mid sm]|r| |r|r] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
    pose proof (IH fuel' mid sm rem local final t Hrun) as Hrest.
    destruct instr; try exact Hrest.
    destruct operands; [|exact Hrest].
    destruct (scalar_instruction operation) as [c| | | | |] eqn:Eop; try exact Hrest.
    destruct (scalar_result operation) eqn:Eres; try exact Hrest.
    destruct ((0 <=? c) && (c <? scalar_half iw Index)) eqn:Ec; [|exact Hrest].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    unfold eval_instruction_in_context in Estep; rewrite Ectx in Estep; cbn [bind_execution lookup_scalars] in Estep.
    unfold eval_scalar, eval_scalar_payload in Estep; rewrite Eop, Eres in Estep.
    destruct (validate_scalar_operation iw operation); [|discriminate].
    destruct (scalar_arguments_check iw (scalar_operands operation) []); [|discriminate].
    cbn [bind_execution pack_scalar] in Estep.
    destruct (bind_fresh env0 result (ScalarBinding (make_bits iw Index c))) as [nxt|r| |r|r] eqn:Ebf;
      cbn [bind_execution] in Estep; try discriminate.
    injection Estep as <- _.
    eapply tile_env_models_cons; [| |exact Hrest].
    + eapply instruction_prefix_preserves_existing; [exact Hrun | eapply bind_fresh_lookup; exact Ebf].
    + pose proof (index_half_modulus iw).
      assert (Hwf : value_well_formed iw (Bits Index c)) by (unfold value_well_formed; lia).
      unfold make_bits; rewrite normalize_bits_small by exact Hwf; cbn; repeat split; lia.
Qed.

(** Extract exact constant value of an SSA ID from a prefix. *)
Fixpoint prefix_index_constant (prefix : list structured_instruction) (id : nat) : option Z :=
  match prefix with
  | [] => None
  | ScalarInstruction r op [] :: rest =>
      if Nat.eqb r id then
        match scalar_instruction op, scalar_result op with
        | Constant c, Index => Some c
        | _, _ => prefix_index_constant rest id
        end
      else prefix_index_constant rest id
  | _ :: rest => prefix_index_constant rest id
  end.

Lemma prefix_index_constant_sound : forall iw cfg context fuel prefix env0 memory rem local final id c,
  eval_instruction_prefix fuel iw cfg context prefix env0 memory = Returned (rem, (local, final)) ->
  prefix_index_constant prefix id = Some c ->
  0 <= c < scalar_half iw Index ->
  lookup_scalar local id = Returned (Bits Index c).
Proof.
  intros iw cfg context fuel prefix; revert fuel; induction prefix as [|instr rest IH];
    intros fuel env0 memory rem local final id c Hrun Hc Hrng; cbn in Hc; [discriminate|].
  cbn [eval_instruction_prefix] in Hrun.
  destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ectx; cbn [bind_execution] in Hrun; try discriminate.
  destruct fuel as [|fuel']; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) instr env0 memory)
    as [[mid sm]|r| |r|r] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
  destruct instr; try (eapply IH; eassumption).
  destruct operands; [|eapply IH; eassumption].
  destruct (Nat.eqb result id) eqn:Eid; [|eapply IH; eassumption].
  apply Nat.eqb_eq in Eid; subst result.
  destruct (scalar_instruction operation) as [c0| | | | |] eqn:Eop; try (eapply IH; eassumption).
  destruct (scalar_result operation) eqn:Eres; try (eapply IH; eassumption).
  injection Hc as ->.
  unfold eval_instruction_in_context in Estep; rewrite Ectx in Estep; cbn [bind_execution lookup_scalars] in Estep.
  unfold eval_scalar, eval_scalar_payload in Estep; rewrite Eop, Eres in Estep.
  destruct (validate_scalar_operation iw operation); [|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands operation) []); [|discriminate].
  cbn [bind_execution pack_scalar] in Estep.
  destruct (bind_fresh env0 id (ScalarBinding (make_bits iw Index c))) as [nxt|r| |r|r] eqn:Ebf;
    cbn [bind_execution] in Estep; try discriminate.
  injection Estep as <- _.
  pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Hrun id _ (bind_fresh_lookup _ _ _ _ Ebf)) as Hloc.
  pose proof (index_half_modulus iw).
  assert (Hwf : value_well_formed iw (Bits Index c)) by (unfold value_well_formed; lia).
  unfold make_bits in Hloc; rewrite normalize_bits_small in Hloc by exact Hwf.
  unfold lookup_scalar; rewrite Hloc; reflexivity.
Qed.

(** Check that a view parameter at position [p] has rank-1 unit-stride layout
    or multi-dim non-overlapping layout matching [tile_view_kind]. *)
Fixpoint static_values (cs : list (option Z)) : option (list Z) :=
  match cs with
  | [] => Some []
  | Some v :: rest => match static_values rest with Some tl => Some (v :: tl) | None => None end
  | None :: _ => None
  end.

Definition param_matches_tile_kindb (ty : runtime_type) (kind : tile_view_kind) : bool :=
  match ty with
  | MemrefType cs | FloatingMemrefType _ cs =>
      match kind with
      | TvFlat st =>
          (0 <? st) &&
          match constraint_offset cs, constraint_extents cs, constraint_strides cs with
          | Some 0, [Some _], [Some 1] => true
          | _, _, _ => false
          end
      | TvMultiDim st =>
          (0 <? st) &&
          match constraint_extents cs, constraint_strides cs with
          | _ :: tail_exts, Some s0 :: tail_strs =>
              (s0 =? st) &&
              match static_values tail_exts, static_values tail_strs with
              | Some es, Some ss =>
                  Nat.eqb (length es) (length ss) &&
                  forallb (fun str => 0 <? str) ss &&
                  (view_span es ss + 1 <=? st)
              | _, _ => false
              end
          | _, _ => false
          end
      end
  | _ => false
  end.

Lemma static_values_sound_list : forall (zs : list Z) (cs : list (option Z)),
  Forall2 known_dimension zs cs ->
  forall vals, static_values cs = Some vals -> zs = vals.
Proof.
  intros zs cs H; induction H; intros vals Hsv; cbn in Hsv.
  - injection Hsv as <-; reflexivity.
  - destruct y as [v|]; [|discriminate].
    cbn [known_dimension] in H; subst x.
    destruct (static_values l') as [tl|] eqn:Etl; [|discriminate].
    injection Hsv as <-; f_equal; apply IHForall2; reflexivity.
Qed.

Lemma param_matches_tile_kindb_sound :
  forall iw cfg (params : list (nat * runtime_type)) schema values entries p id ty b kind,
    input_contract_valid iw cfg (map snd params) schema values entries ->
    nth_error params p = Some (id, ty) ->
    nth_error values p = Some b ->
    param_matches_tile_kindb ty kind = true ->
    exists d, runtime_view_layout b = Some d /\ argument_view values p = Some d /\
      view_matches_tile_kind d kind.
Proof.
  intros iw cfg params schema values entries p id ty b kind Hcont Hp Hv Hchk.
  assert (Hsig : nth_error (map snd params) p = Some ty) by (rewrite nth_error_map, Hp; reflexivity).
  pose proof (input_contract_argument_type _ _ _ _ _ _ _ _ _ Hcont Hsig Hv) as Hty.
  assert (Hmem : exists d cs,
    runtime_view_layout b = Some d /\
    argument_view values p = Some d /\
    known_dimension (view_offset d) (constraint_offset cs) /\
    Forall2 known_dimension (view_extents d) (constraint_extents cs) /\
    Forall2 known_dimension (view_strides d) (constraint_strides cs) /\
    param_matches_tile_kindb (MemrefType cs) kind = true).
  { destruct ty as [|cs| |fmt cs]; cbn [param_matches_tile_kindb] in Hchk; try discriminate;
      destruct b; cbn in Hty; try discriminate.
    - apply runtime_memref_type_keeps_descriptor in Hty.
      destruct (memref_cast_type_guarantee _ _ _ _ Hty) as [_ [_ [_ [_ [Ho [He [Hs _]]]]]]].
      exists view, cs; repeat split; try assumption; unfold argument_view; rewrite Hv; reflexivity.
    - apply runtime_floating_memref_binding_spec in Hty as [_ [_ Hty]].
      destruct (memref_cast_type_guarantee _ _ _ _ Hty) as [_ [_ [_ [_ [Ho [He [Hs _]]]]]]].
      exists view, cs; repeat split; try assumption; unfold argument_view; rewrite Hv; reflexivity. }
  destruct Hmem as [d [cs [Hlay [Harg [Ho [Hext [Hstr Hchk']]]]]]].
  exists d; split; [exact Hlay | split; [exact Harg|]].
  destruct kind as [st|st]; cbn [param_matches_tile_kindb view_matches_tile_kind] in Hchk' |- *.
  - apply Bool.andb_true_iff in Hchk' as [HS Hrest]; apply Z.ltb_lt in HS.
    destruct (constraint_offset cs) as [[| |]|] eqn:Eo;
    destruct (constraint_extents cs) as [|[e|] [|? ?]] eqn:Ee;
    destruct (constraint_strides cs) as [|[[| [| |] |] |] [|? ?]] eqn:Es;
      try discriminate.
    cbn [known_dimension] in Ho.
    inversion Hstr as [|x xs ? ? Hs0 Hst0 E1]; inversion Hst0; subst; cbn [known_dimension] in Hs0; subst.
    split; [exact HS | split; [exact Ho | reflexivity]].
  - apply Bool.andb_true_iff in Hchk' as [HS Hrest]; apply Z.ltb_lt in HS.
    destruct (constraint_extents cs) as [|e0 tail_exts] eqn:Ee; [discriminate|].
    destruct (constraint_strides cs) as [|[s0|] tail_strs] eqn:Es; try discriminate.
    apply Bool.andb_true_iff in Hrest as [Hs0 Hrest]; apply Z.eqb_eq in Hs0; subst s0.
    destruct (static_values tail_exts) as [es|] eqn:Ees; [|discriminate].
    destruct (static_values tail_strs) as [ss|] eqn:Ess; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hrest; destruct Hrest as [[Hlen Hpos] Hspan].
    apply Nat.eqb_eq in Hlen; apply Z.leb_le in Hspan.
    inversion Hext as [|? ? ? ? _ Hext_tl Eext]; subst.
    inversion Hstr as [|? ? ? ? Hs0_eq Hstr_tl Estr]; subst; cbn [known_dimension] in Hs0_eq; subst.
    pose proof (static_values_sound_list _ _ Hext_tl es Ees) as ->.
    pose proof (static_values_sound_list _ _ Hstr_tl ss Ess) as ->.
    unfold view_leading_nonoverlapping; rewrite <- Eext, <- Estr; split; [exact HS|].
    repeat split; try exact Hlen; try exact Hspan.
    apply Forall_forall; intros s Hst; rewrite forallb_forall in Hpos; apply Z.ltb_lt; apply Hpos; exact Hst.
Qed.

Lemma param_is_memref_view : forall iw cfg (params : list (nat * runtime_type)) schema values entries p id ty b,
  input_contract_valid iw cfg (map snd params) schema values entries ->
  nth_error params p = Some (id, ty) ->
  nth_error values p = Some b ->
  (match ty with MemrefType _ | FloatingMemrefType _ _ => true | _ => false end) = true ->
  exists d, runtime_view_layout b = Some d /\ argument_view values p = Some d.
Proof.
  intros iw cfg params schema values entries p id ty b Hcont Hp Hv Hmem.
  assert (Hsig : nth_error (map snd params) p = Some ty) by (rewrite nth_error_map, Hp; reflexivity).
  pose proof (input_contract_argument_type _ _ _ _ _ _ _ _ _ Hcont Hsig Hv) as Hty.
  destruct ty; cbn in Hmem; try discriminate; destruct b; cbn in Hty; try discriminate;
    (eexists; split; [reflexivity | unfold argument_view; rewrite Hv; reflexivity]).
Qed.

(** Infer the tile-view kind of a parameter [v] from its type and a first
    row-stride hint (defaulting to [TvFlat 1] for rank-1 direct 1D, [TvFlat C]
    for rank-1 flat row-major when stride [C] is inferred, or [TvMultiDim S]
    for rank >= 2). *)
Fixpoint infer_view_flat_stride_region (v : nat) (tenv : tile_env) (iw : index_width) (max_t : Z)
    (body : structured_region) : option Z :=
  match body with
  | RegionEnd _ _ => None
  | RegionDo instr next =>
      let found :=
        match instr with
        | LoadInstruction _ view [idx] | StoreInstruction view _ [idx] =>
            if Nat.eqb view v then
              match tile_env_lookup tenv idx with
              | Some (TiRowMajor C _ _ _ _) => Some C
              | Some (TiOuterOff _ _) => Some 1
              | _ => None
              end
            else None
        | IfInstruction _ _ _ yes no =>
            match infer_view_flat_stride_region v tenv iw max_t yes with
            | Some c => Some c
            | None => infer_view_flat_stride_region v tenv iw max_t no
            end
        | ForInstruction lo hi st iv _ _ _ _ inner =>
            let tenv' :=
              match inner_loop_iv_info (scalar_half iw Index) max_t tenv lo hi st with
              | Some info => (iv, info) :: tenv
              | None => tenv
              end in
            infer_view_flat_stride_region v tenv' iw max_t inner
        | _ => None
        end in
      match found with
      | Some c => Some c
      | None =>
          let tenv' :=
            match instr with
            | ScalarInstruction id op ops =>
                match tile_scalar_transfer iw max_t tenv op ops with
                | Some info => (id, info) :: tenv
                | None => tenv
                end
            | _ => tenv
            end in
          infer_view_flat_stride_region v tenv' iw max_t next
      end
  end.

Definition infer_param_tile_kind (params : list (nat * runtime_type)) (v : nat)
    (tenv : tile_env) (iw : index_width) (max_t : Z) (body : structured_region) : option tile_view_kind :=
  match find_position v (map fst params) with
  | Some p =>
      match nth_error params p with
      | Some (_, MemrefType cs) | Some (_, FloatingMemrefType _ cs) =>
          match constraint_extents cs, constraint_strides cs with
          | [Some _], [Some 1] =>
              match infer_view_flat_stride_region v tenv iw max_t body with
              | Some C => Some (TvFlat C)
              | None => Some (TvFlat 1)
              end
          | _ :: _, Some s0 :: _ => Some (TvMultiDim s0)
          | _, _ => None
          end
      | _ => None
      end
  | None => None
  end.

(** ** 8. 2-Kernel Tile-Stage Fusion Plan, Decidable Checker, and Soundness *)

Record tile_stage_plan := {
  tsp_A : tile_stage_loop;
  tsp_B : tile_stage_loop;
  tsp_F : tile_stage_loop;
  tsp_PA : list structured_instruction;
  tsp_PB : list structured_instruction;
  tsp_FA : structured_region;
  tsp_FB : structured_region;
  tsp_sigma : list (nat * nat);
  tsp_rho : list (nat * nat);
  tsp_positionT : option nat; (* Some posT in A for producer-consumer; None for pure sibling *)
  tsp_positionTB : option nat; (* Some posTB in B for producer-consumer *)
  tsp_kindT : option tile_view_kind;
  tsp_lo : Z;
  tsp_hi : Z;
  tsp_step : Z;
}.

Definition find_shared_tile_intermediate
    (idsA idsB : list nat) (wA rB wB : list nat) (linked : nat -> nat -> bool) : option (nat * nat) :=
  match find (fun vA =>
    match find_position vA idsA with
    | Some pA =>
        existsb (fun vB =>
          match find_position vB idsB with
          | Some pB => linked pA pB
          | None => false
          end) (rB ++ wB)
    | None => false
    end) wA with
  | Some vA =>
      match find_position vA idsA with
      | Some pA =>
          match find (fun vB =>
            match find_position vB idsB with
            | Some pB => linked pA pB
            | None => false
            end) (rB ++ wB) with
          | Some vB =>
              match find_position vB idsB with
              | Some pB => Some (pA, pB)
              | None => None
              end
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Definition tile_stage_extract (iw : index_width)
    (paramsA : list (nat * runtime_type)) (bodyA : structured_region)
    (paramsB : list (nat * runtime_type)) (bodyB : structured_region)
    (paramsF : list (nat * runtime_type)) (bodyF : structured_region)
    (linked : nat -> nat -> bool) : option tile_stage_plan :=
  match describe_tile_stage_loop bodyA, describe_tile_stage_loop bodyB, describe_tile_stage_loop bodyF with
  | Some A, Some B, Some F =>
      match prefix_index_constant (tsl_prefix A) (tsl_lower A),
            prefix_index_constant (tsl_prefix A) (tsl_upper A),
            prefix_index_constant (tsl_prefix A) (tsl_step A) with
      | Some lo_c, Some hi_c, Some st_c =>
          match split_region_at (region_length (tsl_body A)) (tsl_body F) with
          | Some (FA, FB) =>
              let idsA := map fst paramsA in
              let idsB := map fst paramsB in
              let idsF := map fst paramsF in
              let PA := firstn (length (tsl_prefix A)) (tsl_prefix F) in
              let PB := skipn (length (tsl_prefix A)) (tsl_prefix F) in
              match infer_region_rename (tsl_body A) FA, infer_region_rename (tsl_body B) FB with
              | Some rA, Some rB =>
                  let sigma :=
                    combine idsA (firstn (length idsA) idsF) ++
                    combine (list_ids (tsl_prefix A)) (list_ids PA) ++
                    [(tsl_lower A, tsl_lower F); (tsl_upper A, tsl_upper F);
                     (tsl_step A, tsl_step F); (tsl_induction A, tsl_induction F)] ++ rA in
                  let rho :=
                    [(tsl_induction B, tsl_induction F)] ++
                    combine idsB (skipn (length idsA) idsF) ++
                    combine (list_ids (tsl_prefix B)) (list_ids PB) ++ rB in
                  let shared := find_shared_tile_intermediate idsA idsB
                    (region_store_views (tsl_body A)) (region_load_views (tsl_body B))
                    (region_store_views (tsl_body B)) linked in
                  let '(posT, posTB, kindT) :=
                    match shared with
                    | Some (pA, pB) =>
                        match nth_error idsA pA with
                        | Some vA =>
                            let tenvA := (tsl_induction A, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix A) in
                            (Some pA, Some pB, infer_param_tile_kind paramsA vA tenvA iw hi_c (tsl_body A))
                        | None => (None, None, None)
                        end
                    | None => (None, None, None)
                    end in
                  Some {| tsp_A := A; tsp_B := B; tsp_F := F;
                          tsp_PA := PA; tsp_PB := PB; tsp_FA := FA; tsp_FB := FB;
                          tsp_sigma := sigma; tsp_rho := rho;
                          tsp_positionT := posT; tsp_positionTB := posTB; tsp_kindT := kindT;
                          tsp_lo := lo_c; tsp_hi := hi_c; tsp_step := st_c |}
              | _, _ => None
              end
          | None => None
          end
      | _, _, _ => None
      end
  | _, _, _ => None
  end.

Definition view_is_memrefb (params : list (nat * runtime_type)) (v : nat) : bool :=
  match find_position v (map fst params) with
  | Some p =>
      match nth_error params p with
      | Some (_, MemrefType _) | Some (_, FloatingMemrefType _ _) => true
      | _ => false
      end
  | None => false
  end.

Definition pair_disjoint_or_sharedb (idsA idsB : list nat) (separations : list (nat * nat))
    (posT posTB : option nat) (vA vB : nat) : bool :=
  match find_position vA idsA, find_position vB idsB with
  | Some pA, Some pB =>
      match posT, posTB with
      | Some ptA, Some ptB =>
          (Nat.eqb pA ptA && Nat.eqb pB ptB) || separatedb separations pA (length idsA + pB)
      | _, _ => separatedb separations pA (length idsA + pB)
      end
  | _, _ => false
  end.

Definition tile_stage_kernel_checkb (iw : index_width)
    (paramsA paramsB paramsF : list (nat * runtime_type))
    (separations : list (nat * nat)) (linked : nat -> nat -> bool)
    (plan : tile_stage_plan) : bool :=
  let A := tsp_A plan in let B := tsp_B plan in let F := tsp_F plan in
  let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
  let sigma := rename_of (tsp_sigma plan) in let rho := rename_of (tsp_rho plan) in
  let topA := idsA ++ fusion_result_ids (tsl_prefix A) in
  let topB := idsB ++ fusion_result_ids (tsl_prefix B) in
  let suppA := tsl_induction A :: topA ++ region_defined_ids (tsl_body A) in
  let suppB := tsl_induction B :: topB ++ region_defined_ids (tsl_body B) in
  let lo_c := tsp_lo plan in let hi_c := tsp_hi plan in let st_c := tsp_step plan in
  let half := scalar_half iw Index in
  let ownedA :=
    match tsp_positionT plan, tsp_kindT plan with
    | Some pA, Some k => match nth_error idsA pA with Some vA => [(vA, k)] | None => [] end
    | _, _ => []
    end in
  let ownedB :=
    match tsp_positionTB plan, tsp_kindT plan with
    | Some pB, Some k => match nth_error idsB pB with Some vB => [(vB, k)] | None => [] end
    | _, _ => []
    end in
  let tenvA := (tsl_induction A, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix A) in
  let tenvB := (tsl_induction B, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix B) in
  let rA := region_load_views (tsl_body A) in
  let wA := region_store_views (tsl_body A) in
  let rB := region_load_views (tsl_body B) in
  let wB := region_store_views (tsl_body B) in
  (* Bounds & prefixes *)
  (0 <=? lo_c) && (lo_c <? half) && (0 <=? hi_c) && (hi_c <? half) &&
  (0 <? st_c) && (st_c <? half) &&
  (nat_list_eqb (fusion_load_views (tsl_prefix A)) []) &&
  (nat_list_eqb (fusion_load_views (tsl_prefix B)) []) &&
  (Nat.eqb (length idsF) (length idsA + length idsB)) &&
  (nat_list_eqb (map sigma idsA) (firstn (length idsA) idsF)) &&
  (nat_list_eqb (map rho idsB) (skipn (length idsA) idsF)) &&
  (renamed_primitivesb topA sigma (tsl_prefix A) (tsp_PA plan)) &&
  (renamed_primitivesb topB rho (tsl_prefix B) (tsp_PB plan)) &&
  (Nat.eqb (tsl_lower F) (sigma (tsl_lower A))) &&
  (Nat.eqb (tsl_upper F) (sigma (tsl_upper A))) &&
  (Nat.eqb (tsl_step F) (sigma (tsl_step A))) &&
  (Nat.eqb (tsl_induction F) (sigma (tsl_induction A))) &&
  (Nat.eqb (rho (tsl_induction B)) (sigma (tsl_induction A))) &&
  (memb (tsl_lower A) topA) && (memb (tsl_upper A) topA) && (memb (tsl_step A) topA) &&
  (bound_linkb idsA idsB (tsl_prefix A) (tsl_prefix B) linked (tsl_lower A) (tsl_lower B)) &&
  (bound_linkb idsA idsB (tsl_prefix A) (tsl_prefix B) linked (tsl_upper A) (tsl_upper B)) &&
  (bound_linkb idsA idsB (tsl_prefix A) (tsl_prefix B) linked (tsl_step A) (tsl_step B)) &&
  (* Body correspondence for arbitrary nested For/If/Load/Store/Floating/Scalar *)
  (match certify_scoped_structured_region suppA sigma (tsl_body A) (tsp_FA plan) with Some _ => true | None => false end) &&
  (match certify_scoped_structured_region suppB rho (tsl_body B) (tsp_FB plan) with Some _ => true | None => false end) &&
  (scoped_injectiveb suppA sigma) &&
  (scoped_injectiveb suppB rho) &&
  (* Local SSA freshness: A's body results don't collide with B's mapped support *)
  (forallb (fun id => negb (memb id topA)) (tsl_induction A :: region_defined_ids (tsl_body A))) &&
  (forallb (fun id => negb (memb id topB)) (tsl_induction B :: region_defined_ids (tsl_body B))) &&
  (forallb (fun id => negb (memb (sigma id) (map sigma (tsl_induction A :: topA) ++ map rho (topB ++ region_defined_ids (tsl_body B)))))
           (region_defined_ids (tsl_body A))) &&
  (forallb (fun id => negb (memb (rho id) (map sigma (tsl_induction A :: topA ++ region_defined_ids (tsl_body A)) ++ map rho topB)))
           (region_defined_ids (tsl_body B))) &&
  (negb (memb (sigma (tsl_induction A)) (map sigma topA ++ map rho topB))) &&
  (* All accessed views are memref parameters *)
  (forallb (view_is_memrefb paramsA) (rA ++ wA)) &&
  (forallb (view_is_memrefb paramsB) (rB ++ wB)) &&
  (* Shared tile intermediate layout & link check *)
  (match tsp_positionT plan, tsp_positionTB plan, tsp_kindT plan with
   | Some pA, Some pB, Some k =>
       linked pA pB &&
       match nth_error paramsA pA with Some (_, ty) => param_matches_tile_kindb ty k | None => false end &&
       match nth_error paramsB pB with Some (_, ty) => param_matches_tile_kindb ty k | None => false end
   | None, None, None => true
   | _, _, _ => false
   end) &&
  (* Tile-slice footprint check on BOTH A and B *)
  (check_region_tile_footprint iw hi_c st_c ownedA tenvA (tsl_body A)) &&
  (check_region_tile_footprint iw hi_c st_c ownedB tenvB (tsl_body B)) &&
  (* Separation / shared-intermediate check on all cross-stage pairs (wA x rB, rA x wB, wA x wB) *)
  (forallb (fun vA => forallb (fun vB => pair_disjoint_or_sharedb idsA idsB separations (tsp_positionT plan) (tsp_positionTB plan) vA vB) (rB ++ wB)) wA) &&
  (forallb (fun vA => forallb (fun vB => pair_disjoint_or_sharedb idsA idsB separations (tsp_positionT plan) (tsp_positionTB plan) vA vB) wB) rA).

Definition tile_stage_kernel_check (iw : index_width)
    (paramsA : list (nat * runtime_type)) (bodyA : structured_region)
    (paramsB : list (nat * runtime_type)) (bodyB : structured_region)
    (paramsF : list (nat * runtime_type)) (bodyF : structured_region)
    (separations : list (nat * nat)) (linked : nat -> nat -> bool) : option tile_stage_plan :=
  match tile_stage_extract iw paramsA bodyA paramsB bodyB paramsF bodyF linked with
  | Some plan =>
      if tile_stage_kernel_checkb iw paramsA paramsB paramsF separations linked plan
      then Some plan else None
  | None => None
  end.

Lemma region_top_in_defined : forall body id,
  In id (region_top_result_ids body) -> In id (region_defined_ids body).
Proof.
  induction body as [kind ids|instr next IH]; intros id Hin; cbn in *; [contradiction|].
  apply in_app_or in Hin as [H1|H2]; apply in_or_app; [left | right; apply IH; exact H2].
  destruct instr; cbn in *; try exact H1; apply in_or_app; left; exact H1.
Qed.

Lemma scoped_structured_region_top_results : forall scope rename body renamed,
  scoped_structured_region scope rename body renamed ->
  forall x, In x (region_top_result_ids renamed) ->
    exists y, In y (region_top_result_ids body) /\ x = rename y.
Proof.
  induction body as [kind ids|instr next IH]; intros [kind' ids'|instr' next'] Hrel x Hin;
    cbn [scoped_structured_region region_top_result_ids] in *; try contradiction.
  destruct Hrel as [Hi Hn].
  apply in_app_or in Hin as [Hx|Hx].
  - assert (Hres : exists y, In y (instruction_result_ids instr) /\ x = rename y).
    { destruct instr; cbn in Hi;
        try (destruct Hi as [_ Hren]; discriminate);
        try (destruct Hi as [_ Hren]; injection Hren as Heqi; subst instr'; cbn in Hx; contradiction);
        try (destruct Hi as [_ Hren]; injection Hren as Heqi; subst instr';
             cbn in Hx |- *; destruct Hx as [Hx|[]]; eexists; split; [left; reflexivity | symmetry; exact Hx]).
      - destruct instr'; cbn in Hi; try (destruct Hi as [_ Hren]; discriminate).
        destruct Hi as [Heq _]; inversion Heq; subst; cbn in Hx |- *;
          apply in_map_iff in Hx as [y [<- Hy]]; exists y; auto.
      - destruct instr'; cbn in Hi; try (destruct Hi as [_ Hren]; discriminate).
        destruct Hi as [Heq _]; inversion Heq; subst; cbn in Hx |- *;
          apply in_map_iff in Hx as [y [<- Hy]]; exists y; auto. }
    destruct Hres as [y [Hy ->]]; exists y; split; [apply in_or_app; left; exact Hy | reflexivity].
  - destruct (IH next' Hn x Hx) as [y [Hy ->]]; exists y; split; [apply in_or_app; right; exact Hy | reflexivity].
Qed.

(** Helper: if an environment [env] starts with [ids] bound and all others [None],
    then running [eval_instruction_prefix] leaves every ID outside [ids ++ fusion_result_ids prefix]
    as [None]. *)
Lemma argument_environment_outside : forall arguments id,
  ~ In id (argument_ids arguments) ->
  argument_environment arguments id = None.
Proof.
  induction arguments as [|a rest IH]; intros id Hnot; cbn in *; [reflexivity|].
  destruct (Nat.eqb id (argument_identity a)) eqn:Eq.
  - apply Nat.eqb_eq in Eq; exfalso; apply Hnot; left; symmetry; exact Eq.
  - apply IH; intro Hin; apply Hnot; right; exact Hin.
Qed.

Lemma prefix_outside_results : forall instrs fuel iw cfg context env m rem loc fin id,
  eval_instruction_prefix fuel iw cfg context instrs env m = Returned (rem, (loc, fin)) ->
  ~ In id (fusion_result_ids instrs) ->
  loc id = env id.
Proof.
  induction instrs as [|i rest IH]; intros fuel iw cfg context env m rem loc fin id Hrun Hnot;
    cbn [eval_instruction_prefix] in Hrun.
  - injection Hrun as _ <- _; reflexivity.
  - destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Hrun; try discriminate.
    destruct fuel as [|fuel']; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) i env m)
      as [[mid sm]|r| |r|r] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
    cbn [fusion_result_ids flat_map] in Hnot.
    rewrite (IH _ _ _ _ _ _ _ _ _ id Hrun (fun H => Hnot (in_or_app _ _ _ (or_intror H)))).
    eapply eval_instruction_outside_results; [exact Estep | intro H; apply Hnot, in_or_app; left; exact H].
Qed.

(** ** Main 2-Kernel Tile-Stage Fusion Theorem ([tile_stage_kernel_fusion])

    Mirrors [SameIndexForm.same_index_kernel_fusion], generalized to arbitrary
    nested [For]/[If]/[Load]/[Store]/[Floating]/[Scalar] tile loops!
    Handles BOTH producer-consumer fusion ([tsp_positionT = Some pT]) and
    sibling horizontal fusion ([tsp_positionT = None]). *)
Theorem tile_stage_kernel_fusion :
  forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA schemaB
         separations linked plan
         argsA argsB argumentsA argumentsB argumentsF entriesA entriesB
         fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF,
    check_execution_context iw context = Returned tt ->
    tile_stage_kernel_check iw paramsA bodyA paramsB bodyB paramsF bodyF separations linked = Some plan ->
    (forall p q, linked p q = true -> nth_error argsA p = nth_error argsB q) ->
    NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
    attach_arguments paramsA argsA = Returned argumentsA ->
    attach_arguments paramsB argsB = Returned argumentsB ->
    attach_arguments paramsF (argsA ++ argsB) = Returned argumentsF ->
    input_contract_valid iw cfg (map snd paramsA) schemaA argsA entriesA ->
    input_contract_valid iw cfg (map snd paramsB) schemaB argsB entriesB ->
    Forall (argument_separation (argsA ++ argsB)) separations ->
    byte_memory_equiv finalA MB0 ->
    eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0 = Returned (valuesA, finalA) ->
    eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0 = Returned (valuesB, finalB) ->
    eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0 = Returned (valuesF, finalF) ->
    byte_memory_equiv finalB finalF /\
    (forall pT, tsp_positionT plan = Some pT ->
       exists view, argument_view argsA pT = Some view /\
         byte_memory_equiv_outside (view_allocation view) finalB finalF).
Proof.
  intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA schemaB
    separations linked plan argsA argsB argumentsA argumentsB argumentsF entriesA entriesB
    fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
    Hctx Hchk Hlink HidsA HidsB HidsF HattA HattB HattF HcontA HcontB Hsep HeqMB0 HrunA HrunB HrunF.
  unfold tile_stage_kernel_check in Hchk.
  destruct (tile_stage_extract iw paramsA bodyA paramsB bodyB paramsF bodyF linked) as [found|] eqn:Eext; [|discriminate].
  destruct (tile_stage_kernel_checkb iw paramsA paramsB paramsF separations linked found) eqn:Hval; [|discriminate].
  injection Hchk as <-.
  (* Unpack extraction *)
  unfold tile_stage_extract in Eext.
  destruct (describe_tile_stage_loop bodyA) as [A|] eqn:EdA; [|discriminate].
  destruct (describe_tile_stage_loop bodyB) as [B|] eqn:EdB; [|discriminate].
  destruct (describe_tile_stage_loop bodyF) as [F|] eqn:EdF; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix A) (tsl_lower A)) as [lo_c|] eqn:EloC; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix A) (tsl_upper A)) as [hi_c|] eqn:EhiC; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix A) (tsl_step A)) as [st_c|] eqn:EstC; [|discriminate].
  destruct (split_region_at (region_length (tsl_body A)) (tsl_body F)) as [[FA FB]|] eqn:Espl; [|discriminate].
  destruct (infer_region_rename (tsl_body A) FA) as [rA_tab|] eqn:EirA; [|discriminate].
  destruct (infer_region_rename (tsl_body B) FB) as [rB_tab|] eqn:EirB; [|discriminate].
  destruct (match find_shared_tile_intermediate (map fst paramsA) (map fst paramsB)
                    (region_store_views (tsl_body A)) (region_load_views (tsl_body B))
                    (region_store_views (tsl_body B)) linked with
            | Some (pA, pB) =>
                match nth_error (map fst paramsA) pA with
                | Some vA => (Some pA, Some pB, infer_param_tile_kind paramsA vA
                                ((tsl_induction A, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix A)) iw hi_c (tsl_body A))
                | None => (None, None, None)
                end
            | None => (None, None, None)
            end) as [[posT posTB] kindT] eqn:Esh.
  injection Eext as <-.
  destruct (describe_tile_stage_loop_sound _ _ EdA) as [HyA [HprimPA ->]].
  destruct (describe_tile_stage_loop_sound _ _ EdB) as [HyB [HprimPB ->]].
  destruct (describe_tile_stage_loop_sound _ _ EdF) as [HyF [HprimPF ->]].
  destruct (split_region_at_sound _ _ _ _ Espl) as [HyFA EappF].
  (* Unpack checkb in O(n) time *)
  unfold tile_stage_kernel_checkb in Hval;
    cbn [tsp_A tsp_B tsp_F tsp_lo tsp_hi tsp_step tsp_PA tsp_PB tsp_FA tsp_FB tsp_sigma tsp_rho tsp_positionT tsp_positionTB tsp_kindT] in Hval |- *;
    cbv zeta in Hval.
  apply Bool.andb_true_iff in Hval as [Hval HsepRW].
  apply Bool.andb_true_iff in Hval as [Hval HsepWR].
  apply Bool.andb_true_iff in Hval as [Hval HfpB].
  apply Bool.andb_true_iff in Hval as [Hval HfpA].
  apply Bool.andb_true_iff in Hval as [Hval HsharedOk].
  apply Bool.andb_true_iff in Hval as [Hval HmemB].
  apply Bool.andb_true_iff in Hval as [Hval HmemA].
  apply Bool.andb_true_iff in Hval as [Hval HivFresh].
  apply Bool.andb_true_iff in Hval as [Hval HdisjB].
  apply Bool.andb_true_iff in Hval as [Hval HdisjA].
  apply Bool.andb_true_iff in Hval as [Hval HfrB].
  apply Bool.andb_true_iff in Hval as [Hval HfrA].
  apply Bool.andb_true_iff in Hval as [Hval HinjB].
  apply Bool.andb_true_iff in Hval as [Hval HinjA].
  apply Bool.andb_true_iff in Hval as [Hval HscB].
  apply Bool.andb_true_iff in Hval as [Hval HscA].
  apply Bool.andb_true_iff in Hval as [Hval HlnkSt].
  apply Bool.andb_true_iff in Hval as [Hval HlnkHi].
  apply Bool.andb_true_iff in Hval as [Hval HlnkLo].
  apply Bool.andb_true_iff in Hval as [Hval HstMem].
  apply Bool.andb_true_iff in Hval as [Hval HhiMem].
  apply Bool.andb_true_iff in Hval as [Hval HloMem].
  apply Bool.andb_true_iff in Hval as [Hval HivLink].
  apply Bool.andb_true_iff in Hval as [Hval HivF].
  apply Bool.andb_true_iff in Hval as [Hval HstF].
  apply Bool.andb_true_iff in Hval as [Hval HhiF].
  apply Bool.andb_true_iff in Hval as [Hval HloF].
  apply Bool.andb_true_iff in Hval as [Hval HrenPB].
  apply Bool.andb_true_iff in Hval as [Hval HrenPA].
  apply Bool.andb_true_iff in Hval as [Hval HrhoP].
  apply Bool.andb_true_iff in Hval as [Hval HsigP].
  apply Bool.andb_true_iff in Hval as [Hval HlenF].
  apply Bool.andb_true_iff in Hval as [Hval HlfB].
  apply Bool.andb_true_iff in Hval as [Hval HlfA].
  apply Bool.andb_true_iff in Hval as [Hval Hst_lt].
  apply Bool.andb_true_iff in Hval as [Hval Hst_pos].
  apply Bool.andb_true_iff in Hval as [Hval Hhi_lt].
  apply Bool.andb_true_iff in Hval as [Hval Hhi_ge].
  apply Bool.andb_true_iff in Hval as [Hlo_ge Hlo_lt].
  apply Z.leb_le in Hlo_ge, Hhi_ge; apply Z.ltb_lt in Hlo_lt, Hhi_lt, Hst_pos, Hst_lt.
  apply nat_list_eqb_spec in HlfA, HlfB, HsigP, HrhoP.
  apply Nat.eqb_eq in HlenF, HloF, HhiF, HstF, HivF, HivLink.
  apply renamed_primitivesb_sound in HrenPA, HrenPB.
  apply memb_sound in HloMem, HhiMem, HstMem.
  apply scoped_injectiveb_sound in HinjA, HinjB.
  destruct (certify_scoped_structured_region _ _ (tsl_body A) FA) as [HscopedA|] eqn:EscA'; [|discriminate].
  destruct (certify_scoped_structured_region _ _ (tsl_body B) FB) as [HscopedB|] eqn:EscB'; [|discriminate].
  set (PA := firstn (length (tsl_prefix A)) (tsl_prefix F)) in *.
  set (PB := skipn (length (tsl_prefix A)) (tsl_prefix F)) in *.
  set (sigma := rename_of (combine (map fst paramsA) (firstn (length (map fst paramsA)) (map fst paramsF)) ++
         combine (list_ids (tsl_prefix A)) (list_ids PA) ++
         (tsl_lower A, tsl_lower F) :: (tsl_upper A, tsl_upper F) :: (tsl_step A, tsl_step F) :: (tsl_induction A, tsl_induction F) :: rA_tab)) in *.
  set (rho := rename_of ((tsl_induction B, tsl_induction F) ::
         combine (map fst paramsB) (skipn (length (map fst paramsA)) (map fst paramsF)) ++
         combine (list_ids (tsl_prefix B)) (list_ids PB) ++ rB_tab)) in *.
  set (EA0 := argument_environment argumentsA) in *.
  set (EB0 := argument_environment argumentsB) in *.
  set (EF0 := argument_environment argumentsF) in *.
  pose proof (attach_length _ _ _ HattA) as HlenA; pose proof (attach_length _ _ _ HattB) as HlenB.
  (* Parameter correspondence *)
  assert (HparamsA : forall id, In id (map fst paramsA) -> EA0 id <> None /\ EA0 id = EF0 (sigma id)).
  { intros id Hin; apply In_nth_error in Hin as [p Hp].
    destruct (attach_lookup _ _ _ _ _ HidsA HattA Hp) as [val [Hva Heva]].
    assert (Hbnd : (p < length (map fst paramsA))%nat) by (apply nth_error_Some; congruence).
    assert (HpF : nth_error (map fst paramsF) p = Some (sigma id)).
    { rewrite <- (firstn_skipn (length (map fst paramsA)) (map fst paramsF)), nth_error_app1 by (rewrite length_firstn; lia).
      rewrite <- HsigP, nth_error_map, Hp; reflexivity. }
    destruct (attach_lookup _ _ _ _ _ HidsF HattF HpF) as [val' [Hvf Hevf]].
    rewrite nth_error_app1 in Hvf by lia; rewrite Hva in Hvf; injection Hvf as <-.
    unfold EA0, EF0; rewrite Heva, Hevf; split; [discriminate | reflexivity]. }
  assert (HparamsB : forall id, In id (map fst paramsB) -> EB0 id <> None /\ EB0 id = EF0 (rho id)).
  { intros id Hin; apply In_nth_error in Hin as [q Hq].
    destruct (attach_lookup _ _ _ _ _ HidsB HattB Hq) as [val [Hvb Hevb]].
    assert (HpF : nth_error (map fst paramsF) (length (map fst paramsA) + q)%nat = Some (rho id)).
    { rewrite <- (firstn_skipn (length (map fst paramsA)) (map fst paramsF)), nth_error_app2 by (rewrite length_firstn; lia).
      rewrite length_firstn, Nat.min_l by lia; replace (length (map fst paramsA) + q - length (map fst paramsA))%nat with q by lia.
      rewrite <- HrhoP, nth_error_map, Hq; reflexivity. }
    destruct (attach_lookup _ _ _ _ _ HidsF HattF HpF) as [val' [Hvf Hevf]].
    rewrite nth_error_app2 in Hvf by lia; rewrite HlenA in Hvf.
    replace (length (map fst paramsA) + q - length (map fst paramsA))%nat with q in Hvf by lia.
    rewrite Hvb in Hvf; injection Hvf as <-.
    unfold EB0, EF0; rewrite Hevb, Hevf; split; [discriminate | reflexivity]. }
  (* Unpack flat_loop_region_returned for A, B, F *)
  unfold flat_region in HrunA, HrunB, HrunF.
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HrunA)
    as [remA [EA [mA0 [loV [hiV [stV [HprefA [HloA [HhiA [HstA HloopA]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HrunB)
    as [remB [EB [mB0 [loB' [hiB' [stB' [HprefB [HloB [HhiB [HstB HloopB]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HrunF)
    as [remF [EF [mF0 [loF' [hiF' [stF' [HprefF [HloF' [HhiF' [HstF' HloopF]]]]]]]]]].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimPA HprefA) as ->.
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimPB HprefB) as ->.
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimPF HprefF) as ->.
  assert (Hpf_split : tsl_prefix F = PA ++ PB) by (unfold PA, PB; symmetry; apply firstn_skipn).
  rewrite Hpf_split in HprefF, HprimPF.
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ HprefF) as [remF1 [EFa [mFa [HprefFA HprefFB]]]].
  rewrite forallb_app in HprimPF; apply Bool.andb_true_iff in HprimPF as [HprimFA HprimFB].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimFA HprefFA) as ->.
  (* Transport prefix A and prefix B *)
  assert (Hinj_topA : scoped_renaming_injective (fun id => In id (map fst paramsA ++ fusion_result_ids (tsl_prefix A))) sigma).
  { eapply scoped_renaming_injective_subset; [|exact HinjA]; intros id Hin; right; apply in_or_app; left; exact Hin. }
  assert (Hinj_topB : scoped_renaming_injective (fun id => In id (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) rho).
  { eapply scoped_renaming_injective_subset; [|exact HinjB]; intros id Hin; right; apply in_or_app; left; exact Hin. }
  assert (Harg_idsA : argument_ids argumentsA = map fst paramsA).
  { destruct (attach_arguments_exact _ _ _ HattA) as [Hsig _]; rewrite <- Hsig; unfold argument_signature; rewrite map_map; reflexivity. }
  assert (Harg_idsB : argument_ids argumentsB = map fst paramsB).
  { destruct (attach_arguments_exact _ _ _ HattB) as [Hsig _]; rewrite <- Hsig; unfold argument_signature; rewrite map_map; reflexivity. }
  assert (Harg_idsF : argument_ids argumentsF = map fst paramsF).
  { destruct (attach_arguments_exact _ _ _ HattF) as [Hsig _]; rewrite <- Hsig; unfold argument_signature; rewrite map_map; reflexivity. }
  assert (HstartA : scoped_renamed_environment (fun id => In id (map fst paramsA ++ fusion_result_ids (tsl_prefix A))) sigma EA0 EF0).
  { intros id Hin; apply in_app_or in Hin as [Hp|Hr]; [exact (proj2 (HparamsA id Hp))|].
    pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ HprimPA HprefA Hr) as HnoneA.
    pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ (sigma id) HprimFA HprefFA) as HnoneF.
    rewrite (renamed_primitives_results _ _ _ _ HrenPA) in HnoneF.
    rewrite HnoneA, HnoneF; [reflexivity | apply in_map; exact Hr]. }
  destruct (primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HprimPA HrenPA Hinj_topA HstartA
              (fun v Hv => ltac:(rewrite HlfA in Hv; contradiction)) HprefA HprefFA) as [_ [_ HrelFA]].
  assert (HstartB : scoped_renamed_environment (fun id => In id (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) rho EB0 EFa).
  { intros id Hin; apply in_app_or in Hin as [Hp|Hr].
    - destruct (HparamsB id Hp) as [Hne Heq]; destruct (EB0 id) as [v|] eqn:Ev; [|contradiction].
      rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefFA _ _ (eq_sym Heq)); reflexivity.
    - pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ HprimPB HprefB Hr) as HnoneB.
      pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ (rho id) HprimFB HprefFB) as HnoneF.
      rewrite (renamed_primitives_results _ _ _ _ HrenPB) in HnoneF.
      rewrite HnoneB, HnoneF; [reflexivity | apply in_map; exact Hr]. }
  destruct (primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HprimPB HrenPB Hinj_topB HstartB
              (fun v Hv => ltac:(rewrite HlfB in Hv; contradiction)) HprefB HprefFB) as [_ [_ HrelFB]].
  (* Top environments agree with EF *)
  assert (HtopA : forall id, In id (map fst paramsA ++ fusion_result_ids (tsl_prefix A)) -> EA id <> None /\ EA id = EF (sigma id)).
  { intros id Hin; assert (Hne : EA id <> None).
    { apply in_app_or in Hin as [Hp|Hr].
      - destruct (EA0 id) as [v|] eqn:Ev; [|exfalso; exact (proj1 (HparamsA id Hp) Ev)].
        rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefA _ _ Ev); discriminate.
      - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ HprimPA HprefA Hr). }
    split; [exact Hne|]; pose proof (HrelFA id Hin) as Erel; rewrite Erel in Hne |- *.
    destruct (EFa (sigma id)) as [v|] eqn:Efa; [|exfalso; apply Hne; reflexivity].
    rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefFB _ _ Efa); reflexivity. }
  assert (HtopB : forall id, In id (map fst paramsB ++ fusion_result_ids (tsl_prefix B)) -> EB id <> None /\ EB id = EF (rho id)).
  { intros id Hin; split; [|exact (HrelFB id Hin)].
    apply in_app_or in Hin as [Hp|Hr].
    - destruct (EB0 id) as [v|] eqn:Ev; [|exfalso; exact (proj1 (HparamsB id Hp) Ev)].
      rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ Ev); discriminate.
    - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ HprimPB HprefB Hr). }
  (* Bounds match across A, B, F *)
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ HprefA EloC (conj Hlo_ge Hlo_lt)) as Hlo_val.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ HprefA EhiC (conj Hhi_ge Hhi_lt)) as Hhi_val.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ HprefA EstC (conj (Z.lt_le_incl _ _ Hst_pos) Hst_lt)) as Hst_val.
  rewrite Hlo_val in HloA; injection HloA as <-.
  rewrite Hhi_val in HhiA; injection HhiA as <-.
  rewrite Hst_val in HstA; injection HstA as <-.
  assert (HsameF : forall id, In id (map fst paramsA ++ fusion_result_ids (tsl_prefix A)) -> lookup_scalar EF (sigma id) = lookup_scalar EA id).
  { intros id Hin; unfold lookup_scalar; rewrite (proj2 (HtopA id Hin)); reflexivity. }
  assert (HloF_val : lookup_scalar EF (tsl_lower F) = Returned (Bits Index lo_c)) by (rewrite HloF, (HsameF _ HloMem); exact Hlo_val).
  assert (HhiF_val : lookup_scalar EF (tsl_upper F) = Returned (Bits Index hi_c)) by (rewrite HhiF, (HsameF _ HhiMem); exact Hhi_val).
  assert (HstF_val : lookup_scalar EF (tsl_step F) = Returned (Bits Index st_c)) by (rewrite HstF, (HsameF _ HstMem); exact Hst_val).
  rewrite HloF_val in HloF'; injection HloF' as <-.
  rewrite HhiF_val in HhiF'; injection HhiF' as <-.
  rewrite HstF_val in HstF'; injection HstF' as <-.
  pose proof (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Hlink HidsA HidsB HattA HattB HlnkLo) as HblLo.
  pose proof (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Hlink HidsA HidsB HattA HattB HlnkHi) as HblHi.
  pose proof (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Hlink HidsA HidsB HattA HattB HlnkSt) as HblSt.
  assert (HallPA : forall id, In id (map fst paramsA) -> EA0 id <> None) by (intros id Hin; exact (proj1 (HparamsA id Hin))).
  assert (HsameB : forall a b, bound_link (tsl_prefix A) (tsl_prefix B) (map fst paramsA) (map fst paramsB) EA0 EB0 a b -> lookup_scalar EB b = lookup_scalar EA a).
  { intros a b Hbl; unfold lookup_scalar; rewrite (bound_link_value iw cfg context (tsl_prefix A) (tsl_prefix B) (map fst paramsA) (map fst paramsB) _ _ _ _ _ _ _ _ _ _ _ _ _ _ HallPA Hbl HprefA HprefB); reflexivity. }
  assert (HloB_val : lookup_scalar EB (tsl_lower B) = Returned (Bits Index lo_c)) by (rewrite (HsameB _ _ HblLo); exact Hlo_val).
  assert (HhiB_val : lookup_scalar EB (tsl_upper B) = Returned (Bits Index hi_c)) by (rewrite (HsameB _ _ HblHi); exact Hhi_val).
  assert (HstB_val : lookup_scalar EB (tsl_step B) = Returned (Bits Index st_c)) by (rewrite (HsameB _ _ HblSt); exact Hst_val).
  rewrite HloB_val in HloB; injection HloB as <-.
  rewrite HhiB_val in HhiB; injection HhiB as <-.
  rewrite HstB_val in HstB; injection HstB as <-.
  (* Prepare owned views & views_bound_in *)
  set (ownedA := match posT, kindT with Some pA, Some k => match nth_error (map fst paramsA) pA with Some vA => [(vA, k)] | None => [] end | _, _ => [] end) in *.
  set (ownedB := match posTB, kindT with Some pB, Some k => match nth_error (map fst paramsB) pB with Some vB => [(vB, k)] | None => [] end | _, _ => [] end) in *.
  assert (Hshared_views :
    match posT, posTB, kindT with
    | Some pA, Some pB, Some k =>
        exists vA vB bT dT,
          nth_error (map fst paramsA) pA = Some vA /\
          nth_error (map fst paramsB) pB = Some vB /\
          EA vA = Some bT /\ EB vB = Some bT /\
          runtime_view_layout bT = Some dT /\
          argument_view argsA pA = Some dT /\
          view_matches_tile_kind dT k /\
          0 < tile_view_stride k
    | None, None, None => True
    | _, _, _ => False
    end).
  { destruct posT as [pA|], posTB as [pB|], kindT as [k|]; try discriminate; [|exact I].
    repeat rewrite Bool.andb_true_iff in HsharedOk; destruct HsharedOk as [[HlkT HmtA] HmtB].
    destruct (nth_error paramsA pA) as [[vA tyA]|] eqn:Epa; [|discriminate].
    destruct (nth_error paramsB pB) as [[vB tyB]|] eqn:Epb; [|discriminate].
    assert (Hva_nth : nth_error (map fst paramsA) pA = Some vA) by (rewrite nth_error_map, Epa; reflexivity).
    assert (Hvb_nth : nth_error (map fst paramsB) pB = Some vB) by (rewrite nth_error_map, Epb; reflexivity).
    destruct (attach_lookup _ _ _ _ _ HidsA HattA Hva_nth) as [bT [HbT HevA]].
    destruct (attach_lookup _ _ _ _ _ HidsB HattB Hvb_nth) as [bT' [HbT' HevB]].
    rewrite <- (Hlink _ _ HlkT), HbT in HbT'; injection HbT' as <-.
    destruct (param_matches_tile_kindb_sound _ _ _ _ _ _ _ _ _ _ _ HcontA Epa HbT HmtA) as [dT [HlayT [HargT HvkT]]].
    exists vA, vB, bT, dT; repeat split; try assumption.
    - eapply prefix_preserves; [exact HprefA | exact HevA].
    - eapply prefix_preserves; [exact HprefB | exact HevB].
    - destruct k; cbn in HvkT |- *; destruct HvkT; assumption. }
  assert (Hviews_A : views_bound_in (region_load_views (tsl_body A) ++ region_store_views (tsl_body A)) ownedA EA).
  { intros v Hv; rewrite forallb_forall in HmemA; specialize (HmemA v Hv).
    unfold view_is_memrefb in HmemA; destruct (find_position v (map fst paramsA)) as [p|] eqn:Efp; [|discriminate].
    destruct (nth_error paramsA p) as [[id ty]|] eqn:Ep; [|discriminate].
    apply find_position_sound in Efp; assert (Eid : id = v) by (rewrite nth_error_map, Ep in Efp; injection Efp; congruence); subst id.
    destruct (attach_lookup _ _ _ _ _ HidsA HattA Efp) as [b [Hb Hev]].
    destruct (param_is_memref_view _ _ _ _ _ _ _ _ _ _ HcontA Ep Hb HmemA) as [d [Hlay _]].
    exists b, d; split; [eapply prefix_preserves; [exact HprefA | exact Hev] | split; [exact Hlay|]].
    unfold ownedA; destruct posT as [pA|], posTB as [pB|], kindT as [k|]; try contradiction; try exact I.
    destruct Hshared_views as [vA [vB [bT [dT [HvA [_ [HeA [_ [HlT [_ [HvkT _]]]]]]]]]]].
    rewrite HvA; cbn [lookup_owned_view]; destruct (Nat.eqb v vA) eqn:Eqv; [|exact I].
    apply Nat.eqb_eq in Eqv; subst v.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefA _ _ Hev) as Hev'.
    rewrite Hev' in HeA; injection HeA as <-; rewrite Hlay in HlT; injection HlT as <-; exact HvkT. }
  assert (Hviews_B : views_bound_in (region_load_views (tsl_body B) ++ region_store_views (tsl_body B)) ownedB EB).
  { intros v Hv; rewrite forallb_forall in HmemB; specialize (HmemB v Hv).
    unfold view_is_memrefb in HmemB; destruct (find_position v (map fst paramsB)) as [q|] eqn:Efp; [|discriminate].
    destruct (nth_error paramsB q) as [[id ty]|] eqn:Eq; [|discriminate].
    apply find_position_sound in Efp; assert (Eid : id = v) by (rewrite nth_error_map, Eq in Efp; injection Efp; congruence); subst id.
    destruct (attach_lookup _ _ _ _ _ HidsB HattB Efp) as [b [Hb Hev]].
    destruct (param_is_memref_view _ _ _ _ _ _ _ _ _ _ HcontB Eq Hb HmemB) as [d [Hlay _]].
    exists b, d; split; [eapply prefix_preserves; [exact HprefB | exact Hev] | split; [exact Hlay|]].
    unfold ownedB; destruct posT as [pA|], posTB as [pB|], kindT as [k|]; try contradiction; try exact I.
    destruct Hshared_views as [vA [vB [bT [dT [_ [HvB [_ [HeB [HlT [_ [HvkT _]]]]]]]]]]].
    rewrite HvB; cbn [lookup_owned_view]; destruct (Nat.eqb v vB) eqn:Eqv; [|exact I].
    apply Nat.eqb_eq in Eqv; subst v.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ Hev) as Hev'.
    rewrite Hev' in HeB; injection HeB as <-; rewrite Hlay in HlT; injection HlT as <-; exact HvkT. }
  apply views_bound_in_app in Hviews_A as [HrA HwA].
  apply views_bound_in_app in Hviews_B as [HrB HwB].
  (* Cross-stage view separation or shared tile-owned intermediate *)
  assert (Hcross : forall vA vB bA dA bB dB,
    ((In vA (region_store_views (tsl_body A)) /\ In vB (region_load_views (tsl_body B))) \/
     (In vA (region_load_views (tsl_body A)) /\ In vB (region_store_views (tsl_body B))) \/
     (In vA (region_store_views (tsl_body A)) /\ In vB (region_store_views (tsl_body B)))) ->
    EA vA = Some bA -> runtime_view_layout bA = Some dA ->
    EB vB = Some bB -> runtime_view_layout bB = Some dB ->
    view_allocation dA <> view_allocation dB \/
    (exists kA kB, lookup_owned_view ownedA vA = Some kA /\ lookup_owned_view ownedB vB = Some kB /\
       storage_bytes (view_element dA) = storage_bytes (view_element dB) /\
       view_offset dA = view_offset dB /\ tile_view_stride kA = tile_view_stride kB /\ 0 < tile_view_stride kA)).
  { intros vA vB bA dA bB dB Hcond EbA ElA EbB ElB.
    assert (Hpchk : pair_disjoint_or_sharedb (map fst paramsA) (map fst paramsB) separations posT posTB vA vB = true).
    { destruct Hcond as [[Hw1 Hr2] | [[Hr1 Hw2] | [Hw1 Hw2]]].
      - rewrite forallb_forall in HsepWR; specialize (HsepWR vA Hw1); rewrite forallb_forall in HsepWR; apply HsepWR, in_or_app; left; exact Hr2.
      - rewrite forallb_forall in HsepRW; specialize (HsepRW vA Hr1); rewrite forallb_forall in HsepRW; apply HsepRW; exact Hw2.
      - rewrite forallb_forall in HsepWR; specialize (HsepWR vA Hw1); rewrite forallb_forall in HsepWR; apply HsepWR, in_or_app; right; exact Hw2. }
    unfold pair_disjoint_or_sharedb in Hpchk.
    destruct (find_position vA (map fst paramsA)) as [pA|] eqn:EpA; [|discriminate].
    destruct (find_position vB (map fst paramsB)) as [pB|] eqn:EpB; [|discriminate].
    apply find_position_sound in EpA, EpB.
    destruct (attach_lookup _ _ _ _ _ HidsA HattA EpA) as [bA0 [HbA0 HevA0]].
    destruct (attach_lookup _ _ _ _ _ HidsB HattB EpB) as [bB0 [HbB0 HevB0]].
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefA _ _ HevA0) as HevA0'.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ HevB0) as HevB0'.
    rewrite HevA0' in EbA; injection EbA as <-; rewrite HevB0' in EbB; injection EbB as <-.
    assert (Hsep_case : separatedb separations pA (length (map fst paramsA) + pB)%nat = true -> view_allocation dA <> view_allocation dB).
    { intro Hs; destruct (separatedb_sound _ _ _ _ Hsep Hs) as [lv [rv [Hlv [Hrv Hne]]]].
      assert (Hv1 : nth_error (argsA ++ argsB) pA = Some bA0) by (rewrite nth_error_app1 by (eapply nth_error_bound; exact HbA0); exact HbA0).
      assert (Hv2 : nth_error (argsA ++ argsB) (length (map fst paramsA) + pB)%nat = Some bB0).
      { rewrite nth_error_app2 by lia; rewrite HlenA; replace (length (map fst paramsA) + pB - length (map fst paramsA))%nat with pB by lia; exact HbB0. }
      rewrite (argument_view_layout _ _ _ Hv1), ElA in Hlv; injection Hlv as <-.
      rewrite (argument_view_layout _ _ _ Hv2), ElB in Hrv; injection Hrv as <-; exact Hne. }
    destruct posT as [ptA|], posTB as [ptB|]; try (left; apply Hsep_case; exact Hpchk).
    apply Bool.orb_true_iff in Hpchk as [Hsh|Hs]; [|left; apply Hsep_case; exact Hs].
    apply Bool.andb_true_iff in Hsh as [Eq1 Eq2]; apply Nat.eqb_eq in Eq1, Eq2; subst ptA ptB.
    destruct kindT as [k|]; [|contradiction].
    destruct Hshared_views as [svA [svB [sbT [sdT [HsvA [HsvB [HseA [HseB [HslT [_ [_ Hkpos]]]]]]]]]]].
    rewrite EpA in HsvA; injection HsvA as <-.
    rewrite EpB in HsvB; injection HsvB as <-.
    rewrite HevA0' in HseA; injection HseA as <-.
    rewrite HevB0' in HseB; injection HseB as <-.
    rewrite ElA in HslT; injection HslT as <-; rewrite ElB in ElA; injection ElA as <-.
    right; exists k, k; unfold ownedA, ownedB; rewrite EpA, EpB; cbn [lookup_owned_view]; rewrite !Nat.eqb_refl; repeat split; try reflexivity; exact Hkpos. }
  (* Single-iteration body composition: bodyA(t) ;; bodyB(t) matches bodyF(t) *)
  assert (HbodyF : forall t a0 a1 a2,
    loop_value iw (Bits Index lo_c) <= t < loop_value iw (Bits Index hi_c) ->
    flat_loop_body iw (eval_region_in_context remA iw cfg context) EA (tsl_induction A) (tsl_body A) t [] a0 = Returned ([], a1) ->
    flat_loop_body iw (eval_region_in_context remB iw cfg context) EB (tsl_induction B) (tsl_body B) t [] a1 = Returned ([], a2) ->
    exists aF,
      flat_loop_body iw (eval_region_in_context (remA + remB)%nat iw cfg context) EF (tsl_induction F) (tsl_body F) t [] a0 = Returned ([], aF) /\
      byte_memory_equiv a2 aF).
  { intros t a0 a1 a2 _ EgA EgB.
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgA) as [locA [HbfA HregA]].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgB) as [locB [HbfB HregB]].
    (* EF has ivF unbound *)
    assert (Hef_ivF : EF (tsl_induction F) = None).
    { apply Bool.negb_true_iff in HivFresh.
      assert (Hnot_dom : ~ In (tsl_induction F) (map fst paramsF ++ fusion_result_ids (PA ++ PB))).
      { intro Hin; rewrite HivF in Hin; apply in_app_or in Hin as [Hp|Hr].
        - rewrite <- (firstn_skipn (length (map fst paramsA)) (map fst paramsF)) in Hp.
          rewrite <- HsigP, <- HrhoP in Hp; apply in_app_or in Hp as [Ha|Hb];
            apply in_map_iff in Ha as [x [Ex Hx]] || apply in_map_iff in Hb as [x [Ex Hx]].
          + assert (Hmb : memb (sigma (tsl_induction A)) (map sigma (map fst paramsA ++ fusion_result_ids (tsl_prefix A)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) = true).
            { apply memb_complete; apply in_or_app; left; rewrite <- Ex; apply in_map; apply in_or_app; left; exact Hx. }
            rewrite Hmb in HivFresh; discriminate.
          + assert (Hmb : memb (sigma (tsl_induction A)) (map sigma (map fst paramsA ++ fusion_result_ids (tsl_prefix A)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) = true).
            { apply memb_complete; apply in_or_app; right; rewrite <- Ex; apply in_map; apply in_or_app; left; exact Hx. }
            rewrite Hmb in HivFresh; discriminate.
        - unfold fusion_result_ids in Hr; rewrite flat_map_app in Hr.
          apply in_app_or in Hr as [Ha|Hb].
          + change (In (sigma (tsl_induction A)) (fusion_result_ids PA)) in Ha;
            rewrite (renamed_primitives_results _ _ _ _ HrenPA) in Ha; apply in_map_iff in Ha as [x [Ex Hx]].
            assert (Hmb : memb (sigma (tsl_induction A)) (map sigma (map fst paramsA ++ fusion_result_ids (tsl_prefix A)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) = true).
            { apply memb_complete; apply in_or_app; left; rewrite <- Ex; apply in_map; apply in_or_app; right; exact Hx. }
            rewrite Hmb in HivFresh; discriminate.
          + change (In (sigma (tsl_induction A)) (fusion_result_ids PB)) in Hb;
            rewrite (renamed_primitives_results _ _ _ _ HrenPB) in Hb; apply in_map_iff in Hb as [x [Ex Hx]].
            assert (Hmb : memb (sigma (tsl_induction A)) (map sigma (map fst paramsA ++ fusion_result_ids (tsl_prefix A)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) = true).
            { apply memb_complete; apply in_or_app; right; rewrite <- Ex; apply in_map; apply in_or_app; right; exact Hx. }
            rewrite Hmb in HivFresh; discriminate. }
      rewrite (prefix_outside_results _ _ _ _ _ _ _ _ _ _ _ HprefF (fun H => Hnot_dom (in_or_app _ _ _ (or_intror H)))).
      apply argument_environment_outside; rewrite Harg_idsF; intro H; apply Hnot_dom; apply in_or_app; left; exact H. }
    assert (Hef_none : forall id, ~ In id (map sigma (map fst paramsA ++ fusion_result_ids (tsl_prefix A)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) -> EF id = None).
    { intros id Hnot.
      assert (Hnot_dom : ~ In id (map fst paramsF ++ fusion_result_ids (PA ++ PB))).
      { intro Hin; apply in_app_or in Hin as [Hp|Hr].
        - rewrite <- (firstn_skipn (length (map fst paramsA)) (map fst paramsF)) in Hp.
          rewrite <- HsigP, <- HrhoP in Hp; apply in_app_or in Hp as [Ha|Hb];
            [apply in_map_iff in Ha as [x [<- Hx]]; apply Hnot, in_or_app; left; apply in_map, in_or_app; left; exact Hx
            |apply in_map_iff in Hb as [x [<- Hx]]; apply Hnot, in_or_app; right; apply in_map, in_or_app; left; exact Hx].
        - unfold fusion_result_ids in Hr; rewrite flat_map_app in Hr; apply in_app_or in Hr as [Ha|Hb].
          + change (In id (fusion_result_ids PA)) in Ha;
            rewrite (renamed_primitives_results _ _ _ _ HrenPA) in Ha; apply in_map_iff in Ha as [x [<- Hx]].
            apply Hnot, in_or_app; left; apply in_map, in_or_app; right; exact Hx.
          + change (In id (fusion_result_ids PB)) in Hb;
            rewrite (renamed_primitives_results _ _ _ _ HrenPB) in Hb; apply in_map_iff in Hb as [x [<- Hx]].
            apply Hnot, in_or_app; right; apply in_map, in_or_app; right; exact Hx. }
      rewrite (prefix_outside_results _ _ _ _ _ _ _ _ _ _ _ HprefF (fun H => Hnot_dom (in_or_app _ _ _ (or_intror H)))).
      apply argument_environment_outside; rewrite Harg_idsF; intro H; apply Hnot_dom; apply in_or_app; left; exact H. }
    (* Bind ivF in EF *)
    set (locF := fun other => if Nat.eqb other (tsl_induction F) then Some (ScalarBinding (make_bits iw Index t)) else EF other).
    assert (HbfF : bind_fresh EF (tsl_induction F) (ScalarBinding (make_bits iw Index t)) = Returned locF).
    { unfold bind_fresh; rewrite Hef_ivF; reflexivity. }
    (* Run FA in locF via scoped_structured_region_execution *)
    assert (HagreeA : scoped_renamed_environment (fun id => In id (tsl_induction A :: (map fst paramsA ++ fusion_result_ids (tsl_prefix A)) ++ region_defined_ids (tsl_body A))) sigma locA locF).
    { intros id Hin; destruct (Nat.eq_dec id (tsl_induction A)) as [->|Hne_iv].
      - destruct (bind_fresh_shape _ _ _ _ HbfA) as [_ [Ha _]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [Hf _]].
        rewrite Ha, <- HivF, Hf; reflexivity.
      - destruct (bind_fresh_shape _ _ _ _ HbfA) as [_ [_ Oa]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [_ Of]].
        rewrite Oa by exact Hne_iv.
        assert (Hne_ivF : sigma id <> tsl_induction F).
        { rewrite HivF; intro E; apply Hne_iv; apply HinjA; [exact Hin | left; reflexivity | exact E]. }
        rewrite Of by exact Hne_ivF.
        destruct Hin as [Eiv|Hrest]; [exfalso; exact (Hne_iv (eq_sym Eiv))|].
        apply in_app_or in Hrest as [Htop|Hdef].
        + exact (proj2 (HtopA id Htop)).
        + assert (Hntop : ~ In id (map fst paramsA ++ fusion_result_ids (tsl_prefix A))).
          { intro Hin'; rewrite forallb_forall in HfrA; specialize (HfrA id (or_intror Hdef));
              apply Bool.negb_true_iff in HfrA; rewrite (memb_complete _ _ Hin') in HfrA; discriminate. }
          assert (Hea_none : EA id = None).
          { rewrite (prefix_outside_results _ _ _ _ _ _ _ _ _ _ _ HprefA (fun H => Hntop (in_or_app _ _ _ (or_intror H)))).
            apply argument_environment_outside; rewrite Harg_idsA; intro H; apply Hntop; apply in_or_app; left; exact H. }
          rewrite Hea_none; symmetry; apply Hef_none; intro Hbad.
          rewrite forallb_forall in HdisjA; specialize (HdisjA id Hdef); apply Bool.negb_true_iff in HdisjA.
          assert (Hmb : memb (sigma id) (map sigma (tsl_induction A :: map fst paramsA ++ fusion_result_ids (tsl_prefix A)) ++
                                         map rho ((map fst paramsB ++ fusion_result_ids (tsl_prefix B)) ++ region_defined_ids (tsl_body B))) = true).
          { apply memb_complete; apply in_app_or in Hbad as [Ha|Hb]; apply in_or_app;
              [left; right; exact Ha | right; rewrite map_app; apply in_or_app; left; exact Hb]. }
          rewrite Hmb in HdisjA; discriminate. }
    pose proof (scoped_structured_region_execution remA _ sigma iw cfg context YieldExit [] (tsl_body A) FA locA locF a0 [] a1
                  Hctx HinjA HagreeA HscopedA HregA) as HrunFA.
    destruct (eval_append_yield_region FA FB remA remB iw cfg context YieldExit [] locF a0 a1 Hctx HyFA HrunFA)
      as [locF_mid [_ [Hmid_frame HcombF]]].
    assert (HagreeB : scoped_renamed_environment (fun id => In id (tsl_induction B :: (map fst paramsB ++ fusion_result_ids (tsl_prefix B)) ++ region_defined_ids (tsl_body B))) rho locB locF_mid).
    { intros id Hin.
      assert (Hnot_FA : ~ In (rho id) (region_top_result_ids FA)).
      { intro Hfa; destruct (scoped_structured_region_top_results _ _ _ _ HscopedA _ Hfa) as [y [Hy Ey]].
        apply region_top_in_defined in Hy.
        rewrite forallb_forall in HdisjA; specialize (HdisjA y Hy); apply Bool.negb_true_iff in HdisjA.
        assert (Hmb : memb (sigma y) (map sigma (tsl_induction A :: map fst paramsA ++ fusion_result_ids (tsl_prefix A)) ++
                                      map rho ((map fst paramsB ++ fusion_result_ids (tsl_prefix B)) ++ region_defined_ids (tsl_body B))) = true).
        { apply memb_complete; rewrite <- Ey.
          destruct Hin as [<-|Hrest].
          - apply in_or_app; left; left; symmetry; exact HivLink.
          - apply in_or_app; right; apply in_map; exact Hrest. }
        rewrite Hmb in HdisjA; discriminate. }
      rewrite (Hmid_frame (rho id) Hnot_FA).
      destruct (Nat.eq_dec id (tsl_induction B)) as [->|Hne_ivB].
      - destruct (bind_fresh_shape _ _ _ _ HbfB) as [_ [Hb _]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [Hf _]].
        rewrite Hb, HivLink, <- HivF, Hf; reflexivity.
      - destruct (bind_fresh_shape _ _ _ _ HbfB) as [_ [_ Ob]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [_ Of]].
        rewrite Ob by exact Hne_ivB.
        assert (Hne_ivF : rho id <> tsl_induction F).
        { rewrite HivF, <- HivLink; intro E; apply Hne_ivB; apply HinjB; [exact Hin | left; reflexivity | exact E]. }
        rewrite Of by exact Hne_ivF.
        destruct Hin as [Eiv|Hrest]; [exfalso; exact (Hne_ivB (eq_sym Eiv))|].
        apply in_app_or in Hrest as [Htop|Hdef].
        + exact (proj2 (HtopB id Htop)).
        + assert (Hntop : ~ In id (map fst paramsB ++ fusion_result_ids (tsl_prefix B))).
          { intro Hin'; rewrite forallb_forall in HfrB; specialize (HfrB id (or_intror Hdef));
              apply Bool.negb_true_iff in HfrB; rewrite (memb_complete _ _ Hin') in HfrB; discriminate. }
          assert (Heb_none : EB id = None).
          { rewrite (prefix_outside_results _ _ _ _ _ _ _ _ _ _ _ HprefB (fun H => Hntop (in_or_app _ _ _ (or_intror H)))).
            apply argument_environment_outside; rewrite Harg_idsB; intro H; apply Hntop; apply in_or_app; left; exact H. }
          rewrite Heb_none; symmetry; apply Hef_none; intro Hbad.
          rewrite forallb_forall in HdisjB; specialize (HdisjB id Hdef); apply Bool.negb_true_iff in HdisjB.
          assert (Hmb : memb (rho id) (map sigma (tsl_induction A :: (map fst paramsA ++ fusion_result_ids (tsl_prefix A)) ++ region_defined_ids (tsl_body A)) ++
                                       map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) = true).
          { apply memb_complete; apply in_app_or in Hbad as [Ha|Hb]; apply in_or_app;
              [left; right; rewrite map_app; apply in_or_app; left; exact Ha | right; exact Hb]. }
          rewrite Hmb in HdisjB; discriminate. }
    pose proof (scoped_structured_region_execution remB _ rho iw cfg context YieldExit [] (tsl_body B) FB locB locF_mid a1 [] a2
                  Hctx HinjB HagreeB HscopedB HregB) as HrunFB.
    pose proof (HcombF [] a2 HrunFB) as HrunFbody.
    rewrite EappF in HrunFbody.
    exists a2; split; [|apply byte_memory_equiv_refl].
    unfold flat_loop_body; cbn [bind_runtime_values]; rewrite HbfF; cbn [bind_execution]; exact HrunFbody. }
  (* Lift HloopA, HloopB, HloopF to ForInstruction evaluations *)
  assert (HforA : eval_instruction_in_context iw cfg context remA (eval_region_in_context remA iw cfg context)
    (ForInstruction (tsl_lower A) (tsl_upper A) (tsl_step A) (tsl_induction A) [] [] [] [] (tsl_body A)) EA M0 = Returned (EA, finalA)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite Hlo_val, Hhi_val, Hst_val;
      cbn [lookup_bindings length Nat.eqb andb bind_execution]; unfold bind_instruction_results.
    match goal with |- context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
      change g with (flat_loop_body iw (eval_region_in_context remA iw cfg context) EA (tsl_induction A) (tsl_body A)) end.
    rewrite HloopA; reflexivity. }
  assert (HforB : eval_instruction_in_context iw cfg context remB (eval_region_in_context remB iw cfg context)
    (ForInstruction (tsl_lower B) (tsl_upper B) (tsl_step B) (tsl_induction B) [] [] [] [] (tsl_body B)) EB MB0 = Returned (EB, finalB)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite HloB_val, HhiB_val, HstB_val;
      cbn [lookup_bindings length Nat.eqb andb bind_execution]; unfold bind_instruction_results.
    match goal with |- context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
      change g with (flat_loop_body iw (eval_region_in_context remB iw cfg context) EB (tsl_induction B) (tsl_body B)) end.
    rewrite HloopB; reflexivity. }
  assert (HforF : eval_instruction_in_context iw cfg context remF (eval_region_in_context remF iw cfg context)
    (ForInstruction (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) [] [] [] [] (tsl_body F)) EF M0 = Returned (EF, finalF)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite HloF_val, HhiF_val, HstF_val;
      cbn [lookup_bindings length Nat.eqb andb bind_execution]; unfold bind_instruction_results.
    match goal with |- context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
      change g with (flat_loop_body iw (eval_region_in_context remF iw cfg context) EF (tsl_induction F) (tsl_body F)) end.
    rewrite HloopF; reflexivity. }
  assert (Hlv_eq : forall z, 0 <= z < scalar_half iw Index -> loop_value iw (Bits Index z) = z).
  { intros z Hz; unfold loop_value, signed_bits, normalize_bits; pose proof (index_modulus_twice iw);
      rewrite Z.mod_small by lia; destruct (z >=? scalar_half iw Index) eqn:Eg; [rewrite Z.geb_leb in Eg; apply Z.leb_le in Eg; lia | reflexivity]. }
  assert (Hlo_eq : loop_value iw (Bits Index lo_c) = lo_c) by (apply Hlv_eq; lia).
  assert (Hhi_eq : loop_value iw (Bits Index hi_c) = hi_c) by (apply Hlv_eq; lia).
  assert (Hst_eq : loop_value iw (Bits Index st_c) = st_c) by (apply Hlv_eq; lia).
  destruct (tile_stage_loop_fusion_sound iw cfg context hi_c
              (tsl_lower A) (tsl_upper A) (tsl_step A) (tsl_induction A) (tsl_body A)
              (tsl_lower B) (tsl_upper B) (tsl_step B) (tsl_induction B) (tsl_body B)
              (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) (tsl_body F)
              EA EB EF remA remB (remA + remB)%nat M0 finalA MB0 finalB
              (Bits Index lo_c) (Bits Index hi_c) (Bits Index st_c)
              ownedA ownedB (prefix_tile_env iw (tsl_prefix A)) (prefix_tile_env iw (tsl_prefix B))
              Hctx Hlo_val Hhi_val Hst_val HloB_val HhiB_val HstB_val HloF_val HhiF_val HstF_val
              ltac:(lia) ltac:(lia) ltac:(lia)) as [fuelF_loop [mF [HforF' Heq_mF]]].
  - rewrite Hst_eq; repeat split; try assumption.
    + intros t Ht; eapply prefix_tile_env_models; exact HprefA.
    + intros t Ht; eapply prefix_tile_env_models; exact HprefB.
  - exact HbodyF.
  - exact HeqMB0.
  - exact HforA.
  - exact HforB.
  - (* Unify mF and finalF via instruction_complete_more_fuel *)
    set (mxf := Nat.max fuelF_loop remF).
    pose proof (instruction_complete_more_fuel iw cfg context fuelF_loop mxf
      (eval_region_in_context fuelF_loop iw cfg context)
      (eval_region_in_context mxf iw cfg context)
      (ForInstruction (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) [] [] [] [] (tsl_body F))
      EF M0 EF mF (Nat.le_max_l _ _)
      (fun e ts b en m vs n H => region_complete_more_fuel fuelF_loop mxf iw cfg context e ts b en m vs n (Nat.le_max_l _ _) H)
      HforF') as HforF1.
    pose proof (instruction_complete_more_fuel iw cfg context remF mxf
      (eval_region_in_context remF iw cfg context)
      (eval_region_in_context mxf iw cfg context)
      (ForInstruction (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) [] [] [] [] (tsl_body F))
      EF M0 EF finalF (Nat.le_max_r _ _)
      (fun e ts b en m vs n H => region_complete_more_fuel remF mxf iw cfg context e ts b en m vs n (Nat.le_max_r _ _) H)
      HforF) as HforF2.
    rewrite HforF1 in HforF2; injection HforF2 as ->.
    split; [exact Heq_mF|].
    intros pT HpT; rewrite HpT in Hshared_views; destruct posTB, kindT; try contradiction.
    destruct Hshared_views as [vA [vB [bT [dT [_ [_ [_ [_ [_ [HargT _]]]]]]]]]].
    exists dT; split; [exact HargT | intros id _; exact (Heq_mF id)].
Qed.


(** ** 8. 2-Scratchpad Sibling Demotion *)

(** Pair-intermediate [StaticAttributions] scratchpad demotion theorem for
    3-stage sibling pipelines (e.g., SwiGLU [gate; up; silu_mul] and LoRA
    [base; low_rank; add]) where BOTH [T1] and [T2] are replaced by tile-sized
    [WorkgroupAttribution]/[PrivateAttribution] scratchpads [S1, S2]. *)
Theorem tile_scratchpad_demotion_pair_sound :
  forall iw cfg context
         (attr1 attr2 : static_attribution) (res1 res2 : scratch_reservation)
         (caller_entries : list allocation_entry) (inputH inputS : normalized_invocation_input)
         (viewsH1 viewsH2 : list nat) (dT1 dT2 : memref_descriptor) (shift1 shift2 : Z -> Z)
         loH hiH stH ivH bodyH loS hiS stS ivS bodyS
         envH envS fuelH fuelS finalH finalS lo_v hi_v st_v,
    check_execution_context iw context = Returned tt ->
    check_attribution iw cfg attr1 res1 = true ->
    check_attribution iw cfg attr2 res2 = true ->
    check_scratch_extension cfg caller_entries [res1; res2] = true ->
    input_caller inputH = caller_entries ->
    input_caller inputS = caller_entries ->
    view_element (attribution_descriptor attr1 res1) = view_element dT1 ->
    view_element (attribution_descriptor attr2 res2) = view_element dT2 ->
    (exists aT1, listed_memory caller_entries (view_allocation dT1) = Some aT1) ->
    (exists aT2, listed_memory caller_entries (view_allocation dT2) = Some aT2) ->
    lookup_scalar envH loH = Returned lo_v ->
    lookup_scalar envH hiH = Returned hi_v ->
    lookup_scalar envH stH = Returned st_v ->
    lookup_scalar envS loS = Returned lo_v ->
    lookup_scalar envS hiS = Returned hi_v ->
    lookup_scalar envS stS = Returned st_v ->
    let dS1 := attribution_descriptor attr1 res1 in
    let dS2 := attribution_descriptor attr2 res2 in
    let e1 := {| tse_views_H := viewsH1; tse_view_S := attribution_identity attr1;
                 tse_desc_T := dT1; tse_desc_S := dS1; tse_shift := shift1 |} in
    let e2 := {| tse_views_H := viewsH2; tse_view_S := attribution_identity attr2;
                 tse_desc_T := dT2; tse_desc_S := dS2; tse_shift := shift2 |} in
    let mH0 := listed_memory caller_entries in
    let mS0 := listed_memory (extended_entries caller_entries [res1; res2]) in
    (forall t cH cS cH' cS',
       loop_value iw lo_v <= t < loop_value iw hi_v ->
       scratchpad_tile_mem_rel [e1; e2] t (fun _ _ => False) cH cS ->
       flat_loop_body iw (eval_region_in_context fuelH iw cfg context) envH ivH bodyH t [] cH = Returned ([], cH') ->
       flat_loop_body iw (eval_region_in_context fuelS iw cfg context) envS ivS bodyS t [] cS = Returned ([], cS') ->
       exists w', scratchpad_tile_mem_rel [e1; e2] t w' cH' cS') ->
    eval_instruction_in_context iw cfg context fuelH (eval_region_in_context fuelH iw cfg context)
      (ForInstruction loH hiH stH ivH [] [] [] [] bodyH) envH mH0 = Returned (envH, finalH) ->
    eval_instruction_in_context iw cfg context fuelS (eval_region_in_context fuelS iw cfg context)
      (ForInstruction loS hiS stS ivS [] [] [] [] bodyS) envS mS0 = Returned (envS, finalS) ->
    forall id,
      id <> view_allocation dT1 ->
      id <> view_allocation dT2 ->
      allocation_agree (caller_result inputH finalH) (caller_result inputS finalS) id.
Proof.
  intros iw cfg context attr1 attr2 res1 res2 caller_entries inputH inputS viewsH1 viewsH2 dT1 dT2 shift1 shift2
    loH hiH stH ivH bodyH loS hiS stS ivS bodyS envH envS fuelH fuelS finalH finalS lo_v hi_v st_v
    Hctx Ha1 Ha2 Hext HinH HinS He1 He2 [aT1 HaT1] [aT2 HaT2] HloH HhiH HstH HloS HhiS HstS
    dS1 dS2 e1 e2 mH0 mS0 Hiter HrunH HrunS.
  pose proof (checked_scratch_fresh cfg caller_entries [res1; res2] res1 Hext (or_introl eq_refl)) as Hfr1.
  pose proof (checked_scratch_fresh cfg caller_entries [res1; res2] res2 Hext (or_intror (or_introl eq_refl))) as Hfr2.
  pose proof (checked_scratch_lookup cfg caller_entries [res1; res2] res1 Hext (or_introl eq_refl)) as Hsl1.
  pose proof (checked_scratch_lookup cfg caller_entries [res1; res2] res2 Hext (or_intror (or_introl eq_refl))) as Hsl2.
  assert (Hout0 : forall id, ~ In id (demoted_allocs [e1; e2]) -> allocation_agree mH0 mS0 id).
  { intros id Hnot.
    assert (HneS1 : id <> scratch_identity res1).
    { intro E; apply Hnot; cbn [demoted_allocs flat_map e1 e2 tse_desc_S]; unfold dS1;
        rewrite attribution_keeps_reservation_identity; right; left; symmetry; exact E. }
    assert (HneS2 : id <> scratch_identity res2).
    { intro E; apply Hnot; cbn [demoted_allocs flat_map e1 e2 tse_desc_S]; unfold dS2;
        rewrite attribution_keeps_reservation_identity; right; right; right; left; symmetry; exact E. }
    unfold allocation_agree, mH0, mS0, extended_entries, listed_memory; cbn [map].
    destruct (lookup_allocation caller_entries id) as [a|] eqn:Ecall.
    - destruct (lookup_allocation_entry _ _ _ Ecall) as [en [Hen [Eid Ea]]].
      pose proof (checked_caller_lookup_preserved cfg caller_entries [res1; res2] en Hext Hen) as Hpres.
      unfold extended_entries, listed_memory in Hpres; cbn [map] in Hpres.
      rewrite Eid in Hpres; rewrite Hpres, Ea; apply allocation_equiv_refl.
    - destruct (lookup_allocation (caller_entries ++ [scratch_entry res1; scratch_entry res2]) id) as [a|] eqn:Eext; [|exact I].
      destruct (lookup_allocation_entry _ _ _ Eext) as [en [Hen [Eid _]]].
      apply in_app_or in Hen as [Hinc | [<- | [<- | []]]].
      + pose proof (check_finite_memory_sound _ _ Hext) as [Hdup _].
        unfold extended_entries in Hdup; rewrite map_app in Hdup.
        assert (Hdup_call : NoDup (map entry_identity caller_entries)).
        { clear - Hdup; induction (map entry_identity caller_entries) as [|x xs IH]; cbn in *; [constructor|].
          inversion Hdup as [|? ? Hn Ht]; subst; constructor; [intro Hin; apply Hn, in_or_app; left; exact Hin | apply IH; exact Ht]. }
        pose proof (lookup_allocation_member _ _ Hdup_call Hinc) as Hm.
        rewrite Eid in Hm; rewrite Hm in Ecall; discriminate.
      + cbn [entry_identity scratch_entry] in Eid; congruence.
      + cbn [entry_identity scratch_entry] in Eid; congruence. }
  assert (Hpres0 : Forall (fun e =>
    exists aT0 aS0,
      mH0 (view_allocation (tse_desc_T e)) = Some aT0 /\
      mS0 (view_allocation (tse_desc_S e)) = Some aS0 /\
      view_element (tse_desc_S e) = view_element (tse_desc_T e)) [e1; e2]).
  { constructor; [|constructor; [|constructor]].
    - exists aT1, (scratch_allocation res1); repeat split; [exact HaT1 | | exact He1].
      cbn [e1 tse_desc_S]; unfold dS1; rewrite attribution_keeps_reservation_identity; exact Hsl1.
    - exists aT2, (scratch_allocation res2); repeat split; [exact HaT2 | | exact He2].
      cbn [e2 tse_desc_S]; unfold dS2; rewrite attribution_keeps_reservation_identity; exact Hsl2. }
  pose proof (tile_scratchpad_demotion_multi_sound iw cfg context [e1; e2]
                loH hiH stH ivH bodyH loS hiS stS ivS bodyS envH envS fuelH fuelS
                mH0 mS0 finalH finalS lo_v hi_v st_v
                Hctx HloH HhiH HstH HloS HhiS HstS Hout0 Hpres0 Hiter HrunH HrunS) as Hmain.
  intros id Hne1 Hne2; unfold allocation_agree, caller_result; rewrite HinH, HinS.
  destruct (existsb (fun en => Nat.eqb id (entry_identity en)) caller_entries) eqn:Eex; [|exact I].
  apply existsb_exists in Eex as [en [Hen Eid]]; apply Nat.eqb_eq in Eid.
  assert (HneS1 : id <> scratch_identity res1) by (intro E; apply Hfr1; rewrite <- E, Eid; apply in_map; exact Hen).
  assert (HneS2 : id <> scratch_identity res2) by (intro E; apply Hfr2; rewrite <- E, Eid; apply in_map; exact Hen).
  apply Hmain; cbn [demoted_allocs flat_map e1 e2 tse_desc_T tse_desc_S]; unfold dS1, dS2;
    rewrite !attribution_keeps_reservation_identity; intros [E | [E | [E | [E | []]]]]; congruence.
Qed.

(** ** 9. 3-Stage Sibling + Consumer Tile Fusion ([A1; A2; B] -> F)

    Covers SwiGLU ([gate; up; silu_mul]) and LoRA ([base; low_rank; add]):
    two independent sibling producers [A1], [A2] producing tile-owned
    intermediates [T1], [T2], followed by consumer [B] reading [T1] and [T2]. *)

Theorem tile_stage_sibling_loop_fusion_sound :
  forall iw cfg context max_t
         lo1 hi1 st1 iv1 body1
         lo2 hi2 st2 iv2 body2
         loB hiB stB ivB bodyB
         loF hiF stF ivF bodyF
         env1 env2 envB envF fuel1 fuel2 fuelB fuelF
         m0 m1 m2_0 m12 mB0 m12B lo_v hi_v st_v
         owned1 owned2 ownedB tenv1 tenv2 tenvB,
    check_execution_context iw context = Returned tt ->
    lookup_scalar env1 lo1 = Returned lo_v -> lookup_scalar env1 hi1 = Returned hi_v -> lookup_scalar env1 st1 = Returned st_v ->
    lookup_scalar env2 lo2 = Returned lo_v -> lookup_scalar env2 hi2 = Returned hi_v -> lookup_scalar env2 st2 = Returned st_v ->
    lookup_scalar envB loB = Returned lo_v -> lookup_scalar envB hiB = Returned hi_v -> lookup_scalar envB stB = Returned st_v ->
    lookup_scalar envF loF = Returned lo_v -> lookup_scalar envF hiF = Returned hi_v -> lookup_scalar envF stF = Returned st_v ->
    0 <= loop_value iw lo_v ->
    loop_value iw hi_v <= max_t + 1 ->
    0 < loop_value iw st_v ->
    (let step := loop_value iw st_v in
     check_region_tile_footprint iw max_t step owned1 ((iv1, TiOuterOff 0 0) :: tenv1) body1 = true /\
     check_region_tile_footprint iw max_t step owned2 ((iv2, TiOuterOff 0 0) :: tenv2) body2 = true /\
     check_region_tile_footprint iw max_t step ownedB ((ivB, TiOuterOff 0 0) :: tenvB) bodyB = true /\
     (forall t, 0 <= t <= max_t -> tile_env_models iw t tenv1 env1) /\
     (forall t, 0 <= t <= max_t -> tile_env_models iw t tenv2 env2) /\
     (forall t, 0 <= t <= max_t -> tile_env_models iw t tenvB envB) /\
     views_bound_in (region_load_views body1) owned1 env1 /\
     views_bound_in (region_store_views body1) owned1 env1 /\
     views_bound_in (region_load_views body2) owned2 env2 /\
     views_bound_in (region_store_views body2) owned2 env2 /\
     views_bound_in (region_load_views bodyB) ownedB envB /\
     views_bound_in (region_store_views bodyB) ownedB envB /\
     (* Sibling producers A1 and A2 have disjoint conflicting accesses *)
     (forall v1 v2 b1 d1 b2 d2,
        ((In v1 (region_store_views body1) /\ In v2 (region_load_views body2)) \/
         (In v1 (region_load_views body1) /\ In v2 (region_store_views body2)) \/
         (In v1 (region_store_views body1) /\ In v2 (region_store_views body2))) ->
        env1 v1 = Some b1 -> runtime_view_layout b1 = Some d1 ->
        env2 v2 = Some b2 -> runtime_view_layout b2 = Some d2 ->
        view_allocation d1 <> view_allocation d2) /\
     (* Producer A1 vs consumer B: disjoint or tile-owned intermediate T1 *)
     (forall v1 vB b1 d1 bB dB,
        ((In v1 (region_store_views body1) /\ In vB (region_load_views bodyB)) \/
         (In v1 (region_load_views body1) /\ In vB (region_store_views bodyB)) \/
         (In v1 (region_store_views body1) /\ In vB (region_store_views bodyB))) ->
        env1 v1 = Some b1 -> runtime_view_layout b1 = Some d1 ->
        envB vB = Some bB -> runtime_view_layout bB = Some dB ->
        view_allocation d1 <> view_allocation dB \/
        (exists k1 kB,
           lookup_owned_view owned1 v1 = Some k1 /\
           lookup_owned_view ownedB vB = Some kB /\
           storage_bytes (view_element d1) = storage_bytes (view_element dB) /\
           view_offset d1 = view_offset dB /\
           tile_view_stride k1 = tile_view_stride kB /\ 0 < tile_view_stride k1)) /\
     (* Producer A2 vs consumer B: disjoint or tile-owned intermediate T2 *)
     (forall v2 vB b2 d2 bB dB,
        ((In v2 (region_store_views body2) /\ In vB (region_load_views bodyB)) \/
         (In v2 (region_load_views body2) /\ In vB (region_store_views bodyB)) \/
         (In v2 (region_store_views body2) /\ In vB (region_store_views bodyB))) ->
        env2 v2 = Some b2 -> runtime_view_layout b2 = Some d2 ->
        envB vB = Some bB -> runtime_view_layout bB = Some dB ->
        view_allocation d2 <> view_allocation dB \/
        (exists k2 kB,
           lookup_owned_view owned2 v2 = Some k2 /\
           lookup_owned_view ownedB vB = Some kB /\
           storage_bytes (view_element d2) = storage_bytes (view_element dB) /\
           view_offset d2 = view_offset dB /\
           tile_view_stride k2 = tile_view_stride kB /\ 0 < tile_view_stride k2))) ->
    (* Single-iteration 3-stage body composition: body1(t) ;; body2(t) ;; bodyB(t) matches bodyF(t) *)
    (forall t a0 a1 a2 a3,
       loop_value iw lo_v <= t < loop_value iw hi_v ->
       flat_loop_body iw (eval_region_in_context fuel1 iw cfg context) env1 iv1 body1 t [] a0 = Returned ([], a1) ->
       flat_loop_body iw (eval_region_in_context fuel2 iw cfg context) env2 iv2 body2 t [] a1 = Returned ([], a2) ->
       flat_loop_body iw (eval_region_in_context fuelB iw cfg context) envB ivB bodyB t [] a2 = Returned ([], a3) ->
       exists aF,
         flat_loop_body iw (eval_region_in_context fuelF iw cfg context) envF ivF bodyF t [] a0 = Returned ([], aF) /\
         byte_memory_equiv a3 aF) ->
    byte_memory_equiv m1 m2_0 ->
    byte_memory_equiv m12 mB0 ->
    eval_instruction_in_context iw cfg context fuel1 (eval_region_in_context fuel1 iw cfg context)
      (ForInstruction lo1 hi1 st1 iv1 [] [] [] [] body1) env1 m0 = Returned (env1, m1) ->
    eval_instruction_in_context iw cfg context fuel2 (eval_region_in_context fuel2 iw cfg context)
      (ForInstruction lo2 hi2 st2 iv2 [] [] [] [] body2) env2 m2_0 = Returned (env2, m12) ->
    eval_instruction_in_context iw cfg context fuelB (eval_region_in_context fuelB iw cfg context)
      (ForInstruction loB hiB stB ivB [] [] [] [] bodyB) envB mB0 = Returned (envB, m12B) ->
    exists fuelF_loop mF,
      eval_instruction_in_context iw cfg context fuelF_loop (eval_region_in_context fuelF_loop iw cfg context)
        (ForInstruction loF hiF stF ivF [] [] [] [] bodyF) envF m0 = Returned (envF, mF) /\
      byte_memory_equiv m12B mF.
Proof.
  intros iw cfg context max_t lo1 hi1 st1 iv1 body1 lo2 hi2 st2 iv2 body2 loB hiB stB ivB bodyB loF hiF stF ivF bodyF
    env1 env2 envB envF fuel1 fuel2 fuelB fuelF m0 m1 m2_0 m12 mB0 m12B lo_v hi_v st_v
    owned1 owned2 ownedB tenv1 tenv2 tenvB
    Hctx Hlo1 Hhi1 Hst1 Hlo2 Hhi2 Hst2 HloB HhiB HstB HloF HhiF HstF Hlo_nn Hhi_max Hst_pos
    [Hchk1 [Hchk2 [HchkB [Hm1 [Hm2 [HmB [Hr1 [Hw1 [Hr2 [Hw2 [HrB [HwB [Hdisj12 [Hdisj1B Hdisj2B]]]]]]]]]]]]]]
    HbodyF Heq12 Heq2B Hrun1 Hrun2 HrunB.
  unfold eval_instruction_in_context in Hrun1, Hrun2, HrunB;
    rewrite Hctx in Hrun1, Hrun2, HrunB; cbn [bind_execution] in Hrun1, Hrun2, HrunB.
  rewrite Hlo1, Hhi1, Hst1 in Hrun1; rewrite Hlo2, Hhi2, Hst2 in Hrun2; rewrite HloB, HhiB, HstB in HrunB;
    cbn [lookup_bindings length Nat.eqb andb bind_execution] in Hrun1, Hrun2, HrunB.
  unfold bind_instruction_results in Hrun1, Hrun2, HrunB.
  match type of Hrun1 with context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
    change g with (flat_loop_body iw (eval_region_in_context fuel1 iw cfg context) env1 iv1 body1) in Hrun1 end.
  match type of Hrun2 with context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
    change g with (flat_loop_body iw (eval_region_in_context fuel2 iw cfg context) env2 iv2 body2) in Hrun2 end.
  match type of HrunB with context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
    change g with (flat_loop_body iw (eval_region_in_context fuelB iw cfg context) envB ivB bodyB) in HrunB end.
  destruct (eval_runtime_for fuel1 iw [] (flat_loop_body iw (eval_region_in_context fuel1 iw cfg context) env1 iv1 body1)
              lo_v hi_v st_v [] m0) as [[[|? ?] m1']|r| |r|r] eqn:Efor1; cbn [bind_runtime_values bind_execution] in Hrun1; try discriminate; injection Hrun1 as ->.
  destruct (eval_runtime_for fuel2 iw [] (flat_loop_body iw (eval_region_in_context fuel2 iw cfg context) env2 iv2 body2)
              lo_v hi_v st_v [] m2_0) as [[[|? ?] m12']|r| |r|r] eqn:Efor2; cbn [bind_runtime_values bind_execution] in Hrun2; try discriminate; injection Hrun2 as ->.
  destruct (eval_runtime_for fuelB iw [] (flat_loop_body iw (eval_region_in_context fuelB iw cfg context) envB ivB bodyB)
              lo_v hi_v st_v [] mB0) as [[[|? ?] m12B']|r| |r|r] eqn:EforB; cbn [bind_runtime_values bind_execution] in HrunB; try discriminate; injection HrunB as ->.
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ Efor1) as [_ [_ Hloop1]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ Efor2) as [_ [_ Hloop2]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ EforB) as [_ [_ HloopB]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ Hloop1) as [_ [count [s1 [Fs1 [Ls1 L1]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ Hloop2) as [_ [count2 [s2 [Fs2 [Ls2 L2]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ HloopB) as [_ [countB [sB [FsB [LsB LB]]]]].
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ L1 L2) as <-.
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ L1 LB) as <-.
  set (start := loop_value iw lo_v) in *.
  set (upper := loop_value iw hi_v) in *.
  set (step := loop_value iw st_v) in *.
  set (g1 := flat_loop_body iw (eval_region_in_context fuel1 iw cfg context) env1 iv1 body1).
  set (g2 := flat_loop_body iw (eval_region_in_context fuel2 iw cfg context) env2 iv2 body2).
  set (gB := flat_loop_body iw (eval_region_in_context fuelB iw cfg context) envB ivB bodyB).
  set (gF := flat_loop_body iw (eval_region_in_context (Nat.max fuelF count) iw cfg context) envF ivF bodyF).
  set (step1 := void_body_step g1).
  set (step2 := void_body_step g2).
  set (stepB := void_body_step gB).
  set (step12 := fun t m => bind_execution (step1 t m) (step2 t)).
  pose proof (loop_run_to_run_iters _ _ _ _ _ _ _ L1) as Hit1; rewrite Fs1, Ls1 in Hit1.
  pose proof (loop_run_to_run_iters _ _ _ _ _ _ _ L2) as Hit2; rewrite Fs2, Ls2 in Hit2.
  pose proof (loop_run_to_run_iters _ _ _ _ _ _ _ LB) as HitB; rewrite FsB, LsB in HitB.
  assert (Hcompat : forall f_fuel env iv body t a b a',
    byte_memory_equiv a b ->
    void_body_step (flat_loop_body iw (eval_region_in_context f_fuel iw cfg context) env iv body) t a = Returned a' ->
    exists b', void_body_step (flat_loop_body iw (eval_region_in_context f_fuel iw cfg context) env iv body) t b = Returned b' /\
      byte_memory_equiv a' b').
  { intros f_fuel env iv body t a b a' Heq Hstep.
    unfold void_body_step, flat_loop_body in Hstep |- *; cbn [bind_runtime_values] in Hstep |- *.
    destruct (bind_fresh env iv (ScalarBinding (make_bits iw Index t))) as [loc|r| |r|r]; cbn [bind_execution] in Hstep |- *; try discriminate.
    destruct (eval_region_in_context f_fuel iw cfg context YieldExit [] body loc a)
      as [[[|? ?] fin1]|r| |r|r] eqn:Er1; cbn [bind_execution] in Hstep; try discriminate; injection Hstep as <-.
    destruct (region_memory_equiv iw cfg context f_fuel YieldExit [] body loc a b [] fin1 Heq Er1) as [fin2 [Er2 Heq2]].
    rewrite Er2; cbn [bind_execution]; exists fin2; auto. }
  assert (Hcompat12 : forall t a b a',
    byte_memory_equiv a b -> step12 t a = Returned a' ->
    exists b', step12 t b = Returned b' /\ byte_memory_equiv a' b').
  { intros t a b a' Heq Hs; unfold step12, step1, step2, g1, g2 in Hs |- *.
    destruct (void_body_step (flat_loop_body iw (eval_region_in_context fuel1 iw cfg context) env1 iv1 body1) t a) as [m1m|r| |r|r] eqn:E1; cbn [bind_execution] in Hs; try discriminate.
    destruct (Hcompat fuel1 env1 iv1 body1 t a b m1m Heq E1) as [b1m [E1b Heq1]].
    destruct (Hcompat fuel2 env2 iv2 body2 t m1m b1m a' Heq1 Hs) as [b2m [E2b Heq2]].
    rewrite E1b; cbn [bind_execution]; exists b2m; auto. }
  assert (Hiter_bounds : forall t, In t (iter_list start step count) -> start <= t < upper).
  { intros t Hin; destruct (iter_list_in _ _ _ _ Hin) as [k [Hk ->]]; destruct (loop_run_steps _ _ _ _ _ _ _ L1 k Hk); nia. }
  assert (Hupper_half : upper <= scalar_half iw Index).
  { pose proof (index_half_modulus iw); destruct hi_v as [? hbits|]; [|cbn in *; unfold upper; cbn in *; lia];
      unfold upper, loop_value; pose proof (signed_bits_index_range iw hbits) as [_ Hh]; lia. }
  assert (Hmk_tm : forall env iv tenv t loc,
    start <= t < upper -> (forall t', 0 <= t' <= max_t -> tile_env_models iw t' tenv env) ->
    bind_fresh env iv (ScalarBinding (make_bits iw Index t)) = Returned loc ->
    tile_env_models iw t ((iv, TiOuterOff 0 0) :: tenv) loc).
  { intros env iv tenv t loc Hrng Hm Hbf.
    pose proof (index_half_modulus iw).
    assert (Hwf : value_well_formed iw (Bits Index t)) by (unfold value_well_formed; lia).
    eapply tile_env_models_cons; [eapply bind_fresh_lookup; exact Hbf | | eapply tile_env_models_preserved; [eapply bind_fresh_preserves_existing; exact Hbf | apply Hm; lia]].
    unfold make_bits; rewrite normalize_bits_small by exact Hwf; cbn [tile_info_models]; split; [exact Hwf | lia]. }
  assert (Hcomm_gen : forall fA fB envA envB ivA ivB bodyA bodyB ownedA ownedB tenvA tenvB,
    check_region_tile_footprint iw max_t step ownedA ((ivA, TiOuterOff 0 0) :: tenvA) bodyA = true ->
    check_region_tile_footprint iw max_t step ownedB ((ivB, TiOuterOff 0 0) :: tenvB) bodyB = true ->
    (forall t, 0 <= t <= max_t -> tile_env_models iw t tenvA envA) ->
    (forall t, 0 <= t <= max_t -> tile_env_models iw t tenvB envB) ->
    views_bound_in (region_load_views bodyA) ownedA envA ->
    views_bound_in (region_store_views bodyA) ownedA envA ->
    views_bound_in (region_load_views bodyB) ownedB envB ->
    views_bound_in (region_store_views bodyB) ownedB envB ->
    (forall vA vB bA dA bB dB,
       ((In vA (region_store_views bodyA) /\ In vB (region_load_views bodyB)) \/
        (In vA (region_load_views bodyA) /\ In vB (region_store_views bodyB)) \/
        (In vA (region_store_views bodyA) /\ In vB (region_store_views bodyB))) ->
       envA vA = Some bA -> runtime_view_layout bA = Some dA ->
       envB vB = Some bB -> runtime_view_layout bB = Some dB ->
       view_allocation dA <> view_allocation dB \/
       (exists kA kB, lookup_owned_view ownedA vA = Some kA /\ lookup_owned_view ownedB vB = Some kB /\
          storage_bytes (view_element dA) = storage_bytes (view_element dB) /\
          view_offset dA = view_offset dB /\ tile_view_stride kA = tile_view_stride kB /\ 0 < tile_view_stride kA)) ->
    forall tA tB a0 a1 a2,
      In tA (iter_list start step count) -> In tB (iter_list start step count) ->
      tB + step <= tA ->
      void_body_step (flat_loop_body iw (eval_region_in_context fA iw cfg context) envA ivA bodyA) tA a0 = Returned a1 ->
      void_body_step (flat_loop_body iw (eval_region_in_context fB iw cfg context) envB ivB bodyB) tB a1 = Returned a2 ->
      exists b1 b2,
        void_body_step (flat_loop_body iw (eval_region_in_context fB iw cfg context) envB ivB bodyB) tB a0 = Returned b1 /\
        void_body_step (flat_loop_body iw (eval_region_in_context fA iw cfg context) envA ivA bodyA) tA b1 = Returned b2 /\
        byte_memory_equiv a2 b2).
  { intros fA fB envA envY ivA ivY bodyA bodyY ownedA ownedY tenvA tenvY
      Hca Hcb Hma Hmb Hra Hwa Hrb Hwb Hdj tA tB a0 a1 a2 HinA HinB Hlt HsA HsB.
    pose proof (Hiter_bounds tA HinA) as HbA; pose proof (Hiter_bounds tB HinB) as HbB.
    unfold void_body_step in HsA, HsB |- *.
    destruct (flat_loop_body iw (eval_region_in_context fA iw cfg context) envA ivA bodyA tA [] a0) as [[[|? ?] r1]|r| |r|r] eqn:EgA;
      cbn [bind_execution] in HsA; try discriminate; injection HsA as ->.
    destruct (flat_loop_body iw (eval_region_in_context fB iw cfg context) envY ivY bodyY tB [] a1) as [[[|? ?] r2]|r| |r|r] eqn:EgB;
      cbn [bind_execution] in HsB; try discriminate; injection HsB as ->.
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgA) as [locA [HbfA HrgA]].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgB) as [locB [HbfB HrgB]].
    pose proof (bind_fresh_preserves_existing _ _ _ _ HbfA) as HprA.
    pose proof (bind_fresh_preserves_existing _ _ _ _ HbfB) as HprB.
    destruct (tile_stage_iterations_commute iw cfg context max_t step tA tB
                ownedA ownedY ((ivA, TiOuterOff 0 0) :: tenvA) ((ivY, TiOuterOff 0 0) :: tenvY)
                bodyA bodyY locA locB fA fB a0 a1 a2
                Hctx Hst_pos ltac:(lia) ltac:(lia) (or_intror Hlt) Hca Hcb
                (Hmk_tm envA ivA tenvA tA locA HbA Hma HbfA)
                (Hmk_tm envY ivY tenvY tB locB HbB Hmb HbfB)
                (views_bound_in_preserved _ _ _ _ HprA Hra)
                (views_bound_in_preserved _ _ _ _ HprA Hwa)
                (views_bound_in_preserved _ _ _ _ HprB Hrb)
                (views_bound_in_preserved _ _ _ _ HprB Hwb)
                (fun vA vB bA dA bB dB Hcond EbA ElA EbB ElB =>
                   ltac:(
                     assert (Hva_in : In vA (region_load_views bodyA) \/ In vA (region_store_views bodyA)) by tauto;
                     assert (Hvb_in : In vB (region_load_views bodyY) \/ In vB (region_store_views bodyY)) by tauto;
                     assert (EbA0 : envA vA = Some bA) by (
                       destruct Hva_in as [Hv|Hv]; [destruct (Hra vA Hv) as [b0 [d0 [E0 _]]] | destruct (Hwa vA Hv) as [b0 [d0 [E0 _]]]];
                       pose proof (HprA vA b0 E0) as E0'; rewrite E0' in EbA; injection EbA as <-; exact E0);
                     assert (EbB0 : envY vB = Some bB) by (
                       destruct Hvb_in as [Hv|Hv]; [destruct (Hrb vB Hv) as [b0 [d0 [E0 _]]] | destruct (Hwb vB Hv) as [b0 [d0 [E0 _]]]];
                       pose proof (HprB vB b0 E0) as E0'; rewrite E0' in EbB; injection EbB as <-; exact E0);
                     exact (Hdj vA vB bA dA bB dB Hcond EbA0 ElA EbB0 ElB)))
                HrgA HrgB) as [b1 [b2 [Hrb0 [Hrab Heqb]]]].
    exists b1, b2; repeat split; try exact Heqb;
      unfold flat_loop_body; cbn [bind_runtime_values]; [rewrite HbfB; cbn [bind_execution]; rewrite Hrb0 | rewrite HbfA; cbn [bind_execution]; rewrite Hrab]; reflexivity. }
  (* Step 1: Fuse sibling loops A1 and A2 into step12 *)
  destruct (run_iters_equiv (iter_list start step count) step2 m2_0 m1 m12
              (fun t a b a' _ => Hcompat fuel2 env2 iv2 body2 t a b a')
              (byte_memory_equiv_sym _ _ Heq12) Hit2) as [m12_s [Hit2_s Heq12_s]].
  assert (Hmatch12 : forall t a0 a1 a2, In t (iter_list start step count) -> step1 t a0 = Returned a1 -> step2 t a1 = Returned a2 -> exists aF, step12 t a0 = Returned aF /\ byte_memory_equiv a2 aF).
  { intros t a0 a1 a2 _ Hs1 Hs2; exists a2; split; [unfold step12; rewrite Hs1; cbn [bind_execution]; exact Hs2 | apply byte_memory_equiv_refl]. }
  destruct (fuse_iter_list_sound (fun t1 t2 => t1 + step <= t2) step1 step2 step12
              (iter_list start step count) m0 m1 m12_s
              (iter_list_pairwise_step count start step Hst_pos)
              (fun t a b a' _ => Hcompat fuel1 env1 iv1 body1 t a b a')
              (fun t a b a' _ => Hcompat fuel2 env2 iv2 body2 t a b a')
              (fun t a b a' _ => Hcompat12 t a b a')
              (Hcomm_gen fuel1 fuel2 env1 env2 iv1 iv2 body1 body2 owned1 owned2 tenv1 tenv2
                 Hchk1 Hchk2 Hm1 Hm2 Hr1 Hw1 Hr2 Hw2 (fun v1 v2 b1 d1 b2 d2 Hc E1 L1 E2 L2 => or_introl (Hdisj12 v1 v2 b1 d1 b2 d2 Hc E1 L1 E2 L2)))
              Hmatch12
              Hit1 Hit2_s) as [m12_f [Hit12_f Heq_12f]].
  (* Step 2: Fuse combined sibling producers step12 with consumer stepB into gF *)
  assert (Heq_mB : byte_memory_equiv mB0 m12_f).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Heq2B|].
    eapply byte_memory_equiv_trans; [exact Heq12_s | exact Heq_12f]. }
  destruct (run_iters_equiv (iter_list start step count) stepB mB0 m12_f m12B
              (fun t a b a' _ => Hcompat fuelB envB ivB bodyB t a b a')
              Heq_mB HitB) as [m12B_s [HitB_s Heq_B_s]].
  assert (Hcomm12B : forall tA tB a0 a1 a2,
    In tA (iter_list start step count) -> In tB (iter_list start step count) ->
    tB + step <= tA ->
    step12 tA a0 = Returned a1 -> stepB tB a1 = Returned a2 ->
    exists b1 b2, stepB tB a0 = Returned b1 /\ step12 tA b1 = Returned b2 /\ byte_memory_equiv a2 b2).
  { intros tA tB a0 a1 a2 HinA HinB Hlt Hs12 HsB.
    unfold step12, step1, step2, stepB, g1, g2, gB in Hs12, HsB |- *.
    destruct (void_body_step (flat_loop_body iw (eval_region_in_context fuel1 iw cfg context) env1 iv1 body1) tA a0) as [am|r| |r|r] eqn:Es1; cbn [bind_execution] in Hs12; try discriminate.
    destruct (Hcomm_gen fuel2 fuelB env2 envB iv2 ivB body2 bodyB owned2 ownedB tenv2 tenvB
                Hchk2 HchkB Hm2 HmB Hr2 Hw2 HrB HwB Hdisj2B tA tB am a1 a2 HinA HinB Hlt Hs12 HsB)
      as [bm1 [bm2 [Hsb_am [Hs2_bm Heq_a2]]]].
    destruct (Hcomm_gen fuel1 fuelB env1 envB iv1 ivB body1 bodyB owned1 ownedB tenv1 tenvB
                Hchk1 HchkB Hm1 HmB Hr1 Hw1 HrB HwB Hdisj1B tA tB a0 am bm1 HinA HinB Hlt Es1 Hsb_am)
      as [b1 [b12 [Hsb_a0 [Hs1_b1 Heq_bm1]]]].
    destruct (Hcompat fuel2 env2 iv2 body2 tA bm1 b12 bm2 Heq_bm1 Hs2_bm) as [b2 [Hs2_b12 Heq_bm2]].
    exists b1, b2; repeat split; [exact Hsb_a0 | rewrite Hs1_b1; cbn [bind_execution]; exact Hs2_b12|].
    eapply byte_memory_equiv_trans; [exact Heq_a2 | exact Heq_bm2]. }
  assert (Hmatch3 : forall t a0 a1 a2,
    In t (iter_list start step count) ->
    step12 t a0 = Returned a1 -> stepB t a1 = Returned a2 ->
    exists aF, void_body_step gF t a0 = Returned aF /\ byte_memory_equiv a2 aF).
  { intros t a0 a1 a2 Hin Hs12 HsB.
    unfold step12 in Hs12; destruct (step1 t a0) as [am|r| |r|r] eqn:Es1; cbn [bind_execution] in Hs12; try discriminate.
    unfold step1, step2, stepB, void_body_step in Es1, Hs12, HsB |- *.
    destruct (g1 t [] a0) as [[[|? ?] r1]|r| |r|r] eqn:Eg1; cbn [bind_execution] in Es1; try discriminate; injection Es1 as ->.
    destruct (g2 t [] am) as [[[|? ?] r2]|r| |r|r] eqn:Eg2; cbn [bind_execution] in Hs12; try discriminate; injection Hs12 as ->.
    destruct (gB t [] a1) as [[[|? ?] r3]|r| |r|r] eqn:EgB; cbn [bind_execution] in HsB; try discriminate; injection HsB as ->.
    destruct (HbodyF t a0 am a1 a2 (Hiter_bounds t Hin) Eg1 Eg2 EgB) as [aF [EgF HeqF]].
    exists aF; split; [|exact HeqF].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgF) as [locF [HbfF HrgF]].
    unfold gF, flat_loop_body; cbn [bind_runtime_values]; rewrite HbfF; cbn [bind_execution].
    rewrite (region_complete_more_fuel fuelF (Nat.max fuelF count) iw cfg context YieldExit [] bodyF locF a0 [] aF (Nat.le_max_l _ _) HrgF); reflexivity. }
  destruct (fuse_iter_list_sound (fun t1 t2 => t1 + step <= t2) step12 stepB (void_body_step gF)
              (iter_list start step count) m0 m12_f m12B_s
              (iter_list_pairwise_step count start step Hst_pos)
              (fun t a b a' _ => Hcompat12 t a b a')
              (fun t a b a' _ => Hcompat fuelB envB ivB bodyB t a b a')
              (fun t a b a' _ => Hcompat (Nat.max fuelF count) envF ivF bodyF t a b a')
              Hcomm12B Hmatch3 Hit12_f HitB_s) as [mF [HitF Heq_final]].
  exists (Nat.max fuelF count), mF; split.
  - unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution].
    rewrite HloF, HhiF, HstF; cbn [lookup_bindings length Nat.eqb andb bind_execution].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for.
    unfold eval_runtime_for, eval_typed_for in Efor1.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo_v; hi_v; st_v] && runtime_arguments_check iw [] []); [|discriminate].
    destruct lo_v, hi_v, st_v; try discriminate.
    destruct (0 <? signed_bits iw Index bits1); [|discriminate].
    change (signed_bits iw Index bits) with start; change (signed_bits iw Index bits0) with upper;
      change (signed_bits iw Index bits1) with step.
    match goal with |- context [run_typed_for _ _ _ ?g _ _ _ _ _] => change g with gF end.
    rewrite (run_iters_to_run_typed_for count (Nat.max fuelF count) iw gF start step upper m0 mF
               (Nat.le_max_r _ _)
               (fun k Hk => proj1 (loop_run_steps _ _ _ _ _ _ _ L1 k Hk))
               (loop_run_next _ _ _ _ _ _ _ L1)
               (loop_run_stop _ _ _ _ _ _ _ L1)
               HitF); reflexivity.
  - eapply byte_memory_equiv_trans; [exact Heq_B_s | exact Heq_final].
Qed.

(** Decidable 3-stage sibling+consumer fusion plan ([A1; A2; B] -> F). *)
Record tile_stage_sibling_plan := {
  tssp_A1 : tile_stage_loop;
  tssp_A2 : tile_stage_loop;
  tssp_B : tile_stage_loop;
  tssp_F : tile_stage_loop;
  tssp_lo : Z;
  tssp_hi : Z;
  tssp_step : Z;
  tssp_P1 : list structured_instruction;
  tssp_P2 : list structured_instruction;
  tssp_PB : list structured_instruction;
  tssp_F1 : structured_region;
  tssp_F2 : structured_region;
  tssp_FB : structured_region;
  tssp_s1 : list (nat * nat);
  tssp_s2 : list (nat * nat);
  tssp_rho : list (nat * nat);
  tssp_posT1 : nat;
  tssp_posTB1 : nat;
  tssp_kindT1 : tile_view_kind;
  tssp_posT2 : nat;
  tssp_posTB2 : nat;
  tssp_kindT2 : tile_view_kind
}.

Definition tile_stage_sibling_extract (iw : index_width)
    (params1 : list (nat * runtime_type)) (body1 : structured_region)
    (params2 : list (nat * runtime_type)) (body2 : structured_region)
    (paramsB : list (nat * runtime_type)) (bodyB : structured_region)
    (paramsF : list (nat * runtime_type)) (bodyF : structured_region)
    (linked1B linked2B : nat -> nat -> bool) : option tile_stage_sibling_plan :=
  match describe_tile_stage_loop body1, describe_tile_stage_loop body2,
        describe_tile_stage_loop bodyB, describe_tile_stage_loop bodyF with
  | Some A1, Some A2, Some B, Some F =>
      match prefix_index_constant (tsl_prefix A1) (tsl_lower A1),
            prefix_index_constant (tsl_prefix A1) (tsl_upper A1),
            prefix_index_constant (tsl_prefix A1) (tsl_step A1) with
      | Some lo_c, Some hi_c, Some st_c =>
          let n1 := length (tsl_prefix A1) in
          let n2 := length (tsl_prefix A2) in
          let P1 := firstn n1 (tsl_prefix F) in
          let P2 := firstn n2 (skipn n1 (tsl_prefix F)) in
          let PB := skipn (n1 + n2) (tsl_prefix F) in
          match split_region_at (region_length (tsl_body A1)) (tsl_body F) with
          | Some (F1, F2B) =>
              match split_region_at (region_length (tsl_body A2)) F2B with
              | Some (F2, FB) =>
                  match infer_region_rename (tsl_body A1) F1,
                        infer_region_rename (tsl_body A2) F2,
                        infer_region_rename (tsl_body B) FB with
                  | Some r1, Some r2, Some rB =>
                      let ids1 := map fst params1 in
                      let ids2 := map fst params2 in
                      let idsB := map fst paramsB in
                      let idsF := map fst paramsF in
                      let m1 := length ids1 in
                      let m2 := length ids2 in
                      let s1 := combine ids1 (firstn m1 idsF) ++
                                combine (list_ids (tsl_prefix A1)) (list_ids P1) ++
                                [(tsl_lower A1, tsl_lower F); (tsl_upper A1, tsl_upper F);
                                 (tsl_step A1, tsl_step F); (tsl_induction A1, tsl_induction F)] ++ r1 in
                      let s2 := (tsl_induction A2, tsl_induction F) ::
                                combine ids2 (firstn m2 (skipn m1 idsF)) ++
                                combine (list_ids (tsl_prefix A2)) (list_ids P2) ++ r2 in
                      let rho := (tsl_induction B, tsl_induction F) ::
                                 combine idsB (skipn (m1 + m2) idsF) ++
                                 combine (list_ids (tsl_prefix B)) (list_ids PB) ++ rB in
                      match find_shared_tile_intermediate ids1 idsB (region_store_views (tsl_body A1))
                              (region_load_views (tsl_body B)) (region_store_views (tsl_body B)) linked1B,
                            find_shared_tile_intermediate ids2 idsB (region_store_views (tsl_body A2))
                              (region_load_views (tsl_body B)) (region_store_views (tsl_body B)) linked2B with
                      | Some (p1, pB1), Some (p2, pB2) =>
                          match nth_error ids1 p1, nth_error ids2 p2 with
                          | Some v1, Some v2 =>
                              match infer_param_tile_kind params1 v1 ((tsl_induction A1, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix A1)) iw hi_c (tsl_body A1),
                                    infer_param_tile_kind params2 v2 ((tsl_induction A2, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix A2)) iw hi_c (tsl_body A2) with
                              | Some k1, Some k2 =>
                                  Some {| tssp_A1 := A1; tssp_A2 := A2; tssp_B := B; tssp_F := F;
                                          tssp_lo := lo_c; tssp_hi := hi_c; tssp_step := st_c;
                                          tssp_P1 := P1; tssp_P2 := P2; tssp_PB := PB;
                                          tssp_F1 := F1; tssp_F2 := F2; tssp_FB := FB;
                                          tssp_s1 := s1; tssp_s2 := s2; tssp_rho := rho;
                                          tssp_posT1 := p1; tssp_posTB1 := pB1; tssp_kindT1 := k1;
                                          tssp_posT2 := p2; tssp_posTB2 := pB2; tssp_kindT2 := k2 |}
                              | _, _ => None
                              end
                          | _, _ => None
                          end
                      | _, _ => None
                      end
                  | _, _, _ => None
                  end
              | None => None
              end
          | None => None
          end
      | _, _, _ => None
      end
  | _, _, _, _ => None
  end.

Definition pair_disjoint_atb (idsX idsY : list nat) (offX offY : nat) (separations : list (nat * nat))
    (shared : option (nat * nat)) (vX vY : nat) : bool :=
  match find_position vX idsX, find_position vY idsY with
  | Some pX, Some pY =>
      match shared with
      | Some (sX, sY) => (Nat.eqb pX sX && Nat.eqb pY sY) || separatedb separations (offX + pX) (offY + pY)
      | None => separatedb separations (offX + pX) (offY + pY)
      end
  | _, _ => false
  end.

Definition tile_stage_sibling_kernel_checkb (iw : index_width)
    (params1 params2 paramsB paramsF : list (nat * runtime_type))
    (separations : list (nat * nat))
    (linked12 linked1B linked2B : nat -> nat -> bool)
    (plan : tile_stage_sibling_plan) : bool :=
  let A1 := tssp_A1 plan in let A2 := tssp_A2 plan in
  let B := tssp_B plan in let F := tssp_F plan in
  let ids1 := map fst params1 in let ids2 := map fst params2 in
  let idsB := map fst paramsB in let idsF := map fst paramsF in
  let m1 := length ids1 in let m2 := length ids2 in
  let s1 := rename_of (tssp_s1 plan) in
  let s2 := rename_of (tssp_s2 plan) in
  let rho := rename_of (tssp_rho plan) in
  let top1 := ids1 ++ fusion_result_ids (tsl_prefix A1) in
  let top2 := ids2 ++ fusion_result_ids (tsl_prefix A2) in
  let topB := idsB ++ fusion_result_ids (tsl_prefix B) in
  let supp1 := tsl_induction A1 :: top1 ++ region_defined_ids (tsl_body A1) in
  let supp2 := tsl_induction A2 :: top2 ++ region_defined_ids (tsl_body A2) in
  let suppB := tsl_induction B :: topB ++ region_defined_ids (tsl_body B) in
  let lo_c := tssp_lo plan in let hi_c := tssp_hi plan in let st_c := tssp_step plan in
  let half := scalar_half iw Index in
  let owned1 := match nth_error ids1 (tssp_posT1 plan) with Some v => [(v, tssp_kindT1 plan)] | None => [] end in
  let owned2 := match nth_error ids2 (tssp_posT2 plan) with Some v => [(v, tssp_kindT2 plan)] | None => [] end in
  let ownedB :=
    match nth_error idsB (tssp_posTB1 plan), nth_error idsB (tssp_posTB2 plan) with
    | Some v1, Some v2 => [(v1, tssp_kindT1 plan); (v2, tssp_kindT2 plan)]
    | _, _ => []
    end in
  let tenv1 := (tsl_induction A1, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix A1) in
  let tenv2 := (tsl_induction A2, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix A2) in
  let tenvB := (tsl_induction B, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix B) in
  let r1 := region_load_views (tsl_body A1) in let w1 := region_store_views (tsl_body A1) in
  let r2 := region_load_views (tsl_body A2) in let w2 := region_store_views (tsl_body A2) in
  let rB := region_load_views (tsl_body B) in let wB := region_store_views (tsl_body B) in
  let all_top_F := map s1 top1 ++ map s2 top2 ++ map rho topB in
  (0 <=? lo_c) && (lo_c <? half) && (0 <=? hi_c) && (hi_c <? half) &&
  (0 <? st_c) && (st_c <? half) &&
  (nat_list_eqb (fusion_load_views (tsl_prefix A1)) []) &&
  (nat_list_eqb (fusion_load_views (tsl_prefix A2)) []) &&
  (nat_list_eqb (fusion_load_views (tsl_prefix B)) []) &&
  (Nat.eqb (length idsF) (m1 + m2 + length idsB)) &&
  (nat_list_eqb (map s1 ids1) (firstn m1 idsF)) &&
  (nat_list_eqb (map s2 ids2) (firstn m2 (skipn m1 idsF))) &&
  (nat_list_eqb (map rho idsB) (skipn (m1 + m2) idsF)) &&
  (renamed_primitivesb top1 s1 (tsl_prefix A1) (tssp_P1 plan)) &&
  (renamed_primitivesb top2 s2 (tsl_prefix A2) (tssp_P2 plan)) &&
  (renamed_primitivesb topB rho (tsl_prefix B) (tssp_PB plan)) &&
  (Nat.eqb (tsl_lower F) (s1 (tsl_lower A1))) &&
  (Nat.eqb (tsl_upper F) (s1 (tsl_upper A1))) &&
  (Nat.eqb (tsl_step F) (s1 (tsl_step A1))) &&
  (Nat.eqb (tsl_induction F) (s1 (tsl_induction A1))) &&
  (Nat.eqb (s2 (tsl_induction A2)) (s1 (tsl_induction A1))) &&
  (Nat.eqb (rho (tsl_induction B)) (s1 (tsl_induction A1))) &&
  (memb (tsl_lower A1) top1) && (memb (tsl_upper A1) top1) && (memb (tsl_step A1) top1) &&
  (bound_linkb ids1 ids2 (tsl_prefix A1) (tsl_prefix A2) linked12 (tsl_lower A1) (tsl_lower A2)) &&
  (bound_linkb ids1 ids2 (tsl_prefix A1) (tsl_prefix A2) linked12 (tsl_upper A1) (tsl_upper A2)) &&
  (bound_linkb ids1 ids2 (tsl_prefix A1) (tsl_prefix A2) linked12 (tsl_step A1) (tsl_step A2)) &&
  (bound_linkb ids1 idsB (tsl_prefix A1) (tsl_prefix B) linked1B (tsl_lower A1) (tsl_lower B)) &&
  (bound_linkb ids1 idsB (tsl_prefix A1) (tsl_prefix B) linked1B (tsl_upper A1) (tsl_upper B)) &&
  (bound_linkb ids1 idsB (tsl_prefix A1) (tsl_prefix B) linked1B (tsl_step A1) (tsl_step B)) &&
  (match certify_scoped_structured_region supp1 s1 (tsl_body A1) (tssp_F1 plan) with Some _ => true | None => false end) &&
  (match certify_scoped_structured_region supp2 s2 (tsl_body A2) (tssp_F2 plan) with Some _ => true | None => false end) &&
  (match certify_scoped_structured_region suppB rho (tsl_body B) (tssp_FB plan) with Some _ => true | None => false end) &&
  (scoped_injectiveb supp1 s1) && (scoped_injectiveb supp2 s2) && (scoped_injectiveb suppB rho) &&
  (forallb (fun id => negb (memb id top1)) (tsl_induction A1 :: region_defined_ids (tsl_body A1))) &&
  (forallb (fun id => negb (memb id top2)) (tsl_induction A2 :: region_defined_ids (tsl_body A2))) &&
  (forallb (fun id => negb (memb id topB)) (tsl_induction B :: region_defined_ids (tsl_body B))) &&
  (negb (memb (s1 (tsl_induction A1)) all_top_F)) &&
  (forallb (fun id => negb (memb (s1 id) (s1 (tsl_induction A1) :: all_top_F ++ map s2 (region_defined_ids (tsl_body A2)) ++ map rho (region_defined_ids (tsl_body B)))))
           (region_defined_ids (tsl_body A1))) &&
  (forallb (fun id => negb (memb (s2 id) (s1 (tsl_induction A1) :: all_top_F ++ map s1 (region_defined_ids (tsl_body A1)) ++ map rho (region_defined_ids (tsl_body B)))))
           (region_defined_ids (tsl_body A2))) &&
  (forallb (fun id => negb (memb (rho id) (s1 (tsl_induction A1) :: all_top_F ++ map s1 (region_defined_ids (tsl_body A1)) ++ map s2 (region_defined_ids (tsl_body A2)))))
           (region_defined_ids (tsl_body B))) &&
  (forallb (view_is_memrefb params1) (r1 ++ w1)) &&
  (forallb (view_is_memrefb params2) (r2 ++ w2)) &&
  (forallb (view_is_memrefb paramsB) (rB ++ wB)) &&
  (* Two distinct tile-owned intermediates T1 and T2 *)
  (linked1B (tssp_posT1 plan) (tssp_posTB1 plan)) &&
  (linked2B (tssp_posT2 plan) (tssp_posTB2 plan)) &&
  (negb (Nat.eqb (tssp_posTB1 plan) (tssp_posTB2 plan))) &&
  (match nth_error params1 (tssp_posT1 plan) with Some (_, ty) => param_matches_tile_kindb ty (tssp_kindT1 plan) | None => false end) &&
  (match nth_error params2 (tssp_posT2 plan) with Some (_, ty) => param_matches_tile_kindb ty (tssp_kindT2 plan) | None => false end) &&
  (match nth_error paramsB (tssp_posTB1 plan) with Some (_, ty) => param_matches_tile_kindb ty (tssp_kindT1 plan) | None => false end) &&
  (match nth_error paramsB (tssp_posTB2 plan) with Some (_, ty) => param_matches_tile_kindb ty (tssp_kindT2 plan) | None => false end) &&
  (check_region_tile_footprint iw hi_c st_c owned1 tenv1 (tsl_body A1)) &&
  (check_region_tile_footprint iw hi_c st_c owned2 tenv2 (tsl_body A2)) &&
  (check_region_tile_footprint iw hi_c st_c ownedB tenvB (tsl_body B)) &&
  (* Sibling disjointness between A1 and A2 *)
  (forallb (fun v1 => forallb (fun v2 => pair_disjoint_atb ids1 ids2 0 m1 separations None v1 v2) (r2 ++ w2)) w1) &&
  (forallb (fun v1 => forallb (fun v2 => pair_disjoint_atb ids1 ids2 0 m1 separations None v1 v2) w2) r1) &&
  (* A1 vs B (disjoint or shared T1) *)
  (forallb (fun v1 => forallb (fun vB => pair_disjoint_atb ids1 idsB 0 (m1 + m2) separations (Some (tssp_posT1 plan, tssp_posTB1 plan)) v1 vB) (rB ++ wB)) w1) &&
  (forallb (fun v1 => forallb (fun vB => pair_disjoint_atb ids1 idsB 0 (m1 + m2) separations (Some (tssp_posT1 plan, tssp_posTB1 plan)) v1 vB) wB) r1) &&
  (* A2 vs B (disjoint or shared T2) *)
  (forallb (fun v2 => forallb (fun vB => pair_disjoint_atb ids2 idsB m1 (m1 + m2) separations (Some (tssp_posT2 plan, tssp_posTB2 plan)) v2 vB) (rB ++ wB)) w2) &&
  (forallb (fun v2 => forallb (fun vB => pair_disjoint_atb ids2 idsB m1 (m1 + m2) separations (Some (tssp_posT2 plan, tssp_posTB2 plan)) v2 vB) wB) r2).

Definition tile_stage_sibling_kernel_check (iw : index_width)
    (params1 : list (nat * runtime_type)) (body1 : structured_region)
    (params2 : list (nat * runtime_type)) (body2 : structured_region)
    (paramsB : list (nat * runtime_type)) (bodyB : structured_region)
    (paramsF : list (nat * runtime_type)) (bodyF : structured_region)
    (separations : list (nat * nat))
    (linked12 linked1B linked2B : nat -> nat -> bool) : option tile_stage_sibling_plan :=
  match tile_stage_sibling_extract iw params1 body1 params2 body2 paramsB bodyB paramsF bodyF linked1B linked2B with
  | Some plan =>
      if tile_stage_sibling_kernel_checkb iw params1 params2 paramsB paramsF separations linked12 linked1B linked2B plan
      then Some plan else None
  | None => None
  end.

Lemma firstn_skipn_3 : forall {A : Type} (n1 n2 : nat) (xs : list A),
  xs = firstn n1 xs ++ firstn n2 (skipn n1 xs) ++ skipn (n1 + n2) xs.
Proof.
  intros A n1 n2 xs; rewrite Nat.add_comm, <- skipn_skipn, !firstn_skipn; reflexivity.
Qed.

Theorem tile_stage_sibling_kernel_fusion :
  forall iw cfg context params1 body1 params2 body2 paramsB bodyB paramsF bodyF
         schema1 schema2 schemaB separations linked12 linked1B linked2B plan
         args1 args2 argsB arguments1 arguments2 argumentsB argumentsF entries1 entries2 entriesB
         fuel1 fuel2 fuelB fuelF M0 M20 MB0 values1 values2 valuesB valuesF final1 final2 finalB finalF,
    check_execution_context iw context = Returned tt ->
    tile_stage_sibling_kernel_check iw params1 body1 params2 body2 paramsB bodyB paramsF bodyF
      separations linked12 linked1B linked2B = Some plan ->
    (forall p q, linked12 p q = true -> nth_error args1 p = nth_error args2 q) ->
    (forall p q, linked1B p q = true -> nth_error args1 p = nth_error argsB q) ->
    (forall p q, linked2B p q = true -> nth_error args2 p = nth_error argsB q) ->
    NoDup (map fst params1) -> NoDup (map fst params2) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
    attach_arguments params1 args1 = Returned arguments1 ->
    attach_arguments params2 args2 = Returned arguments2 ->
    attach_arguments paramsB argsB = Returned argumentsB ->
    attach_arguments paramsF (args1 ++ args2 ++ argsB) = Returned argumentsF ->
    input_contract_valid iw cfg (map snd params1) schema1 args1 entries1 ->
    input_contract_valid iw cfg (map snd params2) schema2 args2 entries2 ->
    input_contract_valid iw cfg (map snd paramsB) schemaB argsB entriesB ->
    Forall (argument_separation (args1 ++ args2 ++ argsB)) separations ->
    byte_memory_equiv final1 M20 ->
    byte_memory_equiv final2 MB0 ->
    eval_region_in_context fuel1 iw cfg context ReturnExit [] body1 (argument_environment arguments1) M0 = Returned (values1, final1) ->
    eval_region_in_context fuel2 iw cfg context ReturnExit [] body2 (argument_environment arguments2) M20 = Returned (values2, final2) ->
    eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0 = Returned (valuesB, finalB) ->
    eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0 = Returned (valuesF, finalF) ->
    byte_memory_equiv finalB finalF /\
    exists view1 view2,
      argument_view args1 (tssp_posT1 plan) = Some view1 /\
      argument_view args2 (tssp_posT2 plan) = Some view2 /\
      (forall id, id <> view_allocation view1 -> id <> view_allocation view2 -> allocation_agree finalB finalF id).
Proof.
  intros iw cfg context params1 body1 params2 body2 paramsB bodyB paramsF bodyF
    schema1 schema2 schemaB separations linked12 linked1B linked2B plan
    args1 args2 argsB arguments1 arguments2 argumentsB argumentsF entries1 entries2 entriesB
    fuel1 fuel2 fuelB fuelF M0 M20 MB0 values1 values2 valuesB valuesF final1 final2 finalB finalF
    Hctx Hchk Hlnk12 Hlnk1B Hlnk2B Hids1 Hids2 HidsB HidsF Hatt1 Hatt2 HattB HattF
    Hcont1 Hcont2 HcontB Hsep Heq12 Heq2B Hrun1 Hrun2 HrunB HrunF.
  unfold tile_stage_sibling_kernel_check in Hchk.
  destruct (tile_stage_sibling_extract iw params1 body1 params2 body2 paramsB bodyB paramsF bodyF linked1B linked2B)
    as [found|] eqn:Eext; [|discriminate].
  destruct (tile_stage_sibling_kernel_checkb iw params1 params2 paramsB paramsF separations linked12 linked1B linked2B found)
    eqn:Hval; [|discriminate].
  injection Hchk as <-.
  unfold tile_stage_sibling_extract in Eext.
  destruct (describe_tile_stage_loop body1) as [A1|] eqn:Ed1; [|discriminate].
  destruct (describe_tile_stage_loop body2) as [A2|] eqn:Ed2; [|discriminate].
  destruct (describe_tile_stage_loop bodyB) as [B|] eqn:EdB; [|discriminate].
  destruct (describe_tile_stage_loop bodyF) as [F|] eqn:EdF; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix A1) (tsl_lower A1)) as [lo_c|] eqn:EloC; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix A1) (tsl_upper A1)) as [hi_c|] eqn:EhiC; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix A1) (tsl_step A1)) as [st_c|] eqn:EstC; [|discriminate].
  destruct (split_region_at (region_length (tsl_body A1)) (tsl_body F)) as [[F1 F2B]|] eqn:Esp1; [|discriminate].
  destruct (split_region_at (region_length (tsl_body A2)) F2B) as [[F2 FB]|] eqn:Esp2; [|discriminate].
  destruct (infer_region_rename (tsl_body A1) F1) as [r1_tab|] eqn:Er1; [|discriminate].
  destruct (infer_region_rename (tsl_body A2) F2) as [r2_tab|] eqn:Er2; [|discriminate].
  destruct (infer_region_rename (tsl_body B) FB) as [rB_tab|] eqn:ErB; [|discriminate].
  destruct (find_shared_tile_intermediate (map fst params1) (map fst paramsB) (region_store_views (tsl_body A1))
              (region_load_views (tsl_body B)) (region_store_views (tsl_body B)) linked1B) as [[p1 pB1]|] eqn:Esh1; [|discriminate].
  destruct (find_shared_tile_intermediate (map fst params2) (map fst paramsB) (region_store_views (tsl_body A2))
              (region_load_views (tsl_body B)) (region_store_views (tsl_body B)) linked2B) as [[p2 pB2]|] eqn:Esh2; [|discriminate].
  destruct (nth_error (map fst params1) p1) as [vT1|] eqn:EvT1; [|discriminate].
  destruct (nth_error (map fst params2) p2) as [vT2|] eqn:EvT2; [|discriminate].
  destruct (infer_param_tile_kind params1 vT1 ((tsl_induction A1, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix A1)) iw hi_c (tsl_body A1)) as [k1|] eqn:Ek1; [|discriminate].
  destruct (infer_param_tile_kind params2 vT2 ((tsl_induction A2, TiOuterOff 0 0) :: prefix_tile_env iw (tsl_prefix A2)) iw hi_c (tsl_body A2)) as [k2|] eqn:Ek2; [|discriminate].
  injection Eext as <-.
  destruct (describe_tile_stage_loop_sound _ _ Ed1) as [Hy1 [HprimP1 ->]].
  destruct (describe_tile_stage_loop_sound _ _ Ed2) as [Hy2 [HprimP2 ->]].
  destruct (describe_tile_stage_loop_sound _ _ EdB) as [HyB [HprimPB ->]].
  destruct (describe_tile_stage_loop_sound _ _ EdF) as [HyF [HprimPF ->]].
  destruct (split_region_at_sound _ _ _ _ Esp1) as [HyF1 Eapp1].
  destruct (split_region_at_sound _ _ _ _ Esp2) as [HyF2 Eapp2].
  unfold tile_stage_sibling_kernel_checkb in Hval;
    cbn [tssp_A1 tssp_A2 tssp_B tssp_F tssp_lo tssp_hi tssp_step tssp_P1 tssp_P2 tssp_PB
         tssp_F1 tssp_F2 tssp_FB tssp_s1 tssp_s2 tssp_rho tssp_posT1 tssp_posTB1 tssp_kindT1
         tssp_posT2 tssp_posTB2 tssp_kindT2] in Hval |- *;
    cbv zeta in Hval.
  (* O(n) unpacking of Hval *)
  apply Bool.andb_true_iff in Hval as [Hval Hsep2Brw].
  apply Bool.andb_true_iff in Hval as [Hval Hsep2Bwr].
  apply Bool.andb_true_iff in Hval as [Hval Hsep1Brw].
  apply Bool.andb_true_iff in Hval as [Hval Hsep1Bwr].
  apply Bool.andb_true_iff in Hval as [Hval Hsep12rw].
  apply Bool.andb_true_iff in Hval as [Hval Hsep12wr].
  apply Bool.andb_true_iff in Hval as [Hval HfpB].
  apply Bool.andb_true_iff in Hval as [Hval Hfp2].
  apply Bool.andb_true_iff in Hval as [Hval Hfp1].
  apply Bool.andb_true_iff in Hval as [Hval HmtB2].
  apply Bool.andb_true_iff in Hval as [Hval HmtB1].
  apply Bool.andb_true_iff in Hval as [Hval Hmt2].
  apply Bool.andb_true_iff in Hval as [Hval Hmt1].
  apply Bool.andb_true_iff in Hval as [Hval HnePB].
  apply Bool.andb_true_iff in Hval as [Hval HlkT2].
  apply Bool.andb_true_iff in Hval as [Hval HlkT1].
  apply Bool.andb_true_iff in Hval as [Hval HmemB].
  apply Bool.andb_true_iff in Hval as [Hval Hmem2].
  apply Bool.andb_true_iff in Hval as [Hval Hmem1].
  apply Bool.andb_true_iff in Hval as [Hval HdisjB].
  apply Bool.andb_true_iff in Hval as [Hval Hdisj2].
  apply Bool.andb_true_iff in Hval as [Hval Hdisj1].
  apply Bool.andb_true_iff in Hval as [Hval HivFresh].
  apply Bool.andb_true_iff in Hval as [Hval HfrB].
  apply Bool.andb_true_iff in Hval as [Hval Hfr2].
  apply Bool.andb_true_iff in Hval as [Hval Hfr1].
  apply Bool.andb_true_iff in Hval as [Hval HinjB].
  apply Bool.andb_true_iff in Hval as [Hval Hinj2].
  apply Bool.andb_true_iff in Hval as [Hval Hinj1].
  apply Bool.andb_true_iff in Hval as [Hval HscB].
  apply Bool.andb_true_iff in Hval as [Hval Hsc2].
  apply Bool.andb_true_iff in Hval as [Hval Hsc1].
  apply Bool.andb_true_iff in Hval as [Hval HblBst].
  apply Bool.andb_true_iff in Hval as [Hval HblBhi].
  apply Bool.andb_true_iff in Hval as [Hval HblBlo].
  apply Bool.andb_true_iff in Hval as [Hval Hbl2st].
  apply Bool.andb_true_iff in Hval as [Hval Hbl2hi].
  apply Bool.andb_true_iff in Hval as [Hval Hbl2lo].
  apply Bool.andb_true_iff in Hval as [Hval HstMem].
  apply Bool.andb_true_iff in Hval as [Hval HhiMem].
  apply Bool.andb_true_iff in Hval as [Hval HloMem].
  apply Bool.andb_true_iff in Hval as [Hval HivLinkB].
  apply Bool.andb_true_iff in Hval as [Hval HivLink2].
  apply Bool.andb_true_iff in Hval as [Hval HivF].
  apply Bool.andb_true_iff in Hval as [Hval HstF].
  apply Bool.andb_true_iff in Hval as [Hval HhiF].
  apply Bool.andb_true_iff in Hval as [Hval HloF].
  apply Bool.andb_true_iff in Hval as [Hval HrenPB].
  apply Bool.andb_true_iff in Hval as [Hval HrenP2].
  apply Bool.andb_true_iff in Hval as [Hval HrenP1].
  apply Bool.andb_true_iff in Hval as [Hval HrhoP].
  apply Bool.andb_true_iff in Hval as [Hval Hs2P].
  apply Bool.andb_true_iff in Hval as [Hval Hs1P].
  apply Bool.andb_true_iff in Hval as [Hval HlenF].
  apply Bool.andb_true_iff in Hval as [Hval HlfB].
  apply Bool.andb_true_iff in Hval as [Hval Hlf2].
  apply Bool.andb_true_iff in Hval as [Hval Hlf1].
  apply Bool.andb_true_iff in Hval as [Hval Hst_lt].
  apply Bool.andb_true_iff in Hval as [Hval Hst_pos].
  apply Bool.andb_true_iff in Hval as [Hval Hhi_lt].
  apply Bool.andb_true_iff in Hval as [Hval Hhi_ge].
  apply Bool.andb_true_iff in Hval as [Hlo_ge Hlo_lt].
  apply Z.leb_le in Hlo_ge, Hhi_ge; apply Z.ltb_lt in Hlo_lt, Hhi_lt, Hst_pos, Hst_lt.
  apply nat_list_eqb_spec in Hlf1, Hlf2, HlfB, Hs1P, Hs2P, HrhoP.
  apply Nat.eqb_eq in HlenF, HloF, HhiF, HstF, HivF, HivLink2, HivLinkB.
  apply Bool.negb_true_iff in HnePB; apply Nat.eqb_neq in HnePB.
  apply renamed_primitivesb_sound in HrenP1, HrenP2, HrenPB.
  apply memb_sound in HloMem, HhiMem, HstMem.
  apply scoped_injectiveb_sound in Hinj1, Hinj2, HinjB.
  destruct (certify_scoped_structured_region _ _ (tsl_body A1) F1) as [Hscoped1|] eqn:Esc1; [|discriminate].
  destruct (certify_scoped_structured_region _ _ (tsl_body A2) F2) as [Hscoped2|] eqn:Esc2; [|discriminate].
  destruct (certify_scoped_structured_region _ _ (tsl_body B) FB) as [HscopedB|] eqn:EscB; [|discriminate].
  set (P1 := firstn (length (tsl_prefix A1)) (tsl_prefix F)) in *.
  set (P2 := firstn (length (tsl_prefix A2)) (skipn (length (tsl_prefix A1)) (tsl_prefix F))) in *.
  set (PB := skipn (length (tsl_prefix A1) + length (tsl_prefix A2)) (tsl_prefix F)) in *.
  set (s1 := rename_of (combine (map fst params1) (firstn (length (map fst params1)) (map fst paramsF)) ++
         combine (list_ids (tsl_prefix A1)) (list_ids P1) ++
         (tsl_lower A1, tsl_lower F) :: (tsl_upper A1, tsl_upper F) :: (tsl_step A1, tsl_step F) :: (tsl_induction A1, tsl_induction F) :: r1_tab)) in *.
  set (s2 := rename_of ((tsl_induction A2, tsl_induction F) ::
         combine (map fst params2) (firstn (length (map fst params2)) (skipn (length (map fst params1)) (map fst paramsF))) ++
         combine (list_ids (tsl_prefix A2)) (list_ids P2) ++ r2_tab)) in *.
  set (rho := rename_of ((tsl_induction B, tsl_induction F) ::
         combine (map fst paramsB) (skipn (length (map fst params1) + length (map fst params2)) (map fst paramsF)) ++
         combine (list_ids (tsl_prefix B)) (list_ids PB) ++ rB_tab)) in *.
  set (E10 := argument_environment arguments1) in *.
  set (E20 := argument_environment arguments2) in *.
  set (EB0 := argument_environment argumentsB) in *.
  set (EF0 := argument_environment argumentsF) in *.
  pose proof (attach_length _ _ _ Hatt1) as Hlen1.
  pose proof (attach_length _ _ _ Hatt2) as Hlen2.
  pose proof (attach_length _ _ _ HattB) as HlenB.
  assert (Hparams1 : forall id, In id (map fst params1) -> E10 id <> None /\ E10 id = EF0 (s1 id)).
  { intros id Hin; apply In_nth_error in Hin as [p Hp].
    destruct (attach_lookup _ _ _ _ _ Hids1 Hatt1 Hp) as [val [Hv Hev]].
    assert (Hbnd : (p < length (map fst params1))%nat) by (apply nth_error_Some; congruence).
    assert (HpF : nth_error (map fst paramsF) p = Some (s1 id)).
    { rewrite (firstn_skipn_3 (length (map fst params1)) (length (map fst params2)) (map fst paramsF)), nth_error_app1 by (rewrite length_firstn; lia).
      rewrite <- Hs1P, nth_error_map, Hp; reflexivity. }
    destruct (attach_lookup _ _ _ _ _ HidsF HattF HpF) as [val' [Hvf Hevf]].
    rewrite nth_error_app1 in Hvf by lia; rewrite Hv in Hvf; injection Hvf as <-.
    unfold E10, EF0; rewrite Hev, Hevf; split; [discriminate | reflexivity]. }
  assert (Hparams2 : forall id, In id (map fst params2) -> E20 id <> None /\ E20 id = EF0 (s2 id)).
  { intros id Hin; apply In_nth_error in Hin as [q Hq].
    destruct (attach_lookup _ _ _ _ _ Hids2 Hatt2 Hq) as [val [Hv Hev]].
    assert (Hbnd : (q < length (map fst params2))%nat) by (apply nth_error_Some; congruence).
    assert (HpF : nth_error (map fst paramsF) (length (map fst params1) + q)%nat = Some (s2 id)).
    { rewrite (firstn_skipn_3 (length (map fst params1)) (length (map fst params2)) (map fst paramsF)).
      rewrite nth_error_app2 by (rewrite length_firstn; lia).
      rewrite length_firstn, Nat.min_l by lia.
      replace (length (map fst params1) + q - length (map fst params1))%nat with q by lia.
      rewrite nth_error_app1 by (rewrite length_firstn, length_skipn; lia).
      rewrite <- Hs2P, nth_error_map, Hq; reflexivity. }
    destruct (attach_lookup _ _ _ _ _ HidsF HattF HpF) as [val' [Hvf Hevf]].
    rewrite nth_error_app2 in Hvf by lia; rewrite Hlen1 in Hvf.
    replace (length (map fst params1) + q - length (map fst params1))%nat with q in Hvf by lia.
    rewrite nth_error_app1 in Hvf by lia; rewrite Hv in Hvf; injection Hvf as <-.
    unfold E20, EF0; rewrite Hev, Hevf; split; [discriminate | reflexivity]. }
  assert (HparamsB : forall id, In id (map fst paramsB) -> EB0 id <> None /\ EB0 id = EF0 (rho id)).
  { intros id Hin; apply In_nth_error in Hin as [r Hr].
    destruct (attach_lookup _ _ _ _ _ HidsB HattB Hr) as [val [Hv Hev]].
    assert (HpF : nth_error (map fst paramsF) (length (map fst params1) + length (map fst params2) + r)%nat = Some (rho id)).
    { rewrite (firstn_skipn_3 (length (map fst params1)) (length (map fst params2)) (map fst paramsF)).
      rewrite app_assoc, nth_error_app2 by (rewrite length_app, !length_firstn, length_skipn; lia).
      rewrite length_app, !length_firstn, length_skipn, !Nat.min_l by lia.
      replace (length (map fst params1) + length (map fst params2) + r - (length (map fst params1) + length (map fst params2)))%nat with r by lia.
      rewrite <- HrhoP, nth_error_map, Hr; reflexivity. }
    destruct (attach_lookup _ _ _ _ _ HidsF HattF HpF) as [val' [Hvf Hevf]].
    rewrite app_assoc, nth_error_app2 in Hvf by (rewrite length_app; lia).
    rewrite length_app, Hlen1, Hlen2 in Hvf.
    replace (length (map fst params1) + length (map fst params2) + r - (length (map fst params1) + length (map fst params2)))%nat with r in Hvf by lia.
    rewrite Hv in Hvf; injection Hvf as <-.
    unfold EB0, EF0; rewrite Hev, Hevf; split; [discriminate | reflexivity]. }
  (* Unpack flat_loop_region_returned for A1, A2, B, F *)
  unfold flat_region in Hrun1, Hrun2, HrunB, HrunF.
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx Hrun1)
    as [rem1 [E1 [m1_0 [loV [hiV [stV [Hpref1 [Hlo1 [Hhi1 [Hst1 Hloop1]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx Hrun2)
    as [rem2 [E2 [m2_p [lo2' [hi2' [st2' [Hpref2 [Hlo2 [Hhi2 [Hst2 Hloop2]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HrunB)
    as [remB [EB [mB_p [loB' [hiB' [stB' [HprefB [HloB [HhiB [HstB HloopB]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HrunF)
    as [remF [EF [mF_p [loF' [hiF' [stF' [HprefF [HloF' [HhiF' [HstF' HloopF]]]]]]]]]].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimP1 Hpref1) as ->.
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimP2 Hpref2) as ->.
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimPB HprefB) as ->.
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimPF HprefF) as ->.
  assert (Hpf_split : tsl_prefix F = P1 ++ P2 ++ PB) by (unfold P1, P2, PB; apply firstn_skipn_3).
  rewrite Hpf_split in HprefF, HprimPF.
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ HprefF) as [remF1 [EF1 [mF1 [HprefF1 HprefF2B]]]].
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ HprefF2B) as [remF2 [EF2 [mF2 [HprefF2 HprefFB]]]].
  rewrite !forallb_app in HprimPF; apply Bool.andb_true_iff in HprimPF as [HprimF1 HprimF2B];
    apply Bool.andb_true_iff in HprimF2B as [HprimF2 HprimFB].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimF1 HprefF1) as ->.
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimF2 HprefF2) as ->.
  (* Prefix transports *)
  assert (Hinj_top1 : scoped_renaming_injective (fun id => In id (map fst params1 ++ fusion_result_ids (tsl_prefix A1))) s1)
    by (eapply scoped_renaming_injective_subset; [|exact Hinj1]; intros id Hin; right; apply in_or_app; left; exact Hin).
  assert (Hinj_top2 : scoped_renaming_injective (fun id => In id (map fst params2 ++ fusion_result_ids (tsl_prefix A2))) s2)
    by (eapply scoped_renaming_injective_subset; [|exact Hinj2]; intros id Hin; right; apply in_or_app; left; exact Hin).
  assert (Hinj_topB : scoped_renaming_injective (fun id => In id (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) rho)
    by (eapply scoped_renaming_injective_subset; [|exact HinjB]; intros id Hin; right; apply in_or_app; left; exact Hin).
  assert (Harg_ids1 : argument_ids arguments1 = map fst params1)
    by (destruct (attach_arguments_exact _ _ _ Hatt1) as [Hs _]; rewrite <- Hs; unfold argument_signature; rewrite map_map; reflexivity).
  assert (Harg_ids2 : argument_ids arguments2 = map fst params2)
    by (destruct (attach_arguments_exact _ _ _ Hatt2) as [Hs _]; rewrite <- Hs; unfold argument_signature; rewrite map_map; reflexivity).
  assert (Harg_idsB : argument_ids argumentsB = map fst paramsB)
    by (destruct (attach_arguments_exact _ _ _ HattB) as [Hs _]; rewrite <- Hs; unfold argument_signature; rewrite map_map; reflexivity).
  assert (Harg_idsF : argument_ids argumentsF = map fst paramsF)
    by (destruct (attach_arguments_exact _ _ _ HattF) as [Hs _]; rewrite <- Hs; unfold argument_signature; rewrite map_map; reflexivity).
  assert (Hstart1 : scoped_renamed_environment (fun id => In id (map fst params1 ++ fusion_result_ids (tsl_prefix A1))) s1 E10 EF0).
  { intros id Hin; apply in_app_or in Hin as [Hp|Hr]; [exact (proj2 (Hparams1 id Hp))|].
    pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ HprimP1 Hpref1 Hr) as Hn1.
    pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ (s1 id) HprimF1 HprefF1) as HnF.
    rewrite (renamed_primitives_results _ _ _ _ HrenP1) in HnF; rewrite Hn1, HnF; [reflexivity | apply in_map; exact Hr]. }
  destruct (primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HprimP1 HrenP1 Hinj_top1 Hstart1
              (fun v Hv => ltac:(rewrite Hlf1 in Hv; contradiction)) Hpref1 HprefF1) as [_ [_ HrelF1]].
  assert (Hstart2 : scoped_renamed_environment (fun id => In id (map fst params2 ++ fusion_result_ids (tsl_prefix A2))) s2 E20 EF1).
  { intros id Hin; apply in_app_or in Hin as [Hp|Hr].
    - destruct (Hparams2 id Hp) as [Hne Heq]; destruct (E20 id) as [v|] eqn:Ev; [|contradiction].
      rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefF1 _ _ (eq_sym Heq)); reflexivity.
    - pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ HprimP2 Hpref2 Hr) as Hn2.
      pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ (s2 id) HprimF2 HprefF2) as HnF.
      rewrite (renamed_primitives_results _ _ _ _ HrenP2) in HnF; rewrite Hn2, HnF; [reflexivity | apply in_map; exact Hr]. }
  destruct (primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HprimP2 HrenP2 Hinj_top2 Hstart2
              (fun v Hv => ltac:(rewrite Hlf2 in Hv; contradiction)) Hpref2 HprefF2) as [_ [_ HrelF2]].
  assert (HstartB : scoped_renamed_environment (fun id => In id (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) rho EB0 EF2).
  { intros id Hin; apply in_app_or in Hin as [Hp|Hr].
    - destruct (HparamsB id Hp) as [Hne Heq]; destruct (EB0 id) as [v|] eqn:Ev; [|contradiction].
      pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefF1 _ _ (eq_sym Heq)) as E1'.
      rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefF2 _ _ E1'); reflexivity.
    - pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ HprimPB HprefB Hr) as HnB.
      pose proof (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ (rho id) HprimFB HprefFB) as HnF.
      rewrite (renamed_primitives_results _ _ _ _ HrenPB) in HnF; rewrite HnB, HnF; [reflexivity | apply in_map; exact Hr]. }
  destruct (primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HprimPB HrenPB Hinj_topB HstartB
              (fun v Hv => ltac:(rewrite HlfB in Hv; contradiction)) HprefB HprefFB) as [_ [_ HrelFB]].
  assert (Htop1 : forall id, In id (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) -> E1 id <> None /\ E1 id = EF (s1 id)).
  { intros id Hin; assert (Hne : E1 id <> None).
    { apply in_app_or in Hin as [Hp|Hr].
      - destruct (E10 id) as [v|] eqn:Ev; [|exfalso; exact (proj1 (Hparams1 id Hp) Ev)].
        rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref1 _ _ Ev); discriminate.
      - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ HprimP1 Hpref1 Hr). }
    split; [exact Hne|]; pose proof (HrelF1 id Hin) as Erel; rewrite Erel in Hne |- *.
    destruct (EF1 (s1 id)) as [v|] eqn:Ef1; [|exfalso; apply Hne; reflexivity].
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefF2 _ _ Ef1) as Ef2.
    rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefFB _ _ Ef2); reflexivity. }
  assert (Htop2 : forall id, In id (map fst params2 ++ fusion_result_ids (tsl_prefix A2)) -> E2 id <> None /\ E2 id = EF (s2 id)).
  { intros id Hin; assert (Hne : E2 id <> None).
    { apply in_app_or in Hin as [Hp|Hr].
      - destruct (E20 id) as [v|] eqn:Ev; [|exfalso; exact (proj1 (Hparams2 id Hp) Ev)].
        rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref2 _ _ Ev); discriminate.
      - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ HprimP2 Hpref2 Hr). }
    split; [exact Hne|]; pose proof (HrelF2 id Hin) as Erel; rewrite Erel in Hne |- *.
    destruct (EF2 (s2 id)) as [v|] eqn:Ef2; [|exfalso; apply Hne; reflexivity].
    rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefFB _ _ Ef2); reflexivity. }
  assert (HtopB : forall id, In id (map fst paramsB ++ fusion_result_ids (tsl_prefix B)) -> EB id <> None /\ EB id = EF (rho id)).
  { intros id Hin; split; [|exact (HrelFB id Hin)].
    apply in_app_or in Hin as [Hp|Hr].
    - destruct (EB0 id) as [v|] eqn:Ev; [|exfalso; exact (proj1 (HparamsB id Hp) Ev)].
      rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ Ev); discriminate.
    - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ HprimPB HprefB Hr). }
  (* Bounds match across A1, A2, B, F *)
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ Hpref1 EloC (conj Hlo_ge Hlo_lt)) as Hlo_val.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ Hpref1 EhiC (conj Hhi_ge Hhi_lt)) as Hhi_val.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ Hpref1 EstC (conj (Z.lt_le_incl _ _ Hst_pos) Hst_lt)) as Hst_val.
  rewrite Hlo_val in Hlo1; injection Hlo1 as <-.
  rewrite Hhi_val in Hhi1; injection Hhi1 as <-.
  rewrite Hst_val in Hst1; injection Hst1 as <-.
  assert (HsameF : forall id, In id (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) -> lookup_scalar EF (s1 id) = lookup_scalar E1 id)
    by (intros id Hin; unfold lookup_scalar; rewrite (proj2 (Htop1 id Hin)); reflexivity).
  assert (HloF_val : lookup_scalar EF (tsl_lower F) = Returned (Bits Index lo_c)) by (rewrite HloF, (HsameF _ HloMem); exact Hlo_val).
  assert (HhiF_val : lookup_scalar EF (tsl_upper F) = Returned (Bits Index hi_c)) by (rewrite HhiF, (HsameF _ HhiMem); exact Hhi_val).
  assert (HstF_val : lookup_scalar EF (tsl_step F) = Returned (Bits Index st_c)) by (rewrite HstF, (HsameF _ HstMem); exact Hst_val).
  rewrite HloF_val in HloF'; injection HloF' as <-.
  rewrite HhiF_val in HhiF'; injection HhiF' as <-.
  rewrite HstF_val in HstF'; injection HstF' as <-.
  assert (HallP1 : forall id, In id (map fst params1) -> E10 id <> None) by (intros id Hin; exact (proj1 (Hparams1 id Hin))).
  assert (Hsame2 : forall a b, bound_link (tsl_prefix A1) (tsl_prefix A2) (map fst params1) (map fst params2) E10 E20 a b -> lookup_scalar E2 b = lookup_scalar E1 a)
    by (intros a b Hbl; unfold lookup_scalar; rewrite (bound_link_value iw cfg context (tsl_prefix A1) (tsl_prefix A2) (map fst params1) (map fst params2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ HallP1 Hbl Hpref1 Hpref2); reflexivity).
  assert (HsameB : forall a b, bound_link (tsl_prefix A1) (tsl_prefix B) (map fst params1) (map fst paramsB) E10 EB0 a b -> lookup_scalar EB b = lookup_scalar E1 a)
    by (intros a b Hbl; unfold lookup_scalar; rewrite (bound_link_value iw cfg context (tsl_prefix A1) (tsl_prefix B) (map fst params1) (map fst paramsB) _ _ _ _ _ _ _ _ _ _ _ _ _ _ HallP1 Hbl Hpref1 HprefB); reflexivity).
  assert (Hlo2_val : lookup_scalar E2 (tsl_lower A2) = Returned (Bits Index lo_c))
    by (rewrite (Hsame2 _ _ (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Hlnk12 Hids1 Hids2 Hatt1 Hatt2 Hbl2lo)); exact Hlo_val).
  assert (Hhi2_val : lookup_scalar E2 (tsl_upper A2) = Returned (Bits Index hi_c))
    by (rewrite (Hsame2 _ _ (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Hlnk12 Hids1 Hids2 Hatt1 Hatt2 Hbl2hi)); exact Hhi_val).
  assert (Hst2_val : lookup_scalar E2 (tsl_step A2) = Returned (Bits Index st_c))
    by (rewrite (Hsame2 _ _ (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Hlnk12 Hids1 Hids2 Hatt1 Hatt2 Hbl2st)); exact Hst_val).
  assert (HloB_val : lookup_scalar EB (tsl_lower B) = Returned (Bits Index lo_c))
    by (rewrite (HsameB _ _ (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Hlnk1B Hids1 HidsB Hatt1 HattB HblBlo)); exact Hlo_val).
  assert (HhiB_val : lookup_scalar EB (tsl_upper B) = Returned (Bits Index hi_c))
    by (rewrite (HsameB _ _ (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Hlnk1B Hids1 HidsB Hatt1 HattB HblBhi)); exact Hhi_val).
  assert (HstB_val : lookup_scalar EB (tsl_step B) = Returned (Bits Index st_c))
    by (rewrite (HsameB _ _ (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Hlnk1B Hids1 HidsB Hatt1 HattB HblBst)); exact Hst_val).
  rewrite Hlo2_val in Hlo2; injection Hlo2 as <-; rewrite Hhi2_val in Hhi2; injection Hhi2 as <-; rewrite Hst2_val in Hst2; injection Hst2 as <-.
  rewrite HloB_val in HloB; injection HloB as <-; rewrite HhiB_val in HhiB; injection HhiB as <-; rewrite HstB_val in HstB; injection HstB as <-.
  (* Shared tile-owned intermediates T1 and T2 *)
  destruct (nth_error params1 p1) as [[id1 ty1]|] eqn:Ep1; [|discriminate].
  destruct (nth_error params2 p2) as [[id2 ty2]|] eqn:Ep2; [|discriminate].
  destruct (nth_error paramsB pB1) as [[vTB1 tyB1]|] eqn:EpB1; [|discriminate].
  destruct (nth_error paramsB pB2) as [[vTB2 tyB2]|] eqn:EpB2; [|discriminate].
  assert (Hid1_eq : id1 = vT1) by (rewrite nth_error_map, Ep1 in EvT1; injection EvT1; congruence); subst id1.
  assert (Hid2_eq : id2 = vT2) by (rewrite nth_error_map, Ep2 in EvT2; injection EvT2; congruence); subst id2.
  assert (EvTB1 : nth_error (map fst paramsB) pB1 = Some vTB1) by (rewrite nth_error_map, EpB1; reflexivity).
  assert (EvTB2 : nth_error (map fst paramsB) pB2 = Some vTB2) by (rewrite nth_error_map, EpB2; reflexivity).
  assert (HvTB_ne : vTB1 <> vTB2).
  { intro E; subst vTB2; apply HnePB; eapply NoDup_nth_error; [exact HidsB | apply nth_error_Some; congruence | congruence]. }
  destruct (attach_lookup _ _ _ _ _ Hids1 Hatt1 EvT1) as [bT1 [HbT1 HevT1]].
  destruct (attach_lookup _ _ _ _ _ Hids2 Hatt2 EvT2) as [bT2 [HbT2 HevT2]].
  destruct (attach_lookup _ _ _ _ _ HidsB HattB EvTB1) as [bTB1 [HbTB1 HevTB1]].
  destruct (attach_lookup _ _ _ _ _ HidsB HattB EvTB2) as [bTB2 [HbTB2 HevTB2]].
  rewrite <- (Hlnk1B _ _ HlkT1), HbT1 in HbTB1; injection HbTB1 as <-.
  rewrite <- (Hlnk2B _ _ HlkT2), HbT2 in HbTB2; injection HbTB2 as <-.
  destruct (param_matches_tile_kindb_sound _ _ _ _ _ _ _ _ _ _ _ Hcont1 Ep1 HbT1 Hmt1) as [dT1 [HlT1 [HargT1 Hvk1]]].
  destruct (param_matches_tile_kindb_sound _ _ _ _ _ _ _ _ _ _ _ Hcont2 Ep2 HbT2 Hmt2) as [dT2 [HlT2 [HargT2 Hvk2]]].
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref1 _ _ HevT1) as HE1_T1.
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref2 _ _ HevT2) as HE2_T2.
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ HevTB1) as HEB_T1.
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ HevTB2) as HEB_T2.
  set (owned1 := [(vT1, k1)]) in *.
  set (owned2 := [(vT2, k2)]) in *.
  set (ownedB := [(vTB1, k1); (vTB2, k2)]) in *.
  assert (Hviews1 : views_bound_in (region_load_views (tsl_body A1) ++ region_store_views (tsl_body A1)) owned1 E1).
  { intros v Hv; rewrite forallb_forall in Hmem1; specialize (Hmem1 v Hv).
    unfold view_is_memrefb in Hmem1; destruct (find_position v (map fst params1)) as [p|] eqn:Efp; [|discriminate].
    destruct (nth_error params1 p) as [[id ty]|] eqn:Ep; [|discriminate].
    apply find_position_sound in Efp; assert (Eid : id = v) by (rewrite nth_error_map, Ep in Efp; injection Efp; congruence); subst id.
    destruct (attach_lookup _ _ _ _ _ Hids1 Hatt1 Efp) as [b [Hb Hev]].
    destruct (param_is_memref_view _ _ _ _ _ _ _ _ _ _ Hcont1 Ep Hb Hmem1) as [d [Hlay _]].
    exists b, d; split; [eapply prefix_preserves; [exact Hpref1 | exact Hev] | split; [exact Hlay|]].
    cbn [owned1 lookup_owned_view]; destruct (Nat.eqb v vT1) eqn:Eqv; [|exact I].
    apply Nat.eqb_eq in Eqv; subst v.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref1 _ _ Hev) as Hev'.
    rewrite Hev' in HE1_T1; injection HE1_T1 as <-; rewrite Hlay in HlT1; injection HlT1 as <-; exact Hvk1. }
  assert (Hviews2 : views_bound_in (region_load_views (tsl_body A2) ++ region_store_views (tsl_body A2)) owned2 E2).
  { intros v Hv; rewrite forallb_forall in Hmem2; specialize (Hmem2 v Hv).
    unfold view_is_memrefb in Hmem2; destruct (find_position v (map fst params2)) as [p|] eqn:Efp; [|discriminate].
    destruct (nth_error params2 p) as [[id ty]|] eqn:Ep; [|discriminate].
    apply find_position_sound in Efp; assert (Eid : id = v) by (rewrite nth_error_map, Ep in Efp; injection Efp; congruence); subst id.
    destruct (attach_lookup _ _ _ _ _ Hids2 Hatt2 Efp) as [b [Hb Hev]].
    destruct (param_is_memref_view _ _ _ _ _ _ _ _ _ _ Hcont2 Ep Hb Hmem2) as [d [Hlay _]].
    exists b, d; split; [eapply prefix_preserves; [exact Hpref2 | exact Hev] | split; [exact Hlay|]].
    cbn [owned2 lookup_owned_view]; destruct (Nat.eqb v vT2) eqn:Eqv; [|exact I].
    apply Nat.eqb_eq in Eqv; subst v.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref2 _ _ Hev) as Hev'.
    rewrite Hev' in HE2_T2; injection HE2_T2 as <-; rewrite Hlay in HlT2; injection HlT2 as <-; exact Hvk2. }
  assert (HviewsB : views_bound_in (region_load_views (tsl_body B) ++ region_store_views (tsl_body B)) ownedB EB).
  { intros v Hv; rewrite forallb_forall in HmemB; specialize (HmemB v Hv).
    unfold view_is_memrefb in HmemB; destruct (find_position v (map fst paramsB)) as [p|] eqn:Efp; [|discriminate].
    destruct (nth_error paramsB p) as [[id ty]|] eqn:Ep; [|discriminate].
    apply find_position_sound in Efp; assert (Eid : id = v) by (rewrite nth_error_map, Ep in Efp; injection Efp; congruence); subst id.
    destruct (attach_lookup _ _ _ _ _ HidsB HattB Efp) as [b [Hb Hev]].
    destruct (param_is_memref_view _ _ _ _ _ _ _ _ _ _ HcontB Ep Hb HmemB) as [d [Hlay _]].
    exists b, d; split; [eapply prefix_preserves; [exact HprefB | exact Hev] | split; [exact Hlay|]].
    cbn [ownedB lookup_owned_view]; destruct (Nat.eqb v vTB1) eqn:Eqv1.
    - apply Nat.eqb_eq in Eqv1; subst v.
      pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ Hev) as Hev'.
      rewrite Hev' in HEB_T1; injection HEB_T1 as <-; rewrite Hlay in HlT1; injection HlT1 as <-; exact Hvk1.
    - destruct (Nat.eqb v vTB2) eqn:Eqv2; [|exact I].
      apply Nat.eqb_eq in Eqv2; subst v.
      pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ Hev) as Hev'.
      rewrite Hev' in HEB_T2; injection HEB_T2 as <-; rewrite Hlay in HlT2; injection HlT2 as <-; exact Hvk2. }
  apply views_bound_in_app in Hviews1 as [Hr1 Hw1].
  apply views_bound_in_app in Hviews2 as [Hr2 Hw2].
  apply views_bound_in_app in HviewsB as [HrB HwB].
  (* Separation helpers for 3-stage args1 ++ args2 ++ argsB *)
  assert (Harg_at1 : forall p b, nth_error args1 p = Some b -> nth_error (args1 ++ args2 ++ argsB) p = Some b)
    by (intros p b Hb; rewrite nth_error_app1 by (eapply nth_error_bound; exact Hb); exact Hb).
  assert (Harg_at2 : forall q b, nth_error args2 q = Some b -> nth_error (args1 ++ args2 ++ argsB) (length (map fst params1) + q)%nat = Some b).
  { intros q b Hb; rewrite nth_error_app2 by lia; rewrite Hlen1; replace (length (map fst params1) + q - length (map fst params1))%nat with q by lia.
    rewrite nth_error_app1 by (eapply nth_error_bound; exact Hb); exact Hb. }
  assert (Harg_atB : forall r b, nth_error argsB r = Some b -> nth_error (args1 ++ args2 ++ argsB) (length (map fst params1) + length (map fst params2) + r)%nat = Some b).
  { intros r b Hb; rewrite app_assoc, nth_error_app2 by (rewrite length_app; lia); rewrite length_app, Hlen1, Hlen2.
    replace (length (map fst params1) + length (map fst params2) + r - (length (map fst params1) + length (map fst params2)))%nat with r by lia; exact Hb. }
  assert (Hdisj12 : forall v1 v2 b1 d1 b2 d2,
    ((In v1 (region_store_views (tsl_body A1)) /\ In v2 (region_load_views (tsl_body A2))) \/
     (In v1 (region_load_views (tsl_body A1)) /\ In v2 (region_store_views (tsl_body A2))) \/
     (In v1 (region_store_views (tsl_body A1)) /\ In v2 (region_store_views (tsl_body A2)))) ->
    E1 v1 = Some b1 -> runtime_view_layout b1 = Some d1 ->
    E2 v2 = Some b2 -> runtime_view_layout b2 = Some d2 ->
    view_allocation d1 <> view_allocation d2).
  { intros v1 v2 b1 d1 b2 d2 Hcond Eb1 El1 Eb2 El2.
    assert (Hp : pair_disjoint_atb (map fst params1) (map fst params2) 0 (length (map fst params1)) separations None v1 v2 = true).
    { destruct Hcond as [[Hw Hr] | [[Hr Hw] | [Hw Hw']]];
        [rewrite forallb_forall in Hsep12wr; specialize (Hsep12wr v1 Hw); rewrite forallb_forall in Hsep12wr; apply Hsep12wr, in_or_app; left; exact Hr
        |rewrite forallb_forall in Hsep12rw; specialize (Hsep12rw v1 Hr); rewrite forallb_forall in Hsep12rw; apply Hsep12rw; exact Hw
        |rewrite forallb_forall in Hsep12wr; specialize (Hsep12wr v1 Hw); rewrite forallb_forall in Hsep12wr; apply Hsep12wr, in_or_app; right; exact Hw']. }
    unfold pair_disjoint_atb in Hp; destruct (find_position v1 (map fst params1)) as [q1|] eqn:Eq1; [|discriminate].
    destruct (find_position v2 (map fst params2)) as [q2|] eqn:Eq2; [|discriminate].
    apply find_position_sound in Eq1, Eq2.
    destruct (attach_lookup _ _ _ _ _ Hids1 Hatt1 Eq1) as [b10 [Hb10 He10]].
    destruct (attach_lookup _ _ _ _ _ Hids2 Hatt2 Eq2) as [b20 [Hb20 He20]].
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref1 _ _ He10) as He10'; rewrite He10' in Eb1; injection Eb1 as <-.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref2 _ _ He20) as He20'; rewrite He20' in Eb2; injection Eb2 as <-.
    destruct (separatedb_sound _ _ _ _ Hsep Hp) as [lv [rv [Hlv [Hrv Hne]]]].
    cbn [Nat.add] in Hlv; rewrite (argument_view_layout _ _ _ (Harg_at1 _ _ Hb10)), El1 in Hlv; injection Hlv as <-.
    rewrite (argument_view_layout _ _ _ (Harg_at2 _ _ Hb20)), El2 in Hrv; injection Hrv as <-; exact Hne. }
  assert (Hdisj1B : forall v1 vB b1 d1 bB dB,
    ((In v1 (region_store_views (tsl_body A1)) /\ In vB (region_load_views (tsl_body B))) \/
     (In v1 (region_load_views (tsl_body A1)) /\ In vB (region_store_views (tsl_body B))) \/
     (In v1 (region_store_views (tsl_body A1)) /\ In vB (region_store_views (tsl_body B)))) ->
    E1 v1 = Some b1 -> runtime_view_layout b1 = Some d1 ->
    EB vB = Some bB -> runtime_view_layout bB = Some dB ->
    view_allocation d1 <> view_allocation dB \/
    (exists kA kB, lookup_owned_view owned1 v1 = Some kA /\ lookup_owned_view ownedB vB = Some kB /\
       storage_bytes (view_element d1) = storage_bytes (view_element dB) /\
       view_offset d1 = view_offset dB /\ tile_view_stride kA = tile_view_stride kB /\ 0 < tile_view_stride kA)).
  { intros v1 vB b1 d1 bB dB Hcond Eb1 El1 EbB ElB.
    assert (Hp : pair_disjoint_atb (map fst params1) (map fst paramsB) 0 (length (map fst params1) + length (map fst params2)) separations (Some (p1, pB1)) v1 vB = true).
    { destruct Hcond as [[Hw Hr] | [[Hr Hw] | [Hw Hw']]];
        [rewrite forallb_forall in Hsep1Bwr; specialize (Hsep1Bwr v1 Hw); rewrite forallb_forall in Hsep1Bwr; apply Hsep1Bwr, in_or_app; left; exact Hr
        |rewrite forallb_forall in Hsep1Brw; specialize (Hsep1Brw v1 Hr); rewrite forallb_forall in Hsep1Brw; apply Hsep1Brw; exact Hw
        |rewrite forallb_forall in Hsep1Bwr; specialize (Hsep1Bwr v1 Hw); rewrite forallb_forall in Hsep1Bwr; apply Hsep1Bwr, in_or_app; right; exact Hw']. }
    unfold pair_disjoint_atb in Hp; destruct (find_position v1 (map fst params1)) as [q1|] eqn:Eq1; [|discriminate].
    destruct (find_position vB (map fst paramsB)) as [qB|] eqn:EqB; [|discriminate].
    apply find_position_sound in Eq1, EqB.
    destruct (attach_lookup _ _ _ _ _ Hids1 Hatt1 Eq1) as [b10 [Hb10 He10]].
    destruct (attach_lookup _ _ _ _ _ HidsB HattB EqB) as [bB0 [HbB0 HeB0]].
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref1 _ _ He10) as He10'; rewrite He10' in Eb1; injection Eb1 as <-.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ HeB0) as HeB0'; rewrite HeB0' in EbB; injection EbB as <-.
    apply Bool.orb_true_iff in Hp as [Hsh|Hs].
    - apply Bool.andb_true_iff in Hsh as [E1' EB']; apply Nat.eqb_eq in E1', EB'; subst q1 qB.
      rewrite Eq1 in EvT1; injection EvT1 as <-; rewrite EqB in EvTB1; injection EvTB1 as <-.
      rewrite He10' in HE1_T1; injection HE1_T1 as <-; rewrite HeB0' in HEB_T1; injection HEB_T1 as <-.
      rewrite El1 in HlT1; injection HlT1 as <-; rewrite ElB in El1; injection El1 as <-.
      right; exists k1, k1; cbn [owned1 ownedB lookup_owned_view]; rewrite !Nat.eqb_refl.
      repeat split; try reflexivity; destruct k1; cbn in Hvk1 |- *; destruct Hvk1; assumption.
    - left; destruct (separatedb_sound _ _ _ _ Hsep Hs) as [lv [rv [Hlv [Hrv Hne]]]].
      cbn [Nat.add] in Hlv; rewrite (argument_view_layout _ _ _ (Harg_at1 _ _ Hb10)), El1 in Hlv; injection Hlv as <-.
      rewrite (argument_view_layout _ _ _ (Harg_atB _ _ HbB0)), ElB in Hrv; injection Hrv as <-; exact Hne. }
  assert (Hdisj2B : forall v2 vB b2 d2 bB dB,
    ((In v2 (region_store_views (tsl_body A2)) /\ In vB (region_load_views (tsl_body B))) \/
     (In v2 (region_load_views (tsl_body A2)) /\ In vB (region_store_views (tsl_body B))) \/
     (In v2 (region_store_views (tsl_body A2)) /\ In vB (region_store_views (tsl_body B)))) ->
    E2 v2 = Some b2 -> runtime_view_layout b2 = Some d2 ->
    EB vB = Some bB -> runtime_view_layout bB = Some dB ->
    view_allocation d2 <> view_allocation dB \/
    (exists kA kB, lookup_owned_view owned2 v2 = Some kA /\ lookup_owned_view ownedB vB = Some kB /\
       storage_bytes (view_element d2) = storage_bytes (view_element dB) /\
       view_offset d2 = view_offset dB /\ tile_view_stride kA = tile_view_stride kB /\ 0 < tile_view_stride kA)).
  { intros v2 vB b2 d2 bB dB Hcond Eb2 El2 EbB ElB.
    assert (Hp : pair_disjoint_atb (map fst params2) (map fst paramsB) (length (map fst params1)) (length (map fst params1) + length (map fst params2)) separations (Some (p2, pB2)) v2 vB = true).
    { destruct Hcond as [[Hw Hr] | [[Hr Hw] | [Hw Hw']]];
        [rewrite forallb_forall in Hsep2Bwr; specialize (Hsep2Bwr v2 Hw); rewrite forallb_forall in Hsep2Bwr; apply Hsep2Bwr, in_or_app; left; exact Hr
        |rewrite forallb_forall in Hsep2Brw; specialize (Hsep2Brw v2 Hr); rewrite forallb_forall in Hsep2Brw; apply Hsep2Brw; exact Hw
        |rewrite forallb_forall in Hsep2Bwr; specialize (Hsep2Bwr v2 Hw); rewrite forallb_forall in Hsep2Bwr; apply Hsep2Bwr, in_or_app; right; exact Hw']. }
    unfold pair_disjoint_atb in Hp; destruct (find_position v2 (map fst params2)) as [q2|] eqn:Eq2; [|discriminate].
    destruct (find_position vB (map fst paramsB)) as [qB|] eqn:EqB; [|discriminate].
    apply find_position_sound in Eq2, EqB.
    destruct (attach_lookup _ _ _ _ _ Hids2 Hatt2 Eq2) as [b20 [Hb20 He20]].
    destruct (attach_lookup _ _ _ _ _ HidsB HattB EqB) as [bB0 [HbB0 HeB0]].
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ Hpref2 _ _ He20) as He20'; rewrite He20' in Eb2; injection Eb2 as <-.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ HprefB _ _ HeB0) as HeB0'; rewrite HeB0' in EbB; injection EbB as <-.
    apply Bool.orb_true_iff in Hp as [Hsh|Hs].
    - apply Bool.andb_true_iff in Hsh as [E2' EB']; apply Nat.eqb_eq in E2', EB'; subst q2 qB.
      rewrite Eq2 in EvT2; injection EvT2 as <-; rewrite EqB in EvTB2; injection EvTB2 as <-.
      rewrite He20' in HE2_T2; injection HE2_T2 as <-; rewrite HeB0' in HEB_T2; injection HEB_T2 as <-.
      rewrite El2 in HlT2; injection HlT2 as <-; rewrite ElB in El2; injection El2 as <-.
      right; exists k2, k2; cbn [owned2 ownedB lookup_owned_view]; rewrite Nat.eqb_refl.
      destruct (Nat.eqb vB vTB1) eqn:Ene; [apply Nat.eqb_eq in Ene; exfalso; exact (HvTB_ne (eq_sym Ene))|].
      rewrite Nat.eqb_refl; repeat split; try reflexivity; destruct k2; cbn in Hvk2 |- *; destruct Hvk2; assumption.
    - left; destruct (separatedb_sound _ _ _ _ Hsep Hs) as [lv [rv [Hlv [Hrv Hne]]]].
      rewrite (argument_view_layout _ _ _ (Harg_at2 _ _ Hb20)), El2 in Hlv; injection Hlv as <-.
      rewrite (argument_view_layout _ _ _ (Harg_atB _ _ HbB0)), ElB in Hrv; injection Hrv as <-; exact Hne. }
  (* Single-iteration 3-body composition: F1 ++ F2 ++ FB *)
  assert (Hef_none : forall id,
    ~ In id (map s1 (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) ++
             map s2 (map fst params2 ++ fusion_result_ids (tsl_prefix A2)) ++
             map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) ->
    EF id = None).
  { intros id Hnot.
    assert (Hnot_dom : ~ In id (map fst paramsF ++ fusion_result_ids (P1 ++ P2 ++ PB))).
    { intro Hin; apply in_app_or in Hin as [Hp|Hr].
      - rewrite (firstn_skipn_3 (length (map fst params1)) (length (map fst params2)) (map fst paramsF)) in Hp.
        rewrite <- Hs1P, <- Hs2P, <- HrhoP in Hp; apply in_app_or in Hp as [H1|H23];
          [apply in_map_iff in H1 as [x [<- Hx]]; apply Hnot, in_or_app; left; apply in_map, in_or_app; left; exact Hx|].
        apply in_app_or in H23 as [H2|HB];
          [apply in_map_iff in H2 as [x [<- Hx]]; apply Hnot, in_or_app; right; apply in_or_app; left; apply in_map, in_or_app; left; exact Hx
          |apply in_map_iff in HB as [x [<- Hx]]; apply Hnot, in_or_app; right; apply in_or_app; right; apply in_map, in_or_app; left; exact Hx].
      - unfold fusion_result_ids in Hr; rewrite !flat_map_app in Hr; apply in_app_or in Hr as [H1|H23].
        + change (In id (fusion_result_ids P1)) in H1; rewrite (renamed_primitives_results _ _ _ _ HrenP1) in H1;
            apply in_map_iff in H1 as [x [<- Hx]]; apply Hnot, in_or_app; left; apply in_map, in_or_app; right; exact Hx.
        + apply in_app_or in H23 as [H2|HB].
          * change (In id (fusion_result_ids P2)) in H2; rewrite (renamed_primitives_results _ _ _ _ HrenP2) in H2;
              apply in_map_iff in H2 as [x [<- Hx]]; apply Hnot, in_or_app; right; apply in_or_app; left; apply in_map, in_or_app; right; exact Hx.
          * change (In id (fusion_result_ids PB)) in HB; rewrite (renamed_primitives_results _ _ _ _ HrenPB) in HB;
              apply in_map_iff in HB as [x [<- Hx]]; apply Hnot, in_or_app; right; apply in_or_app; right; apply in_map, in_or_app; right; exact Hx. }
    rewrite (prefix_outside_results _ _ _ _ _ _ _ _ _ _ _ HprefF (fun H => Hnot_dom (in_or_app _ _ _ (or_intror H)))).
    apply argument_environment_outside; rewrite Harg_idsF; intro H; apply Hnot_dom; apply in_or_app; left; exact H. }
  assert (HbodyF : forall t a0 a1 a2 a3,
    loop_value iw (Bits Index lo_c) <= t < loop_value iw (Bits Index hi_c) ->
    flat_loop_body iw (eval_region_in_context rem1 iw cfg context) E1 (tsl_induction A1) (tsl_body A1) t [] a0 = Returned ([], a1) ->
    flat_loop_body iw (eval_region_in_context rem2 iw cfg context) E2 (tsl_induction A2) (tsl_body A2) t [] a1 = Returned ([], a2) ->
    flat_loop_body iw (eval_region_in_context remB iw cfg context) EB (tsl_induction B) (tsl_body B) t [] a2 = Returned ([], a3) ->
    exists aF,
      flat_loop_body iw (eval_region_in_context (rem1 + (rem2 + remB))%nat iw cfg context) EF (tsl_induction F) (tsl_body F) t [] a0 = Returned ([], aF) /\
      byte_memory_equiv a3 aF).
  { intros t a0 a1 a2 a3 _ Eg1 Eg2 EgB.
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ Eg1) as [loc1 [Hbf1 Hrg1]].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ Eg2) as [loc2 [Hbf2 Hrg2]].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ EgB) as [locB [HbfB HrgB]].
    assert (Hef_ivF : EF (tsl_induction F) = None).
    { apply Hef_none; intro Hin; rewrite HivF in Hin; apply Bool.negb_true_iff in HivFresh; rewrite (memb_complete _ _ Hin) in HivFresh; discriminate. }
    set (locF := fun other => if Nat.eqb other (tsl_induction F) then Some (ScalarBinding (make_bits iw Index t)) else EF other).
    assert (HbfF : bind_fresh EF (tsl_induction F) (ScalarBinding (make_bits iw Index t)) = Returned locF)
      by (unfold bind_fresh; rewrite Hef_ivF; reflexivity).
    assert (Hagree1 : scoped_renamed_environment (fun id => In id (tsl_induction A1 :: (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) ++ region_defined_ids (tsl_body A1))) s1 loc1 locF).
    { intros id Hin; destruct (Nat.eq_dec id (tsl_induction A1)) as [->|Hne].
      - destruct (bind_fresh_shape _ _ _ _ Hbf1) as [_ [Ha _]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [Hf _]]; rewrite Ha, <- HivF, Hf; reflexivity.
      - destruct (bind_fresh_shape _ _ _ _ Hbf1) as [_ [_ Oa]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [_ Of]].
        rewrite Oa by exact Hne; assert (HneF : s1 id <> tsl_induction F) by (rewrite HivF; intro E; apply Hne; apply Hinj1; [exact Hin | left; reflexivity | exact E]); rewrite Of by exact HneF.
        destruct Hin as [Eiv|Hrest]; [exfalso; exact (Hne (eq_sym Eiv))|]; apply in_app_or in Hrest as [Htop|Hdef]; [exact (proj2 (Htop1 id Htop))|].
        assert (Hntop : ~ In id (map fst params1 ++ fusion_result_ids (tsl_prefix A1)))
          by (intro Hin'; rewrite forallb_forall in Hfr1; specialize (Hfr1 id (or_intror Hdef)); apply Bool.negb_true_iff in Hfr1; rewrite (memb_complete _ _ Hin') in Hfr1; discriminate).
        assert (Hn1 : E1 id = None) by (rewrite (prefix_outside_results _ _ _ _ _ _ _ _ _ _ _ Hpref1 (fun H => Hntop (in_or_app _ _ _ (or_intror H)))); apply argument_environment_outside; rewrite Harg_ids1; intro H; apply Hntop; apply in_or_app; left; exact H).
        rewrite Hn1; symmetry; apply Hef_none; intro Hbad.
        rewrite forallb_forall in Hdisj1; specialize (Hdisj1 id Hdef); apply Bool.negb_true_iff in Hdisj1.
        assert (Hmb : memb (s1 id) (s1 (tsl_induction A1) :: (map s1 (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) ++ map s2 (map fst params2 ++ fusion_result_ids (tsl_prefix A2)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) ++ map s2 (region_defined_ids (tsl_body A2)) ++ map rho (region_defined_ids (tsl_body B))) = true)
          by (apply memb_complete; right; apply in_or_app; left; exact Hbad).
        rewrite Hmb in Hdisj1; discriminate. }
    pose proof (scoped_structured_region_execution rem1 _ s1 iw cfg context YieldExit [] (tsl_body A1) F1 loc1 locF a0 [] a1 Hctx Hinj1 Hagree1 Hscoped1 Hrg1) as HrunF1.
    destruct (eval_append_yield_region F1 F2B rem1 (rem2 + remB)%nat iw cfg context YieldExit [] locF a0 a1 Hctx HyF1 HrunF1)
      as [locF1 [_ [Hframe1 Hcomb1]]].
    assert (Hagree2 : scoped_renamed_environment (fun id => In id (tsl_induction A2 :: (map fst params2 ++ fusion_result_ids (tsl_prefix A2)) ++ region_defined_ids (tsl_body A2))) s2 loc2 locF1).
    { intros id Hin.
      assert (HnotF1 : ~ In (s2 id) (region_top_result_ids F1)).
      { intro Hfa; destruct (scoped_structured_region_top_results _ _ _ _ Hscoped1 _ Hfa) as [y [Hy Ey]]; apply region_top_in_defined in Hy.
        rewrite forallb_forall in Hdisj1; specialize (Hdisj1 y Hy); apply Bool.negb_true_iff in Hdisj1.
        assert (Hmb : memb (s1 y) (s1 (tsl_induction A1) :: (map s1 (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) ++ map s2 (map fst params2 ++ fusion_result_ids (tsl_prefix A2)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) ++ map s2 (region_defined_ids (tsl_body A2)) ++ map rho (region_defined_ids (tsl_body B))) = true).
        { apply memb_complete; rewrite <- Ey; destruct Hin as [<-|Hrest]; [left; symmetry; exact HivLink2|].
          right; apply in_app_or in Hrest as [Htop|Hdef];
            [apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; apply in_map; exact Htop
            |apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hdef]. }
        rewrite Hmb in Hdisj1; discriminate. }
      rewrite (Hframe1 (s2 id) HnotF1).
      destruct (Nat.eq_dec id (tsl_induction A2)) as [->|Hne].
      - destruct (bind_fresh_shape _ _ _ _ Hbf2) as [_ [Ha _]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [Hf _]]; rewrite Ha, HivLink2, <- HivF, Hf; reflexivity.
      - destruct (bind_fresh_shape _ _ _ _ Hbf2) as [_ [_ Oa]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [_ Of]].
        rewrite Oa by exact Hne; assert (HneF : s2 id <> tsl_induction F) by (rewrite HivF, <- HivLink2; intro E; apply Hne; apply Hinj2; [exact Hin | left; reflexivity | exact E]); rewrite Of by exact HneF.
        destruct Hin as [Eiv|Hrest]; [exfalso; exact (Hne (eq_sym Eiv))|]; apply in_app_or in Hrest as [Htop|Hdef]; [exact (proj2 (Htop2 id Htop))|].
        assert (Hntop : ~ In id (map fst params2 ++ fusion_result_ids (tsl_prefix A2)))
          by (intro Hin'; rewrite forallb_forall in Hfr2; specialize (Hfr2 id (or_intror Hdef)); apply Bool.negb_true_iff in Hfr2; rewrite (memb_complete _ _ Hin') in Hfr2; discriminate).
        assert (Hn2 : E2 id = None) by (rewrite (prefix_outside_results _ _ _ _ _ _ _ _ _ _ _ Hpref2 (fun H => Hntop (in_or_app _ _ _ (or_intror H)))); apply argument_environment_outside; rewrite Harg_ids2; intro H; apply Hntop; apply in_or_app; left; exact H).
        rewrite Hn2; symmetry; apply Hef_none; intro Hbad.
        rewrite forallb_forall in Hdisj2; specialize (Hdisj2 id Hdef); apply Bool.negb_true_iff in Hdisj2.
        assert (Hmb : memb (s2 id) (s1 (tsl_induction A1) :: (map s1 (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) ++ map s2 (map fst params2 ++ fusion_result_ids (tsl_prefix A2)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) ++ map s1 (region_defined_ids (tsl_body A1)) ++ map rho (region_defined_ids (tsl_body B))) = true)
          by (apply memb_complete; right; apply in_or_app; left; exact Hbad).
        rewrite Hmb in Hdisj2; discriminate. }
    pose proof (scoped_structured_region_execution rem2 _ s2 iw cfg context YieldExit [] (tsl_body A2) F2 loc2 locF1 a1 [] a2 Hctx Hinj2 Hagree2 Hscoped2 Hrg2) as HrunF2.
    destruct (eval_append_yield_region F2 FB rem2 remB iw cfg context YieldExit [] locF1 a1 a2 Hctx HyF2 HrunF2)
      as [locF2 [_ [Hframe2 Hcomb2]]].
    assert (HagreeB : scoped_renamed_environment (fun id => In id (tsl_induction B :: (map fst paramsB ++ fusion_result_ids (tsl_prefix B)) ++ region_defined_ids (tsl_body B))) rho locB locF2).
    { intros id Hin.
      assert (HnotF2 : ~ In (rho id) (region_top_result_ids F2)).
      { intro Hfa; destruct (scoped_structured_region_top_results _ _ _ _ Hscoped2 _ Hfa) as [y [Hy Ey]]; apply region_top_in_defined in Hy.
        rewrite forallb_forall in Hdisj2; specialize (Hdisj2 y Hy); apply Bool.negb_true_iff in Hdisj2.
        assert (Hmb : memb (s2 y) (s1 (tsl_induction A1) :: (map s1 (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) ++ map s2 (map fst params2 ++ fusion_result_ids (tsl_prefix A2)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) ++ map s1 (region_defined_ids (tsl_body A1)) ++ map rho (region_defined_ids (tsl_body B))) = true).
        { apply memb_complete; rewrite <- Ey; destruct Hin as [<-|Hrest]; [left; symmetry; exact HivLinkB|].
          right; apply in_app_or in Hrest as [Htop|Hdef];
            [apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; apply in_map; exact Htop
            |apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hdef]. }
        rewrite Hmb in Hdisj2; discriminate. }
      assert (HnotF1 : ~ In (rho id) (region_top_result_ids F1)).
      { intro Hfa; destruct (scoped_structured_region_top_results _ _ _ _ Hscoped1 _ Hfa) as [y [Hy Ey]]; apply region_top_in_defined in Hy.
        rewrite forallb_forall in Hdisj1; specialize (Hdisj1 y Hy); apply Bool.negb_true_iff in Hdisj1.
        assert (Hmb : memb (s1 y) (s1 (tsl_induction A1) :: (map s1 (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) ++ map s2 (map fst params2 ++ fusion_result_ids (tsl_prefix A2)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) ++ map s2 (region_defined_ids (tsl_body A2)) ++ map rho (region_defined_ids (tsl_body B))) = true).
        { apply memb_complete; rewrite <- Ey; destruct Hin as [<-|Hrest]; [left; symmetry; exact HivLinkB|].
          right; apply in_app_or in Hrest as [Htop|Hdef];
            [apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; apply in_map; exact Htop
            |apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hdef]. }
        rewrite Hmb in Hdisj1; discriminate. }
      rewrite (Hframe2 (rho id) HnotF2), (Hframe1 (rho id) HnotF1).
      destruct (Nat.eq_dec id (tsl_induction B)) as [->|Hne].
      - destruct (bind_fresh_shape _ _ _ _ HbfB) as [_ [Ha _]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [Hf _]]; rewrite Ha, HivLinkB, <- HivF, Hf; reflexivity.
      - destruct (bind_fresh_shape _ _ _ _ HbfB) as [_ [_ Oa]]; destruct (bind_fresh_shape _ _ _ _ HbfF) as [_ [_ Of]].
        rewrite Oa by exact Hne; assert (HneF : rho id <> tsl_induction F) by (rewrite HivF, <- HivLinkB; intro E; apply Hne; apply HinjB; [exact Hin | left; reflexivity | exact E]); rewrite Of by exact HneF.
        destruct Hin as [Eiv|Hrest]; [exfalso; exact (Hne (eq_sym Eiv))|]; apply in_app_or in Hrest as [Htop|Hdef]; [exact (proj2 (HtopB id Htop))|].
        assert (Hntop : ~ In id (map fst paramsB ++ fusion_result_ids (tsl_prefix B)))
          by (intro Hin'; rewrite forallb_forall in HfrB; specialize (HfrB id (or_intror Hdef)); apply Bool.negb_true_iff in HfrB; rewrite (memb_complete _ _ Hin') in HfrB; discriminate).
        assert (HnB : EB id = None) by (rewrite (prefix_outside_results _ _ _ _ _ _ _ _ _ _ _ HprefB (fun H => Hntop (in_or_app _ _ _ (or_intror H)))); apply argument_environment_outside; rewrite Harg_idsB; intro H; apply Hntop; apply in_or_app; left; exact H).
        rewrite HnB; symmetry; apply Hef_none; intro Hbad.
        rewrite forallb_forall in HdisjB; specialize (HdisjB id Hdef); apply Bool.negb_true_iff in HdisjB.
        assert (Hmb : memb (rho id) (s1 (tsl_induction A1) :: (map s1 (map fst params1 ++ fusion_result_ids (tsl_prefix A1)) ++ map s2 (map fst params2 ++ fusion_result_ids (tsl_prefix A2)) ++ map rho (map fst paramsB ++ fusion_result_ids (tsl_prefix B))) ++ map s1 (region_defined_ids (tsl_body A1)) ++ map s2 (region_defined_ids (tsl_body A2))) = true)
          by (apply memb_complete; right; apply in_or_app; left; exact Hbad).
        rewrite Hmb in HdisjB; discriminate. }
    pose proof (scoped_structured_region_execution remB _ rho iw cfg context YieldExit [] (tsl_body B) FB locB locF2 a2 [] a3 Hctx HinjB HagreeB HscopedB HrgB) as HrunFB.
    pose proof (Hcomb2 [] a3 HrunFB) as HrunF2B; rewrite Eapp2 in HrunF2B.
    pose proof (Hcomb1 [] a3 HrunF2B) as HrunFull; rewrite Eapp1 in HrunFull.
    exists a3; split; [|apply byte_memory_equiv_refl].
    unfold flat_loop_body; cbn [bind_runtime_values]; rewrite HbfF; cbn [bind_execution]; exact HrunFull. }
  (* Lift to ForInstruction evaluations *)
  assert (Hfor1 : eval_instruction_in_context iw cfg context rem1 (eval_region_in_context rem1 iw cfg context)
    (ForInstruction (tsl_lower A1) (tsl_upper A1) (tsl_step A1) (tsl_induction A1) [] [] [] [] (tsl_body A1)) E1 M0 = Returned (E1, final1)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite Hlo_val, Hhi_val, Hst_val;
      cbn [lookup_bindings length Nat.eqb andb bind_execution]; unfold bind_instruction_results.
    match goal with |- context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
      change g with (flat_loop_body iw (eval_region_in_context rem1 iw cfg context) E1 (tsl_induction A1) (tsl_body A1)) end.
    rewrite Hloop1; reflexivity. }
  assert (Hfor2 : eval_instruction_in_context iw cfg context rem2 (eval_region_in_context rem2 iw cfg context)
    (ForInstruction (tsl_lower A2) (tsl_upper A2) (tsl_step A2) (tsl_induction A2) [] [] [] [] (tsl_body A2)) E2 M20 = Returned (E2, final2)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite Hlo2_val, Hhi2_val, Hst2_val;
      cbn [lookup_bindings length Nat.eqb andb bind_execution]; unfold bind_instruction_results.
    match goal with |- context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
      change g with (flat_loop_body iw (eval_region_in_context rem2 iw cfg context) E2 (tsl_induction A2) (tsl_body A2)) end.
    rewrite Hloop2; reflexivity. }
  assert (HforB : eval_instruction_in_context iw cfg context remB (eval_region_in_context remB iw cfg context)
    (ForInstruction (tsl_lower B) (tsl_upper B) (tsl_step B) (tsl_induction B) [] [] [] [] (tsl_body B)) EB MB0 = Returned (EB, finalB)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite HloB_val, HhiB_val, HstB_val;
      cbn [lookup_bindings length Nat.eqb andb bind_execution]; unfold bind_instruction_results.
    match goal with |- context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
      change g with (flat_loop_body iw (eval_region_in_context remB iw cfg context) EB (tsl_induction B) (tsl_body B)) end.
    rewrite HloopB; reflexivity. }
  assert (HforF : eval_instruction_in_context iw cfg context remF (eval_region_in_context remF iw cfg context)
    (ForInstruction (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) [] [] [] [] (tsl_body F)) EF M0 = Returned (EF, finalF)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite HloF_val, HhiF_val, HstF_val;
      cbn [lookup_bindings length Nat.eqb andb bind_execution]; unfold bind_instruction_results.
    match goal with |- context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
      change g with (flat_loop_body iw (eval_region_in_context remF iw cfg context) EF (tsl_induction F) (tsl_body F)) end.
    rewrite HloopF; reflexivity. }
  assert (Hlv_eq : forall z, 0 <= z < scalar_half iw Index -> loop_value iw (Bits Index z) = z)
    by (intros z Hz; unfold loop_value; apply signed_nonnegative_index; exact Hz).
  assert (Hlo_eq : loop_value iw (Bits Index lo_c) = lo_c) by (apply Hlv_eq; lia).
  assert (Hhi_eq : loop_value iw (Bits Index hi_c) = hi_c) by (apply Hlv_eq; lia).
  assert (Hst_eq : loop_value iw (Bits Index st_c) = st_c) by (apply Hlv_eq; lia).
  destruct (tile_stage_sibling_loop_fusion_sound iw cfg context hi_c
              (tsl_lower A1) (tsl_upper A1) (tsl_step A1) (tsl_induction A1) (tsl_body A1)
              (tsl_lower A2) (tsl_upper A2) (tsl_step A2) (tsl_induction A2) (tsl_body A2)
              (tsl_lower B) (tsl_upper B) (tsl_step B) (tsl_induction B) (tsl_body B)
              (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) (tsl_body F)
              E1 E2 EB EF rem1 rem2 remB (rem1 + (rem2 + remB))%nat
              M0 final1 M20 final2 MB0 finalB
              (Bits Index lo_c) (Bits Index hi_c) (Bits Index st_c)
              owned1 owned2 ownedB
              (prefix_tile_env iw (tsl_prefix A1)) (prefix_tile_env iw (tsl_prefix A2)) (prefix_tile_env iw (tsl_prefix B))
              Hctx Hlo_val Hhi_val Hst_val Hlo2_val Hhi2_val Hst2_val HloB_val HhiB_val HstB_val HloF_val HhiF_val HstF_val
              ltac:(lia) ltac:(lia) ltac:(lia)) as [fuelF_loop [mF [HforF' Heq_mF]]].
  - rewrite Hst_eq; rewrite EvT1 in Hfp1; rewrite EvT2 in Hfp2; rewrite EvTB1, EvTB2 in HfpB.
    repeat split; try assumption.
    + intros t Ht; eapply prefix_tile_env_models; exact Hpref1.
    + intros t Ht; eapply prefix_tile_env_models; exact Hpref2.
    + intros t Ht; eapply prefix_tile_env_models; exact HprefB.
  - exact HbodyF.
  - exact Heq12.
  - exact Heq2B.
  - exact Hfor1.
  - exact Hfor2.
  - exact HforB.
  - set (mxf := Nat.max fuelF_loop remF).
    pose proof (instruction_complete_more_fuel iw cfg context fuelF_loop mxf
      (eval_region_in_context fuelF_loop iw cfg context) (eval_region_in_context mxf iw cfg context)
      (ForInstruction (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) [] [] [] [] (tsl_body F))
      EF M0 EF mF (Nat.le_max_l _ _)
      (fun e ts b en m vs n H => region_complete_more_fuel fuelF_loop mxf iw cfg context e ts b en m vs n (Nat.le_max_l _ _) H)
      HforF') as HforF1.
    pose proof (instruction_complete_more_fuel iw cfg context remF mxf
      (eval_region_in_context remF iw cfg context) (eval_region_in_context mxf iw cfg context)
      (ForInstruction (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) [] [] [] [] (tsl_body F))
      EF M0 EF finalF (Nat.le_max_r _ _)
      (fun e ts b en m vs n H => region_complete_more_fuel remF mxf iw cfg context e ts b en m vs n (Nat.le_max_r _ _) H)
      HforF) as HforF2.
    rewrite HforF1 in HforF2; injection HforF2 as ->.
    split; [exact Heq_mF|].
    exists dT1, dT2; repeat split; [exact HargT1 | exact HargT2 | intros id _ _; exact (Heq_mF id)].
Qed.

(** ** 10. Full-Function Kernel-Level Checked Scratchpad Demotion (Zero [Hsim]) *)

(** Build initial [aff_env] from nonnegative [Index] constants in a prefix. *)
Fixpoint prefix_aff_env (iw : index_width) (prefix : list structured_instruction) : aff_env :=
  match prefix with
  | [] => []
  | ScalarInstruction id op [] :: rest =>
      match scalar_instruction op, scalar_result op with
      | Constant c, Index =>
          if (0 <=? c) && (c <? scalar_half iw Index)
          then (id, aff_const_expr c) :: prefix_aff_env iw rest
          else prefix_aff_env iw rest
      | _, _ => prefix_aff_env iw rest
      end
  | _ :: rest => prefix_aff_env iw rest
  end.

Lemma prefix_aff_env_lt : forall iw prefix, aff_env_lt 0 (prefix_aff_env iw prefix).
Proof.
  intros iw prefix; induction prefix as [|instr rest IH]; cbn [prefix_aff_env].
  - intros id e H; discriminate.
  - destruct instr; try exact IH.
    destruct operands; [|exact IH].
    destruct (scalar_instruction operation) as [c| | | | |]; try exact IH.
    destruct (scalar_result operation); try exact IH.
    destruct ((0 <=? c) && (c <? scalar_half iw Index)); [|exact IH].
    apply aff_env_lt_cons; [intros k c0 [] | exact IH].
Qed.

Lemma prefix_aff_env_models : forall iw cfg context fuel prefix env0 memory rem local final t ivar,
  eval_instruction_prefix fuel iw cfg context prefix env0 memory = Returned (rem, (local, final)) ->
  aff_env_models iw t ivar (prefix_aff_env iw prefix) local.
Proof.
  intros iw cfg context fuel prefix; revert fuel; induction prefix as [|instr rest IH];
    intros fuel env0 memory rem local final t ivar Hrun; cbn [prefix_aff_env].
  - intros id e H; discriminate.
  - cbn [eval_instruction_prefix] in Hrun.
    destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ectx; cbn [bind_execution] in Hrun; try discriminate.
    destruct fuel as [|fuel']; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) instr env0 memory)
      as [[mid sm]|r| |r|r] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
    pose proof (IH fuel' mid sm rem local final t ivar Hrun) as Hrest.
    destruct instr; try exact Hrest.
    destruct operands; [|exact Hrest].
    destruct (scalar_instruction operation) as [c| | | | |] eqn:Eop; try exact Hrest.
    destruct (scalar_result operation) eqn:Eres; try exact Hrest.
    destruct ((0 <=? c) && (c <? scalar_half iw Index)) eqn:Ec; [|exact Hrest].
    apply Bool.andb_true_iff in Ec as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    unfold eval_instruction_in_context in Estep; rewrite Ectx in Estep; cbn [bind_execution lookup_scalars] in Estep.
    unfold eval_scalar, eval_scalar_payload in Estep; rewrite Eop, Eres in Estep.
    destruct (validate_scalar_operation iw operation); [|discriminate].
    destruct (scalar_arguments_check iw (scalar_operands operation) []); [|discriminate].
    cbn [bind_execution pack_scalar] in Estep.
    destruct (bind_fresh env0 result (ScalarBinding (make_bits iw Index c))) as [nxt|r| |r|r] eqn:Ebf;
      cbn [bind_execution] in Estep; try discriminate.
    injection Estep as <- _.
    pose proof (index_half_modulus iw).
    assert (Hwf : value_well_formed iw (Bits Index c)) by (unfold value_well_formed; lia).
    assert (Hmk : make_bits iw Index c = Bits Index c) by (unfold make_bits; rewrite normalize_bits_small by exact Hwf; reflexivity).
    rewrite Hmk in Ebf.
    eapply aff_env_models_cons; [| |exact Hrest].
    + rewrite aff_eval_const; eapply instruction_prefix_preserves_existing; [exact Hrun | eapply bind_fresh_lookup; exact Ebf].
    + rewrite aff_eval_const; exact Hwf.
Qed.

Lemma eval_prefix_const_scalar : forall iw cfg context fuel prefix env0 memory rem local final r op,
  eval_instruction_prefix fuel iw cfg context prefix env0 memory = Returned (rem, (local, final)) ->
  In (ScalarInstruction r op []) prefix ->
  exists v, eval_scalar iw op [] = Returned v /\ local r = Some (ScalarBinding v).
Proof.
  intros iw cfg context fuel prefix; revert fuel; induction prefix as [|instr rest IH];
    intros fuel env0 memory rem local final r op Hrun Hin; [contradiction|].
  cbn [eval_instruction_prefix] in Hrun.
  destruct (check_execution_context iw context) as [[]|er| |er|er] eqn:Ectx; cbn [bind_execution] in Hrun; try discriminate.
  destruct fuel as [|fuel']; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) instr env0 memory)
    as [[mid sm]|er| |er|er] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
  destruct Hin as [-> | Hrest].
  - unfold eval_instruction_in_context in Estep; rewrite Ectx in Estep; cbn [bind_execution lookup_scalars] in Estep.
    destruct (eval_scalar iw op []) as [v|er| |er|er] eqn:Ev; cbn [bind_execution] in Estep; try discriminate.
    destruct (bind_fresh env0 r (ScalarBinding v)) as [nxt|er| |er|er] eqn:Ebf; cbn [bind_execution] in Estep; try discriminate.
    injection Estep as <- _.
    exists v; split; [reflexivity | eapply instruction_prefix_preserves_existing; [exact Hrun | eapply bind_fresh_lookup; exact Ebf]].
  - eapply IH; eassumption.
Qed.

Lemma eval_prefix_const_floating : forall iw cfg context fuel prefix env0 memory rem local final r op,
  eval_instruction_prefix fuel iw cfg context prefix env0 memory = Returned (rem, (local, final)) ->
  In (FloatingInstruction r op []) prefix ->
  exists v, eval_floating_in (config_hardware cfg) iw op [] = Returned v /\ local r = Some v.
Proof.
  intros iw cfg context fuel prefix; revert fuel; induction prefix as [|instr rest IH];
    intros fuel env0 memory rem local final r op Hrun Hin; [contradiction|].
  cbn [eval_instruction_prefix] in Hrun.
  destruct (check_execution_context iw context) as [[]|er| |er|er] eqn:Ectx; cbn [bind_execution] in Hrun; try discriminate.
  destruct fuel as [|fuel']; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) instr env0 memory)
    as [[mid sm]|er| |er|er] eqn:Estep; cbn [bind_execution] in Hrun; try discriminate.
  destruct Hin as [-> | Hrest].
  - unfold eval_instruction_in_context in Estep; rewrite Ectx in Estep; cbn [bind_execution lookup_bindings] in Estep.
    destruct (eval_floating_in (config_hardware cfg) iw op []) as [v|er| |er|er] eqn:Ev; cbn [bind_execution] in Estep; try discriminate.
    destruct (bind_fresh env0 r v) as [nxt|er| |er|er] eqn:Ebf; cbn [bind_execution] in Estep; try discriminate.
    injection Estep as <- _.
    exists v; split; [reflexivity | eapply instruction_prefix_preserves_existing; [exact Hrun | eapply bind_fresh_lookup; exact Ebf]].
  - eapply IH; eassumption.
Qed.

Fixpoint find_matching_prefix_const (iH : structured_instruction) (prefS : list structured_instruction) : option nat :=
  match prefS with
  | [] => None
  | iS :: rest =>
      match iH, iS with
      | ScalarInstruction _ opH [], ScalarInstruction rS opS [] =>
          if scalar_operation_eqb opH opS then Some rS else find_matching_prefix_const iH rest
      | FloatingInstruction _ opH [], FloatingInstruction rS opS [] =>
          if floating_operation_eqb opH opS then Some rS else find_matching_prefix_const iH rest
      | _, _ => find_matching_prefix_const iH rest
      end
  end.

Fixpoint prefix_matching_constants (prefH prefS : list structured_instruction) : list (nat * nat) :=
  match prefH with
  | [] => []
  | iH :: rest =>
      match iH with
      | ScalarInstruction rH _ [] | FloatingInstruction rH _ [] =>
          match find_matching_prefix_const iH prefS with
          | Some rS => (rH, rS) :: prefix_matching_constants rest prefS
          | None => prefix_matching_constants rest prefS
          end
      | _ => prefix_matching_constants rest prefS
      end
  end.

Lemma find_matching_prefix_const_scalar : forall rH opH prefS rS,
  find_matching_prefix_const (ScalarInstruction rH opH []) prefS = Some rS ->
  In (ScalarInstruction rS opH []) prefS.
Proof.
  intros rH opH prefS; induction prefS as [|iS rest IH]; intros rS H; cbn in H; [discriminate|].
  destruct iS; try (right; apply IH; exact H).
  destruct operands; [|right; apply IH; exact H].
  destruct (scalar_operation_eqb opH operation) eqn:Eop.
  - apply scalar_operation_eqb_sound in Eop; subst operation; injection H as <-; left; reflexivity.
  - right; apply IH; exact H.
Qed.

Lemma find_matching_prefix_const_floating : forall rH opH prefS rS,
  find_matching_prefix_const (FloatingInstruction rH opH []) prefS = Some rS ->
  In (FloatingInstruction rS opH []) prefS.
Proof.
  intros rH opH prefS; induction prefS as [|iS rest IH]; intros rS H; cbn in H; [discriminate|].
  destruct iS; try (right; apply IH; exact H).
  destruct operands; [|right; apply IH; exact H].
  destruct (floating_operation_eqb opH operation) eqn:Eop.
  - apply floating_operation_eqb_sound in Eop; subst operation; injection H as <-; left; reflexivity.
  - right; apply IH; exact H.
Qed.

Lemma prefix_matching_constants_sound :
  forall iw cfg context fuelH fuelS prefH prefS envH0 envS0 mH0 mS0 remH remS locH locS mH mS,
    eval_instruction_prefix fuelH iw cfg context prefH envH0 mH0 = Returned (remH, (locH, mH)) ->
    eval_instruction_prefix fuelS iw cfg context prefS envS0 mS0 = Returned (remS, (locS, mS)) ->
    eq_env_models (prefix_matching_constants prefH prefS) locH locS.
Proof.
  intros iw cfg context fuelH fuelS prefH prefS envH0 envS0 mH0 mS0 remH remS locH locS mH mS HrunH HrunS.
  assert (Hsub : forall pH, (forall i, In i pH -> In i prefH) ->
    eq_env_models (prefix_matching_constants pH prefS) locH locS).
  { induction pH as [|iH rest IH]; intros Hinc a b Hin; cbn in Hin; [contradiction|].
    assert (Hrest : eq_env_models (prefix_matching_constants rest prefS) locH locS)
      by (apply IH; intros i Hi; apply Hinc; right; exact Hi).
    destruct iH; try (apply Hrest; exact Hin); destruct operands; try (apply Hrest; exact Hin).
    - destruct (find_matching_prefix_const (ScalarInstruction result operation []) prefS) as [rS|] eqn:Ef;
        [|apply Hrest; exact Hin].
      destruct Hin as [Heq | Hin]; [|apply Hrest; exact Hin]; injection Heq as <- <-.
      destruct (eval_prefix_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ HrunH (Hinc _ (or_introl eq_refl))) as [vH [EvH ElH]].
      destruct (eval_prefix_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ HrunS (find_matching_prefix_const_scalar _ _ _ _ Ef)) as [vS [EvS ElS]].
      rewrite EvH in EvS; injection EvS as <-; exists (ScalarBinding vH); auto.
    - destruct (find_matching_prefix_const (FloatingInstruction result operation []) prefS) as [rS|] eqn:Ef;
        [|apply Hrest; exact Hin].
      destruct Hin as [Heq | Hin]; [|apply Hrest; exact Hin]; injection Heq as <- <-.
      destruct (eval_prefix_const_floating _ _ _ _ _ _ _ _ _ _ _ _ HrunH (Hinc _ (or_introl eq_refl))) as [vH [EvH ElH]].
      destruct (eval_prefix_const_floating _ _ _ _ _ _ _ _ _ _ _ _ HrunS (find_matching_prefix_const_floating _ _ _ _ Ef)) as [vS [EvS ElS]].
      rewrite EvH in EvS; injection EvS as <-; exists vH; auto. }
  apply Hsub; intros i Hi; exact Hi.
Qed.

Fixpoint find_linked_id (p q : nat) (idsS : list nat) (linkedFS : nat -> nat -> bool) : option nat :=
  match idsS with
  | [] => None
  | idS :: rest => if linkedFS p q then Some idS else find_linked_id p (S q) rest linkedFS
  end.

Fixpoint param_matching_pairs_aux (p : nat) (idsF idsS : list nat) (linkedFS : nat -> nat -> bool)
    : list (nat * nat) :=
  match idsF with
  | [] => []
  | idF :: rest =>
      match find_linked_id p 0 idsS linkedFS with
      | Some idS => (idF, idS) :: param_matching_pairs_aux (S p) rest idsS linkedFS
      | None => param_matching_pairs_aux (S p) rest idsS linkedFS
      end
  end.

Definition param_matching_pairs (idsF idsS : list nat) (linkedFS : nat -> nat -> bool) : list (nat * nat) :=
  param_matching_pairs_aux 0 idsF idsS linkedFS.

Lemma find_linked_id_sound : forall p q idsS linkedFS idS,
  find_linked_id p q idsS linkedFS = Some idS ->
  exists dq, linkedFS p (q + dq)%nat = true /\ nth_error idsS dq = Some idS.
Proof.
  intros p q idsS; revert q; induction idsS as [|h rest IH]; intros q linkedFS idS H; cbn in H; [discriminate|].
  destruct (linkedFS p q) eqn:El.
  - injection H as <-; exists 0%nat; rewrite Nat.add_0_r; auto.
  - destruct (IH (S q) linkedFS idS H) as [dq [H1 H2]]; exists (S dq); replace (q + S dq)%nat with (S q + dq)%nat by lia; auto.
Qed.

Lemma param_matching_pairs_aux_sound : forall p idsF idsS linkedFS a b,
  In (a, b) (param_matching_pairs_aux p idsF idsS linkedFS) ->
  exists dp q, nth_error idsF dp = Some a /\ nth_error idsS q = Some b /\ linkedFS (p + dp)%nat q = true.
Proof.
  intros p idsF; revert p; induction idsF as [|idF rest IH]; intros p idsS linkedFS a b Hin; cbn in Hin; [contradiction|].
  destruct (find_linked_id p 0 idsS linkedFS) as [idS|] eqn:Ef.
  - destruct Hin as [Heq | Hin].
    + injection Heq as <- <-; destruct (find_linked_id_sound _ _ _ _ _ Ef) as [q [Hlnk Hnth]]; exists 0%nat, q; rewrite Nat.add_0_r; auto.
    + destruct (IH (S p) idsS linkedFS a b Hin) as [dp [q [H1 [H2 H3]]]]; exists (S dp), q; replace (p + S dp)%nat with (S p + dp)%nat by lia; auto.
  - destruct (IH (S p) idsS linkedFS a b Hin) as [dp [q [H1 [H2 H3]]]]; exists (S dp), q; replace (p + S dp)%nat with (S p + dp)%nat by lia; auto.
Qed.

Lemma param_matching_pairs_sound :
  forall paramsF paramsS argsF argsS argumentsF argumentsS linkedFS envF envS,
    NoDup (map fst paramsF) ->
    NoDup (map fst paramsS) ->
    attach_arguments paramsF argsF = Returned argumentsF ->
    attach_arguments paramsS argsS = Returned argumentsS ->
    (forall p q, linkedFS p q = true -> nth_error argsF p = nth_error argsS q) ->
    existing_bindings_preserved (argument_environment argumentsF) envF ->
    existing_bindings_preserved (argument_environment argumentsS) envS ->
    eq_env_models (param_matching_pairs (map fst paramsF) (map fst paramsS) linkedFS) envF envS.
Proof.
  intros paramsF paramsS argsF argsS argumentsF argumentsS linkedFS envF envS
    HdupF HdupS HattF HattS Hlnk HpF HpS a b Hin.
  destruct (param_matching_pairs_aux_sound 0 _ _ _ _ _ Hin) as [p [q [Hp [Hq Hpq]]]].
  cbn [Nat.add] in Hpq.
  destruct (attach_lookup _ _ _ _ _ HdupF HattF Hp) as [vF [HvF HeF]].
  destruct (attach_lookup _ _ _ _ _ HdupS HattS Hq) as [vS [HvS HeS]].
  rewrite (Hlnk _ _ Hpq), HvS in HvF; injection HvF as <-.
  exists vS; split; [apply HpF; exact HeF | apply HpS; exact HeS].
Qed.

Lemma eq_env_models_app : forall e1 e2 envH envS,
  eq_env_models e1 envH envS ->
  eq_env_models e2 envH envS ->
  eq_env_models (e1 ++ e2) envH envS.
Proof.
  intros e1 e2 envH envS H1 H2 a b Hin; apply in_app_or in Hin as [Ha|Hb]; [apply H1 | apply H2]; assumption.
Qed.

Definition attribution_matches_param_kindb (ty : runtime_type) (kind : tile_view_kind)
    (attr : static_attribution) : bool :=
  let layout_ok (cs : memref_constraints) :=
    storage_eqb (attribution_element attr) (constraint_element cs) &&
    match kind with
    | TvFlat st =>
        (0 <? st) && (attribution_offset attr =? 0) && list_Z_eqb (attribution_strides attr) [1]
    | TvMultiDim st =>
        (0 <? st) &&
        match constraint_offset cs, static_values (constraint_strides cs) with
        | Some offT, Some (s0 :: tail_strs) =>
            (offT =? attribution_offset attr) && (s0 =? st) &&
            list_Z_eqb (attribution_strides attr) (s0 :: tail_strs)
        | _, _ => false
        end
    end in
  match ty, attribution_format attr with
  | MemrefType cs, None => layout_ok cs
  | FloatingMemrefType fmt cs, Some fmt' => floating_format_eqb fmt fmt' && layout_ok cs
  | _, _ => false
  end.

Lemma attribution_matches_param_kindb_sound :
  forall iw cfg (params : list (nat * runtime_type)) schema values entries p id ty b kind attr res,
    input_contract_valid iw cfg (map snd params) schema values entries ->
    nth_error params p = Some (id, ty) ->
    nth_error values p = Some b ->
    param_matches_tile_kindb ty kind = true ->
    attribution_matches_param_kindb ty kind attr = true ->
    exists dT aT,
      runtime_view_layout b = Some dT /\
      argument_view values p = Some dT /\
      listed_memory entries (view_allocation dT) = Some aT /\
      view_element (attribution_descriptor attr res) = view_element dT /\
      bindings_same_view_kind b (attribution_binding attr res) /\
      0 < tile_view_stride kind /\
      match kind with
      | TvFlat _ =>
          view_offset dT = 0 /\ view_strides dT = [1] /\
          attribution_offset attr = 0 /\ attribution_strides attr = [1]
      | TvMultiDim st =>
          view_offset dT = attribution_offset attr /\
          match attribution_strides attr with
          | s0 :: tail_strs => s0 = st /\ view_strides dT = st :: tail_strs
          | [] => False
          end
      end.
Proof.
  intros iw cfg params schema values entries p id ty b kind attr res Hcont Hp Hv Hpm Hattr.
  destruct (param_matches_tile_kindb_sound _ _ _ _ _ _ _ _ _ _ _ Hcont Hp Hv Hpm) as [dT [Hlay [Harg Hvk]]].
  assert (Hsig : nth_error (map snd params) p = Some ty) by (rewrite nth_error_map, Hp; reflexivity).
  pose proof (input_contract_argument_type _ _ _ _ _ _ _ _ _ Hcont Hsig Hv) as Hty.
  assert (HaT : exists aT, listed_memory entries (view_allocation dT) = Some aT).
  { destruct Hcont as [_ [_ [_ [Hcb _]]]]; rewrite Forall_forall in Hcb; specialize (Hcb b (nth_error_In _ _ Hv)).
    destruct b; cbn in Hlay, Hcb; try discriminate; injection Hlay as <-; destruct Hcb as [_ [_ [a [Ha _]]]]; exists a; exact Ha. }
  destruct HaT as [aT HaT].
  assert (Hcore : exists cs,
    view_element dT = constraint_element cs /\
    known_dimension (view_offset dT) (constraint_offset cs) /\
    Forall2 known_dimension (view_strides dT) (constraint_strides cs) /\
    bindings_same_view_kind b (attribution_binding attr res) /\
    storage_eqb (attribution_element attr) (constraint_element cs) = true /\
    (match kind with
     | TvFlat st => (0 <? st) && (attribution_offset attr =? 0) && list_Z_eqb (attribution_strides attr) [1]
     | TvMultiDim st =>
         (0 <? st) &&
         match constraint_offset cs, static_values (constraint_strides cs) with
         | Some offT, Some (s0 :: tail_strs) =>
             (offT =? attribution_offset attr) && (s0 =? st) &&
             list_Z_eqb (attribution_strides attr) (s0 :: tail_strs)
         | _, _ => false
         end
     end) = true).
  { unfold attribution_matches_param_kindb in Hattr; cbv zeta in Hattr.
    destruct ty as [|cs| |fmt cs]; destruct (attribution_format attr) as [fmt'|] eqn:Efmt; try discriminate;
      destruct b; cbn in Hty, Hlay; try discriminate; injection Hlay as ->.
    - apply Bool.andb_true_iff in Hattr as [Hst Hlo].
      apply runtime_memref_type_keeps_descriptor in Hty.
      destruct (memref_cast_type_guarantee _ _ _ _ Hty) as [_ [_ [He [_ [Ho [_ [Hs _]]]]]]].
      exists cs; repeat split; try assumption.
      left; exists dT, (attribution_descriptor attr res); unfold attribution_binding; rewrite Efmt; auto.
    - apply Bool.andb_true_iff in Hattr as [Hf Hrest]; apply Bool.andb_true_iff in Hrest as [Hst Hlo].
      apply floating_format_eqb_spec in Hf; subst fmt'.
      apply runtime_floating_memref_binding_spec in Hty as [-> [_ Hty]].
      destruct (memref_cast_type_guarantee _ _ _ _ Hty) as [_ [_ [He [_ [Ho [_ [Hs _]]]]]]].
      exists cs; repeat split; try assumption.
      right; exists fmt, dT, (attribution_descriptor attr res); unfold attribution_binding; rewrite Efmt; auto. }
  destruct Hcore as [cs [He [Ho [Hs [Hsame [Hst Hlo]]]]]].
  assert (Helem_eq : attribution_element attr = constraint_element cs)
    by (destruct (attribution_element attr), (constraint_element cs); cbn in Hst; congruence).
  exists dT, aT; repeat split; try assumption; [cbn; congruence| |].
  - destruct kind as [st|st]; cbn in Hvk |- *; destruct Hvk; assumption.
  - destruct kind as [st|st]; cbn in Hvk, Hlo.
    + repeat rewrite Bool.andb_true_iff in Hlo; destruct Hlo as [[_ Hof] Hstr].
      apply Z.eqb_eq in Hof; apply list_Z_eqb_sound in Hstr.
      destruct Hvk as [_ [HoT HsT]]; repeat split; assumption.
    + apply Bool.andb_true_iff in Hlo as [_ Hlo].
      destruct (constraint_offset cs) as [offT|] eqn:EoT; [|discriminate].
      destruct (static_values (constraint_strides cs)) as [[|s0 tail_strs]|] eqn:Ess; try discriminate.
      repeat rewrite Bool.andb_true_iff in Hlo; destruct Hlo as [[Hof Hs0] Hstr].
      apply Z.eqb_eq in Hof, Hs0; apply list_Z_eqb_sound in Hstr.
      cbn [known_dimension] in Ho; pose proof (static_values_sound_list _ _ Hs _ Ess) as Hst_eq.
      rewrite Hstr; subst s0; split; [congruence | split; [reflexivity | exact Hst_eq]].
Qed.

Fixpoint bind_static_attributions (env : runtime_environment)
    (attrs : list (static_attribution * scratch_reservation))
    : execution_outcome runtime_environment :=
  match attrs with
  | [] => Returned env
  | (attr, res) :: rest =>
      bind_execution (bind_fresh env (attribution_identity attr) (attribution_binding attr res))
        (fun next => bind_static_attributions next rest)
  end.

Lemma bind_static_attributions_preserves_existing : forall attrs env env',
  bind_static_attributions env attrs = Returned env' ->
  existing_bindings_preserved env env'.
Proof.
  induction attrs as [|[attr res] rest IH]; intros env env' H; cbn in H.
  - injection H as <-; intros x b E; exact E.
  - destruct (bind_fresh env (attribution_identity attr) (attribution_binding attr res))
      as [mid|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    intros x b E; eapply IH; [exact H | eapply bind_fresh_preserves_existing; eassumption].
Qed.

Lemma bind_static_attributions_lookup : forall attrs env env' attr res,
  bind_static_attributions env attrs = Returned env' ->
  In (attr, res) attrs ->
  env' (attribution_identity attr) = Some (attribution_binding attr res).
Proof.
  induction attrs as [|[a r] rest IH]; intros env env' attr res H Hin; [contradiction|].
  cbn in H; destruct (bind_fresh env (attribution_identity a) (attribution_binding a r))
    as [mid|er| |er|er] eqn:Eb; cbn [bind_execution] in H; try discriminate.
  destruct Hin as [Heq | Hin].
  - injection Heq as <- <-; eapply bind_static_attributions_preserves_existing; [exact H | eapply bind_fresh_lookup; exact Eb].
  - eapply IH; eassumption.
Qed.

Lemma checked_scratch_nodup : forall cfg caller reservations,
  check_scratch_extension cfg caller reservations = true ->
  NoDup (map scratch_identity reservations).
Proof.
  intros cfg caller reservations Hext.
  destruct (check_finite_memory_sound _ _ Hext) as [Hdup _].
  unfold extended_entries in Hdup; rewrite map_app, map_map in Hdup.
  assert (Htail : forall (l1 l2 : list nat), NoDup (l1 ++ l2) -> NoDup l2).
  { induction l1 as [|x xs IH]; intros l2 H; cbn in H; [exact H | inversion H; apply IH; assumption]. }
  apply (Htail (map entry_identity caller)); exact Hdup.
Qed.

Lemma extended_entries_out_agree : forall cfg caller reservations id,
  check_scratch_extension cfg caller reservations = true ->
  ~ In id (map scratch_identity reservations) ->
  allocation_agree (listed_memory caller) (listed_memory (extended_entries caller reservations)) id.
Proof.
  intros cfg caller reservations id Hext Hnot.
  unfold allocation_agree, listed_memory.
  destruct (lookup_allocation caller id) as [a|] eqn:Ecall.
  - destruct (lookup_allocation_entry _ _ _ Ecall) as [en [Hen [Eid Ea]]].
    pose proof (checked_caller_lookup_preserved cfg caller reservations en Hext Hen) as Hpres.
    unfold listed_memory in Hpres; rewrite Eid in Hpres; rewrite Hpres, Ea; apply allocation_equiv_refl.
  - destruct (lookup_allocation (extended_entries caller reservations) id) as [a|] eqn:Ee; [|exact I].
    destruct (lookup_allocation_entry _ _ _ Ee) as [en [Hen [Eid _]]].
    unfold extended_entries in Hen; apply in_app_or in Hen as [Hinc | Hins].
    + destruct (check_finite_memory_sound _ _ Hext) as [Hdup _].
      unfold extended_entries in Hdup; rewrite map_app in Hdup.
      assert (Hdup_c : NoDup (map entry_identity caller)).
      { clear - Hdup; induction (map entry_identity caller) as [|x xs IH]; cbn in *; [constructor|].
        inversion Hdup as [|? ? Hn Ht]; subst; constructor; [intro H; apply Hn, in_or_app; left; exact H | apply IH; exact Ht]. }
      pose proof (lookup_allocation_member _ _ Hdup_c Hinc) as Hm; rewrite Eid in Hm; rewrite Hm in Ecall; discriminate.
    + apply in_map_iff in Hins as [res [<- Hres]]; cbn [entry_identity scratch_entry] in Eid; exfalso; apply Hnot; rewrite <- Eid; apply in_map; exact Hres.
Qed.

Lemma find_demoted_spec_none_not_in : forall specs v,
  find_demoted_spec specs v = None ->
  memb v (flat_map svs_views_H specs) = false.
Proof.
  intros specs v H; destruct (memb v (flat_map svs_views_H specs)) eqn:Em; [|reflexivity].
  apply memb_sound in Em; apply in_flat_map in Em as [sp [Hsp Hv]].
  exfalso; assert (Haux : forall n sps, In sp sps -> In v (svs_views_H sp) -> find_demoted_spec_aux n sps v <> None).
  { intros n sps; revert n; induction sps as [|h t IH]; intros n Hin Hvh; [contradiction|].
    cbn; destruct (memb v (svs_views_H h)) eqn:E; [discriminate|].
    destruct Hin as [<- | Ht]; [rewrite (memb_complete _ _ Hvh) in E; discriminate | eapply IH; eassumption]. }
  exact (Haux 0%nat specs Hsp Hv H).
Qed.

(** Build a [scratchpad_view_spec] from a demoted specification [(poss, kT, attr)]
    against [paramsF] and [linkedFF]. *)
Fixpoint collect_linked_views (paramsF : list (nat * runtime_type))
    (linkedFF : nat -> nat -> bool) (p0 : nat) (ps : list nat) : option (list nat) :=
  match ps with
  | [] => Some []
  | p :: rest =>
      if Nat.eqb p p0 || linkedFF p0 p then
        match nth_error paramsF p, collect_linked_views paramsF linkedFF p0 rest with
        | Some (v, _), Some vs => Some (v :: vs)
        | _, _ => None
        end
      else None
  end.

Lemma collect_linked_views_sound : forall paramsF linkedFF p0 ps vs,
  collect_linked_views paramsF linkedFF p0 ps = Some vs ->
  Forall (fun v => exists p ty, nth_error paramsF p = Some (v, ty) /\ (p = p0 \/ linkedFF p0 p = true)) vs.
Proof.
  intros paramsF linkedFF p0 ps; induction ps as [|p rest IH]; intros vs H; cbn in H.
  - injection H as <-; constructor.
  - destruct (Nat.eqb p p0 || linkedFF p0 p) eqn:El; [|discriminate].
    destruct (nth_error paramsF p) as [[v ty]|] eqn:Ep; [|discriminate].
    destruct (collect_linked_views paramsF linkedFF p0 rest) as [tl|] eqn:Etl; [|discriminate].
    injection H as <-; constructor; [|apply IH; reflexivity].
    apply Bool.orb_true_iff in El as [Eq | Hlnk]; [apply Nat.eqb_eq in Eq; exists p, ty; auto | exists p, ty; auto].
Qed.

Definition build_demoted_spec (paramsF : list (nat * runtime_type)) (linkedFF : nat -> nat -> bool)
    (item : list nat * tile_view_kind * static_attribution) : option scratchpad_view_spec :=
  let '(poss, kT, attr) := item in
  match poss with
  | [] => None
  | p0 :: _ =>
      match nth_error paramsF p0 with
      | Some (_, ty0) =>
          if param_matches_tile_kindb ty0 kT && attribution_matches_param_kindb ty0 kT attr then
            match collect_linked_views paramsF linkedFF p0 poss with
            | Some viewsH =>
                Some {| svs_views_H := viewsH;
                        svs_view_S := attribution_identity attr;
                        svs_kind := kT;
                        svs_offset_S := attribution_offset attr;
                        svs_strides_S := attribution_strides attr |}
            | None => None
            end
          else None
      | None => None
      end
  end.

Fixpoint build_demoted_specs (paramsF : list (nat * runtime_type)) (linkedFF : nat -> nat -> bool)
    (demoted : list (list nat * tile_view_kind * static_attribution))
    : option (list scratchpad_view_spec) :=
  match demoted with
  | [] => Some []
  | item :: rest =>
      match build_demoted_spec paramsF linkedFF item, build_demoted_specs paramsF linkedFF rest with
      | Some sp, Some sps => Some (sp :: sps)
      | _, _ => None
      end
  end.

Fixpoint check_demoted_distinct_pairs (separations : list (nat * nat))
    (demoted : list (list nat * tile_view_kind * static_attribution)) : bool :=
  match demoted with
  | [] => true
  | (poss, _, attr) :: rest =>
      match poss with
      | p0 :: _ =>
          forallb (fun '(poss', _, attr') =>
            match poss' with
            | p0' :: _ => separatedb separations p0 p0' && negb (Nat.eqb (attribution_identity attr) (attribution_identity attr'))
            | [] => false
            end) rest &&
          check_demoted_distinct_pairs separations rest
      | [] => false
      end
  end.

Definition check_non_demoted_views_separated (paramsF : list (nat * runtime_type))
    (separations : list (nat * nat)) (all_demoted_views : list nat) (primary_pos : list nat)
    (views : list nat) : bool :=
  forallb (fun v =>
    if memb v all_demoted_views then true
    else
      match find_position v (map fst paramsF) with
      | Some pv =>
          match nth_error paramsF pv with
          | Some (_, MemrefType _) | Some (_, FloatingMemrefType _ _) =>
              forallb (fun p0 => separatedb separations pv p0) primary_pos
          | _ => false
          end
      | None => false
      end) views.

(** Generic full-function decidable scratchpad demotion checker (arbitrary number
    of demoted intermediates, e.g. 1 for 2-stage fusion or 2 for 3-stage sibling). *)
Definition tile_scratchpad_kernel_checkb (iw : index_width)
    (paramsF : list (nat * runtime_type)) (bodyF_full : structured_region)
    (separations : list (nat * nat)) (linkedFF : nat -> nat -> bool)
    (paramsS : list (nat * runtime_type)) (linkedFS : nat -> nat -> bool)
    (demoted : list (list nat * tile_view_kind * static_attribution))
    (bodyS_full : structured_region) : bool :=
  let half := scalar_half iw Index in
  match describe_tile_stage_loop bodyF_full, describe_tile_stage_loop bodyS_full with
  | Some F, Some S_loop =>
      match prefix_index_constant (tsl_prefix F) (tsl_lower F),
            prefix_index_constant (tsl_prefix F) (tsl_upper F),
            prefix_index_constant (tsl_prefix F) (tsl_step F),
            prefix_index_constant (tsl_prefix S_loop) (tsl_lower S_loop),
            prefix_index_constant (tsl_prefix S_loop) (tsl_upper S_loop),
            prefix_index_constant (tsl_prefix S_loop) (tsl_step S_loop) with
      | Some loF, Some hiF, Some stF, Some loS, Some hiS, Some stS =>
          if (loF =? loS) && (hiF =? hiS) && (stF =? stS) &&
             (0 <=? loF) && (loF <? half) && (0 <=? hiF) && (hiF <? half) &&
             (0 <? stF) && (stF <? half) &&
             check_demoted_distinct_pairs separations demoted then
            match build_demoted_specs paramsF linkedFF demoted with
            | Some specs =>
                let primary_pos := map (fun '(poss, _, _) => hd 0%nat poss) demoted in
                let all_demoted_views := flat_map svs_views_H specs in
                let max_t := Z.max 0 (hiF - 1) in
                let init_eq := param_matching_pairs (map fst paramsF) (map fst paramsS) linkedFS ++
                               prefix_matching_constants (tsl_prefix F) (tsl_prefix S_loop) in
                let init_affH := prefix_aff_env iw (tsl_prefix F) in
                let init_affS := prefix_aff_env iw (tsl_prefix S_loop) in
                check_non_demoted_views_separated paramsF separations all_demoted_views primary_pos
                  (region_load_views (tsl_body F) ++ region_store_views (tsl_body F)) &&
                check_scratchpad_body iw max_t specs init_eq init_affH init_affS
                  (tsl_induction F) (tsl_induction S_loop) (tsl_body F) (tsl_body S_loop)
            | None => false
            end
          else false
      | _, _, _, _, _, _ => false
      end
  | _, _ => false
  end.

(** Generic full-function checked scratchpad demotion soundness theorem:
    ZERO raw [Hsim] hypothesis! Discharges every per-iteration simulation,
    bounds, layout, separation, and write-before-read obligation constructively. *)
Theorem tile_scratchpad_kernel_demotion_sound :
  forall iw cfg context
         paramsF bodyF_full schemaF separations linkedFF
         paramsS bodyS_full linkedFS
         demoted reservations
         argsF argsS argumentsF argumentsS caller_entries inputH inputS
         envS0 fuelH fuelS finalH finalS,
    check_execution_context iw context = Returned tt ->
    tile_scratchpad_kernel_checkb iw paramsF bodyF_full separations linkedFF
      paramsS linkedFS demoted bodyS_full = true ->
    length demoted = length reservations ->
    Forall2 (fun '(_, _, attr) res => check_attribution iw cfg attr res = true) demoted reservations ->
    check_scratch_extension cfg caller_entries reservations = true ->
    input_caller inputH = caller_entries ->
    input_caller inputS = caller_entries ->
    NoDup (map fst paramsF) ->
    NoDup (map fst paramsS) ->
    attach_arguments paramsF argsF = Returned argumentsF ->
    attach_arguments paramsS argsS = Returned argumentsS ->
    input_contract_valid iw cfg (map snd paramsF) schemaF argsF caller_entries ->
    Forall (argument_separation argsF) separations ->
    (forall p q, linkedFF p q = true -> nth_error argsF p = nth_error argsF q) ->
    (forall p q, linkedFS p q = true -> nth_error argsF p = nth_error argsS q) ->
    bind_static_attributions (argument_environment argumentsS)
      (combine (map (fun '(_, _, attr) => attr) demoted) reservations) = Returned envS0 ->
    eval_region_in_context fuelH iw cfg context ReturnExit [] bodyF_full
      (argument_environment argumentsF) (listed_memory caller_entries) = Returned ([], finalH) ->
    eval_region_in_context fuelS iw cfg context ReturnExit [] bodyS_full
      envS0 (listed_memory (extended_entries caller_entries reservations)) = Returned ([], finalS) ->
    exists dTs,
      Forall2 (fun '(poss, _, _) dT => argument_view argsF (hd 0%nat poss) = Some dT) demoted dTs /\
      forall id,
        ~ In id (map view_allocation dTs) ->
        allocation_agree (caller_result inputH finalH) (caller_result inputS finalS) id.
Proof.
  intros iw cfg context paramsF bodyF_full schemaF separations linkedFF
    paramsS bodyS_full linkedFS demoted reservations argsF argsS argumentsF argumentsS
    caller_entries inputH inputS envS0 fuelH fuelS finalH finalS
    Hctx Hchk HlenDR Hattrs Hext HinH HinS HidsF HidsS HattF HattS HcontF HsepF HlnkFF HlnkFS HbindS HrunH HrunS.
  unfold tile_scratchpad_kernel_checkb in Hchk; cbv zeta in Hchk.
  destruct (describe_tile_stage_loop bodyF_full) as [F|] eqn:EdF; [|discriminate].
  destruct (describe_tile_stage_loop bodyS_full) as [S_loop|] eqn:EdS; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix F) (tsl_lower F)) as [loF|] eqn:EloF; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix F) (tsl_upper F)) as [hiF|] eqn:EhiF; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix F) (tsl_step F)) as [stF|] eqn:EstF; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix S_loop) (tsl_lower S_loop)) as [loS|] eqn:EloS; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix S_loop) (tsl_upper S_loop)) as [hiS|] eqn:EhiS; [|discriminate].
  destruct (prefix_index_constant (tsl_prefix S_loop) (tsl_step S_loop)) as [stS|] eqn:EstS; [|discriminate].
  destruct ((loF =? loS) && (hiF =? hiS) && (stF =? stS) &&
            (0 <=? loF) && (loF <? scalar_half iw Index) && (0 <=? hiF) && (hiF <? scalar_half iw Index) &&
            (0 <? stF) && (stF <? scalar_half iw Index) &&
            check_demoted_distinct_pairs separations demoted) eqn:Ebnds; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Ebnds.
  destruct Ebnds as [[[[[[[[[EloEq EhiEq] EstEq] Hlo0] Hlo1] Hhi0] Hhi1] Hst0] Hst1] Hdist].
  apply Z.eqb_eq in EloEq, EhiEq, EstEq; subst loS hiS stS.
  apply Z.leb_le in Hlo0, Hhi0; apply Z.ltb_lt in Hlo1, Hhi1, Hst0, Hst1.
  destruct (build_demoted_specs paramsF linkedFF demoted) as [specs|] eqn:Especs; [|discriminate].
  apply Bool.andb_true_iff in Hchk as [HndSep HbodyChk].
  destruct (describe_tile_stage_loop_sound _ _ EdF) as [_ [HprimF ->]].
  destruct (describe_tile_stage_loop_sound _ _ EdS) as [_ [HprimS ->]].
  unfold flat_region in HrunH, HrunS.
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HrunH)
    as [remH [EF [mH0 [loV [hiV [stV [HprefF [HloF [HhiF [HstF HloopF]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hctx HrunS)
    as [remS [ES [mS0 [loV' [hiV' [stV' [HprefS [HloS [HhiS [HstS HloopS]]]]]]]]]].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimF HprefF) as ->.
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ HprimS HprefS) as ->.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ HprefF EloF (conj Hlo0 Hlo1)) as HloF_v.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ HprefF EhiF (conj Hhi0 Hhi1)) as HhiF_v.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ HprefF EstF (conj (Z.lt_le_incl _ _ Hst0) Hst1)) as HstF_v.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ HprefS EloS (conj Hlo0 Hlo1)) as HloS_v.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ HprefS EhiS (conj Hhi0 Hhi1)) as HhiS_v.
  pose proof (prefix_index_constant_sound _ _ _ _ _ _ _ _ _ _ _ _ HprefS EstS (conj (Z.lt_le_incl _ _ Hst0) Hst1)) as HstS_v.
  rewrite HloF_v in HloF; injection HloF as <-; rewrite HhiF_v in HhiF; injection HhiF as <-; rewrite HstF_v in HstF; injection HstF as <-.
  rewrite HloS_v in HloS; injection HloS as <-; rewrite HhiS_v in HhiS; injection HhiS as <-; rewrite HstS_v in HstS; injection HstS as <-.
  (* Build runtime entries matching specs, plus dTs *)
  assert (HpresS0 : existing_bindings_preserved (argument_environment argumentsS) ES).
  { intros x b E; eapply prefix_preserves; [exact HprefS | eapply bind_static_attributions_preserves_existing; eassumption]. }
  assert (HpresF0 : existing_bindings_preserved (argument_environment argumentsF) EF)
    by (intros x b E; eapply prefix_preserves; eassumption).
  assert (Hbuild : forall dm rs sps,
    build_demoted_specs paramsF linkedFF dm = Some sps ->
    Forall2 (fun '(_, _, attr) res => check_attribution iw cfg attr res = true) dm rs ->
    (forall attr res, In (attr, res) (combine (map (fun '(_, _, a) => a) dm) rs) ->
       ES (attribution_identity attr) = Some (attribution_binding attr res)) ->
    (forall r, In r rs -> In r reservations) ->
    exists entries,
      Forall2 (entry_matches_spec EF ES) sps entries /\
      Forall2 (fun '(poss, _, _) e => argument_view argsF (hd 0%nat poss) = Some (tse_desc_T e)) dm entries /\
      Forall2 (fun res e => view_allocation (tse_desc_S e) = scratch_identity res) rs entries /\
      Forall (fun e =>
        exists aT aS,
          listed_memory caller_entries (view_allocation (tse_desc_T e)) = Some aT /\
          listed_memory (extended_entries caller_entries reservations) (view_allocation (tse_desc_S e)) = Some aS /\
          view_element (tse_desc_S e) = view_element (tse_desc_T e)) entries).
  { clear - HidsF HattF HcontF HlnkFF HpresF0 Hext.
    induction dm as [|[[poss kT] attr] dm_tl IH]; intros [|res rs_tl] sps Hbd Hfa Hes Hsub; cbn [build_demoted_specs] in Hbd;
      try (inversion Hfa; fail).
    - injection Hbd as <-; exists []; repeat constructor.
    - inversion Hfa as [|? ? ? ? Hca Hfa_tl]; subst.
      destruct (build_demoted_spec paramsF linkedFF (poss, kT, attr)) as [sp|] eqn:Esp; [|discriminate].
      destruct (build_demoted_specs paramsF linkedFF dm_tl) as [sps_tl|] eqn:Etl; [|discriminate].
      injection Hbd as <-.
      destruct (IH rs_tl sps_tl eq_refl Hfa_tl (fun a r Hi => Hes a r (or_intror Hi)) (fun r Hi => Hsub r (or_intror Hi)))
        as [ent_tl [Hms_tl [Hdv_tl [Hsc_tl Hpr_tl]]]].
      unfold build_demoted_spec in Esp; destruct poss as [|p0 rest_ps]; [discriminate|].
      destruct (nth_error paramsF p0) as [[v0 ty0]|] eqn:Ep0; [|discriminate].
      destruct (param_matches_tile_kindb ty0 kT && attribution_matches_param_kindb ty0 kT attr) eqn:Epa; [|discriminate].
      apply Bool.andb_true_iff in Epa as [Hpm Hat].
      destruct (collect_linked_views paramsF linkedFF p0 (p0 :: rest_ps)) as [viewsH|] eqn:Ecv; [|discriminate].
      injection Esp as <-.
      assert (Hp0_map : nth_error (map fst paramsF) p0 = Some v0) by (rewrite nth_error_map, Ep0; reflexivity).
      destruct (attach_lookup _ _ _ _ _ HidsF HattF Hp0_map) as [bT [HbT HeT]].
      destruct (attribution_matches_param_kindb_sound _ _ _ _ _ _ _ _ _ _ _ _ res HcontF Ep0 HbT Hpm Hat)
        as [dT [aT [HlT [HargT [HmemT [Helem [Hkind [Hstpos Hlay]]]]]]]].
      set (e := {| tse_views_H := viewsH; tse_view_S := attribution_identity attr;
                   tse_desc_T := dT; tse_desc_S := attribution_descriptor attr res;
                   tse_shift := fun t => Z.of_nat (storage_bytes (view_element dT)) * (tile_view_stride kT * t) |}).
      exists (e :: ent_tl); split; [| split; [| split]].
      + constructor; [|exact Hms_tl].
        unfold entry_matches_spec, e; cbn [tse_views_H tse_view_S tse_desc_T tse_desc_S tse_shift svs_views_H svs_view_S svs_kind svs_offset_S svs_strides_S].
        split; [reflexivity | split; [reflexivity | split; [exact Helem | split; [reflexivity | split; [reflexivity | split; [intros t; reflexivity | split; [exact Hlay|]]]]]]].
        exists (attribution_binding attr res); split; [apply Hes; left; reflexivity|].
        split; [unfold attribution_binding, runtime_view_layout; destruct (attribution_format attr); reflexivity|].
        pose proof (collect_linked_views_sound _ _ _ _ _ Ecv) as Hcv.
        eapply Forall_impl; [|exact Hcv]; intros v [p [ty [Ep [-> | Hlnk]]]].
        * assert (Hpmap : nth_error (map fst paramsF) p0 = Some v) by (rewrite nth_error_map, Ep; reflexivity).
          destruct (attach_lookup _ _ _ _ _ HidsF HattF Hpmap) as [bv [Hbv Hev]].
          rewrite HbT in Hbv; injection Hbv as <-; exists bT; split; [apply HpresF0; exact Hev | split; [exact HlT | exact Hkind]].
        * assert (Hpmap : nth_error (map fst paramsF) p = Some v) by (rewrite nth_error_map, Ep; reflexivity).
          destruct (attach_lookup _ _ _ _ _ HidsF HattF Hpmap) as [bv [Hbv Hev]].
          rewrite <- (HlnkFF _ _ Hlnk), HbT in Hbv; injection Hbv as <-; exists bT; split; [apply HpresF0; exact Hev | split; [exact HlT | exact Hkind]].
      + constructor; [cbn; exact HargT | exact Hdv_tl].
      + constructor; [reflexivity | exact Hsc_tl].
      + constructor; [|exact Hpr_tl].
        exists aT, (scratch_allocation res); repeat split; [exact HmemT | | exact Helem].
        unfold e; cbn [tse_desc_S]; rewrite attribution_keeps_reservation_identity; eapply checked_scratch_lookup; [exact Hext | apply Hsub; left; reflexivity]. }
  assert (Hes_lk : forall attr res,
    In (attr, res) (combine (map (fun '(_, _, a) => a) demoted) reservations) ->
    ES (attribution_identity attr) = Some (attribution_binding attr res)).
  { intros attr res Hin; eapply prefix_preserves; [exact HprefS | eapply bind_static_attributions_lookup; eassumption]. }
  destruct (Hbuild demoted reservations specs Especs Hattrs Hes_lk (fun r Hr => Hr))
    as [entries [Hms [Hdv [Hsc Hpres0]]]].
  (* Prove NoDup of demoted T allocations from check_demoted_distinct_pairs *)
  assert (HdupT : NoDup (map (fun x => view_allocation (tse_desc_T x)) entries)).
  { clear - HsepF Hdist Hdv.
    revert entries Hdist Hdv; induction demoted as [|[[poss kT] attr] rest IH];
      intros [|e ent_tl] Hdist Hdv; inversion Hdv as [|? ? ? ? Hhd Htl]; subst; [constructor|].
    cbn [check_demoted_distinct_pairs] in Hdist; destruct poss as [|p0 ps]; [discriminate|].
    apply Bool.andb_true_iff in Hdist as [Hfor Hdist_tl]; cbn [hd] in Hhd.
    constructor; [|apply IH; assumption].
    intro Hin; apply in_map_iff in Hin as [e' [Heq He']].
    destruct (In_nth_error _ _ He') as [idx Hidx].
    destruct (Forall2_nth_error_r _ _ _ _ _ Htl Hidx) as [[[poss' kT'] attr'] [Hdm' Hdv']].
    rewrite forallb_forall in Hfor; specialize (Hfor _ (nth_error_In _ _ Hdm')).
    destruct poss' as [|p0' ps']; [discriminate|]; apply Bool.andb_true_iff in Hfor as [Hsep' _]; cbn [hd] in Hdv'.
    destruct (separatedb_sound _ _ _ _ HsepF Hsep') as [lv [rv [Hlv [Hrv Hne]]]].
    rewrite Hhd in Hlv; injection Hlv as <-; rewrite Hdv' in Hrv; injection Hrv as <-; exact (Hne (eq_sym Heq)). }
  (* Prove NoDup of demoted S allocations from checked_scratch_nodup *)
  assert (HdupS : NoDup (map (fun x => view_allocation (tse_desc_S x)) entries)).
  { assert (HeqS : map (fun x => view_allocation (tse_desc_S x)) entries = map scratch_identity reservations).
    { clear - Hsc; induction Hsc as [|r e rs es H _ IH]; cbn; [reflexivity | rewrite H, IH; reflexivity]. }
    rewrite HeqS; eapply checked_scratch_nodup; exact Hext. }
  (* Non-demoted view disjointness in bodyF *)
  assert (Hdisj : views_disjoint_from_demoted specs entries EF (region_load_views (tsl_body F) ++ region_store_views (tsl_body F))).
  { intros v Hv Hnone.
    unfold check_non_demoted_views_separated in HndSep; rewrite forallb_forall in HndSep; specialize (HndSep v Hv).
    rewrite (find_demoted_spec_none_not_in specs v Hnone) in HndSep.
    destruct (find_position v (map fst paramsF)) as [pv|] eqn:Efp; [|discriminate].
    destruct (nth_error paramsF pv) as [[idv tyv]|] eqn:Epv; [|discriminate].
    assert (Hmemv : (match tyv with MemrefType _ | FloatingMemrefType _ _ => true | _ => false end) = true)
      by (destruct tyv; try discriminate; reflexivity).
    apply find_position_sound in Efp; assert (Eidv : idv = v) by (rewrite nth_error_map, Epv in Efp; injection Efp; congruence); subst idv.
    destruct (attach_lookup _ _ _ _ _ HidsF HattF Efp) as [bv [Hbv Hev]].
    destruct (param_is_memref_view _ _ _ _ _ _ _ _ _ _ HcontF Epv Hbv Hmemv) as [dv [Hlayv Hargv]].
    exists bv, dv; split; [apply HpresF0; exact Hev | split; [exact Hlayv|]].
    intro HinD; unfold demoted_allocs in HinD; apply in_flat_map in HinD as [e [He [EqT | [EqS | []]]]].
    - destruct (In_nth_error _ _ He) as [idx Hidx].
      destruct (Forall2_nth_error_r _ _ _ _ _ Hdv Hidx) as [[[poss' kT'] attr'] [Hdm' Hdv']].
      assert (Hsep_v : separatedb separations pv (hd 0%nat poss') = true).
      { destruct tyv; try discriminate; rewrite forallb_forall in HndSep; apply HndSep;
          apply in_map_iff; exists (poss', kT', attr'); (split; [reflexivity | eapply nth_error_In; exact Hdm']). }
      destruct (separatedb_sound _ _ _ _ HsepF Hsep_v) as [lv [rv [Hlv [Hrv Hne]]]].
      rewrite Hargv in Hlv; injection Hlv as <-; rewrite Hdv' in Hrv; injection Hrv as <-; exact (Hne (eq_sym EqT)).
    - destruct (In_nth_error _ _ He) as [idx Hidx].
      destruct (Forall2_nth_error_r _ _ _ _ _ Hsc Hidx) as [res [Hres Hsc_e]].
      rewrite Hsc_e in EqS.
      assert (Hinc : In (view_allocation dv) (map entry_identity caller_entries)).
      { destruct HcontF as [_ [_ [_ [Hcb _]]]]; rewrite Forall_forall in Hcb; specialize (Hcb bv (nth_error_In _ _ Hbv));
          destruct bv; cbn in Hlayv, Hcb; try discriminate; injection Hlayv as <-; destruct Hcb as [_ [_ [a [Ha _]]]];
          destruct (lookup_allocation_entry _ _ _ Ha) as [en [Hen [Eid _]]]; rewrite <- Eid; apply in_map; exact Hen. }
      rewrite <- EqS in Hinc; eapply checked_scratch_fresh; [exact Hext | eapply nth_error_In; exact Hres | exact Hinc]. }
  (* Initial memory agreement outside demoted_allocs *)
  assert (Hout0 : forall id, ~ In id (demoted_allocs entries) ->
    allocation_agree (listed_memory caller_entries) (listed_memory (extended_entries caller_entries reservations)) id).
  { intros id Hnot; eapply extended_entries_out_agree; [exact Hext|].
    intro HinR; apply in_map_iff in HinR as [res [<- Hres]].
    destruct (In_nth_error _ _ Hres) as [idx Hidx].
    destruct (Forall2_nth_error_l _ _ _ _ _ Hsc Hidx) as [e [He Hsc_e]].
    apply Hnot; unfold demoted_allocs; apply in_flat_map; exists e; split; [eapply nth_error_In; exact He | right; left; exact Hsc_e]. }
  (* Lift to ForInstruction evaluations *)
  assert (HforH : eval_instruction_in_context iw cfg context remH (eval_region_in_context remH iw cfg context)
    (ForInstruction (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) [] [] [] [] (tsl_body F))
    EF (listed_memory caller_entries) = Returned (EF, finalH)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite HloF_v, HhiF_v, HstF_v;
      cbn [lookup_bindings length Nat.eqb andb bind_execution]; unfold bind_instruction_results.
    match goal with |- context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
      change g with (flat_loop_body iw (eval_region_in_context remH iw cfg context) EF (tsl_induction F) (tsl_body F)) end.
    rewrite HloopF; reflexivity. }
  assert (HforS : eval_instruction_in_context iw cfg context remS (eval_region_in_context remS iw cfg context)
    (ForInstruction (tsl_lower S_loop) (tsl_upper S_loop) (tsl_step S_loop) (tsl_induction S_loop) [] [] [] [] (tsl_body S_loop))
    ES (listed_memory (extended_entries caller_entries reservations)) = Returned (ES, finalS)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite HloS_v, HhiS_v, HstS_v;
      cbn [lookup_bindings length Nat.eqb andb bind_execution]; unfold bind_instruction_results.
    match goal with |- context [eval_runtime_for _ _ _ ?g _ _ _ _ _] =>
      change g with (flat_loop_body iw (eval_region_in_context remS iw cfg context) ES (tsl_induction S_loop) (tsl_body S_loop)) end.
    rewrite HloopS; reflexivity. }
  assert (Hlo_val : loop_value iw (Bits Index loF) = loF) by (unfold loop_value; apply signed_nonnegative_index; lia).
  assert (Hhi_val : loop_value iw (Bits Index hiF) = hiF) by (unfold loop_value; apply signed_nonnegative_index; lia).
  pose proof (index_half_modulus iw).
  pose proof (tile_scratchpad_checked_demotion_multi_sound iw cfg context (Z.max 0 (hiF - 1)) specs entries
                (param_matching_pairs (map fst paramsF) (map fst paramsS) linkedFS ++ prefix_matching_constants (tsl_prefix F) (tsl_prefix S_loop))
                (prefix_aff_env iw (tsl_prefix F)) (prefix_aff_env iw (tsl_prefix S_loop))
                (tsl_lower F) (tsl_upper F) (tsl_step F) (tsl_induction F) (tsl_body F)
                (tsl_lower S_loop) (tsl_upper S_loop) (tsl_step S_loop) (tsl_induction S_loop) (tsl_body S_loop)
                EF ES remH remS (listed_memory caller_entries) (listed_memory (extended_entries caller_entries reservations))
                finalH finalS (Bits Index loF) (Bits Index hiF) (Bits Index stF)
                Hctx HloF_v HhiF_v HstF_v HloS_v HhiS_v HstS_v
                ltac:(rewrite Hlo_val; lia) ltac:(rewrite Hhi_val; lia) ltac:(lia)
                HdupT HdupS (prefix_aff_env_lt iw _) (prefix_aff_env_lt iw _)
                (eq_env_models_app _ _ _ _
                   (param_matching_pairs_sound _ _ _ _ _ _ _ _ _ HidsF HidsS HattF HattS HlnkFS HpresF0 HpresS0)
                   (prefix_matching_constants_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HprefF HprefS))
                (fun t _ => prefix_aff_env_models _ _ _ _ _ _ _ _ _ _ t (fun _ => 0) HprefF)
                (fun t _ => prefix_aff_env_models _ _ _ _ _ _ _ _ _ _ t (fun _ => 0) HprefS)
                Hms Hdisj HbodyChk Hout0 Hpres0 HforH HforS) as Hmain.
  exists (map tse_desc_T entries); split.
  - clear - Hdv; induction Hdv as [|[[? ?] ?] ? ? ? Hhd _ IH]; constructor; assumption.
  - intros id HnotT; unfold allocation_agree, caller_result; rewrite HinH, HinS.
    destruct (existsb (fun en => Nat.eqb id (entry_identity en)) caller_entries) eqn:Eex; [|exact I].
    apply existsb_exists in Eex as [en [Hen Eid]]; apply Nat.eqb_eq in Eid.
    apply Hmain; unfold demoted_allocs; intro HinD; apply in_flat_map in HinD as [e [He [EqT | [EqS | []]]]].
    + apply HnotT; rewrite map_map; apply in_map_iff; exists e; split; assumption.
    + destruct (In_nth_error _ _ He) as [idx Hidx].
      destruct (Forall2_nth_error_r _ _ _ _ _ Hsc Hidx) as [res [Hres Hsc_e]].
      eapply checked_scratch_fresh; [exact Hext | eapply nth_error_In; exact Hres | rewrite <- Hsc_e, EqS, Eid; apply in_map; exact Hen].
Qed.

(** Specialized 2-stage checked scratchpad demotion checker & theorem. *)
Definition tile_stage_scratchpad_checkb (iw : index_width)
    (paramsA paramsF : list (nat * runtime_type)) (bodyF_full : structured_region)
    (separations : list (nat * nat)) (linkedFF : nat -> nat -> bool)
    (plan : tile_stage_plan)
    (paramsS : list (nat * runtime_type)) (linkedFS : nat -> nat -> bool)
    (attr : static_attribution) (bodyS_full : structured_region) : bool :=
  match tsp_positionT plan, tsp_positionTB plan, tsp_kindT plan with
  | Some pA, Some pB, Some kT =>
      Nat.ltb pA (length paramsA) &&
      tile_scratchpad_kernel_checkb iw paramsF bodyF_full separations linkedFF
        paramsS linkedFS [([pA; (length paramsA + pB)%nat], kT, attr)] bodyS_full
  | _, _, _ => false
  end.

Theorem tile_scratchpad_checked_demotion_sound :
  forall iw cfg context
         paramsA paramsF bodyF_full schemaF separations linkedFF plan pA
         paramsS bodyS_full linkedFS attr res
         argsA argsB argsS argumentsF argumentsS caller_entries inputH inputS
         envS0 fuelH fuelS finalH finalS,
    check_execution_context iw context = Returned tt ->
    tsp_positionT plan = Some pA ->
    length argsA = length paramsA ->
    tile_stage_scratchpad_checkb iw paramsA paramsF bodyF_full separations linkedFF plan
      paramsS linkedFS attr bodyS_full = true ->
    check_attribution iw cfg attr res = true ->
    check_scratch_extension cfg caller_entries [res] = true ->
    input_caller inputH = caller_entries ->
    input_caller inputS = caller_entries ->
    NoDup (map fst paramsF) ->
    NoDup (map fst paramsS) ->
    attach_arguments paramsF (argsA ++ argsB) = Returned argumentsF ->
    attach_arguments paramsS argsS = Returned argumentsS ->
    input_contract_valid iw cfg (map snd paramsF) schemaF (argsA ++ argsB) caller_entries ->
    Forall (argument_separation (argsA ++ argsB)) separations ->
    (forall p q, linkedFF p q = true -> nth_error (argsA ++ argsB) p = nth_error (argsA ++ argsB) q) ->
    (forall p q, linkedFS p q = true -> nth_error (argsA ++ argsB) p = nth_error argsS q) ->
    bind_fresh (argument_environment argumentsS) (attribution_identity attr) (attribution_binding attr res) = Returned envS0 ->
    eval_region_in_context fuelH iw cfg context ReturnExit [] bodyF_full
      (argument_environment argumentsF) (listed_memory caller_entries) = Returned ([], finalH) ->
    eval_region_in_context fuelS iw cfg context ReturnExit [] bodyS_full
      envS0 (listed_memory (extended_entries caller_entries [res])) = Returned ([], finalS) ->
    exists dT,
      argument_view argsA pA = Some dT /\
      byte_memory_equiv_outside (view_allocation dT) (caller_result inputH finalH) (caller_result inputS finalS).
Proof.
  intros iw cfg context paramsA paramsF bodyF_full schemaF separations linkedFF plan pA
    paramsS bodyS_full linkedFS attr res argsA argsB argsS argumentsF argumentsS
    caller_entries inputH inputS envS0 fuelH fuelS finalH finalS
    Hctx HpA HlenA Hchk Hattr Hext HinH HinS HidsF HidsS HattF HattS HcontF HsepF HlnkFF HlnkFS HbindS HrunH HrunS.
  unfold tile_stage_scratchpad_checkb in Hchk; rewrite HpA in Hchk.
  destruct (tsp_positionTB plan) as [pB|]; [|discriminate].
  destruct (tsp_kindT plan) as [kT|]; [|discriminate].
  apply Bool.andb_true_iff in Hchk as [HpA_lt Hchk]; apply Nat.ltb_lt in HpA_lt.
  assert (Hbind_list : bind_static_attributions (argument_environment argumentsS) [(attr, res)] = Returned envS0)
    by (cbn; rewrite HbindS; reflexivity).
  destruct (tile_scratchpad_kernel_demotion_sound iw cfg context paramsF bodyF_full schemaF separations linkedFF
              paramsS bodyS_full linkedFS [([pA; (length paramsA + pB)%nat], kT, attr)] [res]
              (argsA ++ argsB) argsS argumentsF argumentsS caller_entries inputH inputS envS0
              fuelH fuelS finalH finalS Hctx Hchk eq_refl
              ltac:(constructor; [exact Hattr | constructor])
              Hext HinH HinS HidsF HidsS HattF HattS HcontF HsepF HlnkFF HlnkFS Hbind_list HrunH HrunS)
    as [dTs [Hdv Hout]].
  inversion Hdv as [|? dT ? tl HdT Hnil]; inversion Hnil; subst; cbn [hd] in HdT.
  exists dT; split.
  - unfold argument_view in HdT |- *; rewrite nth_error_app1 in HdT by lia; exact HdT.
  - intros id Hne; apply Hout; intros [E | []]; congruence.
Qed.

(** Specialized 3-stage sibling checked scratchpad demotion checker & theorem. *)
Definition tile_stage_sibling_scratchpad_checkb (iw : index_width)
    (params1 params2 paramsF : list (nat * runtime_type)) (bodyF_full : structured_region)
    (separations : list (nat * nat)) (linkedFF : nat -> nat -> bool)
    (plan : tile_stage_sibling_plan)
    (paramsS : list (nat * runtime_type)) (linkedFS : nat -> nat -> bool)
    (attr1 attr2 : static_attribution) (bodyS_full : structured_region) : bool :=
  let m1 := length params1 in
  let m2 := length params2 in
  Nat.ltb (tssp_posT1 plan) m1 && Nat.ltb (tssp_posT2 plan) m2 &&
  tile_scratchpad_kernel_checkb iw paramsF bodyF_full separations linkedFF
    paramsS linkedFS
    [([tssp_posT1 plan; (m1 + m2 + tssp_posTB1 plan)%nat], tssp_kindT1 plan, attr1);
     ([(m1 + tssp_posT2 plan)%nat; (m1 + m2 + tssp_posTB2 plan)%nat], tssp_kindT2 plan, attr2)]
    bodyS_full.

Theorem tile_scratchpad_checked_demotion_pair_sound :
  forall iw cfg context
         params1 params2 paramsF bodyF_full schemaF separations linkedFF plan
         paramsS bodyS_full linkedFS attr1 attr2 res1 res2
         args1 args2 argsB argsS argumentsF argumentsS caller_entries inputH inputS
         envS0 fuelH fuelS finalH finalS,
    check_execution_context iw context = Returned tt ->
    length args1 = length params1 ->
    length args2 = length params2 ->
    tile_stage_sibling_scratchpad_checkb iw params1 params2 paramsF bodyF_full separations linkedFF plan
      paramsS linkedFS attr1 attr2 bodyS_full = true ->
    check_attribution iw cfg attr1 res1 = true ->
    check_attribution iw cfg attr2 res2 = true ->
    check_scratch_extension cfg caller_entries [res1; res2] = true ->
    input_caller inputH = caller_entries ->
    input_caller inputS = caller_entries ->
    NoDup (map fst paramsF) ->
    NoDup (map fst paramsS) ->
    attach_arguments paramsF (args1 ++ args2 ++ argsB) = Returned argumentsF ->
    attach_arguments paramsS argsS = Returned argumentsS ->
    input_contract_valid iw cfg (map snd paramsF) schemaF (args1 ++ args2 ++ argsB) caller_entries ->
    Forall (argument_separation (args1 ++ args2 ++ argsB)) separations ->
    (forall p q, linkedFF p q = true -> nth_error (args1 ++ args2 ++ argsB) p = nth_error (args1 ++ args2 ++ argsB) q) ->
    (forall p q, linkedFS p q = true -> nth_error (args1 ++ args2 ++ argsB) p = nth_error argsS q) ->
    bind_static_attributions (argument_environment argumentsS) [(attr1, res1); (attr2, res2)] = Returned envS0 ->
    eval_region_in_context fuelH iw cfg context ReturnExit [] bodyF_full
      (argument_environment argumentsF) (listed_memory caller_entries) = Returned ([], finalH) ->
    eval_region_in_context fuelS iw cfg context ReturnExit [] bodyS_full
      envS0 (listed_memory (extended_entries caller_entries [res1; res2])) = Returned ([], finalS) ->
    exists dT1 dT2,
      argument_view args1 (tssp_posT1 plan) = Some dT1 /\
      argument_view args2 (tssp_posT2 plan) = Some dT2 /\
      forall id,
        id <> view_allocation dT1 ->
        id <> view_allocation dT2 ->
        allocation_agree (caller_result inputH finalH) (caller_result inputS finalS) id.
Proof.
  intros iw cfg context params1 params2 paramsF bodyF_full schemaF separations linkedFF plan
    paramsS bodyS_full linkedFS attr1 attr2 res1 res2 args1 args2 argsB argsS argumentsF argumentsS
    caller_entries inputH inputS envS0 fuelH fuelS finalH finalS
    Hctx Hlen1 Hlen2 Hchk Ha1 Ha2 Hext HinH HinS HidsF HidsS HattF HattS HcontF HsepF HlnkFF HlnkFS HbindS HrunH HrunS.
  unfold tile_stage_sibling_scratchpad_checkb in Hchk; cbv zeta in Hchk.
  repeat rewrite Bool.andb_true_iff in Hchk; destruct Hchk as [[Hp1 Hp2] Hchk].
  apply Nat.ltb_lt in Hp1, Hp2.
  destruct (tile_scratchpad_kernel_demotion_sound iw cfg context paramsF bodyF_full schemaF separations linkedFF
              paramsS bodyS_full linkedFS
              [([tssp_posT1 plan; (length params1 + length params2 + tssp_posTB1 plan)%nat], tssp_kindT1 plan, attr1);
               ([(length params1 + tssp_posT2 plan)%nat; (length params1 + length params2 + tssp_posTB2 plan)%nat], tssp_kindT2 plan, attr2)]
              [res1; res2]
              (args1 ++ args2 ++ argsB) argsS argumentsF argumentsS caller_entries inputH inputS envS0
              fuelH fuelS finalH finalS Hctx Hchk eq_refl
              ltac:(constructor; [exact Ha1 | constructor; [exact Ha2 | constructor]])
              Hext HinH HinS HidsF HidsS HattF HattS HcontF HsepF HlnkFF HlnkFS HbindS HrunH HrunS)
    as [dTs [Hdv Hout]].
  inversion Hdv as [|? dT1 ? tl1 Hd1 Hdv1]; subst.
  inversion Hdv1 as [|? dT2 ? tl2 Hd2 Hnil]; inversion Hnil; subst; cbn [hd] in Hd1, Hd2.
  exists dT1, dT2; repeat split.
  - unfold argument_view in Hd1 |- *; rewrite nth_error_app1 in Hd1 by lia; exact Hd1.
  - unfold argument_view in Hd2 |- *; rewrite nth_error_app2 in Hd2 by lia; rewrite Hlen1 in Hd2;
      replace (length params1 + tssp_posT2 plan - length params1)%nat with (tssp_posT2 plan) in Hd2 by lia;
      rewrite nth_error_app1 in Hd2 by lia; exact Hd2.
  - intros id Hne1 Hne2; apply Hout; intros [E | [E | []]]; congruence.
Qed.
