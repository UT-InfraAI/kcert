(** * Ranged producer inlining of pipeline stages (form F3 at a runtime bound, #1638 part 2).
    [range_fusable] selects, for a producer [A], a consumer [B] and a fused
    session [F] (parameters and bindings [A]'s followed by [B]'s), the scaled
    pipeline slot that binds [A]'s loop bound [N]: a slot-table entry
    [(slot, base, P, U)] of #1637 ([SourcePipelineScaledFusion.v]) states
    [values[slot] = values[base] * P] and [0 <= values[base] <= U]. It then
    derives facts about [B]'s scalar parameters from their bindings (the base
    scalar [v], its scaled slots [s * v], index literals) and runs
    [range_check] ([InlineRangeAt.v]) with [N = P * v]. It returns the slot
    facts the check relied on; [range_fusable_instance] instantiates the
    kernel check's premises at any pipeline values satisfying those facts
    ([scaled_slots_hold]). Serial source semantics only. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm InlineGuardForm InlineRangeFacts InlineRangeAt.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement SourcePipeline SourcePipelineFusion SourcePipelineScaledFusion.
Import ListNotations.

(** ** Slot lookups *)
Fixpoint find_slot_entry (slots:list (nat * nat * Z * Z)) (slot:nat) : option (nat * Z * Z) :=
  match slots with
  | [] => None
  | (s, b, st, u) :: rest => if Nat.eqb s slot then Some (b, st, u) else find_slot_entry rest slot
  end.

Lemma find_slot_entry_in : forall slots slot base stride upper,
  find_slot_entry slots slot = Some (base, stride, upper) -> In (slot, base, stride, upper) slots.
Proof.
  induction slots as [|[[[s b] st] u] rest IH]; intros slot base stride upper H; cbn in H; [discriminate|].
  destruct (Nat.eqb s slot) eqn:E.
  - injection H as <- <- <-; apply Nat.eqb_eq in E; subst; left; reflexivity.
  - right; exact (IH _ _ _ _ H).
Qed.

Fixpoint find_stride (slots:list (nat * nat * Z * Z)) (slot base:nat) : option Z :=
  match slots with
  | [] => None
  | (s, b, st, u) :: rest => if Nat.eqb s slot && Nat.eqb b base then Some st else find_stride rest slot base
  end.

Lemma find_stride_in : forall slots slot base stride,
  find_stride slots slot base = Some stride -> exists upper, In (slot, base, stride, upper) slots.
Proof.
  induction slots as [|[[[s b] st] u] rest IH]; intros slot base stride H; cbn in H; [discriminate|].
  destruct (Nat.eqb s slot && Nat.eqb b base) eqn:E.
  - injection H as <-; apply Bool.andb_true_iff in E as [E1 E2]; apply Nat.eqb_eq in E1, E2; subst.
    exists u; left; reflexivity.
  - destruct (IH _ _ _ H) as [upper I]; exists upper; right; exact I.
Qed.

(** ** Facts about the consumer's parameters from their bindings *)
Definition binding_fact (base:nat) (used:list (nat * nat * Z * Z)) (b:source_pipeline_argument) : option range_fact :=
  match b with
  | PipelineArgument k =>
      if Nat.eqb k base then Some (0%Z, 1%Z, 0%Z)
      else match find_stride used k base with Some st => Some (0%Z, st, 0%Z) | None => None end
  | PipelineIndex z => Some (z, 0%Z, z)
  end.

Fixpoint binding_facts iw U (base:nat) (used:list (nat * nat * Z * Z)) (ids:list nat)
    (bs:list source_pipeline_argument) : range_facts :=
  match ids, bs with
  | id :: ids', b :: bs' =>
      match binding_fact base used b with
      | Some f => if fact_validb iw U f then (id, f) :: binding_facts iw U base used ids' bs'
                  else binding_facts iw U base used ids' bs'
      | None => binding_facts iw U base used ids' bs'
      end
  | _, _ => []
  end.

Lemma binding_facts_sound : forall iw U base used ids bs id fact,
  range_lookup (binding_facts iw U base used ids bs) id = Some fact ->
  fact_validb iw U fact = true /\
  exists q b, nth_error ids q = Some id /\ nth_error bs q = Some b /\ binding_fact base used b = Some fact.
Proof.
  intros iw U base used ids; induction ids as [|i ids IH]; intros [|b bs] id fact L; cbn in L; try discriminate.
  destruct (binding_fact base used b) as [f|] eqn:Bf.
  - destruct (fact_validb iw U f) eqn:Vf.
    + cbn [range_lookup] in L; destruct (Nat.eqb id i) eqn:E.
      * injection L as <-; apply Nat.eqb_eq in E; subst id.
        split; [exact Vf|exists 0%nat, b; repeat split; assumption].
      * destruct (IH bs id fact L) as [V [q [b' [Q [B F]]]]].
        split; [exact V|exists (S q), b'; repeat split; assumption].
    + destruct (IH bs id fact L) as [V [q [b' [Q [B F]]]]].
      split; [exact V|exists (S q), b'; repeat split; assumption].
  - destruct (IH bs id fact L) as [V [q [b' [Q [B F]]]]].
    split; [exact V|exists (S q), b'; repeat split; assumption].
Qed.

Lemma binding_fact_holds : forall iw U base used values v b fact w,
  scaled_slots_hold used values ->
  nth_error values base = Some (ScalarBinding (Bits Index v)) -> (0 <= v)%Z ->
  fact_validb iw U fact = true ->
  binding_fact base used b = Some fact -> pipeline_argument_value b values = Some w ->
  fact_holds v fact w.
Proof.
  intros iw U base used values v b fact w Hold Base V0 Valid Fact Value.
  destruct b as [k|z]; cbn [binding_fact pipeline_argument_value] in Fact, Value.
  - destruct (Nat.eqb k base) eqn:K.
    + apply Nat.eqb_eq in K; subst k; injection Fact as <-.
      rewrite Base in Value; injection Value as <-.
      exists v; split; [reflexivity|lia].
    + destruct (find_stride used k base) as [st|] eqn:S; [|discriminate]; injection Fact as <-.
      destruct (find_stride_in _ _ _ _ S) as [upper I].
      destruct (Hold _ _ _ _ I) as [v' [B' [K' R']]].
      rewrite Base in B'; injection B' as <-.
      rewrite K' in Value; injection Value as <-.
      cbn [fact_validb] in Valid; repeat rewrite Bool.andb_true_iff in Valid.
      destruct Valid as [[_ A] _]; apply Z.leb_le in A.
      exists (v * st)%Z; split; [reflexivity|nia].
  - injection Fact as <-; injection Value as <-.
    exists z; split; [reflexivity|lia].
Qed.

(** ** The pipeline-level check *)
Definition range_fusable target (cA cB cF:source_pipeline_component target) (slots:list (nat * nat * Z * Z))
    : option (guard_plan * list (nat * nat * Z * Z)) :=
  let kA := pipeline_component_kernel target cA in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  let iw := source_contract_index target in
  let bA := pipeline_arguments _ cA in
  let bB := pipeline_arguments _ cB in
  let pA := decoded_function_parameters kA in
  let pB := decoded_function_parameters kB in
  let pF := decoded_function_parameters kF in
  let bodyA := decoded_body (decoded_function_region kA) in
  let bodyB := decoded_body (decoded_function_region kB) in
  let bodyF := decoded_body (decoded_function_region kF) in
  let seps := contract_separations (session_schema _ (pipeline_session _ cF)) in
  let linked := pipeline_linked bA bB in
  if pipeline_arguments_eqb (pipeline_arguments _ cF) (bA ++ bB) then
    match range_extract pA bodyA pB bodyB pF bodyF linked with
    | Some plan0 =>
        match nth_error bA (gp_positionN plan0) with
        | Some (PipelineArgument slotN) =>
            match find_slot_entry slots slotN with
            | Some (base, st, up) =>
                if Z.leb 0 st && Z.leb 0 up && Z.ltb (up * st) (scalar_half iw Index) then
                  let used := filter (fun '(s, b, _, _) => Nat.eqb b base) slots in
                  let facts := binding_facts iw up base used (map fst pB) bB in
                  match range_check iw up st facts pA bodyA pB bodyB pF bodyF seps linked with
                  | Some plan => Some (plan, used)
                  | None => None
                  end
                else None
            | None => None
            end
        | _ => None
        end
    | None => None
    end
  else None.

Theorem range_fusable_instance : forall target (cA cB cF:source_pipeline_component target) slots plan used
    values argsA argsB argumentsB,
  range_fusable target cA cB cF slots = Some (plan, used) ->
  scaled_slots_hold used values ->
  bind_pipeline_arguments (pipeline_arguments _ cA) values = Some argsA ->
  bind_pipeline_arguments (pipeline_arguments _ cB) values = Some argsB ->
  NoDup (map fst (decoded_function_parameters (pipeline_component_kernel target cB))) ->
  attach_arguments (decoded_function_parameters (pipeline_component_kernel target cB)) argsB = Returned argumentsB ->
  pipeline_arguments _ cF = pipeline_arguments _ cA ++ pipeline_arguments _ cB /\
  exists U v PN facts,
    range_check (source_contract_index target) U PN facts
      (decoded_function_parameters (pipeline_component_kernel target cA))
      (decoded_body (decoded_function_region (pipeline_component_kernel target cA)))
      (decoded_function_parameters (pipeline_component_kernel target cB))
      (decoded_body (decoded_function_region (pipeline_component_kernel target cB)))
      (decoded_function_parameters (pipeline_component_kernel target cF))
      (decoded_body (decoded_function_region (pipeline_component_kernel target cF)))
      (contract_separations (session_schema _ (pipeline_session _ cF)))
      (pipeline_linked (pipeline_arguments _ cA) (pipeline_arguments _ cB)) = Some plan /\
    (0 <= v <= U)%Z /\ (0 <= PN * v < scalar_half (source_contract_index target) Index)%Z /\
    nth_error argsA (gp_positionN plan) = Some (ScalarBinding (Bits Index (PN * v))) /\
    facts_hold (source_contract_index target) U v facts (argument_environment argumentsB).
Proof.
  intros target cA cB cF slots plan used values argsA argsB argumentsB Fusable Hold BindA BindB IdsB AttachB.
  unfold range_fusable in Fusable; cbv zeta in Fusable.
  destruct (pipeline_arguments_eqb _ _) eqn:Eq; [|discriminate]; apply pipeline_arguments_eqb_sound in Eq.
  split; [exact Eq|].
  destruct (range_extract _ _ _ _ _ _ _) as [plan0|] eqn:Extract; [|discriminate].
  destruct (nth_error (pipeline_arguments _ cA) (gp_positionN plan0)) as [[slotN|z]|] eqn:PosN; try discriminate.
  destruct (find_slot_entry slots slotN) as [[[base st] up]|] eqn:Entry; [|discriminate].
  destruct (Z.leb 0 st && Z.leb 0 up && Z.ltb (up * st) _) eqn:Range; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Range; destruct Range as [[St Up] Small].
  apply Z.leb_le in St, Up; apply Z.ltb_lt in Small.
  destruct (range_check _ _ _ _ _ _ _ _ _ _ _ _) as [found|] eqn:Check; [|discriminate].
  injection Fusable as <- <-.
  assert (Same : plan0 = found).
  { unfold range_check in Check; rewrite Extract in Check.
    destruct (range_checkb _ _ _ _ _ _ _ _ _ _ _); [injection Check as ->; reflexivity|discriminate]. }
  subst plan0.
  set (used := filter (fun '(s, b, _, _) => Nat.eqb b base) slots) in *.
  assert (InMain : In (slotN, base, st, up) used).
  { apply filter_In; split; [exact (find_slot_entry_in _ _ _ _ _ Entry)|cbn; apply Nat.eqb_refl]. }
  destruct (Hold _ _ _ _ InMain) as [v [ValueBase [ValueSlot RangeV]]].
  exists up, v, st, (binding_facts (source_contract_index target) up base used
    (map fst (decoded_function_parameters (pipeline_component_kernel target cB))) (pipeline_arguments _ cB)).
  split; [exact Check|split; [exact RangeV|split; [nia|split]]].
  - rewrite (bind_pipeline_arguments_nth _ _ _ _ _ BindA PosN); cbn [pipeline_argument_value].
    rewrite ValueSlot, Z.mul_comm; reflexivity.
  - intros id fact Look.
    destruct (binding_facts_sound _ _ _ _ _ _ _ _ Look) as [Valid [q [b [Q [B F]]]]].
    split; [exact Valid|].
    destruct (attach_lookup _ _ _ _ _ IdsB AttachB Q) as [w [W Env]].
    exists w; split; [exact Env|].
    rewrite (bind_pipeline_arguments_nth _ _ _ _ _ BindB B) in W.
    exact (binding_fact_holds _ _ _ _ _ _ _ _ _ Hold ValueBase (proj1 RangeV) Valid F W).
Qed.
