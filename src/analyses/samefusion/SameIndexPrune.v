(** * Same-index fusion with multi-load intermediate substitution and dead-parameter pruning.
    Generalizes [SameIndexForm] and [SameIndexNestForm] in two directions:
    1. Any number of loads [LoadInstruction xk TB [iB]] in the consumer [B] may
       be eliminated and mapped to the producer's computed value [sigma vA]
       (using [results_disjoint_renaming] instead of global scope injectivity).
    2. Parameters of [F] need not equal [paramsA ++ paramsB]: dead parameters
       (such as the dropped intermediate [T]) may be omitted and shared
       parameters may be deduplicated via [linkAF]/[linkBF], with aliasing
       separations supplied over [argsA ++ argsB] via [sepAB]. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome
  RuntimeBinding RuntimeTypes Structured RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence
  KernelArguments LaunchContext FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.memory Require Import RankOneAccess IndexProvenance.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl IterationFootprints
  StructuredBindingFrame ScopedStructuredRenaming StructuredEquality RegionComparison.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop
  SameIndexIteration SameIndexForm SameIndexFold SameIndexNest SameIndexNestForm.
Import ListNotations.

(** ** 1. Non-injective-on-inputs primitive renaming and multi-load substitution. *)

Definition results_disjoint_renaming (results scope : nat -> Prop) (rename : nat -> nat) : Prop :=
  forall r s, results r -> scope s -> r <> s -> rename r <> rename s.

Definition results_disjoint_renamingb (results scope : list nat) (rename : nat -> nat) : bool :=
  forallb (fun r => forallb (fun s => Nat.eqb r s || negb (Nat.eqb (rename r) (rename s))) scope) results.

Lemma results_disjoint_renamingb_sound : forall results scope rename,
  results_disjoint_renamingb results scope rename = true ->
  results_disjoint_renaming (fun id => In id results) (fun id => In id scope) rename.
Proof.
  intros results scope rename H r s Hr Hs Hneq.
  unfold results_disjoint_renamingb in H.
  rewrite forallb_forall in H; specialize (H r Hr).
  rewrite forallb_forall in H; specialize (H s Hs).
  apply Bool.orb_true_iff in H as [Heq|Hne].
  - apply Nat.eqb_eq in Heq; contradiction.
  - apply Bool.negb_true_iff in Hne; apply Nat.eqb_neq in Hne; exact Hne.
Qed.

Lemma scoped_renamed_bind_fresh_at : forall scope rename first second id value local,
  (forall other, scope other -> other <> id -> rename other <> rename id) ->
  scoped_renamed_environment scope rename first second ->
  scope id ->
  bind_fresh first id value = Returned local ->
  exists after,
    bind_fresh second (rename id) value = Returned after /\
    scoped_renamed_environment scope rename local after.
Proof.
  intros scope rename first second id value local Disj Agree Member Bind.
  unfold bind_fresh in Bind; destruct (first id) as [binding|] eqn:First; [discriminate|].
  inversion Bind; subst local.
  exists (fun other => if Nat.eqb other (rename id) then Some value else second other); split.
  - unfold bind_fresh; rewrite <- (Agree _ Member), First; reflexivity.
  - intros other Included; cbn; destruct (Nat.eqb other id) eqn:Same.
    + apply Nat.eqb_eq in Same; subst; rewrite Nat.eqb_refl; reflexivity.
    + apply Nat.eqb_neq in Same.
      assert (Different : Nat.eqb (rename other) (rename id) = false).
      { apply Nat.eqb_neq; apply Disj; assumption. }
      rewrite Different; apply Agree; exact Included.
Qed.

Definition prim_operands (instr : structured_instruction) : list nat :=
  match instr with
  | ScalarInstruction _ _ ops => ops
  | LoadInstruction _ view idxs => view :: idxs
  | FloatingInstruction _ _ ops => ops
  | _ => []
  end.

Definition prim_step_renamedb (defined : list nat) (rho : nat -> nat)
    (src tgt : structured_instruction) : bool :=
  fusion_primitiveb src &&
  forallb (fun op => memb op defined) (prim_operands src) &&
  forallb (fun r => negb (memb r defined)) (instruction_result_ids src) &&
  results_disjoint_renamingb (instruction_result_ids src) defined rho &&
  match vector_rename_instruction rho src with
  | Some r => instructions_eqb [r] [tgt]
  | None => false
  end.

Lemma bind_fresh_agree_ext : forall defined rho env1 env2 r val local1 local2,
  scoped_renamed_environment (fun id => In id defined) rho env1 env2 ->
  ~ In r defined ->
  (forall s, In s defined -> rho s <> rho r) ->
  bind_fresh env1 r val = Returned local1 ->
  bind_fresh env2 (rho r) val = Returned local2 ->
  scoped_renamed_environment (fun id => In id (r :: defined)) rho local1 local2.
Proof.
  intros defined rho env1 env2 r val local1 local2 Agree Fresh Disj B1 B2 id [->|Hin].
  - destruct (bind_fresh_shape _ _ _ _ B1) as [_ [H1 _]].
    destruct (bind_fresh_shape _ _ _ _ B2) as [_ [H2 _]].
    rewrite H1, H2; reflexivity.
  - destruct (bind_fresh_shape _ _ _ _ B1) as [_ [_ O1]].
    destruct (bind_fresh_shape _ _ _ _ B2) as [_ [_ O2]].
    assert (Hne1 : id <> r) by (intro E; subst; contradiction).
    assert (Hne2 : rho id <> rho r) by (apply Disj; exact Hin).
    rewrite O1 by exact Hne1; rewrite O2 by exact Hne2; apply Agree; exact Hin.
Qed.

Lemma prim_step_transport : forall defined rho iw cfg context f1 f2 run1 run2
    src tgt env1 env2 m1 m2 local1 final1 local2 final2,
  check_execution_context iw context = Returned tt ->
  prim_step_renamedb defined rho src tgt = true ->
  scoped_renamed_environment (fun id => In id defined) rho env1 env2 ->
  loads_agree [src] env1 m1 m2 ->
  eval_instruction_in_context iw cfg context f1 run1 src env1 m1 = Returned (local1, final1) ->
  eval_instruction_in_context iw cfg context f2 run2 tgt env2 m2 = Returned (local2, final2) ->
  final1 = m1 /\ final2 = m2 /\
  scoped_renamed_environment (fun id => In id (instruction_result_ids src ++ defined)) rho local1 local2.
Proof.
  intros defined rho iw cfg context f1 f2 run1 run2 src tgt env1 env2 m1 m2
    local1 final1 local2 final2 Context Step Agree Loads Run1 Run2.
  unfold prim_step_renamedb in Step.
  repeat rewrite Bool.andb_true_iff in Step.
  destruct Step as [[[[Hprim Hops] Hfresh] Hdisj] Hren].
  destruct (vector_rename_instruction rho src) as [r'|] eqn:Eren; [|discriminate].
  apply instructions_eqb_sound in Hren; injection Hren as <-.
  pose proof (results_disjoint_renamingb_sound _ _ _ Hdisj) as Disj.
  assert (Hops' : Forall (fun id => In id defined) (prim_operands src)).
  { apply Forall_forall; intros op Hop; rewrite forallb_forall in Hops; apply memb_sound; auto. }
  destruct src; cbn [fusion_primitiveb] in Hprim; try discriminate;
    cbn [vector_rename_instruction] in Eren; injection Eren as <-;
    cbn [prim_operands instruction_result_ids] in *;
    unfold eval_instruction_in_context in Run1, Run2;
    rewrite Context in Run1, Run2; cbn [bind_execution] in Run1, Run2.
  - (* ScalarInstruction *)
    rewrite (scoped_lookup_scalars _ _ _ _ _ Agree Hops') in Run2.
    destruct (lookup_scalars env1 operands) as [args|r| |r|r]; cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (eval_scalar iw operation args) as [val|r| |r|r]; cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (bind_fresh env1 result (ScalarBinding val)) as [l1|r| |r|r] eqn:B1; cbn [bind_execution] in Run1; try discriminate.
    destruct (bind_fresh env2 (rho result) (ScalarBinding val)) as [l2|r| |r|r] eqn:B2; cbn [bind_execution] in Run2; try discriminate.
    injection Run1 as <- <-; injection Run2 as <- <-.
    repeat split.
    apply Bool.andb_true_iff in Hfresh as [Hfr _]; apply Bool.negb_true_iff in Hfr.
    assert (Hnot : ~ In result defined) by (intro Hin; apply memb_complete in Hin; congruence).
    eapply bind_fresh_agree_ext; [exact Agree|exact Hnot| |exact B1|exact B2].
    intros s Hs Heq; apply (Disj result s (or_introl eq_refl) Hs); [intro E; subst; contradiction|symmetry; exact Heq].
  - (* LoadInstruction *)
    inversion Hops' as [|? ? Hview Hidxs]; subst.
    rewrite (scoped_lookup_view _ _ _ _ _ Agree Hview) in Run2.
    rewrite (scoped_lookup_scalars _ _ _ _ _ Agree Hidxs) in Run2.
    destruct (Loads view (or_introl eq_refl)) as [b [lay [Hbound [Hlay Hagree]]]].
    destruct (lookup_runtime_view env1 view) as [srcb|r| |r|r] eqn:Elook; cbn [bind_execution] in Run1, Run2; try discriminate.
    assert (Hsrcb : srcb = b).
    { unfold lookup_runtime_view in Elook; rewrite Hbound in Elook.
      destruct b; cbn in Hlay; try discriminate; injection Elook as <-; reflexivity. }
    subst srcb.
    destruct (lookup_scalars env1 indices) as [args|r| |r|r]; cbn [bind_execution] in Run1, Run2; try discriminate.
    rewrite <- (runtime_load_agree _ _ _ _ _ _ _ args Hlay Hagree) in Run2.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) m1 b args) as [val|r| |r|r];
      cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (bind_fresh env1 result val) as [l1|r| |r|r] eqn:B1; cbn [bind_execution] in Run1; try discriminate.
    destruct (bind_fresh env2 (rho result) val) as [l2|r| |r|r] eqn:B2; cbn [bind_execution] in Run2; try discriminate.
    injection Run1 as <- <-; injection Run2 as <- <-.
    repeat split.
    apply Bool.andb_true_iff in Hfresh as [Hfr _]; apply Bool.negb_true_iff in Hfr.
    assert (Hnot : ~ In result defined) by (intro Hin; apply memb_complete in Hin; congruence).
    eapply bind_fresh_agree_ext; [exact Agree|exact Hnot| |exact B1|exact B2].
    intros s Hs Heq; apply (Disj result s (or_introl eq_refl) Hs); [intro E; subst; contradiction|symmetry; exact Heq].
  - (* FloatingInstruction *)
    rewrite (scoped_lookup_bindings _ _ _ _ _ Agree Hops') in Run2.
    destruct (lookup_bindings env1 operands) as [args|r| |r|r]; cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (eval_floating_in (config_hardware cfg) iw operation args) as [val|r| |r|r];
      cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (bind_fresh env1 result val) as [l1|r| |r|r] eqn:B1; cbn [bind_execution] in Run1; try discriminate.
    destruct (bind_fresh env2 (rho result) val) as [l2|r| |r|r] eqn:B2; cbn [bind_execution] in Run2; try discriminate.
    injection Run1 as <- <-; injection Run2 as <- <-.
    repeat split.
    apply Bool.andb_true_iff in Hfresh as [Hfr _]; apply Bool.negb_true_iff in Hfr.
    assert (Hnot : ~ In result defined) by (intro Hin; apply memb_complete in Hin; congruence).
    eapply bind_fresh_agree_ext; [exact Agree|exact Hnot| |exact B1|exact B2].
    intros s Hs Heq; apply (Disj result s (or_introl eq_refl) Hs); [intro E; subst; contradiction|symmetry; exact Heq].
Qed.

Fixpoint prim_list_renamedb (defined : list nat) (rho : nat -> nat)
    (src tgt : list structured_instruction) : bool :=
  match src, tgt with
  | [], [] => true
  | s :: srest, t :: trest =>
      prim_step_renamedb defined rho s t &&
      prim_list_renamedb (instruction_result_ids s ++ defined) rho srest trest
  | _, _ => false
  end.

Lemma prim_list_renamedb_primitive : forall defined rho src tgt,
  prim_list_renamedb defined rho src tgt = true ->
  forallb fusion_primitiveb src = true /\ forallb fusion_primitiveb tgt = true.
Proof.
  intros defined rho src; revert defined; induction src as [|s sr IH]; intros defined [|t tr] H;
    cbn in H; try discriminate; [auto|].
  apply Bool.andb_true_iff in H as [Hs Hrest].
  destruct (IH _ _ Hrest) as [Hps Hpt].
  unfold prim_step_renamedb in Hs; repeat rewrite Bool.andb_true_iff in Hs.
  destruct Hs as [[[[Hp _] _] _] Hren].
  destruct (vector_rename_instruction rho s) as [r'|] eqn:Eren; [|discriminate].
  apply instructions_eqb_sound in Hren; injection Hren as <-.
  pose proof (renamed_primitive_kind _ _ _ Eren) as Hkind.
  cbn; rewrite Hp, Hps, <- Hkind, Hp, Hpt; auto.
Qed.

Lemma prim_list_transport : forall src tgt defined rho iw cfg context f1 f2
    env1 env2 m1 m2 rem1 local1 final1 rem2 local2 final2,
  check_execution_context iw context = Returned tt ->
  prim_list_renamedb defined rho src tgt = true ->
  scoped_renamed_environment (fun id => In id defined) rho env1 env2 ->
  loads_agree src env1 m1 m2 ->
  eval_instruction_prefix f1 iw cfg context src env1 m1 = Returned (rem1, (local1, final1)) ->
  eval_instruction_prefix f2 iw cfg context tgt env2 m2 = Returned (rem2, (local2, final2)) ->
  final1 = m1 /\ final2 = m2 /\
  scoped_renamed_environment (fun id => In id (fusion_result_ids src ++ defined)) rho local1 local2.
Proof.
  induction src as [|s sr IH]; intros [|t tr] defined rho iw cfg context f1 f2
    env1 env2 m1 m2 rem1 local1 final1 rem2 local2 final2
    Context Hchk Agree Loads Run1 Run2; cbn [prim_list_renamedb] in Hchk; try discriminate.
  - cbn in Run1, Run2; injection Run1 as _ <- <-; injection Run2 as _ <- <-; auto.
  - apply Bool.andb_true_iff in Hchk as [Hstep Hrest].
    cbn [eval_instruction_prefix] in Run1, Run2; rewrite Context in Run1, Run2; cbn [bind_execution] in Run1, Run2.
    destruct f1 as [|f1]; [discriminate|]; destruct f2 as [|f2]; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) s env1 m1)
      as [[mid1 sm1]|r| |r|r] eqn:Step1; cbn [bind_execution] in Run1; try discriminate.
    destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) t env2 m2)
      as [[mid2 sm2]|r| |r|r] eqn:Step2; cbn [bind_execution] in Run2; try discriminate.
    assert (HheadLoads : loads_agree [s] env1 m1 m2).
    { intros v Hv; apply Loads; cbn [fusion_load_views flat_map] in Hv |- *;
      rewrite app_nil_r in Hv; apply in_or_app; left; exact Hv. }
    destruct (prim_step_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Context Hstep Agree HheadLoads Step1 Step2) as [-> [-> AgreeMid]].
    assert (HtailLoads : loads_agree sr mid1 m1 m2).
    { eapply loads_agree_tail; [eapply structured_instruction_preserves_existing; exact Step1|exact Loads]. }
    destruct (IH tr (instruction_result_ids s ++ defined) rho iw cfg context f1 f2
      mid1 mid2 m1 m2 rem1 local1 final1 rem2 local2 final2
      Context Hrest AgreeMid HtailLoads Run1 Run2) as [-> [-> AgreeEnd]].
    repeat split; intros id Hin; apply AgreeEnd.
    cbn [fusion_result_ids flat_map] in Hin.
    rewrite <- app_assoc in Hin; apply in_app_or in Hin as [H1|H2];
      apply in_or_app; [right; apply in_or_app; left; exact H1|].
    apply in_app_or in H2 as [H2|H3]; [left; exact H2|right; apply in_or_app; right; exact H3].
Qed.

(** Multi-load [T[i]] substitution: matches consumer body [src] against fused body [tgt],
    eliminating any number of [LoadInstruction x TB [iB]] where [rho x = vF]. *)
Fixpoint subst_loads_renamedb (defined : list nat) (rho : nat -> nat) (TB iB vF : nat)
    (src tgt : list structured_instruction) : bool :=
  match src with
  | [] => match tgt with [] => true | _ => false end
  | instr :: rest =>
      if load_matchb TB iB instr then
        let x := load_result instr in
        Nat.eqb (rho x) vF && negb (memb x defined) &&
        subst_loads_renamedb (x :: defined) rho TB iB vF rest tgt
      else
        match tgt with
        | renamed :: tgt' =>
            prim_step_renamedb defined rho instr renamed &&
            subst_loads_renamedb (instruction_result_ids instr ++ defined) rho TB iB vF rest tgt'
        | [] => false
        end
  end.

Definition consumer_other_loads (TB iB : nat) (body : list structured_instruction) : list nat :=
  flat_map (fun instr => if load_matchb TB iB instr then [] else fusion_load_view instr) body.

Definition consumer_other_instrs (TB iB : nat) (body : list structured_instruction) : list structured_instruction :=
  filter (fun instr => negb (load_matchb TB iB instr)) body.

Definition consumer_t_load_ids (TB iB : nat) (body : list structured_instruction) : list nat :=
  flat_map (fun instr => if load_matchb TB iB instr then [load_result instr] else []) body.

Lemma subst_loads_renamedb_primitive : forall defined rho TB iB vF src tgt,
  subst_loads_renamedb defined rho TB iB vF src tgt = true ->
  forallb fusion_primitiveb src = true /\ forallb fusion_primitiveb tgt = true.
Proof.
  intros defined rho TB iB vF src; revert defined; induction src as [|s sr IH]; intros defined tgt H;
    cbn [subst_loads_renamedb] in H.
  - destruct tgt; try discriminate; auto.
  - destruct (load_matchb TB iB s) eqn:Ematch.
    + repeat rewrite Bool.andb_true_iff in H; destruct H as [[_ _] Hrest].
      destruct (IH _ _ Hrest) as [Hps Hpt].
      assert (Hsp : fusion_primitiveb s = true) by (destruct s; cbn in Ematch; try discriminate; reflexivity).
      cbn; rewrite Hsp, Hps; auto.
    + destruct tgt as [|t tr]; [discriminate|].
      apply Bool.andb_true_iff in H as [Hstep Hrest].
      destruct (IH _ _ Hrest) as [Hps Hpt].
      unfold prim_step_renamedb in Hstep; repeat rewrite Bool.andb_true_iff in Hstep.
      destruct Hstep as [[[[Hp _] _] _] Hren].
      destruct (vector_rename_instruction rho s) as [r'|] eqn:Eren; [|discriminate].
      apply instructions_eqb_sound in Hren; injection Hren as <-.
      pose proof (renamed_primitive_kind _ _ _ Eren) as Hkind.
      cbn; rewrite Hp, Hps, <- Hkind, Hp, Hpt; auto.
Qed.

Theorem subst_loads_prefix_transport : forall src tgt defined rho iw cfg context fB fF
    EB EF mB mF bT dT iv val TB iB vF remB localB finalB remF localF finalF,
  check_execution_context iw context = Returned tt ->
  subst_loads_renamedb defined rho TB iB vF src tgt = true ->
  scoped_renamed_environment (fun id => In id defined) rho EB EF ->
  EB TB = Some bT ->
  runtime_view_layout bT = Some dT ->
  EB iB = Some (ScalarBinding (make_bits iw Index iv)) ->
  EF vF = Some val ->
  (forall loaded,
    eval_runtime_memref_load iw cfg (execution_access_context context) mB bT [make_bits iw Index iv] = Returned loaded ->
    loaded = val) ->
  views_agree (consumer_other_loads TB iB src) EB mB mF ->
  eval_instruction_prefix fB iw cfg context src EB mB = Returned (remB, (localB, finalB)) ->
  eval_instruction_prefix fF iw cfg context tgt EF mF = Returned (remF, (localF, finalF)) ->
  finalB = mB /\ finalF = mF /\
  scoped_renamed_environment (fun id => In id (fusion_result_ids src ++ defined)) rho localB localF.
Proof.
  induction src as [|s sr IH]; intros tgt defined rho iw cfg context fB fF
    EB EF mB mF bT dT iv val TB iB vF remB localB finalB remF localF finalF
    Context Hchk Agree EBT LayT EBi EFv Roundtrip Views RunB RunF;
    cbn [subst_loads_renamedb] in Hchk.
  - destruct tgt; [|discriminate].
    cbn in RunB, RunF; injection RunB as _ <- <-; injection RunF as _ <- <-; auto.
  - destruct (load_matchb TB iB s) eqn:Ematch.
    + (* Eliminated load of TB[iB] *)
      repeat rewrite Bool.andb_true_iff in Hchk; destruct Hchk as [[Hrhox Hfr] Hrest].
      apply Nat.eqb_eq in Hrhox; apply Bool.negb_true_iff in Hfr.
      destruct s; cbn [load_matchb] in Ematch; try discriminate.
      destruct indices as [|idx [|? ?]]; try discriminate.
      apply Bool.andb_true_iff in Ematch as [Ev Ei]; apply Nat.eqb_eq in Ev, Ei; subst view idx.
      cbn [load_result] in Hrhox, Hfr, Hrest.
      cbn [eval_instruction_prefix] in RunB; rewrite Context in RunB; cbn [bind_execution] in RunB.
      destruct fB as [|fB]; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context fB (eval_region_in_context fB iw cfg context)
        (LoadInstruction result TB [iB]) EB mB) as [[midB smB]|r| |r|r] eqn:StepB;
        cbn [bind_execution] in RunB; try discriminate.
      unfold eval_instruction_in_context in StepB; rewrite Context in StepB; cbn [bind_execution] in StepB.
      rewrite (lookup_runtime_view_layout _ _ _ _ EBT LayT) in StepB.
      assert (HidxB : lookup_scalars EB [iB] = Returned [make_bits iw Index iv]).
      { cbn [lookup_scalars]; rewrite EBi; reflexivity. }
      rewrite HidxB in StepB; cbn [bind_execution] in StepB.
      destruct (eval_runtime_memref_load iw cfg (execution_access_context context) mB bT [make_bits iw Index iv])
        as [loaded|r| |r|r] eqn:Eload; cbn [bind_execution] in StepB; try discriminate.
      pose proof (Roundtrip loaded eq_refl) as ->.
      destruct (bind_fresh EB result val) as [lB|r| |r|r] eqn:Bfresh; cbn [bind_execution] in StepB; try discriminate.
      injection StepB as <- <-.
      destruct (bind_fresh_shape _ _ _ _ Bfresh) as [Hnone [Hhere Hother]].
      assert (HpresB : existing_bindings_preserved EB lB).
      { intros id v' Hb; rewrite Hother; [exact Hb|intro E; subst; congruence]. }
      assert (Hagree' : scoped_renamed_environment (fun id => In id (result :: defined)) rho lB EF).
      { intros id [<-|Hin].
        - rewrite Hhere, Hrhox, EFv; reflexivity.
        - assert (Hne : id <> result) by (intro E; subst; apply memb_complete in Hin; congruence).
          rewrite Hother by exact Hne; apply Agree; exact Hin. }
      assert (Hviews' : views_agree (consumer_other_loads TB iB sr) lB mB mF).
      { eapply views_agree_preserved; [exact HpresB|].
        intros v Hv; apply Views; cbn [consumer_other_loads flat_map load_matchb]; rewrite !Nat.eqb_refl; exact Hv. }
      destruct (IH tgt (result :: defined) rho iw cfg context fB fF
        lB EF mB mF bT dT iv val TB iB vF remB localB finalB remF localF finalF
        Context Hrest Hagree' (HpresB _ _ EBT) LayT (HpresB _ _ EBi) EFv
        (fun l H => Roundtrip l (eq_trans (eq_sym Eload) H)) Hviews' RunB RunF)
        as [-> [-> AgreeEnd]].
      repeat split; intros id Hin; apply AgreeEnd.
      cbn [fusion_result_ids flat_map instruction_result_ids app] in Hin.
      destruct Hin as [<-|Hin]; [apply in_or_app; right; left; reflexivity|].
      apply in_app_or in Hin as [H1|H2]; apply in_or_app; [left; exact H1|right; right; exact H2].
    + (* Non-eliminated primitive instruction *)
      destruct tgt as [|t tr]; [discriminate|].
      apply Bool.andb_true_iff in Hchk as [Hstep Hrest].
      cbn [eval_instruction_prefix] in RunB, RunF; rewrite Context in RunB, RunF; cbn [bind_execution] in RunB, RunF.
      destruct fB as [|fB]; [discriminate|]; destruct fF as [|fF]; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context fB (eval_region_in_context fB iw cfg context) s EB mB)
        as [[midB smB]|r| |r|r] eqn:StepB; cbn [bind_execution] in RunB; try discriminate.
      destruct (eval_instruction_in_context iw cfg context fF (eval_region_in_context fF iw cfg context) t EF mF)
        as [[midF smF]|r| |r|r] eqn:StepF; cbn [bind_execution] in RunF; try discriminate.
      assert (HheadLoads : loads_agree [s] EB mB mF).
      { intros v Hv; apply Views; cbn [consumer_other_loads flat_map]; rewrite Ematch.
        apply in_or_app; left; cbn [fusion_load_views flat_map] in Hv; rewrite app_nil_r in Hv; exact Hv. }
      destruct (prim_step_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Context Hstep Agree HheadLoads StepB StepF) as [-> [-> AgreeMid]].
      pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ StepB) as HpresB.
      pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ StepF) as HpresF.
      assert (Hviews' : views_agree (consumer_other_loads TB iB sr) midB mB mF).
      { eapply views_agree_preserved; [exact HpresB|].
        intros v Hv; apply Views; cbn [consumer_other_loads flat_map]; rewrite Ematch; apply in_or_app; right; exact Hv. }
      destruct (IH tr (instruction_result_ids s ++ defined) rho iw cfg context fB fF
        midB midF mB mF bT dT iv val TB iB vF remB localB finalB remF localF finalF
        Context Hrest AgreeMid (HpresB _ _ EBT) LayT (HpresB _ _ EBi) (HpresF _ _ EFv) Roundtrip Hviews' RunB RunF)
        as [-> [-> AgreeEnd]].
      repeat split; intros id Hin; apply AgreeEnd.
      cbn [fusion_result_ids flat_map] in Hin.
      rewrite <- app_assoc in Hin; apply in_app_or in Hin as [H1|H2];
        apply in_or_app; [right; apply in_or_app; left; exact H1|].
      apply in_app_or in H2 as [H2|H3]; [left; exact H2|right; apply in_or_app; right; exact H3].
Qed.

(** ** 2. Live parameter mapping helpers (pruning & deduplication). *)

Definition infer_param_map (idsS idsF : list nat) (linkSF : nat -> nat -> bool)
    : list nat * list (nat * nat) :=
  let nS := length idsS in
  let nF := length idsF in
  fold_right
    (fun p acc =>
      let '(live, tbl) := acc in
      match nth_error idsS p with
      | Some idS =>
          match find (fun f => linkSF p f) (seq 0 nF) with
          | Some f =>
              match nth_error idsF f with
              | Some idF => (idS :: live, (idS, idF) :: tbl)
              | None => acc
              end
          | None => acc
          end
      | None => acc
      end)
    ([], []) (seq 0 nS).

Definition param_map_okb (idsS idsF : list nat) (linkSF : nat -> nat -> bool)
    (rename : nat -> nat) (liveS : list nat) : bool :=
  forallb (fun idS =>
    match find_position idS idsS, find_position (rename idS) idsF with
    | Some p, Some f => linkSF p f
    | _, _ => false
    end) liveS.

Lemma param_map_okb_sound : forall paramsS paramsF argsS argsF argumentsS argumentsF linkSF rename liveS,
  (forall p f, linkSF p f = true -> nth_error argsS p = nth_error argsF f) ->
  NoDup (map fst paramsS) ->
  NoDup (map fst paramsF) ->
  attach_arguments paramsS argsS = Returned argumentsS ->
  attach_arguments paramsF argsF = Returned argumentsF ->
  param_map_okb (map fst paramsS) (map fst paramsF) linkSF rename liveS = true ->
  forall id, In id liveS ->
    argument_environment argumentsS id <> None /\
    argument_environment argumentsS id = argument_environment argumentsF (rename id).
Proof.
  intros paramsS paramsF argsS argsF argumentsS argumentsF linkSF rename liveS
    Hlink HndS HndF HatS HatF Hok id Hin.
  unfold param_map_okb in Hok; rewrite forallb_forall in Hok; specialize (Hok id Hin).
  destruct (find_position id (map fst paramsS)) as [p|] eqn:Ep; [|discriminate].
  destruct (find_position (rename id) (map fst paramsF)) as [f|] eqn:Ef; [|discriminate].
  apply find_position_sound in Ep, Ef.
  destruct (attach_lookup _ _ _ _ _ HndS HatS Ep) as [vS [HvS HeS]].
  destruct (attach_lookup _ _ _ _ _ HndF HatF Ef) as [vF [HvF HeF]].
  rewrite (Hlink _ _ Hok) in HvS; rewrite HvF in HvS; injection HvS as <-.
  rewrite HeS, HeF; split; [discriminate|reflexivity].
Qed.

Lemma sepAB_lookup : forall argsA argsB sepAB i j,
  (forall a b, sepAB a b = true -> argument_separation (argsA ++ argsB) (a, b)) ->
  sepAB i j = true ->
  exists left right,
    argument_view (argsA ++ argsB) i = Some left /\
    argument_view (argsA ++ argsB) j = Some right /\
    view_allocation left <> view_allocation right.
Proof.
  intros argsA argsB sepAB i j Hsep Hchk; exact (Hsep i j Hchk).
Qed.

(** ** 3. Flat producer + multi-load flat consumer fusion with pruning. *)

Section FlatPrune.
Variables (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variables (keep : bool) (sigma rho : nat -> nat).
Variables (liveA liveB : list nat) (prefixA prefixB PA PB bodyA bodyB FA FB : list structured_instruction).
Variables (loA hiA stA iA TA vA loB hiB stB iB TB UB uB : nat).
Variables (paramsA paramsB : list nat).

Let live_topA := fusion_result_ids prefixA ++ liveA.
Let live_topB := fusion_result_ids prefixB ++ liveB.

Hypothesis PrimPrefixA : forallb fusion_primitiveb prefixA = true.
Hypothesis PrimPrefixB : forallb fusion_primitiveb prefixB = true.
Hypothesis LoadFreeA : fusion_load_views prefixA = [].
Hypothesis LoadFreeB : fusion_load_views prefixB = [].
Hypothesis RenamedPrefixA : prim_list_renamedb liveA sigma prefixA PA = true.
Hypothesis RenamedPrefixB : prim_list_renamedb liveB rho prefixB PB = true.
Hypothesis RenamedA : prim_list_renamedb (iA :: live_topA) sigma bodyA FA = true.
Hypothesis SubstB : subst_loads_renamedb (iB :: live_topB) rho TB iB (sigma vA) bodyB FB = true.
Hypothesis FreshIA : ~ In iA live_topA.
Hypothesis DisjIA : forall s, In s live_topA -> sigma s <> sigma iA.
Hypothesis FreshIB : ~ In iB live_topB.
Hypothesis KeepView : keep = true -> In TA live_topA.
Hypothesis ValueA : In vA (fusion_result_ids bodyA ++ iA :: live_topA).
Hypothesis OutputB : In UB live_topB.
Hypothesis OutputValue : In uB (fusion_result_ids bodyB ++ iB :: live_topB).
Hypothesis LowerA : In loA live_topA.
Hypothesis UpperA : In hiA live_topA.
Hypothesis StepA : In stA live_topA.
Hypothesis LinkIndex : rho iB = sigma iA.

Let regionA := store_region TA vA iA bodyA.
Let regionB := store_region UB uB iB bodyB.
Let regionF := store_region (rho UB) (rho uB) (sigma iA)
  (FA ++ keep_store keep (sigma TA) (sigma vA) (sigma iA) ++ FB).

Lemma flat_prune_iteration_core : forall EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU,
  (forall id, In id live_topA -> EA id <> None /\ EA id = EF (sigma id)) ->
  (forall id, In id live_topB -> EB id <> None /\ EB id = EF (rho id)) ->
  EA TA = Some bT -> EB TB = Some bT -> runtime_view_layout bT = Some dT ->
  EB UB = Some bU -> runtime_view_layout bU = Some dU ->
  loads_outside bodyA EA (view_allocation dT) (view_allocation dU) ->
  views_outside (consumer_other_loads TB iB bodyB) EB (view_allocation dT) (view_allocation dU) ->
  (forall id, id <> view_allocation dT -> allocation_agree MB0 M0 id) ->
  (forall id, id <> view_allocation dT -> allocation_agree mA M0 id) ->
  (forall id, id <> view_allocation dT -> id <> view_allocation dU -> allocation_agree mB MB0 id) ->
  (forall id, id <> view_allocation dT -> id <> view_allocation dU -> allocation_agree mF M0 id) ->
  (keep = true -> allocation_agree mF mA (view_allocation dT)) ->
  flat_loop_body iw (eval_region_in_context fuelA iw cfg context) EA iA regionA iv [] mA = Returned ([], mA') ->
  flat_loop_body iw (eval_region_in_context fuelB iw cfg context) EB iB regionB iv [] mB = Returned ([], mB') ->
  flat_loop_body iw (eval_region_in_context fuelF iw cfg context) EF (sigma iA) regionF iv [] mF = Returned ([], mF') ->
  index_cells_agree iw dT [make_bits iw Index iv] mA' mB ->
  exists stored u mF2,
    eval_runtime_memref_store iw cfg (execution_access_context context) mA bT [make_bits iw Index iv] stored = Returned mA' /\
    eval_runtime_memref_store iw cfg (execution_access_context context) mB bU [make_bits iw Index iv] u = Returned mB' /\
    eval_runtime_memref_store iw cfg (execution_access_context context) mF2 bU [make_bits iw Index iv] u = Returned mF' /\
    (forall id, id <> view_allocation dT -> mF2 id = mF id) /\
    (keep = true -> allocation_agree mA' mF2 (view_allocation dT)) /\
    (keep = false -> mF2 = mF).
Proof.
  intros EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU
    TopA TopB BoundTA BoundTB LayoutT BoundUB LayoutU LoadsA LoadsB Global
    InvA InvB InvF1 InvF3 RunA RunB RunF Cells.
  set (aT := view_allocation dT) in *; set (aU := view_allocation dU) in *.
  destruct (prim_list_renamedb_primitive _ _ _ _ RenamedA) as [PrimA PrimFA].
  destruct (subst_loads_renamedb_primitive _ _ _ _ _ _ _ SubstB) as [PrimB PrimFB].
  (* Producer iteration *)
  destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ RunA) as [EAi [BindA BodyA]].
  destruct (store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyA)
    as [rA [EA1 [mA1 [bT' [val [argsA [PrefA [ViewA [ValA [IdxA StoreA]]]]]]]]]].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimA PrefA) as MemA; subst mA1.
  destruct (bind_fresh_shape _ _ _ _ BindA) as [FreeA [HereA OtherA]].
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA) as PresA.
  assert (EA1T : EA1 TA = Some bT).
  { apply PresA; rewrite OtherA; [exact BoundTA|intro E; subst; congruence]. }
  rewrite (lookup_runtime_view_layout _ _ _ _ EA1T LayoutT) in ViewA; injection ViewA as <-.
  rewrite (bind_fresh_lookup_scalar_index iw _ _ _ _ BindA _ PresA) in IdxA; injection IdxA as <-.
  pose proof (lookup_binding_some _ _ _ ValA) as EA1v.
  (* Fused iteration *)
  destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ RunF) as [EFi [BindF BodyF]].
  destruct (store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyF)
    as [rF [EF3 [mF3 [bU' [u [argsF [PrefF [ViewF [ValF [IdxF StoreF]]]]]]]]]].
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF) as [r1 [EF1 [mF1 [PFA PRest]]]].
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest) as [r2 [EF2 [mF2 [PK PFB]]]].
  destruct (bind_fresh_shape _ _ _ _ BindF) as [FreeF [HereF OtherF]].
  assert (StartA : scoped_renamed_environment (fun id => In id (iA :: live_topA)) sigma EAi EFi).
  { eapply bind_fresh_agree_ext; [|exact FreshIA|exact DisjIA|exact BindA|exact BindF].
    intros id Hin; exact (proj2 (TopA id Hin)). }
  destruct (prim_list_transport _ _ _ _ _ _ _ _ _ _ _ mA mF _ _ _ _ _ _
    Context RenamedA StartA
    ltac:(eapply loads_outside_agree; [|exact LoadsA|exact (fun id A _ => InvA id A)|exact InvF1];
      intros id v Hb; rewrite OtherA; [exact Hb|intro E; subst; congruence])
    PrefA PFA) as [_ [MemF1 RelA]].
  subst mF1.
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PFA) as PresF1.
  assert (ValF1 : EF1 (sigma vA) = Some val) by (rewrite <- (RelA vA ValueA); exact EA1v).
  (* Kept/dropped intermediate store *)
  assert (Kept : EF2 = EF1 /\ (forall id, id <> aT -> mF2 id = mF id) /\
      (keep = true -> allocation_agree mA' mF2 aT) /\ (keep = false -> mF2 = mF)).
  { destruct keep; cbn [keep_store] in PK.
    - cbn [eval_instruction_prefix] in PK; rewrite Context in PK; cbn [bind_execution] in PK.
      destruct r1 as [|r1]; [discriminate|].
      unfold eval_instruction_in_context in PK; rewrite Context in PK; cbn [bind_execution] in PK.
      assert (InTA : In TA (fusion_result_ids bodyA ++ iA :: live_topA))
        by (apply in_or_app; right; right; apply KeepView; reflexivity).
      assert (InIA : In iA (fusion_result_ids bodyA ++ iA :: live_topA))
        by (apply in_or_app; right; left; reflexivity).
      rewrite (scoped_lookup_view _ _ _ _ _ RelA InTA) in PK.
      rewrite (scoped_lookup_binding _ _ _ _ _ RelA ValueA) in PK.
      change [sigma iA] with (map sigma [iA]) in PK.
      rewrite (scoped_lookup_scalars _ _ _ _ _ RelA ltac:(constructor; [exact InIA|constructor])) in PK.
      rewrite (lookup_runtime_view_layout _ _ _ _ EA1T LayoutT), ValA,
        (bind_fresh_lookup_scalar_index iw _ _ _ _ BindA _ PresA) in PK.
      cbn [bind_execution] in PK.
      destruct (runtime_store_agree _ _ _ mA mF _ _ _ _ _ LayoutT (allocation_agree_sym _ _ _ (InvF3 eq_refl)) StoreA)
        as [other [Other Agree]].
      rewrite Other in PK; cbn in PK; injection PK as _ <- <-.
      split; [reflexivity|]; split; [|split; [intros _; exact Agree|discriminate]].
      intros id Diff; eapply runtime_store_other; [exact LayoutT|exact Other|exact Diff].
    - cbn in PK; injection PK as _ <- <-; split; [reflexivity|]; split; [reflexivity|split; [discriminate|reflexivity]]. }
  destruct Kept as [-> [FrameK [KeepT DropT]]].
  (* Consumer iteration *)
  destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ RunB) as [EBi [BindB BodyB]].
  destruct (store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyB)
    as [rB [EB1 [mB1 [bU'' [u' [argsB [PrefB [ViewB [ValB [IdxB StoreB]]]]]]]]]].
  destruct (bind_fresh_shape _ _ _ _ BindB) as [FreeB [HereB OtherB]].
  assert (PresB0 : existing_bindings_preserved EB EBi).
  { intros id v Hb; rewrite OtherB; [exact Hb|intro E; subst; congruence]. }
  assert (PresF0 : existing_bindings_preserved EF EF1).
  { intros id v Hb; apply PresF1; rewrite OtherF; [exact Hb|intro E; subst; congruence]. }
  assert (StartB : scoped_renamed_environment (fun id => In id (iB :: live_topB)) rho EBi EF1).
  { intros id [<-|Hin].
    - rewrite HereB, LinkIndex; apply PresF1 in HereF; rewrite HereF; reflexivity.
    - assert (Hne : id <> iB) by (intro E; subst; contradiction).
      rewrite OtherB by exact Hne.
      destruct (TopB id Hin) as [Hpres Hsame]; rewrite Hsame.
      destruct (EF (rho id)) as [v|] eqn:Eef; [rewrite (PresF0 _ _ Eef); reflexivity|].
      exfalso; apply Hpres; exact Hsame. }
  assert (InvF2' : forall id, id <> aT -> id <> aU -> allocation_agree mF2 M0 id).
  { intros id Hnt Hnu; eapply allocation_agree_trans; [apply allocation_agree_eq; apply FrameK; exact Hnt|apply InvF1; assumption]. }
  assert (ViewsB : views_agree (consumer_other_loads TB iB bodyB) EBi mB mF2).
  { eapply views_outside_agree; [exact PresB0|exact LoadsB| |exact InvF2'].
    intros id Hnt Hnu; eapply allocation_agree_trans; [apply InvB; assumption|apply Global; exact Hnt]. }
  assert (Roundtrip : forall loaded,
    eval_runtime_memref_load iw cfg (execution_access_context context) mB bT [make_bits iw Index iv] = Returned loaded ->
    loaded = val).
  { intros loaded Eload; eapply runtime_store_load_roundtrip; [exact LayoutT|exact StoreA|exact Cells|exact Eload]. }
  destruct (subst_loads_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Context SubstB StartB (PresB0 _ _ BoundTB) LayoutT HereB ValF1 Roundtrip ViewsB PrefB PFB)
    as [-> [-> RelB]].
  (* Final stores *)
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB) as PresB1.
  assert (EB1U : EB1 UB = Some bU) by (apply PresB1, PresB0; exact BoundUB).
  rewrite (lookup_runtime_view_layout _ _ _ _ EB1U LayoutU) in ViewB; injection ViewB as <-.
  rewrite (bind_fresh_lookup_scalar_index iw _ _ _ _ BindB _ PresB1) in IdxB; injection IdxB as <-.
  assert (InUB : In UB (fusion_result_ids bodyB ++ iB :: live_topB)) by (apply in_or_app; right; right; exact OutputB).
  assert (InIB : In iB (fusion_result_ids bodyB ++ iB :: live_topB)) by (apply in_or_app; right; left; reflexivity).
  rewrite (scoped_lookup_view _ _ _ _ _ RelB InUB),
    (lookup_runtime_view_layout _ _ _ _ EB1U LayoutU) in ViewF; injection ViewF as <-.
  rewrite (scoped_lookup_binding _ _ _ _ _ RelB OutputValue), ValB in ValF; injection ValF as <-.
  rewrite <- LinkIndex in IdxF; change [rho iB] with (map rho [iB]) in IdxF.
  rewrite (scoped_lookup_scalars _ _ _ _ _ RelB ltac:(constructor; [exact InIB|constructor])),
    (bind_fresh_lookup_scalar_index iw _ _ _ _ BindB _ PresB1) in IdxF; injection IdxF as <-.
  exists val, u', mF2; repeat split; assumption.
Qed.

Theorem flat_prune_region : forall (inplace : bool) EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0
    valuesA valuesB valuesF finalA finalB finalF bT dT bU dU,
  (inplace = true -> keep = false /\ bU = bT /\ dU = dT) ->
  (inplace = false -> view_allocation dT <> view_allocation dU) ->
  (forall id, In id liveA -> EA0 id <> None /\ EA0 id = EF0 (sigma id)) ->
  (forall id, In id liveB -> EB0 id <> None /\ EB0 id = EF0 (rho id)) ->
  (forall id, In id paramsA -> EA0 id <> None) ->
  bound_link prefixA prefixB paramsA paramsB EA0 EB0 loA loB ->
  bound_link prefixA prefixB paramsA paramsB EA0 EB0 hiA hiB ->
  bound_link prefixA prefixB paramsA paramsB EA0 EB0 stA stB ->
  EA0 TA = Some bT -> EB0 TB = Some bT -> runtime_view_layout bT = Some dT ->
  view_offset dT = 0%Z -> view_strides dT = [1%Z] ->
  EB0 UB = Some bU -> runtime_view_layout bU = Some dU ->
  loads_outside bodyA EA0 (view_allocation dT) (view_allocation dU) ->
  views_outside (consumer_other_loads TB iB bodyB) EB0 (view_allocation dT) (view_allocation dU) ->
  byte_memory_equiv MB0 finalA ->
  eval_region_in_context fuelA iw cfg context ReturnExit []
    (flat_region prefixA loA hiA stA iA regionA) EA0 M0 = Returned (valuesA, finalA) ->
  eval_region_in_context fuelB iw cfg context ReturnExit []
    (flat_region prefixB loB hiB stB iB regionB) EB0 MB0 = Returned (valuesB, finalB) ->
  eval_region_in_context fuelF iw cfg context ReturnExit []
    (flat_region (PA ++ PB) (sigma loA) (sigma hiA) (sigma stA) (sigma iA) regionF) EF0 M0 = Returned (valuesF, finalF) ->
  if inplace || keep then byte_memory_equiv finalB finalF
  else byte_memory_equiv_outside (view_allocation dT) finalB finalF.
Proof.
  intros inplace EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU
    InplaceMode DistinctMode ParamsA ParamsB AllParamsA LinkLo LinkHi LinkSt
    BoundTA BoundTB LayoutT OffsetT StridesT BoundUB LayoutU LoadsA LoadsB EquivB RunA RunB RunF.
  set (aT := view_allocation dT) in *; set (aU := view_allocation dU) in *.
  destruct (prim_list_renamedb_primitive _ _ _ _ RenamedPrefixA) as [_ PrimPA].
  destruct (prim_list_renamedb_primitive _ _ _ _ RenamedPrefixB) as [_ PrimPB].
  destruct (prim_list_renamedb_primitive _ _ _ _ RenamedA) as [PrimA _].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
    as [rA [EA [mA0 [loV [hiV [stV [PrefA [LoA [HiA [StA LoopA]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunB)
    as [rB [EB [mB0 [loB' [hiB' [stB' [PrefB [LoB [HiB [StB LoopB]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunF)
    as [rF [EF [mF0 [loF [hiF [stF [PrefF [LoF [HiF [StF LoopF]]]]]]]]]].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA) as ->.
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB) as ->.
  assert (PrimPAB : forallb fusion_primitiveb (PA ++ PB) = true) by (rewrite forallb_app, PrimPA, PrimPB; reflexivity).
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPAB PrefF) as ->.
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF) as [r1 [EFa [mFa [PPA PPB]]]].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPA PPA) as ->.
  (* Prefix transport *)
  destruct (prim_list_transport _ _ _ _ _ _ _ _ _ _ _ M0 M0 _ _ _ _ _ _ Context RenamedPrefixA
    (fun id H => proj2 (ParamsA id H))
    ltac:(intros v Hv; rewrite LoadFreeA in Hv; contradiction) PrefA PPA) as [_ [_ RelA1]].
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PPB) as PresFb.
  assert (StartB0 : scoped_renamed_environment (fun id => In id liveB) rho EB0 EFa).
  { intros id Hin; destruct (ParamsB id Hin) as [Hpres Hsame].
    destruct (EB0 id) as [v|] eqn:Eeb; [|contradiction].
    rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PPA _ _ (eq_sym Hsame)); reflexivity. }
  destruct (prim_list_transport _ _ _ _ _ _ _ _ _ _ _ MB0 M0 _ _ _ _ _ _ Context RenamedPrefixB
    StartB0 ltac:(intros v Hv; rewrite LoadFreeB in Hv; contradiction) PrefB PPB) as [_ [_ RelB1]].
  assert (TopA : forall id, In id live_topA -> EA id <> None /\ EA id = EF (sigma id)).
  { intros id Hin; assert (Hpres : EA id <> None).
    { apply in_app_or in Hin as [Hres|Hpar].
      - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Hres).
      - destruct (EA0 id) as [v|] eqn:Eea; [|exfalso; exact (proj1 (ParamsA id Hpar) Eea)].
        rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Eea); discriminate. }
    split; [exact Hpres|]; rewrite (RelA1 id Hin).
    destruct (EFa (sigma id)) as [v|] eqn:Efa; [|rewrite <- (RelA1 id Hin) in Efa; contradiction].
    rewrite (PresFb _ _ Efa); reflexivity. }
  assert (TopB : forall id, In id live_topB -> EB id <> None /\ EB id = EF (rho id)).
  { intros id Hin; split; [|exact (RelB1 id Hin)].
    apply in_app_or in Hin as [Hres|Hpar].
    - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Hres).
    - destruct (EB0 id) as [v|] eqn:Eeb; [|exfalso; exact (proj1 (ParamsB id Hpar) Eeb)].
      rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ Eeb); discriminate. }
  (* Loop bounds *)
  assert (SameLookupF : forall id, In id live_topA -> lookup_scalar EF (sigma id) = lookup_scalar EA id).
  { intros id Hin; unfold lookup_scalar; rewrite (proj2 (TopA id Hin)); reflexivity. }
  rewrite (SameLookupF _ LowerA), LoA in LoF; injection LoF as <-.
  rewrite (SameLookupF _ UpperA), HiA in HiF; injection HiF as <-.
  rewrite (SameLookupF _ StepA), StA in StF; injection StF as <-.
  assert (SameLookupB : forall a b, bound_link prefixA prefixB paramsA paramsB EA0 EB0 a b -> lookup_scalar EB b = lookup_scalar EA a).
  { intros a b Hlnk; unfold lookup_scalar; rewrite (bound_link_value iw cfg context prefixA prefixB paramsA paramsB _ _ _ _ _ _ _ _ _ _ _ _ _ _ AllParamsA Hlnk PrefA PrefB); reflexivity. }
  rewrite (SameLookupB _ _ LinkLo), LoA in LoB; injection LoB as <-.
  rewrite (SameLookupB _ _ LinkHi), HiA in HiB; injection HiB as <-.
  rewrite (SameLookupB _ _ LinkSt), StA in StB; injection StB as <-.
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopA) as [StepPos [StartRange RunLoopA]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopB) as [_ [_ RunLoopB]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopF) as [_ [_ RunLoopF]].
  set (start := loop_value iw loV) in *; set (upper := loop_value iw hiV) in *; set (step := loop_value iw stV) in *.
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopA) as [_ [n [sA [FirstA [LastA LA]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopB) as [_ [nB [sB [FirstB [LastB LB]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopF) as [_ [nF [sF [FirstF [LastF LF]]]]].
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ LA LB) as <-.
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ LA LF) as <-.
  assert (Range : forall k, (k < n)%nat -> signed_index_range iw (start + Z.of_nat k * step)%Z).
  { intros [|k] Hk; [replace (start + Z.of_nat 0 * step)%Z with start by lia; exact StartRange|].
    exact (loop_run_next _ _ _ _ _ _ _ LA k ltac:(lia)). }
  assert (EAT : EA TA = Some bT) by (apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA); exact BoundTA).
  assert (EBT : EB TB = Some bT) by (apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB); exact BoundTB).
  assert (EBU : EB UB = Some bU) by (apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB); exact BoundUB).
  assert (StoresA : forall k, (k < n)%nat -> exists stored,
    eval_runtime_memref_store iw cfg (execution_access_context context) (sA k) bT
      [make_bits iw Index (start + Z.of_nat k * step)%Z] stored = Returned (sA (S k))).
  { intros k Hk; destruct (loop_run_steps _ _ _ _ _ _ _ LA k Hk) as [_ Step].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ Step) as [EAi [BindA BodyA]].
    destruct (store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyA)
      as [rA' [EA1 [mA1 [bT' [val [argsA [PrefBody [ViewA [_ [IdxA StoreA]]]]]]]]]].
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimA PrefBody) as ->.
    destruct (bind_fresh_shape _ _ _ _ BindA) as [FreeA [_ OtherA]].
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefBody) as Pres1.
    assert (EA1T : EA1 TA = Some bT) by (apply Pres1; rewrite OtherA; [exact EAT|intro E; subst; congruence]).
    rewrite (lookup_runtime_view_layout _ _ _ _ EA1T LayoutT) in ViewA; injection ViewA as <-.
    rewrite (bind_fresh_lookup_scalar_index iw _ _ _ _ BindA _ Pres1) in IdxA; injection IdxA as <-.
    exists val; exact StoreA. }
  assert (OffsetA : forall k, (k < n)%nat ->
    resolve_memref_access iw dT [make_bits iw Index (start + Z.of_nat k * step)%Z] =
    Returned (Z.of_nat (storage_bytes (view_element dT)) * normalize_bits iw Index (start + Z.of_nat k * step)%Z)%Z).
  { intros k Hk; destruct (StoresA k Hk) as [stored Store].
    destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store) as [off [_ [_ [_ [Off _]]]]].
    rewrite Off; f_equal; exact (successful_direct_iteration_offset _ _ _ _ OffsetT StridesT Off). }
  assert (FrameA : forall k, (k < n)%nat -> forall id, id <> aT -> sA (S k) id = sA k id).
  { intros k Hk id Diff; destruct (StoresA k Hk) as [stored Store].
    exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Diff). }
  assert (PresentA : forall k, (k < n)%nat -> sA (S k) aT <> None).
  { intros k Hk; destruct (StoresA k Hk) as [stored Store].
    destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store) as [o [a [ty [bits [R [M [V [T [W Fin]]]]]]]]].
    rewrite Fin; unfold aT; rewrite replace_allocation_same; discriminate. }
  assert (CellsA : forall j m, (j < n)%nat -> (S j <= m <= n)%nat ->
    index_cells_agree iw dT [make_bits iw Index (start + Z.of_nat j * step)%Z] (sA (S j)) (sA m)).
  { intros j m Hj Hm; induction m as [|m IH]; [lia|].
    destruct (Nat.eq_dec (S m) (S j)) as [Same|Diff].
    - rewrite Same; apply index_cells_agree_allocation; [exact (PresentA j Hj)|apply allocation_agree_refl].
    - eapply index_cells_agree_trans; [apply IH; lia|].
      destruct (StoresA m ltac:(lia)) as [stored Store].
      eapply runtime_store_disjoint_cells; [exact LayoutT|exact Store|exact (OffsetA j Hj)|exact (OffsetA m ltac:(lia))|].
      assert (Hdist : normalize_bits iw Index (start + Z.of_nat j * step)%Z <>
                      normalize_bits iw Index (start + Z.of_nat m * step)%Z).
      { intro E; apply normalize_index_injective in E; [nia|apply Range; exact Hj|apply Range; lia]. }
      pose proof (storage_bytes_positive (view_element dT)) as Hpos.
      destruct (Z.lt_total (normalize_bits iw Index (start + Z.of_nat j * step)%Z)
                           (normalize_bits iw Index (start + Z.of_nat m * step)%Z))
        as [L|[E|R]]; [right; nia|contradiction|left; nia]. }
  assert (OutsideA : forall k, (k <= n)%nat -> forall id, id <> aT -> allocation_agree (sA k) M0 id).
  { induction k as [|k IH]; intros Hk id Diff; [rewrite FirstA; apply allocation_agree_refl|].
    eapply allocation_agree_trans; [apply allocation_agree_eq; apply FrameA; [lia|exact Diff]|apply IH; [lia|exact Diff]]. }
  assert (Global : forall id, id <> aT -> allocation_agree MB0 M0 id).
  { intros id Diff; eapply allocation_agree_trans; [exact (EquivB id)|rewrite <- LastA; apply OutsideA; [lia|exact Diff]]. }
  assert (LoadsA' : loads_outside bodyA EA aT aU)
    by (eapply loads_outside_preserved; [eapply prefix_preserves; exact PrefA|exact LoadsA]).
  assert (LoadsB' : views_outside (consumer_other_loads TB iB bodyB) EB aT aU)
    by (eapply views_outside_preserved; [eapply prefix_preserves; exact PrefB|exact LoadsB]).
  destruct inplace.
  - (* In-place mode: U = T, keep = false *)
    destruct (InplaceMode eq_refl) as [Hdrop [HbU HdU]].
    subst bU dU; unfold aU in *; clear aU.
    set (cell := fun j address =>
      (Z.of_nat (storage_bytes (view_element dT)) * normalize_bits iw Index (start + Z.of_nat j * step)%Z <= address <
       Z.of_nat (storage_bytes (view_element dT)) * normalize_bits iw Index (start + Z.of_nat j * step)%Z +
       Z.of_nat (storage_bytes (view_element dT)))%Z).
    set (pending := fun k address => exists j, (k <= j < n)%nat /\ cell j address).
    assert (InvInplace : forall k, (k <= n)%nat ->
      (forall id, id <> aT -> allocation_agree (sB k) MB0 id) /\
      (forall id, id <> aT -> allocation_agree (sF k) M0 id) /\
      allocation_agree_except (sB k) (sF k) aT (pending k) /\
      (forall j, (k <= j < n)%nat ->
        index_cells_agree iw dT [make_bits iw Index (start + Z.of_nat j * step)%Z] (sA (S j)) (sB k))).
    { induction k as [|k IH]; intros Hk.
      - rewrite FirstB, FirstF; repeat split; try (intros; apply allocation_agree_refl).
        + (* sB 0 = MB0 ≡ finalA = sA n agrees with sA 0 = M0 outside pending 0 *)
          assert (Hacc : forall m, (m <= n)%nat ->
            allocation_agree_except (sA m) M0 aT (fun addr => exists j, (j < m)%nat /\ cell j addr)).
          { induction m as [|m IHm]; intros Hm.
            - rewrite FirstA; apply allocation_agree_except_of_agree; apply allocation_agree_refl.
            - destruct (StoresA m ltac:(lia)) as [st Store].
              pose proof (OffsetA m ltac:(lia)) as Hoff.
              eapply allocation_agree_except_weaken.
              2:{ eapply runtime_store_one_except; [exact LayoutT|exact Store|exact Hoff|apply IHm; lia]. }
              intros addr [[j [Hj Hc]]|Hrng]; [exists j; split; [lia|exact Hc]|exists m; split; [lia|exact Hrng]]. }
          eapply allocation_agree_except_weaken.
          2:{ eapply allocation_agree_except_trans;
                [apply (allocation_agree_except_of_agree _ _ _ (fun _ => False)); exact (EquivB aT)|].
              rewrite <- LastA; apply Hacc; lia. }
          intros addr [[]|[j [Hj Hc]]]; exists j; split; [lia|exact Hc].
        + intros j Hj.
          eapply index_cells_agree_trans; [apply (CellsA j n); lia|].
          assert (PresentN : sA n aT <> None).
          { destruct (CellsA j n ltac:(lia) ltac:(lia) _ (OffsetA j ltac:(lia))) as [_ [b [_ [Hb _]]]].
            unfold aT; rewrite Hb; discriminate. }
          apply index_cells_agree_allocation; [exact PresentN|rewrite LastA; apply allocation_agree_sym; exact (EquivB aT)].
      - destruct (IH ltac:(lia)) as [InvBk [InvFk [Exk Cellsk]]].
        destruct (loop_run_steps _ _ _ _ _ _ _ LA k ltac:(lia)) as [_ StepA'].
        destruct (loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia)) as [_ StepB'].
        destruct (loop_run_steps _ _ _ _ _ _ _ LF k ltac:(lia)) as [_ StepF'].
        destruct (flat_prune_iteration_core EA EB EF _ _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bT dT
          TopA TopB EAT EBT LayoutT EBU LayoutT LoadsA' LoadsB' Global
          (OutsideA k ltac:(lia))
          (fun id H _ => InvBk id H) (fun id H _ => InvFk id H)
          ltac:(rewrite Hdrop; discriminate) StepA' StepB' StepF' (Cellsk k ltac:(lia)))
          as [_ [u [mF2 [_ [StoreB [StoreF [_ [_ DropF]]]]]]]].
        rewrite (DropF Hdrop) in StoreF.
        pose proof (OffsetA k ltac:(lia)) as Hoffk.
        repeat split.
        + intros id Diff; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreB Diff)|apply InvBk; exact Diff].
        + intros id Diff; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreF Diff)|apply InvFk; exact Diff].
        + eapply allocation_agree_except_weaken.
          2:{ eapply runtime_store_same_except; [exact LayoutT|exact StoreB|exact StoreF|exact Hoffk|exact Exk]. }
          intros addr [[j [Hj Hc]] Hnot].
          destruct (Nat.eq_dec j k) as [->|Hne]; [contradiction|exists j; split; [lia|exact Hc]].
        + intros j Hj; eapply index_cells_agree_trans; [apply Cellsk; lia|].
          eapply runtime_store_disjoint_cells; [exact LayoutT|exact StoreB|exact (OffsetA j ltac:(lia))|exact Hoffk|].
          assert (Hdist : normalize_bits iw Index (start + Z.of_nat j * step)%Z <>
                          normalize_bits iw Index (start + Z.of_nat k * step)%Z).
          { intro E; apply normalize_index_injective in E; [nia|apply Range; lia|apply Range; lia]. }
          pose proof (storage_bytes_positive (view_element dT)) as Hpos.
          destruct (Z.lt_total (normalize_bits iw Index (start + Z.of_nat j * step)%Z)
                               (normalize_bits iw Index (start + Z.of_nat k * step)%Z))
            as [L|[E|R]]; [right; nia|contradiction|left; nia]. }
    destruct (InvInplace n (le_n n)) as [InvBn [InvFn [Exn _]]].
    rewrite LastB, LastF in *; cbn; intros id.
    destruct (Nat.eq_dec id aT) as [->|Diff].
    + eapply allocation_agree_of_except; [|exact Exn]; intros addr [j [Hj _]]; lia.
    + eapply allocation_agree_trans; [apply InvBn; exact Diff|].
      eapply allocation_agree_trans; [apply Global; exact Diff|apply allocation_agree_sym; apply InvFn; exact Diff].
  - (* Disjoint mode: aT <> aU, keep = true or false *)
    pose proof (DistinctMode eq_refl) as DistinctTU.
    assert (InvDisj : forall k, (k <= n)%nat -> fusion_invariant keep aT aU M0 MB0 (sA k) (sB k) (sF k)).
    { induction k as [|k IH]; intros Hk.
      - rewrite FirstA, FirstB, FirstF; repeat split; try (intros; apply allocation_agree_refl).
        apply allocation_agree_sym; apply Global; intro E; apply DistinctTU; symmetry; exact E.
      - destruct (IH ltac:(lia)) as [InvAk [InvBk [InvF1k [InvF2k InvF3k]]]].
        destruct (loop_run_steps _ _ _ _ _ _ _ LA k ltac:(lia)) as [_ StepA'].
        destruct (loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia)) as [_ StepB'].
        destruct (loop_run_steps _ _ _ _ _ _ _ LF k ltac:(lia)) as [_ StepF'].
        assert (Cells : index_cells_agree iw dT [make_bits iw Index (start + Z.of_nat k * step)%Z] (sA (S k)) (sB k)).
        { eapply index_cells_agree_trans; [apply (CellsA k n); lia|].
          assert (PresentN : sA n aT <> None).
          { destruct (CellsA k n ltac:(lia) ltac:(lia) _ (OffsetA k ltac:(lia))) as [_ [b [_ [Hb _]]]].
            unfold aT; rewrite Hb; discriminate. }
          eapply index_cells_agree_trans; [apply index_cells_agree_allocation; [exact PresentN|rewrite LastA; apply allocation_agree_sym; exact (EquivB aT)]|].
          apply index_cells_agree_allocation.
          - intro Missing; change (view_allocation dT) with aT in Missing; pose proof (EquivB aT) as E; unfold allocation_agree in E.
            rewrite Missing, <- LastA in E; destruct (sA n aT); [exact E|exact (PresentN eq_refl)].
          - apply allocation_agree_sym; apply InvBk; exact DistinctTU. }
        destruct (flat_prune_iteration_core EA EB EF _ _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bU dU
          TopA TopB EAT EBT LayoutT EBU LayoutU LoadsA' LoadsB' Global
          InvAk (fun id _ H => InvBk id H) InvF1k InvF3k StepA' StepB' StepF' Cells)
          as [stored [u [mF2 [StoreA [StoreB [StoreF [FrameK [KeepT _]]]]]]]].
        assert (AgreeU : allocation_agree (sB k) mF2 aU).
        { eapply allocation_agree_trans; [apply allocation_agree_sym; exact InvF2k|].
          apply allocation_agree_eq; symmetry; apply FrameK; intro E; apply DistinctTU; symmetry; exact E. }
        destruct (runtime_store_agree _ _ _ _ _ _ _ _ _ _ LayoutU AgreeU StoreB) as [other [Other AgreeU']].
        rewrite StoreF in Other; injection Other as <-.
        repeat split.
        + intros id Diff; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreA Diff)|apply InvAk; exact Diff].
        + intros id Diff; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreB Diff)|apply InvBk; exact Diff].
        + intros id Hnt Hnu; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreF Hnu)|].
          eapply allocation_agree_trans; [apply allocation_agree_eq; apply FrameK; exact Hnt|apply InvF1k; assumption].
        + apply allocation_agree_sym; exact AgreeU'.
        + intros Hk'; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreF DistinctTU)|].
          apply allocation_agree_sym; apply KeepT; exact Hk'. }
    destruct (InvDisj n (le_n n)) as [_ [InvBn [InvF1n [InvF2n InvF3n]]]].
    rewrite LastB, LastF in *; cbn; destruct keep.
    + intros id; destruct (Nat.eq_dec id aT) as [->|NotT].
      * eapply allocation_agree_trans; [apply InvBn; exact DistinctTU|].
        eapply allocation_agree_trans; [exact (EquivB aT)|rewrite <- LastA; apply allocation_agree_sym; exact (InvF3n eq_refl)].
      * destruct (Nat.eq_dec id aU) as [->|NotU]; [apply allocation_agree_sym; exact InvF2n|].
        eapply allocation_agree_trans; [apply InvBn; exact NotU|].
        eapply allocation_agree_trans; [apply Global; exact NotT|apply allocation_agree_sym; apply InvF1n; assumption].
    + intros id NotT; destruct (Nat.eq_dec id aU) as [->|NotU]; [apply allocation_agree_sym; exact InvF2n|].
      eapply allocation_agree_trans; [apply InvBn; exact NotU|].
      eapply allocation_agree_trans; [apply Global; exact NotT|apply allocation_agree_sym; apply InvF1n; assumption].
Qed.
End FlatPrune.

Record same_index_prune_flat_plan := {
  spfp_A : store_loop; spfp_B : store_loop; spfp_F : store_loop;
  spfp_TB : nat; spfp_positionT : nat; spfp_positionTB : nat; spfp_positionU : nat;
  spfp_PA : list structured_instruction; spfp_PB : list structured_instruction;
  spfp_FA : list structured_instruction; spfp_K : list structured_instruction;
  spfp_FB : list structured_instruction;
  spfp_liveA : list nat; spfp_liveB : list nat;
  spfp_sigma : list (nat * nat); spfp_rho : list (nat * nat);
}.

Definition same_index_prune_flat_extract (paramsA : list (nat * runtime_type)) bodyA
    (paramsB : list (nat * runtime_type)) bodyB (paramsF : list (nat * runtime_type)) bodyF
    (linked linkAF linkBF : nat -> nat -> bool) (keep : bool) : option same_index_prune_flat_plan :=
  match describe_store_loop bodyA, describe_store_loop bodyB, describe_store_loop bodyF with
  | Some A, Some B, Some F =>
      let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
      match find_position (sl_view A) idsA with
      | Some pT =>
          match find (fun q => linked pT q) (seq 0 (length idsB)) with
          | Some qT =>
              match nth_error idsB qT, find_position (sl_view B) idsB with
              | Some TB, Some qU =>
                  let PA := firstn (length (sl_prefix A)) (sl_prefix F) in
                  let PB := skipn (length (sl_prefix A)) (sl_prefix F) in
                  let FA := firstn (length (sl_body A)) (sl_body F) in
                  let R1 := skipn (length (sl_body A)) (sl_body F) in
                  let K := firstn (if keep then 1 else 0) R1 in
                  let FB := skipn (if keep then 1 else 0) R1 in
                  let '(liveA, mapA) := infer_param_map idsA idsF linkAF in
                  let '(liveB, mapB) := infer_param_map idsB idsF linkBF in
                  let otherB := consumer_other_instrs TB (sl_induction B) (sl_body B) in
                  let elimB := consumer_t_load_ids TB (sl_induction B) (sl_body B) in
                  let sigma :=
                    mapA ++
                    combine (list_ids (sl_prefix A)) (list_ids PA) ++
                    combine [sl_lower A; sl_upper A; sl_step A; sl_induction A]
                            [sl_lower F; sl_upper F; sl_step F; sl_induction F] ++
                    combine (list_ids (sl_body A)) (list_ids FA) in
                  let rho :=
                    [(sl_induction B, sl_induction F)] ++
                    map (fun x => (x, rename_of sigma (sl_value A))) elimB ++
                    mapB ++
                    combine (list_ids (sl_prefix B)) (list_ids PB) ++
                    combine (list_ids otherB) (list_ids FB) in
                  Some {| spfp_A := A; spfp_B := B; spfp_F := F; spfp_TB := TB;
                          spfp_positionT := pT; spfp_positionTB := qT; spfp_positionU := qU;
                          spfp_PA := PA; spfp_PB := PB; spfp_FA := FA; spfp_K := K; spfp_FB := FB;
                          spfp_liveA := liveA; spfp_liveB := liveB;
                          spfp_sigma := sigma; spfp_rho := rho |}
              | _, _ => None
              end
          | None => None
          end
      | None => None
      end
  | _, _, _ => None
  end.

Definition same_index_prune_flat_checkb (paramsA paramsB paramsF : list (nat * runtime_type))
    (sepAB linked linkAF linkBF : nat -> nat -> bool) (keep inplace : bool)
    (plan : same_index_prune_flat_plan) : bool :=
  let A := spfp_A plan in let B := spfp_B plan in let F := spfp_F plan in
  let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
  let sigma := rename_of (spfp_sigma plan) in let rho := rename_of (spfp_rho plan) in
  let liveA := spfp_liveA plan in let liveB := spfp_liveB plan in
  let live_topA := fusion_result_ids (sl_prefix A) ++ liveA in
  let live_topB := fusion_result_ids (sl_prefix B) ++ liveB in
  (forallb fusion_primitiveb (sl_prefix A)) &&
  (forallb fusion_primitiveb (sl_prefix B)) &&
  (nat_list_eqb (fusion_load_views (sl_prefix A)) []) &&
  (nat_list_eqb (fusion_load_views (sl_prefix B)) []) &&
  (param_map_okb idsA idsF linkAF sigma liveA) &&
  (param_map_okb idsB idsF linkBF rho liveB) &&
  (prim_list_renamedb liveA sigma (sl_prefix A) (spfp_PA plan)) &&
  (prim_list_renamedb liveB rho (sl_prefix B) (spfp_PB plan)) &&
  (prim_list_renamedb (sl_induction A :: live_topA) sigma (sl_body A) (spfp_FA plan)) &&
  (subst_loads_renamedb (sl_induction B :: live_topB) rho (spfp_TB plan) (sl_induction B)
     (sigma (sl_value A)) (sl_body B) (spfp_FB plan)) &&
  (negb (memb (sl_induction A) live_topA)) &&
  (forallb (fun s => negb (Nat.eqb (sigma s) (sigma (sl_induction A)))) live_topA) &&
  (negb (memb (sl_induction B) live_topB)) &&
  (instructions_eqb (spfp_K plan) (keep_store keep (sigma (sl_view A)) (sigma (sl_value A)) (sigma (sl_induction A)))) &&
  (negb keep || memb (sl_view A) live_topA) &&
  (memb (sl_value A) (fusion_result_ids (sl_body A) ++ sl_induction A :: live_topA)) &&
  (memb (sl_view B) live_topB) &&
  (memb (sl_value B) (fusion_result_ids (sl_body B) ++ sl_induction B :: live_topB)) &&
  (memb (sl_lower A) live_topA) &&
  (memb (sl_upper A) live_topA) &&
  (memb (sl_step A) live_topA) &&
  (Nat.eqb (sl_lower F) (sigma (sl_lower A))) &&
  (Nat.eqb (sl_upper F) (sigma (sl_upper A))) &&
  (Nat.eqb (sl_step F) (sigma (sl_step A))) &&
  (Nat.eqb (sl_induction F) (sigma (sl_induction A))) &&
  (Nat.eqb (sl_view F) (rho (sl_view B))) &&
  (Nat.eqb (sl_value F) (rho (sl_value B))) &&
  (Nat.eqb (rho (sl_induction B)) (sigma (sl_induction A))) &&
  (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_lower A) (sl_lower B)) &&
  (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_upper A) (sl_upper B)) &&
  (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_step A) (sl_step B)) &&
  (rank_one_positionb paramsA (sl_view A) (spfp_positionT plan)) &&
  (linked (spfp_positionT plan) (spfp_positionTB plan)) &&
  (option_nat_eqb (nth_error idsA (spfp_positionT plan)) (Some (sl_view A))) &&
  (option_nat_eqb (nth_error idsB (spfp_positionTB plan)) (Some (spfp_TB plan))) &&
  (option_nat_eqb (nth_error idsB (spfp_positionU plan)) (Some (sl_view B))) &&
  (if inplace then negb keep && Nat.eqb (spfp_positionTB plan) (spfp_positionU plan)
   else sepAB (spfp_positionT plan) (length idsA + spfp_positionU plan)) &&
  (forallb (fun view =>
    match find_position view idsA with
    | Some p => sepAB p (spfp_positionT plan) &&
                (if inplace then true else sepAB p (length idsA + spfp_positionU plan))
    | None => false
    end) (fusion_load_views (sl_body A))) &&
  (forallb (fun view =>
    match find_position view idsB with
    | Some q => sepAB (length idsA + q) (spfp_positionT plan) &&
                (if inplace then true else sepAB (length idsA + q) (length idsA + spfp_positionU plan))
    | None => false
    end) (consumer_other_loads (spfp_TB plan) (sl_induction B) (sl_body B))).

Definition same_index_prune_flat_check paramsA bodyA paramsB bodyB paramsF bodyF
    sepAB linked linkAF linkBF keep inplace : option same_index_prune_flat_plan :=
  match same_index_prune_flat_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF keep with
  | Some plan =>
      if same_index_prune_flat_checkb paramsA paramsB paramsF sepAB linked linkAF linkBF keep inplace plan
      then Some plan else None
  | None => None
  end.

Theorem same_index_prune_flat_kernel_fusion :
  forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA
         (sepAB linked linkAF linkBF : nat -> nat -> bool) (keep inplace : bool) plan
         argsA argsB argsF argumentsA argumentsB argumentsF entries
         fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF,
    check_execution_context iw context = Returned tt ->
    same_index_prune_flat_check paramsA bodyA paramsB bodyB paramsF bodyF
      sepAB linked linkAF linkBF keep inplace = Some plan ->
    (forall p q, linked p q = true -> nth_error argsA p = nth_error argsB q) ->
    (forall p f, linkAF p f = true -> nth_error argsA p = nth_error argsF f) ->
    (forall q f, linkBF q f = true -> nth_error argsB q = nth_error argsF f) ->
    (forall i j, sepAB i j = true -> argument_separation (argsA ++ argsB) (i, j)) ->
    NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
    attach_arguments paramsA argsA = Returned argumentsA ->
    attach_arguments paramsB argsB = Returned argumentsB ->
    attach_arguments paramsF argsF = Returned argumentsF ->
    input_contract_valid iw cfg (map snd paramsA) schemaA argsA entries ->
    byte_memory_equiv MB0 finalA ->
    eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0 = Returned (vA, finalA) ->
    eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0 = Returned (vB, finalB) ->
    eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0 = Returned (vF, finalF) ->
    exists view, argument_view argsA (spfp_positionT plan) = Some view /\
      (if inplace || keep then byte_memory_equiv finalB finalF
       else byte_memory_equiv_outside (view_allocation view) finalB finalF).
Proof.
  intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA
    sepAB linked linkAF linkBF keep inplace plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries
    fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF
    Context Check Linked LinkAF LinkBF SepAB IdsA IdsB IdsF
    AttachA AttachB AttachF ContractA EquivB RunA RunB RunF.
  unfold same_index_prune_flat_check in Check.
  destruct (same_index_prune_flat_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF keep)
    as [found|] eqn:Extract; [|discriminate].
  destruct (same_index_prune_flat_checkb paramsA paramsB paramsF sepAB linked linkAF linkBF keep inplace found)
    eqn:Valid; [|discriminate].
  injection Check as ->.
  assert (ExtProps :
    describe_store_loop bodyA = Some (spfp_A plan) /\
    describe_store_loop bodyB = Some (spfp_B plan) /\
    describe_store_loop bodyF = Some (spfp_F plan) /\
    sl_prefix (spfp_F plan) = spfp_PA plan ++ spfp_PB plan /\
    sl_body (spfp_F plan) = spfp_FA plan ++ spfp_K plan ++ spfp_FB plan).
  { unfold same_index_prune_flat_extract in Extract.
    destruct (describe_store_loop bodyA) as [A|]; [|discriminate].
    destruct (describe_store_loop bodyB) as [B|]; [|discriminate].
    destruct (describe_store_loop bodyF) as [F|]; [|discriminate].
    destruct (find_position (sl_view A) (map fst paramsA)) as [pT|]; [|discriminate].
    destruct (find (fun q => linked pT q) (seq 0 (length (map fst paramsB)))) as [qT|]; [|discriminate].
    destruct (nth_error (map fst paramsB) qT) as [TB|]; [|discriminate].
    destruct (find_position (sl_view B) (map fst paramsB)) as [qU|]; [|discriminate].
    destruct (infer_param_map (map fst paramsA) (map fst paramsF) linkAF) as [liveA mapA].
    destruct (infer_param_map (map fst paramsB) (map fst paramsF) linkBF) as [liveB mapB].
    injection Extract as <-; cbn.
    repeat split; [symmetry; apply firstn_skipn|rewrite firstn_skipn; symmetry; apply firstn_skipn]. }
  destruct ExtProps as [DescA [DescB [DescF [ShapeP ShapeF]]]].
  apply describe_store_loop_sound in DescA, DescB, DescF.
  unfold same_index_prune_flat_checkb in Valid; cbv beta zeta in Valid.
  repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[PrimPrefixA PrimPrefixB] LoadFreeA] LoadFreeB] MapAOk] MapBOk] RenamedPrefixA] RenamedPrefixB] RenamedA] SubstB] FreshIA] DisjIA] FreshIB] KeepShape] KeepView] ValueA] OutputB] OutputValue] LowerA] UpperA] StepA] LowerF] UpperF] StepF] InductionF] ViewF] ValueF] LinkIndex] LinkLo] LinkHi] LinkSt] RankT] LinkT] PosT] PosTB] PosU] ModeSep] SepLoadsA] SepLoadsB].
  apply nat_list_eqb_spec in LoadFreeA, LoadFreeB.
  apply Nat.eqb_eq in LowerF, UpperF, StepF, InductionF, ViewF, ValueF, LinkIndex.
  apply instructions_eqb_sound in KeepShape.
  apply Bool.negb_true_iff in FreshIA, FreshIB.
  apply memb_sound in ValueA, OutputB, OutputValue, LowerA, UpperA, StepA.
  apply option_nat_eqb_sound in PosT, PosTB, PosU.
  set (A := spfp_A plan) in *; set (B := spfp_B plan) in *; set (F := spfp_F plan) in *.
  set (TB := spfp_TB plan) in *; set (pT := spfp_positionT plan) in *; set (qT := spfp_positionTB plan) in *; set (qU := spfp_positionU plan) in *.
  set (liveA := spfp_liveA plan) in *; set (liveB := spfp_liveB plan) in *.
  set (sigma := rename_of (spfp_sigma plan)) in *; set (rho := rename_of (spfp_rho plan)) in *.
  set (EA0 := argument_environment argumentsA); set (EB0 := argument_environment argumentsB); set (EF0 := argument_environment argumentsF).
  pose proof (attach_length _ _ _ AttachA) as LengthA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkAF IdsA IdsF AttachA AttachF MapAOk) as ParamsA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkBF IdsB IdsF AttachB AttachF MapBOk) as ParamsB.
  assert (AllParamsA : forall id, In id (map fst paramsA) -> EA0 id <> None).
  { intros id Hin; apply In_nth_error in Hin as [p Hp].
    destruct (attach_lookup _ _ _ _ _ IdsA AttachA Hp) as [v [_ He]]; unfold EA0; rewrite He; discriminate. }
  destruct (attach_lookup _ _ _ _ _ IdsA AttachA PosT) as [bT [ValueT EnvT]].
  destruct (attach_lookup _ _ _ _ _ IdsB AttachB PosTB) as [bT' [ValueTB EnvTB]].
  rewrite <- (Linked _ _ LinkT), ValueT in ValueTB; injection ValueTB as <-.
  destruct (attach_lookup _ _ _ _ _ IdsB AttachB PosU) as [bU [ValueU EnvU]].
  unfold rank_one_positionb in RankT.
  destruct (find_iteration_view paramsA (sl_view A)) as [[[found width] extent]|] eqn:View; [|discriminate].
  apply Nat.eqb_eq in RankT; subst found.
  destruct (find_iteration_view_sound _ _ _ _ _ View) as [ty [ParamTy Shape]].
  assert (Signature : nth_error (map snd paramsA) pT = Some ty) by (rewrite nth_error_map, ParamTy; reflexivity).
  assert (Layout : exists dT, runtime_view_layout bT = Some dT /\ argument_view argsA pT = Some dT /\
    view_offset dT = 0%Z /\ view_strides dT = [1%Z]).
  { destruct (iteration_view_shape_sound _ _ _ Shape) as [->|[format ->]].
    - destruct (input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
        as [view [allocation [-> [Arg [_ [_ [_ [_ [_ [_ [Off [_ Str]]]]]]]]]]]].
      exists view; auto.
    - destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
        as [view [allocation [-> [Arg [_ [_ [_ [_ [_ [_ [Off [_ [Str _]]]]]]]]]]]]].
      exists view; auto. }
  destruct Layout as [dT [LayoutT [ArgT [OffsetT StridesT]]]].
  assert (ValueT' : nth_error (argsA ++ argsB) pT = Some bT)
    by (rewrite nth_error_app1 by (eapply nth_error_bound; exact ValueT); exact ValueT).
  assert (ValueU' : nth_error (argsA ++ argsB) (length (map fst paramsA) + qU) = Some bU).
  { rewrite nth_error_app2 by lia; rewrite LengthA.
    replace (length (map fst paramsA) + qU - length (map fst paramsA)) with qU by lia; exact ValueU. }
  assert (OutLayout : exists dU, runtime_view_layout bU = Some dU /\
      (inplace = true -> keep = false /\ bU = bT /\ dU = dT) /\
      (inplace = false -> view_allocation dT <> view_allocation dU)).
  { destruct inplace.
    - apply Bool.andb_true_iff in ModeSep as [Hdrop Hsame]; apply Bool.negb_true_iff in Hdrop; apply Nat.eqb_eq in Hsame.
      rewrite <- Hsame, <- (Linked _ _ LinkT), ValueT in ValueU; injection ValueU as <-.
      exists dT; split; [exact LayoutT|split; [intros _; auto|discriminate]].
    - destruct (sepAB_lookup _ _ _ _ _ SepAB ModeSep) as [lv [rv [Lv [Rv Hdist]]]].
      rewrite (argument_view_layout _ _ _ ValueT'), LayoutT in Lv; injection Lv as <-.
      rewrite (argument_view_layout _ _ _ ValueU') in Rv.
      exists rv; split; [exact Rv|split; [discriminate|intros _; exact Hdist]]. }
  destruct OutLayout as [dU [LayoutU [InplaceMode DistinctMode]]].
  assert (LoadsA : loads_outside (sl_body A) EA0 (view_allocation dT) (view_allocation dU)).
  { intros view Hv; rewrite forallb_forall in SepLoadsA; specialize (SepLoadsA view Hv).
    destruct (find_position view (map fst paramsA)) as [p|] eqn:Ep; [|discriminate].
    apply Bool.andb_true_iff in SepLoadsA as [SepT SepU]; apply find_position_sound in Ep.
    destruct (attach_lookup _ _ _ _ _ IdsA AttachA Ep) as [val [Val Env]].
    assert (ValP : nth_error (argsA ++ argsB) p = Some val)
      by (rewrite nth_error_app1 by (eapply nth_error_bound; exact Val); exact Val).
    destruct (sepAB_lookup _ _ _ _ _ SepAB SepT) as [lv [tv [Lv [Tv Dt]]]].
    rewrite (argument_view_layout _ _ _ ValP) in Lv.
    rewrite (argument_view_layout _ _ _ ValueT'), LayoutT in Tv; injection Tv as <-.
    exists val, lv; repeat split; try assumption.
    destruct inplace.
    - destruct (InplaceMode eq_refl) as [_ [_ ->]]; exact Dt.
    - destruct (sepAB_lookup _ _ _ _ _ SepAB SepU) as [lv' [uv [Lv' [Uv Du]]]].
      rewrite (argument_view_layout _ _ _ ValP), Lv in Lv'; injection Lv' as <-.
      rewrite (argument_view_layout _ _ _ ValueU'), LayoutU in Uv; injection Uv as <-; exact Du. }
  assert (LoadsB : views_outside (consumer_other_loads TB (sl_induction B) (sl_body B)) EB0 (view_allocation dT) (view_allocation dU)).
  { intros view Hv; rewrite forallb_forall in SepLoadsB; specialize (SepLoadsB view Hv).
    destruct (find_position view (map fst paramsB)) as [q|] eqn:Eq; [|discriminate].
    apply Bool.andb_true_iff in SepLoadsB as [SepT SepU]; apply find_position_sound in Eq.
    destruct (attach_lookup _ _ _ _ _ IdsB AttachB Eq) as [val [Val Env]].
    assert (ValQ : nth_error (argsA ++ argsB) (length (map fst paramsA) + q) = Some val).
    { rewrite nth_error_app2 by lia; rewrite LengthA.
      replace (length (map fst paramsA) + q - length (map fst paramsA)) with q by lia; exact Val. }
    destruct (sepAB_lookup _ _ _ _ _ SepAB SepT) as [lv [tv [Lv [Tv Dt]]]].
    rewrite (argument_view_layout _ _ _ ValQ) in Lv.
    rewrite (argument_view_layout _ _ _ ValueT'), LayoutT in Tv; injection Tv as <-.
    exists val, lv; repeat split; try assumption.
    destruct inplace.
    - destruct (InplaceMode eq_refl) as [_ [_ ->]]; exact Dt.
    - destruct (sepAB_lookup _ _ _ _ _ SepAB SepU) as [lv' [uv [Lv' [Uv Du]]]].
      rewrite (argument_view_layout _ _ _ ValQ), Lv in Lv'; injection Lv' as <-.
      rewrite (argument_view_layout _ _ _ ValueU'), LayoutU in Uv; injection Uv as <-; exact Du. }
  pose proof (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkLo) as LinkLo'.
  pose proof (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkHi) as LinkHi'.
  pose proof (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkSt) as LinkSt'.
  assert (HfrA : ~ In (sl_induction A) (fusion_result_ids (sl_prefix A) ++ liveA))
    by (intro H; apply memb_complete in H; congruence).
  assert (HfrB : ~ In (sl_induction B) (fusion_result_ids (sl_prefix B) ++ liveB))
    by (intro H; apply memb_complete in H; congruence).
  assert (HdisjA : forall s, In s (fusion_result_ids (sl_prefix A) ++ liveA) -> sigma s <> sigma (sl_induction A)).
  { intros s Hs; rewrite forallb_forall in DisjIA; specialize (DisjIA s Hs).
    apply Bool.negb_true_iff in DisjIA; apply Nat.eqb_neq in DisjIA; exact DisjIA. }
  assert (HkeepV : keep = true -> In (sl_view A) (fusion_result_ids (sl_prefix A) ++ liveA)).
  { intros Hk; subst keep; cbn in KeepView; apply memb_sound; exact KeepView. }
  rewrite DescA in RunA; rewrite DescB in RunB.
  rewrite DescF, ShapeP, ShapeF, KeepShape, LowerF, UpperF, StepF, InductionF, ViewF, ValueF in RunF.
  exists dT; split; [exact ArgT|].
  exact (flat_prune_region iw cfg context Context keep sigma rho liveA liveB
    (sl_prefix A) (sl_prefix B) (spfp_PA plan) (spfp_PB plan)
    (sl_body A) (sl_body B) (spfp_FA plan) (spfp_FB plan)
    (sl_lower A) (sl_upper A) (sl_step A) (sl_induction A) (sl_view A) (sl_value A)
    (sl_lower B) (sl_upper B) (sl_step B) (sl_induction B) TB (sl_view B) (sl_value B)
    (map fst paramsA) (map fst paramsB)
    PrimPrefixA PrimPrefixB LoadFreeA LoadFreeB RenamedPrefixA RenamedPrefixB RenamedA SubstB
    HfrA HdisjA HfrB HkeepV ValueA OutputB OutputValue LowerA UpperA StepA LinkIndex
    inplace EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF bT dT bU dU
    InplaceMode DistinctMode ParamsA ParamsB AllParamsA LinkLo' LinkHi' LinkSt'
    EnvT EnvTB LayoutT OffsetT StridesT EnvU LayoutU LoadsA LoadsB EquivB RunA RunB RunF).
Qed.

(** ** 4. Nest (output-fold) producer + multi-load flat consumer fusion with pruning. *)

Section NestPrune.
Variables (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variables (keep : bool) (sigma rho : nat -> nat).
Variables (liveA liveB : list nat) (prefixA prefixB PA PB setupA setupF bodyA bodyB FA FB : list structured_instruction).
Variables (loR hiR stR row loC hiC stC col TA vA oA loB hiB stB iB TB UB uB : nat).

Let topA0 := liveA ++ fusion_result_ids prefixA.
Let topR := topA0 ++ row :: fusion_result_ids setupA.
Let topA := topR ++ [col].
Let suppA := topA ++ fusion_result_ids bodyA.
Let live_topB := fusion_result_ids prefixB ++ liveB.

Hypothesis PrimPrefixA : forallb fusion_primitiveb prefixA = true.
Hypothesis PrimPrefixB : forallb fusion_primitiveb prefixB = true.
Hypothesis PrimSetup : forallb fusion_primitiveb setupA = true.
Hypothesis FoldA : forallb fold_instructionb bodyA = true.
Hypothesis LoadFreeA : fusion_load_views prefixA = [].
Hypothesis LoadFreeB : fusion_load_views prefixB = [].
Hypothesis LoadFreeSetup : fusion_load_views setupA = [].
Hypothesis RenamedPrefixA : renamed_primitives (fun id => In id topA0) sigma prefixA PA.
Hypothesis RenamedPrefixB : prim_list_renamedb liveB rho prefixB PB = true.
Hypothesis RenamedSetup : renamed_primitives (fun id => In id topR) sigma setupA setupF.
Hypothesis RenamedA : renamed_folds suppA sigma bodyA FA.
Hypothesis SubstB : subst_loads_renamedb (iB :: live_topB) rho TB iB (sigma vA) bodyB FB = true.
Hypothesis InjectiveA : scoped_renaming_injective (fun id => In id (suppA ++ fold_inner bodyA)) sigma.
Hypothesis FreshIB : ~ In iB live_topB.
Hypothesis KeepView : keep = true -> In TA topA.
Hypothesis ValueA : In vA suppA.
Hypothesis IndexA : In oA suppA.
Hypothesis OutputB : In UB live_topB.
Hypothesis OutputValue : In uB (fusion_result_ids bodyB ++ iB :: live_topB).
Hypothesis BoundsA : Forall (fun id => In id topA0) [loR; hiR; stR; loC; hiC; stC].
Hypothesis LinkIndex : rho iB = sigma oA.

Let regionA := store_region TA vA oA bodyA.
Let regionB := store_region UB uB iB bodyB.
Let regionF := store_region (rho UB) (rho uB) (sigma oA)
  (FA ++ keep_store keep (sigma TA) (sigma vA) (sigma oA) ++ FB).

Lemma nest_prune_event_core : forall EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU valuesA valuesF,
  (forall id, In id topA -> EA id <> None /\ EA id = EF (sigma id)) ->
  (forall id, In id live_topB -> EB id <> None /\ EB id = EF (rho id)) ->
  EA TA = Some bT -> EB TB = Some bT -> runtime_view_layout bT = Some dT ->
  EB UB = Some bU -> runtime_view_layout bU = Some dU ->
  views_outside (fold_load_views bodyA) EA (view_allocation dT) (view_allocation dU) ->
  views_outside (consumer_other_loads TB iB bodyB) EB (view_allocation dT) (view_allocation dU) ->
  (forall id, id <> view_allocation dT -> allocation_agree MB0 M0 id) ->
  (forall id, id <> view_allocation dT -> allocation_agree mA M0 id) ->
  (forall id, id <> view_allocation dT -> id <> view_allocation dU -> allocation_agree mB MB0 id) ->
  (forall id, id <> view_allocation dT -> id <> view_allocation dU -> allocation_agree mF M0 id) ->
  (keep = true -> allocation_agree mF mA (view_allocation dT)) ->
  (forall fuel memory remaining local final,
    eval_instruction_prefix fuel iw cfg context bodyA EA memory = Returned (remaining, (local, final)) ->
    local oA = Some (ScalarBinding (make_bits iw Index iv))) ->
  eval_region_in_context fuelA iw cfg context YieldExit [] regionA EA mA = Returned (valuesA, mA') ->
  flat_loop_body iw (eval_region_in_context fuelB iw cfg context) EB iB regionB iv [] mB = Returned ([], mB') ->
  eval_region_in_context fuelF iw cfg context YieldExit [] regionF EF mF = Returned (valuesF, mF') ->
  index_cells_agree iw dT [make_bits iw Index iv] mA' mB ->
  exists stored u mF2,
    eval_runtime_memref_store iw cfg (execution_access_context context) mA bT [make_bits iw Index iv] stored = Returned mA' /\
    eval_runtime_memref_store iw cfg (execution_access_context context) mB bU [make_bits iw Index iv] u = Returned mB' /\
    eval_runtime_memref_store iw cfg (execution_access_context context) mF2 bU [make_bits iw Index iv] u = Returned mF' /\
    (forall id, id <> view_allocation dT -> mF2 id = mF id) /\
    (keep = true -> allocation_agree mA' mF2 (view_allocation dT)) /\
    (keep = false -> mF2 = mF).
Proof.
  intros EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU valuesA valuesF
    TopA TopB BoundTA BoundTB LayoutT BoundUB LayoutU LoadsA LoadsB Global
    InvA InvB InvF1 InvF3 OutIdx RunA RunB RunF Cells.
  set (aT := view_allocation dT) in *; set (aU := view_allocation dU) in *.
  destruct (store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
    as [rA [EA1 [mA1 [bT' [val [argsA [PrefA [ViewA [ValA [IdxA StoreA]]]]]]]]]].
  pose proof (fold_prefix_memory _ _ _ Context _ _ _ _ _ _ _ FoldA PrefA) as ->.
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA) as PresA.
  assert (EA1T : EA1 TA = Some bT) by (apply PresA; exact BoundTA).
  rewrite (lookup_runtime_view_layout _ _ _ _ EA1T LayoutT) in ViewA; injection ViewA as <-.
  pose proof (OutIdx _ _ _ _ _ PrefA) as EA1o.
  assert (IdxA' : argsA = [make_bits iw Index iv]).
  { cbn [lookup_scalars] in IdxA; rewrite EA1o in IdxA; injection IdxA as <-; reflexivity. }
  subst argsA.
  pose proof (lookup_binding_some _ _ _ ValA) as EA1v.
  (* Fused event *)
  destruct (store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context RunF)
    as [rF [EF3 [mF3 [bU' [u [argsF [PrefF [ViewF [ValF [IdxF StoreF]]]]]]]]]].
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF) as [r1 [EF1 [mF1 [PFA PRest]]]].
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest) as [r2 [EF2 [mF2 [PK PFB]]]].
  pose proof (renamed_folds_kind _ _ _ _ RenamedA) as FoldFA.
  assert (StartA : scoped_renamed_environment (fun id => In id suppA) sigma EA EF).
  { intros id Hin; destruct (in_dec Nat.eq_dec id (fusion_result_ids bodyA)) as [Hres|Hnot].
    - rewrite (fold_prefix_results_fresh _ _ _ Context _ _ _ _ _ _ _ _ FoldA PrefA Hres).
      symmetry; eapply (fold_prefix_results_fresh _ _ _ Context _ _ _ _ _ _ _ _ FoldFA PFA).
      rewrite (renamed_folds_results _ _ _ _ RenamedA); apply in_map; exact Hres.
    - apply in_app_or in Hin as [Ht|Hr]; [exact (proj2 (TopA id Ht))|contradiction]. }
  destruct (fold_prefix_transport _ _ _ Context bodyA FA suppA sigma _ _ EA EF mA mF _ _ _ _ _ _
    FoldA RenamedA InjectiveA StartA
    ltac:(eapply views_outside_agree; [intros id v Hb; exact Hb|exact LoadsA|exact (fun id A _ => InvA id A)|exact InvF1])
    PrefA PFA) as [_ [-> RelA]].
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PFA) as PresF1.
  assert (ValF1 : EF1 (sigma vA) = Some val) by (rewrite <- (RelA vA ValueA); exact EA1v).
  assert (IdxF1 : EF1 (sigma oA) = Some (ScalarBinding (make_bits iw Index iv)))
    by (rewrite <- (RelA oA IndexA); exact EA1o).
  (* Kept/dropped store *)
  assert (Kept : EF2 = EF1 /\ (forall id, id <> aT -> mF2 id = mF id) /\
      (keep = true -> allocation_agree mA' mF2 aT) /\ (keep = false -> mF2 = mF)).
  { destruct keep; cbn [keep_store] in PK.
    - cbn [eval_instruction_prefix] in PK; rewrite Context in PK; cbn [bind_execution] in PK.
      destruct r1 as [|r1]; [discriminate|].
      unfold eval_instruction_in_context in PK; rewrite Context in PK; cbn [bind_execution] in PK.
      assert (InTA : In TA suppA) by (apply in_or_app; left; apply KeepView; reflexivity).
      rewrite (scoped_lookup_view _ _ _ _ _ RelA InTA) in PK.
      rewrite (scoped_lookup_binding _ _ _ _ _ RelA ValueA) in PK.
      change [sigma oA] with (map sigma [oA]) in PK.
      rewrite (scoped_lookup_scalars _ _ _ _ _ RelA ltac:(constructor; [exact IndexA|constructor])) in PK.
      rewrite (lookup_runtime_view_layout _ _ _ _ EA1T LayoutT), ValA in PK.
      cbn [lookup_scalars] in PK; rewrite EA1o in PK; cbn [bind_execution] in PK.
      destruct (runtime_store_agree _ _ _ mA mF _ _ _ _ _ LayoutT (allocation_agree_sym _ _ _ (InvF3 eq_refl)) StoreA)
        as [other [Other Agree]].
      rewrite Other in PK; cbn in PK; injection PK as _ <- <-.
      split; [reflexivity|]; split; [|split; [intros _; exact Agree|discriminate]].
      intros id Diff; eapply runtime_store_other; [exact LayoutT|exact Other|exact Diff].
    - cbn in PK; injection PK as _ <- <-; split; [reflexivity|]; split; [reflexivity|split; [discriminate|reflexivity]]. }
  destruct Kept as [-> [FrameK [KeepT DropT]]].
  (* Consumer iteration *)
  destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ RunB) as [EBi [BindB BodyB]].
  destruct (store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyB)
    as [rB [EB1 [mB1 [bU'' [u' [argsB [PrefB [ViewB [ValB [IdxB StoreB]]]]]]]]]].
  destruct (bind_fresh_shape _ _ _ _ BindB) as [FreeB [HereB OtherB]].
  assert (PresB0 : existing_bindings_preserved EB EBi).
  { intros id v Hb; rewrite OtherB; [exact Hb|intro E; subst; congruence]. }
  assert (StartB : scoped_renamed_environment (fun id => In id (iB :: live_topB)) rho EBi EF1).
  { intros id [<-|Hin].
    - rewrite HereB, LinkIndex, IdxF1; reflexivity.
    - assert (Hne : id <> iB) by (intro E; subst; contradiction).
      rewrite OtherB by exact Hne.
      destruct (TopB id Hin) as [Hpres Hsame]; rewrite Hsame.
      destruct (EF (rho id)) as [v|] eqn:Eef; [rewrite (PresF1 _ _ Eef); reflexivity|].
      exfalso; apply Hpres; exact Hsame. }
  assert (InvF2' : forall id, id <> aT -> id <> aU -> allocation_agree mF2 M0 id).
  { intros id Hnt Hnu; eapply allocation_agree_trans; [apply allocation_agree_eq; apply FrameK; exact Hnt|apply InvF1; assumption]. }
  assert (ViewsB : views_agree (consumer_other_loads TB iB bodyB) EBi mB mF2).
  { eapply views_outside_agree; [exact PresB0|exact LoadsB| |exact InvF2'].
    intros id Hnt Hnu; eapply allocation_agree_trans; [apply InvB; assumption|apply Global; exact Hnt]. }
  assert (Roundtrip : forall loaded,
    eval_runtime_memref_load iw cfg (execution_access_context context) mB bT [make_bits iw Index iv] = Returned loaded ->
    loaded = val).
  { intros loaded Eload; eapply runtime_store_load_roundtrip; [exact LayoutT|exact StoreA|exact Cells|exact Eload]. }
  destruct (subst_loads_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Context SubstB StartB (PresB0 _ _ BoundTB) LayoutT HereB ValF1 Roundtrip ViewsB PrefB PFB)
    as [-> [-> RelB]].
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB) as PresB1.
  assert (EB1U : EB1 UB = Some bU) by (apply PresB1, PresB0; exact BoundUB).
  rewrite (lookup_runtime_view_layout _ _ _ _ EB1U LayoutU) in ViewB; injection ViewB as <-.
  rewrite (bind_fresh_lookup_scalar_index iw _ _ _ _ BindB _ PresB1) in IdxB; injection IdxB as <-.
  assert (InUB : In UB (fusion_result_ids bodyB ++ iB :: live_topB)) by (apply in_or_app; right; right; exact OutputB).
  assert (InIB : In iB (fusion_result_ids bodyB ++ iB :: live_topB)) by (apply in_or_app; right; left; reflexivity).
  rewrite (scoped_lookup_view _ _ _ _ _ RelB InUB),
    (lookup_runtime_view_layout _ _ _ _ EB1U LayoutU) in ViewF; injection ViewF as <-.
  rewrite (scoped_lookup_binding _ _ _ _ _ RelB OutputValue), ValB in ValF; injection ValF as <-.
  rewrite <- LinkIndex in IdxF; change [rho iB] with (map rho [iB]) in IdxF.
  rewrite (scoped_lookup_scalars _ _ _ _ _ RelB ltac:(constructor; [exact InIB|constructor])),
    (bind_fresh_lookup_scalar_index iw _ _ _ _ BindB _ PresB1) in IdxF; injection IdxF as <-.
  exists val, u', mF2; repeat split; assumption.
Qed.

Theorem nest_prune_region : forall (inplace : bool) (zR zP zB : Z)
    EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU,
  (inplace = true -> keep = false /\ bU = bT /\ dU = dT) ->
  (inplace = false -> view_allocation dT <> view_allocation dU) ->
  (0 <= zR < scalar_half iw Index)%Z -> (0 <= zP < scalar_half iw Index)%Z ->
  zB = (zR * zP)%Z -> (zB < scalar_half iw Index)%Z -> (1 < scalar_half iw Index)%Z ->
  let facts0 := affine_prefix_facts [] prefixA in
  let factsB := affine_prefix_facts [] prefixB in
  affine_lookup facts0 loR = Some (affine_literal 0) ->
  affine_lookup facts0 stR = Some (affine_literal 1) ->
  affine_lookup facts0 loC = Some (affine_literal 0) ->
  affine_lookup facts0 stC = Some (affine_literal 1) ->
  affine_lookup factsB loB = Some (affine_literal 0) ->
  affine_lookup factsB stB = Some (affine_literal 1) ->
  fixed_bound EA0 facts0 hiR zR ->
  affine_lookup facts0 hiC = Some (affine_literal zP) ->
  fixed_bound EB0 factsB hiB zB ->
  affine_lookup (affine_prefix_facts ((col, affine_column_index) ::
    affine_prefix_facts ((row, affine_row_index) :: facts0) setupA) bodyA) oA
    = Some {| affine_row := zP; affine_column := 1; affine_constant := 0 |} ->
  (forall id, In id liveA -> EA0 id <> None /\ EA0 id = EF0 (sigma id)) ->
  (forall id, In id liveB -> EB0 id <> None /\ EB0 id = EF0 (rho id)) ->
  EA0 TA = Some bT -> EB0 TB = Some bT -> runtime_view_layout bT = Some dT ->
  view_offset dT = 0%Z -> view_strides dT = [1%Z] ->
  EB0 UB = Some bU -> runtime_view_layout bU = Some dU ->
  views_outside (fold_load_views bodyA) EA0 (view_allocation dT) (view_allocation dU) ->
  views_outside (consumer_other_loads TB iB bodyB) EB0 (view_allocation dT) (view_allocation dU) ->
  byte_memory_equiv MB0 finalA ->
  eval_region_in_context fuelA iw cfg context ReturnExit []
    (nest_region prefixA loR hiR stR row setupA loC hiC stC col regionA) EA0 M0 = Returned (valuesA, finalA) ->
  eval_region_in_context fuelB iw cfg context ReturnExit []
    (flat_region prefixB loB hiB stB iB regionB) EB0 MB0 = Returned (valuesB, finalB) ->
  eval_region_in_context fuelF iw cfg context ReturnExit []
    (nest_region (PA ++ PB) (sigma loR) (sigma hiR) (sigma stR) (sigma row) setupF
      (sigma loC) (sigma hiC) (sigma stC) (sigma col) regionF) EF0 M0 = Returned (valuesF, finalF) ->
  if inplace || keep then byte_memory_equiv finalB finalF
  else byte_memory_equiv_outside (view_allocation dT) finalB finalF.
Proof.
  intros inplace zR zP zB EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU
    InplaceMode DistinctMode RRange PRange BRel BRange OneRange facts0 factsB
    LitLoR LitStR LitLoC LitStC LitLoB LitStB FixR LitP FixB OutFact
    ParamsA ParamsB BoundTA BoundTB LayoutT OffsetT StridesT BoundUB LayoutU LoadsA LoadsB EquivB RunA RunB RunF.
  set (aT := view_allocation dT) in *; set (aU := view_allocation dU) in *.
  assert (Sub0 : forall id, In id topA0 -> In id (suppA ++ fold_inner bodyA)).
  { intros id H; apply in_or_app; left; unfold suppA, topA, topR; rewrite <- !app_assoc; apply in_or_app; left; exact H. }
  assert (SubR : forall id, In id topR -> In id (suppA ++ fold_inner bodyA)).
  { intros id H; apply in_or_app; left; unfold suppA, topA; rewrite <- !app_assoc; apply in_or_app; left; exact H. }
  assert (SubA : forall id, In id topA -> In id (suppA ++ fold_inner bodyA)).
  { intros id H; apply in_or_app; left; unfold suppA; apply in_or_app; left; exact H. }
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
    as [rA [EA [mA0 [loRV [hiRV [stRV [PrefA [LoRA [HiRA [StRA LoopRA]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunB)
    as [rB [EB [mB0 [loBV [hiBV [stBV [PrefB [LoB [HiB [StB LoopB]]]]]]]]]].
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunF)
    as [rF [EF [mF0 [loRF [hiRF [stRF [PrefF [LoRF [HiRF [StRF LoopRF]]]]]]]]]].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA) as ->.
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB) as ->.
  pose proof (renamed_primitives_primitive _ _ _ _ RenamedPrefixA) as PrimPA; rewrite PrimPrefixA in PrimPA; symmetry in PrimPA.
  destruct (prim_list_renamedb_primitive _ _ _ _ RenamedPrefixB) as [_ PrimPB].
  pose proof (renamed_primitives_primitive _ _ _ _ RenamedSetup) as PrimSF; rewrite PrimSetup in PrimSF; symmetry in PrimSF.
  assert (PrimPAB : forallb fusion_primitiveb (PA ++ PB) = true) by (rewrite forallb_app, PrimPA, PrimPB; reflexivity).
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPAB PrefF) as ->.
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF) as [r1 [EFa [mFa [PPA PPB]]]].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPA PPA) as ->.
  (* Prefixes *)
  assert (StartA0 : scoped_renamed_environment (fun id => In id topA0) sigma EA0 EF0).
  { intros id Hin; destruct (in_dec Nat.eq_dec id (fusion_result_ids prefixA)) as [Hres|Hnot].
    - rewrite (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Hres).
      symmetry; eapply (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPA PPA).
      rewrite (renamed_primitives_results _ _ _ _ RenamedPrefixA); apply in_map; exact Hres.
    - apply in_app_or in Hin as [Hpar|Hres]; [exact (proj2 (ParamsA id Hpar))|contradiction]. }
  destruct (primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ M0 M0 _ _ _ _ _ _ Context PrimPrefixA RenamedPrefixA
    (scoped_renaming_injective_subset _ _ _ Sub0 InjectiveA) StartA0
    ltac:(intros v Hv; rewrite LoadFreeA in Hv; contradiction) PrefA PPA) as [_ [_ RelA0]].
  pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PPB) as PresFb.
  assert (StartB0 : scoped_renamed_environment (fun id => In id liveB) rho EB0 EFa).
  { intros id Hin; destruct (ParamsB id Hin) as [Hpres Hsame].
    destruct (EB0 id) as [v|] eqn:Eeb; [|contradiction].
    rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PPA _ _ (eq_sym Hsame)); reflexivity. }
  destruct (prim_list_transport _ _ _ _ _ _ _ _ _ _ _ MB0 M0 _ _ _ _ _ _ Context RenamedPrefixB
    StartB0 ltac:(intros v Hv; rewrite LoadFreeB in Hv; contradiction) PrefB PPB) as [_ [_ RelB0]].
  assert (TopA0 : forall id, In id topA0 -> EA id <> None /\ EA id = EF (sigma id)).
  { intros id Hin; assert (Hpres : EA id <> None).
    { apply in_app_or in Hin as [Hpar|Hres].
      - destruct (EA0 id) as [v|] eqn:Eea; [|exfalso; exact (proj1 (ParamsA id Hpar) Eea)].
        rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Eea); discriminate.
      - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Hres). }
    split; [exact Hpres|]; rewrite (RelA0 id Hin).
    destruct (EFa (sigma id)) as [v|] eqn:Efa; [|rewrite <- (RelA0 id Hin) in Efa; contradiction].
    rewrite (PresFb _ _ Efa); reflexivity. }
  assert (TopB : forall id, In id live_topB -> EB id <> None /\ EB id = EF (rho id)).
  { intros id Hin; split; [|exact (RelB0 id Hin)].
    apply in_app_or in Hin as [Hres|Hpar].
    - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Hres).
    - destruct (EB0 id) as [v|] eqn:Eeb; [|exfalso; exact (proj1 (ParamsB id Hpar) Eeb)].
      rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ Eeb); discriminate. }
  (* Affine facts for prefixA and prefixB *)
  assert (Models0 : forall r c, affine_environment_models iw r c facts0 EA).
  { intros r c; exact (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimPrefixA)
      (fun id e (H : In (id, e) []) => match H with end) PrefA). }
  assert (ModelsB : affine_environment_models iw 0 0 factsB EB).
  { exact (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimPrefixB)
      (fun id e (H : In (id, e) []) => match H with end) PrefB). }
  assert (ValLoR : EA loR = Some (ScalarBinding (make_bits iw Index 0%Z))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitLoR]).
  assert (ValStR : EA stR = Some (ScalarBinding (make_bits iw Index 1%Z))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitStR]).
  assert (ValLoC : EA loC = Some (ScalarBinding (make_bits iw Index 0%Z))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitLoC]).
  assert (ValStC : EA stC = Some (ScalarBinding (make_bits iw Index 1%Z))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitStC]).
  assert (ValHiC : EA hiC = Some (ScalarBinding (make_bits iw Index zP))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitP]).
  assert (ValLoB : EB loB = Some (ScalarBinding (make_bits iw Index 0%Z))) by (eapply affine_literal_value; [exact ModelsB|exact LitLoB]).
  assert (ValStB : EB stB = Some (ScalarBinding (make_bits iw Index 1%Z))) by (eapply affine_literal_value; [exact ModelsB|exact LitStB]).
  assert (ValHiR : EA hiR = Some (ScalarBinding (make_bits iw Index zR))).
  { destruct FixR as [Lit|Arg]; [eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact Lit]|].
    pose proof (index_modulus_twice iw); rewrite (make_bits_small iw zR) by lia; exact (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Arg). }
  assert (ValHiB : EB hiB = Some (ScalarBinding (make_bits iw Index zB))).
  { destruct FixB as [Lit|Arg]; [eapply affine_literal_value; [exact ModelsB|exact Lit]|].
    pose proof (index_modulus_twice iw); rewrite (make_bits_small iw zB) by lia; exact (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ Arg). }
  assert (InLoR : In loR topA0) by (rewrite Forall_forall in BoundsA; apply BoundsA; cbn; auto 10).
  assert (InHiR : In hiR topA0) by (rewrite Forall_forall in BoundsA; apply BoundsA; cbn; auto 10).
  assert (InStR : In stR topA0) by (rewrite Forall_forall in BoundsA; apply BoundsA; cbn; auto 10).
  assert (InLoC : In loC topA0) by (rewrite Forall_forall in BoundsA; apply BoundsA; cbn; auto 10).
  assert (InHiC : In hiC topA0) by (rewrite Forall_forall in BoundsA; apply BoundsA; cbn; auto 10).
  assert (InStC : In stC topA0) by (rewrite Forall_forall in BoundsA; apply BoundsA; cbn; auto 10).
  assert (SameLookupF : forall id, In id topA0 -> lookup_scalar EF (sigma id) = lookup_scalar EA id).
  { intros id H; unfold lookup_scalar; rewrite (proj2 (TopA0 id H)); reflexivity. }
  rewrite (SameLookupF _ InLoR), LoRA in LoRF; injection LoRF as <-.
  rewrite (SameLookupF _ InHiR), HiRA in HiRF; injection HiRF as <-.
  rewrite (SameLookupF _ InStR), StRA in StRF; injection StRF as <-.
  rewrite (lookup_scalar_some _ _ _ ValLoR) in LoRA; injection LoRA as <-.
  rewrite (lookup_scalar_some _ _ _ ValHiR) in HiRA; injection HiRA as <-.
  rewrite (lookup_scalar_some _ _ _ ValStR) in StRA; injection StRA as <-.
  rewrite (lookup_scalar_some _ _ _ ValLoB) in LoB; injection LoB as <-.
  rewrite (lookup_scalar_some _ _ _ ValHiB) in HiB; injection HiB as <-.
  rewrite (lookup_scalar_some _ _ _ ValStB) in StB; injection StB as <-.
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopRA) as [_ [_ RunLoopRA]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopRF) as [_ [_ RunLoopRF]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopB) as [_ [_ RunLoopB]].
  rewrite (loop_value_make_bits iw 0%Z ltac:(lia)), (loop_value_make_bits iw 1%Z ltac:(lia)),
    (loop_value_make_bits iw zR RRange) in RunLoopRA, RunLoopRF.
  rewrite (loop_value_make_bits iw 0%Z ltac:(lia)), (loop_value_make_bits iw 1%Z ltac:(lia)),
    (loop_value_make_bits iw zB ltac:(nia)) in RunLoopB.
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopRA) as [_ [R [sRA [FirstRA [LastRA LRA]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopRF) as [_ [RF [sRF [FirstRF [LastRF LRF]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopB) as [_ [N [sB [FirstB [LastB LB]]]]].
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ LRA LRF) as <-.
  pose proof (loop_run_count_value _ _ _ _ _ LRA (proj1 RRange)) as Rval.
  pose proof (loop_run_count_value _ _ _ _ _ LB ltac:(nia)) as Nval.
  set (P := Z.to_nat zP).
  assert (Pval : Z.of_nat P = zP) by (unfold P; lia).
  assert (Nmul : N = (R * P)%nat) by nia.
  subst N.
  (* Unpack each row iteration of A and F *)
  assert (RowData : forall r, (r < R)%nat ->
    exists EAr EFr CA CF,
      (forall id, In id topR -> EAr id <> None /\ EAr id = EFr (sigma id)) /\
      (forall id, In id live_topB -> EB id <> None /\ EB id = EFr (rho id)) /\
      existing_bindings_preserved EA EAr /\
      (forall c, affine_environment_models iw (Z.of_nat r) c (affine_prefix_facts ((row, affine_row_index) :: facts0) setupA) EAr) /\
      CA 0%nat = sRA r /\ CA P = sRA (S r) /\
      CF 0%nat = sRF r /\ CF P = sRF (S r) /\
      (forall c, (c < P)%nat ->
        (exists fcA, flat_loop_body iw (eval_region_in_context fcA iw cfg context) EAr col regionA (Z.of_nat c) [] (CA c) = Returned ([], CA (S c))) /\
        (exists fcF, flat_loop_body iw (eval_region_in_context fcF iw cfg context) EFr (sigma col) regionF (Z.of_nat c) [] (CF c) = Returned ([], CF (S c))))).
  { intros r Hr.
    destruct (loop_run_steps _ _ _ _ _ _ _ LRA r Hr) as [_ StepRA].
    destruct (loop_run_steps _ _ _ _ _ _ _ LRF r Hr) as [_ StepRF].
    replace (0 + Z.of_nat r * 1)%Z with (Z.of_nat r) in StepRA, StepRF by lia.
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepRA) as [EAr0 [BindRA BodyRA]].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepRF) as [EFr0 [BindRF BodyRF]].
    destruct (row_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context BodyRA)
      as [rcA [EAr [mAr [loCA [hiCA [stCA [PrefSA [LoCA [HiCA [StCA LoopCA]]]]]]]]]].
    destruct (row_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context BodyRF)
      as [rcF [EFr [mFr [loCF [hiCF [stCF [PrefSF [LoCF [HiCF [StCF LoopCF]]]]]]]]]].
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimSetup PrefSA) as ->.
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimSF PrefSF) as ->.
    destruct (bind_fresh_shape _ _ _ _ BindRA) as [FreeRA [HereRA OtherRA]].
    destruct (bind_fresh_shape _ _ _ _ BindRF) as [FreeRF [HereRF OtherRF]].
    assert (PresRA0 : existing_bindings_preserved EA EAr0).
    { intros id v Hb; rewrite OtherRA; [exact Hb|intro E; subst id; congruence]. }
    assert (PresRF0 : existing_bindings_preserved EF EFr0).
    { intros id v Hb; rewrite OtherRF; [exact Hb|intro E; subst id; congruence]. }
    assert (PresRA : existing_bindings_preserved EA EAr).
    { intros id v Hb; apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefSA), PresRA0; exact Hb. }
    assert (PresRF : existing_bindings_preserved EF EFr).
    { intros id v Hb; apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefSF), PresRF0; exact Hb. }
    assert (StartR : scoped_renamed_environment (fun id => In id topR) sigma EAr0 EFr0).
    { intros id Hin; destruct (in_dec Nat.eq_dec id (fusion_result_ids setupA)) as [Hres|Hnot].
      - rewrite (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimSetup PrefSA Hres).
        symmetry; eapply (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimSF PrefSF).
        rewrite (renamed_primitives_results _ _ _ _ RenamedSetup); apply in_map; exact Hres.
      - destruct (Nat.eq_dec id row) as [->|Hne]; [rewrite HereRA, HereRF; reflexivity|].
        assert (In0 : In id topA0).
        { apply in_app_or in Hin as [H0|[->|Hr']]; [exact H0|contradiction|contradiction]. }
        destruct (TopA0 id In0) as [_ Hsame].
        rewrite OtherRA by exact Hne; rewrite OtherRF; [exact Hsame|].
        intro E; apply Hne; apply InjectiveA; [apply SubR; exact Hin|apply SubR; apply in_or_app; right; left; reflexivity|exact E]. }
    destruct (primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ (sRA r) (sRF r) _ _ _ _ _ _ Context PrimSetup RenamedSetup
      (scoped_renaming_injective_subset _ _ _ SubR InjectiveA) StartR
      ltac:(intros v Hv; rewrite LoadFreeSetup in Hv; contradiction) PrefSA PrefSF) as [_ [_ RelR]].
    assert (TopR' : forall id, In id topR -> EAr id <> None /\ EAr id = EFr (sigma id)).
    { intros id Hin; split; [|exact (RelR id Hin)].
      apply in_app_or in Hin as [H0|[->|Hres]].
      - destruct (EA id) as [v|] eqn:Eea; [|exfalso; exact (proj1 (TopA0 id H0) Eea)].
        rewrite (PresRA _ _ Eea); discriminate.
      - rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefSA _ _ HereRA); discriminate.
      - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimSetup PrefSA Hres). }
    assert (TopB' : forall id, In id live_topB -> EB id <> None /\ EB id = EFr (rho id)).
    { intros id Hin; destruct (TopB id Hin) as [Hpres Hsame]; split; [exact Hpres|].
      destruct (EB id) as [v|] eqn:Eeb; [|contradiction].
      rewrite (PresRF _ _ (eq_sym Hsame)); reflexivity. }
    assert (ModR : forall c, affine_environment_models iw (Z.of_nat r) c (affine_prefix_facts ((row, affine_row_index) :: facts0) setupA) EAr).
    { intros c; eapply (fold_prefix_affine _ _ _ Context); [exact (primitives_fold _ PrimSetup)| |exact PrefSA].
      intros id e [He|H0].
      - injection He as <- <-; unfold affine_value, affine_row_index; cbn [affine_row affine_column affine_constant].
        replace (1 * Z.of_nat r + 0 * c + 0)%Z with (Z.of_nat r) by ring; exact HereRA.
      - apply PresRA0; exact (Models0 (Z.of_nat r) c id e H0). }
    rewrite (lookup_scalar_some _ _ _ (PresRA _ _ ValLoC)) in LoCA; injection LoCA as <-.
    rewrite (lookup_scalar_some _ _ _ (PresRA _ _ ValHiC)) in HiCA; injection HiCA as <-.
    rewrite (lookup_scalar_some _ _ _ (PresRA _ _ ValStC)) in StCA; injection StCA as <-.
    assert (SameF : forall id, In id topA0 -> lookup_scalar EFr (sigma id) = lookup_scalar EAr id).
    { intros id H; unfold lookup_scalar; rewrite (proj2 (TopR' id ltac:(apply in_or_app; left; exact H))); reflexivity. }
    rewrite (SameF _ InLoC), (lookup_scalar_some _ _ _ (PresRA _ _ ValLoC)) in LoCF; injection LoCF as <-.
    rewrite (SameF _ InHiC), (lookup_scalar_some _ _ _ (PresRA _ _ ValHiC)) in HiCF; injection HiCF as <-.
    rewrite (SameF _ InStC), (lookup_scalar_some _ _ _ (PresRA _ _ ValStC)) in StCF; injection StCF as <-.
    destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopCA) as [_ [_ RunCA]].
    destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopCF) as [_ [_ RunCF]].
    rewrite (loop_value_make_bits iw 0%Z ltac:(lia)), (loop_value_make_bits iw 1%Z ltac:(lia)),
      (loop_value_make_bits iw zP PRange) in RunCA, RunCF.
    destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunCA) as [_ [PA' [CA [CA0 [CAP LCA]]]]].
    destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunCF) as [_ [PF' [CF [CF0 [CFP LCF]]]]].
    pose proof (loop_run_count_value _ _ _ _ _ LCA (proj1 PRange)) as HPA.
    pose proof (loop_run_count_value _ _ _ _ _ LCF (proj1 PRange)) as HPF.
    assert (PA' = P) by lia; assert (PF' = P) by lia; subst PA' PF'.
    exists EAr, EFr, CA, CF; split; [exact TopR'|split; [exact TopB'|split; [exact PresRA|split; [exact ModR|split; [exact CA0|split; [exact CAP|split; [exact CF0|split; [exact CFP|]]]]]]]].
    intros c Hc; destruct (loop_run_steps _ _ _ _ _ _ _ LCA c Hc) as [_ ScA];
      destruct (loop_run_steps _ _ _ _ _ _ _ LCF c Hc) as [_ ScF];
      replace (0 + Z.of_nat c * 1)%Z with (Z.of_nat c) in ScA, ScF by lia.
    split; [exists rcA; exact ScA|exists rcF; exact ScF]. }
  (* Choose row arrays *)
  set (dummyE := fun _ : nat => @None runtime_binding).
  set (dummyC := fun _ : nat => M0).
  destruct (finite_choice _ (dummyE, dummyE, dummyC, dummyC)
    (fun r '(EAr, EFr, CA, CF) =>
      (forall id, In id topR -> EAr id <> None /\ EAr id = EFr (sigma id)) /\
      (forall id, In id live_topB -> EB id <> None /\ EB id = EFr (rho id)) /\
      existing_bindings_preserved EA EAr /\
      (forall c, affine_environment_models iw (Z.of_nat r) c (affine_prefix_facts ((row, affine_row_index) :: facts0) setupA) EAr) /\
      CA 0%nat = sRA r /\ CA P = sRA (S r) /\
      CF 0%nat = sRF r /\ CF P = sRF (S r) /\
      (forall c, (c < P)%nat ->
        (exists fcA, flat_loop_body iw (eval_region_in_context fcA iw cfg context) EAr col regionA (Z.of_nat c) [] (CA c) = Returned ([], CA (S c))) /\
        (exists fcF, flat_loop_body iw (eval_region_in_context fcF iw cfg context) EFr (sigma col) regionF (Z.of_nat c) [] (CF c) = Returned ([], CF (S c))))) R)
    as [rowF HrowF].
  { intros r Hr; destruct (RowData r Hr) as [EAr [EFr [CA [CF Hd]]]]; exists (EAr, EFr, CA, CF); exact Hd. }
  set (CA := fun r => snd (fst (rowF r))).
  set (CF := fun r => snd (rowF r)).
  set (sA := flat_states CA P (R * P) (sRA R)).
  set (sF := flat_states CF P (R * P) (sRF R)).
  assert (HCA_rows : forall r, (r < R)%nat -> CA r 0%nat = sRA r /\ CA r P = sRA (S r)).
  { intros r Hr; unfold CA; destruct (rowF r) as [[[? ?] ?] ?] eqn:Er; pose proof (HrowF r Hr); rewrite Er in H; tauto. }
  assert (HCF_rows : forall r, (r < R)%nat -> CF r 0%nat = sRF r /\ CF r P = sRF (S r)).
  { intros r Hr; unfold CF; destruct (rowF r) as [[[? ?] ?] ?] eqn:Er; pose proof (HrowF r Hr); rewrite Er in H; tauto. }
  assert (FirstA : sA 0%nat = M0) by (unfold sA; rewrite (flat_states_zero CA sRA R P HCA_rows); exact FirstRA).
  assert (LastA : sA (R * P)%nat = finalA) by (unfold sA, flat_states; rewrite Nat.ltb_irrefl; exact LastRA).
  assert (FirstF : sF 0%nat = M0) by (unfold sF; rewrite (flat_states_zero CF sRF R P HCF_rows); exact FirstRF).
  assert (LastF : sF (R * P)%nat = finalF) by (unfold sF, flat_states; rewrite Nat.ltb_irrefl; exact LastRF).
  assert (EAT : EA TA = Some bT) by (apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA); exact BoundTA).
  assert (EBT : EB TB = Some bT) by (apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB); exact BoundTB).
  assert (EBU : EB UB = Some bU) by (apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB); exact BoundUB).
  (* Lift each event k < R * P *)
  assert (EventK : forall k, (k < R * P)%nat ->
    exists EAc EFc fcA fcF,
      (forall id, In id topA -> EAc id <> None /\ EAc id = EFc (sigma id)) /\
      (forall id, In id live_topB -> EB id <> None /\ EB id = EFc (rho id)) /\
      existing_bindings_preserved EA EAc /\
      (forall fuel memory remaining local final,
        eval_instruction_prefix fuel iw cfg context bodyA EAc memory = Returned (remaining, (local, final)) ->
        local oA = Some (ScalarBinding (make_bits iw Index (Z.of_nat k)))) /\
      eval_region_in_context fcA iw cfg context YieldExit [] regionA EAc (sA k) = Returned ([], sA (S k)) /\
      eval_region_in_context fcF iw cfg context YieldExit [] regionF EFc (sF k) = Returned ([], sF (S k))).
  { intros k Hk.
    destruct (flat_index R P k Hk) as [Ppos [Ksplit [Hmod Hdiv]]].
    set (r := (k / P)%nat) in *; set (c := (k mod P)%nat) in *.
    destruct (flat_states_step CA sRA R P k HCA_rows Hk) as [HkA HskA].
    destruct (flat_states_step CF sRF R P k HCF_rows Hk) as [HkF HskF].
    fold sA in HkA, HskA; fold sF in HkF, HskF; fold r c in HkA, HskA, HkF, HskF.
    pose proof (HrowF r Hdiv) as Hrdata.
    destruct (rowF r) as [[[EAr EFr] CAr] CFr] eqn:Er.
    assert (CA r = CAr) by (unfold CA; rewrite Er; reflexivity).
    assert (CF r = CFr) by (unfold CF; rewrite Er; reflexivity).
    destruct Hrdata as [TopR' [TopB' [PresRA [ModR [_ [_ [_ [_ Cols]]]]]]]].
    destruct (Cols c Hmod) as [[fcA StepCA] [fcF StepCF]].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepCA) as [EAc [BindCA RunCA]].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepCF) as [EFc [BindCF RunCF]].
    destruct (bind_fresh_shape _ _ _ _ BindCA) as [FreeCA [HereCA OtherCA]].
    destruct (bind_fresh_shape _ _ _ _ BindCF) as [FreeCF [HereCF OtherCF]].
    assert (PresCA : existing_bindings_preserved EA EAc).
    { intros id v Hb; rewrite OtherCA; [apply PresRA; exact Hb|intro E; subst id; apply PresRA in Hb; congruence]. }
    assert (PresCF : existing_bindings_preserved EFr EFc).
    { intros id v Hb; rewrite OtherCF; [exact Hb|intro E; subst id; congruence]. }
    exists EAc, EFc, fcA, fcF; repeat split.
    - destruct (Nat.eq_dec id col) as [->|Hne]; [rewrite HereCA; discriminate|].
      apply in_app_or in H1 as [Htr|[->|[]]]; [|contradiction].
      destruct (TopR' id Htr) as [Hpr _]; rewrite OtherCA by exact Hne; exact Hpr.
    - destruct (Nat.eq_dec id col) as [->|Hne]; [rewrite HereCA, HereCF; reflexivity|].
      apply in_app_or in H1 as [Htr|[->|[]]]; [|contradiction].
      rewrite OtherCA by exact Hne; rewrite OtherCF; [exact (proj2 (TopR' id Htr))|].
      intro E; apply Hne; apply InjectiveA; [apply SubA; apply in_or_app; left; exact Htr|apply SubA; apply in_or_app; right; left; reflexivity|exact E].
    - exact (proj1 (TopB' id H1)).
    - destruct (TopB' id H1) as [Hpr Hsame].
      destruct (EB id) as [v|] eqn:Eeb; [|contradiction].
      rewrite (PresCF _ _ (eq_sym Hsame)); reflexivity.
    - exact PresCA.
    - intros fuel memory remaining local final PrefBody.
      assert (ModC : affine_environment_models iw (Z.of_nat r) (Z.of_nat c)
        ((col, affine_column_index) :: affine_prefix_facts ((row, affine_row_index) :: facts0) setupA) EAc).
      { intros id e [He|Htr].
        - injection He as <- <-; unfold affine_value, affine_column_index; cbn [affine_row affine_column affine_constant].
          replace (0 * Z.of_nat r + 1 * Z.of_nat c + 0)%Z with (Z.of_nat c) by ring; exact HereCA.
        - assert (Hne : id <> col).
          { intro E; subst id; pose proof (ModR (Z.of_nat c) _ _ Htr); congruence. }
          rewrite OtherCA by exact Hne; exact (ModR (Z.of_nat c) id e Htr). }
      pose proof (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ FoldA ModC PrefBody _ _ (affine_lookup_member _ _ _ OutFact)) as Ho.
      unfold affine_value in Ho; cbn [affine_row affine_column affine_constant] in Ho.
      replace (zP * Z.of_nat r + 1 * Z.of_nat c + 0)%Z with (Z.of_nat k) in Ho by nia; exact Ho.
    - rewrite HkA, HskA, H; exact RunCA.
    - rewrite HkF, HskF, H0; exact RunCF. }
  assert (StoresA : forall k, (k < R * P)%nat -> exists stored,
    eval_runtime_memref_store iw cfg (execution_access_context context) (sA k) bT
      [make_bits iw Index (Z.of_nat k)] stored = Returned (sA (S k))).
  { intros k Hk; destruct (EventK k Hk) as [EAc [_ [fcA [_ [_ [_ [PresCA [OutIdx [RunCA _]]]]]]]]].
    destruct (store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context RunCA)
      as [rA' [EA1 [mA1 [bT' [val [argsA [PrefBody [ViewA [ValA [IdxA StoreA]]]]]]]]]].
    pose proof (fold_prefix_memory _ _ _ Context _ _ _ _ _ _ _ FoldA PrefBody) as ->.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefBody) as Pres1.
    assert (EA1T : EA1 TA = Some bT) by (apply Pres1, PresCA; exact EAT).
    rewrite (lookup_runtime_view_layout _ _ _ _ EA1T LayoutT) in ViewA; injection ViewA as <-.
    cbn [lookup_scalars] in IdxA; rewrite (OutIdx _ _ _ _ _ PrefBody) in IdxA; injection IdxA as <-.
    exists val; exact StoreA. }
  assert (OffsetA : forall k, (k < R * P)%nat ->
    resolve_memref_access iw dT [make_bits iw Index (Z.of_nat k)] =
    Returned (Z.of_nat (storage_bytes (view_element dT)) * normalize_bits iw Index (Z.of_nat k))%Z).
  { intros k Hk; destruct (StoresA k Hk) as [st Store].
    destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store) as [off [_ [_ [_ [Off _]]]]].
    rewrite Off; f_equal; exact (successful_direct_iteration_offset _ _ _ _ OffsetT StridesT Off). }
  assert (FrameA : forall k, (k < R * P)%nat -> forall id, id <> aT -> sA (S k) id = sA k id).
  { intros k Hk id Diff; destruct (StoresA k Hk) as [st Store].
    exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Diff). }
  assert (PresentA : forall k, (k < R * P)%nat -> sA (S k) aT <> None).
  { intros k Hk; destruct (StoresA k Hk) as [st Store].
    destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store) as [o [a [ty [bits [R' [M [V [T [W Fin]]]]]]]]].
    rewrite Fin; unfold aT; rewrite replace_allocation_same; discriminate. }
  assert (Range : forall k, (k < R * P)%nat -> signed_index_range iw (Z.of_nat k)).
  { intros k Hk; unfold signed_index_range; pose proof (index_modulus_twice iw); pose proof (scalar_modulus_positive iw Index); nia. }
  assert (CellsA : forall j m, (j < R * P)%nat -> (S j <= m <= R * P)%nat ->
    index_cells_agree iw dT [make_bits iw Index (Z.of_nat j)] (sA (S j)) (sA m)).
  { intros j m Hj Hm; induction m as [|m IH]; [lia|].
    destruct (Nat.eq_dec (S m) (S j)) as [Same|Diff].
    - rewrite Same; apply index_cells_agree_allocation; [exact (PresentA j Hj)|apply allocation_agree_refl].
    - eapply index_cells_agree_trans; [apply IH; lia|].
      destruct (StoresA m ltac:(lia)) as [st Store].
      eapply runtime_store_disjoint_cells; [exact LayoutT|exact Store|exact (OffsetA j Hj)|exact (OffsetA m ltac:(lia))|].
      assert (Hdist : normalize_bits iw Index (Z.of_nat j) <> normalize_bits iw Index (Z.of_nat m)).
      { intro E; apply normalize_index_injective in E; [nia|apply Range; exact Hj|apply Range; lia]. }
      pose proof (storage_bytes_positive (view_element dT)) as Hpos.
      destruct (Z.lt_total (normalize_bits iw Index (Z.of_nat j)) (normalize_bits iw Index (Z.of_nat m)))
        as [L|[E|R']]; [right; nia|contradiction|left; nia]. }
  assert (OutsideA : forall k, (k <= R * P)%nat -> forall id, id <> aT -> allocation_agree (sA k) M0 id).
  { induction k as [|k IH]; intros Hk id Diff; [rewrite FirstA; apply allocation_agree_refl|].
    eapply allocation_agree_trans; [apply allocation_agree_eq; apply FrameA; [lia|exact Diff]|apply IH; [lia|exact Diff]]. }
  assert (Global : forall id, id <> aT -> allocation_agree MB0 M0 id).
  { intros id Diff; eapply allocation_agree_trans; [exact (EquivB id)|rewrite <- LastA; apply OutsideA; [lia|exact Diff]]. }
  assert (LoadsB' : views_outside (consumer_other_loads TB iB bodyB) EB aT aU)
    by (eapply views_outside_preserved; [eapply prefix_preserves; exact PrefB|exact LoadsB]).
  assert (LoadsA_EA : views_outside (fold_load_views bodyA) EA aT aU)
    by (eapply views_outside_preserved; [eapply prefix_preserves; exact PrefA|exact LoadsA]).
  destruct inplace.
  - (* In-place *)
    destruct (InplaceMode eq_refl) as [Hdrop [HbU HdU]].
    subst bU dU; unfold aU in *; clear aU.
    set (cell := fun j address =>
      (Z.of_nat (storage_bytes (view_element dT)) * normalize_bits iw Index (Z.of_nat j) <= address <
       Z.of_nat (storage_bytes (view_element dT)) * normalize_bits iw Index (Z.of_nat j) +
       Z.of_nat (storage_bytes (view_element dT)))%Z).
    set (pending := fun k address => exists j, (k <= j < R * P)%nat /\ cell j address).
    assert (InvInplace : forall k, (k <= R * P)%nat ->
      (forall id, id <> aT -> allocation_agree (sB k) MB0 id) /\
      (forall id, id <> aT -> allocation_agree (sF k) M0 id) /\
      allocation_agree_except (sB k) (sF k) aT (pending k) /\
      (forall j, (k <= j < R * P)%nat ->
        index_cells_agree iw dT [make_bits iw Index (Z.of_nat j)] (sA (S j)) (sB k))).
    { induction k as [|k IH]; intros Hk.
      - rewrite FirstB, FirstF; repeat split; try (intros; apply allocation_agree_refl).
        + assert (Hacc : forall m, (m <= R * P)%nat ->
            allocation_agree_except (sA m) M0 aT (fun addr => exists j, (j < m)%nat /\ cell j addr)).
          { induction m as [|m IHm]; intros Hm.
            - rewrite FirstA; apply allocation_agree_except_of_agree; apply allocation_agree_refl.
            - destruct (StoresA m ltac:(lia)) as [st Store].
              eapply allocation_agree_except_weaken.
              2:{ eapply runtime_store_one_except; [exact LayoutT|exact Store|exact (OffsetA m ltac:(lia))|apply IHm; lia]. }
              intros addr [[j [Hj Hc]]|Hrng]; [exists j; split; [lia|exact Hc]|exists m; split; [lia|exact Hrng]]. }
          eapply allocation_agree_except_weaken.
          2:{ eapply allocation_agree_except_trans;
                [apply (allocation_agree_except_of_agree _ _ _ (fun _ => False)); exact (EquivB aT)|].
              rewrite <- LastA; apply Hacc; lia. }
          intros addr [[]|[j [Hj Hc]]]; exists j; split; [lia|exact Hc].
        + intros j Hj; eapply index_cells_agree_trans; [apply (CellsA j (R * P)); lia|].
          assert (PresentN : sA (R * P)%nat aT <> None).
          { destruct (CellsA j (R * P) ltac:(lia) ltac:(lia) _ (OffsetA j ltac:(lia))) as [_ [b [_ [Hb _]]]].
            unfold aT; rewrite Hb; discriminate. }
          apply index_cells_agree_allocation; [exact PresentN|rewrite LastA; apply allocation_agree_sym; exact (EquivB aT)].
      - destruct (IH ltac:(lia)) as [InvBk [InvFk [Exk Cellsk]]].
        destruct (EventK k ltac:(lia)) as [EAc [EFc [fcA [fcF [TopAc [TopBc [PresCA [OutIdx [RunCA RunCF]]]]]]]]].
        destruct (loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia)) as [_ StepB'].
        replace (0 + Z.of_nat k * 1)%Z with (Z.of_nat k) in StepB' by lia.
        destruct (nest_prune_event_core EAc EB EFc (Z.of_nat k) _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bT dT _ _
          TopAc TopBc (PresCA _ _ EAT) EBT LayoutT EBU LayoutT
          (views_outside_preserved _ _ _ _ _ PresCA LoadsA_EA) LoadsB' Global
          (OutsideA k ltac:(lia)) (fun id H _ => InvBk id H) (fun id H _ => InvFk id H)
          ltac:(rewrite Hdrop; discriminate) OutIdx RunCA StepB' RunCF (Cellsk k ltac:(lia)))
          as [_ [u [mF2 [_ [StoreB [StoreF [_ [_ DropF]]]]]]]].
        rewrite (DropF Hdrop) in StoreF.
        pose proof (OffsetA k ltac:(lia)) as Hoffk.
        repeat split.
        + intros id Diff; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreB Diff)|apply InvBk; exact Diff].
        + intros id Diff; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreF Diff)|apply InvFk; exact Diff].
        + eapply allocation_agree_except_weaken.
          2:{ eapply runtime_store_same_except; [exact LayoutT|exact StoreB|exact StoreF|exact Hoffk|exact Exk]. }
          intros addr [[j [Hj Hc]] Hnot].
          destruct (Nat.eq_dec j k) as [->|Hne]; [contradiction|exists j; split; [lia|exact Hc]].
        + intros j Hj; eapply index_cells_agree_trans; [apply Cellsk; lia|].
          eapply runtime_store_disjoint_cells; [exact LayoutT|exact StoreB|exact (OffsetA j ltac:(lia))|exact Hoffk|].
          assert (Hdist : normalize_bits iw Index (Z.of_nat j) <> normalize_bits iw Index (Z.of_nat k)).
          { intro E; apply normalize_index_injective in E; [nia|apply Range; lia|apply Range; lia]. }
          pose proof (storage_bytes_positive (view_element dT)) as Hpos.
          destruct (Z.lt_total (normalize_bits iw Index (Z.of_nat j)) (normalize_bits iw Index (Z.of_nat k)))
            as [L|[E|R']]; [right; nia|contradiction|left; nia]. }
    destruct (InvInplace (R * P) (le_n _)) as [InvBn [InvFn [Exn _]]].
    rewrite LastB, LastF in *; cbn; intros id.
    destruct (Nat.eq_dec id aT) as [->|Diff].
    + eapply allocation_agree_of_except; [|exact Exn]; intros addr [j [Hj _]]; lia.
    + eapply allocation_agree_trans; [apply InvBn; exact Diff|].
      eapply allocation_agree_trans; [apply Global; exact Diff|apply allocation_agree_sym; apply InvFn; exact Diff].
  - (* Disjoint *)
    pose proof (DistinctMode eq_refl) as DistinctTU.
    assert (InvDisj : forall k, (k <= R * P)%nat -> fusion_invariant keep aT aU M0 MB0 (sA k) (sB k) (sF k)).
    { induction k as [|k IH]; intros Hk.
      - rewrite FirstA, FirstB, FirstF; repeat split; try (intros; apply allocation_agree_refl).
        apply allocation_agree_sym; apply Global; intro E; apply DistinctTU; symmetry; exact E.
      - destruct (IH ltac:(lia)) as [InvAk [InvBk [InvF1k [InvF2k InvF3k]]]].
        destruct (EventK k ltac:(lia)) as [EAc [EFc [fcA [fcF [TopAc [TopBc [PresCA [OutIdx [RunCA RunCF]]]]]]]]].
        destruct (loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia)) as [_ StepB'].
        replace (0 + Z.of_nat k * 1)%Z with (Z.of_nat k) in StepB' by lia.
        assert (Cells : index_cells_agree iw dT [make_bits iw Index (Z.of_nat k)] (sA (S k)) (sB k)).
        { eapply index_cells_agree_trans; [apply (CellsA k (R * P)); lia|].
          assert (PresentN : sA (R * P)%nat aT <> None).
          { destruct (CellsA k (R * P) ltac:(lia) ltac:(lia) _ (OffsetA k ltac:(lia))) as [_ [b [_ [Hb _]]]].
            unfold aT; rewrite Hb; discriminate. }
          eapply index_cells_agree_trans; [apply index_cells_agree_allocation; [exact PresentN|rewrite LastA; apply allocation_agree_sym; exact (EquivB aT)]|].
          apply index_cells_agree_allocation.
          - intro Missing; change (view_allocation dT) with aT in Missing; pose proof (EquivB aT) as E; unfold allocation_agree in E.
            rewrite Missing, <- LastA in E; destruct (sA (R * P)%nat aT); [exact E|exact (PresentN eq_refl)].
          - apply allocation_agree_sym; apply InvBk; exact DistinctTU. }
        destruct (nest_prune_event_core EAc EB EFc (Z.of_nat k) _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bU dU _ _
          TopAc TopBc (PresCA _ _ EAT) EBT LayoutT EBU LayoutU
          (views_outside_preserved _ _ _ _ _ PresCA LoadsA_EA) LoadsB' Global
          InvAk (fun id _ H => InvBk id H) InvF1k InvF3k OutIdx RunCA StepB' RunCF Cells)
          as [stored [u [mF2 [StoreA [StoreB [StoreF [FrameK [KeepT _]]]]]]]].
        assert (AgreeU : allocation_agree (sB k) mF2 aU).
        { eapply allocation_agree_trans; [apply allocation_agree_sym; exact InvF2k|].
          apply allocation_agree_eq; symmetry; apply FrameK; intro E; apply DistinctTU; symmetry; exact E. }
        destruct (runtime_store_agree _ _ _ _ _ _ _ _ _ _ LayoutU AgreeU StoreB) as [other [Other AgreeU']].
        rewrite StoreF in Other; injection Other as <-.
        repeat split.
        + intros id Diff; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreA Diff)|apply InvAk; exact Diff].
        + intros id Diff; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreB Diff)|apply InvBk; exact Diff].
        + intros id Hnt Hnu; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreF Hnu)|].
          eapply allocation_agree_trans; [apply allocation_agree_eq; apply FrameK; exact Hnt|apply InvF1k; assumption].
        + apply allocation_agree_sym; exact AgreeU'.
        + intros Hk'; eapply allocation_agree_trans;
            [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreF DistinctTU)|].
          apply allocation_agree_sym; apply KeepT; exact Hk'. }
    destruct (InvDisj (R * P) (le_n _)) as [_ [InvBn [InvF1n [InvF2n InvF3n]]]].
    rewrite LastB, LastF in *; cbn; destruct keep.
    + intros id; destruct (Nat.eq_dec id aT) as [->|NotT].
      * eapply allocation_agree_trans; [apply InvBn; exact DistinctTU|].
        eapply allocation_agree_trans; [exact (EquivB aT)|rewrite <- LastA; apply allocation_agree_sym; exact (InvF3n eq_refl)].
      * destruct (Nat.eq_dec id aU) as [->|NotU]; [apply allocation_agree_sym; exact InvF2n|].
        eapply allocation_agree_trans; [apply InvBn; exact NotU|].
        eapply allocation_agree_trans; [apply Global; exact NotT|apply allocation_agree_sym; apply InvF1n; assumption].
    + intros id NotT; destruct (Nat.eq_dec id aU) as [->|NotU]; [apply allocation_agree_sym; exact InvF2n|].
      eapply allocation_agree_trans; [apply InvBn; exact NotU|].
      eapply allocation_agree_trans; [apply Global; exact NotT|apply allocation_agree_sym; apply InvF1n; assumption].
Qed.
End NestPrune.

Record same_index_prune_nest_plan := {
  spnp_A : nest_loop; spnp_B : store_loop; spnp_F : nest_loop;
  spnp_TB : nat; spnp_positionT : nat; spnp_positionTB : nat; spnp_positionU : nat;
  spnp_PA : list structured_instruction; spnp_PB : list structured_instruction;
  spnp_FA : list structured_instruction; spnp_K : list structured_instruction;
  spnp_FB : list structured_instruction;
  spnp_liveA : list nat; spnp_liveB : list nat;
  spnp_sigma : list (nat * nat); spnp_rho : list (nat * nat);
}.

Definition same_index_prune_nest_extract (paramsA : list (nat * runtime_type)) bodyA
    (paramsB : list (nat * runtime_type)) bodyB (paramsF : list (nat * runtime_type)) bodyF
    (linked linkAF linkBF : nat -> nat -> bool) (keep : bool) : option same_index_prune_nest_plan :=
  match describe_nest_loop bodyA, describe_store_loop bodyB, describe_nest_loop bodyF with
  | Some A, Some B, Some F =>
      let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
      match find_position (nl_view A) idsA with
      | Some pT =>
          match find (fun q => linked pT q) (seq 0 (length idsB)) with
          | Some qT =>
              match nth_error idsB qT, find_position (sl_view B) idsB with
              | Some TB, Some qU =>
                  let PA := firstn (length (nl_prefix A)) (nl_prefix F) in
                  let PB := skipn (length (nl_prefix A)) (nl_prefix F) in
                  let FA := firstn (length (nl_body A)) (nl_body F) in
                  let R1 := skipn (length (nl_body A)) (nl_body F) in
                  let K := firstn (if keep then 1 else 0) R1 in
                  let FB := skipn (if keep then 1 else 0) R1 in
                  let '(liveA, mapA) := infer_param_map idsA idsF linkAF in
                  let '(liveB, mapB) := infer_param_map idsB idsF linkBF in
                  let otherB := consumer_other_instrs TB (sl_induction B) (sl_body B) in
                  let elimB := consumer_t_load_ids TB (sl_induction B) (sl_body B) in
                  let sigma :=
                    mapA ++
                    combine (list_ids (nl_prefix A)) (list_ids PA) ++
                    combine [nl_lower A; nl_upper A; nl_step A; nl_row A;
                             nl_clower A; nl_cupper A; nl_cstep A; nl_column A]
                            [nl_lower F; nl_upper F; nl_step F; nl_row F;
                             nl_clower F; nl_cupper F; nl_cstep F; nl_column F] ++
                    combine (list_ids (nl_setup A)) (list_ids (nl_setup F)) ++
                    combine (fold_list_ids (nl_body A)) (fold_list_ids FA) in
                  let rho :=
                    [(sl_induction B, nl_index F)] ++
                    map (fun x => (x, rename_of sigma (nl_value A))) elimB ++
                    mapB ++
                    combine (list_ids (sl_prefix B)) (list_ids PB) ++
                    combine (list_ids otherB) (list_ids FB) in
                  Some {| spnp_A := A; spnp_B := B; spnp_F := F; spnp_TB := TB;
                          spnp_positionT := pT; spnp_positionTB := qT; spnp_positionU := qU;
                          spnp_PA := PA; spnp_PB := PB; spnp_FA := FA; spnp_K := K; spnp_FB := FB;
                          spnp_liveA := liveA; spnp_liveB := liveB;
                          spnp_sigma := sigma; spnp_rho := rho |}
              | _, _ => None
              end
          | None => None
          end
      | None => None
      end
  | _, _, _ => None
  end.

Definition nest_prune_counts (paramsA paramsB : list (nat * runtime_type))
    (fixedA fixedB : nat -> option Z) (A : nest_loop) (B : store_loop) :=
  match fixed_value (map fst paramsA) (nest_facts_of A) fixedA (nl_upper A),
        literal_of (nest_facts_of A) (nl_cupper A),
        fixed_value (map fst paramsB) (affine_prefix_facts [] (sl_prefix B)) fixedB (sl_upper B) with
  | Some zR, Some zP, Some zB => Some (zR, zP, zB)
  | _, _, _ => None
  end.

Definition same_index_prune_nest_checkb (inplace : bool) (iw : index_width)
    (paramsA paramsB paramsF : list (nat * runtime_type))
    (sepAB linked linkAF linkBF : nat -> nat -> bool)
    (fixedA fixedB : nat -> option Z) (keep : bool) (plan : same_index_prune_nest_plan) : bool :=
  let A := spnp_A plan in let B := spnp_B plan in let F := spnp_F plan in
  let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
  let sigma := rename_of (spnp_sigma plan) in let rho := rename_of (spnp_rho plan) in
  let liveA := spnp_liveA plan in let liveB := spnp_liveB plan in
  let topA0 := liveA ++ fusion_result_ids (nl_prefix A) in
  let topR := topA0 ++ nl_row A :: fusion_result_ids (nl_setup A) in
  let topA := topR ++ [nl_column A] in
  let suppA := topA ++ fusion_result_ids (nl_body A) in
  let live_topB := fusion_result_ids (sl_prefix B) ++ liveB in
  let facts0 := nest_facts_of A in
  let factsB := affine_prefix_facts [] (sl_prefix B) in
  match nest_prune_counts paramsA paramsB fixedA fixedB A B with
  | None => false
  | Some (zR, zP, zB) =>
      (Z.leb 0 zR && Z.ltb zR (scalar_half iw Index) && Z.leb 0 zP && Z.ltb zP (scalar_half iw Index) &&
       Z.eqb zB (zR * zP) && Z.ltb zB (scalar_half iw Index) && Z.ltb 1 (scalar_half iw Index)) &&
      (forallb fusion_primitiveb (nl_prefix A)) && (forallb fusion_primitiveb (sl_prefix B)) &&
      (forallb fusion_primitiveb (nl_setup A)) && (forallb fold_instructionb (nl_body A)) &&
      (nat_list_eqb (fusion_load_views (nl_prefix A)) []) &&
      (nat_list_eqb (fusion_load_views (sl_prefix B)) []) &&
      (nat_list_eqb (fusion_load_views (nl_setup A)) []) &&
      (param_map_okb idsA idsF linkAF sigma liveA) &&
      (param_map_okb idsB idsF linkBF rho liveB) &&
      (renamed_primitivesb topA0 sigma (nl_prefix A) (spnp_PA plan)) &&
      (prim_list_renamedb liveB rho (sl_prefix B) (spnp_PB plan)) &&
      (renamed_primitivesb topR sigma (nl_setup A) (nl_setup F)) &&
      (renamed_foldsb suppA sigma (nl_body A) (spnp_FA plan)) &&
      (subst_loads_renamedb (sl_induction B :: live_topB) rho (spnp_TB plan) (sl_induction B)
         (sigma (nl_value A)) (sl_body B) (spnp_FB plan)) &&
      (instructions_eqb (spnp_K plan) (keep_store keep (sigma (nl_view A)) (sigma (nl_value A)) (sigma (nl_index A)))) &&
      (nat_list_eqb [nl_lower F; nl_upper F; nl_step F; nl_row F; nl_clower F; nl_cupper F; nl_cstep F; nl_column F]
        (map sigma [nl_lower A; nl_upper A; nl_step A; nl_row A; nl_clower A; nl_cupper A; nl_cstep A; nl_column A])) &&
      (Nat.eqb (nl_view F) (rho (sl_view B))) && (Nat.eqb (nl_value F) (rho (sl_value B))) &&
      (Nat.eqb (nl_index F) (sigma (nl_index A))) &&
      (Nat.eqb (rho (sl_induction B)) (sigma (nl_index A))) &&
      (scoped_injectiveb (suppA ++ fold_inner (nl_body A)) sigma) &&
      (negb (memb (sl_induction B) live_topB)) &&
      (negb keep || memb (nl_view A) topA) &&
      (memb (nl_value A) suppA) && (memb (nl_index A) suppA) &&
      (memb (sl_view B) live_topB) &&
      (memb (sl_value B) (fusion_result_ids (sl_body B) ++ sl_induction B :: live_topB)) &&
      (forallb (fun id => memb id topA0) [nl_lower A; nl_upper A; nl_step A; nl_clower A; nl_cupper A; nl_cstep A]) &&
      (literal_isb facts0 (nl_lower A) 0 && literal_isb facts0 (nl_step A) 1 &&
       literal_isb facts0 (nl_clower A) 0 && literal_isb facts0 (nl_cstep A) 1 &&
       literal_isb factsB (sl_lower B) 0 && literal_isb factsB (sl_step B) 1) &&
      (match affine_lookup (nest_index_facts A) (nl_index A) with
       | Some e => affine_eqb e {| affine_row := zP; affine_column := 1; affine_constant := 0 |}
       | None => false
       end) &&
      (rank_one_positionb paramsA (nl_view A) (spnp_positionT plan)) &&
      (linked (spnp_positionT plan) (spnp_positionTB plan)) &&
      (option_nat_eqb (nth_error idsA (spnp_positionT plan)) (Some (nl_view A))) &&
      (option_nat_eqb (nth_error idsB (spnp_positionTB plan)) (Some (spnp_TB plan))) &&
      (option_nat_eqb (nth_error idsB (spnp_positionU plan)) (Some (sl_view B))) &&
      (if inplace then negb keep && Nat.eqb (spnp_positionTB plan) (spnp_positionU plan)
       else sepAB (spnp_positionT plan) (length idsA + spnp_positionU plan)) &&
      (forallb (fun view =>
        match find_position view idsA with
        | Some p => sepAB p (spnp_positionT plan) &&
                    (if inplace then true else sepAB p (length idsA + spnp_positionU plan))
        | None => false
        end) (fold_load_views (nl_body A))) &&
      (forallb (fun view =>
        match find_position view idsB with
        | Some q => sepAB (length idsA + q) (spnp_positionT plan) &&
                    (if inplace then true else sepAB (length idsA + q) (length idsA + spnp_positionU plan))
        | None => false
        end) (consumer_other_loads (spnp_TB plan) (sl_induction B) (sl_body B)))
  end.

Definition same_index_prune_nest_check inplace iw paramsA bodyA paramsB bodyB paramsF bodyF
    sepAB linked linkAF linkBF fixedA fixedB keep : option same_index_prune_nest_plan :=
  match same_index_prune_nest_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF keep with
  | Some plan =>
      if same_index_prune_nest_checkb inplace iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB keep plan
      then Some plan else None
  | None => None
  end.

Theorem same_index_prune_nest_kernel_fusion :
  forall inplace iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA
         (sepAB linked linkAF linkBF : nat -> nat -> bool) (fixedA fixedB : nat -> option Z)
         (keep : bool) plan argsA argsB argsF argumentsA argumentsB argumentsF entries
         fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF,
    check_execution_context iw context = Returned tt ->
    same_index_prune_nest_check inplace iw paramsA bodyA paramsB bodyB paramsF bodyF
      sepAB linked linkAF linkBF fixedA fixedB keep = Some plan ->
    (forall p q, linked p q = true -> nth_error argsA p = nth_error argsB q) ->
    (forall p f, linkAF p f = true -> nth_error argsA p = nth_error argsF f) ->
    (forall q f, linkBF q f = true -> nth_error argsB q = nth_error argsF f) ->
    (forall p z, fixedA p = Some z -> nth_error argsA p = Some (ScalarBinding (Bits Index z))) ->
    (forall q z, fixedB q = Some z -> nth_error argsB q = Some (ScalarBinding (Bits Index z))) ->
    (forall i j, sepAB i j = true -> argument_separation (argsA ++ argsB) (i, j)) ->
    NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
    attach_arguments paramsA argsA = Returned argumentsA ->
    attach_arguments paramsB argsB = Returned argumentsB ->
    attach_arguments paramsF argsF = Returned argumentsF ->
    input_contract_valid iw cfg (map snd paramsA) schemaA argsA entries ->
    byte_memory_equiv MB0 finalA ->
    eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0 = Returned (vA, finalA) ->
    eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0 = Returned (vB, finalB) ->
    eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0 = Returned (vF, finalF) ->
    exists view, argument_view argsA (spnp_positionT plan) = Some view /\
      (if inplace || keep then byte_memory_equiv finalB finalF
       else byte_memory_equiv_outside (view_allocation view) finalB finalF).
Proof.
  intros inplace iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA
    sepAB linked linkAF linkBF fixedA fixedB keep plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries
    fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF
    Context Check Linked LinkAF LinkBF FixedArgsA FixedArgsB SepAB IdsA IdsB IdsF
    AttachA AttachB AttachF ContractA EquivB RunA RunB RunF.
  unfold same_index_prune_nest_check in Check.
  destruct (same_index_prune_nest_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF keep)
    as [found|] eqn:Extract; [|discriminate].
  destruct (same_index_prune_nest_checkb inplace iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB keep found)
    eqn:Valid; [|discriminate].
  injection Check as ->.
  assert (ExtProps :
    describe_nest_loop bodyA = Some (spnp_A plan) /\
    describe_store_loop bodyB = Some (spnp_B plan) /\
    describe_nest_loop bodyF = Some (spnp_F plan) /\
    nl_prefix (spnp_F plan) = spnp_PA plan ++ spnp_PB plan /\
    nl_body (spnp_F plan) = spnp_FA plan ++ spnp_K plan ++ spnp_FB plan).
  { unfold same_index_prune_nest_extract in Extract.
    destruct (describe_nest_loop bodyA) as [A|]; [|discriminate].
    destruct (describe_store_loop bodyB) as [B|]; [|discriminate].
    destruct (describe_nest_loop bodyF) as [F|]; [|discriminate].
    destruct (find_position (nl_view A) (map fst paramsA)) as [pT|]; [|discriminate].
    destruct (find (fun q => linked pT q) (seq 0 (length (map fst paramsB)))) as [qT|]; [|discriminate].
    destruct (nth_error (map fst paramsB) qT) as [TB|]; [|discriminate].
    destruct (find_position (sl_view B) (map fst paramsB)) as [qU|]; [|discriminate].
    destruct (infer_param_map (map fst paramsA) (map fst paramsF) linkAF) as [liveA mapA].
    destruct (infer_param_map (map fst paramsB) (map fst paramsF) linkBF) as [liveB mapB].
    injection Extract as <-; cbn.
    repeat split; [symmetry; apply firstn_skipn|rewrite firstn_skipn; symmetry; apply firstn_skipn]. }
  destruct ExtProps as [DescA [DescB [DescF [ShapeP ShapeF]]]].
  apply describe_nest_loop_sound in DescA, DescF; apply describe_store_loop_sound in DescB.
  unfold same_index_prune_nest_checkb in Valid; cbv beta zeta in Valid.
  destruct (nest_prune_counts paramsA paramsB fixedA fixedB (spnp_A plan) (spnp_B plan)) as [[[zR zP] zB]|] eqn:Counts; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[R1 R2] R3] R4] R5] R6] R7] PrimPrefixA] PrimPrefixB] PrimSetup] FoldA] LoadFreeA] LoadFreeB] LoadFreeSetup] MapAOk] MapBOk] RenamedPrefixA] RenamedPrefixB] RenamedSetup] RenamedA] SubstB] KeepShape] SkeletonF] ViewF] ValueF] IndexF] LinkIndex] InjectiveA] FreshIB] KeepView] ValueA] IndexA] OutputB] OutputValue] BoundsA] [[[[[L1 L2] L3] L4] L5] L6]] OutIndex] RankT] LinkT] PosT] PosTB] PosU] ModeSep] SepLoadsA] SepLoadsB].
  apply Z.leb_le in R1, R3; apply Z.ltb_lt in R2, R4, R6, R7; apply Z.eqb_eq in R5.
  apply renamed_primitivesb_sound in RenamedPrefixA, RenamedSetup.
  apply renamed_foldsb_sound in RenamedA.
  apply nat_list_eqb_spec in LoadFreeA, LoadFreeB, LoadFreeSetup, SkeletonF.
  apply Nat.eqb_eq in ViewF, ValueF, IndexF, LinkIndex.
  apply instructions_eqb_sound in KeepShape.
  apply scoped_injectiveb_sound in InjectiveA.
  apply Bool.negb_true_iff in FreshIB.
  apply literal_isb_sound in L1, L2, L3, L4, L5, L6.
  destruct (affine_lookup (nest_index_facts (spnp_A plan)) (nl_index (spnp_A plan))) as [e|] eqn:OutE; [|discriminate].
  apply affine_eqb_sound in OutIndex; subst e.
  set (A := spnp_A plan) in *; set (B := spnp_B plan) in *; set (F := spnp_F plan) in *.
  set (TB := spnp_TB plan) in *; set (pT := spnp_positionT plan) in *; set (qT := spnp_positionTB plan) in *; set (qU := spnp_positionU plan) in *.
  set (liveA := spnp_liveA plan) in *; set (liveB := spnp_liveB plan) in *.
  set (sigma := rename_of (spnp_sigma plan)) in *; set (rho := rename_of (spnp_rho plan)) in *.
  cbn [map] in SkeletonF; injection SkeletonF as E1 E2 E3 E4 E5 E6 E7 E8.
  apply memb_sound in ValueA, IndexA, OutputB, OutputValue.
  apply option_nat_eqb_sound in PosT, PosTB, PosU.
  assert (BoundsA' : Forall (fun id => In id (liveA ++ fusion_result_ids (nl_prefix A)))
    [nl_lower A; nl_upper A; nl_step A; nl_clower A; nl_cupper A; nl_cstep A]).
  { apply Forall_forall; intros id M; rewrite forallb_forall in BoundsA; apply memb_sound; exact (BoundsA id M). }
  unfold nest_prune_counts in Counts.
  destruct (fixed_value (map fst paramsA) (nest_facts_of A) fixedA (nl_upper A)) as [zR'|] eqn:FA; [|discriminate].
  destruct (literal_of (nest_facts_of A) (nl_cupper A)) as [zP'|] eqn:FP; [|discriminate].
  destruct (fixed_value (map fst paramsB) (affine_prefix_facts [] (sl_prefix B)) fixedB (sl_upper B)) as [zB'|] eqn:FB; [|discriminate].
  injection Counts as -> -> ->.
  set (EA0 := argument_environment argumentsA); set (EB0 := argument_environment argumentsB); set (EF0 := argument_environment argumentsF).
  pose proof (attach_length _ _ _ AttachA) as LengthA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkAF IdsA IdsF AttachA AttachF MapAOk) as ParamsA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkBF IdsB IdsF AttachB AttachF MapBOk) as ParamsB.
  destruct (attach_lookup _ _ _ _ _ IdsA AttachA PosT) as [bT [ValueT EnvT]].
  destruct (attach_lookup _ _ _ _ _ IdsB AttachB PosTB) as [bT' [ValueTB EnvTB]].
  rewrite <- (Linked _ _ LinkT), ValueT in ValueTB; injection ValueTB as <-.
  destruct (attach_lookup _ _ _ _ _ IdsB AttachB PosU) as [bU [ValueU EnvU]].
  unfold rank_one_positionb in RankT.
  destruct (find_iteration_view paramsA (nl_view A)) as [[[found width] extent]|] eqn:View; [|discriminate].
  apply Nat.eqb_eq in RankT; subst found.
  destruct (find_iteration_view_sound _ _ _ _ _ View) as [ty [ParamTy Shape]].
  assert (Signature : nth_error (map snd paramsA) pT = Some ty) by (rewrite nth_error_map, ParamTy; reflexivity).
  assert (Layout : exists dT, runtime_view_layout bT = Some dT /\ argument_view argsA pT = Some dT /\
    view_offset dT = 0%Z /\ view_strides dT = [1%Z]).
  { destruct (iteration_view_shape_sound _ _ _ Shape) as [->|[format ->]].
    - destruct (input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
        as [view [allocation [-> [Arg [_ [_ [_ [_ [_ [_ [Off [_ Str]]]]]]]]]]]].
      exists view; auto.
    - destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
        as [view [allocation [-> [Arg [_ [_ [_ [_ [_ [_ [Off [_ [Str _]]]]]]]]]]]]].
      exists view; auto. }
  destruct Layout as [dT [LayoutT [ArgT [OffsetT StridesT]]]].
  assert (ValueT' : nth_error (argsA ++ argsB) pT = Some bT)
    by (rewrite nth_error_app1 by (eapply nth_error_bound; exact ValueT); exact ValueT).
  assert (ValueU' : nth_error (argsA ++ argsB) (length (map fst paramsA) + qU) = Some bU).
  { rewrite nth_error_app2 by lia; rewrite LengthA.
    replace (length (map fst paramsA) + qU - length (map fst paramsA)) with qU by lia; exact ValueU. }
  assert (OutLayout : exists dU, runtime_view_layout bU = Some dU /\
      (inplace = true -> keep = false /\ bU = bT /\ dU = dT) /\
      (inplace = false -> view_allocation dT <> view_allocation dU)).
  { destruct inplace.
    - apply Bool.andb_true_iff in ModeSep as [Hdrop Hsame]; apply Bool.negb_true_iff in Hdrop; apply Nat.eqb_eq in Hsame.
      rewrite <- Hsame, <- (Linked _ _ LinkT), ValueT in ValueU; injection ValueU as <-.
      exists dT; split; [exact LayoutT|split; [intros _; auto|discriminate]].
    - destruct (sepAB_lookup _ _ _ _ _ SepAB ModeSep) as [lv [rv [Lv [Rv Hdist]]]].
      rewrite (argument_view_layout _ _ _ ValueT'), LayoutT in Lv; injection Lv as <-.
      rewrite (argument_view_layout _ _ _ ValueU') in Rv.
      exists rv; split; [exact Rv|split; [discriminate|intros _; exact Hdist]]. }
  destruct OutLayout as [dU [LayoutU [InplaceMode DistinctMode]]].
  assert (LoadsA : views_outside (fold_load_views (nl_body A)) EA0 (view_allocation dT) (view_allocation dU)).
  { intros view Hv; rewrite forallb_forall in SepLoadsA; specialize (SepLoadsA view Hv).
    destruct (find_position view (map fst paramsA)) as [p|] eqn:Ep; [|discriminate].
    apply Bool.andb_true_iff in SepLoadsA as [SepT SepU]; apply find_position_sound in Ep.
    destruct (attach_lookup _ _ _ _ _ IdsA AttachA Ep) as [val [Val Env]].
    assert (ValP : nth_error (argsA ++ argsB) p = Some val)
      by (rewrite nth_error_app1 by (eapply nth_error_bound; exact Val); exact Val).
    destruct (sepAB_lookup _ _ _ _ _ SepAB SepT) as [lv [tv [Lv [Tv Dt]]]].
    rewrite (argument_view_layout _ _ _ ValP) in Lv.
    rewrite (argument_view_layout _ _ _ ValueT'), LayoutT in Tv; injection Tv as <-.
    exists val, lv; repeat split; try assumption.
    destruct inplace.
    - destruct (InplaceMode eq_refl) as [_ [_ ->]]; exact Dt.
    - destruct (sepAB_lookup _ _ _ _ _ SepAB SepU) as [lv' [uv [Lv' [Uv Du]]]].
      rewrite (argument_view_layout _ _ _ ValP), Lv in Lv'; injection Lv' as <-.
      rewrite (argument_view_layout _ _ _ ValueU'), LayoutU in Uv; injection Uv as <-; exact Du. }
  assert (LoadsB : views_outside (consumer_other_loads TB (sl_induction B) (sl_body B)) EB0 (view_allocation dT) (view_allocation dU)).
  { intros view Hv; rewrite forallb_forall in SepLoadsB; specialize (SepLoadsB view Hv).
    destruct (find_position view (map fst paramsB)) as [q|] eqn:Eq; [|discriminate].
    apply Bool.andb_true_iff in SepLoadsB as [SepT SepU]; apply find_position_sound in Eq.
    destruct (attach_lookup _ _ _ _ _ IdsB AttachB Eq) as [val [Val Env]].
    assert (ValQ : nth_error (argsA ++ argsB) (length (map fst paramsA) + q) = Some val).
    { rewrite nth_error_app2 by lia; rewrite LengthA.
      replace (length (map fst paramsA) + q - length (map fst paramsA)) with q by lia; exact Val. }
    destruct (sepAB_lookup _ _ _ _ _ SepAB SepT) as [lv [tv [Lv [Tv Dt]]]].
    rewrite (argument_view_layout _ _ _ ValQ) in Lv.
    rewrite (argument_view_layout _ _ _ ValueT'), LayoutT in Tv; injection Tv as <-.
    exists val, lv; repeat split; try assumption.
    destruct inplace.
    - destruct (InplaceMode eq_refl) as [_ [_ ->]]; exact Dt.
    - destruct (sepAB_lookup _ _ _ _ _ SepAB SepU) as [lv' [uv [Lv' [Uv Du]]]].
      rewrite (argument_view_layout _ _ _ ValQ), Lv in Lv'; injection Lv' as <-.
      rewrite (argument_view_layout _ _ _ ValueU'), LayoutU in Uv; injection Uv as <-; exact Du. }
  pose proof (fixed_value_sound _ _ _ _ _ _ _ IdsA AttachA FixedArgsA FA) as FixedA'.
  pose proof (fixed_value_sound _ _ _ _ _ _ _ IdsB AttachB FixedArgsB FB) as FixedB'.
  pose proof (literal_of_sound _ _ _ FP) as LitHiC.
  assert (HfrB : ~ In (sl_induction B) (fusion_result_ids (sl_prefix B) ++ liveB))
    by (intro H; apply memb_complete in H; congruence).
  rewrite DescA in RunA; rewrite DescB in RunB.
  rewrite DescF, ShapeP, ShapeF, KeepShape, E1, E2, E3, E4, E5, E6, E7, E8, ViewF, ValueF, IndexF in RunF.
  exists dT; split; [exact ArgT|].
  exact (nest_prune_region iw cfg context Context keep sigma rho liveA liveB
    (nl_prefix A) (sl_prefix B) (spnp_PA plan) (spnp_PB plan)
    (nl_setup A) (nl_setup F) (nl_body A) (sl_body B) (spnp_FA plan) (spnp_FB plan)
    (nl_lower A) (nl_upper A) (nl_step A) (nl_row A) (nl_clower A) (nl_cupper A) (nl_cstep A) (nl_column A)
    (nl_view A) (nl_value A) (nl_index A)
    (sl_lower B) (sl_upper B) (sl_step B) (sl_induction B) TB (sl_view B) (sl_value B)
    PrimPrefixA PrimPrefixB PrimSetup FoldA LoadFreeA LoadFreeB LoadFreeSetup
    RenamedPrefixA RenamedPrefixB RenamedSetup RenamedA SubstB InjectiveA HfrB
    ltac:(intros Hk; subst keep; cbn in KeepView; apply memb_sound; exact KeepView)
    ValueA IndexA OutputB OutputValue BoundsA' LinkIndex
    inplace zR zP zB EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF bT dT bU dU
    InplaceMode DistinctMode (conj R1 R2) (conj R3 R4) R5 R6 R7
    L1 L2 L3 L4 L5 L6 FixedA' LitHiC FixedB' OutE
    ParamsA ParamsB EnvT EnvTB LayoutT OffsetT StridesT EnvU LayoutU LoadsA LoadsB EquivB RunA RunB RunF).
Qed.
