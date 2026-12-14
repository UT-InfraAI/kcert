(** * Unrolling helpers for keep-mode same-group fusion (#1639).
    [nest_unroll]: a row/column nest with a constant row count [R] and column count [P] runs as one flat
    sequence of [R*P] column iterations; each row's environment is its setup's result.
    [group_region_returned]: a primitive block followed by two loops.
    [stores_run_effect]: the same trailing stores in two runs form a [group_effect]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop SameIndexIteration SameIndexFold
  SameIndexNest SameGroupEffect SameGroupStores.
Import ListNotations.

Section Unroll.
Variables (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.

(** The bounds of the nest are fixed by the prefix: [lo = 0], [st = 1], [hi = zR], [clo = 0], [cst = 1],
    [chi = zP] in the environment after any run of the primitive prefix. *)
Definition nest_values (prefix:list structured_instruction) E0 M0 lo hi st clo chi cst (zR zP:Z) :=
  forall E fP rP, eval_instruction_prefix fP iw cfg context prefix E0 M0 = Returned (rP, (E, M0)) ->
    E lo = Some (ScalarBinding (make_bits iw Index 0%Z)) /\ E st = Some (ScalarBinding (make_bits iw Index 1%Z)) /\
    E hi = Some (ScalarBinding (make_bits iw Index zR)) /\ E clo = Some (ScalarBinding (make_bits iw Index 0%Z)) /\
    E cst = Some (ScalarBinding (make_bits iw Index 1%Z)) /\ E chi = Some (ScalarBinding (make_bits iw Index zP)).

Theorem nest_unroll_values : forall prefix lo hi st row setup clo chi cst col body fuel E0 M0 values final (zR zP : Z),
  forallb fusion_primitiveb prefix = true -> forallb fusion_primitiveb setup = true ->
  (0 <= zR < scalar_half iw Index)%Z -> (0 < zP < scalar_half iw Index)%Z ->
  nest_values prefix E0 M0 lo hi st clo chi cst zR zP ->
  eval_region_in_context fuel iw cfg context ReturnExit [] (nest_region prefix lo hi st row setup clo chi cst col body) E0 M0
    = Returned (values, final) ->
  exists E fP rP, eval_instruction_prefix fP iw cfg context prefix E0 M0 = Returned (rP, (E, M0)) /\
  exists (ER : nat -> runtime_environment) (s : nat -> byte_memory),
    s 0%nat = M0 /\ s (Z.to_nat zR * Z.to_nat zP)%nat = final /\
    (forall r, (r < Z.to_nat zR)%nat -> exists Er0 fs rs m,
       bind_fresh E row (ScalarBinding (make_bits iw Index (Z.of_nat r))) = Returned Er0 /\
       eval_instruction_prefix fs iw cfg context setup Er0 m = Returned (rs, (ER r, m))) /\
    (forall o, (o < Z.to_nat zR * Z.to_nat zP)%nat -> exists Ec fc,
       bind_fresh (ER (o / Z.to_nat zP)%nat) col (ScalarBinding (make_bits iw Index (Z.of_nat (o mod Z.to_nat zP)))) = Returned Ec /\
       eval_region_in_context fc iw cfg context YieldExit [] body Ec (s o) = Returned ([], s (S o))).
Proof.
  intros prefix lo hi st row setup clo chi cst col body fuel E0 M0 values final zR zP
    PrimPrefix PrimSetup RRange PRange Vals Run.
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Run)
    as [rA [EA [mA0 [loV [hiV [stV [PrefA [LoA [HiA [StA LoopA]]]]]]]]]].
  pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefix PrefA) as ->.
  exists EA, fuel, (S rA); split; [exact PrefA|].
  destruct (Vals _ _ _ PrefA) as [ValLo [ValSt [ValHi [ValClo [ValCst ValChi]]]]].
  pose proof (index_modulus_twice iw) as Twice.
  rewrite (lookup_scalar_some _ _ _ ValLo) in LoA; injection LoA as <-.
  rewrite (lookup_scalar_some _ _ _ ValHi) in HiA; injection HiA as <-.
  rewrite (lookup_scalar_some _ _ _ ValSt) in StA; injection StA as <-.
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopA) as [_ [_ RunLoopA]].
  rewrite (loop_value_make_bits iw 0%Z ltac:(lia)), (loop_value_make_bits iw 1%Z ltac:(lia)),
    (loop_value_make_bits iw zR ltac:(lia)) in RunLoopA.
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopA) as [_ [R [sRA [FirstRA [LastRA LRA]]]]].
  pose proof (loop_run_count_value _ _ _ _ _ LRA (proj1 RRange)) as Rval.
  assert (RE : R = Z.to_nat zR) by lia; subst R.
  set (R := Z.to_nat zR) in *; set (P := Z.to_nat zP).
  assert (Pval : Z.of_nat P = zP) by (unfold P; lia).
  assert (RowData : forall r, (r < R)%nat ->
    exists Er CA, (exists Er0 fs rs m, bind_fresh EA row (ScalarBinding (make_bits iw Index (Z.of_nat r))) = Returned Er0 /\
         eval_instruction_prefix fs iw cfg context setup Er0 m = Returned (rs, (Er, m))) /\
      CA 0%nat = sRA r /\ CA P = sRA (S r) /\
      (forall c, (c < P)%nat -> exists Ec fc,
         bind_fresh Er col (ScalarBinding (make_bits iw Index (Z.of_nat c))) = Returned Ec /\
         eval_region_in_context fc iw cfg context YieldExit [] body Ec (CA c) = Returned ([], CA (S c)))).
  { intros r Hr.
    destruct (loop_run_steps _ _ _ _ _ _ _ LRA r Hr) as [_ StepRA].
    replace (0 + Z.of_nat r * 1)%Z with (Z.of_nat r) in StepRA by lia.
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepRA) as [Er0 [BindRA BodyRA]].
    destruct (row_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context BodyRA)
      as [rc [Er [mr [cloV [chiV [cstV [PrefS [CloA [ChiA [CstA LoopC]]]]]]]]]].
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimSetup PrefS) as ->.
    pose proof (bind_fresh_preserves_existing _ _ _ _ BindRA) as P0.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefS) as P1.
    rewrite (lookup_scalar_some _ _ _ (P1 _ _ (P0 _ _ ValClo))) in CloA; injection CloA as <-.
    rewrite (lookup_scalar_some _ _ _ (P1 _ _ (P0 _ _ ValChi))) in ChiA; injection ChiA as <-.
    rewrite (lookup_scalar_some _ _ _ (P1 _ _ (P0 _ _ ValCst))) in CstA; injection CstA as <-.
    destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopC) as [_ [_ RunC]].
    rewrite (loop_value_make_bits iw 0%Z ltac:(lia)), (loop_value_make_bits iw 1%Z ltac:(lia)),
      (loop_value_make_bits iw zP ltac:(lia)) in RunC.
    destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunC) as [_ [P' [CA [CA0 [CAP LCA]]]]].
    pose proof (loop_run_count_value _ _ _ _ _ LCA ltac:(lia)) as HP.
    assert (P' = P) by lia; subst P'.
    exists Er, CA; split; [exists Er0, rA, (S rc), (sRA r); split; [exact BindRA|exact PrefS]|].
    split; [exact CA0|split; [exact CAP|]].
    intros c Hc; destruct (loop_run_steps _ _ _ _ _ _ _ LCA c Hc) as [_ ScA].
    replace (0 + Z.of_nat c * 1)%Z with (Z.of_nat c) in ScA by lia.
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ ScA) as [Ec [BindC RunC']].
    exists Ec, rc; split; [exact BindC|exact RunC']. }
  set (dE := fun _ : nat => @None runtime_binding).
  set (dC := fun _ : nat => M0).
  destruct (finite_choice _ (dE, dC)
    (fun r '(Er, CA) =>
      (exists Er0 fs rs m, bind_fresh EA row (ScalarBinding (make_bits iw Index (Z.of_nat r))) = Returned Er0 /\
         eval_instruction_prefix fs iw cfg context setup Er0 m = Returned (rs, (Er, m))) /\
      CA 0%nat = sRA r /\ CA P = sRA (S r) /\
      (forall c, (c < P)%nat -> exists Ec fc,
         bind_fresh Er col (ScalarBinding (make_bits iw Index (Z.of_nat c))) = Returned Ec /\
         eval_region_in_context fc iw cfg context YieldExit [] body Ec (CA c) = Returned ([], CA (S c)))) R)
    as [rowF HrowF].
  { intros r Hr; destruct (RowData r Hr) as [Er [CA Hd]]; exists (Er, CA); exact Hd. }
  set (ER := fun r => fst (rowF r)).
  set (CA := fun r => snd (rowF r)).
  assert (HCA : forall r, (r < R)%nat -> CA r 0%nat = sRA r /\ CA r P = sRA (S r)).
  { intros r Hr; unfold CA; pose proof (HrowF r Hr) as H; destruct (rowF r) as [Er C]; tauto. }
  exists ER, (flat_states CA P (R * P) (sRA R)); split.
  - rewrite (flat_states_zero CA sRA R P HCA); exact FirstRA.
  - split; [unfold flat_states; rewrite Nat.ltb_irrefl; exact LastRA|split].
    + intros r Hr; pose proof (HrowF r Hr) as H; unfold ER; destruct (rowF r) as [Er C]; exact (proj1 H).
    + intros o Ho.
      destruct (flat_index R P o Ho) as [Ppos [Osplit [Hmod Hdiv]]].
      destruct (flat_states_step CA sRA R P o HCA Ho) as [Hk HSk].
      rewrite Hk, HSk.
      pose proof (HrowF (o / P)%nat Hdiv) as H.
      unfold ER, CA; destruct (rowF (o / P)%nat) as [Er C]; cbn [fst snd].
      destruct H as [_ [_ [_ Cols]]]; exact (Cols _ Hmod).
Qed.

Theorem nest_unroll : forall prefix lo hi st row setup clo chi cst col body fuel E0 M0 values final (zR zP : Z),
  forallb fusion_primitiveb prefix = true -> forallb fusion_primitiveb setup = true ->
  (0 <= zR < scalar_half iw Index)%Z -> (0 < zP < scalar_half iw Index)%Z ->
  let facts0 := affine_prefix_facts [] prefix in
  affine_lookup facts0 lo = Some (affine_literal 0) ->
  affine_lookup facts0 st = Some (affine_literal 1) ->
  affine_lookup facts0 clo = Some (affine_literal 0) ->
  affine_lookup facts0 cst = Some (affine_literal 1) ->
  affine_lookup facts0 chi = Some (affine_literal zP) ->
  fixed_bound E0 facts0 hi zR ->
  eval_region_in_context fuel iw cfg context ReturnExit [] (nest_region prefix lo hi st row setup clo chi cst col body) E0 M0
    = Returned (values, final) ->
  exists E fP rP, eval_instruction_prefix fP iw cfg context prefix E0 M0 = Returned (rP, (E, M0)) /\
  exists (ER : nat -> runtime_environment) (s : nat -> byte_memory),
    s 0%nat = M0 /\ s (Z.to_nat zR * Z.to_nat zP)%nat = final /\
    (forall r, (r < Z.to_nat zR)%nat -> exists Er0 fs rs m,
       bind_fresh E row (ScalarBinding (make_bits iw Index (Z.of_nat r))) = Returned Er0 /\
       eval_instruction_prefix fs iw cfg context setup Er0 m = Returned (rs, (ER r, m))) /\
    (forall o, (o < Z.to_nat zR * Z.to_nat zP)%nat -> exists Ec fc,
       bind_fresh (ER (o / Z.to_nat zP)%nat) col (ScalarBinding (make_bits iw Index (Z.of_nat (o mod Z.to_nat zP)))) = Returned Ec /\
       eval_region_in_context fc iw cfg context YieldExit [] body Ec (s o) = Returned ([], s (S o))).
Proof.
  intros prefix lo hi st row setup clo chi cst col body fuel E0 M0 values final zR zP
    PrimPrefix PrimSetup RRange PRange facts0 LitLo LitSt LitClo LitCst LitChi FixR Run.
  apply (nest_unroll_values prefix lo hi st row setup clo chi cst col body fuel E0 M0 values final zR zP
    PrimPrefix PrimSetup RRange PRange); [|exact Run].
  intros EA fP rP PrefA.
  assert (Models0 : forall r c, affine_environment_models iw r c facts0 EA).
  { intros r c; exact (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimPrefix)
      (fun id e (H : In (id, e) []) => match H with end) PrefA). }
  pose proof (index_modulus_twice iw) as Twice.
  split; [eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitLo]|].
  split; [eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitSt]|].
  split; [destruct FixR as [Lit|Arg]; [eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact Lit]|]|].
  { rewrite (make_bits_small iw zR) by lia; exact (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Arg). }
  split; [eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitClo]|].
  split; [eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitCst]|].
  eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitChi].
Qed.

(** A primitive block followed by two loops, the group body of the keep-mode fused stage. *)
Definition two_loop_region (X : list structured_instruction) lo1 hi1 st1 i1 body1 lo2 hi2 st2 i2 body2 :=
  fold_right RegionDo
    (RegionDo (ForInstruction lo1 hi1 st1 i1 [] [] [] [] body1)
      (RegionDo (ForInstruction lo2 hi2 st2 i2 [] [] [] [] body2) (RegionEnd YieldExit []))) X.

Theorem two_loop_region_returned : forall X lo1 hi1 st1 i1 body1 lo2 hi2 st2 i2 body2 fuel env memory values final,
  eval_region_in_context fuel iw cfg context YieldExit [] (two_loop_region X lo1 hi1 st1 i1 body1 lo2 hi2 st2 i2 body2)
    env memory = Returned (values, final) ->
  exists rest local middle l1 h1 s1 mid rest2 l2 h2 s2,
    eval_instruction_prefix fuel iw cfg context X env memory = Returned (S rest, (local, middle)) /\
    lookup_scalar local lo1 = Returned l1 /\ lookup_scalar local hi1 = Returned h1 /\ lookup_scalar local st1 = Returned s1 /\
    eval_runtime_for rest iw [] (flat_loop_body iw (eval_region_in_context rest iw cfg context) local i1 body1)
      l1 h1 s1 [] middle = Returned ([], mid) /\
    lookup_scalar local lo2 = Returned l2 /\ lookup_scalar local hi2 = Returned h2 /\ lookup_scalar local st2 = Returned s2 /\
    eval_runtime_for rest2 iw [] (flat_loop_body iw (eval_region_in_context rest2 iw cfg context) local i2 body2)
      l2 h2 s2 [] mid = Returned ([], final).
Proof.
  intros X lo1 hi1 st1 i1 body1 lo2 hi2 st2 i2 body2 fuel env memory values final Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [remaining [local [middle [Prefix Tail]]]].
  destruct remaining as [|rest]; cbn [eval_region_in_context] in Tail; rewrite Context in Tail; cbn [bind_execution] in Tail;
    [discriminate|].
  unfold eval_instruction_in_context in Tail; rewrite Context in Tail; cbn [bind_execution] in Tail.
  destruct (lookup_scalar local lo1) as [l1|r| |r|r] eqn:L1; cbn [bind_execution] in Tail; try discriminate.
  destruct (lookup_scalar local hi1) as [h1|r| |r|r] eqn:H1; cbn [bind_execution] in Tail; try discriminate.
  destruct (lookup_scalar local st1) as [s1|r| |r|r] eqn:S1; cbn [bind_execution] in Tail; try discriminate.
  cbn [lookup_bindings bind_execution length Nat.eqb andb] in Tail.
  unfold bind_instruction_results in Tail.
  destruct (eval_runtime_for rest iw [] (fun iv carried m => bind_execution (bind_runtime_values local [i1]
    (ScalarBinding (make_bits iw Index iv) :: carried)) (fun next => eval_region_in_context rest iw cfg context YieldExit [] body1 next m))
    l1 h1 s1 [] middle) as [[out mid]|r| |r|r] eqn:Loop1; cbn [bind_execution] in Tail; try discriminate.
  destruct out as [|v vs]; cbn [bind_runtime_values bind_execution] in Tail; [|discriminate].
  destruct rest as [|rest2]; cbn [eval_region_in_context] in Tail; rewrite Context in Tail; cbn [bind_execution] in Tail;
    [discriminate|].
  unfold eval_instruction_in_context in Tail; rewrite Context in Tail; cbn [bind_execution] in Tail.
  destruct (lookup_scalar local lo2) as [l2|r| |r|r] eqn:L2; cbn [bind_execution] in Tail; try discriminate.
  destruct (lookup_scalar local hi2) as [h2|r| |r|r] eqn:H2; cbn [bind_execution] in Tail; try discriminate.
  destruct (lookup_scalar local st2) as [s2|r| |r|r] eqn:S2; cbn [bind_execution] in Tail; try discriminate.
  cbn [lookup_bindings bind_execution length Nat.eqb andb] in Tail.
  unfold bind_instruction_results in Tail.
  destruct (eval_runtime_for rest2 iw [] (fun iv carried m => bind_execution (bind_runtime_values local [i2]
    (ScalarBinding (make_bits iw Index iv) :: carried)) (fun next => eval_region_in_context rest2 iw cfg context YieldExit [] body2 next m))
    l2 h2 s2 [] mid) as [[out2 fin]|r| |r|r] eqn:Loop2; cbn [bind_execution] in Tail; try discriminate.
  destruct out2 as [|v vs]; cbn [bind_runtime_values bind_execution] in Tail; [|discriminate].
  destruct rest2 as [|rest3]; cbn [eval_region_in_context] in Tail; rewrite Context in Tail; cbn [bind_execution] in Tail;
    [discriminate|].
  cbn [exit_eqb lookup_bindings bind_execution check_runtime_region_result] in Tail.
  unfold check_runtime_region_result, check_typed_region_result in Tail; cbn in Tail.
  injection Tail as _ <-.
  exists (S (S rest3)), local, middle, l1, h1, s1, mid, (S rest3), l2, h2, s2.
  repeat split; assumption.
Qed.

(** The same trailing stores in two runs: an effect confined to the intermediates. *)
Theorem stores_run_effect : forall ctx k env1 env2 ps1 ps2 m1 m1' m2 m2' (Tset : nat -> Prop),
  Forall2 (fun p q => env1 (fst p) = env2 (fst q) /\ lookup_binding env1 (snd p) = lookup_binding env2 (snd q)) ps1 ps2 ->
  (forall p, In p ps1 -> exists b d, env1 (fst p) = Some b /\ runtime_view_layout b = Some d /\ Tset (view_allocation d)) ->
  stores_run iw cfg ctx env1 ps1 k m1 m1' -> stores_run iw cfg ctx env2 ps2 k m2 m2' ->
  group_effect (fun _ => False) Tset m1 m1' m2 m2'.
Proof.
  intros ctx k env1 env2 ps1 ps2 m1 m1' m2 m2' Tset Rel; revert m1 m2.
  induction Rel as [|p q ps1 ps2 [Ev Eval] Rest IH]; intros m1 m2 Views Run1 Run2; cbn [stores_run] in Run1, Run2.
  - subst; apply group_effect_refl.
  - destruct Run1 as [b1 [v1 [mid1 [Eb1 [Lv1 [St1 Rest1]]]]]].
    destruct Run2 as [b2 [v2 [mid2 [Eb2 [Lv2 [St2 Rest2]]]]]].
    rewrite Ev, Eb2 in Eb1; injection Eb1 as <-.
    rewrite Eval, Lv2 in Lv1; injection Lv1 as <-.
    destruct (Views p (or_introl eq_refl)) as [b [d [Eb [Ly InT]]]].
    rewrite Ev, Eb2 in Eb; injection Eb as <-.
    eapply group_effect_trans; [eapply store_group_effect; [exact Ly|exact InT|exact St1|exact St2]|].
    apply IH; [intros p' Hp'; apply Views; right; exact Hp'|exact Rest1|exact Rest2].
Qed.

End Unroll.
