(** * Sibling same-index horizontal loop fusion ([via="horizontal"]).
    Two independent flat loops [A] and [B] with matching loop bounds/step and
    disjoint write footprints ([WA ⊥ WB], [RA ⊥ (WA ∪ WB)], [RB ⊥ (WA ∪ WB)])
    are merged into a single flat loop [F] whose body executes [A]'s renamed
    body followed by [B]'s renamed body. Multi-store bodies are supported so
    left-to-right chaining [fuse([s1, s2, s3], via="horizontal")] closes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome
  RuntimeBinding RuntimeTypes Structured RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence KernelArguments LaunchContext FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl IterationFootprints
  StructuredBindingFrame ScopedStructuredRenaming StructuredEquality RegionComparison.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop
  SameIndexIteration SameIndexForm SameIndexFold SameIndexNest SameIndexPrune.
Import ListNotations.

(** ** 1. Multi-store flat loop shape. *)

Definition horiz_opb (instr : structured_instruction) : bool :=
  match instr with
  | StoreInstruction _ _ _ => true
  | _ => fusion_primitiveb instr
  end.

Definition horiz_store_views (body : list structured_instruction) : list nat :=
  flat_map (fun instr => match instr with StoreInstruction v _ _ => [v] | _ => [] end) body.

Definition horiz_load_views (body : list structured_instruction) : list nat :=
  fusion_load_views body.

Record horiz_loop := {
  hl_prefix : list structured_instruction;
  hl_lower : nat; hl_upper : nat; hl_step : nat; hl_induction : nat;
  hl_body : list structured_instruction;
}.

Definition split_yield_empty (region : structured_region) : option (list structured_instruction) :=
  match yield_prims region with
  | Some (instrs, []) => Some instrs
  | _ => None
  end.

Lemma split_yield_empty_sound : forall region instrs,
  split_yield_empty region = Some instrs ->
  region = yield_region instrs [].
Proof.
  intros region instrs H; unfold split_yield_empty in H.
  destruct (yield_prims region) as [[is [|? ?]]|] eqn:Ey; try discriminate.
  injection H as <-; exact (yield_prims_sound _ _ _ Ey).
Qed.

Definition describe_horiz_loop (region : structured_region) : option horiz_loop :=
  match describe_serial_elementwise region with
  | Some d =>
      match split_yield_empty (elementwise_body d) with
      | Some instrs =>
          Some {| hl_prefix := elementwise_prefix d;
                  hl_lower := elementwise_lower d;
                  hl_upper := elementwise_upper d;
                  hl_step := elementwise_step d;
                  hl_induction := elementwise_induction d;
                  hl_body := instrs |}
      | None => None
      end
  | None => None
  end.

Theorem describe_horiz_loop_sound : forall region loop,
  describe_horiz_loop region = Some loop ->
  region = flat_region (hl_prefix loop) (hl_lower loop) (hl_upper loop) (hl_step loop)
    (hl_induction loop) (yield_region (hl_body loop) []).
Proof.
  intros region loop H; unfold describe_horiz_loop in H.
  destruct (describe_serial_elementwise region) as [d|] eqn:Ed; [|discriminate].
  destruct (split_yield_empty (elementwise_body d)) as [instrs|] eqn:Ey; [|discriminate].
  injection H as <-; cbn.
  rewrite (describe_serial_elementwise_sound _ _ Ed).
  unfold described_elementwise_region, iteration_prefix_region, iteration_loop_region, flat_region.
  rewrite (split_yield_empty_sound _ _ Ey); reflexivity.
Qed.

Lemma yield_empty_region_returned : forall instrs fuel iw cfg context env memory values final,
  check_execution_context iw context = Returned tt ->
  eval_region_in_context fuel iw cfg context YieldExit [] (yield_region instrs []) env memory = Returned (values, final) ->
  exists remaining local,
    values = [] /\
    eval_instruction_prefix fuel iw cfg context instrs env memory = Returned (remaining, (local, final)).
Proof.
  intros instrs fuel iw cfg context env memory values final Context Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [rem [local [state [Pref Tail]]]].
  destruct rem as [|rem']; cbn [eval_region_in_context] in Tail; rewrite Context in Tail; cbn [bind_execution] in Tail; [discriminate|].
  unfold check_runtime_region_result, check_typed_region_result in Tail; cbn in Tail.
  injection Tail as <- <-; exists (S rem'), local; split; [reflexivity|exact Pref].
Qed.

(** ** 2. Stepwise renaming and transport for horizontal loop bodies (primitives + stores). *)

Definition horiz_step_renamedb (defined : list nat) (rho : nat -> nat)
    (src tgt : structured_instruction) : bool :=
  match src with
  | StoreInstruction view value indices =>
      memb view defined && memb value defined &&
      forallb (fun idx => memb idx defined) indices &&
      instructions_eqb [StoreInstruction (rho view) (rho value) (map rho indices)] [tgt]
  | _ => prim_step_renamedb defined rho src tgt
  end.

Fixpoint horiz_list_renamedb (defined : list nat) (rho : nat -> nat)
    (src tgt : list structured_instruction) : bool :=
  match src, tgt with
  | [], [] => true
  | s :: sr, t :: tr =>
      horiz_step_renamedb defined rho s t &&
      horiz_list_renamedb (instruction_result_ids s ++ defined) rho sr tr
  | _, _ => false
  end.

Definition views_in_set (views : list nat) (env : runtime_environment) (W : list nat) : Prop :=
  forall v, In v views ->
    exists b d, env v = Some b /\ runtime_view_layout b = Some d /\ In (view_allocation d) W.

Lemma views_in_set_preserved : forall views env local W,
  existing_bindings_preserved env local ->
  views_in_set views env W ->
  views_in_set views local W.
Proof.
  intros views env local W Hpres H v Hv.
  destruct (H v Hv) as [b [d [Eb [El Hin]]]]; exists b, d; split; [apply Hpres; exact Eb|auto].
Qed.

Definition views_avoid_sets (views : list nat) (env : runtime_environment) (WA WB : list nat) : Prop :=
  forall v, In v views ->
    exists b d, env v = Some b /\ runtime_view_layout b = Some d /\
      ~ In (view_allocation d) WA /\ ~ In (view_allocation d) WB.

Lemma views_avoid_sets_preserved : forall views env local WA WB,
  existing_bindings_preserved env local ->
  views_avoid_sets views env WA WB ->
  views_avoid_sets views local WA WB.
Proof.
  intros views env local WA WB Hpres H v Hv.
  destruct (H v Hv) as [b [d [Eb Rest]]]; exists b, d; split; [apply Hpres; exact Eb|exact Rest].
Qed.

Lemma horiz_list_transport : forall src tgt defined rho iw cfg context f1 f2
    W WA WB env1 env2 m1 m2 rem1 local1 final1 rem2 local2 final2,
  check_execution_context iw context = Returned tt ->
  horiz_list_renamedb defined rho src tgt = true ->
  scoped_renamed_environment (fun id => In id defined) rho env1 env2 ->
  views_in_set (horiz_store_views src) env1 W ->
  views_avoid_sets (horiz_load_views src) env1 WA WB ->
  (forall id, In id W -> allocation_agree m1 m2 id) ->
  (forall id, ~ In id WA -> ~ In id WB -> allocation_agree m1 m2 id) ->
  eval_instruction_prefix f1 iw cfg context src env1 m1 = Returned (rem1, (local1, final1)) ->
  eval_instruction_prefix f2 iw cfg context tgt env2 m2 = Returned (rem2, (local2, final2)) ->
  (forall id, ~ In id W -> final1 id = m1 id /\ final2 id = m2 id) /\
  (forall id, In id W -> allocation_agree final1 final2 id) /\
  scoped_renamed_environment (fun id => In id (fusion_result_ids src ++ defined)) rho local1 local2.
Proof.
  induction src as [|s sr IH]; intros [|t tr] defined rho iw cfg context f1 f2
    W WA WB env1 env2 m1 m2 rem1 local1 final1 rem2 local2 final2
    Context Hchk Agree Wviews Rviews Wagree Ragree Run1 Run2;
    cbn [horiz_list_renamedb] in Hchk; try discriminate.
  - cbn in Run1, Run2; injection Run1 as _ <- <-; injection Run2 as _ <- <-; auto.
  - apply Bool.andb_true_iff in Hchk as [Hstep Hrest].
    cbn [eval_instruction_prefix] in Run1, Run2; rewrite Context in Run1, Run2; cbn [bind_execution] in Run1, Run2.
    destruct f1 as [|f1]; [discriminate|]; destruct f2 as [|f2]; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) s env1 m1)
      as [[mid1 sm1]|r| |r|r] eqn:Step1; cbn [bind_execution] in Run1; try discriminate.
    destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) t env2 m2)
      as [[mid2 sm2]|r| |r|r] eqn:Step2; cbn [bind_execution] in Run2; try discriminate.
    pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Step1) as Hpres1.
    assert (Hstep_res :
      (forall id, ~ In id W -> sm1 id = m1 id /\ sm2 id = m2 id) /\
      (forall id, In id W -> allocation_agree sm1 sm2 id) /\
      scoped_renamed_environment (fun id => In id (instruction_result_ids s ++ defined)) rho mid1 mid2).
    { destruct s; cbn [horiz_step_renamedb] in Hstep.
      3:{ (* StoreInstruction *)
          repeat rewrite Bool.andb_true_iff in Hstep; destruct Hstep as [[[Hvw Hval] Hidxs] Heq].
          apply memb_sound in Hvw, Hval; apply instructions_eqb_sound in Heq; injection Heq as <-.
          assert (Hidxs' : Forall (fun id => In id defined) indices).
          { apply Forall_forall; intros x Hx; rewrite forallb_forall in Hidxs; apply memb_sound; auto. }
          unfold eval_instruction_in_context in Step1, Step2; rewrite Context in Step1, Step2; cbn [bind_execution] in Step1, Step2.
          rewrite (scoped_lookup_view _ _ _ _ _ Agree Hvw),
            (scoped_lookup_binding _ _ _ _ _ Agree Hval),
            (scoped_lookup_scalars _ _ _ _ _ Agree Hidxs') in Step2.
          destruct (Wviews view (or_introl eq_refl)) as [b [d [Hb [Hd HinW]]]].
          rewrite (lookup_runtime_view_layout _ _ _ _ Hb Hd) in Step1, Step2; cbn [bind_execution] in Step1, Step2.
          destruct (lookup_binding env1 value) as [sv|r| |r|r]; cbn [bind_execution] in Step1, Step2; try discriminate.
          destruct (lookup_scalars env1 indices) as [args|r| |r|r]; cbn [bind_execution] in Step1, Step2; try discriminate.
          destruct (eval_runtime_memref_store iw cfg (execution_access_context context) m1 b args sv)
            as [st1|r| |r|r] eqn:Est1; cbn [bind_execution] in Step1; try discriminate.
          destruct (runtime_store_agree _ _ _ _ _ _ _ _ _ _ Hd (Wagree _ HinW) Est1) as [st2 [Est2 Hag]].
          rewrite Est2 in Step2; cbn [bind_execution] in Step2.
          injection Step1 as <- <-; injection Step2 as <- <-.
          split; [intros id Hnot; split;
                  [apply (runtime_store_other _ _ _ _ _ _ _ _ _ _ Hd Est1); intro E; subst id; contradiction|
                   apply (runtime_store_other _ _ _ _ _ _ _ _ _ _ Hd Est2); intro E; subst id; contradiction]|].
          split; [|cbn; exact Agree].
          intros id Hin; destruct (Nat.eq_dec id (view_allocation d)) as [->|Hne]; [exact Hag|].
          eapply allocation_agree_trans; [apply allocation_agree_eq; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ Hd Est1 Hne)|].
          eapply allocation_agree_trans; [exact (Wagree id Hin)|].
          apply allocation_agree_eq; symmetry; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ Hd Est2 Hne). }
      all: assert (HheadLoads : loads_agree [_] env1 m1 m2) by
             (intros v Hv; cbn [fusion_load_views flat_map] in Hv; rewrite app_nil_r in Hv;
              destruct (Rviews v ltac:(cbn [horiz_load_views fusion_load_views flat_map]; apply in_or_app; left; exact Hv))
                as [b [d [Hb [Hd [Hna Hnb]]]]];
              exists b, d; split; [exact Hb|split; [exact Hd|apply Ragree; assumption]]);
           destruct (prim_step_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             Context Hstep Agree HheadLoads Step1 Step2) as [-> [-> Hag]];
           repeat split; auto. }
    destruct Hstep_res as [Hframe1 [Hw1 Hag1]].
    assert (Hrag1 : forall id, ~ In id WA -> ~ In id WB -> allocation_agree sm1 sm2 id).
    { intros id Hna Hnb; destruct (in_dec Nat.eq_dec id W) as [Hin|Hnot]; [apply Hw1; exact Hin|].
      destruct (Hframe1 id Hnot) as [E1 E2].
      eapply allocation_agree_trans; [apply allocation_agree_eq; exact E1|].
      eapply allocation_agree_trans; [apply Ragree; assumption|apply allocation_agree_eq; symmetry; exact E2]. }
    assert (Hwviews' : views_in_set (horiz_store_views sr) mid1 W).
    { eapply views_in_set_preserved; [exact Hpres1|].
      intros v Hv; apply Wviews; cbn [horiz_store_views flat_map]; apply in_or_app; right; exact Hv. }
    assert (Hrviews' : views_avoid_sets (horiz_load_views sr) mid1 WA WB).
    { eapply views_avoid_sets_preserved; [exact Hpres1|].
      intros v Hv; apply Rviews; cbn [horiz_load_views fusion_load_views flat_map]; apply in_or_app; right; exact Hv. }
    destruct (IH tr (instruction_result_ids s ++ defined) rho iw cfg context f1 f2
      W WA WB mid1 mid2 sm1 sm2 rem1 local1 final1 rem2 local2 final2
      Context Hrest Hag1 Hwviews' Hrviews' Hw1 Hrag1 Run1 Run2) as [Hframe2 [Hw2 Hag2]].
    split; [intros id Hnot; split;
            [rewrite (proj1 (Hframe2 id Hnot)), (proj1 (Hframe1 id Hnot)); reflexivity|
             rewrite (proj2 (Hframe2 id Hnot)), (proj2 (Hframe1 id Hnot)); reflexivity]|].
    split; [exact Hw2|].
    intros id Hin; apply Hag2; cbn [fusion_result_ids flat_map] in Hin.
    rewrite <- app_assoc in Hin; apply in_app_or in Hin as [H1|H2];
      apply in_or_app; [right; apply in_or_app; left; exact H1|].
    apply in_app_or in H2 as [H2|H3]; [left; exact H2|right; apply in_or_app; right; exact H3].
Qed.

(** ** 3. Horizontal loop invariant and region theorem. *)

Definition horiz_invariant (WA WB : list nat) (M0 MB0 mA mB mF : byte_memory) : Prop :=
  (forall id, ~ In id WA -> allocation_agree mA M0 id) /\
  (forall id, ~ In id WB -> allocation_agree mB MB0 id) /\
  (forall id, ~ In id WA -> ~ In id WB -> allocation_agree mF M0 id) /\
  (forall id, In id WA -> allocation_agree mF mA id) /\
  (forall id, In id WB -> allocation_agree mF mB id).

Section HorizRegion.
Variables (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variables (sigma rho : nat -> nat).
Variables (liveA liveB : list nat) (prefixA prefixB PA PB bodyA bodyB FA FB : list structured_instruction).
Variables (loA hiA stA iA loB hiB stB iB : nat).
Variables (paramsA paramsB : list nat).

Let live_topA := fusion_result_ids prefixA ++ liveA.
Let live_topB := fusion_result_ids prefixB ++ liveB.

Hypothesis PrimPrefixA : forallb fusion_primitiveb prefixA = true.
Hypothesis PrimPrefixB : forallb fusion_primitiveb prefixB = true.
Hypothesis LoadFreeA : fusion_load_views prefixA = [].
Hypothesis LoadFreeB : fusion_load_views prefixB = [].
Hypothesis RenamedPrefixA : prim_list_renamedb liveA sigma prefixA PA = true.
Hypothesis RenamedPrefixB : prim_list_renamedb liveB rho prefixB PB = true.
Hypothesis RenamedA : horiz_list_renamedb (iA :: live_topA) sigma bodyA FA = true.
Hypothesis RenamedB : horiz_list_renamedb (iB :: live_topB) rho bodyB FB = true.
Hypothesis FreshIA : ~ In iA live_topA.
Hypothesis DisjIA : forall s, In s live_topA -> sigma s <> sigma iA.
Hypothesis FreshIB : ~ In iB live_topB.
Hypothesis LowerA : In loA live_topA.
Hypothesis UpperA : In hiA live_topA.
Hypothesis StepA : In stA live_topA.
Hypothesis LinkIndex : rho iB = sigma iA.

Theorem horiz_fused_region : forall WA WB EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0
    valuesA valuesB valuesF finalA finalB finalF,
  (forall id, In id WA -> ~ In id WB) ->
  (forall id, In id liveA -> EA0 id <> None /\ EA0 id = EF0 (sigma id)) ->
  (forall id, In id liveB -> EB0 id <> None /\ EB0 id = EF0 (rho id)) ->
  (forall id, In id paramsA -> EA0 id <> None) ->
  bound_link prefixA prefixB paramsA paramsB EA0 EB0 loA loB ->
  bound_link prefixA prefixB paramsA paramsB EA0 EB0 hiA hiB ->
  bound_link prefixA prefixB paramsA paramsB EA0 EB0 stA stB ->
  views_in_set (horiz_store_views bodyA) EA0 WA ->
  views_in_set (horiz_store_views bodyB) EB0 WB ->
  views_avoid_sets (horiz_load_views bodyA) EA0 WA WB ->
  views_avoid_sets (horiz_load_views bodyB) EB0 WA WB ->
  byte_memory_equiv MB0 finalA ->
  eval_region_in_context fuelA iw cfg context ReturnExit []
    (flat_region prefixA loA hiA stA iA (yield_region bodyA [])) EA0 M0 = Returned (valuesA, finalA) ->
  eval_region_in_context fuelB iw cfg context ReturnExit []
    (flat_region prefixB loB hiB stB iB (yield_region bodyB [])) EB0 MB0 = Returned (valuesB, finalB) ->
  eval_region_in_context fuelF iw cfg context ReturnExit []
    (flat_region (PA ++ PB) (sigma loA) (sigma hiA) (sigma stA) (sigma iA) (yield_region (FA ++ FB) [])) EF0 M0
    = Returned (valuesF, finalF) ->
  byte_memory_equiv finalB finalF.
Proof.
  intros WA WB EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
    DisjW ParamsA ParamsB AllParamsA LinkLo LinkHi LinkSt WvA WvB RvA RvB EquivB RunA RunB RunF.
  destruct (prim_list_renamedb_primitive _ _ _ _ RenamedPrefixA) as [_ PrimPA].
  destruct (prim_list_renamedb_primitive _ _ _ _ RenamedPrefixB) as [_ PrimPB].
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
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopA) as [_ [_ RunLoopA]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopB) as [_ [_ RunLoopB]].
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopF) as [_ [_ RunLoopF]].
  set (start := loop_value iw loV) in *; set (upper := loop_value iw hiV) in *; set (step := loop_value iw stV) in *.
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopA) as [_ [n [sA [FirstA [LastA LA]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopB) as [_ [nB [sB [FirstB [LastB LB]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopF) as [_ [nF [sF [FirstF [LastF LF]]]]].
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ LA LB) as <-.
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ LA LF) as <-.
  pose proof (views_in_set_preserved _ _ _ _ (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA) WvA) as WvA'.
  pose proof (views_in_set_preserved _ _ _ _ (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB) WvB) as WvB'.
  pose proof (views_avoid_sets_preserved _ _ _ _ _ (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA) RvA) as RvA'.
  pose proof (views_avoid_sets_preserved _ _ _ _ _ (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB) RvB) as RvB'.
  (* First prove A only touches WA *)
  assert (OutsideA : forall k, (k <= n)%nat -> forall id, ~ In id WA -> allocation_agree (sA k) M0 id).
  { induction k as [|k IH]; intros Hk id Hnot; [rewrite FirstA; apply allocation_agree_refl|].
    destruct (loop_run_steps _ _ _ _ _ _ _ LA k ltac:(lia)) as [_ StepA'].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepA') as [EAi [BindA BodyA]].
    destruct (yield_empty_region_returned _ _ _ _ _ _ _ _ _ Context BodyA) as [rA' [EA1 [_ PrefBodyA]]].
    destruct (bind_fresh_shape _ _ _ _ BindA) as [FreeA [_ OtherA]].
    assert (PresA0 : existing_bindings_preserved EA EAi)
      by (intros x v Hb; rewrite OtherA; [exact Hb|intro E; subst; congruence]).
    (* A itself only stores to views in WA *)
    assert (Hframe : forall instrs fuel env m rem loc fin,
      views_in_set (horiz_store_views instrs) env WA ->
      (forall i, In i instrs -> horiz_opb i = true) ->
      eval_instruction_prefix fuel iw cfg context instrs env m = Returned (rem, (loc, fin)) ->
      forall id', ~ In id' WA -> fin id' = m id').
    { induction instrs as [|i ir IHi]; intros fuel env m rem loc fin Hw Hop Hrun id' Hn.
      - cbn in Hrun; injection Hrun as _ _ <-; reflexivity.
      - cbn [eval_instruction_prefix] in Hrun; rewrite Context in Hrun; cbn [bind_execution] in Hrun.
        destruct fuel as [|fuel]; [discriminate|].
        destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) i env m)
          as [[mid sm]|r| |r|r] eqn:Est; cbn [bind_execution] in Hrun; try discriminate.
        pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Est) as Hpi.
        assert (Hsm : sm id' = m id').
        { pose proof (Hop i (or_introl eq_refl)) as Hi.
          destruct i; cbn [horiz_opb] in Hi; try discriminate.
          3:{ unfold eval_instruction_in_context in Est; rewrite Context in Est; cbn [bind_execution] in Est.
              destruct (Hw view (or_introl eq_refl)) as [b [d [Hb [Hd HinW]]]].
              rewrite (lookup_runtime_view_layout _ _ _ _ Hb Hd) in Est; cbn [bind_execution] in Est.
              destruct (lookup_binding env value) as [sv|r| |r|r]; cbn [bind_execution] in Est; try discriminate.
              destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in Est; try discriminate.
              destruct (eval_runtime_memref_store iw cfg (execution_access_context context) m b args sv) eqn:Estore;
                cbn [bind_execution] in Est; try discriminate.
              injection Est as _ <-; eapply runtime_store_other; [exact Hd|exact Estore|intro E; subst id'; contradiction]. }
          all: unfold eval_instruction_in_context in Est; rewrite Context in Est; cbn [bind_execution] in Est;
               repeat match type of Est with
                 | context [bind_execution ?x _] => destruct x as [?|?| |?|?]; cbn [bind_execution] in Est; try discriminate
               end; injection Est as _ <-; reflexivity. }
        rewrite (IHi _ _ _ _ _ _ ltac:(eapply views_in_set_preserved; [exact Hpi|intros v Hv; apply Hw; cbn [horiz_store_views flat_map]; apply in_or_app; right; exact Hv])
          (fun x Hx => Hop x (or_intror Hx)) Hrun id' Hn); exact Hsm. }
    assert (HopA : forall i, In i bodyA -> horiz_opb i = true).
    { clear - RenamedA.
      revert FA RenamedA; generalize (iA :: live_topA) as def; induction bodyA as [|x xr IH]; intros def [|y yr] H i Hi;
        cbn in H; try discriminate; [contradiction|].
      apply Bool.andb_true_iff in H as [Hs Hr].
      destruct Hi as [<-|Hi]; [|eapply IH; eassumption].
      destruct x; cbn [horiz_step_renamedb] in Hs; try reflexivity;
        unfold prim_step_renamedb in Hs; repeat rewrite Bool.andb_true_iff in Hs; tauto. }
    eapply allocation_agree_trans.
    - apply allocation_agree_eq; eapply Hframe;
        [eapply views_in_set_preserved; [exact PresA0|exact WvA']|exact HopA|exact PrefBodyA|exact Hnot].
    - apply IH; [lia|exact Hnot]. }
  assert (Global : forall id, ~ In id WA -> allocation_agree MB0 M0 id).
  { intros id Hnot; eapply allocation_agree_trans; [exact (EquivB id)|rewrite <- LastA; apply OutsideA; [lia|exact Hnot]]. }
  (* Lockstep invariant *)
  assert (Inv : forall k, (k <= n)%nat -> horiz_invariant WA WB M0 MB0 (sA k) (sB k) (sF k)).
  { induction k as [|k IH]; intros Hk.
    - rewrite FirstA, FirstB, FirstF; repeat split; try (intros; apply allocation_agree_refl).
      intros id HinB; apply allocation_agree_sym; apply Global; intro HinA; exact (DisjW id HinA HinB).
    - destruct (IH ltac:(lia)) as [InvAk [InvBk [InvF0k [InvFAk InvFBk]]]].
      destruct (loop_run_steps _ _ _ _ _ _ _ LA k ltac:(lia)) as [_ StepA'].
      destruct (loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia)) as [_ StepB'].
      destruct (loop_run_steps _ _ _ _ _ _ _ LF k ltac:(lia)) as [_ StepF'].
      destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepA') as [EAi [BindA BodyA]].
      destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepB') as [EBi [BindB BodyB]].
      destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepF') as [EFi [BindF BodyF]].
      destruct (yield_empty_region_returned _ _ _ _ _ _ _ _ _ Context BodyA) as [rA' [EA1 [_ PrefBodyA]]].
      destruct (yield_empty_region_returned _ _ _ _ _ _ _ _ _ Context BodyB) as [rB' [EB1 [_ PrefBodyB]]].
      destruct (yield_empty_region_returned _ _ _ _ _ _ _ _ _ Context BodyF) as [rF' [EF2 [_ PrefBodyF]]].
      destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefBodyF) as [r1' [EF1 [mF1 [PFA PFB]]]].
      destruct (bind_fresh_shape _ _ _ _ BindA) as [FreeA [HereA OtherA]].
      destruct (bind_fresh_shape _ _ _ _ BindB) as [FreeB [HereB OtherB]].
      destruct (bind_fresh_shape _ _ _ _ BindF) as [FreeF [HereF OtherF]].
      assert (PresA0 : existing_bindings_preserved EA EAi)
        by (intros x v Hb; rewrite OtherA; [exact Hb|intro E; subst; congruence]).
      assert (PresB0 : existing_bindings_preserved EB EBi)
        by (intros x v Hb; rewrite OtherB; [exact Hb|intro E; subst; congruence]).
      assert (StartA : scoped_renamed_environment (fun id => In id (iA :: live_topA)) sigma EAi EFi).
      { eapply bind_fresh_agree_ext; [|exact FreshIA|exact DisjIA|exact BindA|exact BindF].
        intros id Hin; exact (proj2 (TopA id Hin)). }
      destruct (horiz_list_transport bodyA FA (iA :: live_topA) sigma iw cfg context _ _
        WA WA WB EAi EFi (sA k) (sF k) _ _ _ _ _ _
        Context RenamedA StartA
        (views_in_set_preserved _ _ _ _ PresA0 WvA')
        (views_avoid_sets_preserved _ _ _ _ _ PresA0 RvA')
        (fun id H => allocation_agree_sym _ _ _ (InvFAk id H))
        (fun id Hna Hnb => allocation_agree_trans _ _ _ _ (InvAk id Hna) (allocation_agree_sym _ _ _ (InvF0k id Hna Hnb)))
        PrefBodyA PFA) as [HframeA [Hwa _]].
      pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PFA) as PresF1.
      assert (PresF0 : existing_bindings_preserved EF EF1).
      { intros id v Hb; apply PresF1; rewrite OtherF; [exact Hb|intro E; subst; congruence]. }
      assert (StartB : scoped_renamed_environment (fun id => In id (iB :: live_topB)) rho EBi EF1).
      { intros id [<-|Hin].
        - rewrite HereB, LinkIndex; apply PresF1 in HereF; rewrite HereF; reflexivity.
        - assert (Hne : id <> iB) by (intro E; subst; contradiction).
          rewrite OtherB by exact Hne; destruct (TopB id Hin) as [Hpres Hsame]; rewrite Hsame.
          destruct (EF (rho id)) as [v|] eqn:Eef; [rewrite (PresF0 _ _ Eef); reflexivity|].
          exfalso; apply Hpres; exact Hsame. }
      assert (Hwb_pre : forall id, In id WB -> allocation_agree (sB k) mF1 id).
      { intros id HinB; assert (HnotA : ~ In id WA) by (intro HinA; exact (DisjW id HinA HinB)).
        eapply allocation_agree_trans; [apply allocation_agree_sym; apply InvFBk; exact HinB|].
        apply allocation_agree_eq; symmetry; exact (proj2 (HframeA id HnotA)). }
      assert (Hrb_pre : forall id, ~ In id WA -> ~ In id WB -> allocation_agree (sB k) mF1 id).
      { intros id Hna Hnb.
        eapply allocation_agree_trans; [apply InvBk; exact Hnb|].
        eapply allocation_agree_trans; [apply Global; exact Hna|].
        eapply allocation_agree_trans; [apply allocation_agree_sym; apply InvF0k; assumption|].
        apply allocation_agree_eq; symmetry; exact (proj2 (HframeA id Hna)). }
      destruct (horiz_list_transport bodyB FB (iB :: live_topB) rho iw cfg context _ _
        WB WA WB EBi EF1 (sB k) mF1 _ _ _ _ _ _
        Context RenamedB StartB
        (views_in_set_preserved _ _ _ _ PresB0 WvB')
        (views_avoid_sets_preserved _ _ _ _ _ PresB0 RvB')
        Hwb_pre Hrb_pre PrefBodyB PFB) as [HframeB [Hwb _]].
      repeat split.
      + intros id Hna; eapply allocation_agree_trans; [apply allocation_agree_eq; exact (proj1 (HframeA id Hna))|apply InvAk; exact Hna].
      + intros id Hnb; eapply allocation_agree_trans; [apply allocation_agree_eq; exact (proj1 (HframeB id Hnb))|apply InvBk; exact Hnb].
      + intros id Hna Hnb; eapply allocation_agree_trans; [apply allocation_agree_eq; exact (proj2 (HframeB id Hnb))|].
        eapply allocation_agree_trans; [apply allocation_agree_eq; exact (proj2 (HframeA id Hna))|apply InvF0k; assumption].
      + intros id HinA; assert (Hnb : ~ In id WB) by (apply DisjW; exact HinA).
        eapply allocation_agree_trans; [apply allocation_agree_eq; exact (proj2 (HframeB id Hnb))|].
        apply allocation_agree_sym; apply Hwa; exact HinA.
      + intros id HinB; apply allocation_agree_sym; apply Hwb; exact HinB. }
  destruct (Inv n (le_n n)) as [_ [InvBn [InvF0n [InvFAn InvFBn]]]].
  rewrite LastA, LastB, LastF in *; intros id.
  destruct (in_dec Nat.eq_dec id WB) as [HinB|HnotB]; [apply allocation_agree_sym; apply InvFBn; exact HinB|].
  destruct (in_dec Nat.eq_dec id WA) as [HinA|HnotA].
  - eapply allocation_agree_trans; [apply InvBn; exact HnotB|].
    eapply allocation_agree_trans; [exact (EquivB id)|apply allocation_agree_sym; apply InvFAn; exact HinA].
  - eapply allocation_agree_trans; [apply InvBn; exact HnotB|].
    eapply allocation_agree_trans; [apply Global; exact HnotA|apply allocation_agree_sym; apply InvF0n; assumption].
Qed.
End HorizRegion.

(** ** 4. Decidable horizontal fusion checker and kernel theorem. *)

Record horiz_plan := {
  hp_A : horiz_loop; hp_B : horiz_loop; hp_F : horiz_loop;
  hp_PA : list structured_instruction; hp_PB : list structured_instruction;
  hp_FA : list structured_instruction; hp_FB : list structured_instruction;
  hp_liveA : list nat; hp_liveB : list nat;
  hp_sigma : list (nat * nat); hp_rho : list (nat * nat);
}.

Definition horizontal_fusion_extract (paramsA : list (nat * runtime_type)) bodyA
    (paramsB : list (nat * runtime_type)) bodyB (paramsF : list (nat * runtime_type)) bodyF
    (linkAF linkBF : nat -> nat -> bool) : option horiz_plan :=
  match describe_horiz_loop bodyA, describe_horiz_loop bodyB, describe_horiz_loop bodyF with
  | Some A, Some B, Some F =>
      let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
      let PA := firstn (length (hl_prefix A)) (hl_prefix F) in
      let PB := skipn (length (hl_prefix A)) (hl_prefix F) in
      let FA := firstn (length (hl_body A)) (hl_body F) in
      let FB := skipn (length (hl_body A)) (hl_body F) in
      let '(liveA, mapA) := infer_param_map idsA idsF linkAF in
      let '(liveB, mapB) := infer_param_map idsB idsF linkBF in
      let sigma :=
        mapA ++
        combine (list_ids (hl_prefix A)) (list_ids PA) ++
        combine [hl_lower A; hl_upper A; hl_step A; hl_induction A]
                [hl_lower F; hl_upper F; hl_step F; hl_induction F] ++
        combine (list_ids (hl_body A)) (list_ids FA) in
      let rho :=
        [(hl_induction B, hl_induction F)] ++
        mapB ++
        combine (list_ids (hl_prefix B)) (list_ids PB) ++
        combine (list_ids (hl_body B)) (list_ids FB) in
      Some {| hp_A := A; hp_B := B; hp_F := F; hp_PA := PA; hp_PB := PB;
              hp_FA := FA; hp_FB := FB; hp_liveA := liveA; hp_liveB := liveB;
              hp_sigma := sigma; hp_rho := rho |}
  | _, _, _ => None
  end.

Definition view_positions (ids : list nat) (views : list nat) : option (list nat) :=
  fold_right (fun v acc =>
    match find_position v ids, acc with
    | Some p, Some rest => Some (p :: rest)
    | _, _ => None
    end) (Some []) views.

Definition horiz_pairs_sepb (sepAB : nat -> nat -> bool) (xs ys : list nat) : bool :=
  forallb (fun x => forallb (fun y => sepAB x y) ys) xs.

Definition horizontal_fusion_checkb (paramsA paramsB paramsF : list (nat * runtime_type))
    (sepAB linked linkAF linkBF : nat -> nat -> bool) (plan : horiz_plan) : bool :=
  let A := hp_A plan in let B := hp_B plan in let F := hp_F plan in
  let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
  let nA := length idsA in
  let sigma := rename_of (hp_sigma plan) in let rho := rename_of (hp_rho plan) in
  let liveA := hp_liveA plan in let liveB := hp_liveB plan in
  let live_topA := fusion_result_ids (hl_prefix A) ++ liveA in
  let live_topB := fusion_result_ids (hl_prefix B) ++ liveB in
  match view_positions idsA (horiz_store_views (hl_body A)),
        view_positions idsB (horiz_store_views (hl_body B)),
        view_positions idsA (horiz_load_views (hl_body A)),
        view_positions idsB (horiz_load_views (hl_body B)) with
  | Some wA, Some wB, Some rA, Some rB =>
      let wB' := map (fun q => nA + q) wB in
      let rB' := map (fun q => nA + q) rB in
      (forallb fusion_primitiveb (hl_prefix A)) &&
      (forallb fusion_primitiveb (hl_prefix B)) &&
      (nat_list_eqb (fusion_load_views (hl_prefix A)) []) &&
      (nat_list_eqb (fusion_load_views (hl_prefix B)) []) &&
      (param_map_okb idsA idsF linkAF sigma liveA) &&
      (param_map_okb idsB idsF linkBF rho liveB) &&
      (prim_list_renamedb liveA sigma (hl_prefix A) (hp_PA plan)) &&
      (prim_list_renamedb liveB rho (hl_prefix B) (hp_PB plan)) &&
      (horiz_list_renamedb (hl_induction A :: live_topA) sigma (hl_body A) (hp_FA plan)) &&
      (horiz_list_renamedb (hl_induction B :: live_topB) rho (hl_body B) (hp_FB plan)) &&
      (negb (memb (hl_induction A) live_topA)) &&
      (forallb (fun s => negb (Nat.eqb (sigma s) (sigma (hl_induction A)))) live_topA) &&
      (negb (memb (hl_induction B) live_topB)) &&
      (memb (hl_lower A) live_topA) &&
      (memb (hl_upper A) live_topA) &&
      (memb (hl_step A) live_topA) &&
      (Nat.eqb (hl_lower F) (sigma (hl_lower A))) &&
      (Nat.eqb (hl_upper F) (sigma (hl_upper A))) &&
      (Nat.eqb (hl_step F) (sigma (hl_step A))) &&
      (Nat.eqb (hl_induction F) (sigma (hl_induction A))) &&
      (Nat.eqb (rho (hl_induction B)) (sigma (hl_induction A))) &&
      (bound_linkb idsA idsB (hl_prefix A) (hl_prefix B) linked (hl_lower A) (hl_lower B)) &&
      (bound_linkb idsA idsB (hl_prefix A) (hl_prefix B) linked (hl_upper A) (hl_upper B)) &&
      (bound_linkb idsA idsB (hl_prefix A) (hl_prefix B) linked (hl_step A) (hl_step B)) &&
      (horiz_pairs_sepb sepAB wA wB') &&
      (horiz_pairs_sepb sepAB rA wA) &&
      (horiz_pairs_sepb sepAB rA wB') &&
      (horiz_pairs_sepb sepAB rB' wA) &&
      (horiz_pairs_sepb sepAB rB' wB') &&
      (forallb (fun p => match nth_error paramsA p with Some (_, MemrefType _) | Some (_, FloatingMemrefType _ _) => true | _ => false end) (wA ++ rA)) &&
      (forallb (fun q => match nth_error paramsB q with Some (_, MemrefType _) | Some (_, FloatingMemrefType _ _) => true | _ => false end) (wB ++ rB))
  | _, _, _, _ => false
  end.

Definition horizontal_fusion_check paramsA bodyA paramsB bodyB paramsF bodyF
    sepAB linked linkAF linkBF : option horiz_plan :=
  match horizontal_fusion_extract paramsA bodyA paramsB bodyB paramsF bodyF linkAF linkBF with
  | Some plan =>
      if horizontal_fusion_checkb paramsA paramsB paramsF sepAB linked linkAF linkBF plan
      then Some plan else None
  | None => None
  end.

Lemma view_positions_in : forall ids views ps v,
  view_positions ids views = Some ps ->
  In v views ->
  exists p, find_position v ids = Some p /\ In p ps.
Proof.
  intros ids views; induction views as [|h t IH]; intros ps v H Hin; [contradiction|].
  unfold view_positions in H; cbn [fold_right] in H; fold (view_positions ids t) in H.
  destruct (find_position h ids) as [p|] eqn:Ep; [|discriminate].
  destruct (view_positions ids t) as [rest|] eqn:Er; [|discriminate].
  injection H as <-; destruct Hin as [->|Hin].
  - exists p; split; [exact Ep|left; reflexivity].
  - destruct (IH rest v eq_refl Hin) as [p' [Hp' Hin']].
    exists p'; split; [exact Hp'|right; exact Hin'].
Qed.

Fixpoint positions_allocs (args : list runtime_binding) (ps : list nat) : list nat :=
  match ps with
  | [] => []
  | p :: rest =>
      match argument_view args p with
      | Some d => view_allocation d :: positions_allocs args rest
      | None => positions_allocs args rest
      end
  end.

Lemma positions_allocs_in : forall args ps p d,
  In p ps -> argument_view args p = Some d -> In (view_allocation d) (positions_allocs args ps).
Proof.
  intros args ps; induction ps as [|h t IH]; intros p d Hin Hv; [contradiction|].
  cbn; destruct Hin as [->|Hin]; [rewrite Hv; left; reflexivity|destruct (argument_view args h); [right|]; exact (IH _ _ Hin Hv)].
Qed.

Lemma positions_allocs_spec : forall args ps id,
  In id (positions_allocs args ps) ->
  exists p d, In p ps /\ argument_view args p = Some d /\ view_allocation d = id.
Proof.
  intros args ps; induction ps as [|h t IH]; intros id Hin; [contradiction|].
  cbn in Hin; destruct (argument_view args h) as [dh|] eqn:Eh.
  - destruct Hin as [<-|Hin]; [exists h, dh; split; [left; reflexivity|auto]|destruct (IH id Hin) as [p [d [Hp [Hd Ha]]]]; exists p, d; split; [right; exact Hp|auto]].
  - destruct (IH id Hin) as [p [d [Hp [Hd Ha]]]]; exists p, d; split; [right; exact Hp|auto].
Qed.

Lemma positions_allocs_disjoint : forall argsA argsB sepAB xs ys,
  (forall i j, sepAB i j = true -> argument_separation (argsA ++ argsB) (i, j)) ->
  horiz_pairs_sepb sepAB xs ys = true ->
  forall x y dx dy,
    In x xs -> In y ys ->
    argument_view (argsA ++ argsB) x = Some dx ->
    argument_view (argsA ++ argsB) y = Some dy ->
    view_allocation dx <> view_allocation dy.
Proof.
  intros argsA argsB sepAB xs ys Hsep Hchk x y dx dy Hx Hy Hdx Hdy.
  unfold horiz_pairs_sepb in Hchk; rewrite forallb_forall in Hchk; specialize (Hchk x Hx).
  rewrite forallb_forall in Hchk; specialize (Hchk y Hy).
  destruct (Hsep x y Hchk) as [lx [ry [Hlx [Hry Hne]]]]; cbn in Hlx, Hry.
  rewrite Hdx in Hlx; rewrite Hdy in Hry; injection Hlx as <-; injection Hry as <-; exact Hne.
Qed.

Lemma binding_has_view_from_contract : forall iw cfg (params : list (nat * runtime_type)) schema args entries p id ty b,
  input_contract_valid iw cfg (map snd params) schema args entries ->
  nth_error params p = Some (id, ty) ->
  nth_error args p = Some b ->
  (match ty with MemrefType _ | FloatingMemrefType _ _ => true | _ => false end) = true ->
  exists d, runtime_view_layout b = Some d.
Proof.
  intros iw cfg params schema args entries p id ty b [Htypes _] Hp Hb Hmem.
  assert (Hty : nth_error (map snd params) p = Some ty) by (rewrite nth_error_map, Hp; reflexivity).
  assert (Hchk : runtime_binding_check iw ty b = true).
  { clear - Htypes Hty Hb.
    revert p ty b Hty Hb; induction Htypes as [|t v ts vs Ht Hts IH]; intros [|p] ty b Hty Hb; cbn in Hty, Hb; try discriminate.
    - injection Hty as <-; injection Hb as <-; exact Ht.
    - eapply IH; eassumption. }
  destruct ty; cbn in Hmem; try discriminate; destruct b; cbn in Hchk; try discriminate; eexists; reflexivity.
Qed.

Theorem horizontal_kernel_fusion :
  forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA schemaB
         (sepAB linked linkAF linkBF : nat -> nat -> bool) plan
         argsA argsB argsF argumentsA argumentsB argumentsF entriesA entriesB
         fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF,
    check_execution_context iw context = Returned tt ->
    horizontal_fusion_check paramsA bodyA paramsB bodyB paramsF bodyF
      sepAB linked linkAF linkBF = Some plan ->
    (forall p q, linked p q = true -> nth_error argsA p = nth_error argsB q) ->
    (forall p f, linkAF p f = true -> nth_error argsA p = nth_error argsF f) ->
    (forall q f, linkBF q f = true -> nth_error argsB q = nth_error argsF f) ->
    (forall i j, sepAB i j = true -> argument_separation (argsA ++ argsB) (i, j)) ->
    NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
    attach_arguments paramsA argsA = Returned argumentsA ->
    attach_arguments paramsB argsB = Returned argumentsB ->
    attach_arguments paramsF argsF = Returned argumentsF ->
    input_contract_valid iw cfg (map snd paramsA) schemaA argsA entriesA ->
    input_contract_valid iw cfg (map snd paramsB) schemaB argsB entriesB ->
    byte_memory_equiv MB0 finalA ->
    eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0 = Returned (vA, finalA) ->
    eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0 = Returned (vB, finalB) ->
    eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0 = Returned (vF, finalF) ->
    byte_memory_equiv finalB finalF.
Proof.
  intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA schemaB
    sepAB linked linkAF linkBF plan argsA argsB argsF argumentsA argumentsB argumentsF entriesA entriesB
    fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF
    Context Check Linked LinkAF LinkBF SepAB IdsA IdsB IdsF
    AttachA AttachB AttachF ContractA ContractB EquivB RunA RunB RunF.
  unfold horizontal_fusion_check in Check.
  destruct (horizontal_fusion_extract paramsA bodyA paramsB bodyB paramsF bodyF linkAF linkBF)
    as [found|] eqn:Extract; [|discriminate].
  destruct (horizontal_fusion_checkb paramsA paramsB paramsF sepAB linked linkAF linkBF found)
    eqn:Valid; [|discriminate].
  injection Check as ->.
  assert (ExtProps :
    describe_horiz_loop bodyA = Some (hp_A plan) /\
    describe_horiz_loop bodyB = Some (hp_B plan) /\
    describe_horiz_loop bodyF = Some (hp_F plan) /\
    hl_prefix (hp_F plan) = hp_PA plan ++ hp_PB plan /\
    hl_body (hp_F plan) = hp_FA plan ++ hp_FB plan).
  { unfold horizontal_fusion_extract in Extract.
    destruct (describe_horiz_loop bodyA) as [A|]; [|discriminate].
    destruct (describe_horiz_loop bodyB) as [B|]; [|discriminate].
    destruct (describe_horiz_loop bodyF) as [F|]; [|discriminate].
    destruct (infer_param_map (map fst paramsA) (map fst paramsF) linkAF) as [liveA mapA].
    destruct (infer_param_map (map fst paramsB) (map fst paramsF) linkBF) as [liveB mapB].
    injection Extract as <-; cbn; repeat split; symmetry; apply firstn_skipn. }
  destruct ExtProps as [DescA [DescB [DescF [ShapeP ShapeF]]]].
  apply describe_horiz_loop_sound in DescA, DescB, DescF.
  unfold horizontal_fusion_checkb in Valid; cbv beta zeta in Valid.
  destruct (view_positions (map fst paramsA) (horiz_store_views (hl_body (hp_A plan)))) as [wA|] eqn:EwA; [|discriminate].
  destruct (view_positions (map fst paramsB) (horiz_store_views (hl_body (hp_B plan)))) as [wB|] eqn:EwB; [|discriminate].
  destruct (view_positions (map fst paramsA) (horiz_load_views (hl_body (hp_A plan)))) as [rA|] eqn:ErA; [|discriminate].
  destruct (view_positions (map fst paramsB) (horiz_load_views (hl_body (hp_B plan)))) as [rB|] eqn:ErB; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[PrimPrefixA PrimPrefixB] LoadFreeA] LoadFreeB] MapAOk] MapBOk] RenamedPrefixA] RenamedPrefixB] RenamedA] RenamedB] FreshIA] DisjIA] FreshIB] LowerA] UpperA] StepA] LowerF] UpperF] StepF] InductionF] LinkIndex] LinkLo] LinkHi] LinkSt] SepWAWB] SepRAWA] SepRAWB] SepRBWA] SepRBWB] MemA] MemB].
  apply nat_list_eqb_spec in LoadFreeA, LoadFreeB.
  apply Nat.eqb_eq in LowerF, UpperF, StepF, InductionF, LinkIndex.
  apply Bool.negb_true_iff in FreshIA, FreshIB.
  apply memb_sound in LowerA, UpperA, StepA.
  set (A := hp_A plan) in *; set (B := hp_B plan) in *; set (F := hp_F plan) in *.
  set (liveA := hp_liveA plan) in *; set (liveB := hp_liveB plan) in *.
  set (sigma := rename_of (hp_sigma plan)) in *; set (rho := rename_of (hp_rho plan)) in *.
  set (EA0 := argument_environment argumentsA); set (EB0 := argument_environment argumentsB); set (EF0 := argument_environment argumentsF).
  pose proof (attach_length _ _ _ AttachA) as LengthA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkAF IdsA IdsF AttachA AttachF MapAOk) as ParamsA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkBF IdsB IdsF AttachB AttachF MapBOk) as ParamsB.
  assert (AllParamsA : forall id, In id (map fst paramsA) -> EA0 id <> None).
  { intros id Hin; apply In_nth_error in Hin as [p Hp].
    destruct (attach_lookup _ _ _ _ _ IdsA AttachA Hp) as [v [_ He]]; unfold EA0; rewrite He; discriminate. }
  set (nA := length (map fst paramsA)) in *.
  set (wB' := map (fun q => nA + q) wB) in *.
  set (rB' := map (fun q => nA + q) rB) in *.
  set (WA := positions_allocs (argsA ++ argsB) wA).
  set (WB := positions_allocs (argsA ++ argsB) wB').
  assert (DisjW : forall id, In id WA -> ~ In id WB).
  { intros id Ha Hb.
    destruct (positions_allocs_spec _ _ _ Ha) as [pa [da [Hpa [Hda <-]]]].
    destruct (positions_allocs_spec _ _ _ Hb) as [pb [db [Hpb [Hdb Heq]]]].
    eapply (positions_allocs_disjoint _ _ _ _ _ SepAB SepWAWB pa pb da db Hpa Hpb Hda Hdb); symmetry; exact Heq. }
  assert (ViewA_at : forall p v, nth_error (map fst paramsA) p = Some v -> In p (wA ++ rA) ->
    exists b d, EA0 v = Some b /\ runtime_view_layout b = Some d /\ argument_view (argsA ++ argsB) p = Some d).
  { intros p v Hp Hin.
    destruct (attach_lookup _ _ _ _ _ IdsA AttachA Hp) as [b [Hb He]].
    rewrite nth_error_map in Hp; destruct (nth_error paramsA p) as [[id ty]|] eqn:Hpp; [|discriminate]; injection Hp as ->.
    rewrite forallb_forall in MemA; specialize (MemA p Hin); rewrite Hpp in MemA.
    destruct (binding_has_view_from_contract _ _ _ _ _ _ _ _ _ _ ContractA Hpp Hb MemA) as [d Hd].
    exists b, d; repeat split; try assumption.
    assert (Hb' : nth_error (argsA ++ argsB) p = Some b) by (rewrite nth_error_app1 by (eapply nth_error_bound; exact Hb); exact Hb).
    rewrite (argument_view_layout _ _ _ Hb'); exact Hd. }
  assert (ViewB_at : forall q v, nth_error (map fst paramsB) q = Some v -> In q (wB ++ rB) ->
    exists b d, EB0 v = Some b /\ runtime_view_layout b = Some d /\ argument_view (argsA ++ argsB) (nA + q) = Some d).
  { intros q v Hq Hin.
    destruct (attach_lookup _ _ _ _ _ IdsB AttachB Hq) as [b [Hb He]].
    rewrite nth_error_map in Hq; destruct (nth_error paramsB q) as [[id ty]|] eqn:Hqp; [|discriminate]; injection Hq as ->.
    rewrite forallb_forall in MemB; specialize (MemB q Hin); rewrite Hqp in MemB.
    destruct (binding_has_view_from_contract _ _ _ _ _ _ _ _ _ _ ContractB Hqp Hb MemB) as [d Hd].
    exists b, d; repeat split; try assumption.
    assert (Hb' : nth_error (argsA ++ argsB) (nA + q) = Some b).
    { rewrite nth_error_app2 by (unfold nA; lia); rewrite LengthA; unfold nA.
      replace (length (map fst paramsA) + q - length (map fst paramsA)) with q by lia; exact Hb. }
    rewrite (argument_view_layout _ _ _ Hb'); exact Hd. }
  assert (WvA : views_in_set (horiz_store_views (hl_body A)) EA0 WA).
  { intros v Hv; destruct (view_positions_in _ _ _ _ EwA Hv) as [p [Hp Hinp]].
    apply find_position_sound in Hp.
    destruct (ViewA_at p v Hp (in_or_app _ _ _ (or_introl Hinp))) as [b [d [Eb [Hd Harg]]]].
    exists b, d; repeat split; try assumption; eapply positions_allocs_in; eassumption. }
  assert (WvB : views_in_set (horiz_store_views (hl_body B)) EB0 WB).
  { intros v Hv; destruct (view_positions_in _ _ _ _ EwB Hv) as [q [Hq Hinq]].
    apply find_position_sound in Hq.
    destruct (ViewB_at q v Hq (in_or_app _ _ _ (or_introl Hinq))) as [b [d [Eb [Hd Harg]]]].
    exists b, d; repeat split; try assumption; eapply positions_allocs_in; [apply in_map; exact Hinq|exact Harg]. }
  assert (RvA : views_avoid_sets (horiz_load_views (hl_body A)) EA0 WA WB).
  { intros v Hv; destruct (view_positions_in _ _ _ _ ErA Hv) as [p [Hp Hinp]].
    apply find_position_sound in Hp.
    destruct (ViewA_at p v Hp (in_or_app _ _ _ (or_intror Hinp))) as [b [d [Eb [Hd Harg]]]].
    exists b, d; repeat split; try assumption.
    - intro Hin; destruct (positions_allocs_spec _ _ _ Hin) as [pw [dw [Hpw [Hdw Heq]]]].
      eapply (positions_allocs_disjoint _ _ _ _ _ SepAB SepRAWA p pw d dw Hinp Hpw Harg Hdw); symmetry; exact Heq.
    - intro Hin; destruct (positions_allocs_spec _ _ _ Hin) as [pw [dw [Hpw [Hdw Heq]]]].
      eapply (positions_allocs_disjoint _ _ _ _ _ SepAB SepRAWB p pw d dw Hinp Hpw Harg Hdw); symmetry; exact Heq. }
  assert (RvB : views_avoid_sets (horiz_load_views (hl_body B)) EB0 WA WB).
  { intros v Hv; destruct (view_positions_in _ _ _ _ ErB Hv) as [q [Hq Hinq]].
    apply find_position_sound in Hq.
    destruct (ViewB_at q v Hq (in_or_app _ _ _ (or_intror Hinq))) as [b [d [Eb [Hd Harg]]]].
    exists b, d; repeat split; try assumption.
    - intro Hin; destruct (positions_allocs_spec _ _ _ Hin) as [pw [dw [Hpw [Hdw Heq]]]].
      eapply (positions_allocs_disjoint _ _ _ _ _ SepAB SepRBWA (nA + q) pw d dw (in_map _ _ _ Hinq) Hpw Harg Hdw); symmetry; exact Heq.
    - intro Hin; destruct (positions_allocs_spec _ _ _ Hin) as [pw [dw [Hpw [Hdw Heq]]]].
      eapply (positions_allocs_disjoint _ _ _ _ _ SepAB SepRBWB (nA + q) pw d dw (in_map _ _ _ Hinq) Hpw Harg Hdw); symmetry; exact Heq. }
  pose proof (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkLo) as LinkLo'.
  pose proof (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkHi) as LinkHi'.
  pose proof (bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkSt) as LinkSt'.
  assert (HfrA : ~ In (hl_induction A) (fusion_result_ids (hl_prefix A) ++ liveA))
    by (intro H; apply memb_complete in H; congruence).
  assert (HfrB : ~ In (hl_induction B) (fusion_result_ids (hl_prefix B) ++ liveB))
    by (intro H; apply memb_complete in H; congruence).
  assert (HdisjA : forall s, In s (fusion_result_ids (hl_prefix A) ++ liveA) -> sigma s <> sigma (hl_induction A)).
  { intros s Hs; rewrite forallb_forall in DisjIA; specialize (DisjIA s Hs).
    apply Bool.negb_true_iff in DisjIA; apply Nat.eqb_neq in DisjIA; exact DisjIA. }
  rewrite DescA in RunA; rewrite DescB in RunB.
  rewrite DescF, ShapeP, ShapeF, LowerF, UpperF, StepF, InductionF in RunF.
  exact (horiz_fused_region iw cfg context Context sigma rho liveA liveB
    (hl_prefix A) (hl_prefix B) (hp_PA plan) (hp_PB plan)
    (hl_body A) (hl_body B) (hp_FA plan) (hp_FB plan)
    (hl_lower A) (hl_upper A) (hl_step A) (hl_induction A)
    (hl_lower B) (hl_upper B) (hl_step B) (hl_induction B)
    (map fst paramsA) (map fst paramsB)
    PrimPrefixA PrimPrefixB LoadFreeA LoadFreeB RenamedPrefixA RenamedPrefixB RenamedA RenamedB
    HfrA HdisjA HfrB LowerA UpperA StepA LinkIndex
    WA WB EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF
    DisjW ParamsA ParamsB AllParamsA LinkLo' LinkHi' LinkSt' WvA WvB RvA RvB EquivB RunA RunB RunF).
Qed.
