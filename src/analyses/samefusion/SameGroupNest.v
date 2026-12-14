(** * Same-group fusion of an output-fold nest producer with a flat consumer, intermediates dropped (#1639).
    The producer [A] is a row/column nest whose column body (readonly folds and primitives) ends in
    stores of several intermediates [T_t[o] := x_t] at the row-major group index [o = row*P + column].
    The consumer [B] is a flat loop over [N = R*P*S] elements whose body may be any structured region;
    it reads the intermediates only at its group [i / S] ([gf_region]). The fused kernel [F] runs, for
    each group [k], [A]'s renamed body, a primitive block [X] computing [k*S] and [k*S + S], and a loop
    over the group's elements [k*S <= i < k*S + S] with [B]'s renamed body, whose intermediate loads
    are replaced by [A]'s stored SSA values. [F] never writes the intermediates.
    Given the three serial runs, every caller allocation outside the intermediates' is byte-equal
    after [B] and after [F] ([bitwise-outside/v1] over a set). *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame ScopedStructuredRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.memory Require Import RankOneAccess IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop SameIndexIteration SameIndexFold
  SameIndexNest SameIndexPrune SameGroupEffect SameGroupRegion SameGroupStores.
Import ListNotations.

(** ** Helpers *)
Lemma allocation_agree_parts : forall m n id,allocation_agree m n id ->
  mem_hdr m id=mem_hdr n id /\ forall z,mem_loc m id z=mem_loc n id z.
Proof.
  intros m n id H;unfold allocation_agree,mem_hdr,mem_loc in *.
  destruct (m id),(n id);try contradiction;[|split;reflexivity].
  unfold allocation_equiv in H;destruct H as [Hh Hc];cbn;split;[rewrite Hh;reflexivity|intros z;rewrite Hc;reflexivity].
Qed.

Lemma mem_agree_trans : forall R m n p,mem_agree R m n -> mem_agree R n p -> mem_agree R m p.
Proof.
  intros R m n p [H1 C1] [H2 C2];split;[intros id;rewrite H1;apply H2|intros id z Hr;rewrite C1 by exact Hr;apply C2;exact Hr].
Qed.

Lemma mem_agree_intro : forall (R:nat->Prop) m n,(forall id,mem_hdr m id=mem_hdr n id) ->
  (forall id,R id -> allocation_agree m n id) -> mem_agree R m n.
Proof. intros R m n H C;split;[exact H|intros id z Hr;exact (proj2 (allocation_agree_parts _ _ _ (C id Hr)) z)]. Qed.

Lemma primitive_result_only : forall iw cfg context fuel run instruction env memory local final id,
  fusion_primitiveb instruction=true ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  ~In id (instruction_result_ids instruction) -> local id=env id.
Proof.
  intros iw cfg context fuel run instruction env memory local final id Primitive Execute NotIn.
  destruct instruction;cbn[fusion_primitiveb]in Primitive;try discriminate;
  cbn[instruction_result_ids]in NotIn;
  unfold eval_instruction_in_context in Execute;
  destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Execute;try discriminate;
  repeat match type of Execute with
  | context[bind_execution(bind_fresh ?e ?i ?v)_]=>
      let Fresh:=fresh"Fresh"in destruct(bind_fresh e i v)as[next|r| |r|r]eqn:Fresh;cbn[bind_execution]in Execute;
      try discriminate;injection Execute as <- _;destruct(bind_fresh_shape _ _ _ _ Fresh)as[_[_ Other]];
      apply Other;intro E;apply NotIn;left;symmetry;exact E
  | context[bind_execution ?outcome _]=>let value:=fresh"value"in
      destruct outcome as[value|r| |r|r];cbn[bind_execution]in Execute;try discriminate end;
  try (injection Execute as <- _;reflexivity).
Qed.

Theorem primitive_prefix_unbound : forall instructions iw cfg context fuel env memory remaining local final id,
  forallb fusion_primitiveb instructions=true ->
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  ~In id (fusion_result_ids instructions) -> local id=env id.
Proof.
  induction instructions as[|instruction following IH];intros iw cfg context fuel env memory remaining local final id
  Primitive Execute NotIn;[cbn in Execute;injection Execute as _ <- _;reflexivity|].
  cbn[forallb]in Primitive;apply Bool.andb_true_iff in Primitive as[Head Rest].
  cbn[eval_instruction_prefix]in Execute;destruct(check_execution_context iw context)as[[]|r| |r|r];
  cbn[bind_execution]in Execute;try discriminate;destruct fuel as[|fuel];[discriminate|].
  destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
    as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
  cbn[fusion_result_ids flat_map]in NotIn.
  rewrite (IH _ _ _ _ _ _ _ _ _ _ Rest Execute ltac:(intro H;apply NotIn;apply in_or_app;right;exact H)).
  eapply primitive_result_only;[exact Head|exact Step|intro H;apply NotIn;apply in_or_app;left;exact H].
Qed.

Lemma affine_prefix_facts_from : forall l facts id e,In (id,e) (affine_prefix_facts facts l) ->
  In (id,e) facts \/ In id (fusion_result_ids l).
Proof.
  induction l as [|a l IH];intros facts id e H;cbn [affine_prefix_facts] in H;[left;exact H|].
  destruct (IH _ _ _ H) as [H1|H1].
  - unfold affine_instruction_facts in H1;destruct a;try (left;exact H1).
    destruct (derive_affine_scalar facts operation operands);[|left;exact H1].
    destruct H1 as [E|H1];[injection E as <- _;right;cbn;left;reflexivity|left;exact H1].
  - right;cbn [fusion_result_ids flat_map];apply in_or_app;right;exact H1.
Qed.

Lemma loop_run_count_from : forall iw g start upper count states,
  loop_run iw g start 1 upper count states -> (start<=upper)%Z -> Z.of_nat count=(upper-start)%Z.
Proof.
  intros iw g start upper count states Run Le.
  pose proof (loop_run_stop _ _ _ _ _ _ _ Run) as Stop.
  destruct count as [|n];[lia|].
  destruct (loop_run_steps _ _ _ _ _ _ _ Run n ltac:(lia)) as [Below _];lia.
Qed.

Lemma Forall2_nth_right : forall (A B:Type) (P:A->B->Prop) l1 l2 n b,
  Forall2 P l1 l2 -> nth_error l2 n = Some b -> exists a, nth_error l1 n = Some a /\ P a b.
Proof.
  intros A B P l1 l2 n b H;revert n;induction H as [|x y l1 l2 Pxy Rest IH];intros n E;[destruct n;discriminate|].
  destruct n as [|n];[injection E as <-;exists x;split;[reflexivity|exact Pxy]|exact (IH n E)].
Qed.

Section GroupNest.
Variables (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variables (sigma rho : nat -> nat).
Variables (liveA liveB bscope : list nat) (prefixA prefixB PA PB setupA setupF bodyA FA X : list structured_instruction).
Variables (ps : list (nat * nat)) (RB FBR : structured_region).
Variables (loR hiR stR row loC hiC stC col oA loB hiB stB iB bX eX oneX iF : nat).
Variables (Lv Sv Tv : nat -> bool) (target : nat -> nat) (zS : Z).

Let topA0 := liveA ++ fusion_result_ids prefixA.
Let topR := topA0 ++ row :: fusion_result_ids setupA.
Let topA := topR ++ [col].
Let suppA := topA ++ fusion_result_ids bodyA.
Let live_topB := fusion_result_ids prefixB ++ liveB.
Let scopeB := fun id => In id (iB :: live_topB ++ bscope).
Let factsB := affine_prefix_facts [] prefixB.
Let factsG := (iB, {| affine_row := zS; affine_column := 1; affine_constant := 0 |}) :: factsB.
Let factsX := affine_prefix_facts ((sigma oA, affine_row_index) :: map (fun p => (rho (fst p), snd p)) factsB) X.

Hypothesis PrimPrefixA : forallb fusion_primitiveb prefixA = true.
Hypothesis PrimPrefixB : forallb fusion_primitiveb prefixB = true.
Hypothesis PrimSetup : forallb fusion_primitiveb setupA = true.
Hypothesis PrimX : forallb fusion_primitiveb X = true.
Hypothesis FoldA : forallb fold_instructionb bodyA = true.
Hypothesis LoadFreeA : fusion_load_views prefixA = [].
Hypothesis LoadFreeB : fusion_load_views prefixB = [].
Hypothesis LoadFreeSetup : fusion_load_views setupA = [].
Hypothesis RenamedPrefixA : renamed_primitives (fun id => In id topA0) sigma prefixA PA.
Hypothesis RenamedPrefixB : prim_list_renamedb liveB rho prefixB PB = true.
Hypothesis RenamedSetup : renamed_primitives (fun id => In id topR) sigma setupA setupF.
Hypothesis RenamedA : renamed_folds suppA sigma bodyA FA.
Hypothesis InjectiveA : scoped_renaming_injective (fun id => In id (suppA ++ fold_inner bodyA)) sigma.
Hypothesis RelB : gf_region scopeB rho Lv Sv Tv target zS factsG RB FBR.
Hypothesis InjectiveB : scoped_renaming_injective scopeB rho.
Hypothesis FreshIB : ~ In iB live_topB.
Hypothesis BscopeFresh : forall id, In id bscope -> id <> iB /\ ~ In id (fusion_result_ids prefixB).
Hypothesis ValuesA : Forall (fun p => In (snd p) suppA) ps.
Hypothesis IndexA : In oA suppA.
Hypothesis BoundsA : Forall (fun id => In id topA0) [loR; hiR; stR; loC; hiC; stC].
Hypothesis LinkInduction : rho iB = iF.
Hypothesis FactB : affine_lookup factsX bX = Some {| affine_row := zS; affine_column := 0; affine_constant := 0 |}.
Hypothesis FactE : affine_lookup factsX eX = Some {| affine_row := zS; affine_column := 0; affine_constant := zS |}.
Hypothesis FactOne : affine_lookup factsX oneX = Some (affine_literal 1).

Let regionA := list_region (bodyA ++ store_instrs ps oA).
Let regionF := row_region (FA ++ X) bX eX oneX iF FBR.

Theorem group_nest_region : forall (zR zP : Z)
    EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
    (Tl : list (runtime_binding * memref_descriptor)),
  (0 <= zR < scalar_half iw Index)%Z -> (0 <= zP < scalar_half iw Index)%Z -> (0 < zS)%Z ->
  (zR * zP * zS < scalar_half iw Index)%Z -> (1 < scalar_half iw Index)%Z ->
  let facts0 := affine_prefix_facts [] prefixA in
  affine_lookup facts0 loR = Some (affine_literal 0) ->
  affine_lookup facts0 stR = Some (affine_literal 1) ->
  affine_lookup facts0 loC = Some (affine_literal 0) ->
  affine_lookup facts0 stC = Some (affine_literal 1) ->
  affine_lookup factsB loB = Some (affine_literal 0) ->
  affine_lookup factsB stB = Some (affine_literal 1) ->
  fixed_bound EA0 facts0 hiR zR ->
  affine_lookup facts0 hiC = Some (affine_literal zP) ->
  fixed_bound EB0 factsB hiB (zR * zP * zS)%Z ->
  affine_lookup (affine_prefix_facts ((col, affine_column_index) ::
    affine_prefix_facts ((row, affine_row_index) :: facts0) setupA) bodyA) oA
    = Some {| affine_row := zP; affine_column := 1; affine_constant := 0 |} ->
  (forall id, In id liveA -> EA0 id <> None /\ EA0 id = EF0 (sigma id)) ->
  (forall id, In id liveB -> EB0 id <> None /\ EB0 id = EF0 (rho id)) ->
  Forall2 (fun p bd => EA0 (fst p) = Some (fst bd) /\ runtime_view_layout (fst bd) = Some (snd bd) /\
    view_offset (snd bd) = 0%Z /\ view_strides (snd bd) = [1%Z]) ps Tl ->
  NoDup (t_allocs Tl) ->
  (forall v, Tv v = true -> exists n p bd, nth_error ps n = Some p /\ nth_error Tl n = Some bd /\
     EB0 v = Some (fst bd) /\ target v = sigma (snd p)) ->
  (forall v, Lv v = true -> exists b d, EB0 v = Some b /\ runtime_view_layout b = Some d /\
     ~ In (view_allocation d) (t_allocs Tl)) ->
  (forall v, Sv v = true -> exists b d, EB0 v = Some b /\ runtime_view_layout b = Some d /\
     ~ In (view_allocation d) (t_allocs Tl)) ->
  (forall view, In view (fold_load_views bodyA) -> exists b d, EA0 view = Some b /\ runtime_view_layout b = Some d /\
     ~ In (view_allocation d) (t_allocs Tl) /\
     forall v b' d', Sv v = true -> EB0 v = Some b' -> runtime_view_layout b' = Some d' -> view_allocation d' <> view_allocation d) ->
  (forall id, In id bscope -> EB0 id = None) ->
  byte_memory_equiv MB0 finalA ->
  eval_region_in_context fuelA iw cfg context ReturnExit []
    (nest_region prefixA loR hiR stR row setupA loC hiC stC col regionA) EA0 M0 = Returned (valuesA, finalA) ->
  eval_region_in_context fuelB iw cfg context ReturnExit [] (flat_region prefixB loB hiB stB iB RB) EB0 MB0 = Returned (valuesB, finalB) ->
  eval_region_in_context fuelF iw cfg context ReturnExit []
    (nest_region (PA ++ PB) (sigma loR) (sigma hiR) (sigma stR) (sigma row) setupF
      (sigma loC) (sigma hiC) (sigma stC) (sigma col) regionF) EF0 M0 = Returned (valuesF, finalF) ->
  forall id, ~ In id (t_allocs Tl) -> allocation_agree finalB finalF id.
Proof.
  intros zR zP EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF Tl
    RRange PRange SRange BRange OneRange facts0
    LitLoR LitStR LitLoC LitStC LitLoB LitStB FixR LitP FixB OutFact
    ParamsA ParamsB TViews TDistinct TvMap LoadViewsB StoreViewsB AViews Unbound EquivB RunA RunB RunF.
  set (zN := (zR * zP * zS)%Z) in *.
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
  assert (Models0 : forall r c, affine_environment_models iw r c facts0 EA).
  { intros r c; exact (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimPrefixA)
      (fun id e (H : In (id, e) []) => match H with end) PrefA). }
  assert (ModelsB : forall r c, affine_environment_models iw r c factsB EB).
  { intros r c; exact (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimPrefixB)
      (fun id e (H : In (id, e) []) => match H with end) PrefB). }
  assert (ValLoR : EA loR = Some (ScalarBinding (make_bits iw Index 0%Z))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitLoR]).
  assert (ValStR : EA stR = Some (ScalarBinding (make_bits iw Index 1%Z))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitStR]).
  assert (ValLoC : EA loC = Some (ScalarBinding (make_bits iw Index 0%Z))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitLoC]).
  assert (ValStC : EA stC = Some (ScalarBinding (make_bits iw Index 1%Z))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitStC]).
  assert (ValHiC : EA hiC = Some (ScalarBinding (make_bits iw Index zP))) by (eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact LitP]).
  assert (ValLoB : EB loB = Some (ScalarBinding (make_bits iw Index 0%Z))) by (eapply affine_literal_value; [exact (ModelsB 0%Z 0%Z)|exact LitLoB]).
  assert (ValStB : EB stB = Some (ScalarBinding (make_bits iw Index 1%Z))) by (eapply affine_literal_value; [exact (ModelsB 0%Z 0%Z)|exact LitStB]).
  assert (ZRP : (0 <= zR * zP)%Z) by nia.
  assert (ZRPS : (zR * zP <= zN)%Z) by (unfold zN; nia).
  assert (ValHiR : EA hiR = Some (ScalarBinding (make_bits iw Index zR))).
  { destruct FixR as [Lit|Arg]; [eapply affine_literal_value; [exact (Models0 0%Z 0%Z)|exact Lit]|].
    pose proof (index_modulus_twice iw); rewrite (make_bits_small iw zR) by nia; exact (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Arg). }
  assert (ValHiB : EB hiB = Some (ScalarBinding (make_bits iw Index zN))).
  { destruct FixB as [Lit|Arg]; [eapply affine_literal_value; [exact (ModelsB 0%Z 0%Z)|exact Lit]|].
    pose proof (index_modulus_twice iw); rewrite (make_bits_small iw zN) by (unfold zN in *; nia).
    exact (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ Arg). }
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
    (loop_value_make_bits iw zR ltac:(nia)) in RunLoopRA, RunLoopRF.
  rewrite (loop_value_make_bits iw 0%Z ltac:(lia)), (loop_value_make_bits iw 1%Z ltac:(lia)),
    (loop_value_make_bits iw zN ltac:(unfold zN in *; nia)) in RunLoopB.
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopRA) as [_ [R [sRA [FirstRA [LastRA LRA]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopRF) as [_ [RF [sRF [FirstRF [LastRF LRF]]]]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopB) as [_ [N [sB [FirstB [LastB LB]]]]].
  pose proof (loop_run_count _ _ _ _ _ _ _ _ _ _ LRA LRF) as <-.
  pose proof (loop_run_count_value _ _ _ _ _ LRA (proj1 RRange)) as Rval.
  pose proof (loop_run_count_value _ _ _ _ _ LB ltac:(unfold zN; nia)) as Nval.
  set (P := Z.to_nat zP).
  assert (Pval : Z.of_nat P = zP) by (unfold P; lia).
  set (Sn := Z.to_nat zS).
  assert (Sval : Z.of_nat Sn = zS) by (unfold Sn; lia).
  set (G := (R * P)%nat).
  assert (Nmul : N = (G * Sn)%nat) by (unfold G, zN in *; nia).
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
      (loop_value_make_bits iw zP ltac:(nia)) in RunCA, RunCF.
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
  assert (LastA : sA G = finalA) by (unfold sA, G, flat_states; rewrite Nat.ltb_irrefl; exact LastRA).
  assert (FirstF : sF 0%nat = M0) by (unfold sF; rewrite (flat_states_zero CF sRF R P HCF_rows); exact FirstRF).
  assert (LastF : sF G = finalF) by (unfold sF, G, flat_states; rewrite Nat.ltb_irrefl; exact LastRF).
  (* One event per group: the producer's body and stores, and the fused event. *)
  assert (EventK : forall k, (k < G)%nat ->
    exists EAc EFc EA1,
      (forall id, In id topA -> EAc id <> None /\ EAc id = EFc (sigma id)) /\
      (forall id, In id live_topB -> EB id <> None /\ EB id = EFc (rho id)) /\
      existing_bindings_preserved EA EAc /\
      (exists fA remA, eval_instruction_prefix fA iw cfg context bodyA EAc (sA k) = Returned (remA, (EA1, sA k))) /\
      EA1 oA = Some (ScalarBinding (make_bits iw Index (Z.of_nat k))) /\
      stores_run iw cfg (execution_access_context context) EA1 ps (Z.of_nat k) (sA k) (sA (S k)) /\
      (exists fcF, eval_region_in_context fcF iw cfg context YieldExit [] regionF EFc (sF k) = Returned ([], sF (S k)))).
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
    rewrite <- H, <- HkA, <- HskA in RunCA; rewrite <- H0, <- HkF, <- HskF in RunCF.
    destruct (list_region_returned _ _ _ _ _ _ _ _ _ Context RunCA) as [remA [EA2 PrefCA]].
    destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefCA) as [rA1 [EA1 [mA1 [PBody PStores]]]].
    pose proof (fold_prefix_memory _ _ _ Context _ _ _ _ _ _ _ FoldA PBody) as ->.
    assert (ModC : affine_environment_models iw (Z.of_nat r) (Z.of_nat c)
      ((col, affine_column_index) :: affine_prefix_facts ((row, affine_row_index) :: facts0) setupA) EAc).
    { intros id e [He|Htr].
      - injection He as <- <-; unfold affine_value, affine_column_index; cbn [affine_row affine_column affine_constant].
        replace (0 * Z.of_nat r + 1 * Z.of_nat c + 0)%Z with (Z.of_nat c) by ring; exact HereCA.
      - assert (Hne : id <> col).
        { intro E; subst id; pose proof (ModR (Z.of_nat c) _ _ Htr); congruence. }
        rewrite OtherCA by exact Hne; exact (ModR (Z.of_nat c) id e Htr). }
    pose proof (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ FoldA ModC PBody _ _ (affine_lookup_member _ _ _ OutFact)) as Ho.
    unfold affine_value in Ho; cbn [affine_row affine_column affine_constant] in Ho.
    replace (zP * Z.of_nat r + 1 * Z.of_nat c + 0)%Z with (Z.of_nat k) in Ho by nia.
    destruct (store_instrs_run _ _ _ _ _ _ _ _ _ _ _ _ Context Ho PStores) as [_ Stores].
    exists EAc, EFc, EA1; repeat split.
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
    - exists fcA, rA1; exact PBody.
    - exact Ho.
    - exact Stores.
    - exists fcF; exact RunCF. }
  set (dE := fun _ : nat => @None runtime_binding).
  destruct (finite_choice _ (dE, dE, dE)
    (fun k '(EAc, EFc, EA1) =>
      (forall id, In id topA -> EAc id <> None /\ EAc id = EFc (sigma id)) /\
      (forall id, In id live_topB -> EB id <> None /\ EB id = EFc (rho id)) /\
      existing_bindings_preserved EA EAc /\
      (exists fA remA, eval_instruction_prefix fA iw cfg context bodyA EAc (sA k) = Returned (remA, (EA1, sA k))) /\
      EA1 oA = Some (ScalarBinding (make_bits iw Index (Z.of_nat k))) /\
      stores_run iw cfg (execution_access_context context) EA1 ps (Z.of_nat k) (sA k) (sA (S k)) /\
      (exists fcF, eval_region_in_context fcF iw cfg context YieldExit [] regionF EFc (sF k) = Returned ([], sF (S k)))) G)
    as [evt Hevt].
  { intros k Hk; destruct (EventK k Hk) as [EAc [EFc [EA1 Hd]]]; exists (EAc, EFc, EA1); exact Hd. }
  clear EventK.
  (* The intermediates' bindings. *)
  assert (SV : forall env, existing_bindings_preserved EA0 env -> stores_views env ps Tl).
  { intros env Pres; unfold stores_views; eapply Forall2_impl; [|exact TViews].
    intros p bd [Eb [Ly _]]; split; [apply Pres; exact Eb|exact Ly]. }
  assert (PresEA : existing_bindings_preserved EA0 EA) by (eapply prefix_preserves; exact PrefA).
  assert (TBd : forall n bd, nth_error Tl n = Some bd -> runtime_view_layout (fst bd) = Some (snd bd) /\
    view_offset (snd bd) = 0%Z /\ view_strides (snd bd) = [1%Z] /\ In (view_allocation (snd bd)) (t_allocs Tl)).
  { intros n bd Nb; destruct (Forall2_nth_right _ _ _ _ _ _ _ TViews Nb) as [p [_ [_ [Ly [Off Str]]]]].
    split; [exact Ly|split; [exact Off|split; [exact Str|]]].
    unfold t_allocs; apply in_map_iff; exists bd; split; [reflexivity|eapply nth_error_In; exact Nb]. }
  assert (EvtData : forall k, (k < G)%nat ->
      (forall id, In id topA -> fst (fst (evt k)) id <> None /\ fst (fst (evt k)) id = snd (fst (evt k)) (sigma id)) /\
      (forall id, In id live_topB -> EB id <> None /\ EB id = snd (fst (evt k)) (rho id)) /\
      existing_bindings_preserved EA (fst (fst (evt k))) /\
      (exists fA remA, eval_instruction_prefix fA iw cfg context bodyA (fst (fst (evt k))) (sA k) = Returned (remA, (snd (evt k), sA k))) /\
      snd (evt k) oA = Some (ScalarBinding (make_bits iw Index (Z.of_nat k))) /\
      stores_run iw cfg (execution_access_context context) (snd (evt k)) ps (Z.of_nat k) (sA k) (sA (S k)) /\
      (exists fcF, eval_region_in_context fcF iw cfg context YieldExit [] regionF (snd (fst (evt k))) (sF k) = Returned ([], sF (S k)))).
  { intros k Hk; pose proof (Hevt k Hk) as Ek; destruct (evt k) as [[EAc EFc] EA1]; exact Ek. }
  assert (PresE1 : forall k, (k < G)%nat -> existing_bindings_preserved EA0 (snd (evt k))).
  { intros k Hk; destruct (EvtData k Hk) as [_ [_ [PresCA [[fA [remA PBody]] _]]]].
    intros id v Hb; apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PBody), PresCA, PresEA; exact Hb. }
  assert (FrameA : forall k, (k < G)%nat -> forall id, ~ In id (t_allocs Tl) -> sA (S k) id = sA k id).
  { intros k Hk id NotT; destruct (EvtData k Hk) as [_ [_ [_ [_ [_ [Stores _]]]]]].
    exact (stores_frame _ _ _ _ _ _ _ _ _ (SV _ (PresE1 k Hk)) Stores id NotT). }
  assert (HdrStep : forall k, (k < G)%nat -> forall id, mem_hdr (sA (S k)) id = mem_hdr (sA k) id).
  { intros k Hk id; destruct (EvtData k Hk) as [_ [_ [_ [_ [_ [Stores _]]]]]].
    exact (stores_hdr _ _ _ _ _ _ _ _ _ (SV _ (PresE1 k Hk)) Stores id). }
  assert (OutsideA : forall k, (k <= G)%nat -> forall id, ~ In id (t_allocs Tl) -> allocation_agree (sA k) M0 id).
  { induction k as [|k IH]; intros Hk id NotT; [rewrite FirstA; apply allocation_agree_refl|].
    eapply allocation_agree_trans; [apply allocation_agree_eq; apply FrameA; [lia|exact NotT]|apply IH; [lia|exact NotT]]. }
  assert (HdrA : forall k, (k <= G)%nat -> forall id, mem_hdr (sA k) id = mem_hdr M0 id).
  { induction k as [|k IH]; intros Hk id; [rewrite FirstA; reflexivity|rewrite HdrStep by lia; apply IH; lia]. }
  assert (Range : forall k, (k < G)%nat -> signed_index_range iw (Z.of_nat k)).
  { intros k Hk; unfold signed_index_range; pose proof (index_modulus_twice iw); pose proof (scalar_modulus_positive iw Index).
    unfold G in Hk; nia. }
  assert (Slot : forall k n p bd, (k < G)%nat -> nth_error ps n = Some p -> nth_error Tl n = Some bd ->
    exists val mid1 mid2, lookup_binding (snd (evt k)) (snd p) = Returned val /\
      mid1 (view_allocation (snd bd)) = sA k (view_allocation (snd bd)) /\
      eval_runtime_memref_store iw cfg (execution_access_context context) mid1 (fst bd) [make_bits iw Index (Z.of_nat k)] val = Returned mid2 /\
      sA (S k) (view_allocation (snd bd)) = mid2 (view_allocation (snd bd))).
  { intros k n p bd Hk Np Nb; destruct (EvtData k Hk) as [_ [_ [_ [_ [_ [Stores _]]]]]].
    exact (stores_slot _ _ _ _ _ _ _ _ _ (SV _ (PresE1 k Hk)) TDistinct Stores n p bd Np Nb). }
  assert (OffsetT : forall k n bd, (k < G)%nat -> nth_error Tl n = Some bd ->
    resolve_memref_access iw (snd bd) [make_bits iw Index (Z.of_nat k)] =
    Returned (Z.of_nat (storage_bytes (view_element (snd bd))) * normalize_bits iw Index (Z.of_nat k))%Z).
  { intros k n bd Hk Nb; destruct (Forall2_nth_right _ _ _ _ _ _ _ TViews Nb) as [p [Np _]].
    destruct (TBd n bd Nb) as [Ly [Off [Str _]]].
    destruct (Slot k n p bd Hk Np Nb) as [val [mid1 [mid2 [_ [_ [St _]]]]]].
    destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Ly St) as [o [_ [_ [_ [Ro _]]]]].
    rewrite Ro; f_equal; exact (successful_direct_iteration_offset _ _ _ _ Off Str Ro). }
  assert (StorePresent : forall m b d args val m', runtime_view_layout b = Some d ->
    eval_runtime_memref_store iw cfg (execution_access_context context) m b args val = Returned m' ->
    m' (view_allocation d) <> None).
  { intros m b d args val m' Ly St; destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Ly St) as [o [a [ty [bits [_ [_ [_ [_ [_ ->]]]]]]]]].
    rewrite replace_allocation_same; discriminate. }
  assert (CellsA : forall j n p bd, (j < G)%nat -> nth_error ps n = Some p -> nth_error Tl n = Some bd ->
    exists val mid1 mid2, lookup_binding (snd (evt j)) (snd p) = Returned val /\
      eval_runtime_memref_store iw cfg (execution_access_context context) mid1 (fst bd) [make_bits iw Index (Z.of_nat j)] val = Returned mid2 /\
      index_cells_agree iw (snd bd) [make_bits iw Index (Z.of_nat j)] mid2 (sA G)).
  { intros j n p bd Hj Np Nb.
    destruct (TBd n bd Nb) as [Ly [Off [Str _]]].
    destruct (Slot j n p bd Hj Np Nb) as [val [mid1 [mid2 [L [M1 [St M2]]]]]].
    exists val, mid1, mid2; split; [exact L|split; [exact St|]].
    assert (Claim : forall m, (S j <= m <= G)%nat -> index_cells_agree iw (snd bd) [make_bits iw Index (Z.of_nat j)] mid2 (sA m)).
    { induction m as [|m IH]; intros Hm; [lia|].
      destruct (Nat.eq_dec m j) as [->|Hne].
      - apply index_cells_agree_allocation; [exact (StorePresent _ _ _ _ _ _ Ly St)|apply allocation_agree_eq; symmetry; exact M2].
      - specialize (IH ltac:(lia)).
        destruct (Slot m n p bd ltac:(lia) Np Nb) as [val' [mid1' [mid2' [_ [M1' [St' M2']]]]]].
        assert (PresentM : sA m (view_allocation (snd bd)) <> None).
        { destruct (IH _ (OffsetT j n bd Hj Nb)) as [_ [b [_ [Hb _]]]]; rewrite Hb; discriminate. }
        eapply index_cells_agree_trans; [exact IH|].
        eapply index_cells_agree_trans; [apply index_cells_agree_allocation; [exact PresentM|apply allocation_agree_eq; symmetry; exact M1']|].
        eapply index_cells_agree_trans;
            [eapply runtime_store_disjoint_cells; [exact Ly|exact St'|exact (OffsetT j n bd Hj Nb)|exact (OffsetT m n bd ltac:(lia) Nb)|]|].
          * assert (Hdist : normalize_bits iw Index (Z.of_nat j) <> normalize_bits iw Index (Z.of_nat m)).
            { intro E; apply normalize_index_injective in E; [lia|apply Range; exact Hj|apply Range; lia]. }
            pose proof (storage_bytes_positive (view_element (snd bd))) as Hpos.
            destruct (Z.lt_total (normalize_bits iw Index (Z.of_nat j)) (normalize_bits iw Index (Z.of_nat m)))
              as [Lt|[E|Gt]]; [right; nia|contradiction|left; nia].
          * apply index_cells_agree_allocation; [exact (StorePresent _ _ _ _ _ _ Ly St')|apply allocation_agree_eq; symmetry; exact M2']. }
    apply Claim; lia. }
  (* Separation sets *)
  set (NotT := fun id => ~ In id (t_allocs Tl)).
  set (Wset := fun id => exists v b d, Sv v = true /\ EB0 v = Some b /\ runtime_view_layout b = Some d /\ view_allocation d = id).
  set (Reads := fun id => exists v b d, Lv v = true /\ EB0 v = Some b /\ runtime_view_layout b = Some d /\ view_allocation d = id).
  assert (TnotW : forall id, In id (t_allocs Tl) -> ~ Wset id).
  { intros id InT [v [b [d [Sv1 [Eb [Ly <-]]]]]].
    destruct (StoreViewsB v Sv1) as [b' [d' [Eb' [Ly' NotT']]]].
    rewrite Eb in Eb'; injection Eb' as <-; rewrite Ly in Ly'; injection Ly' as <-; contradiction. }
  assert (ReadsNotT : forall id, Reads id -> NotT id).
  { intros id [v [b [d [Lv1 [Eb [Ly <-]]]]]] InT.
    destruct (LoadViewsB v Lv1) as [b' [d' [Eb' [Ly' NotT']]]].
    rewrite Eb in Eb'; injection Eb' as <-; rewrite Ly in Ly'; injection Ly' as <-; contradiction. }
  assert (PresEB : existing_bindings_preserved EB0 EB) by (eapply prefix_preserves; exact PrefB).
  assert (LoadViews' : forall v, Lv v = true -> view_in EB Reads v).
  { intros v Lv1; destruct (LoadViewsB v Lv1) as [b [d [Eb [Ly _]]]].
    exists b, d; split; [apply PresEB; exact Eb|split; [exact Ly|exists v, b, d; auto]]. }
  assert (StoreViews' : forall v, Sv v = true -> view_in EB Wset v).
  { intros v Sv1; destruct (StoreViewsB v Sv1) as [b [d [Eb [Ly _]]]].
    exists b, d; split; [apply PresEB; exact Eb|split; [exact Ly|exists v, b, d; auto]]. }
  assert (SubViews' : forall v, Tv v = true -> view_in EB (fun id => ~ Wset id) v).
  { intros v Tv1; destruct (TvMap v Tv1) as [n [p [bd [Np [Nb [Eb _]]]]]].
    destruct (TBd n bd Nb) as [Ly [_ [_ InT]]].
    exists (fst bd), (snd bd); split; [apply PresEB; exact Eb|split; [exact Ly|exact (TnotW _ InT)]]. }
  assert (Base : mem_agree NotT MB0 M0).
  { eapply mem_agree_trans; [apply mem_agree_of_equiv; exact EquivB|].
    rewrite <- LastA; apply mem_agree_intro; [intros id; apply HdrA; lia|intros id NotTid; apply OutsideA; [lia|exact NotTid]]. }
  assert (EBUnbound : forall id, In id bscope -> EB id = None).
  { intros id Hb; destruct (BscopeFresh id Hb) as [_ NotRes].
    rewrite (primitive_prefix_unbound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB NotRes); apply Unbound; exact Hb. }
  assert (Inv : forall k, (k <= G)%nat ->
    mem_agree NotT (sB (k * Sn)%nat) (sF k) /\ mem_agree (fun id => ~ Wset id) (sB (k * Sn)%nat) MB0).
  { induction k as [|k IH]; intros Hk.
    - cbn [Nat.mul]; rewrite FirstB, FirstF; split; [exact Base|split; [reflexivity|reflexivity]].
    - destruct (IH ltac:(lia)) as [I1 I2].
      destruct (EvtData k ltac:(lia)) as [TopAc [TopBc [PresCA [[fA [remA PBody]] [Ho [Stores [fcF RunCF]]]]]]].
      set (EAc := fst (fst (evt k))) in *; set (EFc := snd (fst (evt k))) in *; set (EA1 := snd (evt k)) in *.
      unfold regionF in RunCF.
      destruct (row_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunCF)
        as [rFc [EF2 [midF [loV [hiV [stV [PrefFX [LoF [HiF [StF LoopF]]]]]]]]]].
      destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefFX) as [rf1 [EF1 [mF1 [PFA PX]]]].
      pose proof (renamed_folds_kind _ _ _ _ RenamedA) as FoldFA.
      assert (StartA : scoped_renamed_environment (fun id => In id suppA) sigma EAc EFc).
      { intros id Hin; destruct (in_dec Nat.eq_dec id (fusion_result_ids bodyA)) as [Hres|Hnot].
        - rewrite (fold_prefix_results_fresh _ _ _ Context _ _ _ _ _ _ _ _ FoldA PBody Hres).
          symmetry; eapply (fold_prefix_results_fresh _ _ _ Context _ _ _ _ _ _ _ _ FoldFA PFA).
          rewrite (renamed_folds_results _ _ _ _ RenamedA); apply in_map; exact Hres.
        - apply in_app_or in Hin as [Ht|Hr]; [exact (proj2 (TopAc id Ht))|contradiction]. }
      assert (ViewsA : views_agree (fold_load_views bodyA) EAc (sA k) (sF k)).
      { intros view Hv; destruct (AViews view Hv) as [b [d [Eb [Ly [NotTd NotWd]]]]].
        exists b, d; split; [apply PresCA, PresEA; exact Eb|split; [exact Ly|]].
        assert (NW : ~ Wset (view_allocation d)).
        { intros [v [b' [d' [Sv1 [Eb' [Ly' Ea]]]]]]; exact (NotWd v b' d' Sv1 Eb' Ly' Ea). }
        apply (allocation_agree_trans _ M0); [apply OutsideA; [lia|exact NotTd]|].
        apply (allocation_agree_trans _ finalA); [apply allocation_agree_sym; rewrite <- LastA; apply OutsideA; [lia|exact NotTd]|].
        apply (allocation_agree_trans _ MB0); [apply allocation_agree_sym; exact (EquivB _)|].
        apply (allocation_agree_trans _ (sB (k * Sn)%nat)); [apply allocation_agree_sym; eapply mem_agree_allocation; [exact I2|exact NW]|].
        eapply mem_agree_allocation; [exact I1|exact NotTd]. }
      destruct (fold_prefix_transport _ _ _ Context bodyA FA suppA sigma _ _ EAc EFc (sA k) (sF k) _ _ _ _ _ _
        FoldA RenamedA InjectiveA StartA ViewsA PBody PFA) as [_ [-> RelA]].
      pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimX PX) as ->.
      pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PFA) as PresF1.
      pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PX) as PresF2.
      assert (Seed : affine_environment_models iw (Z.of_nat k) 0%Z
        ((sigma oA, affine_row_index) :: map (fun p => (rho (fst p), snd p)) factsB) EF1).
      { intros id e [He|Hin].
        - injection He as <- <-; rewrite <- (RelA oA IndexA), Ho, affine_value_row; reflexivity.
        - apply in_map_iff in Hin as [[id0 e0] [He Hin]]; cbn in He; injection He as <- <-.
          destruct (affine_prefix_facts_from _ _ _ _ Hin) as [[]|Hres].
          assert (InB : In id0 live_topB) by (apply in_or_app; left; exact Hres).
          destruct (TopBc id0 InB) as [Hpres Hsame].
          rewrite (ModelsB (Z.of_nat k) 0%Z id0 e0 Hin) in Hsame.
          apply PresF1; rewrite <- Hsame; reflexivity. }
      pose proof (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimX) Seed PX) as ModelsX.
      fold factsX in ModelsX.
      pose proof (lookup_fact_value _ _ _ _ _ _ _ _ _ ModelsX FactB) as VB.
      pose proof (lookup_fact_value _ _ _ _ _ _ _ _ _ ModelsX FactE) as VE.
      pose proof (affine_literal_value _ _ _ _ _ _ _ ModelsX FactOne) as VO.
      rewrite (lookup_scalar_some _ _ _ VB) in LoF; injection LoF as <-.
      rewrite (lookup_scalar_some _ _ _ VE) in HiF; injection HiF as <-.
      rewrite (lookup_scalar_some _ _ _ VO) in StF; injection StF as <-.
      assert (KS : (zS * Z.of_nat k + zS <= zN)%Z).
      { assert (Z.of_nat (S k) <= Z.of_nat G)%Z by lia.
        unfold zN; replace (zS * Z.of_nat k + zS)%Z with (zS * Z.of_nat (S k))%Z by lia.
        assert (Z.of_nat G = zR * zP)%Z by (unfold G; rewrite Nat2Z.inj_mul; lia). nia. }
      destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopF) as [_ [_ RunJ]].
      rewrite (loop_value_make_bits iw (zS * Z.of_nat k + 0 + 0)%Z ltac:(unfold zN in *; nia)),
        (loop_value_make_bits iw (zS * Z.of_nat k + 0 + zS)%Z ltac:(unfold zN in *; nia)),
        (loop_value_make_bits iw 1%Z ltac:(lia)) in RunJ.
      destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunJ) as [_ [J [FJ [FJ0 [FJlast LJ]]]]].
      pose proof (loop_run_count_from _ _ _ _ _ _ LJ ltac:(lia)) as Jval.
      assert (JS : J = Sn) by lia; subst J.
      assert (Inner : forall j, (j <= Sn)%nat ->
        mem_agree NotT (sB (k * Sn + j)%nat) (FJ j) /\ mem_agree (fun id => ~ Wset id) (sB (k * Sn + j)%nat) MB0).
      { induction j as [|j IHj]; intros Hj; [rewrite Nat.add_0_r, FJ0; split; assumption|].
        destruct (IHj ltac:(lia)) as [J1 J2].
        set (n := (k * Sn + j)%nat).
        assert (Hn : (n < G * Sn)%nat) by (unfold n; nia).
        destruct (loop_run_steps _ _ _ _ _ _ _ LB n Hn) as [_ StepB].
        replace (0 + Z.of_nat n * 1)%Z with (Z.of_nat n) in StepB by lia.
        destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepB) as [L1 [Bind1 Body1]].
        destruct (loop_run_steps _ _ _ _ _ _ _ LJ j ltac:(lia)) as [_ StepF].
        replace (zS * Z.of_nat k + 0 + 0 + Z.of_nat j * 1)%Z with (Z.of_nat n) in StepF by (unfold n; nia).
        destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepF) as [L2 [Bind2 Body2]].
        destruct (bind_fresh_shape _ _ _ _ Bind1) as [Free1 [Here1 Other1]].
        destruct (bind_fresh_shape _ _ _ _ Bind2) as [Free2 [Here2 Other2]].
        assert (Ext1 : existing_bindings_preserved EB L1) by (eapply bind_fresh_preserves_existing; exact Bind1).
        assert (Ext2 : existing_bindings_preserved EF2 L2) by (eapply bind_fresh_preserves_existing; exact Bind2).
        assert (Agree : gf_env scopeB rho L1 L2).
        { intros id Hs Bound; destruct (Nat.eq_dec id iB) as [->|Hne].
          - rewrite LinkInduction, Here1, Here2; reflexivity.
          - rewrite Other1 in Bound|-* by exact Hne.
            destruct Hs as [->|Hs]; [contradiction|].
            apply in_app_or in Hs as [Ht|Hb]; [|exfalso; apply Bound; exact (EBUnbound id Hb)].
            destruct (TopBc id Ht) as [Hpres Hsame].
            destruct (EB id) as [v|] eqn:Eeb; [|contradiction].
            apply Ext2, PresF2, PresF1; rewrite <- Hsame; reflexivity. }
        assert (Models : affine_environment_models iw (Z.of_nat k) (Z.of_nat j) factsG L1).
        { intros id e [He|Hin].
          - injection He as <- <-; rewrite Here1; unfold affine_value; cbn [affine_row affine_column affine_constant].
            do 3 f_equal; unfold n; nia.
          - apply Ext1; exact (ModelsB _ _ id e Hin). }
        assert (Tok : gf_tok iw cfg context Tv target (Z.of_nat k) EB EF2 (sB n)).
        { intros v b val Tv1 Eb Load.
          destruct (TvMap v Tv1) as [nn [p [bd [Np [Nb [Eb0 Tgt]]]]]].
          rewrite (PresEB _ _ Eb0) in Eb; injection Eb as <-.
          destruct (TBd nn bd Nb) as [Ly [_ [_ InT]]].
          destruct (CellsA k nn p bd ltac:(lia) Np Nb) as [val0 [mid1 [mid2 [L0 [St0 Cells0]]]]].
          assert (AgreeT : allocation_agree (sA G) (sB n) (view_allocation (snd bd))).
          { rewrite LastA; eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EquivB _)|].
            apply allocation_agree_sym; eapply mem_agree_allocation; [exact J2|exact (TnotW _ InT)]. }
          assert (Cells : index_cells_agree iw (snd bd) [make_bits iw Index (Z.of_nat k)] mid2 (sB n)).
          { eapply index_cells_agree_trans; [exact Cells0|].
            apply index_cells_agree_allocation; [|exact AgreeT].
            destruct (Cells0 _ (OffsetT k nn bd ltac:(lia) Nb)) as [_ [b [_ [Hb _]]]]; rewrite Hb; discriminate. }
          pose proof (runtime_store_load_roundtrip _ _ _ _ _ _ _ _ _ _ _ Ly St0 Cells Load) as ->.
          rewrite Tgt; apply PresF2.
          rewrite <- (RelA (snd p)) by (rewrite Forall_forall in ValuesA; apply ValuesA; eapply nth_error_In; exact Np).
          exact (lookup_binding_some _ _ _ L0). }
        assert (Gnn : (0 <= Z.of_nat k)%Z) by lia.
        assert (Colr : (0 <= Z.of_nat j < zS)%Z) by lia.
        assert (Wrap : (zS * Z.of_nat k + zS < scalar_half iw Index)%Z) by (unfold zN in *; nia).
        destruct (gf_region_effect iw cfg context Context scopeB rho Lv Sv Tv target zS (Z.of_nat k) (Z.of_nat j)
          EB EF2 Reads Wset InjectiveB LoadViews' StoreViews' SubViews' SRange Gnn Colr Wrap
          _ _ factsG RB FBR L1 L2 (sB n) (FJ j) [] (sB (S n)) [] (FJ (S j)) YieldExit []
          RelB Ext1 Ext2 Agree Models (mem_agree_weaken _ _ _ _ ReadsNotT J1) Tok Body1 Body2) as [_ Eff].
        replace (k * Sn + S j)%nat with (S n) by (unfold n; lia).
        split.
        - eapply mem_agree_after_effect; [|exact J1|exact Eff]; intros id _ F; exact F.
        - destruct Eff as [H1 [_ [F _]]]; split.
          + intros id; rewrite H1; exact (proj1 J2 id).
          + intros id z NW; rewrite (proj1 (F id z NW)); exact (proj2 J2 id z NW). }
      destruct (Inner Sn (le_n _)) as [J1 J2].
      replace (S k * Sn)%nat with (k * Sn + Sn)%nat by lia; rewrite <- FJlast; split; assumption. }
  destruct (Inv G (le_n _)) as [Final _].
  rewrite LastB, LastF in Final.
  intros id NotTid; exact (mem_agree_allocation _ _ _ _ Final NotTid).
Qed.
End GroupNest.
