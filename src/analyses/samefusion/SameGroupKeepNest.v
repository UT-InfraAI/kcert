(** * Same-group fusion in keep mode: producer nest and consumer nest over the same rows (#1639).
    The producer [A] is a row/column nest ([R] rows, [P = D*KA] columns) whose column body is readonly
    folds followed by stores of the intermediates [T_t[o] := x_t] at [o = row*P + column].
    The consumer [B] is a row/column nest over the same [R] rows ([Q = D*KB] columns) with any structured
    column body, which reads the intermediates from memory.
    The fused kernel [F] runs, for each row [r] and group [d < D], [A]'s renamed column iterations
    [d*KA <= c < d*KA + KA] (with the kept stores) and then [B]'s renamed column iterations
    [d*KB <= p < d*KB + KB]. Every load of [T] in [B]'s body has an index fact placing it below
    [r*P + d*KA + KA] (SameGroupSlice.v), the producer's progress at that point.
    Given the three serial runs, every allocation is byte-equal after [B] and after [F]
    ([bitwise/v1]: the kept intermediates hold the same bytes). *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame ScopedStructuredRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.memory Require Import RankOneAccess IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop SameIndexIteration SameIndexFold
  SameIndexNest SameIndexPrune SameGroupEffect SameGroupRegion SameGroupStores SameGroupNest SameGroupSlice
  SameGroupKeepRegion SameGroupUnroll.
Import ListNotations.

(** ** Row-level affine facts read as slice facts *)
Definition sk_of_affine_fact iw (Rm Dm : Z) (p : nat * affine_index) : option (nat * sk_fact) :=
  let f := {| sk_r := affine_row (snd p); sk_d := 0; sk_lo := affine_constant (snd p); sk_hi := affine_constant (snd p) |} in
  if (affine_column (snd p) =? 0)%Z && sk_wfb iw Rm Dm f then Some (fst p, f) else None.
Fixpoint sk_of_affine iw (Rm Dm : Z) (l : list (nat * affine_index)) : sk_facts :=
  match l with
  | [] => []
  | p :: rest => match sk_of_affine_fact iw Rm Dm p with
      | Some q => q :: sk_of_affine iw Rm Dm rest
      | None => sk_of_affine iw Rm Dm rest end end.

Lemma sk_of_affine_sound : forall iw (Rm Dm r d c : Z) l env,
  (0 <= r <= Rm)%Z -> (0 <= d <= Dm)%Z ->
  affine_environment_models iw r c l env -> sk_models iw Rm Dm r d (sk_of_affine iw Rm Dm l) env.
Proof.
  intros iw Rm Dm r d c l env Hr Hd; induction l as [|[id e] rest IH]; intros M; [apply sk_models_nil|].
  assert (MR : affine_environment_models iw r c rest env) by (intros x ex H; apply M; right; exact H).
  cbn [sk_of_affine]; unfold sk_of_affine_fact; cbn [fst snd].
  match goal with |- context [if ?b then _ else _] => destruct b eqn:C end; [|exact (IH MR)].
  apply andb_true_iff in C as [Col W]; apply Z.eqb_eq in Col.
  apply sk_models_cons; [exact (IH MR)|].
  pose proof (M id e (or_introl eq_refl)) as V.
  pose proof (sk_wfb_sound iw Rm Dm _ W) as Ws; cbn [sk_r sk_d sk_lo sk_hi] in Ws.
  split; [exact W|exists (affine_constant e); split; [cbn; lia|]].
  rewrite V; unfold affine_value; rewrite Col.
  rewrite (make_bits_half iw) by nia.
  unfold sk_value; cbn [sk_r sk_d]; do 3 f_equal; ring.
Qed.

(** ** The final bytes of a kept intermediate below the producer's progress *)
Section TCells.
Variables (iw : index_width) (cfg : byte_memory_config) (ctx : access_context).
Variables (ps : list (nat * nat)) (Tl : list (runtime_binding * memref_descriptor)) (sA : nat -> byte_memory) (GA : nat).
Variable (E1 : nat -> runtime_environment).
Hypothesis TDistinct : NoDup (t_allocs Tl).
Hypothesis Events : forall o, (o < GA)%nat ->
  stores_views (E1 o) ps Tl /\ stores_run iw cfg ctx (E1 o) ps (Z.of_nat o) (sA o) (sA (S o)).
Hypothesis TShape : forall n bd, nth_error Tl n = Some bd -> view_offset (snd bd) = 0%Z /\ view_strides (snd bd) = [1%Z].
Hypothesis GRange : (Z.of_nat GA <= scalar_half iw Index)%Z.

Lemma tcells_slot : forall k n bd, (k < GA)%nat -> nth_error Tl n = Some bd ->
  exists val mid1 mid2,
    mid1 (view_allocation (snd bd)) = sA k (view_allocation (snd bd)) /\
    eval_runtime_memref_store iw cfg ctx mid1 (fst bd) [make_bits iw Index (Z.of_nat k)] val = Returned mid2 /\
    sA (S k) (view_allocation (snd bd)) = mid2 (view_allocation (snd bd)) /\
    runtime_view_layout (fst bd) = Some (snd bd).
Proof.
  intros k n bd Hk Nb; destruct (Events k Hk) as [Views Run].
  destruct (Forall2_nth_right _ _ _ _ _ _ _ Views Nb) as [p [Np [_ Ly]]].
  destruct (stores_slot _ _ _ _ _ _ _ _ _ Views TDistinct Run n p bd Np Nb) as [val [mid1 [mid2 [_ [M1 [St M2]]]]]].
  exists val, mid1, mid2; auto.
Qed.

Lemma tcells_offset : forall k n bd, (k < GA)%nat -> nth_error Tl n = Some bd ->
  resolve_memref_access iw (snd bd) [make_bits iw Index (Z.of_nat k)] =
    Returned (Z.of_nat (storage_bytes (view_element (snd bd))) * Z.of_nat k)%Z.
Proof.
  intros k n bd Hk Nb; destruct (tcells_slot k n bd Hk Nb) as [val [mid1 [mid2 [_ [St [_ Ly]]]]]].
  destruct (TShape n bd Nb) as [Off Str].
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Ly St) as [o [_ [_ [_ [Ro _]]]]].
  rewrite Ro; f_equal.
  rewrite (make_bits_small iw (Z.of_nat k)) in Ro by (pose proof (index_modulus_twice iw); lia).
  exact (successful_direct_iteration_offset _ _ _ _ Off Str Ro).
Qed.

Lemma tcells_present : forall k n bd m, (k < m)%nat -> (m <= GA)%nat -> nth_error Tl n = Some bd ->
  sA m (view_allocation (snd bd)) <> None.
Proof.
  intros k n bd m Hk Hm Nb.
  induction m as [|m IH]; [lia|].
  destruct (Nat.eq_dec k m) as [->|Ne].
  - destruct (tcells_slot m n bd ltac:(lia) Nb) as [val [mid1 [mid2 [_ [St [M2 Ly]]]]]].
    rewrite M2; destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Ly St) as [o [a [ty [bits [_ [_ [_ [_ [_ Fin]]]]]]]]].
    rewrite Fin, replace_allocation_same; discriminate.
  - destruct (Events m ltac:(lia)) as [Views Run].
    pose proof (stores_hdr _ _ _ _ _ _ _ _ _ Views Run (view_allocation (snd bd))) as H.
    specialize (IH ltac:(lia) ltac:(lia)); unfold mem_hdr in H.
    destruct (sA (S m) (view_allocation (snd bd))); [discriminate|].
    destruct (sA m (view_allocation (snd bd))); [discriminate|contradiction].
Qed.

Theorem tcells_final : forall n bd (y : Z) ap, nth_error Tl n = Some bd -> (ap <= GA)%nat -> (0 <= y < Z.of_nat ap)%Z ->
  index_view_agree iw (snd bd) [make_bits iw Index y] (sA ap) (sA GA).
Proof.
  intros n bd y ap Nb Hap Hy.
  set (yk := Z.to_nat y).
  assert (Ey : y = Z.of_nat yk) by (unfold yk; lia).
  assert (Claim : forall m, (ap <= m <= GA)%nat -> index_view_agree iw (snd bd) [make_bits iw Index y] (sA ap) (sA m)).
  { induction m as [|m IH]; intros Hm.
    - assert (ap = 0%nat) by lia; lia.
    - destruct (Nat.eq_dec ap (S m)) as [<-|Ne].
      + apply index_view_agree_of_agree; [eapply tcells_present with (k := yk); [lia|exact Hap|exact Nb]|].
        apply allocation_agree_refl.
      + specialize (IH ltac:(lia)).
        destruct (tcells_slot m n bd ltac:(lia) Nb) as [val [mid1 [mid2 [M1 [St [M2 Ly]]]]]].
        assert (Pm : sA m (view_allocation (snd bd)) <> None) by (eapply tcells_present with (k := yk); [lia|lia|exact Nb]).
        eapply index_view_agree_trans; [exact IH|].
        eapply index_view_agree_trans; [apply index_view_agree_of_agree; [exact Pm|apply allocation_agree_eq; symmetry; exact M1]|].
        eapply index_view_agree_trans.
        * eapply runtime_store_disjoint_view; [exact Ly|exact St| |exact (tcells_offset m n bd ltac:(lia) Nb)|].
          { rewrite Ey; exact (tcells_offset yk n bd ltac:(lia) Nb). }
          pose proof (storage_bytes_positive (view_element (snd bd))) as Hpos. assert (yk < m)%nat by lia. right; nia.
        * apply index_view_agree_of_agree; [rewrite <- M2; eapply tcells_present with (k := yk); [lia|lia|exact Nb]|].
          apply allocation_agree_eq; symmetry; exact M2. }
  apply Claim; lia.
Qed.
End TCells.

Lemma group_flat : forall r D K d c, (d < D)%nat -> (c < K)%nat ->
  (((r * D + d) * K + c) / (D * K) = r /\ ((r * D + d) * K + c) mod (D * K) = d * K + c)%nat.
Proof.
  intros r D K d c Hd Hc.
  assert (E : ((r * D + d) * K + c = (d * K + c) + r * (D * K))%nat) by nia.
  assert (Lt : (d * K + c < D * K)%nat) by nia.
  rewrite E; split.
  - rewrite Nat.div_add by lia; rewrite Nat.div_small by exact Lt; reflexivity.
  - rewrite Nat.Div0.mod_add; apply Nat.mod_small; exact Lt.
Qed.

(** ** The kernel theorem *)
Section GroupKeep.
Variables (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variables (sigma rho : nat -> nat).
Variables (liveA liveB bscope : list nat)
  (prefixA prefixB PA PB XP setupA setupB SFA SFB bodyA FA X : list structured_instruction).
Variables (ps : list (nat * nat)) (RB FBR : structured_region).
Variables (loR hiR stR row loC hiC stC col oA : nat).
Variables (loRB hiRB stRB rowB loQ hiQ stQ colB : nat).
Variables (loD hiD stD dF lo1 hi1 one1 b2 e2 one2 : nat).
Variables (Lv Sv Tv : nat -> bool) (zR zRm zD zKA zKB : Z).

Let topA0 := liveA ++ fusion_result_ids prefixA.
Let topR := topA0 ++ row :: fusion_result_ids setupA.
Let topA := topR ++ [col].
Let suppA := topA ++ fusion_result_ids bodyA.
Let topB0 := fusion_result_ids prefixB ++ liveB.
Let topRB := fusion_result_ids setupB ++ (rowB :: topB0).
Let scopeB := colB :: topRB ++ bscope.
Let factsA0 := affine_prefix_facts [] prefixA.
Let factsB0 := affine_prefix_facts [] prefixB.
Let factsBR := affine_prefix_facts ((rowB, affine_row_index) :: factsB0) setupB.
Let colFact := {| sk_r := 0; sk_d := zKB; sk_lo := 0; sk_hi := zKB - 1 |}.
Let factsS := (colB, colFact) :: sk_of_affine iw zRm zD factsBR.
Let psF := map (fun p => (sigma (fst p), sigma (snd p))) ps.
Let regionA := list_region (bodyA ++ store_instrs ps oA).
Let regionFA := list_region (FA ++ store_instrs psF (sigma oA)).
Let GR := two_loop_region X lo1 hi1 one1 (sigma col) regionFA b2 e2 one2 (rho colB) FBR.
Let factsXP := affine_prefix_facts [] XP.
Let factsX := affine_prefix_facts [(dF, affine_row_index)] X.
Let zP := (zD * zKA)%Z.
Let zQ := (zD * zKB)%Z.

Hypothesis PrimPrefixA : forallb fusion_primitiveb prefixA = true.
Hypothesis PrimSetupA : forallb fusion_primitiveb setupA = true.
Hypothesis PrimXP : forallb fusion_primitiveb XP = true.
Hypothesis PrimX : forallb fusion_primitiveb X = true.
Hypothesis FoldA : forallb fold_instructionb bodyA = true.
Hypothesis LoadFreeA : fusion_load_views prefixA = [].
Hypothesis LoadFreeB : fusion_load_views prefixB = [].
Hypothesis LoadFreeSetupA : fusion_load_views setupA = [].
Hypothesis LoadFreeSetupB : fusion_load_views setupB = [].
Hypothesis RenamedPrefixA : renamed_primitives (fun id => In id topA0) sigma prefixA PA.
Hypothesis RenamedPrefixB : prim_list_renamedb liveB rho prefixB PB = true.
Hypothesis RenamedSetupA : renamed_primitives (fun id => In id topR) sigma setupA SFA.
Hypothesis RenamedSetupB : prim_list_renamedb (rowB :: topB0) rho setupB SFB = true.
Hypothesis RenamedA : renamed_folds suppA sigma bodyA FA.
Hypothesis InjectiveA : scoped_renaming_injective (fun id => In id (suppA ++ fold_inner bodyA)) sigma.
Hypothesis RelB : gk_regionb iw scopeB rho Lv Sv Tv zRm zD zP zKA factsS RB FBR = true.
Hypothesis InjectiveB : scoped_renaming_injective (fun id => In id scopeB) rho.
Hypothesis BscopeFresh : forall id, In id bscope -> ~ In id topRB /\ id <> colB.
Hypothesis ColBFresh : ~ In colB topRB.
Hypothesis ViewsA : Forall (fun p => In (fst p) suppA /\ In (snd p) suppA) ps.
Hypothesis IndexA : In oA suppA.
Hypothesis BoundsA : Forall (fun id => In id topA0) [loR; hiR; stR; loC; hiC; stC].
Hypothesis BoundsB : Forall (fun id => In id topB0) [loRB; hiRB; stRB; loQ; hiQ; stQ].
Hypothesis LinkRow : rho rowB = sigma row.
Hypothesis ColWf : sk_wfb iw zRm zD colFact = true.
Hypothesis FactLo1 : affine_lookup factsX lo1 = Some {| affine_row := zKA; affine_column := 0; affine_constant := 0 |}.
Hypothesis FactHi1 : affine_lookup factsX hi1 = Some {| affine_row := zKA; affine_column := 0; affine_constant := zKA |}.
Hypothesis FactOne1 : affine_lookup factsX one1 = Some (affine_literal 1).
Hypothesis FactLo2 : affine_lookup factsX b2 = Some {| affine_row := zKB; affine_column := 0; affine_constant := 0 |}.
Hypothesis FactHi2 : affine_lookup factsX e2 = Some {| affine_row := zKB; affine_column := 0; affine_constant := zKB |}.
Hypothesis FactOne2 : affine_lookup factsX one2 = Some (affine_literal 1).
Hypothesis FactLoD : affine_lookup factsXP loD = Some (affine_literal 0).
Hypothesis FactHiD : affine_lookup factsXP hiD = Some (affine_literal zD).
Hypothesis FactStD : affine_lookup factsXP stD = Some (affine_literal 1).

Theorem group_keep_region : forall EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
    (Tl : list (runtime_binding * memref_descriptor)),
  (0 <= zR)%Z -> (zR <= zRm)%Z -> (0 < zKA)%Z -> (0 < zKB)%Z -> (0 < zD)%Z ->
  (zR * zP < scalar_half iw Index)%Z -> (zR * zQ < scalar_half iw Index)%Z ->
  (zP < scalar_half iw Index)%Z -> (zQ < scalar_half iw Index)%Z ->
  affine_lookup factsA0 loR = Some (affine_literal 0) ->
  affine_lookup factsA0 stR = Some (affine_literal 1) ->
  affine_lookup factsA0 loC = Some (affine_literal 0) ->
  affine_lookup factsA0 stC = Some (affine_literal 1) ->
  affine_lookup factsA0 hiC = Some (affine_literal zP) ->
  fixed_bound EA0 factsA0 hiR zR ->
  affine_lookup factsB0 loRB = Some (affine_literal 0) ->
  affine_lookup factsB0 stRB = Some (affine_literal 1) ->
  affine_lookup factsB0 loQ = Some (affine_literal 0) ->
  affine_lookup factsB0 stQ = Some (affine_literal 1) ->
  affine_lookup factsB0 hiQ = Some (affine_literal zQ) ->
  fixed_bound EB0 factsB0 hiRB zR ->
  affine_lookup (affine_prefix_facts ((col, affine_column_index) ::
    affine_prefix_facts ((row, affine_row_index) :: factsA0) setupA) bodyA) oA
    = Some {| affine_row := zP; affine_column := 1; affine_constant := 0 |} ->
  (forall id, In id liveA -> EA0 id <> None /\ EA0 id = EF0 (sigma id)) ->
  (forall id, In id liveB -> EB0 id <> None /\ EB0 id = EF0 (rho id)) ->
  Forall2 (fun p bd => EA0 (fst p) = Some (fst bd) /\ runtime_view_layout (fst bd) = Some (snd bd) /\
    view_offset (snd bd) = 0%Z /\ view_strides (snd bd) = [1%Z]) ps Tl ->
  NoDup (t_allocs Tl) ->
  (forall v, Tv v = true -> exists n bd, nth_error Tl n = Some bd /\ EB0 v = Some (fst bd)) ->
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
  eval_region_in_context fuelB iw cfg context ReturnExit []
    (nest_region prefixB loRB hiRB stRB rowB setupB loQ hiQ stQ colB RB) EB0 MB0 = Returned (valuesB, finalB) ->
  eval_region_in_context fuelF iw cfg context ReturnExit []
    (nest_region (PA ++ PB ++ XP) (sigma loR) (sigma hiR) (sigma stR) (sigma row) (SFA ++ SFB)
      loD hiD stD dF GR) EF0 M0 = Returned (valuesF, finalF) ->
  forall id, allocation_agree finalB finalF id.
Proof.
  intros EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF Tl
    RPos RmBound KAPos KBPos DPos RPRange RQRange PHalf QHalf LitLoR LitStR LitLoC LitStC LitP FixR
    LitLoRB LitStRB LitLoQ LitStQ LitQ FixRB OutFact ParamsA ParamsB TViews TDistinct TvMap LoadViewsB StoreViewsB AViews
    Unbound EquivB RunA RunB RunF.
  pose proof (index_modulus_twice iw) as Twice.
  assert (PPos : (0 < zP)%Z) by (unfold zP; nia).
  assert (QPos : (0 < zQ)%Z) by (unfold zQ; nia).
  assert (DHalf : (zD < scalar_half iw Index)%Z) by (unfold zP in PHalf; nia).
  destruct (prim_list_renamedb_primitive _ _ _ _ RenamedPrefixB) as [PrimPrefixB PrimPB].
  destruct (prim_list_renamedb_primitive _ _ _ _ RenamedSetupB) as [PrimSetupB PrimSFB].
  pose proof (renamed_primitives_primitive _ _ _ _ RenamedPrefixA) as PrimPA; rewrite PrimPrefixA in PrimPA; symmetry in PrimPA.
  pose proof (renamed_primitives_primitive _ _ _ _ RenamedSetupA) as PrimSFA; rewrite PrimSetupA in PrimSFA; symmetry in PrimSFA.
  assert (PrimF : forallb fusion_primitiveb (PA ++ PB ++ XP) = true) by (rewrite !forallb_app, PrimPA, PrimPB, PrimXP; reflexivity).
  assert (PrimSF : forallb fusion_primitiveb (SFA ++ SFB) = true) by (rewrite forallb_app, PrimSFA, PrimSFB; reflexivity).
  (* Unroll the producer and the consumer. *)
  destruct (nest_unroll iw cfg context Context prefixA loR hiR stR row setupA loC hiC stC col regionA fuelA EA0 M0 valuesA finalA
    zR zP PrimPrefixA PrimSetupA ltac:(nia) ltac:(lia) LitLoR LitStR LitLoC LitStC LitP FixR RunA)
    as [EA [fPA [rPA [PrefA [ERA [sA [sA0 [sAG [RowsA ColsA]]]]]]]]].
  destruct (nest_unroll iw cfg context Context prefixB loRB hiRB stRB rowB setupB loQ hiQ stQ colB RB fuelB EB0 MB0 valuesB finalB
    zR zQ PrimPrefixB PrimSetupB ltac:(nia) ltac:(lia) LitLoRB LitStRB LitLoQ LitStQ LitQ FixRB RunB)
    as [EB [fPB [rPB [PrefB [ERB [sB [sB0 [sBG [RowsB ColsB]]]]]]]]].
  assert (ModelsA0 : forall r c, affine_environment_models iw r c factsA0 EA).
  { intros r c; exact (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimPrefixA)
      (fun id e (H : In (id, e) []) => match H with end) PrefA). }
  assert (ModelsB0 : forall r c, affine_environment_models iw r c factsB0 EB).
  { intros r c; exact (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimPrefixB)
      (fun id e (H : In (id, e) []) => match H with end) PrefB). }
  assert (ValLoR : EA loR = Some (ScalarBinding (make_bits iw Index 0%Z))) by (eapply affine_literal_value; [exact (ModelsA0 0%Z 0%Z)|exact LitLoR]).
  assert (ValStR : EA stR = Some (ScalarBinding (make_bits iw Index 1%Z))) by (eapply affine_literal_value; [exact (ModelsA0 0%Z 0%Z)|exact LitStR]).
  assert (ValHiR : EA hiR = Some (ScalarBinding (make_bits iw Index zR))).
  { destruct FixR as [Lit|Arg]; [eapply affine_literal_value; [exact (ModelsA0 0%Z 0%Z)|exact Lit]|].
    rewrite (make_bits_small iw zR) by nia; exact (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Arg). }
  (* The fused prefix: renamed producer and consumer prefixes, then the group-loop constants. *)
  assert (InA0 : forall id, In id [loR; hiR; stR; loC; hiC; stC] -> In id topA0) by (rewrite Forall_forall in BoundsA; exact BoundsA).
  assert (Sub0 : forall id, In id topA0 -> In id (suppA ++ fold_inner bodyA)).
  { intros id H; apply in_or_app; left; unfold suppA, topA, topR; rewrite <- !app_assoc; apply in_or_app; left; exact H. }
  assert (SubR : forall id, In id topR -> In id (suppA ++ fold_inner bodyA)).
  { intros id H; apply in_or_app; left; unfold suppA, topA; rewrite <- !app_assoc; apply in_or_app; left; exact H. }
  assert (SubA : forall id, In id topA -> In id (suppA ++ fold_inner bodyA)).
  { intros id H; apply in_or_app; left; unfold suppA; apply in_or_app; left; exact H. }
  assert (FPre : forall E fP rP, eval_instruction_prefix fP iw cfg context (PA ++ PB ++ XP) EF0 M0 = Returned (rP, (E, M0)) ->
    (forall id, In id topA0 -> EA id <> None /\ EA id = E (sigma id)) /\
    (forall id, In id topB0 -> EB id <> None /\ EB id = E (rho id)) /\
    E loD = Some (ScalarBinding (make_bits iw Index 0%Z)) /\ E hiD = Some (ScalarBinding (make_bits iw Index zD)) /\
    E stD = Some (ScalarBinding (make_bits iw Index 1%Z))).
  { intros E fP rP PrefF.
    destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF) as [r1 [EFa [mFa [PPA PRest]]]].
    destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest) as [r2 [EFb [mFb [PPB PXP]]]].
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPA PPA) as ->.
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPB PPB) as ->.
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
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PXP) as PresFx.
    assert (StartB0 : scoped_renamed_environment (fun id => In id liveB) rho EB0 EFa).
    { intros id Hin; destruct (ParamsB id Hin) as [Hpres Hsame].
      destruct (EB0 id) as [v|] eqn:Eeb; [|contradiction].
      rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PPA _ _ (eq_sym Hsame)); reflexivity. }
    destruct (prim_list_transport _ _ _ _ _ _ _ _ _ _ _ MB0 M0 _ _ _ _ _ _ Context RenamedPrefixB
      StartB0 ltac:(intros v Hv; rewrite LoadFreeB in Hv; contradiction) PrefB PPB) as [_ [_ RelB0]].
    split; [|split].
    - intros id Hin; assert (Hpres : EA id <> None).
      { apply in_app_or in Hin as [Hpar|Hres].
        - destruct (EA0 id) as [v|] eqn:Eea; [|exfalso; exact (proj1 (ParamsA id Hpar) Eea)].
          rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Eea); discriminate.
        - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Hres). }
      split; [exact Hpres|]; rewrite (RelA0 id Hin).
      destruct (EFa (sigma id)) as [v|] eqn:Efa; [|rewrite <- (RelA0 id Hin) in Efa; contradiction].
      rewrite (PresFx _ _ (PresFb _ _ Efa)); reflexivity.
    - intros id Hin; assert (Hpres : EB id <> None).
      { apply in_app_or in Hin as [Hres|Hpar].
        - exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Hres).
        - destruct (EB0 id) as [v|] eqn:Eeb; [|exfalso; exact (proj1 (ParamsB id Hpar) Eeb)].
          rewrite (prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ Eeb); discriminate. }
      split; [exact Hpres|]; rewrite (RelB0 id Hin).
      destruct (EFb (rho id)) as [v|] eqn:Efb; [|rewrite <- (RelB0 id Hin) in Efb; contradiction].
      rewrite (PresFx _ _ Efb); reflexivity.
    - assert (MX : affine_environment_models iw 0%Z 0%Z factsXP E).
      { exact (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimXP)
          (fun id e (H : In (id, e) []) => match H with end) PXP). }
      split; [eapply affine_literal_value; [exact MX|exact FactLoD]|].
      split; [eapply affine_literal_value; [exact MX|exact FactHiD]|].
      eapply affine_literal_value; [exact MX|exact FactStD]. }
  assert (FVals : nest_values iw cfg context (PA ++ PB ++ XP) EF0 M0 (sigma loR) (sigma hiR) (sigma stR) loD hiD stD zR zD).
  { intros E fP rP PrefF; destruct (FPre E fP rP PrefF) as [TA [_ [VD [VH VS]]]].
    rewrite <- (proj2 (TA loR (InA0 loR ltac:(cbn; auto 10)))), <- (proj2 (TA hiR (InA0 hiR ltac:(cbn; auto 10)))),
      <- (proj2 (TA stR (InA0 stR ltac:(cbn; auto 10)))).
    repeat split; assumption. }
  destruct (nest_unroll_values iw cfg context Context (PA ++ PB ++ XP) (sigma loR) (sigma hiR) (sigma stR) (sigma row)
    (SFA ++ SFB) loD hiD stD dF GR fuelF EF0 M0 valuesF finalF zR zD PrimF PrimSF ltac:(nia) ltac:(lia) FVals RunF)
    as [EF [fPF [rPF [PrefF [ERF [sF [sF0 [sFG [RowsF ColsF]]]]]]]]].
  destruct (FPre EF fPF rPF PrefF) as [TopA0 [TopB0 _]].
  set (R := Z.to_nat zR) in *; set (D := Z.to_nat zD) in *; set (KA := Z.to_nat zKA); set (KB := Z.to_nat zKB).
  assert (PEq : Z.to_nat zP = (D * KA)%nat) by (unfold zP, D, KA; rewrite Z2Nat.inj_mul by lia; reflexivity).
  assert (QEq : Z.to_nat zQ = (D * KB)%nat) by (unfold zQ, D, KB; rewrite Z2Nat.inj_mul by lia; reflexivity).
  rewrite PEq in sAG, ColsA; rewrite QEq in sBG, ColsB.
  set (P := (D * KA)%nat) in *; set (Q := (D * KB)%nat) in *.
  assert (Rz : Z.of_nat R = zR) by (unfold R; lia).
  assert (RmR : forall r, (r < R)%nat -> (0 <= Z.of_nat r <= zRm)%Z)
    by (intros r0 H0; clear - H0 Rz RmBound; lia).
  assert (Dz : Z.of_nat D = zD) by (unfold D; lia).
  assert (KAz : Z.of_nat KA = zKA) by (unfold KA; lia).
  assert (KBz : Z.of_nat KB = zKB) by (unfold KB; lia).
  assert (Pz : Z.of_nat P = zP) by (unfold P, zP; rewrite Nat2Z.inj_mul; lia).
  assert (Qz : Z.of_nat Q = zQ) by (unfold Q, zQ; rewrite Nat2Z.inj_mul; lia).
  (* Rows: the fused row environment relates to both source row environments. *)
  assert (RowRel : forall r, (r < R)%nat ->
    (forall id, In id topR -> ERA r id <> None /\ ERA r id = ERF r (sigma id)) /\
    (forall id, In id topRB -> ERB r id = ERF r (rho id)) /\
    (forall c, affine_environment_models iw (Z.of_nat r) c (affine_prefix_facts ((row, affine_row_index) :: factsA0) setupA) (ERA r)) /\
    (forall c, affine_environment_models iw (Z.of_nat r) c factsBR (ERB r)) /\
    existing_bindings_preserved EA (ERA r) /\ existing_bindings_preserved EB (ERB r) /\
    existing_bindings_preserved EF (ERF r)).
  { intros r Hr.
    destruct (RowsA r Hr) as [Ea0 [fa [ra [ma [BA SA]]]]].
    destruct (RowsB r Hr) as [Eb0 [fb [rb [mb [BB SB]]]]].
    destruct (RowsF r Hr) as [Ef0 [ff [rf [mf [BF SF]]]]].
    destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ SF) as [rf1 [Ef1 [mf1 [SF1 SF2]]]].
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimSFA SF1) as ->.
    destruct (bind_fresh_shape _ _ _ _ BA) as [FreeA [HereA OtherA]].
    destruct (bind_fresh_shape _ _ _ _ BB) as [FreeB [HereB OtherB]].
    destruct (bind_fresh_shape _ _ _ _ BF) as [FreeF [HereF OtherF]].
    pose proof (bind_fresh_preserves_existing _ _ _ _ BA) as PA0.
    pose proof (bind_fresh_preserves_existing _ _ _ _ BB) as PB0.
    pose proof (bind_fresh_preserves_existing _ _ _ _ BF) as PF0.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ SA) as PA1.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ SB) as PB1.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ SF1) as PF1.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ SF2) as PF2.
    assert (StartR : scoped_renamed_environment (fun id => In id topR) sigma Ea0 Ef0).
    { intros id Hin; destruct (in_dec Nat.eq_dec id (fusion_result_ids setupA)) as [Hres|Hnot].
      - rewrite (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimSetupA SA Hres).
        symmetry; eapply (primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimSFA SF1).
        rewrite (renamed_primitives_results _ _ _ _ RenamedSetupA); apply in_map; exact Hres.
      - destruct (Nat.eq_dec id row) as [->|Hne]; [rewrite HereA, HereF; reflexivity|].
        assert (In0 : In id topA0).
        { apply in_app_or in Hin as [H0|[->|Hr']]; [exact H0|contradiction|contradiction]. }
        destruct (TopA0 id In0) as [_ Hsame].
        rewrite OtherA by exact Hne; rewrite OtherF; [exact Hsame|].
        intro E; apply Hne; apply InjectiveA; [apply SubR; exact Hin|apply SubR; apply in_or_app; right; left; reflexivity|exact E]. }
    destruct (primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ ma mf _ _ _ _ _ _ Context PrimSetupA RenamedSetupA
      (scoped_renaming_injective_subset _ _ _ SubR InjectiveA) StartR
      ltac:(intros v Hv; rewrite LoadFreeSetupA in Hv; contradiction) SA SF1) as [_ [_ RelR]].
    assert (StartB : scoped_renamed_environment (fun id => In id (rowB :: topB0)) rho Eb0 Ef1).
    { intros id [<-|Hin].
      - rewrite HereB, LinkRow; symmetry; apply PF1; exact HereF.
      - destruct (TopB0 id Hin) as [Hpres Hsame].
        assert (Hne : id <> rowB) by (intro E; subst id; contradiction).
        rewrite OtherB by exact Hne.
        destruct (EB id) as [v|] eqn:Eeb; [|contradiction].
        symmetry; apply PF1; apply PF0; rewrite <- Hsame; reflexivity. }
    destruct (prim_list_transport _ _ _ _ _ _ _ _ _ _ _ mb mf _ _ _ _ _ _ Context RenamedSetupB
      StartB ltac:(intros v Hv; rewrite LoadFreeSetupB in Hv; contradiction) SB SF2) as [_ [_ RelRB]].
    split; [|split; [|split; [|split; [|split; [|split]]]]].
    - intros id Hin; split.
      + apply in_app_or in Hin as [H0|[->|Hres]].
        * destruct (EA id) as [v|] eqn:Eea; [|exfalso; exact (proj1 (TopA0 id H0) Eea)].
          rewrite (PA1 _ _ (PA0 _ _ Eea)); discriminate.
        * rewrite (PA1 _ _ HereA); discriminate.
        * exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimSetupA SA Hres).
      + rewrite (RelR id Hin).
        destruct (Ef1 (sigma id)) as [v|] eqn:E1; [rewrite (PF2 _ _ E1); reflexivity|].
        exfalso; rewrite <- (RelR id Hin) in E1.
        apply in_app_or in Hin as [H0|[->|Hres]].
        * destruct (EA id) as [w|] eqn:Eea; [|exact (proj1 (TopA0 id H0) Eea)].
          rewrite (PA1 _ _ (PA0 _ _ Eea)) in E1; discriminate.
        * rewrite (PA1 _ _ HereA) in E1; discriminate.
        * exact (primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimSetupA SA Hres E1).
    - intros id Hin; exact (RelRB id Hin).
    - intros c; eapply (fold_prefix_affine _ _ _ Context); [exact (primitives_fold _ PrimSetupA)| |exact SA].
      intros id e [He|H0].
      + injection He as <- <-; unfold affine_value, affine_row_index; cbn [affine_row affine_column affine_constant].
        replace (1 * Z.of_nat r + 0 * c + 0)%Z with (Z.of_nat r) by ring; exact HereA.
      + apply PA0; exact (ModelsA0 (Z.of_nat r) c id e H0).
    - intros c; eapply (fold_prefix_affine _ _ _ Context); [exact (primitives_fold _ PrimSetupB)| |exact SB].
      intros id e [He|H0].
      + injection He as <- <-; unfold affine_value, affine_row_index; cbn [affine_row affine_column affine_constant].
        replace (1 * Z.of_nat r + 0 * c + 0)%Z with (Z.of_nat r) by ring; exact HereB.
      + apply PB0; exact (ModelsB0 (Z.of_nat r) c id e H0).
    - intros id v H; exact (PA1 _ _ (PA0 _ _ H)).
    - intros id v H; exact (PB1 _ _ (PB0 _ _ H)).
    - intros id v H; exact (PF2 _ _ (PF1 _ _ (PF0 _ _ H))). }
  pose proof (index_modulus_twice iw) as Twice2.
  assert (ZPdef : zP = (zD * zKA)%Z) by reflexivity.
  assert (ZQdef : zQ = (zD * zKB)%Z) by reflexivity.
  assert (PresEA : existing_bindings_preserved EA0 EA) by (eapply prefix_preserves; exact PrefA).
  assert (PresEB : existing_bindings_preserved EB0 EB) by (eapply prefix_preserves; exact PrefB).
  assert (EBUnbound : forall id, In id bscope -> EB id = None).
  { intros id Hb; destruct (BscopeFresh id Hb) as [NotTop _].
    rewrite (primitive_prefix_unbound _ _ _ _ _ _ _ _ _ _ id PrimPrefixB PrefB); [apply Unbound; exact Hb|].
    intro H; apply NotTop; unfold topRB, topB0; apply in_or_app; right; right; apply in_or_app; left; exact H. }
  assert (BUnbound : forall r, (r < R)%nat -> forall id, In id bscope -> ERB r id = None).
  { intros r Hr id Hb; destruct (BscopeFresh id Hb) as [NotTop _].
    destruct (RowsB r Hr) as [Eb0 [fb [rb [mb [BB SB]]]]].
    destruct (bind_fresh_shape _ _ _ _ BB) as [FreeB [HereB OtherB]].
    rewrite (primitive_prefix_unbound _ _ _ _ _ _ _ _ _ _ id PrimSetupB SB).
    - rewrite OtherB; [exact (EBUnbound id Hb)|intro E; apply NotTop; subst id; unfold topRB; apply in_or_app; right; left; reflexivity].
    - intro H; apply NotTop; unfold topRB; apply in_or_app; left; exact H. }
  (* The intermediates *)
  assert (TBd : forall n bd, nth_error Tl n = Some bd -> runtime_view_layout (fst bd) = Some (snd bd) /\
    view_offset (snd bd) = 0%Z /\ view_strides (snd bd) = [1%Z] /\ In (view_allocation (snd bd)) (t_allocs Tl)).
  { intros n bd Nb; destruct (Forall2_nth_right _ _ _ _ _ _ _ TViews Nb) as [p [_ [_ [Ly [Off Str]]]]].
    split; [exact Ly|split; [exact Off|split; [exact Str|]]].
    unfold t_allocs; apply in_map_iff; exists bd; split; [reflexivity|eapply nth_error_In; exact Nb]. }
  assert (TPs : forall p, In p ps -> exists bd, In bd Tl /\ EA0 (fst p) = Some (fst bd) /\ runtime_view_layout (fst bd) = Some (snd bd)).
  { clear -TViews; induction TViews as [|x y l1 l2 Hxy F IHF]; intros p Hp; [contradiction|].
    destruct Hp as [<-|Hp]; [exists y; split; [left; reflexivity|split; apply Hxy]|].
    destruct (IHF p Hp) as [bd [Hin H]]; exists bd; split; [right; exact Hin|exact H]. }
  set (NotT := fun id => ~ In id (t_allocs Tl)).
  set (InT := fun id => In id (t_allocs Tl)).
  set (Wset := fun id => exists v b dd, Sv v = true /\ EB0 v = Some b /\ runtime_view_layout b = Some dd /\ view_allocation dd = id).
  assert (TnotW : forall id, In id (t_allocs Tl) -> ~ Wset id).
  { intros id IT [v [b [dd [Sv1 [Eb [Ly <-]]]]]].
    destruct (StoreViewsB v Sv1) as [b' [d' [Eb' [Ly' NT']]]].
    rewrite Eb in Eb'; injection Eb' as <-; rewrite Ly in Ly'; injection Ly' as <-; contradiction. }
  assert (Refl : forall Rs m, mem_agree Rs m m) by (intros; apply mem_agree_intro; [reflexivity|intros; apply allocation_agree_refl]).
  (* Producer events *)
  assert (EventA : forall k, (k < R * P)%nat -> exists EAc EA1,
    bind_fresh (ERA (k / P)%nat) col (ScalarBinding (make_bits iw Index (Z.of_nat (k mod P)))) = Returned EAc /\
    (exists fA remA, eval_instruction_prefix fA iw cfg context bodyA EAc (sA k) = Returned (remA, (EA1, sA k))) /\
    EA1 oA = Some (ScalarBinding (make_bits iw Index (Z.of_nat k))) /\
    stores_run iw cfg (execution_access_context context) EA1 ps (Z.of_nat k) (sA k) (sA (S k))).
  { intros k Hk.
    destruct (flat_index R P k Hk) as [Ppos [Ksplit [Hmod Hdiv]]].
    destruct (ColsA k Hk) as [EAc [fc [BindCA RunCA]]].
    destruct (RowRel _ Hdiv) as [_ [_ [ModR _]]].
    destruct (bind_fresh_shape _ _ _ _ BindCA) as [FreeCA [HereCA OtherCA]].
    destruct (list_region_returned _ _ _ _ _ _ _ _ _ Context RunCA) as [remA [EA2 PrefCA]].
    destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefCA) as [rA1 [EA1 [mA1 [PBody PStores]]]].
    pose proof (fold_prefix_memory _ _ _ Context _ _ _ _ _ _ _ FoldA PBody) as ->.
    assert (ModC : affine_environment_models iw (Z.of_nat (k / P)) (Z.of_nat (k mod P))
      ((col, affine_column_index) :: affine_prefix_facts ((row, affine_row_index) :: factsA0) setupA) EAc).
    { intros id e [He|Htr].
      - injection He as <- <-; unfold affine_value, affine_column_index; cbn [affine_row affine_column affine_constant].
        replace (0 * Z.of_nat (k / P) + 1 * Z.of_nat (k mod P) + 0)%Z with (Z.of_nat (k mod P)) by ring; exact HereCA.
      - assert (Hne : id <> col).
        { intro E; subst id; pose proof (ModR (Z.of_nat (k mod P)) _ _ Htr); congruence. }
        rewrite OtherCA by exact Hne; exact (ModR (Z.of_nat (k mod P)) id e Htr). }
    pose proof (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ FoldA ModC PBody _ _ (affine_lookup_member _ _ _ OutFact)) as Ho.
    unfold affine_value in Ho; cbn [affine_row affine_column affine_constant] in Ho.
    assert (KZ : Z.of_nat k = (Z.of_nat (k / P) * Z.of_nat P + Z.of_nat (k mod P))%Z).
    { rewrite Ksplit at 1; rewrite Nat2Z.inj_add, Nat2Z.inj_mul; reflexivity. }
    rewrite Pz in KZ.
    replace (zP * Z.of_nat (k / P) + 1 * Z.of_nat (k mod P) + 0)%Z with (Z.of_nat k) in Ho by lia.
    destruct (store_instrs_run _ _ _ _ _ _ _ _ _ _ _ _ Context Ho PStores) as [_ Stores].
    exists EAc, EA1; split; [exact BindCA|split; [exists fc, rA1; exact PBody|split; [exact Ho|exact Stores]]]. }
  set (dE := fun _ : nat => @None runtime_binding).
  destruct (finite_choice _ (dE, dE)
    (fun k '(EAc, EA1) =>
      bind_fresh (ERA (k / P)%nat) col (ScalarBinding (make_bits iw Index (Z.of_nat (k mod P)))) = Returned EAc /\
      (exists fA remA, eval_instruction_prefix fA iw cfg context bodyA EAc (sA k) = Returned (remA, (EA1, sA k))) /\
      EA1 oA = Some (ScalarBinding (make_bits iw Index (Z.of_nat k))) /\
      stores_run iw cfg (execution_access_context context) EA1 ps (Z.of_nat k) (sA k) (sA (S k))) (R * P)%nat)
    as [evA Hevt].
  { intros k Hk; destruct (EventA k Hk) as [EAc [EA1 Hd]]; exists (EAc, EA1); exact Hd. }
  clear EventA.
  assert (EvA : forall k, (k < R * P)%nat ->
    bind_fresh (ERA (k / P)%nat) col (ScalarBinding (make_bits iw Index (Z.of_nat (k mod P)))) = Returned (fst (evA k)) /\
    (exists fA remA, eval_instruction_prefix fA iw cfg context bodyA (fst (evA k)) (sA k) = Returned (remA, (snd (evA k), sA k))) /\
    snd (evA k) oA = Some (ScalarBinding (make_bits iw Index (Z.of_nat k))) /\
    stores_run iw cfg (execution_access_context context) (snd (evA k)) ps (Z.of_nat k) (sA k) (sA (S k))).
  { intros k Hk; pose proof (Hevt k Hk) as Ek; destruct (evA k) as [EAc EA1]; exact Ek. }
  assert (SV : forall env, existing_bindings_preserved EA0 env -> stores_views env ps Tl).
  { intros env Pres; unfold stores_views; eapply Forall2_impl; [|exact TViews].
    intros p bd [Eb [Ly _]]; split; [apply Pres; exact Eb|exact Ly]. }
  assert (PresE1 : forall k, (k < R * P)%nat -> existing_bindings_preserved EA0 (snd (evA k))).
  { intros k Hk; destruct (EvA k Hk) as [BindCA [[fA [remA PBody]] _]].
    destruct (flat_index R P k Hk) as [_ [_ [_ Hdiv]]].
    destruct (RowRel _ Hdiv) as [_ [_ [_ [_ [PresRA _]]]]].
    intros id v Hb; apply (prefix_preserves _ _ _ _ _ _ _ _ _ _ PBody), (bind_fresh_preserves_existing _ _ _ _ BindCA), PresRA, PresEA; exact Hb. }
  assert (FrameA : forall k, (k < R * P)%nat -> forall id, ~ In id (t_allocs Tl) -> sA (S k) id = sA k id).
  { intros k Hk id NT; destruct (EvA k Hk) as [_ [_ [_ Stores]]].
    exact (stores_frame _ _ _ _ _ _ _ _ _ (SV _ (PresE1 k Hk)) Stores id NT). }
  assert (HdrStep : forall k, (k < R * P)%nat -> forall id, mem_hdr (sA (S k)) id = mem_hdr (sA k) id).
  { intros k Hk id; destruct (EvA k Hk) as [_ [_ [_ Stores]]].
    exact (stores_hdr _ _ _ _ _ _ _ _ _ (SV _ (PresE1 k Hk)) Stores id). }
  assert (OutsideA : forall k, (k <= R * P)%nat -> forall id, ~ In id (t_allocs Tl) -> allocation_agree (sA k) M0 id).
  { induction k as [|k IH]; intros Hk id NT; [rewrite sA0; apply allocation_agree_refl|].
    eapply allocation_agree_trans; [apply allocation_agree_eq; apply FrameA; [lia|exact NT]|apply IH; [lia|exact NT]]. }
  assert (HdrA : forall k, (k <= R * P)%nat -> forall id, mem_hdr (sA k) id = mem_hdr M0 id).
  { induction k as [|k IH]; intros Hk id; [rewrite sA0; reflexivity|rewrite HdrStep by lia; apply IH; lia]. }
  assert (EventsT : forall o, (o < R * P)%nat ->
    stores_views (snd (evA o)) ps Tl /\ stores_run iw cfg (execution_access_context context) (snd (evA o)) ps (Z.of_nat o) (sA o) (sA (S o))).
  { intros o Ho; split; [apply SV, PresE1; exact Ho|exact (proj2 (proj2 (proj2 (EvA o Ho))))]. }
  assert (TShape : forall n bd, nth_error Tl n = Some bd -> view_offset (snd bd) = 0%Z /\ view_strides (snd bd) = [1%Z]).
  { intros n bd Nb; destruct (TBd n bd Nb) as [_ [Off [Str _]]]; auto. }
  assert (GRange : (Z.of_nat (R * P) <= scalar_half iw Index)%Z) by (rewrite Nat2Z.inj_mul, Rz, Pz; lia).
  assert (TFinal : forall n bd y ap, nth_error Tl n = Some bd -> (ap <= R * P)%nat -> (0 <= y < Z.of_nat ap)%Z ->
    index_view_agree iw (snd bd) [make_bits iw Index y] (sA ap) (sA (R * P)%nat)).
  { intros n bd y ap Nb Hap Hy.
    exact (tcells_final iw cfg (execution_access_context context) ps Tl sA (R * P) (fun k => snd (evA k))
      TDistinct EventsT TShape GRange n bd y ap Nb Hap Hy). }
  assert (TPres : forall n bd m, nth_error Tl n = Some bd -> (0 < m <= R * P)%nat -> sA m (view_allocation (snd bd)) <> None).
  { intros n bd m Nb Hm.
    exact (tcells_present iw cfg (execution_access_context context) ps Tl sA (R * P) (fun k => snd (evA k))
      TDistinct EventsT 0%nat n bd m ltac:(lia) ltac:(lia) Nb). }
  assert (Base : mem_agree NotT MB0 M0).
  { eapply mem_agree_trans; [apply mem_agree_of_equiv; exact EquivB|].
    rewrite <- sAG; apply mem_agree_intro; [intros id; apply HdrA; lia|intros id NTid; apply OutsideA; [lia|exact NTid]]. }
  (* Consumer view predicates *)
  assert (LoadViews' : forall v, Lv v = true -> exists b dv, EB0 v = Some b /\ runtime_view_layout b = Some dv /\ NotT (view_allocation dv)).
  { intros v Lv1; destruct (LoadViewsB v Lv1) as [b [dv [Eb [Ly NT]]]]; exists b, dv; auto. }
  assert (StoreViews' : forall v, Sv v = true -> exists b dv, EB0 v = Some b /\ runtime_view_layout b = Some dv /\ Wset (view_allocation dv)).
  { intros v Sv1; destruct (StoreViewsB v Sv1) as [b [dv [Eb [Ly _]]]]; exists b, dv; split; [exact Eb|split; [exact Ly|exists v, b, dv; auto]]. }
  assert (TViews' : forall v, Tv v = true -> exists n bd, nth_error Tl n = Some bd /\ EB0 v = Some (fst bd) /\
    runtime_view_layout (fst bd) = Some (snd bd)).
  { intros v Tv1; destruct (TvMap v Tv1) as [n [bd [Nb Eb]]]; exists n, bd; split; [exact Nb|split; [exact Eb|exact (proj1 (TBd n bd Nb))]]. }
  assert (TnotW' : forall n bd, nth_error Tl n = Some bd -> ~ Wset (view_allocation (snd bd))).
  { intros n bd Nb; exact (TnotW _ (proj2 (proj2 (proj2 (TBd n bd Nb))))). }
  (* The group invariant over the fused flat (row, group) index. *)
  assert (Inv : forall o, (o <= R * D)%nat ->
    mem_agree NotT (sB (o * KB)%nat) (sF o) /\ mem_agree InT (sA (o * KA)%nat) (sF o) /\
    mem_agree (fun id => ~ Wset id) (sB (o * KB)%nat) MB0).
  { induction o as [|o IH]; intros Ho.
    { cbn [Nat.mul]; rewrite sA0, sB0, sF0; split; [exact Base|split; apply Refl]. }
    destruct (IH ltac:(lia)) as [I1 [I2 I3]].
    destruct (flat_index R D o ltac:(lia)) as [Dpos [Osplit [Hd Hr]]].
    set (r := (o / D)%nat) in *; set (d := (o mod D)%nat) in *.
    destruct (ColsF o ltac:(lia)) as [Ed [fd [BindD RunD]]].
    destruct (RowRel r Hr) as [RelRA [RelRB [ModRA [ModRB [PresRA [PresRB PresRF]]]]]].
    destruct (bind_fresh_shape _ _ _ _ BindD) as [FreeD [HereD OtherD]].
    pose proof (bind_fresh_preserves_existing _ _ _ _ BindD) as PresD.
    unfold GR in RunD.
    destruct (two_loop_region_returned _ _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RunD)
      as [restX [Lx [midX [l1 [h1 [s1 [midF [rest2 [l2 [h2 [s2 [PX [L1v [H1v [S1v [Loop1 [L2v [H2v [S2v Loop2]]]]]]]]]]]]]]]]]]].
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimX PX) as ->.
    pose proof (prefix_preserves _ _ _ _ _ _ _ _ _ _ PX) as PresX.
    assert (Seed : affine_environment_models iw (Z.of_nat d) 0%Z [(dF, affine_row_index)] Ed).
    { intros id e [He|[]]; injection He as <- <-; rewrite affine_value_row; exact HereD. }
    pose proof (fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimX) Seed PX) as ModelsX.
    fold factsX in ModelsX.
    pose proof (lookup_fact_value _ _ _ _ _ _ _ _ _ ModelsX FactLo1) as V1.
    pose proof (lookup_fact_value _ _ _ _ _ _ _ _ _ ModelsX FactHi1) as V2.
    pose proof (lookup_fact_value _ _ _ _ _ _ _ _ _ ModelsX FactLo2) as V3.
    pose proof (lookup_fact_value _ _ _ _ _ _ _ _ _ ModelsX FactHi2) as V4.
    pose proof (affine_literal_value _ _ _ _ _ _ _ ModelsX FactOne1) as V5.
    pose proof (affine_literal_value _ _ _ _ _ _ _ ModelsX FactOne2) as V6.
    rewrite (lookup_scalar_some _ _ _ V1) in L1v; injection L1v as <-.
    rewrite (lookup_scalar_some _ _ _ V2) in H1v; injection H1v as <-.
    rewrite (lookup_scalar_some _ _ _ V5) in S1v; injection S1v as <-.
    rewrite (lookup_scalar_some _ _ _ V3) in L2v; injection L2v as <-.
    rewrite (lookup_scalar_some _ _ _ V4) in H2v; injection H2v as <-.
    rewrite (lookup_scalar_some _ _ _ V6) in S2v; injection S2v as <-.
    assert (Ok : o = (r * D + d)%nat) by exact Osplit.
    assert (dD : (Z.of_nat d < zD)%Z) by lia.
    assert (HKA : (zKA * Z.of_nat d + zKA <= zP)%Z) by nia.
    assert (HKB : (zKB * Z.of_nat d + zKB <= zQ)%Z) by nia.
    destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ Loop1) as [_ [_ Run1]].
    rewrite (loop_value_make_bits iw (zKA * Z.of_nat d + 0 + 0)%Z ltac:(nia)),
      (loop_value_make_bits iw (zKA * Z.of_nat d + 0 + zKA)%Z ltac:(nia)),
      (loop_value_make_bits iw 1%Z ltac:(lia)) in Run1.
    destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ Run1) as [_ [J1 [FJ [FJ0 [FJlast LJ]]]]].
    pose proof (loop_run_count_from _ _ _ _ _ _ LJ ltac:(lia)) as J1val.
    assert (J1E : J1 = KA) by lia; subst J1.
    destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ Loop2) as [_ [_ Run2]].
    rewrite (loop_value_make_bits iw (zKB * Z.of_nat d + 0 + 0)%Z ltac:(nia)),
      (loop_value_make_bits iw (zKB * Z.of_nat d + 0 + zKB)%Z ltac:(nia)),
      (loop_value_make_bits iw 1%Z ltac:(lia)) in Run2.
    destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ Run2) as [_ [J2 [GJ [GJ0 [GJlast LG]]]]].
    pose proof (loop_run_count_from _ _ _ _ _ _ LG ltac:(lia)) as J2val.
    assert (J2E : J2 = KB) by lia; subst J2.
    (* The producer group: A's columns [d*KA, d*KA + KA) of row r. *)
    assert (Inner1 : forall c, (c <= KA)%nat ->
      mem_agree NotT (sB (o * KB)%nat) (FJ c) /\ mem_agree InT (sA (o * KA + c)%nat) (FJ c)).
    { induction c as [|c IHc]; intros Hc; [rewrite Nat.add_0_r, FJ0; split; assumption|].
      destruct (IHc ltac:(lia)) as [C1 C2].
      set (k := (o * KA + c)%nat).
      assert (Hk : (k < R * P)%nat) by (unfold k, P; clear - Ho Hc; nia).
      destruct (group_flat r D KA d c Hd ltac:(lia)) as [Kdiv Kmod].
      assert (KdivP : (k / P)%nat = r) by (unfold k, P; rewrite Ok; exact Kdiv).
      assert (KmodP : (k mod P)%nat = (d * KA + c)%nat) by (unfold k, P; rewrite Ok; exact Kmod).
      destruct (EvA k Hk) as [BindCA [[fA [remA PBody]] [Ho' Stores]]].
      set (EAc := fst (evA k)) in *; set (EA1 := snd (evA k)) in *.
      rewrite KdivP, KmodP in BindCA.
      destruct (bind_fresh_shape _ _ _ _ BindCA) as [FreeCA [HereCA OtherCA]].
      destruct (loop_run_steps _ _ _ _ _ _ _ LJ c ltac:(lia)) as [_ StepF].
      destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepF) as [L2 [Bind2 Body2]].
      match type of Bind2 with bind_fresh _ _ (ScalarBinding (make_bits _ _ ?v)) = _ =>
        replace v with (Z.of_nat (d * KA + c)) in Bind2 by (rewrite <- KAz; nia) end.
      destruct (bind_fresh_shape _ _ _ _ Bind2) as [Free2 [Here2 Other2]].
      unfold regionFA in Body2.
      destruct (list_region_returned _ _ _ _ _ _ _ _ _ Context Body2) as [remF [EF2 PrefCF]].
      destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefCF) as [rF1 [EF1 [mF1 [PFA PStF]]]].
      pose proof (renamed_folds_kind _ _ _ _ RenamedA) as FoldFA.
      assert (PresCA : existing_bindings_preserved (ERA r) EAc) by (eapply bind_fresh_preserves_existing; exact BindCA).
      assert (PresL2 : forall id v, ERF r id = Some v -> L2 id = Some v).
      { intros id v H; apply (bind_fresh_preserves_existing _ _ _ _ Bind2), PresX, PresD; exact H. }
      assert (StartA : scoped_renamed_environment (fun id => In id suppA) sigma EAc L2).
      { intros id Hin; destruct (in_dec Nat.eq_dec id (fusion_result_ids bodyA)) as [Hres|Hnot].
        - rewrite (fold_prefix_results_fresh _ _ _ Context _ _ _ _ _ _ _ _ FoldA PBody Hres).
          symmetry; eapply (fold_prefix_results_fresh _ _ _ Context _ _ _ _ _ _ _ _ FoldFA PFA).
          rewrite (renamed_folds_results _ _ _ _ RenamedA); apply in_map; exact Hres.
        - destruct (Nat.eq_dec id col) as [->|Hne]; [rewrite HereCA, Here2; reflexivity|].
          unfold suppA in Hin; apply in_app_or in Hin as [Ht|Hr']; [|contradiction].
          unfold topA in Ht; apply in_app_or in Ht as [Htr|[E|[]]]; [|congruence].
          rewrite OtherCA by exact Hne.
          destruct (RelRA id Htr) as [Hpr Hsame].
          destruct (ERA r id) as [v|] eqn:Era; [|contradiction].
          symmetry; apply PresL2; rewrite <- Hsame; reflexivity. }
      assert (LoadAgree : views_agree (fold_load_views bodyA) EAc (sA k) (FJ c)).
      { intros view Hv; destruct (AViews view Hv) as [b [dd [Eb [Ly [NotTd NotWd]]]]].
        exists b, dd; split; [apply PresCA, PresRA, PresEA; exact Eb|split; [exact Ly|]].
        assert (NW : ~ Wset (view_allocation dd)).
        { intros [v [b' [d' [Sv1 [Eb' [Ly' Ea]]]]]]; exact (NotWd v b' d' Sv1 Eb' Ly' Ea). }
        apply (allocation_agree_trans _ M0); [apply OutsideA; [lia|exact NotTd]|].
        apply (allocation_agree_trans _ finalA); [apply allocation_agree_sym; rewrite <- sAG; apply OutsideA; [lia|exact NotTd]|].
        apply (allocation_agree_trans _ MB0); [apply allocation_agree_sym; exact (EquivB _)|].
        apply (allocation_agree_trans _ (sB (o * KB)%nat)); [apply allocation_agree_sym; eapply mem_agree_allocation; [exact I3|exact NW]|].
        eapply mem_agree_allocation; [exact C1|exact NotTd]. }
      destruct (fold_prefix_transport _ _ _ Context bodyA FA suppA sigma _ _ EAc L2 (sA k) (FJ c) _ _ _ _ _ _
        FoldA RenamedA InjectiveA StartA LoadAgree PBody PFA) as [_ [-> RelA]].
      assert (HoF : EF1 (sigma oA) = Some (ScalarBinding (make_bits iw Index (Z.of_nat k)))) by (rewrite <- (RelA oA IndexA); exact Ho').
      destruct (store_instrs_run _ _ _ _ _ _ _ _ _ _ _ _ Context HoF PStF) as [_ StoresF].
      assert (PsRel : Forall2 (fun p q => EA1 (fst p) = EF1 (fst q) /\ lookup_binding EA1 (snd p) = lookup_binding EF1 (snd q)) ps psF).
      { unfold psF; pose proof (proj1 (Forall_forall _ _) ViewsA) as VA; clear -VA RelA.
        induction ps as [|p l IHl]; [constructor|cbn [map]; constructor].
        - destruct (VA p (or_introl eq_refl)) as [Hf Hs]; cbn [fst snd].
          split; [exact (RelA _ Hf)|unfold lookup_binding; rewrite (RelA _ Hs); reflexivity].
        - apply IHl; intros q Hq; apply VA; right; exact Hq. }
      assert (TsetP : forall p, In p ps -> exists b dd, EA1 (fst p) = Some b /\ runtime_view_layout b = Some dd /\ InT (view_allocation dd)).
      { intros p Hp; destruct (TPs p Hp) as [bd [Hin [Eb Ly]]].
        exists (fst bd), (snd bd); split; [apply (PresE1 k Hk); exact Eb|split; [exact Ly|]].
        unfold InT, t_allocs; apply in_map_iff; exists bd; split; [reflexivity|exact Hin]. }
      pose proof (stores_run_effect _ _ _ _ _ _ _ _ _ _ _ _ _ PsRel TsetP Stores StoresF) as Eff.
      replace (o * KA + S c)%nat with (S k) by (unfold k; lia).
      split.
      - split; [intros id; rewrite (proj1 (proj2 Eff) id); exact (proj1 C1 id)|].
        intros id z NT; rewrite (proj2 ((proj1 (proj2 (proj2 Eff))) id z NT)); exact (proj2 C1 id z NT).
      - eapply mem_agree_after_effect; [|exact C2|exact Eff]; intros id _ F; exact F. }
    destruct (Inner1 KA (le_n _)) as [M1 M2]; rewrite FJlast in M1, M2.
    (* The consumer group: B's columns [d*KB, d*KB + KB) of row r. *)
    assert (Inner2 : forall j, (j <= KB)%nat ->
      mem_agree NotT (sB (o * KB + j)%nat) (GJ j) /\ mem_agree InT (sA (S o * KA)%nat) (GJ j) /\
      mem_agree (fun id => ~ Wset id) (sB (o * KB + j)%nat) MB0).
    { induction j as [|j IHj]; intros Hj.
      { rewrite Nat.add_0_r, GJ0; split; [exact M1|split; [|exact I3]].
        replace (S o * KA)%nat with (o * KA + KA)%nat by lia; exact M2. }
      destruct (IHj ltac:(lia)) as [J1' [J2' J3']].
      set (i := (o * KB + j)%nat).
      assert (Hi : (i < R * Q)%nat) by (unfold i, Q; clear - Ho Hj; nia).
      destruct (group_flat r D KB d j Hd ltac:(lia)) as [Idiv Imod].
      assert (IdivQ : (i / Q)%nat = r) by (unfold i, Q; rewrite Ok; exact Idiv).
      assert (ImodQ : (i mod Q)%nat = (d * KB + j)%nat) by (unfold i, Q; rewrite Ok; exact Imod).
      destruct (ColsB i Hi) as [L1 [fb [Bind1 Body1]]].
      rewrite IdivQ, ImodQ in Bind1.
      destruct (loop_run_steps _ _ _ _ _ _ _ LG j ltac:(lia)) as [_ StepG].
      destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ StepG) as [L2 [Bind2 Body2]].
      match type of Bind2 with bind_fresh _ _ (ScalarBinding (make_bits _ _ ?v)) = _ =>
        replace v with (Z.of_nat (d * KB + j)) in Bind2 by (rewrite <- KBz; nia) end.
      destruct (bind_fresh_shape _ _ _ _ Bind1) as [Free1 [Here1 Other1]].
      destruct (bind_fresh_shape _ _ _ _ Bind2) as [Free2 [Here2 Other2]].
      assert (Ext1 : existing_bindings_preserved EB0 L1).
      { intros id v H; apply (bind_fresh_preserves_existing _ _ _ _ Bind1), PresRB, PresEB; exact H. }
      assert (Ext2 : existing_bindings_preserved Lx L2) by (eapply bind_fresh_preserves_existing; exact Bind2).
      assert (Agree : gf_env (fun x => In x scopeB) rho L1 L2).
      { intros id Hs Bound; destruct (Nat.eq_dec id colB) as [->|Hne].
        - rewrite Here1, Here2; reflexivity.
        - rewrite Other1 in Bound|-* by exact Hne.
          destruct Hs as [->|Hs]; [contradiction|].
          apply in_app_or in Hs as [Ht|Hb]; [|exfalso; apply Bound; exact (BUnbound r Hr id Hb)].
          rewrite (RelRB id Ht) in Bound|-*.
          destruct (ERF r (rho id)) as [v|] eqn:Ef; [|contradiction].
          apply Ext2, PresX, PresD; exact Ef. }
      assert (Models : sk_models iw zRm zD (Z.of_nat r) (Z.of_nat d) factsS L1).
      { unfold factsS; apply sk_models_cons.
        - intros id f Lk; apply (sk_of_affine_sound iw zRm zD (Z.of_nat r) (Z.of_nat d) 0%Z factsBR (ERB r)) in Lk;
            [|apply RmR; assumption|lia|exact (ModRB 0%Z)].
          destruct Lk as [W [t [T E]]]; split; [exact W|exists t; split; [exact T|]].
          destruct (ERB r id) as [v|] eqn:Ev; [|discriminate].
          rewrite (bind_fresh_preserves_existing _ _ _ _ Bind1 _ _ Ev); exact E.
        - rewrite Here1; split; [exact ColWf|exists (Z.of_nat j); split; [cbn; lia|]].
          rewrite (make_bits_half iw) by (clear - Hj KBz HKB QHalf; nia).
          unfold sk_value; cbn [sk_r sk_d colFact]; do 3 f_equal; nia. }
      assert (Kmem : mem_agree NotT (sB i) (GJ j) /\ (forall n bd y, nth_error Tl n = Some bd ->
        (0 <= y < zP * Z.of_nat r + zKA * Z.of_nat d + zKA)%Z ->
        index_view_agree iw (snd bd) [make_bits iw Index y] (sB i) (GJ j))).
      { split; [exact J1'|]; intros n bd y Nb Hy.
        destruct (TBd n bd Nb) as [Ly [_ [_ InTd]]].
        assert (Hap : (Z.of_nat (S o * KA) = zP * Z.of_nat r + zKA * Z.of_nat d + zKA)%Z).
        { rewrite Ok, <- Pz, <- KAz; unfold P; rewrite !Nat2Z.inj_mul, !Nat2Z.inj_succ, Nat2Z.inj_add, Nat2Z.inj_mul; nia. }
        assert (KApos : (0 < KA)%nat) by lia.
        assert (SoKA : (0 < S o * KA <= R * P)%nat) by (unfold P; clear -Ho KApos; nia).
        apply (index_view_agree_trans _ _ _ _ (sA (R * P)%nat)).
        { apply index_view_agree_sym, index_view_agree_of_agree; [apply (TPres n); [exact Nb|lia]|].
          rewrite sAG; apply (allocation_agree_trans _ MB0); [apply allocation_agree_sym; exact (EquivB _)|].
          apply allocation_agree_sym; eapply mem_agree_allocation; [exact J3'|exact (TnotW _ InTd)]. }
        apply (index_view_agree_trans _ _ _ _ (sA (S o * KA)%nat)).
        { apply index_view_agree_sym; apply (TFinal n); [exact Nb|lia|lia]. }
        apply index_view_agree_of_agree; [apply (TPres n); [exact Nb|lia]|].
        eapply mem_agree_allocation; [exact J2'|exact InTd]. }
      destruct (gk_region_effect iw cfg context Context scopeB rho Lv Sv Tv zRm zD zP zKA EB0 Lx NotT Wset Tl
        (Z.of_nat r) (Z.of_nat d) InjectiveB LoadViews' StoreViews' TViews' TnotW' (RmR r ltac:(assumption)) ltac:(lia)
        _ _ factsS RB FBR L1 L2 (sB i) (GJ j) [] (sB (S i)) [] (GJ (S j)) YieldExit []
        RelB Ext1 Ext2 Agree Models Kmem Body1 Body2) as [_ Eff].
      replace (o * KB + S j)%nat with (S i) by (unfold i; lia).
      split; [|split].
      - eapply mem_agree_after_effect; [|exact J1'|exact Eff]; intros id _ F; exact F.
      - split; [intros id; rewrite (proj1 (proj2 Eff) id); exact (proj1 J2' id)|].
        intros id z IT; rewrite (proj2 (proj1 (proj2 (proj2 Eff)) id z (TnotW _ IT))); exact (proj2 J2' id z IT).
      - destruct Eff as [H1 [_ [F _]]]; split.
        + intros id; rewrite H1; exact (proj1 J3' id).
        + intros id z NW; rewrite (proj1 (F id z NW)); exact (proj2 J3' id z NW). }
    destruct (Inner2 KB (le_n _)) as [N1 [N2 N3]]; rewrite GJlast in N1, N2.
    replace (S o * KB)%nat with (o * KB + KB)%nat by lia.
    split; [exact N1|split; [exact N2|exact N3]]. }
  destruct (Inv (R * D)%nat (le_n _)) as [F1 [F2 F3]].
  replace (R * D * KB)%nat with (R * Q)%nat in F1 by (unfold Q; lia).
  replace (R * D * KB)%nat with (R * Q)%nat in F3 by (unfold Q; lia).
  replace (R * D * KA)%nat with (R * P)%nat in F2 by (unfold P; lia).
  rewrite sBG, sFG in F1; rewrite sFG in F2; rewrite sBG in F3.
  intros id; destruct (in_dec Nat.eq_dec id (t_allocs Tl)) as [IT|NT].
  - apply (allocation_agree_trans _ MB0); [eapply mem_agree_allocation; [exact F3|exact (TnotW _ IT)]|].
    apply (allocation_agree_trans _ finalA); [exact (EquivB _)|].
    rewrite <- sAG; eapply mem_agree_allocation; [exact F2|exact IT].
  - eapply mem_agree_allocation; [exact F1|exact NT].
Qed.
End GroupKeep.
