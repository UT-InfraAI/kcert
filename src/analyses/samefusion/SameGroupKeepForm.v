(** * The decidable same-group fusion check in keep mode ([fuse.same_group], mode keep, #1639).
    The producer [A] is a row/column nest ([R] rows, [P = D*KA] columns) whose column body is readonly
    folds followed by stores of the intermediates [T_t[o] := x_t] at [o = row*P + column]
    ([describe_group_producer], SameGroupForm.v). The consumer [B] is a row/column nest over the same
    [R] rows ([Q = D*KB] columns) with any structured column body ([describe_group_consumer]).
    The fused kernel [F] is [A]'s row loop with both setups, then a loop over the groups [d < D] whose
    body computes the two ranges [[KA*d, KA*d+KA)] and [[KB*d, KB*d+KB)] and runs [A]'s renamed column
    body (stores kept) over the first and [B]'s renamed column body over the second
    ([describe_group_keep_fused]).
    [same_group_keep_check] decodes the three kernels, infers the renamings and the intermediates'
    parameter positions, builds the slice facts of [B]'s row setup ([sk_of_affine]) and checks every
    hypothesis of [group_keep_region] ([gk_regionb] for the consumer bodies).
    [same_group_keep_kernel_fusion]: every allocation is byte-equal after [A; B] and after [F]
    ([bitwise/v1]; the kept intermediates hold the same bytes). *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence KernelArguments LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationControl IterationFootprints ScopedStructuredRenaming
  StructuredEquality RegionComparison StoreViewFrame.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexIteration SameIndexForm
  SameIndexFold SameIndexNest SameIndexNestForm SameIndexPrune SameGroupRegion SameGroupStores SameGroupNest SameGroupCheck
  SameGroupForm SameGroupSlice SameGroupKeepRegion SameGroupUnroll SameGroupKeepNest.
Import ListNotations.
Open Scope nat_scope.

(** ** Shapes. *)
Record group_consumer := {
  gc_prefix:list structured_instruction; gc_lower:nat; gc_upper:nat; gc_step:nat; gc_row:nat;
  gc_setup:list structured_instruction; gc_clower:nat; gc_cupper:nat; gc_cstep:nat; gc_column:nat;
  gc_body:structured_region;
}.

Definition describe_group_consumer region : option group_consumer :=
  match describe_serial_elementwise region with
  | Some d => match split_row_region (elementwise_body d) with
    | Some (setup, (clower, cupper, cstep, column, body)) =>
        Some {| gc_prefix := elementwise_prefix d; gc_lower := elementwise_lower d; gc_upper := elementwise_upper d;
                gc_step := elementwise_step d; gc_row := elementwise_induction d; gc_setup := setup;
                gc_clower := clower; gc_cupper := cupper; gc_cstep := cstep; gc_column := column; gc_body := body |}
    | None => None end
  | None => None end.

Theorem describe_group_consumer_sound : forall region B, describe_group_consumer region = Some B ->
  region = nest_region (gc_prefix B) (gc_lower B) (gc_upper B) (gc_step B) (gc_row B) (gc_setup B)
    (gc_clower B) (gc_cupper B) (gc_cstep B) (gc_column B) (gc_body B).
Proof.
  intros region B D; unfold describe_group_consumer in D.
  destruct (describe_serial_elementwise region) as [d|] eqn:E; [|discriminate].
  destruct (split_row_region (elementwise_body d)) as [[setup [[[[cl cu] cs] col] cb]]|] eqn:Row; [|discriminate].
  injection D as <-.
  rewrite (describe_serial_elementwise_sound _ _ E); unfold described_elementwise_region, iteration_prefix_region,
    iteration_loop_region, nest_region, flat_region.
  rewrite (split_row_region_sound _ _ _ _ _ _ _ Row); reflexivity.
Qed.

Definition loop_shape := (nat * nat * nat * nat * structured_region)%type.

(** Split a group body into its primitive block and the two trailing loops. *)
Fixpoint split_two_loop region : option (list structured_instruction * loop_shape * loop_shape) :=
  match region with
  | RegionEnd _ _ => None
  | RegionDo instruction following =>
      match instruction, following with
      | ForInstruction lo1 hi1 st1 i1 [] [] [] [] body1,
        RegionDo (ForInstruction lo2 hi2 st2 i2 [] [] [] [] body2) (RegionEnd YieldExit []) =>
          Some ([], (lo1, hi1, st1, i1, body1), (lo2, hi2, st2, i2, body2))
      | _, _ => match split_two_loop following with
          | Some (X, l1, l2) => Some (instruction :: X, l1, l2)
          | None => None end
      end
  end.

Theorem split_two_loop_sound : forall region X lo1 hi1 st1 i1 body1 lo2 hi2 st2 i2 body2,
  split_two_loop region = Some (X, (lo1, hi1, st1, i1, body1), (lo2, hi2, st2, i2, body2)) ->
  region = two_loop_region X lo1 hi1 st1 i1 body1 lo2 hi2 st2 i2 body2.
Proof.
  induction region as [kind ids|instruction following IH];
    intros X lo1 hi1 st1 i1 body1 lo2 hi2 st2 i2 body2 Split; [discriminate|].
  cbn [split_two_loop] in Split.
  assert (Rest : match split_two_loop following with
      | Some (X', l1, l2) => Some (instruction :: X', l1, l2) | None => None end =
      Some (X, (lo1, hi1, st1, i1, body1), (lo2, hi2, st2, i2, body2)) ->
      RegionDo instruction following = two_loop_region X lo1 hi1 st1 i1 body1 lo2 hi2 st2 i2 body2).
  { case_eq (split_two_loop following); [intros [[X' [[[[a1 b1] c1] e1] f1]] [[[[a2 b2] c2] e2] f2]] F|intros F];
      intros E; [|discriminate].
    injection E as <- <- <- <- <- <- <- <- <- <- <-; rewrite (IH _ _ _ _ _ _ _ _ _ _ _ F); reflexivity. }
  destruct instruction; try exact (Rest Split).
  destruct arguments, initial, results, types; try exact (Rest Split).
  destruct following as [k ids|next rest]; try exact (Rest Split).
  destruct next; try exact (Rest Split).
  destruct arguments, initial, results, types; try exact (Rest Split).
  destruct rest as [[] [|id ids]|n r]; try exact (Rest Split).
  injection Split as <- <- <- <- <- <- <- <- <- <- <-; reflexivity.
Qed.

Record group_keep_fused := {
  gkf_prefix:list structured_instruction; gkf_lower:nat; gkf_upper:nat; gkf_step:nat; gkf_row:nat;
  gkf_setup:list structured_instruction; gkf_dlower:nat; gkf_dupper:nat; gkf_dstep:nat; gkf_d:nat;
  gkf_X:list structured_instruction;
  gkf_lo1:nat; gkf_hi1:nat; gkf_one1:nat; gkf_i1:nat; gkf_body1:structured_region;
  gkf_lo2:nat; gkf_hi2:nat; gkf_one2:nat; gkf_i2:nat; gkf_body2:structured_region;
}.

Definition describe_group_keep_fused region : option group_keep_fused :=
  match describe_serial_elementwise region with
  | Some d => match split_row_region (elementwise_body d) with
    | Some (setup, (dlower, dupper, dstep, dind, gbody)) => match split_two_loop gbody with
      | Some (X, (lo1, hi1, one1, i1, body1), (lo2, hi2, one2, i2, body2)) =>
          Some {| gkf_prefix := elementwise_prefix d; gkf_lower := elementwise_lower d; gkf_upper := elementwise_upper d;
                  gkf_step := elementwise_step d; gkf_row := elementwise_induction d; gkf_setup := setup;
                  gkf_dlower := dlower; gkf_dupper := dupper; gkf_dstep := dstep; gkf_d := dind; gkf_X := X;
                  gkf_lo1 := lo1; gkf_hi1 := hi1; gkf_one1 := one1; gkf_i1 := i1; gkf_body1 := body1;
                  gkf_lo2 := lo2; gkf_hi2 := hi2; gkf_one2 := one2; gkf_i2 := i2; gkf_body2 := body2 |}
      | None => None end
    | None => None end
  | None => None end.

Theorem describe_group_keep_fused_sound : forall region F, describe_group_keep_fused region = Some F ->
  region = nest_region (gkf_prefix F) (gkf_lower F) (gkf_upper F) (gkf_step F) (gkf_row F) (gkf_setup F)
    (gkf_dlower F) (gkf_dupper F) (gkf_dstep F) (gkf_d F)
    (two_loop_region (gkf_X F) (gkf_lo1 F) (gkf_hi1 F) (gkf_one1 F) (gkf_i1 F) (gkf_body1 F)
       (gkf_lo2 F) (gkf_hi2 F) (gkf_one2 F) (gkf_i2 F) (gkf_body2 F)).
Proof.
  intros region F D; unfold describe_group_keep_fused in D.
  destruct (describe_serial_elementwise region) as [d|] eqn:E; [|discriminate].
  destruct (split_row_region (elementwise_body d)) as [[setup [[[[dl du] ds] di] gb]]|] eqn:Row; [|discriminate].
  destruct (split_two_loop gb) as [[[X [[[[l1 h1] o1] i1] b1]] [[[[l2 h2] o2] i2] b2]]|] eqn:Two; [|discriminate].
  injection D as <-.
  rewrite (describe_serial_elementwise_sound _ _ E); unfold described_elementwise_region, iteration_prefix_region,
    iteration_loop_region, nest_region, flat_region.
  rewrite (split_row_region_sound _ _ _ _ _ _ _ Row), (split_two_loop_sound _ _ _ _ _ _ _ _ _ _ _ _ Two).
  reflexivity.
Qed.

(** ** The plan. *)
Record same_group_keep_plan := {
  gkp_A : group_producer; gkp_B : group_consumer; gkp_F : group_keep_fused;
  gkp_PA : list structured_instruction; gkp_PB : list structured_instruction; gkp_XP : list structured_instruction;
  gkp_SFA : list structured_instruction; gkp_SFB : list structured_instruction; gkp_FA : list structured_instruction;
  gkp_liveA : list nat; gkp_liveB : list nat;
  gkp_tpos : list nat; gkp_tlinks : list (nat*nat);
  gkp_sigma : list (nat*nat); gkp_rho : list (nat*nat); gkp_bscope : list nat;
}.

Definition same_group_keep_extract (paramsA:list (nat*runtime_type)) bodyA (paramsB:list (nat*runtime_type)) bodyB
    (paramsF:list (nat*runtime_type)) bodyF (linked linkAF linkBF:nat->nat->bool) : option same_group_keep_plan :=
  match describe_group_producer bodyA, describe_group_consumer bodyB, describe_group_keep_fused bodyF with
  | Some A, Some B, Some F =>
      let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
      match positions_of idsA (map fst (gp_stores A)) with
      | Some tpos =>
          let tlinks := group_tlinks idsB tpos linked in
          let PA := firstn (length (gp_prefix A)) (gkf_prefix F) in
          let rest := skipn (length (gp_prefix A)) (gkf_prefix F) in
          let PB := firstn (length (gc_prefix B)) rest in
          let XP := skipn (length (gc_prefix B)) rest in
          let SFA := firstn (length (gp_setup A)) (gkf_setup F) in
          let SFB := skipn (length (gp_setup A)) (gkf_setup F) in
          let FA := match region_list (gkf_body1 F) with
                    | Some l => firstn (length (gp_body A)) l | None => [] end in
          let '(liveA, mapA) := infer_param_map idsA idsF linkAF in
          let '(liveB, mapB) := infer_param_map idsB idsF linkBF in
          let sigmaT :=
            mapA ++
            combine (list_ids (gp_prefix A)) (list_ids PA) ++
            combine [gp_lower A; gp_upper A; gp_step A; gp_row A; gp_column A]
                    [gkf_lower F; gkf_upper F; gkf_step F; gkf_row F; gkf_i1 F] ++
            combine (list_ids (gp_setup A)) (list_ids SFA) ++
            combine (fold_list_ids (gp_body A)) (fold_list_ids FA) in
          let pairs := gf_pairs (fun _ => false) (fun v => v) (gc_body B) (gkf_body2 F) in
          let rhoT :=
            mapB ++
            combine (list_ids (gc_prefix B)) (list_ids PB) ++
            (gc_row B, gkf_row F) ::
            combine (list_ids (gc_setup B)) (list_ids SFB) ++
            (gc_column B, gkf_i2 F) :: pairs in
          Some {| gkp_A := A; gkp_B := B; gkp_F := F; gkp_PA := PA; gkp_PB := PB; gkp_XP := XP;
                  gkp_SFA := SFA; gkp_SFB := SFB; gkp_FA := FA;
                  gkp_liveA := liveA; gkp_liveB := liveB; gkp_tpos := tpos; gkp_tlinks := tlinks;
                  gkp_sigma := sigmaT; gkp_rho := rhoT; gkp_bscope := map fst pairs |}
      | None => None
      end
  | _, _, _ => None
  end.

Lemma same_group_keep_extract_shape : forall paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF plan,
  same_group_keep_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF = Some plan ->
  describe_group_producer bodyA = Some (gkp_A plan) /\
  describe_group_consumer bodyB = Some (gkp_B plan) /\
  describe_group_keep_fused bodyF = Some (gkp_F plan) /\
  gkf_prefix (gkp_F plan) = gkp_PA plan ++ gkp_PB plan ++ gkp_XP plan /\
  gkf_setup (gkp_F plan) = gkp_SFA plan ++ gkp_SFB plan.
Proof.
  intros paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF plan Extract.
  unfold same_group_keep_extract in Extract.
  destruct (describe_group_producer bodyA) as [A|]; [|discriminate].
  destruct (describe_group_consumer bodyB) as [B|]; [|discriminate].
  destruct (describe_group_keep_fused bodyF) as [F|]; [|discriminate].
  destruct (positions_of (map fst paramsA) (map fst (gp_stores A))) as [tpos|]; [|discriminate].
  destruct (infer_param_map (map fst paramsA) (map fst paramsF) linkAF) as [liveA mapA].
  destruct (infer_param_map (map fst paramsB) (map fst paramsF) linkBF) as [liveB mapB].
  injection Extract as <-; cbn.
  split; [reflexivity|split; [reflexivity|split; [reflexivity|split]]].
  - rewrite firstn_skipn; symmetry; apply firstn_skipn.
  - symmetry; apply firstn_skipn.
Qed.

(** ** The check. *)
Definition group_keep_counts (paramsA paramsB:list (nat*runtime_type)) (fixedA fixedB:nat->option Z)
    (A:group_producer) (B:group_consumer) : option (Z*Z*Z*Z) :=
  match fixed_value (map fst paramsA) (affine_prefix_facts [] (gp_prefix A)) fixedA (gp_upper A),
        fixed_value (map fst paramsB) (affine_prefix_facts [] (gc_prefix B)) fixedB (gc_upper B),
        literal_of (affine_prefix_facts [] (gp_prefix A)) (gp_cupper A),
        literal_of (affine_prefix_facts [] (gc_prefix B)) (gc_cupper B) with
  | Some zR, Some zR', Some zP, Some zQ => if Z.eqb zR zR' then Some (zR, zP, zQ, zR') else None
  | _, _, _, _ => None
  end.

Definition same_group_keep_checkb (iw:index_width) (paramsA paramsB paramsF:list (nat*runtime_type))
    (sepAB linked linkAF linkBF:nat->nat->bool) (fixedA fixedB:nat->option Z) (Rmax:option Z)
    (plan:same_group_keep_plan) : bool :=
  let A := gkp_A plan in let B := gkp_B plan in let F := gkp_F plan in
  let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
  let sigma := rename_of (gkp_sigma plan) in let rho := rename_of (gkp_rho plan) in
  let liveA := gkp_liveA plan in let liveB := gkp_liveB plan in let bscope := gkp_bscope plan in
  let ps := gp_stores A in let tpos := gkp_tpos plan in let tlinks := gkp_tlinks plan in
  let Tv := group_tv tlinks in
  let Lv := group_lv idsB (length idsA) sepAB tpos in
  let Sv := fun v => Lv v && memb v (region_store_views (gc_body B)) in
  let topA0 := liveA ++ fusion_result_ids (gp_prefix A) in
  let topR := topA0 ++ gp_row A :: fusion_result_ids (gp_setup A) in
  let topA := topR ++ [gp_column A] in
  let suppA := topA ++ fusion_result_ids (gp_body A) in
  let topB0 := fusion_result_ids (gc_prefix B) ++ liveB in
  let topRB := fusion_result_ids (gc_setup B) ++ (gc_row B :: topB0) in
  let scopeB := gc_column B :: topRB ++ bscope in
  let factsA0 := affine_prefix_facts [] (gp_prefix A) in
  let factsB0 := affine_prefix_facts [] (gc_prefix B) in
  let factsBR := affine_prefix_facts ((gc_row B, affine_row_index) :: factsB0) (gc_setup B) in
  let factsXP := affine_prefix_facts [] (gkp_XP plan) in
  let factsX := affine_prefix_facts [(gkf_d F, affine_row_index)] (gkf_X F) in
  let psF := map (fun p => (sigma (fst p), sigma (snd p))) ps in
  match group_keep_counts paramsA paramsB fixedA fixedB A B, literal_of factsXP (gkf_dupper F),
        affine_lookup factsX (gkf_lo1 F), affine_lookup factsX (gkf_lo2 F) with
  | Some (zR, zP, zQ, _), Some zD, Some e1, Some e2 =>
      let zKA := affine_row e1 in let zKB := affine_row e2 in
      let Rm := match Rmax with Some u => u | None => zR end in
      let colFact := {| sk_r := 0; sk_d := zKB; sk_lo := 0; sk_hi := (zKB - 1)%Z |} in
      let factsS := (gc_column B, colFact) :: sk_of_affine iw Rm zD factsBR in
      Z.eqb zP (zD * zKA) && Z.eqb zQ (zD * zKB) &&
      Z.leb 0 zR && Z.leb zR Rm && Z.ltb 0 zKA && Z.ltb 0 zKB && Z.ltb 0 zD &&
      Z.ltb (Rm * zP) (scalar_half iw Index) && Z.ltb (Rm * zQ) (scalar_half iw Index) &&
      Z.ltb zP (scalar_half iw Index) && Z.ltb zQ (scalar_half iw Index) &&
      gf_affineb factsX (gkf_lo1 F) zKA 0 0 && gf_affineb factsX (gkf_hi1 F) zKA 0 zKA &&
      literal_isb factsX (gkf_one1 F) 1 &&
      gf_affineb factsX (gkf_lo2 F) zKB 0 0 && gf_affineb factsX (gkf_hi2 F) zKB 0 zKB &&
      literal_isb factsX (gkf_one2 F) 1 &&
      literal_isb factsXP (gkf_dlower F) 0 && literal_isb factsXP (gkf_dstep F) 1 &&
      forallb fusion_primitiveb (gp_prefix A) &&
      forallb fusion_primitiveb (gp_setup A) &&
      forallb fusion_primitiveb (gkp_XP plan) &&
      forallb fusion_primitiveb (gkf_X F) &&
      forallb fold_instructionb (gp_body A) &&
      nat_list_eqb (fusion_load_views (gp_prefix A)) [] &&
      nat_list_eqb (fusion_load_views (gc_prefix B)) [] &&
      nat_list_eqb (fusion_load_views (gp_setup A)) [] &&
      nat_list_eqb (fusion_load_views (gc_setup B)) [] &&
      param_map_okb idsA idsF linkAF sigma liveA &&
      param_map_okb idsB idsF linkBF rho liveB &&
      renamed_primitivesb topA0 sigma (gp_prefix A) (gkp_PA plan) &&
      prim_list_renamedb liveB rho (gc_prefix B) (gkp_PB plan) &&
      renamed_primitivesb topR sigma (gp_setup A) (gkp_SFA plan) &&
      prim_list_renamedb (gc_row B :: topB0) rho (gc_setup B) (gkp_SFB plan) &&
      renamed_foldsb suppA sigma (gp_body A) (gkp_FA plan) &&
      scoped_injectiveb (suppA ++ fold_inner (gp_body A)) sigma &&
      gk_regionb iw scopeB rho Lv Sv Tv Rm zD zP zKA factsS (gc_body B) (gkf_body2 F) &&
      scoped_injectiveb scopeB rho &&
      forallb (fun id => negb (memb id topRB) && negb (Nat.eqb id (gc_column B)) && negb (memb id idsB)) bscope &&
      negb (memb (gc_column B) topRB) &&
      forallb (fun p => memb (fst p) suppA && memb (snd p) suppA) ps &&
      memb (gp_index A) suppA &&
      forallb (fun id => memb id topA0) [gp_lower A; gp_upper A; gp_step A; gp_clower A; gp_cupper A; gp_cstep A] &&
      forallb (fun id => memb id topB0) [gc_lower B; gc_upper B; gc_step B; gc_clower B; gc_cupper B; gc_cstep B] &&
      Nat.eqb (rho (gc_row B)) (sigma (gp_row A)) &&
      sk_wfb iw Rm zD colFact &&
      nat_list_eqb [gkf_lower F; gkf_upper F; gkf_step F; gkf_row F; gkf_i1 F; gkf_i2 F]
        [sigma (gp_lower A); sigma (gp_upper A); sigma (gp_step A); sigma (gp_row A); sigma (gp_column A);
         rho (gc_column B)] &&
      structured_region_equalb (gkf_body1 F) (list_region (gkp_FA plan ++ store_instrs psF (sigma (gp_index A)))) &&
      literal_isb factsA0 (gp_lower A) 0 && literal_isb factsA0 (gp_step A) 1 &&
      literal_isb factsA0 (gp_clower A) 0 && literal_isb factsA0 (gp_cstep A) 1 &&
      literal_isb factsB0 (gc_lower B) 0 && literal_isb factsB0 (gc_step B) 1 &&
      literal_isb factsB0 (gc_clower B) 0 && literal_isb factsB0 (gc_cstep B) 1 &&
      gf_affineb (group_index_facts A) (gp_index A) zP 1 0 &&
      negb (Nat.eqb (length ps) 0) &&
      positions_okb paramsA tpos ps &&
      pairwise_sepb sepAB tpos &&
      tlinks_okb idsB tpos linked tlinks &&
      forallb (group_aviewb idsA idsB sepAB tpos Sv (region_store_views (gc_body B))) (fold_load_views (gp_body A))
  | _, _, _, _ => false
  end.

Definition same_group_keep_check iw paramsA bodyA paramsB bodyB paramsF bodyF
    sepAB linked linkAF linkBF fixedA fixedB Rmax : option same_group_keep_plan :=
  match same_group_keep_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF with
  | Some plan =>
      if same_group_keep_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB Rmax plan
      then Some plan else None
  | None => None
  end.

(** ** The kernel theorem. *)
Theorem same_group_keep_kernel_fusion :
  forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA
         (sepAB linked linkAF linkBF : nat -> nat -> bool) (fixedA fixedB : nat -> option Z) Rmax
         plan argsA argsB argsF argumentsA argumentsB argumentsF entries
         fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF,
    check_execution_context iw context = Returned tt ->
    same_group_keep_check iw paramsA bodyA paramsB bodyB paramsF bodyF sepAB linked linkAF linkBF fixedA fixedB Rmax = Some plan ->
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
    forall id, allocation_agree finalB finalF id.
Proof.
  intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA
    sepAB linked linkAF linkBF fixedA fixedB Rmax plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries
    fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF
    Context Check Linked LinkAF LinkBF FixedArgsA FixedArgsB SepAB IdsA IdsB IdsF
    AttachA AttachB AttachF ContractA EquivB RunA RunB RunF.
  unfold same_group_keep_check in Check.
  destruct (same_group_keep_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF) as [found|] eqn:Extract;
    [|discriminate].
  destruct (same_group_keep_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB Rmax found) eqn:Valid;
    [|discriminate].
  injection Check as ->.
  destruct (same_group_keep_extract_shape _ _ _ _ _ _ _ _ _ _ Extract) as [DescA [DescB [DescF [ShapeP ShapeS]]]].
  apply describe_group_producer_sound in DescA; apply describe_group_consumer_sound in DescB;
    apply describe_group_keep_fused_sound in DescF.
  unfold same_group_keep_checkb in Valid; cbv beta zeta in Valid.
  destruct (group_keep_counts paramsA paramsB fixedA fixedB (gkp_A plan) (gkp_B plan)) as [[[[zR zP] zQ] zR2]|] eqn:Counts;
    [|discriminate].
  destruct (literal_of (affine_prefix_facts [] (gkp_XP plan)) (gkf_dupper (gkp_F plan))) as [zD|] eqn:FD; [|discriminate].
  destruct (affine_lookup (affine_prefix_facts [(gkf_d (gkp_F plan), affine_row_index)] (gkf_X (gkp_F plan)))
    (gkf_lo1 (gkp_F plan))) as [e1|] eqn:Fe1; [|discriminate].
  destruct (affine_lookup (affine_prefix_facts [(gkf_d (gkp_F plan), affine_row_index)] (gkf_X (gkp_F plan)))
    (gkf_lo2 (gkp_F plan))) as [e2|] eqn:Fe2; [|discriminate].
  repeat rewrite andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[EqP EqQ] R1] R1m] KA1] KB1] D1] RP]
    RQ] PH] QH] FLo1] FHi1] FOne1] FLo2] FHi2] FOne2] FLoD] FStD] PrimPrefixA] PrimSetupA] PrimXP] PrimX]
    FoldA] LoadFreeA] LoadFreeB] LoadFreeSetupA] LoadFreeSetupB] MapAOk] MapBOk] RenamedPrefixA]
    RenamedPrefixB] RenamedSetupA] RenamedSetupB] RenamedA] InjectiveA] RelB] InjectiveB] BscopeOk] ColBFresh]
    ViewsAOk] IndexA] BoundsA] BoundsB] LinkRow] ColWf] SkeletonF] Body1] L1] L2] L3] L4] L5] L6] L7] L8]
    OutIndex] NonEmpty] PosOk] Pairwise] TLinksOk] AViewsOk].
  apply Z.eqb_eq in EqP, EqQ; apply Z.leb_le in R1, R1m; apply Z.ltb_lt in KA1, KB1, D1, RP, RQ, PH, QH.
  apply gf_affineb_sound in FLo1, FHi1, FLo2, FHi2, OutIndex.
  apply literal_isb_sound in FOne1, FOne2, FLoD, FStD, L1, L2, L3, L4, L5, L6, L7, L8.
  apply nat_list_eqb_spec in LoadFreeA, LoadFreeB, LoadFreeSetupA, LoadFreeSetupB, SkeletonF.
  apply renamed_primitivesb_sound in RenamedPrefixA, RenamedSetupA.
  apply renamed_foldsb_sound in RenamedA.
  apply scoped_injectiveb_sound in InjectiveA, InjectiveB.
  apply structured_region_equalb_spec in Body1.
  apply Bool.negb_true_iff in ColBFresh, NonEmpty.
  apply memb_sound in IndexA.
  apply Nat.eqb_eq in LinkRow.
  apply literal_of_sound in FD.
  set (A := gkp_A plan) in *; set (B := gkp_B plan) in *; set (F := gkp_F plan) in *.
  set (sigma := rename_of (gkp_sigma plan)) in *; set (rho := rename_of (gkp_rho plan)) in *.
  set (liveA := gkp_liveA plan) in *; set (liveB := gkp_liveB plan) in *; set (bscope := gkp_bscope plan) in *.
  set (tpos := gkp_tpos plan) in *; set (tlinks := gkp_tlinks plan) in *; set (ps := gp_stores A) in *.
  set (zKA := affine_row e1) in *; set (zKB := affine_row e2) in *.
  set (Tv := group_tv tlinks) in *.
  set (Lv := group_lv (map fst paramsB) (length (map fst paramsA)) sepAB tpos) in *.
  set (Sv := fun v => Lv v && memb v (region_store_views (gc_body B))) in *.
  injection SkeletonF as E1 E2 E3 E4 E5 E6.
  unfold group_keep_counts in Counts.
  destruct (fixed_value (map fst paramsA) (affine_prefix_facts [] (gp_prefix A)) fixedA (gp_upper A)) as [zRa|] eqn:FR;
    [|discriminate].
  destruct (fixed_value (map fst paramsB) (affine_prefix_facts [] (gc_prefix B)) fixedB (gc_upper B)) as [zRb|] eqn:FRB;
    [|discriminate].
  destruct (literal_of (affine_prefix_facts [] (gp_prefix A)) (gp_cupper A)) as [zP'|] eqn:FP; [|discriminate].
  destruct (literal_of (affine_prefix_facts [] (gc_prefix B)) (gc_cupper B)) as [zQ'|] eqn:FQ; [|discriminate].
  destruct (Z.eqb zRa zRb) eqn:ERab; [|discriminate]; apply Z.eqb_eq in ERab; subst zRb.
  injection Counts as <- <- <- _.
  subst zP' zQ'.
  set (EA0 := argument_environment argumentsA); set (EB0 := argument_environment argumentsB);
    set (EF0 := argument_environment argumentsF).
  pose proof (attach_length _ _ _ AttachA) as LengthA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkAF IdsA IdsF AttachA AttachF MapAOk) as ParamsA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkBF IdsB IdsF AttachB AttachF MapBOk) as ParamsB.
  destruct (group_t_views _ _ _ _ _ _ _ _ _ IdsA AttachA ContractA PosOk) as [Tl [TViews TArgs]].
  assert (TArgView : Forall2 (fun pT bd => argument_view argsA pT = Some (snd bd)) tpos Tl).
  { eapply Forall2_impl; [|exact TArgs]; intros pT bd [_ H]; exact H. }
  assert (TDistinct : NoDup (t_allocs Tl)) by exact (pairwise_sep_nodup _ _ _ _ _ SepAB TArgView Pairwise).
  assert (HasT : exists pT, In pT tpos).
  { pose proof (Forall2_length TArgView) as La; pose proof (Forall2_length TViews) as Lb.
    apply Nat.eqb_neq in NonEmpty; clearbody tpos.
    destruct tpos as [|pT tr]; [cbn in La; lia|exists pT; left; reflexivity]. }
  assert (LvSpec : forall v, Lv v = true -> exists b d, EB0 v = Some b /\ runtime_view_layout b = Some d /\
     ~ In (view_allocation d) (t_allocs Tl)).
  { intros v Hv; unfold Lv, group_lv in Hv.
    destruct (find_position v (map fst paramsB)) as [q|] eqn:Eq; [|discriminate].
    apply find_position_sound in Eq.
    destruct (attach_lookup _ _ _ _ _ IdsB AttachB Eq) as [b [Vb Eb]].
    assert (Vq : argument_view (argsA ++ argsB) (length (map fst paramsA) + q) = runtime_view_layout b).
    { rewrite <- LengthA, argument_view_app_right; exact (argument_view_layout _ _ _ Vb). }
    rewrite forallb_forall in Hv.
    destruct (runtime_view_layout b) as [d|] eqn:Ld.
    - exists b, d; split; [exact Eb|split; [exact Ld|]].
      apply (t_allocs_avoid argsA tpos Tl); [exact TArgView|].
      intros pT dT Hin HvT E.
      destruct (sepAB_lookup _ _ _ _ _ SepAB (Hv pT Hin)) as [l [r [Ll [Rr Ne]]]].
      rewrite (argument_view_app_left _ _ _ _ HvT) in Ll; injection Ll as <-.
      rewrite Vq in Rr; injection Rr as <-; exact (Ne E).
    - exfalso; destruct HasT as [pT HinT].
      destruct (sepAB_lookup _ _ _ _ _ SepAB (Hv pT HinT)) as [l [r [_ [Rr _]]]].
      rewrite Vq in Rr; discriminate. }
  assert (SvSpec : forall v, Sv v = true -> exists b d, EB0 v = Some b /\ runtime_view_layout b = Some d /\
     ~ In (view_allocation d) (t_allocs Tl)).
  { intros v Hv; apply andb_true_iff in Hv as [Hv _]; exact (LvSpec v Hv). }
  assert (AViews : forall view, In view (fold_load_views (gp_body A)) -> exists b d, EA0 view = Some b /\
     runtime_view_layout b = Some d /\ ~ In (view_allocation d) (t_allocs Tl) /\
     forall v b' d', Sv v = true -> EB0 v = Some b' -> runtime_view_layout b' = Some d' -> view_allocation d' <> view_allocation d).
  { intros view Hin; rewrite forallb_forall in AViewsOk; specialize (AViewsOk view Hin).
    unfold group_aviewb in AViewsOk.
    destruct (find_position view (map fst paramsA)) as [p|] eqn:Ep; [|discriminate].
    apply andb_true_iff in AViewsOk as [SepT SepS]; apply find_position_sound in Ep.
    destruct (attach_lookup _ _ _ _ _ IdsA AttachA Ep) as [b [Vb Eb]].
    assert (Vp : argument_view (argsA ++ argsB) p = runtime_view_layout b).
    { rewrite (argument_view_layout (argsA ++ argsB) p b); [reflexivity|].
      rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact Vb. }
    rewrite forallb_forall in SepT.
    destruct (runtime_view_layout b) as [d|] eqn:Ld.
    - exists b, d; split; [exact Eb|split; [exact Ld|split]].
      + apply (t_allocs_avoid argsA tpos Tl); [exact TArgView|].
        intros pT dT HinT HvT E.
        destruct (sepAB_lookup _ _ _ _ _ SepAB (SepT pT HinT)) as [l [r [Ll [Rr Ne]]]].
        rewrite Vp in Ll; injection Ll as <-.
        rewrite (argument_view_app_left _ _ _ _ HvT) in Rr; injection Rr as <-; exact (Ne (eq_sym E)).
      + intros v b' d' Sv1 Eb' Ld' E.
        assert (Hst : In v (region_store_views (gc_body B))).
        { apply andb_true_iff in Sv1 as [_ M]; apply memb_sound; exact M. }
        rewrite forallb_forall in SepS; specialize (SepS v Hst); rewrite Sv1 in SepS; cbn in SepS.
        destruct (find_position v (map fst paramsB)) as [q|] eqn:Eq; [|discriminate].
        apply find_position_sound in Eq.
        destruct (attach_lookup _ _ _ _ _ IdsB AttachB Eq) as [b2 [Vb2 Eb2]].
        fold EB0 in Eb2; rewrite Eb' in Eb2; injection Eb2 as <-.
        destruct (sepAB_lookup _ _ _ _ _ SepAB SepS) as [l [r [Ll [Rr Ne]]]].
        rewrite Vp in Ll; injection Ll as <-.
        rewrite <- LengthA, argument_view_app_right, (argument_view_layout _ _ _ Vb2), Ld' in Rr.
        injection Rr as <-; exact (Ne (eq_sym E)).
    - exfalso; destruct HasT as [pT HinT].
      destruct (sepAB_lookup _ _ _ _ _ SepAB (SepT pT HinT)) as [l [r [Ll _]]].
      rewrite Vp in Ll; discriminate. }
  assert (TvMap : forall v, Tv v = true -> exists n bd, nth_error Tl n = Some bd /\ EB0 v = Some (fst bd)).
  { intros v Hv; unfold Tv, group_tv in Hv; apply memb_sound in Hv.
    destruct (find (fun e => Nat.eqb (fst e) v) tlinks) as [[v' n]|] eqn:Ef.
    2:{ exfalso; apply in_map_iff in Hv as [[v0 n0] [Ev Hin]]; cbn in Ev; subst v0.
        pose proof (find_none _ _ Ef _ Hin) as Hn; cbn in Hn; rewrite Nat.eqb_refl in Hn; discriminate. }
    destruct (find_fst_some _ _ _ Ef) as [Hin Ev]; cbn in Ev; subst v'.
    unfold tlinks_okb in TLinksOk; rewrite forallb_forall in TLinksOk; specialize (TLinksOk _ Hin); cbn in TLinksOk.
    destruct (find_position v (map fst paramsB)) as [q|] eqn:Eq; [|discriminate].
    destruct (nth_error tpos n) as [pT|] eqn:Ept; [|discriminate].
    apply find_position_sound in Eq.
    destruct (Forall2_nth_left _ _ _ _ _ _ _ TArgs Ept) as [bd [Nb [VbT _]]].
    destruct (attach_lookup _ _ _ _ _ IdsB AttachB Eq) as [b [Vb Eb]].
    rewrite <- (Linked _ _ TLinksOk), VbT in Vb; injection Vb as <-.
    exists n, bd; split; [exact Nb|exact Eb]. }
  assert (Unbound : forall id, In id bscope -> EB0 id = None).
  { intros id Hin; rewrite forallb_forall in BscopeOk; specialize (BscopeOk id Hin).
    repeat rewrite andb_true_iff in BscopeOk; destruct BscopeOk as [[_ _] NotB].
    apply Bool.negb_true_iff in NotB; apply lookup_argument_absent.
    destruct (attach_arguments_exact _ _ _ AttachB) as [Sig _].
    unfold argument_ids; replace (map argument_identity argumentsB) with (map fst paramsB).
    - intro H; apply memb_complete in H; congruence.
    - rewrite <- Sig; unfold argument_signature; rewrite map_map; reflexivity. }
  assert (BscopeFresh : forall id, In id bscope ->
     ~ In id (fusion_result_ids (gc_setup B) ++ gc_row B :: fusion_result_ids (gc_prefix B) ++ liveB) /\ id <> gc_column B).
  { intros id Hin; rewrite forallb_forall in BscopeOk; specialize (BscopeOk id Hin).
    repeat rewrite andb_true_iff in BscopeOk; destruct BscopeOk as [[NI NC] _].
    apply Bool.negb_true_iff in NI, NC; split.
    - intro H; apply memb_complete in H; congruence.
    - intro E; subst id; rewrite Nat.eqb_refl in NC; discriminate. }
  assert (ColBFresh' : ~ In (gc_column B) (fusion_result_ids (gc_setup B) ++ gc_row B :: fusion_result_ids (gc_prefix B) ++ liveB))
    by (intro H; apply memb_complete in H; congruence).
  assert (ViewsA : Forall (fun p => In (fst p)
     ((((liveA ++ fusion_result_ids (gp_prefix A)) ++ gp_row A :: fusion_result_ids (gp_setup A)) ++ [gp_column A]) ++
       fusion_result_ids (gp_body A)) /\
     In (snd p)
     ((((liveA ++ fusion_result_ids (gp_prefix A)) ++ gp_row A :: fusion_result_ids (gp_setup A)) ++ [gp_column A]) ++
       fusion_result_ids (gp_body A))) ps).
  { apply Forall_forall; intros p Hp; rewrite forallb_forall in ViewsAOk; specialize (ViewsAOk p Hp).
    apply andb_true_iff in ViewsAOk as [V1 V2]; split; apply memb_sound; assumption. }
  assert (BoundsA' : Forall (fun id => In id (liveA ++ fusion_result_ids (gp_prefix A)))
    [gp_lower A; gp_upper A; gp_step A; gp_clower A; gp_cupper A; gp_cstep A]).
  { apply Forall_forall; intros id M; rewrite forallb_forall in BoundsA; apply memb_sound; exact (BoundsA id M). }
  assert (BoundsB' : Forall (fun id => In id (fusion_result_ids (gc_prefix B) ++ liveB))
    [gc_lower B; gc_upper B; gc_step B; gc_clower B; gc_cupper B; gc_cstep B]).
  { apply Forall_forall; intros id M; rewrite forallb_forall in BoundsB; apply memb_sound; exact (BoundsB id M). }
  pose proof (fixed_value_sound _ _ _ _ _ _ _ IdsA AttachA FixedArgsA FR) as FixR.
  pose proof (fixed_value_sound _ _ _ _ _ _ _ IdsB AttachB FixedArgsB FRB) as FixRB.
  pose proof (literal_of_sound _ _ _ FP) as LitP.
  pose proof (literal_of_sound _ _ _ FQ) as LitQ.
  rewrite DescA in RunA; rewrite DescB in RunB.
  rewrite DescF, ShapeP, ShapeS, E1, E2, E3, E4, E5, E6, Body1 in RunF.
  assert (FLo1' : affine_lookup (affine_prefix_facts [(gkf_d F, affine_row_index)] (gkf_X F)) (gkf_lo1 F) =
    Some {| affine_row := zKA; affine_column := 0; affine_constant := 0 |}) by exact FLo1.
  exact (group_keep_region iw cfg context Context sigma rho liveA liveB bscope
    (gp_prefix A) (gc_prefix B) (gkp_PA plan) (gkp_PB plan) (gkp_XP plan) (gp_setup A) (gc_setup B)
    (gkp_SFA plan) (gkp_SFB plan) (gp_body A) (gkp_FA plan) (gkf_X F) ps (gc_body B) (gkf_body2 F)
    (gp_lower A) (gp_upper A) (gp_step A) (gp_row A) (gp_clower A) (gp_cupper A) (gp_cstep A) (gp_column A) (gp_index A)
    (gc_lower B) (gc_upper B) (gc_step B) (gc_row B) (gc_clower B) (gc_cupper B) (gc_cstep B) (gc_column B)
    (gkf_dlower F) (gkf_dupper F) (gkf_dstep F) (gkf_d F) (gkf_lo1 F) (gkf_hi1 F) (gkf_one1 F)
    (gkf_lo2 F) (gkf_hi2 F) (gkf_one2 F) Lv Sv Tv zRa
    (match Rmax with Some u => u | None => zRa end) zD zKA zKB
    PrimPrefixA PrimSetupA PrimXP PrimX FoldA LoadFreeA LoadFreeB LoadFreeSetupA LoadFreeSetupB
    RenamedPrefixA RenamedPrefixB RenamedSetupA RenamedSetupB RenamedA InjectiveA RelB InjectiveB BscopeFresh ColBFresh'
    ViewsA IndexA BoundsA' LinkRow ColWf FLo1' FHi1 FOne1 FLo2 FHi2 FOne2 FLoD FD FStD
    EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF Tl
    R1 R1m KA1 KB1 D1 ltac:(eapply Z.le_lt_trans; [apply Z.mul_le_mono_nonneg_r; [clear - KA1 D1; nia|exact R1m]|exact RP])
    ltac:(eapply Z.le_lt_trans; [apply Z.mul_le_mono_nonneg_r; [clear - KB1 D1; nia|exact R1m]|exact RQ]) PH QH L1 L2 L3 L4 LitP FixR L5 L6 L7 L8 LitQ FixRB OutIndex
    ParamsA ParamsB TViews TDistinct TvMap LvSpec SvSpec AViews Unbound EquivB RunA RunB RunF).
Qed.
