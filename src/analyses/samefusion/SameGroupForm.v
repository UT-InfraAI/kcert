(** * The decidable same-group fusion check ([fuse.same_group], drop mode, #1639).
    The producer [A] is a row/column nest whose column body is readonly folds and primitives
    followed by stores of several intermediates [T_t[o] := x_t] at the row-major group index [o]
    ([describe_group_producer]). The consumer [B] is a serial flat loop over [N] elements with an
    arbitrary structured body that reads the intermediates only at its own group [i / S]. The fused
    kernel [F] is [A]'s nest whose column body is [A]'s renamed body, a primitive block computing
    the group's element range [[o*S, o*S+S)], and a loop over that range with [B]'s renamed body,
    the intermediate loads replaced by [A]'s stored SSA values ([describe_group_fused]).
    [same_group_check] decodes the three kernels, infers the renamings and the intermediates'
    parameter positions, and checks every hypothesis of [group_nest_region]; the counts
    [R], [P] and [N = R*P*S] are fixed by prefix constants or index arguments.
    [same_group_kernel_fusion]: every caller allocation outside the intermediates' is byte-equal
    after [A; B] and after [F] ([bitwise-outside/v1] over a set). *)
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
  SameIndexFold SameIndexNest SameIndexNestForm SameIndexPrune SameGroupRegion SameGroupStores SameGroupNest SameGroupCheck.
Import ListNotations.
Open Scope nat_scope.

(** ** Shapes. *)
Fixpoint region_list (r:structured_region) : option (list structured_instruction) :=
  match r with
  | RegionEnd YieldExit [] => Some []
  | RegionEnd _ _ => None
  | RegionDo i f => option_map (cons i) (region_list f)
  end.

Lemma region_list_sound : forall r l, region_list r = Some l -> r = list_region l.
Proof.
  induction r as [kind ids|i f IH]; intros l H; cbn [region_list] in H.
  - destruct kind; try discriminate; destruct ids; try discriminate; injection H as <-; reflexivity.
  - destruct (region_list f) as [l'|] eqn:E; cbn in H; [|discriminate].
    injection H as <-; rewrite (IH _ eq_refl); reflexivity.
Qed.

Definition store_at (o:nat) (i:structured_instruction) : option (nat*nat) :=
  match i with
  | StoreInstruction v x [o'] => if Nat.eqb o' o then Some (v,x) else None
  | _ => None end.

Lemma store_at_sound : forall o i p, store_at o i = Some p -> i = StoreInstruction (fst p) (snd p) [o].
Proof.
  intros o i p H; destruct i; try discriminate; destruct indices as [|a [|b c]]; try discriminate.
  cbn in H; destruct (Nat.eqb a o) eqn:E; [|discriminate]; apply Nat.eqb_eq in E; subst; injection H as <-; reflexivity.
Qed.

(** Split off the trailing run of stores at index [o]. *)
Fixpoint split_stores (o:nat) (l:list structured_instruction) : list structured_instruction * list (nat*nat) :=
  match l with
  | [] => ([], [])
  | i :: rest =>
      let '(body, ps) := split_stores o rest in
      match body with
      | [] => match store_at o i with Some p => ([], p :: ps) | None => ([i], ps) end
      | _ => (i :: body, ps)
      end
  end.

Lemma split_stores_sound : forall o l body ps, split_stores o l = (body, ps) -> l = body ++ store_instrs ps o.
Proof.
  intros o; induction l as [|i rest IH]; intros body ps H; cbn [split_stores] in H.
  - injection H as <- <-; reflexivity.
  - destruct (split_stores o rest) as [b0 ps0] eqn:E; rewrite (IH _ _ eq_refl).
    destruct b0 as [|j js].
    + destruct (store_at o i) as [p|] eqn:S; injection H as <- <-; [|reflexivity].
      rewrite (store_at_sound _ _ _ S); reflexivity.
    + injection H as <- <-; reflexivity.
Qed.

Definition last_store_index (l:list structured_instruction) : option nat :=
  match rev l with StoreInstruction _ _ [o] :: _ => Some o | _ => None end.

Record group_producer := {
  gp_prefix:list structured_instruction; gp_lower:nat; gp_upper:nat; gp_step:nat; gp_row:nat;
  gp_setup:list structured_instruction; gp_clower:nat; gp_cupper:nat; gp_cstep:nat; gp_column:nat;
  gp_body:list structured_instruction; gp_stores:list (nat*nat); gp_index:nat;
}.

Definition describe_group_producer region : option group_producer :=
  match describe_serial_elementwise region with
  | Some d => match split_row_region (elementwise_body d) with
    | Some (setup, (clower, cupper, cstep, column, colbody)) => match region_list colbody with
      | Some l => match last_store_index l with
        | Some o => let '(body, ps) := split_stores o l in
            Some {| gp_prefix := elementwise_prefix d; gp_lower := elementwise_lower d; gp_upper := elementwise_upper d;
                    gp_step := elementwise_step d; gp_row := elementwise_induction d; gp_setup := setup;
                    gp_clower := clower; gp_cupper := cupper; gp_cstep := cstep; gp_column := column;
                    gp_body := body; gp_stores := ps; gp_index := o |}
        | None => None end
      | None => None end
    | None => None end
  | None => None end.

Theorem describe_group_producer_sound : forall region A, describe_group_producer region = Some A ->
  region = nest_region (gp_prefix A) (gp_lower A) (gp_upper A) (gp_step A) (gp_row A) (gp_setup A)
    (gp_clower A) (gp_cupper A) (gp_cstep A) (gp_column A) (list_region (gp_body A ++ store_instrs (gp_stores A) (gp_index A))).
Proof.
  intros region A D; unfold describe_group_producer in D.
  destruct (describe_serial_elementwise region) as [d|] eqn:E; [|discriminate].
  destruct (split_row_region (elementwise_body d)) as [[setup [[[[cl cu] cs] col] cb]]|] eqn:Row; [|discriminate].
  destruct (region_list cb) as [l|] eqn:L; [|discriminate].
  destruct (last_store_index l) as [o|]; [|discriminate].
  destruct (split_stores o l) as [body ps] eqn:Sp; injection D as <-.
  rewrite (describe_serial_elementwise_sound _ _ E); unfold described_elementwise_region, iteration_prefix_region,
    iteration_loop_region, nest_region, flat_region.
  rewrite (split_row_region_sound _ _ _ _ _ _ _ Row), (region_list_sound _ _ L), (split_stores_sound _ _ _ _ Sp).
  reflexivity.
Qed.

Theorem describe_consumer_sound : forall region B, describe_serial_elementwise region = Some B ->
  region = flat_region (elementwise_prefix B) (elementwise_lower B) (elementwise_upper B) (elementwise_step B)
    (elementwise_induction B) (elementwise_body B).
Proof.
  intros region B E; rewrite (describe_serial_elementwise_sound _ _ E); reflexivity.
Qed.

Record group_fused := {
  gfu_prefix:list structured_instruction; gfu_lower:nat; gfu_upper:nat; gfu_step:nat; gfu_row:nat;
  gfu_setup:list structured_instruction; gfu_clower:nat; gfu_cupper:nat; gfu_cstep:nat; gfu_column:nat;
  gfu_inner:list structured_instruction; gfu_b:nat; gfu_e:nat; gfu_one:nat; gfu_induction:nat;
  gfu_body:structured_region;
}.

Definition describe_group_fused region : option group_fused :=
  match describe_serial_elementwise region with
  | Some d => match split_row_region (elementwise_body d) with
    | Some (setup, (clower, cupper, cstep, column, colbody)) => match split_row_region colbody with
      | Some (inner, (b, e, one, ind, body)) =>
          Some {| gfu_prefix := elementwise_prefix d; gfu_lower := elementwise_lower d; gfu_upper := elementwise_upper d;
                  gfu_step := elementwise_step d; gfu_row := elementwise_induction d; gfu_setup := setup;
                  gfu_clower := clower; gfu_cupper := cupper; gfu_cstep := cstep; gfu_column := column;
                  gfu_inner := inner; gfu_b := b; gfu_e := e; gfu_one := one; gfu_induction := ind; gfu_body := body |}
      | None => None end
    | None => None end
  | None => None end.

Theorem describe_group_fused_sound : forall region F, describe_group_fused region = Some F ->
  region = nest_region (gfu_prefix F) (gfu_lower F) (gfu_upper F) (gfu_step F) (gfu_row F) (gfu_setup F)
    (gfu_clower F) (gfu_cupper F) (gfu_cstep F) (gfu_column F)
    (row_region (gfu_inner F) (gfu_b F) (gfu_e F) (gfu_one F) (gfu_induction F) (gfu_body F)).
Proof.
  intros region F D; unfold describe_group_fused in D.
  destruct (describe_serial_elementwise region) as [d|] eqn:E; [|discriminate].
  destruct (split_row_region (elementwise_body d)) as [[setup [[[[cl cu] cs] col] cb]]|] eqn:Row; [|discriminate].
  destruct (split_row_region cb) as [[inner [[[[b e] one] ind] body]]|] eqn:Row2; [|discriminate].
  injection D as <-.
  rewrite (describe_serial_elementwise_sound _ _ E); unfold described_elementwise_region, iteration_prefix_region,
    iteration_loop_region, nest_region, flat_region.
  rewrite (split_row_region_sound _ _ _ _ _ _ _ Row), (split_row_region_sound _ _ _ _ _ _ _ Row2).
  reflexivity.
Qed.

(** ** The inferred renaming of the consumer's body. *)
Fixpoint gf_pairs (Tv:nat->bool) (target:nat->nat) (body renamed:structured_region) {struct body} : list (nat*nat) :=
  match body with
  | RegionEnd _ _ => []
  | RegionDo instruction following =>
      match gf_subst_load Tv instruction with
      | Some (x, v, _) => (x, target v) :: gf_pairs Tv target following renamed
      | None =>
          match renamed with
          | RegionDo instruction' following' =>
              (match instruction, instruction' with
               | ForInstruction _ _ _ induction arguments _ results _ nested,
                 ForInstruction _ _ _ induction' arguments' _ results' _ nested' =>
                   combine (induction :: arguments ++ results) (induction' :: arguments' ++ results') ++
                   gf_pairs Tv target nested nested'
               | IfInstruction _ results _ yes no, IfInstruction _ results' _ yes' no' =>
                   combine results results' ++ gf_pairs Tv target yes yes' ++ gf_pairs Tv target no no'
               | _, _ => combine (instruction_result_ids instruction) (instruction_result_ids instruction')
               end) ++ gf_pairs Tv target following following'
          | RegionEnd _ _ => []
          end
      end
  end.

Fixpoint positions_of (ids:list nat) (l:list nat) : option (list nat) :=
  match l with
  | [] => Some []
  | x :: rest => match find_position x ids, positions_of ids rest with
    | Some p, Some ps => Some (p :: ps) | _, _ => None end
  end.

Definition group_tv (tlinks:list (nat*nat)) v := memb v (map fst tlinks).
Definition group_target (tlinks:list (nat*nat)) (ps:list (nat*nat)) (sigma:nat->nat) v :=
  match find (fun e => Nat.eqb (fst e) v) tlinks with
  | Some (_, n) => match nth_error ps n with Some p => sigma (snd p) | None => v end
  | None => v end.
Definition group_lv (idsB:list nat) (nA:nat) (sepAB:nat->nat->bool) (tpos:list nat) v :=
  match find_position v idsB with Some q => forallb (fun pT => sepAB pT (nA + q)) tpos | None => false end.

Definition group_tlinks (idsB tpos:list nat) (linked:nat->nat->bool) : list (nat*nat) :=
  flat_map (fun q => match nth_error idsB q with
    | Some v => match find (fun n => match nth_error tpos n with Some pT => linked pT q | None => false end)
                       (seq 0 (length tpos)) with
      | Some n => [(v, n)] | None => [] end
    | None => [] end) (seq 0 (length idsB)).

Record same_group_plan := {
  sgp_A : group_producer; sgp_B : serial_elementwise_description; sgp_F : group_fused;
  sgp_PA : list structured_instruction; sgp_PB : list structured_instruction;
  sgp_FA : list structured_instruction; sgp_X : list structured_instruction;
  sgp_liveA : list nat; sgp_liveB : list nat;
  sgp_tpos : list nat; sgp_tlinks : list (nat*nat);
  sgp_sigma : list (nat*nat); sgp_rho : list (nat*nat); sgp_bscope : list nat;
}.

Definition same_group_extract (paramsA:list (nat*runtime_type)) bodyA (paramsB:list (nat*runtime_type)) bodyB
    (paramsF:list (nat*runtime_type)) bodyF (linked linkAF linkBF:nat->nat->bool) : option same_group_plan :=
  match describe_group_producer bodyA, describe_serial_elementwise bodyB, describe_group_fused bodyF with
  | Some A, Some B, Some F =>
      let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
      match positions_of idsA (map fst (gp_stores A)) with
      | Some tpos =>
          let tlinks := group_tlinks idsB tpos linked in
          let PA := firstn (length (gp_prefix A)) (gfu_prefix F) in
          let PB := skipn (length (gp_prefix A)) (gfu_prefix F) in
          let FA := firstn (length (gp_body A)) (gfu_inner F) in
          let X := skipn (length (gp_body A)) (gfu_inner F) in
          let '(liveA, mapA) := infer_param_map idsA idsF linkAF in
          let '(liveB, mapB) := infer_param_map idsB idsF linkBF in
          let sigmaT :=
            mapA ++
            combine (list_ids (gp_prefix A)) (list_ids PA) ++
            combine [gp_lower A; gp_upper A; gp_step A; gp_row A; gp_clower A; gp_cupper A; gp_cstep A; gp_column A]
                    [gfu_lower F; gfu_upper F; gfu_step F; gfu_row F; gfu_clower F; gfu_cupper F; gfu_cstep F; gfu_column F] ++
            combine (list_ids (gp_setup A)) (list_ids (gfu_setup F)) ++
            combine (fold_list_ids (gp_body A)) (fold_list_ids FA) in
          let pairs := gf_pairs (group_tv tlinks) (group_target tlinks (gp_stores A) (rename_of sigmaT))
                         (elementwise_body B) (gfu_body F) in
          let rhoT :=
            (elementwise_induction B, gfu_induction F) :: mapB ++
            combine (list_ids (elementwise_prefix B)) (list_ids PB) ++ pairs in
          Some {| sgp_A := A; sgp_B := B; sgp_F := F; sgp_PA := PA; sgp_PB := PB; sgp_FA := FA; sgp_X := X;
                  sgp_liveA := liveA; sgp_liveB := liveB; sgp_tpos := tpos; sgp_tlinks := tlinks;
                  sgp_sigma := sigmaT; sgp_rho := rhoT; sgp_bscope := map fst pairs |}
      | None => None
      end
  | _, _, _ => None
  end.

Lemma same_group_extract_shape : forall paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF plan,
  same_group_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF = Some plan ->
  describe_group_producer bodyA = Some (sgp_A plan) /\
  describe_serial_elementwise bodyB = Some (sgp_B plan) /\
  describe_group_fused bodyF = Some (sgp_F plan) /\
  gfu_prefix (sgp_F plan) = sgp_PA plan ++ sgp_PB plan /\
  gfu_inner (sgp_F plan) = sgp_FA plan ++ sgp_X plan.
Proof.
  intros paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF plan Extract.
  unfold same_group_extract in Extract.
  destruct (describe_group_producer bodyA) as [A|]; [|discriminate].
  destruct (describe_serial_elementwise bodyB) as [B|]; [|discriminate].
  destruct (describe_group_fused bodyF) as [F|]; [|discriminate].
  destruct (positions_of (map fst paramsA) (map fst (gp_stores A))) as [tpos|]; [|discriminate].
  destruct (infer_param_map (map fst paramsA) (map fst paramsF) linkAF) as [liveA mapA].
  destruct (infer_param_map (map fst paramsB) (map fst paramsF) linkBF) as [liveB mapB].
  injection Extract as <-; cbn.
  repeat split; symmetry; apply firstn_skipn.
Qed.

(** ** The check. *)
Fixpoint positions_okb (paramsA:list (nat*runtime_type)) (tpos:list nat) (ps:list (nat*nat)) : bool :=
  match tpos, ps with
  | [], [] => true
  | pT :: tr, p :: pr =>
      option_nat_eqb (nth_error (map fst paramsA) pT) (Some (fst p)) && rank_one_positionb paramsA (fst p) pT &&
      positions_okb paramsA tr pr
  | _, _ => false
  end.

Fixpoint pairwise_sepb (sepAB:nat->nat->bool) (l:list nat) : bool :=
  match l with
  | [] => true
  | a :: rest => forallb (fun b => sepAB a b) rest && pairwise_sepb sepAB rest
  end.

Definition tlinks_okb (idsB tpos:list nat) (linked:nat->nat->bool) (tlinks:list (nat*nat)) : bool :=
  forallb (fun e => match find_position (fst e) idsB, nth_error tpos (snd e) with
    | Some q, Some pT => linked pT q | _, _ => false end) tlinks.

Definition group_counts (paramsA paramsB:list (nat*runtime_type)) (fixedA fixedB:nat->option Z)
    (A:group_producer) (B:serial_elementwise_description) : option (Z*Z*Z) :=
  match fixed_value (map fst paramsA) (affine_prefix_facts [] (gp_prefix A)) fixedA (gp_upper A),
        literal_of (affine_prefix_facts [] (gp_prefix A)) (gp_cupper A),
        fixed_value (map fst paramsB) (affine_prefix_facts [] (elementwise_prefix B)) fixedB (elementwise_upper B) with
  | Some zR, Some zP, Some zN => Some (zR, zP, zN)
  | _, _, _ => None
  end.

Definition group_index_facts (A:group_producer) :=
  affine_prefix_facts ((gp_column A, affine_column_index) ::
    affine_prefix_facts ((gp_row A, affine_row_index) :: affine_prefix_facts [] (gp_prefix A)) (gp_setup A)) (gp_body A).

Definition group_factsX (sigma rho:nat->nat) (plan:same_group_plan) :=
  affine_prefix_facts ((sigma (gp_index (sgp_A plan)), affine_row_index) ::
    map (fun p => (rho (fst p), snd p)) (affine_prefix_facts [] (elementwise_prefix (sgp_B plan)))) (sgp_X plan).

Definition group_aviewb (idsA idsB:list nat) (sepAB:nat->nat->bool) (tpos:list nat) (Sv:nat->bool)
    (stores:list nat) (view:nat) : bool :=
  match find_position view idsA with
  | Some p => forallb (fun pT => sepAB p pT) tpos &&
              forallb (fun v => negb (Sv v) || match find_position v idsB with
                                                 | Some q => sepAB p (length idsA + q) | None => false end) stores
  | None => false
  end.

Definition same_group_checkb (iw:index_width) (paramsA paramsB paramsF:list (nat*runtime_type))
    (sepAB linked linkAF linkBF:nat->nat->bool) (fixedA fixedB:nat->option Z) (plan:same_group_plan) : bool :=
  let A := sgp_A plan in let B := sgp_B plan in let F := sgp_F plan in
  let idsA := map fst paramsA in let idsB := map fst paramsB in let idsF := map fst paramsF in
  let sigma := rename_of (sgp_sigma plan) in let rho := rename_of (sgp_rho plan) in
  let liveA := sgp_liveA plan in let liveB := sgp_liveB plan in let bscope := sgp_bscope plan in
  let ps := gp_stores A in let tpos := sgp_tpos plan in let tlinks := sgp_tlinks plan in
  let Tv := group_tv tlinks in let target := group_target tlinks ps sigma in
  let Lv := group_lv idsB (length idsA) sepAB tpos in
  let Sv := fun v => Lv v && memb v (region_store_views (elementwise_body B)) in
  let topA0 := liveA ++ fusion_result_ids (gp_prefix A) in
  let topR := topA0 ++ gp_row A :: fusion_result_ids (gp_setup A) in
  let topA := topR ++ [gp_column A] in
  let suppA := topA ++ fusion_result_ids (gp_body A) in
  let live_topB := fusion_result_ids (elementwise_prefix B) ++ liveB in
  let iB := elementwise_induction B in
  let facts0 := affine_prefix_facts [] (gp_prefix A) in
  let factsB := affine_prefix_facts [] (elementwise_prefix B) in
  let factsX := group_factsX sigma rho plan in
  match group_counts paramsA paramsB fixedA fixedB A B, affine_lookup factsX (gfu_b F) with
  | Some (zR, zP, zN), Some eb =>
      let zS := affine_row eb in
      let factsG := (iB, {| affine_row := zS; affine_column := 1%Z; affine_constant := 0%Z |}) :: factsB in
      Z.leb 0%Z zR && Z.ltb zR (scalar_half iw Index) && Z.leb 0%Z zP && Z.ltb zP (scalar_half iw Index) &&
      Z.ltb 0%Z zS && Z.eqb zN (zR * zP * zS)%Z && Z.ltb zN (scalar_half iw Index) && Z.ltb 1%Z (scalar_half iw Index) &&
      affine_eqb eb {| affine_row := zS; affine_column := 0%Z; affine_constant := 0%Z |} &&
      gf_affineb factsX (gfu_e F) zS 0%Z zS &&
      gf_affineb factsX (gfu_one F) 0%Z 0%Z 1%Z &&
      forallb fusion_primitiveb (gp_prefix A) &&
      forallb fusion_primitiveb (elementwise_prefix B) &&
      forallb fusion_primitiveb (gp_setup A) &&
      forallb fusion_primitiveb (sgp_X plan) &&
      forallb fold_instructionb (gp_body A) &&
      nat_list_eqb (fusion_load_views (gp_prefix A)) [] &&
      nat_list_eqb (fusion_load_views (elementwise_prefix B)) [] &&
      nat_list_eqb (fusion_load_views (gp_setup A)) [] &&
      param_map_okb idsA idsF linkAF sigma liveA &&
      param_map_okb idsB idsF linkBF rho liveB &&
      renamed_primitivesb topA0 sigma (gp_prefix A) (sgp_PA plan) &&
      prim_list_renamedb liveB rho (elementwise_prefix B) (sgp_PB plan) &&
      renamed_primitivesb topR sigma (gp_setup A) (gfu_setup F) &&
      renamed_foldsb suppA sigma (gp_body A) (sgp_FA plan) &&
      scoped_injectiveb (suppA ++ fold_inner (gp_body A)) sigma &&
      gf_regionb (iB :: live_topB ++ bscope) rho Lv Sv Tv target zS factsG (elementwise_body B) (gfu_body F) &&
      scoped_injectiveb (iB :: live_topB ++ bscope) rho &&
      negb (memb iB live_topB) &&
      forallb (fun id => negb (Nat.eqb id iB) && negb (memb id (fusion_result_ids (elementwise_prefix B))) &&
                         negb (memb id idsB)) bscope &&
      forallb (fun p => memb (snd p) suppA) ps &&
      memb (gp_index A) suppA &&
      forallb (fun id => memb id topA0) [gp_lower A; gp_upper A; gp_step A; gp_clower A; gp_cupper A; gp_cstep A] &&
      Nat.eqb (rho iB) (gfu_induction F) &&
      nat_list_eqb [gfu_lower F; gfu_upper F; gfu_step F; gfu_row F; gfu_clower F; gfu_cupper F; gfu_cstep F; gfu_column F]
        (map sigma [gp_lower A; gp_upper A; gp_step A; gp_row A; gp_clower A; gp_cupper A; gp_cstep A; gp_column A]) &&
      literal_isb facts0 (gp_lower A) 0%Z && literal_isb facts0 (gp_step A) 1%Z &&
      literal_isb facts0 (gp_clower A) 0%Z && literal_isb facts0 (gp_cstep A) 1%Z &&
      literal_isb factsB (elementwise_lower B) 0%Z && literal_isb factsB (elementwise_step B) 1%Z &&
      gf_affineb (group_index_facts A) (gp_index A) zP 1%Z 0%Z &&
      negb (Nat.eqb (length ps) 0) &&
      positions_okb paramsA tpos ps &&
      pairwise_sepb sepAB tpos &&
      tlinks_okb idsB tpos linked tlinks &&
      forallb (group_aviewb idsA idsB sepAB tpos Sv (region_store_views (elementwise_body B))) (fold_load_views (gp_body A))
  | _, _ => false
  end.

Definition same_group_check iw paramsA bodyA paramsB bodyB paramsF bodyF
    sepAB linked linkAF linkBF fixedA fixedB : option same_group_plan :=
  match same_group_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF with
  | Some plan =>
      if same_group_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB plan
      then Some plan else None
  | None => None
  end.

(** ** Argument-level facts. *)
Lemma argument_view_app_left : forall (argsA argsB:list runtime_binding) p d,
  argument_view argsA p = Some d -> argument_view (argsA ++ argsB) p = Some d.
Proof.
  intros argsA argsB p d H; unfold argument_view in *.
  destruct (nth_error argsA p) as [b|] eqn:E; [|discriminate].
  rewrite nth_error_app1 by (apply nth_error_Some; congruence); rewrite E; exact H.
Qed.

Lemma argument_view_app_right : forall (argsA argsB:list runtime_binding) q,
  argument_view (argsA ++ argsB) (length argsA + q) = argument_view argsB q.
Proof.
  intros argsA argsB q; unfold argument_view; rewrite nth_error_app2 by lia.
  replace (length argsA + q - length argsA) with q by lia; reflexivity.
Qed.

Lemma t_allocs_avoid : forall (argsA:list runtime_binding) tpos Tl a,
  Forall2 (fun pT bd => argument_view argsA pT = Some (snd bd)) tpos Tl ->
  (forall pT dT, In pT tpos -> argument_view argsA pT = Some dT -> view_allocation dT <> a) ->
  ~ In a (t_allocs Tl).
Proof.
  intros argsA tpos Tl a F2; induction F2 as [|pT bd tr Tr Hv Rest IH]; intros Avoid H; [exact H|].
  destruct H as [E|H].
  - exact (Avoid pT (snd bd) (or_introl eq_refl) Hv E).
  - apply IH; [intros pT' dT Hin Hv'; apply (Avoid pT'); [right; exact Hin|exact Hv']|exact H].
Qed.

Lemma pairwise_sep_nodup : forall (argsA argsB:list runtime_binding) (sepAB:nat->nat->bool) tpos Tl,
  (forall i j, sepAB i j = true -> argument_separation (argsA ++ argsB) (i, j)) ->
  Forall2 (fun pT bd => argument_view argsA pT = Some (snd bd)) tpos Tl ->
  pairwise_sepb sepAB tpos = true -> NoDup (t_allocs Tl).
Proof.
  intros argsA argsB sepAB tpos Tl SepAB F2; induction F2 as [|pT bd tr Tr Hv Rest IH]; intros Pw; [constructor|].
  cbn [pairwise_sepb] in Pw; apply andb_true_iff in Pw as [Head Tail].
  cbn [t_allocs map]; constructor; [|exact (IH Tail)].
  apply (t_allocs_avoid argsA tr Tr); [exact Rest|].
  intros pT' dT Hin Hv' E.
  rewrite forallb_forall in Head; destruct (sepAB_lookup _ _ _ _ _ SepAB (Head pT' Hin)) as [l [r [Lv [Rv Ne]]]].
  rewrite (argument_view_app_left _ _ _ _ Hv) in Lv; injection Lv as <-.
  rewrite (argument_view_app_left _ _ _ _ Hv') in Rv; injection Rv as <-.
  exact (Ne (eq_sym E)).
Qed.

Lemma group_t_views : forall iw cfg (paramsA:list (nat*runtime_type)) argsA argumentsA schemaA entries tpos ps,
  NoDup (map fst paramsA) -> attach_arguments paramsA argsA = Returned argumentsA ->
  input_contract_valid iw cfg (map snd paramsA) schemaA argsA entries ->
  positions_okb paramsA tpos ps = true ->
  exists Tl : list (runtime_binding * memref_descriptor),
    Forall2 (fun p bd => argument_environment argumentsA (fst p) = Some (fst bd) /\ runtime_view_layout (fst bd) = Some (snd bd) /\
      view_offset (snd bd) = 0%Z /\ view_strides (snd bd) = [1%Z]) ps Tl /\
    Forall2 (fun pT bd => nth_error argsA pT = Some (fst bd) /\ argument_view argsA pT = Some (snd bd)) tpos Tl.
Proof.
  intros iw cfg paramsA argsA argumentsA schemaA entries tpos; induction tpos as [|pT tr IH];
    intros [|p pr] Ids Attach Contract Ok; cbn [positions_okb] in Ok; try discriminate.
  - exists []; split; constructor.
  - repeat rewrite andb_true_iff in Ok; destruct Ok as [[Pos Rank] Rest].
    destruct (IH pr Ids Attach Contract Rest) as [Tl [F1 F2]].
    apply option_nat_eqb_sound in Pos.
    destruct (attach_lookup _ _ _ _ _ Ids Attach Pos) as [bT [ValueT EnvT]].
    unfold rank_one_positionb in Rank.
    destruct (find_iteration_view paramsA (fst p)) as [[[found width] extent]|] eqn:View; [|discriminate].
    apply Nat.eqb_eq in Rank; subst found.
    destruct (find_iteration_view_sound _ _ _ _ _ View) as [ty [ParamTy Shape]].
    assert (Signature : nth_error (map snd paramsA) pT = Some ty) by (rewrite nth_error_map, ParamTy; reflexivity).
    assert (Layout : exists dT, runtime_view_layout bT = Some dT /\ argument_view argsA pT = Some dT /\
      view_offset dT = 0%Z /\ view_strides dT = [1%Z]).
    { destruct (iteration_view_shape_sound _ _ _ Shape) as [->|[format ->]].
      - destruct (input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ Contract Signature ValueT)
          as [view [allocation [-> [Arg [_ [_ [_ [_ [_ [_ [Off [_ Str]]]]]]]]]]]].
        exists view; auto.
      - destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Contract Signature ValueT)
          as [view [allocation [-> [Arg [_ [_ [_ [_ [_ [_ [Off [_ [Str _]]]]]]]]]]]]].
        exists view; auto. }
    destruct Layout as [dT [LayoutT [ArgT [OffT StrT]]]].
    exists ((bT, dT) :: Tl); split; constructor; cbn; auto.
Qed.

Lemma find_position_none_not_in : forall id ids, find_position id ids = None -> ~ In id ids.
Proof.
  intros id; induction ids as [|h t IH]; intros H Hin; [exact Hin|].
  cbn in H; destruct (Nat.eqb h id) eqn:E; [discriminate|].
  destruct (find_position id t) eqn:Et; [discriminate|].
  destruct Hin as [->|Hin]; [rewrite Nat.eqb_refl in E; discriminate|exact (IH eq_refl Hin)].
Qed.

Lemma Forall2_nth_left : forall (A B:Type) (P:A->B->Prop) l1 l2 n a,
  Forall2 P l1 l2 -> nth_error l1 n = Some a -> exists b, nth_error l2 n = Some b /\ P a b.
Proof.
  intros A B P l1 l2 n a H;revert n;induction H as [|x y l1 l2 Pxy Rest IH];intros n E;[destruct n;discriminate|].
  destruct n as [|n];[injection E as <-;exists y;split;[reflexivity|exact Pxy]|exact (IH n E)].
Qed.

Lemma find_fst_some : forall (tlinks:list (nat*nat)) v e,
  find (fun e => Nat.eqb (fst e) v) tlinks = Some e -> In e tlinks /\ fst e = v.
Proof.
  intros tlinks v e H; destruct (find_some _ _ H) as [Hin Heq]; apply Nat.eqb_eq in Heq; auto.
Qed.

(** ** The kernel theorem. *)
Theorem same_group_kernel_fusion :
  forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA
         (sepAB linked linkAF linkBF : nat -> nat -> bool) (fixedA fixedB : nat -> option Z)
         plan argsA argsB argsF argumentsA argumentsB argumentsF entries
         fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF,
    check_execution_context iw context = Returned tt ->
    same_group_check iw paramsA bodyA paramsB bodyB paramsF bodyF sepAB linked linkAF linkBF fixedA fixedB = Some plan ->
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
    exists Tl : list (runtime_binding * memref_descriptor),
      Forall2 (fun pT bd => argument_view argsA pT = Some (snd bd)) (sgp_tpos plan) Tl /\
      forall id, ~ In id (t_allocs Tl) -> allocation_agree finalB finalF id.
Proof.
  intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA
    sepAB linked linkAF linkBF fixedA fixedB plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries
    fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF
    Context Check Linked LinkAF LinkBF FixedArgsA FixedArgsB SepAB IdsA IdsB IdsF
    AttachA AttachB AttachF ContractA EquivB RunA RunB RunF.
  unfold same_group_check in Check.
  destruct (same_group_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF) as [found|] eqn:Extract;
    [|discriminate].
  destruct (same_group_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB found) eqn:Valid;
    [|discriminate].
  injection Check as ->.
  destruct (same_group_extract_shape _ _ _ _ _ _ _ _ _ _ Extract) as [DescA [DescB [DescF [ShapeP ShapeI]]]].
  apply describe_group_producer_sound in DescA; apply describe_consumer_sound in DescB;
    apply describe_group_fused_sound in DescF.
  unfold same_group_checkb in Valid; cbv beta zeta in Valid.
  destruct (group_counts paramsA paramsB fixedA fixedB (sgp_A plan) (sgp_B plan)) as [[[zR zP] zN]|] eqn:Counts;
    [|discriminate].
  destruct (affine_lookup (group_factsX (rename_of (sgp_sigma plan)) (rename_of (sgp_rho plan)) plan)
    (gfu_b (sgp_F plan))) as [eb|] eqn:FactBX; [|discriminate].
  repeat rewrite andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[R1 R2] R3] R4] R5] R6] R7] R8] EbShape] FactE] FactOne] PrimPrefixA] PrimPrefixB] PrimSetup] PrimX] FoldA] LoadFreeA] LoadFreeB] LoadFreeSetup] MapAOk] MapBOk] RenamedPrefixA] RenamedPrefixB] RenamedSetup] RenamedA] InjectiveA] RelB] InjectiveB] FreshIB] BscopeOk] ValuesA] IndexA] BoundsA] LinkInduction] SkeletonF] L1] L2] L3] L4] L5] L6] OutIndex] NonEmpty] PosOk] Pairwise] TLinksOk] AViewsOk].
  apply Z.leb_le in R1, R3; apply Z.ltb_lt in R2, R4, R5, R7, R8; apply Z.eqb_eq in R6.
  apply affine_eqb_sound in EbShape.
  apply gf_affineb_sound in FactE, FactOne, OutIndex.
  apply nat_list_eqb_spec in LoadFreeA, LoadFreeB, LoadFreeSetup, SkeletonF.
  apply renamed_primitivesb_sound in RenamedPrefixA, RenamedSetup.
  apply renamed_foldsb_sound in RenamedA.
  apply scoped_injectiveb_sound in InjectiveA, InjectiveB.
  apply gf_regionb_sound in RelB.
  apply Bool.negb_true_iff in FreshIB, NonEmpty.
  apply memb_sound in IndexA.
  apply Nat.eqb_eq in LinkInduction.
  apply literal_isb_sound in L1, L2, L3, L4, L5, L6.
  set (A := sgp_A plan) in *; set (B := sgp_B plan) in *; set (F := sgp_F plan) in *.
  set (sigma := rename_of (sgp_sigma plan)) in *; set (rho := rename_of (sgp_rho plan)) in *.
  set (liveA := sgp_liveA plan) in *; set (liveB := sgp_liveB plan) in *; set (bscope := sgp_bscope plan) in *.
  set (tpos := sgp_tpos plan) in *; set (tlinks := sgp_tlinks plan) in *; set (ps := gp_stores A) in *.
  set (zS := affine_row eb) in *.
  set (Tv := group_tv tlinks) in *; set (target := group_target tlinks ps sigma) in *.
  set (Lv := group_lv (map fst paramsB) (length (map fst paramsA)) sepAB tpos) in *.
  set (Sv := fun v => Lv v && memb v (region_store_views (elementwise_body B))) in *.
  cbn [map] in SkeletonF; injection SkeletonF as E1 E2 E3 E4 E5 E6 E7 E8.
  unfold group_counts in Counts.
  destruct (fixed_value (map fst paramsA) (affine_prefix_facts [] (gp_prefix A)) fixedA (gp_upper A)) as [zR'|] eqn:FR;
    [|discriminate].
  destruct (literal_of (affine_prefix_facts [] (gp_prefix A)) (gp_cupper A)) as [zP'|] eqn:FP; [|discriminate].
  destruct (fixed_value (map fst paramsB) (affine_prefix_facts [] (elementwise_prefix B)) fixedB (elementwise_upper B))
    as [zN'|] eqn:FN; [|discriminate].
  injection Counts as -> -> ->.
  set (EA0 := argument_environment argumentsA); set (EB0 := argument_environment argumentsB);
    set (EF0 := argument_environment argumentsF).
  pose proof (attach_length _ _ _ AttachA) as LengthA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkAF IdsA IdsF AttachA AttachF MapAOk) as ParamsA.
  pose proof (param_map_okb_sound _ _ _ _ _ _ _ _ _ LinkBF IdsB IdsF AttachB AttachF MapBOk) as ParamsB.
  destruct (group_t_views _ _ _ _ _ _ _ _ _ IdsA AttachA ContractA PosOk) as [Tl [TViews TArgs]].
  assert (TArgView : Forall2 (fun pT bd => argument_view argsA pT = Some (snd bd)) tpos Tl).
  { eapply Forall2_impl; [|exact TArgs]; intros pT bd [_ H]; exact H. }
  exists Tl; split; [exact TArgView|].
  assert (TDistinct : NoDup (t_allocs Tl)) by exact (pairwise_sep_nodup _ _ _ _ _ SepAB TArgView Pairwise).
  assert (HasT : exists pT, In pT tpos).
  { pose proof (Forall2_length TArgView) as La; pose proof (Forall2_length TViews) as Lb.
    apply Nat.eqb_neq in NonEmpty; clearbody tpos.
    destruct tpos as [|pT tr]; [cbn in La; lia|exists pT; left; reflexivity]. }
  (* [B]'s views outside the intermediates *)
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
        assert (Hst : In v (region_store_views (elementwise_body B))).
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
  assert (TvMap : forall v, Tv v = true -> exists n p bd, nth_error ps n = Some p /\ nth_error Tl n = Some bd /\
     EB0 v = Some (fst bd) /\ target v = sigma (snd p)).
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
    destruct (Forall2_nth_right _ _ _ _ _ _ _ TViews Nb) as [p [Np [EpA _]]].
    destruct (attach_lookup _ _ _ _ _ IdsB AttachB Eq) as [b [Vb Eb]].
    rewrite <- (Linked _ _ TLinksOk), VbT in Vb; injection Vb as <-.
    exists n, p, bd; split; [exact Np|split; [exact Nb|split; [exact Eb|]]].
    unfold target, group_target; rewrite Ef, Np; reflexivity. }
  assert (Unbound : forall id, In id bscope -> EB0 id = None).
  { intros id Hin; rewrite forallb_forall in BscopeOk; specialize (BscopeOk id Hin).
    repeat rewrite andb_true_iff in BscopeOk; destruct BscopeOk as [[_ _] NotB].
    apply Bool.negb_true_iff in NotB; apply lookup_argument_absent.
    destruct (attach_arguments_exact _ _ _ AttachB) as [Sig _].
    unfold argument_ids; replace (map argument_identity argumentsB) with (map fst paramsB).
    - intro H; apply memb_complete in H; congruence.
    - rewrite <- Sig; unfold argument_signature; rewrite map_map; reflexivity. }
  assert (BscopeFresh : forall id, In id bscope -> id <> elementwise_induction B /\
     ~ In id (fusion_result_ids (elementwise_prefix B))).
  { intros id Hin; rewrite forallb_forall in BscopeOk; specialize (BscopeOk id Hin).
    repeat rewrite andb_true_iff in BscopeOk; destruct BscopeOk as [[NI NR] _].
    apply Bool.negb_true_iff in NI, NR; split.
    - intro E; subst id; rewrite Nat.eqb_refl in NI; discriminate.
    - intro H; apply memb_complete in H; congruence. }
  assert (FreshIB' : ~ In (elementwise_induction B) (fusion_result_ids (elementwise_prefix B) ++ liveB))
    by (intro H; apply memb_complete in H; congruence).
  assert (ValuesA' : Forall (fun p => In (snd p)
     ((((liveA ++ fusion_result_ids (gp_prefix A)) ++ gp_row A :: fusion_result_ids (gp_setup A)) ++ [gp_column A]) ++ fusion_result_ids (gp_body A))) ps).
  { apply Forall_forall; intros p Hp; rewrite forallb_forall in ValuesA; apply memb_sound; exact (ValuesA p Hp). }
  assert (BoundsA' : Forall (fun id => In id (liveA ++ fusion_result_ids (gp_prefix A)))
    [gp_lower A; gp_upper A; gp_step A; gp_clower A; gp_cupper A; gp_cstep A]).
  { apply Forall_forall; intros id M; rewrite forallb_forall in BoundsA; apply memb_sound; exact (BoundsA id M). }
  assert (FactB : affine_lookup (group_factsX sigma rho plan) (gfu_b F) =
    Some {| affine_row := zS; affine_column := 0%Z; affine_constant := 0%Z |}) by (rewrite FactBX, EbShape; reflexivity).
  pose proof (fixed_value_sound _ _ _ _ _ _ _ IdsA AttachA FixedArgsA FR) as FixR.
  pose proof (fixed_value_sound _ _ _ _ _ _ _ IdsB AttachB FixedArgsB FN) as FixN.
  rewrite R6 in FixN.
  pose proof (literal_of_sound _ _ _ FP) as LitP.
  rewrite DescA in RunA; rewrite DescB in RunB.
  rewrite DescF, ShapeP, ShapeI, E1, E2, E3, E4, E5, E6, E7, E8 in RunF.
  exact (group_nest_region iw cfg context Context sigma rho liveA liveB bscope
    (gp_prefix A) (elementwise_prefix B) (sgp_PA plan) (sgp_PB plan) (gp_setup A) (gfu_setup F)
    (gp_body A) (sgp_FA plan) (sgp_X plan) ps (elementwise_body B) (gfu_body F)
    (gp_lower A) (gp_upper A) (gp_step A) (gp_row A) (gp_clower A) (gp_cupper A) (gp_cstep A) (gp_column A)
    (gp_index A) (elementwise_lower B) (elementwise_upper B) (elementwise_step B) (elementwise_induction B)
    (gfu_b F) (gfu_e F) (gfu_one F) (gfu_induction F) Lv Sv Tv target zS
    PrimPrefixA PrimPrefixB PrimSetup PrimX FoldA LoadFreeA LoadFreeB LoadFreeSetup
    RenamedPrefixA RenamedPrefixB RenamedSetup RenamedA InjectiveA RelB InjectiveB FreshIB' BscopeFresh
    ValuesA' IndexA BoundsA' LinkInduction FactB FactE FactOne
    zR zP EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 vA vB vF finalA finalB finalF Tl
    (conj R1 R2) (conj R3 R4) R5 ltac:(rewrite <- R6; exact R7) R8
    L1 L2 L3 L4 L5 L6 FixR LitP FixN OutIndex ParamsA ParamsB TViews TDistinct TvMap LvSpec SvSpec AViews Unbound
    EquivB RunA RunB RunF).
Qed.
