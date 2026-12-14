(** * Computable static certificate and numerical refinement for
    [fp16-reassociated-fma/v1] on serial AWQ 8-nibble FP32 FMA kernels. *)
From Stdlib Require Import Lists.List Lists.ListDec ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeMemory StructuredIR StaticStructured NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Memref FiniteMemory KernelArguments LaunchContext
  NormalizedInvocation SerialInvocation Invocation.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.problem Require Import InputContract BaselineSource FloatingObservation NumericalObservation
  NumericalProfiles ValuePremise.
From Kcert.Analyses.admission Require Import SourceAdmission.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains ReassociatedFmaFp16.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
  LaunchRefinement SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe OwnedStageRepresentation
  NumericalExecutionPass GuardedFP16ExecutionAssembly.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer Context ScopedPrefix MemoryTransport
  TreeSemantics ConstantPrefix SimulationSupport RowSimulation KernelChecks KernelCertificate KernelRelation CallerProjection FmaRefinement
  AwqSyntax AwqContext AwqTermBounds AwqWordExec AwqFoldExec AwqSimulation.
Import ListNotations.
Open Scope Z_scope.

(** ** Integer-W32 constant lookup *)
Definition awq_i32_constant_of (id:nat) (insn:structured_instruction) : option Z :=
  match insn with
  | ScalarInstruction result op [] =>
    if Nat.eqb result id then
      match scalar_instruction op, scalar_result op with
      | Constant c, Integer W32 => Some c
      | _, _ => None end
    else None
  | _ => None end.

Fixpoint awq_i32_constant (insns:list structured_instruction) (id:nat) : option Z :=
  match insns with
  | [] => None
  | insn :: rest =>
    match awq_i32_constant_of id insn with
    | Some c => Some c
    | None => awq_i32_constant rest id end end.

Lemma awq_i32_constant_sound : forall insns id c,
  awq_i32_constant insns id = Some c ->
  exists op, In (ScalarInstruction id op []) insns /\ scalar_instruction op = Constant c /\ scalar_result op = Integer W32.
Proof.
  induction insns as [|insn rest IH];intros id c H;cbn [awq_i32_constant] in H;[discriminate|].
  destruct (awq_i32_constant_of id insn) as [c'|] eqn:Of.
  - inversion H;subst;destruct insn as [r op [|o os]| | | | | | | | | | |];unfold awq_i32_constant_of in Of;try discriminate.
    destruct (Nat.eqb r id) eqn:E;[apply Nat.eqb_eq in E;subst|discriminate].
    destruct (scalar_instruction op) eqn:Op;try discriminate;destruct (scalar_result op) as [w|] eqn:Res;[destruct w;try discriminate|discriminate].
    inversion Of;subst;exists op;split;[left;reflexivity|auto].
  - destruct (IH id c H) as [op [Hin Facts]];exists op;split;[right;exact Hin|exact Facts].
Qed.

Lemma prefix_awq_i32_constant : forall fuel iw cfg ctx insns env mem rem local final id c,
  eval_instruction_prefix fuel iw cfg ctx insns env mem = Returned (rem, (local, final)) ->
  awq_i32_constant insns id = Some c ->
  0 <= c < scalar_modulus iw (Integer W32) /\ local id = Some (ScalarBinding (Bits (Integer W32) c)).
Proof.
  intros fuel iw cfg ctx insns env mem rem local final id c Run Find.
  destruct (awq_i32_constant_sound _ _ _ Find) as [op [Hin [Op Res]]].
  destruct (prefix_instruction_binds _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ _ _ _ Step => scalar_constant_step _ _ _ _ _ _ _ _ _ _ _ _ Op Step) Hin Run) as [Range Bound].
  rewrite Res in Range,Bound;split;[exact Range|].
  rewrite Bound;unfold make_bits,normalize_bits;rewrite Z.mod_small by exact Range;reflexivity.
Qed.

Lemma awq_readonly_prefix_memory : forall insns fuel iw cfg ctx env mem rem local final,
  forallb readonly_primitiveb insns = true ->
  eval_instruction_prefix fuel iw cfg ctx insns env mem = Returned (rem, (local, final)) ->
  final = mem.
Proof.
  induction insns as [|insn rest IH];intros fuel iw cfg ctx env mem rem local final Ro Run.
  - cbn [eval_instruction_prefix] in Run;inversion Run;reflexivity.
  - cbn [forallb] in Ro;apply Bool.andb_true_iff in Ro as [Rhead Rrest].
    cbn [eval_instruction_prefix] in Run.
    destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in Run;try discriminate.
    destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context iw cfg ctx fuel (eval_region_in_context fuel iw cfg ctx) insn env mem)
      as [[e1 m1]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
    pose proof (readonly_primitive_memory _ _ _ _ _ _ _ _ _ _ Rhead Step) as ->.
    eapply IH;[exact Rrest|exact Run].
Qed.

(** ** Half-precision value premise lookup *)
Fixpoint awq_find_half_premise (pos:nat) (premises:list value_premise) : option Z :=
  match premises with
  | [] => None
  | p :: rest => if Nat.eqb (premise_argument p) pos then Some (premise_magnitude_power p) else awq_find_half_premise pos rest end.

Lemma awq_find_half_premise_sound : forall pos premises B,
  awq_find_half_premise pos premises = Some B ->
  In {| premise_argument:=pos; premise_magnitude_power:=B |} premises.
Proof.
  induction premises as [|p rest IH];intros B H;cbn in H;[discriminate|].
  destruct (Nat.eqb (premise_argument p) pos) eqn:E.
  - apply Nat.eqb_eq in E;inversion H;subst;left;destruct p;reflexivity.
  - right;exact (IH B H).
Qed.

(** ** Computable static certificate *)
Section AwqCertificate.
Variable iw:index_width.
Variable params:list parameter.
Variable separations:list (nat * nat).
Variable premises:list value_premise.
Variable s:awq_source_shape.
Variable c:awq_candidate_shape.

Definition awq_roots := awq_prefix s ++ ac_extra c.

Definition awq_serial_constantsb (W:nat) : bool :=
  option_z_is (fma_index_constant (awq_prefix s) (awq_zero_const s)) 0 &&
  option_z_is (fma_index_constant (awq_prefix s) (awq_one_const s)) 1 &&
  option_z_is (fma_index_constant (awq_prefix s) (awq_four_const s)) 4 &&
  option_z_is (fma_index_constant (awq_prefix s) (awq_eight_const s)) 8 &&
  option_z_is (fma_index_constant (awq_prefix s) (awq_sixteen_const s)) 16 &&
  option_z_is (fma_index_constant (awq_prefix s) (awq_weight_width s)) (Z.of_nat W) &&
  option_z_is (fma_f32_constant (awq_prefix s) (awq_initial s)) 0 &&
  option_z_is (fma_f32_constant (awq_prefix s) (awq_neg_one s)) awq_neg_one_word &&
  option_z_is (awq_i32_constant (awq_prefix s) (ef_mask (awq_s_eight s))) 15 &&
  forallb (fun j => option_z_is (awq_i32_constant (awq_prefix s) (nth j (ef_shifts (awq_s_eight s)) 0%nat)) (4 * Z.of_nat j)) (seq 0 8).

Definition awq_lane_okb (chunk_op:nat) (lane:nat) (lf:awq_lane_fold) : bool :=
  Nat.eqb (lf_chunk_operand lf) chunk_op &&
  option_z_is (fma_index_constant awq_roots (lf_lane_k_const lf)) (Z.of_nat lane * 32) &&
  option_z_is (fma_index_constant awq_roots (lf_lane_group_const lf)) (Z.of_nat lane / 4) &&
  option_z_is (awq_i32_constant awq_roots (lf_zero_shift_const lf)) (4 * (Z.of_nat lane / 4)) &&
  option_z_is (awq_i32_constant awq_roots (ef_mask (lf_eight lf))) 15 &&
  forallb (fun j => option_z_is (awq_i32_constant awq_roots (nth j (ef_shifts (lf_eight lf)) 0%nat)) (4 * Z.of_nat j)) (seq 0 8) &&
  Nat.eqb (ef_activation (lf_eight lf)) (ef_activation (awq_s_eight s)) &&
  Nat.eqb (length (ef_dequant (lf_eight lf))) 8%nat &&
  Nat.eqb (length (ef_x (lf_eight lf))) 8%nat.

Definition awq_cand_constantsb (W:nat) : bool :=
  option_z_is (fma_index_constant awq_roots (ac_tile_k_const c)) 1024 &&
  option_z_is (fma_index_constant awq_roots (ac_full_tiles_const c)) (Z.of_nat (W / 128)) &&
  forallb (fun l => awq_lane_okb (ac_chunk_ind c) l
    (nth l (ac_lanes c) (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s)))) (seq 0 32) &&
  forallb (fun l =>
    let lf := nth l (ac_tails c) (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s)) in
    awq_lane_okb (ac_full_tiles_const c) l lf && Nat.eqb (lf_carry_in lf) (nth l (ac_partials c) 0%nat))
    (seq 0 (length (ac_tails c))).

Definition awq_f16_memref_paramb (pos expected:nat) : bool :=
  match nth_error params pos with
  | Some (id, FloatingMemrefType Binary16 _) => Nat.eqb id expected
  | _ => false end.

Definition awq_any_memref_paramb (pos expected:nat) : bool :=
  match nth_error params pos with
  | Some (id, MemrefType _) => Nat.eqb id expected
  | Some (id, FloatingMemrefType _ _) => Nat.eqb id expected
  | _ => false end.

Definition awq_rangesb (W:nat) (Bs Bx:Z) : bool :=
  Z.leb (2^32) (scalar_modulus iw Index) &&
  Nat.ltb 0 W &&
  Nat.eqb (W mod 16) 0%nat &&
  Z.leb (Z.of_nat (8 * W)) 65536 &&
  Z.leb (-24) Bs && Z.leb Bs 16 &&
  Z.leb (-24) Bx && Z.leb Bx 16 &&
  Z.leb (Z.of_nat (8 * W) * 2^(Bs + Bx + 4 + 48)) (32768 * 2^48) &&
  Nat.eqb (length (ac_lanes c)) 32%nat &&
  Nat.eqb (length (ac_tails c)) ((W mod 128) / 4)%nat &&
  Nat.eqb (length (ac_partials c)) 32%nat &&
  Nat.eqb (length (ef_dequant (awq_s_eight s))) 8%nat &&
  Nat.eqb (length (ef_x (awq_s_eight s))) 8%nat &&
  Nat.eqb (ef_acc_in (awq_s_eight s)) (awq_fold_carry s).

Definition awq_ids_belowb (base:nat) : bool :=
  belowb base (loop_induction (awq_row s)) &&
  belowb base (loop_induction (awq_outer s)) &&
  belowb base (loop_lower (awq_row s)) &&
  belowb base (loop_upper (awq_row s)) &&
  belowb base (loop_step (awq_row s)) &&
  belowb base (loop_lower (awq_outer s)) &&
  belowb base (loop_upper (awq_outer s)) &&
  belowb base (loop_step (awq_outer s)) &&
  belowb base (awq_fold_result s) &&
  belowb base (awq_trunc_result s) &&
  belowb base (awq_store_view s) &&
  forallb (belowb base) (awq_store_indices s) &&
  belowb base (awq_weight_base s) &&
  belowb base (awq_zero_base s) &&
  belowb base (awq_scale_base s).

Definition awq_disjoint_idsb : bool :=
  negb (Nat.eqb (awq_store_view s) (awq_fold_result s)) &&
  negb (Nat.eqb (awq_store_view s) (awq_trunc_result s)) &&
  forallb (fun id => negb (Nat.eqb id (awq_fold_result s)) && negb (Nat.eqb id (awq_trunc_result s))) (awq_store_indices s) &&
  negb (Nat.eqb (awq_weight_base s) (awq_word_ind s)) &&
  negb (Nat.eqb (awq_zero_base s) (awq_word_ind s)) &&
  negb (Nat.eqb (awq_scale_base s) (awq_word_ind s)) &&
  negb (Nat.eqb (awq_weight_base s) (awq_fold_carry s)) &&
  negb (Nat.eqb (awq_zero_base s) (awq_fold_carry s)) &&
  negb (Nat.eqb (awq_scale_base s) (awq_fold_carry s)) &&
  forallb (fun id => negb (memberb id (awq_serial_header_defs s))) [awq_weight_base s; awq_zero_base s; awq_scale_base s].

Record awq_kernel_static := {
  aks_base:nat;
  aks_out:nat; aks_qw:nat; aks_qz:nat; aks_sc:nat; aks_act:nat;
  aks_positions:list nat;
  aks_tree:join_tree;
  aks_W:nat; aks_Bs:Z; aks_Bx:Z;
  aks_ch:list nat;
  aks_views := map (fma_parameter_id params) aks_positions;
  aks_Tree: describe_join_tree (awq_final_lane_ids c) (awq_fold_result s) (ac_tree c) = Some aks_tree;
  aks_FinalNodup: NoDup (awq_final_lane_ids c);
  aks_ParamsNodup: NoDup (map fst params);
  aks_Rebind: awq_insns_rebind_ok [awq_fold_carry s] (fst (fst (fma_region_spine (render_awq_serial_word_body s)))) = Some aks_ch;
  aks_SetupScoped: scoped_prefix (fun id => (id < aks_base)%nat) (fun id => id) (awq_row_setup s) (awq_row_setup s);
  aks_OuterScoped: scoped_prefix (fun id => (id < aks_base)%nat) (fun id => id) (awq_outer_setup s) (awq_outer_setup s);
  aks_PostLt: forallb (awq_insn_lt aks_base) (awq_row_post_after_trunc s) = true;
  aks_PostAvoids: forallb (awq_insn_avoids [awq_fold_result s; awq_trunc_result s]) (awq_row_post_after_trunc s) = true;
  aks_Transport: forallb (transport_instructionb aks_views) (awq_row_setup s ++ awq_row_post_after_trunc s ++ awq_outer_setup s) = true;
  aks_PrefixRo: forallb readonly_primitiveb (awq_prefix s) = true;
  aks_ExtraRo: forallb readonly_primitiveb (ac_extra c) = true;
  aks_ExtraFresh: forallb (fun id => negb (belowb aks_base id)) (runtime_prefix_result_ids (ac_extra c)) = true;
  aks_ViewsIn: memberb (awq_qweight s) aks_views = true /\ memberb (awq_qzeros s) aks_views = true /\
               memberb (awq_scales s) aks_views = true /\ memberb (ef_activation (awq_s_eight s)) aks_views = true;
  aks_OutParam: awq_f16_memref_paramb aks_out (awq_store_view s) = true;
  aks_QwParam: awq_any_memref_paramb aks_qw (awq_qweight s) = true;
  aks_QzParam: awq_any_memref_paramb aks_qz (awq_qzeros s) = true;
  aks_ScParam: awq_f16_memref_paramb aks_sc (awq_scales s) = true;
  aks_ActParam: awq_f16_memref_paramb aks_act (ef_activation (awq_s_eight s)) = true;
  aks_ScPrem: awq_find_half_premise aks_sc premises = Some aks_Bs;
  aks_ActPrem: awq_find_half_premise aks_act premises = Some aks_Bx;
  aks_Positions: forallb (fma_separated_position params separations aks_out) aks_positions = true;
  aks_SerialConsts: awq_serial_constantsb aks_W = true;
  aks_CandConsts: awq_cand_constantsb aks_W = true;
  aks_Ranges: awq_rangesb aks_W aks_Bs aks_Bx = true;
  aks_IdsBelow: awq_ids_belowb aks_base = true;
  aks_Disjoint: awq_disjoint_idsb = true
}.

Definition certify_awq_kernel : option awq_kernel_static.
Proof.
  destruct (describe_join_tree (awq_final_lane_ids c) (awq_fold_result s) (ac_tree c)) as [tree|] eqn:Tree;[|exact None].
  destruct (NoDup_dec Nat.eq_dec (awq_final_lane_ids c)) as [FinalNodup|];[|exact None].
  destruct (NoDup_dec Nat.eq_dec (map fst params)) as [ParamsNodup|];[|exact None].
  destruct (awq_insns_rebind_ok [awq_fold_carry s] (fst (fst (fma_region_spine (render_awq_serial_word_body s))))) as [ch|] eqn:Rebind;[|exact None].
  destruct (fma_find_position (awq_store_view s) params) as [out|];[|exact None].
  destruct (fma_find_position (awq_qweight s) params) as [qw|];[|exact None].
  destruct (fma_find_position (awq_qzeros s) params) as [qz|];[|exact None].
  destruct (fma_find_position (awq_scales s) params) as [sc|];[|exact None].
  destruct (fma_find_position (ef_activation (awq_s_eight s)) params) as [act|];[|exact None].
  destruct (awq_find_half_premise sc premises) as [Bs|] eqn:ScPrem;[|exact None].
  destruct (awq_find_half_premise act premises) as [Bx|] eqn:ActPrem;[|exact None].
  destruct (fma_index_constant (awq_prefix s) (awq_weight_width s)) as [Wz|];[|exact None].
  pose (W := Z.to_nat Wz).
  pose (base := fma_minimum (runtime_prefix_result_ids (ac_extra c))).
  pose (positions := filter (fun pos => fma_separated_position params separations out pos && negb (Nat.eqb pos out)) (seq 0 (length params))).
  destruct (certify_scoped_below base (awq_row_setup s)) as [SetupScoped|];[|exact None].
  destruct (certify_scoped_below base (awq_outer_setup s)) as [OuterScoped|];[|exact None].
  destruct (forallb (awq_insn_lt base) (awq_row_post_after_trunc s)) eqn:PostLt;[|exact None].
  destruct (forallb (awq_insn_avoids [awq_fold_result s; awq_trunc_result s]) (awq_row_post_after_trunc s)) eqn:PostAvoids;[|exact None].
  destruct (forallb (transport_instructionb (map (fma_parameter_id params) positions))
    (awq_row_setup s ++ awq_row_post_after_trunc s ++ awq_outer_setup s)) eqn:Transport;[|exact None].
  destruct (forallb readonly_primitiveb (awq_prefix s)) eqn:PrefixRo;[|exact None].
  destruct (forallb readonly_primitiveb (ac_extra c)) eqn:ExtraRo;[|exact None].
  destruct (forallb (fun id => negb (belowb base id)) (runtime_prefix_result_ids (ac_extra c))) eqn:ExtraFresh;[|exact None].
  destruct (memberb (awq_qweight s) (map (fma_parameter_id params) positions)) eqn:Vw;[|exact None].
  destruct (memberb (awq_qzeros s) (map (fma_parameter_id params) positions)) eqn:Vz;[|exact None].
  destruct (memberb (awq_scales s) (map (fma_parameter_id params) positions)) eqn:Vs;[|exact None].
  destruct (memberb (ef_activation (awq_s_eight s)) (map (fma_parameter_id params) positions)) eqn:Va;[|exact None].
  destruct (awq_f16_memref_paramb out (awq_store_view s)) eqn:OutP;[|exact None].
  destruct (awq_any_memref_paramb qw (awq_qweight s)) eqn:QwP;[|exact None].
  destruct (awq_any_memref_paramb qz (awq_qzeros s)) eqn:QzP;[|exact None].
  destruct (awq_f16_memref_paramb sc (awq_scales s)) eqn:ScP;[|exact None].
  destruct (awq_f16_memref_paramb act (ef_activation (awq_s_eight s))) eqn:ActP;[|exact None].
  destruct (forallb (fma_separated_position params separations out) positions) eqn:Positions;[|exact None].
  destruct (awq_serial_constantsb W) eqn:SerialConsts;[|exact None].
  destruct (awq_cand_constantsb W) eqn:CandConsts;[|exact None].
  destruct (awq_rangesb W Bs Bx) eqn:Ranges;[|exact None].
  destruct (awq_ids_belowb base) eqn:IdsBelow;[|exact None].
  destruct awq_disjoint_idsb eqn:Disjoint;[|exact None].
  exact (Some {|
    aks_base:=base; aks_out:=out; aks_qw:=qw; aks_qz:=qz; aks_sc:=sc; aks_act:=act;
    aks_positions:=positions; aks_tree:=tree; aks_W:=W; aks_Bs:=Bs; aks_Bx:=Bx; aks_ch:=ch;
    aks_Tree:=Tree; aks_FinalNodup:=FinalNodup; aks_ParamsNodup:=ParamsNodup; aks_Rebind:=Rebind;
    aks_SetupScoped:=SetupScoped; aks_OuterScoped:=OuterScoped; aks_PostLt:=PostLt; aks_PostAvoids:=PostAvoids;
    aks_Transport:=Transport; aks_PrefixRo:=PrefixRo; aks_ExtraRo:=ExtraRo; aks_ExtraFresh:=ExtraFresh;
    aks_ViewsIn:=conj Vw (conj Vz (conj Vs Va));
    aks_OutParam:=OutP; aks_QwParam:=QwP; aks_QzParam:=QzP; aks_ScParam:=ScP; aks_ActParam:=ActP;
    aks_ScPrem:=ScPrem; aks_ActPrem:=ActPrem; aks_Positions:=Positions;
    aks_SerialConsts:=SerialConsts; aks_CandConsts:=CandConsts; aks_Ranges:=Ranges;
    aks_IdsBelow:=IdsBelow; aks_Disjoint:=Disjoint |}).
Defined.
End AwqCertificate.

(** ** Helper lemmas for parameter decoding *)
Lemma awq_f16_memref_paramb_sound : forall params pos expected,
  awq_f16_memref_paramb params pos expected = true ->
  exists cs, nth_error params pos = Some (expected, FloatingMemrefType Binary16 cs).
Proof.
  intros params pos expected H;unfold awq_f16_memref_paramb in H.
  destruct (nth_error params pos) as [[id [| | |[| | | | ] cs]]|];try discriminate.
  apply Nat.eqb_eq in H;subst;eexists;reflexivity.
Qed.

Lemma awq_any_memref_paramb_sound : forall params pos expected,
  awq_any_memref_paramb params pos expected = true ->
  exists ty, nth_error params pos = Some (expected, ty) /\
    (exists cs, ty = MemrefType cs \/ exists fmt, ty = FloatingMemrefType fmt cs).
Proof.
  intros params pos expected H;unfold awq_any_memref_paramb in H.
  destruct (nth_error params pos) as [[id [|cs| |fmt cs]]|];try discriminate;
    (apply Nat.eqb_eq in H;subst;eexists;split;[reflexivity|exists cs;eauto]).
Qed.

Lemma awq_memberb_true : forall x l, memberb x l = true -> In x l.
Proof.
  intros x l H;apply existsb_exists in H as [y [Hy He]];apply Nat.eqb_eq in He;subst;exact Hy.
Qed.

(** ** Soundness of [awq_kernel_static] -> [numerical_execution_refines] *)
Section AwqRefinementProof.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
  (session_schema _ session) (session_admission _ session).
Variable initialized:compiled_awq_initialization target session bound policy.
Let before := session_admission _ session.
Let s := awq_initialized_shape initialized.
Let before_kernel := serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before).
Variable next:normalized_module.
Variable after:checked_serial_source target next (session_selector _ session) (session_schema _ session).
Let after_kernel := serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after).
Hypothesis Parameters : decoded_function_parameters before_kernel = decoded_function_parameters after_kernel.
Variable c:awq_candidate_shape.
Hypothesis Described : describe_awq_candidate s (decoded_body (decoded_function_region after_kernel)) = Some c.
Variable cert:awq_kernel_static (source_contract_index target) (decoded_function_parameters before_kernel)
  (contract_separations (session_schema _ session)) (awq_initialized_premises initialized) s c.

Theorem awq_certified_refines :
  numerical_execution_refines (source_context_premise (initialized_awq_context initialized))
    (source_context_order (initialized_awq_context initialized))
    (source_context_slots (initialized_awq_context initialized))
    (original_selected_limit_budget (initialized_awq_context initialized))
    _ _ _ _ _ (ExistingExecutionStage (SerialSourceStage before)) (ExistingExecutionStage (SerialSourceStage after)).
Proof.
  intros input actual Callers Premise Outcome.
  destruct Callers as [values [entries [-> [Contract Globals]]]].
  cbn [execution_stage_outcome] in Outcome.
  cbn [initialized_awq_context awq_numerical_context source_context_premise] in Premise.
  unfold awq_context_premise in Premise;cbn [input_values input_caller serial_input] in Premise.
  assert (AfterContract:decoded_input_contract target after_kernel (session_schema _ session) (serial_input values entries)).
  { unfold decoded_input_contract in *;fold after_kernel;rewrite <-Parameters;exact Contract. }
  destruct (serial_source_prepared_unbound _ _ _ _ after _ _ AfterContract Globals) as [prepared [arguments [_ [AfterArguments _]]]].
  assert (BeforeArguments:attach_arguments (decoded_function_parameters before_kernel) values = Returned arguments)
    by (rewrite Parameters;exact AfterArguments).
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ after)) as [_ [_ [_ [_ [_ [_ [_ [_ [AfterLaunch _]]]]]]]]].
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ before)) as [_ [_ [_ [_ [_ [_ [_ [_ [BeforeLaunch _]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ after))
    _ _ _ _ AfterContract AfterArguments (serial_execution_context_checked _ AfterLaunch)) as [candidate_final [CandidateRun _]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))
    _ _ _ _ Contract BeforeArguments (serial_execution_context_checked _ BeforeLaunch)) as [original_final [OriginalRun _]].
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ after _ _ _ _ _ _ AfterContract Globals AfterArguments CandidateRun Outcome)
    as CandidateMemory.
  destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage before) (serial_input values entries)
    ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [source_memory Source].
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ before _ _ _ _ _ _ Contract Globals BeforeArguments OriginalRun Source)
    as SourceMemory.
  (* Unpack certificate *)
  destruct cert as [base out qw qz sc act positions tree W Bs Bx ch views_f
    Tree FinalNodup ParamsNodup Rebind SetupScoped OuterScoped PostLt PostAvoids Transport
    PrefixRo ExtraRo ExtraFresh [Vw [Vz [Vs Va]]] OutP QwP QzP ScP ActP ScPrem ActPrem
    Positions SerialConsts CandConsts Ranges IdsBelow Disjoint].
  cbn [aks_views] in *.
  set (views := map (fma_parameter_id (decoded_function_parameters before_kernel)) positions) in *.
  set (iw := source_contract_index target) in *.
  set (cfg := source_contract_memory target) in *.
  set (ctx := fma_serial_context target) in *.
  pose proof (serial_execution_context_checked _ BeforeLaunch) as Hctx.
  pose proof (describe_awq_source_sound _ _ (awq_initialized_described initialized)) as SourceBody;fold s in SourceBody.
  assert (OriginalRun':eval_region_in_context (fma_source_fuel target session) iw cfg ctx ReturnExit [] (render_awq_source s)
    (argument_environment arguments) (listed_memory entries) = Returned ([], original_final))
    by (rewrite <-SourceBody;exact OriginalRun).
  pose proof (describe_awq_candidate_sound _ _ _ Described) as CandidateBody.
  assert (CandidateRun':exists cand_fuel, eval_region_in_context cand_fuel iw cfg ctx ReturnExit [] (render_awq_candidate s c)
    (argument_environment arguments) (listed_memory entries) = Returned ([], candidate_final))
    by (eexists;rewrite <-CandidateBody;exact CandidateRun).
  destruct CandidateRun' as [cand_fuel CandidateRun'].
  destruct Contract as [Typing [_ [_ [Callers [_ [_ Separations]]]]]].
  (* Extract memref arguments: out_v, qw_b, qz_b, sc_v, act_v *)
  destruct (awq_f16_memref_paramb_sound _ _ _ OutP) as [cs_out OutParam].
  destruct (attached_parameter_binding _ values arguments BeforeArguments ParamsNodup out _ _ OutParam)
    as [out_val [OutVal OutBind]].
  pose proof (typed_parameter_binding _ _ _ out _ _ Typing (map_nth_error snd _ _ OutParam) OutVal) as OutTyped.
  destruct out_val as [| |[|]|out_fmt out_v];cbn in OutTyped;try discriminate;destruct out_fmt;try discriminate.
  set (excluded := view_allocation out_v).
  assert (Listed:caller_listedb (serial_input values entries) excluded = true).
  { rewrite Forall_forall in Callers;pose proof (Callers _ (nth_error_In _ _ OutVal)) as [_ [_ [alloc [Present _]]]].
    exact (lookup_allocation_listed _ _ _ Present). }
  destruct (awq_any_memref_paramb_sound _ _ _ QwP) as [ty_qw [QwParam [cs_qw Hty_qw]]].
  destruct (attached_parameter_binding _ values arguments BeforeArguments ParamsNodup qw _ _ QwParam)
    as [qw_b [QwVal QwBind]].
  pose proof (typed_parameter_binding _ _ _ qw _ _ Typing (map_nth_error snd _ _ QwParam) QwVal) as QwTyped.
  assert (Eqw:lookup_runtime_view (argument_environment arguments) (awq_qweight s) = Returned qw_b).
  { unfold lookup_runtime_view;rewrite QwBind;destruct Hty_qw as [->|[fmt ->]];destruct qw_b;cbn in QwTyped;try discriminate;reflexivity. }
  destruct (awq_any_memref_paramb_sound _ _ _ QzP) as [ty_qz [QzParam [cs_qz Hty_qz]]].
  destruct (attached_parameter_binding _ values arguments BeforeArguments ParamsNodup qz _ _ QzParam)
    as [qz_b [QzVal QzBind]].
  pose proof (typed_parameter_binding _ _ _ qz _ _ Typing (map_nth_error snd _ _ QzParam) QzVal) as QzTyped.
  assert (Eqz:lookup_runtime_view (argument_environment arguments) (awq_qzeros s) = Returned qz_b).
  { unfold lookup_runtime_view;rewrite QzBind;destruct Hty_qz as [->|[fmt ->]];destruct qz_b;cbn in QzTyped;try discriminate;reflexivity. }
  destruct (awq_f16_memref_paramb_sound _ _ _ ScP) as [cs_sc ScParam].
  destruct (attached_parameter_binding _ values arguments BeforeArguments ParamsNodup sc _ _ ScParam)
    as [sc_val [ScVal ScBind]].
  pose proof (typed_parameter_binding _ _ _ sc _ _ Typing (map_nth_error snd _ _ ScParam) ScVal) as ScTyped.
  destruct sc_val as [| |[|]|sc_fmt sc_v];cbn in ScTyped;try discriminate;destruct sc_fmt;try discriminate.
  assert (Esc:lookup_runtime_view (argument_environment arguments) (awq_scales s) = Returned (FloatingMemrefBinding Binary16 sc_v))
    by (unfold lookup_runtime_view;rewrite ScBind;reflexivity).
  destruct (awq_f16_memref_paramb_sound _ _ _ ActP) as [cs_act ActParam].
  destruct (attached_parameter_binding _ values arguments BeforeArguments ParamsNodup act _ _ ActParam)
    as [act_val [ActVal ActBind]].
  pose proof (typed_parameter_binding _ _ _ act _ _ Typing (map_nth_error snd _ _ ActParam) ActVal) as ActTyped.
  destruct act_val as [| |[|]|act_fmt act_v];cbn in ActTyped;try discriminate;destruct act_fmt;try discriminate.
  assert (Eact:lookup_runtime_view (argument_environment arguments) (ef_activation (awq_s_eight s)) = Returned (FloatingMemrefBinding Binary16 act_v))
    by (unfold lookup_runtime_view;rewrite ActBind;reflexivity).
  (* Extract half value premises for scales and activation *)
  assert (Hprem_sc:forall idx raw, half_premise_word iw cfg (execution_access_context ctx) (listed_memory entries) sc_v idx = Some raw ->
    half_value_premise_wordb Bs raw = true).
  { pose proof (awq_find_half_premise_sound _ _ _ ScPrem) as Hin.
    unfold half_value_premises_valid in Premise;rewrite Forall_forall in Premise;destruct (Premise _ Hin) as [v [Hv Hvalid]].
    cbn [premise_argument premise_magnitude_power] in Hv,Hvalid;unfold argument_view in Hv;rewrite ScVal in Hv;injection Hv as <-;exact Hvalid. }
  assert (Hprem_act:forall idx raw, half_premise_word iw cfg (execution_access_context ctx) (listed_memory entries) act_v idx = Some raw ->
    half_value_premise_wordb Bx raw = true).
  { pose proof (awq_find_half_premise_sound _ _ _ ActPrem) as Hin.
    unfold half_value_premises_valid in Premise;rewrite Forall_forall in Premise;destruct (Premise _ Hin) as [v [Hv Hvalid]].
    cbn [premise_argument premise_magnitude_power] in Hv,Hvalid;unfold argument_view in Hv;rewrite ActVal in Hv;injection Hv as <-;exact Hvalid. }
  (* views_avoid excluded views *)
  assert (Avoid:views_avoid excluded views (argument_environment arguments)).
  { intros id Inside;unfold views in Inside;apply in_map_iff in Inside as [pos [<- Pos]].
    pose proof (forallb_member _ _ _ Positions Pos) as Sep.
    unfold fma_separated_position in Sep;apply Bool.andb_true_iff in Sep as [Range Pair].
    apply Nat.ltb_lt in Range;apply existsb_exists in Pair as [[first second] [PairIn PairEq]].
    cbn in PairEq;apply Bool.andb_true_iff in PairEq as [First Second];apply Nat.eqb_eq in First,Second;subst first second.
    destruct (nth_error (decoded_function_parameters before_kernel) pos) as [[id ty]|] eqn:Nth;
      [|apply nth_error_None in Nth;exfalso;apply (Nat.lt_irrefl pos);eapply Nat.lt_le_trans;[exact Range|exact Nth]].
    assert (Id:fma_parameter_id (decoded_function_parameters before_kernel) pos = id)
      by (unfold fma_parameter_id;rewrite (nth_error_nth _ _ _ Nth);reflexivity).
    rewrite Id.
    destruct (attached_parameter_binding _ values arguments BeforeArguments ParamsNodup pos _ _ Nth) as [val [Val Bind]].
    exists val;split;[exact Bind|].
    rewrite Forall_forall in Separations;destruct (Separations _ PairIn) as [left [right [Left [Right Diff]]]].
    cbn [fst snd input_values serial_input] in Left,Right;unfold argument_view in Left,Right;rewrite OutVal in Right;injection Right as <-.
    intros view View;rewrite Val in Left.
    destruct val;cbn in View,Left;try discriminate;injection View as <-;injection Left as <-;unfold excluded;exact Diff. }
  (* Build awq_sim_params *)
  apply forallb_app_split in Transport as [SetupTr Transport].
  apply forallb_app_split in Transport as [PostTr OuterTr].
  assert (Hsp:awq_sim_params iw s c base excluded views tree W Bs Bx).
  { unfold awq_rangesb in Ranges;repeat rewrite Bool.andb_true_iff in Ranges.
    destruct Ranges as [[[[[[[[[[[[[[Hiw HWpos] HWmod] HWbnd] HBs1] HBs2] HBx1] HBx2] Hcap] Hlanes] Htails] Hparts] Hldq] Hlx] Hacc].
    apply Z.leb_le in Hiw,HWbnd,HBs1,HBs2,HBx1,HBx2,Hcap;apply Nat.ltb_lt in HWpos;apply Nat.eqb_eq in HWmod,Hlanes,Htails,Hparts,Hldq,Hlx,Hacc.
    unfold awq_ids_belowb in IdsBelow;repeat rewrite Bool.andb_true_iff in IdsBelow.
    destruct IdsBelow as [[[[[[[[[[[[[[I1 I2] I3] I4] I5] I6] I7] I8] I9] I10] I11] I12] I13] I14] I15].
    unfold belowb in *;apply Nat.ltb_lt in I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I13,I14,I15.
    unfold awq_disjoint_idsb in Disjoint;repeat rewrite Bool.andb_true_iff in Disjoint.
    destruct Disjoint as [[[[[[[[[D1 D2] D3] D4] D5] D6] D7] D8] D9] D10].
    apply Bool.negb_true_iff in D1,D2,D4,D5,D6,D7,D8,D9;apply Nat.eqb_neq in D1,D2,D4,D5,D6,D7,D8,D9.
    constructor;try assumption;try (split;assumption);try (split;[assumption|split;assumption]);try lia.
    - exists ch;exact Rebind.
    - apply awq_memberb_true;exact Vw.
    - apply awq_memberb_true;exact Vz.
    - apply awq_memberb_true;exact Vs.
    - apply awq_memberb_true;exact Va.
    - apply Forall_forall;intros id Hin;apply Nat.ltb_lt;exact (forallb_member _ _ _ I12 Hin).
    - apply Forall_forall;intros id Hin;pose proof (forallb_member _ _ _ D3 Hin) as H;
        apply Bool.andb_true_iff in H as [H1 H2];apply Bool.negb_true_iff in H1,H2;apply Nat.eqb_neq in H1,H2;split;assumption.
    - intros id Hin;pose proof (forallb_member _ _ _ D10 Hin) as H;apply Bool.negb_true_iff in H;exact (memberb_false _ _ H). }
  (* Prefix constants & readonly/freshness lemma *)
  assert (Hpre:forall fuel rem local final,
    eval_instruction_prefix fuel iw cfg ctx (awq_prefix s ++ ac_extra c) (argument_environment arguments) (listed_memory entries) =
      Returned (rem, (local, final)) ->
    final = listed_memory entries /\ awq_root_constants iw s c W local /\
    forall pre_rem pre_loc pre_fin,
      eval_instruction_prefix fuel iw cfg ctx (awq_prefix s) (argument_environment arguments) (listed_memory entries) =
        Returned (pre_rem, (pre_loc, pre_fin)) ->
      pre_fin = listed_memory entries /\ (forall id, (id < base)%nat -> local id = pre_loc id) /\ awq_serial_constants iw s W pre_loc).
  { intros fuel rem local final RunAll.
    destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ RunAll) as [rem1 [loc1 [fin1 [RunPre RunExt]]]].
    pose proof (awq_readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ PrefixRo RunPre) as ->.
    pose proof (awq_readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ ExtraRo RunExt) as ->.
    assert (Hser:awq_serial_constants iw s W loc1).
    { unfold awq_serial_constantsb in SerialConsts;repeat rewrite Bool.andb_true_iff in SerialConsts.
      destruct SerialConsts as [[[[[[[[[C0 C1] C4] C8] C16] CW] Cinit] Cneg] Cmask] Cshifts].
      constructor.
      - exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre (option_z_is_sound _ _ C0))).
      - exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre (option_z_is_sound _ _ C1))).
      - exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre (option_z_is_sound _ _ C4))).
      - exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre (option_z_is_sound _ _ C8))).
      - exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre (option_z_is_sound _ _ C16))).
      - exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre (option_z_is_sound _ _ CW))).
      - exact (proj2 (prefix_fma_f32_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre (option_z_is_sound _ _ Cinit))).
      - exact (proj2 (prefix_fma_f32_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre (option_z_is_sound _ _ Cneg))).
      - exact (proj2 (prefix_awq_i32_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre (option_z_is_sound _ _ Cmask))).
      - intros j Hj;exact (proj2 (prefix_awq_i32_constant _ _ _ _ _ _ _ _ _ _ _ _ RunPre
          (option_z_is_sound _ _ (forallb_member _ _ j Cshifts ltac:(apply in_seq;lia))))). }
    assert (Hpres:existing_bindings_preserved loc1 local)
      by (intros ? ? H;eapply instruction_prefix_preserves_existing;[exact RunExt|exact H]).
    assert (Hlane_ok:forall chunk_op l lf, awq_lane_okb s c chunk_op l lf = true -> awq_lane_ok s local chunk_op l lf).
    { intros chunk_op l lf Hok;unfold awq_lane_okb in Hok;repeat rewrite Bool.andb_true_iff in Hok.
      destruct Hok as [[[[[[[[Lch Llk] Llg] Lzs] Lmask] Lshifts] Lact] Ldq] Lx].
      apply Nat.eqb_eq in Lch,Lact,Ldq,Lx.
      constructor;try assumption.
      - exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunAll (option_z_is_sound _ _ Llk))).
      - exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunAll (option_z_is_sound _ _ Llg))).
      - exact (proj2 (prefix_awq_i32_constant _ _ _ _ _ _ _ _ _ _ _ _ RunAll (option_z_is_sound _ _ Lzs))).
      - exact (proj2 (prefix_awq_i32_constant _ _ _ _ _ _ _ _ _ _ _ _ RunAll (option_z_is_sound _ _ Lmask))).
      - intros j Hj;exact (proj2 (prefix_awq_i32_constant _ _ _ _ _ _ _ _ _ _ _ _ RunAll
          (option_z_is_sound _ _ (forallb_member _ _ j Lshifts ltac:(apply in_seq;lia))))). }
    split;[reflexivity|split].
    - unfold awq_cand_constantsb in CandConsts;repeat rewrite Bool.andb_true_iff in CandConsts.
      destruct CandConsts as [[[Ctk Cft] Clanes] Ctails].
      destruct Hser;constructor;try (apply Hpres;assumption).
      + intros j Hj;apply Hpres;auto.
      + exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunAll (option_z_is_sound _ _ Ctk))).
      + exact (proj2 (prefix_fma_index_constant _ _ _ _ _ _ _ _ _ _ _ _ RunAll (option_z_is_sound _ _ Cft))).
      + intros l Hl;apply Hlane_ok;exact (forallb_member _ _ l Clanes ltac:(apply in_seq;lia)).
      + intros l Hl;pose proof (forallb_member _ _ l Ctails ltac:(apply in_seq;lia)) as Ht;
          apply Bool.andb_true_iff in Ht as [Ht1 Ht2];apply Nat.eqb_eq in Ht2;split;[apply Hlane_ok;exact Ht1|exact Ht2].
    - intros pre_rem pre_loc pre_fin RunPre'.
      rewrite RunPre in RunPre';inversion RunPre';subst pre_rem pre_loc pre_fin.
      split;[reflexivity|split;[|exact Hser]].
      intros id Hid;eapply actual_prefix_outside_results;[exact RunExt|].
      intros Hin;pose proof (forallb_member _ _ _ ExtraFresh Hin) as Hc.
      apply Bool.negb_true_iff in Hc;unfold belowb in Hc;apply Nat.ltb_ge in Hc;lia. }
  (* Apply awq_kernel_step *)
  destruct (awq_kernel_step iw cfg ctx s c base excluded views tree W Bs Bx
    (argument_environment arguments) (listed_memory entries)
    (fma_source_fuel target session) cand_fuel (fma_source_fuel target session)
    [] original_final [] candidate_final qw_b qz_b sc_v act_v out_v
    Hsp Hctx (Nat.le_refl _) Avoid Eqw Eqz Esc Eact OutBind eq_refl Hprem_sc Hprem_act Hpre OriginalRun' CandidateRun')
    as [_ [_ [observations [Observed [Slots Numerical]]]]].
  (* Lift to numerical_execution_refines *)
  exists (caller_result (serial_input values entries) original_final);split.
  { cbn [execution_stage_outcome];eapply source_stage_outcome_stable;[apply byte_memory_equiv_sym;exact SourceMemory|exact Source]. }
  assert (InputObserved:awq_observe_input target session s (serial_input values entries) = Returned observations).
  { unfold awq_observe_input;cbn [input_values input_caller serial_input];
    pose proof BeforeArguments as B;unfold before_kernel,before in B;rewrite B;exact Observed. }
  assert (SlotsAre:source_context_slots (initialized_awq_context initialized) (serial_input values entries) = map observed_slot observations).
  { cbn [initialized_awq_context awq_numerical_context source_context_slots];unfold awq_context_slots;fold s;rewrite InputObserved;reflexivity. }
  assert (Budget:forall slot, In slot (map observed_slot observations) ->
    latest_budget awq_observation_limit observations slot =
    original_selected_limit_budget (initialized_awq_context initialized) (serial_input values entries) slot).
  { intros slot Inside;rewrite awq_context_budget;unfold awq_slot_terms;fold s;rewrite InputObserved.
    destruct (find_observation_member slot observations Inside) as [found Found].
    unfold latest_budget;rewrite Found;reflexivity. }
  assert (Nonnegative:forall slot, 0 <= original_selected_limit_budget (initialized_awq_context initialized) (serial_input values entries) slot).
  { intros slot;rewrite awq_context_budget;destruct (terms_finiteb _);[|lia].
    apply reassociated_fma_fp16_output_budget_nonnegative;unfold term_units_norm;apply reduction_terms_norm_nonnegative. }
  rewrite SlotsAre.
  apply budgeted_observation_monotone with (small:=fun slot => original_selected_limit_budget (initialized_awq_context initialized)
    (serial_input values entries) slot + 0);[intros;lia|].
  eapply budgeted_observation_trans;[|apply budgeted_observation_exact;[intros;lia|exact CandidateMemory]].
  split;[intros slot _;apply Nonnegative|right].
  apply caller_projection_numerical.
  - intros slot Inside;apply in_map_iff in Inside as [found [<- Found]].
    rewrite Forall_forall in Slots;destruct (Slots found Found) as [_ [-> _]];exact Listed.
  - eapply numerical_observation_monotone;[|exact Numerical].
    intros slot Inside;rewrite (Budget slot Inside);lia.
Qed.
End AwqRefinementProof.

(** ** Top-level certification entry point *)
Definition certify_awq_reassociated_refinement target (session:source_session target) bound policy
  (initialized:compiled_awq_initialization target session bound policy) next
  (after:checked_serial_source target next (session_selector _ session) (session_schema _ session))
  (Parameters:checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session)) =
              checked_parameters _ _ _ _ (SerialSourceStage after))
  : option (numerical_execution_refines (source_context_premise (initialized_awq_context initialized))
      (source_context_order (initialized_awq_context initialized))
      (source_context_slots (initialized_awq_context initialized))
      (original_selected_limit_budget (initialized_awq_context initialized))
      _ _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))
      (ExistingExecutionStage (SerialSourceStage after))).
Proof.
  destruct (describe_awq_candidate (awq_initialized_shape initialized)
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after)))))
    as [candidate|] eqn:Described;[|exact None].
  destruct (certify_awq_kernel (source_contract_index target)
    (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (contract_separations (session_schema _ session))
    (awq_initialized_premises initialized)
    (awq_initialized_shape initialized) candidate) as [cert|];[|exact None].
  exact (Some (awq_certified_refines target session bound policy initialized next after Parameters candidate Described cert)).
Defined.
