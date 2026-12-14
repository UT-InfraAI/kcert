(** * Ordered FP32 convolution source with general affine scalar epilogue ([contraction.ordered_fp32_conv_tail]).
    Extends [ConvSourceTemplate] with any non-empty straight-line epilogue checked by
    [ScalarEpilogue.ep_tail_scope_affine] and [ep_split_tail_flex] (supporting both
    trailing and fused-leading [out_index = obase + column] placement, plus affine
    index projections [addi]/[muli]/[divui]/[remui] and strict FP32 / declared
    software unary operations with zero hardware premises). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  StaticTypes RuntimeStructured StructuredIR NormalizedTypes NormalizedPrimitive NormalizedStructured
  NormalizedDeclarations FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory
  OrderedTileGemm OrderedTileConv.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl StructuredEquality.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue
  SubgroupNativeOrigin SubgroupCallerViews SubgroupContractInputs SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldSourceEvents
  WarpFoldWrites WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold
  Tf32SourceIteration Tf32SourceFacts Tf32SourcePrefix Tf32SourceEvent Tf32SourceKernel Tf32SourceValues.
From Kcert.Analyses.ordered_conv Require Import ConvShape ConvSourceTemplate ConvSourceFacts
  ConvSourceIteration ConvSourceEvent ConvSourceKernel ConvRecipe.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Template & recipe checking *)

Definition ct_dot (syntax : warp_fold_syntax) := nth 0 (wf_results syntax) 0.
Definition ct_base (ids : cs_ids) := tid_obase (csi_base ids).
Definition ct_out_index (ids : cs_ids) := tid_outidx (csi_base ids).
Definition ct_fixed (syntax : warp_fold_syntax) (ids : cs_ids) :=
  [wf_column syntax; wf_row syntax; tid_channel (csi_base ids)].
Definition ct_initial_scope (syntax : warp_fold_syntax) :=
  {| eps_floats := [ct_dot syntax]; eps_conditions := []; eps_indices := [] |}.

Definition ct_projection (syntax : warp_fold_syntax) (ids : cs_ids) : warp_fold_syntax :=
  {| wf_root := wf_root syntax; wf_zero := wf_zero syntax; wf_one := wf_one syntax;
     wf_rows := wf_rows syntax; wf_row := wf_row syntax; wf_row_prefix := wf_row_prefix syntax;
     wf_columns := wf_columns syntax; wf_column := wf_column syntax; wf_column_prefix := wf_column_prefix syntax;
     wf_count := wf_count syntax; wf_induction := wf_induction syntax;
     wf_arguments := wf_arguments syntax; wf_initial := wf_initial syntax;
     wf_results := wf_results syntax; wf_types := wf_types syntax;
     wf_body := wf_body syntax; wf_yields := wf_yields syntax;
     wf_tail := [ep_output_index (ct_base ids) (wf_column syntax) (ct_out_index ids)];
     wf_view := wf_view syntax; wf_value := ct_dot syntax; wf_index := wf_index syntax |}.

Definition ct_find_outidx (syntax : warp_fold_syntax) : structured_instruction :=
  match find (fun instr => Nat.eqb (tc_result instr) (wf_index syntax)) (wf_tail syntax) with
  | Some instr => instr
  | None => last (wf_tail syntax) (UnsupportedInstruction EmptyString)
  end.

Definition ct_index_syntax (syntax : warp_fold_syntax) : warp_fold_syntax :=
  {| wf_root := wf_root syntax; wf_zero := wf_zero syntax; wf_one := wf_one syntax;
     wf_rows := wf_rows syntax; wf_row := wf_row syntax; wf_row_prefix := wf_row_prefix syntax;
     wf_columns := wf_columns syntax; wf_column := wf_column syntax; wf_column_prefix := wf_column_prefix syntax;
     wf_count := wf_count syntax; wf_induction := wf_induction syntax;
     wf_arguments := wf_arguments syntax; wf_initial := wf_initial syntax;
     wf_results := wf_results syntax; wf_types := wf_types syntax;
     wf_body := wf_body syntax; wf_yields := wf_yields syntax;
     wf_tail := [ct_find_outidx syntax];
     wf_view := wf_view syntax; wf_value := wf_value syntax; wf_index := wf_index syntax |}.

Definition ct_propose (syntax : warp_fold_syntax) : cs_ids :=
  cs_propose (ct_index_syntax syntax).

Definition ct_epilogue (syntax : warp_fold_syntax) (ids : cs_ids) : option (list structured_instruction * bool) :=
  ep_split_tail_flex (ct_base ids) (wf_column syntax) (ct_out_index ids) (wf_tail syntax).

Definition ct_source_checkb (syntax : warp_fold_syntax) (ids : cs_ids) (s : oc_shape)
    (epilogue : list structured_instruction) (trailing : bool) : bool :=
  let root := wf_root syntax in
  cs_source_checkb (ct_projection syntax ids) ids s &&
  (match epilogue with [] => false | _ => true end) &&
  ep_no_hardwareb epilogue &&
  (match ep_tail_scope_affine root (ct_base ids) (wf_column syntax) (ct_fixed syntax ids)
           (ct_initial_scope syntax) epilogue with
   | Some _ => true
   | None => false
   end) &&
  (match ep_tail_value epilogue with
   | Some value => Nat.eqb value (wf_value syntax)
   | None => false
   end) &&
  Nat.eqb (wf_index syntax) (ct_out_index ids) &&
  forallb (fun id => negb (ep_literalb root id) && negb (ep_index_constb root id))
    (ct_dot syntax :: ct_fixed syntax ids) &&
  tc_distinctb (ct_dot syntax :: ct_fixed syntax ids ++
    [ct_base ids; wf_view syntax; tid_input (csi_base ids); tid_weight (csi_base ids)] ++
    (if trailing then [ct_out_index ids] else []) ++ ep_tail_results epilogue).

Record ct_recipe := {
  ctr_conv     : cs_recipe;
  ctr_epilogue : list structured_instruction;
  ctr_trailing : bool;
  ctr_views    : list (nat * nat);
}.

Fixpoint ct_view_positions (parameters : list (nat * runtime_type)) (views : list nat) : option (list (nat * nat)) :=
  match views with
  | [] => Some []
  | view :: rest =>
      match wf_parameter_position parameters view, ct_view_positions parameters rest with
      | Some position, Some others => Some ((view, position) :: others)
      | _, _ => None
      end
  end.

Definition ct_views_checkb (parameters : list (nat * runtime_type)) (output : nat) (views : list nat) : bool :=
  forallb (subgroup_caller_fp32_viewb parameters) views &&
  subgroup_parameter_read_views_checkb parameters output views.

Definition ct_source_recipe (parameters : list (nat * runtime_type)) (body : structured_region)
    : option (warp_fold_syntax * cs_ids * oc_shape * (nat * nat * nat * nat) * list structured_instruction * bool * list (nat * nat)) :=
  match wf_describe body with
  | Some syntax =>
      let ids := ct_propose syntax in
      match cs_source_shape syntax ids, ct_epilogue syntax ids with
      | Some s, Some (epilogue, trailing) =>
          if ct_source_checkb syntax ids s epilogue trailing then
            let views := ep_tail_views epilogue in
            match wf_parameter_position parameters (tid_input (csi_base ids)),
                  wf_parameter_position parameters (tid_weight (csi_base ids)),
                  wf_parameter_position parameters (wf_view syntax),
                  wf_parameter_position parameters (wf_rows syntax),
                  ct_view_positions parameters views with
            | Some input, Some weight, Some output, Some rows, Some positions =>
                match nth_error parameters input, nth_error parameters weight,
                      nth_error parameters output, nth_error parameters rows with
                | Some (_, FloatingMemrefType Binary32 _), Some (_, FloatingMemrefType Binary32 _),
                  Some (_, FloatingMemrefType Binary32 _), Some (_, ScalarType Index) =>
                    if cs_views_checkb parameters syntax ids output &&
                       ct_views_checkb parameters output views then
                      Some (syntax, ids, s, (input, weight, output, rows), epilogue, trailing, positions)
                    else None
                | _, _, _, _ => None
                end
            | _, _, _, _, _ => None
            end
          else None
      | _, _ => None
      end
  | None => None
  end.

Definition ct_check_recipe (function : normalized_function) : option ct_recipe :=
  match wf_parse_mapped function with
  | Some mapped =>
      if wf_mapped_headersb mapped then
        match wf_reference_function function mapped with
        | Some reference =>
            match decode_normalized_function Index64 reference with
            | Some decoded =>
                match ct_source_recipe (decoded_function_parameters decoded)
                        (decoded_body (decoded_function_region decoded)) with
                | Some (syntax, ids, s, (input, weight, output, rows), epilogue, trailing, views) =>
                    Some {| ctr_conv := {| csr_mapped := mapped; csr_reference := reference;
                              csr_decoded := decoded; csr_syntax := syntax; csr_ids := ids;
                              csr_shape := s; csr_input_position := input; csr_weight_position := weight;
                              csr_output_position := output; csr_rows_position := rows |};
                            ctr_epilogue := epilogue; ctr_trailing := trailing; ctr_views := views |}
                | None => None
                end
            | None => None
            end
        | None => None
        end
      else None
  | None => None
  end.

Definition ct_origin_matchesb (origin : subgroup_native_origin) (recipe : ct_recipe) : bool :=
  cs_origin_matchesb origin (ctr_conv recipe).

Theorem ct_source_recipe_sound :
  forall parameters body syntax ids s input weight output rows epilogue trailing views,
    ct_source_recipe parameters body = Some (syntax, ids, s, (input, weight, output, rows), epilogue, trailing, views) ->
    wf_describe body = Some syntax /\ ids = ct_propose syntax /\ cs_source_shape syntax ids = Some s /\
    ct_epilogue syntax ids = Some (epilogue, trailing) /\
    ct_source_checkb syntax ids s epilogue trailing = true /\
    wf_parameter_position parameters (tid_input (csi_base ids)) = Some input /\
    wf_parameter_position parameters (tid_weight (csi_base ids)) = Some weight /\
    wf_parameter_position parameters (wf_view syntax) = Some output /\
    wf_parameter_position parameters (wf_rows syntax) = Some rows /\
    ct_view_positions parameters (ep_tail_views epilogue) = Some views /\
    cs_views_checkb parameters syntax ids output = true /\
    ct_views_checkb parameters output (ep_tail_views epilogue) = true /\
    nth_error parameters rows = Some (wf_rows syntax, ScalarType Index).
Proof.
  intros parameters body syntax ids s input weight output rows epilogue trailing views Checked.
  unfold ct_source_recipe in Checked.
  destruct (wf_describe body) as [found|] eqn:Desc; [|discriminate].
  destruct (cs_source_shape found (ct_propose found)) as [shape|] eqn:Shape; [|discriminate].
  destruct (ct_epilogue found (ct_propose found)) as [[ep tr]|] eqn:Ep; [|discriminate].
  destruct (ct_source_checkb found (ct_propose found) shape ep tr) eqn:Check; [|discriminate].
  destruct (wf_parameter_position parameters (tid_input (csi_base _))) as [i|] eqn:I; [|discriminate].
  destruct (wf_parameter_position parameters (tid_weight (csi_base _))) as [w|] eqn:W; [|discriminate].
  destruct (wf_parameter_position parameters (wf_view _)) as [o|] eqn:O; [|discriminate].
  destruct (wf_parameter_position parameters (wf_rows _)) as [r|] eqn:R; [|discriminate].
  destruct (ct_view_positions parameters (ep_tail_views ep)) as [vs|] eqn:Vs; [|discriminate].
  destruct (nth_error parameters i) as [[? [| | |[] ?]]|]; try discriminate.
  destruct (nth_error parameters w) as [[? [| | |[] ?]]|]; try discriminate.
  destruct (nth_error parameters o) as [[? [| | |[] ?]]|]; try discriminate.
  destruct (nth_error parameters r) as [[? [[]| | |]]|] eqn:Rows; try discriminate.
  destruct (cs_views_checkb parameters found (ct_propose found) o && ct_views_checkb parameters o (ep_tail_views ep))
    eqn:Views; [|discriminate].
  apply Bool.andb_true_iff in Views as [Views1 Views2].
  injection Checked as <- <- <- <- <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]]; rewrite Nat.sub_0_r in RowsAt.
  repeat split; try assumption.
  rewrite RowsAt in Rows; injection Rows as _ E; rewrite RowsAt, E; reflexivity.
Qed.

Theorem ct_check_recipe_sound : forall function recipe,
  ct_check_recipe function = Some recipe ->
  let c := ctr_conv recipe in
  wf_parse_mapped function = Some (csr_mapped c) /\
  wf_mapped_headersb (csr_mapped c) = true /\
  wf_reference_function function (csr_mapped c) = Some (csr_reference c) /\
  decode_normalized_function Index64 (csr_reference c) = Some (csr_decoded c) /\
  ct_source_recipe (decoded_function_parameters (csr_decoded c))
    (decoded_body (decoded_function_region (csr_decoded c))) =
  Some (csr_syntax c, csr_ids c, csr_shape c,
        (csr_input_position c, csr_weight_position c, csr_output_position c, csr_rows_position c),
        ctr_epilogue recipe, ctr_trailing recipe, ctr_views recipe).
Proof.
  intros function recipe H; unfold ct_check_recipe in H.
  destruct (wf_parse_mapped function) as [mapped|] eqn:M; [|discriminate].
  destruct (wf_mapped_headersb mapped) eqn:Hd; [|discriminate].
  destruct (wf_reference_function function mapped) as [ref|] eqn:Ref; [|discriminate].
  destruct (decode_normalized_function Index64 ref) as [dec|] eqn:Dec; [|discriminate].
  destruct (ct_source_recipe (decoded_function_parameters dec) (decoded_body (decoded_function_region dec)))
    as [[[[[[[syn ids] s] [[[i w] o] r]] ep] tr] vs]|] eqn:Src; [|discriminate].
  injection H as <-; cbn; repeat split; assumption.
Qed.

(** ** 2. Source kernel byte theorem for affine conv tails *)

Open Scope Z_scope.

Definition ct_env_load cfg context memory (env : runtime_environment) (view : nat) (n : nat) : option Z :=
  match env view with
  | Some (FloatingMemrefBinding Binary32 descriptor) =>
      Some (tc_load_word cfg context memory descriptor (Z.of_nat n))
  | _ => None
  end.

Definition ct_fixed_values (syntax : warp_fold_syntax) (ids : cs_ids) (s : oc_shape) (idx : nat)
    : list (nat * nat) :=
  let r := (idx / oc_out_plane s)%nat in
  let j := (idx mod oc_out_plane s)%nat in
  let ch := (r mod oc_out_channels s)%nat in
  [(wf_column syntax, j); (wf_row syntax, r); (tid_channel (csi_base ids), ch)].

Definition ct_tail_word cfg context syntax ids s epilogue memory env (idx : nat) (acc : Z) : Z :=
  ep_word_affine (ct_base ids) (wf_column syntax) (config_hardware cfg) (wf_root syntax)
    epilogue (ct_dot syntax) (ct_fixed_values syntax ids s idx) idx
    (ct_env_load cfg context memory env) acc.

Definition ct_source_payload cfg context syntax ids s epilogue snapshot env xview wview (idx : nat) :=
  encode_integer (config_byte_order cfg) Store32
    (ct_tail_word cfg context syntax ids s epilogue snapshot env idx
      (cs_source_word ids s cfg context snapshot xview wview idx)).

Lemma ct_row_channel : forall syntax ids context env local row oc bstride terms lout,
  check_execution_context Index64 context = Returned tt ->
  map tc_erase (wf_row_prefix syntax) = tc_row_template syntax ids ->
  env (wf_row syntax) = Some (ScalarBinding (Bits Index row)) ->
  env (tid_oc ids) = Some (ScalarBinding (Bits Index oc)) ->
  env (tid_bstride ids) = Some (ScalarBinding (Bits Index bstride)) ->
  env (tid_terms ids) = Some (ScalarBinding (Bits Index terms)) ->
  env (tid_lout ids) = Some (ScalarBinding (Bits Index lout)) ->
  0 <= row -> 0 < oc -> 0 <= bstride -> 0 <= terms -> 0 < lout ->
  row * bstride + oc * terms + row * lout < scalar_half Index64 Index ->
  eval_pure_prefix Index64 context (wf_row_prefix syntax) env = Returned local ->
  local (tid_channel ids) = Some (ScalarBinding (Bits Index (row mod oc))).
Proof.
  intros syntax ids context env local row oc bstride terms lout Context Template
    Hrow Hoc Hbs Hterms Hlout R0 Oc0 Bs0 T0 L0 Small Run.
  destruct (wf_row_prefix syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|? ?]]]]]]; cbn in Template; try discriminate.
  injection Template as E0 E1 E2 E3 E4.
  destruct (tc_erase_scalar_inv _ _ _ _ E1) as [o1 [-> [O1 R1]]]; cbn in O1, R1.
  cbn [eval_pure_prefix] in Run.
  destruct (eval_pure_instruction Index64 context i0 env) as [e1|r| |r|r] eqn:S0; cbn [bind_execution] in Run; try discriminate.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction (tid_channel ids) o1 [wf_row syntax; tid_oc ids]) e1)
    as [e2|r| |r|r] eqn:S1; cbn [bind_execution] in Run; try discriminate.
  pose proof (pure_instruction_preserves_existing _ _ _ _ _ S0) as K0.
  change (eval_pure_prefix Index64 context [i2; i3; i4] e2 = Returned local) in Run.
  pose proof (pure_prefix_preserves_existing _ _ _ _ _ Run) as Krest.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context S1) as [vs [v [L [Eval B1]]]].
  cbn [lookup_scalars] in L; rewrite (K0 _ _ Hrow), (K0 _ _ Hoc) in L; cbn [bind_execution] in L; injection L as <-.
  apply (tc_eval_binary _ _ RemU) in Eval; [|exact O1|cbn; tauto].
  assert (Hmod : 0 <= row mod oc < scalar_half Index64 Index).
  { pose proof (Z.mod_pos_bound row oc Oc0).
    assert (MR : row mod oc <= row) by (apply Z.mod_le; lia).
    assert (RL : row <= row * lout) by nia.
    change (scalar_half Index64 Index) with 9223372036854775808 in Small |- *.
    assert (0 <= row * bstride) by (apply Z.mul_nonneg_nonneg; lia).
    assert (0 <= oc * terms) by (apply Z.mul_nonneg_nonneg; lia).
    lia. }
  rewrite R1, tc_index_value in Eval by (cbn [tc_binary_value]; lia); cbn [tc_binary_value] in Eval; subst v.
  apply Krest; exact (tc_fresh _ _ _ _ B1).
Qed.

Lemma ep_tail_scope_affine_indices_mono : forall root base column fixed epilogue scope scope',
  ep_tail_scope_affine root base column fixed scope epilogue = Some scope' ->
  incl (eps_indices scope) (eps_indices scope').
Proof.
  intros root base column fixed epilogue; induction epilogue as [|instr rest IH]; intros scope scope' H;
    cbn in H; [injection H as <-; apply incl_refl|].
  destruct instr as [id op ops|id view idxs| | | | | | | | |id op ops|]; try discriminate.
  - destruct (_ || _); [|discriminate]; intros x Hx; apply (IH _ _ H); right; exact Hx.
  - destruct idxs as [|idx [|]]; try discriminate; destruct (ep_load_indexb _ _ _); [|discriminate].
    exact (IH _ _ H).
  - destruct (ep_float_kind op) as [k|]; [|discriminate]; destruct (ep_operandsb _ _ _ _); [|discriminate].
    intros x Hx; apply (IH _ _ H); rewrite ep_bind_indices; exact Hx.
Qed.

Lemma ep_tail_scope_affine_has_outidx : forall root base column fixed epilogue scope scope' instr out_index,
  ep_tail_scope_affine root base column fixed scope epilogue = Some scope' ->
  In instr epilogue ->
  tc_erase instr = ep_output_index base column out_index ->
  In out_index (eps_indices scope').
Proof.
  intros root base column fixed epilogue; induction epilogue as [|h rest IH];
    intros scope scope' instr out_index H Hin Herase; [contradiction|].
  cbn [ep_tail_scope_affine] in H.
  destruct h as [id op ops|id view idxs| | | | | | | | |id op ops|]; try discriminate.
  - destruct (_ || _); [|discriminate].
    destruct Hin as [<-|Hin].
    + cbn [tc_erase ep_output_index] in Herase; injection Herase as -> _ _.
      apply (ep_tail_scope_affine_indices_mono _ _ _ _ _ _ _ H); left; reflexivity.
    + eapply IH; eassumption.
  - destruct idxs as [|idx [|]]; try discriminate; destruct (ep_load_indexb _ _ _); [|discriminate].
    destruct Hin as [<-|Hin]; [cbn in Herase; discriminate|eapply IH; eassumption].
  - destruct (ep_float_kind op) as [k|]; [|discriminate]; destruct (ep_operandsb _ _ _ _); [|discriminate].
    destruct Hin as [<-|Hin]; [cbn in Herase; discriminate|eapply IH; eassumption].
Qed.

Lemma ep_run_affine_preserves_other : forall base column hw load output epilogue env env' id,
  ep_run_affine base column hw load output env epilogue = Some env' ->
  ~ In id (ep_tail_results epilogue) ->
  env' id = env id.
Proof.
  intros base column hw load output epilogue; induction epilogue as [|h rest IH];
    intros env env' id H Hnot; cbn in H; [injection H as <-; reflexivity|].
  destruct (ep_step_affine base column hw load output env h) as [mid|] eqn:Est; [|discriminate].
  rewrite (IH mid env' id H (fun M => Hnot (or_intror M))).
  assert (Hne : id <> tc_result h) by (intro E; apply Hnot; left; symmetry; exact E).
  destruct h as [rid op ops|rid view idxs| | | | | | | | |rid op ops|]; cbn [ep_step_affine ep_step] in Est; try discriminate;
    cbn [tc_result] in Hne.
  - destruct (tc_instructions_equalb _ _).
    + injection Est as <-; unfold ep_update; rewrite (proj2 (Nat.eqb_neq id rid) Hne); reflexivity.
    + destruct (lookup_scalars env ops); try discriminate; destruct (eval_scalar Index64 op _); try discriminate.
      injection Est as <-; unfold ep_update; rewrite (proj2 (Nat.eqb_neq id rid) Hne); reflexivity.
  - destruct idxs as [|idx [|]]; try discriminate; destruct (env idx) as [[[[] ?|?]| | |]|]; try discriminate.
    destruct (load view _); try discriminate; injection Est as <-; unfold ep_update;
      rewrite (proj2 (Nat.eqb_neq id rid) Hne); reflexivity.
  - destruct (lookup_bindings env ops); try discriminate; destruct (ep_eval hw op _); try discriminate.
    injection Est as <-; unfold ep_update; rewrite (proj2 (Nat.eqb_neq id rid) Hne); reflexivity.
Qed.

Lemma ep_run_affine_outidx_value : forall base column hw load output epilogue env env' instr out_index,
  ep_run_affine base column hw load output env epilogue = Some env' ->
  NoDup (ep_tail_results epilogue) ->
  In instr epilogue ->
  tc_erase instr = ep_output_index base column out_index ->
  env' out_index = Some (ep_index_binding output).
Proof.
  intros base column hw load output epilogue; induction epilogue as [|h rest IH];
    intros env env' instr out_index H Hnd Hin Herase; [contradiction|].
  cbn [ep_run_affine] in H; destruct (ep_step_affine base column hw load output env h) as [mid|] eqn:Est; [|discriminate].
  cbn [ep_tail_results map] in Hnd; inversion Hnd as [|? ? Hnot Hnd']; subst.
  destruct Hin as [<-|Hin].
  - destruct h as [id op ops| | | | | | | | | | |]; cbn [tc_erase ep_output_index] in Herase; try discriminate.
    injection Herase as Hid Hop Hops Hres Hargs; subst id ops.
    assert (Heqb : tc_instructions_equalb [tc_erase (ScalarInstruction out_index op [base; column])] [ep_output_index base column out_index] = true).
    { apply tc_instructions_equalb_spec; cbn [tc_erase ep_output_index tc_index_op]; rewrite Hop, Hops, Hres; reflexivity. }
    cbn [ep_step_affine] in Est; rewrite Heqb in Est; injection Est as <-.
    cbn [tc_result] in Hnot; rewrite (ep_run_affine_preserves_other _ _ _ _ _ _ _ _ _ H Hnot).
    unfold ep_update; rewrite Nat.eqb_refl; reflexivity.
  - eapply IH; eassumption.
Qed.

Lemma tc_distinctb_nodup : forall l, tc_distinctb l = true -> NoDup l.
Proof.
  induction l as [|x xs IH]; intros H; cbn in H; [constructor|].
  apply Bool.andb_true_iff in H as [Hnot Hrest]; constructor; [|apply IH; exact Hrest].
  intro Hin; apply Bool.negb_true_iff in Hnot; unfold tc_wf_inb in Hnot.
  assert (Htr : existsb (Nat.eqb x) xs = true) by (apply existsb_exists; exists x; split; [exact Hin|apply Nat.eqb_refl]).
  congruence.
Qed.

Lemma nodup_app_r : forall {A : Type} (l1 l2 : list A), NoDup (l1 ++ l2) -> NoDup l2.
Proof.
  intros A l1 l2; induction l1 as [|x xs IH]; intros H; [exact H|inversion H; auto].
Qed.

Section TailKernel.
Variable syntax : warp_fold_syntax.
Variable ids : cs_ids.
Variable s : oc_shape.
Variable epilogue : list structured_instruction.
Variable trailing : bool.
Variable parameters : list (nat * runtime_type).
Variable out_position : nat.
Variable cfg : byte_memory_config.
Variable context : thread_execution_context.

Hypothesis TailCheck : ct_source_checkb syntax ids s epilogue trailing = true.
Hypothesis EpSplit : ct_epilogue syntax ids = Some (epilogue, trailing).
Hypothesis InputView : subgroup_caller_fp32_viewb parameters (tid_input (csi_base ids)) = true.
Hypothesis WeightView : subgroup_caller_fp32_viewb parameters (tid_weight (csi_base ids)) = true.
Hypothesis OutputView : subgroup_caller_fp32_viewb parameters (wf_view syntax) = true.
Hypothesis ReadViews : subgroup_parameter_read_views_checkb parameters out_position
  [tid_input (csi_base ids); tid_weight (csi_base ids)] = true.
Hypothesis EpViews : ct_views_checkb parameters out_position (ep_tail_views epilogue) = true.
Hypothesis OutputAt : exists ty, nth_error parameters out_position = Some (wf_view syntax, ty).

Let oc := Z.of_nat (oc_out_channels s).
Let lout := Z.of_nat (oc_out_plane s).
Let bstride := Z.of_nat (oc_in_channels s * oc_plane s).
Let terms := Z.of_nat (oc_terms s).
Let plane := Z.of_nat (oc_plane s).

Lemma ct_facts_proj : cs_source_facts (ct_projection syntax ids) ids s.
Proof.
  unfold ct_source_checkb in TailCheck; repeat rewrite Bool.andb_true_iff in TailCheck.
  destruct TailCheck as [[[[[[[Hcs _] _] _] _] _] _] _].
  exact (cs_source_checkb_sound _ _ _ Hcs).
Qed.

Theorem ct_source_kernel_bytes :
  forall env schema values entries output_view xview wview rows fuel returned final,
    input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
    native_argument_noaliasb (map snd parameters) schema out_position = true ->
    parameter_environment parameters values env ->
    argument_view values out_position = Some output_view ->
    check_execution_context Index64 context = Returned tt ->
    env (tid_input (csi_base ids)) = Some (FloatingMemrefBinding Binary32 xview) ->
    env (tid_weight (csi_base ids)) = Some (FloatingMemrefBinding Binary32 wview) ->
    env (wf_rows syntax) = Some (ScalarBinding (Bits Index rows)) ->
    0 <= rows -> cs_source_sizes s rows ->
    eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)
      = Returned (returned, final) ->
    returned = [] /\
    exists allocation,
      listed_memory entries (view_allocation output_view) = Some allocation /\
      byte_memory_equiv final
        (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
          (warp_fold_reference_cells
            (ct_source_payload cfg context syntax ids s epilogue (listed_memory entries) env xview wview)
            (seq 0 (Z.to_nat (rows * lout)))
            (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view xview wview rows fuel returned final
    Contract Noalias Parameters Output Context Hx Hw Rows RowsNonneg Sizes Run.
  pose proof ct_facts_proj as Facts.
  pose proof TailCheck as TC; unfold ct_source_checkb in TC; repeat rewrite Bool.andb_true_iff in TC.
  destruct TC as [[[[[[[_ _] _] Hscope] Hval] Hidx] Hnotlit] Hdist].
  destruct (ep_tail_scope_affine (wf_root syntax) (ct_base ids) (wf_column syntax) (ct_fixed syntax ids)
    (ct_initial_scope syntax) epilogue) as [scope'|] eqn:Escope; [|discriminate].
  destruct (ep_tail_value epilogue) as [tailval|] eqn:Etailval; [|discriminate].
  apply Nat.eqb_eq in Hval, Hidx.
  pose proof (tc_distinctb_nodup _ Hdist) as HndAll.
  pose proof (ep_split_tail_flex_sound _ _ _ _ _ _ EpSplit) as Hsplit.
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ Facts)) as Shape.
  pose proof (oc_terms_positive s Shape) as TermsPos; pose proof (oc_out_plane_positive s Shape) as LoutPos.
  pose proof (oc_plane_positive s Shape) as PlanePos; pose proof (ocs_oc _ Shape) as OcRange.
  assert (Lout0 : 0 < lout) by (unfold lout; lia).
  assert (Oc0 : 0 < oc) by (unfold oc; lia).
  assert (Terms0 : 0 <= terms) by (unfold terms; lia).
  assert (Bs0 : 0 <= bstride) by (unfold bstride; lia).
  assert (Small : forall v, 0 <= v < 4611686018427387904 -> make_bits Index64 Index v = Bits Index v).
  { intros v Rng; unfold make_bits; rewrite normalize_bits_small; [reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616; lia. }
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ (csf_root _ _ _ Facts)) Run)
    as [remaining [root [Root Tail]]].
  assert (RootKept : tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters : parameter_environment parameters values root)
    by (eapply parameter_environment_preserved; [intros id v K; exact (RootKept _ _ K)|exact Parameters]).
  assert (Constant : forall id ty value, tc_constant_is (wf_root syntax) id ty value = true ->
    root id = Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is; unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found; [|discriminate].
    apply Z.eqb_eq in Is; subst found.
    destruct (tc_root_constant_member _ _ _ _ (csf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (csf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  assert (RootLits : ep_root_literals_bound (wf_root syntax) root).
  { intros id Hlit; destruct (ep_root_environment_member _ _ Hlit) as [instr [b [Hin [Hbind Henv]]]].
    exists b; split; [exact (tc_root_prefix _ _ _ _ Context (csf_root _ _ _ Facts) Root _ _ _ Hin Hbind)|exact Henv]. }
  assert (RootIdxConsts : ep_root_index_constants_bound (wf_root syntax) root).
  { intros id Hic; destruct (ep_root_index_environment_member _ _ Hic) as [instr [b [Hin [Hbind Henv]]]].
    exists b; split; [exact (tc_root_prefix _ _ _ _ Context (csf_root _ _ _ Facts) Root _ _ _ Hin Hbind)|exact Henv]. }
  assert (RootIdxNonneg : forall id, ep_index_constb (wf_root syntax) id = true ->
    exists n, root id = Some (ScalarBinding (Bits Index n)) /\ 0 <= n).
  { intros id Hic; unfold ep_index_constb in Hic.
    destruct (ep_root_index_constant (wf_root syntax) id) as [z|] eqn:Ez; [|discriminate].
    destruct (ep_root_index_constant_found _ _ _ Ez) as [op [Hin [Einst [Eres Hrng]]]].
    assert (Hbind : tc_root_binding (ScalarInstruction id op []) = Some (id, ScalarBinding (make_bits Index64 Index z))).
    { cbn [tc_root_binding]; rewrite Einst, Eres; reflexivity. }
    pose proof (tc_root_prefix _ _ _ _ Context (csf_root _ _ _ Facts) Root _ _ _ Hin Hbind) as Hr.
    rewrite tc_index_value in Hr by lia; exists z; split; [exact Hr|lia]. }
  unfold cs_source_sizes in Sizes.
  assert (LoutSmall : lout < 4611686018427387904).
  { assert (0 <= terms * plane) by (apply Z.mul_nonneg_nonneg; unfold terms, plane; lia).
    assert (0 <= rows * bstride) by (apply Z.mul_nonneg_nonneg; unfold bstride; lia).
    assert (0 <= oc * terms) by (apply Z.mul_nonneg_nonneg; unfold oc, terms; lia).
    assert (lout <= Z.of_nat (oc_plane s)) by (unfold lout; apply Nat2Z.inj_le; exact (oc_out_plane_le_plane s Shape)).
    unfold plane, terms in *; lia. }
  assert (Zero : root (wf_zero syntax) = Some (ScalarBinding (Bits Index 0)))
    by (pose proof (Constant _ _ _ (csf_zero _ _ _ Facts)) as H; exact H).
  assert (One : root (wf_one syntax) = Some (ScalarBinding (Bits Index 1)))
    by (pose proof (Constant _ _ _ (csf_one _ _ _ Facts)) as H; exact H).
  assert (Columns : root (wf_columns syntax) = Some (ScalarBinding (Bits Index lout))).
  { pose proof (Constant _ _ _ (csf_columns _ _ _ Facts)) as H; cbn [wf_columns ct_projection] in H; rewrite H, Small by lia; reflexivity. }
  assert (RootRows : root (wf_rows syntax) = Some (ScalarBinding (Bits Index rows))) by (apply RootKept; exact Rows).
  assert (RowsRange : 0 <= rows < scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia)).
    assert (0 <= rows * bstride) by (apply Z.mul_nonneg_nonneg; unfold bstride; lia).
    assert (0 <= oc * terms) by (apply Z.mul_nonneg_nonneg; unfold oc, terms; lia).
    assert (0 <= terms * plane) by (apply Z.mul_nonneg_nonneg; unfold terms, plane; lia).
    unfold plane, terms in *; lia. }
  assert (ColumnsHalf : 0 <= lout < scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808; lia).
  assert (RowPure : forallb pure_prefix_instruction (wf_row_prefix syntax) = true).
  { assert (Erase : forall l, forallb pure_prefix_instruction (map tc_erase l) = forallb pure_prefix_instruction l).
    { induction l as [|i rest IH]; [reflexivity|cbn; rewrite IH; destruct i; reflexivity]. }
    pose proof (csf_row _ _ _ Facts) as Hrowp; cbn [wf_row_prefix ct_projection] in Hrowp; rewrite <- Erase, Hrowp; reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows lout Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonneg (ltac:(lia) : 0 <= lout) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonneg (ltac:(lia) : 0 <= lout) Coordinates) as Coverage.
  (* Per-event proof over Chain *)
  assert (EventWrites :
    forall memory0 final0 evs,
      wf_chain syntax cfg context memory0 evs final0 ->
      Forall (wf_event_capture syntax context root) evs ->
      Forall (fun ev => 0 <= wf_event_row ev < rows /\ 0 <= wf_event_column ev < lout) evs ->
      subgroup_unchanged_inputs (view_allocation output_view) memory0 (listed_memory entries) ->
      Forall (wf_event_write (view_allocation output_view) lout
        (ct_source_payload cfg context syntax ids s epilogue (listed_memory entries) env xview wview)) evs /\
      subgroup_unchanged_inputs (view_allocation output_view) final0 (listed_memory entries)).
  { intros memory0 final0 evs Ch; induction Ch as [mem|ev rest fin Exec Ch' IH]; intros Caps Bnds Frame.
    - split; [constructor|exact Frame].
    - inversion Caps as [|? ? Cap TailCaps]; subst.
      inversion Bnds as [|? ? [RowBnd ColBnd] TailBnds]; subst.
      unfold wf_event_capture, wf_column_capture in Cap.
      set (row := wf_event_row ev) in *; set (col := wf_event_column ev) in *.
      assert (TP0 : 0 <= terms * plane) by (apply Z.mul_nonneg_nonneg; unfold terms, plane; lia).
      assert (BsBound : bstride <= rows * bstride) by (pose proof (Z.mul_le_mono_nonneg_r 1 rows bstride ltac:(lia) ltac:(lia)); lia).
      assert (LoutBound : lout <= rows * lout) by (pose proof (Z.mul_le_mono_nonneg_r 1 rows lout ltac:(lia) ltac:(lia)); lia).
      assert (OcBound : oc <= oc * terms) by (pose proof (Z.mul_le_mono_nonneg_l 1 terms oc ltac:(lia) ltac:(lia)); lia).
      assert (RowsBound : rows <= rows * lout) by (pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia)); lia).
      assert (RL0 : 0 <= row * lout) by (apply Z.mul_nonneg_nonneg; lia).
      assert (RowSmall : row * bstride + oc * terms + row * lout < scalar_half Index64 Index).
      { change (scalar_half Index64 Index) with 9223372036854775808.
        assert (row * bstride <= rows * bstride) by (apply Z.mul_le_mono_nonneg_r; lia).
        assert (row * lout <= rows * lout) by (apply Z.mul_le_mono_nonneg_r; lia); lia. }
      destruct (bind_fresh root (wf_row syntax) (ScalarBinding (make_bits Index64 Index row))) as [entered| | | |] eqn:Entered;
        cbn [bind_execution] in Cap; try discriminate.
      destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered) as [rowenv| | | |] eqn:RowEnv;
        cbn [bind_execution] in Cap; try discriminate.
      pose proof (tc_keeps_fresh _ _ _ _ Entered) as KE.
      assert (Hrow : entered (wf_row syntax) = Some (ScalarBinding (Bits Index row))).
      { rewrite (bind_fresh_lookup _ _ _ _ Entered), Small by lia; reflexivity. }
      assert (Hoc_root : root (tid_oc (csi_base ids)) = Some (ScalarBinding (Bits Index oc)))
        by (rewrite (Constant _ _ _ (csf_oc _ _ _ Facts)), Small by lia; reflexivity).
      assert (Hbs_root : root (tid_bstride (csi_base ids)) = Some (ScalarBinding (Bits Index bstride)))
        by (rewrite (Constant _ _ _ (csf_bstride _ _ _ Facts)), Small by lia; reflexivity).
      assert (Ht_root : root (tid_terms (csi_base ids)) = Some (ScalarBinding (Bits Index terms)))
        by (rewrite (Constant _ _ _ (csf_terms _ _ _ Facts)), Small by lia; reflexivity).
      assert (Hl_root : root (tid_lout (csi_base ids)) = Some (ScalarBinding (Bits Index lout)))
        by (rewrite (Constant _ _ _ (csf_lout _ _ _ Facts)), Small by lia; reflexivity).
      destruct (tc_row_prefix (ct_projection syntax ids) (csi_base ids) context entered rowenv row oc bstride terms lout Context
        (csf_row _ _ _ Facts) Hrow (KE _ _ Hoc_root) (KE _ _ Hbs_root) (KE _ _ Ht_root) (KE _ _ Hl_root)
        ltac:(lia) Oc0 Bs0 Terms0 ltac:(lia) RowSmall RowEnv) as [KR [Hbase [Hwbase Hobase]]].
      pose proof (ct_row_channel (ct_projection syntax ids) (csi_base ids) context entered rowenv row oc bstride terms lout Context
        (csf_row _ _ _ Facts) Hrow (KE _ _ Hoc_root) (KE _ _ Hbs_root) (KE _ _ Ht_root) (KE _ _ Hl_root)
        ltac:(lia) Oc0 Bs0 Terms0 ltac:(lia) RowSmall RowEnv) as Hchan.
      pose proof (tc_keeps_fresh _ _ _ _ Cap) as KC.
      set (parent := wf_event_env ev) in *.
      assert (Kept : tc_keeps root parent) by (intros id v K; apply KC, KR, KE, K).
      assert (Hj : parent (wf_column syntax) = Some (ScalarBinding (Bits Index col))).
      { rewrite (bind_fresh_lookup _ _ _ _ Cap), Small by lia; reflexivity. }
      assert (ParentParams : parameter_environment parameters values parent)
        by (eapply parameter_environment_preserved; [intros id v K; exact (Kept _ _ K)|exact RootParameters]).
      destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParentParams OutputView)
        as [actual [ParentView [Width [Offset Strides]]]].
      assert (SameOutput : actual = output_view).
      { destruct OutputAt as [ty At]; destruct (ParentParams _ _ _ At) as [b [Vb Kb]].
        rewrite ParentView in Kb; injection Kb as <-; unfold argument_view in Output; rewrite Vb in Output; injection Output as ->; reflexivity. }
      subst actual.
      assert (InputsApart : forall id view, In id [tid_input (csi_base ids); tid_weight (csi_base ids)] ->
        env id = Some (FloatingMemrefBinding Binary32 view) -> view_allocation view <> view_allocation output_view).
      { intros id v M K; exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews id _ v M K eq_refl). }
      assert (FrameX : wf_event_before ev (view_allocation xview) = listed_memory entries (view_allocation xview))
        by (apply Frame; apply (InputsApart _ _ (or_introl eq_refl) Hx)).
      assert (FrameW : wf_event_before ev (view_allocation wview) = listed_memory entries (view_allocation wview))
        by (apply Frame; apply (InputsApart _ _ (or_intror (or_introl eq_refl)) Hw)).
      destruct (csf_initial _ _ _ Facts) as [init [Init InitZero]].
      assert (HInit : root init = Some (FloatingBinding (FloatBits Binary32 0)))
        by (exact (tc_root_prefix _ _ _ _ Context (csf_root _ _ _ Facts) Root _ init _ (tc_root_float_zero_member _ _ InitZero) eq_refl)).
      assert (Window : cs_window_env ids s parent).
      { apply (cs_window_env_keep ids s root); [|exact Kept].
        apply (cs_root_window (ct_projection syntax ids) ids s Facts); [exact Constant| |]; unfold plane, terms in *; lia. }
      assert (Qb : 0 <= row / oc * bstride) by (apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia|lia]).
      assert (Mt : 0 <= row mod oc * terms) by (apply Z.mul_nonneg_nonneg; [apply Z.mod_pos_bound; lia|lia]).
      assert (QB : row / oc * bstride <= rows * bstride).
      { apply Z.mul_le_mono_nonneg_r; [lia|].
        assert (row / oc <= row) by (apply Z.div_le_upper_bound; [lia|pose proof (Z.mul_le_mono_nonneg_r 1 oc row ltac:(lia) ltac:(lia)); lia]); lia. }
      assert (MT : row mod oc * terms <= oc * terms) by (apply Z.mul_le_mono_nonneg_r; [lia|pose proof (Z.mod_pos_bound row oc Oc0); lia]).
      assert (OB : row * lout + col < rows * lout).
      { assert (row * lout + lout <= rows * lout) by (pose proof (Z.mul_le_mono_nonneg_r (row + 1) rows lout ltac:(lia) ltac:(lia)); lia); lia. }
      assert (Hrc_small : 0 <= row * lout + col < 4611686018427387904).
      { fold lout bstride oc terms plane in Sizes;
        assert (0 <= rows * bstride) by (apply Z.mul_nonneg_nonneg; lia);
        assert (0 <= oc * terms) by (apply Z.mul_nonneg_nonneg; lia); lia. }
      (* Step 1: run fold prefix via cs_event_fold_prefix *)
      unfold wf_event_exec_with, wf_column_region in Exec; pose proof (csf_column _ _ _ Facts) as HcolEmpty;
        cbn [wf_column_prefix ct_projection] in HcolEmpty; rewrite HcolEmpty in Exec; cbn [fold_right] in Exec.
      unfold wf_after_fold, wf_store in Exec.
      destruct (cs_event_fold_prefix (ct_projection syntax ids) ids s cfg context Facts Context parent
        (wf_event_fuel ev) (wf_event_before ev) (wf_event_after ev)
        (row / oc * bstride) (row mod oc * terms) col xview wview
        (fold_right RegionDo (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [wf_index syntax]) (RegionEnd YieldExit [])) (wf_tail syntax))
        Window (Kept _ _ Zero) (Kept _ _ One) (Kept _ _ Ht_root)
        (KC _ _ Hbase) (KC _ _ Hwbase) Hj
        ltac:(intros i E; rewrite Init in E; injection E as <-; exact (Kept _ _ HInit))
        (Kept _ _ (RootKept _ _ Hx)) (Kept _ _ (RootKept _ _ Hw))
        Qb Mt ltac:(unfold lout in *; lia)
        ltac:(change (scalar_half Index64 Index) with 9223372036854775808; lia)
        ltac:(change (scalar_half Index64 Index) with 9223372036854775808; unfold bstride in *; lia)
        ltac:(change (scalar_half Index64 Index) with 9223372036854775808; lia)
        Exec) as [f1 [e1 [K1 [Hdot TailRun]]]].
      (* Step 2: run affine epilogue via ep_tail_agree_affine *)
      set (idx_nat := Z.to_nat (row * lout + col)).
      set (acc_word := cs_event_word ids s cfg context (wf_event_before ev) xview wview (row / oc * bstride) (row mod oc * terms) col).
      assert (Hidx_eq : Z.of_nat idx_nat = row * lout + col) by (unfold idx_nat; lia).
      assert (Hidx_div : (idx_nat / oc_out_plane s)%nat = Z.to_nat row).
      { apply Nat2Z.inj; rewrite Nat2Z.inj_div, Hidx_eq, Z2Nat.id by lia; fold lout; symmetry; apply Z.div_unique with (r := col); lia. }
      assert (Hidx_mod : (idx_nat mod oc_out_plane s)%nat = Z.to_nat col).
      { apply Nat2Z.inj; rewrite Nat2Z.inj_mod, Hidx_eq, Z2Nat.id by lia; fold lout; symmetry; apply Z.mod_unique with (q := row); lia. }
      assert (Hidx_ch : ((idx_nat / oc_out_plane s) mod oc_out_channels s)%nat = Z.to_nat (row mod oc)).
      { apply Nat2Z.inj; rewrite Nat2Z.inj_mod, Hidx_div, Z2Nat.id by lia; rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia); reflexivity. }
      set (genv0 := ep_initial (wf_root syntax) (ct_dot syntax) (ct_fixed_values syntax ids s idx_nat) acc_word).
      assert (HndCore : NoDup [ct_dot syntax; wf_column syntax; wf_row syntax; tid_channel (csi_base ids)]).
      { clear - HndAll; cbn [app ct_fixed] in HndAll.
        inversion HndAll as [|? ? H1 N1]; subst; inversion N1 as [|? ? H2 N2]; subst;
          inversion N2 as [|? ? H3 N3]; subst; inversion N3 as [|? ? H4 _]; subst.
        repeat constructor; intro M; cbn in M;
          [apply H1|apply H2|apply H3|]; first [cbn; tauto|contradiction]. }
      assert (Hagree0 : ep_agree_affine (wf_root syntax) (ct_fixed syntax ids) (ct_initial_scope syntax) e1 genv0).
      { intros id S; unfold genv0, ep_initial, ct_fixed_values; cbn [ep_bind_fixed].
        inversion HndCore as [|? ? Hdc Nc]; subst; inversion Nc as [|? ? Hcr Nr]; subst; inversion Nr as [|? ? Hrc _]; subst.
        assert (Hdc1 : ct_dot syntax <> wf_column syntax) by (intro E; apply Hdc; left; symmetry; exact E).
        assert (Hdc2 : ct_dot syntax <> wf_row syntax) by (intro E; apply Hdc; right; left; symmetry; exact E).
        assert (Hdc3 : ct_dot syntax <> tid_channel (csi_base ids)) by (intro E; apply Hdc; right; right; left; symmetry; exact E).
        assert (Hcr1 : wf_column syntax <> wf_row syntax) by (intro E; apply Hcr; left; symmetry; exact E).
        assert (Hcr2 : wf_column syntax <> tid_channel (csi_base ids)) by (intro E; apply Hcr; right; left; symmetry; exact E).
        assert (Hrc1 : wf_row syntax <> tid_channel (csi_base ids)) by (intro E; apply Hrc; left; symmetry; exact E).
        unfold ep_in_scope_affine, ep_in_scope, ct_initial_scope, ct_fixed in S; cbn [eps_floats eps_conditions eps_indices In] in S.
        destruct S as [[[<-|[]]|[[]|[[]|[[<-|[<-|[<-|[]]]]|Hlit]]]]|Hic].
        - exists (ep_word_binding acc_word); split; [exact Hdot|unfold ep_update; rewrite Nat.eqb_refl; reflexivity].
        - exists (ScalarBinding (Bits Index col)); split; [apply K1; exact Hj|].
          unfold ep_update; rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Hdc1)),
            (proj2 (Nat.eqb_neq _ _) Hcr2), (proj2 (Nat.eqb_neq _ _) Hcr1), Nat.eqb_refl.
          unfold ep_index_binding; rewrite Hidx_mod, Z2Nat.id by lia; rewrite Small by lia; reflexivity.
        - exists (ScalarBinding (Bits Index row)); split; [apply K1, KC, KR; exact Hrow|].
          unfold ep_update; rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Hdc2)),
            (proj2 (Nat.eqb_neq _ _) Hrc1), Nat.eqb_refl.
          unfold ep_index_binding; rewrite Hidx_div, Z2Nat.id by lia; rewrite Small by lia; reflexivity.
        - exists (ScalarBinding (Bits Index (row mod oc))); split; [apply K1, KC; exact Hchan|].
          unfold ep_update; rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Hdc3)), Nat.eqb_refl.
          unfold ep_index_binding; rewrite Hidx_ch, Z2Nat.id by (apply Z.mod_pos_bound; lia).
          assert (Hmr : 0 <= row mod oc < 4611686018427387904) by (pose proof (Z.mod_pos_bound row oc Oc0); lia).
          rewrite Small by exact Hmr; reflexivity.
        - destruct (RootLits id Hlit) as [b [Eb Eg]].
          assert (Hnot4 : id <> ct_dot syntax /\ id <> wf_column syntax /\ id <> wf_row syntax /\ id <> tid_channel (csi_base ids)).
          { rewrite forallb_forall in Hnotlit; repeat split; intro E; subst id;
              [specialize (Hnotlit (ct_dot syntax) ltac:(left; reflexivity))|
               specialize (Hnotlit (wf_column syntax) ltac:(right; left; reflexivity))|
               specialize (Hnotlit (wf_row syntax) ltac:(right; right; left; reflexivity))|
               specialize (Hnotlit (tid_channel (csi_base ids)) ltac:(right; right; right; left; reflexivity))];
              rewrite Hlit in Hnotlit; discriminate. }
          exists b; split; [apply K1, Kept; exact Eb|].
          unfold ep_update; destruct Hnot4 as [N1 [N2 [N3 N4]]].
          rewrite (proj2 (Nat.eqb_neq _ _) N1), (proj2 (Nat.eqb_neq _ _) N4),
            (proj2 (Nat.eqb_neq _ _) N3), (proj2 (Nat.eqb_neq _ _) N2); exact Eg.
        - destruct (RootIdxConsts id Hic) as [b [Eb Eg]].
          assert (Hnot4 : id <> ct_dot syntax /\ id <> wf_column syntax /\ id <> wf_row syntax /\ id <> tid_channel (csi_base ids)).
          { rewrite forallb_forall in Hnotlit; repeat split; intro E; subst id;
              [specialize (Hnotlit (ct_dot syntax) ltac:(left; reflexivity))|
               specialize (Hnotlit (wf_column syntax) ltac:(right; left; reflexivity))|
               specialize (Hnotlit (wf_row syntax) ltac:(right; right; left; reflexivity))|
               specialize (Hnotlit (tid_channel (csi_base ids)) ltac:(right; right; right; left; reflexivity))];
              rewrite Hic, Bool.andb_false_r in Hnotlit; discriminate. }
          exists b; split; [apply K1, Kept; exact Eb|].
          unfold ep_update; destruct Hnot4 as [N1 [N2 [N3 N4]]].
          rewrite (proj2 (Nat.eqb_neq _ _) N1), (proj2 (Nat.eqb_neq _ _) N4),
            (proj2 (Nat.eqb_neq _ _) N3), (proj2 (Nat.eqb_neq _ _) N2); exact Eg. }
      assert (HidxValid0 : ep_indices_valid_affine (wf_root syntax) (ct_fixed syntax ids) (ct_initial_scope syntax) e1).
      { intros id [[]|[[<-|[<-|[<-|[]]]]|Hic]].
        - exists col; split; [apply K1; exact Hj|lia].
        - exists row; split; [apply K1, KC, KR; exact Hrow|lia].
        - exists (row mod oc); split; [apply K1, KC; exact Hchan|apply Z.mod_pos_bound; lia].
        - destruct (RootIdxNonneg id Hic) as [n [En Hn]]; exists n; split; [apply K1, Kept; exact En|exact Hn]. }
      assert (Hloads0 : ep_loads_valid cfg context (wf_event_before ev) e1
        (ct_env_load cfg context (listed_memory entries) env) (ep_tail_views epilogue)).
      { intros view Hvw; unfold ct_views_checkb in EpViews; apply Bool.andb_true_iff in EpViews as [Hfp Hsep].
        rewrite forallb_forall in Hfp; specialize (Hfp view Hvw).
        destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Parameters Hfp) as [d [Henvd _]].
        pose proof (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output Hsep
          view _ d Hvw Henvd eq_refl) as Hapart.
        exists d; split; [apply K1, Kept, RootKept; exact Henvd|].
        intros n; unfold ct_env_load; rewrite Henvd.
        rewrite (tc_load_word_frame _ _ _ _ d _ (Frame _ Hapart)); reflexivity. }
      assert (HoutValid0 : ep_output_valid (ct_base ids) (wf_column syntax) e1 idx_nat).
      { exists (row * lout), col; repeat split;
          [apply K1, KC; exact Hobase|apply K1; exact Hj|exact RL0|lia|
           change (scalar_half Index64 Index) with 9223372036854775808; lia|exact Hidx_eq]. }
      (* Dispatch trailing vs non-trailing tail *)
      assert (Hfinal_store : exists f2 e2 genv',
        ep_run_affine (ct_base ids) (wf_column syntax) (config_hardware cfg)
          (ct_env_load cfg context (listed_memory entries) env) idx_nat genv0 epilogue = Some genv' /\
        tc_keeps e1 e2 /\
        e2 (wf_value syntax) = genv' (wf_value syntax) /\
        genv' (wf_value syntax) <> None /\
        e2 (wf_index syntax) = Some (ScalarBinding (Bits Index (row * lout + col))) /\
        eval_region_in_context f2 Index64 cfg context YieldExit []
          (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [wf_index syntax]) (RegionEnd YieldExit []))
          e2 (wf_event_before ev) = Returned ([], wf_event_after ev)).
      { destruct trailing.
        - destruct Hsplit as [last [Htail Herase]].
          rewrite Htail, fold_right_app in TailRun; cbn [fold_right] in TailRun.
          destruct (ep_tail_agree_affine cfg context (wf_root syntax) (ct_base ids) (wf_column syntax)
            (ct_fixed syntax ids) (ct_env_load cfg context (listed_memory entries) env) idx_nat epilogue
            (ct_initial_scope syntax) scope' e1 genv0 f1 (wf_event_before ev)
            (RegionDo last (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [wf_index syntax]) (RegionEnd YieldExit [])))
            [] (wf_event_after ev) Context Escope Hagree0 HidxValid0 Hloads0 HoutValid0 TailRun)
            as [f2 [e2 [genv' [Hrun [K2 [Hagree2 Tail2]]]]]].
          destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail2) as [f3 [e3 [m3 [_ [Ilast Tail3]]]]].
          destruct (tc_erase_scalar_inv _ _ _ _ Herase) as [lop [-> [Hlop Hres_idx]]]; cbn in Hlop, Hres_idx.
          destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Ilast) as [vs [v [Hl [Hv [Hb ->]]]]].
          cbn [lookup_scalars] in Hl; unfold ct_base in Hl; rewrite (K2 _ _ (K1 _ _ (KC _ _ Hobase))), (K2 _ _ (K1 _ _ Hj)) in Hl;
            cbn [bind_execution] in Hl; injection Hl as <-.
          apply (tc_eval_binary _ _ Add) in Hv; [|exact Hlop|cbn; tauto].
          rewrite Hres_idx, Small in Hv by exact Hrc_small;
            cbn in Hv; subst v.
          pose proof (tc_keeps_fresh _ _ _ _ Hb) as K3; pose proof (tc_fresh _ _ _ _ Hb) as Hout3.
          pose proof (ep_value_in_scope_affine _ _ _ _ _ _ _ _ Escope Etailval) as HvalIn.
          destruct (Hagree2 (wf_value syntax) (or_introl (or_introl HvalIn))) as [bv [Ev2 Eg2]].
          exists f3, e3, genv'; repeat split.
          + exact Hrun.
          + intros x b Hx'; apply K3, K2, Hx'.
          + rewrite (K3 _ _ Ev2), Eg2; reflexivity.
          + rewrite Eg2; discriminate.
          + rewrite Hidx; exact Hout3.
          + exact Tail3.
        - destruct Hsplit as [Htail [o_instr [Ho_in Ho_erase]]].
          rewrite Htail in TailRun, Ho_in.
          destruct (ep_tail_agree_affine cfg context (wf_root syntax) (ct_base ids) (wf_column syntax)
            (ct_fixed syntax ids) (ct_env_load cfg context (listed_memory entries) env) idx_nat epilogue
            (ct_initial_scope syntax) scope' e1 genv0 f1 (wf_event_before ev)
            (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [wf_index syntax]) (RegionEnd YieldExit []))
            [] (wf_event_after ev) Context Escope Hagree0 HidxValid0 Hloads0 HoutValid0 TailRun)
            as [f2 [e2 [genv' [Hrun [K2 [Hagree2 Tail2]]]]]].
          pose proof (ep_value_in_scope_affine _ _ _ _ _ _ _ _ Escope Etailval) as HvalIn.
          destruct (Hagree2 (wf_value syntax) (or_introl (or_introl HvalIn))) as [bv [Ev2 Eg2]].
          pose proof (ep_tail_scope_affine_has_outidx _ _ _ _ _ _ _ _ _ Escope Ho_in Ho_erase) as HoutIn.
          destruct (Hagree2 (ct_out_index ids) (or_introl (or_intror (or_intror (or_introl HoutIn))))) as [bo [Eo2 Eog]].
          assert (HndEp : NoDup (ep_tail_results epilogue)).
          { clear - HndAll; cbn [app ct_fixed] in HndAll;
            repeat match type of HndAll with
            | NoDup (_ :: _) => inversion HndAll as [|? ? _ HndNext]; clear HndAll; rename HndNext into HndAll
            end; exact HndAll. }
          pose proof (ep_run_affine_outidx_value _ _ _ _ _ _ _ _ _ _ Hrun HndEp Ho_in Ho_erase) as Egout.
          rewrite Egout in Eog; injection Eog as <-.
          unfold ep_index_binding in Eo2; rewrite Hidx_eq, Small in Eo2 by exact Hrc_small.
          exists f2, e2, genv'; repeat split.
          + exact Hrun.
          + exact K2.
          + rewrite Ev2, Eg2; reflexivity.
          + rewrite Eg2; discriminate.
          + rewrite Hidx; exact Eo2.
          + exact Tail2. }
      destruct Hfinal_store as [f2 [e2 [genv' [Hrun [K2 [HvalEq [HvalSome [Hidx2 StoreRun]]]]]]]].
      (* Step 3: evaluate final store *)
      destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ StoreRun) as [f3 [e3 [m3 [_ [Istore EndRun]]]]].
      destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ EndRun) as [_ Hm3]; subst m3.
      unfold eval_instruction_in_context in Istore; rewrite Context in Istore; cbn [bind_execution] in Istore.
      assert (Hview2 : e2 (wf_view syntax) = Some (FloatingMemrefBinding Binary32 output_view)) by (apply K2, K1; exact ParentView).
      unfold lookup_runtime_view in Istore; rewrite Hview2 in Istore; cbn [bind_execution] in Istore.
      unfold lookup_binding in Istore; destruct (e2 (wf_value syntax)) as [sv|] eqn:Esv; cbn [bind_execution] in Istore; [|discriminate].
      cbn [lookup_scalars] in Istore; rewrite Hidx2 in Istore; cbn [bind_execution] in Istore.
      destruct sv as [sval|fval| |]; cbn [bind_execution] in Istore; try discriminate;
      match type of Istore with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g] =>
        destruct (eval_runtime_memref_store a b c d e f g) as [stored_mem|r| |r|r] eqn:Estore end;
        cbn [bind_execution] in Istore; try discriminate;
      injection Istore as _ Hsm; rewrite Hsm in Estore;
      destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides Estore)
        as [raw [allocation [Binding [Range [Present Written]]]]];
      try discriminate Binding; injection Binding as ->.
      (* Relate raw to ct_tail_word *)
      assert (Hword_eq : raw = ct_tail_word cfg context syntax ids s epilogue (listed_memory entries) env idx_nat
        (cs_source_word ids s cfg context (listed_memory entries) xview wview idx_nat)).
      { unfold ct_tail_word, ep_word_affine; rewrite Etailval.
        assert (Hacc_eq : acc_word = cs_source_word ids s cfg context (listed_memory entries) xview wview idx_nat).
        { unfold acc_word, cs_source_word; rewrite Hidx_eq; fold lout oc terms bstride.
          replace ((row * lout + col) / lout) with row by (apply Z.div_unique with (r := col); lia).
          replace ((row * lout + col) mod lout) with col by (apply Z.mod_unique with (q := row); lia).
          unfold cs_event_word; apply tc_zfold_ext; intros t a; unfold cs_event_step.
          rewrite (tc_load_word_frame _ _ _ _ wview _ FrameW), (tc_load_word_frame _ _ _ _ xview _ FrameX); reflexivity. }
        rewrite <- Hacc_eq; fold genv0; rewrite Hrun, <- HvalEq; reflexivity. }
      assert (Write : wf_event_write (view_allocation output_view) lout
        (ct_source_payload cfg context syntax ids s epilogue (listed_memory entries) env xview wview) ev).
      { exists allocation; split; [exact Present|rewrite Written].
        unfold wf_event_output; fold row col; rewrite Z2Nat.id by lia; fold idx_nat.
        unfold ct_source_payload; rewrite <- Hword_eq; reflexivity. }
      assert (NextFrame : subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after ev) (listed_memory entries)).
      { intros id Diff; rewrite Written; unfold subgroup_output_memory; rewrite replace_allocation_other by exact Diff; apply Frame; exact Diff. }
      destruct (IH TailCaps TailBnds NextFrame) as [Writes FinalFrame].
      split; [constructor; [exact Write|exact Writes]|exact FinalFrame]. }
  destruct (EventWrites (listed_memory entries) final events Chain Captures Bounds (fun _ _ => eq_refl)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split; [exact Returned|exists allocation; split; [exact Present|]].
  eapply wf_source_complete_bytes; [exact Chain|exact Writes|exact Present| |intros; apply encode_integer_length].
  rewrite Coverage, Z2Nat.inj_mul by lia; apply Permutation_refl.
Qed.
End TailKernel.

