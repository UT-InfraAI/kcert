(** Each original #34 volumetric phase owns one dense slice of the same
    identity output allocation. The caller's active row count may be smaller
    than the slice's fixed capacity. *)
From Stdlib Require Import Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StaticTypes ExecutionOutcome RuntimeBinding RuntimeStructured
  StructuredIR FloatingOps FloatingConversions NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Tf32ConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveKernel Tf32ConvTemplate Tf32ConvRecipe
  Tf32ConvEpilogueTemplate Tf32ConvEpilogueEvent WgmmaPhaseStoreEvent.
Import ListNotations.
Local Open Scope Z_scope.

Definition vps_plane := 18513.
Definition vps_rows := 2048.
Definition vps_slice_words := vps_rows * vps_plane.
Definition vps_words := 8 * vps_slice_words.
Definition vps_sink (phase : Z) (index : nat) := Some (phase * vps_slice_words + Z.of_nat index).

Lemma vps_sink_range phase active row site :
  0 <= phase < 8 -> 0 <= row < active -> active <= vps_rows -> 0 <= site < vps_plane ->
  phase * vps_slice_words <= phase * vps_slice_words + row * vps_plane + site < (phase + 1) * vps_slice_words /\
  0 <= phase * vps_slice_words + row * vps_plane + site < vps_words.
Proof. unfold vps_words,vps_slice_words,vps_rows,vps_plane;lia. Qed.

Lemma vps_active_index phase active index :
  0 <= active <= vps_rows -> Z.of_nat index < active * vps_plane ->
  4 * (phase * vps_slice_words) <= 4 * (phase * vps_slice_words + Z.of_nat index) /\
  4 * (phase * vps_slice_words + Z.of_nat index) + 4 <= 4 * (phase * vps_slice_words + active * vps_plane).
Proof.
  unfold vps_plane;pose proof (Nat2Z.is_nonneg index);lia.
Qed.

Definition vps_parse_tail region :=
  let '(prefix,rest) := wf_take_straight region in
  match rev prefix,rest with
  | shift::dense::epilogue, RegionDo (StoreInstruction view value [address]) (RegionEnd YieldExit []) =>
    Some (rev (dense::epilogue),view,value,tc_result dense,(shift,address))
  | _,_ => None
  end.

Definition vps_finish syntax shift address :=
  RegionDo shift (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [address]) (RegionEnd YieldExit [])).

Definition vps_column syntax shift address :=
  wf_column_with syntax (wf_after_fold_with syntax (vps_finish syntax shift address)).

Definition vps_body syntax shift address := wf_kernel_with syntax (vps_column syntax shift address).

Record vps_recipe := {
  vps_original : normalized_function;
  vps_decoded : decoded_function;
  vps_syntax : warp_fold_syntax;
  vps_ids : tg_ids;
  vps_shape : tg_shape;
  vps_epilogue : list structured_instruction;
  vps_phase : Z;
  vps_shift : structured_instruction;
  vps_address : nat;
  vps_input : nat;
  vps_weight : nat;
  vps_output : nat;
  vps_active : nat
}.

Definition vps_shape_checkb shape :=
  Nat.eqb (tg_depth shape) 16 && Nat.eqb (tg_height shape) 32 && Nat.eqb (tg_width shape) 1024 &&
  Nat.eqb (tg_in_channels shape) 1 && Nat.eqb (tg_out_channels shape) 64 &&
  Nat.eqb (tg_kernel_d shape) 2 && Nat.eqb (tg_kernel_h shape) 2 && Nat.eqb (tg_kernel_w shape) 64 &&
  Nat.eqb (tg_out_d shape) 17 && Nat.eqb (tg_out_h shape) 33 && Nat.eqb (tg_out_w shape) 33 &&
  Z.eqb (Z.of_nat (tg_out_plane shape)) vps_plane && negb (tg_bias shape).

Definition vps_identity_checkb syntax epilogue :=
  let word := tge_dot syntax in
  match epilogue with
  | [test;select]=>let condition:=tc_result test in
    tc_instructions_equalb epilogue
      [FloatingInstruction condition (FloatCompare Binary32 FloatOrderedGreater) [word;word];
       FloatingInstruction (wf_value syntax) (FloatSelect Binary32) [condition;word;word]]
  | _=>false end.

Definition vps_check_recipe function : option vps_recipe :=
  match decode_normalized_function Index64 function with
  | Some decoded =>
    let body := decoded_body (decoded_function_region decoded) in
    let parameters := decoded_function_parameters decoded in
    match wf_parse_with vps_parse_tail body with
    | Some (syntax,(shift,address)) =>
      let offset := tc_operand shift 1 in
      match tg_root_index (wf_root syntax) offset,tge_source_recipe parameters (wf_kernel syntax) with
      | Some start,Some (parsed,ids,shape,(input,weight,output,active),epilogue,[]) =>
        let phase := start / vps_slice_words in
        if (0 <=? phase) && (phase <? 8) && (start =? phase * vps_slice_words) &&
           tc_instructions_equalb [tc_erase shift] [ScalarInstruction address (tc_index_op Add) [wf_index parsed;offset]] &&
           vps_shape_checkb shape && vps_identity_checkb parsed epilogue &&
           tc_constant_is (wf_root parsed) offset Index start &&
           structured_region_equalb body (vps_body parsed shift address)
        then Some {|vps_original:=function;vps_decoded:=decoded;vps_syntax:=parsed;vps_ids:=ids;
                    vps_shape:=shape;vps_epilogue:=epilogue;vps_phase:=phase;
                    vps_shift:=shift;vps_address:=address;vps_input:=input;vps_weight:=weight;
                    vps_output:=output;vps_active:=active|}
        else None
      | _,_ => None
      end
    | None => None
    end
  | None => None
  end.

Theorem vps_check_recipe_sound function recipe :
  vps_check_recipe function = Some recipe ->
  let syntax := vps_syntax recipe in
  let offset := tc_operand (vps_shift recipe) 1 in
  decode_normalized_function Index64 function = Some (vps_decoded recipe) /\
  decoded_body (decoded_function_region (vps_decoded recipe)) =
    vps_body syntax (vps_shift recipe) (vps_address recipe) /\
  0 <= vps_phase recipe < 8 /\
  tg_root_index (wf_root syntax) offset = Some (vps_phase recipe * vps_slice_words) /\
  tc_erase (vps_shift recipe) = ScalarInstruction (vps_address recipe) (tc_index_op Add) [wf_index syntax;offset] /\
  vps_shape_checkb (vps_shape recipe) = true /\
  vps_identity_checkb syntax (vps_epilogue recipe) = true /\
  tge_epilogue syntax (vps_ids recipe) = Some (vps_epilogue recipe) /\
  tge_source_checkb syntax (vps_ids recipe) (vps_shape recipe) (vps_epilogue recipe) = true /\
  exists dense,tge_source_recipe (decoded_function_parameters (vps_decoded recipe)) dense=
    Some (syntax,vps_ids recipe,vps_shape recipe,(vps_input recipe,vps_weight recipe,vps_output recipe,vps_active recipe),
      vps_epilogue recipe,[]).
Proof.
  unfold vps_check_recipe;destruct (decode_normalized_function Index64 function) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (wf_parse_with vps_parse_tail _) as [[syntax [shift address]]|];[|discriminate].
  destruct (tg_root_index _ _) as [start|];[|discriminate].
  destruct (tge_source_recipe _ _) as [[[[[[parsed ids] shape] [[[input weight] output] active]] epilogue] views]|] eqn:Dense;
    [|discriminate].
  destruct views;[|discriminate].
  destruct (_ && structured_region_equalb _ _) eqn:Checks;[|discriminate].
  intros [= <-]. cbn [vps_decoded vps_syntax vps_ids vps_shape vps_epilogue vps_phase vps_shift vps_address
    vps_input vps_weight vps_output vps_active].
  repeat rewrite andb_true_iff in Checks.
  destruct Checks as [[[[[[[Low High] Base] Shift] Shape] Identity] Literal] Body].
  apply Z.leb_le in Low;apply Z.ltb_lt in High;apply Z.eqb_eq in Base.
  apply tc_instructions_equalb_spec in Shift;injection Shift as Shift.
  apply structured_region_equalb_spec in Body.
  destruct (tge_source_recipe_sound _ _ _ _ _ _ _ _ _ _ _ Dense) as [_ [_ [_ [Epilogue [Source _]]]]].
  repeat split;try assumption;try reflexivity.
  - rewrite <- Base. unfold tc_constant_is in Literal. unfold tg_root_index.
    destruct (tc_root_constant _ _ _) as [literal|];[|discriminate].
    now apply Z.eqb_eq in Literal as ->.
  - exists (wf_kernel syntax);exact Dense.
Qed.

Lemma vps_check_original function recipe :
  vps_check_recipe function=Some recipe -> vps_original recipe=function.
Proof.
  unfold vps_check_recipe.
  destruct (decode_normalized_function _ _) as [decoded|];[|discriminate].
  destruct (wf_parse_with _ _) as [[syntax [shift address]]|];[|discriminate].
  destruct (tg_root_index _ _) as [start|];[|discriminate].
  destruct (tge_source_recipe _ _) as [[[[[[parsed ids] shape] [[[input weight] output] active]] epilogue] views]|];
    [|discriminate].
  destruct views;[|discriminate].
  destruct (_ && structured_region_equalb _ _);[intros [= <-];reflexivity|discriminate].
Qed.

Definition vps_address_at recipe row pixel := Some (vps_phase recipe * vps_slice_words + row * vps_plane + pixel).

Definition vps_serial_recipeb source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [f]=>match vps_check_recipe f with Some _=>true | None=>false end | _=>false end
  | _=>false end.

Lemma vps_checked_plane shape : vps_shape_checkb shape=true -> Z.of_nat (tg_out_plane shape)=vps_plane.
Proof.
  unfold vps_shape_checkb;repeat rewrite andb_true_iff. intros H.
  apply Z.eqb_eq;tauto.
Qed.

Lemma vps_finish_run function recipe cfg context fuel env memory after rows row pixel :
  vps_check_recipe function = Some recipe ->
  0 <= rows <= vps_rows -> 0<=row<rows -> 0<=pixel<Z.of_nat (tg_out_plane (vps_shape recipe)) ->
  check_execution_context Index64 context=Returned tt ->
  env (wf_index (vps_syntax recipe))=Some (ScalarBinding (Bits Index (row*Z.of_nat (tg_out_plane (vps_shape recipe))+pixel))) ->
  (forall id v,tc_constant_is (wf_root (vps_syntax recipe)) id Index v=true -> 0<=v<9223372036854775808 ->
    env id=Some (ScalarBinding (Bits Index v))) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (vps_finish (vps_syntax recipe) (vps_shift recipe) (vps_address recipe)) env memory=Returned ([],after) ->
  let addr := vps_phase recipe * vps_slice_words + row * vps_plane + pixel in
  exists remaining local,tc_keeps env local /\
    local (vps_address recipe)=Some (ScalarBinding (Bits Index addr)) /\
    eval_region_in_context remaining Index64 cfg context YieldExit []
      (RegionDo (StoreInstruction (wf_view (vps_syntax recipe)) (wf_value (vps_syntax recipe)) [vps_address recipe])
        (RegionEnd YieldExit [])) local memory=Returned ([],after).
Proof.
  intros Check Rows Row Pixel Context Dense Constants Run addr.
  destruct (vps_check_recipe_sound _ _ Check) as [_ [_ [Phase [Offset [Erased [Shape _]]]]]].
  rewrite (vps_checked_plane _ Shape) in Dense,Pixel.
  set (offset := tc_operand (vps_shift recipe) 1) in *.
  assert (Start : env offset=Some (ScalarBinding (Bits Index (vps_phase recipe * vps_slice_words)))).
  { apply Constants.
    - unfold tg_root_index in Offset. unfold tc_constant_is. rewrite Offset;apply Z.eqb_refl.
    - unfold vps_slice_words,vps_rows,vps_plane;lia. }
  destruct (tc_erase_scalar_inv _ _ _ _ Erased) as [operation [Shift [Opcode Types]]].
  unfold vps_finish in Run. rewrite Shift in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [local [after_write [_ [Step Store]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [operands [word [Lookup [Operation [Bound ->]]]]].
  cbn [lookup_scalars] in Lookup;rewrite Dense,Start in Lookup;cbn [bind_execution] in Lookup;injection Lookup as <-.
  apply (tc_eval_binary _ _ Add) in Operation;[|exact Opcode|cbn;tauto].
  unfold addr in *. rewrite Types, tc_index_value in Operation.
  { cbn [tc_binary_value] in Operation;subst word. exists f,local;repeat split;try assumption.
    - eapply tc_keeps_fresh;eassumption.
    - rewrite (tc_fresh _ _ _ _ Bound).
      match goal with
      | |- Some (ScalarBinding (Bits Index ?lhs)) = Some (ScalarBinding (Bits Index ?rhs)) =>
        let Same := fresh in assert (Same : lhs = rhs) by ring; now rewrite Same
      end. }
  change (scalar_half Index64 Index) with 9223372036854775808.
  unfold vps_slice_words,vps_rows,vps_plane in *;cbn [tc_binary_value];lia.
Qed.

Theorem vps_phase_write_frame phase active outputs payload cells address :
  0 <= active <= vps_rows ->
  Forall (fun i => Z.of_nat i < active * vps_plane) outputs ->
  (forall i, In i outputs -> length (payload i) = 4%nat) ->
  (address < 4 * phase * vps_slice_words \/ 4 * (phase * vps_slice_words + active * vps_plane) <= address) ->
  tgi_reference_cells payload (vps_sink phase) outputs cells address = cells address.
Proof.
  intros Activity Inside. induction Inside as [|i rest Active More IH];intros Words Outside;[reflexivity|].
  cbn [tgi_reference_cells tgi_write_cells vps_sink].
  pose proof (vps_active_index phase active i Activity Active) as [L R].
  rewrite write_bytes_frame.
  - apply IH;[intros;apply Words;right;assumption|exact Outside].
  - rewrite Words by (left;reflexivity).
    change (address < 4 * (phase * vps_slice_words + Z.of_nat i) \/
      4 * (phase * vps_slice_words + Z.of_nat i) + 4 <= address).
    replace (4 * phase * vps_slice_words) with (4 * (phase * vps_slice_words)) in Outside by ring.
    destruct Outside;[left|right];lia.
Qed.

Theorem vps_phase_preserves_sibling phase sibling active outputs payload cells address :
  0 <= phase < 8 -> 0 <= sibling < 8 -> phase <> sibling -> 0 <= active <= vps_rows ->
  Forall (fun i => Z.of_nat i < active * vps_plane) outputs ->
  (forall i, In i outputs -> length (payload i) = 4%nat) ->
  4 * sibling * vps_slice_words <= address < 4 * (sibling + 1) * vps_slice_words ->
  tgi_reference_cells payload (vps_sink phase) outputs cells address = cells address.
Proof.
  intros Phase Sibling Distinct Rows Offsets Words Range.
  apply vps_phase_write_frame with (active:=active);try assumption.
  unfold vps_slice_words,vps_rows,vps_plane in *;lia.
Qed.

Theorem vps_source_store function recipe cfg context :
  vps_check_recipe function = Some recipe ->
  let syntax := vps_syntax recipe in
  tg_scatter_event syntax (vps_ids recipe) (vps_shape recipe) cfg context (vps_epilogue recipe)
    (vps_address_at recipe) (fun current => vps_column current (vps_shift recipe) (vps_address recipe))
    (fun rows => 0 <= rows <= vps_rows).
Proof.
  intros Check syntax.
  destruct (vps_check_recipe_sound _ _ Check) as [_ [_ [_ [_ [_ [_ [_ [Epilogue [Source _]]]]]]]]].
  unfold vps_column.
  apply (tg_source_store_with_sink _ _ _ _ _ _ _ _ _ (vps_address recipe)).
  - now apply tge_source_checkb_sound.
  - intros f env mem after rows row pixel Rows Row Pixel Context Dense Constants Run.
    eapply vps_finish_run;eassumption.
Qed.

Lemma vps_source_index function recipe index :
  vps_check_recipe function = Some recipe ->
  tg_scatter_index (vps_shape recipe) (vps_address_at recipe) index = vps_sink (vps_phase recipe) index.
Proof.
  intros Check.
  destruct (vps_check_recipe_sound _ _ Check) as [_ [_ [_ [_ [_ [Shape _]]]]]].
  unfold tg_scatter_index,vps_address_at,vps_sink;rewrite (vps_checked_plane _ Shape).
  pose proof (Z.div_mod (Z.of_nat index) vps_plane ltac:(unfold vps_plane;lia)) as Split.
  replace (Z.of_nat index / vps_plane * vps_plane) with (vps_plane * (Z.of_nat index / vps_plane)) by ring.
  rewrite <- Z.add_assoc, <- Split. reflexivity.
Qed.
