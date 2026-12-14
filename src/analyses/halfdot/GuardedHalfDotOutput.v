(** A complete lazy output constructor for the guarded half-dot pass.
    These syntax and branch-selection lemmas precede source refinement and
    public registration. Freshness, totality, numerical coupling, and output
    framing are separate obligations of the checked pass constructor. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR
  RuntimeBinding RuntimeStructured RuntimeTypes ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.GuardedHalfDotSyntax readonly.ReadonlyRegion.
Import ListNotations.
Open Scope Z_scope.

Record guarded_half_dot_loop_shape := {
  guarded_loop_lower:nat;
  guarded_loop_upper:nat;
  guarded_loop_step:nat;
  guarded_loop_induction:nat;
  guarded_loop_original_seed:nat;
  guarded_loop_original_result:nat;
  guarded_loop_form:half_dot_form
}.
Record guarded_half_dot_output_ids := {
  guarded_output_half_zero:nat;
  guarded_output_true:nat;
  guarded_output_fast_half:nat;
  guarded_output_fast_valid:nat;
  guarded_output_wrapper_induction:nat;
  guarded_output_wrapper_carry:nat;
  guarded_output_choice:nat;
  guarded_output_fallback_half:nat
}.
Definition guarded_half_dot_source_loop shape :=
  ForInstruction (guarded_loop_lower shape) (guarded_loop_upper shape) (guarded_loop_step shape)
    (guarded_loop_induction shape) [half_dot_carry (half_dot_suffix (guarded_loop_form shape))]
    [guarded_loop_original_seed shape] [guarded_loop_original_result shape]
    [FloatingType Binary32] (half_dot_form_region (guarded_loop_form shape)).
Definition guarded_half_dot_output_constants guard ids := [
  FloatingInstruction (guarded_output_half_zero ids) (FloatConstant Binary16 0) [];
  ScalarInstruction (guarded_output_true ids)
    {|scalar_instruction:=Constant 1;scalar_operands:=[];
      scalar_result:=Integer W1;scalar_properties:=[]|} [];
  FloatingInstruction (guarded_dot_negative_constant guard)
    (FloatConstant Binary32 half_product_guard_negative_bits) [];
  FloatingInstruction (guarded_dot_positive_constant guard)
    (FloatConstant Binary32 half_product_guard_positive_bits) []
].
Definition guarded_half_dot_fast_loop shape guard ids :=
  ForInstruction (guarded_loop_lower shape) (guarded_loop_upper shape) (guarded_loop_step shape)
    (guarded_loop_induction shape)
    [half_dot_carry (half_dot_suffix (guarded_loop_form shape));guarded_dot_valid_carry guard]
    [guarded_output_half_zero ids;guarded_output_true ids]
    [guarded_output_fast_half ids;guarded_output_fast_valid ids]
    [FloatingType Binary16;ScalarType (Integer W1)]
    (guarded_half_dot_form_region (guarded_loop_form shape) guard).
Definition guarded_half_dot_exact_fallback shape ids :=
  RegionDo (guarded_half_dot_source_loop shape)
    (RegionDo (FloatingInstruction (guarded_output_fallback_half ids) (FloatTruncate NearestEven)
      [guarded_loop_original_result shape])
      (RegionEnd YieldExit [guarded_output_fallback_half ids])).
Definition guarded_half_dot_lazy_choice shape ids :=
  IfInstruction (guarded_output_fast_valid ids) [guarded_output_choice ids] [FloatingType Binary16]
    (RegionEnd YieldExit [guarded_output_wrapper_carry ids])
    (guarded_half_dot_exact_fallback shape ids).
Definition guarded_half_dot_selection_loop shape ids original_half_result :=
  ForInstruction (guarded_loop_lower shape) (guarded_loop_step shape) (guarded_loop_step shape)
    (guarded_output_wrapper_induction ids) [guarded_output_wrapper_carry ids]
    [guarded_output_fast_half ids] [original_half_result] [FloatingType Binary16]
    (RegionDo (guarded_half_dot_lazy_choice shape ids) (RegionEnd YieldExit [guarded_output_choice ids])).
Definition guarded_half_dot_output_region shape guard ids original_half_result following :=
  fold_right RegionDo
    (RegionDo (guarded_half_dot_fast_loop shape guard ids)
      (RegionDo (guarded_half_dot_selection_loop shape ids original_half_result) following))
    (guarded_half_dot_output_constants guard ids).

Lemma readonly_original_half_dot : forall form,
  forallb readonly_primitiveb (half_dot_prefix form)=true ->
  readonly_regionb (half_dot_form_region form)=true.
Proof.
  intros [prefix tail] Readonly;unfold half_dot_form_region;cbn [half_dot_prefix half_dot_suffix].
  induction prefix as [|instruction prefix IH];cbn in *.
  - reflexivity.
  - apply Bool.andb_true_iff in Readonly as [Head Rest];specialize (IH Rest).
    destruct instruction;cbn in Head |- *;try discriminate;exact IH.
Qed.
Theorem guarded_half_dot_fallback_readonly : forall shape ids,
  forallb readonly_primitiveb (half_dot_prefix (guarded_loop_form shape))=true ->
  readonly_regionb (guarded_half_dot_exact_fallback shape ids)=true.
Proof.
  intros;unfold guarded_half_dot_exact_fallback,guarded_half_dot_source_loop;
    cbn [readonly_regionb readonly_instructionb];rewrite (readonly_original_half_dot _ H);reflexivity.
Qed.
Theorem guarded_half_dot_selection_readonly : forall shape ids output,
  forallb readonly_primitiveb (half_dot_prefix (guarded_loop_form shape))=true ->
  readonly_instructionb (guarded_half_dot_selection_loop shape ids output)=true.
Proof.
  intros;unfold guarded_half_dot_selection_loop,guarded_half_dot_lazy_choice;
    cbn [readonly_instructionb readonly_regionb];rewrite (guarded_half_dot_fallback_readonly shape ids H);reflexivity.
Qed.
Theorem guarded_half_dot_fast_readonly : forall shape guard ids,
  forallb readonly_primitiveb (half_dot_prefix (guarded_loop_form shape))=true ->
  readonly_instructionb (guarded_half_dot_fast_loop shape guard ids)=true.
Proof. intros;unfold guarded_half_dot_fast_loop;apply guarded_half_dot_form_readonly;exact H. Qed.

(** Actual Boolean selection never executes the unselected branch. The false
    callback contains the complete original loop from its original seed. *)
Theorem guarded_half_choice_true : forall iw types yes no memory,
  eval_runtime_if iw types (guarded_dot_flag_value true) yes no memory=
    check_runtime_region_result iw types (yes memory).
Proof. intros [];intros;reflexivity. Qed.
Theorem guarded_half_choice_false : forall iw types yes no memory,
  eval_runtime_if iw types (guarded_dot_flag_value false) yes no memory=
    check_runtime_region_result iw types (no memory).
Proof. intros [];intros;reflexivity. Qed.
Theorem guarded_half_fallback_original_seed : forall shape ids,
  guarded_half_dot_exact_fallback shape ids=
  RegionDo (ForInstruction (guarded_loop_lower shape) (guarded_loop_upper shape) (guarded_loop_step shape)
    (guarded_loop_induction shape) [half_dot_carry (half_dot_suffix (guarded_loop_form shape))]
    [guarded_loop_original_seed shape] [guarded_loop_original_result shape]
    [FloatingType Binary32] (half_dot_form_region (guarded_loop_form shape)))
    (RegionDo (FloatingInstruction (guarded_output_fallback_half ids) (FloatTruncate NearestEven)
      [guarded_loop_original_result shape]) (RegionEnd YieldExit [guarded_output_fallback_half ids])).
Proof. reflexivity. Qed.
