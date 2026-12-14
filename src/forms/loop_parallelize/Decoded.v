(** * Check the structural mapping against both actual decoded bodies.
    This correspondence retains the original constants and iteration body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps StructuredIR NormalizedDeclarations.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import admission.LaunchAdmission execution.StructuredEquality prefix.PurePrefix base.OperationQueries.
From Kcert.Forms.loop_parallelize Require Import Rewrite.
Import ListNotations.
Open Scope Z_scope.

Definition parallel_source_fresh_base source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some (parallel_fresh_base function) | _=>None end
  | _=>None end.
Definition parallel_decoded_identity kind id :=
  GpuIdentityInstruction id {|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;
    identity_operands:=[];identity_properties:=[]|} [].
Definition parallel_decoded_generated base :=
  [parallel_decoded_identity GpuBlockId base;
   parallel_decoded_identity GpuThreadId (base+1)%nat;
   parallel_decoded_identity GpuBlockDim (base+2)%nat;
   parallel_decoded_identity GpuGridDim (base+3)%nat;
   ScalarInstruction (base+4)%nat (index_arithmetic_operation IndexProduct) [base;(base+2)%nat];
   ScalarInstruction (base+5)%nat (index_arithmetic_operation IndexSum) [(base+4)%nat;(base+1)%nat];
   ScalarInstruction (base+6)%nat (index_arithmetic_operation IndexProduct) [(base+3)%nat;(base+2)%nat]].
Definition parallel_prepend prefix following := fold_right RegionDo following prefix.
Definition parallel_decoded_mapping base upper induction body following :=
  parallel_prepend (parallel_decoded_generated base)
    (RegionDo (ForInstruction (base+5)%nat upper (base+6)%nat induction [] [] [] [] body) following).
Definition parallel_decoded_constant instruction := match instruction with
  | ScalarInstruction id operation []=>match scalar_instruction operation,scalar_result operation with
      | Constant value,Index=>Some (id,value) | _,_=>None end
  | _=>None end.
Definition parallel_decoded_prefix instruction := match instruction with
  | ScalarInstruction _ operation []=>match scalar_instruction operation with Constant _=>true | _=>false end
  | FloatingInstruction _ operation []=>match operation with FloatConstant _ _=>true | _=>false end
  | _=>false end.
Fixpoint parallel_decoded_rewrite base site constants original {struct site} := match site,original with
  | O,RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd ReturnExit [])=>
      if parallel_has_constant constants lower 0 && parallel_has_constant constants step 1 then
        Some (parallel_decoded_mapping base upper induction body (RegionEnd ReturnExit [])) else None
  | S rest,RegionDo instruction following=>if parallel_decoded_prefix instruction then
      let next_constants:=match parallel_decoded_constant instruction with Some binding=>binding::constants | None=>constants end in
      match parallel_decoded_rewrite base rest next_constants following with
      | Some next=>Some (RegionDo instruction next) | None=>None end
    else None
  | _,_=>None end.

Definition parallel_decoded_correspondence base site original candidate :=
  match parallel_decoded_rewrite base site [] original with
  | Some expected=>structured_region_equalb expected candidate | None=>false end.
Theorem parallel_decoded_correspondence_sound : forall base site original candidate,
  parallel_decoded_correspondence base site original candidate=true ->
  parallel_decoded_rewrite base site [] original=Some candidate.
Proof.
  intros base site original candidate E;unfold parallel_decoded_correspondence in E.
  destruct (parallel_decoded_rewrite base site [] original) as [expected|] eqn:Eexpected;[|discriminate].
  apply structured_region_equalb_spec in E;subst;reflexivity.
Qed.

Lemma parallel_prepend_append : forall first second following,
  parallel_prepend (first++second) following=parallel_prepend first (parallel_prepend second following).
Proof. intros first second following;unfold parallel_prepend;apply fold_right_app. Qed.
Lemma parallel_decoded_prefix_pure : forall instruction,
  parallel_decoded_prefix instruction=true -> pure_prefix_instruction instruction=true.
Proof.
  intros instruction H;destruct instruction;try reflexivity;cbn in H;try discriminate.
  destruct operands;cbn in H;try discriminate;destruct operation;try discriminate;reflexivity.
Qed.
Theorem parallel_decoded_rewrite_shape : forall site base constants original candidate,
  parallel_decoded_rewrite base site constants original=Some candidate ->
  exists prefix lower upper step induction body,
    forallb pure_prefix_instruction prefix=true /\
    instruction_at_path [site] original=Some (ForInstruction lower upper step induction [] [] [] [] body) /\
    original=parallel_prepend prefix (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd ReturnExit [])) /\
    candidate=parallel_prepend (prefix++parallel_decoded_generated base)
      (RegionDo (ForInstruction (base+5)%nat upper (base+6)%nat induction [] [] [] [] body) (RegionEnd ReturnExit [])).
Proof.
  induction site as [|site IH];intros base constants original candidate E;destruct original as [kind ids|instruction following];cbn [parallel_decoded_rewrite] in E;try discriminate.
  - destruct instruction as [result operation operands|result view indices|view value indices|result view dimension|
      result source ty|result source offsets sizes steps ty|result operation operands|operation operands|
      condition results types yes no|lower upper step induction arguments initial results types body|result operation operands|name];
      cbn [parallel_decoded_rewrite] in E;try discriminate.
    destruct arguments;cbn [parallel_decoded_rewrite] in E;try discriminate.
    destruct initial;cbn [parallel_decoded_rewrite] in E;try discriminate.
    destruct results;cbn [parallel_decoded_rewrite] in E;try discriminate.
    destruct types;cbn [parallel_decoded_rewrite] in E;try discriminate.
    destruct following as [kind ids|next rest];cbn [parallel_decoded_rewrite] in E;try discriminate.
    destruct kind;destruct ids;cbn [parallel_decoded_rewrite] in E;try discriminate.
    cbn [parallel_decoded_rewrite] in E;destruct (_ && _)%bool eqn:Econtrols;[|discriminate].
    inversion E;subst candidate;exists [],lower,upper,step,induction,body;repeat split;reflexivity.
  - cbn [parallel_decoded_rewrite] in E.
    destruct (parallel_decoded_prefix instruction) eqn:Eprefix;[|discriminate].
    destruct (parallel_decoded_rewrite base site
      (match parallel_decoded_constant instruction with Some binding=>binding::constants|None=>constants end) following)
      as [next|] eqn:Enext;[|discriminate].
    inversion E;subst candidate;destruct (IH _ _ _ _ Enext)
      as [prefix [lower [upper [step [induction [body [Hpure [Hpath [Eoriginal Ecandidate]]]]]]]]].
    exists (instruction::prefix),lower,upper,step,induction,body;split.
    + cbn [forallb];rewrite (parallel_decoded_prefix_pure _ Eprefix),Hpure;reflexivity.
    + split;[exact Hpath|];split.
      * unfold parallel_prepend in *;cbn [fold_right];rewrite Eoriginal;reflexivity.
      * cbn [app];unfold parallel_prepend in *;cbn [fold_right];rewrite Ecandidate;reflexivity.
Qed.
