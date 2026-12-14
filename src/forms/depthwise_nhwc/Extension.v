(** The depthwise frontend forms a flat NHWC loop with two interleaved
    row-major tap chains. Register contents shared by those chains remain
    shared after mapping. Each width-four vector group runs four independent
    copies of the original lane and retains a scalar tail. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR FloatingOps FloatingValue FloatingMode FloatingBits Scalar.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Forms.loop_parallelize Require Import Extension.
From Kcert.Forms.loop_vectorize Require Import Extension.
From Kcert.Forms.source_sequence Require Import Extension.
Import ListNotations.
Open Scope string_scope.

(** Follow SSA dependencies from the two final accumulators through their
    straight-line epilogues. A word that depends on both accumulators cannot
    be stored for either output. Checked source admission ensures fresh SSA
    identifiers and typed operands. *)
Definition dw_uses (known inputs : list nat) :=
  existsb (fun input => existsb (Nat.eqb input) known) inputs.

Definition dw_propagate result inputs known :=
  if dw_uses known inputs then result :: known else known.

Fixpoint dw_check_outputs (iv : nat) (first second outputs : list nat)
    (body : structured_region) : bool :=
  match body with
  | RegionEnd YieldExit [] =>
      match outputs with [a;b] => negb (Nat.eqb a b) | _ => false end
  | RegionDo (FloatingInstruction _ (FloatFMA _ _) _) _ => false
  | RegionDo (ScalarInstruction result _ inputs) rest
  | RegionDo (FloatingInstruction result _ inputs) rest =>
      dw_check_outputs iv (dw_propagate result inputs first)
                          (dw_propagate result inputs second) outputs rest
  | RegionDo (LoadInstruction _ _ [_]) rest => dw_check_outputs iv first second outputs rest
  | RegionDo (StoreInstruction view value [ix]) rest =>
      let belongs := match outputs with
        | [] => dw_uses first [value] && negb (dw_uses second [value])
        | [_] => dw_uses second [value] && negb (dw_uses first [value])
        | _ => false
        end in
      Nat.eqb ix iv && belongs && dw_check_outputs iv first second (view :: outputs) rest
  | _ => false
  end.

(** Both FMAs at a tap use the same weight and continue their own accumulator. *)
Fixpoint dw_check_chains (iv remaining : nat) (previous : option (nat*nat))
    (body : structured_region) : bool :=
  match remaining with
  | O => match previous with
         | Some (r0,r1) => dw_check_outputs iv [r0] [r1] [] body
         | None => false
         end
  | S n =>
    match body with
    | RegionDo (FloatingInstruction r0 (FloatFMA Binary32 NearestEven) [_; w0; a0])
        (RegionDo (FloatingInstruction r1 (FloatFMA Binary32 NearestEven) [_; w1; a1]) rest) =>
        Nat.eqb w0 w1 &&
          (match previous with
           | Some (p0,p1) => Nat.eqb a0 p0 && Nat.eqb a1 p1
           | None => Nat.eqb a0 a1
           end) && dw_check_chains iv n (Some (r0,r1)) rest
    | RegionDo (FloatingInstruction _ (FloatFMA _ _) _) _ => false
    | RegionDo (ScalarInstruction _ _ _) rest
    | RegionDo (FloatingInstruction _ _ _) rest
    | RegionDo (LoadInstruction _ _ [_]) rest => dw_check_chains iv remaining previous rest
    | _ => false
    end
  end.

Definition checked_depthwise_nhwc_extension target source selector schema
    (checked : checked_source_stage target source selector schema)
    (request : pass_parameters) : option (source_step target source selector schema checked) :=
  match parameter_sites request, parameter_integers request, parameter_strings request with
  | [site], [grid; block], [] =>
        match describe_serial_elementwise (checked_body _ _ _ _ checked) with
        | Some d =>
            if Nat.eqb site (List.length (elementwise_prefix d)) &&
               (dw_check_chains (elementwise_induction d) 9 None (elementwise_body d) ||
                dw_check_chains (elementwise_induction d) 25 None (elementwise_body d))
            then
              match checked_parallel_extension _ _ _ _ checked
                {| parameter_sites:=[site]; parameter_integers:=[grid;block]; parameter_strings:=[] |} with
              | Some mapped =>
                  match checked_vector_extension _ _ _ _ (step_checked _ _ _ _ _ mapped)
                    {| parameter_sites:=[(site+7)%nat]; parameter_integers:=[4%Z]; parameter_strings:=[] |} with
                  | Some grouped => Some (source_sequence_compose _ _ _ _ _ mapped grouped)
                  | None => None end
              | None => None end
            else None
        | None => None end
  | _, _, _ => None
  end.

Definition depthwise_nhwc_extension target selector schema : source_extension target selector schema :=
  {| source_extension_name := "conv.depthwise_nhwc"; source_extension_version := 1;
     source_extension_stage := NormalizedGpuStage;
     source_extension_apply := fun source checked =>
       checked_depthwise_nhwc_extension _ _ _ _ checked |}.

Theorem depthwise_nhwc_complete_memory : forall target source selector schema checked request step,
  checked_depthwise_nhwc_extension target source selector schema checked request = Some step ->
  checked_source_refinement _ _ _ _ _ checked (step_checked _ _ _ _ _ step).
Proof. intros; exact (step_refinement _ _ _ _ _ step). Qed.
