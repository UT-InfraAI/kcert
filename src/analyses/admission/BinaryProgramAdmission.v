(** * Binary source execution budgets with an exact checker bridge.
    Admission keeps bounds compact. The interpreter retains its existing
    instruction semantics and materializes fuel only when it executes. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission LoopTotality.
From Kcert.Analyses Require Import admission.LoopAdmission admission.ProgramAdmission.
Import ListNotations.
Open Scope Z_scope.
Fixpoint check_program_sequence_binary iw expected facts (allow_loop:bool) region : option (N*admission_facts) :=
  match region with
  | RegionEnd kind []=>if exit_eqb kind expected then Some (1%N,facts) else None
  | RegionDo instruction following=>
      match instruction with
      | ForInstruction lower upper step induction [] [] [] [] body=>
          if allow_loop then
            match derive_loop_geometry facts lower upper step with
            | Some geometry=>
                if check_loop_geometry iw facts lower upper step geometry && check_loop_body iw facts induction body geometry then
                  match check_program_sequence_binary iw expected facts false following with
                  | Some (rest,next)=>Some (N.succ (N.max rest (N.max (N.of_nat (admission_sequence_size body))
                      (Z.to_N (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))))),next)
                  | None=>None end
                else None
            | None=>None end
          else None
      | _=>match check_admission_instruction iw facts instruction with
          | Some middle=>match check_program_sequence_binary iw expected middle allow_loop following with
              | Some (rest,next)=>Some (N.succ rest,next) | None=>None end
          | None=>None end
      end
  | _=>None end.

Definition natural_admission_result (result:option (N*admission_facts)) :=
  match result with Some (budget,facts)=>Some (N.to_nat budget,facts) | None=>None end.
Theorem program_sequence_binary_bridge : forall region iw expected facts allow_loop,
  natural_admission_result (check_program_sequence_binary iw expected facts allow_loop region)=
    check_program_sequence iw expected facts allow_loop region.
Proof.
  induction region as [kind ids|instruction following IH];intros iw expected facts allow_loop.
  - destruct ids;cbn [check_program_sequence_binary check_program_sequence];[|reflexivity].
    destruct (exit_eqb kind expected);reflexivity.
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name];
      cbn [check_program_sequence_binary check_program_sequence];
      try (destruct (check_admission_instruction _ _ _) as [middle|];[|reflexivity];
        rewrite <-(IH iw expected middle allow_loop);
        destruct (check_program_sequence_binary _ _ _ _ _) as [[rest next]|];[|reflexivity];
        cbn [natural_admission_result];rewrite N2Nat.inj_succ;reflexivity).
    destruct arguments,initial,results,types;try reflexivity;destruct allow_loop;[|reflexivity].
    destruct (derive_loop_geometry facts lower upper step) as [geometry|];[|reflexivity].
    destruct (check_loop_geometry iw facts lower upper step geometry && check_loop_body iw facts induction body geometry);[|reflexivity].
    rewrite <-(IH iw expected facts false).
    destruct (check_program_sequence_binary _ _ _ _ _) as [[rest next]|];[|reflexivity].
    cbn [natural_admission_result];rewrite N2Nat.inj_succ,!N2Nat.inj_max,Nat2N.id,Z_N_nat;reflexivity.
Qed.
Theorem checked_binary_program_budget : forall iw expected facts allow_loop region budget next,
  check_program_sequence_binary iw expected facts allow_loop region=Some (budget,next) ->
  check_program_sequence iw expected facts allow_loop region=Some (N.to_nat budget,next).
Proof.
  intros;rewrite <-program_sequence_binary_bridge;rewrite H;reflexivity.
Qed.
