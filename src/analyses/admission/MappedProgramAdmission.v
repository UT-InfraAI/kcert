(** * Context-bound admission for generated indices and sequential mapped loops.
    These rules establish each thread's complete execution. A parallelization
    pass must additionally establish collective legality and source refinement. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  StructuredIR SequenceAdmission LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.LoopAdmission admission.LaunchAdmission admission.MappedLoopAdmission admission.ProgramAdmission admission.BinaryProgramAdmission admission.FloatToIntegerAdmission.
Import ListNotations.
Open Scope Z_scope.

Definition check_launch_admission_instruction_with_floats iw shape facts ffacts instruction :=
  match check_launch_admission_instruction iw shape facts instruction with
  | Some next => Some next
  | None => check_float_to_integer_instruction iw facts ffacts instruction
  end.

Fixpoint check_mapped_program_sequence_ext iw shape expected facts ffacts (allow_loop:bool) region : option (nat*admission_facts) :=
  match region with
  | RegionEnd kind []=>if exit_eqb kind expected then Some (1%nat,facts) else None
  | RegionDo instruction following=>
      match instruction with
      | ForInstruction lower upper step induction [] [] [] [] body=>
          if allow_loop then
            match derive_loop_geometry facts lower upper step with
            | Some geometry=>
                if check_mapped_loop_geometry iw facts lower upper step geometry &&
                   check_loop_body_with_floats iw facts ffacts induction body geometry then
                  match check_mapped_program_sequence_ext iw shape expected facts ffacts true following with
                  | Some (rest,next)=>Some (S (Nat.max rest (Nat.max (admission_sequence_size body)
                      (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)))),next)
                  | None=>None end
                else None
            | None=>None end
          else None
      | _=>match check_launch_admission_instruction_with_floats iw shape facts ffacts instruction with
          | Some middle=>match check_mapped_program_sequence_ext iw shape expected middle
              (update_float_facts ffacts instruction) allow_loop following with
              | Some (rest,next)=>Some (S rest,next) | None=>None end
          | None=>None end
      end
  | _=>None end.

Definition check_mapped_program_sequence iw shape expected facts allow_loop region :=
  check_mapped_program_sequence_ext iw shape expected facts [] allow_loop region.

Theorem mapped_program_sequence_ext_total : forall region iw cfg limits context shape expected facts ffacts allow_loop budget next base env memory fuel,
  check_mapped_program_sequence_ext iw shape expected facts ffacts allow_loop region=Some (budget,next) ->
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  admission_environment_models iw cfg (physical_access_context context) base facts env ->
  float_env_models env ffacts ->
  memory_initialized_extension base memory -> (budget<=fuel)%nat ->
  exists final,eval_region_in_context fuel iw cfg (PhysicalContext limits context) expected [] region env memory=Returned ([],final) /\
    memory_initialized_extension base final.
Proof.
  induction region as [kind ids|instruction following IH];intros iw cfg limits context shape expected facts ffacts allow_loop budget next base env memory fuel
    E Hcontext Hshape Henv Hff Hmemory Hfuel.
  - destruct ids;cbn [check_mapped_program_sequence_ext] in E;[|discriminate].
    destruct (exit_eqb kind expected) eqn:Eexit;[|discriminate].
    inversion E;subst budget next;destruct fuel as [|fuel];[lia|].
    exists memory;split;[|exact Hmemory].
    cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Eexit;reflexivity.
  - assert (Hordinary:forall middle rest,
      check_launch_admission_instruction_with_floats iw shape facts ffacts instruction=Some middle ->
      check_mapped_program_sequence_ext iw shape expected middle (update_float_facts ffacts instruction) allow_loop following=Some (rest,next) -> budget=S rest ->
      exists final,eval_region_in_context fuel iw cfg (PhysicalContext limits context) expected [] (RegionDo instruction following) env memory=Returned ([],final) /\
        memory_initialized_extension base final).
    { intros middle rest Einstruction Efollowing Ebudget;subst budget.
      destruct fuel as [|fuel];[lia|].
      assert (Hstep : exists local state,
        eval_instruction_in_context iw cfg (PhysicalContext limits context) fuel
          (eval_region_in_context fuel iw cfg (PhysicalContext limits context)) instruction env memory = Returned (local, state) /\
        admission_environment_models iw cfg (physical_access_context context) base middle local /\
        float_env_models local (update_float_facts ffacts instruction) /\
        memory_initialized_extension base state).
      { unfold check_launch_admission_instruction_with_floats in Einstruction.
        destruct (check_launch_admission_instruction iw shape facts instruction) as [m0|] eqn:E0.
        - inversion Einstruction; subst m0.
          destruct (launch_admission_instruction_total iw cfg limits context shape fuel
            (eval_region_in_context fuel iw cfg (PhysicalContext limits context))
            base facts env memory instruction middle Hcontext Hshape E0 Henv Hmemory)
            as [local [state [Es [Hl Hs]]]].
          exists local, state; repeat split; try assumption.
          eapply float_env_models_step; [eapply admission_env_no_poison; exact Henv | exact Es | exact Hff].
        - eapply float_to_integer_instruction_total; eassumption. }
      destruct Hstep as [local [state [Estep [Hlocal [Hff' Hstate]]]]].
      destruct (IH iw cfg limits context shape expected middle (update_float_facts ffacts instruction) allow_loop rest next base local state fuel
        Efollowing Hcontext Hshape Hlocal Hff' Hstate ltac:(lia)) as [final [Efinal Hfinal]].
      exists final;split;[|exact Hfinal].
      cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal. }
    destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name];
      cbn [check_mapped_program_sequence_ext] in E;
      try (destruct (check_launch_admission_instruction_with_floats _ _ _ _ _) as [middle|] eqn:Einstruction;[|discriminate];
        destruct (check_mapped_program_sequence_ext _ _ _ _ _ _ _) as [[rest finalfacts]|] eqn:Efollowing;[|discriminate];
        inversion E;subst budget finalfacts;eapply Hordinary;eassumption || reflexivity).
    destruct arguments,initial,results,types;try discriminate.
    destruct allow_loop;[|discriminate].
    destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;[|discriminate].
    destruct (check_mapped_loop_geometry iw facts lower upper step geometry &&
      check_loop_body_with_floats iw facts ffacts induction body geometry) eqn:Echecks;[|discriminate].
    destruct (check_mapped_program_sequence_ext iw shape expected facts ffacts true following) as [[rest finalfacts]|] eqn:Efollowing;[|discriminate].
    inversion E;subst budget finalfacts;apply Bool.andb_true_iff in Echecks as [Hgeometry Hbody].
    destruct fuel as [|fuel];[lia|].
    assert (Hrest:(rest<=fuel)%nat) by (pose proof (Nat.le_max_l rest
      (Nat.max (admission_sequence_size body) (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry))));lia).
    assert (Hbodyfuel:(admission_sequence_size body<=fuel)%nat) by
      (pose proof (Nat.le_max_l (admission_sequence_size body) (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)));
       pose proof (Nat.le_max_r rest (Nat.max (admission_sequence_size body)
         (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry))));lia).
    assert (Hloopfuel:(loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)<=fuel)%nat) by
      (pose proof (Nat.le_max_r (admission_sequence_size body) (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)));
       pose proof (Nat.le_max_r rest (Nat.max (admission_sequence_size body)
         (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry))));lia).
    destruct (checked_mapped_loop_execution_with_floats_total iw cfg (PhysicalContext limits context) base facts ffacts env memory lower upper step induction body geometry fuel
      Hcontext Hgeometry Hbody Henv Hff Hmemory Hbodyfuel Hloopfuel) as [state [Estep Hstate]].
    destruct (IH iw cfg limits context shape expected facts ffacts true rest next base env state fuel
      Efollowing Hcontext Hshape Henv Hff Hstate Hrest) as [final [Efinal Hfinal]].
    exists final;split;[|exact Hfinal].
    cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal.
Qed.

Theorem mapped_program_sequence_total : forall region iw cfg limits context shape expected facts allow_loop budget next base env memory fuel,
  check_mapped_program_sequence iw shape expected facts allow_loop region=Some (budget,next) ->
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  admission_environment_models iw cfg (physical_access_context context) base facts env ->
  memory_initialized_extension base memory -> (budget<=fuel)%nat ->
  exists final,eval_region_in_context fuel iw cfg (PhysicalContext limits context) expected [] region env memory=Returned ([],final) /\
    memory_initialized_extension base final.
Proof.
  intros. eapply mapped_program_sequence_ext_total; [exact H | exact H0 | exact H1 | exact H2 | apply float_env_models_nil | exact H3 | exact H4].
Qed.

Fixpoint check_mapped_program_sequence_binary_ext iw shape expected facts ffacts (allow_loop:bool) region : option (N*admission_facts) :=
  match region with
  | RegionEnd kind []=>if exit_eqb kind expected then Some (1%N,facts) else None
  | RegionDo instruction following=>
      match instruction with
      | ForInstruction lower upper step induction [] [] [] [] body=>
          if allow_loop then
            match derive_loop_geometry facts lower upper step with
            | Some geometry=>
                if check_mapped_loop_geometry iw facts lower upper step geometry &&
                   check_loop_body_with_floats iw facts ffacts induction body geometry then
                  match check_mapped_program_sequence_binary_ext iw shape expected facts ffacts true following with
                  | Some (rest,next)=>Some (N.succ (N.max rest (N.max (N.of_nat (admission_sequence_size body))
                      (Z.to_N (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))))),next)
                  | None=>None end
                else None
            | None=>None end
          else None
      | _=>match check_launch_admission_instruction_with_floats iw shape facts ffacts instruction with
          | Some middle=>match check_mapped_program_sequence_binary_ext iw shape expected middle
              (update_float_facts ffacts instruction) allow_loop following with
              | Some (rest,next)=>Some (N.succ rest,next) | None=>None end
          | None=>None end
      end
  | _=>None end.

Definition check_mapped_program_sequence_binary iw shape expected facts allow_loop region :=
  check_mapped_program_sequence_binary_ext iw shape expected facts [] allow_loop region.

Theorem mapped_program_sequence_binary_ext_bridge : forall region iw shape expected facts ffacts allow_loop,
  natural_admission_result (check_mapped_program_sequence_binary_ext iw shape expected facts ffacts allow_loop region)=
    check_mapped_program_sequence_ext iw shape expected facts ffacts allow_loop region.
Proof.
  induction region as [kind ids|instruction following IH];intros iw shape expected facts ffacts allow_loop.
  - destruct ids;cbn [check_mapped_program_sequence_binary_ext check_mapped_program_sequence_ext];[|reflexivity].
    destruct (exit_eqb kind expected);reflexivity.
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name];
      cbn [check_mapped_program_sequence_binary_ext check_mapped_program_sequence_ext];
      try (destruct (check_launch_admission_instruction_with_floats _ _ _ _ _) as [middle|];[|reflexivity];
        rewrite <-(IH iw shape expected middle (update_float_facts ffacts _) allow_loop);
        destruct (check_mapped_program_sequence_binary_ext _ _ _ _ _ _ _) as [[rest next]|];[|reflexivity];
        cbn [natural_admission_result];rewrite N2Nat.inj_succ;reflexivity).
    destruct arguments,initial,results,types;try reflexivity;destruct allow_loop;[|reflexivity].
    destruct (derive_loop_geometry facts lower upper step) as [geometry|];[|reflexivity].
    destruct (check_mapped_loop_geometry iw facts lower upper step geometry &&
      check_loop_body_with_floats iw facts ffacts induction body geometry);[|reflexivity].
    rewrite <-(IH iw shape expected facts ffacts true).
    destruct (check_mapped_program_sequence_binary_ext _ _ _ _ _ _ _) as [[rest next]|];[|reflexivity].
    cbn [natural_admission_result];rewrite N2Nat.inj_succ,!N2Nat.inj_max,Nat2N.id,Z_N_nat;reflexivity.
Qed.

Theorem mapped_program_sequence_binary_bridge : forall region iw shape expected facts allow_loop,
  natural_admission_result (check_mapped_program_sequence_binary iw shape expected facts allow_loop region)=
    check_mapped_program_sequence iw shape expected facts allow_loop region.
Proof.
  intros; apply mapped_program_sequence_binary_ext_bridge.
Qed.

Theorem checked_binary_mapped_program_budget : forall iw shape expected facts allow_loop region budget next,
  check_mapped_program_sequence_binary iw shape expected facts allow_loop region=Some (budget,next) ->
  check_mapped_program_sequence iw shape expected facts allow_loop region=Some (N.to_nat budget,next).
Proof.
  intros;rewrite <-mapped_program_sequence_binary_bridge;rewrite H;reflexivity.
Qed.
