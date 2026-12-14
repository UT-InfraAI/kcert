(** * Void loops as iteration relations, and overwriting FP32 stores.
    A completed loop without carries or results runs its body once per index
    from its lower bound by its step. Two FP32 slots of one allocation at
    offsets that are multiples of four are equal or disjoint; a store to an
    observed or a disjoint slot extends a numerical observation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingNumericalBudget FloatingResult ExecutionOutcome
  RuntimeBinding RuntimeTypes RuntimeStructured Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Analyses.memory Require Import NumericalOutputStore.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer.
Import ListNotations.
Open Scope Z_scope.

Inductive void_steps (body:Z->byte_memory->byte_memory->Prop) (upper step:Z) : Z->nat->byte_memory->byte_memory->Prop :=
| void_stop : forall index memory,upper<=index -> void_steps body upper step index O memory memory
| void_next : forall index count memory middle final,index<upper -> body index memory middle ->
    void_steps body upper step (index+step) count middle final -> void_steps body upper step index (S count) memory final.

Lemma run_void_steps : forall fuel iw (body:runtime_loop_body) lower upper step memory out final,
  run_runtime_for fuel iw [] body lower upper step [] memory=Returned (out,final) ->
  out=[] /\ exists count,(count<=fuel)%nat /\
    void_steps (fun index memory next=>body index [] memory=Returned ([],next)) upper step lower count memory final.
Proof.
  induction fuel as [|fuel IH];intros iw body lower upper step memory out final Run;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run.
  - destruct (lower<?upper) eqn:Active;[discriminate|].
    inversion Run;subst;split;[reflexivity|];exists O;split;[lia|];constructor;apply Z.ltb_ge;exact Active.
  - destruct (lower<?upper) eqn:Active.
    + destruct (signed_index_rangeb iw (lower+step));[|discriminate].
      unfold check_typed_region_result in Run.
      destruct (body lower [] memory) as [[values state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
      destruct (runtime_arguments_check iw [] values) eqn:Typed;[|discriminate].
      destruct values;[|discriminate].
      destruct (IH iw body (lower+step) upper step state out final Run) as [-> [count [Count Steps]]].
      split;[reflexivity|];exists (S count);split;[lia|].
      econstructor;[apply Z.ltb_lt;exact Active|exact Step|exact Steps].
    + inversion Run;subst;split;[reflexivity|];exists O;split;[lia|];constructor;apply Z.ltb_ge;exact Active.
Qed.

(** A completed void loop instruction. *)
Theorem void_loop_run : forall iw cfg context fuel run header body env memory local final,
  eval_instruction_in_context iw cfg context fuel run (render_void_loop header body) env memory=Returned (local,final) ->
  local=env /\ exists lower upper step count,fma_loop_bounds iw env header=Returned (lower,upper,step) /\ 0<step /\
    (count<=fuel)%nat /\
    void_steps (fun index memory next=>exists start,
      bind_runtime_values env [loop_induction header] [ScalarBinding (make_bits iw Index index)]=Returned start /\
      run YieldExit [] body start memory=Returned ([],next)) upper step lower count memory final.
Proof.
  intros iw cfg context fuel run header body env memory local final Run.
  unfold render_void_loop,eval_instruction_in_context in Run.
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run;try discriminate.
  unfold fma_loop_bounds.
  destruct (lookup_scalar env (loop_lower header)) as [lo| | | |];cbn [bind_execution] in Run|-*;try discriminate.
  destruct (lookup_scalar env (loop_upper header)) as [hi| | | |];cbn [bind_execution] in Run|-*;try discriminate.
  destruct (lookup_scalar env (loop_step header)) as [st| | | |];cbn [bind_execution] in Run|-*;try discriminate.
  cbn [lookup_bindings bind_execution length Nat.eqb andb] in Run.
  unfold bind_instruction_results in Run.
  destruct (eval_runtime_for fuel iw [] _ lo hi st [] memory) as [[out state]| | | |] eqn:Loop;cbn [bind_execution] in Run;try discriminate.
  unfold eval_runtime_for,eval_typed_for in Loop.
  destruct (scalar_arguments_check iw [Index;Index;Index] [lo;hi;st] && runtime_arguments_check iw [] []);[|discriminate].
  destruct lo as [? lo|],hi as [? hi|],st as [? st|];try discriminate.
  destruct (0<?signed_bits iw Index st) eqn:Positive;[|discriminate].
  destruct (run_void_steps fuel iw _ _ _ _ memory out state Loop) as [-> [count [Count Steps]]].
  cbn [bind_runtime_values bind_execution] in Run;injection Run as <- <-.
  split;[reflexivity|].
  exists (signed_bits iw Index lo),(signed_bits iw Index hi),(signed_bits iw Index st),count.
  split;[reflexivity|];split;[apply Z.ltb_lt;exact Positive|];split;[exact Count|].
  clear Loop Count;induction Steps as [index memory Stop|index count memory middle final Active Step Steps IH].
  - constructor;exact Stop.
  - econstructor;[exact Active| |exact IH].
    cbn beta in Step.
    destruct (bind_runtime_values env [loop_induction header] [ScalarBinding (make_bits iw Index index)]) as [start| | | |];
      cbn [bind_execution] in Step;try discriminate.
    exists start;split;[reflexivity|exact Step].
Qed.

(** ** Overwriting stores *)
Definition floating_slot_eqb (first second:floating_output_slot) :=
  (floating_format_eqb (output_format first) (output_format second) &&
   Nat.eqb (output_allocation first) (output_allocation second) &&
   Z.eqb (output_offset first) (output_offset second))%bool.
Lemma floating_slot_eqb_spec : forall first second,floating_slot_eqb first second=true <-> first=second.
Proof.
  intros [f1 a1 o1] [f2 a2 o2];unfold floating_slot_eqb;cbn.
  rewrite !Bool.andb_true_iff,Nat.eqb_eq,Z.eqb_eq.
  split.
  - intros [[F A] O];destruct f1,f2;cbn in F;try discriminate;subst;reflexivity.
  - intros E;inversion E;subst;split;[split;[destruct f2;reflexivity|reflexivity]|reflexivity].
Qed.
(** FP32 slots at offsets that are multiples of four: equal or disjoint. *)
Lemma fp32_slots_equal_or_disjoint : forall first second,
  output_format first=Binary32 -> output_format second=Binary32 ->
  (exists k,output_offset first=4*k) -> (exists k,output_offset second=4*k) ->
  first=second \/ floating_slot_disjoint first second.
Proof.
  intros [f1 a1 o1] [f2 a2 o2];cbv [output_offset output_format];intros -> -> [k1 ->] [k2 ->].
  destruct (Nat.eq_dec a1 a2) as [->|Different];[|right;left;exact Different].
  destruct (Z.eq_dec k1 k2) as [->|Different];[left;reflexivity|].
  right;right;unfold floating_slot_disjoint;cbv [output_offset output_format output_allocation floating_bytes].
  assert (k1<k2 \/ k2<k1) as [Less|Less] by lia;[left|right];lia.
Qed.

(** The budget of a slot is that of its latest observation. *)
Definition latest_budget (limit:fma_slot_observation->Z) (observations:list fma_slot_observation) slot :=
  match fma_find_observation slot observations with Some found=>limit found | None=>0 end.
Lemma find_observation_app_match : forall slot observations observation,
  observed_slot observation=slot ->
  fma_find_observation slot (observations++[observation])=Some observation.
Proof.
  intros slot observations observation Slot;induction observations as [|head tail IH];cbn.
  - fold (floating_slot_eqb slot (observed_slot observation)).
    destruct (floating_slot_eqb slot (observed_slot observation)) eqn:Same;[reflexivity|].
    exfalso;rewrite Slot in Same;unfold floating_slot_eqb in Same.
    rewrite Nat.eqb_refl,Z.eqb_refl in Same;destruct (output_format slot);discriminate.
  - rewrite IH;reflexivity.
Qed.
Lemma find_observation_app_other : forall slot observations observation,
  observed_slot observation<>slot ->
  fma_find_observation slot (observations++[observation])=fma_find_observation slot observations.
Proof.
  intros slot observations observation Other;induction observations as [|head tail IH];cbn.
  - fold (floating_slot_eqb slot (observed_slot observation)).
    destruct (floating_slot_eqb slot (observed_slot observation)) eqn:Same;[|reflexivity].
    apply floating_slot_eqb_spec in Same;congruence.
  - rewrite IH;reflexivity.
Qed.

Theorem numerical_overwrite_extend : forall order slots budget next_budget left right id source_allocation candidate_allocation
    offset format reference actual,
  let slot:={|output_format:=format;output_allocation:=id;output_offset:=offset|} in
  numerical_memory_observation order slots budget left right ->
  left id=Some source_allocation ->right id=Some candidate_allocation ->
  (forall other,In other slots -> other=slot \/ floating_slot_disjoint slot other) ->
  (forall other,In other slots -> other<>slot -> next_budget other=budget other) ->
  floating_budget_equiv format (next_budget slot) reference actual ->
  numerical_memory_observation order (slot::slots) next_budget
    (floating_write_memory order left id source_allocation offset format reference)
    (floating_write_memory order right id candidate_allocation offset format actual).
Proof.
  intros order slots budget next_budget left right id source_allocation candidate_allocation offset format reference actual slot
    [Headers [Frame Observe]] Source Candidate Cases Same Bound.
  split.
  - eapply memory_headers_equiv_trans.
    + apply memory_headers_equiv_sym;apply floating_write_headers;exact Source.
    + eapply memory_headers_equiv_trans;[exact Headers|apply floating_write_headers;exact Candidate].
  - split.
    + eapply memory_framing_trans with (middle:=left).
      * apply memory_framing_sym;eapply memory_framing_slots_mono with (small:=[slot]);
          [intros other [<-|[]];left;reflexivity|apply floating_write_single_frame;exact Source].
      * eapply memory_framing_trans with (middle:=right).
        -- eapply memory_framing_slots_mono with (small:=slots);[intros other Hin;right;exact Hin|exact Frame].
        -- eapply memory_framing_slots_mono with (small:=[slot]);
            [intros other [<-|[]];left;reflexivity|apply floating_write_single_frame;exact Candidate].
    + assert (Written:exists x y,floating_slot_value order (floating_write_memory order left id source_allocation offset format reference) slot=Some x /\
        floating_slot_value order (floating_write_memory order right id candidate_allocation offset format actual) slot=Some y /\
        floating_budget_equiv (output_format slot) (next_budget slot) x y).
      { exists reference,actual;split;[apply floating_written_slot_value;exact (proj1 (proj2 Bound))|].
        split;[apply floating_written_slot_value;exact (proj1 (proj2 (proj2 Bound)))|exact Bound]. }
      intros other [<-|Hin];[exact Written|].
      destruct (Cases other Hin) as [->|Disjoint];[exact Written|].
      destruct (Observe other Hin) as [old_reference [old_actual [OldSource [OldCandidate OldBound]]]].
      exists old_reference,old_actual.
      rewrite (floating_written_slot_preserves_disjoint _ _ _ _ _ _ _ _ Source Disjoint),
        (floating_written_slot_preserves_disjoint _ _ _ _ _ _ _ _ Candidate Disjoint).
      split;[exact OldSource|];split;[exact OldCandidate|].
      rewrite (Same other Hin);[exact OldBound|].
      intros ->;unfold floating_slot_disjoint in Disjoint;cbn in Disjoint.
      unfold floating_bytes in Disjoint;destruct format;cbn in Disjoint;lia.
Qed.
