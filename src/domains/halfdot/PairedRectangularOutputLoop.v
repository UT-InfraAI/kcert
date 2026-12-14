(** Compose checked per-output store constructors through actual nested loops.
    Row and column coverage comes from source controls and actual completion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured ScalarSemantics ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding MemoryEquivalence.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage halfdot.SerialOutputFoldSourceFocus memory.NumericalOutputStore.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus RectangularSourceSlots.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
Import ListNotations.
Open Scope Z_scope.

Definition output_row_base format base columns row:=base+Z.of_nat(floating_bytes format)*(row*columns).
Definition output_row_slots format allocation base columns row:=
 map(fun column=>ordered_output_slot format allocation base(row*columns+column))
   (half_dot_iteration_indices 0(Z.to_nat columns)).
Definition nested_output_row_body column_fuel iw columns(body:Z->runtime_loop_body):runtime_loop_body:=
 fun row _ memory=>run_runtime_for column_fuel iw[](body row)0 columns 1[]memory.

Lemma ordered_row_slot:forall format allocation base columns row column,
 ordered_output_slot format allocation(output_row_base format base columns row)column=
 ordered_output_slot format allocation base(row*columns+column).
Proof. intros;unfold ordered_output_slot,output_row_base;f_equal;ring. Qed.
Lemma processed_row_before:forall format allocation base columns row column slots,
 processed_slots_before format allocation(output_row_base format base columns row)column slots <->
 processed_slots_before format allocation base(row*columns+column)slots.
Proof.
 intros;unfold processed_slots_before,output_row_base;split;intros Before slot Member.
 all:destruct(Before _ Member)as[Format[Allocation Range]].
 all:split;[exact Format|];split;[exact Allocation|nia].
Qed.
Lemma actual_output_row_complete:forall source_fuel candidate_fuel iw cfg source_context candidate_context format allocation base budget
 initial_source initial_candidate source_body candidate_body row columns slots source candidate source_final candidate_final,
 0<=columns ->
 paired_output_store_constructor iw cfg source_context candidate_context format allocation(output_row_base format base columns row)budget
   initial_source initial_candidate(source_body row)(candidate_body row)0 columns ->
 processed_slots_before format allocation base(row*columns)slots ->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate slots source candidate ->
 run_runtime_for source_fuel iw[](source_body row)0 columns 1[]source=Returned([],source_final)->
 run_runtime_for candidate_fuel iw[](candidate_body row)0 columns 1[]candidate=Returned([],candidate_final)->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate
   (rev(output_row_slots format allocation base columns row)++slots)source_final candidate_final /\
 processed_slots_before format allocation base((row+1)*columns)
   (rev(output_row_slots format allocation base columns row)++slots).
Proof.
 intros source_fuel candidate_fuel iw cfg source_context candidate_context format allocation base budget initial_source initial_candidate
 source_body candidate_body row columns slots source candidate source_final candidate_final Columns Constructor Before Prior Source Candidate.
 assert(LocalBefore:processed_slots_before format allocation(output_row_base format base columns row)0 slots).
 { apply processed_row_before;rewrite Z.add_0_r;exact Before. }
 destruct(actual_paired_output_loop_processed source_fuel iw cfg source_context candidate_context format allocation
   (output_row_base format base columns row)budget initial_source initial_candidate(source_body row)(candidate_body row)0 columns
   slots source candidate source_final candidate_final candidate_fuel Constructor LocalBefore Prior Source Candidate)as[After Ordered].
 rewrite Z.sub_0_r in After,Ordered;rewrite Z.max_r in Ordered by exact Columns.
 assert(Slots:map(ordered_output_slot format allocation(output_row_base format base columns row))
   (half_dot_iteration_indices 0(Z.to_nat columns))=output_row_slots format allocation base columns row).
 { unfold output_row_slots;apply map_ext;intros column;apply ordered_row_slot. }
 rewrite Slots in After,Ordered;split;[exact After|].
 apply processed_row_before in Ordered;replace(row*columns+columns)with((row+1)*columns)in Ordered by ring;exact Ordered.
Qed.

Definition paired_rectangular_store_constructor iw cfg source_context candidate_context format allocation base budget
 initial_source initial_candidate(source_body candidate_body:Z->runtime_loop_body)lower upper columns:=
 forall row,lower<=row<upper ->
 paired_output_store_constructor iw cfg source_context candidate_context format allocation(output_row_base format base columns row)budget
   initial_source initial_candidate(source_body row)(candidate_body row)0 columns.

Theorem actual_paired_output_rows_processed:forall source_row_fuel iw cfg source_context candidate_context format allocation base budget
 initial_source initial_candidate source_body candidate_body lower upper columns slots source candidate source_final candidate_final
 source_column_fuel candidate_row_fuel candidate_column_fuel,
 0<=columns ->
 paired_rectangular_store_constructor iw cfg source_context candidate_context format allocation base budget
   initial_source initial_candidate source_body candidate_body lower upper columns ->
 processed_slots_before format allocation base(lower*columns)slots ->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate slots source candidate ->
 run_runtime_for source_row_fuel iw[](nested_output_row_body source_column_fuel iw columns source_body)lower upper 1[]source=Returned([],source_final)->
 run_runtime_for candidate_row_fuel iw[](nested_output_row_body candidate_column_fuel iw columns candidate_body)lower upper 1[]candidate=Returned([],candidate_final)->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate
   (rev(flat_map(output_row_slots format allocation base columns)(half_dot_iteration_indices lower(Z.to_nat(upper-lower))))++slots)
   source_final candidate_final /\
 processed_slots_before format allocation base(Z.max lower upper*columns)
   (rev(flat_map(output_row_slots format allocation base columns)(half_dot_iteration_indices lower(Z.to_nat(upper-lower))))++slots).
Proof.
 induction source_row_fuel as[|source_row_fuel IH];intros iw cfg source_context candidate_context format allocation base budget initial_source initial_candidate
 source_body candidate_body lower upper columns slots source candidate source_final candidate_final source_column_fuel candidate_row_fuel candidate_column_fuel
 Columns Constructor Before Prior SourceRun CandidateRun;
 unfold run_runtime_for in SourceRun,CandidateRun;cbn[run_typed_for]in SourceRun,CandidateRun;
 destruct(lower<?upper)eqn:Active.
 - discriminate.
 - inversion SourceRun;subst source_final.
   assert(End:candidate_final=candidate).
   { destruct candidate_row_fuel;cbn[run_typed_for]in CandidateRun;rewrite Active in CandidateRun;inversion CandidateRun;reflexivity. }
   subst candidate_final;rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));cbn.
   split;[exact Prior|rewrite Z.max_l by(apply Z.ltb_ge;exact Active);exact Before].
 - destruct(signed_index_rangeb iw(lower+1))eqn:Range;[|discriminate].
   unfold check_typed_region_result in SourceRun.
   destruct(nested_output_row_body source_column_fuel iw columns source_body lower[]source)
     as[[source_values source_next]|reason| |reason|reason]eqn:SourceRow;cbn[bind_execution]in SourceRun;try discriminate.
   destruct(runtime_arguments_check iw[]source_values)eqn:SourceValues;[|discriminate].
   apply checked_empty_source_result in SourceValues;subst source_values.
   destruct candidate_row_fuel as[|candidate_row_fuel];
     [cbn[run_typed_for]in CandidateRun;rewrite Active in CandidateRun;discriminate CandidateRun|].
   cbn[run_typed_for]in CandidateRun;rewrite Active,Range in CandidateRun;unfold check_typed_region_result in CandidateRun.
   destruct(nested_output_row_body candidate_column_fuel iw columns candidate_body lower[]candidate)
     as[[candidate_values candidate_next]|reason| |reason|reason]eqn:CandidateRow;cbn[bind_execution]in CandidateRun;try discriminate.
   destruct(runtime_arguments_check iw[]candidate_values)eqn:CandidateValues;[|discriminate].
   apply checked_empty_source_result in CandidateValues;subst candidate_values.
   destruct(actual_output_row_complete source_column_fuel candidate_column_fuel iw cfg source_context candidate_context format allocation base budget
     initial_source initial_candidate source_body candidate_body lower columns slots source candidate source_next candidate_next Columns
     (Constructor lower ltac:(apply Z.ltb_lt in Active;lia))Before Prior SourceRow CandidateRow)as[After Ordered].
   assert(Tail:paired_rectangular_store_constructor iw cfg source_context candidate_context format allocation base budget
     initial_source initial_candidate source_body candidate_body(lower+1)upper columns).
   { intros row Bounds;apply Constructor;lia. }
   cbn[bind_execution]in SourceRun,CandidateRun.
   destruct(IH iw cfg source_context candidate_context format allocation base budget initial_source initial_candidate source_body candidate_body
     (lower+1)upper columns(rev(output_row_slots format allocation base columns lower)++slots)source_next candidate_next source_final candidate_final
     source_column_fuel candidate_row_fuel candidate_column_fuel Columns Tail Ordered After SourceRun CandidateRun)as[Final FinalOrdered].
   rewrite(half_dot_active_count lower upper ltac:(apply Z.ltb_lt;exact Active));cbn[half_dot_iteration_indices flat_map].
   rewrite rev_app_distr,<-app_assoc;split;[exact Final|].
   replace(Z.max lower upper)with(Z.max(lower+1)upper)by(apply Z.ltb_lt in Active;lia);exact FinalOrdered.
 - inversion SourceRun;subst source_final.
   assert(End:candidate_final=candidate).
   { destruct candidate_row_fuel;cbn[run_typed_for]in CandidateRun;rewrite Active in CandidateRun;inversion CandidateRun;reflexivity. }
   subst candidate_final;rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));cbn.
   split;[exact Prior|rewrite Z.max_l by(apply Z.ltb_ge;exact Active);exact Before].
Qed.

Lemma rectangular_row_slots_coverage:forall format allocation base rows columns,
 flat_map(output_row_slots format allocation base columns)(half_dot_iteration_indices 0(Z.to_nat rows))=
 rectangular_source_slots format allocation base rows columns.
Proof.
 intros format allocation base rows columns;unfold rectangular_source_slots,source_rectangular_active_coordinates.
 induction(half_dot_iteration_indices 0(Z.to_nat rows))as[|row remaining IH];cbn[flat_map map];[reflexivity|].
 rewrite map_app,<-IH;f_equal.
 unfold output_row_slots;rewrite map_map;apply map_ext;intros column;reflexivity.
Qed.
Theorem actual_paired_rectangular_output_complete:forall source_row_fuel candidate_row_fuel source_column_fuel candidate_column_fuel
 iw cfg source_context candidate_context format allocation base budget source_body candidate_body rows columns memory source_final candidate_final,
 0<=columns ->
 paired_rectangular_store_constructor iw cfg source_context candidate_context format allocation base budget
   memory memory source_body candidate_body 0 rows columns ->
 run_runtime_for source_row_fuel iw[](nested_output_row_body source_column_fuel iw columns source_body)0 rows 1[]memory=Returned([],source_final)->
 run_runtime_for candidate_row_fuel iw[](nested_output_row_body candidate_column_fuel iw columns candidate_body)0 rows 1[]memory=Returned([],candidate_final)->
 processed_output_memory(config_byte_order cfg)budget memory memory
   (rectangular_source_slots format allocation base rows columns)source_final candidate_final.
Proof.
 intros source_row_fuel candidate_row_fuel source_column_fuel candidate_column_fuel iw cfg source_context candidate_context format allocation base budget
 source_body candidate_body rows columns memory source_final candidate_final Columns Constructor Source Candidate.
 destruct(actual_paired_output_rows_processed source_row_fuel iw cfg source_context candidate_context format allocation base budget
   memory memory source_body candidate_body 0 rows columns[]memory memory source_final candidate_final source_column_fuel candidate_row_fuel candidate_column_fuel
   Columns Constructor ltac:(intros slot[])(processed_output_memory_empty _ _ _ _ (byte_memory_equiv_refl memory))Source Candidate)as[After Ordered].
 rewrite Z.sub_0_r,app_nil_r,rectangular_row_slots_coverage in After.
 destruct After as[Observe[Defined[SH[SF[CH CF]]]]].
 assert(Coverage:forall slot,In slot(rev(rectangular_source_slots format allocation base rows columns))<->
   In slot(rectangular_source_slots format allocation base rows columns)).
 { intros slot;rewrite <-in_rev;reflexivity. }
 split;[eapply budgeted_observation_complete_coverage;[exact Coverage|exact Observe]|].
 split;[intros slot Member;apply Defined;apply Coverage;exact Member|].
 split;[exact SH|]. split.
 - eapply memory_framing_slots_mono;[intros slot Member;apply Coverage;exact Member|exact SF].
 - split;[exact CH|]. eapply memory_framing_slots_mono;[intros slot Member;apply Coverage;exact Member|exact CF].
Qed.
