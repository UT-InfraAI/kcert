(** Generic actual paired output-loop induction. The universal local store
    constructor is internal compiler evidence. Original caller data contains
    neither that proof nor numerical samples, norm, framing, or coverage. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeMemory RuntimeStructured
 ExecutionOutcome FloatingNumericalBudget FloatingResult.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref TypedStorage TypedMemref MemoryEquivalence.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import memory.NumericalOutputStore halfdot.HalfDotLoopCoverage halfdot.SerialOutputFoldSourceFocus.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots.
Import ListNotations.
Open Scope Z_scope.

Definition ordered_output_slot format allocation base index :=
 {|output_format:=format;output_allocation:=allocation;
   output_offset:=base+Z.of_nat(floating_bytes format)*index|}.
Definition processed_slots_before format allocation base index slots :=
 forall slot,In slot slots ->output_format slot=format /\output_allocation slot=allocation /\
   output_offset slot+Z.of_nat(floating_bytes format)<=base+Z.of_nat(floating_bytes format)*index.

Lemma processed_slots_before_extend:forall format allocation base index slots,
 processed_slots_before format allocation base index slots ->
 processed_slots_before format allocation base(index+1)(ordered_output_slot format allocation base index::slots).
Proof.
 intros format allocation base index slots Before slot[<-|Member].
 - unfold ordered_output_slot;cbn;split;[reflexivity|];split;[reflexivity|ring_simplify;lia].
 - destruct(Before _ Member)as[Format[Allocation Range]];split;[exact Format|];split;[exact Allocation|].
   assert(0<Z.of_nat(floating_bytes format))by(destruct format;cbn;lia);nia.
Qed.
Lemma processed_slots_before_disjoint:forall format allocation base index slots,
 processed_slots_before format allocation base index slots ->
 forall slot,In slot slots ->floating_slot_disjoint(ordered_output_slot format allocation base index)slot.
Proof.
 intros format allocation base index slots Before slot Member.
 destruct(Before _ Member)as[Format[Allocation Range]].
 unfold floating_slot_disjoint,ordered_output_slot;cbn;rewrite Format;right;right;exact Range.
Qed.
Lemma processed_slots_before_mono:forall format allocation base lower upper slots,
 lower<=upper ->processed_slots_before format allocation base lower slots ->
 processed_slots_before format allocation base upper slots.
Proof.
 intros format allocation base lower upper slots Order Before slot Member.
 destruct(Before _ Member)as[Format[Allocation Range]];split;[exact Format|];split;[exact Allocation|].
 assert(0<Z.of_nat(floating_bytes format))by(destruct format;cbn;lia);nia.
Qed.

Definition processed_output_memory order budget initial_source initial_candidate slots source candidate :=
 budgeted_memory_observation order slots budget source candidate /\
 floating_observation_defined order slots source /\
 memory_headers_equiv initial_source source /\memory_framing slots initial_source source /\
 memory_headers_equiv initial_candidate candidate /\memory_framing slots initial_candidate candidate.

Theorem processed_output_memory_empty:forall order budget source candidate,
 byte_memory_equiv source candidate ->
 processed_output_memory order budget source candidate[]source candidate.
Proof.
 intros order budget source candidate Exact;destruct(budgeted_observation_empty order budget source candidate Exact)as[Observe Defined].
 split;[exact Observe|]. split;[exact Defined|]. split;[apply memory_headers_equiv_refl|].
 split;[apply memory_framing_refl|]. split;[apply memory_headers_equiv_refl|apply memory_framing_refl].
Qed.

Definition actual_paired_floating_store iw cfg source_context candidate_context format slot budget source candidate source_final candidate_final :=
 exists source_view candidate_view source_args candidate_args reference actual,
 typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=source_view|} /\
 typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=candidate_view|} /\
 output_format slot=format /\view_allocation source_view=output_allocation slot /\
 view_allocation candidate_view=output_allocation slot /\
 resolve_memref_access iw source_view source_args=Returned(output_offset slot) /\
 resolve_memref_access iw candidate_view candidate_args=Returned(output_offset slot) /\
 eval_runtime_memref_store iw cfg source_context source(FloatingMemrefBinding format source_view)source_args
   (FloatingBinding(FloatBits format reference))=Returned source_final /\
 eval_runtime_memref_store iw cfg candidate_context candidate(FloatingMemrefBinding format candidate_view)candidate_args
   (FloatingBinding(FloatBits format actual))=Returned candidate_final /\
 floating_budget_equiv format(budget slot)reference actual.

Theorem processed_output_memory_store:forall iw cfg source_context candidate_context format slot budget initial_source initial_candidate
 slots source candidate source_final candidate_final,
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate slots source candidate ->
 (forall previous,In previous slots ->floating_slot_disjoint slot previous)->
 actual_paired_floating_store iw cfg source_context candidate_context format slot budget source candidate source_final candidate_final ->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate(slot::slots)source_final candidate_final.
Proof.
 intros iw cfg source_context candidate_context format slot budget initial_source initial_candidate slots source candidate source_final candidate_final
 [Prior[Defined[SourceHeaders[SourceFrame[CandidateHeaders CandidateFrame]]]]]Disjoint
 [source_view[candidate_view[source_args[candidate_args[reference[actual
 [SourceView[CandidateView[Format[SourceId[CandidateId[SourceResolve[CandidateResolve[SourceStore[CandidateStore Bound]]]]]]]]]]]]]]].
 destruct slot as[slot_format id offset];cbn in *;subst slot_format.
 destruct(actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _ SourceView(proj1(proj2 Bound))SourceResolve SourceStore)
   as[source_allocation[Source SourceWrite]].
 destruct(actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _ CandidateView(proj1(proj2(proj2 Bound)))CandidateResolve CandidateStore)
   as[candidate_allocation[Candidate CandidateWrite]].
 rewrite SourceId in Source,SourceWrite;rewrite CandidateId in Candidate,CandidateWrite.
 assert(AfterPair:budgeted_memory_observation(config_byte_order cfg)
   ({|output_format:=format;output_allocation:=id;output_offset:=offset|}::slots)budget source_final candidate_final /\
   floating_observation_defined(config_byte_order cfg)
   ({|output_format:=format;output_allocation:=id;output_offset:=offset|}::slots)source_final).
 { eapply actual_floating_store_extend with(iw:=iw)(source_context:=source_context)(candidate_context:=candidate_context)
     (source_view:=source_view)(candidate_view:=candidate_view)(source_args:=source_args)(candidate_args:=candidate_args)
     (reference:=reference)(actual:=actual);eassumption. }
 destruct AfterPair as[After AfterDefined].
 split;[exact After|]. split;[exact AfterDefined|].
 split;[eapply memory_headers_equiv_trans;[exact SourceHeaders|rewrite SourceWrite;apply floating_write_headers;exact Source]|].
 split.
 - eapply memory_framing_trans with(middle:=source).
   + eapply memory_framing_slots_mono;[intros previous Member;right;exact Member|exact SourceFrame].
   + rewrite SourceWrite;eapply memory_framing_slots_mono with(small:=[{|output_format:=format;output_allocation:=id;output_offset:=offset|}]);
     [intros previous[<-|[]];left;reflexivity|apply floating_write_single_frame;exact Source].
 - split;[eapply memory_headers_equiv_trans;[exact CandidateHeaders|rewrite CandidateWrite;apply floating_write_headers;exact Candidate]|].
   eapply memory_framing_trans with(middle:=candidate).
   + eapply memory_framing_slots_mono;[intros previous Member;right;exact Member|exact CandidateFrame].
   + rewrite CandidateWrite;eapply memory_framing_slots_mono with(small:=[{|output_format:=format;output_allocation:=id;output_offset:=offset|}]);
     [intros previous[<-|[]];left;reflexivity|apply floating_write_single_frame;exact Candidate].
Qed.

(** This law is proved by a registered compiler extension for its concrete
    source/candidate body. It is not an argument accepted by the public API. *)
Definition paired_output_store_constructor iw cfg source_context candidate_context format allocation base budget
 initial_source initial_candidate(source_body candidate_body:runtime_loop_body)lower upper :=
 forall index slots source candidate source_final candidate_final,
 lower<=index<upper ->processed_slots_before format allocation base index slots ->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate slots source candidate ->
 source_body index[]source=Returned([],source_final)->candidate_body index[]candidate=Returned([],candidate_final)->
 actual_paired_floating_store iw cfg source_context candidate_context format
   (ordered_output_slot format allocation base index)budget source candidate source_final candidate_final.

Theorem actual_paired_output_loop_processed:forall source_fuel iw cfg source_context candidate_context format allocation base budget
 initial_source initial_candidate source_body candidate_body lower upper slots source candidate source_final candidate_final candidate_fuel,
 paired_output_store_constructor iw cfg source_context candidate_context format allocation base budget
   initial_source initial_candidate source_body candidate_body lower upper ->
 processed_slots_before format allocation base lower slots ->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate slots source candidate ->
 run_runtime_for source_fuel iw[]source_body lower upper 1[]source=Returned([],source_final)->
 run_runtime_for candidate_fuel iw[]candidate_body lower upper 1[]candidate=Returned([],candidate_final)->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate
   (rev(map(ordered_output_slot format allocation base)(half_dot_iteration_indices lower(Z.to_nat(upper-lower))))++slots)
   source_final candidate_final /\
 processed_slots_before format allocation base(Z.max lower upper)
   (rev(map(ordered_output_slot format allocation base)(half_dot_iteration_indices lower(Z.to_nat(upper-lower))))++slots).
Proof.
 induction source_fuel as[|source_fuel IH];intros iw cfg source_context candidate_context format allocation base budget initial_source initial_candidate
 source_body candidate_body lower upper slots source candidate source_final candidate_final candidate_fuel Constructor Before Prior SourceRun CandidateRun;
 unfold run_runtime_for in SourceRun,CandidateRun;cbn[run_typed_for]in SourceRun,CandidateRun;
 destruct(lower<?upper)eqn:Active.
 - discriminate.
 - inversion SourceRun;subst source_final.
   assert(CandidateEq:candidate_final=candidate).
   { destruct candidate_fuel;cbn[run_typed_for]in CandidateRun;rewrite Active in CandidateRun;inversion CandidateRun;reflexivity. }
   subst candidate_final.
   rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));cbn.
   split;[exact Prior|rewrite Z.max_l by(apply Z.ltb_ge;exact Active);exact Before].
 - destruct(signed_index_rangeb iw(lower+1))eqn:Range;[|discriminate].
   unfold check_typed_region_result in SourceRun.
   destruct(source_body lower[]source)as[[source_values source_next]|reason| |reason|reason]eqn:SourceBody;
     cbn[bind_execution]in SourceRun;try discriminate.
   destruct(runtime_arguments_check iw[]source_values)eqn:SourceValues;[|discriminate].
   apply checked_empty_source_result in SourceValues;subst source_values.
   destruct candidate_fuel as[|candidate_fuel];[cbn[run_typed_for]in CandidateRun;rewrite Active in CandidateRun;discriminate CandidateRun|].
   cbn[run_typed_for]in CandidateRun;rewrite Active,Range in CandidateRun;unfold check_typed_region_result in CandidateRun.
   destruct(candidate_body lower[]candidate)as[[candidate_values candidate_next]|reason| |reason|reason]eqn:CandidateBody;
     cbn[bind_execution]in CandidateRun;try discriminate.
   destruct(runtime_arguments_check iw[]candidate_values)eqn:CandidateValues;[|discriminate].
   apply checked_empty_source_result in CandidateValues;subst candidate_values.
   assert(Local:actual_paired_floating_store iw cfg source_context candidate_context format
      (ordered_output_slot format allocation base lower)budget source candidate source_next candidate_next).
   { apply Constructor with(slots:=slots);[apply Z.ltb_lt in Active;lia|exact Before|exact Prior|exact SourceBody|exact CandidateBody]. }
   pose proof(processed_output_memory_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior
     (processed_slots_before_disjoint _ _ _ _ _ Before)Local)as After.
   assert(TailConstructor:paired_output_store_constructor iw cfg source_context candidate_context format allocation base budget
     initial_source initial_candidate source_body candidate_body(lower+1)upper).
   { intros index previous left right left_final right_final Bounds;apply Constructor;lia. }
   cbn[bind_execution]in SourceRun,CandidateRun.
   destruct(IH iw cfg source_context candidate_context format allocation base budget initial_source initial_candidate source_body candidate_body
     (lower+1)upper(ordered_output_slot format allocation base lower::slots)source_next candidate_next source_final candidate_final candidate_fuel
     TailConstructor(processed_slots_before_extend _ _ _ _ _ Before)After SourceRun CandidateRun)as[Observe Ordered].
   rewrite(half_dot_active_count lower upper ltac:(apply Z.ltb_lt;exact Active));cbn[half_dot_iteration_indices map rev].
   rewrite <-app_assoc;cbn[app].
   split;[exact Observe|]. replace(Z.max lower upper)with(Z.max(lower+1)upper)by(apply Z.ltb_lt in Active;lia);exact Ordered.
 - inversion SourceRun;subst source_final.
   assert(CandidateEq:candidate_final=candidate).
   { destruct candidate_fuel;cbn[run_typed_for]in CandidateRun;rewrite Active in CandidateRun;inversion CandidateRun;reflexivity. }
   subst candidate_final.
   rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));cbn.
   split;[exact Prior|rewrite Z.max_l by(apply Z.ltb_ge;exact Active);exact Before].
Qed.

Theorem actual_paired_output_loop_complete:forall source_fuel candidate_fuel iw cfg source_context candidate_context format allocation base budget
 source_body candidate_body total memory source_final candidate_final,
 paired_output_store_constructor iw cfg source_context candidate_context format allocation base budget
   memory memory source_body candidate_body 0 total ->
 run_runtime_for source_fuel iw[]source_body 0 total 1[]memory=Returned([],source_final)->
 run_runtime_for candidate_fuel iw[]candidate_body 0 total 1[]memory=Returned([],candidate_final)->
 budgeted_memory_observation(config_byte_order cfg)(contiguous_source_slots format allocation base total)budget source_final candidate_final /\
 floating_observation_defined(config_byte_order cfg)(contiguous_source_slots format allocation base total)source_final /\
 memory_headers_equiv memory source_final /\memory_framing(contiguous_source_slots format allocation base total)memory source_final /\
 memory_headers_equiv memory candidate_final /\memory_framing(contiguous_source_slots format allocation base total)memory candidate_final.
Proof.
 intros source_fuel candidate_fuel iw cfg source_context candidate_context format allocation base budget source_body candidate_body total memory source_final candidate_final
 Constructor Source Candidate.
 destruct(actual_paired_output_loop_processed source_fuel iw cfg source_context candidate_context format allocation base budget
   memory memory source_body candidate_body 0 total[]memory memory source_final candidate_final candidate_fuel Constructor
   ltac:(intros slot[]) (processed_output_memory_empty _ _ _ _ (byte_memory_equiv_refl memory))Source Candidate)as[After Ordered].
 rewrite Z.sub_0_r,app_nil_r in After.
 unfold processed_output_memory in After;destruct After as[Observe[Defined[SH[SF[CH CF]]]]].
 assert(Coverage:forall slot,
   In slot(rev(map(ordered_output_slot format allocation base)(half_dot_iteration_indices 0(Z.to_nat total))))<->
   In slot(contiguous_source_slots format allocation base total)).
 { intros slot;rewrite <-in_rev;reflexivity. }
 split;[eapply budgeted_observation_complete_coverage;[exact Coverage|exact Observe]|].
 split;[intros slot Member;apply Defined;apply Coverage;exact Member|].
 split;[exact SH|]. split.
 - eapply memory_framing_slots_mono;[intros slot Member;apply Coverage;exact Member|exact SF].
 - split;[exact CH|]. eapply memory_framing_slots_mono;[intros slot Member;apply Coverage;exact Member|exact CF].
Qed.
