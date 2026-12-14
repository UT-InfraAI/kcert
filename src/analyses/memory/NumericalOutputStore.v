(** Shared output-store lifting with processed-slot initialization evidence.
    Every premise refers to actual storage, original slots, or a local result
    bound. No numerical candidate relation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeTypes
  FloatingMemoryTotality ExecutionOutcome FloatingNumericalBudget FloatingResult.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage
  TypedMemory TypedMemref MemoryEquivalence AddressBinding AccessEvents OperationalReplay.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.
Open Scope Z_scope.

Definition floating_slot_disjoint first second :=
  output_allocation first<>output_allocation second \/
  output_offset first+Z.of_nat(floating_bytes(output_format first))<=output_offset second \/
  output_offset second+Z.of_nat(floating_bytes(output_format second))<=output_offset first.

Lemma floating_slot_disjoint_sym : forall first second,
  floating_slot_disjoint first second ->floating_slot_disjoint second first.
Proof. unfold floating_slot_disjoint;intros;intuition lia. Qed.

Lemma floating_written_slot_preserves_disjoint : forall order memory id allocation offset format raw slot,
  memory id=Some allocation ->
  floating_slot_disjoint {|output_format:=format;output_allocation:=id;output_offset:=offset|} slot ->
  floating_slot_value order (floating_write_memory order memory id allocation offset format raw) slot=
    floating_slot_value order memory slot.
Proof.
  intros order memory id allocation offset format raw slot Present Disjoint.
  unfold floating_slot_disjoint in Disjoint;cbn in Disjoint.
  unfold floating_slot_value,floating_write_memory.
  destruct (Nat.eq_dec (output_allocation slot) id) as [Same|Different].
  - rewrite Same,replace_allocation_same,Present;cbn [allocation_cells with_cells].
    rewrite read_bytes_write_disjoint;[reflexivity|].
    rewrite typed_storage_encode_length;cbn [typed_storage_kind];rewrite typed_floating_size;destruct Disjoint as [Impossible|[After|Before]];
      [congruence|right|left];lia.
  - rewrite replace_allocation_other by exact Different;reflexivity.
Qed.

Lemma floating_write_headers : forall order memory id allocation offset format raw,
  memory id=Some allocation ->
  memory_headers_equiv memory (floating_write_memory order memory id allocation offset format raw).
Proof.
  intros order memory id allocation offset format raw Present other.
  unfold floating_write_memory;destruct (Nat.eq_dec other id) as [->|Different].
  - rewrite replace_allocation_same,Present;reflexivity.
  - rewrite replace_allocation_other by exact Different;destruct(memory other);exact I || reflexivity.
Qed.

Lemma floating_write_single_frame : forall order memory id allocation offset format raw,
  memory id=Some allocation ->
  memory_framing [{|output_format:=format;output_allocation:=id;output_offset:=offset|}]
    memory (floating_write_memory order memory id allocation offset format raw).
Proof.
  intros order memory id allocation offset format raw Present other address Outside.
  unfold floating_write_memory;destruct (Nat.eq_dec other id) as [->|Different].
  - rewrite replace_allocation_same,Present;cbn [allocation_cells with_cells].
    symmetry;apply write_bytes_frame;rewrite typed_storage_encode_length;cbn [typed_storage_kind];rewrite typed_floating_size.
    destruct (Z_lt_ge_dec address offset);[left;lia|right].
    destruct (Z_lt_ge_dec address (offset+Z.of_nat(floating_bytes format)));[|lia].
    exfalso;apply Outside;exists {|output_format:=format;output_allocation:=id;output_offset:=offset|};
      split;[left;reflexivity|];cbn;split;[reflexivity|lia].
  - rewrite replace_allocation_other by exact Different;destruct(memory other);exact I || reflexivity.
Qed.

Lemma memory_framing_slots_mono : forall small large left right,
  (forall slot,In slot small ->In slot large) ->
  memory_framing small left right ->memory_framing large left right.
Proof.
  intros small large left right Included Frame id address Outside.
  apply Frame;intros [slot [Hin [Allocation Range]]];apply Outside;exists slot;
    split;[apply Included;exact Hin|auto].
Qed.

Lemma budgeted_observation_defined_numerical : forall order slots budget left right,
  budgeted_memory_observation order slots budget left right ->
  floating_observation_defined order slots left ->
  numerical_memory_observation order slots budget left right.
Proof.
  intros order slots budget left right [Nonnegative [Exact|Numerical]] Defined;[|exact Numerical].
  destruct (exact_memory_implies_floating_observation _ _ _ _ Exact Defined) as [Headers [Frame Observations]].
  split;[exact Headers|];split;[exact Frame|].
  intros slot Hin;destruct (Observations slot Hin) as [reference [actual [Source [Candidate Relation]]]].
  exists reference,actual;split;[exact Source|];split;[exact Candidate|].
  apply floating_budget_exact;[apply Nonnegative;exact Hin|exact Relation].
Qed.

Lemma numerical_observation_source_defined : forall order slots budget left right,
  numerical_memory_observation order slots budget left right ->floating_observation_defined order slots left.
Proof.
  intros order slots budget left right [_ [_ Observe]] slot Hin.
  destruct (Observe slot Hin) as [reference [actual [Source [_ [_ [Valid _]]]]]].
  exists reference;split;assumption.
Qed.

Lemma budgeted_observation_empty : forall order budget left right,
  byte_memory_equiv left right ->budgeted_memory_observation order [] budget left right /\
    floating_observation_defined order [] left.
Proof. intros;split;[apply budgeted_observation_exact;[intros slot []|exact H]|intros slot []]. Qed.

(** One paired write initializes a new original output slot. Previously processed
    slots are disjoint and remain defined. Future unwritten slots remain exact. *)
Theorem numerical_encoded_store_extend : forall order slots budget left right id source_allocation candidate_allocation
    offset format reference actual,
  numerical_memory_observation order slots budget left right ->
  left id=Some source_allocation ->right id=Some candidate_allocation ->
  (forall slot,In slot slots ->floating_slot_disjoint
    {|output_format:=format;output_allocation:=id;output_offset:=offset|} slot) ->
  floating_budget_equiv format
    (budget {|output_format:=format;output_allocation:=id;output_offset:=offset|}) reference actual ->
  numerical_memory_observation order
    ({|output_format:=format;output_allocation:=id;output_offset:=offset|}::slots) budget
    (floating_write_memory order left id source_allocation offset format reference)
    (floating_write_memory order right id candidate_allocation offset format actual).
Proof.
  intros order slots budget left right id source_allocation candidate_allocation offset format reference actual
    [Headers [Frame Observe]] Source Candidate Disjoint Bound.
  split.
  - eapply memory_headers_equiv_trans.
    + apply memory_headers_equiv_sym;apply floating_write_headers;exact Source.
    + eapply memory_headers_equiv_trans;[exact Headers|apply floating_write_headers;exact Candidate].
  - split.
    + eapply memory_framing_trans with (middle:=left).
      * apply memory_framing_sym;eapply memory_framing_slots_mono with
          (small:=[{|output_format:=format;output_allocation:=id;output_offset:=offset|}]);
          [intros slot [<-|[]];left;reflexivity|apply floating_write_single_frame;exact Source].
      * eapply memory_framing_trans with (middle:=right).
        -- eapply memory_framing_slots_mono with (small:=slots);[intros slot Hin;right;exact Hin|exact Frame].
        -- eapply memory_framing_slots_mono with
            (small:=[{|output_format:=format;output_allocation:=id;output_offset:=offset|}]);
            [intros slot [<-|[]];left;reflexivity|apply floating_write_single_frame;exact Candidate].
    + intros slot [<-|Hin].
      * exists reference,actual;split;[apply floating_written_slot_value;exact(proj1(proj2 Bound))|].
        split;[apply floating_written_slot_value;exact(proj1(proj2(proj2 Bound)))|exact Bound].
      * destruct (Observe slot Hin) as [old_reference [old_actual [OldSource [OldCandidate OldBound]]]].
        exists old_reference,old_actual.
        rewrite (floating_written_slot_preserves_disjoint _ _ _ _ _ _ _ _ Source (Disjoint slot Hin)),
          (floating_written_slot_preserves_disjoint _ _ _ _ _ _ _ _ Candidate (Disjoint slot Hin));auto.
Qed.

Theorem budgeted_encoded_store_extend : forall order slots budget left right id source_allocation candidate_allocation
    offset format reference actual,
  budgeted_memory_observation order slots budget left right ->
  floating_observation_defined order slots left ->
  left id=Some source_allocation ->right id=Some candidate_allocation ->
  (forall slot,In slot slots ->floating_slot_disjoint
    {|output_format:=format;output_allocation:=id;output_offset:=offset|} slot) ->
  floating_budget_equiv format
    (budget {|output_format:=format;output_allocation:=id;output_offset:=offset|}) reference actual ->
  budgeted_memory_observation order
    ({|output_format:=format;output_allocation:=id;output_offset:=offset|}::slots) budget
    (floating_write_memory order left id source_allocation offset format reference)
    (floating_write_memory order right id candidate_allocation offset format actual) /\
  floating_observation_defined order
    ({|output_format:=format;output_allocation:=id;output_offset:=offset|}::slots)
    (floating_write_memory order left id source_allocation offset format reference).
Proof.
  intros order slots budget left right id source_allocation candidate_allocation offset format reference actual
    Prior Defined Source Candidate Disjoint Bound.
  pose proof (numerical_encoded_store_extend _ _ _ _ _ _ _ _ _ _ _ _
    (budgeted_observation_defined_numerical _ _ _ _ _ Prior Defined) Source Candidate Disjoint Bound) as After.
  split.
  - split.
    + intros slot [<-|Hin];[exact(proj1 Bound)|exact(proj1 Prior slot Hin)].
    + right;exact After.
  - eapply numerical_observation_source_defined;exact After.
Qed.

(** The resolved slot is explicit. Static typed-view evidence and actual store
    execution establish the encoded write, including allocation identity. *)
Theorem actual_floating_store_encoded : forall iw cfg context memory format view args raw final offset,
  typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} ->
  floating_raw_valid format raw ->resolve_memref_access iw view args=Returned offset ->
  eval_runtime_memref_store iw cfg context memory (FloatingMemrefBinding format view) args
    (FloatingBinding (FloatBits format raw))=Returned final ->
  exists allocation,memory(view_allocation view)=Some allocation /\
    final=floating_write_memory (config_byte_order cfg) memory (view_allocation view) allocation offset format raw.
Proof.
  intros iw cfg context memory format view args raw final offset View Raw Resolve Store.
  rewrite runtime_floating_store_compatibility in Store by assumption.
  destruct (typed_memref_store_safe _ _ _ _ _ _ _ _ Store) as [_ [_ [_ [resolved [Resolved ByteStore]]]]].
  cbn [typed_view_layout typed_view_kind] in Resolved,ByteStore;rewrite Resolve in Resolved;inversion Resolved;subst resolved.
  destruct (typed_byte_store_effect _ _ _ _ _ _ _ _ _ ByteStore) as [allocation [Present Write]].
  exists allocation;split;[exact Present|exact Write].
Qed.

Theorem actual_floating_store_extend : forall iw cfg source_context candidate_context slots budget left right format source_view candidate_view
    source_args candidate_args reference actual source_final candidate_final offset id,
  budgeted_memory_observation (config_byte_order cfg) slots budget left right ->
  floating_observation_defined (config_byte_order cfg) slots left ->
  typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=source_view|} ->
  typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=candidate_view|} ->
  view_allocation source_view=id ->view_allocation candidate_view=id ->
  resolve_memref_access iw source_view source_args=Returned offset ->
  resolve_memref_access iw candidate_view candidate_args=Returned offset ->
  eval_runtime_memref_store iw cfg source_context left (FloatingMemrefBinding format source_view) source_args
    (FloatingBinding (FloatBits format reference))=Returned source_final ->
  eval_runtime_memref_store iw cfg candidate_context right (FloatingMemrefBinding format candidate_view) candidate_args
    (FloatingBinding (FloatBits format actual))=Returned candidate_final ->
  (forall slot,In slot slots ->floating_slot_disjoint
    {|output_format:=format;output_allocation:=id;output_offset:=offset|} slot) ->
  floating_budget_equiv format
    (budget {|output_format:=format;output_allocation:=id;output_offset:=offset|}) reference actual ->
  budgeted_memory_observation (config_byte_order cfg)
    ({|output_format:=format;output_allocation:=id;output_offset:=offset|}::slots) budget source_final candidate_final /\
  floating_observation_defined (config_byte_order cfg)
    ({|output_format:=format;output_allocation:=id;output_offset:=offset|}::slots) source_final.
Proof.
  intros iw cfg source_context candidate_context slots budget left right format source_view candidate_view source_args candidate_args
    reference actual source_final candidate_final offset id Prior Defined SourceView CandidateView SourceId CandidateId
    SourceResolve CandidateResolve SourceStore CandidateStore Disjoint Bound.
  destruct (actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _ SourceView
    (proj1(proj2 Bound)) SourceResolve SourceStore) as [source_allocation [Source SourceAfter]].
  destruct (actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _ CandidateView
    (proj1(proj2(proj2 Bound))) CandidateResolve CandidateStore) as [candidate_allocation [Candidate CandidateAfter]].
  rewrite SourceId in Source,SourceAfter;rewrite CandidateId in Candidate,CandidateAfter.
  subst source_final candidate_final;eapply budgeted_encoded_store_extend;eassumption.
Qed.

(** Original output coverage is a checked compiler fact. It can identify a
    processed list by membership; the order of independent stores is arbitrary. *)
Theorem budgeted_observation_complete_coverage : forall order processed complete budget left right,
  (forall slot,In slot processed <->In slot complete) ->
  budgeted_memory_observation order processed budget left right ->
  budgeted_memory_observation order complete budget left right.
Proof.
  intros order processed complete budget left right Coverage [Nonnegative [Exact|[Headers [Frame Observe]]]].
  - split;[intros slot Hin;apply Nonnegative;apply Coverage;exact Hin|left;exact Exact].
  - split;[intros slot Hin;apply Nonnegative;apply Coverage;exact Hin|right].
    split;[exact Headers|];split.
    + eapply memory_framing_slots_mono;[intros slot Hin;apply Coverage;exact Hin|exact Frame].
    + intros slot Hin;apply Observe;apply Coverage;exact Hin.
Qed.

Lemma budgeted_observation_headers : forall order slots budget left right,
  budgeted_memory_observation order slots budget left right ->memory_headers_equiv left right.
Proof.
  intros order slots budget left right [_ [Exact|[Headers _]]];[|exact Headers].
  intros id;specialize(Exact id);destruct(left id),(right id);try contradiction;[exact(proj1 Exact)|exact I].
Qed.

Lemma budgeted_observation_runtime_headers : forall order slots budget left right,
  budgeted_memory_observation order slots budget left right ->memory_headers_equal left right.
Proof.
  intros order slots budget left right Observe id.
  pose proof (budgeted_observation_headers _ _ _ _ _ Observe id) as Headers.
  unfold memory_headers_equal;destruct(left id),(right id);try contradiction;[cbn;rewrite Headers;reflexivity|reflexivity].
Qed.

Theorem budgeted_observation_read_event : forall order slots budget iw cfg left right event,
  budgeted_memory_observation order slots budget left right ->
  read_event_effect iw cfg left event ->
  (forall address,event_offset event<=address<event_offset event+Z.of_nat(storage_bytes(event_width event)) ->
    ~floating_output_byte slots (event_allocation event) address) ->
  read_event_effect iw cfg right event.
Proof.
  intros order slots budget iw cfg left right event Observe [Mode [source [Source [Bytes Value]]]] Outside.
  pose proof (budgeted_observation_headers _ _ _ _ _ Observe (event_allocation event)) as Headers.
  rewrite Source in Headers;destruct(right(event_allocation event)) as [candidate|] eqn:Candidate;[|contradiction].
  split;[exact Mode|];exists candidate;split;[exact Candidate|];split;[|exact Value].
  rewrite <-Bytes;symmetry;apply read_bytes_extensional;intros address Range.
  exact(proj2(budgeted_observation_nonoutput_exact _ _ _ _ _ _ _ _ _ Observe Source Candidate (Outside address Range))).
Qed.

Theorem budgeted_observation_runtime_load : forall order slots budget iw cfg context left right binding args value event,
  budgeted_memory_observation order slots budget left right ->
  traced_runtime_memref_load iw cfg context left binding args=Returned(value,event) ->
  (forall address,event_offset event<=address<event_offset event+Z.of_nat(storage_bytes(event_width event)) ->
    ~floating_output_byte slots (event_allocation event) address) ->
  traced_runtime_memref_load iw cfg context right binding args=Returned(value,event).
Proof.
  intros order slots budget iw cfg context left right binding args value event Observe Load Outside.
  eapply traced_runtime_memref_load_replay;[exact Load|eapply budgeted_observation_runtime_headers;exact Observe|].
  eapply budgeted_observation_read_event;[exact Observe|exact(proj1(proj2(traced_runtime_load_faithful _ _ _ _ _ _ _ _ Load)))|exact Outside].
Qed.

Theorem budgeted_observation_prefix_reads : forall order slots budget iw cfg context instructions environment left right,
  budgeted_memory_observation order slots budget left right ->
  (forall id binding args value event,In id(readonly_prefix_views instructions) ->environment id=Some binding ->
    traced_runtime_memref_load iw cfg context left binding args=Returned(value,event) ->
    forall address,event_offset event<=address<event_offset event+Z.of_nat(storage_bytes(event_width event)) ->
      ~floating_output_byte slots (event_allocation event) address) ->
  prefix_load_memory_agreement iw cfg context instructions environment left right.
Proof.
  intros order slots budget iw cfg context instructions environment left right Observe Outside id binding args value event Hin Known Load.
  eapply budgeted_observation_read_event;[exact Observe|exact(proj1(proj2(traced_runtime_load_faithful _ _ _ _ _ _ _ _ Load)))|].
  exact(Outside _ _ _ _ _ Hin Known Load).
Qed.

(** Single-source write framing also preserves immutable operand loads. This
    links every later source output iteration back to its original inputs. *)
Lemma memory_headers_equiv_runtime_headers : forall left right,
  memory_headers_equiv left right ->memory_headers_equal left right.
Proof.
  intros left right Headers id;specialize(Headers id).
  destruct(left id),(right id);try contradiction;[cbn;rewrite Headers;reflexivity|reflexivity].
Qed.

Theorem framed_memory_read_event : forall slots iw cfg left right event,
  memory_headers_equiv left right ->memory_framing slots left right ->
  read_event_effect iw cfg left event ->
  (forall address,event_offset event<=address<event_offset event+Z.of_nat(storage_bytes(event_width event)) ->
    ~floating_output_byte slots (event_allocation event) address) ->
  read_event_effect iw cfg right event.
Proof.
  intros slots iw cfg left right event Headers Frame [Mode [source [Source [Bytes Value]]]] Outside.
  specialize(Headers(event_allocation event));rewrite Source in Headers.
  destruct(right(event_allocation event)) as [candidate|] eqn:Candidate;[|contradiction].
  split;[exact Mode|];exists candidate;split;[exact Candidate|];split;[|exact Value].
  rewrite <-Bytes;symmetry;apply read_bytes_extensional;intros address Range.
  specialize(Frame(event_allocation event) address (Outside address Range));rewrite Source,Candidate in Frame;exact Frame.
Qed.

Theorem framed_memory_runtime_load : forall slots iw cfg context left right binding args value event,
  memory_headers_equiv left right ->memory_framing slots left right ->
  traced_runtime_memref_load iw cfg context left binding args=Returned(value,event) ->
  (forall address,event_offset event<=address<event_offset event+Z.of_nat(storage_bytes(event_width event)) ->
    ~floating_output_byte slots (event_allocation event) address) ->
  traced_runtime_memref_load iw cfg context right binding args=Returned(value,event).
Proof.
  intros slots iw cfg context left right binding args value event Headers Frame Load Outside.
  eapply traced_runtime_memref_load_replay;[exact Load|apply memory_headers_equiv_runtime_headers;exact Headers|].
  eapply framed_memory_read_event;[exact Headers|exact Frame|exact(proj1(proj2(traced_runtime_load_faithful _ _ _ _ _ _ _ _ Load)))|exact Outside].
Qed.

Theorem actual_floating_store_preserves_read : forall iw cfg context memory format view args raw final offset
    binding read_args value event,
  typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} ->
  floating_raw_valid format raw ->resolve_memref_access iw view args=Returned offset ->
  eval_runtime_memref_store iw cfg context memory (FloatingMemrefBinding format view) args
    (FloatingBinding(FloatBits format raw))=Returned final ->
  traced_runtime_memref_load iw cfg context memory binding read_args=Returned(value,event) ->
  (forall address,event_offset event<=address<event_offset event+Z.of_nat(storage_bytes(event_width event)) ->
    ~floating_output_byte [{|output_format:=format;output_allocation:=view_allocation view;output_offset:=offset|}]
      (event_allocation event) address) ->
  traced_runtime_memref_load iw cfg context final binding read_args=Returned(value,event).
Proof.
  intros iw cfg context memory format view args raw final offset binding read_args value event
    View Raw Resolve Store Load Outside.
  destruct(actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _ View Raw Resolve Store) as [allocation [Present After]].
  subst final;eapply framed_memory_runtime_load;[apply floating_write_headers;exact Present|
    apply floating_write_single_frame;exact Present|exact Load|exact Outside].
Qed.

Theorem framed_memory_prefix_reads : forall slots iw cfg context instructions environment left right,
  memory_headers_equiv left right ->memory_framing slots left right ->
  (forall id binding args value event,In id(readonly_prefix_views instructions) ->environment id=Some binding ->
    traced_runtime_memref_load iw cfg context left binding args=Returned(value,event) ->
    forall address,event_offset event<=address<event_offset event+Z.of_nat(storage_bytes(event_width event)) ->
      ~floating_output_byte slots (event_allocation event) address) ->
  prefix_load_memory_agreement iw cfg context instructions environment left right.
Proof.
  intros slots iw cfg context instructions environment left right Headers Frame Outside id binding args value event Hin Known Load.
  eapply framed_memory_read_event;[exact Headers|exact Frame|exact(proj1(proj2(traced_runtime_load_faithful _ _ _ _ _ _ _ _ Load)))|].
  exact(Outside _ _ _ _ _ Hin Known Load).
Qed.
