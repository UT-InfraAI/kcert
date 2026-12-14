(** * Caller facts of the row-scan contract.
    The pass checks that the contract bounds the row count, makes the input
    readable and fully initialized, makes the output writable, aligns both to
    words and separates them. Every caller then supplies two flat FP32 views
    and an in-range row count. A masked scan also takes a readable, fully
    initialized flat view of 32-bit mask words, separate from the output. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits ExecutionOutcome RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref RankedLayout FiniteMemory KernelArguments TypedStorage TypedMemref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts base.ContractArguments base.ContractAlignment memory.RankOneAccess admission.ArgumentAdmission.
Import ListNotations.
Open Scope Z_scope.

Definition scan_parameters (masked:bool) capacity :=
  [FloatingMemrefType Binary32 (rank_one_constraints Store32 capacity);FloatingMemrefType Binary32 (rank_one_constraints Store32 capacity);
   ScalarType Index]++(if masked then [MemrefType (rank_one_constraints Store32 (capacity/4))] else []).

(** The mask holds one byte per element, read as [capacity/4] words. *)
Definition mask_schema_ok (schema:input_contract_schema) capacity :=
  (capacity mod 4=?0) &&
  match find_buffer_requirement (contract_buffers schema) 3 with
  | Some requirement=>buffer_readable requirement && storage_alignment_compatibleb (buffer_alignment requirement) Store32 &&
      existsb (full_initialization_clause Store32 (capacity/4) 3) (buffer_initialized requirement) | None=>false end &&
  existsb (fun pair=>(Nat.eqb (fst pair) 3 && Nat.eqb (snd pair) 1) || (Nat.eqb (fst pair) 1 && Nat.eqb (snd pair) 3))
    (contract_separations schema).
Definition base_schema_ok (schema:input_contract_schema) capacity limit :=
  match find_scalar_requirement (contract_scalars schema) 2 with
  | Some requirement=>(0<=?scalar_lower requirement) && (scalar_upper requirement<=?limit) | None=>false end &&
  match find_buffer_requirement (contract_buffers schema) 0 with
  | Some requirement=>buffer_readable requirement && storage_alignment_compatibleb (buffer_alignment requirement) Store32 &&
      existsb (full_initialization_clause Store32 capacity 0) (buffer_initialized requirement) | None=>false end &&
  match find_buffer_requirement (contract_buffers schema) 1 with
  | Some requirement=>buffer_writable requirement && storage_alignment_compatibleb (buffer_alignment requirement) Store32
  | None=>false end &&
  existsb (fun pair=>(Nat.eqb (fst pair) 0 && Nat.eqb (snd pair) 1) || (Nat.eqb (fst pair) 1 && Nat.eqb (snd pair) 0))
    (contract_separations schema).
Definition scan_schema_ok (masked:bool) (schema:input_contract_schema) capacity limit :=
  base_schema_ok schema capacity limit && (if masked then mask_schema_ok schema capacity else true).

Definition view_facts iw cfg (memory:byte_memory) (view:memref_descriptor) capacity (allocation:byte_allocation) : Prop :=
  memory (view_allocation view)=Some allocation /\ allocation_live allocation=true /\ allocation_domain allocation=GlobalDomain /\
  admit_descriptor iw cfg memory view=Returned tt /\ view_element view=Store32 /\ view_offset view=0 /\
  view_extents view=[capacity] /\ view_strides view=[1] /\ allocation_base allocation mod 4=0.

Section Facts.
Variables (iw:index_width) (cfg:byte_memory_config).
Variables (schema:input_contract_schema) (values:list runtime_binding) (entries:list allocation_entry).
Variables (capacity limit:Z).
Variable masked:bool.
Hypothesis valid:input_contract_valid iw cfg (scan_parameters masked capacity) schema values entries.
Hypothesis schema_ok:scan_schema_ok masked schema capacity limit=true.

Lemma buffer_view : forall position requirement view allocation,
  find_buffer_requirement (contract_buffers schema) position=Some requirement ->
  argument_view values position=Some view -> listed_memory entries (view_allocation view)=Some allocation -> view_offset view=0 ->
  storage_alignment_compatibleb (buffer_alignment requirement) Store32=true ->
  allocation_base allocation mod 4=0 /\ (buffer_readable requirement=true -> allocation_readable allocation=true) /\
  (buffer_writable requirement=true -> allocation_writable allocation=true) /\
  Forall (initialized_region_valid iw values allocation) (buffer_initialized requirement).
Proof.
  intros position requirement view allocation Found View Allocation Offset Compatible.
  destruct (find_buffer_requirement_sound _ _ _ Found) as [Inside Position].
  destruct (input_contract_buffer_fact _ _ _ _ _ _ _ valid Inside) as [view' [allocation' [View' [Allocation' [_ [Base [_ [Read [Write Init]]]]]]]]].
  rewrite Position in View';rewrite View in View';injection View' as <-.
  rewrite Allocation in Allocation';injection Allocation' as <-.
  rewrite Offset,Z.mul_0_r,Z.add_0_r in Base.
  split;[exact (stronger_alignment_respects_storage _ Store32 _ Compatible Base)|split;[exact Read|split;[exact Write|exact Init]]].
Qed.

Theorem scan_caller_facts : exists input output input_allocation output_allocation rows rest,
  values=[FloatingMemrefBinding Binary32 input;FloatingMemrefBinding Binary32 output;ScalarBinding (Bits Index rows)]++rest /\
  (masked=false -> rest=[]) /\
  view_facts iw cfg (listed_memory entries) input capacity input_allocation /\ allocation_readable input_allocation=true /\
  initialized_bytes input_allocation 0 (4*capacity) /\
  view_facts iw cfg (listed_memory entries) output capacity output_allocation /\ allocation_writable output_allocation=true /\
  view_allocation input<>view_allocation output /\ 0<=rows<=limit /\ allocations_disjoint (listed_memory entries).
Proof.
  pose proof valid as [Types _].
  assert (Shape:exists v0 v1 v2 rest,values=v0::v1::v2::rest /\ (masked=false -> rest=[])).
  { pose proof (Forall2_length Types) as L;unfold scan_parameters in L;rewrite length_app in L;cbn in L;clear -L.
    destruct values as [|v0 [|v1 [|v2 rest]]];cbn in L;try (destruct masked;discriminate).
    exists v0,v1,v2,rest;split;[reflexivity|intros ->;destruct rest;[reflexivity|discriminate]]. }
  destruct Shape as [v0 [v1 [v2 [rest [Values Rest]]]]].
  destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ 0 Binary32 Store32 capacity v0 valid eq_refl ltac:(rewrite Values;reflexivity))
    as [input [input_allocation [E0 [View0 [Found0 [Live0 [Global0 [Admit0 [Element0 [Space0 [Offset0 [Extents0 [Strides0 _]]]]]]]]]]]]].
  destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ 1 Binary32 Store32 capacity v1 valid eq_refl ltac:(rewrite Values;reflexivity))
    as [output [output_allocation [E1 [View1 [Found1 [Live1 [Global1 [Admit1 [Element1 [Space1 [Offset1 [Extents1 [Strides1 _]]]]]]]]]]]]].
  pose proof schema_ok as Schema;unfold scan_schema_ok,base_schema_ok in Schema;rewrite !Bool.andb_true_iff in Schema.
  destruct Schema as [[[[Scalar Buffer0] Buffer1] Separation] _].
  destruct (find_scalar_requirement (contract_scalars schema) 2) as [requirement|] eqn:Requirement;[|discriminate].
  apply Bool.andb_true_iff in Scalar as [Lower Upper];apply Z.leb_le in Lower;apply Z.leb_le in Upper.
  destruct (checked_argument_bound _ _ _ _ _ _ _ _ valid Requirement) as [number [Number Bounds]].
  destruct (input_contract_integer_argument _ _ _ _ _ _ 2 Index v2 valid eq_refl ltac:(rewrite Values;reflexivity)) as [bits [E2 Bits_ok]].
  unfold argument_integer in Number;rewrite Values in Number;cbn [nth_error] in Number;rewrite E2 in Number;rewrite (proj2 (value_wfb_spec _ _) Bits_ok) in Number.
  injection Number as Number.
  assert (Signed:signed_bits iw Index bits=bits) by (apply signed_nonnegative_canonical;[exact Bits_ok|lia]).
  rewrite Signed in Number;subst number.
  destruct (find_buffer_requirement (contract_buffers schema) 0) as [r0|] eqn:R0;[|discriminate].
  destruct (find_buffer_requirement (contract_buffers schema) 1) as [r1|] eqn:R1;[|discriminate].
  apply Bool.andb_true_iff in Buffer0 as [Buffer0 Clause0];apply Bool.andb_true_iff in Buffer0 as [Readable0 Compatible0].
  apply Bool.andb_true_iff in Buffer1 as [Writable1 Compatible1].
  destruct (buffer_view 0 r0 input input_allocation R0 View0 Found0 Offset0 Compatible0) as [Base0 [Read0 [_ Init0]]].
  destruct (buffer_view 1 r1 output output_allocation R1 View1 Found1 Offset1 Compatible1) as [Base1 [_ [Write1 _]]].
  pose proof (full_initialization_clause_sound _ _ _ Store32 capacity 0 input _ View0 Offset0 Init0 Clause0) as Initialized.
  exists input,output,input_allocation,output_allocation,bits,rest;split;[rewrite Values,E0,E1,E2;reflexivity|split;[exact Rest|]].
  split;[repeat split;assumption|split;[exact (Read0 Readable0)|split;[exact Initialized|]]].
  split;[repeat split;assumption|split;[exact (Write1 Writable1)|split;[|split;[lia|]]]].
  - apply existsb_exists in Separation as [[first second] [Inside Pair]];cbn [fst snd] in Pair.
    pose proof (input_contract_separation_fact _ _ _ _ _ _ _ valid Inside) as [left [right [Left [Right Different]]]].
    cbn [fst snd] in Left,Right.
    destruct first as [|[|first]];destruct second as [|[|second]];cbn in Pair;try discriminate;
      rewrite Values,E0,E1 in Left,Right;cbn in Left,Right;injection Left as <-;injection Right as <-;congruence.
  - exact (input_contract_memory_disjoint _ _ _ _ _ _ valid).
Qed.
Theorem mask_caller_facts : forall input output rows rest,
  values=[FloatingMemrefBinding Binary32 input;FloatingMemrefBinding Binary32 output;ScalarBinding (Bits Index rows)]++rest ->
  masked=true ->
  exists mask mask_allocation,rest=[MemrefBinding mask] /\
    view_facts iw cfg (listed_memory entries) mask (capacity/4) mask_allocation /\ allocation_readable mask_allocation=true /\
    initialized_bytes mask_allocation 0 (4*(capacity/4)) /\ view_allocation mask<>view_allocation output /\ capacity mod 4=0.
Proof.
  intros input output rows rest Values Masked.
  pose proof valid as [Types _].
  pose proof (Forall2_length Types) as L;rewrite Values in L;unfold scan_parameters in L;rewrite Masked in L;rewrite length_app in L;cbn in L.
  destruct rest as [|v3 [|v4 more]];cbn in L;try discriminate.
  destruct (input_contract_rank_one_view _ _ _ _ _ _ 3 Store32 (capacity/4) v3 valid ltac:(unfold scan_parameters;rewrite Masked;reflexivity)
    ltac:(rewrite Values;reflexivity))
    as [mask [mask_allocation [E3 [View3 [Found3 [Live3 [Global3 [Admit3 [Element3 [Space3 [Offset3 [Extents3 Strides3]]]]]]]]]]]].
  pose proof schema_ok as Schema;unfold scan_schema_ok in Schema;rewrite Masked in Schema;apply Bool.andb_true_iff in Schema as [_ Mask_ok].
  unfold mask_schema_ok in Mask_ok;rewrite !Bool.andb_true_iff in Mask_ok;destruct Mask_ok as [[Divides Buffer3] Separation3].
  destruct (find_buffer_requirement (contract_buffers schema) 3) as [r3|] eqn:R3;[|discriminate].
  apply Bool.andb_true_iff in Buffer3 as [Buffer3 Clause3];apply Bool.andb_true_iff in Buffer3 as [Readable3 Compatible3].
  destruct (buffer_view 3 r3 mask mask_allocation R3 View3 Found3 Offset3 Compatible3) as [Base3 [Read3 [_ Init3]]].
  pose proof (full_initialization_clause_sound _ _ _ Store32 (capacity/4) 3 mask _ View3 Offset3 Init3 Clause3) as Initialized.
  exists mask,mask_allocation;split;[rewrite E3;reflexivity|].
  split;[repeat split;assumption|split;[exact (Read3 Readable3)|split;[exact Initialized|split;[|apply Z.eqb_eq;exact Divides]]]].
  apply existsb_exists in Separation3 as [[first second] [Inside Pair]];cbn [fst snd] in Pair.
  pose proof (input_contract_separation_fact _ _ _ _ _ _ _ valid Inside) as [left [right [Left [Right Different]]]].
  cbn [fst snd] in Left,Right.
  destruct first as [|[|[|[|first]]]];destruct second as [|[|[|[|second]]]];cbn in Pair;try discriminate;
    rewrite Values,E3 in Left,Right;cbn in Left,Right;injection Left as <-;injection Right as <-;congruence.
Qed.
End Facts.

(** ** From caller facts to ready views and words *)
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.

Lemma view_facts_ready : forall iw cfg memory view capacity allocation owner mode,
  view_facts iw cfg memory view capacity allocation -> access_permission mode allocation=true ->
  config_alignment cfg Store32=4 -> 4*capacity<scalar_half iw Index ->
  view_at iw cfg owner mode memory view capacity GlobalDomain (allocation_base allocation).
Proof.
  intros iw cfg memory view capacity allocation owner mode [Found [Live [Global [Admit [Element [Offset [Extents [Strides Base]]]]]]]]
    Permission Alignment Extent.
  exists allocation;split;[|split;[exact Global|reflexivity]].
  split;try assumption.
  - repeat split;assumption.
  - rewrite Global;exact I.
Qed.

Definition word_bytes (allocation:byte_allocation) g :=
  match read_bytes (allocation_cells allocation) (4*g) 4 with Returned bytes=>bytes | _=>[] end.
Lemma initialized_words : forall memory id allocation capacity g,memory id=Some allocation ->
  initialized_bytes allocation 0 (4*capacity) -> 0<=g<capacity -> word_at memory id g (word_bytes allocation g).
Proof.
  intros memory id allocation capacity g Found Initialized Range.
  destruct (initialized_bytes_readable 4 allocation 0 (4*capacity) (4*g) Initialized ltac:(lia) ltac:(change (Z.of_nat 4) with 4;lia)) as [bytes Read].
  exists allocation;split;[exact Found|unfold word_bytes;rewrite Read;reflexivity].
Qed.
