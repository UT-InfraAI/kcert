(** * Ranked integer memref descriptors
    These are runtime descriptors. StaticTypes separately checks internal type constraints.
    Views preserve allocation identity and use explicit element strides. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory RankedLayout.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Inductive address_space := GlobalSpace | WorkgroupSpace | PrivateSpace.

Definition domain_space (d : memory_domain) : address_space :=
  match d with GlobalDomain => GlobalSpace | WorkgroupDomain _ => WorkgroupSpace | PrivateDomain _ _ => PrivateSpace end.

Definition space_eqb (a b : address_space) : bool :=
  match a, b with GlobalSpace, GlobalSpace | WorkgroupSpace, WorkgroupSpace | PrivateSpace, PrivateSpace => true | _, _ => false end.

Lemma space_eqb_spec : forall a b, space_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; intros H; try discriminate; congruence. Qed.

Definition storage_eqb (a b : storage_width) : bool :=
  match a, b with Store8, Store8 | Store16, Store16 | Store32, Store32 | Store64, Store64 => true | _, _ => false end.

Record memref_descriptor := {
  view_allocation : nat;
  view_element : storage_width;
  view_space : address_space;
  view_offset : Z;
  view_extents : list Z;
  view_strides : list Z;
}.

Definition nonnegative_index (iw : index_width) (z : Z) : Prop := 0 <= z < scalar_half iw Index.
Definition nonnegative_indexb (iw : index_width) (z : Z) : bool := (0 <=? z) && (z <? scalar_half iw Index).

Lemma nonnegative_indexb_spec : forall iw z,
  nonnegative_indexb iw z = true <-> nonnegative_index iw z.
Proof. intros. unfold nonnegative_indexb, nonnegative_index. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.

Definition descriptor_shape (iw : index_width) (d : memref_descriptor) : Prop :=
  nonnegative_index iw (view_offset d) /\
  length (view_extents d) = length (view_strides d) /\
  Forall (nonnegative_index iw) (view_extents d) /\
  Forall (fun s => 0 < s /\ nonnegative_index iw s) (view_strides d).

Definition descriptor_shape_check (iw : index_width) (d : memref_descriptor) : bool :=
  nonnegative_indexb iw (view_offset d) &&
  Nat.eqb (length (view_extents d)) (length (view_strides d)) &&
  forallb (nonnegative_indexb iw) (view_extents d) &&
  forallb (fun s => (0 <? s) && nonnegative_indexb iw s) (view_strides d).

Theorem descriptor_shape_check_sound : forall iw d,
  descriptor_shape_check iw d = true -> descriptor_shape iw d.
Proof.
  intros iw d H. unfold descriptor_shape_check in H.
  repeat rewrite Bool.andb_true_iff in H. destruct H as [[[Ho Hrank] Hext] Hstr].
  unfold descriptor_shape.
  split; [apply nonnegative_indexb_spec; exact Ho|].
  split; [apply Nat.eqb_eq; exact Hrank|]. split.
  - apply Forall_forall. intros x Hx. apply nonnegative_indexb_spec.
    apply forallb_forall with (x := x) in Hext; assumption.
  - apply Forall_forall. intros x Hx.
    apply forallb_forall with (x := x) in Hstr; [|exact Hx].
    apply Bool.andb_true_iff in Hstr as [Hp Hi].
    split; [apply Z.ltb_lt; exact Hp|apply nonnegative_indexb_spec; exact Hi].
Qed.

Fixpoint dot_indices (indices strides : list Z) : Z :=
  match indices, strides with i :: rest, s :: ss => i * s + dot_indices rest ss | _, _ => 0 end.

Fixpoint view_span (extents strides : list Z) : Z :=
  match extents, strides with e :: rest, s :: ss => (e - 1) * s + view_span rest ss | _, _ => 0 end.

Definition view_empty (d : memref_descriptor) : bool := existsb (fun e => e =? 0) (view_extents d).

Definition view_last_element (d : memref_descriptor) : Z :=
  view_offset d + if view_empty d then 0 else view_span (view_extents d) (view_strides d).

Definition view_byte_end (d : memref_descriptor) : Z :=
  Z.of_nat (storage_bytes (view_element d)) *
    (if view_empty d then view_offset d else view_last_element d + 1).

Definition descriptor_allocation_check (iw : index_width) (a : byte_allocation) (d : memref_descriptor) : bool :=
  space_eqb (view_space d) (domain_space (allocation_domain a)) &&
  nonnegative_indexb iw (view_last_element d) && (view_byte_end d <=? allocation_size a).

Definition admit_descriptor (iw : index_width) (cfg : byte_memory_config)
    (m : byte_memory) (d : memref_descriptor) : execution_outcome unit :=
  if descriptor_shape_check iw d then
    match m (view_allocation d) with
    | None => Undefined "unknown memref allocation"
    | Some a =>
        if allocation_validb cfg a then
          if descriptor_allocation_check iw a d then Returned tt
          else Undefined "memref layout or allocation bounds"
        else Unsupported "invalid allocation metadata"
    end
  else Unsupported "memref descriptor shape".

Theorem admit_descriptor_sound : forall iw cfg m d,
  admit_descriptor iw cfg m d = Returned tt ->
  descriptor_shape iw d /\ exists a, m (view_allocation d) = Some a /\
    allocation_valid cfg a /\ view_space d = domain_space (allocation_domain a) /\
    nonnegative_index iw (view_last_element d) /\ view_byte_end d <= allocation_size a.
Proof.
  intros iw cfg m d H. unfold admit_descriptor in H.
  destruct (descriptor_shape_check iw d) eqn:Es; [|discriminate].
  destruct (m (view_allocation d)) as [a|] eqn:Ea; [|discriminate].
  destruct (allocation_validb cfg a) eqn:Ev; [|discriminate].
  destruct (descriptor_allocation_check iw a d) eqn:Ec; [|discriminate].
  split; [apply descriptor_shape_check_sound; exact Es|].
  exists a. split; [reflexivity|]. split; [apply allocation_validb_spec; exact Ev|].
  unfold descriptor_allocation_check in Ec. repeat rewrite Bool.andb_true_iff in Ec.
  destruct Ec as [[Espace Ei] Eb].
  split; [apply space_eqb_spec; exact Espace|].
  split; [apply nonnegative_indexb_spec; exact Ei|apply Z.leb_le; exact Eb].
Qed.

Fixpoint decode_indices (iw : index_width) (args : list scalar_value) : option (list Z) :=
  match args with
  | [] => Some []
  | Bits Index z :: rest =>
      if value_wfb iw (Bits Index z) then
        match decode_indices iw rest with Some zs => Some (z :: zs) | None => None end
      else None
  | _ => None
  end.

Fixpoint indices_check (extents indices : list Z) : bool :=
  match extents, indices with
  | [], [] => true
  | e :: es, i :: rest => (0 <=? i) && (i <? e) && indices_check es rest
  | _, _ => false
  end.

Theorem indices_check_sound : forall extents indices,
  indices_check extents indices = true -> Forall2 (fun e i => 0 <= i < e) extents indices.
Proof.
  induction extents as [|e es IH]; intros [|i rest] H; cbn in H; try discriminate; constructor.
  - repeat rewrite Bool.andb_true_iff in H. destruct H as [[Hlo Hhi] Hr].
    apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi. auto.
  - apply IH. repeat rewrite Bool.andb_true_iff in H. tauto.
Qed.

Definition memref_byte_offset (d : memref_descriptor) (indices : list Z) : Z :=
  Z.of_nat (storage_bytes (view_element d)) * (view_offset d + dot_indices indices (view_strides d)).

Definition resolve_memref_access (iw : index_width) (d : memref_descriptor)
    (args : list scalar_value) : execution_outcome Z :=
  match decode_indices iw args with
  | None => Unsupported "memref index binding"
  | Some indices =>
      if indices_check (view_extents d) indices then
        if nonnegative_indexb iw (view_offset d + dot_indices indices (view_strides d)) then
          Returned (memref_byte_offset d indices)
        else Undefined "memref index arithmetic overflow"
      else Undefined "memref index out of bounds"
  end.

Definition eval_memref_load (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (m : byte_memory) (d : memref_descriptor) (args : list scalar_value) : execution_outcome scalar_value :=
  bind_execution (admit_descriptor iw cfg m d) (fun _ =>
    bind_execution (resolve_memref_access iw d args) (fun offset =>
      eval_byte_load iw cfg ctx m (view_allocation d) offset (view_element d))).

Definition eval_memref_store (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (m : byte_memory) (d : memref_descriptor) (args : list scalar_value) (v : scalar_value)
    : execution_outcome byte_memory :=
  bind_execution (admit_descriptor iw cfg m d) (fun _ =>
    bind_execution (resolve_memref_access iw d args) (fun offset =>
      eval_byte_store iw cfg ctx m (view_allocation d) offset (view_element d) v)).

Theorem eval_memref_load_typed : forall iw cfg ctx m d args v,
  eval_memref_load iw cfg ctx m d args = Returned v ->
  descriptor_shape iw d /\ value_type v = storage_type (view_element d) /\ value_well_formed iw v.
Proof.
  intros iw cfg ctx m d args v H. unfold eval_memref_load in H.
  destruct (admit_descriptor iw cfg m d) as [[]|r| |r|r] eqn:Ea; cbn in H; try discriminate.
  destruct (resolve_memref_access iw d args) as [offset|r| |r|r] eqn:Er; cbn in H; try discriminate.
  pose proof (admit_descriptor_sound iw cfg m d Ea) as [Hs _].
  pose proof (eval_byte_load_safe iw cfg ctx m (view_allocation d) offset (view_element d) v H)
    as [a [bs Hsafe]]. tauto.
Qed.

Theorem eval_memref_store_frame_other : forall iw cfg ctx m d args v m' other,
  eval_memref_store iw cfg ctx m d args v = Returned m' ->
  other <> view_allocation d -> m' other = m other.
Proof.
  intros iw cfg ctx m d args v m' other H Hneq. unfold eval_memref_store in H.
  destruct (admit_descriptor iw cfg m d) as [[]|r| |r|r] eqn:Ea; cbn in H; try discriminate.
  destruct (resolve_memref_access iw d args) as [offset|r| |r|r] eqn:Er; cbn in H; try discriminate.
  eapply eval_byte_store_frame_other; eassumption.
Qed.

Definition eval_memref_dim (iw : index_width) (d : memref_descriptor) (dimension : scalar_value)
    : execution_outcome scalar_value :=
  if descriptor_shape_check iw d then
    match dimension with
    | Bits Index z =>
        if value_wfb iw dimension then
          if nonnegative_indexb iw z && (z <? Z.of_nat (length (view_extents d))) then
            match nth_error (view_extents d) (Z.to_nat z) with
            | Some extent => Returned (make_bits iw Index extent)
            | None => Undefined "memref dimension out of bounds"
            end
          else Undefined "memref dimension out of bounds"
        else Unsupported "memref dimension binding"
    | _ => Unsupported "memref dimension binding"
    end
  else Unsupported "memref descriptor shape".

Fixpoint subview_ranges_check (iw : index_width) (extents offsets sizes steps : list Z) : bool :=
  match extents, offsets, sizes, steps with
  | [], [], [], [] => true
  | e :: es, o :: os, n :: ns, s :: ss =>
      nonnegative_indexb iw o && nonnegative_indexb iw n && nonnegative_indexb iw s && (0 <? s) &&
      (if n =? 0 then o <=? e else o + (n - 1) * s <? e) && subview_ranges_check iw es os ns ss
  | _, _, _, _ => false
  end.

Fixpoint multiply_strides (a b : list Z) : list Z :=
  match a, b with x :: xs, y :: ys => x * y :: multiply_strides xs ys | _, _ => [] end.

Fixpoint project_indices (offsets steps indices : list Z) : list Z :=
  match offsets, steps, indices with
  | o :: os, s :: ss, i :: rest => o + s * i :: project_indices os ss rest
  | _, _, _ => []
  end.

Definition subview_descriptor (src : memref_descriptor) (offsets sizes steps : list Z) : memref_descriptor :=
  {| view_allocation := view_allocation src; view_element := view_element src;
     view_space := view_space src; view_offset := view_offset src + dot_indices offsets (view_strides src);
     view_extents := sizes; view_strides := multiply_strides steps (view_strides src) |}.

Definition subview_parameters_check (iw : index_width) (src : memref_descriptor)
    (offsets sizes steps : list Z) : bool :=
  Nat.eqb (length offsets) (length (view_extents src)) &&
  Nat.eqb (length sizes) (length (view_extents src)) &&
  Nat.eqb (length steps) (length (view_extents src)) &&
  forallb (nonnegative_indexb iw) offsets && forallb (nonnegative_indexb iw) sizes &&
  forallb (fun s => (0 <? s) && nonnegative_indexb iw s) steps.

Definition eval_memref_subview (iw : index_width) (src : memref_descriptor)
    (offsets sizes steps : list Z) : execution_outcome memref_descriptor :=
  if descriptor_shape_check iw src && subview_parameters_check iw src offsets sizes steps then
    if subview_ranges_check iw (view_extents src) offsets sizes steps then
      let dst := subview_descriptor src offsets sizes steps in
      if descriptor_shape_check iw dst then Returned dst
      else Undefined "subview descriptor overflow"
    else Undefined "subview out of bounds"
  else Unsupported "subview shape or parameters".

Theorem subview_keeps_allocation : forall iw src offsets sizes steps dst,
  eval_memref_subview iw src offsets sizes steps = Returned dst ->
  view_allocation dst = view_allocation src /\ view_element dst = view_element src /\
  view_space dst = view_space src /\ descriptor_shape iw dst.
Proof.
  intros iw src offsets sizes steps dst H. unfold eval_memref_subview in H.
  destruct (descriptor_shape_check iw src && subview_parameters_check iw src offsets sizes steps); [|discriminate].
  destruct (subview_ranges_check iw (view_extents src) offsets sizes steps); [|discriminate].
  destruct (descriptor_shape_check iw (subview_descriptor src offsets sizes steps)) eqn:E; [|discriminate].
  inversion H; subst. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  apply descriptor_shape_check_sound. exact E.
Qed.

Lemma dot_subview_projection : forall strides offsets steps indices,
  length offsets = length strides -> length steps = length strides -> length indices = length strides ->
  dot_indices (project_indices offsets steps indices) strides =
    dot_indices offsets strides + dot_indices indices (multiply_strides steps strides).
Proof.
  induction strides as [|s ss IH]; intros offsets steps indices Ho Hs Hi;
    destruct offsets as [|o os]; destruct steps as [|t ts]; destruct indices as [|i rest];
    cbn in *; try discriminate; try reflexivity.
  rewrite IH by lia. ring.
Qed.

Theorem subview_byte_address : forall src offsets sizes steps indices,
  length offsets = length (view_strides src) -> length steps = length (view_strides src) ->
  length indices = length (view_strides src) ->
  memref_byte_offset (subview_descriptor src offsets sizes steps) indices =
    memref_byte_offset src (project_indices offsets steps indices).
Proof.
  intros. unfold memref_byte_offset, subview_descriptor. cbn.
  rewrite dot_subview_projection by assumption. ring.
Qed.

Record memref_constraints := {
  constraint_element : storage_width;
  constraint_space : address_space;
  constraint_offset : option Z;
  constraint_extents : list (option Z);
  constraint_strides : list (option Z);
  constraint_identity : bool;
}.

Definition matches_constraint (actual : Z) (expected : option Z) : bool :=
  match expected with None => true | Some z => actual =? z end.

Fixpoint matches_constraints (actual : list Z) (expected : list (option Z)) : bool :=
  match actual, expected with
  | [], [] => true
  | x :: xs, c :: cs => matches_constraint x c && matches_constraints xs cs
  | _, _ => false
  end.

Definition descriptor_layout_check (d:memref_descriptor) (ty:memref_constraints) : bool :=
  if constraint_identity ty then row_major_layout_check (view_offset d) (view_extents d) (view_strides d) else true.

Definition eval_memref_cast (iw : index_width) (d : memref_descriptor) (ty : memref_constraints)
    : execution_outcome memref_descriptor :=
  if descriptor_shape_check iw d && storage_eqb (view_element d) (constraint_element ty) &&
     space_eqb (view_space d) (constraint_space ty) &&
     Nat.eqb (length (view_extents d)) (length (constraint_extents ty)) &&
     Nat.eqb (length (view_strides d)) (length (constraint_strides ty)) then
    if matches_constraint (view_offset d) (constraint_offset ty) &&
       matches_constraints (view_extents d) (constraint_extents ty) &&
       matches_constraints (view_strides d) (constraint_strides ty) && descriptor_layout_check d ty then Returned d
    else Undefined "memref.cast static assertion"
  else Unsupported "memref.cast type or shape".

Theorem memref_cast_keeps_descriptor : forall iw src ty dst,
  eval_memref_cast iw src ty = Returned dst -> dst = src.
Proof.
  intros iw src ty dst H. unfold eval_memref_cast in H.
  destruct (descriptor_shape_check iw src && storage_eqb (view_element src) (constraint_element ty) &&
    space_eqb (view_space src) (constraint_space ty) &&
    Nat.eqb (length (view_extents src)) (length (constraint_extents ty)) &&
    Nat.eqb (length (view_strides src)) (length (constraint_strides ty))); [|discriminate].
  destruct (matches_constraint (view_offset src) (constraint_offset ty) &&
    matches_constraints (view_extents src) (constraint_extents ty) &&
    matches_constraints (view_strides src) (constraint_strides ty) && descriptor_layout_check src ty); [|discriminate].
  inversion H. reflexivity.
Qed.

Lemma matches_constraint_spec : forall actual expected,
  matches_constraint actual expected=true <-> known_dimension actual expected.
Proof. intros actual [expected|];cbn;[apply Z.eqb_eq|tauto]. Qed.
Lemma matches_constraints_spec : forall actual expected,
  matches_constraints actual expected=true <-> Forall2 known_dimension actual expected.
Proof.
  induction actual as [|x xs IH];intros [|y ys];cbn;try (split;intros H;[discriminate|inversion H]).
  - split;intros;constructor.
  - rewrite Bool.andb_true_iff,matches_constraint_spec,IH. split;[intros [H Hr];constructor;assumption|intros H;inversion H;auto].
Qed.
Theorem memref_cast_type_guarantee : forall iw source ty result,
  eval_memref_cast iw source ty=Returned result -> result=source /\ descriptor_shape iw result /\
  view_element result=constraint_element ty /\ view_space result=constraint_space ty /\
  known_dimension (view_offset result) (constraint_offset ty) /\
  Forall2 known_dimension (view_extents result) (constraint_extents ty) /\
  Forall2 known_dimension (view_strides result) (constraint_strides ty) /\
  (constraint_identity ty=true -> row_major_layout (view_offset result) (view_extents result) (view_strides result)).
Proof.
  intros iw source ty result H;unfold eval_memref_cast in H.
  destruct (descriptor_shape_check iw source && storage_eqb (view_element source) (constraint_element ty) &&
    space_eqb (view_space source) (constraint_space ty) &&
    Nat.eqb (length (view_extents source)) (length (constraint_extents ty)) &&
    Nat.eqb (length (view_strides source)) (length (constraint_strides ty))) eqn:Eshape;[|discriminate].
  destruct (matches_constraint (view_offset source) (constraint_offset ty) &&
    matches_constraints (view_extents source) (constraint_extents ty) &&
    matches_constraints (view_strides source) (constraint_strides ty) && descriptor_layout_check source ty) eqn:Etype;[|discriminate].
  inversion H;subst result;clear H.
  repeat rewrite Bool.andb_true_iff in Eshape;repeat rewrite Bool.andb_true_iff in Etype.
  destruct Eshape as [[[[Hs He] Hspace] Hrank] Hstrides]. destruct Etype as [[[Ho Hext] Hstr] Hl].
  assert (Eelement:view_element source=constraint_element ty).
  { destruct (view_element source),(constraint_element ty);cbn in He;congruence. }
  apply space_eqb_spec in Hspace. split;[reflexivity|]. split;[apply descriptor_shape_check_sound;exact Hs|].
  split;[exact Eelement|]. split;[exact Hspace|]. split;[apply matches_constraint_spec;exact Ho|].
  split;[apply matches_constraints_spec;exact Hext|]. split;[apply matches_constraints_spec;exact Hstr|].
  intros Hid;unfold descriptor_layout_check in Hl;rewrite Hid in Hl;apply row_major_layout_check_spec;exact Hl.
Qed.
Theorem dot_row_major_offset : forall indices extents,
  length indices=length extents -> dot_indices indices (row_major_strides extents)=row_major_offset indices extents.
Proof.
  induction indices as [|i indices IH];intros [|extent extents] H;cbn in H;try discriminate;cbn;[reflexivity|].
  rewrite IH by congruence;reflexivity.
Qed.
Theorem identity_memref_indices_injective : forall view indices other,
  row_major_layout (view_offset view) (view_extents view) (view_strides view) ->
  indices_check (view_extents view) indices=true -> indices_check (view_extents view) other=true ->
  memref_byte_offset view indices=memref_byte_offset view other -> indices=other.
Proof.
  intros view indices other [Ho Hstrides] Hi Hother E.
  apply indices_check_sound in Hi;apply indices_check_sound in Hother.
  assert (Hp:Forall (fun extent=>0<extent) (view_extents view)).
  { clear Hother E Hstrides Ho. induction Hi;constructor;[lia|assumption]. }
  assert (Hindices:Forall2 (fun index extent=>0<=index<extent) indices (view_extents view)).
  { clear Hother E Hstrides Ho Hp. induction Hi;constructor;assumption. }
  assert (Hotherindices:Forall2 (fun index extent=>0<=index<extent) other (view_extents view)).
  { clear Hi E Hstrides Ho Hp Hindices. induction Hother;constructor;assumption. }
  unfold memref_byte_offset in E;rewrite Hstrides in E.
  rewrite !dot_row_major_offset in E by (symmetry;eapply Forall2_length;eassumption).
  assert (Hbytes:0<Z.of_nat (storage_bytes (view_element view))).
  { destruct (view_element view);cbn;lia. }
  eapply row_major_offset_injective;[exact Hp|exact Hindices|exact Hotherindices|nia].
Qed.
