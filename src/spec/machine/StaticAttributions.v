(** * Typed static function attributions and exact reservation layouts
    Allocation size follows the product of static extents. Descriptor bounds
    reject layouts whose byte span exceeds the allocated element array. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding StructuredIR StaticTypes.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref Ordering AddressBinding FiniteMemory KernelArguments StaticScratch TypedStorage.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Inductive attribution_kind := WorkgroupAttribution | PrivateAttribution.
Record static_attribution := {
  attribution_identity : nat;
  attribution_kind_id : attribution_kind;
  attribution_element : storage_width;
  attribution_format : option floating_format;
  attribution_offset : Z;
  attribution_extents : list Z;
  attribution_strides : list Z;
}.
Definition attribution_elements attribution := fold_right Z.mul 1 (attribution_extents attribution).
Definition attribution_bytes attribution := Z.of_nat (storage_bytes (attribution_element attribution))*attribution_elements attribution.
Definition attribution_space attribution := match attribution_kind_id attribution with
  | WorkgroupAttribution => WorkgroupSpace | PrivateAttribution => PrivateSpace end.
Definition attribution_owner_kindb attribution reservation := match attribution_kind_id attribution,scratch_owner_id reservation with
  | WorkgroupAttribution,BlockScratch _ | PrivateAttribution,ThreadScratch _ _ => true | _,_ => false end.
Definition attribution_owner_kind attribution reservation : Prop := match attribution_kind_id attribution,scratch_owner_id reservation with
  | WorkgroupAttribution,BlockScratch _ | PrivateAttribution,ThreadScratch _ _ => True | _,_ => False end.
Definition attribution_descriptor attribution reservation : memref_descriptor :=
  {|view_allocation:=scratch_identity reservation;view_element:=attribution_element attribution;
    view_space:=attribution_space attribution;view_offset:=attribution_offset attribution;
    view_extents:=attribution_extents attribution;view_strides:=attribution_strides attribution|}.
Definition attribution_format_validb attribution := match attribution_format attribution with
  | None=>true | Some format=>storage_eqb (attribution_element attribution) (storage_representation (FloatingStorage format)) end.
Definition attribution_format_valid attribution : Prop := match attribution_format attribution with
  | None=>True | Some format=>attribution_element attribution=storage_representation (FloatingStorage format) end.
Lemma attribution_format_validb_spec : forall attribution,
  attribution_format_validb attribution=true <-> attribution_format_valid attribution.
Proof. intros;unfold attribution_format_validb,attribution_format_valid;destruct (attribution_format attribution);[apply storage_eqb_spec|tauto]. Qed.
Definition attribution_binding attribution reservation := match attribution_format attribution with
  | None=>MemrefBinding (attribution_descriptor attribution reservation)
  | Some format=>FloatingMemrefBinding format (attribution_descriptor attribution reservation) end.
Definition check_attribution iw cfg attribution reservation :=
  attribution_format_validb attribution && attribution_owner_kindb attribution reservation && nonnegative_indexb iw (attribution_elements attribution) &&
  (scratch_byte_size reservation =? attribution_bytes attribution) &&
  check_finite_memory cfg [scratch_entry reservation] &&
  returned_unitb (admit_descriptor iw cfg (listed_memory [scratch_entry reservation]) (attribution_descriptor attribution reservation)).
Definition attribution_valid iw cfg attribution reservation : Prop :=
  attribution_format_valid attribution /\ attribution_owner_kind attribution reservation /\ nonnegative_index iw (attribution_elements attribution) /\
  scratch_byte_size reservation=attribution_bytes attribution /\
  check_finite_memory cfg [scratch_entry reservation]=true /\
  admit_descriptor iw cfg (listed_memory [scratch_entry reservation]) (attribution_descriptor attribution reservation)=Returned tt.
Lemma attribution_owner_kindb_spec : forall attribution reservation,
  attribution_owner_kindb attribution reservation=true <-> attribution_owner_kind attribution reservation.
Proof.
  intros. unfold attribution_owner_kindb,attribution_owner_kind.
  destruct (attribution_kind_id attribution),(scratch_owner_id reservation);cbn;tauto || (split;intros;discriminate || contradiction).
Qed.
Theorem check_attribution_spec : forall iw cfg attribution reservation,
  check_attribution iw cfg attribution reservation=true <-> attribution_valid iw cfg attribution reservation.
Proof.
  intros. unfold check_attribution,attribution_valid. rewrite !Bool.andb_true_iff,
    attribution_format_validb_spec,attribution_owner_kindb_spec,nonnegative_indexb_spec,Z.eqb_eq,returned_unitb_spec. tauto.
Qed.
Theorem attribution_keeps_reservation_identity : forall attribution reservation,
  view_allocation (attribution_descriptor attribution reservation)=scratch_identity reservation.
Proof. reflexivity. Qed.
Theorem attribution_keeps_declared_layout : forall attribution reservation,
  view_element (attribution_descriptor attribution reservation)=attribution_element attribution /\
  view_offset (attribution_descriptor attribution reservation)=attribution_offset attribution /\
  view_extents (attribution_descriptor attribution reservation)=attribution_extents attribution /\
  view_strides (attribution_descriptor attribution reservation)=attribution_strides attribution.
Proof. repeat split;reflexivity. Qed.
Theorem checked_attribution_descriptor : forall iw cfg attribution reservation,
  check_attribution iw cfg attribution reservation=true ->
  descriptor_shape iw (attribution_descriptor attribution reservation) /\
  view_byte_end (attribution_descriptor attribution reservation)<=attribution_bytes attribution.
Proof.
  intros iw cfg attribution reservation H. apply check_attribution_spec in H.
  destruct H as [_ [_ [_ [Esize [_ Hd]]]]].
  destruct (admit_descriptor_sound _ _ _ _ Hd) as [Hs [allocation [Ha [_ [_ [_ Hend]]]]]].
  unfold listed_memory in Ha;cbn in Ha. rewrite Nat.eqb_refl in Ha. inversion Ha;subst allocation.
  cbn in Hend. rewrite Esize in Hend. split;assumption.
Qed.
Theorem checked_attribution_owner_space : forall iw cfg attribution reservation,
  check_attribution iw cfg attribution reservation=true ->
  view_space (attribution_descriptor attribution reservation)=domain_space (scratch_domain (scratch_owner_id reservation)).
Proof.
  intros iw cfg attribution reservation H. apply check_attribution_spec in H. destruct H as [_ [Hkind _]].
  unfold attribution_owner_kind in Hkind. cbn. unfold attribution_space.
  destruct (attribution_kind_id attribution),(scratch_owner_id reservation);try contradiction;reflexivity.
Qed.
Record attribution_instance := { instance_declaration : nat; instance_reservation : scratch_reservation }.
Definition instance_key instance := (instance_declaration instance,scratch_domain (scratch_owner_id (instance_reservation instance))).
Definition instance_key_eqb (a b : nat * memory_domain) :=
 if domain_eqb(snd a)(snd b)then Nat.eqb(fst a)(fst b)else false.
Lemma instance_key_eqb_spec : forall a b, instance_key_eqb a b=true <-> a=b.
Proof.
 intros[a ad][b bd];unfold instance_key_eqb;cbn.
 destruct(domain_eqb ad bd)eqn:Domain.
 - apply domain_eqb_spec in Domain;subst bd;rewrite Nat.eqb_eq;split;[intro Equal;subst;reflexivity|intro Equal;inversion Equal;reflexivity].
 - split;[discriminate|intro Equal;inversion Equal;subst;rewrite(proj2(domain_eqb_spec _ _)eq_refl)in Domain;discriminate].
Qed.

Fixpoint instance_keys_distinctb keys := match keys with [] => true | key::rest =>
  negb (existsb (instance_key_eqb key) rest) && instance_keys_distinctb rest end.
Lemma instance_keys_distinctb_spec : forall keys, instance_keys_distinctb keys=true <-> NoDup keys.
Proof.
  induction keys as [|key rest IH];cbn;[split;intros;constructor|].
  rewrite Bool.andb_true_iff,Bool.negb_true_iff,IH.
  assert (E : existsb (instance_key_eqb key) rest=false <-> ~ In key rest).
  { split.
    - intros H Hin. assert (Ht : existsb (instance_key_eqb key) rest=true).
      { apply existsb_exists. exists key. split;[exact Hin|apply instance_key_eqb_spec;reflexivity]. } congruence.
    - intros H. destruct (existsb _ rest) eqn:Eb;[|reflexivity].
      apply existsb_exists in Eb as [other [Hin Eq]]. apply instance_key_eqb_spec in Eq. subst other. contradiction. }
  rewrite E. split;[intros [Hnot Hdup];constructor;assumption|intros H;inversion H;auto].
Qed.
Fixpoint lookup_attribution declarations id := match declarations with [] => None | declaration::rest =>
  if Nat.eqb id (attribution_identity declaration) then Some declaration else lookup_attribution rest id end.
Fixpoint lookup_instance instances key := match instances with [] => None | instance::rest =>
  if instance_key_eqb key (instance_key instance) then Some instance else lookup_instance rest key end.
Lemma lookup_attribution_in : forall declarations id attribution,
  lookup_attribution declarations id=Some attribution -> In attribution declarations /\ attribution_identity attribution=id.
Proof.
  induction declarations as [|head rest IH];intros id attribution H;cbn in H;[discriminate|].
  destruct (Nat.eqb id (attribution_identity head)) eqn:E.
  - inversion H;subst. apply Nat.eqb_eq in E. split;[left;reflexivity|congruence].
  - destruct (IH _ _ H) as [Hin Hid]. split;[right;exact Hin|exact Hid].
Qed.
Lemma lookup_instance_in : forall instances key instance,
  lookup_instance instances key=Some instance -> In instance instances /\ instance_key instance=key.
Proof.
  induction instances as [|head rest IH];intros key instance H;cbn in H;[discriminate|].
  destruct (instance_key_eqb key (instance_key head)) eqn:E.
  - inversion H;subst. apply instance_key_eqb_spec in E. split;[left;reflexivity|congruence].
  - destruct (IH _ _ H) as [Hin Hid]. split;[right;exact Hin|exact Hid].
Qed.
Definition check_instance iw cfg declarations instance := match lookup_attribution declarations (instance_declaration instance) with
  | Some attribution => check_attribution iw cfg attribution (instance_reservation instance) | None => false end.
Definition instance_valid iw cfg declarations instance : Prop := exists attribution,
  lookup_attribution declarations (instance_declaration instance)=Some attribution /\
  attribution_valid iw cfg attribution (instance_reservation instance).
Lemma check_instance_spec : forall iw cfg declarations instance,
  check_instance iw cfg declarations instance=true <-> instance_valid iw cfg declarations instance.
Proof.
  intros. unfold check_instance,instance_valid. destruct (lookup_attribution _ _) as [attribution|] eqn:E.
  - rewrite check_attribution_spec. split;[intros;exists attribution;auto|intros [other [Eq H]];inversion Eq;subst;exact H].
  - split;[discriminate|intros [attribution [H _]];discriminate].
Qed.
Definition check_instances iw cfg declarations instances :=
  mapping_ids_distinctb (map attribution_identity declarations) && instance_keys_distinctb (map instance_key instances) &&
  forallb (check_instance iw cfg declarations) instances.
Definition instances_valid iw cfg declarations instances : Prop :=
  NoDup (map attribution_identity declarations) /\ NoDup (map instance_key instances) /\
  Forall (instance_valid iw cfg declarations) instances.
Theorem check_instances_spec : forall iw cfg declarations instances,
  check_instances iw cfg declarations instances=true <-> instances_valid iw cfg declarations instances.
Proof.
  intros. unfold check_instances,instances_valid.
  rewrite !Bool.andb_true_iff,mapping_ids_distinctb_spec,instance_keys_distinctb_spec,forallb_forall,Forall_forall.
  setoid_rewrite check_instance_spec. tauto.
Qed.
Definition attribution_domain attribution owner := match attribution_kind_id attribution with
  | WorkgroupAttribution => WorkgroupDomain (context_block owner)
  | PrivateAttribution => PrivateDomain (context_block owner) (context_thread owner) end.
Definition attribution_key attribution owner := (attribution_identity attribution,attribution_domain attribution owner).
Definition instance_availableb instances attribution owner := match lookup_instance instances (attribution_key attribution owner) with
  | Some _ => true | None => false end.
Definition check_instance_coverage declarations instances owners :=
  forallb (fun owner => forallb (fun attribution => instance_availableb instances attribution owner) declarations) owners.
Definition instance_coverage declarations instances owners : Prop := forall owner attribution,
  In owner owners -> In attribution declarations -> exists instance,
    lookup_instance instances (attribution_key attribution owner)=Some instance.
Theorem check_instance_coverage_spec : forall declarations instances owners,
  check_instance_coverage declarations instances owners=true <-> instance_coverage declarations instances owners.
Proof.
  intros. unfold check_instance_coverage,instance_coverage. rewrite forallb_forall. split.
  - intros H owner attribution Ho Ha. specialize (H owner Ho). rewrite forallb_forall in H. specialize (H attribution Ha).
    unfold instance_availableb in H. destruct (lookup_instance _ _) as [instance|];[eauto|discriminate].
  - intros H owner Ho. apply forallb_forall. intros attribution Ha.
    destruct (H _ _ Ho Ha) as [instance E]. unfold instance_availableb. rewrite E. reflexivity.
Qed.
Definition instance_owner_presentb owners instance :=
  existsb (fun owner => domain_visibleb owner (scratch_domain (scratch_owner_id (instance_reservation instance)))) owners.
Definition instance_owner_present owners instance : Prop := exists owner,
  In owner owners /\ domain_visible owner (scratch_domain (scratch_owner_id (instance_reservation instance))).
Lemma instance_owner_presentb_spec : forall owners instance,
  instance_owner_presentb owners instance=true <-> instance_owner_present owners instance.
Proof.
  intros. unfold instance_owner_presentb,instance_owner_present. rewrite existsb_exists.
  split;intros [owner [Hin Hvisible]];exists owner;split;[exact Hin|apply domain_visibleb_spec;exact Hvisible|exact Hin|apply domain_visibleb_spec;exact Hvisible].
Qed.
Definition check_attribution_coverage iw cfg declarations instances owners :=
  check_instances iw cfg declarations instances && check_instance_coverage declarations instances owners &&
  forallb (instance_owner_presentb owners) instances.
Definition attribution_coverage iw cfg declarations instances owners : Prop :=
  instances_valid iw cfg declarations instances /\ instance_coverage declarations instances owners /\
  Forall (instance_owner_present owners) instances.
Theorem check_attribution_coverage_spec : forall iw cfg declarations instances owners,
  check_attribution_coverage iw cfg declarations instances owners=true <-> attribution_coverage iw cfg declarations instances owners.
Proof.
  intros. unfold check_attribution_coverage,attribution_coverage.
  rewrite !Bool.andb_true_iff,check_instances_spec,check_instance_coverage_spec,forallb_forall,Forall_forall.
  setoid_rewrite instance_owner_presentb_spec. tauto.
Qed.
Lemma lookup_attribution_member : forall declarations attribution,
  NoDup (map attribution_identity declarations) -> In attribution declarations ->
  lookup_attribution declarations (attribution_identity attribution)=Some attribution.
Proof.
  induction declarations as [|head rest IH];intros attribution Hids Hin;[contradiction|].
  inversion Hids as [|id ids Hnot Htail];subst. destruct Hin as [E|Hin].
  - subst attribution. cbn. rewrite Nat.eqb_refl. reflexivity.
  - cbn. destruct (Nat.eqb (attribution_identity attribution) (attribution_identity head)) eqn:E.
    + apply Nat.eqb_eq in E. exfalso. apply Hnot. rewrite <- E. apply in_map. exact Hin.
    + apply IH;assumption.
Qed.
Theorem covered_instance_declared_layout : forall iw cfg declarations instances owners owner attribution instance,
  check_attribution_coverage iw cfg declarations instances owners=true -> In attribution declarations ->
  lookup_instance instances (attribution_key attribution owner)=Some instance ->
  attribution_valid iw cfg attribution (instance_reservation instance) /\
  scratch_domain (scratch_owner_id (instance_reservation instance))=attribution_domain attribution owner.
Proof.
  intros iw cfg declarations instances owners owner attribution instance Hcheck Hin Hlookup.
  apply check_attribution_coverage_spec in Hcheck. destruct Hcheck as [[Hids [_ Hvalid]] _].
  destruct (lookup_instance_in _ _ _ Hlookup) as [Hi Ekey].
  unfold instance_key,attribution_key in Ekey. pose proof (f_equal fst Ekey) as Eid. pose proof (f_equal snd Ekey) as Edomain. cbn in Eid,Edomain.
  rewrite Forall_forall in Hvalid. specialize (Hvalid instance Hi).
  destruct Hvalid as [decl [Hdecl Hlayout]]. rewrite Eid in Hdecl.
  rewrite (lookup_attribution_member _ _ Hids Hin) in Hdecl. inversion Hdecl;subst decl. split;[exact Hlayout|exact Edomain].
Qed.

Fixpoint bind_attributions (env : runtime_environment) declarations instances owner : execution_outcome runtime_environment :=
  match declarations with [] => Returned env | attribution::rest =>
    match lookup_instance instances (attribution_key attribution owner) with
    | None => Unsupported "missing static attribution reservation"
    | Some instance => bind_execution (bind_fresh env (attribution_identity attribution)
        (attribution_binding attribution (instance_reservation instance)))
        (fun next => bind_attributions next rest instances owner) end end.
Theorem bind_attributions_frame : forall declarations env instances owner next id,
  bind_attributions env declarations instances owner=Returned next ->
  ~ In id (map attribution_identity declarations) -> next id=env id.
Proof.
  induction declarations as [|attribution rest IH];intros env instances owner next id H Hnot;cbn in H.
  - inversion H;reflexivity.
  - destruct (lookup_instance _ _) as [instance|];[|discriminate].
    destruct (bind_fresh _ _ _) as [middle|r| |r|r] eqn:E;cbn in H;try discriminate.
    rewrite (IH _ _ _ _ _ H) by (intros Hin;apply Hnot;right;exact Hin).
    eapply bind_fresh_frame;[exact E|]. intros Eq. apply Hnot. left. symmetry. exact Eq.
Qed.
Theorem bind_fresh_keeps_existing : forall env id binding next other value,
  bind_fresh env id binding=Returned next -> env other=Some value -> next other=Some value.
Proof.
  intros env id binding next other value H Hexisting. unfold bind_fresh in H.
  destruct (env id) eqn:E;[discriminate|]. inversion H;subst next. cbn.
  destruct (Nat.eqb other id) eqn:Eq;[|exact Hexisting]. apply Nat.eqb_eq in Eq. subst other. congruence.
Qed.
Theorem bind_attributions_keeps_existing : forall declarations env instances owner next id value,
  bind_attributions env declarations instances owner=Returned next -> env id=Some value -> next id=Some value.
Proof.
  induction declarations as [|attribution rest IH];intros env instances owner next id value H Hexisting;cbn in H.
  - inversion H;subst;exact Hexisting.
  - destruct (lookup_instance _ _) as [instance|];[|discriminate].
    destruct (bind_fresh _ _ _) as [middle|r| |r|r] eqn:E;cbn in H;try discriminate.
    eapply IH;[exact H|eapply bind_fresh_keeps_existing;eassumption].
Qed.
Theorem bind_attributions_exact : forall declarations env instances owner next,
  NoDup (map attribution_identity declarations) -> bind_attributions env declarations instances owner=Returned next ->
  forall attribution, In attribution declarations -> exists instance,
    lookup_instance instances (attribution_key attribution owner)=Some instance /\
    next (attribution_identity attribution)=Some (attribution_binding attribution (instance_reservation instance)).
Proof.
  induction declarations as [|head rest IH];intros env instances owner next Hids H attribution Hin;[contradiction|].
  inversion Hids as [|id ids Hnot Htail];subst. cbn in H.
  destruct (lookup_instance instances (attribution_key head owner)) as [instance|] eqn:Elookup;[|discriminate].
  destruct (bind_fresh _ _ _) as [middle|r| |r|r] eqn:Ebind;cbn in H;try discriminate.
  destruct Hin as [Eq|Hin].
  - subst attribution. exists instance. split;[exact Elookup|].
    rewrite (bind_attributions_frame _ _ _ _ _ _ H Hnot). eapply bind_fresh_lookup;exact Ebind.
  - eapply IH;[exact Htail|exact H|exact Hin].
Qed.

Theorem integer_attribution_binding : forall attribution reservation,
  attribution_format attribution=None -> attribution_binding attribution reservation=MemrefBinding (attribution_descriptor attribution reservation).
Proof. intros;unfold attribution_binding;rewrite H;reflexivity. Qed.
Theorem floating_attribution_binding : forall attribution reservation format,
  attribution_format attribution=Some format ->
  attribution_binding attribution reservation=FloatingMemrefBinding format (attribution_descriptor attribution reservation).
Proof. intros;unfold attribution_binding;rewrite H;reflexivity. Qed.
Theorem checked_floating_attribution_storage : forall iw cfg attribution reservation format,
  check_attribution iw cfg attribution reservation=true -> attribution_format attribution=Some format ->
  view_element (attribution_descriptor attribution reservation)=storage_representation (FloatingStorage format).
Proof.
  intros iw cfg attribution reservation format H Ef;apply check_attribution_spec in H as [H _].
  unfold attribution_format_valid in H;rewrite Ef in H;exact H.
Qed.
