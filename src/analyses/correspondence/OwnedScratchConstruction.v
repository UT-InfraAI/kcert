(** * Deterministic compiler-owned workgroup reservations.
    Static templates are checked independently of caller allocation identities.
    Rebased instances preserve every declaration/layout/header and start with
    uninitialized bytes. Caller table extension is proved for every finite global
    caller; a source pass does not add per-caller scratch requirements. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Ordering AddressBinding FiniteMemory Memref
  StaticScratch StaticAttributions LaunchContext CompactParticipants Interleaving Invocation AttributedInvocation SerialInvocation.
Import ListNotations.
Open Scope Z_scope.

Definition owned_entry_metadata cfg entry : Prop :=
  let a:=entry_allocation entry in
  allocation_valid cfg a /\ allocation_live a=true /\
  0<=entry_virtual_base entry<address_capacity cfg (allocation_domain a) /\
  entry_virtual_base entry+allocation_size a<=address_capacity cfg (allocation_domain a) /\
  mapping_alignment cfg a (entry_binding entry).
Definition owned_entry_separate first second : Prop :=
  let a:=entry_allocation first in let b:=entry_allocation second in
  allocation_domain a<>allocation_domain b \/
  ((allocation_base a+allocation_size a<=allocation_base b \/ allocation_base b+allocation_size b<=allocation_base a) /\
   (entry_virtual_base first+allocation_size a<=entry_virtual_base second \/
    entry_virtual_base second+allocation_size b<=entry_virtual_base first)).
Lemma owned_live_binding : forall entries entry,
  In entry entries ->allocation_live(entry_allocation entry)=true ->In(entry_binding entry)(listed_bindings entries).
Proof. intros;unfold listed_bindings;apply in_map;apply filter_In;auto. Qed.
Lemma owned_nodup_filtered_map : forall (A B:Type) (f:A->B) predicate values,
  NoDup(map f values) ->NoDup(map f(filter predicate values)).
Proof.
  intros A B f predicate values H;induction values as [|head rest IH];cbn in *;[constructor|].
  inversion H as [|id ids Hnot Htail];subst;destruct(predicate head);cbn.
  - constructor;[|apply IH;exact Htail].
    intros Hin;apply in_map_iff in Hin as [item [E Hi]];apply filter_In in Hi.
    apply Hnot;rewrite <-E;apply in_map;tauto.
  - apply IH;exact Htail.
Qed.
Lemma owned_mapping_pairwise_complete : forall memory bindings,
  NoDup(mapping_ids bindings) ->
  (forall first second,In first bindings ->In second bindings ->
    mapping_allocation first<>mapping_allocation second ->mapping_pair_disjoint memory first second) ->
  mappings_pairwise memory bindings.
Proof.
  intros memory bindings;induction bindings as [|head rest IH];intros H;cbn;[intros;exact I|].
  cbn [mapping_ids] in H;inversion H as [|id ids Hnot Htail];subst;intro Separate;split.
  - apply Forall_forall;intros other Hin;apply Separate;[now left|now right|].
    intros E;apply Hnot;unfold mapping_ids;rewrite E;apply in_map;exact Hin.
  - apply IH;[exact Htail|];intros first second Hfirst Hsecond;apply Separate;now right.
Qed.
Theorem owned_finite_memory_complete : forall cfg entries,
  NoDup(map entry_identity entries) ->
  (forall entry,In entry entries ->allocation_live(entry_allocation entry)=true ->owned_entry_metadata cfg entry) ->
  (forall first second,In first entries ->In second entries ->entry_identity first<>entry_identity second ->
    allocation_live(entry_allocation first)=true ->allocation_live(entry_allocation second)=true ->owned_entry_separate first second) ->
  check_finite_memory cfg entries=true.
Proof.
  intros cfg entries Hids Metadata Separate;unfold check_finite_memory;apply Bool.andb_true_iff;split.
  - apply entry_ids_distinctb_spec;exact Hids.
  - apply check_canonical_bindings_spec;split.
    + unfold mapping_ids,listed_bindings;rewrite map_map;apply owned_nodup_filtered_map;exact Hids.
    + split.
      * apply Forall_forall;intros binding Hin;unfold listed_bindings in Hin;apply in_map_iff in Hin as [entry [<- Hin]].
        apply filter_In in Hin as [Hin Hlive];destruct(Metadata _ Hin Hlive) as [Hv [Hl [Hr [He Ha]]]].
        exists(entry_allocation entry);split;[unfold listed_memory;apply lookup_allocation_member;assumption|].
        exact(conj Hv(conj Hl(conj Hr(conj He Ha)))).
      * apply owned_mapping_pairwise_complete.
        -- unfold mapping_ids,listed_bindings;rewrite map_map;apply owned_nodup_filtered_map;exact Hids.
        -- intros first second Hfirst Hsecond Hneq;
           unfold listed_bindings in Hfirst,Hsecond;apply in_map_iff in Hfirst as [a [<- Ha]];
           apply in_map_iff in Hsecond as [b [<- Hb]];apply filter_In in Ha as [Ha Hla];apply filter_In in Hb as [Hb Hlb].
           exists(entry_allocation a),(entry_allocation b);split;[unfold listed_memory;apply lookup_allocation_member;assumption|].
           split;[unfold listed_memory;apply lookup_allocation_member;assumption|].
           apply Separate;assumption.
Qed.
(** Direct entry metadata avoids repeated lookup in the same finite table. *)
Definition owned_entry_metadatab cfg entry :=
 let a:=entry_allocation entry in
 allocation_validb cfg a &&allocation_live a &&
 (0<=?entry_virtual_base entry)&&(entry_virtual_base entry<?address_capacity cfg(allocation_domain a))&&
 (entry_virtual_base entry+allocation_size a<=?address_capacity cfg(allocation_domain a))&&
 mapping_alignmentb cfg a(entry_binding entry).
Lemma owned_entry_metadatab_spec:forall cfg entry,
 owned_entry_metadatab cfg entry=true<->owned_entry_metadata cfg entry.
Proof.
 intros;unfold owned_entry_metadatab,owned_entry_metadata;cbn zeta.
 rewrite !Bool.andb_true_iff,allocation_validb_spec,!Z.leb_le,Z.ltb_lt,mapping_alignmentb_spec;tauto.
Qed.
Definition owned_entry_separateb first second :=
 let a:=entry_allocation first in let b:=entry_allocation second in
 if domain_eqb(allocation_domain a)(allocation_domain b)then
 ((allocation_base a+allocation_size a<=?allocation_base b)||(allocation_base b+allocation_size b<=?allocation_base a))&&
 ((entry_virtual_base first+allocation_size a<=?entry_virtual_base second)||
  (entry_virtual_base second+allocation_size b<=?entry_virtual_base first))else true.
Lemma owned_entry_separateb_spec:forall first second,
 owned_entry_separateb first second=true<->owned_entry_separate first second.
Proof.
 intros;unfold owned_entry_separateb,owned_entry_separate;cbn zeta.
 destruct(domain_eqb _ _)eqn:Domain.
 - apply domain_eqb_spec in Domain;rewrite !Bool.andb_true_iff,!Bool.orb_true_iff,!Z.leb_le;tauto.
 - assert(Different:allocation_domain(entry_allocation first)<>allocation_domain(entry_allocation second)).
   { intro Equal;apply domain_eqb_spec in Equal;congruence. }
   tauto.
Qed.
Fixpoint owned_entries_pairwiseb entries:=match entries with
 |[]=>true|entry::rest=>forallb(owned_entry_separateb entry)rest&&owned_entries_pairwiseb rest end.
Lemma owned_entries_pairwiseb_sound:forall entries,
 owned_entries_pairwiseb entries=true->forall first second,
 In first entries->In second entries->entry_identity first<>entry_identity second->
 owned_entry_separate first second.
Proof.
 induction entries as[|head rest IH];intros Checked first second First Second Different;[contradiction|].
 cbn[owned_entries_pairwiseb]in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
 destruct First as[<-|First],Second as[<-|Second];[contradiction| | |].
 - apply owned_entry_separateb_spec;apply forallb_forall with(x:=second)in Head;assumption.
 - apply forallb_forall with(x:=first)in Head;[|exact First].
   apply owned_entry_separateb_spec in Head;unfold owned_entry_separate in *;intuition congruence.
 - eapply IH;eassumption.
Qed.
Definition owned_entries_directb cfg entries:=forallb(owned_entry_metadatab cfg)entries&&owned_entries_pairwiseb entries.
Theorem owned_entries_directb_sound:forall cfg entries,
 NoDup(map entry_identity entries)->owned_entries_directb cfg entries=true->check_finite_memory cfg entries=true.
Proof.
 intros cfg entries Unique Checked;unfold owned_entries_directb in Checked.
 apply Bool.andb_true_iff in Checked as[Metadata Separate].
 apply owned_finite_memory_complete;[exact Unique| |].
 - intros entry Member Live;apply owned_entry_metadatab_spec;apply forallb_forall with(x:=entry)in Metadata;assumption.
 - intros;eapply owned_entries_pairwiseb_sound;eassumption.
Qed.
Theorem owned_finite_memory_metadata : forall cfg entries,
  check_finite_memory cfg entries=true ->
  (forall entry,In entry entries ->allocation_live(entry_allocation entry)=true ->owned_entry_metadata cfg entry) /\
  (forall first second,In first entries ->In second entries ->entry_identity first<>entry_identity second ->
    allocation_live(entry_allocation first)=true ->allocation_live(entry_allocation second)=true ->owned_entry_separate first second).
Proof.
  intros cfg entries H;destruct(check_finite_memory_sound _ _ H) as [Hids [[_ [Hvalid Hpairs]] _]].
  split.
  - intros entry Hin Hlive;rewrite Forall_forall in Hvalid;
    specialize(Hvalid _ (owned_live_binding _ _ Hin Hlive));
    destruct Hvalid as [a [Ha Hrest]];unfold listed_memory,entry_binding in Ha;cbn in Ha.
    rewrite (lookup_allocation_member _ _ Hids Hin) in Ha;inversion Ha;subst a;exact Hrest.
  - intros first second Hfirst Hsecond Hneq Hlivefirst Hlivesecond.
    destruct(mappings_pairwise_separate _ _ Hpairs _ _
      (owned_live_binding _ _ Hfirst Hlivefirst) (owned_live_binding _ _ Hsecond Hlivesecond) Hneq)
      as [a [b [Ha [Hb Hrest]]]].
    unfold listed_memory,entry_binding in Ha,Hb;cbn in Ha,Hb;
    rewrite (lookup_allocation_member _ _ Hids Hfirst) in Ha;
    rewrite (lookup_allocation_member _ _ Hids Hsecond) in Hb;inversion Ha;inversion Hb;subst;exact Hrest.
Qed.

Definition owned_rebase_entry offset entry :=
  {|entry_identity:=(offset+entry_identity entry)%nat;entry_allocation:=entry_allocation entry;
    entry_virtual_base:=entry_virtual_base entry|}.
Lemma owned_rebase_metadata : forall cfg offset entry,
  owned_entry_metadata cfg(owned_rebase_entry offset entry)=owned_entry_metadata cfg entry.
Proof. reflexivity. Qed.
Lemma owned_rebase_separate : forall offset first second,
  owned_entry_separate(owned_rebase_entry offset first)(owned_rebase_entry offset second)=owned_entry_separate first second.
Proof. reflexivity. Qed.
Theorem owned_rebase_finite_memory : forall cfg entries offset,
  check_finite_memory cfg entries=true ->check_finite_memory cfg(map(owned_rebase_entry offset)entries)=true.
Proof.
  intros cfg entries offset H;pose proof(check_finite_memory_sound _ _ H) as [Hids _].
  destruct(owned_finite_memory_metadata _ _ H) as [Metadata Separate];apply owned_finite_memory_complete.
  - rewrite map_map;change(NoDup(map(fun entry=>(offset+entry_identity entry)%nat)entries)).
    rewrite <-(map_map entry_identity(fun id=>(offset+id)%nat)entries).
    apply nodup_map_on;[exact Hids|];intros;lia.
  - intros entry Hin Hlive;apply in_map_iff in Hin as [original [<- Hin]];rewrite owned_rebase_metadata;apply Metadata;[exact Hin|exact Hlive].
  - intros first second Hfirst Hsecond Hneq Hlivefirst Hlivesecond;
    apply in_map_iff in Hfirst as [a [<- Ha]];apply in_map_iff in Hsecond as [b [<- Hb]];
    rewrite owned_rebase_separate;apply Separate;try assumption;cbn in Hneq;lia.
Qed.
Fixpoint owned_maximum_identity entries : nat :=match entries with
  | []=>0%nat | entry::rest=>Nat.max(entry_identity entry)(owned_maximum_identity rest) end.
Definition owned_fresh_base caller := S(owned_maximum_identity caller).
Lemma owned_identity_below_fresh : forall caller entry,In entry caller ->(entry_identity entry<owned_fresh_base caller)%nat.
Proof.
  intros caller;induction caller as [|head rest IH];intros entry Hin;[contradiction|].
  change(entry_identity entry<S(Nat.max(entry_identity head)(owned_maximum_identity rest)))%nat.
  destruct Hin as [E|Hin].
  - subst entry;pose proof(Nat.le_max_l(entry_identity head)(owned_maximum_identity rest));lia.
  - specialize(IH _ Hin);unfold owned_fresh_base in IH;pose proof(Nat.le_max_r(entry_identity head)(owned_maximum_identity rest));lia.
Qed.
Lemma owned_rebase_fresh : forall caller entries entry,
  In entry(map(owned_rebase_entry(owned_fresh_base caller))entries) ->~In(entry_identity entry)(map entry_identity caller).
Proof.
  intros caller entries entry Hin Hcaller;apply in_map_iff in Hin as [original [<- Hin]].
  apply in_map_iff in Hcaller as [old [E Hold]];pose proof(owned_identity_below_fresh _ _ Hold);change(entry_identity old=(owned_fresh_base caller+entry_identity original)%nat)in E;lia.
Qed.
Lemma owned_lookup_append_left : forall left right id allocation,
  lookup_allocation left id=Some allocation ->lookup_allocation(left++right)id=Some allocation.
Proof.
  induction left as [|head rest IH];intros right id allocation H;cbn in *;[discriminate|].
  destruct(Nat.eqb id(entry_identity head));[exact H|apply IH;exact H].
Qed.
Lemma owned_nodup_append : forall (A:Type)(left right:list A),
  NoDup left ->NoDup right ->(forall item,In item left ->~In item right) ->NoDup(left++right).
Proof.
  intros A left right Hl;induction Hl;intros Hr Separate;cbn;[exact Hr|].
  constructor;[intro Hin;apply in_app_iff in Hin;destruct Hin;[contradiction|eapply Separate;[now left|eassumption]]|].
  apply IHHl;[exact Hr|];intros item Hin;apply Separate;now right.
Qed.
Theorem owned_global_table_extension : forall cfg caller scratch,
  check_finite_memory cfg caller=true ->caller_globalsb caller=true ->check_finite_memory cfg scratch=true ->
  (forall entry,In entry scratch ->allocation_domain(entry_allocation entry)<>GlobalDomain) ->
  check_finite_memory cfg(caller++map(owned_rebase_entry(owned_fresh_base caller))scratch)=true.
Proof.
  intros cfg caller scratch Hcaller Hglobal Hscratch Hdomains.
  pose proof(owned_rebase_finite_memory _ _ (owned_fresh_base caller) Hscratch) as Hrebased.
  destruct(check_finite_memory_sound _ _ Hcaller) as [Hids _];destruct(check_finite_memory_sound _ _ Hrebased) as [Hsids _].
  destruct(owned_finite_memory_metadata _ _ Hcaller) as [CallerMetadata CallerSeparate].
  destruct(owned_finite_memory_metadata _ _ Hrebased) as [ScratchMetadata ScratchSeparate].
  assert(Globals:forall entry,In entry caller ->allocation_domain(entry_allocation entry)=GlobalDomain).
  { unfold caller_globalsb in Hglobal;rewrite forallb_forall in Hglobal;intros entry Hin;specialize(Hglobal entry Hin).
    destruct(allocation_domain(entry_allocation entry));cbn in Hglobal;try discriminate;reflexivity. }
  apply owned_finite_memory_complete.
  - rewrite map_app;apply owned_nodup_append;try assumption.
    intros id Hin Hscratchid;apply in_map_iff in Hscratchid as [entry [E Hinentry]];
    apply(owned_rebase_fresh _ _ _ Hinentry);rewrite E;exact Hin.
  - intros entry Hin Hlive;apply in_app_iff in Hin;destruct Hin;[apply CallerMetadata|apply ScratchMetadata];assumption.
  - intros first second Hfirst Hsecond Hneq Hlivefirst Hlivesecond;
    apply in_app_iff in Hfirst,Hsecond;destruct Hfirst as [Hfirst|Hfirst],Hsecond as [Hsecond|Hsecond].
    + apply CallerSeparate;assumption.
    + left;apply in_map_iff in Hsecond as [original [<- Hin]];rewrite(Globals _ Hfirst);cbn;
      intro E;apply(Hdomains _ Hin);symmetry;exact E.
    + left;apply in_map_iff in Hfirst as [original [<- Hin]];rewrite(Globals _ Hsecond);cbn;apply Hdomains;exact Hin.
    + apply ScratchSeparate;assumption.
Qed.

Definition owned_rebase_reservation offset reservation :=
  {|scratch_identity:=(offset+scratch_identity reservation)%nat;scratch_owner_id:=scratch_owner_id reservation;
    scratch_abstract_base:=scratch_abstract_base reservation;scratch_virtual_base:=scratch_virtual_base reservation;
    scratch_byte_size:=scratch_byte_size reservation|}.
Definition owned_rebase_instance offset instance :=
  {|instance_declaration:=instance_declaration instance;
    instance_reservation:=owned_rebase_reservation offset(instance_reservation instance)|}.
Lemma owned_rebase_entries : forall offset instances,
  invocation_entries [] (map(owned_rebase_instance offset)instances)=
    map(owned_rebase_entry offset)(invocation_entries [] instances).
Proof. intros;unfold invocation_entries,invocation_reservations,extended_entries;cbn;rewrite !map_map;reflexivity. Qed.
Lemma owned_rebase_instance_key : forall offset instance,instance_key(owned_rebase_instance offset instance)=instance_key instance.
Proof. reflexivity. Qed.
Lemma owned_rebase_attribution_check : forall iw cfg attribution reservation offset,
  check_attribution iw cfg attribution(owned_rebase_reservation offset reservation)=check_attribution iw cfg attribution reservation.
Proof.
  intros;unfold check_attribution;cbn [owned_rebase_reservation attribution_owner_kindb].
  unfold check_finite_memory,scratch_entry,listed_bindings,listed_memory,entry_ids_distinctb,lookup_allocation,
    check_canonical_bindings,mapping_ids_distinctb,mapping_ids,mappings_pairwiseb,scratch_allocation,
    entry_binding,mapping_validb,admit_descriptor,attribution_descriptor.
  cbn;rewrite !Nat.eqb_refl;reflexivity.
Qed.
Lemma owned_rebase_instance_check : forall iw cfg declarations instance offset,
  check_instance iw cfg declarations(owned_rebase_instance offset instance)=check_instance iw cfg declarations instance.
Proof.
  intros;unfold check_instance;cbn;destruct(lookup_attribution _ _);[apply owned_rebase_attribution_check|reflexivity].
Qed.
Lemma owned_rebase_instance_lookup : forall offset instances key,
  lookup_instance(map(owned_rebase_instance offset)instances)key=
    option_map(owned_rebase_instance offset)(lookup_instance instances key).
Proof.
  intros offset instances;induction instances as [|head rest IH];intros key;cbn;[reflexivity|].
  rewrite owned_rebase_instance_key;destruct(instance_key_eqb _ _);[reflexivity|apply IH].
Qed.
Lemma owned_rebase_instance_available : forall offset instances attribution owner,
  instance_availableb(map(owned_rebase_instance offset)instances)attribution owner=instance_availableb instances attribution owner.
Proof.
  intros;unfold instance_availableb;rewrite owned_rebase_instance_lookup;destruct(lookup_instance _ _);reflexivity.
Qed.
Theorem owned_rebase_coverage_check : forall iw cfg declarations instances owners offset,
  check_attribution_coverage iw cfg declarations(map(owned_rebase_instance offset)instances)owners=
    check_attribution_coverage iw cfg declarations instances owners.
Proof.
  intros;unfold check_attribution_coverage,check_instances;rewrite map_map;
    assert(K:map(fun instance=>instance_key(owned_rebase_instance offset instance))instances=map instance_key instances)
    by reflexivity;rewrite K.
  assert(C:forallb(check_instance iw cfg declarations)(map(owned_rebase_instance offset)instances)=
    forallb(check_instance iw cfg declarations)instances).
  { induction instances as [|head rest IH];cbn;[reflexivity|];rewrite owned_rebase_instance_check,IH;reflexivity. }
  rewrite C;unfold check_instance_coverage.
  assert(V:forallb(fun owner=>forallb(fun attribution=>instance_availableb(map(owned_rebase_instance offset)instances)attribution owner)declarations)owners=
    forallb(fun owner=>forallb(fun attribution=>instance_availableb instances attribution owner)declarations)owners).
  { induction owners as [|head rest IH];cbn;[reflexivity|];rewrite IH;f_equal.
    clear C IH;induction declarations as [|decl tail IHdecl];cbn;[reflexivity|];rewrite owned_rebase_instance_available,IHdecl;reflexivity. }
  rewrite V;clear K C V;f_equal;induction instances as [|head rest IH];cbn;[reflexivity|].
  rewrite IH;unfold instance_owner_presentb;cbn [owned_rebase_instance owned_rebase_reservation];reflexivity.
Qed.

Definition owned_workgroup_owners shape :=map physical_access_context(materialize_participants shape CompleteLaunchParticipants).
(** Block identities [0..volume) built in [N] directly: [map N.of_nat (seq 0 n)] converts every unary [nat] and is
    quadratic in the grid volume in extracted code (#1639). *)
Fixpoint owned_nseq (start:N) (count:nat) : list N :=match count with
  | O=>[] | S rest=>start::owned_nseq (N.succ start) rest end.
Lemma owned_nseq_of_nat : forall count start, owned_nseq (N.of_nat start) count = map N.of_nat (seq start count).
Proof.
  induction count as [|count IH];intros start;cbn;[reflexivity|];f_equal.
  rewrite <-Nat2N.inj_succ;apply IH.
Qed.
Definition owned_workgroup_blocks shape :=owned_nseq 0(Z.to_nat(dimensions_volume(launch_grid shape))).
Lemma owned_workgroup_blocks_seq : forall shape,
  owned_workgroup_blocks shape=map N.of_nat(seq 0(Z.to_nat(dimensions_volume(launch_grid shape)))).
Proof. intros;unfold owned_workgroup_blocks;exact(owned_nseq_of_nat _ 0). Qed.
Definition owned_alignment_product cfg :=fold_right Z.mul 1(map(config_alignment cfg)[Store8;Store16;Store32;Store64]).
Definition owned_maximum_bytes declarations :=fold_right Z.max 0(map attribution_bytes declarations).
Definition owned_slot_stride cfg declarations :=
  let alignment:=owned_alignment_product cfg in
  ((Z.max 1(owned_maximum_bytes declarations)+alignment-1)/alignment)*alignment.
Definition owned_template_pairs shape(declarations:list static_attribution) :=
  flat_map(fun block=>combine(repeat block(List.length declarations))(combine(seq 0(List.length declarations))declarations))
    (owned_workgroup_blocks shape).
Fixpoint owned_number_instances stride (identity:nat)(pairs:list(N*(nat*static_attribution))) :=match pairs with
  | []=>[]
  | (block,(position,declaration))::rest=>
    {|instance_declaration:=attribution_identity declaration;
      instance_reservation:={|scratch_identity:=identity;scratch_owner_id:=BlockScratch block;
        scratch_abstract_base:=Z.of_nat position*stride;scratch_virtual_base:=Z.of_nat position*stride;
        scratch_byte_size:=attribution_bytes declaration|}|}::owned_number_instances stride(S identity)rest
  end.
Definition owned_workgroup_prototypes cfg shape declarations :=
  owned_number_instances(owned_slot_stride cfg declarations)0(owned_template_pairs shape declarations).
Definition owned_workgroup_instances cfg shape declarations caller :=
  map(owned_rebase_instance(owned_fresh_base caller))(owned_workgroup_prototypes cfg shape declarations).
Lemma owned_number_instances_ids : forall stride identity pairs,
  map(fun instance=>scratch_identity(instance_reservation instance))(owned_number_instances stride identity pairs)=
    seq identity(List.length pairs).
Proof. intros stride identity pairs;revert identity;induction pairs as [|[block [position decl]] rest IH];intros identity;cbn;[reflexivity|];rewrite IH;reflexivity. Qed.
Lemma owned_number_instances_workgroup : forall stride identity pairs instance,
  In instance(owned_number_instances stride identity pairs) ->exists block,scratch_owner_id(instance_reservation instance)=BlockScratch block.
Proof.
  intros stride identity pairs;revert identity;induction pairs as [|[block [position decl]] rest IH];intros identity instance Hin;cbn in Hin;[contradiction|].
  destruct Hin as [<-|Hin];[exists block;reflexivity|eapply IH;exact Hin].
Qed.
Theorem owned_workgroup_instances_fresh : forall cfg shape declarations caller instance,
  In instance(owned_workgroup_instances cfg shape declarations caller) ->
  ~In(scratch_identity(instance_reservation instance))(map entry_identity caller).
Proof.
  intros cfg shape declarations caller instance Hin Hcaller;unfold owned_workgroup_instances in Hin;
  apply in_map_iff in Hin as [original [<- Hin]];apply in_map_iff in Hcaller as [entry [E Hentry]].
  pose proof(owned_identity_below_fresh _ _ Hentry);change(entry_identity entry=(owned_fresh_base caller+scratch_identity(instance_reservation original))%nat)in E;lia.
Qed.
Theorem owned_workgroup_instances_unique : forall cfg shape declarations caller,
  NoDup(map(fun instance=>scratch_identity(instance_reservation instance))(owned_workgroup_instances cfg shape declarations caller)).
Proof.
  intros;unfold owned_workgroup_instances;rewrite map_map;
  change(NoDup(map(fun instance=>(owned_fresh_base caller+scratch_identity(instance_reservation instance))%nat)
    (owned_workgroup_prototypes cfg shape declarations))).
  rewrite <-(map_map(fun instance=>scratch_identity(instance_reservation instance))
    (fun id=>(owned_fresh_base caller+id)%nat)(owned_workgroup_prototypes cfg shape declarations)).
  apply nodup_map_on;[unfold owned_workgroup_prototypes;rewrite owned_number_instances_ids;apply seq_NoDup|].
  intros;lia.
Qed.
Theorem owned_workgroup_instances_domain : forall cfg shape declarations caller instance,
  In instance(owned_workgroup_instances cfg shape declarations caller) ->
  exists block,scratch_domain(scratch_owner_id(instance_reservation instance))=WorkgroupDomain block.
Proof.
  intros cfg shape declarations caller instance Hin;unfold owned_workgroup_instances in Hin;
  apply in_map_iff in Hin as [original [<- Hin]].
  destruct(owned_number_instances_workgroup _ _ _ _ Hin) as [block E];exists block;cbn;rewrite E;reflexivity.
Qed.
Definition owned_instances_alignedb cfg instances :=forallb(fun instance=>
  forallb(fun width=>(0<?config_alignment cfg width) &&
    (scratch_abstract_base(instance_reservation instance) mod config_alignment cfg width=?0))
    [Store8;Store16;Store32;Store64])instances.
Definition owned_workgroup_declarationsb declarations :=forallb(fun decl=>match attribution_kind_id decl with
  | WorkgroupAttribution=>true | PrivateAttribution=>false end)declarations.
(** Workgroup coverage depends on the block identity. One representative per
    block suffices to check the same complete physical owner set. *)
Definition owned_workgroup_representatives shape :=map(fun block=>
 {|context_block:=block;context_thread:=0%N|})(owned_workgroup_blocks shape).
Lemma owned_workgroup_block_range:forall shape block,
 In block(owned_workgroup_blocks shape)<->0<=Z.of_N block<dimensions_volume(launch_grid shape).
Proof.
 intros shape block;rewrite owned_workgroup_blocks_seq,in_map_iff;split.
 - intros[index[<- Member]];apply in_seq in Member;rewrite <-N_nat_Z,Nat2N.id;lia.
 - intros Range;exists(N.to_nat block);split;[apply N2Nat.id|].
   apply in_seq;pose proof(N_nat_Z block);lia.
Qed.
Lemma owned_full_owner_block_range:forall limits shape owner,
 check_launch limits shape=Returned tt->In owner(owned_workgroup_owners shape)->
 In(context_block owner)(owned_workgroup_blocks shape).
Proof.
 intros limits shape owner Launch Member;unfold owned_workgroup_owners in Member.
 apply in_map_iff in Member as[physical[<- Member]].
 apply(materialized_complete_participants limits shape physical Launch)in Member as[Valid Shape].
 destruct Valid as[Limits[[Grid[Block Rest]][Coordinates Threads]]].
 pose proof(linearize_coordinates_bounds _ _ Grid Coordinates)as Range.
 apply owned_workgroup_block_range;unfold physical_access_context;cbn.
 rewrite Z2N.id by lia;rewrite Shape;rewrite Shape in Range;exact Range.
Qed.
Lemma owned_block_has_full_owner:forall limits shape block,
 check_launch limits shape=Returned tt->In block(owned_workgroup_blocks shape)->
 exists owner,In owner(owned_workgroup_owners shape)/\context_block owner=block.
Proof.
 intros limits shape block Launch Member;apply owned_workgroup_block_range in Member.
 destruct(check_launch_sound _ _ Launch)as[Limits Valid];pose proof Valid as SavedValid;destruct Valid as[Grid[Block Rest]].
 pose proof(positive_dimensions_volume _ Block)as Positive.
 pose(physical:=launch_participant_context shape(Z.of_N block*dimensions_volume(launch_block shape))).
 exists(physical_access_context physical);split.
 - unfold owned_workgroup_owners;apply in_map.
   apply(materialized_complete_participants limits shape physical Launch);split;[|reflexivity].
   apply launch_participant_context_valid;[exact Limits|exact SavedValid|].
   unfold launch_participant_count;nia.
 - unfold physical,physical_access_context,launch_participant_context;cbn.
   rewrite delinearize_coordinates_roundtrip by exact Grid.
   rewrite Z.div_mul by lia;apply N2Z.id.
Qed.
Lemma owned_full_owner_has_representative:forall limits shape owner,
 check_launch limits shape=Returned tt->In owner(owned_workgroup_owners shape)->
 exists representative,In representative(owned_workgroup_representatives shape)/\context_block representative=context_block owner.
Proof.
 intros;exists{|context_block:=context_block owner;context_thread:=0%N|};split;[|reflexivity].
 unfold owned_workgroup_representatives;apply in_map_iff;exists(context_block owner);split;[reflexivity|].
 eapply owned_full_owner_block_range;eassumption.
Qed.
Lemma owned_representative_has_full_owner:forall limits shape representative,
 check_launch limits shape=Returned tt->In representative(owned_workgroup_representatives shape)->
 exists owner,In owner(owned_workgroup_owners shape)/\context_block owner=context_block representative.
Proof.
 intros limits shape representative Launch Member;unfold owned_workgroup_representatives in Member.
 apply in_map_iff in Member as[block[<- Member]];cbn.
 eapply owned_block_has_full_owner;eassumption.
Qed.
Lemma workgroup_coverage_owner_transport:forall iw cfg declarations instances first second,
 owned_workgroup_declarationsb declarations=true->
 (forall instance,In instance instances->exists block,scratch_owner_id(instance_reservation instance)=BlockScratch block)->
 (forall owner,In owner first->exists other,In other second/\context_block other=context_block owner)->
 (forall owner,In owner second->exists other,In other first/\context_block other=context_block owner)->
 check_attribution_coverage iw cfg declarations instances first=true->
 check_attribution_coverage iw cfg declarations instances second=true.
Proof.
 intros iw cfg declarations instances first second Kinds Blocks Forward Backward Checked.
 apply check_attribution_coverage_spec in Checked as[Valid[Coverage Present]].
 apply check_attribution_coverage_spec;split;[exact Valid|];split.
 - intros owner declaration Member Declared.
   destruct(Backward _ Member)as[other[Other Same]].
   destruct(Coverage _ _ Other Declared)as[instance Lookup].
   exists instance;unfold attribution_key,attribution_domain in *.
   unfold owned_workgroup_declarationsb in Kinds;apply forallb_forall with(x:=declaration)in Kinds;[|exact Declared].
   destruct(attribution_kind_id declaration);[rewrite Same in Lookup;exact Lookup|discriminate].
 - apply Forall_forall;intros instance Member.
   apply Forall_forall with(x:=instance)in Present;[|exact Member].
   destruct Present as[owner[Owner Visible]].
   destruct(Forward _ Owner)as[other[Other Same]].
   destruct(Blocks _ Member)as[block Block].
   exists other;split;[exact Other|].
   unfold domain_visible in *;rewrite Block in *;cbn in *;congruence.
Qed.
Theorem owned_representative_coverage_sound:forall settings declarations,
 check_launch(settings_limits settings)(settings_shape settings)=Returned tt->
 owned_workgroup_declarationsb declarations=true->
 check_attribution_coverage(launch_index_width(settings_limits settings))(settings_memory settings)declarations
 (owned_workgroup_prototypes(settings_memory settings)(settings_shape settings)declarations)
 (owned_workgroup_representatives(settings_shape settings))=true->
 check_attribution_coverage(launch_index_width(settings_limits settings))(settings_memory settings)declarations
 (owned_workgroup_prototypes(settings_memory settings)(settings_shape settings)declarations)
 (owned_workgroup_owners(settings_shape settings))=true.
Proof.
 intros settings declarations Launch Kinds Checked.
 eapply workgroup_coverage_owner_transport;[exact Kinds| | | |exact Checked].
 - intros;unfold owned_workgroup_prototypes in H;eapply owned_number_instances_workgroup;exact H.
 - intros;eapply owned_representative_has_full_owner;eassumption.
 - intros;eapply owned_full_owner_has_representative;eassumption.
Qed.
(** ** The prototype layout, structurally (#1639).
    The prototypes are one instance per (block, declaration position): block [b]'s instance of declaration [i]
    lives in [WorkgroupDomain b] at base [i*stride] with the declaration's byte size. Distinct prototypes are
    therefore in different blocks (different domains) or at different slots of one block, and a slot holds its
    declaration when the stride covers every declaration's size. So the finite-memory separation, the
    instance-key uniqueness, the coverage of every complete-launch owner and the owner of every instance
    follow from the layout; [certify_owned_workgroup_plan] checks only the per-instance facts (linear in the
    instance count) instead of every pair of instances, owner and instance (quadratic in the grid). *)
Lemma owned_combine_repeat : forall (A B:Type) (b:A) (l:list B), combine (repeat b (List.length l)) l = map (pair b) l.
Proof. intros A B b l; induction l as [|x l IH]; cbn; [reflexivity|]; rewrite IH; reflexivity. Qed.
Lemma owned_combine_seq_length : forall (B:Type) (l:list B) n, List.length (combine (seq n (List.length l)) l) = List.length l.
Proof. intros B l; induction l as [|x l IH]; intros n; cbn; [reflexivity|]; rewrite IH; reflexivity. Qed.
Lemma owned_combine_seq_fst : forall (B:Type) (l:list B) n, map fst (combine (seq n (List.length l)) l) = seq n (List.length l).
Proof. intros B l; induction l as [|x l IH]; intros n; cbn; [reflexivity|]; rewrite IH; reflexivity. Qed.
Lemma owned_combine_seq_snd : forall (B:Type) (l:list B) n, map snd (combine (seq n (List.length l)) l) = l.
Proof. intros B l; induction l as [|x l IH]; intros n; cbn; [reflexivity|]; rewrite IH; reflexivity. Qed.
Lemma owned_combine_seq_in : forall (B:Type) (l:list B) n x, In x l -> exists i, In (i, x) (combine (seq n (List.length l)) l).
Proof.
  intros B l; induction l as [|y l IH]; intros n x H; [contradiction|]; destruct H as [<-|H].
  - exists n; left; reflexivity.
  - destruct (IH (S n) x H) as [i Hi]; exists i; right; exact Hi.
Qed.
Definition owned_template_inner (declarations:list static_attribution) :=
  combine (seq 0 (List.length declarations)) declarations.
Lemma owned_template_pairs_flat : forall shape declarations,
  owned_template_pairs shape declarations =
    flat_map (fun block => map (pair block) (owned_template_inner declarations)) (owned_workgroup_blocks shape).
Proof.
  intros; unfold owned_template_pairs, owned_template_inner; apply flat_map_ext; intros block.
  rewrite <- (owned_combine_seq_length _ declarations 0) at 1; apply owned_combine_repeat.
Qed.
Lemma owned_template_pairs_in : forall shape declarations block position declaration,
  In (block, (position, declaration)) (owned_template_pairs shape declarations) <->
  In block (owned_workgroup_blocks shape) /\ In (position, declaration) (owned_template_inner declarations).
Proof.
  intros; rewrite owned_template_pairs_flat, in_flat_map; split.
  - intros [b [Hb Hin]]; apply in_map_iff in Hin as [x [E Hx]]; injection E as <- <-; auto.
  - intros [Hb Hin]; exists block; split; [exact Hb|]; apply in_map_iff; exists (position, declaration); auto.
Qed.
Lemma owned_template_inner_in : forall declarations position declaration,
  In (position, declaration) (owned_template_inner declarations) -> In declaration declarations.
Proof.
  intros declarations position declaration H; unfold owned_template_inner in H.
  rewrite <- (owned_combine_seq_snd _ declarations 0); change declaration with (snd (position, declaration)); apply in_map; exact H.
Qed.
Lemma owned_workgroup_blocks_nodup : forall shape, NoDup (owned_workgroup_blocks shape).
Proof.
  intros; rewrite owned_workgroup_blocks_seq; apply NoDup_map_inv with (f:=N.to_nat); rewrite map_map.
  rewrite map_ext with (g:=fun x => x) by (intros; apply Nat2N.id); rewrite map_id; apply seq_NoDup.
Qed.
(** NoDup of a block-tagged image of the template pairs: the tag recovers the block, and each block's image is
    duplicate-free. *)
Lemma owned_template_nodup : forall (A:Type) (G:N * (nat * static_attribution) -> A) shape declarations,
  (forall b x b' x', G (b, x) = G (b', x') -> b = b') ->
  (forall b, NoDup (map (fun x => G (b, x)) (owned_template_inner declarations))) ->
  NoDup (map G (owned_template_pairs shape declarations)).
Proof.
  intros A G shape declarations Block Inner; rewrite owned_template_pairs_flat.
  pose proof (owned_workgroup_blocks_nodup shape) as ND; induction ND as [|b blocks Hb ND IH]; cbn; [constructor|].
  rewrite map_app, map_map; apply NoDup_app; [exact (Inner b)|exact IH|].
  intros y Hy Hz; apply in_map_iff in Hy as [x [Ex _]]; apply in_map_iff in Hz as [[b' x'] [Ez Hz]].
  apply in_flat_map in Hz as [b'' [Hb'' Hz]]; apply in_map_iff in Hz as [x'' [E'' _]]; injection E'' as <- <-.
  rewrite <- Ez in Ex; apply Block in Ex; subst b''; contradiction.
Qed.
Lemma owned_number_instances_in : forall stride identity pairs instance,
  In instance (owned_number_instances stride identity pairs) -> exists block position declaration,
    In (block, (position, declaration)) pairs /\ instance_declaration instance = attribution_identity declaration /\
    scratch_owner_id (instance_reservation instance) = BlockScratch block /\
    scratch_abstract_base (instance_reservation instance) = Z.of_nat position * stride /\
    scratch_virtual_base (instance_reservation instance) = Z.of_nat position * stride /\
    scratch_byte_size (instance_reservation instance) = attribution_bytes declaration.
Proof.
  intros stride identity pairs; revert identity; induction pairs as [|[block [position declaration]] rest IH];
    intros identity instance H; cbn in H; [contradiction|]; destruct H as [<-|H].
  - exists block, position, declaration; cbn; repeat split; left; reflexivity.
  - destruct (IH _ _ H) as [b [p [d [Hin R]]]]; exists b, p, d; split; [right; exact Hin|exact R].
Qed.
Lemma owned_number_instances_of_pair : forall stride identity pairs block position declaration,
  In (block, (position, declaration)) pairs -> exists instance, In instance (owned_number_instances stride identity pairs) /\
    instance_key instance = (attribution_identity declaration, WorkgroupDomain block).
Proof.
  intros stride identity pairs; revert identity; induction pairs as [|[b [p d]] rest IH];
    intros identity block position declaration H; [contradiction|]; destruct H as [E|H].
  - injection E as <- <- <-; eexists; split; [left; reflexivity|reflexivity].
  - destruct (IH (S identity) _ _ _ H) as [instance [Hin Key]]; exists instance; split; [right; exact Hin|exact Key].
Qed.
Lemma owned_number_instances_keys : forall stride identity pairs,
  map instance_key (owned_number_instances stride identity pairs) =
    map (fun pair => (attribution_identity (snd (snd pair)), WorkgroupDomain (fst pair))) pairs.
Proof.
  intros stride identity pairs; revert identity; induction pairs as [|[b [p d]] rest IH]; intros identity; cbn; [reflexivity|].
  rewrite IH; reflexivity.
Qed.
Lemma owned_maximum_bytes_bound : forall declarations declaration,
  In declaration declarations -> attribution_bytes declaration <= owned_maximum_bytes declarations.
Proof.
  intros declarations; induction declarations as [|d rest IH]; intros declaration H; [contradiction|].
  unfold owned_maximum_bytes; cbn [map fold_right]; fold (owned_maximum_bytes rest).
  destruct H as [<-|H]; [apply Z.le_max_l|]; specialize (IH _ H); lia.
Qed.
Lemma owned_slot_stride_bound : forall cfg declarations declaration,
  0 < owned_alignment_product cfg -> In declaration declarations ->
  attribution_bytes declaration <= owned_slot_stride cfg declarations /\ 0 < owned_slot_stride cfg declarations.
Proof.
  intros cfg declarations declaration Al Hin; pose proof (owned_maximum_bytes_bound _ _ Hin) as B.
  unfold owned_slot_stride; set (a:=owned_alignment_product cfg) in *; set (m:=Z.max 1 (owned_maximum_bytes declarations)).
  assert (Hm : owned_maximum_bytes declarations <= m /\ 1 <= m) by (split; [apply Z.le_max_r|apply Z.le_max_l]).
  pose proof (Z.div_mod (m + a - 1) a ltac:(lia)) as D; pose proof (Z.mod_pos_bound (m + a - 1) a Al) as R.
  clear - D R Hm B Al; split; nia.
Qed.
(** Two prototypes with different identities are separate when every slot holds its declaration. *)
Lemma owned_number_instances_separate : forall stride identity pairs,
  0 < stride -> (forall block position declaration, In (block, (position, declaration)) pairs -> attribution_bytes declaration <= stride) ->
  NoDup (map (fun pair => (fst pair, fst (snd pair))) pairs) ->
  forall first second, In first (owned_number_instances stride identity pairs) -> In second (owned_number_instances stride identity pairs) ->
  scratch_identity (instance_reservation first) <> scratch_identity (instance_reservation second) ->
  owned_entry_separate (scratch_entry (instance_reservation first)) (scratch_entry (instance_reservation second)).
Proof.
  intros stride identity pairs Spos Fit; revert identity; induction pairs as [|[block [position declaration]] rest IH];
    intros identity ND first second Hf Hs Hneq; [contradiction|].
  cbn [map fst snd] in ND; inversion ND as [|h t Hnot NDt]; subst.
  assert (Rest : forall other, In other (owned_number_instances stride (S identity) rest) ->
    owned_entry_separate (scratch_entry {|scratch_identity:=identity;scratch_owner_id:=BlockScratch block;
        scratch_abstract_base:=Z.of_nat position*stride;scratch_virtual_base:=Z.of_nat position*stride;
        scratch_byte_size:=attribution_bytes declaration|}) (scratch_entry (instance_reservation other)) /\
    owned_entry_separate (scratch_entry (instance_reservation other)) (scratch_entry {|scratch_identity:=identity;scratch_owner_id:=BlockScratch block;
        scratch_abstract_base:=Z.of_nat position*stride;scratch_virtual_base:=Z.of_nat position*stride;
        scratch_byte_size:=attribution_bytes declaration|})).
  { intros other Ho; destruct (owned_number_instances_in _ _ _ _ Ho) as [b [p [d [Hin [_ [Own [Ab [Vb Sz]]]]]]]].
    pose proof (Fit block position declaration (or_introl eq_refl)) as F1; pose proof (Fit b p d (or_intror Hin)) as F2.
    unfold owned_entry_separate, scratch_entry, scratch_allocation; cbn [entry_allocation entry_virtual_base allocation_domain
      allocation_base allocation_size scratch_owner_id scratch_abstract_base scratch_virtual_base scratch_byte_size scratch_domain].
    rewrite Own, Ab, Vb, Sz; cbn [scratch_domain].
    destruct (N.eq_dec block b) as [<-|Nb]; [|split; left; intro E; injection E; auto].
    assert (Np : position <> p) by (intro; subst p; apply Hnot; change (block, position) with ((fun pair:N*(nat*static_attribution) => (fst pair, fst (snd pair))) (block, (position, d))); apply in_map; exact Hin).
    assert (Lt : (position < p \/ p < position)%nat) by lia.
    split; right; split; destruct Lt as [Lt|Lt]; clear - Lt F1 F2 Spos; nia. }
  destruct Hf as [<-|Hf], Hs as [<-|Hs]; cbn [instance_reservation] in *.
  - contradiction.
  - apply (proj1 (Rest _ Hs)).
  - apply (proj2 (Rest _ Hf)).
  - exact (IH (fun b p d H => Fit b p d (or_intror H)) (S identity) NDt _ _ Hf Hs Hneq).
Qed.
Lemma owned_lookup_instance_member : forall instances instance,
  In instance instances -> exists found, lookup_instance instances (instance_key instance) = Some found.
Proof.
  intros instances instance; induction instances as [|head rest IH]; intros H; [contradiction|]; cbn.
  destruct (instance_key_eqb (instance_key instance) (instance_key head)) eqn:E; [eexists; reflexivity|].
  destruct H as [->|H]; [|exact (IH H)].
  assert (T : instance_key_eqb (instance_key instance) (instance_key instance) = true) by (apply instance_key_eqb_spec; reflexivity).
  congruence.
Qed.
Definition owned_prototype_checkb settings declarations :=
  (0 <? owned_alignment_product (settings_memory settings)) &&
  mapping_ids_distinctb (map attribution_identity declarations) &&
  forallb (owned_entry_metadatab (settings_memory settings))
    (invocation_entries [] (owned_workgroup_prototypes (settings_memory settings) (settings_shape settings) declarations)) &&
  forallb (check_instance (launch_index_width (settings_limits settings)) (settings_memory settings) declarations)
    (owned_workgroup_prototypes (settings_memory settings) (settings_shape settings) declarations).
Theorem owned_prototype_finite : forall settings declarations,
  owned_prototype_checkb settings declarations = true ->
  check_finite_memory (settings_memory settings)
    (invocation_entries [] (owned_workgroup_prototypes (settings_memory settings) (settings_shape settings) declarations)) = true.
Proof.
  intros settings declarations C; unfold owned_prototype_checkb in C; rewrite !Bool.andb_true_iff in C.
  destruct C as [[[Al _] Meta] _]; apply Z.ltb_lt in Al.
  set (cfg:=settings_memory settings) in *; set (shape:=settings_shape settings) in *.
  assert (Unique : NoDup (map entry_identity (invocation_entries [] (owned_workgroup_prototypes cfg shape declarations)))).
  { unfold invocation_entries, invocation_reservations, extended_entries; cbn [app]; rewrite !map_map.
    change (NoDup (map (fun instance => scratch_identity (instance_reservation instance)) (owned_workgroup_prototypes cfg shape declarations))).
    unfold owned_workgroup_prototypes; rewrite owned_number_instances_ids; apply seq_NoDup. }
  apply owned_finite_memory_complete; [exact Unique| |].
  - intros entry Hin _; apply owned_entry_metadatab_spec; rewrite forallb_forall in Meta; exact (Meta _ Hin).
  - intros first second Hf Hs Hneq _ _.
    unfold invocation_entries, invocation_reservations, extended_entries in Hf, Hs; cbn [app] in Hf, Hs; rewrite map_map in Hf, Hs.
    apply in_map_iff in Hf as [x [<- Hx]]; apply in_map_iff in Hs as [y [<- Hy]].
    unfold owned_workgroup_prototypes in Hx, Hy.
    destruct (owned_number_instances_in _ _ _ _ Hx) as [b [p [d [Hp _]]]].
    apply owned_template_pairs_in in Hp as [_ Hp]; apply owned_template_inner_in in Hp.
    eapply owned_number_instances_separate; [exact (proj2 (owned_slot_stride_bound _ _ _ Al Hp))| | |exact Hx|exact Hy|exact Hneq].
    + intros block position declaration H; apply owned_template_pairs_in in H as [_ H]; apply owned_template_inner_in in H.
      exact (proj1 (owned_slot_stride_bound _ _ _ Al H)).
    + apply owned_template_nodup with (G:=fun pair => (fst pair, fst (snd pair))).
      * intros b1 x1 b2 x2 E; injection E; auto.
      * intros b0; cbn; rewrite <- (map_map fst (fun i => (b0, i))); unfold owned_template_inner; rewrite owned_combine_seq_fst.
        apply NoDup_map_inv with (f:=snd); rewrite map_map, map_id; apply seq_NoDup.
Qed.
Theorem owned_prototype_coverage : forall settings declarations,
  check_launch (settings_limits settings) (settings_shape settings) = Returned tt ->
  owned_workgroup_declarationsb declarations = true -> owned_prototype_checkb settings declarations = true ->
  check_attribution_coverage (launch_index_width (settings_limits settings)) (settings_memory settings) declarations
    (owned_workgroup_prototypes (settings_memory settings) (settings_shape settings) declarations)
    (owned_workgroup_owners (settings_shape settings)) = true.
Proof.
  intros settings declarations Launch Kinds C; unfold owned_prototype_checkb in C; rewrite !Bool.andb_true_iff in C.
  destruct C as [[[_ Ids] _] Valid]; apply mapping_ids_distinctb_spec in Ids.
  set (cfg:=settings_memory settings) in *; set (shape:=settings_shape settings) in *.
  apply check_attribution_coverage_spec; split; [split; [exact Ids|split]|split].
  - unfold owned_workgroup_prototypes; rewrite owned_number_instances_keys.
    apply owned_template_nodup with (G:=fun pair => (attribution_identity (snd (snd pair)), WorkgroupDomain (fst pair))).
    + intros b1 x1 b2 x2 E; injection E; auto.
    + intros b0; cbn; rewrite <- (map_map snd (fun d => (attribution_identity d, WorkgroupDomain b0))).
      unfold owned_template_inner; rewrite owned_combine_seq_snd.
      apply NoDup_map_inv with (f:=fst); rewrite map_map; cbn [fst]; exact Ids.
  - apply Forall_forall; intros instance Hin; apply check_instance_spec; rewrite forallb_forall in Valid; exact (Valid _ Hin).
  - intros owner declaration Ho Hd.
    pose proof (owned_full_owner_block_range _ _ _ Launch Ho) as Hb.
    destruct (owned_combine_seq_in _ declarations 0 declaration Hd) as [position Hp].
    assert (Pair : In (context_block owner, (position, declaration)) (owned_template_pairs shape declarations))
      by (apply owned_template_pairs_in; split; [exact Hb|exact Hp]).
    destruct (owned_number_instances_of_pair (owned_slot_stride cfg declarations) 0 _ _ _ _ Pair) as [instance [Hin Key]].
    unfold attribution_key, attribution_domain.
    unfold owned_workgroup_declarationsb in Kinds; rewrite forallb_forall in Kinds; specialize (Kinds _ Hd).
    destruct (attribution_kind_id declaration); [|discriminate].
    rewrite <- Key; apply owned_lookup_instance_member; exact Hin.
  - apply Forall_forall; intros instance Hin; unfold owned_workgroup_prototypes in Hin.
    destruct (owned_number_instances_in _ _ _ _ Hin) as [b [p [d [Hp [_ [Own _]]]]]].
    apply owned_template_pairs_in in Hp as [Hb _].
    destruct (owned_block_has_full_owner _ _ _ Launch Hb) as [owner [Ho Eb]].
    exists owner; split; [exact Ho|]; rewrite Own; cbn; symmetry; exact Eb.
Qed.

Record owned_workgroup_plan settings declarations := {
  owned_plan_launch:check_launch(settings_limits settings)(settings_shape settings)=Returned tt;
  owned_plan_kinds:owned_workgroup_declarationsb declarations=true;
  owned_plan_finite:check_finite_memory(settings_memory settings)
    (invocation_entries [](owned_workgroup_prototypes(settings_memory settings)(settings_shape settings)declarations))=true;
  owned_plan_coverage:check_attribution_coverage(launch_index_width(settings_limits settings))(settings_memory settings) declarations
    (owned_workgroup_prototypes(settings_memory settings)(settings_shape settings)declarations)
    (owned_workgroup_owners(settings_shape settings))=true;
  owned_plan_alignment:owned_instances_alignedb(settings_memory settings)
    (owned_workgroup_prototypes(settings_memory settings)(settings_shape settings)declarations)=true;
}.
Definition certify_owned_workgroup_plan settings declarations :option(owned_workgroup_plan settings declarations).
Proof.
  destruct(check_launch(settings_limits settings)(settings_shape settings))as [[]|reason| |reason|reason]eqn:Launch;
    [|exact None|exact None|exact None|exact None].
  destruct(owned_workgroup_declarationsb declarations)eqn:Kinds;[|exact None].
  destruct(owned_prototype_checkb settings declarations)eqn:Prototypes;[|exact None].
  destruct(owned_instances_alignedb(settings_memory settings)
    (owned_workgroup_prototypes(settings_memory settings)(settings_shape settings)declarations))eqn:Aligned;[|exact None].
  exact(Some {|owned_plan_launch:=Launch;owned_plan_kinds:=Kinds;
    owned_plan_finite:=owned_prototype_finite settings declarations Prototypes;
    owned_plan_coverage:=owned_prototype_coverage settings declarations Launch Kinds Prototypes;owned_plan_alignment:=Aligned|}).
Defined.
Theorem owned_workgroup_extension_checked : forall settings declarations(plan:owned_workgroup_plan settings declarations)caller,
  check_finite_memory(settings_memory settings)caller=true ->caller_globalsb caller=true ->
  check_scratch_extension(settings_memory settings)caller
    (invocation_reservations(owned_workgroup_instances(settings_memory settings)(settings_shape settings)declarations caller))=true.
Proof.
  intros settings declarations plan caller Finite Global;unfold check_scratch_extension.
  change(check_finite_memory(settings_memory settings)(caller++invocation_entries []
    (map(owned_rebase_instance(owned_fresh_base caller))
      (owned_workgroup_prototypes(settings_memory settings)(settings_shape settings)declarations)))=true).
  rewrite owned_rebase_entries.
  apply owned_global_table_extension;[exact Finite|exact Global|exact(owned_plan_finite _ _ plan)|].
  intros entry Hin;unfold invocation_entries,extended_entries,invocation_reservations in Hin;cbn in Hin;
  rewrite map_map in Hin;apply in_map_iff in Hin as [instance [<- Hin]];
  destruct(owned_number_instances_workgroup _ _ _ _ Hin)as [block E];cbn;rewrite E;discriminate.
Qed.
Theorem owned_workgroup_coverage_checked : forall settings declarations(plan:owned_workgroup_plan settings declarations)caller,
  check_attribution_coverage(launch_index_width(settings_limits settings))(settings_memory settings)declarations
    (owned_workgroup_instances(settings_memory settings)(settings_shape settings)declarations caller)
    (owned_workgroup_owners(settings_shape settings))=true.
Proof. intros;unfold owned_workgroup_instances;rewrite owned_rebase_coverage_check;exact(owned_plan_coverage _ _ plan). Qed.
Theorem owned_workgroup_alignment_checked : forall settings declarations(plan:owned_workgroup_plan settings declarations)caller instance width,
  In instance(owned_workgroup_instances(settings_memory settings)(settings_shape settings)declarations caller) ->
  0<config_alignment(settings_memory settings)width /\
  scratch_abstract_base(instance_reservation instance) mod config_alignment(settings_memory settings)width=0.
Proof.
  intros settings declarations plan caller instance width Hin;unfold owned_workgroup_instances in Hin;
  apply in_map_iff in Hin as [original [<- Hin]];pose proof(owned_plan_alignment _ _ plan)as H;
  unfold owned_instances_alignedb in H;rewrite forallb_forall in H;specialize(H original Hin);
  rewrite forallb_forall in H;specialize(H width);cbn;rewrite Bool.andb_true_iff,Z.ltb_lt,Z.eqb_eq in H;
  apply H;destruct width;cbn;auto.
Qed.
Theorem owned_workgroup_empty : forall cfg shape caller,
  owned_workgroup_instances cfg shape [] caller=[].
Proof.
  intros;unfold owned_workgroup_instances,owned_workgroup_prototypes,owned_template_pairs.
  assert(E:flat_map(fun block:N=>combine(repeat block(List.length ([]:list static_attribution)))
    (combine(seq 0(List.length ([]:list static_attribution)))([]:list static_attribution)))(owned_workgroup_blocks shape)=[]).
  { induction(owned_workgroup_blocks shape);cbn;auto. }
  rewrite E;reflexivity.
Qed.
Theorem owned_workgroup_declared_layout : forall settings declarations(plan:owned_workgroup_plan settings declarations)caller owner declaration,
  In owner(owned_workgroup_owners(settings_shape settings)) ->In declaration declarations ->exists instance,
  lookup_instance(owned_workgroup_instances(settings_memory settings)(settings_shape settings)declarations caller)
    (attribution_key declaration owner)=Some instance /\
  attribution_valid(launch_index_width(settings_limits settings))(settings_memory settings)declaration(instance_reservation instance) /\
  scratch_domain(scratch_owner_id(instance_reservation instance))=attribution_domain declaration owner.
Proof.
  intros settings declarations plan caller owner declaration Hinowner Hindecl;
  pose proof(owned_workgroup_coverage_checked _ _ plan caller)as Checked;
  pose proof Checked as Coverage;apply check_attribution_coverage_spec in Coverage;
  destruct Coverage as [_ [Coverage _]];destruct(Coverage owner declaration Hinowner Hindecl)as [instance Lookup];
  exists instance;split;[exact Lookup|];eapply covered_instance_declared_layout;[exact Checked|exact Hindecl|exact Lookup].
Qed.
Theorem owned_workgroup_exact_capacity : forall settings declarations(plan:owned_workgroup_plan settings declarations)caller owner declaration instance,
  In declaration declarations ->
  lookup_instance(owned_workgroup_instances(settings_memory settings)(settings_shape settings)declarations caller)
    (attribution_key declaration owner)=Some instance ->
  scratch_byte_size(instance_reservation instance)=attribution_bytes declaration.
Proof.
  intros;destruct(covered_instance_declared_layout _ _ _ _ _ _ _ _ (owned_workgroup_coverage_checked _ _ plan caller)H H0)
    as [[_ [_ [_ [Capacity _]]]] _];exact Capacity.
Qed.
