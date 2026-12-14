(** * Fresh owned scratch reservations at invocation entry
    Allocation success is checked for the supplied reservations. Physical
    allocation and complete function-attribution correspondence stay separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding FiniteMemory MemoryEquivalence Trace.
Import ListNotations.
Open Scope Z_scope.
Inductive scratch_owner := BlockScratch (block : N) | ThreadScratch (block thread : N).
Definition scratch_domain owner := match owner with
  | BlockScratch block => WorkgroupDomain block | ThreadScratch block thread => PrivateDomain block thread end.
Record scratch_reservation := {
  scratch_identity : nat;
  scratch_owner_id : scratch_owner;
  scratch_abstract_base : Z;
  scratch_virtual_base : Z;
  scratch_byte_size : Z;
}.
Definition scratch_allocation reservation : byte_allocation :=
  {|allocation_domain:=scratch_domain (scratch_owner_id reservation);
    allocation_base:=scratch_abstract_base reservation;allocation_size:=scratch_byte_size reservation;
    allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => None|}.
Definition scratch_entry reservation : allocation_entry :=
  {|entry_identity:=scratch_identity reservation;entry_allocation:=scratch_allocation reservation;
    entry_virtual_base:=scratch_virtual_base reservation|}.
Definition extended_entries caller reservations := caller++map scratch_entry reservations.
Definition check_scratch_extension cfg caller reservations := check_finite_memory cfg (extended_entries caller reservations).
Theorem scratch_starts_uninitialized : forall reservation offset,
  allocation_cells (scratch_allocation reservation) offset=None.
Proof. reflexivity. Qed.
Theorem scratch_is_live_owned_memory : forall reservation,
  allocation_live (scratch_allocation reservation)=true /\
  allocation_domain (scratch_allocation reservation)<>GlobalDomain.
Proof. intros. split;[reflexivity|]. change (scratch_domain (scratch_owner_id reservation)<>GlobalDomain).
  destruct (scratch_owner_id reservation);cbn;discriminate. Qed.
Theorem scratch_visibility : forall reservation context,
  domain_visible context (allocation_domain (scratch_allocation reservation)) <->
  match scratch_owner_id reservation with
  | BlockScratch block => block=context_block context
  | ThreadScratch block thread => block=context_block context /\ thread=context_thread context end.
Proof. intros. unfold scratch_allocation;cbn. destruct (scratch_owner_id reservation);reflexivity. Qed.
Lemma nodup_append_separates : forall (first second : list nat) id,
  NoDup (first++second) -> In id first -> ~ In id second.
Proof.
  induction first as [|head rest IH];intros second id Hdup Hin Hsecond;[contradiction|].
  inversion Hdup as [|x xs Hnot Htail];subst. destruct Hin as [E|Hin].
  - subst id. apply Hnot. apply in_or_app. right. exact Hsecond.
  - eapply IH;eassumption.
Qed.
Theorem checked_scratch_fresh : forall cfg caller reservations reservation,
  check_scratch_extension cfg caller reservations=true -> In reservation reservations ->
  ~ In (scratch_identity reservation) (map entry_identity caller).
Proof.
  intros cfg caller reservations reservation Hcheck Hin Hcaller.
  destruct (check_finite_memory_sound _ _ Hcheck) as [Hids _].
  unfold extended_entries in Hids. rewrite map_app in Hids.
  eapply nodup_append_separates;[exact Hids|exact Hcaller|].
  apply in_map_iff. exists (scratch_entry reservation). split;[reflexivity|]. apply in_map. exact Hin.
Qed.
Theorem checked_scratch_lookup : forall cfg caller reservations reservation,
  check_scratch_extension cfg caller reservations=true -> In reservation reservations ->
  listed_memory (extended_entries caller reservations) (scratch_identity reservation)=Some (scratch_allocation reservation).
Proof.
  intros cfg caller reservations reservation Hcheck Hin.
  destruct (check_finite_memory_sound _ _ Hcheck) as [Hids _].
  change (lookup_allocation (extended_entries caller reservations) (entry_identity (scratch_entry reservation))=
    Some (entry_allocation (scratch_entry reservation))).
  apply lookup_allocation_member;[exact Hids|]. unfold extended_entries. apply in_or_app. right. apply in_map. exact Hin.
Qed.
Theorem checked_caller_lookup_preserved : forall cfg caller reservations entry,
  check_scratch_extension cfg caller reservations=true -> In entry caller ->
  listed_memory (extended_entries caller reservations) (entry_identity entry)=Some (entry_allocation entry).
Proof.
  intros cfg caller reservations entry Hcheck Hin.
  destruct (check_finite_memory_sound _ _ Hcheck) as [Hids _].
  apply lookup_allocation_member;[exact Hids|]. unfold extended_entries. apply in_or_app. left. exact Hin.
Qed.
Definition retire_allocation allocation : byte_allocation :=
  {|allocation_domain:=allocation_domain allocation;allocation_base:=allocation_base allocation;
    allocation_size:=allocation_size allocation;allocation_live:=false;allocation_readable:=allocation_readable allocation;
    allocation_writable:=allocation_writable allocation;allocation_cells:=allocation_cells allocation|}.
Definition retire_scratch (memory : byte_memory) reservations : byte_memory := fun id =>
  if existsb (fun reservation => Nat.eqb id (scratch_identity reservation)) reservations
  then option_map retire_allocation (memory id) else memory id.
Theorem scratch_retirement_ends_lifetime : forall memory reservations reservation allocation,
  In reservation reservations -> memory (scratch_identity reservation)=Some allocation ->
  option_map allocation_live (retire_scratch memory reservations (scratch_identity reservation))=Some false.
Proof.
  intros memory reservations reservation allocation Hin Hmemory. unfold retire_scratch.
  assert (E : existsb (fun r => Nat.eqb (scratch_identity reservation) (scratch_identity r)) reservations=true).
  { apply existsb_exists. exists reservation. split;[exact Hin|apply Nat.eqb_refl]. }
  rewrite E,Hmemory. reflexivity.
Qed.
Theorem scratch_retirement_frames_caller : forall cfg caller reservations memory entry,
  check_scratch_extension cfg caller reservations=true -> In entry caller ->
  retire_scratch memory reservations (entry_identity entry)=memory (entry_identity entry).
Proof.
  intros cfg caller reservations memory entry Hcheck Hin. unfold retire_scratch.
  destruct (existsb _ reservations) eqn:E;[|reflexivity].
  apply existsb_exists in E as [reservation [Hr He]]. apply Nat.eqb_eq in He.
  exfalso. apply (checked_scratch_fresh _ _ _ _ Hcheck Hr). rewrite <- He. apply in_map. exact Hin.
Qed.

Theorem checked_scratch_live_through_trace : forall iw cfg caller reservations reservation events next,
  check_scratch_extension cfg caller reservations=true -> In reservation reservations ->
  reference_trace iw cfg (listed_memory (extended_entries caller reservations)) events next ->
  exists allocation, next (scratch_identity reservation)=Some allocation /\ allocation_live allocation=true /\
    allocation_domain allocation=scratch_domain (scratch_owner_id reservation) /\
    allocation_base allocation=scratch_abstract_base reservation /\ allocation_size allocation=scratch_byte_size reservation.
Proof.
  intros iw cfg caller reservations reservation events next Hcheck Hin Htrace.
  pose proof (reference_trace_headers_equal _ _ _ _ _ Htrace (scratch_identity reservation)) as Eh.
  rewrite (checked_scratch_lookup _ _ _ _ Hcheck Hin) in Eh.
  destruct (next (scratch_identity reservation)) as [allocation|] eqn:E;[|discriminate].
  exists allocation. split;[reflexivity|]. destruct allocation as [domain base size live readable writable cells].
  unfold allocation_header,scratch_allocation in Eh;cbn in Eh. inversion Eh;subst. repeat split;reflexivity.
Qed.
Theorem retired_allocation_inaccessible : forall cfg context allocation mode offset width,
  byte_access_check cfg context mode (retire_allocation allocation) offset width=false.
Proof. intros. unfold byte_access_check. reflexivity. Qed.
