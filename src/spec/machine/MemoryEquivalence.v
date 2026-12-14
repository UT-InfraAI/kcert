(** * Axiom-free byte observations and commuting disjoint writes
    Function-valued memories are compared at each allocation and cell.
    Functional extensionality is not needed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Ordering.
Import ListNotations.
Open Scope Z_scope.

Definition allocation_header (a : byte_allocation) :=
  (allocation_domain a,allocation_base a,allocation_size a,
   allocation_live a,allocation_readable a,allocation_writable a).
Definition allocation_equiv (a b : byte_allocation) : Prop :=
  allocation_header a = allocation_header b /\ forall address, allocation_cells a address = allocation_cells b address.
Definition byte_memory_equiv (m n : byte_memory) : Prop :=
  forall id, match m id,n id with
    | None,None => True | Some a,Some b => allocation_equiv a b | _,_ => False end.
Lemma allocation_equiv_refl : forall a, allocation_equiv a a.
Proof. unfold allocation_equiv. auto. Qed.
Lemma allocation_equiv_sym : forall a b, allocation_equiv a b -> allocation_equiv b a.
Proof. intros a b [Hheader Hcells]. split; [symmetry; exact Hheader|intros; symmetry; apply Hcells]. Qed.
Lemma allocation_equiv_trans : forall a b c,
  allocation_equiv a b -> allocation_equiv b c -> allocation_equiv a c.
Proof. unfold allocation_equiv. intros a b c [Hab Hcells] [Hbc Hcells']. split; [congruence|intros; rewrite Hcells,Hcells'; reflexivity]. Qed.
Theorem byte_memory_equiv_refl : forall m, byte_memory_equiv m m.
Proof. intros m id. destruct (m id); [apply allocation_equiv_refl|exact I]. Qed.
Theorem byte_memory_equiv_sym : forall m n, byte_memory_equiv m n -> byte_memory_equiv n m.
Proof. intros m n H id. specialize (H id). destruct (m id),(n id); try contradiction; auto using allocation_equiv_sym. Qed.
Theorem byte_memory_equiv_trans : forall m n p,
  byte_memory_equiv m n -> byte_memory_equiv n p -> byte_memory_equiv m p.
Proof.
  intros m n p H H' id. specialize (H id). specialize (H' id).
  destruct (m id),(n id),(p id); try contradiction; auto. eapply allocation_equiv_trans; eauto.
Qed.
Theorem event_valid_equiv : forall iw cfg m n e,
  byte_memory_equiv m n -> event_valid iw cfg m e -> event_valid iw cfg n e.
Proof.
  intros iw cfg m n e H [a [Ha Hrest]]. pose proof (H (event_allocation e)) as He.
  rewrite Ha in He. destruct (n (event_allocation e)) as [b|] eqn:Hb; [|contradiction].
  destruct He as [Hheader Hcells].
  destruct a as [ad ab asz al ar aw ac],b as [bd bb bsz bl br bw bc].
  unfold allocation_header in Hheader. cbn in Hheader. inversion Hheader; subst.
  eexists. split; [exact Hb|exact Hrest].
Qed.
Theorem read_event_effect_equiv : forall iw cfg m n e,
  byte_memory_equiv m n -> read_event_effect iw cfg m e -> read_event_effect iw cfg n e.
Proof.
  intros iw cfg m n e H [Hmode [a [Ha [Hread Hvalue]]]].
  pose proof (H (event_allocation e)) as He. rewrite Ha in He.
  destruct (n (event_allocation e)) as [b|] eqn:Hb; [|contradiction].
  destruct He as [_ Hcells]. split; [exact Hmode|]. exists b. split; [exact Hb|]. split; [|exact Hvalue].
  rewrite <- Hread. symmetry. apply read_bytes_extensional. intros; apply Hcells.
Qed.
Lemma allocation_header_checks : forall cfg ctx mode offset width a b,
  allocation_header a = allocation_header b ->
  allocation_validb cfg a = allocation_validb cfg b /\
  byte_access_check cfg ctx mode a offset width = byte_access_check cfg ctx mode b offset width.
Proof.
  intros cfg ctx mode offset width [ad ab asz al ar aw ac] [bd bb bsz bl br bw bc] H.
  unfold allocation_header in H. cbn in H. inversion H; subst. split; reflexivity.
Qed.
Lemma write_bytes_equiv : forall cells other offset bytes,
  (forall address, cells address = other address) ->
  forall address, write_bytes cells offset bytes address = write_bytes other offset bytes address.
Proof. intros. unfold write_bytes. destruct ((offset <=? address) && (address <? offset + Z.of_nat (length bytes))); auto. Qed.
Lemma with_written_cells_equiv : forall a b offset bytes,
  allocation_equiv a b ->
  allocation_equiv (with_cells a (write_bytes (allocation_cells a) offset bytes))
    (with_cells b (write_bytes (allocation_cells b) offset bytes)).
Proof. intros a b offset bytes [Hheader Hcells]. split; [exact Hheader|apply write_bytes_equiv; exact Hcells]. Qed.
Lemma replace_allocation_equiv : forall m n id a b,
  byte_memory_equiv m n -> allocation_equiv a b ->
  byte_memory_equiv (replace_allocation m id a) (replace_allocation n id b).
Proof. intros m n id a b H He other. unfold replace_allocation. destruct (Nat.eqb other id); cbn; [exact He|apply H]. Qed.
Theorem eval_byte_load_equiv : forall iw cfg ctx m n id offset width,
  byte_memory_equiv m n -> eval_byte_load iw cfg ctx m id offset width = eval_byte_load iw cfg ctx n id offset width.
Proof.
  intros iw cfg ctx m n id offset width H. specialize (H id). unfold eval_byte_load.
  destruct (m id) as [a|],(n id) as [b|]; try contradiction; [|reflexivity].
  destruct H as [Hheader Hcells]. destruct (allocation_header_checks cfg ctx ReadAccess offset width a b Hheader) as [Hvalid Haccess].
  rewrite Hvalid,Haccess.
  destruct (allocation_validb cfg b); [|reflexivity]. destruct (byte_access_check cfg ctx ReadAccess b offset width); [|reflexivity].
  rewrite (read_bytes_extensional (storage_bytes width) (allocation_cells a) (allocation_cells b) offset); auto.
Qed.
Definition memory_outcome_equiv (a b : execution_outcome byte_memory) : Prop :=
  match a,b with
  | Returned m,Returned n => byte_memory_equiv m n
  | Unsupported x,Unsupported y | Undefined x,Undefined y | Blocked x,Blocked y => x=y
  | Exhausted,Exhausted => True | _,_ => False end.
Theorem eval_byte_store_equiv : forall iw cfg ctx m n id offset width value,
  byte_memory_equiv m n ->
  memory_outcome_equiv (eval_byte_store iw cfg ctx m id offset width value) (eval_byte_store iw cfg ctx n id offset width value).
Proof.
  intros iw cfg ctx m n id offset width value H. unfold eval_byte_store.
  destruct value as [ty z|ty]; [|reflexivity].
  destruct (scalar_type_eqb ty (storage_type width) && value_wfb iw (Bits ty z)); [|reflexivity].
  pose proof (H id) as Ha. destruct (m id) as [a|],(n id) as [b|]; try contradiction; [|reflexivity].
  destruct Ha as [Hheader Hcells]. destruct (allocation_header_checks cfg ctx WriteAccess offset width a b Hheader) as [Hvalid Haccess].
  rewrite Hvalid,Haccess.
  destruct (allocation_validb cfg b); [|reflexivity]. destruct (byte_access_check cfg ctx WriteAccess b offset width); [|reflexivity].
  apply replace_allocation_equiv; [exact H|apply with_written_cells_equiv; split; assumption].
Qed.
Lemma write_bytes_commute : forall cells offset bytes other_offset other_bytes,
  offset + Z.of_nat (length bytes) <= other_offset \/ other_offset + Z.of_nat (length other_bytes) <= offset ->
  forall address, write_bytes (write_bytes cells offset bytes) other_offset other_bytes address =
    write_bytes (write_bytes cells other_offset other_bytes) offset bytes address.
Proof.
  intros cells offset bytes other_offset other_bytes Hsep address. unfold write_bytes.
  destruct ((other_offset <=? address) && (address <? other_offset + Z.of_nat (length other_bytes))) eqn:E;
  destruct ((offset <=? address) && (address <? offset + Z.of_nat (length bytes))) eqn:F; try reflexivity.
  apply Bool.andb_true_iff in E as [El Eh]. apply Bool.andb_true_iff in F as [Fl Fh].
  apply Z.leb_le in El,Fl. apply Z.ltb_lt in Eh,Fh. destruct Hsep; lia.
Qed.
Definition apply_event_write (m : byte_memory) (e : byte_access_event) : byte_memory :=
  match m (event_allocation e) with
  | None => m
  | Some a => replace_allocation m (event_allocation e)
      (with_cells a (write_bytes (allocation_cells a) (event_offset e) (event_bytes e))) end.
Theorem write_event_effect_exact : forall cfg m next e,
  write_event_effect cfg m next e -> apply_event_write m e = next.
Proof. intros cfg m next e [_ [a [z [Ha [_ [_ Em]]]]]]. unfold apply_event_write. rewrite Ha. symmetry. exact Em. Qed.
Theorem apply_event_write_equiv : forall m n e,
  byte_memory_equiv m n -> byte_memory_equiv (apply_event_write m e) (apply_event_write n e).
Proof.
  intros m n e H. pose proof (H (event_allocation e)) as He. unfold apply_event_write.
  destruct (m (event_allocation e)) as [a|],(n (event_allocation e)) as [b|]; try contradiction; [|exact H].
  apply replace_allocation_equiv; [exact H|apply with_written_cells_equiv; exact He].
Qed.
Theorem nonconflicting_writes_commute : forall iw cfg m a b,
  event_valid iw cfg m a -> event_valid iw cfg m b ->
  event_mode a = WriteAccess -> event_mode b = WriteAccess -> ~ byte_conflict a b ->
  byte_memory_equiv (apply_event_write (apply_event_write m a) b) (apply_event_write (apply_event_write m b) a).
Proof.
  intros iw cfg m a b [aa [Ha [Had [Hab Ha_rest]]]] [bb [Hb [Hbd [Hbb Hb_rest]]]] Hwa Hwb Hconf.
  destruct (Nat.eq_dec (event_allocation a) (event_allocation b)) as [E|E].
  - rewrite E in Ha. rewrite Hb in Ha. inversion Ha; subst aa.
    assert (Hdomain : event_domain a = event_domain b) by congruence.
    pose proof (no_conflict_separates_write a b Hwa Hdomain Hconf) as Hsep.
    unfold event_end,event_address in Hsep. rewrite Hab,Hbb in Hsep.
    destruct Ha_rest as [_ [_ [_ [_ [Halen _]]]]]. destruct Hb_rest as [_ [_ [_ [_ [Hblen _]]]]].
    unfold apply_event_write. rewrite E,Hb,replace_allocation_same. cbn. rewrite replace_allocation_same. cbn.
    intros id. unfold replace_allocation. destruct (Nat.eqb id (event_allocation b)); [|destruct (m id); auto using allocation_equiv_refl].
    split; [reflexivity|]. cbn. apply write_bytes_commute. rewrite Halen,Hblen. destruct Hsep; [left|right]; lia.
  - unfold apply_event_write. rewrite Ha,Hb.
    rewrite replace_allocation_other by congruence. rewrite replace_allocation_other by congruence.
    rewrite Ha,Hb.
    intros id. unfold replace_allocation.
    destruct (Nat.eqb id (event_allocation a)) eqn:Ea;
    destruct (Nat.eqb id (event_allocation b)) eqn:Eb; try apply allocation_equiv_refl.
    + apply Nat.eqb_eq in Ea,Eb. congruence.
    + destruct (m id); auto using allocation_equiv_refl.
Qed.
