(** The decoded pixel has no stores except its 64 checked publications. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import StructuredIR ScalarOps FloatingCompute.
From Kcert.Analyses.base Require Import EmptyOverflowProperties.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution.
Import ListNotations.

Definition vcr_store_stepb step := match step with StoreInstruction _ _ _=>true | _=>false end.
Definition vcr_stores code := filter vcr_store_stepb code.
Definition vcr_readonly_check {A} (check:vcr_check A) :=
  forall code result rest,check code=Some (result,rest) -> vcr_stores code=vcr_stores rest.

Lemma vcr_readonly_return : forall A (value:A),vcr_readonly_check (vcr_return value).
Proof. intros A value code result rest Checked. now injection Checked as _ <-. Qed.

Lemma vcr_readonly_bind : forall A B (first:vcr_check A) (next:A->vcr_check B),
  vcr_readonly_check first -> (forall value,vcr_readonly_check (next value)) ->
  vcr_readonly_check (vcr_bind first next).
Proof.
  intros A B first next First Next code result rest Checked. unfold vcr_bind in Checked.
  destruct (first code) as [[value following]|] eqn:Head;[|discriminate].
  now rewrite (First _ _ _ Head),(Next _ _ _ _ Checked).
Qed.

Lemma vcr_traverse_store_trace : forall (A B C:Type) (check:A->vcr_check B)
    (interpret:A->C->Prop) (relate:structured_instruction->C->Prop) program input words code results rest,
  (forall source local result tail expected,
    (exists prefix,program=prefix++local) -> check source local=Some (result,tail) -> interpret source expected ->
    (exists used,local=used++tail) /\
    exists instruction,vcr_stores local=instruction::vcr_stores tail /\ relate instruction expected) ->
  (exists prefix,program=prefix++code) -> Forall2 interpret input words ->
  vcr_traverse check input code=Some (results,rest) ->
  exists stores,vcr_stores code=stores++vcr_stores rest /\ Forall2 relate stores words.
Proof.
  intros A B C check interpret relate program input words code results rest Step Prefix Values.
  revert code results rest Prefix. induction Values as [|head expected tail words Head Tail IH];
    intros code results rest Prefix Checked.
  - cbn [vcr_traverse vcr_return] in Checked. injection Checked as <- <-. exists []. now split;[|constructor].
  - cbn [vcr_traverse] in Checked. unfold vcr_bind in Checked.
    destruct (check head code) as [[result following]|] eqn:First;[|discriminate].
    destruct (vcr_traverse check tail following) as [[others after]|] eqn:Next;[|discriminate].
    injection Checked as <- <-.
    destruct (Step head code result following expected Prefix First Head) as [Consumed [instruction [At Word]]].
    destruct (IH following others after (vcr_program_suffix _ _ _ Prefix Consumed) Next) as [stores [Remaining Related]].
    exists (instruction::stores). split;[now rewrite At,Remaining|now constructor].
Qed.

Lemma vcr_readonly_instruction : forall template,
  (forall id,readonly_primitiveb (template id)=true) -> vcr_readonly_check (vcr_instruction template).
Proof.
  intros template Pure code result rest Checked. apply vcr_instruction_checked in Checked as (head & -> & Id & Normalized).
  unfold vcr_stores;cbn [filter]. destruct head;try reflexivity.
  cbn [vcr_normalize_step] in Normalized. injection Normalized as Same. specialize (Pure result). rewrite <-Same in Pure. discriminate.
Qed.

Lemma vcr_readonly_const : forall root predicate,vcr_readonly_check (vcr_const root predicate).
Proof.
  intros root predicate code result rest Checked. unfold vcr_const in Checked.
  destruct (find predicate root);[|discriminate]. now injection Checked as _ <-.
Qed.

Lemma vcr_readonly_traverse : forall A B (check:A->vcr_check B) source,
  (forall value,vcr_readonly_check (check value)) -> vcr_readonly_check (vcr_traverse check source).
Proof.
  intros A B check source Readonly. induction source as [|head tail IH].
  - apply vcr_readonly_return.
  - cbn [vcr_traverse]. apply vcr_readonly_bind;[apply Readonly|].
    intro value. apply vcr_readonly_bind;[exact IH|intros;apply vcr_readonly_return].
Qed.

Ltac vcr_check_readonly :=
  first [apply vcr_readonly_return|apply vcr_readonly_const|apply vcr_readonly_instruction;reflexivity].

Lemma vcr_readonly_choose : forall condition input,vcr_readonly_check (vcr_choose_pairs condition input).
Proof.
  intros condition. fix IH 1. intros [|a [|b tail]].
  - apply vcr_readonly_return.
  - intros code result rest Checked. discriminate.
  - cbn [vcr_choose_pairs]. apply vcr_readonly_bind;[vcr_check_readonly|].
    intro value. apply vcr_readonly_bind;[apply IH|intros;apply vcr_readonly_return].
Qed.

Lemma vcr_readonly_reduce : forall levels combine input,
  (forall a b,vcr_readonly_check (combine a b)) -> vcr_readonly_check (vcr_reduce levels combine input).
Proof.
  induction levels as [|levels IH];intros combine input Combine.
  - destruct input as [|head [|other tail]];try (intros code result rest Checked;discriminate).
    apply vcr_readonly_return.
  - cbn [vcr_reduce]. apply vcr_readonly_bind.
    + apply vcr_readonly_traverse. intros [a b]. apply Combine.
    + intros next. now apply IH.
Qed.

Lemma vcr_readonly_ix_const : forall root op left value,vcr_readonly_check (vcr_ix_const root op left value).
Proof. intros. apply vcr_readonly_bind;[vcr_check_readonly|intros;vcr_check_readonly]. Qed.

Lemma vcr_readonly_axis : forall root coord,vcr_readonly_check (vcr_axis root coord).
Proof.
  intros. unfold vcr_axis.
  repeat (apply vcr_readonly_bind;[first [apply vcr_readonly_ix_const|vcr_check_readonly]|intro]).
  apply vcr_readonly_return.
Qed.

Lemma vcr_readonly_addresses : forall root batch pixel,vcr_readonly_check (vcr_addresses root batch pixel).
Proof.
  intros. unfold vcr_addresses.
  repeat (apply vcr_readonly_bind;[first [apply vcr_readonly_ix_const|apply vcr_readonly_axis|vcr_check_readonly]|intro]).
  apply vcr_readonly_return.
Qed.

Lemma vcr_readonly_logit : forall root phases bias packed w h d channel,
  vcr_readonly_check (vcr_channel_logit root phases bias packed w h d channel).
Proof.
  intros. unfold vcr_channel_logit.
  apply vcr_readonly_bind;[vcr_check_readonly|intro constant].
  apply vcr_readonly_bind;[vcr_check_readonly|intro index].
  apply vcr_readonly_bind;[apply vcr_readonly_traverse;intro;vcr_check_readonly|intro choices].
  apply vcr_readonly_bind;[apply vcr_readonly_choose|intro widths].
  apply vcr_readonly_bind;[apply vcr_readonly_choose|intro heights].
  apply vcr_readonly_bind;[apply vcr_readonly_choose|intro depths].
  destruct depths as [|chosen [|unexpected other]];try (intros code result rest Checked;discriminate).
  apply vcr_readonly_bind;[vcr_check_readonly|intros;vcr_check_readonly].
Qed.

Lemma vcr_readonly_max : forall left right,vcr_readonly_check (vcr_max left right).
Proof. intros. apply vcr_readonly_bind;[vcr_check_readonly|intro;vcr_check_readonly]. Qed.

Lemma vcr_readonly_shift : forall maximum word,vcr_readonly_check (vcr_shift_term maximum word).
Proof. intros. apply vcr_readonly_bind;[vcr_check_readonly|intro;vcr_check_readonly]. Qed.

Lemma vcr_readonly_activation : forall root denominator term,vcr_readonly_check (vcr_channel_activation root denominator term).
Proof.
  intros. unfold vcr_channel_activation.
  repeat (apply vcr_readonly_bind;[vcr_check_readonly|intro]). vcr_check_readonly.
Qed.

Lemma vcr_normalize_store : forall step output address data,
  vcr_normalize_step step=Some (StoreInstruction output data [address]) ->
  step=StoreInstruction output data [address].
Proof.
  intros step output address data Normalized. destruct step;cbn [vcr_normalize_step] in Normalized;
    try discriminate;try congruence.
  destruct (strip_empty_overflow_operation operation);discriminate.
Qed.

Lemma vcr_channel_store_locations : forall root output outside denominator channel term code rest,
  vcr_channel_store root output outside denominator channel term code=Some (tt,rest) ->
  exists address data,vcr_stores code=StoreInstruction output data [address]::vcr_stores rest.
Proof.
  intros root output outside denominator channel term code rest Checked.
  unfold vcr_channel_store,vcr_store,vcr_bind in Checked.
  destruct (vcr_channel_activation root denominator term code) as [[data tail]|] eqn:Activate;[|discriminate].
  destruct (vcr_ix_const root Add outside (Z.of_nat channel*131072)%Z tail)
    as [[address write]|] eqn:Address;[|discriminate].
  destruct (vcr_instruction (fun _=>StoreInstruction output data [address]) write) as [[id remaining]|] eqn:Store;[|discriminate].
  cbn [vcr_return] in Checked. injection Checked as <-.
  apply vcr_instruction_checked in Store as (head & -> & _ & Normalized).
  apply vcr_normalize_store in Normalized as ->.
  exists address,data. rewrite (vcr_readonly_activation _ _ _ _ _ _ Activate),(vcr_readonly_ix_const _ _ _ _ _ _ _ Address).
  reflexivity.
Qed.
