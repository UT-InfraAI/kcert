(** * Source-derived FP16 operands and an ordered FP32 dot step.
    The prefix computes the operands, including any dequantization. The tail
    preserves the source operand order and nearest-even scalar operations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR FloatingOps FloatingCompute.
From Kcert.Analyses Require Import execution.StructuredEquality execution.RegionComparison readonly.ReadonlyRegion.
Import ListNotations.

Record half_dot_tail := {
  half_dot_carry:nat;
  half_dot_left:nat;
  half_dot_right:nat;
  half_dot_left_extended:nat;
  half_dot_right_extended:nat;
  half_dot_product:nat;
  half_dot_next:nat;
  half_dot_multiply_operands:list nat;
  half_dot_add_operands:list nat
}.
Definition half_dot_tail_instructions tail := [
  FloatingInstruction (half_dot_left_extended tail) FloatExtend [half_dot_left tail];
  FloatingInstruction (half_dot_right_extended tail) FloatExtend [half_dot_right tail];
  FloatingInstruction (half_dot_product tail) (FloatBinary Binary32 NearestEven ComputeMultiply)
    (half_dot_multiply_operands tail);
  FloatingInstruction (half_dot_next tail) (FloatBinary Binary32 NearestEven ComputeAdd)
    (half_dot_add_operands tail)].
Definition half_dot_tail_region tail := fold_right RegionDo
  (RegionEnd YieldExit [half_dot_next tail]) (half_dot_tail_instructions tail).
Definition half_dot_pairb left right operands :=
  nat_list_eqb operands [left;right] || nat_list_eqb operands [right;left].
Theorem half_dot_pairb_spec : forall left right operands,
  half_dot_pairb left right operands=true <->
  operands=[left;right] \/ operands=[right;left].
Proof. intros;unfold half_dot_pairb;rewrite Bool.orb_true_iff,!nat_list_eqb_spec;reflexivity. Qed.

Definition half_dot_separatedb tail :=
  forallb (fun result=>negb (existsb (Nat.eqb result)
    [half_dot_carry tail;half_dot_left tail;half_dot_right tail]))
    [half_dot_left_extended tail;half_dot_right_extended tail;half_dot_product tail;half_dot_next tail].
Definition half_dot_tail_check tail :=
  half_dot_pairb (half_dot_left_extended tail) (half_dot_right_extended tail) (half_dot_multiply_operands tail) &&
  half_dot_pairb (half_dot_carry tail) (half_dot_product tail) (half_dot_add_operands tail) &&
  half_dot_separatedb tail.
Theorem half_dot_separated : forall tail result input,
  half_dot_separatedb tail=true ->
  In result [half_dot_left_extended tail;half_dot_right_extended tail;half_dot_product tail;half_dot_next tail] ->
  In input [half_dot_carry tail;half_dot_left tail;half_dot_right tail] -> result<>input.
Proof.
  intros tail result input H Hr Hi E;subst input.
  apply forallb_forall with (x:=result) in H;[|exact Hr].
  apply Bool.negb_true_iff in H.
  assert (He:existsb (Nat.eqb result) [half_dot_carry tail;half_dot_left tail;half_dot_right tail]=true).
  { apply existsb_exists;exists result;split;[exact Hi|apply Nat.eqb_refl]. }
  rewrite He in H;discriminate.
Qed.

(** The structural comparison checks the operation formats, rounding modes,
    terminator, and every identifier. The parser supplies only a candidate. *)
Definition parse_half_dot_tail carry body := match body with
  | RegionDo (FloatingInstruction left_extended _ [lhs])
    (RegionDo (FloatingInstruction right_extended _ [rhs])
    (RegionDo (FloatingInstruction product _ multiply_operands)
    (RegionDo (FloatingInstruction next _ add_operands) (RegionEnd _ _))))=>
      Some {|half_dot_carry:=carry;half_dot_left:=lhs;half_dot_right:=rhs;
        half_dot_left_extended:=left_extended;half_dot_right_extended:=right_extended;
        half_dot_product:=product;half_dot_next:=next;
        half_dot_multiply_operands:=multiply_operands;half_dot_add_operands:=add_operands|}
  | _=>None end.
Definition describe_half_dot_tail carry body := match parse_half_dot_tail carry body with
  | Some tail=>if structured_region_equalb body (half_dot_tail_region tail) && half_dot_tail_check tail
      then Some tail else None
  | None=>None end.
Theorem describe_half_dot_tail_checked : forall carry body tail,
  describe_half_dot_tail carry body=Some tail ->
  body=half_dot_tail_region tail /\ half_dot_tail_check tail=true /\ half_dot_carry tail=carry.
Proof.
  intros carry body tail H;unfold describe_half_dot_tail in H.
  destruct (parse_half_dot_tail carry body) as [candidate|] eqn:Ep;[|discriminate].
  destruct (structured_region_equalb body (half_dot_tail_region candidate) && half_dot_tail_check candidate) eqn:Ec;[|discriminate].
  inversion H;subst candidate;apply Bool.andb_true_iff in Ec as [Er Et].
  split;[apply structured_region_equalb_spec;exact Er|];split;[exact Et|].
  unfold parse_half_dot_tail in Ep.
  repeat match type of Ep with
    | context [match ?x with _=>_ end]=>destruct x
    end;try discriminate;inversion Ep;reflexivity.
Qed.

Definition half_dot_prefix_ids instruction : option (list nat) := match instruction with
  | ScalarInstruction result _ operands | FloatingInstruction result _ operands=>Some (result::operands)
  | LoadInstruction result view indices=>Some (result::view::indices)
  | _=>None end.
Definition half_dot_prefix_instructionb carry instruction := match half_dot_prefix_ids instruction with
  | Some ids=>negb (existsb (Nat.eqb carry) ids) | None=>false end.
Theorem half_dot_prefix_readonly : forall carry instruction,
  half_dot_prefix_instructionb carry instruction=true -> readonly_primitiveb instruction=true.
Proof. intros carry [];cbn;intros H;try discriminate;reflexivity. Qed.
Theorem half_dot_prefix_excludes_carry : forall carry instruction ids,
  half_dot_prefix_instructionb carry instruction=true -> half_dot_prefix_ids instruction=Some ids -> ~In carry ids.
Proof.
  intros carry instruction ids H Ei Hin;unfold half_dot_prefix_instructionb in H;rewrite Ei in H.
  apply Bool.negb_true_iff in H.
  assert (He:existsb (Nat.eqb carry) ids=true).
  { apply existsb_exists;exists carry;split;[exact Hin|apply Nat.eqb_refl]. }
  rewrite He in H;discriminate.
Qed.
Record half_dot_form := {half_dot_prefix:list structured_instruction;half_dot_suffix:half_dot_tail}.
Definition half_dot_form_region form := fold_right RegionDo
  (half_dot_tail_region (half_dot_suffix form)) (half_dot_prefix form).
Fixpoint describe_half_dot_body carry body :=
  match describe_half_dot_tail carry body with
  | Some tail=>Some {|half_dot_prefix:=[];half_dot_suffix:=tail|}
  | None=>match body with
      | RegionDo instruction following=>if half_dot_prefix_instructionb carry instruction then
          match describe_half_dot_body carry following with
          | Some form=>Some {|half_dot_prefix:=instruction::half_dot_prefix form;half_dot_suffix:=half_dot_suffix form|}
          | None=>None end else None
      | _=>None end end.
Theorem describe_half_dot_body_checked : forall body carry form,
  describe_half_dot_body carry body=Some form ->
  body=half_dot_form_region form /\ half_dot_tail_check (half_dot_suffix form)=true /\
  half_dot_carry (half_dot_suffix form)=carry /\
  forallb (half_dot_prefix_instructionb carry) (half_dot_prefix form)=true.
Proof.
  induction body as [kind ids|instruction following IH];intros carry form H;
    cbn [describe_half_dot_body] in H;
    destruct (describe_half_dot_tail carry _) as [tail|] eqn:Et.
  all:try (inversion H;subst form;destruct (describe_half_dot_tail_checked _ _ _ Et) as [Eb [Ec Ecarry]];
  cbn [half_dot_form_region half_dot_prefix half_dot_suffix fold_right forallb];repeat split;try assumption;reflexivity).
  destruct (half_dot_prefix_instructionb carry instruction) eqn:Ep;[|discriminate].
  destruct (describe_half_dot_body carry following) as [rest|] eqn:Er;[|discriminate].
  inversion H;subst form;destruct (IH _ _ Er) as [Eb [Ec [Ecarry Eprefix]]].
  cbn [half_dot_form_region half_dot_prefix half_dot_suffix forallb];rewrite Ep,Eprefix.
  split;[unfold half_dot_form_region in Eb;rewrite Eb;reflexivity|];auto.
Qed.
Theorem described_half_dot_prefix_readonly : forall body carry form,
  describe_half_dot_body carry body=Some form -> forallb readonly_primitiveb (half_dot_prefix form)=true.
Proof.
  intros body carry form H;destruct (describe_half_dot_body_checked _ _ _ H) as [_ [_ [_ Hp]]].
  apply forallb_forall;intros instruction Hin;apply half_dot_prefix_readonly with (carry:=carry).
  apply forallb_forall with (x:=instruction) in Hp;assumption.
Qed.
