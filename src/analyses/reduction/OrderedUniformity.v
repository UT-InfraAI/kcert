(** Symbolic root expressions keep caller and block values opaque. Substituting
    the physical thread index can prove equality without a caller witness. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup.
From Kcert.Analyses.execution Require Import RegionComparison.
Import ListNotations.
Open Scope nat_scope.
Inductive ordered_root_expr :=
 | OrderedUniformValue (identity:nat)
 | OrderedPhysicalThread
 | OrderedRootLiteral (value:scalar_value)
 | OrderedRootApply0 (operation:scalar_operation)
 | OrderedRootApply1 (operation:scalar_operation) (first:ordered_root_expr)
 | OrderedRootApply2 (operation:scalar_operation) (first second:ordered_root_expr)
 | OrderedRootApply3 (operation:scalar_operation) (first second third:ordered_root_expr).
Definition ordered_root_expr_eq_dec:forall a b:ordered_root_expr,{a=b}+{a<>b}.
Proof. kdec. Defined.
Definition ordered_root_expr_eqb a b:=if ordered_root_expr_eq_dec a b then true else false.
Fixpoint ordered_root_eval (uniform:nat->option scalar_value) physical expression:=match expression with
 |OrderedUniformValue id=>match uniform id with Some value=>Returned value|None=>Unsupported "missing uniform value" end
 |OrderedPhysicalThread=>Returned(make_bits Index64 Index(Z.of_nat physical))
 |OrderedRootLiteral value=>Returned value
 |OrderedRootApply0 operation=>eval_scalar Index64 operation []
 |OrderedRootApply1 operation first=>bind_execution(ordered_root_eval uniform physical first)
   (fun value=>eval_scalar Index64 operation[value])
 |OrderedRootApply2 operation first second=>bind_execution(ordered_root_eval uniform physical first)
   (fun one=>bind_execution(ordered_root_eval uniform physical second)(fun two=>eval_scalar Index64 operation[one;two]))
 |OrderedRootApply3 operation first second third=>bind_execution(ordered_root_eval uniform physical first)
   (fun one=>bind_execution(ordered_root_eval uniform physical second)(fun two=>
   bind_execution(ordered_root_eval uniform physical third)(fun three=>eval_scalar Index64 operation[one;two;three])))
 end.
Definition ordered_fold0 operation:=match eval_scalar Index64 operation[] with
 |Returned value=>OrderedRootLiteral value|_=>OrderedRootApply0 operation end.
Definition ordered_fold1 operation first:=match first with
 |OrderedRootLiteral one=>match eval_scalar Index64 operation[one]with
  |Returned value=>OrderedRootLiteral value|_=>OrderedRootApply1 operation first end
 |_=>OrderedRootApply1 operation first end.
Definition ordered_fold2 operation first second:=match first,second with
 |OrderedRootLiteral one,OrderedRootLiteral two=>match eval_scalar Index64 operation[one;two]with
  |Returned value=>OrderedRootLiteral value|_=>OrderedRootApply2 operation first second end
 |_,_=>OrderedRootApply2 operation first second end.
Definition ordered_fold3 operation first second third:=match first,second,third with
 |OrderedRootLiteral one,OrderedRootLiteral two,OrderedRootLiteral three=>
  match eval_scalar Index64 operation[one;two;three]with
  |Returned value=>OrderedRootLiteral value|_=>OrderedRootApply3 operation first second third end
 |_,_,_=>OrderedRootApply3 operation first second third end.
Fixpoint ordered_root_normalize physical expression:=match expression with
 |OrderedUniformValue id=>OrderedUniformValue id
 |OrderedPhysicalThread=>OrderedRootLiteral(make_bits Index64 Index(Z.of_nat physical))
 |OrderedRootLiteral value=>OrderedRootLiteral value
 |OrderedRootApply0 operation=>ordered_fold0 operation
 |OrderedRootApply1 operation first=>ordered_fold1 operation(ordered_root_normalize physical first)
 |OrderedRootApply2 operation first second=>ordered_fold2 operation
   (ordered_root_normalize physical first)(ordered_root_normalize physical second)
 |OrderedRootApply3 operation first second third=>ordered_fold3 operation
   (ordered_root_normalize physical first)(ordered_root_normalize physical second)(ordered_root_normalize physical third)
 end.
Definition ordered_root_uniformb layout expression:=forallb(fun physical=>ordered_root_expr_eqb
 (ordered_root_normalize physical expression)
 (ordered_root_normalize(physical mod ordered_output_groups layout)expression))subgroup_members.
Definition ordered_root_leaderb layout expression:=forallb(fun physical=>ordered_root_expr_eqb
 (ordered_root_normalize physical expression)
 (OrderedRootLiteral(make_bits Index64(Integer W1)(if Nat.ltb physical(ordered_output_groups layout)then 1 else 0))))
 (seq 0(32*ordered_output_groups layout)).
Definition ordered_root_rowb layout expression:=forallb(fun physical=>ordered_root_expr_eqb
 (ordered_root_normalize physical expression)
 (OrderedRootLiteral(make_bits Index64 Index(Z.of_nat(physical mod ordered_output_groups layout)))))
 (seq 0(32*ordered_output_groups layout)).
Lemma ordered_root_expr_eqb_exact : forall a b,ordered_root_expr_eqb a b=true <->a=b.
Proof. intros;unfold ordered_root_expr_eqb;destruct(ordered_root_expr_eq_dec a b);split;congruence. Qed.
Lemma ordered_fold0_sound : forall uniform physical operation,
 ordered_root_eval uniform physical(ordered_fold0 operation)=ordered_root_eval uniform physical(OrderedRootApply0 operation).
Proof. intros;unfold ordered_fold0;destruct(eval_scalar Index64 operation[])eqn:Result;cbn[ordered_root_eval];try rewrite Result;reflexivity. Qed.
Lemma ordered_fold1_sound : forall uniform physical operation first,
 ordered_root_eval uniform physical(ordered_fold1 operation first)=ordered_root_eval uniform physical(OrderedRootApply1 operation first).
Proof. intros;destruct first;cbn[ordered_fold1];try reflexivity;destruct(eval_scalar Index64 operation[value])eqn:Result;cbn[ordered_root_eval bind_execution];try rewrite Result;reflexivity. Qed.
Lemma ordered_fold2_sound : forall uniform physical operation first second,
 ordered_root_eval uniform physical(ordered_fold2 operation first second)=ordered_root_eval uniform physical(OrderedRootApply2 operation first second).
Proof.
 intros;destruct first;cbn[ordered_fold2];try reflexivity;destruct second;cbn[ordered_fold2];try reflexivity;
 destruct(eval_scalar Index64 operation[value;value0])eqn:Result;cbn[ordered_root_eval bind_execution];try rewrite Result;reflexivity.
Qed.
Lemma ordered_fold3_sound : forall uniform physical operation first second third,
 ordered_root_eval uniform physical(ordered_fold3 operation first second third)=ordered_root_eval uniform physical(OrderedRootApply3 operation first second third).
Proof.
 intros;destruct first;cbn[ordered_fold3];try reflexivity;destruct second;cbn[ordered_fold3];try reflexivity;
 destruct third;cbn[ordered_fold3];try reflexivity;
 destruct(eval_scalar Index64 operation[value;value0;value1])eqn:Result;
 cbn[ordered_root_eval bind_execution];try rewrite Result;reflexivity.
Qed.
Theorem ordered_root_normalize_sound : forall expression uniform physical evaluation,
 ordered_root_eval uniform evaluation(ordered_root_normalize physical expression)=ordered_root_eval uniform physical expression.
Proof.
 induction expression;intros uniform physical evaluation;cbn[ordered_root_normalize];try reflexivity.
 - rewrite ordered_fold0_sound;reflexivity.
 - rewrite ordered_fold1_sound;cbn[ordered_root_eval];rewrite IHexpression;reflexivity.
 - rewrite ordered_fold2_sound;cbn[ordered_root_eval];rewrite IHexpression1,IHexpression2;reflexivity.
 - rewrite ordered_fold3_sound;cbn[ordered_root_eval];rewrite IHexpression1,IHexpression2,IHexpression3;reflexivity.
Qed.

Theorem ordered_root_uniform_sound : forall layout expression uniform physical,
 physical<32 ->ordered_root_uniformb layout expression=true ->
 ordered_root_eval uniform physical expression=
 ordered_root_eval uniform(physical mod ordered_output_groups layout)expression.
Proof.
 intros layout expression uniform physical Bound Checked.
 unfold ordered_root_uniformb in Checked;rewrite forallb_forall in Checked.
 specialize(Checked physical);assert(Member:In physical subgroup_members).
 { unfold subgroup_members;apply in_seq;lia. }
 specialize(Checked Member);apply ordered_root_expr_eqb_exact in Checked.
 rewrite<-(ordered_root_normalize_sound expression uniform physical 0).
 rewrite Checked;apply ordered_root_normalize_sound.
Qed.
Theorem ordered_root_leader_sound : forall layout expression uniform physical,
 physical<32*ordered_output_groups layout ->ordered_root_leaderb layout expression=true ->
 ordered_root_eval uniform physical expression=Returned(make_bits Index64(Integer W1)
  (if Nat.ltb physical(ordered_output_groups layout)then 1 else 0)).
Proof.
 intros layout expression uniform physical Bound Checked.
 unfold ordered_root_leaderb in Checked;rewrite forallb_forall in Checked.
 specialize(Checked physical);assert(Member:In physical(seq 0(32*ordered_output_groups layout)))by(apply in_seq;lia).
 specialize(Checked Member);apply ordered_root_expr_eqb_exact in Checked.
 rewrite<-(ordered_root_normalize_sound expression uniform physical 0);rewrite Checked;reflexivity.
Qed.
Theorem ordered_root_row_sound : forall layout expression uniform physical,
 physical<32*ordered_output_groups layout ->ordered_root_rowb layout expression=true ->
 ordered_root_eval uniform physical expression=Returned(make_bits Index64 Index
  (Z.of_nat(physical mod ordered_output_groups layout))).
Proof.
 intros layout expression uniform physical Bound Checked.
 unfold ordered_root_rowb in Checked;rewrite forallb_forall in Checked.
 specialize(Checked physical);assert(Member:In physical(seq 0(32*ordered_output_groups layout)))by(apply in_seq;lia).
 specialize(Checked Member);apply ordered_root_expr_eqb_exact in Checked.
 rewrite<-(ordered_root_normalize_sound expression uniform physical 0);rewrite Checked;reflexivity.
Qed.
(** A block of [block] physical threads, possibly carrying several
    coarsened participants each: exactly the first [groups] threads lead. *)
Definition ordered_root_block_leaderb layout block expression:=forallb(fun physical=>ordered_root_expr_eqb
 (ordered_root_normalize physical expression)
 (OrderedRootLiteral(make_bits Index64(Integer W1)(if Nat.ltb physical(ordered_output_groups layout)then 1 else 0))))
 (seq 0 block).
Theorem ordered_root_block_leader_sound : forall layout block expression uniform physical,
 physical<block ->ordered_root_block_leaderb layout block expression=true ->
 ordered_root_eval uniform physical expression=Returned(make_bits Index64(Integer W1)
  (if Nat.ltb physical(ordered_output_groups layout)then 1 else 0)).
Proof.
 intros layout block expression uniform physical Bound Checked.
 unfold ordered_root_block_leaderb in Checked;rewrite forallb_forall in Checked.
 specialize(Checked physical);assert(Member:In physical(seq 0 block))by(apply in_seq;lia).
 specialize(Checked Member);apply ordered_root_expr_eqb_exact in Checked.
 rewrite<-(ordered_root_normalize_sound expression uniform physical 0);rewrite Checked;reflexivity.
Qed.
Print Assumptions ordered_root_uniform_sound.
Print Assumptions ordered_root_leader_sound.
Print Assumptions ordered_root_row_sound.
