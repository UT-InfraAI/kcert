(** * Unit-stride parameter views for [loop.map_group_pipeline] (#1639, STATUS step 3a).
    [GroupRedirect]'s [DupLayouts] needs every kept intermediate [T] (a stage parameter) bound to a unit-stride
    rank-one view. The pass checks the parameter's declared type ([gp_unit_strideb]): a rank-one memref type whose
    stride is the literal [1], or an identity (row-major) layout of rank one. Every argument that passes the
    runtime type check of that type ([runtime_binding_check], part of [input_contract_valid]) then has a
    descriptor with strides [[1]] ([gp_unit_stride_environment]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory.
From Kcert.Spec.machine Require Import Memref RankedLayout KernelArguments.
From Kcert.Forms.loop_map_group_pipeline Require Import Contract.
Import ListNotations.
Open Scope Z_scope.

Definition gp_unit_constraintb (c:memref_constraints) : bool :=
  match constraint_strides c with
  | [Some s] => Z.eqb s 1
  | [None] => constraint_identity c
  | _ => false end.

Definition gp_unit_typeb (ty:runtime_type) : bool :=
  match ty with
  | MemrefType c | FloatingMemrefType _ c => gp_unit_constraintb c
  | _ => false end.

Lemma gp_unit_cast : forall iw d c result, eval_memref_cast iw d c = Returned result -> gp_unit_constraintb c = true ->
  view_strides d = [1].
Proof.
  intros iw d c result Cast U.
  destruct (memref_cast_type_guarantee _ _ _ _ Cast) as [-> [_ [_ [_ [_ [Ext [Str Row]]]]]]].
  unfold gp_unit_constraintb in U.
  pose proof (Forall2_length Str) as L1.
  destruct (constraint_strides c) as [|[s|] [|? ?]] eqn:Cs; try discriminate.
  - apply Z.eqb_eq in U; subst s.
    destruct (view_strides d) as [|x [|y l]] eqn:Vs; cbn in L1; try discriminate.
    inversion Str as [|x' y' xs ys K Rest]; subst; cbn in K; subst; reflexivity.
  - destruct (Row U) as [_ Rs].
    rewrite Rs, row_major_strides_length in L1; rewrite Rs.
    destruct (view_extents d) as [|n [|? ?]]; cbn in L1 |- *; try discriminate; reflexivity.
Qed.

Lemma gp_unit_binding : forall iw ty b, runtime_binding_check iw ty b = true -> gp_unit_typeb ty = true ->
  exists dv, runtime_view_layout b = Some dv /\ view_strides dv = [1].
Proof.
  intros iw ty b Check U.
  destruct ty as [s|c|f|f c]; cbn in U; try discriminate;
  destruct b as [v|d|v|f' d]; cbn in Check; try discriminate.
  - destruct (eval_memref_cast iw d c) as [res|x| |x|x] eqn:Cast; try discriminate.
    exists d; split; [reflexivity|exact (gp_unit_cast _ _ _ _ Cast U)].
  - destruct (eval_memref_cast iw d c) as [res|x| |x|x] eqn:Cast; rewrite ?andb_false_r in Check; try discriminate.
    exists d; split; [reflexivity|exact (gp_unit_cast _ _ _ _ Cast U)].
Qed.

Definition gp_unit_strideb (params:list (nat * runtime_type)) (v:nat) : bool :=
  match gp_position params v with
  | Some p => match nth_error params p with Some (_, ty) => gp_unit_typeb ty | None => false end
  | None => false end.

Lemma forall2_nth : forall (A B:Type) (P:A -> B -> Prop) l1 l2 p x y, Forall2 P l1 l2 ->
  nth_error l1 p = Some x -> nth_error l2 p = Some y -> P x y.
Proof.
  intros A B P l1 l2 p; revert l1 l2; induction p as [|p IH]; intros l1 l2 x y Fa E1 E2;
  destruct Fa as [|a b l1' l2' Pab Rest]; try discriminate; cbn in E1, E2.
  - injection E1 as <-; injection E2 as <-; exact Pab.
  - exact (IH _ _ _ _ Rest E1 E2).
Qed.

(** A parameter whose declared type passes [gp_unit_strideb] is bound, in the argument environment of every
    well-typed invocation, to a unit-stride view. *)
Theorem gp_unit_stride_environment : forall iw params values arguments v b,
  runtime_arguments_valid iw (map snd params) values ->
  attach_arguments params values = Returned arguments -> gp_unit_strideb params v = true ->
  argument_environment arguments v = Some b ->
  exists dv, runtime_view_layout b = Some dv /\ view_strides dv = [1].
Proof.
  intros iw params values arguments v b Valid Attach U Env; unfold gp_unit_strideb in U.
  destruct (gp_position params v) as [p|] eqn:Pos; [|discriminate].
  destruct (nth_error params p) as [[id ty]|] eqn:Np; [|discriminate].
  rewrite (gp_argument_lookup _ _ _ _ _ Attach Pos) in Env.
  assert (Nt : nth_error (map snd params) p = Some ty) by (rewrite nth_error_map, Np; reflexivity).
  exact (gp_unit_binding iw ty b (forall2_nth _ _ _ _ _ _ _ _ Valid Nt Env) U).
Qed.
