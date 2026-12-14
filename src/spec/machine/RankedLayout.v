(** * Row-major ranked layout constraints
    Dynamic identity layouts retain their dependence on actual extents. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
Import ListNotations.
Open Scope Z_scope.
Fixpoint extent_product (extents:list Z) : Z :=
  match extents with []=>1 | extent::rest=>extent*extent_product rest end.
Fixpoint row_major_strides (extents:list Z) : list Z :=
  match extents with []=>[] | _::rest=>extent_product rest::row_major_strides rest end.
Fixpoint z_list_eqb (a b:list Z) : bool :=
  match a,b with [],[]=>true | x::xs,y::ys=>Z.eqb x y && z_list_eqb xs ys | _,_=>false end.
Lemma z_list_eqb_spec : forall a b,z_list_eqb a b=true <-> a=b.
Proof.
  induction a as [|x xs IH];intros [|y ys];cbn;try (split;intros H;discriminate).
  - tauto.
  - rewrite Bool.andb_true_iff,Z.eqb_eq,IH. split;[intros [-> ->];reflexivity|intros H;inversion H;auto].
Qed.
Definition row_major_layout offset extents strides : Prop := offset=0 /\ strides=row_major_strides extents.
Definition row_major_layout_check offset extents strides : bool := Z.eqb offset 0 && z_list_eqb strides (row_major_strides extents).
Lemma row_major_layout_check_spec : forall offset extents strides,
  row_major_layout_check offset extents strides=true <-> row_major_layout offset extents strides.
Proof. intros;unfold row_major_layout_check,row_major_layout;rewrite Bool.andb_true_iff,Z.eqb_eq,z_list_eqb_spec;tauto. Qed.
Lemma row_major_strides_length : forall extents,length (row_major_strides extents)=length extents.
Proof. induction extents;cbn;congruence. Qed.
Lemma extent_product_positive : forall extents,Forall (fun extent=>0<extent) extents -> 0<extent_product extents.
Proof. intros extents H;induction H;cbn;nia. Qed.
Lemma row_major_strides_positive : forall extents,Forall (fun extent=>0<extent) extents -> Forall (fun stride=>0<stride) (row_major_strides extents).
Proof. intros extents H;induction H;cbn;constructor;[apply extent_product_positive;assumption|assumption]. Qed.
Fixpoint row_major_offset indices extents : Z :=
  match indices,extents with i::is,_::es=>i*extent_product es+row_major_offset is es | _,_=>0 end.
Theorem row_major_offset_bounds : forall indices extents,
  Forall (fun extent=>0<extent) extents -> Forall2 (fun index extent=>0<=index<extent) indices extents ->
  0<=row_major_offset indices extents<extent_product extents.
Proof.
  intros indices extents Hp Hb;induction Hb;cbn.
  - lia.
  - inversion Hp;subst. pose proof (extent_product_positive _ H3) as Hprod.
    specialize (IHHb H3). nia.
Qed.
Theorem row_major_offset_injective : forall indices other extents,
  Forall (fun extent=>0<extent) extents ->
  Forall2 (fun index extent=>0<=index<extent) indices extents ->
  Forall2 (fun index extent=>0<=index<extent) other extents ->
  row_major_offset indices extents=row_major_offset other extents -> indices=other.
Proof.
  intros indices other extents Hp Hb;revert other.
  induction Hb;intros other Hother E.
  - inversion Hother;reflexivity.
  - inversion Hp;subst. inversion Hother;subst. cbn in E.
    pose proof (extent_product_positive _ H3) as Hprod.
    pose proof (row_major_offset_bounds _ _ H3 Hb) as Hr.
    pose proof (row_major_offset_bounds _ _ H3 H6) as Hs.
    assert (Ex:x=x0) by nia. subst x0.
    f_equal. apply IHHb;[exact H3|exact H6|nia].
Qed.
Fixpoint optional_extent_product (extents:list (option Z)) : option Z :=
  match extents with []=>Some 1 | Some x::rest=>match optional_extent_product rest with Some y=>Some (x*y) | None=>None end | None::_=>None end.
Fixpoint partial_row_major_strides (extents:list (option Z)) : list (option Z) :=
  match extents with []=>[] | _::rest=>optional_extent_product rest::partial_row_major_strides rest end.
Lemma partial_row_major_strides_length : forall extents,length (partial_row_major_strides extents)=length extents.
Proof. induction extents;cbn;congruence. Qed.
Lemma optional_extent_product_exact : forall extents,
  optional_extent_product (map (@Some Z) extents)=Some (extent_product extents).
Proof. induction extents;cbn;[reflexivity|rewrite IHextents;reflexivity]. Qed.
Lemma partial_row_major_strides_exact : forall extents,
  partial_row_major_strides (map (@Some Z) extents)=map (@Some Z) (row_major_strides extents).
Proof. induction extents;cbn;[reflexivity|rewrite optional_extent_product_exact,IHextents;reflexivity]. Qed.
Definition known_dimension (actual:Z) (constraint:option Z) : Prop :=
  match constraint with None=>True | Some known=>actual=known end.
Lemma optional_extent_product_sound : forall extents constraints,
  Forall2 known_dimension extents constraints -> forall product,
  optional_extent_product constraints=Some product -> extent_product extents=product.
Proof.
  intros extents constraints H;induction H;intros product E;cbn in E;cbn.
  - inversion E;reflexivity.
  - destruct y as [known|];[|discriminate]. cbn in H;subst known.
    destruct (optional_extent_product l') as [tail|] eqn:Et;[|discriminate].
    inversion E;subst product;rewrite (IHForall2 _ eq_refl);reflexivity.
Qed.
Theorem partial_row_major_strides_sound : forall extents constraints,
  Forall2 known_dimension extents constraints ->
  Forall2 known_dimension (row_major_strides extents) (partial_row_major_strides constraints).
Proof.
  intros extents constraints H;induction H;cbn;constructor;[|assumption].
  destruct (optional_extent_product l') as [product|] eqn:E;cbn;[eapply optional_extent_product_sound;eassumption|exact I].
Qed.
