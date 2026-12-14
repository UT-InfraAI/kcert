(** * Conditional error envelopes for scalar results of matrix multiply-accumulate.
    The scales express operands and accumulators in a common integer unit.
    Each hardware instantiation supplies its numerical conformance premise. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
Import ListNotations.
Open Scope Z_scope.

Record mma_envelope_spec := {
  mma_left_format : floating_format;
  mma_right_format : floating_format;
  mma_acc_format : floating_format;
  mma_left_operandb : Z -> bool;
  mma_right_operandb : Z -> bool;
  mma_acc_operandb : Z -> bool;
  mma_seed_scale : Z;
  mma_product_scale : Z;
  mma_maximum : Z;
  mma_seed_scale_positive : 0 < mma_seed_scale
}.

Record mma_envelope_parameters := {
  mma_inner_dimension : nat;
  mma_denominator : Z;
  mma_flush_noise : Z;
  mma_rounding_allowances : nat;
  mma_denominator_positive : 0 < mma_denominator;
  mma_flush_noise_nonnegative : 0 <= mma_flush_noise
}.

Record mma_dot := {
  mma_left : list Z;
  mma_right : list Z;
  mma_accumulator : Z
}.

Record mma_decoded := {
  mma_initial_units : Z;
  mma_product_units : list Z
}.

Definition mma_scale scale value := if scale =? 1 then value else scale * value.
Definition mma_scale_products scale products :=
  if scale =? 1 then products else map (Z.mul scale) products.

Lemma mma_scale_mul : forall scale value, mma_scale scale value = scale * value.
Proof.
  intros scale value. unfold mma_scale.
  destruct (Z.eqb_spec scale 1) as [->|]; [symmetry; apply Z.mul_1_l|reflexivity].
Qed.

Local Fixpoint mma_unscaled_products_for left_format right_format left_operandb right_operandb lhs rhs
    : option (list Z) :=
  match lhs, rhs with
  | [], [] => Some []
  | a :: lhs, b :: rhs =>
      if left_operandb a && right_operandb b then
        match floating_finite_units left_format a,
              floating_finite_units right_format b,
              mma_unscaled_products_for left_format right_format left_operandb right_operandb lhs rhs with
        | Some x, Some y, Some rest => Some (x * y :: rest)
        | _, _, _ => None
        end
      else None
  | _, _ => None
  end.

Definition mma_unscaled_products spec lhs rhs :=
  mma_unscaled_products_for (mma_left_format spec) (mma_right_format spec)
    (mma_left_operandb spec) (mma_right_operandb spec) lhs rhs.

Definition mma_products spec lhs rhs : option (list Z) :=
  if mma_product_scale spec =? 1 then mma_unscaled_products spec lhs rhs
  else option_map (map (Z.mul (mma_product_scale spec))) (mma_unscaled_products spec lhs rhs).

Definition decode_mma_dot spec parameters input :=
  if Nat.eqb (length (mma_left input)) (mma_inner_dimension parameters) &&
     Nat.eqb (length (mma_right input)) (mma_inner_dimension parameters) &&
     mma_acc_operandb spec (mma_accumulator input) then
    match floating_finite_units (mma_acc_format spec) (mma_accumulator input),
          mma_unscaled_products spec (mma_left input) (mma_right input) with
    | Some initial, Some products => Some
        {| mma_initial_units := mma_scale (mma_seed_scale spec) initial;
           mma_product_units := mma_scale_products (mma_product_scale spec) products |}
    | _, _ => None
    end
  else None.

Lemma decode_mma_dot_scaled : forall spec parameters input,
  decode_mma_dot spec parameters input =
  if Nat.eqb (length (mma_left input)) (mma_inner_dimension parameters) &&
     Nat.eqb (length (mma_right input)) (mma_inner_dimension parameters) &&
     mma_acc_operandb spec (mma_accumulator input) then
    match floating_finite_units (mma_acc_format spec) (mma_accumulator input),
          mma_products spec (mma_left input) (mma_right input) with
    | Some initial, Some products => Some
        {| mma_initial_units := mma_scale (mma_seed_scale spec) initial;
           mma_product_units := products |}
    | _, _ => None
    end
  else None.
Proof.
  intros. unfold decode_mma_dot, mma_products, mma_scale_products.
  destruct (_ && _ && _), (mma_product_scale spec =? 1),
    (mma_unscaled_products spec (mma_left input) (mma_right input)); reflexivity.
Qed.

Definition mma_sum terms := fold_right Z.add 0 terms.
Definition mma_abs_sum terms := fold_right (fun term rest => Z.abs term + rest) 0 terms.
Definition mma_ideal decoded := mma_initial_units decoded + mma_sum (mma_product_units decoded).
Definition mma_norm decoded := Z.abs (mma_initial_units decoded) + mma_abs_sum (mma_product_units decoded).

Definition mma_error parameters norm :=
  accumulation_error_budget (mma_rounding_allowances parameters)
    (mma_denominator parameters) (mma_flush_noise parameters) norm.

Definition mma_guardb spec parameters input :=
  match decode_mma_dot spec parameters input with
  | Some decoded => mma_norm decoded + mma_error parameters (mma_norm decoded) <=? mma_maximum spec
  | None => false
  end.

Lemma mma_abs_sum_nonnegative : forall terms,0<=mma_abs_sum terms.
Proof. unfold mma_abs_sum;induction terms;cbn;[lia|pose proof (Z.abs_nonneg a);lia]. Qed.
Lemma mma_sum_within : forall terms,Z.abs (mma_sum terms)<=mma_abs_sum terms.
Proof. unfold mma_abs_sum,mma_sum;induction terms;cbn;[lia|pose proof (Z.abs_triangle a (fold_right Z.add 0 terms));lia]. Qed.
Lemma mma_sum_app : forall first second,
  mma_sum (first++second)=mma_sum first+mma_sum second.
Proof. unfold mma_abs_sum,mma_sum;induction first;intros;cbn;[lia|rewrite IHfirst;lia]. Qed.
Lemma mma_abs_sum_app : forall first second,
  mma_abs_sum (first++second)=mma_abs_sum first+mma_abs_sum second.
Proof. unfold mma_abs_sum,mma_sum;induction first;intros;cbn;[lia|rewrite IHfirst;lia]. Qed.
Lemma mma_norm_nonnegative : forall decoded,0<=mma_norm decoded.
Proof. intros;unfold mma_norm;pose proof (mma_abs_sum_nonnegative (mma_product_units decoded));lia. Qed.
Theorem mma_ideal_within_norm : forall decoded,Z.abs (mma_ideal decoded)<=mma_norm decoded.
Proof.
  intros;unfold mma_ideal,mma_norm.
  pose proof (mma_sum_within (mma_product_units decoded)).
  pose proof (Z.abs_triangle (mma_initial_units decoded) (mma_sum (mma_product_units decoded)));lia.
Qed.
Lemma accumulation_error_budget_monotone : forall steps denominator noise first second,
  0<denominator -> first<=second ->
  accumulation_error_budget steps denominator noise first<=accumulation_error_budget steps denominator noise second.
Proof.
  induction steps;intros denominator noise first second Hd H;cbn;[lia|].
  specialize (IHsteps denominator noise first second Hd H).
  pose proof (budget_ceil_mono (first+accumulation_error_budget steps denominator noise first)
    (second+accumulation_error_budget steps denominator noise second) denominator ltac:(lia) Hd);lia.
Qed.
Theorem mma_error_monotone : forall parameters first second,
  first<=second -> mma_error parameters first<=mma_error parameters second.
Proof. intros;apply accumulation_error_budget_monotone;[apply mma_denominator_positive|assumption]. Qed.
Theorem mma_error_nonnegative : forall parameters norm,0<=norm -> 0<=mma_error parameters norm.
Proof.
  intros;apply accumulation_error_nonnegative;
    [apply mma_denominator_positive|apply mma_flush_noise_nonnegative|assumption].
Qed.
Theorem mma_guard_has_headroom : forall spec parameters input,
  mma_guardb spec parameters input=true -> exists decoded,
    decode_mma_dot spec parameters input=Some decoded /\
    mma_norm decoded+mma_error parameters (mma_norm decoded)<=mma_maximum spec.
Proof.
  intros spec parameters input H;unfold mma_guardb in H.
  destruct (decode_mma_dot spec parameters input) as [decoded|];[|discriminate].
  exists decoded;split;[reflexivity|apply Z.leb_le;exact H].
Qed.

Local Lemma mma_unscaled_products_properties : forall spec lhs rhs products,
  mma_unscaled_products spec lhs rhs = Some products ->
  length products = length lhs /\ length rhs = length lhs /\
  Forall (fun raw => mma_left_operandb spec raw = true) lhs /\
  Forall (fun raw => mma_right_operandb spec raw = true) rhs.
Proof.
  intros spec lhs. induction lhs as [|a lhs IH]; intros [|b rhs] products H;
    cbn [mma_unscaled_products mma_unscaled_products_for] in H; try discriminate.
  - injection H as <-. repeat split; constructor.
  - destruct (mma_left_operandb spec a) eqn:Ha, (mma_right_operandb spec b) eqn:Hb;
      cbn in H; try discriminate.
    destruct (floating_finite_units (mma_left_format spec) a),
      (floating_finite_units (mma_right_format spec) b); try discriminate.
    change (mma_unscaled_products_for (mma_left_format spec) (mma_right_format spec)
      (mma_left_operandb spec) (mma_right_operandb spec) lhs rhs)
      with (mma_unscaled_products spec lhs rhs) in H.
    destruct (mma_unscaled_products spec lhs rhs) as [rest|] eqn:Hrest; try discriminate.
    injection H as <-. destruct (IH rhs rest Hrest) as [Hp [Hr [Hl Hright]]].
    cbn. repeat split; try congruence; constructor; assumption.
Qed.

Local Lemma mma_products_properties : forall spec lhs rhs products,
  mma_products spec lhs rhs = Some products ->
  length products = length lhs /\ length rhs = length lhs /\
  Forall (fun raw => mma_left_operandb spec raw = true) lhs /\
  Forall (fun raw => mma_right_operandb spec raw = true) rhs.
Proof.
  intros spec lhs rhs products H. unfold mma_products in H.
  destruct (mma_product_scale spec =? 1); [eapply mma_unscaled_products_properties; exact H|].
  destruct (mma_unscaled_products spec lhs rhs) as [unscaled|] eqn:Hu; try discriminate.
  injection H as <-. rewrite length_map. eapply mma_unscaled_products_properties; exact Hu.
Qed.

Lemma mma_products_length : forall spec lhs rhs products,
  mma_products spec lhs rhs = Some products -> length products = length lhs /\ length rhs = length lhs.
Proof.
  intros spec lhs rhs products H.
  destruct (mma_products_properties spec lhs rhs products H) as [Hp [Hr _]]. auto.
Qed.

Lemma mma_products_operands : forall spec lhs rhs products,
  mma_products spec lhs rhs = Some products ->
  Forall (fun raw => mma_left_operandb spec raw = true) lhs /\
  Forall (fun raw => mma_right_operandb spec raw = true) rhs.
Proof.
  intros spec lhs rhs products H.
  destruct (mma_products_properties spec lhs rhs products H) as [_ [_ Hoperands]]. exact Hoperands.
Qed.

Theorem decoded_mma_inputs_supported : forall spec parameters input decoded,
  decode_mma_dot spec parameters input = Some decoded ->
  length (mma_left input) = mma_inner_dimension parameters /\
  length (mma_right input) = mma_inner_dimension parameters /\
  mma_acc_operandb spec (mma_accumulator input) = true /\
  Forall (fun raw => mma_left_operandb spec raw = true) (mma_left input) /\
  Forall (fun raw => mma_right_operandb spec raw = true) (mma_right input).
Proof.
  intros spec parameters input decoded H. rewrite decode_mma_dot_scaled in H.
  destruct (_ && _ && _) eqn:E; [|discriminate].
  repeat rewrite Bool.andb_true_iff in E. destruct E as [[El Er] Ec].
  apply Nat.eqb_eq in El, Er.
  destruct (floating_finite_units (mma_acc_format spec) (mma_accumulator input)); [|discriminate].
  destruct (mma_products spec (mma_left input) (mma_right input)) as [products|] eqn:Ep; [|discriminate].
  destruct (mma_products_operands _ _ _ _ Ep). repeat split; assumption.
Qed.

(** The relation one native result must satisfy for an accepted input. *)
Definition mma_output_envelope spec parameters input actual := exists decoded units,
  decode_mma_dot spec parameters input=Some decoded /\ floating_raw_valid (mma_acc_format spec) actual /\
  floating_finite_units (mma_acc_format spec) actual=Some units /\
  Z.abs (mma_scale (mma_seed_scale spec) units-mma_ideal decoded)<=mma_error parameters (mma_norm decoded).
Definition mma_output_check spec parameters input actual := match decode_mma_dot spec parameters input with
  | None=>false | Some decoded=>match floating_finite_units (mma_acc_format spec) actual with
    | None=>false | Some units=>floating_raw_validb (mma_acc_format spec) actual &&
      (Z.abs (mma_scale (mma_seed_scale spec) units-mma_ideal decoded)<=?mma_error parameters (mma_norm decoded)) end end.
Theorem mma_output_check_spec : forall spec parameters input actual,
  mma_output_check spec parameters input actual=true <-> mma_output_envelope spec parameters input actual.
Proof.
  intros spec parameters input actual;unfold mma_output_check,mma_output_envelope.
  destruct (decode_mma_dot spec parameters input) as [decoded|] eqn:Ed;
    [destruct (floating_finite_units (mma_acc_format spec) actual) as [units|] eqn:Eu|].
  - rewrite Bool.andb_true_iff,floating_raw_validb_spec,Z.leb_le.
    split;[intros [Hv He];exists decoded,units;split;[reflexivity|split;[exact Hv|split;[reflexivity|exact He]]]|].
    intros [other [value [E [Hv [Ev He]]]]];inversion E;subst;inversion Ev;subst;auto.
  - split;[discriminate|intros [other [value [E [Hv [Ev He]]]]];discriminate].
  - split;[discriminate|intros [other [value [E _]]];discriminate].
Qed.

(** ** Device premise
    A hardware instance supplies this instruction-level relation for every
    accepted input. It is a definition, never an axiom: every theorem that uses
    it takes it as an explicit hypothesis. The relation constrains each scalar
    output only by its exact ideal and norm; it fixes no accumulation order,
    internal width or rounding inside the instruction. *)
Definition mma_numerical_conformance spec parameters (native:mma_dot->Z->Prop) : Prop :=
  forall input actual,mma_guardb spec parameters input=true -> native input actual ->
    mma_output_envelope spec parameters input actual.
Theorem conforming_mma_result_checked : forall spec parameters native input actual,
  mma_numerical_conformance spec parameters native -> mma_guardb spec parameters input=true ->
  native input actual -> mma_output_check spec parameters input actual=true.
Proof. intros;apply mma_output_check_spec;eapply H;eassumption. Qed.


(** ** Chained instructions
    A K-term contraction runs [length steps] instructions; each seeds the next.
    The error against the exact ideal of all terms composes into one
    accumulation budget of [length steps * allowances] steps over the complete
    norm, whatever order or rounding the hardware uses inside each instruction. *)
Inductive mma_chain spec parameters : Z -> list (list Z*list Z) -> Z -> Prop :=
| MmaChainDone : forall seed,mma_chain spec parameters seed [] seed
| MmaChainStep : forall seed lhs rhs middle rest final,
    mma_output_envelope spec parameters {|mma_left:=lhs;mma_right:=rhs;mma_accumulator:=seed|} middle ->
    mma_chain spec parameters middle rest final ->
    mma_chain spec parameters seed ((lhs,rhs)::rest) final.
(** Exact product units of every step, in step order. *)
Fixpoint mma_chain_products spec (steps:list (list Z*list Z)) : option (list Z) := match steps with
  | []=>Some []
  | (lhs,rhs)::rest=>match mma_products spec lhs rhs,mma_chain_products spec rest with
    | Some here,Some later=>Some (here++later) | _,_=>None end end.

Theorem mma_chain_products_app : forall spec first second a b,
  mma_chain_products spec first = Some a ->
  mma_chain_products spec second = Some b ->
  mma_chain_products spec (first ++ second) = Some (a ++ b).
Proof.
  intros spec first. induction first as [|[lhs rhs] rest IH]; intros second a b Hfirst Hsecond.
  - cbn in Hfirst. injection Hfirst as <-. exact Hsecond.
  - cbn [mma_chain_products] in Hfirst.
    destruct (mma_products spec lhs rhs) as [here|] eqn:Hhere; [|discriminate].
    destruct (mma_chain_products spec rest) as [later|]; [|discriminate].
    injection Hfirst as <-. cbn [app mma_chain_products].
    now rewrite Hhere, (IH second later b eq_refl Hsecond), app_assoc.
Qed.

Lemma mma_chain_general : forall spec parameters seed steps final,
  mma_chain spec parameters seed steps final ->
  forall products count ideal norm seed_units,
  mma_chain_products spec steps=Some products ->
  floating_finite_units (mma_acc_format spec) seed=Some seed_units ->
  0<=norm -> Z.abs ideal+mma_abs_sum products<=norm ->
  Z.abs (mma_scale (mma_seed_scale spec) seed_units-ideal)<=
    accumulation_error_budget (count*mma_rounding_allowances parameters)
      (mma_denominator parameters) (mma_flush_noise parameters) norm ->
  exists final_units,floating_finite_units (mma_acc_format spec) final=Some final_units /\
  Z.abs (mma_scale (mma_seed_scale spec) final_units-(ideal+mma_sum products))<=
    accumulation_error_budget ((count+length steps)*mma_rounding_allowances parameters)
      (mma_denominator parameters) (mma_flush_noise parameters) norm.
Proof.
  intros spec parameters seed steps final Chain.
  induction Chain as [seed|seed lhs rhs middle rest final Envelope Chain IH];
    intros products count ideal norm seed_units Products Seed Hnorm Hsum Prior.
  - cbn in Products;inversion Products;subst;exists seed_units;split;[exact Seed|].
    cbn;rewrite Nat.add_0_r,Z.add_0_r;exact Prior.
  - cbn [mma_chain_products] in Products.
    destruct (mma_products spec lhs rhs) as [here|] eqn:Here;[|discriminate].
    destruct (mma_chain_products spec rest) as [later|] eqn:Later;[|discriminate].
    inversion Products;subst products;clear Products.
    destruct Envelope as [decoded [middle_units [Decode [Valid [Middle Error]]]]].
    rewrite decode_mma_dot_scaled in Decode;cbn [mma_left mma_right mma_accumulator] in Decode.
    destruct (_ && _ && _);[|discriminate].
    rewrite Seed,Here in Decode;injection Decode as Decode;subst decoded.
    assert (Error2:Z.abs (mma_scale (mma_seed_scale spec) middle_units-(mma_scale (mma_seed_scale spec) seed_units+mma_sum here))<=
      mma_error parameters (Z.abs (mma_scale (mma_seed_scale spec) seed_units)+mma_abs_sum here)) by exact Error.
    clear Error;rename Error2 into Error.
    set (d:=mma_denominator parameters) in *;set (h:=mma_flush_noise parameters) in *.
    set (a:=mma_rounding_allowances parameters) in *.
    set (previous:=accumulation_error_budget (count*a) d h norm) in *.
    rewrite mma_abs_sum_app in Hsum.
    pose proof (mma_abs_sum_nonnegative here);pose proof (mma_abs_sum_nonnegative later).
    assert (Hd:0<d) by apply mma_denominator_positive.
    assert (Hh:0<=h) by apply mma_flush_noise_nonnegative.
    assert (Hp:0<=previous) by (apply accumulation_error_nonnegative;lia).
    assert (Local:Z.abs (mma_scale (mma_seed_scale spec) seed_units)+mma_abs_sum here<=norm+previous).
    { pose proof (Z.abs_triangle (mma_scale (mma_seed_scale spec) seed_units-ideal) ideal).
      replace (mma_scale (mma_seed_scale spec) seed_units-ideal+ideal) with (mma_scale (mma_seed_scale spec) seed_units) in H1 by ring;lia. }
    assert (Step:Z.abs (mma_scale (mma_seed_scale spec) middle_units-(ideal+mma_sum here))<=
      previous+accumulation_error_budget a d h (norm+previous)).
    { pose proof (accumulation_error_budget_monotone a d h _ _ Hd Local) as M.
      unfold mma_error in Error;fold d h a in Error.
      replace (mma_scale (mma_seed_scale spec) middle_units-(ideal+mma_sum here)) with
        ((mma_scale (mma_seed_scale spec) middle_units-(mma_scale (mma_seed_scale spec) seed_units+mma_sum here))+
         (mma_scale (mma_seed_scale spec) seed_units-ideal)) by ring.
      pose proof (Z.abs_triangle (mma_scale (mma_seed_scale spec) middle_units-(mma_scale (mma_seed_scale spec) seed_units+mma_sum here))
        (mma_scale (mma_seed_scale spec) seed_units-ideal));lia. }
    assert (Chunks:accumulation_error_budget (S count*a) d h norm=previous+accumulation_error_budget a d h (norm+previous)).
    { replace (S count*a)%nat with (count*a+a)%nat by lia;apply accumulation_error_budget_chunks. }
    rewrite <- Chunks in Step.
    assert (Next:Z.abs (ideal+mma_sum here)+mma_abs_sum later<=norm).
    { pose proof (mma_sum_within here);pose proof (Z.abs_triangle ideal (mma_sum here));lia. }
    destruct (IH later (S count) (ideal+mma_sum here) norm middle_units eq_refl Middle Hnorm Next Step)
      as [final_units [Final Bound]].
    exists final_units;split;[exact Final|].
    rewrite mma_sum_app;replace (ideal+(mma_sum here+mma_sum later)) with
      (ideal+mma_sum here+mma_sum later) by ring.
    replace (count+length ((lhs,rhs)::rest))%nat with (S count+length rest)%nat by (cbn;lia);exact Bound.
Qed.
Theorem mma_chain_error : forall spec parameters seed steps final products seed_units,
  mma_chain spec parameters seed steps final ->
  mma_chain_products spec steps=Some products ->
  floating_finite_units (mma_acc_format spec) seed=Some seed_units ->
  exists final_units,floating_finite_units (mma_acc_format spec) final=Some final_units /\
  Z.abs (mma_scale (mma_seed_scale spec) final_units-(mma_scale (mma_seed_scale spec) seed_units+mma_sum products))<=
    accumulation_error_budget (length steps*mma_rounding_allowances parameters)
      (mma_denominator parameters) (mma_flush_noise parameters)
      (Z.abs (mma_scale (mma_seed_scale spec) seed_units)+mma_abs_sum products).
Proof.
  intros spec parameters seed steps final products seed_units Chain Products Seed.
  pose proof (mma_abs_sum_nonnegative products).
  destruct (mma_chain_general spec parameters seed steps final Chain products 0 (mma_scale (mma_seed_scale spec) seed_units)
    (Z.abs (mma_scale (mma_seed_scale spec) seed_units)+mma_abs_sum products) seed_units Products Seed
    ltac:(pose proof (Z.abs_nonneg (mma_scale (mma_seed_scale spec) seed_units));lia) ltac:(lia)
    ltac:(rewrite Z.sub_diag;cbn;lia)) as [final_units [Final Bound]].
  exists final_units;split;[exact Final|exact Bound].
Qed.

(** A conforming native instruction applied to a guarded chain yields a chain. *)
Theorem conforming_mma_chain_step : forall spec parameters native seed lhs rhs middle rest final,
  mma_numerical_conformance spec parameters native ->
  mma_guardb spec parameters {|mma_left:=lhs;mma_right:=rhs;mma_accumulator:=seed|}=true ->
  native {|mma_left:=lhs;mma_right:=rhs;mma_accumulator:=seed|} middle ->
  mma_chain spec parameters middle rest final ->
  mma_chain spec parameters seed ((lhs,rhs)::rest) final.
Proof. intros;econstructor;[eapply H;eassumption|assumption]. Qed.

(** Source and native results meet at the same exact ideal. *)
Theorem mma_source_endpoint_budget : forall spec ideal reference actual source_error native_error,
  Z.abs (mma_scale (mma_seed_scale spec) reference-ideal)<=source_error ->
  Z.abs (mma_scale (mma_seed_scale spec) actual-ideal)<=native_error ->
  Z.abs (reference-actual)<=budget_ceil (source_error+native_error) (mma_seed_scale spec).
Proof.
  intros. rewrite !mma_scale_mul in *.
  eapply finite_outputs_budget; [apply mma_seed_scale_positive|eassumption|eassumption].
Qed.

(** A failed guard keeps the exact source result. *)
Definition mma_guarded_result spec parameters input reference actual :=
  if mma_guardb spec parameters input then mma_output_envelope spec parameters input actual else actual=reference.
Theorem mma_fallback_exact : forall spec parameters input reference actual,
  mma_guardb spec parameters input=false ->
  mma_guarded_result spec parameters input reference actual -> actual=reference.
Proof. intros;unfold mma_guarded_result in H0;rewrite H in H0;exact H0. Qed.

Theorem rounded_trace_establishes_mma_output_envelope : forall spec parameters input decoded actual units,
  decode_mma_dot spec parameters input = Some decoded ->
  floating_raw_valid (mma_acc_format spec) actual ->
  floating_finite_units (mma_acc_format spec) actual = Some units ->
  rounded_accumulation (mma_denominator parameters) (mma_flush_noise parameters) (mma_norm decoded)
    (mma_rounding_allowances parameters) (mma_ideal decoded) (mma_scale (mma_seed_scale spec) units) ->
  mma_output_envelope spec parameters input actual.
Proof.
  intros spec parameters input decoded actual units Ed Hv Eu Htrace.
  exists decoded, units. split; [exact Ed|]. split; [exact Hv|]. split; [exact Eu|].
  unfold mma_error. eapply rounded_accumulation_error;
    [apply mma_denominator_positive|apply mma_flush_noise_nonnegative|apply mma_norm_nonnegative|exact Htrace].
Qed.

Local Lemma mma_decoded_output_error : forall spec parameters input decoded actual actual_units,
  decode_mma_dot spec parameters input = Some decoded ->
  mma_output_envelope spec parameters input actual ->
  floating_finite_units (mma_acc_format spec) actual = Some actual_units ->
  Z.abs (mma_scale (mma_seed_scale spec) actual_units - mma_ideal decoded) <=
    mma_error parameters (mma_norm decoded).
Proof.
  intros spec parameters input decoded actual actual_units Ed
    [other [units [E [Hv [Eu He]]]]] Ha.
  rewrite Ed in E. injection E as <-.
  rewrite Ha in Eu. injection Eu as <-. exact He.
Qed.

Theorem mma_chained_error : forall spec parameters input decoded actual units source_initial prior_error,
  decode_mma_dot spec parameters input = Some decoded ->
  mma_output_envelope spec parameters input actual ->
  floating_finite_units (mma_acc_format spec) actual = Some units ->
  Z.abs (mma_initial_units decoded - source_initial) <= prior_error ->
  Z.abs (mma_scale (mma_seed_scale spec) units - (source_initial + mma_sum (mma_product_units decoded))) <=
    prior_error + mma_error parameters (mma_norm decoded).
Proof.
  intros spec parameters input decoded actual units source_initial prior_error Ed Envelope Ha Hp.
  pose proof (mma_decoded_output_error _ _ _ _ _ _ Ed Envelope Ha) as He.
  replace (mma_scale (mma_seed_scale spec) units - (source_initial + mma_sum (mma_product_units decoded)))
    with ((mma_scale (mma_seed_scale spec) units - mma_ideal decoded) +
          (mma_initial_units decoded - source_initial)) by (unfold mma_ideal; ring).
  pose proof (Z.abs_triangle (mma_scale (mma_seed_scale spec) units - mma_ideal decoded)
    (mma_initial_units decoded - source_initial)). lia.
Qed.

Theorem mma_dot_source_endpoint_error :
  forall spec parameters input decoded actual actual_units reference_units source_error,
  decode_mma_dot spec parameters input = Some decoded ->
  mma_output_envelope spec parameters input actual ->
  floating_finite_units (mma_acc_format spec) actual = Some actual_units ->
  Z.abs (mma_scale (mma_seed_scale spec) reference_units - mma_ideal decoded) <= source_error ->
  Z.abs (mma_scale (mma_seed_scale spec) reference_units - mma_scale (mma_seed_scale spec) actual_units) <=
    source_error + mma_error parameters (mma_norm decoded).
Proof.
  intros spec parameters input decoded actual actual_units reference_units source_error Ed Envelope Ha Hr.
  pose proof (mma_decoded_output_error _ _ _ _ _ _ Ed Envelope Ha) as He.
  replace (mma_scale (mma_seed_scale spec) reference_units - mma_scale (mma_seed_scale spec) actual_units)
    with ((mma_scale (mma_seed_scale spec) reference_units - mma_ideal decoded) +
      (-(mma_scale (mma_seed_scale spec) actual_units - mma_ideal decoded))) by ring.
  pose proof (Z.abs_triangle (mma_scale (mma_seed_scale spec) reference_units - mma_ideal decoded)
    (-(mma_scale (mma_seed_scale spec) actual_units - mma_ideal decoded))) as Bound.
  rewrite Z.abs_opp in Bound. lia.
Qed.

Theorem mma_dot_source_endpoint_budget :
  forall spec parameters input decoded actual actual_units reference_units source_error,
  decode_mma_dot spec parameters input = Some decoded ->
  mma_output_envelope spec parameters input actual ->
  floating_finite_units (mma_acc_format spec) actual = Some actual_units ->
  Z.abs (mma_scale (mma_seed_scale spec) reference_units - mma_ideal decoded) <= source_error ->
  Z.abs (reference_units - actual_units) <=
    budget_ceil (source_error + mma_error parameters (mma_norm decoded)) (mma_seed_scale spec).
Proof.
  intros spec parameters input decoded actual actual_units reference_units source_error Ed Envelope Ha Hr.
  eapply mma_source_endpoint_budget; [exact Hr|eapply mma_decoded_output_error; eassumption].
Qed.

(** Final storage may have a different integer unit and a separate rounding error. *)
Theorem mma_output_endpoint_budget :
  forall spec parameters input decoded actual actual_units endpoint_scale source_units output_units source_error rounding_error,
  decode_mma_dot spec parameters input = Some decoded ->
  mma_output_envelope spec parameters input actual ->
  floating_finite_units (mma_acc_format spec) actual = Some actual_units ->
  0 < endpoint_scale ->
  Z.abs (endpoint_scale * source_units - mma_ideal decoded) <= source_error ->
  Z.abs (endpoint_scale * output_units - mma_scale (mma_seed_scale spec) actual_units) <= rounding_error ->
  Z.abs (source_units - output_units) <=
    budget_ceil (source_error + mma_error parameters (mma_norm decoded) + rounding_error) endpoint_scale.
Proof.
  intros spec parameters input decoded actual actual_units endpoint_scale source_units output_units
    source_error rounding_error Ed Envelope Ha Hscale Hsource Hrounding.
  pose proof (mma_decoded_output_error _ _ _ _ _ _ Ed Envelope Ha) as He.
  eapply finite_outputs_three_errors_budget; eassumption.
Qed.

Theorem mma_guarded_native : forall spec parameters native input reference actual,
  mma_numerical_conformance spec parameters native ->
  (mma_guardb spec parameters input = true -> native input actual) ->
  (mma_guardb spec parameters input = false -> actual = reference) ->
  mma_guarded_result spec parameters input reference actual.
Proof.
  intros spec parameters native input reference actual Hc Hn Hf. unfold mma_guarded_result.
  destruct (mma_guardb spec parameters input) eqn:E.
  - apply Hc; [exact E|apply Hn; reflexivity].
  - apply Hf. reflexivity.
Qed.
