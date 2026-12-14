(** * Group-slice index facts for [fuse.same_group] in keep mode (#1639).
    In keep mode the consumer [B] reads the kept intermediates [T] from memory. The fused stage runs, for
    each row [r] and group [d], the producer's iterations of the group (which store [T]) and then the
    consumer's iterations of the group. A consumer load of [T] is exact when its index lies below the
    producer's progress at that point, [PT*r + KA*d + KA].
    A fact [(cr, cd, lo, hi)] about an index value [v] says [v = cr*r + cd*d + t] with [lo <= t <= hi],
    exactly (no wrapping): the checker keeps only facts whose largest value [cr*Rm + cd*Dm + hi] is below
    the signed index half, for [0 <= r <= Rm] and [0 <= d <= Dm]. Constants, [+], [*] by a constant, and
    [divui]/[remui] by a positive constant dividing both coefficients derive facts, and so do loop
    inductions whose bounds have facts with the same coefficients. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured
  StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.samefusion Require Import SameIndexLoop SameIndexNest SameGroupRegion.
Import ListNotations.
Open Scope Z_scope.

Record sk_fact := { sk_r : Z; sk_d : Z; sk_lo : Z; sk_hi : Z }.
Definition sk_facts := list (nat * sk_fact).

Fixpoint sk_lookup (facts:sk_facts) id : option sk_fact :=
  match facts with
  | [] => None
  | (x, f) :: rest => if Nat.eqb id x then Some f else sk_lookup rest id end.

Definition sk_const k := {| sk_r := 0; sk_d := 0; sk_lo := k; sk_hi := k |}.
Definition sk_add a b :=
  {| sk_r := sk_r a + sk_r b; sk_d := sk_d a + sk_d b; sk_lo := sk_lo a + sk_lo b; sk_hi := sk_hi a + sk_hi b |}.
Definition sk_scale k a := {| sk_r := sk_r a * k; sk_d := sk_d a * k; sk_lo := sk_lo a * k; sk_hi := sk_hi a * k |}.
Definition sk_is_const f := (sk_r f =? 0) && (sk_d f =? 0) && (sk_lo f =? sk_hi f).
Definition sk_divisible a k := (0 <? k) && (sk_r a mod k =? 0) && (sk_d a mod k =? 0).
Definition sk_div a k :=
  if sk_divisible a k then Some {| sk_r := sk_r a / k; sk_d := sk_d a / k; sk_lo := sk_lo a / k; sk_hi := sk_hi a / k |}
  else None.
Definition sk_rem a k :=
  if sk_divisible a k then
    Some (if sk_lo a / k =? sk_hi a / k then {| sk_r := 0; sk_d := 0; sk_lo := sk_lo a mod k; sk_hi := sk_hi a mod k |}
          else {| sk_r := 0; sk_d := 0; sk_lo := 0; sk_hi := k - 1 |})
  else None.

Definition sk_binary facts code a b : option sk_fact :=
  match sk_lookup facts a, sk_lookup facts b with
  | Some fa, Some fb =>
      match code with
      | Add => Some (sk_add fa fb)
      | Mul => if sk_is_const fb then Some (sk_scale (sk_lo fb) fa)
               else if sk_is_const fa then Some (sk_scale (sk_lo fa) fb) else None
      | DivU => if sk_is_const fb then sk_div fa (sk_lo fb) else None
      | RemU => if sk_is_const fb then sk_rem fa (sk_lo fb) else None
      | _ => None end
  | _, _ => None end.

Definition sk_derive facts (op:scalar_operation) operands : option sk_fact :=
  match scalar_result op with
  | Index => match scalar_instruction op, operands with
      | Constant k, [] => Some (sk_const k)
      | Binary code, [a; b] => sk_binary facts code a b
      | _, _ => None end
  | _ => None end.

(** The induction of a loop whose bounds have facts with equal coefficients. *)
Definition sk_range (fl fu:sk_fact) :=
  {| sk_r := sk_r fl; sk_d := sk_d fl; sk_lo := sk_lo fl; sk_hi := sk_hi fu - 1 |}.

Section Domain.
Variables (iw:index_width) (Rm Dm:Z).

Definition sk_wfb f :=
  (0 <=? sk_r f) && (0 <=? sk_d f) && (0 <=? sk_lo f) && (sk_lo f <=? sk_hi f) &&
  (sk_r f * Rm + sk_d f * Dm + sk_hi f <? scalar_half iw Index).

Definition sk_step facts instruction :=
  match instruction with
  | ScalarInstruction result op operands =>
      match sk_derive facts op operands with
      | Some f => if sk_wfb f then (result, f) :: facts else facts
      | None => facts end
  | _ => facts end.

Definition sk_loop_facts facts lower upper induction :=
  match sk_lookup facts lower, sk_lookup facts upper with
  | Some fl, Some fu =>
      if (sk_r fl =? sk_r fu) && (sk_d fl =? sk_d fu) && sk_wfb (sk_range fl fu)
      then (induction, sk_range fl fu) :: facts else facts
  | _, _ => facts end.

Lemma sk_wfb_sound : forall f, sk_wfb f = true ->
  0 <= sk_r f /\ 0 <= sk_d f /\ 0 <= sk_lo f <= sk_hi f /\ sk_r f * Rm + sk_d f * Dm + sk_hi f < scalar_half iw Index.
Proof.
  intros f H; unfold sk_wfb in H; repeat rewrite andb_true_iff in H.
  destruct H as [[[[A B] C] D] E]; apply Z.leb_le in A, B, C, D; apply Z.ltb_lt in E; lia.
Qed.

Variables (r d : Z).
Hypothesis Rrange : 0 <= r <= Rm.
Hypothesis Drange : 0 <= d <= Dm.

Definition sk_value f t := sk_r f * r + sk_d f * d + t.

Definition sk_holds (f:sk_fact) (b:option runtime_binding) :=
  sk_wfb f = true /\ exists t, sk_lo f <= t <= sk_hi f /\ b = Some (ScalarBinding (Bits Index (sk_value f t))).

Definition sk_models (facts:sk_facts) (env:runtime_environment) :=
  forall id f, sk_lookup facts id = Some f -> sk_holds f (env id).

Lemma sk_models_nil : forall env, sk_models [] env.
Proof. intros env id f H; discriminate. Qed.

Lemma sk_models_preserved : forall facts env local,
  sk_models facts env -> existing_bindings_preserved env local -> sk_models facts local.
Proof.
  intros facts env local M P id f L; destruct (M id f L) as [W [t [T E]]].
  split; [exact W|exists t; split; [exact T|apply P; exact E]].
Qed.

Lemma sk_models_cons : forall facts env id f,
  sk_models facts env -> sk_holds f (env id) -> sk_models ((id, f) :: facts) env.
Proof.
  intros facts env id f M H x g L; cbn [sk_lookup] in L.
  destruct (Nat.eqb x id) eqn:E; [apply Nat.eqb_eq in E; subst; injection L as <-; exact H|exact (M x g L)].
Qed.

Lemma sk_holds_range : forall f b, sk_holds f b ->
  exists v, b = Some (ScalarBinding (Bits Index v)) /\ 0 <= v < scalar_half iw Index /\
    sk_r f * r + sk_d f * d + sk_lo f <= v <= sk_r f * r + sk_d f * d + sk_hi f.
Proof.
  intros f b [W [t [T ->]]]; apply sk_wfb_sound in W.
  exists (sk_value f t); split; [reflexivity|unfold sk_value; split; nia].
Qed.

Lemma make_bits_half : forall z, 0 <= z < scalar_half iw Index -> make_bits iw Index z = Bits Index z.
Proof.
  intros z Hz; apply make_bits_index_small; pose proof (half_le_modulus iw); lia.
Qed.

Lemma sk_holds_intro : forall f v, sk_wfb f = true ->
  sk_r f * r + sk_d f * d + sk_lo f <= v <= sk_r f * r + sk_d f * d + sk_hi f ->
  sk_holds f (Some (ScalarBinding (make_bits iw Index v))).
Proof.
  intros f v W Range; split; [exact W|].
  pose proof (sk_wfb_sound _ W) as Ws.
  exists (v - sk_r f * r - sk_d f * d); split; [lia|].
  rewrite make_bits_half by nia; unfold sk_value; do 3 f_equal; ring.
Qed.

Lemma sk_is_const_sound : forall f, sk_is_const f = true -> sk_r f = 0 /\ sk_d f = 0 /\ sk_lo f = sk_hi f.
Proof.
  intros f H; unfold sk_is_const in H; repeat rewrite andb_true_iff in H; destruct H as [[A B] C].
  apply Z.eqb_eq in A, B, C; auto.
Qed.

(** The value of a derived fact: the result payload of the operation. *)
Lemma sk_binary_value : forall facts env code a b f xa xb,
  sk_models facts env -> sk_binary facts code a b = Some f -> sk_wfb f = true ->
  env a = Some (ScalarBinding (Bits Index xa)) -> env b = Some (ScalarBinding (Bits Index xb)) ->
  (code = Add \/ code = Mul \/ code = DivU \/ code = RemU) /\
  (code = DivU \/ code = RemU -> xb <> 0) /\
  forall z, z = (match code with Add => xa + xb | Mul => xa * xb | DivU => xa / xb | RemU => xa mod xb | _ => 0 end) ->
    sk_r f * r + sk_d f * d + sk_lo f <= z <= sk_r f * r + sk_d f * d + sk_hi f.
Proof.
  intros facts env code a b f xa xb M Bin W Ea Eb.
  unfold sk_binary in Bin.
  destruct (sk_lookup facts a) as [fa|] eqn:La; [|discriminate].
  destruct (sk_lookup facts b) as [fb|] eqn:Lb; [|discriminate].
  destruct (M a fa La) as [Wa [ta [Ta Ea']]]; rewrite Ea in Ea'; injection Ea' as Xa.
  destruct (M b fb Lb) as [Wb [tb [Tb Eb']]]; rewrite Eb in Eb'; injection Eb' as Xb.
  apply sk_wfb_sound in Wa, Wb; unfold sk_value in Xa, Xb; subst xa xb.
  destruct code; try discriminate.
  - injection Bin as <-; split; [auto|split; [intros [E|E]; discriminate|]].
    intros z ->; cbn; nia.
  - split; [auto|split; [intros [E|E]; discriminate|]].
    destruct (sk_is_const fb) eqn:Cb.
    + injection Bin as <-; destruct (sk_is_const_sound _ Cb) as [R0 [D0 LH]].
      intros z ->; cbn; rewrite R0, D0 in *.
      assert (tb = sk_lo fb) by lia; subst tb. nia.
    + destruct (sk_is_const fa) eqn:Ca; [|discriminate].
      injection Bin as <-; destruct (sk_is_const_sound _ Ca) as [R0 [D0 LH]].
      intros z ->; cbn; rewrite R0, D0 in *.
      assert (ta = sk_lo fa) by lia; subst ta. nia.
  - destruct (sk_is_const fb) eqn:Cb; [|discriminate].
    destruct (sk_is_const_sound _ Cb) as [R0 [D0 LH]]; rewrite R0, D0 in *.
    assert (tb = sk_lo fb) by lia; subst tb.
    unfold sk_div, sk_divisible in Bin.
    destruct ((0 <? sk_lo fb) && (sk_r fa mod sk_lo fb =? 0) && (sk_d fa mod sk_lo fb =? 0)) eqn:Dv; [|discriminate].
    repeat rewrite andb_true_iff in Dv; destruct Dv as [[Pos Mr] Md].
    apply Z.ltb_lt in Pos; apply Z.eqb_eq in Mr, Md.
    injection Bin as <-.
    split; [auto|split; [intros _; lia|]].
    intros z ->; cbn [sk_r sk_d sk_lo sk_hi].
    set (k := sk_lo fb) in *.
    destruct (Z.mod_divide (sk_r fa) k ltac:(lia)) as [Hr _]; destruct (Hr Mr) as [qr Er].
    destruct (Z.mod_divide (sk_d fa) k ltac:(lia)) as [Hd _]; destruct (Hd Md) as [qd Ed].
    rewrite Er, Ed; rewrite !Z.div_mul by lia.
    replace (0 * r + 0 * d + k) with k by ring.
    replace (qr * k * r + qd * k * d + ta) with (ta + (qr * r + qd * d) * k) by ring.
    rewrite Z.div_add by lia.
    pose proof (Z.div_le_mono (sk_lo fa) ta k ltac:(lia) ltac:(lia)).
    pose proof (Z.div_le_mono ta (sk_hi fa) k ltac:(lia) ltac:(lia)). lia.
  - destruct (sk_is_const fb) eqn:Cb; [|discriminate].
    destruct (sk_is_const_sound _ Cb) as [R0 [D0 LH]]; rewrite R0, D0 in *.
    assert (tb = sk_lo fb) by lia; subst tb.
    unfold sk_rem, sk_divisible in Bin.
    destruct ((0 <? sk_lo fb) && (sk_r fa mod sk_lo fb =? 0) && (sk_d fa mod sk_lo fb =? 0)) eqn:Dv; [|discriminate].
    repeat rewrite andb_true_iff in Dv; destruct Dv as [[Pos Mr] Md].
    apply Z.ltb_lt in Pos; apply Z.eqb_eq in Mr, Md.
    set (k := sk_lo fb) in *.
    split; [auto|split; [intros _; lia|]].
    destruct (Z.mod_divide (sk_r fa) k ltac:(lia)) as [Hr _]; destruct (Hr Mr) as [qr Er].
    destruct (Z.mod_divide (sk_d fa) k ltac:(lia)) as [Hd _]; destruct (Hd Md) as [qd Ed].
    replace (0 * r + 0 * d + k) with k by ring.
    assert (Mod : (sk_r fa * r + sk_d fa * d + ta) mod k = ta mod k).
    { rewrite Er, Ed; replace (qr * k * r + qd * k * d + ta) with (ta + (qr * r + qd * d) * k) by ring.
      apply Z.mod_add; lia. }
    destruct (sk_lo fa / k =? sk_hi fa / k) eqn:Same; injection Bin as <-; intros z ->; cbn [sk_r sk_d sk_lo sk_hi];
      rewrite Mod; replace (0 * r + 0 * d) with 0 by ring.
    + apply Z.eqb_eq in Same.
      assert (Q : ta / k = sk_lo fa / k).
      { pose proof (Z.div_le_mono (sk_lo fa) ta k ltac:(lia) ltac:(lia)).
        pose proof (Z.div_le_mono ta (sk_hi fa) k ltac:(lia) ltac:(lia)). lia. }
      rewrite (Z.mod_eq ta k), (Z.mod_eq (sk_lo fa) k), (Z.mod_eq (sk_hi fa) k) by lia.
      rewrite Q, <- Same; lia.
    + pose proof (Z.mod_pos_bound ta k ltac:(lia)); lia.
Qed.

Theorem sk_step_sound : forall instruction cfg context fuel run facts env memory local final,
  sk_models facts env ->
  existing_bindings_preserved env local ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
  sk_models (sk_step facts instruction) local.
Proof.
  intros instruction cfg context fuel run facts env memory local final M Pres Run.
  pose proof (sk_models_preserved _ _ _ M Pres) as Default.
  destruct instruction as [result op operands| | | | | | | | | | |]; cbn [sk_step]; try exact Default.
  destruct (sk_derive facts op operands) as [f|] eqn:Der; [|exact Default].
  destruct (sk_wfb f) eqn:W; [|exact Default].
  apply sk_models_cons; [exact Default|].
  unfold eval_instruction_in_context in Run.
  destruct (check_execution_context iw context) as [[]|e| |e|e]; cbn [bind_execution] in Run; try discriminate.
  destruct (lookup_scalars env operands) as [args|e| |e|e] eqn:Largs; cbn [bind_execution] in Run; try discriminate.
  destruct (eval_scalar iw op args) as [value|e| |e|e] eqn:Ev; cbn [bind_execution] in Run; try discriminate.
  destruct (bind_fresh env result (ScalarBinding value)) as [next|e| |e|e] eqn:Bind; cbn [bind_execution] in Run;
    try discriminate; injection Run as <- _.
  rewrite (bind_fresh_lookup _ _ _ _ Bind).
  unfold sk_derive in Der; destruct (scalar_result op) eqn:Res; try discriminate.
  unfold eval_scalar in Ev; destruct (validate_scalar_operation iw op); [|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands op) args); [|discriminate].
  unfold eval_scalar_payload in Ev.
  destruct (scalar_instruction op) as [k|code|p|c| |name]; try discriminate.
  - destruct operands; [|discriminate]; injection Der as <-.
    cbn in Largs; injection Largs as <-.
    cbn [bind_execution] in Ev; rewrite Res in Ev; cbn [pack_scalar] in Ev; injection Ev as <-.
    apply sk_holds_intro; [exact W|cbn; lia].
  - destruct operands as [|a [|b [|c rest]]]; try discriminate.
    unfold sk_binary in Der.
    destruct (sk_lookup facts a) as [fa|] eqn:Fa; [|discriminate].
    destruct (sk_lookup facts b) as [fb|] eqn:Fb; [|discriminate].
    destruct (sk_holds_range _ _ (M a fa Fa)) as [xa [Ea _]].
    destruct (sk_holds_range _ _ (M b fb Fb)) as [xb [Eb _]].
    cbn [lookup_scalars] in Largs; rewrite Ea, Eb in Largs; cbn [bind_execution] in Largs.
    injection Largs as <-.
    assert (Bin : sk_binary facts code a b = Some f) by (unfold sk_binary; rewrite Fa, Fb; exact Der).
    destruct (sk_binary_value _ _ _ _ _ _ xa xb M Bin W Ea Eb) as [Codes [Nz Range]].
    cbn [payload_of eval_binary_payload] in Ev.
    destruct Codes as [ -> | [ -> | [ -> | -> ] ] ]; cbn [bind_execution] in Ev.
    + rewrite Res in Ev; injection Ev as <-; apply sk_holds_intro; [exact W|apply Range; reflexivity].
    + rewrite Res in Ev; injection Ev as <-; apply sk_holds_intro; [exact W|apply Range; reflexivity].
    + rewrite (proj2 (Z.eqb_neq xb 0) (Nz (or_introl eq_refl))) in Ev; cbn [bind_execution] in Ev.
      rewrite Res in Ev; injection Ev as <-; apply sk_holds_intro; [exact W|apply Range; reflexivity].
    + rewrite (proj2 (Z.eqb_neq xb 0) (Nz (or_intror eq_refl))) in Ev; cbn [bind_execution] in Ev.
      rewrite Res in Ev; injection Ev as <-; apply sk_holds_intro; [exact W|apply Range; reflexivity].
Qed.

(** A loop induction in [[lower, upper)] gets the range fact. *)
Lemma sk_loop_facts_sound : forall facts env lower upper induction lo hi i local,
  sk_models facts env ->
  lookup_scalar env lower = Returned lo -> lookup_scalar env upper = Returned hi ->
  loop_value iw lo <= i < loop_value iw hi ->
  existing_bindings_preserved env local ->
  local induction = Some (ScalarBinding (make_bits iw Index i)) ->
  sk_models (sk_loop_facts facts lower upper induction) local.
Proof.
  intros facts env lower upper induction lo hi i local M Llo Lhi Range Pres Ind.
  pose proof (sk_models_preserved _ _ _ M Pres) as Default.
  unfold sk_loop_facts.
  destruct (sk_lookup facts lower) as [fl|] eqn:Fl; [|exact Default].
  destruct (sk_lookup facts upper) as [fu|] eqn:Fu; [|exact Default].
  destruct ((sk_r fl =? sk_r fu) && (sk_d fl =? sk_d fu) && sk_wfb (sk_range fl fu)) eqn:C; [|exact Default].
  repeat rewrite andb_true_iff in C; destruct C as [[Er Ed] W].
  apply Z.eqb_eq in Er, Ed.
  apply sk_models_cons; [exact Default|]; rewrite Ind.
  destruct (sk_holds_range _ _ (M lower fl Fl)) as [xl [El [Bl Rl]]].
  destruct (sk_holds_range _ _ (M upper fu Fu)) as [xu [Eu [Bu Ru]]].
  unfold lookup_scalar in Llo, Lhi; rewrite El in Llo; rewrite Eu in Lhi; injection Llo as <-; injection Lhi as <-.
  rewrite <- (make_bits_half xl Bl), (loop_value_make_bits iw xl Bl) in Range.
  rewrite <- (make_bits_half xu Bu), (loop_value_make_bits iw xu Bu) in Range.
  apply sk_holds_intro; [exact W|cbn [sk_range sk_r sk_d sk_lo sk_hi]; rewrite Er, Ed in *; lia].
Qed.

End Domain.
