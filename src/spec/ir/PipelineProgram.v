(** * Pipeline program IR (kcert.program/v1) and decidable contract/provenance derivation.

    Represents a serial [@pipeline] module with explicit public parameters,
    fresh internal scratch allocations ([memref.alloc]), static-offset unit-stride
    slices ([memref.subview]), restricted scaled index arguments ([PScaledArg]),
    and ordered serial stage calls ([func.call]).

    Provides decidable well-formedness, overflow checking, static interval
    disjointness, automatic per-stage contract derivation, producer provenance
    derivation, stage independence checking (no RAW/WAR/WAW), and dead internal
    stage checking, together with soundness proofs for each checker. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
Import ListNotations.
Open Scope Z_scope.

(** ** Pipeline index arguments (restricted to avoid general host-side arithmetic). *)
Inductive pipeline_index_arg :=
  | PConst (value : Z)
  | PArg (param : nat)
  | PScaledArg (param : nat) (stride : Z).

Definition pipeline_index_arg_eqb (a b : pipeline_index_arg) : bool :=
  match a, b with
  | PConst x, PConst y => Z.eqb x y
  | PArg x, PArg y => Nat.eqb x y
  | PScaledArg px sx, PScaledArg py sy => Nat.eqb px py && Z.eqb sx sy
  | _, _ => false
  end.

Lemma pipeline_index_arg_eqb_spec : forall a b,
  pipeline_index_arg_eqb a b = true <-> a = b.
Proof.
  intros [x|x|px sx] [y|y|py sy]; cbn; split; intro H; try discriminate; try congruence.
  - apply Z.eqb_eq in H; subst; reflexivity.
  - inversion H; subst; apply Z.eqb_refl.
  - apply Nat.eqb_eq in H; subst; reflexivity.
  - inversion H; subst; apply Nat.eqb_refl.
  - apply Bool.andb_true_iff in H as [Hp Hs].
    apply Nat.eqb_eq in Hp; apply Z.eqb_eq in Hs; subst; reflexivity.
  - inversion H; subst; rewrite Nat.eqb_refl, Z.eqb_refl; reflexivity.
Qed.

(** ** Pipeline buffers: public parameters, internal allocations, and static subviews. *)
Inductive pipeline_buffer :=
  | PublicBuffer (param : nat) (elem : storage_width) (extent : Z)
  | InternalAlloc (alloc_id : nat) (elem : storage_width) (extent : Z)
  | SubviewSlice (base : nat) (offset : Z) (len : Z).

Inductive pipeline_stage_arg :=
  | StageBufferArg (buf : nat)
  | StageIndexArg (idx : pipeline_index_arg)
  | StageFloatArg (param : nat).

Record pipeline_stage_call := {
  psc_id : string;
  psc_symbol : string;
  psc_args : list pipeline_stage_arg;
  psc_reads : list nat;
  psc_writes : list nat;
}.

Record pipeline_program := {
  pp_public_arity : nat;
  pp_buffers : list pipeline_buffer;
  pp_public_buffers : list buffer_requirement;
  pp_scalars : list scalar_requirement;
  pp_separations : list (nat * nat);
  pp_stages : list pipeline_stage_call;
}.

Inductive pipeline_producer :=
  | PProducerCaller
  | PProducerStage (stage_index : nat).

Definition pipeline_producer_eqb (a b : pipeline_producer) : bool :=
  match a, b with
  | PProducerCaller, PProducerCaller => true
  | PProducerStage x, PProducerStage y => Nat.eqb x y
  | _, _ => false
  end.

(** ** Buffer resolution: resolves any [PublicBuffer], [InternalAlloc], or acyclic
    chain of [SubviewSlice]s to its root allocation and static element interval. *)
Record resolved_buffer := {
  rb_root_id : nat;
  rb_is_internal : bool;
  rb_public_param : option nat;
  rb_internal_alloc : option nat;
  rb_elem : storage_width;
  rb_offset : Z;
  rb_len : Z;
  rb_base_extent : Z;
}.

Fixpoint resolve_buffer_fuel (fuel : nat) (buffers : list pipeline_buffer) (buf_id : nat)
  : option resolved_buffer :=
  match fuel with
  | O => None
  | S rest =>
      match nth_error buffers buf_id with
      | None => None
      | Some (PublicBuffer param elem extent) =>
          if 0 <? extent then
            Some {| rb_root_id := buf_id; rb_is_internal := false;
                    rb_public_param := Some param; rb_internal_alloc := None;
                    rb_elem := elem; rb_offset := 0; rb_len := extent;
                    rb_base_extent := extent |}
          else None
      | Some (InternalAlloc aid elem extent) =>
          if 0 <? extent then
            Some {| rb_root_id := buf_id; rb_is_internal := true;
                    rb_public_param := None; rb_internal_alloc := Some aid;
                    rb_elem := elem; rb_offset := 0; rb_len := extent;
                    rb_base_extent := extent |}
          else None
      | Some (SubviewSlice base off len) =>
          if (base <? buf_id)%nat && (0 <=? off) && (0 <? len) then
            match resolve_buffer_fuel rest buffers base with
            | Some rb =>
                if off + len <=? rb_len rb then
                  Some {| rb_root_id := rb_root_id rb;
                          rb_is_internal := rb_is_internal rb;
                          rb_public_param := rb_public_param rb;
                          rb_internal_alloc := rb_internal_alloc rb;
                          rb_elem := rb_elem rb;
                          rb_offset := rb_offset rb + off;
                          rb_len := len;
                          rb_base_extent := rb_base_extent rb |}
                else None
            | None => None
            end
          else None
      end
  end.

Definition resolve_buffer (buffers : list pipeline_buffer) (buf_id : nat) : option resolved_buffer :=
  resolve_buffer_fuel (S buf_id) buffers buf_id.

Lemma resolve_buffer_fuel_bounds : forall fuel buffers buf_id rb,
  resolve_buffer_fuel fuel buffers buf_id = Some rb ->
  0 <= rb_offset rb /\ 0 < rb_len rb /\ rb_offset rb + rb_len rb <= rb_base_extent rb.
Proof.
  induction fuel as [|rest IH]; intros buffers buf_id rb H; cbn [resolve_buffer_fuel] in H; [discriminate|].
  destruct (nth_error buffers buf_id) as [[p elem ext|aid elem ext|base off len]|]; [| | |discriminate].
  - destruct (0 <? ext) eqn:Hext; [|discriminate].
    injection H as <-; cbn; apply Z.ltb_lt in Hext; lia.
  - destruct (0 <? ext) eqn:Hext; [|discriminate].
    injection H as <-; cbn; apply Z.ltb_lt in Hext; lia.
  - destruct (base <? buf_id)%nat eqn:Hb; cbn in H; [|discriminate].
    destruct (0 <=? off) eqn:Hoff; cbn in H; [|discriminate].
    destruct (0 <? len) eqn:Hlen; cbn in H; [|discriminate].
    apply Z.leb_le in Hoff; apply Z.ltb_lt in Hlen.
    destruct (resolve_buffer_fuel rest buffers base) as [rb0|] eqn:Hbase; [|discriminate].
    destruct (off + len <=? rb_len rb0) eqn:Hfit; [|discriminate].
    apply Z.leb_le in Hfit.
    injection H as <-; cbn.
    destruct (IH _ _ _ Hbase) as [Ho0 [Hl0 Hle0]]; lia.
Qed.

Lemma resolve_buffer_bounds : forall buffers buf_id rb,
  resolve_buffer buffers buf_id = Some rb ->
  0 <= rb_offset rb /\ 0 < rb_len rb /\ rb_offset rb + rb_len rb <= rb_base_extent rb.
Proof. intros buffers buf_id rb H; eapply resolve_buffer_fuel_bounds; exact H. Qed.

Lemma resolve_buffer_fuel_root_tag : forall fuel buffers buf_id rb,
  resolve_buffer_fuel fuel buffers buf_id = Some rb ->
  (rb_is_internal rb = false -> exists p, rb_public_param rb = Some p /\ rb_internal_alloc rb = None) /\
  (rb_is_internal rb = true -> exists aid, rb_internal_alloc rb = Some aid /\ rb_public_param rb = None).
Proof.
  induction fuel as [|rest IH]; intros buffers buf_id rb H; cbn [resolve_buffer_fuel] in H; [discriminate|].
  destruct (nth_error buffers buf_id) as [[p elem ext|aid elem ext|base off len]|]; [| | |discriminate].
  - destruct (0 <? ext); [|discriminate]; injection H as <-; cbn; split; intro E; [exists p; auto|discriminate E].
  - destruct (0 <? ext); [|discriminate]; injection H as <-; cbn; split; intro E; [discriminate E|exists aid; auto].
  - destruct (base <? buf_id)%nat; cbn in H; [|discriminate].
    destruct (0 <=? off); cbn in H; [|discriminate].
    destruct (0 <? len); cbn in H; [|discriminate].
    destruct (resolve_buffer_fuel rest buffers base) as [rb0|] eqn:Hbase; [|discriminate].
    destruct (off + len <=? rb_len rb0); [|discriminate].
    injection H as <-; cbn; eapply IH; exact Hbase.
Qed.

(** ** Static interval disjointness and buffer separation. *)
Definition intervals_disjointb (off1 len1 off2 len2 : Z) : bool :=
  (off1 + len1 <=? off2) || (off2 + len2 <=? off1).

Lemma intervals_disjointb_spec : forall off1 len1 off2 len2,
  intervals_disjointb off1 len1 off2 len2 = true <->
  (off1 + len1 <= off2 \/ off2 + len2 <= off1).
Proof.
  intros; unfold intervals_disjointb; rewrite Bool.orb_true_iff, !Z.leb_le; tauto.
Qed.

Theorem subview_disjoint_elements : forall off1 len1 off2 len2 i1 i2,
  intervals_disjointb off1 len1 off2 len2 = true ->
  0 <= i1 < len1 -> 0 <= i2 < len2 ->
  off1 + i1 <> off2 + i2.
Proof.
  intros off1 len1 off2 len2 i1 i2 Hdisj Hi1 Hi2.
  apply intervals_disjointb_spec in Hdisj; lia.
Qed.

Theorem subview_disjoint_bytes : forall elem off1 len1 off2 len2 i1 i2 d1 d2,
  intervals_disjointb off1 len1 off2 len2 = true ->
  0 <= i1 < len1 -> 0 <= i2 < len2 ->
  0 <= d1 < Z.of_nat (storage_bytes elem) ->
  0 <= d2 < Z.of_nat (storage_bytes elem) ->
  Z.of_nat (storage_bytes elem) * (off1 + i1) + d1 <>
  Z.of_nat (storage_bytes elem) * (off2 + i2) + d2.
Proof.
  intros elem off1 len1 off2 len2 i1 i2 d1 d2 Hdisj Hi1 Hi2 Hd1 Hd2.
  assert (Hpos : 0 < Z.of_nat (storage_bytes elem)) by (destruct elem; cbn; lia).
  apply intervals_disjointb_spec in Hdisj; nia.
Qed.

Definition pair_in_separationsb (seps : list (nat * nat)) (p1 p2 : nat) : bool :=
  existsb (fun pair =>
    (Nat.eqb (fst pair) p1 && Nat.eqb (snd pair) p2) ||
    (Nat.eqb (fst pair) p2 && Nat.eqb (snd pair) p1)) seps.

Lemma pair_in_separationsb_spec : forall seps p1 p2,
  pair_in_separationsb seps p1 p2 = true <->
  (In (p1, p2) seps \/ In (p2, p1) seps).
Proof.
  intros seps p1 p2; unfold pair_in_separationsb; rewrite existsb_exists; split.
  - intros [[a b] [Hin Hmatch]]; cbn in Hmatch.
    rewrite Bool.orb_true_iff, !Bool.andb_true_iff, !Nat.eqb_eq in Hmatch.
    destruct Hmatch as [[-> ->]|[-> ->]]; [left|right]; exact Hin.
  - intros [Hin|Hin]; [exists (p1, p2)|exists (p2, p1)]; split; try exact Hin; cbn;
      rewrite !Nat.eqb_refl; cbn; [reflexivity|rewrite Bool.orb_true_r; reflexivity].
Qed.

Lemma pair_in_separationsb_sym : forall seps p1 p2,
  pair_in_separationsb seps p1 p2 = pair_in_separationsb seps p2 p1.
Proof.
  intros seps p1 p2; destruct (pair_in_separationsb seps p1 p2) eqn:E1;
    destruct (pair_in_separationsb seps p2 p1) eqn:E2; try reflexivity.
  - apply pair_in_separationsb_spec in E1; destruct E1 as [H|H];
      assert (T : pair_in_separationsb seps p2 p1 = true) by (apply pair_in_separationsb_spec; auto);
      congruence.
  - apply pair_in_separationsb_spec in E2; destruct E2 as [H|H];
      assert (T : pair_in_separationsb seps p1 p2 = true) by (apply pair_in_separationsb_spec; auto);
      congruence.
Qed.

Definition roots_separatedb (seps : list (nat * nat)) (r1 r2 : resolved_buffer) : bool :=
  if Nat.eqb (rb_root_id r1) (rb_root_id r2) then false
  else if rb_is_internal r1 || rb_is_internal r2 then true
  else match rb_public_param r1, rb_public_param r2 with
       | Some p1, Some p2 => pair_in_separationsb seps p1 p2
       | _, _ => false
       end.

Lemma roots_separatedb_sym : forall seps r1 r2,
  roots_separatedb seps r1 r2 = roots_separatedb seps r2 r1.
Proof.
  intros seps r1 r2; unfold roots_separatedb.
  rewrite Nat.eqb_sym, Bool.orb_comm.
  destruct (Nat.eqb (rb_root_id r2) (rb_root_id r1)); [reflexivity|].
  destruct (rb_is_internal r2 || rb_is_internal r1); [reflexivity|].
  destruct (rb_public_param r1), (rb_public_param r2); try reflexivity.
  apply pair_in_separationsb_sym.
Qed.

Definition buffers_disjointb (prog : pipeline_program) (b1 b2 : nat) : bool :=
  match resolve_buffer (pp_buffers prog) b1, resolve_buffer (pp_buffers prog) b2 with
  | Some r1, Some r2 =>
      if roots_separatedb (pp_separations prog) r1 r2 then true
      else if Nat.eqb (rb_root_id r1) (rb_root_id r2) then
        intervals_disjointb (rb_offset r1) (rb_len r1) (rb_offset r2) (rb_len r2)
      else false
  | _, _ => false
  end.

Lemma buffers_disjointb_sym : forall prog b1 b2,
  buffers_disjointb prog b1 b2 = buffers_disjointb prog b2 b1.
Proof.
  intros prog b1 b2; unfold buffers_disjointb.
  destruct (resolve_buffer (pp_buffers prog) b1) as [r1|];
    destruct (resolve_buffer (pp_buffers prog) b2) as [r2|]; try reflexivity.
  rewrite roots_separatedb_sym, Nat.eqb_sym.
  destruct (roots_separatedb (pp_separations prog) r2 r1); [reflexivity|].
  destruct (Nat.eqb (rb_root_id r2) (rb_root_id r1)); [|reflexivity].
  unfold intervals_disjointb; rewrite Bool.orb_comm; reflexivity.
Qed.

(** Semantic meaning of buffer allocation mapping: every root buffer gets a
    runtime allocation ID; internal allocations are fresh and pairwise distinct
    from all other root allocations, and separated public parameters have
    distinct runtime allocation IDs. *)
Definition root_alloc_map_valid (prog : pipeline_program) (alloc_of_root : nat -> nat) : Prop :=
  forall b1 b2 r1 r2,
    resolve_buffer (pp_buffers prog) b1 = Some r1 ->
    resolve_buffer (pp_buffers prog) b2 = Some r2 ->
    roots_separatedb (pp_separations prog) r1 r2 = true ->
    alloc_of_root (rb_root_id r1) <> alloc_of_root (rb_root_id r2).

Definition buffer_byte_in_range (alloc_of_root : nat -> nat) (r : resolved_buffer) (aid : nat) (byte_off : Z) : Prop :=
  aid = alloc_of_root (rb_root_id r) /\
  Z.of_nat (storage_bytes (rb_elem r)) * rb_offset r <= byte_off <
  Z.of_nat (storage_bytes (rb_elem r)) * (rb_offset r + rb_len r).

Lemma resolve_buffer_fuel_root_elem : forall fuel buffers buf_id rb,
  resolve_buffer_fuel fuel buffers buf_id = Some rb ->
  exists root_buf, nth_error buffers (rb_root_id rb) = Some root_buf /\
    match root_buf with
    | PublicBuffer _ elem _ | InternalAlloc _ elem _ => rb_elem rb = elem
    | SubviewSlice _ _ _ => False
    end.
Proof.
  induction fuel as [|rest IH]; intros buffers buf_id rb H; cbn [resolve_buffer_fuel] in H; [discriminate|].
  destruct (nth_error buffers buf_id) as [[p elem ext|aid elem ext|base off len]|] eqn:Enth; [| | |discriminate].
  - destruct (0 <? ext); [|discriminate]; injection H as <-; cbn; eexists; split; [exact Enth|reflexivity].
  - destruct (0 <? ext); [|discriminate]; injection H as <-; cbn; eexists; split; [exact Enth|reflexivity].
  - destruct (base <? buf_id)%nat; cbn in H; [|discriminate].
    destruct (0 <=? off); cbn in H; [|discriminate].
    destruct (0 <? len); cbn in H; [|discriminate].
    destruct (resolve_buffer_fuel rest buffers base) as [rb0|] eqn:Hbase; [|discriminate].
    destruct (off + len <=? rb_len rb0); [|discriminate].
    injection H as <-; cbn; eapply IH; exact Hbase.
Qed.

Theorem buffers_disjoint_sound : forall prog alloc_of_root b1 b2 r1 r2 aid byte_off,
  root_alloc_map_valid prog alloc_of_root ->
  buffers_disjointb prog b1 b2 = true ->
  resolve_buffer (pp_buffers prog) b1 = Some r1 ->
  resolve_buffer (pp_buffers prog) b2 = Some r2 ->
  buffer_byte_in_range alloc_of_root r1 aid byte_off ->
  ~ buffer_byte_in_range alloc_of_root r2 aid byte_off.
Proof.
  intros prog alloc_of_root b1 b2 r1 r2 aid byte_off Hvalid Hdisj Hr1 Hr2 [Ha1 Hb1] [Ha2 Hb2].
  unfold buffers_disjointb in Hdisj; rewrite Hr1, Hr2 in Hdisj.
  destruct (roots_separatedb (pp_separations prog) r1 r2) eqn:Hsep.
  - pose proof (Hvalid b1 b2 r1 r2 Hr1 Hr2 Hsep) as Hneq; congruence.
  - destruct (Nat.eqb (rb_root_id r1) (rb_root_id r2)) eqn:Hroot; [|discriminate].
    apply Nat.eqb_eq in Hroot.
    destruct (resolve_buffer_fuel_root_elem _ _ _ _ Hr1) as [buf1 [En1 He1]].
    destruct (resolve_buffer_fuel_root_elem _ _ _ _ Hr2) as [buf2 [En2 He2]].
    rewrite Hroot in En1; rewrite En1 in En2; injection En2 as <-.
    assert (Helem : rb_elem r1 = rb_elem r2).
    { destruct buf1; try contradiction; congruence. }
    rewrite Helem in Hb1.
    apply intervals_disjointb_spec in Hdisj.
    assert (Hpos : 0 < Z.of_nat (storage_bytes (rb_elem r2))) by (destruct (rb_elem r2); cbn; lia).
    nia.
Qed.

(** ** Overflow checking and derived bounds for [pipeline_index_arg]. *)
Definition u64_modulus : Z := 2 ^ 64.

Lemma u64_modulus_eq_index64 : u64_modulus = scalar_modulus Index64 Index.
Proof. reflexivity. Qed.

Fixpoint lookup_scalar_req (reqs : list scalar_requirement) (param : nat) : option scalar_requirement :=
  match reqs with
  | [] => None
  | r :: rest => if Nat.eqb (scalar_argument r) param then Some r else lookup_scalar_req rest param
  end.

Lemma lookup_scalar_req_in : forall reqs param r,
  lookup_scalar_req reqs param = Some r ->
  In r reqs /\ scalar_argument r = param.
Proof.
  induction reqs as [|h t IH]; intros param r H; cbn in H; [discriminate|].
  destruct (Nat.eqb (scalar_argument h) param) eqn:E.
  - apply Nat.eqb_eq in E; injection H as <-; split; [left; reflexivity|exact E].
  - destruct (IH param r H) as [Hin Heq]; split; [right; exact Hin|exact Heq].
Qed.

Definition check_scaled_arg_overflow (lower upper stride : Z) : bool :=
  (0 <? stride) && (0 <=? lower) && (lower <=? upper) && (upper * stride <? u64_modulus).

Definition derive_index_bounds (reqs : list scalar_requirement) (idx : pipeline_index_arg) : option (Z * Z) :=
  match idx with
  | PConst c =>
      if (0 <=? c) && (c <? u64_modulus) then Some (c, c) else None
  | PArg p =>
      match lookup_scalar_req reqs p with
      | Some r =>
          if (0 <=? scalar_lower r) && (scalar_lower r <=? scalar_upper r) && (scalar_upper r <? u64_modulus)
          then Some (scalar_lower r, scalar_upper r)
          else None
      | None => None
      end
  | PScaledArg p stride =>
      match lookup_scalar_req reqs p with
      | Some r =>
          if check_scaled_arg_overflow (scalar_lower r) (scalar_upper r) stride
          then Some (scalar_lower r * stride, scalar_upper r * stride)
          else None
      | None => None
      end
  end.

Definition eval_pipeline_index (env : nat -> option Z) (idx : pipeline_index_arg) : option Z :=
  match idx with
  | PConst c => Some c
  | PArg p => env p
  | PScaledArg p stride =>
      match env p with
      | Some v => Some (v * stride)
      | None => None
      end
  end.

Definition scalar_env_satisfies (reqs : list scalar_requirement) (env : nat -> option Z) : Prop :=
  forall r, In r reqs ->
    exists v, env (scalar_argument r) = Some v /\ scalar_lower r <= v <= scalar_upper r.

Theorem scaled_arg_bounds_sound : forall lower upper stride v,
  check_scaled_arg_overflow lower upper stride = true ->
  lower <= v <= upper ->
  0 <= lower * stride /\
  lower * stride <= v * stride <= upper * stride /\
  0 <= v * stride < u64_modulus.
Proof.
  intros lower upper stride v Hchk Hv.
  unfold check_scaled_arg_overflow in Hchk.
  repeat rewrite Bool.andb_true_iff in Hchk.
  destruct Hchk as [[[Hs Hlo] Hlu] Hhi].
  apply Z.ltb_lt in Hs, Hhi; apply Z.leb_le in Hlo, Hlu.
  nia.
Qed.

Theorem derive_index_bounds_sound : forall reqs env idx lo hi,
  scalar_env_satisfies reqs env ->
  derive_index_bounds reqs idx = Some (lo, hi) ->
  exists v, eval_pipeline_index env idx = Some v /\
            0 <= lo /\ lo <= v <= hi /\ hi < u64_modulus.
Proof.
  intros reqs env [c|p|p stride] lo hi Henv Hder; cbn [derive_index_bounds] in Hder.
  - destruct ((0 <=? c) && (c <? u64_modulus)) eqn:E; [|discriminate].
    apply Bool.andb_true_iff in E as [H0 Hhi]; apply Z.leb_le in H0; apply Z.ltb_lt in Hhi.
    injection Hder as <- <-; exists c; cbn [eval_pipeline_index]; split; [reflexivity|lia].
  - destruct (lookup_scalar_req reqs p) as [r|] eqn:Hlu; [|discriminate].
    destruct ((0 <=? scalar_lower r) && (scalar_lower r <=? scalar_upper r) && (scalar_upper r <? u64_modulus)) eqn:E;
      [|discriminate].
    repeat rewrite Bool.andb_true_iff in E; destruct E as [[H0 Hlu'] Hhi].
    apply Z.leb_le in H0, Hlu'; apply Z.ltb_lt in Hhi.
    injection Hder as <- <-.
    destruct (lookup_scalar_req_in _ _ _ Hlu) as [Hin Harg].
    destruct (Henv r Hin) as [v [Ev Hv]]; rewrite Harg in Ev.
    exists v; cbn [eval_pipeline_index]; split; [exact Ev|lia].
  - destruct (lookup_scalar_req reqs p) as [r|] eqn:Hlu; [|discriminate].
    destruct (check_scaled_arg_overflow (scalar_lower r) (scalar_upper r) stride) eqn:Hov; [|discriminate].
    injection Hder as <- <-.
    destruct (lookup_scalar_req_in _ _ _ Hlu) as [Hin Harg].
    destruct (Henv r Hin) as [v [Ev Hv]]; rewrite Harg in Ev.
    pose proof (scaled_arg_bounds_sound _ _ _ _ Hov Hv) as [H0 [Hmid [_ Hhi']]].
    unfold check_scaled_arg_overflow in Hov; repeat rewrite Bool.andb_true_iff in Hov.
    destruct Hov as [[[_ _] _] Hupper]; apply Z.ltb_lt in Hupper.
    exists (v * stride); cbn [eval_pipeline_index]; rewrite Ev; split; [reflexivity|lia].
Qed.

(** ** Well-formedness checker for [@pipeline]. *)
Fixpoint lookup_buffer_req (reqs : list buffer_requirement) (param : nat) : option buffer_requirement :=
  match reqs with
  | [] => None
  | r :: rest => if Nat.eqb (buffer_argument r) param then Some r else lookup_buffer_req rest param
  end.

Lemma lookup_buffer_req_in : forall reqs param r,
  lookup_buffer_req reqs param = Some r ->
  In r reqs /\ buffer_argument r = param.
Proof.
  induction reqs as [|h t IH]; intros param r H; cbn in H; [discriminate|].
  destruct (Nat.eqb (buffer_argument h) param) eqn:E.
  - apply Nat.eqb_eq in E; injection H as <-; split; [left; reflexivity|exact E].
  - destruct (IH param r H) as [Hin Heq]; split; [right; exact Hin|exact Heq].
Qed.

Fixpoint nodup_stringb (xs : list string) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (existsb (String.eqb x) rest) && nodup_stringb rest
  end.

Lemma nodup_stringb_sound : forall xs, nodup_stringb xs = true -> NoDup xs.
Proof.
  induction xs as [|x rest IH]; intro H; [constructor|].
  cbn in H; apply Bool.andb_true_iff in H as [Hnot Hrest].
  constructor; [|apply IH; exact Hrest].
  intro Hin; apply Bool.negb_true_iff in Hnot.
  assert (T : existsb (String.eqb x) rest = true).
  { apply existsb_exists; exists x; split; [exact Hin|apply String.eqb_refl]. }
  congruence.
Qed.

Fixpoint nodup_natb (xs : list nat) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (existsb (Nat.eqb x) rest) && nodup_natb rest
  end.

Lemma nodup_natb_sound : forall xs, nodup_natb xs = true -> NoDup xs.
Proof.
  induction xs as [|x rest IH]; intro H; [constructor|].
  cbn in H; apply Bool.andb_true_iff in H as [Hnot Hrest].
  constructor; [|apply IH; exact Hrest].
  intro Hin; apply Bool.negb_true_iff in Hnot.
  assert (T : existsb (Nat.eqb x) rest = true).
  { apply existsb_exists; exists x; split; [exact Hin|apply Nat.eqb_refl]. }
  congruence.
Qed.

Definition stage_arg_is_bufferb (args : list pipeline_stage_arg) (pos : nat) : bool :=
  match nth_error args pos with
  | Some (StageBufferArg _) => true
  | _ => false
  end.

Definition stage_arg_wfb (prog : pipeline_program) (arg : pipeline_stage_arg) : bool :=
  match arg with
  | StageBufferArg b =>
      match resolve_buffer (pp_buffers prog) b with
      | Some _ => true
      | None => false
      end
  | StageIndexArg idx =>
      match derive_index_bounds (pp_scalars prog) idx with
      | Some _ => true
      | None => false
      end
  | StageFloatArg p => (p <? pp_public_arity prog)%nat
  end.

Definition buffer_entry_wfb (prog : pipeline_program) (idx : nat) (buf : pipeline_buffer) : bool :=
  match buf with
  | PublicBuffer p _ ext =>
      (p <? pp_public_arity prog)%nat && (0 <? ext) &&
      match lookup_buffer_req (pp_public_buffers prog) p with
      | Some req => 0 <? buffer_alignment req
      | None => false
      end
  | InternalAlloc _ _ ext => 0 <? ext
  | SubviewSlice base off len =>
      (base <? idx)%nat && (0 <=? off) && (0 <? len) &&
      match resolve_buffer (pp_buffers prog) base with
      | Some rb => off + len <=? rb_len rb
      | None => false
      end
  end.

Fixpoint buffers_wfb_aux (prog : pipeline_program) (idx : nat) (bufs : list pipeline_buffer) : bool :=
  match bufs with
  | [] => true
  | b :: rest => buffer_entry_wfb prog idx b && buffers_wfb_aux prog (S idx) rest
  end.

Definition internal_alloc_ids (bufs : list pipeline_buffer) : list nat :=
  flat_map (fun b => match b with InternalAlloc aid _ _ => [aid] | _ => [] end) bufs.

Definition stage_call_wfb (prog : pipeline_program) (call : pipeline_stage_call) : bool :=
  negb (String.eqb (psc_id call) ""%string) &&
  negb (String.eqb (psc_symbol call) ""%string) &&
  forallb (stage_arg_wfb prog) (psc_args call) &&
  forallb (stage_arg_is_bufferb (psc_args call)) (psc_reads call) &&
  forallb (stage_arg_is_bufferb (psc_args call)) (psc_writes call).

Definition pipeline_program_wfb (prog : pipeline_program) : bool :=
  buffers_wfb_aux prog 0 (pp_buffers prog) &&
  nodup_natb (internal_alloc_ids (pp_buffers prog)) &&
  nodup_stringb (map psc_id (pp_stages prog)) &&
  forallb (stage_call_wfb prog) (pp_stages prog).

Lemma pipeline_program_wf_unique_stage_ids : forall prog,
  pipeline_program_wfb prog = true ->
  NoDup (map psc_id (pp_stages prog)).
Proof.
  intros prog H; unfold pipeline_program_wfb in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[[_ _] Hids] _].
  apply nodup_stringb_sound; exact Hids.
Qed.

Lemma pipeline_program_wf_unique_internal_ids : forall prog,
  pipeline_program_wfb prog = true ->
  NoDup (internal_alloc_ids (pp_buffers prog)).
Proof.
  intros prog H; unfold pipeline_program_wfb in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[[_ Hids] _] _].
  apply nodup_natb_sound; exact Hids.
Qed.

(** ** Automatic per-stage contract derivation from [@pipeline] + program contract. *)
Definition internal_default_alignment : Z := 256.

Definition effective_alignment (base_align : Z) (elem : storage_width) (offset : Z) : Z :=
  let elem_bytes := Z.of_nat (storage_bytes elem) in
  if (elem_bytes * offset) mod base_align =? 0 then base_align else elem_bytes.

Lemma effective_alignment_positive : forall base_align elem offset,
  0 < base_align -> 0 < effective_alignment base_align elem offset.
Proof.
  intros base_align elem offset Hpos; unfold effective_alignment.
  destruct ((Z.of_nat (storage_bytes elem) * offset) mod base_align =? 0);
    [exact Hpos | destruct elem; cbn; lia].
Qed.

Fixpoint derive_stage_scalars_aux (reqs : list scalar_requirement) (pos : nat)
  (args : list pipeline_stage_arg) : option (list scalar_requirement) :=
  match args with
  | [] => Some []
  | StageBufferArg _ :: rest | StageFloatArg _ :: rest => derive_stage_scalars_aux reqs (S pos) rest
  | StageIndexArg idx :: rest =>
      match derive_index_bounds reqs idx, derive_stage_scalars_aux reqs (S pos) rest with
      | Some (lo, hi), Some tail =>
          Some ({| scalar_argument := pos; scalar_lower := lo; scalar_upper := hi |} :: tail)
      | _, _ => None
      end
  end.

Definition derive_stage_scalars (prog : pipeline_program) (call : pipeline_stage_call)
  : option (list scalar_requirement) :=
  derive_stage_scalars_aux (pp_scalars prog) 0 (psc_args call).

Definition pos_in_listb (xs : list nat) (pos : nat) : bool :=
  existsb (Nat.eqb pos) xs.

Definition derive_one_buffer_req (prog : pipeline_program) (call : pipeline_stage_call)
  (pos : nat) (buf_id : nat) : option buffer_requirement :=
  match resolve_buffer (pp_buffers prog) buf_id with
  | None => None
  | Some rb =>
      let readable := pos_in_listb (psc_reads call) pos in
      let writable := pos_in_listb (psc_writes call) pos in
      let byte_len := Z.of_nat (storage_bytes (rb_elem rb)) * rb_len rb in
      let full_init :=
        if readable then
          [{| initialized_start := ContractViewOffset pos;
              initialized_length := ContractConstant byte_len |}]
        else [] in
      if rb_is_internal rb then
        Some {| buffer_argument := pos;
                buffer_alignment := effective_alignment internal_default_alignment (rb_elem rb) (rb_offset rb);
                buffer_readable := readable;
                buffer_writable := writable;
                buffer_initialized := full_init |}
      else
        match rb_public_param rb with
        | None => None
        | Some p =>
            match lookup_buffer_req (pp_public_buffers prog) p with
            | None => None
            | Some pub_req =>
                Some {| buffer_argument := pos;
                        buffer_alignment := effective_alignment (buffer_alignment pub_req) (rb_elem rb) (rb_offset rb);
                        buffer_readable := readable;
                        buffer_writable := writable;
                        buffer_initialized := full_init |}
            end
        end
  end.

Fixpoint derive_stage_buffers_aux (prog : pipeline_program) (call : pipeline_stage_call)
  (pos : nat) (args : list pipeline_stage_arg) : option (list buffer_requirement) :=
  match args with
  | [] => Some []
  | StageIndexArg _ :: rest | StageFloatArg _ :: rest => derive_stage_buffers_aux prog call (S pos) rest
  | StageBufferArg b :: rest =>
      match derive_one_buffer_req prog call pos b, derive_stage_buffers_aux prog call (S pos) rest with
      | Some br, Some tail => Some (br :: tail)
      | _, _ => None
      end
  end.

Definition derive_stage_buffers (prog : pipeline_program) (call : pipeline_stage_call)
  : option (list buffer_requirement) :=
  derive_stage_buffers_aux prog call 0 (psc_args call).

Fixpoint indexed_buffer_args_aux (pos : nat) (args : list pipeline_stage_arg) : list (nat * nat) :=
  match args with
  | [] => []
  | StageBufferArg b :: rest => (pos, b) :: indexed_buffer_args_aux (S pos) rest
  | StageIndexArg _ :: rest | StageFloatArg _ :: rest => indexed_buffer_args_aux (S pos) rest
  end.

Fixpoint pairs_of_list {A : Type} (xs : list A) : list (A * A) :=
  match xs with
  | [] => []
  | x :: rest => map (fun y => (x, y)) rest ++ pairs_of_list rest
  end.

Definition derive_stage_separations (prog : pipeline_program) (call : pipeline_stage_call) : list (nat * nat) :=
  let bargs := indexed_buffer_args_aux 0 (psc_args call) in
  flat_map (fun '((p1, b1), (p2, b2)) =>
    match resolve_buffer (pp_buffers prog) b1, resolve_buffer (pp_buffers prog) b2 with
    | Some r1, Some r2 =>
        if roots_separatedb (pp_separations prog) r1 r2 then [(p1, p2)] else []
    | _, _ => []
    end) (pairs_of_list bargs).

Definition derive_stage_contract (prog : pipeline_program) (call : pipeline_stage_call)
  : option input_contract_schema :=
  match derive_stage_scalars prog call, derive_stage_buffers prog call with
  | Some scalars, Some buffers =>
      Some {| contract_scalars := scalars;
              contract_buffers := buffers;
              contract_separations := derive_stage_separations prog call |}
  | _, _ => None
  end.

Lemma indexed_buffer_args_nth : forall args pos p b,
  In (p, b) (indexed_buffer_args_aux pos args) ->
  (pos <= p)%nat /\ nth_error args (p - pos) = Some (StageBufferArg b).
Proof.
  induction args as [|a rest IH]; intros pos p b Hin; cbn in Hin; [contradiction|].
  destruct a as [b0|idx|p0].
  - destruct Hin as [Heq|Hrest].
    + injection Heq as <- <-; split; [lia|rewrite Nat.sub_diag; reflexivity].
    + destruct (IH (S pos) p b Hrest) as [Hle Hnth].
      split; [lia|].
      replace (p - pos)%nat with (S (p - S pos))%nat by lia; exact Hnth.
  - destruct (IH (S pos) p b Hin) as [Hle Hnth].
    split; [lia|].
    replace (p - pos)%nat with (S (p - S pos))%nat by lia; exact Hnth.
  - destruct (IH (S pos) p b Hin) as [Hle Hnth].
    split; [lia|].
    replace (p - pos)%nat with (S (p - S pos))%nat by lia; exact Hnth.
Qed.

Lemma pairs_of_list_in : forall {A : Type} (xs : list A) x y,
  In (x, y) (pairs_of_list xs) -> In x xs /\ In y xs.
Proof.
  intros A xs; induction xs as [|h t IH]; intros x y Hin; cbn in Hin; [contradiction|].
  apply in_app_or in Hin as [Hmap|Hrest].
  - apply in_map_iff in Hmap as [z [Heq Hzt]]; injection Heq as <- <-; split; [left; reflexivity|right; exact Hzt].
  - destruct (IH x y Hrest) as [Hx Hy]; split; right; assumption.
Qed.

Theorem derive_stage_separations_sound : forall prog call alloc_of_root p1 p2,
  root_alloc_map_valid prog alloc_of_root ->
  In (p1, p2) (derive_stage_separations prog call) ->
  exists b1 b2 r1 r2,
    nth_error (psc_args call) p1 = Some (StageBufferArg b1) /\
    nth_error (psc_args call) p2 = Some (StageBufferArg b2) /\
    resolve_buffer (pp_buffers prog) b1 = Some r1 /\
    resolve_buffer (pp_buffers prog) b2 = Some r2 /\
    alloc_of_root (rb_root_id r1) <> alloc_of_root (rb_root_id r2).
Proof.
  intros prog call alloc_of_root p1 p2 Hvalid Hin.
  unfold derive_stage_separations in Hin.
  apply in_flat_map in Hin as [[ [q1 b1] [q2 b2] ] [Hpair Hemit]].
  destruct (resolve_buffer (pp_buffers prog) b1) as [r1|] eqn:Hr1; [|contradiction].
  destruct (resolve_buffer (pp_buffers prog) b2) as [r2|] eqn:Hr2; [|contradiction].
  destruct (roots_separatedb (pp_separations prog) r1 r2) eqn:Hsep; [|contradiction].
  destruct Hemit as [Heq|[]]; injection Heq as <- <-.
  destruct (pairs_of_list_in _ _ _ Hpair) as [Hin1 Hin2].
  destruct (indexed_buffer_args_nth _ _ _ _ Hin1) as [_ Hnth1].
  destruct (indexed_buffer_args_nth _ _ _ _ Hin2) as [_ Hnth2].
  rewrite Nat.sub_0_r in Hnth1, Hnth2.
  exists b1, b2, r1, r2; repeat split; try assumption.
  eapply Hvalid; eassumption.
Qed.

Lemma derive_stage_scalars_aux_sound : forall reqs env args pos derived,
  scalar_env_satisfies reqs env ->
  derive_stage_scalars_aux reqs pos args = Some derived ->
  forall sr, In sr derived ->
    exists idx v,
      (pos <= scalar_argument sr)%nat /\
      nth_error args (scalar_argument sr - pos) = Some (StageIndexArg idx) /\
      eval_pipeline_index env idx = Some v /\
      0 <= scalar_lower sr /\
      scalar_lower sr <= v <= scalar_upper sr /\
      scalar_upper sr < u64_modulus.
Proof.
  intros reqs env args; induction args as [|a rest IH]; intros pos derived Henv Hder sr Hin; cbn in Hder.
  - injection Hder as <-; contradiction.
  - destruct a as [b|idx|p0].
    + destruct (IH (S pos) derived Henv Hder sr Hin) as [idx' [v [Hle [Hnth Hrest]]]].
      exists idx', v; split; [lia|].
      replace (scalar_argument sr - pos)%nat with (S (scalar_argument sr - S pos))%nat by lia.
      split; [exact Hnth|exact Hrest].
    + destruct (derive_index_bounds reqs idx) as [[lo hi]|] eqn:Hbd; [|discriminate].
      destruct (derive_stage_scalars_aux reqs (S pos) rest) as [tail|] eqn:Htail; [|discriminate].
      injection Hder as <-.
      destruct Hin as [Heq|Hrest].
      * subst sr; cbn.
        destruct (derive_index_bounds_sound _ _ _ _ _ Henv Hbd) as [v [Ev [H0 [Hmid Hhi]]]].
        exists idx, v; split; [lia|]; rewrite Nat.sub_diag; cbn; repeat split; assumption || lia.
      * destruct (IH (S pos) tail Henv Htail sr Hrest) as [idx' [v [Hle [Hnth Hrest']]]].
        exists idx', v; split; [lia|].
        replace (scalar_argument sr - pos)%nat with (S (scalar_argument sr - S pos))%nat by lia.
        split; [exact Hnth|exact Hrest'].
    + destruct (IH (S pos) derived Henv Hder sr Hin) as [idx' [v [Hle [Hnth Hrest]]]].
      exists idx', v; split; [lia|].
      replace (scalar_argument sr - pos)%nat with (S (scalar_argument sr - S pos))%nat by lia.
      split; [exact Hnth|exact Hrest].
Qed.

Theorem derive_stage_scalars_sound : forall prog call env derived,
  scalar_env_satisfies (pp_scalars prog) env ->
  derive_stage_scalars prog call = Some derived ->
  forall sr, In sr derived ->
    exists idx v,
      nth_error (psc_args call) (scalar_argument sr) = Some (StageIndexArg idx) /\
      eval_pipeline_index env idx = Some v /\
      0 <= scalar_lower sr /\
      scalar_lower sr <= v <= scalar_upper sr /\
      scalar_upper sr < u64_modulus.
Proof.
  intros prog call env derived Henv Hder sr Hin.
  destruct (derive_stage_scalars_aux_sound _ _ _ 0 _ Henv Hder sr Hin) as [idx [v [_ [Hnth Hrest]]]].
  rewrite Nat.sub_0_r in Hnth; exists idx, v; split; [exact Hnth|exact Hrest].
Qed.

(** ** Producer provenance derivation (replaces manual [producers] declarations). *)
Definition stage_buffers_at (call : pipeline_stage_call) (positions : list nat) : list nat :=
  flat_map (fun pos =>
    match nth_error (psc_args call) pos with
    | Some (StageBufferArg b) => [b]
    | _ => []
    end) positions.

Definition stage_read_buffers (call : pipeline_stage_call) : list nat :=
  stage_buffers_at call (psc_reads call).

Definition stage_written_buffers (call : pipeline_stage_call) : list nat :=
  stage_buffers_at call (psc_writes call).

Definition stage_writes_overlappingb (prog : pipeline_program) (call : pipeline_stage_call) (buf : nat) : bool :=
  existsb (fun w => negb (buffers_disjointb prog buf w)) (stage_written_buffers call).

Fixpoint derive_buffer_producer_aux (prog : pipeline_program) (idx : nat)
  (earlier : list pipeline_stage_call) (buf : nat) (acc : pipeline_producer) : pipeline_producer :=
  match earlier with
  | [] => acc
  | s :: rest =>
      let acc' := if stage_writes_overlappingb prog s buf then PProducerStage idx else acc in
      derive_buffer_producer_aux prog (S idx) rest buf acc'
  end.

Definition derive_buffer_producer (prog : pipeline_program)
  (earlier : list pipeline_stage_call) (buf : nat) : pipeline_producer :=
  derive_buffer_producer_aux prog 0 earlier buf PProducerCaller.

Definition derive_stage_producers (prog : pipeline_program) (stage_idx : nat)
  : option (list (nat * pipeline_producer)) :=
  match nth_error (pp_stages prog) stage_idx with
  | None => None
  | Some call =>
      let earlier := firstn stage_idx (pp_stages prog) in
      Some (flat_map (fun pos =>
        match nth_error (psc_args call) pos with
        | Some (StageBufferArg b) => [(pos, derive_buffer_producer prog earlier b)]
        | _ => []
        end) (psc_reads call))
  end.

Lemma derive_buffer_producer_aux_caller : forall prog earlier idx buf acc,
  derive_buffer_producer_aux prog idx earlier buf acc = PProducerCaller ->
  acc = PProducerCaller /\
  forall k s, nth_error earlier k = Some s -> stage_writes_overlappingb prog s buf = false.
Proof.
  intros prog earlier; induction earlier as [|s rest IH]; intros idx buf acc H; cbn in H.
  - split; [exact H|intros [|k] ? E; discriminate].
  - destruct (stage_writes_overlappingb prog s buf) eqn:Hov.
    + destruct (IH (S idx) buf (PProducerStage idx) H) as [Heq _]; discriminate.
    + destruct (IH (S idx) buf acc H) as [Hacc Hlater].
      split; [exact Hacc|].
      intros [|k] s' E; cbn in E.
      * injection E as <-; exact Hov.
      * eapply Hlater; exact E.
Qed.

Theorem derive_buffer_producer_caller_sound : forall prog earlier buf,
  derive_buffer_producer prog earlier buf = PProducerCaller ->
  forall k s, nth_error earlier k = Some s ->
    forall w, In w (stage_written_buffers s) -> buffers_disjointb prog buf w = true.
Proof.
  intros prog earlier buf H k s Hnth w Hw.
  destruct (derive_buffer_producer_aux_caller _ _ _ _ _ H) as [_ Hnone].
  specialize (Hnone k s Hnth); unfold stage_writes_overlappingb in Hnone.
  destruct (buffers_disjointb prog buf w) eqn:E; [reflexivity|].
  assert (T : existsb (fun w0 => negb (buffers_disjointb prog buf w0)) (stage_written_buffers s) = true).
  { apply existsb_exists; exists w; split; [exact Hw|rewrite E; reflexivity]. }
  congruence.
Qed.

Lemma derive_buffer_producer_aux_stage : forall prog earlier idx buf acc j,
  derive_buffer_producer_aux prog idx earlier buf acc = PProducerStage j ->
  (acc = PProducerStage j /\
   forall k s, nth_error earlier k = Some s -> stage_writes_overlappingb prog s buf = false)
  \/
  (exists k s, (j = idx + k)%nat /\ nth_error earlier k = Some s /\
    stage_writes_overlappingb prog s buf = true /\
    forall k' s', (k < k')%nat -> nth_error earlier k' = Some s' ->
      stage_writes_overlappingb prog s' buf = false).
Proof.
  intros prog earlier; induction earlier as [|s rest IH]; intros idx buf acc j H; cbn in H.
  - left; split; [exact H|intros [|k] ? E; discriminate].
  - destruct (stage_writes_overlappingb prog s buf) eqn:Hov.
    + destruct (IH (S idx) buf (PProducerStage idx) j H) as [[Heq Hnone]|[k [s0 [Hj [Hnth [Hov0 Hlater]]]]]].
      * injection Heq as ->; right; exists 0%nat, s; repeat split; try lia; try assumption.
        intros [|k'] s' Hlt Hnth'; [lia|eapply Hnone; exact Hnth'].
      * right; exists (S k), s0; repeat split; try lia; try assumption.
        intros [|k'] s' Hlt Hnth'; [lia|eapply Hlater; [|exact Hnth']; lia].
    + destruct (IH (S idx) buf acc j H) as [[Hacc Hnone]|[k [s0 [Hj [Hnth [Hov0 Hlater]]]]]].
      * left; split; [exact Hacc|].
        intros [|k'] s' Hnth'; cbn in Hnth'; [injection Hnth' as <-; exact Hov|eapply Hnone; exact Hnth'].
      * right; exists (S k), s0; repeat split; try lia; try assumption.
        intros [|k'] s' Hlt Hnth'; [lia|eapply Hlater; [|exact Hnth']; lia].
Qed.

Theorem derive_buffer_producer_stage_sound : forall prog earlier buf j,
  derive_buffer_producer prog earlier buf = PProducerStage j ->
  exists s, nth_error earlier j = Some s /\
    stage_writes_overlappingb prog s buf = true /\
    forall k s', (j < k)%nat -> nth_error earlier k = Some s' ->
      forall w, In w (stage_written_buffers s') -> buffers_disjointb prog buf w = true.
Proof.
  intros prog earlier buf j H.
  destruct (derive_buffer_producer_aux_stage _ _ _ _ _ _ H) as [[Heq _]|[k [s [Hj [Hnth [Hov Hlater]]]]]];
    [discriminate|].
  cbn in Hj; subst j; exists s; repeat split; try assumption.
  intros k' s' Hlt Hnth' w Hw.
  specialize (Hlater k' s' Hlt Hnth'); unfold stage_writes_overlappingb in Hlater.
  destruct (buffers_disjointb prog buf w) eqn:E; [reflexivity|].
  assert (T : existsb (fun w0 => negb (buffers_disjointb prog buf w0)) (stage_written_buffers s') = true).
  { apply existsb_exists; exists w; split; [exact Hw|rewrite E; reflexivity]. }
  congruence.
Qed.

(** ** Stage conflict checking (RAW/WAR/WAW) for [reorder] and deadness checking for [prune_dead]. *)
Definition buffer_lists_disjointb (prog : pipeline_program) (xs ys : list nat) : bool :=
  forallb (fun x => forallb (fun y => buffers_disjointb prog x y) ys) xs.

Lemma buffer_lists_disjointb_spec : forall prog xs ys,
  buffer_lists_disjointb prog xs ys = true <->
  (forall x y, In x xs -> In y ys -> buffers_disjointb prog x y = true).
Proof.
  intros prog xs ys; unfold buffer_lists_disjointb; rewrite forallb_forall; split.
  - intros H x y Hx Hy; specialize (H x Hx); rewrite forallb_forall in H; exact (H y Hy).
  - intros H x Hx; rewrite forallb_forall; intros y Hy; exact (H x y Hx Hy).
Qed.

Definition stages_independentb (prog : pipeline_program) (s1 s2 : pipeline_stage_call) : bool :=
  buffer_lists_disjointb prog (stage_written_buffers s1) (stage_read_buffers s2) &&
  buffer_lists_disjointb prog (stage_read_buffers s1) (stage_written_buffers s2) &&
  buffer_lists_disjointb prog (stage_written_buffers s1) (stage_written_buffers s2).

Theorem stages_independent_sound : forall prog s1 s2,
  stages_independentb prog s1 s2 = true ->
  (forall w r, In w (stage_written_buffers s1) -> In r (stage_read_buffers s2) -> buffers_disjointb prog w r = true) /\
  (forall r w, In r (stage_read_buffers s1) -> In w (stage_written_buffers s2) -> buffers_disjointb prog r w = true) /\
  (forall w1 w2, In w1 (stage_written_buffers s1) -> In w2 (stage_written_buffers s2) -> buffers_disjointb prog w1 w2 = true).
Proof.
  intros prog s1 s2 H; unfold stages_independentb in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[Hraw Hwar] Hwaw].
  repeat split; apply buffer_lists_disjointb_spec; assumption.
Qed.

Definition buffer_is_internalb (prog : pipeline_program) (b : nat) : bool :=
  match resolve_buffer (pp_buffers prog) b with
  | Some rb => rb_is_internal rb
  | None => false
  end.

Definition stage_is_internal_deadb (prog : pipeline_program)
  (call : pipeline_stage_call) (later : list pipeline_stage_call) : bool :=
  forallb (buffer_is_internalb prog) (stage_written_buffers call) &&
  forallb (fun next => buffer_lists_disjointb prog (stage_written_buffers call) (stage_read_buffers next)) later.

Theorem stage_is_internal_dead_sound : forall prog call later,
  stage_is_internal_deadb prog call later = true ->
  (forall w, In w (stage_written_buffers call) ->
    exists rb, resolve_buffer (pp_buffers prog) w = Some rb /\ rb_is_internal rb = true) /\
  (forall next w r, In next later -> In w (stage_written_buffers call) -> In r (stage_read_buffers next) ->
    buffers_disjointb prog w r = true).
Proof.
  intros prog call later H; unfold stage_is_internal_deadb in H.
  apply Bool.andb_true_iff in H as [Hint Hunread]; rewrite !forallb_forall in Hint, Hunread.
  split.
  - intros w Hw; specialize (Hint w Hw); unfold buffer_is_internalb in Hint.
    destruct (resolve_buffer (pp_buffers prog) w) as [rb|] eqn:Hrb; [|discriminate].
    exists rb; split; [reflexivity|exact Hint].
  - intros next w r Hnext Hw Hr; specialize (Hunread next Hnext).
    eapply (proj1 (buffer_lists_disjointb_spec _ _ _) Hunread); eassumption.
Qed.
