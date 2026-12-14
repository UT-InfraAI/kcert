(** * Two-run memory effects for same-group fusion (#1639).
    Two runs of related code start from memories [m1] and [m2] and end in [m1'] and [m2'].
    [group_effect D W] records what the two runs did, cell by cell:
    - no allocation header changes;
    - an allocation outside [W] (the allocations the code may write) is unchanged in both runs;
    - outside [D] (dropped allocations), every cell is either unchanged in both runs or equal at the end.
    The relation composes sequentially, and it preserves agreement on any allocation set read later. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
Import ListNotations.
Open Scope Z_scope.

Definition mem_hdr (m:byte_memory) id := option_map allocation_header (m id).
Definition mem_loc (m:byte_memory) id z := option_map (fun a=>allocation_cells a z) (m id).

(** Agreement of two memories on every header and on the cells of the allocations in [R]. *)
Definition mem_agree (R:nat->Prop) (m1 m2:byte_memory) : Prop :=
  (forall id,mem_hdr m1 id=mem_hdr m2 id) /\ forall id z,R id -> mem_loc m1 id z=mem_loc m2 id z.

Definition group_effect (D W:nat->Prop) (m1 m1' m2 m2':byte_memory) : Prop :=
  (forall id,mem_hdr m1' id=mem_hdr m1 id) /\ (forall id,mem_hdr m2' id=mem_hdr m2 id) /\
  (forall id z,~W id -> mem_loc m1' id z=mem_loc m1 id z /\ mem_loc m2' id z=mem_loc m2 id z) /\
  (forall id z,~D id -> (mem_loc m1' id z=mem_loc m1 id z /\ mem_loc m2' id z=mem_loc m2 id z) \/
     mem_loc m1' id z=mem_loc m2' id z).

Lemma group_effect_refl : forall D W m n,group_effect D W m m n n.
Proof. intros D W m n;repeat split;auto. Qed.

Lemma group_effect_trans : forall D W m1 m1a m1' m2 m2a m2',
  group_effect D W m1 m1a m2 m2a -> group_effect D W m1a m1' m2a m2' -> group_effect D W m1 m1' m2 m2'.
Proof.
  intros D W m1 m1a m1' m2 m2a m2' [H1 [H2 [F E]]] [H1' [H2' [F' E']]].
  split;[intros id;rewrite H1',H1;reflexivity|].
  split;[intros id;rewrite H2',H2;reflexivity|].
  split.
  - intros id z NotW;destruct (F id z NotW) as [A B];destruct (F' id z NotW) as [A' B'];split;congruence.
  - intros id z NotD;destruct (E id z NotD) as [[A B]|A];destruct (E' id z NotD) as [[A' B']|A'].
    + left;split;congruence.
    + right;exact A'.
    + right;congruence.
    + right;exact A'.
Qed.

Lemma group_effect_weaken : forall D D' W W' m1 m1' m2 m2',
  (forall id,D id -> D' id) -> (forall id,W' id -> W id) -> (forall id,~W' id -> ~W id) ->
  group_effect D W m1 m1' m2 m2' -> group_effect D' W m1 m1' m2 m2'.
Proof.
  intros D D' W W' m1 m1' m2 m2' DD _ _ [H1 [H2 [F E]]].
  split;[exact H1|split;[exact H2|split;[exact F|]]].
  intros i z NotD';apply E;intro Hd;apply NotD';apply DD;exact Hd.
Qed.

Lemma group_effect_widen : forall D W W' m1 m1' m2 m2',
  (forall id,W id -> W' id) -> group_effect D W m1 m1' m2 m2' -> group_effect D W' m1 m1' m2 m2'.
Proof.
  intros D W W' m1 m1' m2 m2' WW [H1 [H2 [F E]]].
  split;[exact H1|split;[exact H2|split;[|exact E]]].
  intros i z NotW';apply (F i z);intro Hw;apply NotW';apply WW;exact Hw.
Qed.

(** Agreement on a later read set survives the effect when the read set avoids [D]. *)
Lemma mem_agree_after_effect : forall (R D W:nat->Prop) m1 m1' m2 m2',
  (forall id,R id -> ~D id) -> mem_agree R m1 m2 -> group_effect D W m1 m1' m2 m2' -> mem_agree R m1' m2'.
Proof.
  intros R D W m1 m1' m2 m2' Avoid [Hh Hc] [H1 [H2 [F E]]];split.
  - intros id;rewrite H1,H2;apply Hh.
  - intros id z Hr;destruct (E id z (Avoid id Hr)) as [[A B]|A];[rewrite A,B;apply Hc;exact Hr|exact A].
Qed.

Lemma mem_agree_weaken : forall (R R':nat->Prop) m1 m2,(forall id,R' id -> R id) -> mem_agree R m1 m2 -> mem_agree R' m1 m2.
Proof. intros R R' m1 m2 RR [Hh Hc];split;[exact Hh|intros id z Hr;apply Hc;apply RR;exact Hr]. Qed.

Lemma mem_agree_sym : forall R m1 m2,mem_agree R m1 m2 -> mem_agree R m2 m1.
Proof. intros R m1 m2 [Hh Hc];split;[intros;symmetry;apply Hh|intros;symmetry;apply Hc;assumption]. Qed.

Lemma mem_agree_allocation : forall (R:nat->Prop) m1 m2 id,mem_agree R m1 m2 -> R id -> allocation_agree m1 m2 id.
Proof.
  intros R m1 m2 id [Hh Hc] Hr;unfold allocation_agree.
  specialize (Hh id);unfold mem_hdr in Hh.
  destruct (m1 id) as [a|] eqn:E1,(m2 id) as [b|] eqn:E2;cbn in Hh;try discriminate;[|exact I].
  split;[congruence|].
  intros z;specialize (Hc id z Hr);unfold mem_loc in Hc;rewrite E1,E2 in Hc;injection Hc as Hc;exact Hc.
Qed.

(** Equivalent memories agree everywhere. *)
Lemma mem_agree_of_equiv : forall R m1 m2,byte_memory_equiv m1 m2 -> mem_agree R m1 m2.
Proof.
  intros R m1 m2 Eq;split.
  - intros id;specialize (Eq id);unfold mem_hdr.
    destruct (m1 id),(m2 id);try contradiction;[|reflexivity].
    destruct Eq as [Hh _];cbn;rewrite Hh;reflexivity.
  - intros id z _;specialize (Eq id);unfold mem_loc.
    destruct (m1 id),(m2 id);try contradiction;[|reflexivity].
    destruct Eq as [_ Hc];cbn;rewrite Hc;reflexivity.
Qed.

(** Two memories with the same headers and cells everywhere outside [D] are equivalent outside [D]. *)
Lemma equiv_outside_of_agree : forall (D:nat->Prop) m1 m2,
  mem_agree (fun id=>~D id) m1 m2 -> forall id,~D id -> allocation_agree m1 m2 id.
Proof. intros D m1 m2 Agree id NotD;eapply mem_agree_allocation;eassumption. Qed.

(** ** Store effects *)

Lemma replace_allocation_hdr : forall m id a other,
  m id=Some a -> mem_hdr (replace_allocation m id (with_cells a (write_bytes (allocation_cells a) 0 []))) other=mem_hdr m other.
Proof.
  intros m id a other E;unfold mem_hdr,replace_allocation.
  destruct (Nat.eqb other id) eqn:Same;[apply Nat.eqb_eq in Same;subst;rewrite E;reflexivity|reflexivity].
Qed.

Lemma store_hdr : forall m id a cells other,
  m id=Some a -> mem_hdr (replace_allocation m id (with_cells a cells)) other=mem_hdr m other.
Proof.
  intros m id a cells other E;unfold mem_hdr,replace_allocation.
  destruct (Nat.eqb other id) eqn:Same;[apply Nat.eqb_eq in Same;subst;rewrite E;reflexivity|reflexivity].
Qed.

Lemma store_loc_other : forall m id a cells other z,
  other<>id -> mem_loc (replace_allocation m id (with_cells a cells)) other z=mem_loc m other z.
Proof. intros m id a cells other z Diff;unfold mem_loc;rewrite replace_allocation_other by exact Diff;reflexivity. Qed.

Lemma store_loc_same : forall m id a cells z,
  mem_loc (replace_allocation m id (with_cells a cells)) id z=Some (cells z).
Proof. intros m id a cells z;unfold mem_loc;rewrite replace_allocation_same;reflexivity. Qed.

(** One store executed in both runs, with the same view, indices and value. *)
Theorem store_group_effect : forall iw cfg ctx m1 m2 m1' m2' binding view args value (D W:nat->Prop),
  runtime_view_layout binding=Some view -> W (view_allocation view) ->
  eval_runtime_memref_store iw cfg ctx m1 binding args value=Returned m1' ->
  eval_runtime_memref_store iw cfg ctx m2 binding args value=Returned m2' ->
  group_effect D W m1 m1' m2 m2'.
Proof.
  intros iw cfg ctx m1 m2 m1' m2' binding view args value D W Layout InW S1 S2.
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout S1) as [o1 [a1 [t1 [b1 [O1 [A1 [V1 [_ [_ ->]]]]]]]]].
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout S2) as [o2 [a2 [t2 [b2 [O2 [A2 [V2 [_ [_ ->]]]]]]]]].
  rewrite O1 in O2;injection O2 as <-;rewrite V1 in V2;injection V2 as <- <-.
  set (id:=view_allocation view) in *.
  split;[intros other;apply store_hdr;exact A1|].
  split;[intros other;apply store_hdr;exact A2|].
  split.
  - intros other z NotW;assert (Diff:other<>id) by (intro E;subst;contradiction).
    rewrite !store_loc_other by exact Diff;split;reflexivity.
  - intros other z _;destruct (Nat.eq_dec other id) as [->|Diff].
    + rewrite !store_loc_same;unfold write_bytes.
      destruct ((o1<=?z)&&(z<?o1+Z.of_nat (length (encode_integer (config_byte_order cfg) (view_element view) b1)))).
      * right;reflexivity.
      * left;unfold mem_loc;rewrite A1,A2;split;reflexivity.
    + left;rewrite !store_loc_other by exact Diff;split;reflexivity.
Qed.

(** A store executed only in the first run, to a dropped allocation. *)
Theorem dropped_store_group_effect : forall iw cfg ctx m1 m1' m2 binding view args value (D W:nat->Prop),
  runtime_view_layout binding=Some view -> D (view_allocation view) -> W (view_allocation view) ->
  eval_runtime_memref_store iw cfg ctx m1 binding args value=Returned m1' ->
  group_effect D W m1 m1' m2 m2.
Proof.
  intros iw cfg ctx m1 m1' m2 binding view args value D W Layout InD InW S1.
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout S1) as [o1 [a1 [t1 [b1 [O1 [A1 [V1 [_ [_ ->]]]]]]]]].
  set (id:=view_allocation view) in *.
  split;[intros other;apply store_hdr;exact A1|].
  split;[reflexivity|].
  split.
  - intros other z NotW;assert (Diff:other<>id) by (intro E;subst;contradiction).
    rewrite !store_loc_other by exact Diff;split;reflexivity.
  - intros other z NotD;assert (Diff:other<>id) by (intro E;subst;contradiction).
    left;rewrite !store_loc_other by exact Diff;split;reflexivity.
Qed.

(** A load agrees when its allocation agrees. *)
Theorem load_mem_agree : forall iw cfg ctx (R:nat->Prop) m1 m2 binding view args,
  runtime_view_layout binding=Some view -> mem_agree R m1 m2 -> R (view_allocation view) ->
  eval_runtime_memref_load iw cfg ctx m1 binding args=eval_runtime_memref_load iw cfg ctx m2 binding args.
Proof.
  intros iw cfg ctx R m1 m2 binding view args Layout Agree InR.
  eapply runtime_load_agree;[exact Layout|eapply mem_agree_allocation;eassumption].
Qed.

(** An allocation outside [W] keeps its cells, so loads from it are unchanged. *)
Lemma group_effect_unwritten_agree : forall D W m1 m1' m2 m2' id,
  group_effect D W m1 m1' m2 m2' -> ~W id -> allocation_agree m1' m1 id.
Proof.
  intros D W m1 m1' m2 m2' id [H1 [_ [F _]]] NotW;unfold allocation_agree.
  specialize (H1 id);unfold mem_hdr in H1.
  destruct (m1' id) as [a|] eqn:E1,(m1 id) as [b|] eqn:E2;cbn in H1;try discriminate;[|exact I].
  split;[congruence|].
  intros z;destruct (F id z NotW) as [C _];unfold mem_loc in C;rewrite E1,E2 in C;injection C as C;exact C.
Qed.
