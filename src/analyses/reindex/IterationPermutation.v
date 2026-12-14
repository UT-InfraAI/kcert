(** * Exact reordering of write-disjoint loop iterations (issue #1640).
    A loop body is modelled as a deterministic per-iteration memory step with
    a decidable read footprint and write footprint. If each iteration changes
    only its own write footprint, its effect depends only on its read and
    write footprints, and no iteration's write footprint meets another
    iteration's read or write footprint, then running the iterations in any
    permutation of the source order ends in a byte-for-byte equivalent memory.
    Memories are compared pointwise ([byte_memory_equiv]); no functional
    extensionality, premise or axiom is used. Bijective reindexing of
    [0, N) and interchange of a two-level nest are corollaries. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** A footprint selects bytes by allocation identity and byte address. *)
Definition footprint := nat -> Z -> bool.
Definition footprint_union (S T:footprint) : footprint := fun id address => S id address || T id address.
Definition footprint_complement (S:footprint) : footprint := fun id address => negb (S id address).
Definition footprint_all : footprint := fun _ _ => true.
Definition footprints_disjoint (S T:footprint) : Prop := forall id address, S id address = true -> T id address = false.

Definition memory_cell (m:byte_memory) id address : option (option Z) :=
 match m id with Some a => Some (allocation_cells a address) | None => None end.
Definition same_shape (m n:byte_memory) : Prop :=
 forall id, match m id, n id with
 | None, None => True
 | Some a, Some b => allocation_header a = allocation_header b
 | _, _ => False end.
Definition agree_on (S:footprint) (m n:byte_memory) : Prop :=
 same_shape m n /\ forall id address, S id address = true -> memory_cell m id address = memory_cell n id address.

Lemma same_shape_refl : forall m, same_shape m m.
Proof. intros m id; destruct (m id); auto. Qed.
Lemma same_shape_sym : forall m n, same_shape m n -> same_shape n m.
Proof. intros m n H id; specialize (H id); destruct (m id), (n id); auto. Qed.
Lemma same_shape_trans : forall m n p, same_shape m n -> same_shape n p -> same_shape m p.
Proof.
 intros m n p H K id; specialize (H id); specialize (K id).
 destruct (m id), (n id), (p id); try contradiction; auto; congruence.
Qed.
Lemma agree_on_refl : forall S m, agree_on S m m.
Proof. intros S m; split; [apply same_shape_refl|reflexivity]. Qed.
Lemma agree_on_sym : forall S m n, agree_on S m n -> agree_on S n m.
Proof. intros S m n [H K]; split; [apply same_shape_sym; exact H|intros; symmetry; apply K; assumption]. Qed.
Lemma agree_on_trans : forall S m n p, agree_on S m n -> agree_on S n p -> agree_on S m p.
Proof.
 intros S m n p [H K] [H' K']; split; [eapply same_shape_trans; eassumption|].
 intros id address Member; rewrite K, K'; auto.
Qed.
Lemma agree_on_subset : forall (S T:footprint) m n,
 (forall id address, S id address = true -> T id address = true) -> agree_on T m n -> agree_on S m n.
Proof. intros S T m n Sub [H K]; split; [exact H|intros; apply K, Sub; assumption]. Qed.

(** Agreement on every byte is the existing pointwise memory equivalence. *)
Theorem agree_on_all_equiv : forall m n, agree_on footprint_all m n <-> byte_memory_equiv m n.
Proof.
 intros m n; split.
 - intros [Shape Cells] id; specialize (Shape id).
   pose proof (fun address => Cells id address eq_refl) as Same; unfold memory_cell in Same.
   destruct (m id) as [a|], (n id) as [b|]; try contradiction; auto.
   split; [exact Shape|intros address; specialize (Same address); congruence].
 - intros Equiv; split.
   + intros id; specialize (Equiv id); destruct (m id), (n id); try contradiction; auto.
     destruct Equiv as [Header _]; exact Header.
   + intros id address _; specialize (Equiv id); unfold memory_cell.
     destruct (m id), (n id); try contradiction; auto.
     destruct Equiv as [_ Cells]; rewrite Cells; reflexivity.
Qed.

(** Agreement inside and outside one footprint is agreement everywhere. *)
Lemma agree_on_split : forall S m n,
 agree_on S m n -> agree_on (footprint_complement S) m n -> agree_on footprint_all m n.
Proof.
 intros S m n [Shape Inside] [_ Outside]; split; [exact Shape|].
 intros id address _; destruct (S id address) eqn:Member.
 - apply Inside; exact Member.
 - apply Outside; unfold footprint_complement; rewrite Member; reflexivity.
Qed.

Section Iterations.
Context {I:Type} (step:I -> byte_memory -> execution_outcome byte_memory) (reads writes:I -> footprint).

(** The per-iteration obligations a decidable footprint checker must establish. *)
Record iteration_footprint_law := {
 iteration_frame : forall i m m', step i m = Returned m' -> agree_on (footprint_complement (writes i)) m m';
 iteration_local : forall i m m' n, step i m = Returned m' ->
  agree_on (footprint_union (reads i) (writes i)) m n ->
  exists n', step i n = Returned n' /\ agree_on (writes i) m' n'
}.

Fixpoint run_iterations (order:list I) (m:byte_memory) : execution_outcome byte_memory :=
 match order with
 | [] => Returned m
 | i :: rest => bind_execution (step i m) (fun next => run_iterations rest next)
 end.

Definition iterations_independent (order:list I) : Prop :=
 forall i j, In i order -> In j order -> i <> j ->
 footprints_disjoint (writes i) (footprint_union (reads j) (writes j)).

Hypothesis law : iteration_footprint_law.

Lemma step_respects_equiv : forall i m m' n, step i m = Returned m' -> agree_on footprint_all m n ->
 exists n', step i n = Returned n' /\ agree_on footprint_all m' n'.
Proof.
 intros i m m' n Step Same.
 destruct (iteration_local law i m m' n Step (agree_on_subset _ _ _ _ (fun _ _ _ => eq_refl) Same)) as [n' [Other Inside]].
 exists n'; split; [exact Other|].
 apply (agree_on_split (writes i)); [exact Inside|].
 eapply agree_on_trans; [apply agree_on_sym; exact (iteration_frame law i m m' Step)|].
 eapply agree_on_trans; [exact (agree_on_subset _ _ _ _ (fun _ _ _ => eq_refl) Same)|].
 exact (iteration_frame law i n n' Other).
Qed.

Theorem run_iterations_respects_equiv : forall order m m1 n, run_iterations order m = Returned m1 ->
 agree_on footprint_all m n -> exists n1, run_iterations order n = Returned n1 /\ agree_on footprint_all m1 n1.
Proof.
 induction order as [|i rest IH]; intros m m1 n Run Same; cbn [run_iterations] in *.
 - inversion Run; subst; exists n; auto.
 - destruct (step i m) as [next| | | |] eqn:Step; cbn [bind_execution] in Run; try discriminate.
   destruct (step_respects_equiv i m next n Step Same) as [other [Other Agree]].
   rewrite Other; cbn [bind_execution]; exact (IH next m1 other Run Agree).
Qed.

(** Two adjacent independent iterations commute. *)
Theorem independent_steps_commute : forall x y m mx mxy,
 footprints_disjoint (writes x) (footprint_union (reads y) (writes y)) ->
 footprints_disjoint (writes y) (footprint_union (reads x) (writes x)) ->
 step x m = Returned mx -> step y mx = Returned mxy ->
 exists my myx, step y m = Returned my /\ step x my = Returned myx /\ agree_on footprint_all mxy myx.
Proof.
 intros x y m mx mxy XY YX StepX StepY.
 pose proof (iteration_frame law x m mx StepX) as FrameX.
 assert (ReadY : agree_on (footprint_union (reads y) (writes y)) mx m).
 { apply agree_on_sym; eapply agree_on_subset; [|exact FrameX].
   intros id address Member; unfold footprint_complement.
   destruct (writes x id address) eqn:W; [rewrite (XY id address W) in Member; discriminate|reflexivity]. }
 destruct (iteration_local law y mx mxy m StepY ReadY) as [my [StepMy WriteY]].
 pose proof (iteration_frame law y m my StepMy) as FrameY.
 assert (ReadX : agree_on (footprint_union (reads x) (writes x)) m my).
 { eapply agree_on_subset; [|exact FrameY].
   intros id address Member; unfold footprint_complement.
   destruct (writes y id address) eqn:W; [rewrite (YX id address W) in Member; discriminate|reflexivity]. }
 destruct (iteration_local law x m mx my StepX ReadX) as [myx [StepMyx WriteX]].
 pose proof (iteration_frame law y mx mxy StepY) as FrameXY.
 pose proof (iteration_frame law x my myx StepMyx) as FrameYX.
 exists my, myx; split; [exact StepMy|split; [exact StepMyx|]].
 split.
 - eapply same_shape_trans; [apply same_shape_sym; exact (proj1 FrameXY)|].
   eapply same_shape_trans; [apply same_shape_sym; exact (proj1 FrameX)|].
   eapply same_shape_trans; [exact (proj1 FrameY)|exact (proj1 FrameYX)].
 - intros id address _.
   destruct (writes x id address) eqn:Wx.
   + assert (Wy : writes y id address = false).
     { pose proof (XY id address Wx) as N; unfold footprint_union in N; apply orb_false_iff in N; tauto. }
     rewrite <- (proj2 FrameXY id address ltac:(unfold footprint_complement; rewrite Wy; reflexivity)).
     exact (proj2 WriteX id address Wx).
   + destruct (writes y id address) eqn:Wy.
     * rewrite (proj2 WriteY id address Wy).
       exact (proj2 FrameYX id address ltac:(unfold footprint_complement; rewrite Wx; reflexivity)).
     * rewrite <- (proj2 FrameXY id address ltac:(unfold footprint_complement; rewrite Wy; reflexivity)).
       rewrite <- (proj2 FrameX id address ltac:(unfold footprint_complement; rewrite Wx; reflexivity)).
       rewrite (proj2 FrameY id address ltac:(unfold footprint_complement; rewrite Wy; reflexivity)).
       exact (proj2 FrameYX id address ltac:(unfold footprint_complement; rewrite Wx; reflexivity)).
Qed.

Lemma iterations_independent_tail : forall i rest, iterations_independent (i :: rest) -> iterations_independent rest.
Proof. intros i rest H a b A B Different; apply H; auto using in_cons. Qed.

Lemma iterations_independent_permutation : forall order other, Permutation order other ->
 iterations_independent order -> iterations_independent other.
Proof.
 intros order other P H a b A B Different; apply H;
 [exact (Permutation_in a (Permutation_sym P) A)|exact (Permutation_in b (Permutation_sym P) B)|exact Different].
Qed.

(** Main theorem: any permutation of a duplicate-free, pairwise independent
    iteration order yields an equivalent final memory. *)
Theorem run_iterations_permutation : forall order other, Permutation order other ->
 NoDup order -> iterations_independent order ->
 forall m m1, run_iterations order m = Returned m1 ->
 exists m2, run_iterations other m = Returned m2 /\ byte_memory_equiv m1 m2.
Proof.
 intros order other P.
 induction P as [|x l l' P IH|x y l|l l' l'' P1 IH1 P2 IH2]; intros Distinct Independent m m1 Run.
 - cbn in Run; inversion Run; subst; eexists; split; [reflexivity|apply byte_memory_equiv_refl].
 - cbn [run_iterations] in *.
   destruct (step x m) as [next| | | |]; cbn [bind_execution] in *; try discriminate.
   inversion Distinct as [|? ? _ DistinctTail]; subst.
   exact (IH DistinctTail (iterations_independent_tail _ _ Independent) next m1 Run).
 - cbn [run_iterations] in Run.
   destruct (step y m) as [my| | | |] eqn:StepY; cbn [bind_execution] in Run; try discriminate.
   destruct (step x my) as [myx| | | |] eqn:StepX; cbn [bind_execution] in Run; try discriminate.
   inversion Distinct as [|? ? NotIn _]; subst.
   assert (Different : y <> x) by (intros ->; apply NotIn; left; reflexivity).
   destruct (independent_steps_commute y x m my myx
     (Independent y x ltac:(left; reflexivity) ltac:(right; left; reflexivity) Different)
     (Independent x y ltac:(right; left; reflexivity) ltac:(left; reflexivity) ltac:(congruence))
     StepY StepX) as [mx [mxy [StepX' [StepY' Same]]]].
   destruct (run_iterations_respects_equiv l myx m1 mxy Run Same) as [m2 [Other Equal]].
   exists m2; cbn [run_iterations]; rewrite StepX'; cbn [bind_execution]; rewrite StepY'; cbn [bind_execution].
   split; [exact Other|apply agree_on_all_equiv; exact Equal].
 - destruct (IH1 Distinct Independent m m1 Run) as [m2 [Run2 Equal2]].
   destruct (IH2 (Permutation_NoDup P1 Distinct) (iterations_independent_permutation _ _ P1 Independent) m m2 Run2)
    as [m3 [Run3 Equal3]].
   exists m3; split; [exact Run3|eapply byte_memory_equiv_trans; eassumption].
Qed.
End Iterations.

(** ** Bijective reindexing of a flat iteration domain [0, N). *)
Lemma injective_map_nodup : forall (f:nat -> nat) l, NoDup l ->
 (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
 intros f l; induction l as [|a l IH]; intros Distinct Injective; cbn; [constructor|].
 inversion Distinct as [|? ? NotIn Tail]; subst; constructor.
 - intros Member; apply in_map_iff in Member as [b [Same Inb]].
   assert (b = a) by (apply Injective; auto using in_cons; left; reflexivity).
   subst; contradiction.
 - apply IH; [exact Tail|intros; apply Injective; auto using in_cons].
Qed.

Theorem seq_bijection_permutation : forall N (pi:nat -> nat),
 (forall i, i < N -> pi i < N)%nat ->
 (forall i j, i < N -> j < N -> pi i = pi j -> i = j)%nat ->
 Permutation (seq 0 N) (map pi (seq 0 N)).
Proof.
 intros N pi Range Injective.
 apply Permutation_sym, NoDup_Permutation_bis.
 - apply injective_map_nodup; [apply seq_NoDup|].
   intros x y X Y; apply in_seq in X, Y; apply Injective; lia.
 - rewrite length_map; lia.
 - intros x Member; apply in_map_iff in Member as [y [<- Iny]]; apply in_seq in Iny.
   apply in_seq; split; [lia|]; cbn; apply Range; lia.
Qed.

Section Reindex.
Context (step:nat -> byte_memory -> execution_outcome byte_memory) (reads writes:nat -> footprint).
Hypothesis law : iteration_footprint_law step reads writes.

(** Any bijection [pi] of [0, N) preserves memory when distinct iterations are independent. *)
Theorem run_iterations_bijection : forall N (pi:nat -> nat),
 (forall i, i < N -> pi i < N)%nat ->
 (forall i j, i < N -> j < N -> pi i = pi j -> i = j)%nat ->
 iterations_independent reads writes (seq 0 N) ->
 forall m m1, run_iterations step (seq 0 N) m = Returned m1 ->
 exists m2, run_iterations step (map pi (seq 0 N)) m = Returned m2 /\ byte_memory_equiv m1 m2.
Proof.
 intros N pi Range Injective Independent m m1 Run.
 exact (run_iterations_permutation step reads writes law _ _ (seq_bijection_permutation N pi Range Injective)
   (seq_NoDup N 0) Independent m m1 Run).
Qed.

(** Interchange of a two-level nest [for i < A { for j < B { body (i*B + j) } }]:
    the column-major visit order [t -> (t mod A)*B + t/A] is a bijection of [0, A*B). *)
Definition interchange_index (A B t:nat) : nat := (t mod A) * B + t / A.

Lemma interchange_index_range : forall A B t, (t < A * B)%nat -> (interchange_index A B t < A * B)%nat.
Proof.
 intros A B t Bound; unfold interchange_index.
 assert (Apos : (0 < A)%nat) by (destruct A; [lia|lia]).
 assert (Quot : (t / A < B)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
 assert (Rem : (t mod A < A)%nat) by (apply Nat.mod_upper_bound; lia).
 nia.
Qed.

Lemma interchange_index_injective : forall A B s t, (s < A * B)%nat -> (t < A * B)%nat ->
 interchange_index A B s = interchange_index A B t -> s = t.
Proof.
 intros A B s t S T Same; unfold interchange_index in Same.
 assert (Apos : (0 < A)%nat) by (destruct A; [lia|lia]).
 assert (QS : (s / A < B)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
 assert (QT : (t / A < B)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
 assert (Bpos : (0 < B)%nat) by lia.
 assert (Mod : (s mod A = t mod A)%nat).
 { apply (f_equal (fun z:nat => (z / B)%nat)) in Same; cbn beta in Same.
   rewrite (Nat.div_add_l (s mod A) B (s / A)), (Nat.div_add_l (t mod A) B (t / A)) in Same by lia.
   rewrite (Nat.div_small (s / A) B), (Nat.div_small (t / A) B) in Same by lia; lia. }
 assert (Div : (s / A = t / A)%nat) by (rewrite Mod in Same; lia).
 rewrite (Nat.div_mod_eq s A), (Nat.div_mod_eq t A), Mod, Div; reflexivity.
Qed.

Theorem run_iterations_interchange : forall A B,
 iterations_independent reads writes (seq 0 (A * B)) ->
 forall m m1, run_iterations step (seq 0 (A * B)) m = Returned m1 ->
 exists m2, run_iterations step (map (interchange_index A B) (seq 0 (A * B))) m = Returned m2 /\ byte_memory_equiv m1 m2.
Proof.
 intros A B Independent m m1 Run.
 exact (run_iterations_bijection (A * B) (interchange_index A B) (interchange_index_range A B)
   (interchange_index_injective A B) Independent m m1 Run).
Qed.

(** The interchanged order is the column-major traversal: position [j*A + i]
    visits source iteration [i*B + j]. *)
Theorem interchange_index_column_major : forall A B i j, (i < A)%nat -> (j < B)%nat ->
 interchange_index A B (j * A + i) = (i * B + j)%nat.
Proof.
 intros A B i j I J; unfold interchange_index.
 assert (Apos : (0 < A)%nat) by lia.
 replace (j * A + i)%nat with (i + j * A)%nat by lia.
 rewrite (Nat.Div0.mod_add i j A), (Nat.mod_small i A) by lia.
 rewrite (Nat.div_add i j A), (Nat.div_small i A) by lia; reflexivity.
Qed.
End Reindex.

(** ** Connection to the structured loop semantics.
    A void (carry-free) loop over [lo, lo + N) with step one runs its body on
    the source iterations in increasing order. Its final memory is the run of
    the corresponding per-iteration memory step on [seq 0 N]. *)
Section TypedLoop.
Context {A:Type} (iw:index_width) (check:list A -> bool) (body:typed_loop_body A) (lo:Z).

Definition void_iteration_step (i:nat) (m:byte_memory) : execution_outcome byte_memory :=
 bind_execution (check_typed_region_result check (body (lo + Z.of_nat i) [] m))
  (fun '(values, next) => match values with [] => Returned next | _ => Unsupported "carried values" end).

Theorem void_loop_iterations : forall N fuel start m m1,
 (forall i m values next, check_typed_region_result check (body i [] m) = Returned (values, next) -> values = []) ->
 run_typed_for fuel iw check body (lo + Z.of_nat start) (lo + Z.of_nat (start + N)) 1 [] m = Returned ([], m1) ->
 run_iterations void_iteration_step (seq start N) m = Returned m1.
Proof.
 induction N as [|N IH]; intros fuel start m m1 Void Run.
 - rewrite run_typed_for_zero_iterations in Run by lia; inversion Run; subst; reflexivity.
 - assert (Active : lo + Z.of_nat start < lo + Z.of_nat (start + S N)) by lia.
   destruct fuel as [|fuel]; cbn [run_typed_for] in Run;
   rewrite (proj2 (Z.ltb_lt _ _) Active) in Run; [discriminate|].
   destruct (signed_index_rangeb iw (lo + Z.of_nat start + 1)); [|discriminate].
   destruct (check_typed_region_result check (body (lo + Z.of_nat start) [] m)) as [[values next]| | | |] eqn:Body;
    cbn [bind_execution] in Run; try discriminate.
   pose proof (Void _ _ _ _ Body) as ->.
   cbn [seq run_iterations]; unfold void_iteration_step at 1; rewrite Body; cbn [bind_execution].
   apply (IH fuel (S start) next m1 Void).
   replace (lo + Z.of_nat (S start)) with (lo + Z.of_nat start + 1) by lia.
   replace (S start + N)%nat with (start + S N)%nat by lia; exact Run.
Qed.
End TypedLoop.
