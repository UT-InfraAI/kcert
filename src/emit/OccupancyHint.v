(** * Requested resident blocks per SM on a native emission (an occupancy hint).
    The request is an emission option, like the argument metadata recipe: it is
    not a pass and it changes no normalized program, decoded kernel, launch or
    numerical policy. Without a request the emission is the printer's text,
    byte for byte. With a request [n] (1 through 32) the printed single-kernel
    module gains one discardable kernel attribute, [nvvm.minctasm = n : i32], at
    the end of the [gpu.func] attribute dictionary. The pinned NVVM lowering
    turns it into the PTX launch-bounds directive [.minnctapersm n]; with the
    [.maxntid] that [known_block_size] already gives, ptxas may bound the
    registers per thread so that [n] blocks fit on one SM. The hint has no
    operational meaning: whether ptxas honors it, and any spilling it causes,
    is downstream evidence recorded by the build receipt (registers, local and
    stack bytes), within the existing printer/backend correspondence boundary. *)
From Stdlib Require Import Lists.List Strings.Ascii Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Definition occupancy_minimum_blocks : Z := 1%Z.
Definition occupancy_maximum_blocks : Z := 32%Z.
Definition occupancy_blocks_validb (blocks:Z) :=
  Z.leb occupancy_minimum_blocks blocks && Z.leb blocks occupancy_maximum_blocks.

(** The tail of every printed single-kernel module: the end of the kernel's
    attribute dictionary, then the [gpu.module] and [builtin.module] ends. *)
Definition occupancy_module_suffix :=
  "} : () -> ()" ++ normalized_newline ++ "  }) : () -> ()" ++ normalized_newline ++
  "}) {gpu.container_module} : () -> ()" ++ normalized_newline.
Definition occupancy_declaration blocks := ", nvvm.minctasm = " ++ normalized_decimal blocks ++ " : i32".

(** Strings extract to character lists, and a TF32 emission has millions of
    characters, so every recursion over the emission below is a tail call with
    linear work: one stack frame in OCaml whatever the text's length. *)
Fixpoint occupancy_reverse_onto (acc text:string) : string :=
  match text with
  | EmptyString=>acc
  | String c rest=>occupancy_reverse_onto (String c acc) rest end.
Definition occupancy_reverse text := occupancy_reverse_onto EmptyString text.
Fixpoint occupancy_drop_prefix (prefix text:string) : option string :=
  match prefix with
  | EmptyString=>Some text
  | String c prefix_rest=>match text with
      | EmptyString=>None
      | String d rest=>if Ascii.eqb c d then occupancy_drop_prefix prefix_rest rest else None end end.
(** [text] without [suffix] at its end: reverse both, drop the reversed suffix
    from the front, reverse back. *)
Definition occupancy_strip_suffix (suffix text:string) : option string :=
  match occupancy_drop_prefix (occupancy_reverse suffix) (occupancy_reverse text) with
  | Some reversed_prefix=>Some (occupancy_reverse reversed_prefix)
  | None=>None end.
Fixpoint occupancy_occurrences_from (needle text:string) (count:nat) : nat :=
  match text with
  | EmptyString=>count
  | String _ rest=>occupancy_occurrences_from needle rest
      ((if String.prefix needle text then 1 else 0) + count) end.
Definition occupancy_occurrences (needle text:string) : nat := occupancy_occurrences_from needle text 0.

(** One kernel, with a known block size (the [.maxntid] bound) and no
    printer-chosen [nvvm.minctasm] of its own. *)
Definition occupancy_text_admissibleb text :=
  Nat.eqb (occupancy_occurrences """gpu.func""()" text) 1 &&
  Nat.eqb (occupancy_occurrences "known_block_size = array<i32: " text) 1 &&
  Nat.eqb (occupancy_occurrences "nvvm.minctasm" text) 0.
Definition occupancy_hinted_emission (blocks:Z) (text:string) : option string :=
  if occupancy_blocks_validb blocks && occupancy_text_admissibleb text then
    match occupancy_strip_suffix occupancy_module_suffix text with
    | Some prefix=>Some (prefix ++ occupancy_declaration blocks ++ occupancy_module_suffix)
    | None=>None end
  else None.
Definition occupancy_emission (request:option Z) (text:string) : option string :=
  match request with None=>Some text | Some blocks=>occupancy_hinted_emission blocks text end.

Theorem occupancy_emission_unrequested : forall text, occupancy_emission None text=Some text.
Proof. reflexivity. Qed.

Lemma occupancy_strip_suffix_sound : forall suffix text prefix,
  occupancy_strip_suffix suffix text=Some prefix -> text=prefix ++ suffix.
Proof.
  assert (Assoc : forall a b c:string, (a ++ b) ++ c=a ++ (b ++ c)).
  { induction a as [|x a IH];intros b c;cbn;[reflexivity|rewrite IH;reflexivity]. }
  assert (Nil : forall a:string, a ++ EmptyString=a).
  { induction a as [|x a IH];cbn;[reflexivity|rewrite IH;reflexivity]. }
  assert (Onto : forall text acc, occupancy_reverse_onto acc text=occupancy_reverse text ++ acc).
  { unfold occupancy_reverse;induction text as [|x text IH];intros acc;cbn;[reflexivity|].
    rewrite (IH (String x acc)),(IH (String x EmptyString)),Assoc;reflexivity. }
  assert (RevCons : forall x a, occupancy_reverse (String x a)=occupancy_reverse a ++ String x EmptyString).
  { intros x a;unfold occupancy_reverse at 1;cbn;apply Onto. }
  assert (RevApp : forall a b, occupancy_reverse (a ++ b)=occupancy_reverse b ++ occupancy_reverse a).
  { induction a as [|x a IH];intros b.
    - cbn;rewrite Nil;reflexivity.
    - change (String x a ++ b) with (String x (a ++ b));rewrite !RevCons,IH,Assoc;reflexivity. }
  assert (RevRev : forall a, occupancy_reverse (occupancy_reverse a)=a).
  { induction a as [|x a IH];[reflexivity|].
    rewrite RevCons,RevApp,IH;reflexivity. }
  assert (Drop : forall p s r, occupancy_drop_prefix p s=Some r -> s=p ++ r).
  { induction p as [|c p IH];intros s r D;cbn in D;[inversion D;reflexivity|].
    destruct s as [|d s];[discriminate|].
    destruct (Ascii.eqb c d) eqn:E;[|discriminate].
    apply Ascii.eqb_eq in E;subst;cbn;f_equal;apply IH;exact D. }
  intros suffix text prefix Strip;unfold occupancy_strip_suffix in Strip.
  destruct (occupancy_drop_prefix (occupancy_reverse suffix) (occupancy_reverse text)) as [r|] eqn:D;[|discriminate].
  inversion Strip;subst;apply Drop in D.
  rewrite <- (RevRev text),D,RevApp,RevRev;reflexivity.
Qed.

(** The hinted text is the printed text with exactly the one attribute
    inserted before the end of the kernel attribute dictionary. *)
Theorem occupancy_hinted_emission_inserts_attribute : forall blocks text hinted,
  occupancy_hinted_emission blocks text=Some hinted ->
  occupancy_blocks_validb blocks=true /\ occupancy_text_admissibleb text=true /\
  exists prefix,text=prefix ++ occupancy_module_suffix /\
    hinted=prefix ++ occupancy_declaration blocks ++ occupancy_module_suffix.
Proof.
  intros blocks text hinted Hinted;unfold occupancy_hinted_emission in Hinted.
  destruct (occupancy_blocks_validb blocks) eqn:Valid;[|discriminate].
  destruct (occupancy_text_admissibleb text) eqn:Admissible;[|discriminate].
  destruct (occupancy_strip_suffix occupancy_module_suffix text) as [prefix|] eqn:Strip;[|discriminate].
  inversion Hinted;subst;split;[reflexivity|split;[reflexivity|]].
  exists prefix;split;[apply occupancy_strip_suffix_sound;exact Strip|reflexivity].
Qed.

Theorem occupancy_emission_requested_bounds : forall blocks text hinted,
  occupancy_emission (Some blocks) text=Some hinted -> (1<=blocks<=32)%Z.
Proof.
  intros blocks text hinted Hinted;apply occupancy_hinted_emission_inserts_attribute in Hinted.
  destruct Hinted as [Valid _];unfold occupancy_blocks_validb in Valid.
  apply Bool.andb_true_iff in Valid as [Low High];apply Z.leb_le in Low,High;unfold occupancy_minimum_blocks,occupancy_maximum_blocks in *;lia.
Qed.
