(** The word a checked GEMM epilogue publishes, and its publication by a
    finished tiled run.

    [ge_word] evaluates the epilogue of GemmEpilogueTemplate.v on bindings
    with the IR's own instruction semantics ([eval_floating_payload]): the
    accumulator is bound to the fold result, the row and column to the output
    coordinates, root literals to their words, an output index to the output
    position, and a load to the caller word [load view index]. The tiled run
    publishes, at each active output, the epilogue's word of the ordered chain. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome FloatingBits FloatingOps.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileRuns GemmEpilogueTemplate.
Import ListNotations.

Definition ge_update (env:runtime_environment) id value : runtime_environment :=
  fun n=>if Nat.eqb n id then Some value else env n.
Definition ge_index_binding (n:nat) := ScalarBinding (make_bits Index64 Index (Z.of_nat n)).
Definition ge_word_binding (w:Z) := FloatingBinding (FloatBits Binary32 w).

(** One epilogue instruction on bindings. *)
Definition ge_step (load:nat->nat->option Z) (output:nat) (env:runtime_environment) (instruction:structured_instruction)
  : option runtime_environment :=
  match instruction with
  | FloatingInstruction id op operands=>match lookup_bindings env operands with
    | Returned args=>match eval_floating_payload Index64 op args with
      | Returned value=>Some (ge_update env id value) | _=>None end
    | _=>None end
  | LoadInstruction id view [index]=>match env index with
    | Some (ScalarBinding (Bits Index n))=>match load view (Z.to_nat n) with
      | Some word=>Some (ge_update env id (ge_word_binding word)) | None=>None end
    | _=>None end
  | ScalarInstruction id _ _=>Some (ge_update env id (ge_index_binding output))
  | _=>None end.
Fixpoint ge_run load output env (epilogue:list structured_instruction) : option runtime_environment :=
  match epilogue with
  | []=>Some env
  | instruction::rest=>match ge_step load output env instruction with
    | Some next=>ge_run load output next rest | None=>None end end.

(** The bindings an output's epilogue starts from. *)
Definition ge_root_environment (root:list structured_instruction) : runtime_environment :=
  fun n=>match find (fun instruction=>match tc_root_binding instruction with
      | Some (id,_)=>Nat.eqb id n | None=>false end) root with
    | Some instruction=>match tc_root_binding instruction with Some (_,binding)=>Some binding | None=>None end
    | None=>None end.
Definition ge_initial root dot row column r c acc : runtime_environment :=
  ge_update (ge_update (ge_update (ge_root_environment root) row (ge_index_binding r)) column (ge_index_binding c))
    dot (ge_word_binding acc).

(** The published word of output [(r, c)] with accumulator [acc]; an
    epilogue that does not evaluate publishes its accumulator (selection
    rules this out for checked epilogues on valid words, see below). *)
Definition ge_word root epilogue dot row column columns (load:nat->nat->option Z) r c acc : Z :=
  match ge_tail_value epilogue with
  | Some value=>match ge_run load (r*columns+c) (ge_initial root dot row column r c acc) epilogue with
    | Some env=>match env value with Some (FloatingBinding (FloatBits Binary32 word))=>word | _=>acc end
    | None=>acc end
  | None=>acc end.

(** ** Publication *)

Definition ge_publish_log (word:nat->Z->Z) (log:list (nat*Z)) : list (nat*Z) :=
  map (fun entry=>let '(index,acc):=entry in (index,word index acc)) log.

Lemma ge_publish_keys : forall word log,map fst (ge_publish_log word log)=map fst log.
Proof.
  intros word log;unfold ge_publish_log.
  induction log as [|[index acc] rest IH];cbn;[reflexivity|f_equal;exact IH].
Qed.

Lemma ge_publish_lookup : forall word log index,
  gt_log_word (ge_publish_log word log) index=option_map (word index) (gt_log_word log index).
Proof.
  intros word log index;induction log as [|[written acc] rest IH];cbn;[reflexivity|].
  destruct (Nat.eqb_spec written index) as [->|_];[reflexivity|exact IH].
Qed.

(** A finished tiled run publishes each active output once, with the
    epilogue's word of its declared output word, and nothing else. *)
Theorem ge_finished_publication_exact : forall s t A B rows kact actions state word,
  gt_geometry s t -> rows<=gt_rows_cap s ->
  gt_run s t A B rows kact actions gt_initial state -> gt_finished s t state ->
  let log:=ge_publish_log word (gt_log state) in
  NoDup (map fst log) /\
  (forall index w,In (index,w) log -> index<rows*gt_columns s) /\
  (forall r c,r<rows -> c<gt_columns s ->
    gt_log_word log (r*gt_columns s+c)=Some (word (r*gt_columns s+c) (gt_output s A B kact r c))).
Proof.
  intros s t A B rows kact actions state word Geometry Rows Run Finished log.
  destruct (gt_finished_outputs_exact s t A B rows kact Geometry Rows actions state Run Finished)
    as [Distinct [Active Word]].
  unfold log;rewrite ge_publish_keys;split;[exact Distinct|split].
  - intros index w Member;unfold ge_publish_log in Member.
    apply in_map_iff in Member as [[written acc] [Equal Old]].
    injection Equal as <- _;exact (Active _ _ Old).
  - intros r c R C;rewrite ge_publish_lookup,(Word r c R C);reflexivity.
Qed.

(** The same, with the epilogue word of a checked source. *)
Corollary ge_epilogue_publication : forall s t A B rows kact actions state root epilogue dot row column load,
  gt_geometry s t -> rows<=gt_rows_cap s ->
  gt_run s t A B rows kact actions gt_initial state -> gt_finished s t state ->
  forall r c,r<rows -> c<gt_columns s ->
    gt_log_word (ge_publish_log (fun index acc=>ge_word root epilogue dot row column (gt_columns s) load
        (index/gt_columns s) (index mod gt_columns s) acc) (gt_log state)) (r*gt_columns s+c)=
      Some (ge_word root epilogue dot row column (gt_columns s) load r c (gt_output s A B kact r c)).
Proof.
  intros s t A B rows kact actions state root epilogue dot row column load Geometry Rows Run Finished r c R C.
  destruct (ge_finished_publication_exact s t A B rows kact actions state
    (fun index acc=>ge_word root epilogue dot row column (gt_columns s) load
      (index/gt_columns s) (index mod gt_columns s) acc) Geometry Rows Run Finished) as [_ [_ Word]].
  rewrite (Word r c R C).
  assert (Div:(r*gt_columns s+c)/gt_columns s=r) by (symmetry;apply Nat.div_unique with (r:=c);lia).
  assert (Mod:(r*gt_columns s+c) mod gt_columns s=c) by (symmetry;apply Nat.mod_unique with (q:=r);lia).
  rewrite Div,Mod;reflexivity.
Qed.

(** ** Loads and root literals *)

(** The epilogue reads [load] only at the views it loads. *)
Lemma ge_run_load_ext : forall load1 load2 output epilogue env,
  (forall view n,In view (ge_tail_views epilogue) -> load1 view n=load2 view n) ->
  ge_run load1 output env epilogue=ge_run load2 output env epilogue.
Proof.
  intros load1 load2 output epilogue;induction epilogue as [|instruction rest IH];intros env Same;[reflexivity|].
  assert (Rest:forall view n,In view (ge_tail_views rest) -> load1 view n=load2 view n).
  { intros view n M;apply Same;unfold ge_tail_views;cbn [flat_map];apply in_or_app;right;exact M. }
  cbn [ge_run].
  destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];cbn [ge_step];
    try reflexivity;try (apply IH;exact Rest).
  - destruct indices as [|index [|]];try reflexivity.
    destruct (env index) as [[[t n|t]|mv|fv|fmt mv]|];try reflexivity;destruct t;try reflexivity.
    rewrite (Same view (Z.to_nat n) ltac:(left;reflexivity)).
    destruct (load2 view (Z.to_nat n));[apply IH;exact Rest|reflexivity].
  - destruct (lookup_bindings env operands);try reflexivity.
    destruct (eval_floating_payload _ _ _);try reflexivity;apply IH;exact Rest.
Qed.
Lemma ge_word_load_ext : forall root epilogue dot row column columns load1 load2 r c acc,
  (forall view n,In view (ge_tail_views epilogue) -> load1 view n=load2 view n) ->
  ge_word root epilogue dot row column columns load1 r c acc=ge_word root epilogue dot row column columns load2 r c acc.
Proof.
  intros root epilogue dot row column columns load1 load2 r c acc Same;unfold ge_word.
  rewrite (ge_run_load_ext load1 load2 _ epilogue _ Same);reflexivity.
Qed.

Lemma ge_root_literal_found : forall root id word,ge_root_literal root id=Some word ->
  In (FloatingInstruction id (FloatConstant Binary32 word) []) root.
Proof.
  induction root as [|head rest IH];intros id word L;[discriminate|].
  destruct head;cbn [ge_root_literal] in L;try (right;apply IH;exact L).
  match goal with o:floating_operation |- _=>destruct o end;try (right;apply IH;exact L).
  match goal with fm:floating_format |- _=>destruct fm end;try (right;apply IH;exact L).
  match goal with ops:list nat |- _=>destruct ops end;[|right;apply IH;exact L].
  match type of L with (if Nat.eqb ?a ?b then _ else _)=_=>destruct (Nat.eqb_spec a b) as [E|_] end;
    [subst;injection L as <-;left;reflexivity|right;apply IH;exact L].
Qed.
Lemma ge_root_literal_member : forall root id,ge_literalb root id=true ->
  exists word,In (FloatingInstruction id (FloatConstant Binary32 word) []) root.
Proof.
  intros root id L;unfold ge_literalb in L.
  destruct (ge_root_literal root id) as [word|] eqn:Found;[|discriminate].
  exists word;exact (ge_root_literal_found _ _ _ Found).
Qed.
(** A root literal's starting binding is a root instruction's binding. *)
Lemma ge_root_environment_member : forall root id,ge_literalb root id=true ->
  exists instruction b,In instruction root /\ tc_root_binding instruction=Some (id,b) /\ ge_root_environment root id=Some b.
Proof.
  intros root id L;destruct (ge_root_literal_member _ _ L) as [w M].
  unfold ge_root_environment.
  match goal with |- context[find ?p root]=>destruct (find p root) as [instruction|] eqn:Found end.
  - destruct (find_some _ _ Found) as [Member Matches].
    destruct (tc_root_binding instruction) as [[other b]|] eqn:Binding;[|discriminate].
    apply Nat.eqb_eq in Matches;subst other.
    exists instruction,b;repeat split;assumption.
  - pose proof (find_none _ _ Found _ M) as Absent;cbn in Absent;rewrite Nat.eqb_refl in Absent;discriminate.
Qed.
