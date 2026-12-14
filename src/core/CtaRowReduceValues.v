(** Values of block-cooperative row reductions (#1687).

    [rr_staged] runs the source phases one after another through memory.
    [rr_kernel] runs the linked phases with retained cells and row statistics,
    reads caller words only from the initial memory and stores only the phases
    marked as stored. Both take the fold evaluator as a parameter:
    [rr_ordered_fold] folds the columns in source order and [rr_tree_fold]
    follows the emitted schedule. For every evaluator the two runs agree on
    every buffer that is not a dropped phase output, so the fold order is the
    only difference between the kernel and its source. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Sorting.Permutation Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome FloatingBits FloatingCompute FloatingValue FloatingOps
  FloatingConversions StructuredIR.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.warpfold Require Import WarpFoldValues.
From Kcert.Analyses.warprow Require Import WarpRowTree.
From Kcert.Core Require Import CtaRowReduceSyntax CtaRowReducePlan.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Programs *)

Definition rr_poison := FloatingBinding (FloatPoison Binary32).
Definition rr_compute op args := match eval_floating Index64 op args with Returned value=>value | _=>rr_poison end.

Definition rr_ref_value (carry:runtime_binding) (slots:list runtime_binding) ref := match ref with
  | StableLocal slot=>nth slot slots rr_poison
  | StableLiteral word=>FloatingBinding (FloatBits Binary32 word)
  | StableCarry=>carry end.

Section Programs.
Variable read:nat->Z->Z.       (* caller words by buffer and element *)
Variable cells:nat->Z->Z.      (* retained cell of a map phase, by column *)
Variable stats:nat->Z.         (* row statistic of a fold phase *)
Variable row:Z.

Definition rr_instruction_value carry column slots instruction := match instruction with
  | RrLoad buffer _ index=>warp_fold_decode (read buffer (rr_index_eval index row 0 column))
  | RrCell phase=>warp_fold_decode (cells phase column)
  | RrStat phase=>warp_fold_decode (stats phase)
  | RrApply op refs=>rr_compute op (map (rr_ref_value carry slots) refs) end.
Fixpoint rr_run carry column slots code := match code with
  | []=>slots
  | instruction::rest=>rr_run carry column (slots++[rr_instruction_value carry column slots instruction]) rest end.

Definition rr_prefix_slots phase := rr_run rr_poison 0 [] (rrp_prefix phase).
(** The words a column contributes to the fold. *)
Definition rr_terms phase column :=
  let slots:=rr_run rr_poison column (rr_prefix_slots phase) (rrp_body phase) in
  map (fun ref=>warp_fold_encode (rr_ref_value rr_poison slots ref)) (rrp_terms phase).
Definition rr_map_value phase column :=
  warp_fold_encode (rr_ref_value rr_poison (rr_run rr_poison column [] (rrp_body phase)) (rrp_result phase)).
Definition rr_fold_value (fold:rr_fold_op->Z->(Z->list Z)->Z) op seed phase :=
  let carry:=warp_fold_decode (fold op seed (rr_terms phase)) in
  warp_fold_encode (rr_ref_value carry (rr_run carry 0 (rr_prefix_slots phase) (rrp_post phase)) (rrp_result phase)).
(** The word a phase produces for a column; a fold ignores the column. *)
Definition rr_phase_value fold phase column := match rrp_kind phase with
  | RrMap=>rr_map_value phase column
  | RrFold op seed=>rr_fold_value fold op seed phase end.
End Programs.

(** Programs depend only on the words they read. *)
Definition rr_agree columns (cell:bool) row (first second:(nat->Z->Z)*(nat->Z->Z)*(nat->Z)) instruction instruction' :=
  forall carry column slots,(0<=column<columns \/ cell=false /\ column=0)->
  rr_instruction_value (fst (fst first)) (snd (fst first)) (snd first) row carry column slots instruction=
  rr_instruction_value (fst (fst second)) (snd (fst second)) (snd second) row carry column slots instruction'.
Lemma rr_run_agree : forall columns cell row first second code code',
  Forall2 (rr_agree columns cell row first second) code code' -> forall carry column slots,
  (0<=column<columns \/ cell=false /\ column=0)->
  rr_run (fst (fst first)) (snd (fst first)) (snd first) row carry column slots code=
  rr_run (fst (fst second)) (snd (fst second)) (snd second) row carry column slots code'.
Proof.
  intros columns cell row first second code code' Same;induction Same as [|i i' rest rest' Head Tail IH];
    intros carry column slots Column;[reflexivity|].
  cbn [rr_run];rewrite (Head carry column slots Column);apply IH;exact Column.
Qed.

(** ** Folds *)

Definition rr_word word := warp_fold_decode word.
(** One source step on FP32 words. *)
Definition rr_step op acc (terms:list Z) : Z := warp_fold_encode (match op,terms with
  | RrAdd false,[v]=>rr_compute warp_fold_add_operation [rr_word acc;rr_word v]
  | RrAdd true,[v]=>rr_compute warp_fold_add_operation [rr_word v;rr_word acc]
  | RrFma,[a;b]=>rr_compute (FloatFMA Binary32 NearestEven) [rr_word a;rr_word b;rr_word acc]
  | RrPick predicate value_first value_on_true,[v]=>
    let flag:=rr_compute (FloatCompare Binary32 predicate) (if value_first then [rr_word v;rr_word acc] else [rr_word acc;rr_word v]) in
    rr_compute (FloatSelect Binary32) (flag::if value_on_true then [rr_word v;rr_word acc] else [rr_word acc;rr_word v])
  | _,_=>rr_poison end).
Definition rr_merge op a b := rr_step (rr_merge_op op) a [b].

Definition rr_ordered_fold columns op seed (terms:Z->list Z) :=
  fold_left (fun acc column=>rr_step op acc (terms (Z.of_nat column))) (seq 0 columns) seed.

(** The columns of one thread in execution order: the emitted loop from
    [thread*vector] to [columns] with step [vector*threads]. *)
Definition rr_chunk_count columns threads vector thread :=
  ((columns-thread*vector+(vector*threads-1))/(vector*threads))%nat.
Definition rr_thread_columns columns threads vector thread : list nat :=
  flat_map (fun chunk=>map (fun lane=>(chunk*(vector*threads)+thread*vector+lane)%nat) (seq 0 vector))
    (seq 0 (rr_chunk_count columns threads vector thread)).
Definition rr_thread_partial columns threads vector op seed (terms:Z->list Z) thread :=
  fold_left (fun acc column=>rr_step op acc (terms (Z.of_nat column))) (rr_thread_columns columns threads vector thread) seed.
Definition rr_warp_root columns threads vector op seed terms warp :=
  warp_row_root 5 (rr_merge op) (fun lane=>rr_thread_partial columns threads vector op seed terms (32*warp+lane)).
Definition rr_tree_fold columns warps vector op seed terms :=
  let root:=rr_warp_root columns (32*warps) vector op seed terms in
  fold_left (fun acc warp=>rr_merge op acc (root warp)) (seq 1 (warps-1)) (root 0%nat).

(** Every column belongs to exactly one thread. *)
Lemma rr_map_shift : forall start count,map (fun lane=>(start+lane)%nat) (seq 0 count)=seq start count.
Proof.
  intros start count;apply nth_ext with (d:=(start+0)%nat) (d':=0%nat);rewrite ?length_map,?length_seq;[reflexivity|].
  intros n Bound;rewrite (map_nth (fun lane=>(start+lane)%nat)),!seq_nth by exact Bound;lia.
Qed.
Lemma rr_thread_columns_member : forall columns threads vector thread column,
  (0<vector)%nat->(0<threads)%nat->(columns mod vector=0)%nat->
  In column (rr_thread_columns columns threads vector thread) <->
  (column<columns /\ exists chunk lane,lane<vector /\ column=chunk*(vector*threads)+thread*vector+lane)%nat.
Proof.
  intros columns threads vector thread column V T Whole;unfold rr_thread_columns,rr_chunk_count.
  assert (Positive:(0<vector*threads)%nat) by nia.
  set (stride:=(vector*threads)%nat) in *.
  rewrite in_flat_map;split.
  - intros [chunk [Chunk Lane]];apply in_map_iff in Lane as [lane [<- Lane]];apply in_seq in Chunk,Lane.
    split;[|exists chunk,lane;split;[lia|reflexivity]].
    assert (Bound:(chunk*stride+stride<=columns-thread*vector+(stride-1))%nat).
    { assert ((S chunk)<=(columns-thread*vector+(stride-1))/stride)%nat by lia.
      pose proof (Nat.Div0.mul_div_le (columns-thread*vector+(stride-1)) stride);nia. }
    apply Nat.Div0.div_exact in Whole;set (q:=(columns/vector)%nat) in *.
    unfold stride in *;assert ((chunk*threads+thread)*vector<q*vector)%nat by nia.
    assert (chunk*threads+thread<q)%nat by nia;nia.
  - intros [Bound [chunk [lane [Lane Same]]]];exists chunk;split.
    + apply in_seq;split;[lia|cbn;apply Nat.lt_le_trans with (S chunk);[lia|]].
      apply Nat.div_le_lower_bound;nia.
    + apply in_map_iff;exists lane;split;[lia|apply in_seq;lia].
Qed.
Lemma rr_flat_map_nodup : forall (A B:Type) (f:A->list B) values,NoDup values->(forall x,In x values->NoDup (f x))->
  (forall x y b,In x values->In y values->In b (f x)->In b (f y)->x=y)->NoDup (flat_map f values).
Proof.
  intros A B f values Distinct;induction Distinct as [|x rest Fresh Distinct IH];intros Each Apart;cbn;[constructor|].
  apply NoDup_app;[apply Each;left;reflexivity|apply IH;[intros;apply Each;right;assumption|]|].
  - intros a b c A1 A2;apply Apart;right;assumption.
  - intros b Left Right;apply in_flat_map in Right as [y [Member Inside]].
    apply Fresh;rewrite (Apart x y b);[exact Member|left;reflexivity|right;exact Member|exact Left|exact Inside].
Qed.
Lemma rr_chunk_unique : forall vector threads thread thread' chunk chunk' lane lane',
  (lane<vector->lane'<vector->thread<threads->thread'<threads->
  chunk*(vector*threads)+thread*vector+lane=chunk'*(vector*threads)+thread'*vector+lane'->
  thread=thread' /\ chunk=chunk' /\ lane=lane')%nat.
Proof.
  intros vector threads thread thread' chunk chunk' lane lane' L L' T T' Same.
  assert (Unit:(chunk*threads+thread=chunk'*threads+thread' /\ lane=lane')%nat).
  { apply (Nat.div_mod_unique vector);[lia|lia|nia]. }
  destruct Unit as [Unit Lanes].
  assert (Pair:(chunk=chunk' /\ thread=thread')%nat) by (apply (Nat.div_mod_unique threads);lia).
  destruct Pair;auto.
Qed.
Theorem rr_thread_columns_partition : forall columns threads vector,
  (0<vector)%nat->(0<threads)%nat->(columns mod vector=0)%nat->
  Permutation (flat_map (rr_thread_columns columns threads vector) (seq 0 threads)) (seq 0 columns).
Proof.
  intros columns threads vector V T Whole;apply NoDup_Permutation;[|apply seq_NoDup|].
  - apply rr_flat_map_nodup;[apply seq_NoDup| |].
    + intros thread Thread;apply in_seq in Thread;unfold rr_thread_columns;apply rr_flat_map_nodup;[apply seq_NoDup| |].
      * intros chunk _;rewrite rr_map_shift;apply seq_NoDup.
      * intros chunk chunk' column _ _ In1 In2;apply in_map_iff in In1 as [a [Ea Ia]],In2 as [b [Eb Ib]].
        apply in_seq in Ia,Ib;apply (rr_chunk_unique vector threads thread thread chunk chunk' a b);lia.
    + intros t t' column Ht Ht' In1 In2;apply in_seq in Ht,Ht'.
      apply rr_thread_columns_member in In1 as [_ [a [b [Lb Eb]]]];try assumption.
      apply rr_thread_columns_member in In2 as [_ [c [d [Ld Ed]]]];try assumption.
      apply (rr_chunk_unique vector threads t t' a c b d);lia.
  - intros column;rewrite in_flat_map;split.
    + intros [t [Ht Member]];apply rr_thread_columns_member in Member as [Bound _];try assumption;apply in_seq;lia.
    + intros Bound;apply in_seq in Bound.
      exists ((column/vector) mod threads)%nat;split;[apply in_seq;pose proof (Nat.mod_upper_bound (column/vector) threads);lia|].
      apply rr_thread_columns_member;try assumption;split;[lia|].
      exists ((column/vector)/threads)%nat,(column mod vector)%nat;split;[apply Nat.mod_upper_bound;lia|].
      pose proof (Nat.div_mod_eq column vector);pose proof (Nat.div_mod_eq (column/vector) threads);nia.
Qed.

(** The unrolled cells of a fused kernel are the loop's columns in order. *)
Definition rr_cell_column threads vector thread cell :=
  ((cell/vector)*(vector*threads)+cell mod vector+thread*vector)%nat.
Lemma rr_seq_chunks : forall count vector,(0<vector)%nat->
  seq 0 (count*vector)=flat_map (fun chunk=>map (fun lane=>(chunk*vector+lane)%nat) (seq 0 vector)) (seq 0 count).
Proof.
  intros count vector V;induction count as [|count IH];[reflexivity|].
  rewrite seq_S,flat_map_app,<-IH;replace (S count*vector)%nat with (count*vector+vector)%nat by lia.
  rewrite seq_app;f_equal;cbn [flat_map];rewrite app_nil_r,rr_map_shift;reflexivity.
Qed.
Theorem rr_unrolled_columns : forall columns threads vector thread,
  (0<vector)%nat->(thread<threads)%nat->(columns mod (vector*threads)=0)%nat->
  map (rr_cell_column threads vector thread) (seq 0 (columns/threads))=rr_thread_columns columns threads vector thread.
Proof.
  intros columns threads vector thread V T Whole;apply Nat.Div0.div_exact in Whole.
  set (q:=(columns/(vector*threads))%nat) in *.
  assert (Cells:(columns/threads=q*vector)%nat) by (symmetry;apply Nat.div_unique with 0%nat;nia).
  assert (Chunks:rr_chunk_count columns threads vector thread=q).
  { unfold rr_chunk_count;rewrite Whole;set (stride:=(vector*threads)%nat) in *.
    assert (Start:(thread*vector+vector<=stride)%nat) by (unfold stride;nia).
    destruct q as [|q'].
    - rewrite Nat.mul_0_r;apply Nat.div_small;lia.
    - symmetry;apply Nat.div_unique with (stride-1-thread*vector)%nat;nia. }
  unfold rr_thread_columns;rewrite Cells,Chunks,rr_seq_chunks by exact V.
  rewrite flat_map_concat_map,concat_map,map_map,flat_map_concat_map;f_equal.
  apply map_ext;intros chunk;rewrite map_map;apply map_ext_in;intros lane Lane;apply in_seq in Lane.
  unfold rr_cell_column.
  rewrite (Nat.div_add_l chunk vector lane) by lia;rewrite (Nat.div_small lane) by lia.
  rewrite (Nat.add_comm (chunk*vector)),Nat.Div0.mod_add,(Nat.mod_small lane) by lia;lia.
Qed.

(** ** Memory *)

Definition rr_memory := nat->Z->Z.
Definition rr_phase_cellb columns rows phase index := match rrp_kind phase with
  | RrMap=>(0<=?index) && (index<?rows*columns)
  | RrFold _ _=>(0<=?index) && (index<?rows) end.
Definition rr_phase_word columns phase (value:Z->Z->Z) index := match rrp_kind phase with
  | RrMap=>value (index/columns) (index mod columns)
  | RrFold _ _=>value index 0 end.
Definition rr_store columns rows phase value (memory:rr_memory) : rr_memory := fun buffer index=>
  if Nat.eqb buffer (rrp_output phase) && rr_phase_cellb columns rows phase index
  then rr_phase_word columns phase value index else memory buffer index.

(** The source: every phase reads the memory its predecessors left. *)
Fixpoint rr_staged columns rows fold phases memory : rr_memory := match phases with
  | []=>memory
  | phase::rest=>rr_staged columns rows fold rest
      (rr_store columns rows phase (fun row=>rr_phase_value memory (fun _ _=>0) (fun _=>0) row fold phase) memory) end.

(** The kernel: every phase reads the initial memory and the retained words. *)
Definition rr_kept (done:list (Z->Z->Z)) phase := nth phase done (fun _ _=>0).
Definition rr_retain fold memory done phase row :=
  rr_phase_value memory (fun source=>rr_kept done source row) (fun source=>rr_kept done source row 0) row fold phase.
Definition rr_retained fold memory phases :=
  fold_left (fun done phase=>(done++[rr_retain fold memory done phase])%list) phases [].
Definition rr_stores columns rows (entries:list (rr_phase*(Z->Z->Z))) memory :=
  fold_left (fun state entry=>rr_store columns rows (fst entry) (snd entry) state) entries memory.
Definition rr_kernel columns rows fold (marked:list (rr_phase*bool)) memory :=
  rr_stores columns rows (map (fun entry=>(fst (fst entry),snd entry))
    (filter (fun entry=>snd (fst entry)) (combine marked (rr_retained fold memory (map fst marked))))) memory.

Definition rr_fold_extensional columns (fold:rr_fold_op->Z->(Z->list Z)->Z) := forall op seed terms terms',
  (forall column,0<=column<columns->terms column=terms' column)->fold op seed terms=fold op seed terms'.
Lemma rr_fold_left_ext_in : forall (A B:Type) (f g:A->B->A) values start,(forall a b,In b values->f a b=g a b)->
  fold_left f values start=fold_left g values start.
Proof.
  intros A B f g values;induction values as [|b rest IH];intros start Same;[reflexivity|].
  cbn;rewrite (Same start b) by (left;reflexivity);apply IH;intros;apply Same;right;assumption.
Qed.
Lemma rr_ordered_extensional : forall columns,rr_fold_extensional (Z.of_nat columns) (rr_ordered_fold columns).
Proof.
  intros columns op seed terms terms' Same;unfold rr_ordered_fold;apply rr_fold_left_ext_in.
  intros acc column Member;apply in_seq in Member;rewrite Same by lia;reflexivity.
Qed.
Lemma rr_node_ext : forall levels operation leaves leaves' level j,(forall j,leaves j=leaves' j)->
  warp_row_node_value levels operation leaves level j=warp_row_node_value levels operation leaves' level j.
Proof. intros levels operation leaves leaves' level;induction level;intros j Same;cbn;[apply Same|rewrite !IHlevel by exact Same;reflexivity]. Qed.
Lemma rr_tree_extensional : forall columns warps vector,(0<vector)%nat->(0<warps)%nat->(columns mod vector=0)%nat->
  rr_fold_extensional (Z.of_nat columns) (rr_tree_fold columns warps vector).
Proof.
  intros columns warps vector V W Whole op seed terms terms' Same;unfold rr_tree_fold.
  assert (Roots:forall warp,rr_warp_root columns (32*warps) vector op seed terms warp=
    rr_warp_root columns (32*warps) vector op seed terms' warp).
  { intros warp;unfold rr_warp_root,warp_row_root;apply rr_node_ext;intros lane;unfold rr_thread_partial.
    apply rr_fold_left_ext_in;intros acc column Member.
    apply rr_thread_columns_member in Member as [Bound _];[|lia|lia|exact Whole];rewrite Same by lia;reflexivity. }
  rewrite Roots;apply rr_fold_left_ext_in;intros acc warp _;rewrite Roots;reflexivity.
Qed.

(** ** Stores of distinct outputs *)

Definition rr_entry_outputs (entries:list (rr_phase*(Z->Z->Z))) := map (fun entry=>rrp_output (fst entry)) entries.
Lemma rr_stores_cons : forall columns rows entry rest memory,
  rr_stores columns rows (entry::rest) memory=rr_stores columns rows rest (rr_store columns rows (fst entry) (snd entry) memory).
Proof. reflexivity. Qed.
Lemma rr_stores_other : forall columns rows entries memory buffer index,~In buffer (rr_entry_outputs entries)->
  rr_stores columns rows entries memory buffer index=memory buffer index.
Proof.
  intros columns rows entries;induction entries as [|entry rest IH];intros memory buffer index Outside;[reflexivity|].
  cbn in Outside;rewrite rr_stores_cons,IH by tauto;unfold rr_store.
  destruct (Nat.eqb_spec buffer (rrp_output (fst entry)));[exfalso;apply Outside;left;congruence|reflexivity].
Qed.
Lemma rr_stores_entry : forall columns rows entries memory phase value index,NoDup (rr_entry_outputs entries)->
  In (phase,value) entries->rr_stores columns rows entries memory (rrp_output phase) index=
  if rr_phase_cellb columns rows phase index then rr_phase_word columns phase value index else memory (rrp_output phase) index.
Proof.
  intros columns rows entries;induction entries as [|entry rest IH];intros memory phase value index Distinct Member;[contradiction|].
  cbn in Distinct;inversion Distinct as [|? ? Fresh Distinct'];subst;destruct Member as [->|Member].
  - rewrite rr_stores_cons,rr_stores_other by exact Fresh;unfold rr_store;cbn [fst snd];rewrite Nat.eqb_refl;reflexivity.
  - rewrite rr_stores_cons,(IH _ phase value) by assumption;destruct (rr_phase_cellb columns rows phase index);[reflexivity|].
    unfold rr_store;destruct (Nat.eqb_spec (rrp_output phase) (rrp_output (fst entry))) as [Same|Other];[|reflexivity].
    exfalso;apply Fresh;rewrite <-Same;apply in_map_iff;exists (phase,value);auto.
Qed.

(** ** Linking *)

Lemma rr_all_forall2 : forall (A B:Type) (f:A->option B) values results,rr_all f values=Some results->
  Forall2 (fun x y=>f x=Some y) values results.
Proof.
  intros A B f values;induction values as [|x rest IH];intros results Checked;cbn in Checked;[injection Checked as <-;constructor|].
  destruct (f x) eqn:Head;[|discriminate];destruct (rr_all f rest) eqn:Tail;[|discriminate].
  injection Checked as <-;constructor;[exact Head|apply IH;reflexivity].
Qed.
Lemma rr_find_position : forall defined buffer start position phase,
  find (fun entry=>Nat.eqb (rrp_output (snd entry)) buffer) (combine (seq start (List.length defined)) defined)=Some (position,phase)->
  (start<=position)%nat /\ nth_error defined (position-start)=Some phase /\ rrp_output phase=buffer.
Proof.
  intros defined buffer;induction defined as [|head rest IH];intros start position phase Found;cbn in Found;[discriminate|].
  destruct (Nat.eqb_spec (rrp_output head) buffer) as [Same|Other].
  - injection Found as <- <-;rewrite Nat.sub_diag;auto.
  - destruct (IH _ _ _ Found) as [Bound [At Same]];split;[lia|split;[|exact Same]].
    replace (position-start)%nat with (S (position-S start)) by lia;exact At.
Qed.
Lemma rr_definition_some : forall defined buffer position phase,rr_definition defined buffer=Some (position,phase)->
  nth_error defined position=Some phase /\ rrp_output phase=buffer.
Proof.
  intros defined buffer position phase Found;destruct (rr_find_position _ _ _ _ _ Found) as [_ [At Same]].
  rewrite Nat.sub_0_r in At;auto.
Qed.
Lemma rr_definition_none : forall defined buffer,rr_definition defined buffer=None->~In buffer (map rrp_output defined).
Proof.
  intros defined buffer Missing Member;apply in_map_iff in Member as [phase [Same Member]].
  apply In_nth_error in Member as [position At].
  assert (General:forall (values:list rr_phase) start n,nth_error values n=Some phase->
    nth_error (combine (seq start (List.length values)) values) n=Some ((start+n)%nat,phase)).
  { induction values as [|v rest IHv];intros start [|n] Found;cbn in Found|-*;try discriminate.
    - injection Found as ->;rewrite Nat.add_0_r;reflexivity.
    - rewrite IHv by exact Found;f_equal;f_equal;lia. }
  pose proof (find_none _ _ Missing _ (nth_error_In _ _ (General defined 0%nat position At))) as Absent.
  cbn in Absent;apply Nat.eqb_neq in Absent;exact (Absent Same).
Qed.

Lemma rr_retained_length : forall fold memory phases,List.length (rr_retained fold memory phases)=List.length phases.
Proof.
  assert (General:forall fold memory phases done,
    List.length (fold_left (fun done phase=>(done++[rr_retain fold memory done phase])%list) phases done)=
    (List.length done+List.length phases)%nat).
  { intros fold memory phases;induction phases as [|phase rest IH];intros done;cbn [fold_left List.length];[lia|].
    rewrite IH,length_app;cbn;lia. }
  intros;apply General.
Qed.

Definition rr_linked_entries fold memory defined := combine defined (rr_retained fold memory defined).
Lemma rr_combine_outputs : forall defined (values:list (Z->Z->Z)),List.length values=List.length defined->
  rr_entry_outputs (combine defined values)=map rrp_output defined.
Proof.
  intros defined;induction defined as [|head rest IH];intros [|value values] Length;try discriminate;[reflexivity|].
  cbn;f_equal;apply IH;injection Length as Same;exact Same.
Qed.
Lemma rr_linked_outputs : forall fold memory defined,
  rr_entry_outputs (rr_linked_entries fold memory defined)=map rrp_output defined.
Proof. intros;apply rr_combine_outputs,rr_retained_length. Qed.
Lemma rr_combine_app : forall (A B:Type) (a c:list A) (b d:list B),List.length a=List.length b->
  combine (a++c) (b++d)=(combine a b++combine c d)%list.
Proof.
  intros A B a c;induction a as [|x a IH];intros [|y b] d Length;try discriminate;[reflexivity|].
  cbn;rewrite IH by (injection Length as Same;exact Same);reflexivity.
Qed.
Lemma rr_combine_at : forall (A B:Type) (first:list A) (second:list B) n x y,
  nth_error first n=Some x->nth_error second n=Some y->In (x,y) (combine first second).
Proof.
  intros A B first;induction first as [|a first IH];intros [|b second] [|n] x y Fx Sy;cbn in *;try discriminate.
  - injection Fx as ->;injection Sy as ->;left;reflexivity.
  - right;eapply IH;eassumption.
Qed.
Lemma rr_linked_entry : forall fold memory defined position phase,nth_error defined position=Some phase->
  In (phase,rr_kept (rr_retained fold memory defined) position) (rr_linked_entries fold memory defined).
Proof.
  intros fold memory defined position phase At;apply rr_combine_at with position;[exact At|].
  apply nth_error_nth';rewrite rr_retained_length;apply nth_error_Some;congruence.
Qed.

Section Link.
Variables columns rows:Z.
Variable fold:rr_fold_op->Z->(Z->list Z)->Z.
Hypothesis Columns:0<columns.
Hypothesis Extensional:rr_fold_extensional columns fold.

(** The words of the defined phases are in memory, every other buffer is initial. *)
Definition rr_reaches defined (initial current:rr_memory) := forall buffer index,
  current buffer index=rr_stores columns rows (rr_linked_entries fold initial defined) initial buffer index.

Lemma rr_link_instruction_agree : forall defined initial current cell row instruction linked,
  rr_reaches defined initial current->NoDup (map rrp_output defined)->0<=row<rows->
  rr_link_instruction columns defined cell instruction=Some linked->
  let done:=rr_retained fold initial defined in
  rr_agree columns cell row (current,(fun _ _=>0),(fun _=>0))
    (initial,(fun source=>rr_kept done source row),(fun source=>rr_kept done source row 0)) instruction linked.
Proof.
  intros defined initial current cell row instruction linked Reaches Distinct Row Link done carry column slots Column;cbn [fst snd].
  assert (Distinct':NoDup (rr_entry_outputs (rr_linked_entries fold initial defined))) by (rewrite rr_linked_outputs;exact Distinct).
  destruct instruction as [buffer words index|source|source|op refs];cbn [rr_link_instruction] in Link;try discriminate.
  - destruct (rr_definition defined buffer) as [[position phase]|] eqn:Found.
    + destruct (rr_definition_some _ _ _ _ Found) as [At Same].
      pose proof (rr_linked_entry fold initial _ _ _ At) as Member.
      destruct (rrp_kind phase) as [|fold_op seed] eqn:Kind.
      * destruct cell;[|discriminate];cbn [andb] in Link.
        destruct (rr_index_eqb index (rr_element_index columns)) eqn:Index;[|discriminate];injection Link as <-.
        apply rr_index_eqb_spec in Index;subst index buffer;cbn [rr_instruction_value rr_element_index rr_index_eval].
        destruct Column as [Column|[Impossible _]];[|discriminate].
        rewrite Reaches,(rr_stores_entry _ _ _ _ _ _ _ Distinct' Member).
        unfold rr_phase_cellb,rr_phase_word;rewrite Kind.
        replace (columns*row+0*0+1*column+0) with (column+row*columns) by ring.
        rewrite (proj2 (Z.leb_le 0 (column+row*columns))) by nia.
        rewrite (proj2 (Z.ltb_lt (column+row*columns) (rows*columns))) by nia;cbn [andb].
        rewrite Z.div_add,Z.mod_add,Z.div_small,Z.mod_small by lia;reflexivity.
      * destruct (rr_index_eqb index rr_row_index) eqn:Index;[|discriminate];injection Link as <-.
        apply rr_index_eqb_spec in Index;subst index buffer;cbn [rr_instruction_value rr_row_index rr_index_eval].
        rewrite Reaches,(rr_stores_entry _ _ _ _ _ _ _ Distinct' Member).
        unfold rr_phase_cellb,rr_phase_word;rewrite Kind.
        replace (1*row+0*0+0*column+0) with row by ring.
        rewrite (proj2 (Z.leb_le 0 row)),(proj2 (Z.ltb_lt row rows)) by lia;reflexivity.
    + injection Link as <-;cbn [rr_instruction_value];rewrite Reaches,rr_stores_other;[reflexivity|].
      rewrite rr_linked_outputs;apply rr_definition_none;exact Found.
  - injection Link as <-;reflexivity.
Qed.

Lemma rr_link_code_agree : forall defined initial current cell row code linked,
  rr_reaches defined initial current->NoDup (map rrp_output defined)->0<=row<rows->
  rr_all (rr_link_instruction columns defined cell) code=Some linked->
  let done:=rr_retained fold initial defined in forall carry column slots,(0<=column<columns \/ cell=false /\ column=0)->
  rr_run current (fun _ _=>0) (fun _=>0) row carry column slots code=
  rr_run initial (fun source=>rr_kept done source row) (fun source=>rr_kept done source row 0) row carry column slots linked.
Proof.
  intros defined initial current cell row code linked Reaches Distinct Row Link done carry column slots Column.
  apply rr_all_forall2 in Link.
  apply (rr_run_agree columns cell row (current,(fun _ _=>0),(fun _=>0))
    (initial,(fun source=>rr_kept done source row),(fun source=>rr_kept done source row 0)));[|exact Column].
  eapply Forall2_impl;[|exact Link];intros a b Linked;eapply rr_link_instruction_agree;eassumption.
Qed.

Lemma rr_link_phase_value : forall defined initial current phase linked row column,
  rr_reaches defined initial current->NoDup (map rrp_output defined)->0<=row<rows->0<=column<columns->
  rr_link_phase columns defined phase=Some linked->
  rr_phase_value current (fun _ _=>0) (fun _=>0) row fold phase column=
  rr_retain fold initial (rr_retained fold initial defined) linked row column.
Proof.
  intros defined initial current phase linked row column Reaches Distinct Row Column Link;unfold rr_link_phase in Link.
  destruct (rr_all _ (rrp_prefix phase)) as [prefix|] eqn:Prefix;[|discriminate].
  destruct (rr_all _ (rrp_body phase)) as [body|] eqn:Body;[|discriminate].
  destruct (rr_all _ (rrp_post phase)) as [post|] eqn:Post;[|discriminate].
  destruct (rr_definition _ _);[discriminate|].
  destruct (_ && _);[|discriminate];injection Link as <-.
  unfold rr_retain,rr_phase_value;cbn [rrp_kind];destruct (rrp_kind phase) as [|op seed].
  - unfold rr_map_value;cbn [rrp_body rrp_result].
    rewrite (rr_link_code_agree _ _ _ _ _ _ _ Reaches Distinct Row Body) by (left;exact Column);reflexivity.
  - set (linked:={|rrp_kind:=RrFold op seed;rrp_prefix:=prefix;rrp_body:=body;rrp_terms:=rrp_terms phase;rrp_post:=post;
      rrp_result:=rrp_result phase;rrp_output:=rrp_output phase;rrp_extent:=rrp_extent phase|}).
    set (cells:=fun source=>rr_kept (rr_retained fold initial defined) source row).
    set (stats:=fun source=>rr_kept (rr_retained fold initial defined) source row 0).
    assert (Slots:rr_prefix_slots current (fun _ _=>0) (fun _=>0) row phase=rr_prefix_slots initial cells stats row linked).
    { apply (rr_link_code_agree _ _ _ _ _ _ _ Reaches Distinct Row Prefix);right;auto. }
    assert (Total:fold op seed (rr_terms current (fun _ _=>0) (fun _=>0) row phase)=fold op seed (rr_terms initial cells stats row linked)).
    { apply Extensional;intros c Range;unfold rr_terms;rewrite Slots;cbn [linked rrp_body rrp_terms].
      rewrite (rr_link_code_agree _ _ _ _ _ _ _ Reaches Distinct Row Body) by (left;exact Range);reflexivity. }
    unfold rr_fold_value;rewrite Total,Slots;cbn [linked rrp_post rrp_result].
    rewrite (rr_link_code_agree _ _ _ _ _ _ _ Reaches Distinct Row Post) by (right;auto);reflexivity.
Qed.

Lemma rr_store_ext : forall phase value value' memory memory' buffer index,
  (forall row column,0<=row<rows->0<=column<columns->value row column=value' row column)->
  (forall b i,memory b i=memory' b i)->
  rr_store columns rows phase value memory buffer index=rr_store columns rows phase value' memory' buffer index.
Proof.
  intros phase value value' memory memory' buffer index Same Memory;unfold rr_store,rr_phase_cellb,rr_phase_word.
  destruct (Nat.eqb _ _);cbn [andb];[|apply Memory].
  destruct (rrp_kind phase);destruct ((0<=?index) && _) eqn:Cell;try apply Memory;
    apply andb_true_iff in Cell as [Low High];apply Z.leb_le in Low;apply Z.ltb_lt in High.
  - apply Same;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]|apply Z.mod_pos_bound;lia].
  - apply Same;lia.
Qed.

Lemma rr_link_shape : forall defined phase linked,rr_link_phase columns defined phase=Some linked->
  rrp_kind linked=rrp_kind phase /\ rrp_output linked=rrp_output phase /\ ~In (rrp_output phase) (map rrp_output defined).
Proof.
  intros defined phase linked Link;unfold rr_link_phase in Link.
  destruct (rr_all _ _);[|discriminate];destruct (rr_all _ _);[|discriminate];destruct (rr_all _ _);[|discriminate].
  destruct (rr_definition defined (rrp_output phase)) eqn:Fresh;[discriminate|].
  destruct (_ && _);[|discriminate];injection Link as <-;repeat split;apply rr_definition_none;exact Fresh.
Qed.

Theorem rr_link_staged : forall phases defined linked initial current,
  rr_reaches defined initial current->NoDup (map rrp_output defined)->rr_link columns defined phases=Some linked->
  NoDup (map rrp_output linked) /\
  rr_reaches linked initial (rr_staged columns rows fold phases current).
Proof.
  intros phases;induction phases as [|phase rest IH];intros defined linked initial current Reaches Distinct Link;cbn in Link|-*.
  - injection Link as <-;auto.
  - destruct (rr_link_phase columns defined phase) as [next|] eqn:Next;[|discriminate].
    destruct (rr_link_shape _ _ _ Next) as [Kind [Output Fresh]].
    apply (IH (defined++[next])%list);[| |exact Link].
    + intros buffer index;unfold rr_linked_entries,rr_retained;rewrite fold_left_app;cbn [fold_left].
      fold (rr_retained fold initial defined).
      rewrite rr_combine_app by (symmetry;apply rr_retained_length);unfold rr_stores;rewrite fold_left_app;cbn [fold_left combine fst snd].
      fold (rr_stores columns rows (combine defined (rr_retained fold initial defined)) initial).
      transitivity (rr_store columns rows next (fun row=>rr_phase_value current (fun _ _=>0) (fun _=>0) row fold phase) current buffer index).
      { unfold rr_store,rr_phase_cellb,rr_phase_word;rewrite Kind,Output;reflexivity. }
      apply rr_store_ext;[|exact Reaches].
      intros row column Row Column;apply rr_link_phase_value;assumption.
    + rewrite map_app;cbn;rewrite Output;apply NoDup_app;[exact Distinct|constructor;[tauto|constructor]|].
      intros b Left [<-|[]];exact (Fresh Left).
Qed.

(** The fused kernel and the staged source agree on every buffer except the
    outputs the kernel does not store. *)
Theorem rr_fused_memory : forall phases marked memory buffer index,
  rr_link columns [] phases=Some (map fst marked)->
  ~In buffer (map (fun entry=>rrp_output (fst entry)) (filter (fun entry=>negb (snd entry)) marked))->
  rr_kernel columns rows fold marked memory buffer index=rr_staged columns rows fold phases memory buffer index.
Proof.
  intros phases marked memory buffer index Link Kept.
  destruct (rr_link_staged phases [] (map fst marked) memory memory ltac:(intros b i;reflexivity) ltac:(constructor) Link)
    as [Distinct Reaches].
  rewrite Reaches;unfold rr_kernel,rr_linked_entries.
  set (values:=rr_retained fold memory (map fst marked)).
  assert (Length:List.length values=List.length marked) by (unfold values;rewrite rr_retained_length,length_map;reflexivity).
  clearbody values;clear Reaches Link.
  assert (Entries:forall phase value,In (phase,value) (map (fun entry=>(fst (fst entry),snd entry))
      (filter (fun entry=>snd (fst entry)) (combine marked values)))->In (phase,value) (combine (map fst marked) values)).
  { intros phase value Member;apply in_map_iff in Member as [[[p flag] v] [Same Member]];cbn in Same;injection Same as -> ->.
    apply filter_In in Member as [Member _];revert values Length Member;clear.
    induction marked as [|[q f] rest IH];intros [|v values] Length Member;cbn in *;try contradiction;try discriminate.
    destruct Member as [Same|Member];[injection Same as -> _ ->;left;reflexivity|right;apply IH;[lia|exact Member]]. }
  assert (Distinct':NoDup (rr_entry_outputs (combine (map fst marked) values)))
    by (rewrite rr_combine_outputs by (rewrite length_map;exact Length);exact Distinct).
  assert (Sub:NoDup (rr_entry_outputs (map (fun entry=>(fst (fst entry),snd entry))
      (filter (fun entry=>snd (fst entry)) (combine marked values))))).
  { clear-Distinct Length;revert values Length Distinct;induction marked as [|[q f] rest IH];intros [|v values] Length Distinct;
      cbn in *;try discriminate;try constructor.
    inversion Distinct as [|? ? Fresh Distinct'];subst;destruct f;cbn;[constructor|];try (apply IH;[lia|exact Distinct']).
    intros Member;apply Fresh;unfold rr_entry_outputs in Member;rewrite map_map in Member.
    apply in_map_iff in Member as [[[p flag] w] [Same Member]];cbn in Same.
    apply filter_In in Member as [Member _];apply in_combine_l in Member;rewrite map_map;apply in_map_iff;exists (p,flag);auto. }
  destruct (in_dec Nat.eq_dec buffer (map (fun entry=>rrp_output (fst entry)) marked)) as [Output|Other].
  - apply in_map_iff in Output as [[phase flag] [Same Member]];cbn in Same;subst buffer.
    destruct flag;[|exfalso;apply Kept;apply in_map_iff;exists (phase,false);split;[reflexivity|apply filter_In;auto]].
    apply In_nth_error in Member as [position At].
    destruct (nth_error values position) as [value|] eqn:Value;
      [|apply nth_error_None in Value;assert (position<List.length marked)%nat by (apply nth_error_Some;congruence);lia].
    pose proof (rr_combine_at _ _ _ _ _ _ _ At Value) as Both.
    assert (Stored:In (phase,value) (map (fun entry=>(fst (fst entry),snd entry))
        (filter (fun entry=>snd (fst entry)) (combine marked values)))).
    { apply in_map_iff;exists (phase,true,value);split;[reflexivity|apply filter_In;auto]. }
    rewrite (rr_stores_entry _ _ _ _ _ _ _ Sub Stored),(rr_stores_entry _ _ _ _ _ _ _ Distinct' (Entries _ _ Stored));reflexivity.
  - rewrite !rr_stores_other;[reflexivity| |].
    + rewrite rr_combine_outputs by (rewrite length_map;exact Length);rewrite map_map;exact Other.
    + intros Member;apply Other;unfold rr_entry_outputs in Member;rewrite map_map in Member.
      apply in_map_iff in Member as [[[p flag] w] [Same Member]];cbn in Same;subst buffer.
      apply filter_In in Member as [Member _];apply in_combine_l in Member;apply in_map_iff;exists (p,flag);auto.
Qed.
End Link.
