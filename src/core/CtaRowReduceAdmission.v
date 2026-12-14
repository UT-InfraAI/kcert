(** What an accepted block-cooperative row reduction establishes (#1687). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import PipelineProgram.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Core Require Import CtaRowReduceSyntax CtaRowReducePlan CtaRowReduceIndex CtaRowReduceValues SubgraphRegistry.
Import ListNotations.
Local Open Scope nat_scope.

Lemma rr_pairwiseb_forall : forall related values,rr_pairwiseb related values=true->ForallOrdPairs (fun a b=>related a b=true) values.
Proof.
  intros related values;induction values as [|head rest IH];intros Checked;[constructor|cbn in Checked].
  apply andb_true_iff in Checked as [Head Rest];constructor;[rewrite forallb_forall in Head;apply Forall_forall;exact Head|apply IH;exact Rest].
Qed.
Lemma rr_capacity_le : forall columns phases phase,In phase phases->(rr_capacity columns phases<=rr_phase_rows columns phase)%Z.
Proof.
  intros columns phases phase Member;unfold rr_capacity.
  assert (Inside:In (rr_phase_rows columns phase) (map (rr_phase_rows columns) phases)) by (apply in_map;exact Member).
  destruct (map (rr_phase_rows columns) phases) as [|first rest];[contradiction|].
  assert (Fold:forall values start,(fold_left Z.min values start<=start)%Z /\ forall v,In v values->(fold_left Z.min values start<=v)%Z).
  { intros values;induction values as [|v values IH];intros start;cbn;[split;[lia|contradiction]|].
    destruct (IH (Z.min start v)) as [Low Each];split;[lia|intros w [<-|More];[lia|exact (Each w More)]]. }
  destruct (Fold rest first) as [Low Each];destruct Inside as [<-|More];[exact Low|exact (Each _ More)].
Qed.

(** The facts behind a plan. *)
Record rr_plan_facts target prog dead scaled (slice:list (source_pipeline_component target)) plan stages := {
  rrf_decoded:Forall2 (fun stage decoded=>rr_decode_stage target (Z.of_nat (rrl_columns plan)) stage=Some decoded) slice stages;
  rrf_rows:Forall (fun stage=>rr_stage_rows scaled (Z.of_nat (rrl_columns plan)) stage=Some (rrl_rows plan)) stages;
  rrf_linked:rr_link (Z.of_nat (rrl_columns plan)) [] (map rrg_phase stages)=Some (map fst (rrl_phases plan));
  rrf_stored:forall phase stored,In (phase,stored) (rrl_phases plan)->stored=negb (dead (rrp_output phase));
  rrf_some:rr_written plan<>[];
  rrf_outputs:ForallOrdPairs (fun a b=>buffers_disjointb prog a b=true) (rr_outputs (map fst (rrl_phases plan)));
  rrf_reads:forall output phase load,In output (rr_outputs (map fst (rrl_phases plan)))->In phase (map fst (rrl_phases plan))->
    In load (rr_phase_loads phase)->buffers_disjointb prog output (fst (fst load))=true;
  rrf_capacity:forall phase,In phase (map fst (rrl_phases plan))->(Z.of_nat (rrl_capacity plan)<=rr_phase_rows (Z.of_nat (rrl_columns plan)) phase)%Z;
  rrf_inbounds:forall phase buffer words index row column,In phase (map fst (rrl_phases plan))->In (buffer,words,index) (rr_phase_loads phase)->
    (0<=row<Z.of_nat (rrl_capacity plan))%Z->(0<=column<Z.of_nat (rrl_columns plan))%Z->(0<=rr_index_eval index row 0 column<words)%Z;
  rrf_schedule:rr_scheduleb (rrl_columns plan) (rr_fused plan) (rrl_request plan)=true
}.

Theorem rr_bind_sound : forall target prog dead scaled slice request plan,
  rr_bind target prog dead scaled slice request=Some plan->rrl_request plan=request /\
  exists stages,rr_plan_facts target prog dead scaled slice plan stages.
Proof.
  intros target prog dead scaled slice request plan Bound;unfold rr_bind in Bound.
  destruct (flat_map _ slice) as [|columns more];[discriminate|].
  destruct (rr_all (rr_decode_stage target columns) slice) as [stages|] eqn:Decoded;[|discriminate].
  destruct (rr_all (rr_stage_rows scaled columns) stages) as [[|rows others]|] eqn:Rows;try discriminate.
  destruct (rr_link columns [] (map rrg_phase stages)) as [phases|] eqn:Linked;[|discriminate].
  match type of Bound with (if ?c then _ else _)=_=>destruct c eqn:Checked;[|discriminate] end.
  repeat rewrite andb_true_iff in Checked;destruct Checked as [[[[[Same Separate] Stored] Schedule] Capacity] Inbounds].
  injection Bound as <-;split;[reflexivity|exists stages].
  set (marked:=map (fun phase=>(phase,negb (dead (rrp_output phase)))) phases) in *.
  assert (First:map fst marked=phases) by (unfold marked;rewrite map_map;apply map_id).
  assert (Width:(0<Z.to_nat columns)%nat).
  { unfold rr_scheduleb in Schedule;repeat rewrite andb_true_iff in Schedule;destruct Schedule as [[_ One] _];apply Nat.leb_le in One;lia. }
  assert (Columns:Z.of_nat (Z.to_nat columns)=columns) by lia.
  apply Z.ltb_lt in Capacity;unfold rr_separateb in Separate;apply andb_true_iff in Separate as [Outputs Reads].
  assert (Cap:Z.of_nat (Z.to_nat (rr_capacity columns phases))=rr_capacity columns phases) by lia.
  constructor;cbn [rrl_columns rrl_capacity rrl_rows rrl_phases rrl_request];rewrite ?Columns,?First,?Cap.
  - apply rr_all_forall2;exact Decoded.
  - apply rr_all_forall2 in Rows;rewrite forallb_forall in Same;apply Forall_forall;intros stage Member.
    assert (Each:forall xs ys,Forall2 (fun x y=>rr_stage_rows scaled columns x=Some y) xs ys->In stage xs->
      exists y,In y ys /\ rr_stage_rows scaled columns stage=Some y).
    { intros xs ys All;induction All as [|x y xs ys Head Tail IH];intros Inside;[contradiction|destruct Inside as [->|Inside]].
      - exists y;split;[left;reflexivity|exact Head].
      - destruct (IH Inside) as [z [In_ Value]];exists z;split;[right;exact In_|exact Value]. }
    destruct (Each _ _ Rows Member) as [y [[<-|Inside] Value]];[exact Value|].
    rewrite (rr_symbol_eqb_spec _ _ (Same y Inside));exact Value.
  - exact Linked.
  - intros phase stored Member;unfold marked in Member;apply in_map_iff in Member as [p [Pair _]];injection Pair as <- <-;reflexivity.
  - apply existsb_exists in Stored as [entry [Member Flag]];unfold rr_written;cbn [rrl_phases];intros Empty.
    assert (Inside:In (rrp_output (fst entry)) (map (fun entry=>rrp_output (fst entry)) (filter snd marked)))
      by (apply (in_map (fun entry:rr_phase*bool=>rrp_output (fst entry)));apply filter_In;split;assumption).
    rewrite Empty in Inside;contradiction.
  - apply rr_pairwiseb_forall;exact Outputs.
  - intros output phase load Output Phase Load;rewrite forallb_forall in Reads;pose proof (Reads output Output) as Each.
    rewrite forallb_forall in Each;apply Each;unfold rr_reads;apply nodup_In,(in_map (fun load=>fst (fst load))),in_flat_map.
    exists phase;split;assumption.
  - intros phase Member;apply rr_capacity_le;exact Member.
  - intros phase buffer words index row column Phase Load Row Column;rewrite forallb_forall in Inbounds.
    apply (rr_load_inbounds columns (rr_capacity columns phases) buffer);[|exact Row|exact Column].
    apply (Inbounds (buffer,words,index)),in_flat_map;exists phase;split;assumption.
  - unfold rr_fused;cbn [rrl_phases];unfold marked;rewrite length_map;exact Schedule.
Qed.

(** A dropped output passed the registered liveness check and no retained native
    launch reads it. Every other output of the slice is written. *)
Theorem sg_bind_row_reduce_sound : forall target prog scaled slice retained native request plan,
  sg_bind_row_reduce target prog scaled slice retained native request=Some plan->
  (forall buffer,In buffer (rr_discarded plan)->program_subgraph_liveness_check target prog [buffer] retained=true /\
    forall call read,In call native->In read (sg_call_reads call)->buffers_disjointb prog buffer read=true) /\
  (forall buffer,In buffer (rr_outputs (map fst (rrl_phases plan)))->
    program_subgraph_liveness_check target prog [buffer] retained=false->In buffer (rr_written plan)) /\
  (forall buffer,In buffer (rr_written plan)->~In buffer (rr_discarded plan)).
Proof.
  intros target prog scaled slice retained native request plan Bound.
  destruct (rr_bind_sound _ _ _ _ _ _ _ Bound) as [_ [stages Facts]];pose proof (rrf_stored _ _ _ _ _ _ _ Facts) as Stored.
  unfold rr_discarded,rr_written,rr_outputs.
  assert (Dropped:forall buffer,In buffer (map (fun entry=>rrp_output (fst entry)) (filter (fun entry=>negb (snd entry)) (rrl_phases plan)))->
    sg_row_reduce_dead target prog retained native buffer=true).
  { intros buffer Member;apply in_map_iff in Member as [[phase flag] [<- Member]];apply filter_In in Member as [Member Flag].
    rewrite (Stored _ _ Member) in Flag;cbn in Flag|-*;rewrite negb_involutive in Flag;exact Flag. }
  assert (Kept:forall buffer,In buffer (map (fun entry=>rrp_output (fst entry)) (filter snd (rrl_phases plan)))->
    sg_row_reduce_dead target prog retained native buffer=false).
  { intros buffer Member;apply in_map_iff in Member as [[phase flag] [<- Member]];apply filter_In in Member as [Member Flag].
    rewrite (Stored _ _ Member) in Flag;cbn in Flag|-*;apply negb_true_iff;exact Flag. }
  split;[|split].
  - intros buffer Member;apply Dropped in Member;unfold sg_row_reduce_dead in Member;apply andb_true_iff in Member as [Live Reads].
    split;[exact Live|intros call read Call Read;rewrite forallb_forall in Reads;pose proof (Reads call Call) as Each].
    rewrite forallb_forall in Each;exact (Each read Read).
  - intros buffer Member Live;rewrite map_map in Member;apply in_map_iff in Member as [[phase flag] [<- Member]].
    apply (in_map (fun entry=>rrp_output (fst entry)) _ (phase,flag)),filter_In;split;[exact Member|].
    rewrite (Stored _ _ Member);unfold sg_row_reduce_dead;cbn [fst snd] in *;rewrite Live;reflexivity.
  - intros buffer Written Discarded;specialize (Kept buffer Written);rewrite (Dropped _ Discarded) in Kept;discriminate.
Qed.

Lemma rr_schedule_facts : forall columns fused request,rr_scheduleb columns fused request=true->
  0<rrq_warps request /\ 0<rrq_vector request /\ columns mod rrq_vector request=0.
Proof.
  intros columns fused request Schedule;unfold rr_scheduleb in Schedule;repeat rewrite andb_true_iff in Schedule.
  destruct Schedule as [[[[[[W _] _] _] V] _] _];apply Nat.leb_le in W;split;[lia|].
  apply orb_true_iff in V as [V|V];[apply Nat.eqb_eq in V;rewrite V;split;[lia|apply Nat.mod_1_r]|].
  apply andb_true_iff in V as [V M];apply Nat.eqb_eq in V,M;rewrite V;split;[lia|exact M].
Qed.

(** The kernel and the staged source agree on every buffer that is not dropped,
    with the emitted fold order in both. The fold order is the only difference
    from the source; [rr_reassociation_error] and [rr_pick_order_free] bound it. *)
Theorem rr_bound_kernel_memory : forall target prog dead scaled slice request plan stages rows memory buffer index,
  rr_bind target prog dead scaled slice request=Some plan->rr_plan_facts target prog dead scaled slice plan stages->
  ~In buffer (rr_discarded plan)->
  let columns:=Z.of_nat (rrl_columns plan) in
  let tree:=rr_tree_fold (rrl_columns plan) (rrq_warps request) (rrq_vector request) in
  rr_kernel columns rows tree (rrl_phases plan) memory buffer index=rr_staged columns rows tree (map rrg_phase stages) memory buffer index.
Proof.
  intros target prog dead scaled slice request plan stages rows memory buffer index Bound Facts Kept columns tree.
  destruct (rr_bind_sound _ _ _ _ _ _ _ Bound) as [Request _];pose proof (rrf_schedule _ _ _ _ _ _ _ Facts) as Schedule.
  rewrite Request in Schedule;destruct (rr_schedule_facts _ _ _ Schedule) as [W [V Whole]].
  assert (Columns:0<rrl_columns plan).
  { unfold rr_scheduleb in Schedule;repeat rewrite andb_true_iff in Schedule;destruct Schedule as [[_ C] _];apply Nat.leb_le in C;lia. }
  apply rr_fused_memory;[unfold columns;lia| |exact (rrf_linked _ _ _ _ _ _ _ Facts)|exact Kept].
  apply rr_tree_extensional;assumption.
Qed.

(** The deployment check fixes the active rows. *)
Theorem rr_caller_check_rows : forall plan values entries,rr_caller_check plan values entries=true->
  exists rows,rr_symbol_value values (rrl_rows plan)=Some rows /\ (0<=rows<=Z.of_nat (rrl_capacity plan))%Z.
Proof.
  intros plan values entries Checked;unfold rr_caller_check in Checked.
  destruct (rr_symbol_value values (rrl_rows plan)) as [rows|];[|discriminate];exists rows;split;[reflexivity|].
  destruct (rr_view_ranges entries values (rr_write_layout plan));[|discriminate].
  destruct (rr_view_ranges entries values (rr_read_layout plan));[|discriminate].
  repeat rewrite andb_true_iff in Checked;destruct Checked as [[[Low High] _] _].
  apply Z.leb_le in Low,High;rewrite normalized_natural_integer_correct in High;lia.
Qed.
