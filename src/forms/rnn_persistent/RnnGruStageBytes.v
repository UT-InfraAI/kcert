From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence AddressBinding FiniteMemory NormalizedInvocation.
From Kcert.Spec.target Require Import GridBarrier.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses.base Require Import ExactFloatingSlots.
From Kcert.Analyses.phases Require Import WordMemory PhaseRun.
From Kcert.Analyses.grid Require Import RnnStep RnnSerialCell RnnSerialMain.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnFootPairs RnnFinalLaunch RnnFinalKernel RnnCallerBytes.
From Kcert.Analyses.grid Require Import RnnGruSerialMain.
From Kcert.Forms.rnn_persistent Require Import RnnStageBytes RnnGruFinalKernel.
Import ListNotations.
Open Scope Z_scope.

Theorem gru_stage_caller_bytes : forall (sd:RnnStep.rnn_dims) kd dirs vd view_out view_hn
  input m0 init serial canonical final,
 let H:=rn_hidden sd in let B:=rn_batch sd in let D:=rn_dirs sd in let T:=rn_steps sd in
 let aout:=view_allocation view_out in let ahn:=view_allocation view_hn in
 let listed:=fun id=>existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input) in
 aout=ga vd id_out -> ahn=ga vd id_hn ->
 (forall id,listed id=true -> m0 id=init id /\ exists allocation,init id=Some allocation /\ allocation_domain allocation=GlobalDomain) ->
 (forall id,listed id=true -> forall block k, 0<=block<z dirs*z (rd_hidden kd / rd_units kd) ->
   In k shared_ids -> view_allocation (vd block k)<>id) ->
 memory_headers_equal m0 serial -> sm_frame sd view_out view_hn m0 serial ->
 memory_headers_equal init canonical -> rnn_caller_frame kd dirs init vd sd canonical ->
 global_memory_equiv canonical final ->
 (forall t d b j,(t<T)%nat -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat -> exists bytes,
   word_at serial aout (Z.of_nat (rn_out_index sd t b d j)) bytes /\ word_at canonical aout (Z.of_nat (rn_out_index sd t b d j)) bytes) ->
 (forall d b j,(d<D)%nat -> (b<B)%nat -> (j<H)%nat -> exists bytes,
   word_at serial ahn (Z.of_nat (rn_state_index sd d b j)) bytes /\ word_at canonical ahn (Z.of_nat (rn_state_index sd d b j)) bytes) ->
 byte_memory_equiv (caller_result input serial) (caller_result input final).
Proof.
 intros sd kd dirs vd view_out view_hn input m0 init serial canonical final H B D T
   aout ahn listed Ao Ah Initial Scratch Hs Fs Hc Fc Eq Out States id.
 unfold caller_result;fold (listed id). destruct (listed id) eqn:Listed;[|exact I].
 destruct (Initial id Listed) as [Same[a[Init Domain]]].
 specialize (Hs id);specialize (Hc id);rewrite Same,Init in Hs;rewrite Init in Hc.
 destruct (serial id) as [s|] eqn:S;[|discriminate]. destruct (canonical id) as [c|] eqn:C;[|discriminate].
 cbn[option_map] in Hs,Hc.
 assert (HeaderS:allocation_header a=allocation_header s) by congruence.
 assert (HeaderC:allocation_header a=allocation_header c) by congruence.
 assert (Global:allocation_domain c=GlobalDomain).
 { rewrite <-(proj1 (header_fields _ _ HeaderC));exact Domain. }
 specialize (Eq id);rewrite C in Eq;destruct (final id) as [f|] eqn:F;[|contradiction].
 destruct (Eq (or_introl Global)) as [HeaderF Cells].
 split;[congruence|]. intros off.
 assert (WordsOut:forall i,(i<T*B*D*H)%nat -> exists bytes,word_at serial aout (Z.of_nat i) bytes /\ word_at canonical aout (Z.of_nat i) bytes).
 { intros i Li;destruct (rnn_out_index_covers sd i Li) as [t[b[d[j[Lt[Lb[Ld[Lj <-]]]]]]]];apply Out;assumption. }
 assert (WordsState:forall i,(i<D*B*H)%nat -> exists bytes,word_at serial ahn (Z.of_nat i) bytes /\ word_at canonical ahn (Z.of_nat i) bytes).
 { intros i Li;destruct (rnn_state_index_covers sd i Li) as [d[b[j[Ld[Lb[Lj <-]]]]]];apply States;assumption. }
 assert (AtCell:phase_cell serial id off=phase_cell canonical id off).
 { destruct (rnn_word_cell_or_outside _ _ _ _ id off WordsOut) as [At|O];[exact At|].
   destruct (rnn_word_cell_or_outside _ _ _ _ id off WordsState) as [At|Hn];[exact At|].
   rewrite (Fs id off (conj O Hn)).
   assert (Save:phase_cell canonical id off=phase_cell init id off).
   { apply Fc;[exact (Scratch id Listed)| |].
     - intros Is t d b j Lt Ld Lb Lj;specialize (O (rn_out_index sd t b d j)
         ltac:(unfold rn_out_index;eapply rnn_flat_bounds;[eapply rnn_flat_bounds;[eapply rnn_flat_bounds|]|];eassumption)).
       unfold sc_outside_word in O;rewrite Is,Ao in O;destruct O as [Different|Bounds];[exfalso;apply Different;reflexivity|exact Bounds].
     - intros Is d b j Ld Lb Lj;assert (Li:(rn_state_index sd d b j<D*B*H)%nat)
         by (unfold rn_state_index;eapply rnn_flat_bounds;[eapply rnn_flat_bounds|];eassumption).
       specialize (Hn _ Li);unfold sc_outside_word in Hn;rewrite Is,Ah in Hn;
       destruct Hn as [Different|Bounds];[exfalso;apply Different;reflexivity|exact Bounds]. }
   unfold phase_cell in Save|-*;rewrite C in Save|-*;rewrite Same;exact (eq_sym Save). }
 unfold phase_cell in AtCell;rewrite S,C in AtCell;etransitivity;[exact AtCell|apply Cells].
Qed.
