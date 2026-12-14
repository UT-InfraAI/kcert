(** Reconstruct the persistent launch's global views from the serial input contract. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeTypes RuntimeBinding ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext Interleaving KernelArguments FiniteMemory NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract GridSourceRefinement.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.grid Require Import RnnSourceRun.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Forms.rnn_persistent Require Import RnnCallerBytes RnnScratchRebase RnnRebasedLaunch.
Import ListNotations.
Open Scope Z_scope.

Theorem rnn_actual_caller_view : forall target source selector input kernel ps init aligned cfg sig schema,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) -> rnn_rebased_memory init aligned ->
 input_contract_valid Index64 cfg sig schema (input_values input) (input_caller input) ->
 forall k ext req context owner mode block,
 (k<8)%nat -> nth_error sig k=Some (FloatingMemrefType Binary32 (rank_one_constraints Store32 (ext k))) ->
 In req (contract_buffers schema) -> buffer_argument req=k -> (4 | buffer_alignment req) ->
 (match mode with ReadAccess=>buffer_readable req | WriteAccess=>buffer_writable req end)=true ->
 config_alignment cfg Store32=4 -> 4*ext k<scalar_half Index64 Index ->
 let v:=rnn_prepared_view (input_values input) (input_instances input) ext block k in
 nth_error (input_values input) k=Some (FloatingMemrefBinding Binary32 v) /\
 rnn_prepared_domain aligned v=GlobalDomain /\
 view_at Index64 cfg owner mode aligned v (ext k) GlobalDomain (rnn_prepared_base aligned v) /\
 rs_view cfg context mode (listed_memory (input_caller input)) v (ext k) /\
 exists a,listed_memory (input_caller input) (view_allocation v)=Some a /\ aligned (view_allocation v)=Some a /\
 Forall (initialized_region_valid Index64 (input_values input) a) (buffer_initialized req).
Proof.
 intros target source selector input kernel ps init aligned cfg sig schema Prep Rel Contract
  k ext req context owner mode block K Sig Req Position Align Can Cfg Half v.
 assert (Present: nth_error (input_values input) k<>None).
 { apply nth_error_Some. destruct Contract as [Types _].
   rewrite <- (Forall2_length Types);apply nth_error_Some;rewrite Sig;discriminate. }
 destruct (nth_error (input_values input) k) as [value|] eqn:Val;[|contradiction].
 destruct (rnn_checked_caller_view _ _ _ _ _ _ _ _ _ context mode Contract Sig Val Req Position Align Can Cfg Half)
 as [view[a[Value[Found[Serial Regions]]]]]. subst value.
 assert (V:v=view) by (unfold v,rnn_prepared_view;rewrite (proj2 (Nat.ltb_lt _ _) K),Val;reflexivity).
 subst v;rewrite V. split;[reflexivity|].
 destruct (rnn_rebased_caller_lookup _ _ _ _ _ _ _ _ _ _ Prep Rel Found) as [At Dom].
 unfold rnn_prepared_domain,rnn_prepared_base;rewrite At,Dom.
 split;[reflexivity|split;[|split;[exact Serial|exists a;auto]]].
 destruct Serial as [d[b[a'[Ready _]]]].
 pose proof (ready_found _ _ _ _ _ _ _ _ Ready) as F';rewrite Found in F';injection F' as <-.
 eapply rnn_prepared_global_view;eassumption.
Qed.

From Kcert.Analyses.grid Require Import RnnSourcePhases.
From Kcert.Forms.rnn_persistent Require Import RnnValue RnnRun2.

Theorem rnn_shared_caller_words : forall cfg values req a region serial aligned view extent,
 Forall (initialized_region_valid Index64 values a) (buffer_initialized req) -> In region (buffer_initialized req) ->
 contract_expression_value Index64 values (initialized_start region)=Some 0 ->
 contract_expression_value Index64 values (initialized_length region)=Some (4*Z.of_nat extent) ->
 serial (view_allocation view)=Some a -> aligned (view_allocation view)=Some a ->
 let word:=rnn_caller_word cfg a in
 (forall i,word_valid (word i)) /\ rk_words cfg serial view extent word /\
 words_at cfg aligned (view_allocation view) extent word.
Proof.
 intros cfg values req a region serial aligned view extent Regions Member Start Count S A word.
 rewrite Forall_forall in Regions;destruct (Regions region Member) as [start[count[At[Len[_[_[_ Init]]]]]]].
 rewrite Start in At;injection At as <-. rewrite Count in Len;injection Len as <-.
 split;[apply rnn_caller_word_valid|split;[eapply rnn_initialized_caller_words;eassumption|]].
 intros i Inside;exact (proj1 (rnn_initialized_caller_words _ _ _ _ _ A Init i Inside)).
Qed.

Theorem rnn_actual_global_separation : forall iw cfg sig schema values entries instances ext,
 input_contract_valid iw cfg sig schema values entries ->
 forall k h b d view other,(k<8)%nat -> (h<8)%nat ->
 nth_error values k=Some (FloatingMemrefBinding Binary32 view) ->
 nth_error values h=Some (FloatingMemrefBinding Binary32 other) ->
 In (k,h) (contract_separations schema) \/ In (h,k) (contract_separations schema) ->
 view_allocation (rnn_prepared_view values instances ext b k)<>
 view_allocation (rnn_prepared_view values instances ext d h).
Proof.
 intros iw cfg sig schema values entries instances ext [_[_[_[_[_[_ Sep]]]]]] k h b d view other K H Vk Vh Pairs.
 unfold rnn_prepared_view;rewrite (proj2 (Nat.ltb_lt _ _) K),(proj2 (Nat.ltb_lt _ _) H),Vk,Vh.
 rewrite Forall_forall in Sep. destruct Pairs as [Pair|Pair];specialize (Sep _ Pair);
 destruct Sep as [lhs[rhs[L[R Different]]]];unfold argument_view in L,R;cbn[fst snd] in L,R.
 - rewrite Vk in L;rewrite Vh in R;injection L as <-;injection R as <-;exact Different.
 - rewrite Vh in L;rewrite Vk in R;injection L as <-;injection R as <-;congruence.
Qed.
