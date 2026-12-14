(** Allocation identities in the actual global and block-local view table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext KernelArguments FiniteMemory StaticScratch StaticAttributions NormalizedInvocation.
From Kcert.Spec.problem Require Import GridSourceRefinement.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnPhaseThread RnnFootPairs RnnRebasedLaunch.
Import ListNotations.
Open Scope Z_scope.

Lemma rnn_global_small : forall k, In k global_ids <-> (k<8)%nat.
Proof. intros k;change (In k (seq 0 8) <-> (k<8)%nat);rewrite in_seq;lia. Qed.
Lemma rnn_shared_large : forall k, In k shared_ids -> (8<=k)%nat.
Proof. intros k;change (In k (seq 120 3) -> (8<=k)%nat);rewrite in_seq;lia. Qed.
Lemma rnn_views_decompose : forall k,In k view_ids <-> In k global_ids \/ In k shared_ids.
Proof. intros k;exact (in_app_iff global_ids shared_ids k). Qed.
Lemma rnn_global_view_constant : forall values instances ext b1 b2 k,
 In k global_ids -> rnn_prepared_view values instances ext b1 k=rnn_prepared_view values instances ext b2 k.
Proof. intros;unfold rnn_prepared_view;rewrite (proj2 (Nat.ltb_lt _ _) (proj1 (rnn_global_small _) H));reflexivity. Qed.

Theorem rnn_actual_views_distinct : forall target source selector input kernel ps init ext bound,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 let vd:=rnn_prepared_view (input_values input) (input_instances input) ext in
 (forall k,In k global_ids -> exists a,listed_memory (input_caller input) (view_allocation (vd 0 k))=Some a) ->
 (forall k h,In k global_ids -> In h global_ids -> k<>h -> view_allocation (vd 0 k)<>view_allocation (vd 0 h)) ->
 (forall b k,0<=b<bound -> In k shared_ids -> exists ins,
   lookup_instance (input_instances input) (k,WorkgroupDomain (Z.to_N b))=Some ins /\
   view_allocation (vd b k)=scratch_identity (instance_reservation ins)) ->
 forall b d k h,0<=b<bound -> 0<=d<bound -> In k view_ids -> In h view_ids ->
 (k<>h \/ (In k shared_ids /\ b<>d)) -> view_allocation (vd b k)<>view_allocation (vd d h).
Proof.
 intros target source selector input kernel ps init ext bound Prep vd Globals Distinct Shared b d k h B D K H Diff.
 destruct (proj1 (rnn_views_decompose _) K) as [Gk|Sk];destruct (proj1 (rnn_views_decompose _) H) as [Gh|Sh].
 - unfold vd.
   rewrite (rnn_global_view_constant _ _ _ b 0 k Gk),(rnn_global_view_constant _ _ _ d 0 h Gh).
   apply Distinct;try assumption;destruct Diff as [Ne|[SharedK _]];[exact Ne|].
   pose proof (rnn_shared_large _ SharedK);apply rnn_global_small in Gk;lia.
 - pose proof (rnn_global_view_constant (input_values input) (input_instances input) ext b 0 k Gk) as Const;fold vd in Const;rewrite Const.
   destruct (Globals _ Gk) as [a Found];destruct (Shared d h D Sh) as [ins[L ->]].
   intros Eq;eapply rnn_prepared_scratch_not_caller;[exact Prep|exact L|exact Found|symmetry;exact Eq].
 - pose proof (rnn_global_view_constant (input_values input) (input_instances input) ext d 0 h Gh) as Const;fold vd in Const;rewrite Const.
   destruct (Globals _ Gh) as [a Found];destruct (Shared b k B Sk) as [ins[L ->]].
   eapply rnn_prepared_scratch_not_caller;eassumption.
 - destruct (Shared b k B Sk) as [ins[L ->]];destruct (Shared d h D Sh) as [other[R ->]].
   eapply rnn_prepared_distinct_scratch;[exact Prep|exact L|exact R|].
   intros Eq;injection Eq as Keys Blocks;destruct Diff as [Different|[_ BlocksDifferent]];[congruence|].
   apply BlocksDifferent;lia.
Qed.
