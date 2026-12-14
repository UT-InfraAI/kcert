(** * Term count of the observed fold under constant loop bounds.
    With fold bounds [0..B) and sub-block bounds [0..S), both of step [1],
    the observer records [B*S] terms: each sub-block contributes one. The
    sub-block bounds are existing bindings, which the block binding and
    prefix keep. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer LaneRun BindingBudget.
Import ListNotations.
Open Scope Z_scope.

Lemma signed_index_small : forall iw z,0<=z<scalar_half iw Index -> signed_bits iw Index z=z.
Proof.
  intros iw z Range;unfold signed_bits,normalize_bits.
  assert (Half:scalar_half iw Index<=scalar_modulus iw Index)
    by (unfold scalar_half,scalar_modulus;apply Z.pow_le_mono_r;lia).
  rewrite Z.mod_small by lia;destruct (z>=?scalar_half iw Index) eqn:E;[apply Z.geb_le in E;lia|reflexivity].
Qed.
Lemma index_half_one : forall iw,1<scalar_half iw Index.
Proof. intros [|];cbn;lia. Qed.
Lemma constant_loop_bounds : forall iw env (header:fma_loop_header) upper,
  0<=upper<scalar_half iw Index ->
  env (loop_lower header)=Some (ScalarBinding (Bits Index 0)) ->
  env (loop_upper header)=Some (ScalarBinding (Bits Index upper)) ->
  env (loop_step header)=Some (ScalarBinding (Bits Index 1)) ->
  fma_loop_bounds iw env header=Returned (0,upper,1).
Proof.
  intros iw env header upper Range Lower Upper Step;unfold fma_loop_bounds,lookup_scalar.
  rewrite Lower,Upper,Step;cbn [bind_execution].
  pose proof (index_half_one iw).
  rewrite (signed_index_small iw 1),(signed_index_small iw 0),(signed_index_small iw upper) by lia;reflexivity.
Qed.
Lemma concat_uniform_length : forall {A B} (f:A->list B) n l,(forall x,In x l -> length (f x)=n) ->
  length (concat (map f l))=(length l*n)%nat.
Proof.
  intros A B f n;induction l as [|x l IH];intros Each;[reflexivity|];cbn [map concat length].
  rewrite length_app,Each by (left;reflexivity);rewrite IH by (intros;apply Each;right;assumption);reflexivity.
Qed.
Lemma tile_indices_length : forall n,length (tile_indices n)=Z.to_nat n.
Proof. intros n;unfold tile_indices;rewrite length_map,length_seq;reflexivity. Qed.
(** [S] sub-blocks of one term each. *)
Lemma collected_length : forall {A} fuel (body:Z->execution_outcome (list A)) upper n terms,
  (forall i l,0<=i<upper -> body i=Returned l -> length l=n) ->
  fma_collect fuel body 0 upper 1=Returned terms -> length terms=(Z.to_nat upper*n)%nat.
Proof.
  intros A fuel body upper n terms Each Run;destruct (fma_collect_concat fuel body upper terms Run) as [-> Returns].
  rewrite (concat_uniform_length _ n),tile_indices_length;[reflexivity|].
  intros i I;apply tile_indices_in in I;destruct (Returns i I) as [l L];rewrite L;exact (Each i l I L).
Qed.

Lemma fma_chain_bindings_length : forall env fmas terms,
  fma_chain_bindings env fmas=Returned terms -> length terms=length fmas.
Proof.
  induction fmas as [|[[next left] right] rest IH];intros terms Run;cbn [fma_chain_bindings] in Run.
  - inversion Run;reflexivity.
  - destruct (fma_term_bindings env left right) as [term| | | |];cbn [bind_execution] in Run;try discriminate.
    destruct (fma_chain_bindings env rest) as [more| | | |] eqn:More;cbn [bind_execution] in Run;try discriminate.
    inversion Run;subst;cbn [length];f_equal;exact (IH _ eq_refl).
Qed.

Theorem observe_sub_length : forall iw cfg context fuel shape env memory sub terms,
  fma_observe_sub iw cfg context fuel shape env memory sub=Returned terms -> length terms=length (shape_term_fmas shape).
Proof.
  intros iw cfg context fuel shape env memory sub terms Run;unfold fma_observe_sub in Run.
  destruct (bind_runtime_values _ _ _) as [local| | | |];cbn [bind_execution] in Run;try discriminate.
  destruct (eval_instruction_prefix _ _ _ _ _ _ _) as [[rest [after state]]| | | |];cbn [bind_execution] in Run;try discriminate.
  exact (fma_chain_bindings_length _ _ _ Run).
Qed.

Theorem observe_fold_length : forall iw cfg context fuel shape env memory terms (B S:Z),
  env (loop_lower (shape_fold shape))=Some (ScalarBinding (Bits Index 0)) ->
  env (loop_upper (shape_fold shape))=Some (ScalarBinding (Bits Index B)) ->
  env (loop_step (shape_fold shape))=Some (ScalarBinding (Bits Index 1)) ->
  env (loop_lower (shape_sub shape))=Some (ScalarBinding (Bits Index 0)) ->
  env (loop_upper (shape_sub shape))=Some (ScalarBinding (Bits Index S)) ->
  env (loop_step (shape_sub shape))=Some (ScalarBinding (Bits Index 1)) ->
  0<=B<scalar_half iw Index -> 0<=S<scalar_half iw Index ->
  fma_observe_fold iw cfg context fuel shape env memory=Returned terms ->
  length terms=(Z.to_nat B*(Z.to_nat S*length (shape_term_fmas shape)))%nat.
Proof.
  intros iw cfg context fuel shape env memory terms B S FL FU FS SL SU SS BR SR Run.
  unfold fma_observe_fold in Run;rewrite (constant_loop_bounds iw env (shape_fold shape) B) in Run by assumption;cbn [bind_execution] in Run.
  eapply collected_length;[|exact Run];intros i l _ Block.
  unfold fma_observe_block in Block.
  destruct (bind_runtime_values _ _ _) as [local| | | |] eqn:Bind;cbn [bind_execution] in Block;try discriminate.
  destruct (eval_instruction_prefix _ _ _ _ _ _ _) as [[rest [after state]]| | | |] eqn:Prefix;
    cbn [bind_execution] in Block;try discriminate.
  pose proof (bind_runtime_values_preserves_existing _ _ _ _ Bind) as Kept.
  pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix) as Kept'.
  rewrite (constant_loop_bounds iw after (shape_sub shape) S) in Block by (try assumption;apply Kept',Kept;assumption);cbn [bind_execution] in Block.
  exact (collected_length fuel _ S (length (shape_term_fmas shape)) _ (fun i l _ Sub=>observe_sub_length _ _ _ _ _ _ _ _ _ Sub) Block).
Qed.
