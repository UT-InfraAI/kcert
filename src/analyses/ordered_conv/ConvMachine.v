(** The ordered GEMM machine over the implicit im2col operand computes the
    declared convolution chain (#434). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
Import ListNotations.
Open Scope nat_scope.

(** The implicit operand decodes the GEMM B index of row [r], term [k] and column [p]. *)
Lemma oc_im2col_index : forall s X r k p,0<oc_out_channels s -> k<oc_terms s -> p<oc_out_plane s ->
  oc_im2col s X (gt_b_index (oc_gemm_shape s 0) r k p)=X (oc_input_index s (r/oc_out_channels s) p k).
Proof.
  intros s X r k p Oc K P.
  unfold gt_b_index;cbn [oc_gemm_shape gt_operands oc_layout gt_batch_rows gt_batch_stride].
  destruct (oc_out_channels s) as [|oc'] eqn:OcEq;[lia|].
  rewrite <-OcEq.
  unfold gt_b_inner;cbn [oc_gemm_shape gt_operands oc_layout gt_b_transposed gt_columns].
  unfold oc_im2col,oc_span.
  set (N:=oc_out_plane s) in *;set (T:=oc_terms s) in *;set (q:=r/oc_out_channels s).
  assert (Inner:k*N+p<T*N) by (assert ((k+1)*N<=T*N) by (apply Nat.mul_le_mono_r;lia);nia).
  assert (Span:0<T*N) by lia.
  assert (Div:(q*(T*N)+(k*N+p))/(T*N)=q) by (symmetry;apply Nat.div_unique with (r:=k*N+p);lia).
  assert (Mod:(q*(T*N)+(k*N+p)) mod (T*N)=k*N+p) by (symmetry;apply Nat.mod_unique with (q:=q);lia).
  assert (Col:(q*(T*N)+(k*N+p)) mod N=p) by (symmetry;apply Nat.mod_unique with (q:=q*T+k);nia).
  assert (Kq:(k*N+p)/N=k) by (symmetry;apply Nat.div_unique with (r:=p);lia).
  rewrite Div,Mod,Col,Kq.
  reflexivity.
Qed.

(** The B index does not depend on the row capacity. *)
Lemma oc_gemm_shape_b_index : forall s cap r k p,
  gt_b_index (oc_gemm_shape s cap) r k p=gt_b_index (oc_gemm_shape s 0) r k p.
Proof. reflexivity. Qed.

(** The machine's declared word is the convolution chain at every output. *)
Theorem oc_gemm_chain : forall s cap W X r p,0<oc_out_channels s -> p<oc_out_plane s ->
  gt_chain (oc_gemm_shape s cap) W (oc_im2col s X) (oc_terms s) r p=oc_chain s W X r p.
Proof.
  intros s cap W X r p Oc P.
  unfold gt_chain,oc_chain.
  assert (Ext:forall l acc,(forall k,In k l -> k<oc_terms s) ->
    fold_left (fun acc k=>gt_step (oc_gemm_shape s cap) (W (gt_a_index (oc_gemm_shape s cap) r k))
      (oc_im2col s X (gt_b_index (oc_gemm_shape s cap) r k p)) acc) l acc=
    fold_left (fun acc k=>gt_fma_word (W (oc_weight_index s (r mod oc_out_channels s) k))
      (X (oc_input_index s (r/oc_out_channels s) p k)) acc) l acc).
  { induction l as [|k rest IH];intros acc Bound;cbn [fold_left];[reflexivity|].
    rewrite IH by (intros;apply Bound;right;assumption).
    f_equal.
    assert (K:k<oc_terms s) by (apply Bound;left;reflexivity).
    rewrite oc_gemm_shape_b_index,oc_im2col_index by assumption.
    unfold gt_step,gt_a_index,oc_weight_index;cbn [oc_gemm_shape gt_arith gt_operands oc_layout gt_a_transposed gt_a_batched
      gt_a_batch_stride gt_batch_rows gt_pitch].
    f_equal;f_equal;lia. }
  apply Ext;intros k Member;apply in_seq in Member;lia.
Qed.

(** The machine's declared output word is the chain (the source has no mask). *)
Theorem oc_gemm_output : forall s cap W X r p,0<oc_out_channels s -> p<oc_out_plane s ->
  gt_output (oc_gemm_shape s cap) W (oc_im2col s X) (oc_terms s) r p=oc_chain s W X r p.
Proof. intros;unfold gt_output;cbn [oc_gemm_shape gt_mask gt_keepb];apply oc_gemm_chain;assumption. Qed.
