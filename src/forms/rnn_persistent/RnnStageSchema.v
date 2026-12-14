(** Static checks on the serial caller schema needed by a persistent RNN.
    The byte extents and separation pairs are checked on the source schema. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding FloatingBits NormalizedTypes StaticTypes.
From Kcert.Spec.machine Require Import ByteEncoding Memref ByteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnFootPairs RnnLaunchApart RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

Definition rnn_region_fullb k extent region :=
 (match initialized_start region with ContractConstant z=>Z.eqb z 0
  | ContractViewOffset p=>Nat.eqb p k | _=>false end) &&
 (match initialized_length region with ContractConstant n=>Z.eqb n (4*extent) | _=>false end).

Definition rnn_requirementb lstm k extent req :=
 (Nat.eqb (buffer_argument req) k && (4 <=? buffer_alignment req) &&
  (buffer_alignment req mod 4 =? 0) &&
  (negb (rnn_read_slot lstm k) || buffer_readable req) &&
  (negb (rnn_write_slot lstm k) || buffer_writable req) &&
  (negb (rnn_initialized_slot lstm k) || existsb (rnn_region_fullb k extent) (buffer_initialized req)))%bool.
Definition rnn_pairb k h pair :=
 ((Nat.eqb (fst pair) k && Nat.eqb (snd pair) h) || (Nat.eqb (fst pair) h && Nat.eqb (snd pair) k))%bool.

Definition rnn_stage_schema_check lstm (signature:list runtime_type) schema ext :=
 forallb (fun k=>
  (match nth_error signature k with
   | Some ty=>runtime_type_eqb ty (FloatingMemrefType Binary32 (rank_one_constraints Store32 (ext k))) | None=>false end) &&
  (4*ext k <? scalar_half Index64 Index)%Z &&
  existsb (rnn_requirementb lstm k (ext k)) (contract_buffers schema) &&
  forallb (fun h=>Nat.eqb k h || existsb (rnn_pairb k h) (contract_separations schema)) global_ids)%bool global_ids.

Theorem rnn_schema_slot : forall lstm sig schema ext,rnn_stage_schema_check lstm sig schema ext=true ->
 forall k,In k global_ids ->
 nth_error sig k=Some (FloatingMemrefType Binary32 (rank_one_constraints Store32 (ext k))) /\
 4*ext k<scalar_half Index64 Index /\
 (exists req,In req (contract_buffers schema) /\ buffer_argument req=k /\ (4 | buffer_alignment req) /\
 (rnn_read_slot lstm k=true -> buffer_readable req=true) /\ (rnn_write_slot lstm k=true -> buffer_writable req=true) /\
 (rnn_initialized_slot lstm k=true -> exists region,In region (buffer_initialized req) /\ rnn_region_fullb k (ext k) region=true)) /\
 forall h,In h global_ids -> k<>h -> In (k,h) (contract_separations schema) \/ In (h,k) (contract_separations schema).
Proof.
 intros lstm sig schema ext Check k Member. unfold rnn_stage_schema_check in Check;rewrite forallb_forall in Check.
 specialize (Check k Member). repeat rewrite andb_true_iff in Check.
 destruct Check as [[[Sig Half] Req] Pairs]. destruct (nth_error sig k) as [ty|] eqn:T;[|discriminate].
 apply runtime_type_eqb_spec in Sig;subst ty;split;[reflexivity|]. split;[apply Z.ltb_lt;exact Half|].
 split.
 - apply existsb_exists in Req as [req[InReq Check]]. exists req;split;[exact InReq|].
   unfold rnn_requirementb in Check;repeat rewrite andb_true_iff in Check.
   destruct Check as [[[[[K _] Align] Read] Write] Init].
   apply Nat.eqb_eq in K;apply Z.eqb_eq,Z.mod_divide in Align;[|lia].
   split;[exact K|split;[exact Align|split;[|split]]].
   + intros R;rewrite R in Read;exact Read.
   + intros W;rewrite W in Write;exact Write.
   + intros R;rewrite R in Init;apply existsb_exists;exact Init.
 - intros h H Ne;rewrite forallb_forall in Pairs;specialize (Pairs h H).
   rewrite (proj2 (Nat.eqb_neq _ _) Ne) in Pairs;apply existsb_exists in Pairs as [[a b][P Pair]].
   unfold rnn_pairb in Pair;apply orb_true_iff in Pair as [Pair|Pair];apply andb_true_iff in Pair as [A B];
   apply Nat.eqb_eq in A;apply Nat.eqb_eq in B;cbn in A,B;subst a;subst b;auto.
Qed.

Lemma rnn_region_full : forall k extent region values view,
 rnn_region_fullb k extent region=true ->
 nth_error values k=Some (FloatingMemrefBinding Binary32 view) ->
 view_element view=Store32 -> view_offset view=0 ->
 contract_expression_value Index64 values (initialized_start region)=Some 0 /\
 contract_expression_value Index64 values (initialized_length region)=Some (4*extent).
Proof.
 intros k extent region values view H Val El Off;unfold rnn_region_fullb in H;apply andb_true_iff in H as [Start Length].
 destruct (initialized_length region);try discriminate;apply Z.eqb_eq in Length;subst.
 split;[|reflexivity];destruct (initialized_start region);try discriminate.
 - apply Z.eqb_eq in Start;subst;reflexivity.
 - apply Nat.eqb_eq in Start;subst;cbn [contract_expression_value];unfold argument_view;rewrite Val;cbn;rewrite Off;f_equal;ring.
Qed.
