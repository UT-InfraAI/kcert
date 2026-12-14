(** The symbolic index evaluation of BmmSourceTemplate.v is sound: along a successful run every SSA name it follows
    holds its integer combination modulo [2^64]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourcePrefix.
From Kcert.Analyses.tf32bmm Require Import BmmSourceTemplate.
Import ListNotations.
Open Scope Z_scope.

Definition bm_bits z := ScalarBinding (make_bits Index64 Index z).
Lemma bm_make : forall z,make_bits Index64 Index z=Bits Index (z mod 18446744073709551616).
Proof. reflexivity. Qed.
Lemma bm_bits_small : forall z,0<=z<bd_limit -> bm_bits z=ScalarBinding (Bits Index z).
Proof. intros z Range;unfold bm_bits,bd_limit in *;rewrite bm_make,Z.mod_small by lia;reflexivity. Qed.

(** The atoms of one output: batch [b], row [m], column [n]; [k] is free. *)
Record bm_atoms_ok (cols g b m n:Z) : Prop := {
  bao_g:1<=g<bd_limit;bao_cols:0<cols<bd_limit;bao_b:0<=b<bd_limit;bao_m:0<=m;bao_n:0<=n<cols;bao_flat:m*cols+n<bd_limit}.
Definition bs_ok g (syms:bs_env) b m n k (env:runtime_environment) :=
  forall id form,In (id,form) syms -> env id=Some (bm_bits (bl_value g form b m n k)).

Lemma bl_eqb_spec : forall x y,bl_eqb x y=true -> x=y.
Proof.
  intros [] [];unfold bl_eqb;cbn;rewrite !Bool.andb_true_iff,!Z.eqb_eq;intros [[[[[-> ->] ->] ->] ->] ->];reflexivity.
Qed.
Lemma bs_find_in : forall syms id form,bs_find syms id=Some form -> In (id,form) syms.
Proof.
  induction syms as [|[name value] rest IH];intros id form Found;[discriminate|].
  cbn in Found;destruct (Nat.eqb_spec name id) as [->|_];[injection Found as ->;left;reflexivity|right;apply IH;exact Found].
Qed.
Lemma bs_is_in : forall syms id form,bs_is syms id form=true -> In (id,form) syms.
Proof.
  intros syms id form Is;unfold bs_is in Is;destruct (bs_find syms id) as [found|] eqn:Found;[|discriminate].
  apply bl_eqb_spec in Is;subst;apply bs_find_in;exact Found.
Qed.
Lemma bl_constant_spec : forall x c,bl_constant x=Some c -> x=bl_const c.
Proof.
  intros x c H;unfold bl_constant in H;destruct (bl_eqb x (bl_const (bl_c x))) eqn:E;[|discriminate].
  injection H as <-;apply bl_eqb_spec;exact E.
Qed.
Lemma bs_ok_keeps : forall g syms b m n k first second,bs_ok g syms b m n k first -> tc_keeps first second -> bs_ok g syms b m n k second.
Proof. intros g syms b m n k first second Ok Keep id form Member;apply Keep,Ok,Member. Qed.
Lemma bs_ok_cons : forall g syms b m n k env id form,bs_ok g syms b m n k env ->
  env id=Some (bm_bits (bl_value g form b m n k)) -> bs_ok g ((id,form)::syms) b m n k env.
Proof. intros g syms b m n k env id form Ok Here id' form' [E|Member];[injection E as <- <-;exact Here|apply Ok,Member]. Qed.

Lemma bs_step_ok : forall cols g syms b m n k context instruction env local,
  check_execution_context Index64 context=Returned tt -> bm_atoms_ok cols g b m n ->
  bs_ok g syms b m n k env -> eval_pure_instruction Index64 context instruction env=Returned local ->
  bs_ok g (bs_step cols g syms instruction) b m n k local.
Proof.
  intros cols g syms b m n k context instruction env local Context Atoms Ok Run.
  assert (Keep:tc_keeps env local).
  { apply (tc_pure_keeps [instruction] context);cbn [eval_pure_prefix];rewrite Run;reflexivity. }
  pose proof (bs_ok_keeps _ _ _ _ _ _ _ _ Ok Keep) as Same.
  destruct instruction as [result operation operands| | | | | | | | | | |];cbn [bs_step];try exact Same.
  destruct (scalar_result operation) eqn:Result;try exact Same.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context Run) as [vs [v [L [V B]]]].
  pose proof (tc_fresh _ _ _ _ B) as Here.
  destruct (scalar_instruction operation) as [value|opcode| | | |] eqn:Opcode;try exact Same.
  - (* a constant *)
    destruct operands as [|];[|exact Same].
    cbn [lookup_scalars] in L;injection L as <-.
    destruct (tc_eval_scalar_payload _ _ _ _ V) as [payload [Payload ->]].
    unfold eval_scalar_payload in Payload;rewrite Opcode in Payload;injection Payload as <-.
    apply bs_ok_cons;[exact Same|].
    rewrite Here,Result;unfold bl_value,bl_const;cbn [bl_b bl_q bl_m bl_n bl_k bl_c].
    replace (0*b+0*(b/g)+0*m+0*n+0*k+value) with value by ring;reflexivity.
  - destruct operands as [|x [|y [|]]];try exact Same.
    destruct (bs_find syms x) as [fx|] eqn:Fx;[|exact Same].
    destruct (bs_find syms y) as [fy|] eqn:Fy;[|exact Same].
    pose proof (Ok _ _ (bs_find_in _ _ _ Fx)) as Vx;pose proof (Ok _ _ (bs_find_in _ _ _ Fy)) as Vy.
    cbn [lookup_scalars] in L;rewrite Vx,Vy in L;unfold bm_bits in L;cbn [bind_execution] in L;injection L as <-.
    rewrite !bm_make in V.
    assert (Value:In opcode [Add;Mul;DivU;RemU;And] -> local result=Some (bm_bits (tc_binary_value opcode
      (bl_value g fx b m n k mod 18446744073709551616) (bl_value g fy b m n k mod 18446744073709551616)))).
    { intros Allowed;apply (tc_eval_binary _ _ opcode) in V;[|exact Opcode|exact Allowed].
      rewrite Here,V,Result;reflexivity. }
    destruct Atoms as [G Cols Batch M N Flat];unfold bd_limit in *.
    destruct opcode;try exact Same.
    + (* add *)
      apply bs_ok_cons;[exact Same|].
      rewrite Value by (cbn;tauto);cbn [tc_binary_value];unfold bm_bits;rewrite !bm_make,<-Z.add_mod by lia.
      do 4 f_equal;unfold bl_value,bl_add;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];ring.
    + (* multiply by a constant *)
      destruct (bl_constant fy) as [c|] eqn:Cy;[|destruct (bl_constant fx) as [c|] eqn:Cx;[|exact Same]].
      * apply bl_constant_spec in Cy;subst fy;apply bs_ok_cons;[exact Same|].
        rewrite Value by (cbn;tauto);cbn [tc_binary_value];unfold bm_bits;rewrite !bm_make,<-Z.mul_mod by lia.
        do 4 f_equal;unfold bl_value,bl_scale,bl_const;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];ring.
      * apply bl_constant_spec in Cx;subst fx;apply bs_ok_cons;[exact Same|].
        rewrite Value by (cbn;tauto);cbn [tc_binary_value];unfold bm_bits;rewrite !bm_make,<-Z.mul_mod by lia.
        do 4 f_equal;unfold bl_value,bl_scale,bl_const;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];ring.
    + (* the quotients *)
      specialize (Value ltac:(cbn;tauto));cbn [tc_binary_value] in Value.
      destruct (bl_eqb fx bl_batch && bl_eqb fy (bl_const g)) eqn:Group.
      * apply Bool.andb_true_iff in Group as [X Y];apply bl_eqb_spec in X,Y;subst fx fy.
        apply bs_ok_cons;[exact Same|rewrite Value].
        unfold bl_value at 1 2;cbn [bl_b bl_q bl_m bl_n bl_k bl_c bl_batch bl_const].
        replace (1*b+0*(b/g)+0*m+0*n+0*k+0) with b by ring;replace (0*b+0*(b/g)+0*m+0*n+0*k+g) with g by ring.
        rewrite (Z.mod_small b),(Z.mod_small g) by lia;do 2 f_equal.
        destruct (Z.eqb_spec g 1) as [->|_];unfold bl_value;cbn [bl_b bl_q bl_m bl_n bl_k bl_c bl_batch bl_group];
          [rewrite Z.div_1_r|];ring.
      * destruct (bl_eqb fx (bl_flat cols) && bl_eqb fy (bl_const cols)) eqn:Row;[|exact Same].
        apply Bool.andb_true_iff in Row as [X Y];apply bl_eqb_spec in X,Y;subst fx fy.
        apply bs_ok_cons;[exact Same|rewrite Value].
        unfold bl_value;cbn [bl_b bl_q bl_m bl_n bl_k bl_c bl_flat bl_const bl_row].
        replace (0*b+0*(b/g)+cols*m+1*n+0*k+0) with (m*cols+n) by ring.
        replace (0*b+0*(b/g)+0*m+0*n+0*k+cols) with cols by ring.
        assert (0<=m*cols) by nia.
        rewrite (Z.mod_small (m*cols+n)),(Z.mod_small cols) by lia;do 2 f_equal.
        rewrite Z.div_add_l,Z.div_small by lia;ring.
    + (* the remainder *)
      specialize (Value ltac:(cbn;tauto));cbn [tc_binary_value] in Value.
      destruct (bl_eqb fx (bl_flat cols) && bl_eqb fy (bl_const cols)) eqn:Row;[|exact Same].
      apply Bool.andb_true_iff in Row as [X Y];apply bl_eqb_spec in X,Y;subst fx fy.
      apply bs_ok_cons;[exact Same|rewrite Value].
      unfold bl_value;cbn [bl_b bl_q bl_m bl_n bl_k bl_c bl_flat bl_const bl_col].
      replace (0*b+0*(b/g)+cols*m+1*n+0*k+0) with (m*cols+n) by ring.
      replace (0*b+0*(b/g)+0*m+0*n+0*k+cols) with cols by ring.
      assert (0<=m*cols) by nia.
      rewrite (Z.mod_small (m*cols+n)),(Z.mod_small cols) by lia;do 2 f_equal.
      rewrite Z.add_comm,Z.mod_add,Z.mod_small by lia;ring.
Qed.
Theorem bs_run_ok : forall cols g b m n k context prefix syms env local,
  check_execution_context Index64 context=Returned tt -> bm_atoms_ok cols g b m n ->
  bs_ok g syms b m n k env -> eval_pure_prefix Index64 context prefix env=Returned local ->
  bs_ok g (bs_run cols g syms prefix) b m n k local.
Proof.
  intros cols g b m n k context prefix;induction prefix as [|head rest IH];intros syms env local Context Atoms Ok Run.
  - injection Run as <-;exact Ok.
  - cbn [eval_pure_prefix] in Run.
    destruct (eval_pure_instruction Index64 context head env) as [middle|x| |x|x] eqn:Head;cbn [bind_execution] in Run;try discriminate.
    unfold bs_run;cbn [fold_left];exact (IH _ _ _ Context Atoms (bs_step_ok _ _ _ _ _ _ _ _ _ _ _ Context Atoms Ok Head) Run).
Qed.

(** Entries that do not mention an index stay valid when it changes. *)
Lemma bs_frozen_ok : forall (keep:bl->bool) g syms b m n k b' m' n' k' env,
  bs_frozenb keep syms=true -> (forall x,keep x=true -> bl_value g x b m n k=bl_value g x b' m' n' k') ->
  bs_ok g syms b m n k env -> bs_ok g syms b' m' n' k' env.
Proof.
  intros keep g syms b m n k b' m' n' k' env Frozen Keep Ok id form Member.
  rewrite (Ok _ _ Member),(Keep form);[reflexivity|].
  unfold bs_frozenb in Frozen;rewrite forallb_forall in Frozen;exact (Frozen _ Member).
Qed.
Lemma bl_rootb_value : forall g x b m n k b' m' n' k',bl_rootb x=true -> bl_value g x b m n k=bl_value g x b' m' n' k'.
Proof.
  intros g x b m n k b' m' n' k' Root;apply bl_eqb_spec in Root;rewrite Root;unfold bl_value,bl_const;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];ring.
Qed.
Lemma bl_batchb_value : forall g x b m n k m' n' k',bl_batchb x=true -> bl_value g x b m n k=bl_value g x b m' n' k'.
Proof.
  intros g x b m n k m' n' k' H;unfold bl_batchb in H;rewrite !Bool.andb_true_iff,!Z.eqb_eq in H;destruct H as [[M N] K].
  unfold bl_value;rewrite M,N,K;ring.
Qed.
Lemma bl_rowb_value : forall g x b m n k n' k',bl_rowb x=true -> bl_value g x b m n k=bl_value g x b m n' k'.
Proof.
  intros g x b m n k n' k' H;unfold bl_rowb in H;rewrite Bool.andb_true_iff,!Z.eqb_eq in H;destruct H as [N K].
  unfold bl_value;rewrite N,K;ring.
Qed.
Lemma bl_outputb_value : forall g x b m n k k',bl_outputb x=true -> bl_value g x b m n k=bl_value g x b m n k'.
Proof. intros g x b m n k k' H;unfold bl_outputb in H;apply Z.eqb_eq in H;unfold bl_value;rewrite H;ring. Qed.

(** The load and store indices. *)
Lemma bd_a_form_value : forall d b m n k,bl_value (bd_g d) (bd_a_form d) b m n k=bd_a_index d b m k.
Proof. intros d b m n k;unfold bl_value,bd_a_form,bd_a_index,bd_a_inner;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];destruct (bd_at d);ring. Qed.
Lemma bd_b_form_value : forall d b m n k,bl_value (bd_g d) (bd_b_form d) b m n k=bd_b_index d b n k.
Proof.
  intros d b m n k;unfold bl_value,bd_b_form,bd_b_index,bd_b_inner;cbn [bl_b bl_q bl_m bl_n bl_k bl_c].
  destruct (Z.eqb_spec (bd_g d) 1) as [->|_];[rewrite !Z.div_1_r|];destruct (bd_bt d);ring.
Qed.
Lemma bd_c_form_value : forall d b m n k,bl_value (bd_g d) (bd_c_form d) b m n k=bd_c_index d b m n.
Proof. intros d b m n k;unfold bl_value,bd_c_form,bd_c_index;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];ring. Qed.

(** The admitted sizes, and every index of an admitted batch inside its view. *)
Record bd_sizes d cap ea eb ec : Prop := {
  bds_m:0<bd_m d;bds_n:0<bd_n d;bds_k:0<bd_k d;bds_g:1<=bd_g d<bd_limit;bds_sa:0<=bd_sa d;bds_p:0<=bd_p d;bds_q:0<=bd_q d;
  bds_cap:1<=cap<bd_limit;bds_sb:bd_b_words d<=bd_sb d;bds_sc:bd_m d*bd_n d<=bd_sc d;
  bds_ea:(cap-1)*bd_sa d+bd_a_words d<=ea<bd_limit;bds_eb:(cap-1)/bd_g d*bd_sb d+bd_b_words d<=eb<bd_limit;
  bds_ec:(cap-1)*bd_sc d+bd_m d*bd_n d<=ec<bd_limit;bds_klimit:bd_k d<bd_limit;
  bds_strides:bd_sa d<bd_limit /\ bd_sb d<bd_limit /\ bd_sc d<bd_limit /\ bd_p d<bd_limit /\ bd_q d<bd_limit}.
Theorem bd_sizesb_sound : forall d cap ea eb ec,bd_sizesb d cap ea eb ec=true -> bd_sizes d cap ea eb ec.
Proof.
  intros d cap ea eb ec H;unfold bd_sizesb in H;rewrite !Bool.andb_true_iff,!Z.ltb_lt,!Z.leb_le in H.
  constructor;lia.
Qed.
Lemma bd_a_index_range : forall d cap ea eb ec b m k,bd_sizes d cap ea eb ec ->
  0<=b<cap -> 0<=m<bd_m d -> 0<=k<bd_k d -> 0<=bd_a_index d b m k<ea.
Proof.
  intros d cap ea eb ec b m k S B M K;destruct S;unfold bd_a_words,bd_a_index,bd_a_inner in *.
  assert (b*bd_sa d<=(cap-1)*bd_sa d) by (apply Z.mul_le_mono_nonneg_r;lia);assert (0<=b*bd_sa d) by nia.
  destruct (bd_at d).
  - assert (k*bd_p d<=(bd_k d-1)*bd_p d) by (apply Z.mul_le_mono_nonneg_r;lia);assert (0<=k*bd_p d) by nia;lia.
  - assert (m*bd_p d<=(bd_m d-1)*bd_p d) by (apply Z.mul_le_mono_nonneg_r;lia);assert (0<=m*bd_p d) by nia;lia.
Qed.
Lemma bd_b_inner_range : forall d cap ea eb ec n k,bd_sizes d cap ea eb ec ->
  0<=n<bd_n d -> 0<=k<bd_k d -> 0<=bd_b_inner d n k<bd_b_words d.
Proof.
  intros d cap ea eb ec n k S N K;destruct S;unfold bd_b_words,bd_b_inner in *;destruct (bd_bt d).
  - assert (n*bd_q d<=(bd_n d-1)*bd_q d) by (apply Z.mul_le_mono_nonneg_r;lia);assert (0<=n*bd_q d) by nia;lia.
  - assert (k*bd_n d<=(bd_k d-1)*bd_n d) by (apply Z.mul_le_mono_nonneg_r;lia);assert (0<=k*bd_n d) by nia;lia.
Qed.
Lemma bd_b_index_range : forall d cap ea eb ec b n k,bd_sizes d cap ea eb ec ->
  0<=b<cap -> 0<=n<bd_n d -> 0<=k<bd_k d -> 0<=bd_b_index d b n k<eb.
Proof.
  intros d cap ea eb ec b n k S B N K;pose proof (bd_b_inner_range _ _ _ _ _ n k S N K) as Inner;destruct S;unfold bd_b_index.
  assert (b/bd_g d<=(cap-1)/bd_g d) by (apply Z.div_le_mono;lia).
  assert (0<=b/bd_g d) by (apply Z.div_pos;lia).
  assert (b/bd_g d*bd_sb d<=(cap-1)/bd_g d*bd_sb d) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (0<=b/bd_g d*bd_sb d) by nia;lia.
Qed.
Lemma bd_flat_range : forall d m n,0<=m<bd_m d -> 0<=n<bd_n d -> 0<=m*bd_n d+n<bd_m d*bd_n d.
Proof.
  intros d m n M N;assert (m*bd_n d<=(bd_m d-1)*bd_n d) by (apply Z.mul_le_mono_nonneg_r;lia);assert (0<=m*bd_n d) by nia;lia.
Qed.
Lemma bd_c_index_range : forall d cap ea eb ec b m n,bd_sizes d cap ea eb ec ->
  0<=b<cap -> 0<=m<bd_m d -> 0<=n<bd_n d -> 0<=bd_c_index d b m n<ec.
Proof.
  intros d cap ea eb ec b m n S B M N;pose proof (bd_flat_range d m n M N);destruct S;unfold bd_c_index.
  assert (0<=bd_m d*bd_n d) by nia.
  assert (b*bd_sc d<=(cap-1)*bd_sc d) by (apply Z.mul_le_mono_nonneg_r;lia);assert (0<=b*bd_sc d) by nia;lia.
Qed.
Lemma bm_atoms_of : forall d cap ea eb ec b m n,bd_sizes d cap ea eb ec ->
  0<=b<cap -> 0<=m<bd_m d -> 0<=n<bd_n d -> bm_atoms_ok (bd_n d) (bd_g d) b m n.
Proof.
  intros d cap ea eb ec b m n S B M N;pose proof (bd_flat_range d m n M N);destruct S.
  assert (0<=(cap-1)*bd_sc d) by nia.
  assert (bd_n d<=bd_m d*bd_n d) by nia.
  constructor;lia.
Qed.
