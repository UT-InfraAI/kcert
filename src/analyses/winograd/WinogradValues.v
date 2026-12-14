(** * Values of the Winograd source blocks (#466).

    The total evaluation of each block on in-range index inputs, with every
    index value exact (below [2^63]) and every floating value the strict
    operation of spec/numerics/PolicyWinograd.v. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref WinogradConv.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains PolicyWinograd.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
From Kcert.Analyses.winograd Require Import WinogradBlock WinogradPrograms WinogradTemplate.
Import ListNotations.
Open Scope Z_scope.

Definition wg_index (z:Z) := ScalarBinding (Bits Index z).
Definition wg_flag (b:bool) := ScalarBinding (Bits (Integer W1) (if b then 1 else 0)).
Definition wg_word (raw:Z) := FloatingBinding (FloatBits Binary32 raw).
Definition wg_bound := 4611686018427387904.

Lemma wg_modulus : scalar_modulus Index64 Index=18446744073709551616.
Proof. reflexivity. Qed.
Lemma wg_modulus_flag : scalar_modulus Index64 (Integer W1)=2.
Proof. reflexivity. Qed.

(** Rewrites the innermost index normalization whose argument is in range. *)
Ltac wg_small :=
  match goal with
  | |- context [normalize_bits Index64 Index ?z]=>
      lazymatch z with context [normalize_bits _ _ _]=>fail | _=>
        rewrite (normalize_bits_small Index64 Index z) by (rewrite wg_modulus;unfold wg_bound in *;nia) end
  | |- context [normalize_bits Index64 (Integer W1) ?z]=>
      lazymatch z with context [normalize_bits _ _ _]=>fail | _=>
        rewrite (normalize_bits_small Index64 (Integer W1) z) by
          (rewrite wg_modulus_flag;repeat match goal with |- context [if ?c then _ else _]=>destruct c end;
           try lia;match goal with |- context [Z.land ?a ?b]=>
             assert (0<=Z.land a b<=1) by (destruct a,b;cbn;lia);lia end) end
  end.

(** ** The row block *)
Definition wg_row_values r oc bs op : list runtime_binding :=
  [wg_index (r/oc);wg_index (r mod oc);wg_index (r/oc*bs);wg_index (r mod oc*9);wg_index (r*op)].

Lemma wg_row_eval : forall cfg context memory r oc bs op,
  0<=r<wg_bound -> 0<oc -> 0<=bs -> 0<=op -> r*bs<wg_bound -> r*op<wg_bound -> oc*9<wg_bound ->
  wb_eval cfg context memory [wg_index r;wg_index oc;wg_index bs;wg_index 9;wg_index op] wg_row_program=
  wg_row_values r oc bs op.
Proof.
  intros cfg context memory r oc bs op R O B P RB RP O9.
  assert (Q:0<=r/oc<=r) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (M:0<=r mod oc<oc) by (apply Z.mod_pos_bound;lia).
  assert (QB:r/oc*bs<=r*bs) by (apply Z.mul_le_mono_nonneg_r;lia).
  unfold wb_eval,wg_row_program;cbn;unfold wg_row_values,wg_index,make_bits.
  repeat wg_small;reflexivity.
Qed.


(** ** The column prefix block *)
Definition wg_ge a b := if (b<=?a)%Z then 1 else 0.
Definition wg_le a b := if (a<=?b)%Z then 1 else 0.
Definition wg_inside pad lim (p:Z) := Z.land (wg_ge p pad) (wg_le p lim).
Definition wg_flagz (z:Z) := ScalarBinding (Bits (Integer W1) z).
(** Padded row [h0 + n]: [p; lo; hi; in; s; c] and, on the row axis, [c*W]. *)
Definition wg_axis_values (start:Z) n pad lim sh ext (scale:option Z) : list runtime_binding :=
  let p:=start+Z.of_nat n in
  [wg_index p;wg_flagz (wg_ge p pad);wg_flagz (wg_le p lim);wg_flagz (wg_inside pad lim p);
   wg_index (p+sh);wg_index ((p+sh) mod ext)]++
  match scale with Some w=>[wg_index ((p+sh) mod ext*w)] | None=>[] end.
Definition wg_prefix_values j ow ph limh shh h w pw limw shw : list runtime_binding :=
  let oc:=j mod ow in let orow:=j/ow in let h0:=orow/2*2 in let w0:=oc/2*2 in
  [wg_index oc;wg_index orow;wg_index (orow/2);wg_index h0;wg_index (oc/2);wg_index w0]++
  flat_map (fun n=>wg_axis_values h0 n ph limh shh h (Some w)) (seq 0 4)++
  flat_map (fun n=>wg_axis_values w0 n pw limw shw w None) (seq 0 4)++
  flat_map (fun m=>flat_map (fun n=>
    [wg_flagz (Z.land (wg_inside ph limh (h0+Z.of_nat m)) (wg_inside pw limw (w0+Z.of_nat n)));
     wg_index ((h0+Z.of_nat m+shh) mod h*w+(w0+Z.of_nat n+shw) mod w)]) (seq 0 4)) (seq 0 4).

Lemma wg_flag_land : forall a b c d:bool,0<=Z.land (if a then 1 else 0) (if b then 1 else 0)<=1 /\
  0<=Z.land (Z.land (if a then 1 else 0) (if b then 1 else 0)) (Z.land (if c then 1 else 0) (if d then 1 else 0))<=1.
Proof. intros [] [] [] [];cbn;lia. Qed.

Ltac wg_step :=
  cbn;unfold wg_index,wg_flagz,make_bits,wg_inside;unfold wg_ge,wg_le;
  match goal with
  | |- ScalarBinding (Bits ?t ?a)=ScalarBinding (Bits ?t ?b)=>cut (a=b);[intros ->;reflexivity|]
  end;
  apply normalize_bits_small;
  first [rewrite wg_modulus;unfold wg_bound in *;
         repeat match goal with |- context [?z mod ?m]=>
           lazymatch goal with _:0<=z mod m<m |- _=>fail | _=>pose proof (Z.mod_pos_bound z m ltac:(lia)) end end;
         first [lia|nia]
        |rewrite wg_modulus_flag;repeat match goal with |- context [if ?c then _ else _]=>destruct c end;cbn;lia].

Lemma wg_prefix_eval : forall cfg context memory j ow ph limh shh h w pw limw shw,
  0<=j<wg_bound -> 0<ow<wg_bound -> 0<h<wg_bound -> 0<w<wg_bound -> 0<=ph<=2 -> 0<=pw<=2 -> 0<=shh<h -> 0<=shw<w ->
  0<=limh<wg_bound -> 0<=limw<wg_bound -> j+3+shh<wg_bound -> j+3+shw<wg_bound -> h*w<wg_bound ->
  wb_eval cfg context memory
    [wg_index j;wg_index ow;wg_index 0;wg_index 1;wg_index 2;wg_index 3;wg_index ph;wg_index limh;wg_index shh;
     wg_index h;wg_index w;wg_index pw;wg_index limw;wg_index shw;wg_index w] wg_prefix_program=
  wg_prefix_values j ow ph limh shh h w pw limw shw.
Proof.
  intros cfg context memory j ow ph limh shh h w pw limw shw J Ow H W Ph Pw Sh Sw Lh Lw Jh Jw HW.
  assert (A1:0<=j mod ow<ow) by (apply Z.mod_pos_bound;lia).
  assert (A2:0<=j/ow<=j) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (A3:0<=j/ow/2<=j/ow) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;lia]).
  assert (A4:0<=j mod ow/2<=j mod ow) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;lia]).
  assert (A5:0<=j/ow/2*2<=j/ow) by (pose proof (Z.mul_div_le (j/ow) 2 ltac:(lia));lia).
  assert (A6:0<=j mod ow/2*2<=j mod ow) by (pose proof (Z.mul_div_le (j mod ow) 2 ltac:(lia));lia).
  assert (Mh:forall z,0<=z mod h<h) by (intros;apply Z.mod_pos_bound;lia).
  assert (Mw:forall z,0<=z mod w<w) by (intros;apply Z.mod_pos_bound;lia).
  assert (MhW:forall z,0<=z mod h*w<h*w) by (intros z;pose proof (Mh z);nia).
  apply wb_eval_spec;[reflexivity|].
  intros k K;cbn in K.
  do 90 (destruct k as [|k];[first [wg_step|cbn;unfold wg_index,wg_flagz,make_bits,wg_inside;unfold wg_ge,wg_le;match goal with |- ?g=>idtac "FAILSTEP" g end;fail 1]|]).
  lia.
Qed.

(** ** The fold body block *)
Definition wg_pairs4 := flat_map (fun m=>map (fun n=>(m,n)) (seq 0 4)) (seq 0 4).
Definition wg_pairs3 := flat_map (fun m=>map (fun n=>(m,n)) (seq 0 3)) (seq 0 3).
Section Body.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable memory:byte_memory.
Variables (xview wview:memref_descriptor).
Variables (ic plane base ws wbase:Z).
Variable acc:nat->nat->Z.
Variable flag:nat->nat->Z.
Variable off:nat->nat->Z.
Definition wg_body_d m n : Z := if (flag m n=?0)%Z then 0%Z else tc_load_word cfg context memory xview ((base+ic*plane)+off m n).
Definition wg_body_g k l : Z := tc_load_word cfg context memory wview ((wbase+ic*ws)+(8-(3*Z.of_nat k+Z.of_nat l))).
Definition wg_body_s a n : Z := let '(i1,i2,sa):=wg_bt a in wg_op sa (wg_body_d i1 n) (wg_body_d i2 n).
Definition wg_body_inputs : list runtime_binding :=
  [wg_index ic;wg_index plane;wg_index base;wg_index ws;wg_index wbase;wg_word 0;wg_word policy_half;
   FloatingMemrefBinding Binary32 xview;FloatingMemrefBinding Binary32 wview;
   wg_index 0;wg_index 1;wg_index 2;wg_index 3;wg_index 4;wg_index 5;wg_index 6;wg_index 7;wg_index 8]++
  map (fun '(a,b)=>wg_word (acc a b)) wg_pairs4++map (fun '(m,n)=>wg_flagz (flag m n)) wg_pairs4++
  map (fun '(m,n)=>wg_index (off m n)) wg_pairs4.
Definition wg_body_values : list runtime_binding :=
  [wg_index (ic*plane);wg_index (base+ic*plane);wg_index (ic*ws);wg_index (wbase+ic*ws)]++
  flat_map (fun '(m,n)=>[wg_index ((base+ic*plane)+off m n);wg_word (tc_load_word cfg context memory xview ((base+ic*plane)+off m n));
    wg_word (wg_body_d m n)]) wg_pairs4++
  map (fun '(a,n)=>wg_word (wg_body_s a n)) wg_pairs4++
  map (fun '(a,b)=>wg_word (wg_V wg_body_d a b)) wg_pairs4++
  flat_map (fun '(k,l)=>[wg_index ((wbase+ic*ws)+(8-(3*Z.of_nat k+Z.of_nat l)));wg_word (wg_body_g k l)]) wg_pairs3++
  flat_map (fun l=>[wg_word (policy_add (wg_body_g 0 l) (wg_body_g 2 l));
    wg_word (policy_add (policy_add (wg_body_g 0 l) (wg_body_g 2 l)) (wg_body_g 1 l));wg_word (wg_T wg_body_g 1 l);
    wg_word (policy_subtract (policy_add (wg_body_g 0 l) (wg_body_g 2 l)) (wg_body_g 1 l));wg_word (wg_T wg_body_g 2 l)])
    (seq 0 3)++
  flat_map (fun a=>[wg_word (policy_add (wg_T wg_body_g a 0) (wg_T wg_body_g a 2));
    wg_word (policy_add (policy_add (wg_T wg_body_g a 0) (wg_T wg_body_g a 2)) (wg_T wg_body_g a 1));wg_word (wg_U wg_body_g a 1);
    wg_word (policy_subtract (policy_add (wg_T wg_body_g a 0) (wg_T wg_body_g a 2)) (wg_T wg_body_g a 1));wg_word (wg_U wg_body_g a 2)])
    (seq 0 4)++
  map (fun '(a,b)=>wg_word (policy_fma (wg_V wg_body_d a b) (wg_U wg_body_g a b) (acc a b))) wg_pairs4.

Hypothesis Flags:forall m n,(m<4)%nat -> (n<4)%nat -> (flag m n=0 \/ flag m n=1)%Z.
Hypothesis Ranges:0<=base /\ 0<=wbase /\ 0<=ic*plane /\ 0<=(base+ic*plane) /\ 0<=ic*ws /\ 0<=(wbase+ic*ws) /\ (base+ic*plane)+8<wg_bound /\ (wbase+ic*ws)+8<wg_bound /\
  forall m n,(m<4)%nat -> (n<4)%nat -> 0<=off m n /\ (base+ic*plane)+off m n<wg_bound.
Ltac wg_body_step :=
  cbn -[wb_load_total tc_load_word policy_add policy_subtract policy_multiply policy_fma];
  unfold wg_index,wg_flagz,wg_word,make_bits;
  first
  [ match goal with |- ScalarBinding (Bits ?t ?a)=ScalarBinding (Bits ?t ?b)=>cut (a=b);[intros ->;reflexivity|] end;
    apply normalize_bits_small;rewrite wg_modulus;unfold wg_bound in *;lia
  | reflexivity
  | unfold wg_body_d;match goal with |- (if (?f=?0)%Z then _ else _)=_=>destruct (f=?0)%Z;reflexivity end ].

Lemma wg_body_eval : wb_eval cfg context memory wg_body_inputs wg_body_program=wg_body_values.
Proof.
  destruct Ranges as [R0 [R0w [R1 [R2 [R3 [R4 [R5 [R6 R7]]]]]]]].
  pose proof (R7 0%nat 0%nat ltac:(lia) ltac:(lia)) as O00.
  pose proof (R7 0%nat 1%nat ltac:(lia) ltac:(lia)) as O01.
  pose proof (R7 0%nat 2%nat ltac:(lia) ltac:(lia)) as O02.
  pose proof (R7 0%nat 3%nat ltac:(lia) ltac:(lia)) as O03.
  pose proof (R7 1%nat 0%nat ltac:(lia) ltac:(lia)) as O10.
  pose proof (R7 1%nat 1%nat ltac:(lia) ltac:(lia)) as O11.
  pose proof (R7 1%nat 2%nat ltac:(lia) ltac:(lia)) as O12.
  pose proof (R7 1%nat 3%nat ltac:(lia) ltac:(lia)) as O13.
  pose proof (R7 2%nat 0%nat ltac:(lia) ltac:(lia)) as O20.
  pose proof (R7 2%nat 1%nat ltac:(lia) ltac:(lia)) as O21.
  pose proof (R7 2%nat 2%nat ltac:(lia) ltac:(lia)) as O22.
  pose proof (R7 2%nat 3%nat ltac:(lia) ltac:(lia)) as O23.
  pose proof (R7 3%nat 0%nat ltac:(lia) ltac:(lia)) as O30.
  pose proof (R7 3%nat 1%nat ltac:(lia) ltac:(lia)) as O31.
  pose proof (R7 3%nat 2%nat ltac:(lia) ltac:(lia)) as O32.
  pose proof (R7 3%nat 3%nat ltac:(lia) ltac:(lia)) as O33.
  apply wb_eval_spec;[reflexivity|].
  intros k K;cbn in K.
  do 153 (destruct k as [|k];[first [wg_body_step|cbn -[wb_load_total tc_load_word policy_add policy_subtract policy_multiply policy_fma];
    unfold wg_index,wg_flagz,wg_word,make_bits;match goal with |- ?g=>idtac "FAILSTEP" g end;fail 1]|]).
  lia.
Qed.
End Body.

(** ** The tail block *)
Definition wg_eqz (z:Z) := if (z=?0)%Z then 1 else 0.
Definition wg_tail_inputs (M:nat->nat->Z) oh ow obase pos : list runtime_binding :=
  map (fun '(a,b)=>wg_word (M a b)) wg_pairs4++[wg_index oh;wg_index ow;wg_index 2;wg_index 0;wg_index obase;wg_index pos].
Definition wg_tail_pick (c:Z) (yes no:Z) := if (c=?0)%Z then no else yes.
Definition wg_tail_values (M:nat->nat->Z) oh ow obase pos : list runtime_binding :=
  flat_map (fun j=>[wg_word (policy_add (M 0%nat j) (M 1%nat j));wg_word (wg_R M 0 j);
    wg_word (policy_subtract (M 1%nat j) (M 2%nat j));wg_word (wg_R M 1 j)]) (seq 0 4)++
  flat_map (fun p=>[wg_word (policy_add (wg_R M p 0) (wg_R M p 1));wg_word (wg_Y M p 0);
    wg_word (policy_subtract (wg_R M p 1) (wg_R M p 2));wg_word (wg_Y M p 1)]) (seq 0 2)++
  [wg_index (oh mod 2);wg_index (ow mod 2);wg_flagz (wg_eqz (oh mod 2));wg_flagz (wg_eqz (ow mod 2));
   wg_word (wg_tail_pick (wg_eqz (ow mod 2)) (wg_Y M 0 0) (wg_Y M 0 1));
   wg_word (wg_tail_pick (wg_eqz (ow mod 2)) (wg_Y M 1 0) (wg_Y M 1 1));
   wg_word (wg_tail_pick (wg_eqz (oh mod 2)) (wg_tail_pick (wg_eqz (ow mod 2)) (wg_Y M 0 0) (wg_Y M 0 1))
     (wg_tail_pick (wg_eqz (ow mod 2)) (wg_Y M 1 0) (wg_Y M 1 1)));
   wg_index (obase+pos)].

Lemma wg_tail_eval : forall cfg context memory M oh ow obase pos,
  0<=oh<wg_bound -> 0<=ow<wg_bound -> 0<=obase -> 0<=pos -> obase+pos<wg_bound ->
  wb_eval cfg context memory (wg_tail_inputs M oh ow obase pos) wg_tail_program=wg_tail_values M oh ow obase pos.
Proof.
  intros cfg context memory M oh ow obase pos Oh Ow Ob Po OP.
  pose proof (Z.mod_pos_bound oh 2 ltac:(lia));pose proof (Z.mod_pos_bound ow 2 ltac:(lia)).
  apply wb_eval_spec;[reflexivity|].
  intros k K;cbn in K.
  do 32 (destruct k as [|k];[first
    [ cbn -[policy_add policy_subtract];unfold wg_index,wg_flagz,wg_word,make_bits,wg_eqz;
      match goal with |- ScalarBinding (Bits ?t ?a)=ScalarBinding (Bits ?t ?b)=>cut (a=b);[intros ->;reflexivity|] end;
      apply normalize_bits_small;
      first [rewrite wg_modulus;unfold wg_bound in *;lia
            |rewrite wg_modulus_flag;repeat match goal with |- context [if ?c then _ else _]=>destruct c end;cbn;lia]
    | reflexivity
    | cbn -[policy_add policy_subtract];unfold wg_word,wg_tail_pick,wg_eqz;
      repeat match goal with |- context [if ?c then _ else _]=>destruct c end;reflexivity
    | cbn -[policy_add policy_subtract];match goal with |- ?g=>idtac "FAILSTEP" g end;fail 1]|]).
  lia.
Qed.

Lemma wg_tail_pick_value : forall M oh ow,0<=oh -> 0<=ow ->
  wg_tail_pick (wg_eqz (oh mod 2)) (wg_tail_pick (wg_eqz (ow mod 2)) (wg_Y M 0 0) (wg_Y M 0 1))
    (wg_tail_pick (wg_eqz (ow mod 2)) (wg_Y M 1 0) (wg_Y M 1 1))=wg_Y M (Z.to_nat (oh mod 2)) (Z.to_nat (ow mod 2)).
Proof.
  intros M oh ow H W.
  pose proof (Z.mod_pos_bound oh 2 ltac:(lia)) as A;pose proof (Z.mod_pos_bound ow 2 ltac:(lia)) as B.
  unfold wg_tail_pick,wg_eqz.
  destruct (Z.eq_dec (oh mod 2) 0) as [E1|E1];[rewrite E1|replace (oh mod 2) with 1 by lia];
  (destruct (Z.eq_dec (ow mod 2) 0) as [E2|E2];[rewrite E2|replace (ow mod 2) with 1 by lia]);reflexivity.
Qed.
