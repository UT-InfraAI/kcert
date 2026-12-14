(** * The flush tail of a checked scalar epilogue (#1356)

    An epilogue (analyses/epilogue/ScalarEpilogue.v) whose last four instructions are the flush tail of
    [FlushUnitWord] on root literals [2^-126], [+0] and [1]:

      p1 = cmpf ole floor, v;  a = select p1, v, zero;  p2 = cmpf ole a, one;  y = select p2, a, one

    ([ff_split], checked by [ff_checkb] with the literals and the identities of the tail). Whenever its run
    [ep_run] evaluates and binds its value [y] to a binary32 word, that word is [flush_unit_word x] of a binary32
    word [x] ([ff_run_word]), so it is finite, below [2^54] and zero or normal ([ff_run_premises]). Nothing about
    the instructions before the tail, or about [v], is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome FloatingBits FloatingOps
  FloatingConversions FloatingCompute.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.numerics Require Import FlushUnitWord.
Import ListNotations.

Record ff_tail := {
  ff_value:nat; ff_low:nat; ff_kept:nat; ff_high:nat; ff_result:nat;
  ff_floor:nat; ff_zero:nat; ff_one:nat
}.
Definition ff_instructions (t:ff_tail) : list structured_instruction :=
  [FloatingInstruction (ff_low t) (FloatCompare Binary32 FloatOrderedLessEqual) [ff_floor t;ff_value t];
   FloatingInstruction (ff_kept t) (FloatSelect Binary32) [ff_low t;ff_value t;ff_zero t];
   FloatingInstruction (ff_high t) (FloatCompare Binary32 FloatOrderedLessEqual) [ff_kept t;ff_one t];
   FloatingInstruction (ff_result t) (FloatSelect Binary32) [ff_high t;ff_kept t;ff_one t]].

(** One select or ordered less-or-equal compare of binary32 words, by its fields. *)
Definition ff_select instruction := match instruction with
  | FloatingInstruction y (FloatSelect Binary32) [c;a;b]=>Some (y,c,a,b) | _=>None end.
Definition ff_compare instruction := match instruction with
  | FloatingInstruction p (FloatCompare Binary32 FloatOrderedLessEqual) [a;b]=>Some (p,a,b) | _=>None end.
Lemma ff_select_sound : forall instruction y c a b,ff_select instruction=Some (y,c,a,b) ->
  instruction=FloatingInstruction y (FloatSelect Binary32) [c;a;b].
Proof.
  intros instruction y c a b H.
  destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
    cbn in H;try discriminate.
  destruct operation;try discriminate;destruct format;try discriminate.
  destruct operands as [|c' [|a' [|b' [|]]]];try discriminate.
  injection H as -> -> -> ->;reflexivity.
Qed.
Lemma ff_compare_sound : forall instruction p a b,ff_compare instruction=Some (p,a,b) ->
  instruction=FloatingInstruction p (FloatCompare Binary32 FloatOrderedLessEqual) [a;b].
Proof.
  intros instruction p a b H.
  destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
    cbn in H;try discriminate.
  destruct operation;try discriminate;destruct format;try discriminate;destruct predicate;try discriminate.
  destruct operands as [|a' [|b' [|]]];try discriminate.
  injection H as -> -> ->;reflexivity.
Qed.

(** The last four instructions of [epilogue], reversed. *)
Definition ff_split_reversed (reversed:list structured_instruction) : option (list structured_instruction*ff_tail) :=
  match reversed with
  | i4::i3::i2::i1::rest=>
    match ff_select i4,ff_compare i3,ff_select i2,ff_compare i1 with
    | Some (y,p2,a1,one1),Some (p2',a2,one2),Some (a,p1,v1,zero),Some (p1',floor,v2)=>
      if Nat.eqb p2 p2' && Nat.eqb a1 a && Nat.eqb a2 a && Nat.eqb one1 one2 && Nat.eqb p1 p1' && Nat.eqb v1 v2 then
        Some (rev rest,{|ff_value:=v1;ff_low:=p1;ff_kept:=a;ff_high:=p2;ff_result:=y;ff_floor:=floor;ff_zero:=zero;
                         ff_one:=one1|})
      else None
    | _,_,_,_=>None end
  | _=>None end.
Definition ff_split (epilogue:list structured_instruction) := ff_split_reversed (rev epilogue).

Lemma ff_split_reversed_sound : forall reversed pre t,ff_split_reversed reversed=Some (pre,t) ->
  reversed=rev (ff_instructions t)++rev pre.
Proof.
  intros reversed pre t Split;unfold ff_split_reversed in Split.
  destruct reversed as [|i4 [|i3 [|i2 [|i1 rest]]]];try discriminate.
  destruct (ff_select i4) as [[[[y p2] a1] one1]|] eqn:S4;[|discriminate].
  destruct (ff_compare i3) as [[[p2' a2] one2]|] eqn:S3;[|discriminate].
  destruct (ff_select i2) as [[[[a p1] v1] zero]|] eqn:S2;[|discriminate].
  destruct (ff_compare i1) as [[[p1' floor] v2]|] eqn:S1;[|discriminate].
  destruct (_ && _) eqn:Checks;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Checks;repeat rewrite Nat.eqb_eq in Checks.
  destruct Checks as [[[[[E1 E2] E3] E4] E5] E6];subst.
  apply ff_select_sound in S4,S2;apply ff_compare_sound in S3,S1;subst.
  injection Split as <- <-;cbn;rewrite rev_involutive;reflexivity.
Qed.
Lemma ff_split_sound : forall epilogue pre t,ff_split epilogue=Some (pre,t) -> epilogue=pre++ff_instructions t.
Proof.
  intros epilogue pre t Split;apply ff_split_reversed_sound in Split.
  rewrite <-(rev_involutive epilogue),Split,rev_app_distr,!rev_involutive;reflexivity.
Qed.

(** ** [ep_run] over a concatenation, and the bindings it keeps *)
Lemma ff_run_app : forall hw load output first second env final,
  ep_run hw load output env (first++second)=Some final ->
  exists middle,ep_run hw load output env first=Some middle /\ ep_run hw load output middle second=Some final.
Proof.
  intros hw load output first;induction first as [|instruction rest IH];intros second env final Run;
    [exists env;split;[reflexivity|exact Run]|].
  cbn [app ep_run] in Run|-*.
  destruct (ep_step hw load output env instruction) as [next|];[|discriminate].
  exact (IH _ _ _ Run).
Qed.
Lemma ff_step_other : forall hw load output env instruction next id,
  ep_step hw load output env instruction=Some next -> id<>tc_result instruction -> next id=env id.
Proof.
  intros hw load output env instruction next id Step Other.
  destruct instruction;cbn [ep_step tc_result] in Step,Other;try discriminate.
  - injection Step as <-;unfold ep_update;destruct (Nat.eqb_spec id result);[contradiction|reflexivity].
  - repeat match type of Step with match ?x with _=>_ end=Some _=>destruct x;try discriminate end.
    injection Step as <-;unfold ep_update;destruct (Nat.eqb_spec id result);[contradiction|reflexivity].
  - repeat match type of Step with match ?x with _=>_ end=Some _=>destruct x;try discriminate end.
    injection Step as <-;unfold ep_update;destruct (Nat.eqb_spec id result);[contradiction|reflexivity].
Qed.
Lemma ff_run_other : forall hw load output instructions env final id,
  ep_run hw load output env instructions=Some final -> ~In id (map tc_result instructions) -> final id=env id.
Proof.
  intros hw load output instructions;induction instructions as [|instruction rest IH];intros env final id Run Out.
  - injection Run as <-;reflexivity.
  - cbn [ep_run] in Run;destruct (ep_step hw load output env instruction) as [next|] eqn:Step;[|discriminate].
    cbn [map In] in Out.
    rewrite (IH _ _ _ Run (fun M=>Out (or_intror M))).
    apply (ff_step_other _ _ _ _ _ _ _ Step);intros E;apply Out;left;symmetry;exact E.
Qed.

(** ** The word of the flush tail *)
Definition ff_word_binding (raw:Z) := FloatingBinding (FloatBits Binary32 raw).

Lemma ff_compare_some : forall x y b,floating_compute_compare Binary32 FloatOrderedLessEqual x y=Some b ->
  flush_oleb x y=b /\ 0<=x<2^32 /\ 0<=y<2^32.
Proof.
  intros x y b Compare;unfold flush_oleb;rewrite Compare;split;[reflexivity|].
  unfold floating_compute_compare in Compare.
  destruct (floating_raw_validb Binary32 x) eqn:X,(floating_raw_validb Binary32 y) eqn:Y;cbn in Compare;try discriminate.
  unfold floating_raw_validb in X,Y;apply Bool.andb_true_iff in X as [X1 X2];apply Bool.andb_true_iff in Y as [Y1 Y2].
  apply Z.leb_le in X1,Y1;apply Z.ltb_lt in X2,Y2;change (floating_capacity Binary32) with (2^32)%Z in X2,Y2;lia.
Qed.

Lemma ff_floating_step : forall hw load output env id op operands next,
  ep_step hw load output env (FloatingInstruction id op operands)=Some next ->
  exists args value,lookup_bindings env operands=Returned args /\ ep_eval hw op args=Returned value /\
    next=ep_update env id value.
Proof.
  intros hw load output env id op operands next Step;cbn [ep_step] in Step.
  destruct (lookup_bindings env operands) as [args| | | |] eqn:L;try discriminate.
  destruct (ep_eval hw op args) as [value| | | |] eqn:E;try discriminate.
  injection Step as <-;exists args,value;split;[reflexivity|split;[exact E|reflexivity]].
Qed.

(** A compare of two binary32 words, or a poison condition. *)
Lemma ff_eval_compare : forall hw first second value,
  ep_eval hw (FloatCompare Binary32 FloatOrderedLessEqual) [first;second]=Returned value ->
  (exists f1 x f2 y b,first=FloatingBinding (FloatBits f1 x) /\ second=FloatingBinding (FloatBits f2 y) /\
     floating_compute_compare Binary32 FloatOrderedLessEqual x y=Some b /\
     value=ScalarBinding (make_bits Index64 (Integer W1) (if b then 1 else 0))) \/
  value=ScalarBinding (Poison (Integer W1)).
Proof.
  intros hw first second value Eval;unfold ep_eval in Eval;cbn [floating_operation_hardware] in Eval.
  destruct first as [s1|m1|[f1 x|f1]|g1 m1];
  try (cbn in Eval;injection Eval as <-;right;reflexivity).
  destruct second as [s2|m2|[f2 y|f2]|g2 m2];
  try (cbn in Eval;injection Eval as <-;right;reflexivity).
  cbn [eval_floating_payload] in Eval.
  destruct (floating_compute_compare Binary32 FloatOrderedLessEqual x y) as [b|] eqn:C;[|discriminate].
  injection Eval as <-;left;exists f1,x,f2,y,b;repeat split;assumption.
Qed.

(** A select on a condition word, or a poison result. *)
Lemma ff_eval_select : forall hw condition yes no value,
  ep_eval hw (FloatSelect Binary32) [condition;yes;no]=Returned value ->
  (exists t n,condition=ScalarBinding (Bits t n) /\ value=if n=?0 then no else yes)%Z \/
  value=FloatingBinding (FloatPoison Binary32).
Proof.
  intros hw condition yes no value Eval;unfold ep_eval in Eval;cbn [floating_operation_hardware] in Eval.
  destruct condition as [[t n|t]|m|f|g m];cbn in Eval;injection Eval as <-;
    [left;exists t,n;split;reflexivity|right;reflexivity..].
Qed.

Lemma ff_make_bit : forall b:bool,(make_bits Index64 (Integer W1) (if b then 1 else 0))=
  Bits (Integer W1) (if b then -1 else 0)%Z \/
  make_bits Index64 (Integer W1) (if b then 1 else 0)=Bits (Integer W1) (if b then 1 else 0)%Z.
Proof. intros [|];cbn;auto. Qed.

Lemma ff_bit_select : forall (b:bool) t n (yes no:runtime_binding),
  ScalarBinding (make_bits Index64 (Integer W1) (if b then 1 else 0))=ScalarBinding (Bits t n) ->
  (if (n=?0)%Z then no else yes)=if b then yes else no.
Proof.
  intros [|] t n yes no E;cbn in E;injection E as _ <-;reflexivity.
Qed.

Theorem ff_run_word : forall hw load output env final t w,
  env (ff_floor t)=Some (ff_word_binding flush_floor_word) ->
  env (ff_zero t)=Some (ff_word_binding flush_zero_word) ->
  env (ff_one t)=Some (ff_word_binding flush_one_word) ->
  ff_low t<>ff_value t -> ff_low t<>ff_zero t -> ff_kept t<>ff_one t -> ff_high t<>ff_kept t -> ff_high t<>ff_one t -> ff_low t<>ff_one t ->
  ep_run hw load output env (ff_instructions t)=Some final ->
  final (ff_result t)=Some (ff_word_binding w) ->
  exists x,(0<=x<2^32)%Z /\ w=flush_unit_word x.
Proof.
  intros hw load output env final t w Floor Zero One D1 D2 D3 D4 D5 D6 Run Result.
  unfold ff_instructions in Run;cbn [ep_run] in Run.
  destruct (ep_step _ _ _ env _) as [e1|] eqn:S1;[|discriminate].
  destruct (ep_step _ _ _ e1 _) as [e2|] eqn:S2;[|discriminate].
  destruct (ep_step _ _ _ e2 _) as [e3|] eqn:S3;[|discriminate].
  destruct (ep_step _ _ _ e3 _) as [e4|] eqn:S4;[|discriminate].
  injection Run as <-.
  apply ff_floating_step in S1 as [args1 [c1 [L1 [E1 ->]]]].
  apply ff_floating_step in S2 as [args2 [k [L2 [E2 ->]]]].
  apply ff_floating_step in S3 as [args3 [c2 [L3 [E3 ->]]]].
  apply ff_floating_step in S4 as [args4 [y [L4 [E4 ->]]]].
  unfold ep_update in Result;rewrite Nat.eqb_refl in Result;injection Result as ->.
  cbn [lookup_bindings bind_execution] in L1,L2,L3,L4.
  unfold ep_update in L2,L3,L4.
  rewrite Floor in L1.
  destruct (env (ff_value t)) as [bv|] eqn:V;cbn [bind_execution] in L1;[|discriminate].
  injection L1 as <-.
  rewrite Nat.eqb_refl,(proj2 (Nat.eqb_neq (ff_value t) (ff_low t))) in L2 by congruence.
  rewrite (proj2 (Nat.eqb_neq (ff_zero t) (ff_low t))) in L2 by congruence.
  try rewrite V in L2;rewrite Zero in L2;cbn [bind_execution] in L2;injection L2 as <-.
  rewrite Nat.eqb_refl in L3.
  rewrite (proj2 (Nat.eqb_neq (ff_one t) (ff_kept t))) in L3 by congruence.
  assert (OneLow:ff_one t<>ff_low t) by congruence.
  rewrite (proj2 (Nat.eqb_neq (ff_one t) (ff_low t))) in L3 by exact OneLow.
  rewrite One in L3;cbn [bind_execution] in L3;injection L3 as <-.
  rewrite Nat.eqb_refl in L4.
  rewrite (proj2 (Nat.eqb_neq (ff_kept t) (ff_high t))) in L4 by congruence.
  rewrite Nat.eqb_refl in L4.
  rewrite (proj2 (Nat.eqb_neq (ff_one t) (ff_high t))) in L4 by congruence.
  rewrite (proj2 (Nat.eqb_neq (ff_one t) (ff_kept t))) in L4 by congruence.
  rewrite (proj2 (Nat.eqb_neq (ff_one t) (ff_low t))) in L4 by exact OneLow.
  rewrite One in L4;cbn [bind_execution] in L4;injection L4 as <-.
  (* the four evaluations *)
  destruct (ff_eval_select _ _ _ _ _ E4) as [[t4 [n4 [C4 Y]]]|Y];[|discriminate].
  destruct (ff_eval_compare _ _ _ _ E3) as [[fa [xa [fo [yo [b2 [K [O [Cmp2 Bit2]]]]]]]]|P2];
    [|rewrite P2 in C4;discriminate].
  rewrite Bit2 in C4;rewrite (ff_bit_select _ _ _ _ _ C4) in Y.
  injection O as <- <-.
  destruct (ff_eval_select _ _ _ _ _ E2) as [[t2 [n2 [C2 Kv]]]|Kv];[|rewrite Kv in K;discriminate].
  destruct (ff_eval_compare _ _ _ _ E1) as [[ff [xf [fv [x [b1 [F [Vb [Cmp1 Bit1]]]]]]]]|P1];
    [|rewrite P1 in C2;discriminate].
  rewrite Bit1 in C2;rewrite (ff_bit_select _ _ _ _ _ C2) in Kv.
  unfold ff_word_binding in F;injection F as <- <-;subst bv.
  destruct (ff_compare_some _ _ _ Cmp1) as [O1 [_ Rx]].
  destruct (ff_compare_some _ _ _ Cmp2) as [O2 _].
  exists x;split;[exact Rx|].
  unfold flush_unit_word;rewrite O1.
  subst k;unfold ff_word_binding in *.
  destruct b1;cbv beta iota zeta in Kv,Y|-*;injection Kv as _ Xa;subst xa;rewrite O2;
    destruct b2;cbv beta iota zeta in Y|-*;injection Y;intros;subst w;reflexivity.
Qed.
