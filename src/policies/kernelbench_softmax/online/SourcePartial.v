(** The decoded two-carry partial stage. The lane lists retain SSA order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingValue FloatingResult FloatingConversions
 FloatingCompute FloatingSoftware FloatingOps RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection PolicyBracket.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy SourceMemory SourceNormalize SourceCombine.
Import ListNotations.
Open Scope Z_scope.

Definition lane_max_id lane := match lane with O => 35%nat | S j => (74+4*j)%nat end.
Definition lane_max_ops lane := max_instructions (71+4*lane) (55+lane) (lane_max_id lane).
Definition lane_sum_ops lane :=
 let id := (140+5*lane)%nat in let v := (55+lane)%nat in
 [FloatingInstruction id (FloatCompare Binary32 FloatOrderedLessEqual) [v;26];
  binary32 (id+1) ComputeSubtract v 134;
  FloatingInstruction (id+2) (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [id+1];
  FloatingInstruction (id+3) (FloatSelect Binary32) [id;27;id+2];
  binary32 (id+4) ComputeAdd (id-1) (id+3)]%nat.
Local Open Scope nat_scope.
Definition step_instructions :=
 [arithmetic 37 Mul 34 7; arithmetic 38 Add 30 37; arithmetic 39 Add 38 33] ++
 map (fun l => arithmetic (39+l) Add 39 (9+l)) (seq 1 15) ++
 map (fun l => LoadInstruction (55+l) 0 [39+l]) (seq 0 16) ++
 flat_map lane_max_ops (seq 0 16) ++
 [FloatingInstruction 135 (FloatCompare Binary32 FloatOrderedLessEqual) [134;35];
  binary32 136 ComputeSubtract 35 134;
  FloatingInstruction 137 (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [136];
  FloatingInstruction 138 (FloatSelect Binary32) [135;28;137]; binary32 139 ComputeMultiply 36 138] ++
 flat_map lane_sum_ops (seq 0 16).
Definition partial_body :=
 fold_right RegionDo (RegionEnd ReturnExit []) (
 [iconstant 4 0; iconstant 5 1; iconstant 6 16; iconstant 7 24576; iconstant 8 1536; iconstant 9 16] ++
 map (fun l => iconstant (9+l) (Z.of_nat l)) (seq 1 15) ++
 [iconstant 25 393216; fpconstant 26 policy_negative_infinity; fpconstant 27 0; fpconstant 28 policy_one;
  ForInstruction 4 3 5 29 [] [] [] [] (yielding [] [arithmetic 30 Mul 29 25; arithmetic 31 Mul 29 8;
    ForInstruction 4 8 5 32 [] [] [] [] (yielding [] [arithmetic 33 Mul 32 9;
      ForInstruction 4 6 5 34 [35;36] [26;27] [220;221] [FloatingType Binary32;FloatingType Binary32]
        (yielding [134;219] step_instructions);
      arithmetic 222 Add 31 32; StoreInstruction 1 220 [222]; StoreInstruction 2 221 [222]])])])%nat.
Local Close Scope nat_scope.
Definition partial_values rows := [buffer 0 1610612736;buffer 1 6291456;buffer 2 6291456;index_arg rows].
Definition partial_input rows := stage_env (partial_values rows).
Definition row_input cfg m r (n:nat) := flat_word cfg m 0 (r*393216+Z.of_nat n).
Definition packet_state cfg m r c n := softmax_partial 16 24576 (row_input cfg m r) (Z.to_nat c) n.
Definition packet_at cfg m i := packet_state cfg m (i/1536) (i mod 1536) 16.
Definition partial_prefix cfg initial n m :=
  forall id j, flat_word cfg m id j =
    if (0 <=? j) && (j <? n) then
      match id with 1%nat => fst (packet_at cfg initial j) | 2%nat => snd (packet_at cfg initial j)
      | _ => flat_word cfg initial id j end
    else flat_word cfg initial id j.

Lemma partial_empty : forall cfg m, partial_prefix cfg m 0 m.
Proof.
  intros cfg m id j; destruct (Z.leb_spec 0 j), (Z.ltb_spec j 0); cbn [andb]; try reflexivity; lia.
Qed.
Lemma partial_read : forall cfg initial n m j, partial_prefix cfg initial n m ->
  flat_word cfg m 0 j = flat_word cfg initial 0 j.
Proof. intros * P; rewrite P; destruct (_ && _)%bool; reflexivity. Qed.
Lemma packet_coordinate : forall cfg m r c, 0 <= c < 1536 ->
  packet_at cfg m (r*1536+c) = packet_state cfg m r c 16.
Proof.
  intros * C; unfold packet_at; rewrite Z.add_comm,Z.div_add,Z.mod_add by lia.
  rewrite Z.div_small,Z.mod_small by lia; now rewrite Z.add_0_l.
Qed.
Lemma partial_written : forall cfg initial i m mid next w s, 0<=i ->
  partial_prefix cfg initial i m -> packet_at cfg initial i = (w,s) ->
  (forall other j, flat_word cfg mid other j = if Nat.eqb other 1 && (j =? i) then w else flat_word cfg m other j) ->
  (forall other j, flat_word cfg next other j = if Nat.eqb other 2 && (j =? i) then s else flat_word cfg mid other j) ->
  partial_prefix cfg initial (i+1) next.
Proof.
  intros * Range Prefix Pair First Second [|[|[|other]]] j; rewrite Second,First,Prefix;
  destruct (Z.eqb_spec j i), (Z.leb_spec 0 j), (Z.ltb_spec j i), (Z.ltb_spec j (i+1));
  cbn [andb Nat.eqb]; subst; try rewrite Pair; try reflexivity; lia.
Qed.
