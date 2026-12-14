(** Generic foundation for ordered strip mining with a positive source stride.
    The body, carried values, memory transitions, and source iteration order
    are unchanged. IR rewriting and collective admission are separate laws. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured OrderedLoopChunks.
From Kcert.Spec.machine Require Import ByteMemory.
Open Scope Z_scope.
Theorem typed_strided_exact_prefix : forall A count fuel iw check (body:typed_loop_body A)
 index upper step values memory out final,
 0<step ->index+Z.of_nat count*step<=upper ->
 run_typed_for fuel iw check body index upper step values memory=Returned(out,final) ->
 exists remaining carried middle,
 run_typed_for count iw check body index (index+Z.of_nat count*step) step values memory=Returned(carried,middle) /\
 run_typed_for remaining iw check body (index+Z.of_nat count*step) upper step carried middle=Returned(out,final).
Proof.
 intros A count;induction count as[|count IH];intros fuel iw check body index upper step values memory out final Hstep Hbound Run.
 - cbn[Z.of_nat];rewrite Z.mul_0_l,Z.add_0_r;exists fuel,values,memory.
   split;[apply run_typed_for_zero_iterations;lia|exact Run].
 - assert(Active:index<upper)by(rewrite Nat2Z.inj_succ in Hbound;nia).
   destruct fuel as[|fuel];cbn[run_typed_for]in Run;
    rewrite(proj2(Z.ltb_lt _ _)Active)in Run;[discriminate|].
   destruct(signed_index_rangeb iw(index+step))eqn:Update;[|discriminate].
   destruct(check_typed_region_result check(body index values memory))as[[next written]|reason| |reason|reason]eqn:Body;
    cbn[bind_execution]in Run;try discriminate.
   destruct(IH fuel iw check body(index+step)upper step next written out final Hstep ltac:(rewrite Nat2Z.inj_succ in Hbound;nia)Run)
    as[remaining[carried[middle[Prefix Suffix]]]].
   assert(Boundary:index+step+Z.of_nat count*step=index+Z.of_nat(S count)*step)by(rewrite Nat2Z.inj_succ;ring).
   rewrite Boundary in Prefix,Suffix;exists remaining,carried,middle;split;[|exact Suffix].
   cbn[run_typed_for];rewrite(proj2(Z.ltb_lt index(index+Z.of_nat(S count)*step))ltac:(rewrite Nat2Z.inj_succ;nia)).
   rewrite Update,Body;cbn[bind_execution];exact Prefix.
Qed.
Definition strided_full_group_body {A:Type} base width step iw check (body:typed_loop_body A) : typed_loop_body A :=
 fun group values memory=>run_typed_for width iw check body
  (base+Z.of_nat width*step*group)(base+Z.of_nat width*step*(group+1))step values memory.
Theorem typed_strided_grouped_prefix : forall A groups width fuel iw check (body:typed_loop_body A)
 base group upper step values memory out final,
 (0<width)%nat ->0<step ->0<=group ->group+Z.of_nat groups<scalar_half iw Index ->
 base+Z.of_nat width*step*(group+Z.of_nat groups)<=upper ->check values=true ->
 run_typed_for fuel iw check body(base+Z.of_nat width*step*group)upper step values memory=Returned(out,final) ->
 exists remaining carried middle,
 run_typed_for groups iw check(strided_full_group_body base width step iw check body)
  group(group+Z.of_nat groups)1 values memory=Returned(carried,middle) /\
 run_typed_for remaining iw check body(base+Z.of_nat width*step*(group+Z.of_nat groups))upper step carried middle=Returned(out,final).
Proof.
 intros A groups;induction groups as[|groups IH];intros width fuel iw check body base group upper step values memory out final
  Width Step Group Counter Bound Values Run.
 - cbn[Z.of_nat];rewrite !Z.add_0_r;exists fuel,values,memory.
   split;[apply run_typed_for_zero_iterations;lia|exact Run].
 - assert(PrefixBound:base+Z.of_nat width*step*group+Z.of_nat width*step<=upper).
   { rewrite Nat2Z.inj_succ in Bound;assert(0<Z.of_nat width)by lia;nia. }
   destruct(typed_strided_exact_prefix A width fuel iw check body(base+Z.of_nat width*step*group)upper step
     values memory out final Step PrefixBound Run)as[remaining[next[written[Prefix Suffix]]]].
   assert(NextValues:check next=true)by(eapply run_typed_for_result_typed;[exact Values|exact Prefix]).
   replace(base+Z.of_nat width*step*group+Z.of_nat width*step)with(base+Z.of_nat width*step*(group+1))in Prefix,Suffix by ring.
   destruct(IH width remaining iw check body base(group+1)upper step next written out final Width Step ltac:(lia)
    ltac:(rewrite Nat2Z.inj_succ in Counter;lia)ltac:(rewrite Nat2Z.inj_succ in Bound;nia)NextValues Suffix)
    as[tail[carried[middle[Groups Tail]]]].
   assert(End:group+Z.of_nat(S groups)=group+1+Z.of_nat groups)by(rewrite Nat2Z.inj_succ;lia).
   exists tail,carried,middle;split.
   + cbn[run_typed_for].
     rewrite(proj2(Z.ltb_lt group(group+Z.of_nat(S groups)))ltac:(rewrite Nat2Z.inj_succ;lia)).
     assert(Update:signed_index_rangeb iw(group+1)=true).
     { apply signed_index_rangeb_spec;unfold signed_index_range.
       assert(Half:0<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity).
       rewrite Nat2Z.inj_succ in Counter;lia. }
     rewrite Update;unfold check_typed_region_result,strided_full_group_body;rewrite Prefix.
     cbn[bind_execution];rewrite NextValues;cbn[bind_execution];rewrite End;exact Groups.
   + rewrite End;exact Tail.
Qed.

(** One quantization group contains width consecutive stride positions.
    This arithmetic fact does not itself authorize memory load reuse. *)
Theorem strided_group_metadata_index : forall width stride lane group offset,
 0<width ->0<stride ->0<=lane<stride ->0<=group ->0<=offset<width ->
 (lane+width*stride*group+offset*stride)/(width*stride)=group.
Proof.
 intros width stride lane group offset Width Stride Lane Group Offset.
 symmetry;apply Z.div_unique with(r:=lane+offset*stride);[left;nia|ring].
Qed.
Theorem strided_group_original_index : forall width stride lane group offset,
 lane+width*stride*group+offset*stride=lane+(width*group+offset)*stride.
Proof. intros;ring. Qed.
Theorem strided_group_ordered : forall width stride lane group first second,
 0<stride ->first<second ->
 lane+width*stride*group+first*stride<lane+width*stride*group+second*stride.
Proof. intros;nia. Qed.
Definition strided_full_groups lower upper width step :=
 (Z.max upper lower-lower)/(Z.of_nat width*step).
Theorem strided_full_groups_bounds : forall lower upper width step,
 (0<width)%nat ->0<step ->lower<=upper ->
 0<=strided_full_groups lower upper width step /\
 lower+Z.of_nat width*step*strided_full_groups lower upper width step<=upper /\
 upper<lower+Z.of_nat width*step*(strided_full_groups lower upper width step+1).
Proof.
 intros lower upper width step Width Step Range;unfold strided_full_groups.
 rewrite Z.max_l by lia.
 assert(Span:0<Z.of_nat width*step)by(assert(0<Z.of_nat width)by lia;nia).
 pose proof(Z.div_pos(upper-lower)(Z.of_nat width*step)ltac:(lia)Span).
 pose proof(Z.div_mod(upper-lower)(Z.of_nat width*step)ltac:(lia)).
 pose proof(Z.mod_pos_bound(upper-lower)(Z.of_nat width*step)Span);nia.
Qed.
Theorem typed_strided_sufficient_fuel : forall A count fuel iw check (body:typed_loop_body A)
 index upper step values memory out final,
 0<step ->upper<=index+Z.of_nat count*step ->
 run_typed_for fuel iw check body index upper step values memory=Returned(out,final) ->
 run_typed_for count iw check body index upper step values memory=Returned(out,final).
Proof.
 intros A count;induction count as[|count IH];intros fuel iw check body index upper step values memory out final Step Bound Run.
 - assert(Empty:upper<=index)by(cbn[Z.of_nat]in Bound;lia).
   rewrite(run_typed_for_zero_iterations A check fuel iw body index upper step values memory Empty)in Run.
   inversion Run;subst;apply run_typed_for_zero_iterations;exact Empty.
 - destruct(index<?upper)eqn:Active.
   + apply Z.ltb_lt in Active;destruct fuel as[|fuel];cbn[run_typed_for]in Run|-*;
      rewrite(proj2(Z.ltb_lt _ _)Active)in Run|-*;[discriminate|].
     destruct(signed_index_rangeb iw(index+step))eqn:Update;[|discriminate].
     destruct(check_typed_region_result check(body index values memory))as[[next written]|reason| |reason|reason]eqn:Body;
      cbn[bind_execution]in Run|-*;try discriminate.
     eapply IH;[exact Step|rewrite Nat2Z.inj_succ in Bound;nia|exact Run].
   + apply Z.ltb_ge in Active.
     rewrite(run_typed_for_zero_iterations A check fuel iw body index upper step values memory Active)in Run.
     inversion Run;subst;apply run_typed_for_zero_iterations;exact Active.
Qed.
Definition run_strided_tiled_for {A:Type} width iw check (body:typed_loop_body A)
 lower upper step values memory :=
 let groups:=strided_full_groups lower upper width step in
 bind_execution(run_typed_for(Z.to_nat groups)iw check(strided_full_group_body lower width step iw check body)
  0 groups 1 values memory)(fun '(carried,middle)=>run_typed_for width iw check body
   (lower+Z.of_nat width*step*groups)upper step carried middle).
Theorem strided_tiling_preserves_complete_execution : forall A width fuel iw check (body:typed_loop_body A)
 lower upper step values memory out final,
 (0<width)%nat ->0<step ->0<=lower<scalar_half iw Index ->0<=upper<scalar_half iw Index ->check values=true ->
 run_typed_for fuel iw check body lower upper step values memory=Returned(out,final) ->
 run_strided_tiled_for width iw check body lower upper step values memory=Returned(out,final).
Proof.
 intros A width fuel iw check body lower upper step values memory out final Width Step Lower Upper Values Run.
 destruct(Z_le_dec lower upper)as[Range|Empty].
 - destruct(strided_full_groups_bounds lower upper width step Width Step Range)as[Positive[PrefixBound TailBound]].
   assert(Counter:strided_full_groups lower upper width step<scalar_half iw Index).
   { assert(0<Z.of_nat width)by lia.
     assert(strided_full_groups lower upper width step<=upper)by nia;lia. }
   destruct(typed_strided_grouped_prefix A(Z.to_nat(strided_full_groups lower upper width step))width fuel iw check body lower 0 upper step values memory out final
    Width Step ltac:(lia)ltac:(rewrite Z.add_0_l,Z2Nat.id by exact Positive;exact Counter)
    ltac:(rewrite Z.add_0_l,Z2Nat.id by exact Positive;exact PrefixBound)Values
    ltac:(replace(lower+Z.of_nat width*step*0)with lower by ring;exact Run))
    as[remaining[carried[middle[Groups Tail]]]].
   rewrite Z.add_0_l,Z2Nat.id in Groups,Tail by exact Positive.
   unfold run_strided_tiled_for;rewrite Groups;cbn[bind_execution].
   eapply typed_strided_sufficient_fuel;[exact Step|nia|exact Tail].
 - assert(NotActive:upper<=lower)by lia.
   assert(Zero:strided_full_groups lower upper width step=0).
   { unfold strided_full_groups;rewrite Z.max_r by lia;rewrite Z.sub_diag;apply Z.div_0_l;assert(0<Z.of_nat width)by lia;nia. }
   unfold run_strided_tiled_for;rewrite Zero;cbn[Z.to_nat].
   rewrite(run_typed_for_zero_iterations A check 0 iw(strided_full_group_body lower width step iw check body)0 0 1 values memory ltac:(lia)).
   cbn[bind_execution];replace(lower+Z.of_nat width*step*0)with lower by ring.
   eapply typed_strided_sufficient_fuel;[exact Step|assert(0<=Z.of_nat width)by lia;nia|exact Run].
Qed.
