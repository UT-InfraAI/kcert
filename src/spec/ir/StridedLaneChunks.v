(** Ordered tiling for lane-based strided folds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured OrderedLoopChunks StridedOrderedChunks.
From Kcert.Spec.machine Require Import ByteMemory.
Open Scope Z_scope.
Theorem typed_strided_active_prefix : forall A count fuel iw check (body:typed_loop_body A)
 index upper step values memory out final,
 0<step ->(count=0%nat \/ index+(Z.of_nat count-1)*step<upper) ->
 run_typed_for fuel iw check body index upper step values memory=Returned(out,final) ->
 exists remaining carried middle,
 run_typed_for count iw check body index(index+Z.of_nat count*step)step values memory=Returned(carried,middle) /\
 run_typed_for remaining iw check body(index+Z.of_nat count*step)upper step carried middle=Returned(out,final).
Proof.
 intros A count;induction count as[|count IH];intros fuel iw check body index upper step values memory out final Step Bound Run.
 - cbn[Z.of_nat];rewrite Z.mul_0_l,Z.add_0_r;exists fuel,values,memory.
   split;[apply run_typed_for_zero_iterations;lia|exact Run].
 - assert(Active:index<upper)by(destruct Bound as[Impossible|Bound];[discriminate|rewrite Nat2Z.inj_succ in Bound;nia]).
   destruct fuel as[|fuel];cbn[run_typed_for]in Run;
    rewrite(proj2(Z.ltb_lt _ _)Active)in Run;[discriminate|].
   destruct(signed_index_rangeb iw(index+step))eqn:Update;[|discriminate].
   destruct(check_typed_region_result check(body index values memory))as[[next written]|reason| |reason|reason]eqn:Body;
    cbn[bind_execution]in Run;try discriminate.
   assert(TailBound:count=0%nat \/ index+step+(Z.of_nat count-1)*step<upper).
   { destruct count as[|count];[left;reflexivity|right].
     destruct Bound as[Impossible|Bound];[discriminate|rewrite Nat2Z.inj_succ in Bound;nia]. }
   destruct(IH fuel iw check body(index+step)upper step next written out final Step TailBound Run)
    as[remaining[carried[middle[Prefix Suffix]]]].
   assert(Boundary:index+step+Z.of_nat count*step=index+Z.of_nat(S count)*step)by(rewrite Nat2Z.inj_succ;ring).
   rewrite Boundary in Prefix,Suffix;exists remaining,carried,middle;split;[|exact Suffix].
   cbn[run_typed_for];rewrite(proj2(Z.ltb_lt index(index+Z.of_nat(S count)*step))ltac:(rewrite Nat2Z.inj_succ;nia)).
   rewrite Update,Body;cbn[bind_execution];exact Prefix.
Qed.
Theorem typed_strided_active_groups : forall A groups width fuel iw check(body:typed_loop_body A)
 base group upper step values memory out final,
 (0<width)%nat ->0<step ->0<=group ->group+Z.of_nat groups<scalar_half iw Index ->
 (groups=0%nat \/ base+Z.of_nat width*step*(group+Z.of_nat groups)-step<upper) ->check values=true ->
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
 - assert(PrefixBound:base+Z.of_nat width*step*group+(Z.of_nat width-1)*step<upper).
   { destruct Bound as[Impossible|Bound];[discriminate|].
     rewrite Nat2Z.inj_succ in Bound;assert(0<Z.of_nat width)by lia;nia. }
   destruct(typed_strided_active_prefix A width fuel iw check body(base+Z.of_nat width*step*group)upper step
    values memory out final Step(or_intror PrefixBound)Run)as[remaining[next[written[Prefix Suffix]]]].
   assert(NextValues:check next=true)by(eapply run_typed_for_result_typed;[exact Values|exact Prefix]).
   replace(base+Z.of_nat width*step*group+Z.of_nat width*step)with(base+Z.of_nat width*step*(group+1))in Prefix,Suffix by ring.
   assert(TailBound:groups=0%nat \/ base+Z.of_nat width*step*(group+1+Z.of_nat groups)-step<upper).
   { destruct groups as[|groups];[left;reflexivity|right].
     destruct Bound as[Impossible|Bound];[discriminate|rewrite Nat2Z.inj_succ in Bound;nia]. }
   destruct(IH width remaining iw check body base(group+1)upper step next written out final Width Step ltac:(lia)
    ltac:(rewrite Nat2Z.inj_succ in Counter;lia)TailBound NextValues Suffix)
    as[tail[carried[middle[Groups Tail]]]].
   assert(End:group+Z.of_nat(S groups)=group+1+Z.of_nat groups)by(rewrite Nat2Z.inj_succ;lia).
   exists tail,carried,middle;split.
   + cbn[run_typed_for];rewrite(proj2(Z.ltb_lt group(group+Z.of_nat(S groups)))ltac:(rewrite Nat2Z.inj_succ;lia)).
     assert(Update:signed_index_rangeb iw(group+1)=true).
     { apply signed_index_rangeb_spec;unfold signed_index_range.
       assert(Half:0<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity).
       rewrite Nat2Z.inj_succ in Counter;lia. }
     rewrite Update;unfold check_typed_region_result,strided_full_group_body;rewrite Prefix.
     cbn[bind_execution];rewrite NextValues;cbn[bind_execution];rewrite End;exact Groups.
   + rewrite End;exact Tail.
Qed.
Definition run_lane_tiled_for{A:Type} width iw check(body:typed_loop_body A)lane upper step values memory:=
 let groups:=upper/(Z.of_nat width*step)in
 bind_execution(run_typed_for(Z.to_nat groups)iw check(strided_full_group_body lane width step iw check body)
  0 groups 1 values memory)(fun '(carried,middle)=>run_typed_for width iw check body
   (lane+Z.of_nat width*step*groups)upper step carried middle).
Theorem lane_tiling_preserves_complete_execution : forall A width fuel iw check(body:typed_loop_body A)
 lane upper step values memory out final,
 (0<width)%nat ->0<step ->0<=lane<step ->0<=upper<scalar_half iw Index ->check values=true ->
 run_typed_for fuel iw check body lane upper step values memory=Returned(out,final) ->
 run_lane_tiled_for width iw check body lane upper step values memory=Returned(out,final).
Proof.
 intros A width fuel iw check body lane upper step values memory out final Width Step Lane Upper Values Run.
 assert(Wide:0<Z.of_nat width)by lia.
 assert(Span:0<Z.of_nat width*step)by nia.
 assert(Positive:0<=upper/(Z.of_nat width*step))by(apply Z.div_pos;lia).
 pose proof(Z.div_mod upper(Z.of_nat width*step)ltac:(lia))as Division.
 pose proof(Z.mod_pos_bound upper(Z.of_nat width*step)Span)as Modulo.
 assert(Counter:upper/(Z.of_nat width*step)<scalar_half iw Index)by nia.
 assert(Active:Z.to_nat(upper/(Z.of_nat width*step))=0%nat \/
 lane+Z.of_nat width*step*(0+Z.of_nat(Z.to_nat(upper/(Z.of_nat width*step))))-step<upper).
 { right;rewrite Z.add_0_l,Z2Nat.id by exact Positive;nia. }
 destruct(typed_strided_active_groups A(Z.to_nat(upper/(Z.of_nat width*step)))width fuel iw check body
 lane 0 upper step values memory out final Width Step ltac:(lia)
 ltac:(rewrite Z.add_0_l,Z2Nat.id by exact Positive;exact Counter)Active Values
 ltac:(replace(lane+Z.of_nat width*step*0)with lane by ring;exact Run))
 as[remaining[carried[middle[Groups Tail]]]].
 rewrite Z.add_0_l,Z2Nat.id in Groups,Tail by exact Positive.
 unfold run_lane_tiled_for;rewrite Groups;cbn[bind_execution].
 eapply typed_strided_sufficient_fuel;[exact Step|nia|exact Tail].
Qed.
Theorem typed_strided_reindexed : forall A fuel iw check(body:typed_loop_body A)
 base offset limit step values memory out final,
 0<step ->0<=offset ->limit<scalar_half iw Index ->
 run_typed_for fuel iw check body(base+step*offset)(base+step*limit)step values memory=Returned(out,final) ->
 run_typed_for fuel iw check(fun index=>body(base+step*index))offset limit 1 values memory=Returned(out,final).
Proof.
 intros A fuel;induction fuel as[|fuel IH];intros iw check body base offset limit step values memory out final Step Offset Limit Run.
 - cbn[run_typed_for]in Run|-*.
   destruct(offset<?limit)eqn:Active.
   + assert(Original:(base+step*offset<?base+step*limit)=true)by(apply Z.ltb_lt;apply Z.ltb_lt in Active;nia).
     rewrite Original in Run;discriminate.
   + assert(Original:(base+step*offset<?base+step*limit)=false)by(apply Z.ltb_ge;apply Z.ltb_ge in Active;nia).
     rewrite Original in Run;exact Run.
 - cbn[run_typed_for]in Run|-*.
   destruct(offset<?limit)eqn:Active.
   + assert(Original:(base+step*offset<?base+step*limit)=true)by(apply Z.ltb_lt;apply Z.ltb_lt in Active;nia).
     rewrite Original in Run.
     destruct(signed_index_rangeb iw(base+step*offset+step))eqn:Update;[|discriminate].
     assert(NewUpdate:signed_index_rangeb iw(offset+1)=true).
     { apply signed_index_rangeb_spec;unfold signed_index_range;apply Z.ltb_lt in Active.
       assert(Half:0<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity);lia. }
     rewrite NewUpdate.
     destruct(check_typed_region_result check(body(base+step*offset)values memory))as[[next written]|reason| |reason|reason]eqn:Body;
      cbn[bind_execution]in Run|-*;try discriminate.
     eapply IH;[exact Step|lia|exact Limit|].
     replace(base+step*(offset+1))with(base+step*offset+step)by ring;exact Run.
   + assert(Original:(base+step*offset<?base+step*limit)=false)by(apply Z.ltb_ge;apply Z.ltb_ge in Active;nia).
     rewrite Original in Run;exact Run.

Qed.
Theorem typed_one_shot_region : forall A iw check(body:typed_loop_body A)index values memory out final,
 0<=index ->index+1<scalar_half iw Index ->check out=true ->
 body index values memory=Returned(out,final) ->
 run_typed_for 1 iw check body index(index+1)1 values memory=Returned(out,final).
Proof.
 intros A iw check body index values memory out final Lower Upper Typed Body.
 cbn[run_typed_for];rewrite(proj2(Z.ltb_lt index(index+1))ltac:(lia)).
 assert(Update:signed_index_rangeb iw(index+1)=true).
 { apply signed_index_rangeb_spec;unfold signed_index_range;lia. }
 rewrite Update;unfold check_typed_region_result;rewrite Body;cbn[bind_execution];rewrite Typed;cbn[bind_execution].
 rewrite Z.ltb_irrefl;reflexivity.
Qed.
Theorem typed_for_complete_body_transport : forall A fuel iw check(first second:typed_loop_body A)
 index upper step values memory out final,
 (forall i carried current next written,first i carried current=Returned(next,written)->second i carried current=Returned(next,written))->
 run_typed_for fuel iw check first index upper step values memory=Returned(out,final)->
 run_typed_for fuel iw check second index upper step values memory=Returned(out,final).
Proof.
 intros A fuel;induction fuel as[|fuel IH];intros iw check first second index upper step values memory out final Bodies Run;
 cbn[run_typed_for]in Run|-*;destruct(index<?upper)eqn:Active;try discriminate;try exact Run.
 destruct(signed_index_rangeb iw(index+step));[|discriminate].
 unfold check_typed_region_result in Run|-*.
 destruct(first index values memory)as[[next written]|reason| |reason|reason]eqn:Body;cbn[bind_execution]in Run;try discriminate.
 rewrite(Bodies _ _ _ _ _ Body);cbn[bind_execution].
 destruct(check next);cbn[bind_execution]in Run|-*;[|discriminate].
 eapply IH;[exact Bodies|exact Run].
Qed.
Definition strided_counter_group_body {A:Type} lane width step iw check(body:typed_loop_body A):typed_loop_body A:=
 fun group values memory=>run_typed_for width iw check
 (fun offset=>body(lane+Z.of_nat width*step*group+step*offset))0(Z.of_nat width)1 values memory.
Definition run_lane_counter_tiled_for {A:Type} width iw check(body:typed_loop_body A)lane upper step values memory:=
 let groups:=upper/(Z.of_nat width*step)in
 bind_execution(run_typed_for(Z.to_nat groups)iw check(strided_counter_group_body lane width step iw check body)
  0 groups 1 values memory)(fun '(carried,middle)=>run_typed_for width iw check body
   (lane+Z.of_nat width*step*groups)upper step carried middle).
Theorem lane_counter_tiling_preserves_complete_execution : forall A width fuel iw check(body:typed_loop_body A)
 lane upper step values memory out final,
 (0<width)%nat ->Z.of_nat width<scalar_half iw Index ->0<step ->0<=lane<step ->0<=upper<scalar_half iw Index ->check values=true ->
 run_typed_for fuel iw check body lane upper step values memory=Returned(out,final)->
 run_lane_counter_tiled_for width iw check body lane upper step values memory=Returned(out,final).
Proof.
 intros A width fuel iw check body lane upper step values memory out final Width Counter Step Lane Upper Values Run.
 pose proof(lane_tiling_preserves_complete_execution _ _ _ _ _ _ _ _ _ _ _ _ _ Width Step Lane Upper Values Run)as Tiled.
 unfold run_lane_tiled_for in Tiled;unfold run_lane_counter_tiled_for.
 destruct(run_typed_for(Z.to_nat(upper/(Z.of_nat width*step)))iw check(strided_full_group_body lane width step iw check body)
  0(upper/(Z.of_nat width*step))1 values memory)as[[carried middle]|reason| |reason|reason]eqn:Groups;
  cbn[bind_execution]in Tiled;try discriminate.
 assert(NewGroups:run_typed_for(Z.to_nat(upper/(Z.of_nat width*step)))iw check(strided_counter_group_body lane width step iw check body)
  0(upper/(Z.of_nat width*step))1 values memory=Returned(carried,middle)).
 { eapply typed_for_complete_body_transport;[|exact Groups].
   intros group carried_values current next written GroupRun.
   unfold strided_counter_group_body,strided_full_group_body in *.
   pose proof(typed_strided_reindexed A width iw check body(lane+Z.of_nat width*step*group)0(Z.of_nat width)step carried_values current next written
    Step ltac:(lia)Counter)as Reindex.
   replace(lane+Z.of_nat width*step*group+step*0)with(lane+Z.of_nat width*step*group)in Reindex by ring.
   replace(lane+Z.of_nat width*step*group+step*Z.of_nat width)with(lane+Z.of_nat width*step*(group+1))in Reindex by ring.
   exact(Reindex GroupRun). }
 rewrite NewGroups;cbn[bind_execution];exact Tiled.
Qed.
Theorem typed_one_stride_region : forall A iw check(body:typed_loop_body A)lane stride values memory out final,
 0<=lane<stride ->lane+stride<scalar_half iw Index ->check out=true ->
 body lane values memory=Returned(out,final)->
 run_typed_for 1 iw check body lane stride stride values memory=Returned(out,final).
Proof.
 intros A iw check body lane stride values memory out final Lane Upper Typed Body.
 cbn[run_typed_for];rewrite(proj2(Z.ltb_lt lane stride)ltac:(lia)).
 assert(Update:signed_index_rangeb iw(lane+stride)=true).
 { apply signed_index_rangeb_spec;unfold signed_index_range;lia. }
 rewrite Update;unfold check_typed_region_result;rewrite Body;cbn[bind_execution];rewrite Typed;cbn[bind_execution].
 rewrite(proj2(Z.ltb_ge (lane+stride)stride)ltac:(lia));reflexivity.
Qed.
