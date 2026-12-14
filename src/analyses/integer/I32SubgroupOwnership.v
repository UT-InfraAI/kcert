(** Physical warp geometry, complete participation, and unique output owners. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import I32Subgroup I32SubgroupLaunch.
Import ListNotations.
Open Scope nat_scope.
Lemma subgroup_warp_coordinates:forall warp lane,
 warp<4 ->lane<32 ->(32*warp+lane)/32=warp /\(32*warp+lane)mod 32=lane.
Proof.
 intros warp lane Warp Lane;split.
 - symmetry;apply Nat.div_unique with(r:=lane);nia.
 - replace(32*warp+lane)with(lane+warp*32)by nia;rewrite Nat.Div0.mod_add;apply Nat.mod_small;exact Lane.
Qed.
Theorem subgroup_warp_output_uniform:forall block warp lane,
 warp<4 ->lane<32 ->subgroup_output block(32*warp+lane)=4*block+warp /\subgroup_lane_id(32*warp+lane)=lane.
Proof. intros;unfold subgroup_output,subgroup_lane_id;destruct(subgroup_warp_coordinates _ _ H H0)as[Output Lane];rewrite Output,Lane;auto. Qed.
Theorem subgroup_physical_output_bounds:forall grid block thread,
 block<grid ->thread<128 ->subgroup_output block thread<4*grid /\subgroup_lane_id thread<32.
Proof.
 intros grid block thread Block Thread;unfold subgroup_output,subgroup_lane_id.
 pose proof(Nat.div_mod thread 32 ltac:(lia));pose proof(Nat.mod_upper_bound thread 32 ltac:(lia));split;nia.
Qed.
Theorem subgroup_owner_complete:forall grid output,
 output<4*grid ->let owner:=subgroup_output_owner output in
 fst owner<grid /\snd owner<128 /\subgroup_lane_id(snd owner)=0 /\subgroup_output(fst owner)(snd owner)=output.
Proof.
 intros grid output Bound;unfold subgroup_output_owner;cbn[fst snd].
 pose proof(Nat.div_mod output 4 ltac:(lia))as Division.
 pose proof(Nat.mod_upper_bound output 4 ltac:(lia))as Remainder.
 destruct(subgroup_warp_output_uniform(output/4)(output mod 4)0 ltac:(lia)ltac:(lia))as[Output Lane].
 rewrite Nat.add_0_r in Output,Lane;repeat split;try lia;try exact Lane;rewrite Output;nia.
Qed.
Theorem subgroup_writer_unique:forall first_block first_thread second_block second_thread,
 first_thread<128 ->second_thread<128 ->subgroup_lane_id first_thread=0 ->subgroup_lane_id second_thread=0 ->
 subgroup_output first_block first_thread=subgroup_output second_block second_thread ->
 first_block=second_block /\first_thread=second_thread.
Proof.
 intros first_block first_thread second_block second_thread First Second FirstLane SecondLane Same.
 unfold subgroup_lane_id in FirstLane,SecondLane;unfold subgroup_output in Same.
 pose proof(Nat.div_mod first_thread 32 ltac:(lia));pose proof(Nat.div_mod second_thread 32 ltac:(lia));nia.
Qed.
Theorem subgroup_active_warp_is_complete:forall active block warp,
 warp<4 ->forall first second,first<32 ->second<32 ->
 (subgroup_output block(32*warp+first)<active <->subgroup_output block(32*warp+second)<active).
Proof. intros;rewrite(proj1(subgroup_warp_output_uniform _ _ _ H H0)),(proj1(subgroup_warp_output_uniform _ _ _ H H1));reflexivity. Qed.
Theorem subgroup_legacy_output_coordinates:forall output,
 16*(output/16)+output mod 16=output.
Proof. intros;pose proof(Nat.div_mod output 16 ltac:(lia));nia. Qed.
Theorem subgroup_legacy_owner_bounds:forall grid output,
 output<4*grid ->output/16<grid /\output mod 16<128.
Proof.
 intros grid output Bound;pose proof(Nat.div_mod output 16 ltac:(lia));pose proof(Nat.mod_upper_bound output 16 ltac:(lia));split;nia.
Qed.
Theorem subgroup_physical_local_complete:forall active grid output lane,
 active<=4*grid ->output<active ->lane<32 ->
 subgroup_physical_decode grid(SubgroupPhysicalLocal(output/4)(32*(output mod 4)+lane))=
 Some(output,SubgroupLocal lane).
Proof.
 intros active grid output lane Geometry Output Lane.
 pose proof(Nat.div_mod output 4 ltac:(lia))as Division;pose proof(Nat.mod_upper_bound output 4 ltac:(lia))as Remainder.
 unfold subgroup_physical_decode.
 assert(Block:(output/4<?grid)=true)by(apply Nat.ltb_lt;nia).
 assert(Thread:(32*(output mod 4)+lane<?128)=true)by(apply Nat.ltb_lt;nia).
 rewrite Block,Thread;destruct(subgroup_warp_output_uniform(output/4)(output mod 4)lane Remainder Lane)as[Owner Id].
 rewrite Owner,Id;replace(4*(output/4)+output mod 4)with output by nia;reflexivity.
Qed.
Theorem subgroup_physical_action_complete:forall active grid output action state next terms,
 active<=4*grid ->subgroup_launch_step active terms output action state=Some next ->
 exists physical,subgroup_physical_decode grid physical=Some(output,action) /\
 subgroup_physical_step active grid terms physical state=Some next.
Proof.
 intros active grid output action state next terms Geometry Step.
 assert(Output:output<active).
 { unfold subgroup_launch_step in Step;destruct(output<?active)eqn:Bound;[apply Nat.ltb_lt;exact Bound|discriminate]. }
 assert(Block:(output/4<?grid)=true).
 { apply Nat.ltb_lt;pose proof(Nat.div_mod output 4 ltac:(lia));pose proof(Nat.mod_upper_bound output 4 ltac:(lia));nia. }
 assert(Warp:(output mod 4<?4)=true)by(apply Nat.ltb_lt;apply Nat.mod_upper_bound;lia).
 assert(Coordinates:4*(output/4)+output mod 4=output)by(pose proof(Nat.div_mod output 4 ltac:(lia));nia).
 assert(Decode:exists physical,subgroup_physical_decode grid physical=Some(output,action)).
 { destruct action.
   - assert(Lane:lane<32).
     { unfold subgroup_launch_step in Step;destruct(output<?active);[|discriminate].
       unfold subgroup_step in Step.
       rewrite(proj2(subgroup_configurationb_exact subgroup_full32)eq_refl)in Step.
       unfold subgroup_local_step in Step.
       destruct(lane<?32)eqn:Bound;[apply Nat.ltb_lt;exact Bound|discriminate]. }
     exists(SubgroupPhysicalLocal(output/4)(32*(output mod 4)+lane));apply subgroup_physical_local_complete with(active:=active);assumption.
   - exists(SubgroupPhysicalExchange(output/4)(output mod 4));unfold subgroup_physical_decode;rewrite Block,Warp,Coordinates;reflexivity.
   - exists(SubgroupPhysicalPublish(output/4)(output mod 4));unfold subgroup_physical_decode;rewrite Block,Warp,Coordinates;reflexivity. }
 destruct Decode as[physical Decode];exists physical;split;[exact Decode|unfold subgroup_physical_step;rewrite Decode;exact Step].
Qed.
