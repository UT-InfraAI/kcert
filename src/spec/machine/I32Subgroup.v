(** Full-mask, 32-lane integer shuffle execution. The reference scalar IR is
    unchanged. This optional native machine has explicit local progress,
    arrivals, register exchange, modular additions, and a single publication.
    PTX 8.3 shfl.sync.bfly with clamp 31 and membermask 0xffffffff supplies the
    versioned instruction correspondence; no memory ordering is asserted. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
Import ListNotations.
Open Scope Z_scope.
Definition subgroup_i32_modulus:=4294967296.
Definition subgroup_i32_add a b:=(a+b) mod subgroup_i32_modulus.
Fixpoint subgroup_i32_fold terms initial:=match terms with
 | []=>initial mod subgroup_i32_modulus
 | head::rest=>subgroup_i32_fold rest (subgroup_i32_add initial head) end.
Definition subgroup_offsets:list nat:=[16;8;4;2;1]%nat.
Definition subgroup_members:list nat:=seq 0 32.
Record subgroup_configuration:={subgroup_membermask:Z;subgroup_clamp:Z;subgroup_deltas:list nat}.
Definition subgroup_full32:subgroup_configuration:={|subgroup_membermask:=4294967295;subgroup_clamp:=31;subgroup_deltas:=subgroup_offsets|}.
Definition subgroup_configuration_eq_dec:forall a b:subgroup_configuration,{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition subgroup_configurationb config:=if subgroup_configuration_eq_dec config subgroup_full32 then true else false.
Theorem subgroup_configurationb_exact:forall config,subgroup_configurationb config=true <-> config=subgroup_full32.
Proof. intros;unfold subgroup_configurationb;destruct(subgroup_configuration_eq_dec config subgroup_full32);split;congruence. Qed.
Definition subgroup_peer stage lane:=Nat.lxor lane (nth stage subgroup_offsets 0%nat).
Definition subgroup_peer_check:=forallb(fun stage=>forallb(fun lane=>Nat.ltb(subgroup_peer stage lane)32)subgroup_members)(seq 0 5).
Lemma subgroup_peers_checked:subgroup_peer_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem subgroup_peer_in_range:forall stage lane,(stage<5)%nat ->(lane<32)%nat ->(subgroup_peer stage lane<32)%nat.
Proof.
 intros stage lane Stage Lane;pose proof subgroup_peers_checked as Checked;unfold subgroup_peer_check,subgroup_members in Checked.
 apply forallb_forall with(x:=stage)in Checked;[|apply in_seq;lia].
 apply forallb_forall with(x:=lane)in Checked;[|apply in_seq;lia].
 apply Nat.ltb_lt;exact Checked.
Qed.
Fixpoint subgroup_values (partials:nat->Z) stage lane:=match stage with
 | O=>partials lane mod subgroup_i32_modulus
 | S earlier=>subgroup_i32_add(subgroup_values partials earlier lane)(subgroup_values partials earlier(subgroup_peer earlier lane)) end.
Fixpoint subgroup_labels stage lane:=match stage with
 | O=>[lane]
 | S earlier=>subgroup_labels earlier lane++subgroup_labels earlier(subgroup_peer earlier lane) end.

Inductive subgroup_control:=
 | SubgroupLoop (remaining:list nat)
 | SubgroupReady (stage:nat)
 | SubgroupWaiting (stage:nat)
 | SubgroupExchanged (stage:nat) (received:Z)
 | SubgroupDone.
Record subgroup_lane:={subgroup_control_at:subgroup_control;subgroup_accumulator:Z;subgroup_reads:list nat}.
Record subgroup_state:={subgroup_epoch:nat;subgroup_lanes:nat->subgroup_lane;subgroup_published:option Z}.
Definition subgroup_set_lane (lanes:nat->subgroup_lane) selected value:=fun lane=>if Nat.eqb lane selected then value else lanes lane.
Definition subgroup_with_lane state lane value:subgroup_state:=
 {|subgroup_epoch:=subgroup_epoch state;subgroup_lanes:=subgroup_set_lane(subgroup_lanes state)lane value;subgroup_published:=subgroup_published state|}.
Definition subgroup_waiting_at stage lane:=match subgroup_control_at lane with
 | SubgroupWaiting waiting=>Nat.eqb waiting stage|_=>false end.
Definition subgroup_all_waiting state:=forallb(fun lane=>subgroup_waiting_at(subgroup_epoch state)(subgroup_lanes state lane))subgroup_members.
Definition subgroup_exchange state:subgroup_state:=
 {|subgroup_epoch:=S(subgroup_epoch state);subgroup_lanes:=fun lane=>
   {|subgroup_control_at:=SubgroupExchanged(subgroup_epoch state)
       (subgroup_accumulator(subgroup_lanes state(subgroup_peer(subgroup_epoch state)lane)));
     subgroup_accumulator:=subgroup_accumulator(subgroup_lanes state lane);
     subgroup_reads:=subgroup_reads(subgroup_lanes state lane)|};subgroup_published:=subgroup_published state|}.
Inductive subgroup_action:=SubgroupLocal (lane:nat)|SubgroupRendezvous|SubgroupPublish.
Definition subgroup_local_step (term:nat->Z) state lane:option subgroup_state:=
 if Nat.ltb lane 32 then
 let old:=subgroup_lanes state lane in
 match subgroup_control_at old with
 | SubgroupLoop (index::rest)=>Some(subgroup_with_lane state lane
   {|subgroup_control_at:=SubgroupLoop rest;subgroup_accumulator:=subgroup_i32_add(subgroup_accumulator old)(term index);
     subgroup_reads:=subgroup_reads old++[index]|})
 | SubgroupLoop []=>Some(subgroup_with_lane state lane
   {|subgroup_control_at:=SubgroupReady 0;subgroup_accumulator:=subgroup_accumulator old;subgroup_reads:=subgroup_reads old|})
 | SubgroupReady stage=>if Nat.eqb stage(subgroup_epoch state)&&Nat.ltb stage 5 then
   Some(subgroup_with_lane state lane
    {|subgroup_control_at:=SubgroupWaiting stage;subgroup_accumulator:=subgroup_accumulator old;subgroup_reads:=subgroup_reads old|})else None
 | SubgroupExchanged stage received=>if Nat.eqb(S stage)(subgroup_epoch state)&&Nat.ltb stage 5 then
   Some(subgroup_with_lane state lane
    {|subgroup_control_at:=if Nat.eqb(S stage)5 then SubgroupDone else SubgroupReady(S stage);
      subgroup_accumulator:=subgroup_i32_add(subgroup_accumulator old)received;subgroup_reads:=subgroup_reads old|})else None
 | _=>None end else None.
Definition subgroup_step config term action state:option subgroup_state:=
 if subgroup_configurationb config then match action with
 | SubgroupLocal lane=>subgroup_local_step term state lane
 | SubgroupRendezvous=>if Nat.ltb(subgroup_epoch state)5&&subgroup_all_waiting state then Some(subgroup_exchange state)else None
 | SubgroupPublish=>match subgroup_published state,subgroup_control_at(subgroup_lanes state 0)with
   | None,SubgroupDone=>Some{|subgroup_epoch:=subgroup_epoch state;subgroup_lanes:=subgroup_lanes state;
       subgroup_published:=Some(subgroup_accumulator(subgroup_lanes state 0))|}|_,_=>None end end else None.
Fixpoint subgroup_run config term actions state:=match actions with
 | []=>Some state
 | action::following=>match subgroup_step config term action state with
   | Some next=>subgroup_run config term following next|None=>None end end.
Definition subgroup_initial (indices:nat->list nat):subgroup_state:=
 {|subgroup_epoch:=0;subgroup_lanes:=fun lane=>
   {|subgroup_control_at:=SubgroupLoop(indices lane);subgroup_accumulator:=0;subgroup_reads:=[]|};subgroup_published:=None|}.
Definition subgroup_finished state:=
 (forall lane,(lane<32)%nat ->subgroup_control_at(subgroup_lanes state lane)=SubgroupDone)/\exists result,subgroup_published state=Some result.
Inductive subgroup_reachable config term initial:subgroup_state->Prop:=
 | SubgroupInitial:subgroup_reachable config term initial initial
 | SubgroupAdvance:forall state action next,subgroup_reachable config term initial state ->
   subgroup_step config term action state=Some next ->subgroup_reachable config term initial next.

Lemma subgroup_set_selected:forall lanes lane value,subgroup_set_lane lanes lane value lane=value.
Proof. intros;unfold subgroup_set_lane;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma subgroup_set_other:forall lanes lane value other,other<>lane ->subgroup_set_lane lanes lane value other=lanes other.
Proof. intros;unfold subgroup_set_lane;rewrite (proj2(Nat.eqb_neq _ _)H);reflexivity. Qed.
Theorem subgroup_step_requires_full_mask:forall config term action state next,
 subgroup_step config term action state=Some next ->config=subgroup_full32.
Proof. intros;unfold subgroup_step in H;destruct(subgroup_configurationb config)eqn:Config;[apply subgroup_configurationb_exact;exact Config|discriminate]. Qed.
Theorem subgroup_rendezvous_requires_all_lanes:forall config term state next,
 subgroup_step config term SubgroupRendezvous state=Some next ->
 forall lane,(lane<32)%nat ->subgroup_control_at(subgroup_lanes state lane)=SubgroupWaiting(subgroup_epoch state).
Proof.
 intros config term state next Step lane Lane;unfold subgroup_step in Step.
 destruct(subgroup_configurationb config);[|discriminate].
 destruct(Nat.ltb(subgroup_epoch state)5&&subgroup_all_waiting state)eqn:Ready;[|discriminate].
 apply Bool.andb_true_iff in Ready as[_ All];unfold subgroup_all_waiting in All.
 apply forallb_forall with(x:=lane)in All;[|apply in_seq;lia].
 unfold subgroup_waiting_at in All;destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate.
 apply Nat.eqb_eq in All;subst;reflexivity.
Qed.
Theorem subgroup_exchange_reads_peer:forall state lane,
 subgroup_control_at(subgroup_lanes(subgroup_exchange state)lane)=
 SubgroupExchanged(subgroup_epoch state)(subgroup_accumulator(subgroup_lanes state(subgroup_peer(subgroup_epoch state)lane))).
Proof. reflexivity. Qed.
Theorem subgroup_single_publication:forall config term action state next value,
 subgroup_published state=Some value ->subgroup_step config term action state=Some next ->subgroup_published next=Some value.
Proof.
 intros config term action state next value Published Step;unfold subgroup_step in Step.
 destruct(subgroup_configurationb config);[|discriminate];destruct action.
 - unfold subgroup_local_step in Step;destruct(Nat.ltb lane 32);[|discriminate].
   destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate;
    try destruct remaining;try (destruct(_&&_));try discriminate;injection Step as <-;exact Published.
 - destruct(_&&_);[injection Step as <-;exact Published|discriminate].
 - rewrite Published in Step;discriminate.
Qed.
Definition subgroup_finishedb state:=
 forallb(fun lane=>match subgroup_control_at(subgroup_lanes state lane)with SubgroupDone=>true|_=>false end)subgroup_members &&
 match subgroup_published state with Some _=>true|None=>false end.
