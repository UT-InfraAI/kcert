(** Finite operational checks supplement the universal reachability/progress
    proofs. The schedule deliberately admits early arrivals and publication. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import I32Subgroup.
From Kcert.Analyses.integer Require Import I32SubgroupRefinement.
Import ListNotations.
Definition subgroup_fixture_prefix count:=flat_map(fun lane=>
 repeat(SubgroupLocal lane)(List.length(subgroup_source_indices count lane)+2))subgroup_members.
Definition subgroup_fixture_middle:=SubgroupRendezvous::flat_map(fun lane=>[SubgroupLocal lane;SubgroupLocal lane])subgroup_members.
Definition subgroup_fixture_end:=SubgroupRendezvous::SubgroupLocal 0::SubgroupPublish::map SubgroupLocal(seq 1 31).
Definition subgroup_fixture_schedule count:=subgroup_fixture_prefix count++
 concat(repeat subgroup_fixture_middle 4)++subgroup_fixture_end.
Definition subgroup_fixture_term index:Z:=if Nat.even index then 2147483647%Z else (-2147483648)%Z.
Definition subgroup_fixture_check count:=match
 subgroup_run subgroup_full32 subgroup_fixture_term(subgroup_fixture_schedule count)(subgroup_initial(subgroup_source_indices count))with
 |Some final=>subgroup_finishedb final&&match subgroup_published final with
   |Some actual=>Z.eqb actual(subgroup_i32_fold(map subgroup_fixture_term(seq 0 count))0)|None=>false end
 |None=>false end.
Example subgroup_zero_work:subgroup_fixture_check 0=true.
Proof. vm_compute;reflexivity. Qed.
Example subgroup_short_work:subgroup_fixture_check 1=true.
Proof. vm_compute;reflexivity. Qed.
Example subgroup_tail_before_boundary:subgroup_fixture_check 31=true.
Proof. vm_compute;reflexivity. Qed.
Example subgroup_exact_boundary:subgroup_fixture_check 32=true.
Proof. vm_compute;reflexivity. Qed.
Example subgroup_tail_after_boundary:subgroup_fixture_check 33=true.
Proof. vm_compute;reflexivity. Qed.
Example subgroup_two_rounds_tail:subgroup_fixture_check 65=true.
Proof. vm_compute;reflexivity. Qed.
Example subgroup_missing_lane_refused:
 subgroup_step {|subgroup_membermask:=2147483647;subgroup_clamp:=31;subgroup_deltas:=subgroup_offsets|}
 subgroup_fixture_term(SubgroupLocal 0)(subgroup_initial(subgroup_source_indices 1))=None.
Proof. vm_compute;reflexivity. Qed.
Example subgroup_bad_clamp_refused:
 subgroup_step {|subgroup_membermask:=4294967295;subgroup_clamp:=15;subgroup_deltas:=subgroup_offsets|}
 subgroup_fixture_term(SubgroupLocal 0)(subgroup_initial(subgroup_source_indices 1))=None.
Proof. vm_compute;reflexivity. Qed.
Example subgroup_bad_tree_refused:
 subgroup_step {|subgroup_membermask:=4294967295;subgroup_clamp:=31;subgroup_deltas:=[16;8;4;2]%nat|}
 subgroup_fixture_term(SubgroupLocal 0)(subgroup_initial(subgroup_source_indices 1))=None.
Proof. vm_compute;reflexivity. Qed.
Definition subgroup_incomplete_wait:subgroup_state:=
 {|subgroup_epoch:=0;subgroup_lanes:=fun lane=>{|subgroup_control_at:=if Nat.eqb lane 31 then SubgroupReady 0 else SubgroupWaiting 0;
   subgroup_accumulator:=0;subgroup_reads:=[]|};subgroup_published:=None|}.
Example subgroup_early_exchange_refused:
 subgroup_step subgroup_full32 subgroup_fixture_term SubgroupRendezvous subgroup_incomplete_wait=None.
Proof. vm_compute;reflexivity. Qed.
Definition subgroup_complete_wait:subgroup_state:=
 {|subgroup_epoch:=0;subgroup_lanes:=fun _=>{|subgroup_control_at:=SubgroupWaiting 0;subgroup_accumulator:=1;subgroup_reads:=[]|};subgroup_published:=None|}.
Example subgroup_arrival_is_not_addition:
 match subgroup_step subgroup_full32 subgroup_fixture_term SubgroupRendezvous subgroup_complete_wait with
 |Some next=>Z.eqb(subgroup_accumulator(subgroup_lanes next 0))1&&
   match subgroup_control_at(subgroup_lanes next 0)with SubgroupExchanged 0 received=>Z.eqb received 1|_=>false end
 |None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
