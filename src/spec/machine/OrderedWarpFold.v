(** Full-mask, 32-lane ordered folds with several register families.
    The reference scalar IR is unchanged. This optional native machine models
    one warp per output: each lane runs its own ordered loop over a list of
    iteration indices, then every family takes five XOR exchanges with offsets
    16, 8, 4, 2 and 1. A lane combines [operation own received], in that
    operand order, and lane zero publishes all family values once.
    PTX 8.3 shfl.sync.bfly with clamp 31 and membermask 0xffffffff supplies
    the versioned instruction correspondence; no memory ordering is asserted.
    The lane update and the binary operation are parameters: the compiler
    instantiates them with actual decoded source executions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import I32Subgroup ByteMemory.
Import ListNotations.
Open Scope Z_scope.

Fixpoint warp_fold_replace (values:list Z) (position:nat) (value:Z) : list Z :=
 match values,position with
 | [],_ => []
 | _::rest,O => value::rest
 | head::rest,S earlier => head::warp_fold_replace rest earlier value end.
(** Families are exchanged one after another; each family takes five epochs. *)
Definition warp_fold_epochs (families:nat) := (5*families)%nat.
Definition warp_fold_family (epoch:nat) := (epoch/5)%nat.
Definition warp_fold_stage (epoch:nat) := (epoch mod 5)%nat.
Definition warp_fold_peer (epoch lane:nat) := subgroup_peer (warp_fold_stage epoch) lane.

Inductive warp_fold_control :=
 | WarpFoldLoop (remaining:list nat)
 | WarpFoldReady (epoch:nat)
 | WarpFoldWaiting (epoch:nat)
 | WarpFoldExchanged (epoch:nat) (received:Z)
 | WarpFoldDone.
Record warp_fold_lane := {
 warp_fold_control_at:warp_fold_control;
 warp_fold_values:list Z;
 warp_fold_reads:list nat}.
Record warp_fold_state := {
 warp_fold_epoch:nat;
 warp_fold_lanes:nat->warp_fold_lane;
 warp_fold_published:option (list Z)}.
Definition warp_fold_set_lane (lanes:nat->warp_fold_lane) selected value :=
 fun lane=>if Nat.eqb lane selected then value else lanes lane.
Definition warp_fold_with_lane state lane value : warp_fold_state :=
 {|warp_fold_epoch:=warp_fold_epoch state;warp_fold_lanes:=warp_fold_set_lane(warp_fold_lanes state)lane value;
   warp_fold_published:=warp_fold_published state|}.
Definition warp_fold_waiting_at epoch lane :=
 match warp_fold_control_at lane with WarpFoldWaiting waiting=>Nat.eqb waiting epoch | _=>false end.
Definition warp_fold_all_waiting state :=
 forallb (fun lane=>warp_fold_waiting_at (warp_fold_epoch state) (warp_fold_lanes state lane)) subgroup_members.
(** Register exchange reads every peer's current family value before any
    lane combines; each lane then performs its own operation. *)
Definition warp_fold_exchange state : warp_fold_state :=
 {|warp_fold_epoch:=S(warp_fold_epoch state);
   warp_fold_lanes:=fun lane=>
    {|warp_fold_control_at:=WarpFoldExchanged(warp_fold_epoch state)
        (nth(warp_fold_family(warp_fold_epoch state))
          (warp_fold_values(warp_fold_lanes state(warp_fold_peer(warp_fold_epoch state)lane)))0);
      warp_fold_values:=warp_fold_values(warp_fold_lanes state lane);
      warp_fold_reads:=warp_fold_reads(warp_fold_lanes state lane)|};
   warp_fold_published:=warp_fold_published state|}.
Inductive warp_fold_action := WarpFoldLocal (lane:nat) | WarpFoldRendezvous | WarpFoldPublish.
Definition warp_fold_local_step families (operation:Z->Z->Z) (update:nat->nat->list Z->list Z) state lane
 : option warp_fold_state :=
 if Nat.ltb lane 32 then
 let old:=warp_fold_lanes state lane in
 match warp_fold_control_at old with
 | WarpFoldLoop (index::rest)=>Some(warp_fold_with_lane state lane
   {|warp_fold_control_at:=WarpFoldLoop rest;warp_fold_values:=update lane index(warp_fold_values old);
     warp_fold_reads:=warp_fold_reads old++[index]|})
 | WarpFoldLoop []=>Some(warp_fold_with_lane state lane
   {|warp_fold_control_at:=WarpFoldReady 0;warp_fold_values:=warp_fold_values old;warp_fold_reads:=warp_fold_reads old|})
 | WarpFoldReady epoch=>if Nat.eqb epoch(warp_fold_epoch state)&&Nat.ltb epoch(warp_fold_epochs families)then
   Some(warp_fold_with_lane state lane
    {|warp_fold_control_at:=WarpFoldWaiting epoch;warp_fold_values:=warp_fold_values old;warp_fold_reads:=warp_fold_reads old|})
   else None
 | WarpFoldExchanged epoch received=>if Nat.eqb(S epoch)(warp_fold_epoch state)&&Nat.ltb epoch(warp_fold_epochs families)then
   let family:=warp_fold_family epoch in
   Some(warp_fold_with_lane state lane
    {|warp_fold_control_at:=if Nat.eqb(S epoch)(warp_fold_epochs families)then WarpFoldDone else WarpFoldReady(S epoch);
      warp_fold_values:=warp_fold_replace(warp_fold_values old)family(operation(nth family(warp_fold_values old)0)received);
      warp_fold_reads:=warp_fold_reads old|})
   else None
 | _=>None end else None.
Definition warp_fold_step families operation update config action state : option warp_fold_state :=
 if subgroup_configurationb config&&Nat.ltb 0 families then match action with
 | WarpFoldLocal lane=>warp_fold_local_step families operation update state lane
 | WarpFoldRendezvous=>if Nat.ltb(warp_fold_epoch state)(warp_fold_epochs families)&&warp_fold_all_waiting state
   then Some(warp_fold_exchange state)else None
 | WarpFoldPublish=>match warp_fold_published state,warp_fold_control_at(warp_fold_lanes state 0)with
   | None,WarpFoldDone=>Some{|warp_fold_epoch:=warp_fold_epoch state;warp_fold_lanes:=warp_fold_lanes state;
       warp_fold_published:=Some(warp_fold_values(warp_fold_lanes state 0))|}
   | _,_=>None end end else None.
Definition warp_fold_initial (indices:nat->list nat) (seeds:list Z) : warp_fold_state :=
 {|warp_fold_epoch:=0;warp_fold_lanes:=fun lane=>
   {|warp_fold_control_at:=WarpFoldLoop(indices lane);warp_fold_values:=seeds;warp_fold_reads:=[]|};
   warp_fold_published:=None|}.
Definition warp_fold_finished state :=
 (forall lane,(lane<32)%nat->warp_fold_control_at(warp_fold_lanes state lane)=WarpFoldDone)/\
 exists result,warp_fold_published state=Some result.
Definition warp_fold_finishedb state :=
 forallb(fun lane=>match warp_fold_control_at(warp_fold_lanes state lane)with WarpFoldDone=>true|_=>false end)subgroup_members&&
 match warp_fold_published state with Some _=>true|None=>false end.
Inductive warp_fold_reachable families operation update config initial : warp_fold_state->Prop :=
 | WarpFoldInitial:warp_fold_reachable families operation update config initial initial
 | WarpFoldAdvance:forall state action next,
   warp_fold_reachable families operation update config initial state->
   warp_fold_step families operation update config action state=Some next->
   warp_fold_reachable families operation update config initial next.

(** One-dimensional launch: [warps] complete warps per block. Output
    [warps*block + thread/32] is uniform within a warp; lane zero writes. *)
Definition warp_fold_output warps block thread := (warps*block+thread/32)%nat.
Definition warp_fold_lane_id thread := (thread mod 32)%nat.
Record warp_fold_launch_state := {
 warp_fold_warps:nat->warp_fold_state;
 warp_fold_write_log:list(nat*list Z)}.
Definition warp_fold_launch_initial indices seeds : warp_fold_launch_state :=
 {|warp_fold_warps:=fun output=>warp_fold_initial(indices output)seeds;warp_fold_write_log:=[]|}.
Definition warp_fold_set_warp (warps:nat->warp_fold_state) selected value :=
 fun output=>if Nat.eqb output selected then value else warps output.
Definition warp_fold_launch_step families operation (updates:nat->nat->nat->list Z->list Z) active output action state
 : option warp_fold_launch_state :=
 if Nat.ltb output active then
 match warp_fold_step families operation(updates output)subgroup_full32 action(warp_fold_warps state output)with
 | None=>None
 | Some next=>Some{|warp_fold_warps:=warp_fold_set_warp(warp_fold_warps state)output next;
   warp_fold_write_log:=match action with
   | WarpFoldPublish=>(output,warp_fold_values(warp_fold_lanes(warp_fold_warps state output)0))::warp_fold_write_log state
   | _=>warp_fold_write_log state end|} end else None.
Definition warp_fold_launch_finished active state :=
 forall output,(output<active)%nat->warp_fold_finished(warp_fold_warps state output).
Inductive warp_fold_physical_action :=
 | WarpFoldPhysicalLocal (block thread:nat)
 | WarpFoldPhysicalExchange (block warp:nat)
 | WarpFoldPhysicalPublish (block warp:nat).
Definition warp_fold_physical_decode warps grid action : option(nat*warp_fold_action) :=
 match action with
 | WarpFoldPhysicalLocal block thread=>if Nat.ltb block grid&&Nat.ltb thread(32*warps)
   then Some(warp_fold_output warps block thread,WarpFoldLocal(warp_fold_lane_id thread))else None
 | WarpFoldPhysicalExchange block warp=>if Nat.ltb block grid&&Nat.ltb warp warps
   then Some((warps*block+warp)%nat,WarpFoldRendezvous)else None
 | WarpFoldPhysicalPublish block warp=>if Nat.ltb block grid&&Nat.ltb warp warps
   then Some((warps*block+warp)%nat,WarpFoldPublish)else None end.
Definition warp_fold_physical_step families operation updates active warps grid action state :=
 match warp_fold_physical_decode warps grid action with
 | Some(output,local)=>warp_fold_launch_step families operation updates active output local state
 | None=>None end.
Fixpoint warp_fold_physical_run families operation updates active warps grid actions state :=
 match actions with
 | []=>Some state
 | action::following=>match warp_fold_physical_step families operation updates active warps grid action state with
   | Some next=>warp_fold_physical_run families operation updates active warps grid following next
   | None=>None end end.
(** Each published output writes its four-byte payload at [4*output]. *)
Fixpoint warp_fold_log_cells (payload:nat->list Z->list Z) log cells :=
 match log with
 | []=>cells
 | (output,values)::older=>write_bytes(warp_fold_log_cells payload older cells)(4*Z.of_nat output)(payload output values) end.
