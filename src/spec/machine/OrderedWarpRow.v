(** Segmented warp rows: [2^levels] adjacent lanes of a full warp own one
    row. The reference scalar IR is unchanged. This optional native machine
    models one row: every lane runs its own ordered loop over a list of
    iteration indices, then the families are exchanged one after another.
    Family [f] starts from a seed that each lane computes from its own loop
    carries and the roots of the earlier families, and takes [levels] XOR
    exchanges with offsets [2^(levels-1)], ..., 2, 1. At each exchange a lane
    whose offset bit is clear combines [operation own received]; a lane whose
    bit is set combines [operation received own]. Both members of a pair
    therefore evaluate the same ordered node, and every lane of the row ends
    with each family's root. Each lane then publishes the words of its finish
    computation for every column it owns: columns [lane + width*k].
    PTX 8.3 shfl.sync.bfly with clamp 31 and membermask 0xffffffff supplies
    the versioned instruction correspondence. An offset below the row width
    never leaves the lane's width-aligned segment of the warp, so the
    segments of one warp exchange independently; the machine therefore models
    each row's segment as its own rendezvous. Inactive rows publish nothing.
    No memory ordering is asserted. The loop update, seeds, operations and
    finish computation are parameters: the compiler instantiates them with
    actual decoded source executions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
Import ListNotations.
Open Scope Z_scope.

Definition warp_row_width (levels:nat):nat := Nat.pow 2 levels.
Definition warp_row_offset (levels level:nat):nat := Nat.pow 2 (levels-S level).
Definition warp_row_peer (levels level lane:nat):nat := Nat.lxor lane (warp_row_offset levels level).
Definition warp_row_high (levels level lane:nat):bool := Nat.testbit lane (levels-S level).
Definition warp_row_combine (operation:Z->Z->Z) levels level lane (own received:Z):Z :=
 if warp_row_high levels level lane then operation received own else operation own received.

(** The per-row program: uniform shape, row-dependent instantiation. *)
Record warp_row_kernel := {
 warp_row_levels:nat;
 warp_row_families:nat;
 warp_row_operation:nat->Z->Z->Z;
 warp_row_indices:list nat;
 warp_row_initial:list Z;
 warp_row_update:nat->nat->nat->list Z->list Z;
 warp_row_seed:nat->nat->nat->list Z->list Z->Z;
 warp_row_finish:nat->list Z->list Z}.
Definition warp_row_epochs kernel := (warp_row_families kernel*warp_row_levels kernel)%nat.

Inductive warp_row_control :=
 | WarpRowLoop (remaining:list nat)
 | WarpRowSeed (family:nat)
 | WarpRowReady (epoch:nat)
 | WarpRowWaiting (epoch:nat)
 | WarpRowExchanged (epoch:nat) (received:Z)
 | WarpRowClose (family:nat)
 | WarpRowFinal
 | WarpRowDone.
Record warp_row_lane := {
 warp_row_control_at:warp_row_control;
 warp_row_carries:list Z;
 warp_row_node:Z;
 warp_row_roots:list Z;
 warp_row_reads:list nat}.
Record warp_row_state := {
 warp_row_epoch:nat;
 warp_row_lanes:nat->warp_row_lane}.
Definition warp_row_set_lane (lanes:nat->warp_row_lane) selected value :=
 fun lane=>if Nat.eqb lane selected then value else lanes lane.
Definition warp_row_with_lane state lane value : warp_row_state :=
 {|warp_row_epoch:=warp_row_epoch state;warp_row_lanes:=warp_row_set_lane(warp_row_lanes state)lane value|}.
Definition warp_row_members levels := seq 0 (warp_row_width levels).
(** After [level] completed levels of [family]: the next exchange, or the close. *)
Definition warp_row_after kernel family level :=
 if Nat.ltb level (warp_row_levels kernel) then WarpRowReady (family*warp_row_levels kernel+level)%nat
 else WarpRowClose family.
Definition warp_row_lane_with control carries node roots reads :=
 {|warp_row_control_at:=control;warp_row_carries:=carries;warp_row_node:=node;warp_row_roots:=roots;
   warp_row_reads:=reads|}.
Definition warp_row_local_step kernel row state lane : option warp_row_state :=
 let levels:=warp_row_levels kernel in
 if Nat.ltb lane (warp_row_width levels) then
 let old:=warp_row_lanes state lane in
 let keep:=fun control=>Some(warp_row_with_lane state lane(warp_row_lane_with control
   (warp_row_carries old)(warp_row_node old)(warp_row_roots old)(warp_row_reads old))) in
 match warp_row_control_at old with
 | WarpRowLoop (index::rest)=>Some(warp_row_with_lane state lane(warp_row_lane_with(WarpRowLoop rest)
   (warp_row_update kernel row lane index(warp_row_carries old))(warp_row_node old)(warp_row_roots old)
   (warp_row_reads old++[index])))
 | WarpRowLoop []=>keep(WarpRowSeed 0)
 | WarpRowSeed family=>if Nat.ltb family (warp_row_families kernel) then
   Some(warp_row_with_lane state lane(warp_row_lane_with(warp_row_after kernel family 0)(warp_row_carries old)
    (warp_row_seed kernel row family lane(warp_row_carries old)(warp_row_roots old))(warp_row_roots old)(warp_row_reads old)))
   else None
 | WarpRowReady epoch=>if Nat.eqb epoch(warp_row_epoch state)&&Nat.ltb epoch(warp_row_epochs kernel)then
   keep(WarpRowWaiting epoch) else None
 | WarpRowExchanged epoch received=>if Nat.eqb(S epoch)(warp_row_epoch state)&&Nat.ltb epoch(warp_row_epochs kernel)then
   let family:=(epoch/levels)%nat in let level:=(epoch mod levels)%nat in
   Some(warp_row_with_lane state lane(warp_row_lane_with(warp_row_after kernel family(S level))(warp_row_carries old)
    (warp_row_combine(warp_row_operation kernel family)levels level lane(warp_row_node old)received)
    (warp_row_roots old)(warp_row_reads old)))
   else None
 | WarpRowClose family=>Some(warp_row_with_lane state lane(warp_row_lane_with
   (if Nat.ltb(S family)(warp_row_families kernel)then WarpRowSeed(S family)else WarpRowFinal)
   (warp_row_carries old)(warp_row_node old)(warp_row_roots old++[warp_row_node old])(warp_row_reads old)))
 | _=>None end else None.
Definition warp_row_waiting_at epoch lane :=
 match warp_row_control_at lane with WarpRowWaiting waiting=>Nat.eqb waiting epoch | _=>false end.
Definition warp_row_all_waiting levels state :=
 forallb (fun lane=>warp_row_waiting_at (warp_row_epoch state) (warp_row_lanes state lane)) (warp_row_members levels).
(** Register exchange reads every peer's current node before any lane
    combines; each lane then performs its own oriented operation. *)
Definition warp_row_exchange levels state : warp_row_state :=
 {|warp_row_epoch:=S(warp_row_epoch state);
   warp_row_lanes:=fun lane=>let old:=warp_row_lanes state lane in
    warp_row_lane_with(WarpRowExchanged(warp_row_epoch state)
      (warp_row_node(warp_row_lanes state(warp_row_peer levels(warp_row_epoch state mod levels)lane))))
     (warp_row_carries old)(warp_row_node old)(warp_row_roots old)(warp_row_reads old)|}.
Inductive warp_row_action := WarpRowLocal (lane:nat) | WarpRowRendezvous | WarpRowPublish (lane:nat).
Definition warp_row_publish_step kernel state lane : option warp_row_state :=
 if Nat.ltb lane(warp_row_width(warp_row_levels kernel))then
 let old:=warp_row_lanes state lane in
 match warp_row_control_at old with
 | WarpRowFinal=>Some(warp_row_with_lane state lane(warp_row_lane_with WarpRowDone
   (warp_row_carries old)(warp_row_node old)(warp_row_roots old)(warp_row_reads old)))
 | _=>None end else None.
Definition warp_row_kernel_ok kernel :=
 Nat.leb (warp_row_levels kernel) 5 && Nat.ltb 0 (warp_row_families kernel).
Definition warp_row_step kernel row action state : option warp_row_state :=
 if warp_row_kernel_ok kernel then match action with
 | WarpRowLocal lane=>warp_row_local_step kernel row state lane
 | WarpRowRendezvous=>if Nat.ltb(warp_row_epoch state)(warp_row_epochs kernel)&&
     warp_row_all_waiting(warp_row_levels kernel)state
   then Some(warp_row_exchange(warp_row_levels kernel)state)else None
 | WarpRowPublish lane=>warp_row_publish_step kernel state lane end else None.
Definition warp_row_start kernel : warp_row_state :=
 {|warp_row_epoch:=0;warp_row_lanes:=fun lane=>
   {|warp_row_control_at:=WarpRowLoop(warp_row_indices kernel);warp_row_carries:=warp_row_initial kernel;
     warp_row_node:=0;warp_row_roots:=[];warp_row_reads:=[]|}|}.
Definition warp_row_finished levels state :=
 forall lane,(lane<warp_row_width levels)%nat->warp_row_control_at(warp_row_lanes state lane)=WarpRowDone.

(** One-dimensional launch: [warps] complete warps per block hold
    [32*warps/width] rows; row [(32*warps/width)*block + thread/width] is
    uniform within a lane segment, and [thread mod width] is the lane. Each
    published lane writes its words at every column it owns. *)
Definition warp_row_groups warps levels := (32*warps/warp_row_width levels)%nat.
Definition warp_row_owned levels columns lane :=
 map(fun k=>(lane+warp_row_width levels*k)%nat)(seq 0(columns/warp_row_width levels)).
Record warp_row_launch_state := {
 warp_row_rows:nat->warp_row_state;
 warp_row_write_log:list(nat*list Z)}.
Definition warp_row_launch_initial kernel : warp_row_launch_state :=
 {|warp_row_rows:=fun _=>warp_row_start kernel;warp_row_write_log:=[]|}.
Definition warp_row_set_row (rows:nat->warp_row_state) selected value :=
 fun row=>if Nat.eqb row selected then value else rows row.
Definition warp_row_publication kernel columns row lane (state:warp_row_state) :=
 map(fun column=>((row*columns+column)%nat,
   warp_row_finish kernel row(warp_row_roots(warp_row_lanes state lane))))
  (warp_row_owned(warp_row_levels kernel)columns lane).
Definition warp_row_launch_step kernel columns active row action state : option warp_row_launch_state :=
 if Nat.ltb row active then
 match warp_row_step kernel row action(warp_row_rows state row)with
 | None=>None
 | Some next=>Some{|warp_row_rows:=warp_row_set_row(warp_row_rows state)row next;
   warp_row_write_log:=match action with
   | WarpRowPublish lane=>warp_row_publication kernel columns row lane(warp_row_rows state row)++warp_row_write_log state
   | _=>warp_row_write_log state end|} end else None.
Definition warp_row_launch_finished kernel active state :=
 forall row,(row<active)%nat->warp_row_finished(warp_row_levels kernel)(warp_row_rows state row).
Inductive warp_row_physical_action :=
 | WarpRowPhysicalLocal (block thread:nat)
 | WarpRowPhysicalExchange (block group:nat)
 | WarpRowPhysicalPublish (block thread:nat).
Definition warp_row_physical_decode levels warps grid action : option(nat*warp_row_action) :=
 let width:=warp_row_width levels in let groups:=warp_row_groups warps levels in
 match action with
 | WarpRowPhysicalLocal block thread=>if Nat.ltb block grid&&Nat.ltb thread(32*warps)
   then Some((groups*block+thread/width)%nat,WarpRowLocal(thread mod width))else None
 | WarpRowPhysicalExchange block group=>if Nat.ltb block grid&&Nat.ltb group groups
   then Some((groups*block+group)%nat,WarpRowRendezvous)else None
 | WarpRowPhysicalPublish block thread=>if Nat.ltb block grid&&Nat.ltb thread(32*warps)
   then Some((groups*block+thread/width)%nat,WarpRowPublish(thread mod width))else None end.
Definition warp_row_physical_step kernel columns active warps grid action state :=
 match warp_row_physical_decode(warp_row_levels kernel)warps grid action with
 | Some(row,local)=>warp_row_launch_step kernel columns active row local state
 | None=>None end.
Fixpoint warp_row_physical_run kernel columns active warps grid actions state :=
 match actions with
 | []=>Some state
 | action::following=>match warp_row_physical_step kernel columns active warps grid action state with
   | Some next=>warp_row_physical_run kernel columns active warps grid following next
   | None=>None end end.
