(** Independent full-warp reductions in a one-dimensional 128-thread launch.
    Terms read immutable caller inputs. The write log records only lane-zero
    publications; its byte interpretation uses the original scalar epilogue. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import I32Subgroup ByteMemory.
Import ListNotations.
Definition subgroup_output block thread:=(4*block+thread/32)%nat.
Definition subgroup_lane_id thread:=(thread mod 32)%nat.
Definition subgroup_output_owner output:=(output/4,32*(output mod 4))%nat.
Record subgroup_launch_state:={subgroup_warps:nat->subgroup_state;subgroup_write_log:list(nat*Z)}.
Definition subgroup_launch_initial indices:subgroup_launch_state:=
 {|subgroup_warps:=fun output=>subgroup_initial(indices output);subgroup_write_log:=[]|}.
Definition subgroup_set_warp (warps:nat->subgroup_state) selected value:=
 fun output=>if Nat.eqb output selected then value else warps output.
Definition subgroup_launch_step active (terms:nat->nat->Z) output action state:option subgroup_launch_state:=
 if Nat.ltb output active then
 match subgroup_step subgroup_full32(terms output)action(subgroup_warps state output)with
 |None=>None
 |Some next=>Some{|subgroup_warps:=subgroup_set_warp(subgroup_warps state)output next;
   subgroup_write_log:=match action with
   |SubgroupPublish=>(output,subgroup_accumulator(subgroup_lanes(subgroup_warps state output)0))::subgroup_write_log state
   |_=>subgroup_write_log state end|} end else None.
Inductive subgroup_launch_reachable active terms initial:subgroup_launch_state->Prop:=
 |SubgroupLaunchInitial:subgroup_launch_reachable active terms initial initial
 |SubgroupLaunchAdvance:forall state output action next,
   subgroup_launch_reachable active terms initial state ->subgroup_launch_step active terms output action state=Some next ->
   subgroup_launch_reachable active terms initial next.
Definition subgroup_launch_finished active state:=
 forall output,(output<active)%nat ->subgroup_finished(subgroup_warps state output).
Definition subgroup_launch_finishedb active state:=forallb(fun output=>subgroup_finishedb(subgroup_warps state output))(seq 0 active).
Inductive subgroup_physical_action:=
 |SubgroupPhysicalLocal(block thread:nat)
 |SubgroupPhysicalExchange(block warp:nat)
 |SubgroupPhysicalPublish(block warp:nat).
Definition subgroup_physical_decode grid action:option(nat*subgroup_action):=match action with
 |SubgroupPhysicalLocal block thread=>if Nat.ltb block grid&&Nat.ltb thread 128
   then Some(subgroup_output block thread,SubgroupLocal(subgroup_lane_id thread))else None
 |SubgroupPhysicalExchange block warp=>if Nat.ltb block grid&&Nat.ltb warp 4
   then Some((4*block+warp)%nat,SubgroupRendezvous)else None
 |SubgroupPhysicalPublish block warp=>if Nat.ltb block grid&&Nat.ltb warp 4
   then Some((4*block+warp)%nat,SubgroupPublish)else None end.
Definition subgroup_physical_step active grid terms action state:=match subgroup_physical_decode grid action with
 |Some(output,local)=>subgroup_launch_step active terms output local state|None=>None end.
Fixpoint subgroup_log_cells (initial:nat->Z) (epilogue:nat->Z->list Z) log cells:=match log with
 |[]=>cells
 |(output,value)::older=>write_bytes(subgroup_log_cells initial epilogue older cells)(4*Z.of_nat output)
   (epilogue output(subgroup_i32_add(initial output)value)) end.
Fixpoint subgroup_reference_cells (payload:nat->list Z) outputs cells:=match outputs with
 |[]=>cells|output::older=>write_bytes(subgroup_reference_cells payload older cells)(4*Z.of_nat output)(payload output)end.
Fixpoint subgroup_launch_run active terms actions state:=match actions with
 |[]=>Some state
 |(output,action)::following=>match subgroup_launch_step active terms output action state with
   |Some next=>subgroup_launch_run active terms following next|None=>None end end.
Fixpoint subgroup_physical_run active grid terms actions state:=match actions with
 |[]=>Some state
 |action::following=>match subgroup_physical_step active grid terms action state with
   |Some next=>subgroup_physical_run active grid terms following next|None=>None end end.
