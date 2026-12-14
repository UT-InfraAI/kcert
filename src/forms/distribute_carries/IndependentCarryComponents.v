(** Check each actual source carry against the actual worker fragment. The
    address prefix is checked separately; the remaining operations must be
    an injective SSA renaming with identical operators and operand order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR.
From Kcert.Forms.distribute_carries Require Import CarryComponentDecode PrefixedCarryComponent.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.affine Require Import AffineCarryCoordinates.
From Kcert.Forms.distribute_carries Require Import BinaryScopedRenaming.
From Kcert.Analyses.base Require Import EmptyOverflowProperties.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Record independent_worker_roles:={
 independent_worker_induction:nat;
 independent_worker_tile:nat;
 independent_worker_address:nat;
 independent_worker_carry:nat;
 independent_worker_bookkeeping:nat;
 independent_worker_group:nat;
 independent_worker_shift:nat;
 independent_worker_width:nat;
 independent_worker_elements:nat;
 independent_worker_lane_count:nat;
 independent_worker_group_formula:lane_capture_formula;
 independent_worker_shift_formula:lane_capture_formula
}.
Definition independent_worker_group_value roles lane:=
 lane_capture_value(independent_worker_group_formula roles)lane.
Definition independent_worker_shift_value roles lane:=
 lane_capture_value(independent_worker_shift_formula roles)lane.
Definition independent_profile_worker_roles roles group shift:independent_worker_roles:={|
 independent_worker_induction:=independent_worker_induction roles;
 independent_worker_tile:=independent_worker_tile roles;
 independent_worker_address:=independent_worker_address roles;
 independent_worker_carry:=independent_worker_carry roles;
 independent_worker_bookkeeping:=independent_worker_bookkeeping roles;
 independent_worker_group:=independent_worker_group roles;
 independent_worker_shift:=independent_worker_shift roles;
 independent_worker_width:=independent_worker_width roles;
 independent_worker_elements:=independent_worker_elements roles;
 independent_worker_lane_count:=independent_worker_lane_count roles;
 independent_worker_group_formula:=group;independent_worker_shift_formula:=shift|}.
Record independent_component_proposal:={
 independent_component_program:carry_component_program;
 independent_source_width:nat;
 independent_source_offset:nat;
 independent_source_product:nat;
 independent_source_address:nat;
 independent_source_group:nat;
 independent_source_shift:nat
}.
Definition independent_component_support proposed:=
 binary_scoped_support(carry_step_source_fragment(independent_component_program proposed)).
(** The address prefix is checked separately from the copied body. Its
    induction can be absent from the body when all accesses use the computed
    address, so positional body inference alone cannot recover this binding. *)
Definition independent_component_rename proposed:=
 let program:=independent_component_program proposed in
 let inferred:=binary_scoped_rename(carry_step_source_fragment program)(carry_step_worker_fragment program)in
 match carry_step_source_address program,carry_step_worker_address program with
 |ScalarInstruction _ _ (induction::_)::_,ScalarInstruction tile _ _::_=>
   fun id=>if Nat.eqb id induction then tile else inferred id
 |_,_=>inferred end.
Definition independent_inverse_capture program worker_id:=option_map fst
 (find(fun pair=>Nat.eqb(snd pair)worker_id)
   (proposed_scoped_name_pairs(carry_step_source_fragment program)(carry_step_worker_fragment program))).

Definition describe_independent_component source lane worker:option independent_component_proposal:=
 match decode_source_carry_component source lane,carry_region_spine worker with
 |Some component,(worker_instructions,YieldExit,[worker_result;bookkeeping])=>
   match source_carry_instructions _ _ component,worker_instructions with
   |ScalarInstruction product _ [induction;width]::ScalarInstruction address _ [lhs;offset]::source_rest,
    worker_first::worker_second::worker_rest=>
    let program:={|
      carry_step_before:=source_carry_before _ _ component;
      carry_step_source_address:=firstn 2(source_carry_instructions _ _ component);
      carry_step_source_rest:=source_rest;carry_step_after:=source_carry_after _ _ component;
      carry_step_outputs:=source_carry_outputs _ _ component;carry_step_source_result:=source_carry_result _ _ component;
      carry_step_worker_address:=[worker_first;worker_second];carry_step_worker_rest:=worker_rest;
      carry_step_worker_result:=worker_result;carry_step_worker_bookkeeping:=bookkeeping|}in
    (* The caller identifies the dynamic captures; their inverse names are
       checked by the constructor after structural inference. *)
    Some{|independent_component_program:=program;independent_source_width:=width;
      independent_source_offset:=offset;independent_source_product:=product;
      independent_source_address:=address;independent_source_group:=0;independent_source_shift:=0|}
   |_,_=>None end
 |_,_=>None end.
Definition set_independent_captures proposed group shift:independent_component_proposal:={|
 independent_component_program:=independent_component_program proposed;
 independent_source_width:=independent_source_width proposed;independent_source_offset:=independent_source_offset proposed;
 independent_source_product:=independent_source_product proposed;independent_source_address:=independent_source_address proposed;
 independent_source_group:=group;independent_source_shift:=shift|}.
Definition propose_independent_component source lane worker roles:=
 match describe_independent_component source lane worker with
 |Some proposed=>let program:=independent_component_program proposed in
   match independent_inverse_capture program(independent_worker_group roles),
     independent_inverse_capture program(independent_worker_shift roles)with
   |Some group,Some shift=>Some(set_independent_captures proposed group shift)
   |_,_=>None end
 |None=>None end.
Definition independent_component_namesb source_induction source_carry roles proposed:=
 let rename:=independent_component_rename proposed in
 Nat.eqb(rename source_induction)(independent_worker_tile roles)&&
 Nat.eqb(rename source_carry)(independent_worker_carry roles)&&
 Nat.eqb(rename(independent_source_address proposed))(independent_worker_address roles)&&
 Nat.eqb(rename(independent_source_group proposed))(independent_worker_group roles)&&
 Nat.eqb(rename(independent_source_shift proposed))(independent_worker_shift roles)&&
 Nat.eqb(carry_step_worker_bookkeeping(independent_component_program proposed))(independent_worker_bookkeeping roles).
Record checked_independent_component bound views source lane source_induction source_carry worker roles proposed:={
 independent_component_checked:checked_prefixed_carry_component bound views
   (independent_component_support proposed)(independent_component_rename proposed)source lane
   (independent_component_program proposed);
 independent_component_source_address:strip_empty_overflow_prefix(carry_step_source_address(independent_component_program proposed))=
   Some(source_carry_address_prefix source_induction(independent_source_width proposed)(independent_source_offset proposed)
     (independent_source_product proposed)(independent_source_address proposed));
 independent_component_worker_address:carry_step_worker_address(independent_component_program proposed)=
   worker_carry_address_prefix(independent_worker_induction roles)(independent_worker_width roles)
     (independent_worker_elements roles)(independent_worker_tile roles)(independent_worker_address roles);
 independent_component_worker_body:worker=carry_step_worker_body(independent_component_program proposed);
 independent_component_names:independent_component_namesb source_induction source_carry roles proposed=true
}.
Definition certify_independent_component bound views source lane source_induction source_carry worker roles proposed:
 option(checked_independent_component bound views source lane source_induction source_carry worker roles proposed).
Proof.
 destruct(certify_binary_prefixed_carry_component bound views(independent_component_support proposed)
   (independent_component_rename proposed)source lane(independent_component_program proposed))as[Component|];[|exact None].
 destruct(strip_empty_overflow_prefix(carry_step_source_address(independent_component_program proposed)))as[canonical_address|]eqn:SourceAddress;[|exact None].
 destruct(list_eq_dec structured_instruction_eq_dec canonical_address
   (source_carry_address_prefix source_induction(independent_source_width proposed)(independent_source_offset proposed)
     (independent_source_product proposed)(independent_source_address proposed)))as[SourceAddressSame|Different];[subst canonical_address|exact None].
 destruct(list_eq_dec structured_instruction_eq_dec(carry_step_worker_address(independent_component_program proposed))
   (worker_carry_address_prefix(independent_worker_induction roles)(independent_worker_width roles)
     (independent_worker_elements roles)(independent_worker_tile roles)(independent_worker_address roles)))as[WorkerAddress|Different];[|exact None].
 destruct(structured_region_eq_dec worker(carry_step_worker_body(independent_component_program proposed)))as[Worker|Different];[|exact None].
 destruct(independent_component_namesb source_induction source_carry roles proposed)eqn:Names;[|exact None].
 exact(Some{|independent_component_checked:=Component;independent_component_source_address:=SourceAddress;
   independent_component_worker_address:=WorkerAddress;independent_component_worker_body:=Worker;
   independent_component_names:=Names|}).
Defined.
Definition prepare_independent_component bound views source lane source_induction source_carry worker roles:
 option{proposed:independent_component_proposal&
   checked_independent_component bound views source lane source_induction source_carry worker roles proposed}.
Proof.
 destruct(propose_independent_component source lane worker roles)as[proposed|];[|exact None].
 destruct(certify_independent_component bound views source lane source_induction source_carry worker roles proposed)as[checked|];[|exact None].
 exact(Some(existT _ proposed checked)).
Defined.

End OutputProfile.
