(** Pairing follows semantic keys even when allocation identities are unrelated. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.machine Require Import StaticScratch StaticAttributions.
From Kcert.Analyses Require Import coalesce.CoalescedOwnedKeys coalesce.CoalescedOwnedPairs coalesce.CoalescedEventOrigins.
Import ListNotations.
Open Scope Z_scope.
Definition pairing_instance declaration identity block bytes:attribution_instance:=
 {|instance_declaration:=declaration;instance_reservation:={|scratch_identity:=identity;
 scratch_owner_id:=BlockScratch block;scratch_abstract_base:=0;scratch_virtual_base:=0;scratch_byte_size:=bytes|}|}.
Definition pairing_sources:=[pairing_instance 60 901 6 16;pairing_instance 60 117 7 16;pairing_instance 60 801 8 16].
Definition pairing_parents:=[pairing_instance 60 23 2 48].
Example coalesced_three_groups_do_not_depend_on_allocation_numbering:
 option_map(map(fun pairing=>(coalesced_instance_id(pair_source pairing),coalesced_instance_id(pair_parent pairing),pair_slot pairing)))
 (coalesced_collect_pairs 3 pairing_parents pairing_sources)=Some[(901%nat,23%nat,0);(117%nat,23%nat,1);(801%nat,23%nat,2)].
Proof. vm_compute;reflexivity. Qed.
Example coalesced_absent_parent_is_rejected:coalesced_collect_pairs 3[]pairing_sources=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_wrong_declaration_is_rejected:
 coalesced_collect_pairs 3[pairing_instance 61 23 2 48]pairing_sources=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_wrong_parent_block_is_rejected:
 coalesced_collect_pairs 3[pairing_instance 60 23 1 48]pairing_sources=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_private_instance_is_rejected:
 coalesced_parent_key 3{|instance_declaration:=60;instance_reservation:={|scratch_identity:=901;
 scratch_owner_id:=ThreadScratch 6 0;scratch_abstract_base:=0;scratch_virtual_base:=0;scratch_byte_size:=16|}|}=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_sibling_origins_are_distinct:
 option_map(fun pairs=>map(coalesced_event_origin(map coalesced_pair_key pairs)23)[0;1;2])
 (coalesced_collect_pairs 3 pairing_parents pairing_sources)=Some[901%nat;117%nat;801%nat].
Proof. vm_compute;reflexivity. Qed.
Example coalesced_declarations_remain_distinct:
 option_map(map(fun pairing=>(coalesced_instance_id(pair_parent pairing),pair_slot pairing)))
 (coalesced_collect_pairs 3[pairing_instance 60 23 2 48;pairing_instance 61 909 2 48]
 [pairing_instance 60 901 7 16;pairing_instance 61 117 7 16])=Some[(23%nat,1);(909%nat,1)].
Proof. vm_compute;reflexivity. Qed.
