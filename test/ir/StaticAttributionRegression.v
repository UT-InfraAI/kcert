(** * Exact typed layouts, owner coverage, and caller-preserving scratch bindings *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR RuntimeBinding.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding FiniteMemory KernelArguments StaticScratch StaticAttributions.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression StaticScratchRegression InvocationRegression.
Import ListNotations BarrierRegression TraceRegression StaticScratchRegression.
Open Scope Z_scope.
Open Scope string_scope.
Definition declaration id kind width offset extents strides : static_attribution :=
  {|attribution_identity:=id;attribution_kind_id:=kind;attribution_element:=width;attribution_format:=None;attribution_offset:=offset;
    attribution_extents:=extents;attribution_strides:=strides|}.
Definition workgroup := declaration 6 WorkgroupAttribution Store32 0 [4] [1].
Definition private := declaration 7 PrivateAttribution Store8 0 [16] [1].
Definition declarations := [workgroup;private].
Definition instance id reservation : attribution_instance := {|instance_declaration:=id;instance_reservation:=reservation|}.
Definition instances := [instance 6 shared;instance 7 (reserve 10 (ThreadScratch 0 0) 0 0 16);
  instance 7 (reserve 11 (ThreadScratch 0 1) 0 0 16)].
Definition owners := [owner 0;owner 1].
Definition reserved := map instance_reservation instances.
Definition memory := listed_memory (extended_entries caller reserved).
Definition initial_env := argument_environment InvocationRegression.args.
Definition bound context := bind_attributions initial_env declarations instances context.
Example typed_owned_attributions_are_accepted : check_attribution_coverage Index64 cfg declarations instances owners=true.
Proof. vm_compute. reflexivity. Qed.
Example the_complete_scratch_extension_is_separate_and_fresh : check_scratch_extension cfg caller reserved=true.
Proof. vm_compute. reflexivity. Qed.
Example workgroup_arrays_use_the_product_of_static_extents : attribution_bytes workgroup=16.
Proof. reflexivity. Qed.
Example an_incorrect_reservation_size_is_rejected :
  check_attribution Index64 cfg workgroup (reserve 8 (BlockScratch 0) 0 0 24)=false.
Proof. vm_compute. reflexivity. Qed.
Example private_reservations_cannot_supply_workgroup_attributions :
  check_attribution Index64 cfg workgroup (reserve 8 (ThreadScratch 0 0) 0 0 16)=false.
Proof. vm_compute. reflexivity. Qed.
Example workgroup_reservations_cannot_supply_private_attributions : check_attribution Index64 cfg private shared=false.
Proof. vm_compute. reflexivity. Qed.
Example a_layout_hole_cannot_increase_the_backend_allocation :
  check_attribution Index64 cfg (declaration 6 WorkgroupAttribution Store32 0 [2;2] [4;1]) shared=false.
Proof. vm_compute. reflexivity. Qed.
Example a_dense_transposed_layout_fits_its_element_array :
  check_attribution Index64 cfg (declaration 6 WorkgroupAttribution Store32 0 [2;3] [1;2])
    (reserve 8 (BlockScratch 0) 0 0 24)=true.
Proof. vm_compute. reflexivity. Qed.
Example a_nonzero_offset_must_fit_the_allocation :
  check_attribution Index64 cfg (declaration 6 WorkgroupAttribution Store32 1 [4] [1]) shared=false.
Proof. vm_compute. reflexivity. Qed.
Example negative_extents_are_rejected :
  check_attribution Index64 cfg (declaration 6 WorkgroupAttribution Store32 0 [-1;-1] [1;1])
    (reserve 8 (BlockScratch 0) 0 0 4)=false.
Proof. vm_compute. reflexivity. Qed.
Example zero_strides_are_rejected : check_attribution Index64 cfg (declaration 6 WorkgroupAttribution Store32 0 [4] [0]) shared=false.
Proof. vm_compute. reflexivity. Qed.
Example incorrect_layout_rank_is_rejected :
  check_attribution Index64 cfg (declaration 6 WorkgroupAttribution Store32 0 [4] [1;4]) shared=false.
Proof. vm_compute. reflexivity. Qed.
Example a_scalar_memref_attribution_has_one_element :
  check_attribution Index64 cfg (declaration 6 WorkgroupAttribution Store32 0 [] [])
    (reserve 8 (BlockScratch 0) 0 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Example a_zero_extent_has_a_zero_size_allocation :
  check_attribution Index64 cfg (declaration 6 WorkgroupAttribution Store32 0 [0] [1])
    (reserve 8 (BlockScratch 0) 0 0 0)=true.
Proof. vm_compute. reflexivity. Qed.
Example static_element_counts_must_fit_the_selected_index_contract :
  check_attribution Index32 cfg (declaration 6 WorkgroupAttribution Store8 0 [2^31] [1])
    (reserve 8 (BlockScratch 0) 0 0 (2^31))=false.
Proof. vm_compute. reflexivity. Qed.
Example unknown_declaration_identities_are_rejected :
  check_attribution_coverage Index64 cfg declarations (instances++[instance 99 shared]) owners=false.
Proof. vm_compute. reflexivity. Qed.
Example duplicate_declaration_identities_are_rejected :
  check_attribution_coverage Index64 cfg [workgroup;workgroup] instances owners=false.
Proof. vm_compute. reflexivity. Qed.
Example duplicate_owner_keys_are_rejected_even_with_fresh_allocations :
  check_attribution_coverage Index64 cfg declarations (instances++[instance 6 (reserve 12 (BlockScratch 0) 16 16 16)]) owners=false.
Proof. vm_compute. reflexivity. Qed.
Example a_missing_private_owner_reservation_is_rejected :
  check_attribution_coverage Index64 cfg declarations (firstn 2 instances) owners=false.
Proof. vm_compute. reflexivity. Qed.
Example an_extra_block_reservation_is_rejected :
  check_attribution_coverage Index64 cfg declarations (instances++[instance 6 (reserve 12 (BlockScratch 1) 0 0 16)]) owners=false.
Proof. vm_compute. reflexivity. Qed.
Example an_extra_private_owner_reservation_is_rejected :
  check_attribution_coverage Index64 cfg declarations (instances++[instance 7 (reserve 12 (ThreadScratch 0 2) 0 0 16)]) owners=false.
Proof. vm_compute. reflexivity. Qed.
Example workgroup_binding_is_shared_within_its_block :
  map (fun context => bind_execution (bound context) (fun env => Returned (option_map view_allocation
    (match env 6%nat with Some (MemrefBinding view) => Some view | _ => None end)))) owners=[Returned (Some 8%nat);Returned (Some 8%nat)].
Proof. vm_compute. reflexivity. Qed.
Example private_binding_is_distinct_for_each_thread :
  map (fun context => bind_execution (bound context) (fun env => Returned (option_map view_allocation
    (match env 7%nat with Some (MemrefBinding view) => Some view | _ => None end)))) owners=[Returned (Some 10%nat);Returned (Some 11%nat)].
Proof. vm_compute. reflexivity. Qed.
Example caller_scalar_bindings_are_preserved :
  bind_execution (bound (owner 1)) (fun env => Returned (env 1%nat))=Returned (Some (ScalarBinding (Bits (Integer W32) 42))).
Proof. vm_compute. reflexivity. Qed.
Example caller_memref_bindings_are_preserved :
  bind_execution (bound (owner 1)) (fun env => Returned (env 2%nat))=Returned (Some (MemrefBinding (view 9 GlobalDomain))).
Proof. vm_compute. reflexivity. Qed.
Example binding_without_complete_owner_coverage_fails :
  bind_attributions initial_env declarations (firstn 2 instances) (owner 1)=Unsupported "missing static attribution reservation".
Proof. vm_compute. reflexivity. Qed.
Example scratch_cannot_shadow_an_existing_argument :
  bind_attributions initial_env [declaration 1 WorkgroupAttribution Store32 0 [4] [1]]
    [instance 1 shared] (owner 0)=Unsupported "SSA identifier already bound".
Proof. vm_compute. reflexivity. Qed.
Example a_bound_private_descriptor_supports_a_real_owned_store :
  bind_execution (bound (owner 1)) (fun env => bind_execution (lookup_memref env 7%nat) (fun descriptor =>
    bind_execution (eval_memref_store Index64 cfg (owner 1) memory descriptor [Bits Index 0] (Bits (Integer W8) 42))
      (fun next => eval_memref_load Index64 cfg (owner 1) next descriptor [Bits Index 0])))=Returned (Bits (Integer W8) 42).
Proof. vm_compute. reflexivity. Qed.
Example successful_binding_keeps_every_existing_argument : forall context next id binding,
  bound context=Returned next -> initial_env id=Some binding -> next id=Some binding.
Proof. intros. eapply bind_attributions_keeps_existing;eassumption. Qed.
Example successful_binding_has_each_exact_declared_descriptor : forall context next,
  bound context=Returned next -> forall attribution,In attribution declarations -> exists instance,
    lookup_instance instances (attribution_key attribution context)=Some instance /\
    next (attribution_identity attribution)=Some (attribution_binding attribution (instance_reservation instance)).
Proof. intros. eapply bind_attributions_exact with (declarations:=declarations) (env:=initial_env) (instances:=instances) (owner:=context);[apply mapping_ids_distinctb_spec;vm_compute;reflexivity|exact H|exact H0]. Qed.
