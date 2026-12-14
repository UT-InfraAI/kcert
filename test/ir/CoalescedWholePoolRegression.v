(** Complete initialized pools exercise ordinal pairing and guarded local updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Invocation AttributedInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedSetup coalesce.CoalescedAnnotatedControl mapping.RectangularPrefixBindings.
From Kcert.Analyses Require Import coalesce.CoalescedPoolCorrespondence coalesce.CoalescedThreadCoupling coalesce.CoalescedPoolInitialization coalesce.CoalescedInitialWholePool coalesce.CoalescedWholePool coalesce.CoalescedReleaseSimulation.
Import ListNotations.
Open Scope Z_scope.
Definition pool_dimensions x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition pool_shape:launch_shape:={|launch_grid:=pool_dimensions 6 1 1;launch_block:=pool_dimensions 2 1 1|}.
Definition pool_cfg:byte_memory_config:={|config_byte_order:=ByteEncoding.LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(ByteEncoding.storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition pool_settings shape:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=pool_cfg|}.
Definition pool_barrier:barrier_operation:={|barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition pool_body:=RegionDo(generated_identity_instruction GpuThreadId 0)(RegionDo(BarrierInstruction pool_barrier[])(RegionEnd ReturnExit[])).
Definition pool_changed:=match coalesced_rewrite_region 3 pool_shape[]10 13 pool_body with Some(body,_)=>body|None=>RegionEnd ReturnExit[]end.
Definition pool_initializer settings body:=initialize_attributed_invocation settings a100_barrier_capabilities body
 (materialize_participants(settings_shape settings)CompleteLaunchParticipants)[][][][][].
Definition pool_initial settings body:=match pool_initializer settings body with Returned state=>state|_=>
 {|collective_settings:=settings;collective_capabilities:=a100_barrier_capabilities;collective_threads:=[];
 collective_memory:=fun _=>None;collective_publications:=[]|}end.
Definition pool_source:=pool_initial(pool_settings pool_shape)pool_body.
Definition pool_candidate:=pool_initial(pool_settings(coalesced_launch 3 pool_shape))(coalesced_ir_instructions(coalesced_setup_prefix 3 10)pool_changed).
Example coalesced_source_index_permutation:
 map(coalesced_source_index 3 pool_shape)(seq 0 12)=[0%nat;2%nat;4%nat;1%nat;3%nat;5%nat;6%nat;8%nat;10%nat;7%nat;9%nat;11%nat].
Proof. vm_compute;reflexivity. Qed.
Example coalesced_source_index_inverse:
 map(fun index=>coalesced_target_index 3 pool_shape(coalesced_source_index 3 pool_shape index))(seq 0 12)=seq 0 12.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_actual_source_pool_initializes:
 pool_initializer(pool_settings pool_shape)pool_body=Returned pool_source.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_actual_candidate_pool_initializes:
 pool_initializer(pool_settings(coalesced_launch 3 pool_shape))(coalesced_ir_instructions(coalesced_setup_prefix 3 10)pool_changed)=Returned pool_candidate.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_actual_whole_pool_relation:
 coalesced_whole_pool a100_launch_limits 3 pool_shape 10[]
 (fun index=>coalesced_entry_at(collective_threads pool_source)(coalesced_source_index 3 pool_shape index))
 (coalesced_entry_at(collective_threads pool_candidate))(collective_threads pool_source)(collective_threads pool_candidate).
Proof.
 eapply coalesced_initialized_whole_pool with(old_settings:=pool_settings pool_shape)
 (new_settings:=pool_settings(coalesced_launch 3 pool_shape))(capabilities:=a100_barrier_capabilities)
 (body:=pool_body)(changed:=pool_changed)(parameters:=[])(values:=[])(caller:=[])
 (old_declarations:=[])(new_declarations:=[])(old_instances:=[])(new_instances:=[]).
 - reflexivity.
 - reflexivity.
 - exists 13%nat;split;[vm_compute;reflexivity|].
   apply structured_identity_bound_check_spec;vm_compute;reflexivity.
 - exact coalesced_actual_source_pool_initializes.
 - exact coalesced_actual_candidate_pool_initializes.
 - intros thread Member;vm_compute in Member.
   repeat match type of Member with _\/_=>destruct Member as[Same|Member];[subst thread;intros id Above;reflexivity|]end.
   contradiction.
Qed.
Definition pool_increment thread:=
 {|collective_thread:=collective_thread thread;collective_generation:=1;collective_wait:=collective_wait thread|}.
Definition pool_generations_match old_pool new_pool:=forallb(fun index=>
 match nth_error old_pool(coalesced_source_index 3 pool_shape index),nth_error new_pool index with
 |Some first,Some second=>N.eqb(collective_generation first)(collective_generation second)|_,_=>false end)(seq 0 12).
Definition pool_updated_source index:=match nth_error(collective_threads pool_source)index with Some thread=>replace_collective index(pool_increment thread)(collective_threads pool_source)|None=>[]end.
Definition pool_updated_target:=match nth_error(collective_threads pool_candidate)1 with Some thread=>replace_collective 1(pool_increment thread)(collective_threads pool_candidate)|None=>[]end.
Example coalesced_update_uses_virtual_source_position:
 pool_generations_match(pool_updated_source(coalesced_source_index 3 pool_shape 1))pool_updated_target=true.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_same_position_update_detected:
 pool_generations_match(pool_updated_source 1)pool_updated_target=false.
Proof. vm_compute;reflexivity. Qed.

Definition pool_arrive count initial:=match run_barrier_schedule(flat_map(fun index=>repeat(AdvanceThread index)count)(seq 0 12))initial with Returned state=>state|_=>initial end.
Example coalesced_actual_merged_release_matches_logical_batch:
 match run_barrier_schedule(map(fun request=>ReleaseBlock(fst request))(coalesced_release_requests 3 pool_shape 0))(pool_arrive 2 pool_source),
 release_block 0(pool_arrive 5 pool_candidate)with
 |Returned first,Returned second=>pool_generations_match(collective_threads first)(collective_threads second)
 |_,_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
