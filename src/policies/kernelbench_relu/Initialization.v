(** * Symbolic admission of the complete ReLU grid.
    These proofs do not reduce or enumerate the launched participant list. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.Nnat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Barrier Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref Ordering AddressBinding FiniteMemory
  KernelArguments LaunchContext ThreadStep Interleaving Barrier LaunchCoverage Invocation StaticScratch
  StaticAttributions AttributedInvocation SingleThread NormalizedInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier MemoryLayout Baseline.
From Kcert.Policies.kernelbench_relu Require Import Program Model Normalized.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition relu_rectangle_row (block : nat) (threads : list nat) : list access_context :=
  map (fun thread => {|context_block:=N.of_nat block;context_thread:=N.of_nat thread|}) threads.
Definition relu_rectangle_rows (blocks threads : list nat) : list access_context :=
  List.concat (map (fun block=>relu_rectangle_row block threads) blocks).
Definition relu_rectangle_owners (blocks threads : nat) : list access_context :=
  relu_rectangle_rows (seq 0 blocks) (seq 0 threads).

Lemma relu_nat_owner_eqb : forall a b,
  N.eqb (N.of_nat a) (N.of_nat b)=Nat.eqb a b.
Proof.
  intros a b;destruct (Nat.eqb a b) eqn:E.
  - apply Nat.eqb_eq in E;subst;apply N.eqb_refl.
  - apply N.eqb_neq;intro H;apply Nat2N.inj in H;subst;rewrite Nat.eqb_refl in E;discriminate.
Qed.

Lemma relu_rectangle_row_filter : forall b t threads,
  filter (fun o=>N.eqb (context_block o) (N.of_nat t)) (relu_rectangle_row b threads)=
    if Nat.eqb b t then relu_rectangle_row b threads else [].
Proof.
  intros b t;induction threads as [|thread rest IH];unfold relu_rectangle_row in *;cbn [filter map context_block].
  - destruct (Nat.eqb b t);reflexivity.
  - rewrite relu_nat_owner_eqb,IH;destruct (Nat.eqb b t);reflexivity.
Qed.
Lemma relu_rectangle_filter_absent : forall blocks threads t,
  ~ In t blocks ->
  filter (fun o=>N.eqb (context_block o) (N.of_nat t)) (relu_rectangle_rows blocks threads)=[].
Proof.
  induction blocks as [|b blocks IH];intros threads t H;[reflexivity|].
  cbn [relu_rectangle_rows map List.concat];rewrite filter_app,relu_rectangle_row_filter;fold (relu_rectangle_rows blocks threads).
  assert (Eb:Nat.eqb b t=false) by (apply Nat.eqb_neq;intro E;subst;apply H;left;reflexivity).
  rewrite Eb;cbn;apply IH;intro Hin;apply H;right;exact Hin.
Qed.
Lemma relu_rectangle_filter_present : forall blocks threads t,
  NoDup blocks -> In t blocks ->
  filter (fun o=>N.eqb (context_block o) (N.of_nat t)) (relu_rectangle_rows blocks threads)=
    relu_rectangle_row t threads.
Proof.
  induction blocks as [|b blocks IH];intros threads t Hd Hin;[contradiction|].
  inversion Hd as [|b' blocks' Hnot Htail];subst.
  cbn [relu_rectangle_rows map List.concat];rewrite filter_app,relu_rectangle_row_filter;fold (relu_rectangle_rows blocks threads).
  destruct Hin as [E|Hin].
  - subst b;rewrite Nat.eqb_refl,relu_rectangle_filter_absent by exact Hnot;apply app_nil_r.
  - assert (Eb:Nat.eqb b t=false).
    { apply Nat.eqb_neq;intro E;subst;contradiction. }
    rewrite Eb;cbn;apply IH;assumption.
Qed.
Lemma relu_rectangle_local_owners : forall blocks threads block,
  (block<blocks)%nat ->
  local_owners (N.of_nat block) (relu_rectangle_owners blocks threads)=map N.of_nat (seq 0 threads).
Proof.
  intros blocks threads block Hb;unfold local_owners,relu_rectangle_owners.
  rewrite relu_rectangle_filter_present;[|apply seq_NoDup|apply in_seq;lia].
  unfold relu_rectangle_row;rewrite map_map;reflexivity.
Qed.
Lemma relu_rectangle_member : forall blocks threads block thread,
  In {|context_block:=N.of_nat block;context_thread:=N.of_nat thread|}
    (relu_rectangle_owners blocks threads) <-> (block<blocks /\ thread<threads)%nat.
Proof.
  intros blocks threads block thread;unfold relu_rectangle_owners,relu_rectangle_rows.
  rewrite in_concat;split.
  - intros [row [Hrow Hin]].
    apply in_map_iff in Hrow as [b [E Hb]];subst row.
    unfold relu_rectangle_row in Hin;apply in_map_iff in Hin as [t [E Ht]].
    inversion E;apply Nat2N.inj in H0;apply Nat2N.inj in H1;subst.
    apply in_seq in Hb;apply in_seq in Ht;lia.
  - intros [Hb Ht];exists (relu_rectangle_row block (seq 0 threads));split.
    + apply in_map_iff;exists block;split;[reflexivity|apply in_seq;lia].
    + unfold relu_rectangle_row;apply in_map_iff;exists thread;split;[reflexivity|apply in_seq;lia].
Qed.
Lemma relu_rectangle_member_coordinates : forall blocks threads owner,
  In owner (relu_rectangle_owners blocks threads) ->
  exists block thread,owner={|context_block:=N.of_nat block;context_thread:=N.of_nat thread|} /\
    (block<blocks /\ thread<threads)%nat.
Proof.
  intros blocks threads owner Hin;unfold relu_rectangle_owners,relu_rectangle_rows in Hin.
  apply in_concat in Hin as [row [Hrow Hin]].
  apply in_map_iff in Hrow as [b [E Hb]];subst row.
  unfold relu_rectangle_row in Hin;apply in_map_iff in Hin as [t [E Ht]].
  exists b,t;split;[symmetry;exact E|].
  apply in_seq in Hb;apply in_seq in Ht;lia.
Qed.
Lemma relu_nodup_injective_map : forall A B (f:A->B) l,
  NoDup l -> (forall x y,In x l->In y l->f x=f y->x=y) -> NoDup (map f l).
Proof.
  intros A B f l Hd;induction Hd as [|x l Hnot Hd IH];intros Hf;cbn;constructor.
  - intro Hin;apply in_map_iff in Hin as [y [E Hy]].
    apply Hnot;assert (x=y) by (apply Hf;[left;reflexivity|right;exact Hy|symmetry;exact E]);subst;exact Hy.
  - apply IH;intros x' y' Hx Hy E;apply Hf;[right;exact Hx|right;exact Hy|exact E].
Qed.
Lemma relu_nodup_separated_app : forall A (left right:list A),
  NoDup left -> NoDup right -> (forall x,In x left -> ~In x right) -> NoDup (left++right).
Proof.
  intros A left right Hd;induction Hd as [|x left Hnot Hd IH];intros Hr Hapart;cbn;[exact Hr|].
  constructor.
  - rewrite in_app_iff;intros [Hin|Hin];[contradiction|apply (Hapart x);[left;reflexivity|exact Hin]].
  - apply IH;[exact Hr|intros y Hy;apply Hapart;right;exact Hy].
Qed.
Lemma relu_rectangle_rows_nodup : forall blocks threads,
  NoDup blocks -> NoDup threads -> NoDup (relu_rectangle_rows blocks threads).
Proof.
  intros blocks threads Hb;induction Hb as [|b blocks Hnot Hb IH];intro Ht;cbn [relu_rectangle_rows map List.concat];[constructor|].
  apply relu_nodup_separated_app.
  - unfold relu_rectangle_row;apply relu_nodup_injective_map;[exact Ht|].
    intros x y Hx Hy E;inversion E;apply Nat2N.inj;assumption.
  - apply IH;exact Ht.
  - intros owner Hin Hrest;unfold relu_rectangle_row in Hin.
    apply in_map_iff in Hin as [thread [E Hthread]];subst owner.
    unfold relu_rectangle_rows in Hrest;apply in_concat in Hrest as [row [Hrow Hin]].
    apply in_map_iff in Hrow as [other [E Hother]];subst row.
    unfold relu_rectangle_row in Hin;apply in_map_iff in Hin as [t [E Hin]].
    inversion E;apply Nat2N.inj in H0;subst other;contradiction.
Qed.
Theorem relu_rectangle_distinct : forall blocks threads,
  owners_distinctb (relu_rectangle_owners blocks threads)=true.
Proof.
  intros;apply owners_distinctb_spec;unfold relu_rectangle_owners;
    apply relu_rectangle_rows_nodup;apply seq_NoDup.
Qed.
Theorem relu_rectangle_full_grid : forall shape blocks threads,
  dimensions_volume (launch_grid shape)=Z.of_nat blocks ->
  dimensions_volume (launch_block shape)=Z.of_nat threads -> (0<blocks)%nat ->
  full_gridb shape (relu_rectangle_owners blocks threads)=true.
Proof.
  intros shape blocks threads Eg Et Hpositive;apply full_gridb_spec;split.
  - rewrite Eg;lia.
  - intros block Hb;rewrite Eg in Hb;apply Nat2Z.inj_lt in Hb.
    unfold block_complete;split.
    + rewrite relu_rectangle_local_owners by exact Hb;rewrite length_map,length_seq,Et;reflexivity.
    + intros thread Ht;rewrite Et in Ht;apply Nat2Z.inj_lt in Ht.
      apply relu_rectangle_member;auto.
Qed.
Theorem relu_rectangle_full_blocks : forall shape blocks threads,
  dimensions_volume (launch_block shape)=Z.of_nat threads ->
  full_blocksb shape (relu_rectangle_owners blocks threads)=true.
Proof.
  intros shape blocks threads Et;unfold full_blocksb;apply forallb_forall;intros block Hb.
  apply nodup_In in Hb;apply in_map_iff in Hb as [owner [E Hin]].
  destruct (relu_rectangle_member_coordinates _ _ _ Hin) as [b [t [Eowner [Hbound Hthread]]]].
  subst owner;cbn in E;subst block;apply block_completeb_complete;split.
  - rewrite relu_rectangle_local_owners by exact Hbound;rewrite length_map,length_seq,Et;reflexivity.
  - intros thread Ht;rewrite Et in Ht;apply Nat2Z.inj_lt in Ht.
    apply relu_rectangle_member;auto.
Qed.

Lemma relu_context_owner : forall program block thread,
  physical_access_context (relu_context program block thread)=
    {|context_block:=N.of_nat block;context_thread:=N.of_nat thread|}.
Proof.
  intros;unfold physical_access_context,relu_context,linearize_coordinates;
    cbn [context_block_coordinates context_thread_coordinates context_launch launch_grid launch_block relu_shape dim_x dim_y dim_z].
  rewrite !Z.mul_0_r,!Z.add_0_r.
  replace (Z.of_nat block) with (Z.of_N (N.of_nat block)) by (rewrite <-N_nat_Z,Nat2N.id;reflexivity).
  replace (Z.of_nat thread) with (Z.of_N (N.of_nat thread)) by (rewrite <-N_nat_Z,Nat2N.id;reflexivity).
  rewrite !N2Z.id;reflexivity.
Qed.
Lemma relu_context_owners : forall program,
  map physical_access_context (relu_contexts program)=
    relu_rectangle_owners (Z.to_nat (relu_grid program)) (Z.to_nat (relu_threads program)).
Proof.
  intros;unfold relu_contexts,relu_rectangle_owners,relu_rectangle_rows.
  rewrite concat_map,map_map;f_equal;apply map_ext;intro block;rewrite map_map.
  unfold relu_rectangle_row;apply map_ext;intro thread;apply relu_context_owner.
Qed.
Lemma relu_launch_checked : forall program,
  check_launch a100_launch_limits (relu_shape program)=Returned tt.
Proof. intros [block items];destruct block,items;vm_compute;reflexivity. Qed.
Lemma relu_context_checked : forall program block thread,
  Z.of_nat block<relu_grid program -> Z.of_nat thread<relu_threads program ->
  check_bound_launch_context a100_launch_limits (relu_shape program) (relu_context program block thread)=Returned tt.
Proof.
  intros program block thread Hb Ht;unfold check_bound_launch_context.
  assert (Eshape:launch_shape_eqb (context_launch (relu_context program block thread)) (relu_shape program)=true).
  { apply launch_shape_eqb_spec;reflexivity. }
  rewrite Eshape;unfold check_launch_context;change
    (bind_execution (check_launch a100_launch_limits (relu_shape program))
      (fun _=>if coordinates_check {|dim_x:=Z.of_nat block;dim_y:=0;dim_z:=0|}
          {|dim_x:=relu_grid program;dim_y:=1;dim_z:=1|} &&
        coordinates_check {|dim_x:=Z.of_nat thread;dim_y:=0;dim_z:=0|}
          {|dim_x:=relu_threads program;dim_y:=1;dim_z:=1|}
      then Returned tt else Undefined "launch coordinates out of bounds")=Returned tt).
  rewrite relu_launch_checked;cbn [bind_execution].
  assert (Eb:coordinates_check {|dim_x:=Z.of_nat block;dim_y:=0;dim_z:=0|}
    {|dim_x:=relu_grid program;dim_y:=1;dim_z:=1|}=true).
  { apply coordinates_check_spec;unfold coordinates_in_bounds;cbn;lia. }
  assert (Et:coordinates_check {|dim_x:=Z.of_nat thread;dim_y:=0;dim_z:=0|}
    {|dim_x:=relu_threads program;dim_y:=1;dim_z:=1|}=true).
  { apply coordinates_check_spec;unfold coordinates_in_bounds;cbn;lia. }
  rewrite Eb,Et;reflexivity.
Qed.
Lemma relu_contexts_member : forall program context,
  In context (relu_contexts program) -> exists block thread,
    context=relu_context program block thread /\
    Z.of_nat block<relu_grid program /\ Z.of_nat thread<relu_threads program.
Proof.
  intros program context H;unfold relu_contexts in H.
  apply in_concat in H as [row [Hrow Hin]];apply in_map_iff in Hrow as [block [E Hb]];subst row.
  apply in_map_iff in Hin as [thread [E Ht]].
  exists block,thread;split;[symmetry;exact E|].
  apply in_seq in Hb;apply in_seq in Ht;cbn in Hb,Ht.
  assert (Hbz:Z.of_nat block<Z.of_nat (Z.to_nat (relu_grid program))) by (apply Nat2Z.inj_lt;lia).
  assert (Htz:Z.of_nat thread<Z.of_nat (Z.to_nat (relu_threads program))) by (apply Nat2Z.inj_lt;lia).
  rewrite Z2Nat.id in Hbz by (pose proof (relu_grid_positive program);lia).
  rewrite Z2Nat.id in Htz by (pose proof (relu_threads_positive program);lia);auto.
Qed.
Lemma relu_check_pool_from_contexts : forall program body env contexts,
  Forall (fun context=>check_bound_launch_context a100_launch_limits (relu_shape program) context=Returned tt) contexts ->
  check_pool (relu_settings program) (map (fun context=>
    {|thread_context:=context;thread_state:=initial_thread_control body env|}) contexts)=Returned tt.
Proof.
  intros program body env contexts H;induction H;[reflexivity|].
  change (bind_execution (check_bound_launch_context a100_launch_limits (relu_shape program) x)
    (fun _=>check_pool (relu_settings program) (map (fun context=>
      {|thread_context:=context;thread_state:=initial_thread_control body env|}) l))=Returned tt).
  rewrite H,IHForall;reflexivity.
Qed.
Lemma relu_initial_thread_projection : forall program storage raw,
  map collective_thread (collective_threads (relu_initial program storage raw))=
    map (fun context=>{|thread_context:=context;thread_state:=initial_thread_control (relu_body program) relu_environment|})
      (relu_contexts program).
Proof. intros;unfold relu_initial;cbn [collective_threads];rewrite map_map;reflexivity. Qed.
Lemma relu_initial_pool_checked : forall program,
  check_pool (relu_settings program) (map collective_thread (collective_threads (relu_initial program relu_default_storage (fun _=>0))))=Returned tt.
Proof.
  intros;unfold relu_initial;cbn [collective_threads];rewrite map_map.
  apply relu_check_pool_from_contexts;apply Forall_forall;intros context Hin.
  destruct (relu_contexts_member _ _ Hin) as [block [thread [E [Hb Ht]]]];subst context.
  apply relu_context_checked;assumption.
Qed.
Lemma relu_initial_owners : forall program storage raw,
  collective_owners (collective_threads (relu_initial program storage raw))=
    relu_rectangle_owners (Z.to_nat (relu_grid program)) (Z.to_nat (relu_threads program)).
Proof.
  intros;unfold collective_owners,pool_owners,relu_initial;cbn [collective_threads].
  rewrite !map_map;change (map physical_access_context (relu_contexts program)=
    relu_rectangle_owners (Z.to_nat (relu_grid program)) (Z.to_nat (relu_threads program)));apply relu_context_owners.
Qed.
Lemma relu_initial_grid_checked : forall program storage raw,
  full_gridb (relu_shape program) (collective_owners (collective_threads (relu_initial program storage raw)))=true.
Proof.
  intros;rewrite relu_initial_owners;apply relu_rectangle_full_grid.
  - change (relu_grid program*1*1=Z.of_nat (Z.to_nat (relu_grid program)));rewrite !Z.mul_1_r,Z2Nat.id by (pose proof (relu_grid_positive program);lia);reflexivity.
  - change (relu_threads program*1*1=Z.of_nat (Z.to_nat (relu_threads program)));rewrite !Z.mul_1_r,Z2Nat.id by (pose proof (relu_threads_positive program);lia);reflexivity.
  - apply Nat2Z.inj_lt;rewrite Z2Nat.id by (pose proof (relu_grid_positive program);lia);cbn;apply relu_grid_positive.
Qed.
Lemma relu_initial_blocks_checked : forall program storage raw,
  full_blocksb (relu_shape program) (collective_owners (collective_threads (relu_initial program storage raw)))=true.
Proof.
  intros;rewrite relu_initial_owners;apply relu_rectangle_full_blocks.
  change (relu_threads program*1*1=Z.of_nat (Z.to_nat (relu_threads program)));rewrite !Z.mul_1_r,Z2Nat.id by (pose proof (relu_threads_positive program);lia);reflexivity.
Qed.
Lemma relu_initial_owners_distinct : forall program storage raw,
  owners_distinctb (collective_owners (collective_threads (relu_initial program storage raw)))=true.
Proof. intros;rewrite relu_initial_owners;apply relu_rectangle_distinct. Qed.

Lemma relu_arguments_attached : attach_arguments relu_parameters relu_values=Returned relu_arguments.
Proof. reflexivity. Qed.
Lemma relu_finite_memory_admitted : forall storage raw,
  relu_storage_header_valid storage -> check_finite_memory a100_byte_memory_config (relu_entries storage raw)=true.
Proof.
  intros storage raw Hstorage.
  unfold check_finite_memory,check_canonical_bindings,mapping_ids,mapping_validb,mapping_alignmentb,mapping_pair_disjointb.
  cbn -[Z.leb Z.ltb Z.eqb Z.add Z.mul Z.sub Z.modulo relu_input_base relu_output_base
    relu_output_size relu_output_initial_cells relu_count relu_input_cells].
  rewrite !Z.sub_diag.
  rewrite !Bool.andb_true_iff,!Bool.orb_true_iff,!Z.leb_le,!Z.ltb_lt.
  repeat rewrite Z.mod_0_l by lia.
  rewrite !Z.eqb_eq,!allocation_validb_spec;unfold allocation_valid.
  cbn [relu_input_allocation relu_output_allocation allocation_base allocation_size allocation_domain a100_byte_memory_config address_capacity].
  unfold relu_storage_header_valid in Hstorage;unfold relu_count in *;intuition lia.
Qed.
Lemma relu_arguments_admitted : forall storage raw,
  relu_storage_header_valid storage -> check_arguments Index64 a100_byte_memory_config (relu_memory storage raw) relu_arguments=true.
Proof.
  intros storage raw Hstorage.
  assert (Ei:allocation_validb a100_byte_memory_config (relu_input_allocation storage raw)=true).
  { apply allocation_validb_spec;change (0<=relu_input_base storage /\ 0<=4*relu_count /\
      relu_input_base storage+4*relu_count<=18446744073709551616).
    unfold relu_storage_header_valid in Hstorage;unfold relu_count in *;intuition lia. }
  assert (Eo:allocation_validb a100_byte_memory_config (relu_output_allocation storage)=true).
  { apply allocation_validb_spec;change (0<=relu_output_base storage /\ 0<=relu_output_size storage /\
      relu_output_base storage+relu_output_size storage<=18446744073709551616).
    unfold relu_storage_header_valid in Hstorage;unfold relu_count in *;intuition lia. }
  assert (Edi:descriptor_allocation_check Index64 (relu_input_allocation storage raw) (relu_view 0)=true) by reflexivity.
  assert (Edo:descriptor_allocation_check Index64 (relu_output_allocation storage) (relu_view 1)=true).
  { change ((4*relu_count<=?relu_output_size storage)=true);apply Z.leb_le;
      unfold relu_storage_header_valid in Hstorage;tauto. }
  unfold check_arguments,check_argument,check_global_memref_argument,returned_unitb,cast_acceptsb,admit_descriptor.
  cbn -[allocation_validb descriptor_allocation_check].
  rewrite Ei,Eo,Edi,Edo;reflexivity.
Qed.
Lemma relu_empty_attributed_participants : forall contexts arguments,
  attributed_participants contexts arguments [] []=Returned (uniform_participants contexts arguments).
Proof.
  induction contexts;intros arguments;cbn [attributed_participants bind_attributions bind_execution uniform_participants];
    [reflexivity|rewrite IHcontexts;reflexivity].
Qed.
Lemma relu_empty_attribution_coverage : forall contexts,
  check_attribution_coverage Index64 a100_byte_memory_config [] [] (invocation_owners contexts)=true.
Proof.
  intros;unfold check_attribution_coverage,check_instance_coverage;cbn;rewrite Bool.andb_true_r;
    apply forallb_forall;intros;reflexivity.
Qed.
Lemma relu_full_launch_initialized : forall program storage raw,
  initialize_full_launch (relu_settings program) a100_barrier_capabilities (relu_body program)
    (uniform_participants (relu_contexts program) relu_arguments) (relu_memory storage raw)=Returned (relu_initial program storage raw).
Proof.
  intros program storage raw.
  pose proof (relu_initial_pool_checked program) as Ep.
  pose proof (relu_initial_owners_distinct program storage raw) as Eo.
  pose proof (relu_initial_blocks_checked program storage raw) as Eb.
  pose proof (relu_initial_grid_checked program storage raw) as Eg.
  destruct (relu_body_barriers program) as [Ebarrier Eunique].
  unfold initialize_full_launch,initialize_barriers;rewrite Ebarrier,Eunique;cbn [a100_barrier_capabilities barrier_capabilities_check andb].
  unfold uniform_participants;rewrite map_map.
  assert (Ei:initialize_interleaving (relu_settings program) (map (fun context=>
      {|seed_context:=context;seed_body:=relu_body program;seed_environment:=relu_environment|}) (relu_contexts program))
      (relu_memory storage raw)=Returned {|machine_settings:=relu_settings program;
        machine_threads:=map (fun context=>{|thread_context:=context;thread_state:=initial_thread_control (relu_body program) relu_environment|})
          (relu_contexts program);machine_memory:=relu_memory storage raw|}).
  { unfold initialize_interleaving;cbn [relu_settings settings_limits settings_shape];rewrite relu_launch_checked.
    cbn [bind_execution];rewrite map_map.
    rewrite relu_initial_thread_projection in Ep.
    change (check_pool (relu_settings program) (map (fun context=>{|thread_context:=context;
      thread_state:=initial_thread_control (relu_body program) relu_environment|}) (relu_contexts program))=Returned tt) in Ep.
    change (bind_execution (check_pool (relu_settings program) (map (fun context=>{|thread_context:=context;
      thread_state:=initial_thread_control (relu_body program) relu_environment|}) (relu_contexts program)))
      (fun _=>if owners_distinctb (pool_owners (map (fun context=>{|thread_context:=context;
        thread_state:=initial_thread_control (relu_body program) relu_environment|}) (relu_contexts program)))
        then Returned {|machine_settings:=relu_settings program;machine_threads:=map (fun context=>{|thread_context:=context;
          thread_state:=initial_thread_control (relu_body program) relu_environment|}) (relu_contexts program);machine_memory:=relu_memory storage raw|}
        else Unsupported "duplicate physical participant")=Returned {|machine_settings:=relu_settings program;
          machine_threads:=map (fun context=>{|thread_context:=context;thread_state:=initial_thread_control (relu_body program) relu_environment|})
          (relu_contexts program);machine_memory:=relu_memory storage raw|}).
    rewrite Ep;cbn [bind_execution].
    unfold collective_owners in Eo;rewrite relu_initial_thread_projection in Eo.
    change (owners_distinctb (pool_owners (map (fun context=>{|thread_context:=context;
      thread_state:=initial_thread_control (relu_body program) relu_environment|}) (relu_contexts program)))=true) in Eo.
    rewrite Eo;reflexivity. }
  change (bind_execution (bind_execution (initialize_interleaving (relu_settings program) (map (fun context=>
      {|seed_context:=context;seed_body:=relu_body program;seed_environment:=relu_environment|}) (relu_contexts program))
      (relu_memory storage raw)) (fun initial=>if full_blocksb (relu_shape program) (pool_owners (machine_threads initial)) then
        Returned {|collective_settings:=relu_settings program;collective_capabilities:=a100_barrier_capabilities;
          collective_threads:=map start_collective (machine_threads initial);collective_memory:=relu_memory storage raw;collective_publications:=[]|}
      else Unsupported "incomplete block participants"))
    (fun state=>if full_gridb (settings_shape (collective_settings state)) (collective_owners (collective_threads state))
      then Returned state else Unsupported "incomplete launched grid")=Returned (relu_initial program storage raw)).
  rewrite Ei;cbn [bind_execution machine_threads].
  unfold collective_owners in Eb;rewrite relu_initial_thread_projection in Eb.
  change (full_blocksb (relu_shape program) (pool_owners (map (fun context=>{|thread_context:=context;
    thread_state:=initial_thread_control (relu_body program) relu_environment|}) (relu_contexts program)))=true) in Eb.
  rewrite Eb;cbn [bind_execution];rewrite map_map.
  change ((if full_gridb (relu_shape program) (collective_owners (collective_threads (relu_initial program storage raw)))
      then Returned (relu_initial program storage raw) else Unsupported "incomplete launched grid")=Returned (relu_initial program storage raw)).
  rewrite Eg;reflexivity.
Qed.
Theorem relu_attributed_invocation_initialized : forall program storage raw,
  relu_storage_header_valid storage -> initialize_attributed_invocation (relu_settings program) a100_barrier_capabilities (relu_body program)
    (relu_contexts program) relu_parameters relu_values (relu_entries storage raw) [] []=Returned (relu_initial program storage raw).
Proof.
  intros program storage raw Hstorage;unfold initialize_attributed_invocation;cbn [relu_settings settings_limits settings_memory a100_launch_limits launch_index_width].
  assert (Ec:caller_globalsb (relu_entries storage raw)=true) by reflexivity.
  assert (Es:check_scratch_extension a100_byte_memory_config (relu_entries storage raw) (invocation_reservations [])=true).
  { unfold check_scratch_extension,invocation_reservations,extended_entries;cbn [map];rewrite app_nil_r;apply relu_finite_memory_admitted;exact Hstorage. }
  rewrite Ec,(relu_finite_memory_admitted storage raw Hstorage),Es,relu_empty_attribution_coverage;cbn [andb].
  rewrite relu_arguments_attached;cbn [bind_execution].
  assert (Ea:check_arguments Index64 a100_byte_memory_config (listed_memory (relu_entries storage raw)) relu_arguments=true)
    by (apply relu_arguments_admitted;exact Hstorage).
  rewrite Ea,relu_empty_attributed_participants;cbn [bind_execution].
  unfold invocation_entries,invocation_reservations,extended_entries;cbn [map];rewrite app_nil_r;apply relu_full_launch_initialized.
Qed.
Theorem relu_initial_valid : forall program storage raw,collective_valid (relu_initial program storage raw).
Proof.
  intros;pose proof (relu_full_launch_initialized program storage raw) as H.
  exact (proj1 (initialize_full_launch_sound _ _ _ _ _ _ H)).
Qed.
Theorem relu_initial_complete : forall program storage raw,launch_pool_complete (relu_initial program storage raw).
Proof. intros;eapply initialize_full_launch_sound;apply relu_full_launch_initialized. Qed.

Lemma relu_entry_environment_checked :
  check_entry_environment Index64 (map fst relu_parameters) (map snd relu_parameters) relu_environment=true.
Proof. reflexivity. Qed.
Lemma relu_initial_bindings_checked : forall program storage raw kernel,
  decoded_argument_ids (decoded_function_region kernel)=map fst relu_parameters ->
  decoded_argument_types (decoded_function_region kernel)=map snd relu_parameters ->
  initial_bindings_check Index64 kernel (relu_initial program storage raw)=true.
Proof.
  intros program storage raw kernel Ei Et;unfold initial_bindings_check;apply forallb_forall;intros thread Hin.
  change (In thread (map (fun context=>single_thread context
    (initial_thread_control (relu_body program) relu_environment)) (relu_contexts program))) in Hin.
  apply in_map_iff in Hin as [context [E Hin]];subst thread.
  unfold initial_thread_binding_check;cbn [single_thread collective_thread thread_state initial_thread_control].
  rewrite Ei,Et;apply relu_entry_environment_checked.
Qed.

Definition relu_invocation_input program storage raw : normalized_invocation_input :=
  {|input_shape:=relu_shape program;input_contexts:=relu_contexts program;input_values:=relu_values;
    input_caller:=relu_entries storage raw;input_instances:=[]|}.
Lemma relu_target_program_checked : forall device program,
  check_target_program (a100_floating_default_target device) (relu_body program) relu_parameters []=true.
Proof. intros device [block items];destruct block,items;reflexivity. Qed.
Theorem relu_invocation_prepared : forall device program storage raw digest receipt,
  relu_storage_header_valid storage ->
  check_target_request (a100_floating_default_target device) (relu_shape program) [] 0 "relu" digest receipt=true ->
  exists prepared,prepare_normalized_invocation (a100_floating_default_target device) (relu_module program) relu_selector
    (relu_invocation_input program storage raw) 0 digest receipt=Returned prepared /\
    prepared_initial prepared=relu_initial program storage raw.
Proof.
  intros device program storage raw digest receipt Hstorage Htarget.
  destruct (relu_normalized_selection program) as [module [kernel [Em [Ek [Ebody [Eparams [Eattrs [Ename [Elaunch [Eids Etypes]]]]]]]]]].
  unfold prepare_normalized_invocation.
  cbn [a100_floating_default_target selected_contract a100_floating_baseline_contract baseline_launch a100_launch_limits launch_index_width].
  rewrite Em,Ek;cbn [relu_invocation_input input_shape input_contexts input_values input_caller input_instances].
  rewrite Elaunch,Eattrs,Ename,Htarget,Ebody,Eparams,relu_target_program_checked;cbn [andb].
  change (exists prepared,bind_execution (initialize_attributed_invocation (relu_settings program) a100_barrier_capabilities
      (relu_body program) (relu_contexts program) relu_parameters relu_values (relu_entries storage raw) [] [])
    (fun initial=>if initial_bindings_check Index64 kernel initial then Returned
      {|prepared_module:=module;prepared_kernel:=kernel;prepared_initial:=initial|} else Unsupported "runtime entry signature")=Returned prepared /\
    prepared_initial prepared=relu_initial program storage raw).
  rewrite relu_attributed_invocation_initialized by exact Hstorage;cbn [bind_execution].
  rewrite (relu_initial_bindings_checked _ _ _ _ Eids Etypes);eexists;split;reflexivity.
Qed.
