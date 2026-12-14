(** * Canonical local stages for the complete fixed-shape ReLU program. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingValue FloatingOps StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence
  FixedViews RankedLayout PhaseAdmission FloatingExecution AccessEvents KernelArguments Trace.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Policies.kernelbench_relu Require Import Program Specification Plans Model Initialization ScalarExecution Execution AccessShape.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition relu_item_index program (block thread item:nat) : Z :=
  Z.of_nat block*(relu_threads program*relu_items_count program)+Z.of_nat thread+
    Z.of_nat item*relu_threads program.
Definition relu_index_binding value := ScalarBinding (Bits Index value).
Definition relu_item_stage_results program raw block thread (item:nat) : list (option (nat*runtime_binding)) :=
  [Some (relu_item_id item 0,relu_index_binding (Z.of_nat item*relu_threads program));
   Some (relu_item_id item 1,relu_index_binding (relu_item_index program block thread item));
   Some (relu_item_id item 2,FloatingBinding (FloatBits Binary32 (raw (relu_item_index program block thread item))));
   Some (relu_item_id item 3,ScalarBinding (Bits (Integer W1)
     (if relu_nonpositive (raw (relu_item_index program block thread item)) then 1 else 0)));
   Some (relu_item_id item 4,FloatingBinding (FloatBits Binary32 (relu_raw (raw (relu_item_index program block thread item)))));
   None].
Definition relu_control_results program raw block thread : list (option (nat*runtime_binding)) :=
  [Some (2%nat,relu_index_binding (Z.of_nat block));Some (3%nat,relu_index_binding (Z.of_nat thread));
   Some (4%nat,relu_index_binding (relu_threads program*relu_items_count program));
   Some (5%nat,relu_index_binding (Z.of_nat block*(relu_threads program*relu_items_count program)));
   Some (6%nat,relu_index_binding (Z.of_nat block*(relu_threads program*relu_items_count program)+Z.of_nat thread));
   Some (7%nat,FloatingBinding (FloatBits Binary32 0))] ++
    flat_map (relu_item_stage_results program raw block thread) (seq 0 (relu_items_nat program)).
Definition relu_apply_stage_result env result :=
  match result with Some (id,value)=>replace_runtime_result env id value | None=>env end.
Definition relu_stage_environment program raw block thread stage :=
  fold_left relu_apply_stage_result (firstn stage (relu_control_results program raw block thread)) relu_environment.
Definition relu_stage_limit program := S (List.length (relu_instructions program)).
Definition relu_stage_control program raw block thread stage :=
  if Nat.ltb stage (relu_stage_limit program) then
    ThreadRunning ReturnExit [] (relu_region (skipn stage (relu_instructions program)))
      (relu_stage_environment program raw block thread stage) FinishThread
  else ThreadFinished.

Lemma relu_item_index_plan : forall program block thread item,
  relu_item_index program block thread item=
    relu_index (relu_threads program) (relu_items_count program) (Z.of_nat block) (Z.of_nat thread) (Z.of_nat item).
Proof. intros;unfold relu_item_index,relu_index,relu_tile_width;ring. Qed.
Lemma relu_item_index_bounds : forall program block thread item,
  Z.of_nat block<relu_grid program -> Z.of_nat thread<relu_threads program ->
  (item<relu_items_nat program)%nat -> 0<=relu_item_index program block thread item<relu_count.
Proof.
  intros program block thread item Hb Ht Hi.
  assert (Hj:Z.of_nat item<relu_items_count program) by (unfold relu_items_count;apply Nat2Z.inj_lt;exact Hi).
  pose proof (relu_threads_positive program) as HB;pose proof (relu_items_positive program) as HE.
  rewrite relu_item_index_plan.
  pose proof (relu_index_bounds (relu_threads program) (relu_items_count program) (Z.of_nat block) (Z.of_nat thread) (Z.of_nat item)) as H.
  assert (Hcoordinates:relu_coordinates_valid (relu_threads program) (relu_items_count program)
      (Z.of_nat block) (Z.of_nat thread) (Z.of_nat item)).
  { unfold relu_coordinates_valid;repeat split;lia. }
  specialize (H Hcoordinates);pose proof (relu_grid_exact program);unfold relu_tile_width in *;nia.
Qed.

Definition relu_access_shape program storage block thread event : Prop := exists item,
  (item<relu_items_nat program)%nat /\
  event_owner event=physical_access_context (relu_context program block thread) /\
  event_width event=Store32 /\ event_offset event=4*relu_item_index program block thread item /\
  event_domain event=GlobalDomain /\
  ((event_mode event=ReadAccess /\ event_allocation event=0%nat /\ event_base event=relu_input_base storage) \/
   (event_mode event=WriteAccess /\ event_allocation event=1%nat /\ event_base event=relu_output_base storage)).

Definition relu_stage_memory program raw block thread stage memory :=
  match nth_error (relu_instructions program) stage with
  | Some (StoreInstruction _ _ _)=>
      let item:=((stage-11)/6)%nat in
      relu_store_memory memory (relu_item_index program block thread item)
        (relu_raw (raw (relu_item_index program block thread item)))
  | _=>memory end.
Lemma relu_item_offset_bounds : forall program item,
  (item<relu_items_nat program)%nat -> 0<=Z.of_nat item*relu_threads program<=relu_count.
Proof.
  intros program item Hitem.
  pose proof (relu_configuration_dimensions program) as [HB [HE [HG Hcount]]].
  assert (HitemZ:Z.of_nat item<relu_items_count program) by (unfold relu_items_count;apply Nat2Z.inj_lt;exact Hitem).
  unfold relu_program_tile in Hcount;unfold relu_count in *;nia.
Qed.
Lemma relu_control_results_length : forall program raw block thread,
  List.length (relu_control_results program raw block thread)=List.length (relu_instructions program).
Proof. intros [block items] raw b t;destruct block,items;reflexivity. Qed.
Lemma relu_stage_initial : forall program raw block thread,
  relu_stage_control program raw block thread 0=initial_thread_control (relu_body program) relu_environment.
Proof.
  intros;unfold relu_stage_control,relu_stage_limit;cbn [Nat.ltb];
    unfold relu_stage_environment;cbn [firstn fold_left skipn];reflexivity.
Qed.
Lemma relu_stage_finished : forall program raw block thread stage,
  (stage<=relu_stage_limit program)%nat ->
  (relu_stage_control program raw block thread stage=ThreadFinished <-> stage=relu_stage_limit program).
Proof.
  intros program raw block thread stage Hbound;unfold relu_stage_control.
  destruct (Nat.ltb stage (relu_stage_limit program)) eqn:E.
  - apply Nat.ltb_lt in E;split;[discriminate|intro H;lia].
  - apply Nat.ltb_ge in E;split;[intro;lia|intro;reflexivity].
Qed.
Lemma relu_firstn_successor : forall A (values:list A) stage value,
  nth_error values stage=Some value -> firstn (S stage) values=firstn stage values++[value].
Proof.
  intros A values;induction values as [|head rest IH];intros [|stage] value E;cbn in *;try discriminate.
  - inversion E;reflexivity.
  - rewrite (IH _ _ E);reflexivity.
Qed.
Lemma relu_stage_environment_successor : forall program raw block thread stage result,
  nth_error (relu_control_results program raw block thread) stage=Some result ->
  relu_stage_environment program raw block thread (S stage)=
    relu_apply_stage_result (relu_stage_environment program raw block thread stage) result.
Proof.
  intros;unfold relu_stage_environment;rewrite relu_firstn_successor with (value:=result) by exact H.
  rewrite fold_left_app;reflexivity.
Qed.
Lemma relu_replace_result_views : forall P env id value,
  environment_views P env -> binding_views P value -> environment_views P (replace_runtime_result env id value).
Proof.
  intros P env id value Henv Hvalue other binding E;unfold replace_runtime_result in E.
  destruct (Nat.eqb other id);[inversion E;subst;exact Hvalue|eapply Henv;exact E].
Qed.
Lemma relu_fold_results_views : forall P results env,
  Forall (fun result=>match result with Some (_,value)=>binding_views P value|None=>True end) results ->
  environment_views P env -> environment_views P (fold_left relu_apply_stage_result results env).
Proof.
  intros P results env H;revert env;induction H;intros env Henv;[exact Henv|].
  cbn [fold_left];apply IHForall;destruct x as [[id value]|];[apply relu_replace_result_views;assumption|exact Henv].
Qed.
Lemma relu_control_result_views : forall P program raw block thread,
  Forall (fun result=>match result with Some (_,value)=>binding_views P value|None=>True end)
    (relu_control_results program raw block thread).
Proof.
  intros P [block items] raw b t;destruct block,items;
    cbn [relu_control_results relu_item_stage_results relu_items_nat relu_item_count program_items flat_map seq
      app relu_index_binding binding_views];repeat constructor.
Qed.
Lemma relu_environment_views : environment_views descriptor_injective relu_environment.
Proof.
  intros id binding E;rewrite relu_environment_lookup in E;destruct id as [|[|id]];try discriminate;
    inversion E;subst binding;unfold binding_views;apply identity_descriptor_injective;split;reflexivity.
Qed.
Lemma relu_forall_firstn : forall A (P:A->Prop) values stage,
  Forall P values -> Forall P (firstn stage values).
Proof.
  intros A P values stage;revert values;induction stage;intros values H;[constructor|].
  destruct values as [|head rest];[constructor|];inversion H;cbn;constructor;[assumption|apply IHstage;assumption].
Qed.
Lemma relu_forall_skipn : forall A (P:A->Prop) values stage,
  Forall P values -> Forall P (skipn stage values).
Proof.
  intros A P values stage;revert values;induction stage;intros values H;[exact H|].
  destruct values as [|head rest];[constructor|];inversion H;cbn;apply IHstage;assumption.
Qed.
Lemma relu_stage_environment_views : forall program raw block thread stage,
  environment_views descriptor_injective (relu_stage_environment program raw block thread stage).
Proof.
  intros;unfold relu_stage_environment;apply relu_fold_results_views;
    [apply relu_forall_firstn;apply relu_control_result_views|apply relu_environment_views].
Qed.
Lemma relu_region_fixed_views : forall instructions,
  Forall (fun instruction=>fixed_views_instruction instruction=true) instructions ->
  fixed_views_region (relu_region instructions)=true.
Proof.
  intros instructions H;induction H;cbn [relu_region fold_right fixed_views_region];[reflexivity|].
  unfold relu_region in IHForall;rewrite H,IHForall;reflexivity.
Qed.
Lemma relu_instructions_fixed_views : forall program,
  Forall (fun instruction=>fixed_views_instruction instruction=true) (relu_instructions program).
Proof.
  intros [block items];destruct block,items;
    cbn [relu_instructions relu_item_instructions relu_items_nat relu_item_count program_items flat_map seq app fixed_views_instruction];
    repeat constructor.
Qed.
Lemma relu_stage_control_views : forall program raw block thread stage,
  control_views descriptor_injective (relu_stage_control program raw block thread stage).
Proof.
  intros;unfold relu_stage_control;destruct (Nat.ltb stage (relu_stage_limit program));[|exact I].
  split;[apply relu_region_fixed_views;apply relu_forall_skipn;apply relu_instructions_fixed_views|].
  split;[apply relu_stage_environment_views|exact I].
Qed.
Definition relu_instruction_nonarithmetic instruction := match instruction with
  FloatingInstruction _ operation _=>floating_operation_arithmetic operation=false | _=>True end.
Lemma relu_instructions_nonarithmetic : forall program,
  Forall relu_instruction_nonarithmetic (relu_instructions program).
Proof.
  intros [block items];destruct block,items;
    cbn [relu_instructions relu_item_instructions relu_items_nat relu_item_count program_items flat_map seq app
      relu_instruction_nonarithmetic floating_operation_arithmetic];repeat constructor.
Qed.
Lemma relu_region_head_member : forall instructions instruction following,
  relu_region instructions=RegionDo instruction following -> In instruction instructions.
Proof. intros [|head rest] instruction following E;[discriminate|inversion E;left;reflexivity]. Qed.
Lemma relu_stage_control_nonarithmetic : forall program raw block thread stage expected returns id operation operands following env continuation,
  relu_stage_control program raw block thread stage=
    ThreadRunning expected returns (RegionDo (FloatingInstruction id operation operands) following) env continuation ->
  floating_operation_arithmetic operation=false.
Proof.
  intros program raw block thread stage expected returns id operation operands following env continuation E.
  unfold relu_stage_control in E;destruct (Nat.ltb stage (relu_stage_limit program));[|discriminate].
  assert (Eregion:relu_region (skipn stage (relu_instructions program))=
    RegionDo (FloatingInstruction id operation operands) following) by (injection E;intros;assumption).
  pose proof (relu_forall_skipn _ relu_instruction_nonarithmetic (relu_instructions program) stage
    (relu_instructions_nonarithmetic program)) as Hnon.
  apply Forall_forall with (x:=FloatingInstruction id operation operands) in Hnon;
    [exact Hnon|eapply relu_region_head_member;exact Eregion].
Qed.

Lemma relu_stage_store_classification : forall program stage view value indices,
  nth_error (relu_instructions program) stage=Some (StoreInstruction view value indices) ->
  exists item,(item<relu_items_nat program)%nat /\ stage=(11+6*item)%nat.
Proof.
  intros [block items] stage view value indices E;destruct items;
    do 55 (try (destruct stage as [|stage]));
    cbn [relu_instructions relu_item_instructions relu_items_nat relu_item_count program_items
      flat_map seq app nth_error relu_item_id] in E;try discriminate.
  all: match goal with |- exists item, _ /\ ?st=(11+6*item)%nat =>
    let j:=eval compute in ((st-11)/6)%nat in exists j end.
  all: split;[cbn;lia|reflexivity].
Qed.
Lemma relu_stage_store_memory : forall program raw block thread stage memory item,
  (item<relu_items_nat program)%nat -> stage=(11+6*item)%nat ->
  relu_stage_memory program raw block thread stage memory=
    relu_store_memory memory (relu_item_index program block thread item)
      (relu_raw (raw (relu_item_index program block thread item))).
Proof.
  intros [block items] raw b t stage memory item Hitem E;subst stage;destruct items;
    do 8 (try (destruct item as [|item]));cbn [relu_items_nat relu_item_count program_items] in Hitem;try lia.
  all: reflexivity.
Qed.
Lemma relu_stage_nonstore_memory : forall program raw block thread stage memory,
  (forall item,(item<relu_items_nat program)%nat -> stage<>(11+6*item)%nat) ->
  relu_stage_memory program raw block thread stage memory=memory.
Proof.
  intros program raw block thread stage memory H;unfold relu_stage_memory.
  destruct (nth_error (relu_instructions program) stage) as [instruction|] eqn:E;[|reflexivity].
  destruct instruction;try reflexivity.
  destruct (relu_stage_store_classification _ _ _ _ _ E) as [item [Hi Estage]].
  exfalso;apply (H item Hi);exact Estage.
Qed.
Lemma relu_stage_memory_state : forall program storage raw block thread stage memory,
  relu_model_state storage raw memory -> relu_model_state storage raw (relu_stage_memory program raw block thread stage memory).
Proof.
  intros;unfold relu_stage_memory;destruct (nth_error (relu_instructions program) stage) as [instruction|];[|exact H].
  destruct instruction;try exact H;apply relu_store_state;exact H.
Qed.

Lemma relu_thread_scalar_bounds : forall program block thread,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  0<=Z.of_nat block<=relu_count /\ 0<=Z.of_nat thread<=relu_count /\
  0<=relu_threads program*relu_items_count program<=relu_count /\
  0<=Z.of_nat block*(relu_threads program*relu_items_count program)<=relu_count /\
  0<=Z.of_nat block*(relu_threads program*relu_items_count program)+Z.of_nat thread<=relu_count.
Proof.
  intros program block thread Hb Ht.
  pose proof (relu_configuration_dimensions program) as [HB [HE [HG Hcount]]].
  assert (Hi0:0<=relu_item_index program block thread 0<relu_count).
  { apply relu_item_index_bounds;try lia.
    apply Nat2Z.inj_lt;change (0<relu_items_count program);lia. }
  unfold relu_item_index in Hi0;rewrite Nat2Z.inj_0,Z.mul_0_l,Z.add_0_r in Hi0.
  unfold relu_count in *;repeat split;nia.
Qed.
Lemma relu_base_mul_eval : forall program block thread,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  eval_scalar Index64 (relu_binary Mul)
    [Bits Index (Z.of_nat block);Bits Index (relu_threads program*relu_items_count program)]=
    Returned (Bits Index (Z.of_nat block*(relu_threads program*relu_items_count program))).
Proof.
  intros program block thread Hb Ht.
  destruct (relu_thread_scalar_bounds program block thread Hb Ht) as [Hblock [Hthread [Htile [Hbase Hglobal]]]].
  apply relu_index_mul_eval;lia.
Qed.
Lemma relu_base_add_eval : forall program block thread,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  eval_scalar Index64 (relu_binary Add)
    [Bits Index (Z.of_nat block*(relu_threads program*relu_items_count program));Bits Index (Z.of_nat thread)]=
    Returned (Bits Index (Z.of_nat block*(relu_threads program*relu_items_count program)+Z.of_nat thread)).
Proof.
  intros program block thread Hb Ht.
  destruct (relu_thread_scalar_bounds program block thread Hb Ht) as [Hblock [Hthread [Htile [Hbase Hglobal]]]].
  apply relu_index_add_eval;lia.
Qed.
Lemma relu_item_add_eval : forall program block thread item,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  (item<relu_items_nat program)%nat ->
  eval_scalar Index64 (relu_binary Add)
    [Bits Index (Z.of_nat block*(relu_threads program*relu_items_count program)+Z.of_nat thread);
     Bits Index (Z.of_nat item*relu_threads program)]=
    Returned (Bits Index (relu_item_index program block thread item)).
Proof.
  intros program block thread item Hb Ht Hitem.
  destruct (relu_thread_scalar_bounds program block thread Hb Ht) as [Hblock [Hthread [Htile [Hbase Hglobal]]]].
  pose proof (relu_item_offset_bounds program item Hitem) as Hoffset.
  pose proof (relu_item_index_bounds program block thread item ltac:(lia) ltac:(lia) Hitem) as Hindex.
  unfold relu_item_index in *;apply relu_index_add_eval;lia.
Qed.
Lemma relu_float_zero_eval : eval_floating Index64 (FloatConstant Binary32 0) []=Returned (FloatingBinding (FloatBits Binary32 0)).
Proof. reflexivity. Qed.
Ltac relu_reduce_stage :=
  cbn [relu_stage_control relu_stage_limit relu_stage_environment relu_control_results
    relu_item_stage_results relu_apply_stage_result relu_region relu_instructions relu_item_instructions
    relu_items_nat relu_item_count program_items firstn skipn fold_left fold_right flat_map seq app
    Nat.ltb Nat.leb List.length relu_item_id relu_stage_memory nth_error Nat.sub Nat.div Nat.divmod fst Nat.add Nat.mul].
Theorem relu_control_step : forall program storage raw block thread stage memory,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  relu_storage_header_valid storage -> relu_raw_input_valid raw -> relu_model_state storage raw memory ->
  (stage<relu_stage_limit program)%nat ->
  step_thread Index64 a100_byte_memory_config
    (PhysicalContext a100_launch_limits (relu_context program block thread))
    (relu_stage_control program raw block thread stage) memory=
  Returned (relu_stage_control program raw block thread (S stage),
    relu_stage_memory program raw block thread stage memory).
Proof.
  intros program storage raw block thread stage memory Hb Ht Hstorage Hraw Hmemory Hstage.
  pose proof (relu_execution_context program block thread Hb Ht) as Econtext.
  assert (Hindex:forall item,(item<relu_items_nat program)%nat ->
    0<=relu_item_index program block thread item<relu_count).
  { intros;apply relu_item_index_bounds;lia. }
  unfold relu_stage_limit in Hstage;rewrite relu_instructions_length in Hstage.
  destruct program as [block_size items];destruct block_size,items;cbn [relu_items_nat relu_item_count program_items] in Hstage;
    do 55 (try (destruct stage as [|stage]));
    try lia.
  all: relu_reduce_stage.
  all: unfold step_thread;rewrite Econtext;cbn [bind_execution exit_eqb lookup_bindings runtime_arguments_check resume_continuation].
  all: try reflexivity.
  all: unfold eval_instruction_in_context;rewrite Econtext;cbn [bind_execution].
  all: cbv beta iota zeta delta [lookup_scalars lookup_bindings lookup_runtime_view lookup_binding replace_runtime_result
    relu_environment relu_arguments relu_values argument_identity argument_binding argument_environment lookup_argument relu_index_binding relu_item_id Nat.eqb Nat.add Nat.mul bind_execution].
  all: floating_in_reduce.
  all: repeat first [rewrite relu_identity_block_eval by assumption
    | rewrite relu_identity_thread_eval by assumption
    | rewrite relu_float_zero_eval
    | rewrite relu_index_constant_eval by (vm_compute;repeat split;congruence)
    | rewrite relu_base_mul_eval with (thread:=thread) by assumption
    | rewrite relu_base_add_eval by assumption
    | rewrite relu_item_add_eval by (assumption || cbn;lia)
    | rewrite relu_load_value with (storage:=storage) (raw:=raw) by first [assumption | apply Hindex;cbn;lia]
    | rewrite relu_compare_eval by (apply Hraw;apply Hindex;cbn;lia)
    | rewrite relu_select_eval by (apply Hraw;apply Hindex;cbn;lia)
    | rewrite relu_store_value with (storage:=storage) (input:=raw) by first [assumption | apply relu_raw_valid;apply Hraw;apply Hindex;cbn;lia | apply Hindex;cbn;lia]
    | progress cbv beta iota zeta delta [bind_execution bind_fresh replace_runtime_result relu_environment relu_arguments relu_values argument_identity argument_binding argument_environment lookup_argument relu_item_id Nat.eqb Nat.add Nat.mul]].
  all: try reflexivity.
Qed.

Theorem relu_control_access : forall program storage raw block thread stage memory event,
  0<=Z.of_nat block<relu_grid program -> 0<=Z.of_nat thread<relu_threads program ->
  relu_storage_header_valid storage -> relu_raw_input_valid raw -> relu_model_state storage raw memory ->
  thread_access Index64 a100_byte_memory_config
    (PhysicalContext a100_launch_limits (relu_context program block thread))
    (relu_stage_control program raw block thread stage) memory=Returned (Some event) ->
  relu_access_shape program storage block thread event.
Proof.
  intros program storage raw block thread stage memory event Hb Ht Hstorage Hraw Hmemory Haccess.
  assert (Hindex:forall item,(item<relu_items_nat program)%nat ->
    0<=relu_item_index program block thread item<relu_count).
  { intros;apply relu_item_index_bounds;lia. }
  unfold relu_stage_control in Haccess.
  destruct (Nat.ltb stage (relu_stage_limit program)) eqn:Eactive;
    [apply Nat.ltb_lt in Eactive|discriminate].
  unfold relu_stage_limit in Eactive;rewrite relu_instructions_length in Eactive.
  destruct program as [block_size items];destruct block_size,items;
    cbn [relu_items_nat relu_item_count program_items] in Eactive;
    do 55 (try (destruct stage as [|stage]));try lia.
  all: cbv beta iota zeta delta [relu_stage_environment relu_control_results
    relu_item_stage_results relu_apply_stage_result relu_region relu_instructions relu_item_instructions
    relu_items_nat relu_item_count program_items firstn skipn fold_left fold_right flat_map seq app
    relu_item_id Nat.add Nat.mul thread_access lookup_runtime_view lookup_scalars lookup_binding
    replace_runtime_result relu_environment relu_arguments relu_values argument_identity argument_binding argument_environment lookup_argument lookup_bindings
    relu_index_binding Nat.eqb bind_execution execution_access_context] in Haccess.
  all: try discriminate.
  all: first [match type of Haccess with
      context[traced_runtime_memref_load ?iw ?cfg ?context ?mem ?view [Bits Index (relu_item_index ?p ?b ?t ?item)]] =>
      destruct (traced_runtime_memref_load iw cfg context mem view [Bits Index (relu_item_index p b t item)])
        as [[value observed]|reason| |reason|reason] eqn:Etrace;
      cbn [bind_execution] in Haccess;try discriminate;
      inversion Haccess;subst observed;
      pose proof (relu_traced_load_shape storage raw memory context (relu_item_index p b t item) value event
        Hmemory (Hindex item ltac:(cbn;lia)) Etrace) as Hshape;
      exists item;split;[cbn;lia|];destruct Hshape as [Ho [Hw [Hoffset [Hd [Hm [Ha Hb']]]]]];
      repeat split;try assumption;left;repeat split;assumption end
    | match type of Haccess with
      context[traced_runtime_memref_store ?iw ?cfg ?context ?mem ?view [Bits Index (relu_item_index ?p ?b ?t ?item)] ?value] =>
      destruct (traced_runtime_memref_store iw cfg context mem view [Bits Index (relu_item_index p b t item)] value)
        as [[next observed]|reason| |reason|reason] eqn:Etrace;
      cbn [bind_execution] in Haccess;try discriminate;
      inversion Haccess;subst observed;
      pose proof (relu_traced_store_shape storage raw memory context (relu_item_index p b t item) value next event
        Hmemory (Hindex item ltac:(cbn;lia)) Etrace) as Hshape;
      exists item;split;[cbn;lia|];destruct Hshape as [Ho [Hw [Hoffset [Hd [Hm [Ha Hb']]]]]];
      repeat split;try assumption;right;repeat split;assumption end].
Qed.
