(** * Internal single-block structured IR execution
    StaticStructured checks internal types and scopes; external AST correspondence is separate.
    Scalar and memref SSA bindings are fresh; region locals do not escape their region. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome Structured RuntimeStructured MixedOperands.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext.
From Kcert.Spec.target Require Import Launch Barrier.
Import ListNotations.
Open Scope string_scope.

From Kcert.Spec.ir Require Export RuntimeBinding.
From Kcert.Spec.ir Require Import RuntimeTypes FloatingOps RuntimeMemory.

Definition bind_fresh (env : runtime_environment) (id : nat) (value : runtime_binding)
    : execution_outcome runtime_environment :=
  match env id with
  | Some _ => Unsupported "SSA identifier already bound"
  | None => Returned (fun other => if Nat.eqb other id then Some value else env other)
  end.

Fixpoint bind_values (env : runtime_environment) (ids : list nat) (values : list scalar_value)
    : execution_outcome runtime_environment :=
  match ids, values with
  | [], [] => Returned env
  | id :: rest, v :: vs => bind_execution (bind_fresh env id (ScalarBinding v))
      (fun next => bind_values next rest vs)
  | _, _ => Unsupported "SSA result arity"
  end.

Fixpoint lookup_scalars (env : runtime_environment) (ids : list nat)
    : execution_outcome (list scalar_value) :=
  match ids with
  | [] => Returned []
  | id :: rest =>
      match env id with
      | Some (ScalarBinding v) => bind_execution (lookup_scalars env rest) (fun vs => Returned (v :: vs))
      | _ => Unsupported "missing or nonscalar SSA binding"
      end
  end.

Definition lookup_scalar (env : runtime_environment) (id : nat) : execution_outcome scalar_value :=
  match env id with Some (ScalarBinding v) => Returned v | _ => Unsupported "missing or nonscalar SSA binding" end.
Definition lookup_memref (env : runtime_environment) (id : nat) : execution_outcome memref_descriptor :=
  match env id with Some (MemrefBinding d) => Returned d | _ => Unsupported "missing or nonmemref SSA binding" end.

Definition lookup_binding (env:runtime_environment) id : execution_outcome runtime_binding :=
  match env id with
  | Some (ScalarBinding value)=>Returned (ScalarBinding value)
  | Some (FloatingBinding value)=>Returned (FloatingBinding value)
  | _=>Unsupported "missing or nonscalar SSA binding" end.

Fixpoint bind_runtime_values (env : runtime_environment) (ids : list nat) (values : list runtime_binding)
    : execution_outcome runtime_environment :=
  match ids,values with
  | [],[] => Returned env
  | id::rest,value::values => bind_execution (bind_fresh env id value) (fun next => bind_runtime_values next rest values)
  | _,_ => Unsupported "SSA result arity" end.
Fixpoint lookup_bindings (env : runtime_environment) (ids : list nat) : execution_outcome (list runtime_binding) :=
  match ids with [] => Returned [] | id::rest => match env id with
  | Some value => bind_execution (lookup_bindings env rest) (fun values => Returned (value::values))
  | None => Unsupported "missing SSA binding" end end.

Inductive region_exit := YieldExit | ReturnExit.
Definition exit_eqb (a b : region_exit) : bool :=
  match a, b with YieldExit, YieldExit | ReturnExit, ReturnExit => true | _, _ => false end.

(** View operations change descriptor metadata without accessing allocation cells. *)
Definition eval_view_cast iw env source ty : execution_outcome memref_descriptor :=
  bind_execution (lookup_memref env source) (fun descriptor => eval_memref_cast iw descriptor ty).
Definition eval_view_subview iw env source offsets sizes steps ty : execution_outcome memref_descriptor :=
  bind_execution (lookup_memref env source) (fun descriptor =>
    bind_execution (resolve_index_operands iw env offsets) (fun os =>
      bind_execution (resolve_index_operands iw env sizes) (fun ns =>
        bind_execution (resolve_index_operands iw env steps) (fun ss =>
          bind_execution (eval_memref_subview iw descriptor os ns ss) (fun result =>
            eval_memref_cast iw result ty))))).
Definition bind_view_result env identity (outcome : execution_outcome memref_descriptor) (memory : byte_memory) :=
  bind_execution outcome (fun descriptor =>
    bind_execution (bind_fresh env identity (MemrefBinding descriptor)) (fun next => Returned (next,memory))).

Definition bind_binding_result env identity (outcome:execution_outcome runtime_binding) (memory:byte_memory) :=
  bind_execution outcome (fun binding=>bind_execution (bind_fresh env identity binding) (fun next=>Returned (next,memory))).

Inductive structured_region :=
  | RegionEnd (kind : region_exit) (values : list nat)
  | RegionDo (instruction : structured_instruction) (next : structured_region)
with structured_instruction :=
  | ScalarInstruction (result : nat) (operation : scalar_operation) (operands : list nat)
  | LoadInstruction (result view : nat) (indices : list nat)
  | StoreInstruction (view value : nat) (indices : list nat)
  | DimInstruction (result view dimension : nat)
  | CastInstruction (result source : nat) (ty : memref_constraints)
  | SubViewInstruction (result source : nat) (offsets sizes steps : list index_operand) (ty : memref_constraints)
  | GpuIdentityInstruction (result : nat) (operation : gpu_identity_operation) (operands : list nat)
  | BarrierInstruction (operation : barrier_operation) (operands : list nat)
  | IfInstruction (condition : nat) (results : list nat) (types : list runtime_type)
      (yes no : structured_region)
  | ForInstruction (lower upper step induction : nat) (arguments initial results : list nat)
      (types : list runtime_type) (body : structured_region)
  | FloatingInstruction (result : nat) (operation : floating_operation) (operands : list nat)
  | UnsupportedInstruction (name : string).

Definition region_runner := region_exit -> list runtime_type -> structured_region ->
  runtime_environment -> byte_memory -> execution_outcome runtime_region_result.
Definition bind_instruction_results (env : runtime_environment) (ids : list nat)
    (o : execution_outcome runtime_region_result) : execution_outcome (runtime_environment * byte_memory) :=
  bind_execution o (fun '(values, memory) =>
    bind_execution (bind_runtime_values env ids values) (fun next => Returned (next, memory))).

Definition eval_instruction_in_context (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context)
    (loop_fuel : nat) (run : region_runner) (i : structured_instruction)
    (env : runtime_environment) (memory : byte_memory)
    : execution_outcome (runtime_environment * byte_memory) :=
  bind_execution (check_execution_context iw context) (fun _ =>
  match i with
  | ScalarInstruction id op operands =>
      bind_execution (lookup_scalars env operands) (fun args =>
        bind_execution (eval_scalar iw op args) (fun v =>
          bind_execution (bind_fresh env id (ScalarBinding v)) (fun next => Returned (next, memory))))
  | LoadInstruction id view indices =>
      bind_execution (lookup_runtime_view env view) (fun d =>
        bind_execution (lookup_scalars env indices) (fun args =>
          bind_execution (eval_runtime_memref_load iw cfg (execution_access_context context) memory d args) (fun v =>
            bind_execution (bind_fresh env id v) (fun next => Returned (next, memory)))))
  | StoreInstruction view value indices =>
      bind_execution (lookup_runtime_view env view) (fun d =>
        bind_execution (lookup_binding env value) (fun v =>
          bind_execution (lookup_scalars env indices) (fun args =>
            bind_execution (eval_runtime_memref_store iw cfg (execution_access_context context) memory d args v) (fun m => Returned (env, m)))))
  | DimInstruction id view dimension =>
      bind_execution (lookup_runtime_view env view) (fun d =>
        bind_execution (lookup_scalar env dimension) (fun dim =>
          bind_execution (eval_runtime_memref_dim iw d dim) (fun v =>
            bind_execution (bind_fresh env id (ScalarBinding v)) (fun next => Returned (next, memory)))))
  | CastInstruction id source ty => bind_binding_result env id (eval_runtime_view_cast iw env source ty) memory
  | SubViewInstruction id source offsets sizes steps ty =>
      bind_binding_result env id (eval_runtime_view_subview iw env source offsets sizes steps ty) memory
  | GpuIdentityInstruction id op operands =>
      match context with
      | LogicalContext _ => Unsupported "GPU identity needs physical context"
      | PhysicalContext l c =>
          bind_execution (lookup_scalars env operands) (fun args =>
            bind_execution (eval_gpu_identity iw l c op args) (fun v =>
              bind_execution (bind_fresh env id (ScalarBinding v)) (fun next => Returned (next, memory))))
      end
  | BarrierInstruction _ _ => Unsupported "gpu.barrier needs collective execution"
  | IfInstruction condition ids types yes no =>
      bind_execution (lookup_scalar env condition) (fun v =>
        bind_instruction_results env ids (eval_runtime_if iw types v
          (run YieldExit types yes env) (run YieldExit types no env) memory))
  | ForInstruction lower upper step induction args initial ids types body =>
      bind_execution (lookup_scalar env lower) (fun lo =>
        bind_execution (lookup_scalar env upper) (fun hi =>
          bind_execution (lookup_scalar env step) (fun delta =>
            bind_execution (lookup_bindings env initial) (fun values =>
              if Nat.eqb (length args) (length types) && Nat.eqb (length ids) (length types) then
                bind_instruction_results env ids (eval_runtime_for loop_fuel iw types
                  (fun iv carried m =>
                    bind_execution (bind_runtime_values env (induction :: args) (ScalarBinding (make_bits iw Index iv) :: carried))
                      (fun local => run YieldExit types body local m)) lo hi delta values memory)
              else Unsupported "loop region or result arity"))))
  | FloatingInstruction id op operands =>
      bind_execution (lookup_bindings env operands) (fun args =>
        bind_execution (eval_floating_in (config_hardware cfg) iw op args) (fun value =>
          bind_execution (bind_fresh env id value) (fun next => Returned (next,memory))))
  | UnsupportedInstruction name => Unsupported name
  end).

Definition eval_instruction (iw : index_width) (cfg : byte_memory_config) (ctx : access_context) :=
  eval_instruction_in_context iw cfg (LogicalContext ctx).

Fixpoint eval_region_in_context (fuel : nat) (iw : index_width) (cfg : byte_memory_config)
    (context : thread_execution_context)
    (expected : region_exit) (types : list runtime_type) (region : structured_region)
    (env : runtime_environment) (memory : byte_memory) : execution_outcome runtime_region_result :=
  bind_execution (check_execution_context iw context) (fun _ => match fuel with
  | O => Exhausted
  | S rest =>
      match region with
      | RegionEnd kind ids =>
          if exit_eqb kind expected then
            check_runtime_region_result iw types
              (bind_execution (lookup_bindings env ids) (fun values => Returned (values, memory)))
          else Unsupported "wrong region terminator"
      | RegionDo i next =>
          bind_execution (eval_instruction_in_context iw cfg context rest
            (eval_region_in_context rest iw cfg context) i env memory)
            (fun '(local, m) => eval_region_in_context rest iw cfg context expected types next local m)
      end
  end).

Definition eval_region (fuel : nat) (iw : index_width) (cfg : byte_memory_config) (ctx : access_context) :=
  eval_region_in_context fuel iw cfg (LogicalContext ctx).

Definition eval_function (fuel : nat) (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (results : list runtime_type) (body : structured_region) (env : runtime_environment) (memory : byte_memory) :=
  eval_region fuel iw cfg ctx ReturnExit results body env memory.

Definition eval_physical_thread (fuel : nat) (l : launch_limits) (shape : launch_shape)
    (c : launch_context) (cfg : byte_memory_config)
    (body : structured_region) (env : runtime_environment) (memory : byte_memory) :=
  bind_execution (check_bound_launch_context l shape c) (fun _ =>
    eval_region_in_context fuel (launch_index_width l) cfg (PhysicalContext l c) ReturnExit [] body env memory).

Theorem bind_fresh_frame : forall env id value next other,
  bind_fresh env id value = Returned next -> other <> id -> next other = env other.
Proof.
  intros. unfold bind_fresh in H. destruct (env id); [discriminate|].
  inversion H; subst. apply Nat.eqb_neq in H0. cbn. rewrite H0. reflexivity.
Qed.

Theorem bind_fresh_lookup : forall env id value next,
  bind_fresh env id value = Returned next -> next id = Some value.
Proof.
  intros. unfold bind_fresh in H. destruct (env id); [discriminate|].
  inversion H; subst. cbn. rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem floating_instruction_result : forall iw cfg context fuel run id operation operands env memory local final,
  eval_instruction_in_context iw cfg context fuel run
    (FloatingInstruction id operation operands) env memory=Returned (local,final) ->
  final=memory /\ exists args value,
    lookup_bindings env operands=Returned args /\ eval_floating_in (config_hardware cfg) iw operation args=Returned value /\
    bind_fresh env id value=Returned local /\ local id=Some value /\
    runtime_binding_check iw (floating_operation_result operation) value=true.
Proof.
  intros;unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]|reason| |reason|reason];cbn [bind_execution] in H;try discriminate.
  destruct (lookup_bindings _ _) as [args|reason| |reason|reason] eqn:Ha;cbn [bind_execution] in H;try discriminate.
  destruct (eval_floating_in _ _ _ _) as [value|reason| |reason|reason] eqn:Hv;cbn [bind_execution] in H;try discriminate.
  destruct (bind_fresh _ _ _) as [next|reason| |reason|reason] eqn:Hb;cbn [bind_execution] in H;try discriminate.
  inversion H;subst;split;[reflexivity|];exists args,value.
  split;[reflexivity|];split;[exact Hv|];split;[exact Hb|];split.
  - eapply bind_fresh_lookup;exact Hb.
  - eapply eval_floating_in_return_typed;exact Hv.
Qed.
Theorem floating_instruction_frame : forall iw cfg context fuel run id operation operands env memory local final other,
  eval_instruction_in_context iw cfg context fuel run
    (FloatingInstruction id operation operands) env memory=Returned (local,final) ->
  other<>id -> local other=env other.
Proof.
  intros;destruct (floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ H)
    as [_ [args [value [_ [_ [Hb _]]]]]].
  eapply bind_fresh_frame;eassumption.
Qed.

Theorem bind_values_frame : forall ids env values next other,
  bind_values env ids values = Returned next -> ~ In other ids -> next other = env other.
Proof.
  induction ids as [|id ids IH]; intros env [|v vs] next other H Hout;
    cbn in H; try discriminate.
  - inversion H; reflexivity.
  - destruct (bind_fresh env id (ScalarBinding v)) as [local|r| |r|r] eqn:E;
      cbn in H; try discriminate.
    rewrite (IH local vs next other H) by (intros Hi; apply Hout; right; exact Hi).
    eapply bind_fresh_frame; [exact E|]. intros Heq. apply Hout. left. symmetry. exact Heq.
Qed.

Theorem lookup_scalars_length : forall ids env values,
  lookup_scalars env ids = Returned values -> length values = length ids.
Proof.
  induction ids as [|id ids IH]; intros env values H; cbn in H.
  - inversion H. reflexivity.
  - destruct (env id) as [[v|d|floating|format floating_view]|]; try discriminate.
    destruct (lookup_scalars env ids) as [vs|r| |r|r] eqn:E; cbn in H; try discriminate.
    inversion H; subst. cbn. rewrite (IH env vs E). reflexivity.
Qed.

Theorem bind_runtime_values_frame : forall ids env values next other,
  bind_runtime_values env ids values=Returned next -> ~ In other ids -> next other=env other.
Proof.
  induction ids as [|id ids IH];intros env [|value values] next other H Hout;cbn in H;try discriminate.
  - inversion H;reflexivity.
  - destruct (bind_fresh env id value) as [local|r| |r|r] eqn:E;cbn in H;try discriminate.
    rewrite (IH local values next other H) by (intros Hi;apply Hout;right;exact Hi).
    eapply bind_fresh_frame;[exact E|]. intros Heq;apply Hout;left;symmetry;exact Heq.
Qed.
Theorem lookup_bindings_length : forall ids env values,
  lookup_bindings env ids=Returned values -> length values=length ids.
Proof.
  induction ids as [|id ids IH];intros env values H;cbn in H.
  - inversion H;reflexivity.
  - destruct (env id) as [value|] eqn:E;try discriminate.
    destruct (lookup_bindings env ids) as [tail|r| |r|r] eqn:Et;cbn in H;try discriminate.
    inversion H;subst;cbn;rewrite (IH env tail Et);reflexivity.
Qed.
Theorem bind_runtime_values_scalar_compatibility : forall ids env values,
  bind_runtime_values env ids (map ScalarBinding values)=bind_values env ids values.
Proof.
  induction ids as [|id ids IH];intros env [|value values];cbn;try reflexivity.
  destruct (bind_fresh env id (ScalarBinding value));cbn;try reflexivity. apply IH.
Qed.

Theorem eval_region_in_context_result_typed : forall fuel iw cfg context expected types region env memory values m',
  eval_region_in_context fuel iw cfg context expected types region env memory = Returned (values, m') ->
  runtime_arguments_check iw types values = true.
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context expected types region env memory values m' H;
    cbn [eval_region_in_context] in H;
    destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ec; cbn in H; try discriminate.
  destruct region as [kind ids|i next]; cbn in H.
  - destruct (exit_eqb kind expected); [|discriminate]. eapply check_runtime_region_result_typed. exact H.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) i env memory)
      as [[local m]|r| |r|r] eqn:E; cbn in H; try discriminate. eapply IH. exact H.
Qed.

Theorem eval_region_result_typed : forall fuel iw cfg ctx expected types region env memory values m',
  eval_region fuel iw cfg ctx expected types region env memory = Returned (values, m') ->
  runtime_arguments_check iw types values = true.
Proof. intros. eapply eval_region_in_context_result_typed. exact H. Qed.

Theorem eval_physical_thread_valid : forall fuel l shape c cfg body env memory values m',
  eval_physical_thread fuel l shape c cfg body env memory = Returned (values, m') ->
  context_launch c = shape /\ launch_context_valid l c /\ values = [].
Proof.
  intros. unfold eval_physical_thread in H.
  destruct (check_bound_launch_context l shape c) as [[]|r| |r|r] eqn:E; cbn in H; try discriminate.
  pose proof (check_bound_launch_context_sound _ _ _ E) as [Hs Hc].
  split; [exact Hs|]. split; [exact Hc|].
  pose proof (eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ H) as Et.
  destruct values; [reflexivity|discriminate].
Qed.

Lemma eval_region_zero_fuel : forall iw cfg ctx expected types region env memory,
  eval_region 0 iw cfg ctx expected types region env memory = Exhausted.
Proof. reflexivity. Qed.

Theorem function_return_keeps_memory : forall fuel iw cfg ctx types env memory ids values m',
  eval_function (S fuel) iw cfg ctx types (RegionEnd ReturnExit ids) env memory = Returned (values, m') ->
  m' = memory.
Proof.
  intros. unfold eval_function in H. cbn in H. unfold check_runtime_region_result, check_typed_region_result in H.
  destruct (lookup_bindings env ids) as [vs|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct (runtime_arguments_check iw types vs); [|discriminate]. inversion H. reflexivity.
Qed.

Theorem bind_view_result_memory : forall env id outcome memory next final,
  bind_view_result env id outcome memory=Returned (next,final) -> final=memory.
Proof.
  intros. unfold bind_view_result in H. destruct outcome as [descriptor|r| |r|r];cbn in H;try discriminate.
  destruct (bind_fresh _ _ _) as [local|r| |r|r];cbn in H;try discriminate. inversion H;reflexivity.
Qed.
Theorem bind_view_result_lookup : forall env id outcome memory next final,
  bind_view_result env id outcome memory=Returned (next,final) ->
  exists descriptor, outcome=Returned descriptor /\ next id=Some (MemrefBinding descriptor).
Proof.
  intros. unfold bind_view_result in H. destruct outcome as [descriptor|r| |r|r];cbn in H;try discriminate.
  destruct (bind_fresh _ _ _) as [local|r| |r|r] eqn:E;cbn in H;try discriminate.
  inversion H;subst. exists descriptor. split;[reflexivity|eapply bind_fresh_lookup;exact E].
Qed.
Theorem bind_view_result_frame : forall env id outcome memory next final other,
  bind_view_result env id outcome memory=Returned (next,final) -> other<>id -> next other=env other.
Proof.
  intros. unfold bind_view_result in H. destruct outcome as [descriptor|r| |r|r];cbn in H;try discriminate.
  destruct (bind_fresh _ _ _) as [local|r| |r|r] eqn:E;cbn in H;try discriminate.
  inversion H;subst. eapply bind_fresh_frame;eassumption.
Qed.
Theorem eval_view_cast_identity : forall iw env source ty descriptor,
  eval_view_cast iw env source ty=Returned descriptor -> env source=Some (MemrefBinding descriptor).
Proof.
  intros. unfold eval_view_cast,lookup_memref in H. destruct (env source) as [[value|original|floating|format floating_view]|] eqn:E;cbn in H;try discriminate.
  pose proof (memref_cast_keeps_descriptor _ _ _ _ H) as Eq. subst descriptor. reflexivity.
Qed.
Theorem eval_view_subview_alias : forall iw env source offsets sizes steps ty descriptor,
  eval_view_subview iw env source offsets sizes steps ty=Returned descriptor ->
  exists original os ns ss, env source=Some (MemrefBinding original) /\
    resolve_index_operands iw env offsets=Returned os /\ resolve_index_operands iw env sizes=Returned ns /\
    resolve_index_operands iw env steps=Returned ss /\
    eval_memref_subview iw original os ns ss=Returned descriptor /\
    view_allocation descriptor=view_allocation original /\ view_element descriptor=view_element original /\
    view_space descriptor=view_space original /\ descriptor_shape iw descriptor.
Proof.
  intros. unfold eval_view_subview,lookup_memref in H.
  destruct (env source) as [[value|original|floating|format floating_view]|] eqn:E;cbn in H;try discriminate.
  destruct (resolve_index_operands iw env offsets) as [os|r| |r|r] eqn:Eo;cbn in H;try discriminate.
  destruct (resolve_index_operands iw env sizes) as [ns|r| |r|r] eqn:En;cbn in H;try discriminate.
  destruct (resolve_index_operands iw env steps) as [ss|r| |r|r] eqn:Es;cbn in H;try discriminate.
  destruct (eval_memref_subview iw original os ns ss) as [result|r| |r|r] eqn:Er;cbn in H;try discriminate.
  pose proof (memref_cast_keeps_descriptor _ _ _ _ H) as Eq. subst result.
  exists original,os,ns,ss. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  split;[reflexivity|]. split;[exact Er|]. eapply subview_keeps_allocation;exact Er.
Qed.

Theorem bind_binding_result_transport : forall env identity outcome m n local after,
  bind_binding_result env identity outcome m=Returned (local,after) ->
  after=m /\ bind_binding_result env identity outcome n=Returned (local,n).
Proof.
  intros;unfold bind_binding_result in *;destruct outcome as [binding|r| |r|r];cbn in *;try discriminate.
  destruct (bind_fresh _ _ _) as [next|r| |r|r];cbn in *;try discriminate;inversion H;subst;auto.
Qed.
Theorem bind_binding_result_memory : forall env id outcome memory next final,
  bind_binding_result env id outcome memory=Returned (next,final) -> final=memory.
Proof. intros;eapply (proj1 (bind_binding_result_transport _ _ _ _ memory _ _ H)). Qed.
Theorem bind_binding_result_lookup : forall env id outcome memory next final,
  bind_binding_result env id outcome memory=Returned (next,final) ->
  exists binding,outcome=Returned binding /\ next id=Some binding.
Proof.
  intros;unfold bind_binding_result in H;destruct outcome as [binding|r| |r|r];cbn in H;try discriminate.
  destruct (bind_fresh _ _ _) as [local|r| |r|r] eqn:E;cbn in H;try discriminate.
  inversion H;subst;exists binding;split;[reflexivity|eapply bind_fresh_lookup;exact E].
Qed.
Theorem bind_binding_result_frame : forall env id outcome memory next final other,
  bind_binding_result env id outcome memory=Returned (next,final) -> other<>id -> next other=env other.
Proof.
  intros;unfold bind_binding_result in H;destruct outcome as [binding|r| |r|r];cbn in H;try discriminate.
  destruct (bind_fresh _ _ _) as [local|r| |r|r] eqn:E;cbn in H;try discriminate.
  inversion H;subst;eapply bind_fresh_frame;eassumption.
Qed.
