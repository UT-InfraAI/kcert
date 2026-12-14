(** * M11: the normalized form of the persistent LSTM kernel (v7, scalar h transport)

    [rnn_normalized_function]: the normalized kernel whose decoded body is meant to be
    [persistent_body (rnn_spec dims)]. It is produced by a small encoder over exactly the instruction
    classes [rnn_spec] uses (index constants / arithmetic / comparisons / selects, thread and block ids, loads,
    stores, the FP32 zero, add and FMA, conditionals, the counted loop, block barriers and the grid barrier
    [kcert.grid_barrier]); the gate and cell bodies are supplied as normalized primitives keyed by result id
    (in the pass: the source module's own primitives, renamed). Nothing here is trusted: the decoded body is
    compared with the checked spec ([rnn_decodes_back], a decidable check; test/ir/RnnNormalizedRegression.v
    evaluates it at #35's shape).
    The h transfer uses four scalar loads per round (v7s): the typed vector transport expands with its own
    index arithmetic, which [rnn_spec] does not contain (see HANDOFF, M11 status). *)

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingOps StaticTypes
  NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import LaunchContext Memref.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses Require Import grid.GridStructure.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnFinalLaunch.
Import ListNotations.
Open Scope string_scope.

Definition nix := NormalizedIndex.
Definition ni1 := NormalizedInteger 1 Signless.
Definition nf32 := NormalizedFloating Binary32.
Definition nprim name operands results attributes regions site :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
    primitive_attributes:=attributes;primitive_region_count:=regions;primitive_static_site:=site|}.

Definition scalar_type_norm (t : scalar_type) : normalized_type :=
  match t with Index => nix | Integer W1 => ni1 | Integer W8 => NormalizedInteger 8 Signless
  | Integer W16 => NormalizedInteger 16 Signless | Integer W32 => NormalizedInteger 32 Signless
  | Integer W64 => NormalizedInteger 64 Signless end.
Definition runtime_type_norm (t : runtime_type) : option normalized_type :=
  match t with ScalarType s => Some (scalar_type_norm s) | FloatingType Binary32 => Some nf32 | _ => None end.
Fixpoint options {A} (l : list (option A)) : option (list A) :=
  match l with [] => Some [] | Some x :: rest => option_map (cons x) (options rest) | None :: _ => None end.

Definition binary_name (code : binary_opcode) : option string :=
  match code with Add => Some "arith.addi" | Sub => Some "arith.subi" | Mul => Some "arith.muli"
  | DivU => Some "arith.divui" | RemU => Some "arith.remui" | And => Some "arith.andi" | Or => Some "arith.ori"
  | _ => None end.

Section Encode.
(** [vt]: the normalized type of each view id; [body]: the normalized primitive of a body instruction, by result id. *)
Variable vt : nat -> normalized_type.
Variable body : nat -> floating_operation -> list nat -> option normalized_primitive.

Definition enc_scalar (r : nat) (op : scalar_operation) (ops : list nat) : option normalized_primitive :=
  let ins := combine ops (map scalar_type_norm (scalar_operands op)) in
  let out := [(r, scalar_type_norm (scalar_result op))] in
  match scalar_instruction op with
  | Constant v => Some (nprim "arith.constant" [] out [("value", IntegerLiteral v (scalar_type_norm (scalar_result op)))] 0 0)
  | Binary code => option_map (fun name => nprim name ins out [] 0 0) (binary_name code)
  | Compare p => Some (nprim "arith.cmpi" ins out [("predicate", ComparisonPredicate p)] 0 0)
  | Select => Some (nprim "arith.select" ins out [] 0 0)
  | _ => None end.

Definition enc_floating_with (r : nat) (op : floating_operation) (ops : list nat) : option normalized_primitive :=
  match body r op ops with Some p => Some p | None =>
  match op with
  | FloatConstant Binary32 bits => Some (nprim "arith.constant" [] [(r, nf32)] [("value", FloatingAttribute (FloatingLiteral bits nf32))] 0 0)
  | FloatBinary Binary32 NearestEven ComputeAdd => Some (nprim "arith.addf" (map (fun x => (x, nf32)) ops) [(r, nf32)] [] 0 0)
  | FloatFMA Binary32 NearestEven => Some (nprim "math.fma" (map (fun x => (x, nf32)) ops) [(r, nf32)] [] 0 0)
  | _ => None end end.

Definition enc_identity (r : nat) (op : gpu_identity_operation) : option normalized_primitive :=
  let name := match identity_kind op with GpuThreadId => Some "gpu.thread_id" | GpuBlockId => Some "gpu.block_id"
    | GpuBlockDim => Some "gpu.block_dim" | GpuGridDim => Some "gpu.grid_dim" end in
  option_map (fun name => nprim name [] [(r, nix)] [("dimension", DimensionAttribute (identity_axis op))] 0 0) name.

Definition enc_barrier (op : barrier_operation) : option normalized_primitive :=
  match barrier_operand_types op, barrier_result_types op, barrier_properties op with
  | [], [], [] => Some (nprim "gpu.barrier" [] [] [] 0 (barrier_site op))
  | [], [], [p] => if String.eqb p "grid" then Some (nprim "kcert.grid_barrier" [] [] [] 0 (barrier_site op)) else None
  | _, _, _ => None end.

Definition region_of args b := NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=args;normalized_region_attributes:=[]|} b.

Fixpoint enc_region_with (ret : list (nat * normalized_type) -> normalized_primitive) (types : list normalized_type)
    (r : structured_region) : option normalized_body :=
  match r with
  | RegionEnd _ ids => Some (NormalizedEnd (ret (combine ids types)))
  | RegionDo i next =>
    match enc_instruction_with i, enc_region_with ret types next with
    | Some ni, Some nb => Some (NormalizedDo ni nb) | _, _ => None end end
with enc_instruction_with (i : structured_instruction) : option normalized_instruction :=
  match i with
  | ScalarInstruction r op ops => option_map NormalizedPrimitiveInstruction (enc_scalar r op ops)
  | FloatingInstruction r op ops => option_map NormalizedPrimitiveInstruction (enc_floating_with r op ops)
  | GpuIdentityInstruction r op [] => option_map NormalizedPrimitiveInstruction (enc_identity r op)
  | BarrierInstruction op [] => option_map NormalizedPrimitiveInstruction (enc_barrier op)
  | LoadInstruction r view [index] =>
    Some (NormalizedPrimitiveInstruction (nprim "memref.load" [(view, vt view); (index, nix)] [(r, nf32)] [] 0 0))
  | StoreInstruction view value [index] =>
    Some (NormalizedPrimitiveInstruction (nprim "memref.store" [(value, nf32); (view, vt view); (index, nix)] [] [] 0 0))
  | IfInstruction c results types yes no =>
    match options (map runtime_type_norm types) with
    | Some ts =>
      let y := fun ops => nprim "scf.yield" ops [] [] 0 0 in
      match enc_region_with y ts yes, enc_region_with y ts no with
      | Some ny, Some nn => Some (NormalizedIfInstruction (nprim "scf.if" [(c, ni1)] (combine results ts) [] 2 0)
          (region_of [] ny) (region_of [] nn))
      | _, _ => None end
    | None => None end
  | ForInstruction lo hi st ind [] [] [] [] b =>
    match enc_region_with (fun ops => nprim "scf.yield" ops [] [] 0 0) [] b with
    | Some nb => Some (NormalizedForInstruction (nprim "scf.for" [(lo, nix); (hi, nix); (st, nix)] [] [] 1 0)
        (region_of [(ind, nix)] nb))
    | None => None end
  | _ => None end.
End Encode.

Definition enc_floating (body:nat->option normalized_primitive) := enc_floating_with (fun r _ _=>body r).
Definition enc_region vt (body:nat->option normalized_primitive) := enc_region_with vt (fun r _ _=>body r).
Definition enc_instruction vt (body:nat->option normalized_primitive) := enc_instruction_with vt (fun r _ _=>body r).

(** ** The kernel function *)
Section Kernel.
Variable dims : rnn_dims.
Variable dirs : nat.
(** The body primitives (the source's, renamed to the kernel's ids). *)
Variable body : nat -> option normalized_primitive.

Definition global_view (k : nat) := NormalizedFloatingMemref Binary32 GlobalSpace [Some (rnn_ext dims dirs k)] NormalizedIdentity.
Definition shared_view (k : nat) := NormalizedFloatingMemref Binary32 WorkgroupSpace [Some (rnn_ext dims dirs k)] NormalizedIdentity.
Definition rnn_view_type (k : nat) : normalized_type :=
  if (Nat.eqb k id_hs || Nat.eqb k id_part || Nat.eqb k id_act)%bool then shared_view k else global_view k.
Definition rnn_parameters := map (fun k => (k, global_view k)) [id_whh; id_bhh; id_gx; id_h0; id_c0; id_out; id_cn; id_hn].
Definition rnn_workgroup := map (fun k => (k, shared_view k)) [id_hs; id_part; id_act].

Definition rnn_normalized_body_with (lookup:nat->floating_operation->list nat->option normalized_primitive) : option normalized_body :=
  enc_region_with rnn_view_type lookup (fun ops => nprim "gpu.return" ops [] [] 0 0) [] (persistent_body (rnn_spec dims)).

(** The function: the given envelope fields (symbol, attributes: launch bounds etc.) and the encoded body. *)
Definition rnn_normalized_function_with (lookup:nat->floating_operation->list nat->option normalized_primitive) (symbol : string) (attributes : list (string * declaration_attribute)) : option normalized_function :=
  match rnn_normalized_body_with lookup with
  | Some b => Some {|function_operation:="gpu.func";function_symbol:=symbol;function_parameters:=rnn_parameters;
      function_returns:=[];function_workgroup:=rnn_workgroup;function_private:=[];function_attributes:=attributes;
      function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
      function_body:=region_of (rnn_parameters ++ rnn_workgroup) b|}
  | None => None end.

Definition rnn_normalized_body := rnn_normalized_body_with (fun r _ _=>body r).
Definition rnn_normalized_function := rnn_normalized_function_with (fun r _ _=>body r).

(** The decode-back check: the normalized body decodes to exactly the checked persistent body. *)
Definition rnn_decodes_back (iw : index_width) (f : normalized_function) : bool :=
  match decode_normalized_region iw empty_type_environment KernelTerminator [] (function_body f) with
  | Some d => structured_region_equalb (decoded_body d) (persistent_body (rnn_spec dims))
  | None => false end.
End Kernel.
