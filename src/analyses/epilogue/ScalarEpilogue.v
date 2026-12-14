(** A general straight-line scalar epilogue of a contraction (shared by the
    contraction families; the ordered GEMM instance is GemmEpilogueTemplate.v).

    Between a contraction's fold and its single store [out[base + column] =
    value], each epilogue instruction is one of
    - a strict Binary32 [arith.addf], [subf], [mulf] or [divf] (nearest even),
      [math.fma], [arith.cmpf] or [arith.select];
    - a declared software unary word ([FloatSoftwareUnary]: [fp32-exp-approx/v1],
      [fp32-exp-software/v2], [fp32-log-approx/v1], [fp32-log1p-approx/v1],
      [fp32-erf-approx/v1]): a fixed graph of strict FP32 operations
      (spec/ir/FloatingSoftware.v) that the IR evaluates exactly, so its word
      is a function of its operand like the strict operations; its distance to
      the real function is the declared per-operation contract
      ([declared_software_scalar_contract], proved in
      spec/numerics/FloatingSoftwareContract.v), never a premise;
    - a declared hardware word: [fp32-exp-hw/v1] ([FloatHardwareUnary
      HardwareFP32ExpV1]: [mul.rn] by log2 e, then [ex2.approx.f32]) or
      [fp32-div-hw/v1] ([FloatHardwareBinary]: [rcp.approx.f32] of the
      divisor, then [mul.rn] by the numerator), and the two declared Hopper
      unary instructions [tanh.approx.f32] and [rsqrt.approx.f32]. The source
      evaluates these with the hardware model of the memory configuration
      ([config_hardware]). The per-operation numerical theorems take the
      corresponding documented-model premise explicitly;
    - a load of a caller view at a fixed index of the output (its column, row,
      channel, ...) or at an output index computed earlier;
    - such an output index [o = base + column].
    Floating operands are the fold result, earlier floating results, or
    Binary32 root literals; a select's condition is an earlier comparison. The
    stored value is the last result, a floating word. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StaticTypes StructuredIR
  FloatingBits FloatingCompute FloatingValue FloatingOps FloatingConversions FloatingMode FloatingHardware.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.
Open Scope nat_scope.

(** ** The epilogue instructions *)

(** A Binary32 root literal. *)
Fixpoint ep_root_literal (root:list structured_instruction) id : option Z := match root with
  | []=>None
  | FloatingInstruction result (FloatConstant Binary32 word) []::rest=>
    if Nat.eqb result id then Some word else ep_root_literal rest id
  | _::rest=>ep_root_literal rest id end.
Definition ep_literalb root id := match ep_root_literal root id with Some _=>true | None=>false end.

(** The strict Binary32 floating operations and the declared software unary
    words of an epilogue, and their operand counts; a comparison yields a
    condition, a select consumes one. *)
Inductive ep_kind := GeArith (arity:nat) | GeCompare | GeSelect.
Definition ep_float_kind op : option ep_kind := match op with
  | FloatBinary Binary32 NearestEven _=>Some (GeArith 2)
  | FloatFMA Binary32 NearestEven=>Some (GeArith 3)
  | FloatCompare Binary32 _=>Some GeCompare
  | FloatSelect Binary32=>Some GeSelect
  | FloatSoftwareUnary _=>Some (GeArith 1)
  | FloatHardwareUnary HardwareFP32ExpV1=>Some (GeArith 1)
  | FloatHardwareUnary (HardwareFP32HopperUnary _)=>Some (GeArith 1)
  | FloatHardwareBinary HardwareFP32DivV1=>Some (GeArith 2)
  | _=>None end.

(** The values available to an instruction: floating words and conditions. *)
Record ep_scope := {eps_floats:list nat;eps_conditions:list nat;eps_indices:list nat}.
Definition ep_floatb root scope id := tc_wf_inb id (eps_floats scope) || ep_literalb root id.

Definition ep_operandsb root scope kind operands := match kind,operands with
  | GeArith 1,[a]=>ep_floatb root scope a
  | GeArith 2,[a;b]=>ep_floatb root scope a && ep_floatb root scope b
  | GeArith 3,[a;b;c]=>ep_floatb root scope a && ep_floatb root scope b && ep_floatb root scope c
  | GeCompare,[a;b]=>ep_floatb root scope a && ep_floatb root scope b
  | GeSelect,[k;a;b]=>tc_wf_inb k (eps_conditions scope) && ep_floatb root scope a && ep_floatb root scope b
  | _,_=>false end.
Definition ep_bind kind id scope := match kind with
  | GeCompare=>{|eps_floats:=eps_floats scope;eps_conditions:=id::eps_conditions scope;eps_indices:=eps_indices scope|}
  | _=>{|eps_floats:=id::eps_floats scope;eps_conditions:=eps_conditions scope;eps_indices:=eps_indices scope|} end.

(** The output index [base + column] of a contraction's final store. *)
Definition ep_output_index base column id :=
  ScalarInstruction id (tc_index_op Add) [base;column].

(** A loaded word's index: a fixed index of the output (its column, row,
    channel, ...) or an output index. *)
Definition ep_load_indexb (fixed:list nat) scope index :=
  tc_wf_inb index fixed || tc_wf_inb index (eps_indices scope).

(** The epilogue check: every instruction is supported and reads only
    available values. It returns the final scope. *)
Fixpoint ep_tail_scope root base column fixed scope (tail:list structured_instruction) : option ep_scope :=
  match tail with
  | []=>Some scope
  | FloatingInstruction id op operands::rest=>match ep_float_kind op with
    | Some kind=>if ep_operandsb root scope kind operands then ep_tail_scope root base column fixed (ep_bind kind id scope) rest
      else None
    | None=>None end
  | LoadInstruction id view [index]::rest=>
    if ep_load_indexb fixed scope index then
      ep_tail_scope root base column fixed {|eps_floats:=id::eps_floats scope;eps_conditions:=eps_conditions scope;
        eps_indices:=eps_indices scope|} rest
    else None
  | (ScalarInstruction id _ _ as instruction)::rest=>
    if tc_instructions_equalb [tc_erase instruction] [ep_output_index base column id] then
      ep_tail_scope root base column fixed {|eps_floats:=eps_floats scope;eps_conditions:=eps_conditions scope;
        eps_indices:=id::eps_indices scope|} rest
    else None
  | _=>None end.

(** The views the epilogue loads, and the results it defines. *)
Definition ep_tail_views (tail:list structured_instruction) :=
  flat_map (fun instruction=>match instruction with LoadInstruction _ view _=>[view] | _=>[] end) tail.
Definition ep_tail_results (tail:list structured_instruction) := map tc_result tail.
(** The stored word: the last epilogue result, a floating word. *)
Definition ep_tail_value (tail:list structured_instruction) := match rev tail with
  | FloatingInstruction id op _::_=>match ep_float_kind op with Some GeCompare=>None | Some _=>Some id | None=>None end
  | LoadInstruction id _ _::_=>Some id
  | _=>None end.

(** The epilogue of a tail: the tail without its final output index. *)
Definition ep_split_tail base column out_index (tail:list structured_instruction) : option (list structured_instruction) :=
  match rev tail with
  | last::rest=>if tc_instructions_equalb [tc_erase last] [ep_output_index base column out_index]
    then Some (rev rest) else None
  | []=>None end.

(** ** Strictly additive affine index projections and flexible tail splitting *)

(** Root index constant lookup: [arith.constant <z> : index] with [0 <= z < 2^63]. *)
Fixpoint ep_root_index_constant (root : list structured_instruction) (id : nat) : option Z :=
  match root with
  | [] => None
  | ScalarInstruction result op [] :: rest =>
      if Nat.eqb result id then
        match scalar_instruction op, scalar_result op with
        | Constant z, Index =>
            if (0 <=? z)%Z && (z <? scalar_half Index64 Index)%Z then Some z else None
        | _, _ => None
        end
      else ep_root_index_constant rest id
  | _ :: rest => ep_root_index_constant rest id
  end.

Definition ep_index_constb (root : list structured_instruction) (id : nat) : bool :=
  match ep_root_index_constant root id with Some _ => true | None => false end.

Definition ep_positive_constb (root : list structured_instruction) (id : nat) : bool :=
  match ep_root_index_constant root id with Some z => (0 <? z)%Z | None => false end.

(** Pure index arithmetic permitted in affine epilogue projections. *)
Definition ep_index_op_okb (op : scalar_operation) : bool :=
  match scalar_result op, scalar_operands op, scalar_instruction op with
  | Index, [Index; Index], Binary Add => true
  | Index, [Index; Index], Binary Mul => true
  | Index, [Index; Index], Binary DivU => true
  | Index, [Index; Index], Binary RemU => true
  | _, _, _ => false
  end.

Definition ep_index_needs_pos_divisor (op : scalar_operation) : bool :=
  match scalar_instruction op with
  | Binary DivU | Binary RemU => true
  | _ => false
  end.

Definition ep_index_operandb (root : list structured_instruction) (fixed : list nat)
    (scope : ep_scope) (id : nat) : bool :=
  tc_wf_inb id fixed || tc_wf_inb id (eps_indices scope) || ep_index_constb root id.

Definition ep_affine_index_okb (root : list structured_instruction) (fixed : list nat)
    (scope : ep_scope) (op : scalar_operation) (operands : list nat) : bool :=
  match operands with
  | [a; b] =>
      ep_index_op_okb op &&
      ep_index_operandb root fixed scope a &&
      ep_index_operandb root fixed scope b &&
      (negb (ep_index_needs_pos_divisor op) || ep_positive_constb root b)
  | _ => false
  end.

(** Strictly additive affine epilogue scope check (leaves [ep_tail_scope] untouched). *)
Fixpoint ep_tail_scope_affine (root : list structured_instruction) (base column : nat)
    (fixed : list nat) (scope : ep_scope) (tail : list structured_instruction) : option ep_scope :=
  match tail with
  | [] => Some scope
  | FloatingInstruction id op operands :: rest =>
      match ep_float_kind op with
      | Some kind =>
          if ep_operandsb root scope kind operands then
            ep_tail_scope_affine root base column fixed (ep_bind kind id scope) rest
          else None
      | None => None
      end
  | LoadInstruction id view [index] :: rest =>
      if ep_load_indexb fixed scope index then
        ep_tail_scope_affine root base column fixed
          {| eps_floats := id :: eps_floats scope; eps_conditions := eps_conditions scope;
             eps_indices := eps_indices scope |} rest
      else None
  | (ScalarInstruction id op operands as instruction) :: rest =>
      if tc_instructions_equalb [tc_erase instruction] [ep_output_index base column id]
         || ep_affine_index_okb root fixed scope op operands then
        ep_tail_scope_affine root base column fixed
          {| eps_floats := eps_floats scope; eps_conditions := eps_conditions scope;
             eps_indices := id :: eps_indices scope |} rest
      else None
  | _ => None
  end.

Definition ep_is_output_indexb (base column : nat) (instr : structured_instruction) : bool :=
  match instr with
  | ScalarInstruction id _ _ => tc_instructions_equalb [tc_erase instr] [ep_output_index base column id]
  | _ => false
  end.

(** Flexible tail splitting: accepts [out_index = base + column] either as the trailing
    instruction ([Some (epilogue, true)]) or earlier inside [tail] ([Some (tail, false)]). *)
Definition ep_split_tail_flex (base column out_index : nat) (tail : list structured_instruction)
    : option (list structured_instruction * bool) :=
  match ep_split_tail base column out_index tail with
  | Some epilogue => Some (epilogue, true)
  | None =>
      if existsb (fun instr => tc_instructions_equalb [tc_erase instr] [ep_output_index base column out_index]) tail
      then Some (tail, false)
      else None
  end.

Lemma ep_tail_scope_subsumes_affine :
  forall root base column fixed scope tail s,
    ep_tail_scope root base column fixed scope tail = Some s ->
    ep_tail_scope_affine root base column fixed scope tail = Some s.
Proof.
  intros root base column fixed scope tail; revert scope; induction tail as [|instr rest IH];
    intros scope s H; cbn in H |- *; [exact H|].
  destruct instr as [id op ops|id view idxs| | | | | | | | |id op ops|]; try discriminate.
  - destruct (tc_instructions_equalb _ _) eqn:Heq; [|discriminate].
    cbn; apply IH; exact H.
  - destruct idxs as [|idx [|]]; try discriminate.
    destruct (ep_load_indexb _ _ _); [|discriminate]; apply IH; exact H.
  - destruct (ep_float_kind op) as [k|]; [|discriminate].
    destruct (ep_operandsb _ _ _ _); [|discriminate]; apply IH; exact H.
Qed.

(** Reject hardware unary/binary ops when a pass requires zero device premises. *)
Definition ep_strict_or_software_opb (op : floating_operation) : bool :=
  negb (floating_operation_hardware op).

Definition ep_no_hardwareb (epilogue : list structured_instruction) : bool :=
  forallb (fun instr =>
    match instr with
    | FloatingInstruction _ op _ => ep_strict_or_software_opb op
    | _ => true
    end) epilogue.
