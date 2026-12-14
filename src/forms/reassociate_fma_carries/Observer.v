(** * Executable observation of the serial FMA operands of every output.
    The observer replays the original control skeleton with the source
    interpreter: the root prefix, the outer and row setups, and for each block
    and sub-block the carry-independent operand prefix. It records, per output
    slot, the operand words [(x,y)] of every FMA step in source order. Carried
    values are bound to +0 here; the refinement proof shows that the operand
    prefixes do not read them. Stores are not executed: the operand prefixes
    read only readonly arguments, which no store changes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingValue RuntimeBinding RuntimeTypes StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref KernelArguments LaunchContext NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Record fma_slot_observation := {
  observed_slot:floating_output_slot;
  observed_terms:list (runtime_binding*runtime_binding)
}.
Definition fma_zero_binding := FloatingBinding (FloatBits Binary32 0).
Definition fma_loop_bounds iw env (header:fma_loop_header) : execution_outcome (Z*Z*Z) :=
  bind_execution (lookup_scalar env (loop_lower header)) (fun lower=>
  bind_execution (lookup_scalar env (loop_upper header)) (fun upper=>
  bind_execution (lookup_scalar env (loop_step header)) (fun step=>
  match lower,upper,step with
  | Bits _ lo,Bits _ hi,Bits _ delta=>let s:=signed_bits iw Index delta in
      if 0<?s then Returned (signed_bits iw Index lo,signed_bits iw Index hi,s) else Undefined "nonpositive loop step"
  | _,_,_=>Undefined "poison loop control" end))).
(** Iterate an index range, collecting the lists produced by [body]. *)
Fixpoint fma_collect {A} (fuel:nat) (body:Z->execution_outcome (list A)) (index upper step:Z) : execution_outcome (list A) :=
  if index<?upper then match fuel with
    | O=>Exhausted
    | S rest=>bind_execution (body index) (fun head=>
        bind_execution (fma_collect rest body (index+step) upper step) (fun tail=>Returned (List.app head tail))) end
  else Returned [].
Definition fma_term_bindings (env:runtime_environment) left right : execution_outcome (runtime_binding*runtime_binding) :=
  match env left,env right with
  | Some x,Some y=>Returned (x,y)
  | _,_=>Undefined "unbound FMA operands" end.
Fixpoint fma_chain_bindings (env:runtime_environment) (fmas:list (nat*nat*nat))
  : execution_outcome (list (runtime_binding*runtime_binding)) :=
  match fmas with
  | []=>Returned []
  | (_,l,r)::rest=>
      bind_execution (fma_term_bindings env l r) (fun term=>
      bind_execution (fma_chain_bindings env rest) (fun more=>Returned (term::more)))
  end.
(** Words of an observed term; a poison operand is reported as a NaN word. *)
Definition fma_binding_word (binding:runtime_binding) : Z :=
  match binding with FloatingBinding (FloatBits Binary32 word)=>word | _=>2143289344 end.
Definition fma_term_word (term:runtime_binding*runtime_binding) := (fma_binding_word (fst term),fma_binding_word (snd term)).
Section Observer.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable fuel:nat.
Variable shape:fma_source_shape.
Definition fma_observe_sub (env:runtime_environment) memory (sub:Z) : execution_outcome (list (runtime_binding*runtime_binding)) :=
  bind_execution (bind_runtime_values env [loop_induction (shape_sub shape);shape_sub_carry shape]
    [ScalarBinding (make_bits iw Index sub);fma_zero_binding]) (fun local=>
  bind_execution (eval_instruction_prefix fuel iw cfg context (shape_term_prefix shape) local memory) (fun '(_,(after,_))=>
  fma_chain_bindings after (shape_term_fmas shape))).
Definition fma_observe_block (env:runtime_environment) memory (block:Z) : execution_outcome (list (runtime_binding*runtime_binding)) :=
  bind_execution (bind_runtime_values env [loop_induction (shape_fold shape);shape_fold_carry shape]
    [ScalarBinding (make_bits iw Index block);fma_zero_binding]) (fun local=>
  bind_execution (eval_instruction_prefix fuel iw cfg context (shape_block_prefix shape) local memory) (fun '(_,(after,_))=>
  bind_execution (fma_loop_bounds iw after (shape_sub shape)) (fun '(lower,upper,step)=>
  fma_collect fuel (fma_observe_sub after memory) lower upper step))).
(** The operand words of one output, in source order. *)
Definition fma_observe_fold (env:runtime_environment) memory : execution_outcome (list (runtime_binding*runtime_binding)) :=
  bind_execution (fma_loop_bounds iw env (shape_fold shape)) (fun '(lower,upper,step)=>
  fma_collect fuel (fma_observe_block env memory) lower upper step).
Definition fma_store_slot (env:runtime_environment) : execution_outcome floating_output_slot :=
  match env (shape_store_view shape) with
  | Some (FloatingMemrefBinding Binary32 view)=>bind_execution (lookup_scalars env (shape_store_indices shape)) (fun arguments=>
      bind_execution (resolve_memref_access iw view arguments) (fun offset=>
        Returned {|output_format:=Binary32;output_allocation:=view_allocation view;output_offset:=offset|}))
  | _=>Undefined "output view" end.
Definition fma_observe_row (env:runtime_environment) memory (row:Z) : execution_outcome (list fma_slot_observation) :=
  bind_execution (bind_runtime_values env [loop_induction (shape_row shape)] [ScalarBinding (make_bits iw Index row)]) (fun local=>
  bind_execution (eval_instruction_prefix fuel iw cfg context (shape_row_setup shape) local memory) (fun '(_,(setup,_))=>
  bind_execution (fma_observe_fold setup memory) (fun terms=>
  bind_execution (bind_runtime_values setup [shape_fold_result shape] [fma_zero_binding]) (fun folded=>
  bind_execution (eval_instruction_prefix fuel iw cfg context (shape_row_post shape) folded memory) (fun '(_,(post,_))=>
  bind_execution (fma_store_slot post) (fun slot=>Returned [{|observed_slot:=slot;observed_terms:=terms|}])))))).
Definition fma_observe_outer (env:runtime_environment) memory (outer:Z) : execution_outcome (list fma_slot_observation) :=
  bind_execution (bind_runtime_values env [loop_induction (shape_outer shape)] [ScalarBinding (make_bits iw Index outer)]) (fun local=>
  bind_execution (eval_instruction_prefix fuel iw cfg context (shape_outer_setup shape) local memory) (fun '(_,(setup,_))=>
  bind_execution (fma_loop_bounds iw setup (shape_row shape)) (fun '(lower,upper,step)=>
  fma_collect fuel (fma_observe_row setup memory) lower upper step))).
Definition fma_observe_kernel (env:runtime_environment) memory : execution_outcome (list fma_slot_observation) :=
  bind_execution (eval_instruction_prefix fuel iw cfg context (shape_prefix shape) env memory) (fun '(_,(root,_))=>
  bind_execution (fma_loop_bounds iw root (shape_outer shape)) (fun '(lower,upper,step)=>
  fma_collect fuel (fma_observe_outer root memory) lower upper step)).
End Observer.

(** The last observation of a slot is the one its final store produced. *)
Fixpoint fma_find_observation (slot:floating_output_slot) (observations:list fma_slot_observation) : option fma_slot_observation :=
  match observations with
  | []=>None
  | head::tail=>match fma_find_observation slot tail with
    | Some later=>Some later
    | None=>if (floating_format_eqb (output_format slot) (output_format (observed_slot head)) &&
        Nat.eqb (output_allocation slot) (output_allocation (observed_slot head)) &&
        Z.eqb (output_offset slot) (output_offset (observed_slot head)))%bool then Some head else None end end.
