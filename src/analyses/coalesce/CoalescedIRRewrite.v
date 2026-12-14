(** Structured proposal for exact workgroup coalescing.
    Stage simulation and registration are separate from syntax construction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import execution.BoundedStructured memory.BoundedIndexArithmetic mapping.RectangularPrefixBindings affine.LaunchDimensionConstants.
Import ListNotations.
Definition coalesced_scratch_id scratch id:=existsb(Nat.eqb id)scratch.
Definition coalesced_scalar_ids scratch ids:=forallb(fun id=>negb(coalesced_scratch_id scratch id))ids.
Definition coalesced_ir_instructions items tail:=fold_right RegionDo tail items.
Definition coalesced_index_instructions setup fresh index:=
 [ScalarInstruction fresh(unsigned_index_binary_operation Mul)[index;setup];
  ScalarInstruction(fresh+1)%nat(unsigned_index_binary_operation Add)[fresh;(setup+2)%nat]].
Fixpoint coalesced_rewrite_region (groups:Z) original scratch setup fresh(region:structured_region){struct region}
 :option(structured_region*nat):=
 match region with
 |RegionEnd kind values=>if coalesced_scalar_ids scratch values then Some(region,fresh)else None
 |RegionDo instruction following=>
   match coalesced_rewrite_instruction groups original scratch setup fresh instruction with
   |Some(items,next)=>match coalesced_rewrite_region groups original scratch setup next following with
     |Some(tail,last)=>Some(coalesced_ir_instructions items tail,last)|None=>None end
   |None=>None end
 end
with coalesced_rewrite_instruction (groups:Z) original scratch setup fresh(instruction:structured_instruction){struct instruction}
 :option(list structured_instruction*nat):=
 match instruction with
 |GpuIdentityInstruction result operation []=>
   if identity_declaration_check operation &&coalesced_scalar_ids scratch[result]then
   match identity_axis operation,identity_kind operation with
   |AxisX,GpuThreadId=>Some([ScalarInstruction result(unsigned_index_binary_operation DivU)[(setup+1)%nat;setup]],fresh)
   |AxisX,GpuBlockId=>Some([generated_identity_instruction GpuBlockId fresh;
     ScalarInstruction(fresh+1)%nat(unsigned_index_binary_operation Mul)[fresh;setup];
     ScalarInstruction result(unsigned_index_binary_operation Add)[(fresh+1)%nat;(setup+2)%nat]],(fresh+2)%nat)
   |AxisX,GpuBlockDim=>Some([ScalarInstruction result(launch_index_constant(dim_x(launch_block original)))[]],fresh)
   |AxisX,GpuGridDim=>Some([ScalarInstruction result(launch_index_constant(dim_x(launch_grid original)))[]],fresh)
   |_,_=>Some([instruction],fresh)
   end else None
 |GpuIdentityInstruction _ _ _=>None
 |LoadInstruction result view indices=>
   if coalesced_scalar_ids scratch(result::indices)then
   if coalesced_scratch_id scratch view then
     match indices with
     |[index]=>Some(coalesced_index_instructions setup fresh index++
       [LoadInstruction result view[(fresh+1)%nat]],(fresh+2)%nat)
     |_=>None end
   else Some([instruction],fresh)else None
 |StoreInstruction view value indices=>
   if coalesced_scalar_ids scratch(value::indices)then
   if coalesced_scratch_id scratch view then
     match indices with
     |[index]=>Some(coalesced_index_instructions setup fresh index++
       [StoreInstruction view value[(fresh+1)%nat]],(fresh+2)%nat)
     |_=>None end
   else Some([instruction],fresh)else None
 |IfInstruction condition results types yes no=>
   if coalesced_scalar_ids scratch(condition::results)then
   match coalesced_rewrite_region groups original scratch setup fresh yes with
   |Some(changed_yes,next)=>match coalesced_rewrite_region groups original scratch setup next no with
     |Some(changed_no,last)=>Some([IfInstruction condition results types changed_yes changed_no],last)
     |None=>None end
   |None=>None end else None
 |ForInstruction lower upper step induction arguments initial results types body=>
   if coalesced_scalar_ids scratch([lower;upper;step;induction]++arguments++initial++results)then
   match coalesced_rewrite_region groups original scratch setup fresh body with
   |Some(changed,last)=>Some([ForInstruction lower upper step induction arguments initial results types changed],last)
   |None=>None end else None
 |BarrierInstruction _ operands=>if coalesced_scalar_ids scratch operands then Some([instruction],fresh)else None
 |_=>if coalesced_scalar_ids scratch(structured_instruction_identities instruction)then Some([instruction],fresh)else None
 end.
