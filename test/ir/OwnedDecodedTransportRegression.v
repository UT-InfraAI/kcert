(** Finite execution identity retains bodies, entry types, and scratch layout. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import StaticAttributions.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedDecodedTransport.
From Kcert.Test.ir Require Import OwnedSourcePreparationRegression LoopUnrollHintRegression.
From Kcert.Forms.loop_unroll_hint Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Module F:=OwnedSourcePreparationRegression.
Module H:=LoopUnrollHintRegression.
Definition kernel:=owned_preparation_kernel _ _ _ _ F.prepared.
Definition changed region parameters attributions properties:=
 {|decoded_function_symbol:=decoded_function_symbol kernel;decoded_function_role:=decoded_function_role kernel;
 decoded_function_parameters:=parameters;decoded_function_returns:=decoded_function_returns kernel;
 decoded_function_attributions:=attributions;decoded_function_properties:=properties;decoded_function_region:=region|}.
Definition with_body body:=changed
 {|decoded_argument_ids:=decoded_argument_ids(decoded_function_region kernel);
 decoded_argument_types:=decoded_argument_types(decoded_function_region kernel);
 decoded_local_environment:=decoded_local_environment(decoded_function_region kernel);decoded_body:=body|}
 (decoded_function_parameters kernel)(decoded_function_attributions kernel)(decoded_function_properties kernel).
Definition same first second:=if decoded_kernel_runtime_eq_dec first second then true else false.
Example exact_decoded_body_accepted:same kernel kernel=true.
Proof. vm_compute;reflexivity. Qed.
Example changed_return_values_refused:same kernel(with_body(RegionEnd ReturnExit[5%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example changed_terminator_refused:same kernel(with_body(RegionEnd YieldExit[]))=false.
Proof. vm_compute;reflexivity. Qed.
Example changed_caller_signature_refused:same kernel(changed(decoded_function_region kernel)[]
 (decoded_function_attributions kernel)(decoded_function_properties kernel))=false.
Proof. vm_compute;reflexivity. Qed.
Example removed_scratch_refused:same kernel(changed(decoded_function_region kernel)
 (decoded_function_parameters kernel)[](decoded_function_properties kernel))=false.
Proof. vm_compute;reflexivity. Qed.
Example changed_launch_assertion_refused:same kernel(changed(decoded_function_region kernel)
 (decoded_function_parameters kernel)(decoded_function_attributions kernel)
 {|property_visibility:=None;property_known_block:=Some(F.dims 1%Z 1%Z 1%Z);property_known_grid:=None|})=false.
Proof. vm_compute;reflexivity. Qed.
Definition branch:=NormalizedIfInstruction H.hint_loop H.hint_body H.hint_body.
Definition nested:=NormalizedRegion
 {|normalized_block_count:=1;normalized_block_arguments:=[];normalized_region_attributes:=[]|}
 (NormalizedDo(NormalizedForInstruction H.hint_loop H.hint_body)(NormalizedEnd F.returns)).
Example true_branch_loop_is_found:
 unroll_hint_instruction 4[0%nat;0%nat](NormalizedIfInstruction H.hint_loop nested H.hint_body)=
 Some(NormalizedIfInstruction H.hint_loop
 (NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=[];normalized_region_attributes:=[]|}
 (NormalizedDo(NormalizedForInstruction(unroll_hint_operation 4 H.hint_loop)H.hint_body)(NormalizedEnd F.returns)))H.hint_body).
Proof. reflexivity. Qed.
Example false_branch_loop_is_found:
 match unroll_hint_instruction 8[1%nat;0%nat](NormalizedIfInstruction H.hint_loop H.hint_body nested)with
 |Some _=>true|None=>false end=true.
Proof. reflexivity. Qed.
Example other_branch_number_is_refused:
 unroll_hint_instruction 4[2%nat;0%nat](NormalizedIfInstruction H.hint_loop nested nested)=None.
Proof. reflexivity. Qed.
