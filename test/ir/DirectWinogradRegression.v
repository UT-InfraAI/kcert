From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingBits NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref WinogradConv OrderedPhaseConv Tf32PhaseConvContraction.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.winograd Require Import WinogradRecipe DirectShape.
From Kcert.Analyses.rewrite Require Import NormalizedFunctionBody.
From Kcert.Forms.rnn_persistent Require Import RnnNormalized.
From Kcert.Forms.winograd_f2x2_3x3 Require Import Rewrite WeightPack.
Import ListNotations.
Open Scope nat_scope.

Definition pack_schema := {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[(0,1)]|}.

Example asymmetric_pack_accepted :
  winograd_pack_check 2 5 pack_schema (winograd_pack_function 2 5)=true.
Proof. vm_compute. reflexivity. Qed.

Example wrong_orientation_refused :
  winograd_pack_check 5 2 pack_schema (winograd_pack_function 2 5)=false.
Proof. vm_compute. reflexivity. Qed.

Definition test_geometry step filter width groups outw :=
  {|xq_groups:=groups; xq_group:={|tq_out_channels:=5;tq_in_channels:=2;tq_depth:=1;tq_height:=6;tq_width:=width;
     tq_kernel_d:=1;tq_kernel_h:=filter;tq_kernel_w:=filter;tq_step_d:=1;tq_step_h:=step;tq_step_w:=1;
     tq_dilation_d:=1;tq_dilation_h:=1;tq_dilation_w:=1;tq_pad_d:=0;tq_pad_h:=0;tq_pad_w:=0;
     tq_out_d:=1;tq_out_h:=4;tq_out_w:=outw|}|}.
Definition test_shape := {|wg_oc:=5;wg_ic:=2;wg_height:=6;wg_width:=8;wg_pad_h:=0;wg_pad_w:=0|}.
Example accepts_2d : winograd_check_shape 2 (test_geometry 1 3 8 1 6)=inl test_shape.
Proof. reflexivity. Qed.
Example rejects_stride : winograd_check_shape 2 (test_geometry 2 3 8 1 6)=inr WinogradStride.
Proof. reflexivity. Qed.
Example rejects_filter : winograd_check_shape 2 (test_geometry 1 5 8 1 6)=inr WinogradFilter.
Proof. reflexivity. Qed.
Example rejects_groups : winograd_check_shape 2 (test_geometry 1 3 8 2 6)=inr WinogradGroups.
Proof. reflexivity. Qed.
Example rejects_tail : winograd_check_shape 2 (test_geometry 1 3 7 1 5)=inr WinogradTail.
Proof. reflexivity. Qed.

Definition test_view size := NormalizedFloatingMemref Binary32 GlobalSpace [Some size] NormalizedIdentity.
Definition test_params := [(0,test_view 96);(1,test_view 90);(2,test_view 120);(3,nix)].
Definition test_kernel body := {|
  function_operation:="gpu.func";function_symbol:="conv";function_parameters:=test_params;
  function_returns:=[];function_workgroup:=[];function_private:=[];function_attributes:=[("gpu.kernel",UnitDeclaration)];
  function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
  function_body:=region_of test_params body|}.
Definition test_generated_recipe :=
  let original := test_kernel (NormalizedEnd (nprim "gpu.return" [] [] [] 0 0)) in
  match winograd_body test_shape (0,1,2,3) original with
  | Some body => match decode_normalized_function Index64 (test_kernel body) with
    | Some fn => option_map (fun '(syntax,ids,shape,args)=>(shape,args)) (wg_source_recipe fn)
    | None=>None end
  | None=>None end.
Example generated_winograd_accepted : test_generated_recipe=Some (test_shape,(0,1,2,3)).
Proof. vm_compute. reflexivity. Qed.
