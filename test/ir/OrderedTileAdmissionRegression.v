From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes NormalizedTypes NormalizedStructured SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import contextual.ContextualAdmission readonly.ReadonlyTerminalLoopSafety.
From Kcert.Test.ir Require Import OrderedTileRewriteRegression.
From Kcert.Forms.loop_tile_ordered Require Import Eligibility Checked.
Import ListNotations.
Open Scope Z_scope.
Definition fixture_launch:launch_shape:={|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition floating_fixture_facts:admission_facts:=
 [(0%nat,AdmissionIndex 0 32);(1%nat,AdmissionIndex 0 4097);(2%nat,AdmissionIndex 32 33);
 (3%nat,AdmissionFloating Binary32);(8%nat,AdmissionIntegerConstant W1 1)].
Definition scoped_tiled_loop_admitted:=match floating_fixture_rewrite with Some body=>
 match decode_normalized_body Index64 floating_fixture_types FunctionTerminator[FloatingType Binary32;ScalarType(Integer W1)]body with
 |Some(RegionDo(ForInstruction lower upper step induction arguments initial results types local)_)=>
 match certify_terminal_value_loop Index64(launch_context_scope fixture_launch)(certify_contextual_launch_instruction Index64 fixture_launch)
 floating_fixture_facts lower upper step induction arguments initial results types local with Some _=>true|None=>false end
 |_=>false end|None=>false end.
Example scoped_tiled_loop_has_finite_admission:scoped_tiled_loop_admitted=true.
Proof. vm_compute;reflexivity. Qed.

Definition floating_source_tile_cap width stride bound facts:=
 match decode_normalized_body Index64 floating_fixture_types FunctionTerminator[FloatingType Binary32;ScalarType(Integer W1)]
 (NormalizedDo(NormalizedForInstruction floating_fixture_header floating_fixture_body)floating_fixture_return)with
 |Some(RegionDo instruction _)=>ordered_tile_source_cap Index64 facts bound width stride instruction
 |_=>None end.
Example source_facts_supply_tile_premises:
 floating_source_tile_cap 4 32 100 floating_fixture_facts=Some 4097.
Proof. vm_compute;reflexivity. Qed.
Example source_tile_rejects_bad_widths:
 map(fun width=>floating_source_tile_cap width 32 100 floating_fixture_facts)[0;1;65]%nat=[None;None;None].
Proof. vm_compute;reflexivity. Qed.
Example source_tile_rejects_stride_mismatch:
 floating_source_tile_cap 4 16 100 floating_fixture_facts=None.
Proof. vm_compute;reflexivity. Qed.
Example source_tile_rejects_signed_boundary:
 floating_source_tile_cap 4 32 100[(0%nat,AdmissionIndex 0 32);(1%nat,AdmissionIndex 0(scalar_half Index64 Index-32));
 (2%nat,AdmissionIndex 32 33);(3%nat,AdmissionFloating Binary32);(8%nat,AdmissionIntegerConstant W1 1)]=None.
Proof. vm_compute;reflexivity. Qed.
Example source_tile_rejects_unbounded_old_identities:
 floating_source_tile_cap 4 32 5 floating_fixture_facts=None.
Proof. vm_compute;reflexivity. Qed.
Example source_tile_rejects_missing_carry_type:
 floating_source_tile_cap 4 32 100[(0%nat,AdmissionIndex 0 32);(1%nat,AdmissionIndex 0 4097);(2%nat,AdmissionIndex 32 33);
 (8%nat,AdmissionIntegerConstant W1 1)]=None.
Proof. vm_compute;reflexivity. Qed.
Example source_tile_rejects_induction_argument_collision:
 ordered_tile_source_cap Index64 floating_fixture_facts 100 4 32
 (ForInstruction 0 1 2 5[5;9]%nat[3;8]%nat[6;10]%nat[FloatingType Binary32;ScalarType(Integer W1)](RegionEnd YieldExit[5;9]%nat))=None.
Proof. vm_compute;reflexivity. Qed.

Definition checked_floating_tile rewrite:=
 match decode_normalized_body Index64 floating_fixture_types FunctionTerminator[FloatingType Binary32;ScalarType(Integer W1)]
 (NormalizedDo(NormalizedForInstruction floating_fixture_header floating_fixture_body)floating_fixture_return),rewrite with
 |Some(RegionDo source _),Some region=>
 match decode_normalized_body Index64 floating_fixture_types FunctionTerminator[FloatingType Binary32;ScalarType(Integer W1)]region with
 |Some(RegionDo candidate _)=>match certify_ordered_tile_local Index64(launch_context_scope fixture_launch)floating_fixture_facts 100 4 32
 (certify_contextual_launch_instruction Index64 fixture_launch)source candidate with Some _=>true|None=>false end
 |_=>false end|_,_=>false end.
Example checked_compiler_constructs_local_tiling:checked_floating_tile floating_fixture_rewrite=true.
Proof. vm_compute;reflexivity. Qed.
Example checked_compiler_rejects_unrewritten_candidate:
 checked_floating_tile(Some(NormalizedDo(NormalizedForInstruction floating_fixture_header floating_fixture_body)floating_fixture_return))=false.
Proof. vm_compute;reflexivity. Qed.
