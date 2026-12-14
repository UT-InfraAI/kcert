(** Decode-back regression for the persistent LSTM kernel (M11) at #35's shape:
    H = 256, B = 10, T = 512, one direction, U = 4, S = 8, BS = 2, NT = 256 (the v7 prototype's
    u4 x2 configuration: 64 blocks). The normalized function decodes to exactly
    [persistent_body (rnn_spec dims)], and the grid barrier decodes to the ["grid"] barrier at site 4. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR FloatingMode FloatingOps NormalizedTypes NormalizedPrimitive NormalizedStructured
  NormalizedDeclarations StaticTypes.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnNormalized.
Import ListNotations.
Open Scope string_scope.

(** Test bodies (FP32 add / FMA only, [body_tag] ids): gates [gh + gx] (candidate: [fma gh gx gh]); the cell
    [c' = fma(f, c, i)], [h' = fma(o, c', g)]. *)
Definition t_act (candidate : bool) : list structured_instruction :=
  if candidate then [FloatingInstruction (body_id 1) (FloatFMA Binary32 NearestEven) [id_gh; id_agx; id_gh]]
  else [FloatingInstruction (body_id 1) (FloatBinary Binary32 NearestEven ComputeAdd) [id_gh; id_agx]].
Definition t_cell : list structured_instruction :=
  [FloatingInstruction (body_id 1) (FloatFMA Binary32 NearestEven) [id_aval 1; id_cold; id_aval 0];
   FloatingInstruction (body_id 2) (FloatFMA Binary32 NearestEven) [id_aval 3; body_id 1; id_aval 2]].

Definition dims35 : rnn_dims := {|
  rd_lstm := true; rd_hidden := 256; rd_batch := 10; rd_units := 4; rd_slices := 8; rd_groups := 2;
  rd_threads := 256; rd_steps := 512; rd_gx_t := 10 * 1024; rd_gx_b := 1024; rd_out_t := 10 * 256; rd_out_b := 256;
  rd_act := t_act; rd_act_out := fun _ => body_id 1; rd_cell := t_cell; rd_cell_h := body_id 2; rd_cell_c := body_id 1 |}.

Definition f35 := rnn_normalized_function dims35 1 (fun _ => None) "rnn_persistent" [].

Example rnn35_encodes : match f35 with Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Example rnn35_decodes_back :
  match f35 with Some f => rnn_decodes_back dims35 Index64 f | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

(** The grid barrier primitive alone. *)
Example grid_barrier_decodes :
  option_map fst (decode_normalized_primitive Index64 empty_type_environment (nprim "kcert.grid_barrier" [] [] [] 0 4%N)) =
  Some (BarrierInstruction {|barrier_site:=4%N;barrier_operand_types:=[];barrier_result_types:=[];
    barrier_properties:=["grid"]|} []).
Proof. vm_compute. reflexivity. Qed.
