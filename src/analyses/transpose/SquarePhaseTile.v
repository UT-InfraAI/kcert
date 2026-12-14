(** Square stride-two phase planes with either a one-cell odd crop or no
    crop. The two sealed instantiations have original output sides 513
    and 130; this proof applies to every positive phase side. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Kcert.Analyses Require Import samefusion.StripedNhwcTranspose.

Open Scope nat_scope.

Inductive square_phase_layout := OddCrop | EvenUncropped.

Definition sqp_phase_side layout := match layout with OddCrop=>257 | EvenUncropped=>65 end.
Definition sqp_output_side layout := match layout with OddCrop=>513 | EvenUncropped=>130 end.
Definition sqp_channels layout := match layout with OddCrop=>64 | EvenUncropped=>128 end.
Definition sqp_plane layout := sqp_phase_side layout * sqp_phase_side layout.
Definition sqp_output_plane layout := sqp_output_side layout * sqp_output_side layout.

Definition sqp_crop layout parity := match layout with OddCrop=>parity | EvenUncropped=>0 end.
Definition sqp_axis layout coordinate := coordinate / 2 + sqp_crop layout (coordinate mod 2).

Theorem sqp_axis_in_phase layout coordinate : coordinate < sqp_output_side layout ->
  sqp_axis layout coordinate < sqp_phase_side layout.
Proof.
  destruct layout; unfold sqp_axis, sqp_crop, sqp_output_side, sqp_phase_side;
    pose proof (Nat.div_mod_eq coordinate 2);
    pose proof (Nat.mod_upper_bound coordinate 2 ltac:(lia)); lia.
Qed.

Definition sqp_cropped_pixel layout h w := sqp_axis layout h * sqp_phase_side layout + sqp_axis layout w.

Theorem sqp_crop_in_plane layout h w : h < sqp_output_side layout -> w < sqp_output_side layout ->
  sqp_cropped_pixel layout h w < sqp_plane layout.
Proof.
  intros H W. pose proof (sqp_axis_in_phase layout h H). pose proof (sqp_axis_in_phase layout w W).
  unfold sqp_cropped_pixel, sqp_plane. destruct layout; unfold sqp_phase_side in *; lia.
Qed.

Definition sqp_phase_number h w := 2 * (h mod 2) + w mod 2.
Definition sqp_global_input layout batch h w channel :=
  (batch * sqp_plane layout + sqp_cropped_pixel layout h w) * sqp_channels layout + channel.

(** All four scalar source alternatives are total within an image because
    they wrap their local coordinates. The selected plane needs no wrap. *)
Theorem sqp_selected_address layout batch h w channel :
  h < sqp_output_side layout -> w < sqp_output_side layout ->
  (batch * sqp_plane layout + sqp_cropped_pixel layout h w mod sqp_plane layout) * sqp_channels layout + channel =
  sqp_global_input layout batch h w channel.
Proof.
  intros H W. unfold sqp_global_input.
  now rewrite Nat.mod_small by (exact (sqp_crop_in_plane layout h w H W)).
Qed.

Theorem sqp_input_quad layout batch batches h w channel_quad :
  h < sqp_output_side layout -> w < sqp_output_side layout -> batch < batches ->
  4 * channel_quad + 3 < sqp_channels layout ->
  sqp_global_input layout batch h w (4*channel_quad) mod 4 = 0 /\
  sqp_global_input layout batch h w (4*channel_quad) + 3 < batches * sqp_plane layout * sqp_channels layout.
Proof.
  intros H W Batch Channel. pose proof (sqp_crop_in_plane _ _ _ H W) as P.
  unfold sqp_global_input. destruct layout; unfold sqp_plane, sqp_phase_side, sqp_channels in *.
  - split; [|lia].
    replace ((batch*(257*257)+sqp_cropped_pixel OddCrop h w)*64+4*channel_quad) with
      (((batch*(257*257)+sqp_cropped_pixel OddCrop h w)*16+channel_quad)*4) by lia.
    apply Nat.Div0.mod_mul.
  - split; [|lia].
    replace ((batch*(65*65)+sqp_cropped_pixel EvenUncropped h w)*128+4*channel_quad) with
      (((batch*(65*65)+sqp_cropped_pixel EvenUncropped h w)*32+channel_quad)*4) by lia.
    apply Nat.Div0.mod_mul.
Qed.

(** The even layout preserves four-word destination alignment. An odd
    plane can cross an alignment boundary between channels and uses
    individual NCHW stores. *)
Theorem sqp_even_output_quad row quad : 4*quad+3 < sqp_output_plane EvenUncropped ->
  (row*sqp_output_plane EvenUncropped+4*quad) mod 4 = 0 /\
  row*sqp_output_plane EvenUncropped+4*quad+3 < (row+1)*sqp_output_plane EvenUncropped.
Proof.
  intro Q. unfold sqp_output_plane,sqp_output_side in *.
  split; [|lia].
  replace (row*(130*130)+4*quad) with ((row*4225+quad)*4) by lia. apply Nat.Div0.mod_mul.
Qed.

(** Grid-stride indices partition the image and channel groups; the local
    shared tile still has the load and store owners of ActivatedTransposeTile. *)
Definition sqp_tile_index chunks groups batch chunk channel_group :=
  (batch * chunks + chunk) * groups + channel_group.

Theorem sqp_tile_coordinates chunks groups batch chunk channel_group :
  chunk < chunks -> channel_group < groups ->
  let index := sqp_tile_index chunks groups batch chunk channel_group in
  index mod groups = channel_group /\ index / groups / chunks = batch /\
  index / groups mod chunks = chunk.
Proof.
  intros Chunk Channel. unfold sqp_tile_index. cbn zeta.
  destruct (snt_div_mod_base groups (batch*chunks+chunk) channel_group Channel) as [Image C].
  rewrite Image, C. split; [reflexivity|]. now apply snt_div_mod_base.
Qed.
