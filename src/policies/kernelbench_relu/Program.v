(** * Fixed-shape ReLU configurations for the compiler experiment.
    Every configuration covers the original KernelBench shape exactly.
    The program changes scalar ownership and launch dimensions only. *)
From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Launch.
Open Scope string_scope.
Open Scope Z_scope.

Inductive relu_block := Block128 | Block256 | Block512.
Inductive relu_items := Items1 | Items4 | Items8.
Record relu_program := {
  program_block : relu_block;
  program_items : relu_items;
}.
Definition relu_count : Z := 1610612736.
Definition relu_block_threads block : Z :=
  match block with Block128=>128 | Block256=>256 | Block512=>512 end.
Definition relu_item_count items : nat :=
  match items with Items1=>1%nat | Items4=>4%nat | Items8=>8%nat end.
Definition relu_threads program := relu_block_threads (program_block program).
Definition relu_items_nat program := relu_item_count (program_items program).
Definition relu_items_count program : Z := Z.of_nat (relu_items_nat program).
Definition relu_program_tile program :=
  relu_threads program * relu_items_count program.
Definition relu_grid program := relu_count / relu_program_tile program.
Definition relu_shape program : launch_shape :=
  {|launch_grid:={|dim_x:=relu_grid program;dim_y:=1;dim_z:=1|};
    launch_block:={|dim_x:=relu_threads program;dim_y:=1;dim_z:=1|}|}.
Definition relu_baseline : relu_program :=
  {|program_block:=Block256;program_items:=Items1|}.
Definition relu_prior_winner : relu_program :=
  {|program_block:=Block128;program_items:=Items4|}.

Theorem relu_configuration_dimensions : forall program,
  0 < relu_threads program <= 512 /\
  0 < relu_items_count program <= 8 /\
  0 < relu_grid program < 2147483648 /\
  relu_grid program * relu_program_tile program = relu_count.
Proof. intros [block items];destruct block,items;vm_compute;repeat split;congruence. Qed.

Lemma relu_threads_positive : forall program,0<relu_threads program.
Proof. intros;pose proof (relu_configuration_dimensions program);lia. Qed.
Lemma relu_items_positive : forall program,0<relu_items_count program.
Proof. intros;pose proof (relu_configuration_dimensions program);lia. Qed.
Lemma relu_grid_positive : forall program,0<relu_grid program.
Proof. intros;pose proof (relu_configuration_dimensions program);lia. Qed.
Lemma relu_grid_exact : forall program,
  relu_grid program * relu_threads program * relu_items_count program=relu_count.
Proof. intros;pose proof (relu_configuration_dimensions program);unfold relu_program_tile in *;nia. Qed.

Definition relu_set_block program block : relu_program :=
  {|program_block:=block;program_items:=program_items program|}.
Definition relu_set_items program items : relu_program :=
  {|program_block:=program_block program;program_items:=items|}.
Definition relu_rewrite program name : option relu_program :=
  if String.eqb name "block128" then Some (relu_set_block program Block128)
  else if String.eqb name "block256" then Some (relu_set_block program Block256)
  else if String.eqb name "block512" then Some (relu_set_block program Block512)
  else if String.eqb name "coarsen1" then Some (relu_set_items program Items1)
  else if String.eqb name "coarsen4" then Some (relu_set_items program Items4)
  else if String.eqb name "coarsen8" then Some (relu_set_items program Items8)
  else None.
