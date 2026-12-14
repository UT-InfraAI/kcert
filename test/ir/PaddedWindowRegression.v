From Stdlib Require Import ZArith.ZArith.
From Kcert.Analyses Require Import base.PaddedWindow.
Open Scope Z_scope.
Example pool_first_lane_padded : window_validb 24 0 1 4 0 3=false.
Proof. reflexivity. Qed.
Example pool_first_live_lane : window_safe_address 24 0 1 4 2 3=2.
Proof. reflexivity. Qed.
Example pool_last_lane_padded : window_validb 24 10 1 4 7 3=false.
Proof. reflexivity. Qed.
Example pool_smallest_length : window_safe_address 14 0 1 4 7 3=3.
Proof. reflexivity. Qed.
Example other_boundary_window : window_safe_address 7 2 2 2 1 1=3.
Proof. reflexivity. Qed.
Example original_last_output : window_safe_address 65536 65522 1 4 0 3=65518.
Proof. reflexivity. Qed.
