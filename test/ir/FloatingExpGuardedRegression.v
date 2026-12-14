(** Bit-level edge cases, with independent CPU libm fmaf trace expectations. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingExpGuarded.
Open Scope Z_scope.
Example exp_guarded_edge_0:fp32_exp_guarded 0=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_1:fp32_exp_guarded 2147483648=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_2:fp32_exp_guarded 1=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_3:fp32_exp_guarded 2147483649=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_4:fp32_exp_guarded 8388607=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_5:fp32_exp_guarded 2155872255=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_6:fp32_exp_guarded 2139095039=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_7:fp32_exp_guarded 4286578687=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_8:fp32_exp_guarded 2139095040=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_9:fp32_exp_guarded 4286578688=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_10:fp32_exp_guarded 2143289635=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_11:fp32_exp_guarded 4290773556=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_12:fp32_exp_guarded 2141192483=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_13:fp32_exp_guarded 4288676677=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_14:fp32_exp_guarded 1065353216=Some 1076754563.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_15:fp32_exp_guarded 3212836864=Some 1052531327.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_16:fp32_exp_guarded 897581055=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_17:fp32_exp_guarded 3045064703=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_18:fp32_exp_guarded 897581056=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_19:fp32_exp_guarded 3045064704=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_20:fp32_exp_guarded 897581057=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_21:fp32_exp_guarded 3045064705=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_22:fp32_exp_guarded 1120927743=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_23:fp32_exp_guarded 3268411391=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_24:fp32_exp_guarded 1120927744=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_25:fp32_exp_guarded 3268411392=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_26:fp32_exp_guarded 1120927745=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_27:fp32_exp_guarded 3268411393=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_28:fp32_exp_guarded 1118961663=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_29:fp32_exp_guarded 3266445311=Some 1589520.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_30:fp32_exp_guarded 1118961664=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_31:fp32_exp_guarded 3266445312=Some 1589497.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_32:fp32_exp_guarded 1118961665=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_33:fp32_exp_guarded 3266445313=Some 1589497.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_34:fp32_exp_guarded 1118925335=Some 2139094912.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_35:fp32_exp_guarded 3266408983=Some 2097168.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_36:fp32_exp_guarded 1118925336=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_37:fp32_exp_guarded 3266408984=Some 2097152.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_38:fp32_exp_guarded 1118925337=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_39:fp32_exp_guarded 3266408985=Some 2097120.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_40:fp32_exp_guarded 1120924083=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_41:fp32_exp_guarded 3268407731=Some 1.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_42:fp32_exp_guarded 1120924084=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_43:fp32_exp_guarded 3268407732=Some 1.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_44:fp32_exp_guarded 1120924085=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_edge_45:fp32_exp_guarded 3268407733=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_negative_raw_refused:fp32_exp_guarded (-1)=None.
Proof. vm_compute;reflexivity. Qed.
Example exp_guarded_capacity_refused:fp32_exp_guarded 4294967296=None.
Proof. vm_compute;reflexivity. Qed.
