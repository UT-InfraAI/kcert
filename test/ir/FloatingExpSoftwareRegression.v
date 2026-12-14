(** Candidate engine only: exact strict-arithmetic trace, no exp error-policy admission. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingExpSoftware.
Open Scope Z_scope.
Example exp_software_boundary_0 : fp32_exp_software 0=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_1 : fp32_exp_software 2147483648=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_2 : fp32_exp_software 1=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_3 : fp32_exp_software 2147483649=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_4 : fp32_exp_software 8388607=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_5 : fp32_exp_software 2155872255=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_6 : fp32_exp_software 8388608=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_7 : fp32_exp_software 2155872256=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_8 : fp32_exp_software 2139095039=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_9 : fp32_exp_software 4286578687=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_10 : fp32_exp_software 2139095040=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_11 : fp32_exp_software 4286578688=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_12 : fp32_exp_software 2143289635=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_13 : fp32_exp_software 4290773556=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_14 : fp32_exp_software 2141192483=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_15 : fp32_exp_software 4288676677=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_16 : fp32_exp_software 1065353216=Some 1076754563.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_17 : fp32_exp_software 3212836864=Some 1052531327.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_18 : fp32_exp_software 1120927744=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_19 : fp32_exp_software 3268411392=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_20 : fp32_exp_software 1118961664=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_21 : fp32_exp_software 3266445312=Some 1589497.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_22 : fp32_exp_software 1120927743=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_23 : fp32_exp_software 1120927745=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_24 : fp32_exp_software 3268411391=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_25 : fp32_exp_software 3268411393=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_26 : fp32_exp_software 1118961663=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_27 : fp32_exp_software 1118961665=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_28 : fp32_exp_software 3266445311=Some 1589520.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_29 : fp32_exp_software 3266445313=Some 1589497.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_30 : fp32_exp_software 1118925335=Some 2139094912.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_31 : fp32_exp_software 1118925337=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_32 : fp32_exp_software 3266408983=Some 2097168.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_33 : fp32_exp_software 3266408985=Some 2097120.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_34 : fp32_exp_software 1065353215=Some 1076754563.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_35 : fp32_exp_software 1065353217=Some 1076754563.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_36 : fp32_exp_software 3212836863=Some 1052531327.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_37 : fp32_exp_software 3212836865=Some 1052531327.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_38 : fp32_exp_software 3593909966=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_39 : fp32_exp_software 1786464050=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_40 : fp32_exp_software 3110298897=Some 1065349632.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_41 : fp32_exp_software 3977539558=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_42 : fp32_exp_software 3428930396=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_43 : fp32_exp_software 2050990586=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_44 : fp32_exp_software 3080959277=Some 1065352960.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_45 : fp32_exp_software 863501126=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_46 : fp32_exp_software 3003365278=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_47 : fp32_exp_software 1983925743=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_48 : fp32_exp_software 2938365838=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_49 : fp32_exp_software 446466829=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_50 : fp32_exp_software 1394299605=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_51 : fp32_exp_software 1119842962=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_52 : fp32_exp_software 3642550907=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_53 : fp32_exp_software 2498630035=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_54 : fp32_exp_software 2964994454=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_55 : fp32_exp_software 1890643589=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_56 : fp32_exp_software 2115405934=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_57 : fp32_exp_software 1587924494=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_58 : fp32_exp_software 370703002=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_59 : fp32_exp_software 1808878598=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_60 : fp32_exp_software 2629600780=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_61 : fp32_exp_software 1979843518=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_62 : fp32_exp_software 461075686=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_63 : fp32_exp_software 1188322237=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_64 : fp32_exp_software 2800402080=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_65 : fp32_exp_software 3750462315=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_66 : fp32_exp_software 4064814091=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_67 : fp32_exp_software 2146726746=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_68 : fp32_exp_software 2470519858=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_69 : fp32_exp_software 2602450976=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_70 : fp32_exp_software 4186350503=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_71 : fp32_exp_software 2099415182=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_72 : fp32_exp_software 2916053766=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_73 : fp32_exp_software 802025724=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_74 : fp32_exp_software 1052917790=Some 1069223758.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_75 : fp32_exp_software 1131643006=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_76 : fp32_exp_software 1193542030=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_77 : fp32_exp_software 1927404627=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_78 : fp32_exp_software 2481072499=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_79 : fp32_exp_software 994820800=Some 1065379362.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_80 : fp32_exp_software 2853237041=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_81 : fp32_exp_software 1114148846=Some 1768647487.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_82 : fp32_exp_software 2369244479=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_83 : fp32_exp_software 2670270916=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_84 : fp32_exp_software 2648155553=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_85 : fp32_exp_software 698337496=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_86 : fp32_exp_software 1967679064=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_87 : fp32_exp_software 826116598=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_88 : fp32_exp_software 1969915162=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_89 : fp32_exp_software 3855656092=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_90 : fp32_exp_software 2467967080=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_91 : fp32_exp_software 1754631957=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_92 : fp32_exp_software 1759212890=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_93 : fp32_exp_software 52339007=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_94 : fp32_exp_software 486653274=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_95 : fp32_exp_software 544182888=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_96 : fp32_exp_software 2075589813=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_97 : fp32_exp_software 807375997=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_98 : fp32_exp_software 233014656=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_99 : fp32_exp_software 2394908636=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_100 : fp32_exp_software 3944380389=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example exp_software_boundary_101 : fp32_exp_software 2785857562=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example exp_invalid_negative : fp32_exp_software (-1)=None. Proof. reflexivity. Qed.
Example exp_invalid_capacity : fp32_exp_software 4294967296=None. Proof. reflexivity. Qed.
