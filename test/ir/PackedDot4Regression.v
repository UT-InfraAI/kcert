From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedPackedDot4 NormalizedTernaryDot.
Import ListNotations.
Open Scope string_scope.
Definition inputs:packed_dot4_inputs:={|pd4_left:=0;pd4_right:=1;pd4_accumulator:=2|}.
Definition lane i:packed_dot4_lane:={|pd4_shift:=3+9*i;pd4_left_shift:=4+9*i;pd4_left_byte:=5+9*i;pd4_left_signed:=6+9*i;
 pd4_right_shift:=7+9*i;pd4_right_byte:=8+9*i;pd4_right_signed:=9+9*i;pd4_product:=10+9*i;pd4_sum:=11+9*i|}.
Definition body:=flat_map (fun i=>pd4_lane_expansion inputs (2+9*i) i (lane i)) (seq 0 4).
Definition no_promises operation:=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
 primitive_results:=primitive_results operation;primitive_region_count:=primitive_region_count operation;
 primitive_static_site:=primitive_static_site operation;
 primitive_attributes:=if String.eqb (primitive_name operation) "arith.trunci" then [("overflowFlags",IntegerOverflowFlags false false)] else primitive_attributes operation|}.
Example plain_accepts:packed_dot4_shapeb {|packed_dot4_body:=body;packed_dot4_fresh_base:=0|}=true.
Proof. vm_compute;reflexivity. Qed.
Example explicit_false_flags_accept:packed_dot4_shapeb {|packed_dot4_body:=map no_promises body;packed_dot4_fresh_base:=0|}=true.
Proof. vm_compute;reflexivity. Qed.
Definition promise operation:=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
 primitive_results:=primitive_results operation;primitive_region_count:=primitive_region_count operation;
 primitive_static_site:=primitive_static_site operation;
 primitive_attributes:=if String.eqb (primitive_name operation) "arith.trunci" then [("overflowFlags",IntegerOverflowFlags true false)] else primitive_attributes operation|}.
Example overflow_promise_refuses:packed_dot4_shapeb {|packed_dot4_body:=map promise body;packed_dot4_fresh_base:=0|}=false.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions plain_accepts.
Print Assumptions explicit_false_flags_accept.
Print Assumptions overflow_promise_refuses.
