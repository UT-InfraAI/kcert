(** Approved OCaml extraction representations, used by Export.v. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lists.List.
From Stdlib Require Extraction.
From Kcert.Spec.target Require Import HardwareArithmetic.

(** Extract to OCaml *)
Extraction Language OCaml.

(** Target primitive extraction for fast arithmetic *)
Extract Inductive bool => "bool" [ "true" "false" ].
Extract Inductive option => "option" [ "Some" "None" ].
Extract Inductive list => "list" [ "[]" "(::)" ].
Extract Inductive prod => "(*)" [ "(,)" ].

(** Tail-recursive realizers of list and string concatenation (#420). The
    extracted structural recursions use one stack frame per element of the
    left operand. Modeled execution traces and TF32 emissions with deep
    contractions are long enough to overflow the default 8 MiB stack. Each
    realizer reverses the left operand onto an accumulator and then reverses
    it onto the right operand, so it returns the same list or string as the
    Rocq definition with constant stack use. *)
Extract Constant app => "(fun l m -> List.rev_append (List.rev l) m)".
Extract Constant String.append => "(fun s1 s2 -> let rec onto acc s = match s with EmptyString -> acc | String (c, rest) -> onto (String (c, acc)) rest in onto s2 (onto EmptyString s1))".

(** Naturals are machine integers. Operations that can grow fail instead of
    wrapping, so every result is the exact natural or the request is rejected.
    A run that could complete with unary naturals never reaches the bound.
    Division and modulo keep the Rocq results for a zero divisor.
    [Nat] below is [PeanoNat.Nat]; the core also calls [Init.Nat] directly. *)
Extract Inductive nat => "int"
  [ "0" "(fun n -> if n = Stdlib.max_int then Stdlib.failwith ""natural overflow"" else n + 1)" ]
  "(fun zero successor n -> if n = 0 then zero () else successor (n - 1))".
Extract Constant Init.Nat.add => "(fun n m -> let sum = n + m in if sum < n then Stdlib.failwith ""natural overflow"" else sum)".
Extract Constant Init.Nat.mul => "(fun n m -> if n <> 0 && m > Stdlib.max_int / n then Stdlib.failwith ""natural overflow"" else n * m)".
Extract Constant Init.Nat.sub => "(fun n m -> if n <= m then 0 else n - m)".
Extract Constant Init.Nat.pred => "(fun n -> if n = 0 then 0 else n - 1)".
Extract Constant Init.Nat.div => "(fun n m -> if m = 0 then 0 else n / m)".
Extract Constant Init.Nat.modulo => "(fun n m -> if m = 0 then n else n mod m)".
Extract Constant Init.Nat.eqb => "(fun (n:int) m -> n = m)".
Extract Constant Init.Nat.leb => "(fun (n:int) m -> n <= m)".
Extract Constant Init.Nat.ltb => "(fun (n:int) m -> n < m)".
Extract Constant Init.Nat.compare => "(fun (n:int) m -> if n = m then Eq else if n < m then Lt else Gt)".
Extract Constant Init.Nat.max => "(fun (n:int) m -> if n < m then m else n)".
Extract Constant Init.Nat.min => "(fun (n:int) m -> if n < m then n else m)".
Extract Constant Nat.add => "(fun n m -> let sum = n + m in if sum < n then Stdlib.failwith ""natural overflow"" else sum)".
Extract Constant Nat.mul => "(fun n m -> if n <> 0 && m > Stdlib.max_int / n then Stdlib.failwith ""natural overflow"" else n * m)".
Extract Constant Nat.sub => "(fun n m -> if n <= m then 0 else n - m)".
Extract Constant Nat.pred => "(fun n -> if n = 0 then 0 else n - 1)".
Extract Constant Nat.div => "(fun n m -> if m = 0 then 0 else n / m)".
Extract Constant Nat.modulo => "(fun n m -> if m = 0 then n else n mod m)".
Extract Constant Nat.eqb => "(fun (n:int) m -> n = m)".
Extract Constant Nat.leb => "(fun (n:int) m -> n <= m)".
Extract Constant Nat.ltb => "(fun (n:int) m -> n < m)".
Extract Constant Nat.compare => "(fun (n:int) m -> if n = m then Eq else if n < m then Lt else Gt)".
Extract Constant Nat.max => "(fun (n:int) m -> if n < m then m else n)".
Extract Constant Nat.min => "(fun (n:int) m -> if n < m then n else m)".
Extract Constant Nat.eq_dec => "(fun (n:int) m -> if n = m then Left else Right)".

(** The target library computes the declared hardware arithmetic with the
    witness model [fp32_witness_hardware] of spec/target/HardwareArithmetic.v,
    whose properties spec/numerics/FloatingHardwareConsistency.v proves. Its
    functions are defined with exact integer comparisons that are too large to
    evaluate, so the CPU model realizes them directly: [fp32_ex2_nearest]
    by the nearest FP32 value of [2^t] (libm [exp2] in double precision, then
    one rounding to FP32, except for the twelve words of
    study/compiler_requests/fp32-hw-approx/evidence/ex2_exception_table.txt,
    whose double value lies within 2^-50 of an FP32 rounding boundary and
    whose results were computed with 300-bit arithmetic) with the documented
    special values, and [fp32_rcp_nearest] by
    the correctly rounded FP32 [1/b] (the double quotient rounded once to FP32,
    which is exact rounding since 53 >= 2*24+2). NaN results are the canonical
    NaN. [fp32_lg2_nearest] (#373) is realized by the correctly rounded FP32
    [log2 a] (libm [log2] in double precision, then one rounding to FP32,
    except for the 138 words of
    study/compiler_requests/fp32-hw-approx/evidence/lg2_exception_table.txt,
    whose double value lies within 2^-50 of an FP32 rounding boundary and
    whose results were computed with 300-bit arithmetic) with the documented
    special values: NaN and negative inputs give the canonical NaN, both zeros
    [-inf] and [+inf] gives [+inf].
    study/compiler_requests/fp32-hw-approx/host_witness_check.c compares
    the realizations with the witnesses on all 2^32 words. *)
Extract Constant Kcert.Spec.target.HardwareArithmetic.fp32_ex2_nearest => "(fun z -> let rec of_pos p = match p with XH -> 1 | XO q -> 2 * of_pos q | XI q -> 2 * of_pos q + 1 in let rec to_pos n = if n = 1 then XH else if n land 1 = 0 then XO (to_pos (n lsr 1)) else XI (to_pos (n lsr 1)) in let w = (match z with Zpos p -> of_pos p | _ -> 0) land 0xFFFFFFFF in let e = (w lsr 23) land 0xFF and f = w land 0x7FFFFF in let r = if e = 0xFF then (if f <> 0 then 0x7FC00000 else if w lsr 31 = 1 then 0 else 0x7F800000) else if e = 0 then 0x3F800000 else (match w with 0x33b8aa3b -> 0x3f800001 | 0x36879cf7 -> 0x3f800018 | 0x3a07857c -> 0x3f800bbe | 0x3b429d37 -> 0x3f804385 | 0x3c02a9ad -> 0x3f80b5a3 | 0xb466d4cb -> 0x3f7ffffe | 0xb52d1f9a -> 0x3f7ffff8 | 0xb8d3d026 -> 0x3f7ffb69 | 0xbaec2b40 -> 0x3f7fae34 | 0xbcf3a937 -> 0x3f7ac6b1 | 0xbe1f29de -> 0x3f65da56 | 0xc3160000 -> 0x00000000 | _ -> Int32.to_int (Int32.bits_of_float (Float.exp2 (Int32.float_of_bits (Int32.of_int w)))) land 0xFFFFFFFF) in if r = 0 then Z0 else Zpos (to_pos r))".
Extract Constant Kcert.Spec.target.HardwareArithmetic.fp32_rcp_nearest => "(fun z -> let rec of_pos p = match p with XH -> 1 | XO q -> 2 * of_pos q | XI q -> 2 * of_pos q + 1 in let rec to_pos n = if n = 1 then XH else if n land 1 = 0 then XO (to_pos (n lsr 1)) else XI (to_pos (n lsr 1)) in let w = (match z with Zpos p -> of_pos p | _ -> 0) land 0xFFFFFFFF in let r = if (w lsr 23) land 0xFF = 0xFF && w land 0x7FFFFF <> 0 then 0x7FC00000 else Int32.to_int (Int32.bits_of_float (1.0 /. Int32.float_of_bits (Int32.of_int w))) land 0xFFFFFFFF in if r = 0 then Z0 else Zpos (to_pos r))".
Extract Constant Kcert.Spec.target.HardwareArithmetic.fp32_lg2_nearest => "(fun z -> let rec of_pos p = match p with XH -> 1 | XO q -> 2 * of_pos q | XI q -> 2 * of_pos q + 1 in let rec to_pos n = if n = 1 then XH else if n land 1 = 0 then XO (to_pos (n lsr 1)) else XI (to_pos (n lsr 1)) in let w = (match z with Zpos p -> of_pos p | _ -> 0) land 0xFFFFFFFF in let e = (w lsr 23) land 0xFF and f = w land 0x7FFFFF in let r = if e = 0xFF then (if f <> 0 || w lsr 31 = 1 then 0x7FC00000 else 0x7F800000) else if w land 0x7FFFFFFF = 0 then 0xFF800000 else if w lsr 31 = 1 then 0x7FC00000 else (match w with 0x002452a4 -> 0xc2ffa268 | 0x0048a548 -> 0xc2fda268 | 0x00914a90 -> 0xc2fba268 | 0x01114a90 -> 0xc2f9a268 | 0x01914a90 -> 0xc2f7a268 | 0x02114a90 -> 0xc2f5a268 | 0x02914a90 -> 0xc2f3a268 | 0x03114a90 -> 0xc2f1a268 | 0x03914a90 -> 0xc2efa268 | 0x04114a90 -> 0xc2eda268 | 0x04914a90 -> 0xc2eba268 | 0x05114a90 -> 0xc2e9a268 | 0x05914a90 -> 0xc2e7a268 | 0x06114a90 -> 0xc2e5a268 | 0x06914a90 -> 0xc2e3a268 | 0x07114a90 -> 0xc2e1a268 | 0x07914a90 -> 0xc2dfa268 | 0x08114a90 -> 0xc2dda268 | 0x08914a90 -> 0xc2dba268 | 0x09114a90 -> 0xc2d9a268 | 0x09914a90 -> 0xc2d7a268 | 0x0a114a90 -> 0xc2d5a268 | 0x0a914a90 -> 0xc2d3a268 | 0x0b114a90 -> 0xc2d1a268 | 0x0b914a90 -> 0xc2cfa268 | 0x0c114a90 -> 0xc2cda268 | 0x0c914a90 -> 0xc2cba268 | 0x0d114a90 -> 0xc2c9a268 | 0x0d914a90 -> 0xc2c7a268 | 0x0e114a90 -> 0xc2c5a268 | 0x0e914a90 -> 0xc2c3a268 | 0x0f114a90 -> 0xc2c1a268 | 0x0f914a90 -> 0xc2bfa268 | 0x10114a90 -> 0xc2bda268 | 0x10914a90 -> 0xc2bba268 | 0x11114a90 -> 0xc2b9a268 | 0x11914a90 -> 0xc2b7a268 | 0x12114a90 -> 0xc2b5a268 | 0x12914a90 -> 0xc2b3a268 | 0x13114a90 -> 0xc2b1a268 | 0x13914a90 -> 0xc2afa268 | 0x14114a90 -> 0xc2ada268 | 0x14914a90 -> 0xc2aba268 | 0x15114a90 -> 0xc2a9a268 | 0x15914a90 -> 0xc2a7a268 | 0x16114a90 -> 0xc2a5a268 | 0x16914a90 -> 0xc2a3a268 | 0x17114a90 -> 0xc2a1a268 | 0x17914a90 -> 0xc29fa268 | 0x18114a90 -> 0xc29da268 | 0x18914a90 -> 0xc29ba268 | 0x19114a90 -> 0xc299a268 | 0x19914a90 -> 0xc297a268 | 0x1a114a90 -> 0xc295a268 | 0x1a914a90 -> 0xc293a268 | 0x1b114a90 -> 0xc291a268 | 0x1b914a90 -> 0xc28fa268 | 0x1c114a90 -> 0xc28da268 | 0x1c914a90 -> 0xc28ba268 | 0x1d114a90 -> 0xc289a268 | 0x1d914a90 -> 0xc287a268 | 0x1e114a90 -> 0xc285a268 | 0x1e914a90 -> 0xc283a268 | 0x1f114a90 -> 0xc281a268 | 0x2fd54996 -> 0xc1fa1b55 | 0x30554996 -> 0xc1f21b55 | 0x30d54996 -> 0xc1ea1b55 | 0x31554996 -> 0xc1e21b55 | 0x3ea07ab9 -> 0xbfd63da2 | 0x40207ab9 -> 0x3fa9c25e | 0x4dd54996 -> 0x41e5e4ab | 0x4e554996 -> 0x41ede4ab | 0x4ed54996 -> 0x41f5e4ab | 0x4f554996 -> 0x41fde4ab | 0x5f914a90 -> 0x42805d98 | 0x60114a90 -> 0x42825d98 | 0x60914a90 -> 0x42845d98 | 0x61114a90 -> 0x42865d98 | 0x61914a90 -> 0x42885d98 | 0x62114a90 -> 0x428a5d98 | 0x62914a90 -> 0x428c5d98 | 0x63114a90 -> 0x428e5d98 | 0x63914a90 -> 0x42905d98 | 0x64114a90 -> 0x42925d98 | 0x64914a90 -> 0x42945d98 | 0x65114a90 -> 0x42965d98 | 0x65914a90 -> 0x42985d98 | 0x66114a90 -> 0x429a5d98 | 0x66914a90 -> 0x429c5d98 | 0x67114a90 -> 0x429e5d98 | 0x67914a90 -> 0x42a05d98 | 0x68114a90 -> 0x42a25d98 | 0x68914a90 -> 0x42a45d98 | 0x69114a90 -> 0x42a65d98 | 0x69914a90 -> 0x42a85d98 | 0x6a114a90 -> 0x42aa5d98 | 0x6a914a90 -> 0x42ac5d98 | 0x6b114a90 -> 0x42ae5d98 | 0x6b914a90 -> 0x42b05d98 | 0x6c114a90 -> 0x42b25d98 | 0x6c914a90 -> 0x42b45d98 | 0x6d114a90 -> 0x42b65d98 | 0x6d914a90 -> 0x42b85d98 | 0x6e114a90 -> 0x42ba5d98 | 0x6e914a90 -> 0x42bc5d98 | 0x6f114a90 -> 0x42be5d98 | 0x6f914a90 -> 0x42c05d98 | 0x70114a90 -> 0x42c25d98 | 0x70914a90 -> 0x42c45d98 | 0x71114a90 -> 0x42c65d98 | 0x71914a90 -> 0x42c85d98 | 0x72114a90 -> 0x42ca5d98 | 0x72914a90 -> 0x42cc5d98 | 0x73114a90 -> 0x42ce5d98 | 0x73914a90 -> 0x42d05d98 | 0x74114a90 -> 0x42d25d98 | 0x74914a90 -> 0x42d45d98 | 0x75114a90 -> 0x42d65d98 | 0x75914a90 -> 0x42d85d98 | 0x76114a90 -> 0x42da5d98 | 0x76914a90 -> 0x42dc5d98 | 0x77114a90 -> 0x42de5d98 | 0x77914a90 -> 0x42e05d98 | 0x78114a90 -> 0x42e25d98 | 0x78914a90 -> 0x42e45d98 | 0x79114a90 -> 0x42e65d98 | 0x79914a90 -> 0x42e85d98 | 0x7a114a90 -> 0x42ea5d98 | 0x7a914a90 -> 0x42ec5d98 | 0x7b114a90 -> 0x42ee5d98 | 0x7b914a90 -> 0x42f05d98 | 0x7c114a90 -> 0x42f25d98 | 0x7c914a90 -> 0x42f45d98 | 0x7d114a90 -> 0x42f65d98 | 0x7d914a90 -> 0x42f85d98 | 0x7e114a90 -> 0x42fa5d98 | 0x7e914a90 -> 0x42fc5d98 | 0x7f114a90 -> 0x42fe5d98 | _ -> Int32.to_int (Int32.bits_of_float (Float.log2 (Int32.float_of_bits (Int32.of_int w)))) land 0xFFFFFFFF) in if r = 0 then Z0 else Zpos (to_pos r))".
