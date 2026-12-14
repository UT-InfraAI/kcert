(* Machine naturals are exact or fail; they never wrap. *)
module K = Kcert_core

let overflows f = try ignore (f ()); false with Failure message -> message = "natural overflow"

let () =
  assert (K.add 2 3 = 5);
  assert (K.add (max_int - 1) 1 = max_int);
  assert (overflows (fun () -> K.add max_int 1));
  assert (overflows (fun () -> K.add max_int max_int));
  assert (K.mul 6 7 = 42);
  assert (K.mul 0 max_int = 0);
  assert (K.mul max_int 1 = max_int);
  assert (overflows (fun () -> K.mul (max_int / 2 + 1) 2));
  assert (overflows (fun () -> K.mul max_int max_int));
  assert (K.sub 3 5 = 0);
  assert (K.sub 5 3 = 2);
  assert (K.Nat.pred 0 = 0);
  assert (K.Nat.div 7 0 = 0);
  assert (K.Nat.div 7 2 = 3);
  assert (K.Nat.eq_dec 4 4 = K.Left && K.Nat.eq_dec 4 5 = K.Right);
  print_endline "PASSED: extracted naturals are exact below max_int and fail at the bound."
