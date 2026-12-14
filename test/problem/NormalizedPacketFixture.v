(** Exact guarded prototype emitter fixture. This is outside public pass admission. *)
From Kcert.Tests Require Import NormalizedPacketRegression.
Set Printing Width 1000000.
Set Printing Depth 1000000.
Redirect "outputs/fp16-packet/native/fp16-printer.txt" Eval vm_compute in packet_test_emission.
