(** * Compatibility names for FP16 packet emission.
    The integrated printer shares its primitive helpers and target checks. *)
From Kcert.Emit Require Export NormalizedPrinter.

Definition fp16_packet_name := Kcert.Emit.NormalizedPrinter.fp16_packet_name.
Definition fp16_packet_ssa := Kcert.Emit.NormalizedPrinter.fp16_packet_ssa.
Definition fp16_packet_namespace_separate := Kcert.Emit.NormalizedPrinter.fp16_packet_namespace_separate.
Definition fp16_packet_printableb := Kcert.Emit.NormalizedPrinter.fp16_packet_printableb.
Definition fp16_packet_printable_sound := Kcert.Emit.NormalizedPrinter.fp16_packet_printable_sound.
Definition fp16_packet_guard_text := Kcert.Emit.NormalizedPrinter.fp16_packet_guard_text.
Definition print_normalized_fp16_packet := Kcert.Emit.NormalizedPrinter.print_normalized_fp16_packet.
Definition print_normalized_fp16_packet_admitted := Kcert.Emit.NormalizedPrinter.print_normalized_fp16_packet_admitted.
