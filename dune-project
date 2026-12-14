(lang dune 3.14)
(using coq 0.8)
(name kdsl)
(generate_opam_files true)
(package
 (name kdsl)
 (synopsis "KDSL Verified - Rocq-certified kernel transformations for MLIR")
 (description "KDSL Verified builds a library of Rocq-certified kernel transformations that emit MLIR, with an untrusted search that composes them.")
 (depends
  (ocaml (>= 4.14.2))
  (dune (>= 3.14))
  (coq (>= 9.1.1))
  (zarith (>= 1.14))))
