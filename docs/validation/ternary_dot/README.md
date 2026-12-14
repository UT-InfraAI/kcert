# Packed ternary dot validation

The [recorded results](validation.json) cover `integer.ternary_dot16/v1`.
This pass retains serial K accumulation; it does not implement subgroup
reduction or certify the faster literal experiment.

Validation passed 110 new closed assumption checks, the existing 11,902-entry
strict audit and 10-entry supplemental audit, and the 452-result numerical
dependency audit. The later Bonsai integration adds 25 independently audited
closed results and does not change this implementation's proof sources.
The record includes their source hashes. Full proof builds, five new compiler
API tests, three existing BitNet API tests, and six independent CPU reference
tests passed. The fixture and all eight production shapes admit and replay.

Native validation compared complete allocation and guard bytes for 64 cases:
three source bodies plus a mapping-first variant, aligned/unaligned pointer
residues, all four data cases, and empty/full fixture work. All eight production
shapes match the independent CPU reference bit for bit, as do the two Torque
references. Each kernel retains sixteen output guard bytes. Validation runs
used no timing or warmups and held the cooperative GPU1 lock.

The compressed [fixture assembly](fixture.sass.gz) and
[production assembly](production.sass.gz) contain guarded 128-bit global loads
and signed-byte dot instructions; their uncompressed hashes are recorded.
Native acceptance retains the explicit parser, printer, pinned backend,
vector/inline-PTX, ABI, and hardware correspondence premises. Finite native
checks do not replace the source or arithmetic proofs.

Matched short timing runs on idle GPU1 used five rounds of 200 resident
launches, 50 warmups, and seed 731. On 2560x2560, the scalar mapping measured
23.690239 us and the packed mapping 11.755520 us: 2.02x faster. In the packed
run, Microsoft measured 5.463040 us and v2 5.652480 us. The registered packed
mapping remains about 2.15x slower than the better reference. Raw batch samples
are recorded; no speedup is claimed for the other seven shapes.
