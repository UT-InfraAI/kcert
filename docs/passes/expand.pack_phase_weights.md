# `expand.pack_phase_weights`: the block-tap weight permutation

`Session.expand(conv, via="pack_phase_weights")` splits a TF32 phase convolution into two exact stages.
The first stage permutes the weights into the layout of the block-tap kernel.
The second stage is the original convolution, reading its weights through that layout.
The pass does not change arithmetic: no word is rounded, and every output is computed by the same instructions in the same order.

| Item | Value |
| --- | --- |
| Request | `s.expand(conv, via="pack_phase_weights", names=[pack, packed])`. The default names are `<conv>_pack_weights` and `<conv>_packed`. |
| Shape | `conv` is the phase-template source (`tq_source_recipe`, analyses/tf32phase/Tf32PhaseTemplate.v) on a block-tap shape (`tb_shape_validb`, spec/machine/Tf32PhaseBlockTapContraction.v): step 2 and dilation 1 on every axis, each output extent twice its input extent, `IC % 8 == 0`, `OC % 64 == 0`, input width a multiple of 16. |
| Relation | `bitwise-outside/v1`: all caller bytes are equal, except the bytes of the new internal buffer. |
| Policy | `exact` (the default). |
| Checker | `program_expand_graph_check` (core/ProgramExpandCheck.v), then `program_expand_phase_pack_check` (core/ProgramExpandPhasePack.v). |
| Proof | `program_expand_phase_pack_check_sound`, `program_expand_phase_pack_sound`, `phase_pack_stage_words`, `phase_pack_bijection`, `phase_pack_view_inverse`, `phase_pack_premise_transfer`, `phase_pack_conv_address` (core/ProgramExpandPhasePack.v). All are closed under the global context. |
| Synthesizer | `synthesize_pack_phase_weights` in `kcert/synthesize/expand.py` (untrusted). |
| Lowering | `pack_weights`: `loop.parallelize` and the other existing loop passes. `packed_conv`: `contraction.tf32_phase_blocktap`. |

## The two stages

Let `N = IC*OC*TAPS`, `KC = IC/8` and `NT = OC/8`.
The expansion adds one fresh internal buffer `wp` of `N` words.

```text
before:  conv(x, w, y, rows)
after:   pack_weights(w, wp)              reads position 0, writes position 1
         packed_conv(x, wp, y, rows)      the source's calls, with wp at the weight position
```

### `pack_weights`

`pack_weights` is one serial gather loop, `for j < N: wp[j] = w[src(j)]`, with

```text
e = j % 2      lane = (j/2) % 32     r = (j/2) / 32
nt = r % NT    kc = (r/NT) % KC      u = (r/NT) / KC
ic = kc*8 + lane%4 + e*4             oc = nt*8 + lane/4
src = (ic*OC + oc)*TAPS + u
```

So `wp[tb_pack(ic, oc, u)] = w[(ic*OC + oc)*TAPS + u]`, where

```text
tb_pack(ic, oc, u) = ((((u*KC + ic/8)*NT + oc/8)*32 + 4*(oc%8) + ic%4)*2 + (ic%8)/4
```

Within one (tap, channel block, channel octet), the 64 words are ordered by lane `4*(oc%8) + ic%4` and then by `(ic%8)/4`.
One 8-byte load per lane is then the B fragment of an `mma.m16n8k8` step.

The loop body is the twenty index instructions above (in the order of `pk_address_z`), one load and one store.
For L2_3 (`IC = 32`, `OC = 64`, `TAPS = 27`, `N = 55296`):

```mlir
%c0 = arith.constant 0 : index
%c1 = arith.constant 1 : index
%cn = arith.constant 55296 : index
%c2 = arith.constant 2 : index
%c32 = arith.constant 32 : index
%cnt = arith.constant 8 : index
%ckc = arith.constant 4 : index
%c4 = arith.constant 4 : index
%c8 = arith.constant 8 : index
%coc = arith.constant 64 : index
%ct = arith.constant 27 : index
scf.for %j = %c0 to %cn step %c1 {
  %e = arith.remui %j, %c2 : index
  %q = arith.divui %j, %c2 : index
  %lane = arith.remui %q, %c32 : index
  %r = arith.divui %q, %c32 : index
  %nt = arith.remui %r, %cnt : index
  %r2 = arith.divui %r, %cnt : index
  %kc = arith.remui %r2, %ckc : index
  %u = arith.divui %r2, %ckc : index
  %lo = arith.remui %lane, %c4 : index
  %hi = arith.divui %lane, %c4 : index
  %k8 = arith.muli %kc, %c8 : index
  %i1 = arith.addi %k8, %lo : index
  %e4 = arith.muli %e, %c4 : index
  %ic = arith.addi %i1, %e4 : index
  %n8 = arith.muli %nt, %c8 : index
  %oc = arith.addi %n8, %hi : index
  %s0 = arith.muli %ic, %coc : index
  %s1 = arith.addi %s0, %oc : index
  %s2 = arith.muli %s1, %ct : index
  %src = arith.addi %s2, %u : index
  %v = memref.load %w[%src] : memref<55296xf32>
  memref.store %v, %wp[%j] : memref<55296xf32>
}
```

### `packed_conv`

`packed_conv` is the source with exactly two changes:

1. Six root constants follow `%canonical`: 8, 4, 2, 32, `KC` and `NT`.
2. In the term loop, the six-instruction flipped address `%weight_row .. %weight_index` becomes `%tap_next`, `%flip_product`, `%flipped` (unchanged) and sixteen instructions computing `%weight_index = tb_pack(%ic, %channel, %flipped)`.

Everything else is unchanged: the now unused `%weight_base` and `%weight_stride`, the load `%w = memref.load %weight[%weight_index]`, the seven tf32-rna/v1 ops on it, and the rest of the body.
The new identities are the source's largest identity plus 1 to 21, in the order of the contract.

## The check

`program_expand_phase_pack_check` trusts nothing from the synthesizer:

- `tq_source_recipe` must accept the decoded original, and its shape `s` must satisfy `tb_shape_validb`.
- The pack candidate must be accepted by `pg_stage_check` (analyses/transpose/PhaseGatherContract.v) as the non-rounding gather of `pk_address s` over `N` words, from its first parameter into its second, under its own derived contract.
- The packed convolution must have the original's parameters, and its decoded body must equal `pk_conv_body`: the body that the checker rebuilds from the decoded original.
- The pack call must read the original's weight buffer and write an internal buffer `wp` of `N` words; the convolution call must be the original call with `wp` at the weight position.

`program_expand_graph_check` has already checked that `wp` is a fresh internal allocation and that the candidates read and write only the original's buffers and `wp`.

## What the theorems give

- `phase_pack_stage_words`: an execution of the accepted pack stores at `tb_pack(ic, oc, u)` the source word `(ic*OC + oc)*TAPS + u`, and leaves every other allocation unchanged.
- `phase_pack_bijection`: `tb_pack` and the gather index are inverse bijections of `[0, N)`.
- `phase_pack_view_inverse`: so the caller-layout view `tb_weight_view s wp` of the block-tap machine is `w` on `[0, N)`.
  The block-tap theorems state their bound against `tq_source_chain s (tb_weight_view s w) x`, which is then the original's source chain.
- `phase_pack_conv_address`: the packed address of `packed_conv` reads, through `wp`, the word that the original reads at the same `ic`, `channel` and `flipped`.
- `phase_pack_premise_transfer`: every word of `wp` is a word of `w`.

## Premise forwarding

The block-tap pass needs the caller's premises (`finite-magnitude`, `no-subnormal`) on the packed weights.
`derive_stage_values_clauses` (extract/public/program.ml) gives a stage argument bound to an internal buffer `wp` exactly the clauses of the public parameter `w` when all of these hold:

- `wp` is a whole internal allocation of `N` words, and exactly one stage `P` writes it (or a subview of it);
- the extracted recognizer `pk_pack_recognize` accepts `P`'s normalized source as the canonical pack of `N = 64*KC*NT*TAPS` words;
- `P` is called as `P(src, wp)`, reading position 0 and writing position 1, and `src` is rooted at `w`;
- the argument is read, not written, by the stage.

No other internal buffer receives premises.
The premise power is unchanged (B to B), because the pack does not round.
`pk_pack_recognize_sound` and `pk_pack_recognized_words` state what the recognizer guarantees: every word the stage stores is a source word.

## Tests

`test/session/test_pack_phase_weights.py`: the permutation model, the L2_3 and L2_34 expansions, two perturbed candidates refused by the checker, bitwise equality of the expanded pipeline on a small eligible shape, and premise forwarding (positive, and negative for other internal buffers and for a plain copy stage).
