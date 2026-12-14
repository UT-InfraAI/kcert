"""Independent checks for the checked three-component direct convolution.

Integer samples mirror t3_source_output_budget and t3_native_budget exactly.
Every output is checked against independent FP64 evaluations of the three
products and the raw-convolution envelope (l2t3_published_exact).
"""
import math
import random

from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
from bench.kernelbench.l2.l2_norm_chain import certificate as N
from runtime.numerics import mma_tf32_contract as C

DELTA = 2**-11
TAU = 2**-137


def coefficients(terms):
    allowances = 30 * ((terms + 7) // 8)
    growth = math.expm1(allowances * math.log1p(2**-23))
    kappa = (1 + DELTA)**2 * (1 + 2*DELTA)
    alpha = growth * kappa + DELTA**2 * (3 + 2*DELTA)
    flush = 2**23 * (2**172 + 1) * 2**-298
    beta = growth * (terms * 12 * TAU * 2**56 + flush) + terms * 6 * TAU * 2**56
    return alpha * (1 + 2**-30), beta * (1 + 2**-30)


def finite_premises(torch, x, w):
    """The caller premises of the split convolution, checked in Python (unchecked by the compiler): finite with
    |x| < 2^56, and split-normal (zero or |x| >= 2^-103, ValuePremise.split_normal_premise_wordb)."""
    for name, value in (('input', x), ('weight', w)):
        if not bool((torch.isfinite(value) & (value.abs() < 2**56)).all()):
            raise AssertionError(f'{name}: split convolution finite-magnitude premise fails')
        if not bool(((value == 0) | (value.abs() >= 2**-103)).all()):
            raise AssertionError(f'{name}: split convolution split-normal premise fails')


def operand_domain(torch, value):
    """Count the actual high/low TF32 operands, including the residual split."""
    def subnormals(t):
        bits=t.contiguous().view(torch.int32)
        return int((((bits & 0x7f800000)==0) & ((bits & 0x007fffff)!=0)).sum())
    high=rna_tensor(torch,value.contiguous())
    low=rna_tensor(torch,(value-high).contiguous())
    return dict(words=value.numel(),raw_subnormal=subnormals(value),
                high_subnormal=subnormals(high),low_subnormal=subnormals(low))


def native_premises(torch, x, w):
    """The measured native subset excludes subnormal MMA operands (#588).

    The library theorem still states its existing explicit device hypothesis;
    this host check does not change or establish that universal hypothesis.
    """
    finite_premises(torch,x,w)
    report={name:operand_domain(torch,t) for name,t in (('input',x),('weight',w))}
    if any(r['high_subnormal'] or r['low_subnormal'] for r in report.values()):
        raise AssertionError('subnormal TF32 operand outside the measured native domain (#588)')
    return report


def check_batch(torch, g, x, w, native):
    native_premises(torch, x, w)
    if not (g.oc == 64 and g.ic % 8 == 0 and g.kernel == (3, 3) and not g.bias
            and all(v == 1 for v in (*g.stride, *g.dilation)) and not any(g.padding)):
        raise AssertionError('shape outside the checked three-component convolution class')
    conv = torch.nn.functional.conv2d
    xh, wh = rna_tensor(torch, x.contiguous()), rna_tensor(torch, w.contiguous())
    xl, wl = rna_tensor(torch, (x-xh).contiguous()), rna_tensor(torch, (w-wh).contiguous())
    xh, wh, xl, wl = (t.double() for t in (xh, wh, xl, wl))
    ideal = conv(xh, wh)  # HH; separate from the correction products
    norm = conv(xh.abs(), wh.abs())
    for a, b in ((xh, wl), (xl, wh)):
        ideal += conv(a, b)
        norm += conv(a.abs(), b.abs())
    growth = math.expm1(30*((g.terms+7)//8)*math.log1p(2**-23))
    noise = growth * (2**-103 + 2**-275)
    native_bound = (growth + N.FP64_CONV)*norm + noise + 2**-140
    error = (native.double()-ideal).abs()
    if not bool((error <= native_bound*(1+2**-30)).all()):
        raise AssertionError('three-component output exceeds its native instruction envelope')
    raw = conv(x.double(), w.double())
    mass = conv(x.double().abs(), w.double().abs())
    alpha, beta = coefficients(g.terms)
    bound = (alpha + N.FP64_CONV)*mass + beta
    raw_error = (native.double()-raw).abs()
    if not bool((raw_error <= bound*(1+2**-30)).all()):
        raise AssertionError('three-component output exceeds its exact-real envelope')
    return dict(words=native.numel(), native_error_ratio=float((error/native_bound).max()),
                raw_error_ratio=float((raw_error/bound).max()),
                raw_bound_over_tolerance=float((bound/(1e-4+1e-4*raw.abs())).max()))


def split_word(raw):
    hi = C.tf32_rna_word(raw)
    lo = C.tf32_rna_word(C.fp32_fma(raw, 0x3f800000, hi ^ 0x80000000))
    return hi, lo


def exact_samples(torch, g, x, w, native, count, seed):
    rng = random.Random(seed)
    weights = [v & 0xffffffff for v in w.reshape(-1).view(torch.int32).cpu().tolist()]
    flat = x.reshape(-1).view(torch.int32)
    ratios = dict(native=0.0, source=0.0)
    positions = []
    for _ in range(count):
        batch, channel = rng.randrange(g.batches), rng.randrange(g.oc)
        output = tuple(rng.randrange(n) for n in g.out)
        position = sum(c*math.prod(g.out[j+1:]) for j,c in enumerate(output))
        addresses = [g.input_coordinates(batch,ic,position,tap) for ic in range(g.ic) for tap in range(g.taps)]
        xs = flat[torch.tensor(addresses,device=x.device,dtype=torch.int64)].cpu().tolist()
        source, ideal1, ideal3, norm1, norm3 = 0, 0, 0, 0, 0
        for k, raw in enumerate(xs):
            xh, xl = split_word(raw & 0xffffffff)
            wh, wl = split_word(weights[channel*g.terms+k])
            source = C.fp32_fma(wh,xh,source)
            uh, ul, vh, vl = (C.finite_units(t,'f32') for t in (wh,wl,xh,xl))
            products = (ul*vh, uh*vl, uh*vh)
            ideal1 += uh*vh;norm1 += abs(uh*vh)
            ideal3 += sum(products);norm3 += sum(abs(v) for v in products)
        word = int(native[(batch,channel)+output].view(torch.int32).item()) & 0xffffffff
        units, source_units = C.finite_units(word,'f32'), C.finite_units(source,'f32')
        if units is None or source_units is None:
            raise AssertionError('nonfinite integer-sample output')
        native_budget = C.chain_budget(3*((g.terms+7)//8),norm3)
        source_budget = C.ceil_div(C.source_budget(g.terms,norm1)+abs(ideal1-ideal3)+native_budget,C.SEED_SCALE)
        native_error = abs(C.SEED_SCALE*units-ideal3)
        source_error = abs(units-source_units)
        if native_error > native_budget or source_error > source_budget:
            raise AssertionError(f'output outside exact integer split-convolution budgets at {(batch,channel)+output}')
        ratios['native'] = max(ratios['native'],native_error/max(1,native_budget))
        ratios['source'] = max(ratios['source'],source_error/max(1,source_budget))
        positions.append([batch,channel,*output])
    return dict(outputs=count,maximum_budget_ratios=ratios,first_positions=positions[:8])
