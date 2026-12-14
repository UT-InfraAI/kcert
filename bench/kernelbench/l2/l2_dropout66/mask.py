"""Philox4x32-10 and ordered FP32 dropout using existing primitive operations."""
from bench.kernelbench.l2.l2_dropout.philox import A100, geometry
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G

M0, M1 = 0xD2511F53, 0xCD9E8D57
W0, W1 = 0x9E3779B9, 0xBB67AE85
DROP_THRESHOLD = 3435973761


def stage(words, block=256, columns=None, limits=A100):
    """Mask and rescale using the seed and original source offset in four f32 storage words.

    `limits` are the launch limits of the device whose dropout stream is reproduced.
    """
    buffers = [('logits', words), ('state', 4)]
    bindings = ['logits', 'state']
    if columns is not None:
        buffers.append(('bias', columns))
        bindings = ['gemm', 'state', 'bias']
    buffers.append(('out', words))
    views = G.Views(buffers, ['count'])
    emitter = G.Emitter()
    body = []

    def op(name, expression):
        body.append(f"%{name} = {expression}")
        return f"%{name}"

    def word(value, bits=32):
        if value >= (1 << (bits - 1)):
            value -= 1 << bits
        return op(f"word_{bits}_{value & ((1 << bits) - 1)}", f"arith.constant {value} : i{bits}")

    zero_i32 = word(0)
    sh32 = word(32, 64)
    sh2 = word(2, 64)
    multiply0, multiply1 = word(M0, 64), word(M1, 64)
    increment0, increment1 = word(W0), word(W1)
    threshold = word(DROP_THRESHOLD)
    quarters = emitter.index(4)
    threads = emitter.index(geometry(words, limits)[0])
    raw_state = []
    for i in range(4):
        name = f"%raw_state{i}"
        body.append(views.load("state", emitter.index(i), name))
        raw_state.append(op(f"state{i}", f"arith.bitcast {name} : f32 to i32"))
    key0, key1, offset_low, offset_high = raw_state
    ol = op("offset_low", f"arith.extui {offset_low} : i32 to i64")
    oh = op("offset_high", f"arith.extui {offset_high} : i32 to i64")
    high = op("offset_high_shifted", f"arith.shli {oh}, {sh32} : i64")
    offset = op("offset", f"arith.ori {ol}, {high} : i64")
    start = op("start", f"arith.shrui {offset}, {sh2} : i64")
    quartet = op("quartet", f"arith.divui %i, {quarters} : index")
    lane = op("lane", f"arith.remui %i, {quarters} : index")
    subsequence = op("subsequence", f"arith.remui {quartet}, {threads} : index")
    draw = op("draw", f"arith.divui {quartet}, {threads} : index")
    draw64 = op("draw64", f"arith.index_cast {draw} : index to i64")
    count = op("counter", f"arith.addi {start}, {draw64} : i64")
    c0 = op("counter_low", f"arith.trunci {count} : i64 to i32")
    high = op("counter_high_shifted", f"arith.shrui {count}, {sh32} : i64")
    c1 = op("counter_high", f"arith.trunci {high} : i64 to i32")
    c2 = op("subsequence_low", f"arith.index_cast {subsequence} : index to i32")
    c3 = zero_i32

    def split_product(r, tag, operand, multiplier):
        wide = op(f"{tag}{r}_wide", f"arith.extui {operand} : i32 to i64")
        product = op(f"{tag}{r}_product", f"arith.muli {wide}, {multiplier} : i64")
        high = op(f"{tag}{r}_high_shifted", f"arith.shrui {product}, {sh32} : i64")
        return (op(f"{tag}{r}_high", f"arith.trunci {high} : i64 to i32"),
                op(f"{tag}{r}_low", f"arith.trunci {product} : i64 to i32"))

    for r in range(10):
        hi0, lo0 = split_product(r, "p", c0, multiply0)
        hi1, lo1 = split_product(r, "q", c2, multiply1)
        x0 = op(f"x{r}_mixed", f"arith.xori {hi1}, {c1} : i32")
        x2 = op(f"z{r}_mixed", f"arith.xori {hi0}, {c3} : i32")
        c0 = op(f"x{r}", f"arith.xori {x0}, {key0} : i32")
        c1 = lo1
        c2 = op(f"z{r}", f"arith.xori {x2}, {key1} : i32")
        c3 = lo0
        if r < 9:
            key0 = op(f"key{r}_0", f"arith.addi {key0}, {increment0} : i32")
            key1 = op(f"key{r}_1", f"arith.addi {key1}, {increment1} : i32")

    word_lane = c3
    for i, value in reversed(list(enumerate((c0, c1, c2)))):
        at_lane = op(f"lane_{i}", f"arith.cmpi eq, {lane}, {emitter.index(i)} : index")
        word_lane = op(f"word_lane{i}", f"arith.select {at_lane}, {value}, {word_lane} : i32")
    keep = op("keep", f"arith.cmpi ult, {word_lane}, {threshold} : i32")
    mask = op("mask", f"arith.select {keep}, {emitter.f32(1.0)}, {emitter.f32(0.0)} : f32")
    body.append(views.load("logits", "%i", "%logit"))
    logit = '%logit'
    if columns is not None:
        column = op('column', f'arith.remui %i, {emitter.index(columns)} : index')
        body.append(views.load('bias', column, '%bias_word'))
        logit = op('linear', 'arith.addf %logit, %bias_word : f32')
    masked = op("masked", f"arith.mulf {logit}, {mask} : f32")
    value = op("scaled", f"arith.mulf {masked}, {emitter.f32(1.25)} : f32")
    body.append(views.store("out", "%i", value))
    output = 'out' if columns is None else 'dropped'
    count = 'count' if columns is None else 'dropout_count'
    return flat_stage('dropout', views, emitter, body, [*bindings, output], count, words, block, 0)
