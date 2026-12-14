"""Produce the eight-view scratch-free LSTM source admitted by the B3 terminal."""
from importlib import import_module
import itertools
import re

unary_body = import_module("bench.kernelbench.l3.lower").unary_body


CELL_INDEX = """
remui cj e hidden
divui cr e hidden
remui cb cr batch
divui cd cr batch
subi crv last g
eq cz cd zero
select ct cz g crv
addi gl g last
remui gm gl steps
subi pv last gm
select tp cz gm pv
eq first g zero
muli co1 ct batch
addi co2 co1 cb
muli co3 co2 dirs
addi co4 co3 cd
muli co5 co4 hidden
addi coi co5 cj
muli cgxb co4 rows
muli cdn cd rows
muli sb1 cd batch
addi sb2 sb1 cb
muli sbase sb2 hidden
muli p1 tp batch
addi p2 p1 cb
muli p3 p2 dirs
addi p4 p3 cd
muli pbase p4 hidden
"""
HN_INDEX = """
remui hj he hidden
divui hr he hidden
remui hb hr batch
divui hd hr batch
eq hz hd zero
select ht hz last zero
muli h1 ht batch
addi h2 h1 hb
muli h3 h2 dirs
addi h4 h3 hd
muli h5 h4 hidden
addi hi h5 hj
"""


def index_ops(table):
    for line in table.strip().splitlines():
        op, result, *args = line.split()
        mnemonic = "cmpi eq," if op == "eq" else op
        yield f"%{result} = arith.{mnemonic} " + ", ".join("%" + arg for arg in args) + " : index"


def activation(kind, prefix, value):
    body, constants = unary_body(kind, [])
    lines = [f"{name} = arith.constant 0x{bits:08X} : f32" for name, bits in constants.items()] + body
    for line in lines:
        yield re.sub(r"%([a-zA-Z0-9_]+)", lambda m: "%" + (value if m[1] == "x0" else prefix + m[1]), line)


def b3_source(steps, batch, hidden, dirs, slices, *, kind="lstm"):
    if kind not in ("lstm", "gru"):
        raise ValueError("expected an LSTM or GRU layer")
    gates = 4 if kind == "lstm" else 3
    if min(steps, batch, hidden, dirs, slices) <= 0 or hidden % slices or dirs not in (1, 2):
        raise ValueError("positive dimensions, one or two directions and an integral slice width are required")
    cells = dirs * batch * hidden
    extents = [dirs*gates*hidden*hidden, dirs*gates*hidden, steps*gates*cells, cells, cells, steps*cells, cells, cells]
    names = ["w", "bias", "gx", "h0", "c0", "out", "cn", "hn"]
    types = dict(zip(names, [f"memref<{extent}xf32>" for extent in extents]))

    def load(result, buf, idx):
        return f"%{result} = memref.load %{buf}[%{idx}] : {types[buf]}"

    def store(value, buf, idx):
        return f"memref.store %{value}, %{buf}[%{idx}] : {types[buf]}"

    def choose(result, buf0, idx0, buf1, idx1):
        return [f"%{result} = scf.if %first -> (f32) {{", load(result + "a", buf0, idx0),
                f"scf.yield %{result}a : f32", "} else {", load(result + "b", buf1, idx1),
                f"scf.yield %{result}b : f32", "}"]

    args = ", ".join(f"%{name}: {types[name]}" for name in names)
    lines = ["module attributes {gpu.container_module} {", "gpu.module @device {", f"gpu.func @rnn({args}) kernel {{"]
    limits = dict(zero=0, one=1, ks=hidden//slices, slices=slices, batch=batch, hidden=hidden,
                  rows=gates*hidden, dirs=dirs, last=steps-1, steps=steps, cells=cells)
    limits.update({f"off{i}": i*hidden for i in range(gates)})
    lines.extend(f"%{name} = arith.constant {n} : index" for name, n in limits.items())
    lines.extend(["%fzero = arith.constant 0.0 : f32", "scf.for %g = %zero to %steps step %one {",
                  "scf.for %e = %zero to %cells step %one {", *index_ops(CELL_INDEX)])
    for i in range(gates):
        p = f"gate{i}_"
        lines.extend(index_ops(f"addi {p}hj off{i} cj\naddi {p}m cdn {p}hj\nmuli {p}wrow {p}m hidden"))
        lines.append(f"%{p}total = scf.for %{p}q = %zero to %slices step %one iter_args(%{p}acc = %fzero) -> (f32) {{")
        lines.extend(index_ops(f"muli {p}qk {p}q ks\naddi {p}wb {p}wrow {p}qk\naddi {p}s0 sbase {p}qk\naddi {p}s1 pbase {p}qk"))
        lines.append(f"%{p}dot = scf.for %{p}k = %zero to %ks step %one iter_args(%{p}a = %fzero) -> (f32) {{")
        lines.extend(index_ops(f"addi {p}wi {p}wb {p}k\naddi {p}i0 {p}s0 {p}k\naddi {p}i1 {p}s1 {p}k"))
        lines.extend([load(p+"wv","w",p+"wi"), *choose(p+"hv","h0",p+"i0","out",p+"i1"),
                      f"%{p}next = math.fma %{p}wv, %{p}hv, %{p}a : f32", f"scf.yield %{p}next : f32", "}",
                      f"%{p}nacc = arith.addf %{p}acc, %{p}dot : f32", f"scf.yield %{p}nacc : f32", "}",
                      load(p+"bv","bias",p+"m"), f"%{p}gh = arith.addf %{p}total, %{p}bv : f32",
                      *index_ops(f"addi {p}gxi cgxb {p}hj"), load(p+"gx","gx",p+"gxi")])
    if kind == "lstm":
        lines.extend(choose("cold", "c0", "e", "cn", "e"))
        activations = ["sigmoid", "sigmoid", "tanh", "sigmoid"]
    else:
        lines.extend(index_ops("addi h0j sbase cj\naddi prevj pbase cj"))
        lines.extend(choose("hprev", "h0", "h0j", "out", "prevj"))
        activations = ["sigmoid", "sigmoid"]
    for i, act in enumerate(activations):
        p = f"gate{i}_"
        lines.extend([f"%{p}pre = arith.addf %{p}gh, %{p}gx : f32", *activation(act,p,p+"pre"), store(p+"r","out","coi")])
    if kind == "lstm":
        lines.extend(["%fc = arith.mulf %gate1_r, %cold : f32", "%iu = arith.mulf %gate0_r, %gate2_r : f32",
                      "%cnew = arith.addf %fc, %iu : f32", *activation("tanh","cell_","cnew"),
                      "%hnew = arith.mulf %gate3_r, %cell_r : f32", store("hnew","out","coi"), store("cnew","cn","e")])
    else:
        lines.extend([store("gate2_gh","out","coi"),
                      "%reset_gh = arith.mulf %gate2_gh, %gate0_r : f32",
                      "%candidate_pre = arith.addf %gate2_gx, %reset_gh : f32",
                      *activation("tanh", "cell_", "candidate_pre"),
                      "%hidden_difference = arith.subf %hprev, %cell_r : f32",
                      "%updated_difference = arith.mulf %hidden_difference, %gate1_r : f32",
                      "%hnew = arith.addf %updated_difference, %cell_r : f32", store("hnew","out","coi")])
    lines.extend(["}", "}", "scf.for %he = %zero to %cells step %one {", *index_ops(HN_INDEX), load("hv","out","hi"),
                  store("hv","hn","he"), "}", "gpu.return", "}", "}", "}", ""])
    contract = {"schema":"kcert.source-contract/v1","scalars":[], "separations":[list(pair) for pair in itertools.combinations(range(8), 2)],
                "buffers":[{"argument":i, "alignment":4, "readable":True, "writable":i>=5,
                            "initialized":[{"start":["view_offset",i],"length":["constant",4*extent]}]}
                           for i,extent in enumerate(extents)]}
    witness = {"arguments":[{"allocation":i} for i in range(8)],
               "allocations":[{"identity":i,"base":(i+1)<<36,"virtual_base":(i+1)<<36,"size":4*extent,
                               "live":True,"readable":True,"writable":i>=5,"buffer":{"kind":"pattern","bytes":[0]}}
                              for i,extent in enumerate(extents)]}
    depth = 0
    formatted = []
    for line in lines:
        if line.startswith("}"):
            depth -= 1
        formatted.append("  " * depth + line)
        if line.endswith("{"):
            depth += 1
    return "\n".join(formatted).encode(), contract, witness
