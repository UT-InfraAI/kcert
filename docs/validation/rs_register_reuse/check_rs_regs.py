"""One-time SASS spot-check (#1702 review 008 item 5): in the consumer K loop of the model_21 RS kernel, no
instruction writes a register of the A fragment of a register-A HGMMA group while that group is in flight.

A group is the HGMMAs issued up to and including one marked gsb0 (wgmma.commit_group). WARPGROUP.DEPBAR.LE gsb0, N
(wgmma.wait_group N) retires all but the N most recent groups. Destinations are the first operand, widened by the
.64/.128 suffix; stores, barriers, branches and HGMMA (whose destination is the accumulator) write no A register.
Usage: check_rs_regs.py FILE.sass START_ADDR END_ADDR (hex)."""
import re, sys
path, start, end = sys.argv[1], int(sys.argv[2], 16), int(sys.argv[3], 16)
LINE = re.compile(r"^\s+/\*([0-9a-f]{4,})\*/\s+(@!?U?P\w+\s+)?([A-Z][A-Z0-9_.]*)\s*(.*?)\s*;")
NOWRITE = ("ST", "SYNCS", "BRA", "BAR", "EXIT", "WARPGROUP", "NANOSLEEP", "FENCE", "DEPBAR", "RED", "ATOM",
           "UTMA", "UBLKCP", "NOP", "CCTL", "MEMBAR", "WARPSYNC", "BSSY", "BSYNC", "CALL", "RET", "YIELD")
groups, current, issued, violations, n = [], set(), 0, [], 0
for raw in open(path):
    m = LINE.match(raw)
    if not m:
        continue
    addr, op, args = int(m.group(1), 16), m.group(3), m.group(4)
    if not (start <= addr <= end):
        continue
    n += 1
    if op.startswith("HGMMA"):
        ops = [a.strip() for a in args.split(",")]
        a = re.fullmatch(r"R(\d+)", ops[1])
        if a:
            current |= {int(a.group(1)) + i for i in range(4)}
            issued += 1
        if "gsb0" in args:
            groups.append((addr, current)); current = set()
        continue
    d = re.match(r"WARPGROUP\.DEPBAR\.LE", op + " " + args)
    if op == "WARPGROUP.DEPBAR.LE":
        keep = int(args.split(",")[1].strip(), 16)
        groups = groups[len(groups) - keep:] if keep else []
        continue
    if op.startswith(NOWRITE):
        continue
    dst = re.match(r"R(\d+)\b", args)
    if not dst:
        continue
    width = 4 if ".128" in op or ".X4" in op else 2 if ".64" in op or ".X2" in op else 1
    regs = {int(dst.group(1)) + i for i in range(width)}
    live = set().union(*(g for _, g in groups)) | current
    if regs & live:
        violations.append((hex(addr), op, args, sorted(regs & live)))
print(f"{n} instructions in [{hex(start)}, {hex(end)}], {issued} register-A HGMMAs, groups still in flight at the end: {len(groups)}")
for v in violations:
    print("VIOLATION", *v)
print("PASSED" if not violations else "FAILED")
