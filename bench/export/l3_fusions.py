"""Exact residual, gather and norm-epilogue schedules for Hopper L3 exports."""


def mark_fusions(problem, items, *, norm_indices=None):
    """Attach the schedule to the original stages so the Session verifies every edge."""
    from runtime.export.program_builder import sanitize_ident

    kernels = {sanitize_ident(entry["stage_id"], default="stage", allow_dot_dash=True): entry["kernel"]
               for item in items for entry in item.get("kernels", ())}

    if problem == 8:
        names = ("s7_native_batch_norm", "s10_native_batch_norm", "s11_add_Tensor", "s12_relu")
        left, right, add, relu = (kernels[name] for name in names)
        if (any(k.family != "bn" or k.notes.get("kernel") != "apply" for k in (left, right))
                or relu.notes.get("op") != "relu"):
            raise ValueError("Expected both ResNet normalization branches and residual ReLU")
        # Each same-index assembly preserves the prefix of both source loops.
        site = sum(k.steps[0][1][0] for k in (left, right, add, relu))
        left.notes["residual_normalizations"] = (names, site)
    elif problem == 18:
        import fusion_inline
        import lower

        cat, conv = "s9_cat", "s10_convolution_0"
        producer, consumer = kernels[cat], kernels[conv]
        (output,) = [b["argument"] for b in producer.contract["buffers"] if b["writable"]]
        joined = fusion_inline.inline_kernel(producer, consumer, producer.arguments[output][1:])
        producer.notes["cat_convolution"] = (conv, joined.source, lower.root_loop_site(joined.source))
    elif problem == 47:
        for index in ((10, 14) if norm_indices is None else norm_indices):
            norm, clamp = f"s{index}_linalg_vector_norm", f"s{index + 1}_clamp_min"
            reduction, epilogue = kernels[norm], kernels[clamp]
            extra = epilogue.steps[0][1][0]
            # The long #47 reduction otherwise maps 2048 outputs onto only
            # four CTAs. Four lanes per block preserve each output's tap order
            # and expose 512 independent CTAs to the Hopper scheduler.
            reduction.notes["norm_clamp"] = (clamp, extra, reduction.notes["inner"])


def apply_fusion(session, hint):
    if "residual_normalizations" in hint.notes:
        (left, right, add, relu), site = hint.notes["residual_normalizations"]
        ordered = [stage.id for stage in session.stages()]
        for other in ordered[ordered.index(left) + 1:ordered.index(right) + 1]:
            session = session.reorder(left, other)
        session = session.fuse([left, add, relu], name="residual_relu")
        name = "bn_residual_relu"
        session = session.fuse([right, "residual_relu"], name=name)
        session = session.lower(name, "loop.parallelize", at=[site], integers=[65535, 256])
        return session.lower(name, "loop.vectorize", at=[site + 7], integers=[4])

    if "cat_convolution" in hint.notes:
        conv, candidate, site = hint.notes["cat_convolution"]
        name = "cat_convolution"
        session = session.fuse([hint.stage_id, conv], name=name, mode="drop", candidate=candidate)
        return session.lower(name, "loop.map_output_folds", at=[site], integers=[65535, 128])

    if "norm_clamp" in hint.notes:
        clamp, extra, inner = hint.notes["norm_clamp"]
        name = hint.stage_id + "_clamped"
        session = session.fuse([hint.stage_id, clamp], name=name)
        for method, path, params, strings in hint.steps:
            if method == "loop.map_output_folds_tiled":
                params = [params[0], 4, inner // 4]
            session = session.lower(name, method, at=[path[0] + extra, *path[1:]], integers=params,
                                    strings=strings, policy=hint.policy)

    if "archived_inline" in hint.notes:
        orig = session
        ops = hint.notes["archived_inline"]
        try:
            for op in ops:
                prod, cons, name = op["prod"], op["cons"], op["name"]
                ordered = [s.id for s in session.stages()]
                if prod not in ordered or cons not in ordered:
                    return orig
                pi, ci = ordered.index(prod), ordered.index(cons)
                if pi > ci:
                    return orig
                for other in ordered[pi + 1:ci]:
                    session = session.reorder(prod, other)
                session = session.fuse([prod, cons], name=name, mode="drop", candidate=op["candidate"])
            live = {s.id: s for s in session.stages()}
            for op in ops:
                name = op["name"]
                if name in live and live[name].state != "lowered" and op.get("steps"):
                    for method, path, params, strings in op["steps"]:
                        kwargs = {"at": list(path), "integers": list(params)}
                        if strings:
                            kwargs["strings"] = list(strings)
                        if op.get("policy") and op["policy"] != "exact":
                            kwargs["policy"] = op["policy"]
                        session = session.lower(name, method, **kwargs)
                    if op.get("try_vec4") and len(op["steps"]) == 1 and op["steps"][0][0] == "loop.parallelize":
                        site = int(op["steps"][0][1][0])
                        try:
                            session = session.lower(name, "loop.vectorize", at=[site + 7], integers=[4])
                        except Exception:
                            pass
        except Exception:
            return orig
    return session


def mark_auto_inlines(
    raw_items,
    *,
    protected_storages: set[str],
    allow_consumers: tuple[str, ...] = ("elementwise", "reduce", "bn", "misc"),
    max_sites: int = 1,
    max_chain_len: int = 3,
    max_body_lines: int = 120,
    min_elements: int = 0,
    try_vec4: bool = False,
):
    """Automatically synthesize certified `session.fuse(mode='drop', candidate=...)` chains
    for single-consumer flat elementwise producers."""
    import fusion_inline
    import re
    from runtime.export.program_builder import sanitize_ident

    # Collect stage IDs already claimed by explicit/archived fusions.
    claimed: set[str] = set()
    for item in raw_items:
        if item.get("kind") != "stage":
            continue
        for e in item.get("kernels", ()):
            notes = e["kernel"].notes or {}
            if "archived_inline" in notes:
                for op in notes["archived_inline"]:
                    claimed.add(op["prod"])
                    claimed.add(op["cons"])
                    claimed.add(op["name"])
            if "norm_clamp" in notes:
                claimed.add(sanitize_ident(e["stage_id"], default="stage", allow_dot_dash=True))
                claimed.add(notes["norm_clamp"][0])
            if "residual_normalizations" in notes:
                claimed.update(notes["residual_normalizations"][0])
            if "cat_convolution" in notes:
                claimed.add(sanitize_ident(e["stage_id"], default="stage", allow_dot_dash=True))
                claimed.add(notes["cat_convolution"][0])
            if "score_producers" in notes:
                claimed.add(sanitize_ident(e["stage_id"], default="stage", allow_dot_dash=True))
                claimed.update(notes["score_producers"])
            if "same_index_inplace_tail" in notes:
                claimed.add(sanitize_ident(e["stage_id"], default="stage", allow_dot_dash=True))
                claimed.add(notes["same_index_inplace_tail"])

    # Flat ordered list of kernel entries across the segment.
    entries = []
    for item in raw_items:
        if item.get("kind") != "stage":
            continue
        abs_idx = item.get("abs_idx", -1)
        for ki, e in enumerate(item.get("kernels", ())):
            sid = sanitize_ident(e["stage_id"], default="stage", allow_dot_dash=True)
            entries.append({
                "abs_idx": abs_idx,
                "ki": ki,
                "orig_sid": sid,
                "cur_sid": sid,
                "kernel": e["kernel"],
                "orig_kernel": e["kernel"],
                "alive": True,
            })

    def _buf_rw(k):
        buf_ct = {int(b["argument"]): b for b in k.contract.get("buffers", ())}
        reads, writes = set(), set()
        for pos, arg in enumerate(k.arguments):
            if arg[0] != "buffer":
                continue
            bct = buf_ct.get(pos, {})
            if bct.get("readable", False):
                reads.add(arg[1])
            if bct.get("writable", False):
                writes.add(arg[1])
        return reads, writes

    chains_by_idx: dict[int, list[dict]] = {}

    for pi, pe in enumerate(entries):
        if not pe["alive"] or pe["orig_sid"] in claimed:
            continue
        pk = pe["kernel"]
        if getattr(pk, "family", "") != "elementwise":
            continue
        # Only inline single-output flat producers.
        writables = [int(b["argument"]) for b in pk.contract.get("buffers", ()) if b.get("writable")]
        if len(writables) != 1:
            continue
        w_pos = writables[0]
        w_arg = pk.arguments[w_pos]
        if w_arg[0] != "buffer" or int(w_arg[2]) != 0:
            continue
        out_st = w_arg[1]
        if out_st in protected_storages:
            continue
        # Never inline a strictly smaller broadcast producer into a much larger consumer
        # (e.g. 1M f32->i8 mask into 201M elementwise expands traffic & compute by 192x).
        p_src = pk.source.decode("utf-8") if isinstance(pk.source, bytes) else str(pk.source)
        p_mem_sizes = [int(x) for x in re.findall(r"memref<(\d+)x", p_src)]
        p_out_elems = int(pk.arguments[-1][1]) if pk.arguments and pk.arguments[-1][0] == "integer" else (max(p_mem_sizes) if p_mem_sizes else 0)
        if min_elements > 0 and (not p_mem_sizes or max(p_mem_sizes) < min_elements):
            continue
        p_reads, p_writes = _buf_rw(pk)
        if out_st in p_reads:
            continue  # in-place

        # Find all other alive kernels referencing out_st.
        readers = []
        other_writers = False
        for qi, qe in enumerate(entries):
            if qi == pi or not qe["alive"]:
                continue
            qr, qw = _buf_rw(qe["kernel"])
            if out_st in qw:
                other_writers = True
                break
            if out_st in qr:
                readers.append(qi)
        if other_writers or len(readers) != 1:
            continue
        ci = readers[0]
        if ci < pi or (ci - pi) > 8:
            continue
        ce = entries[ci]
        if ce["orig_sid"] in claimed:
            continue
        ck = ce["kernel"]
        if getattr(ck, "family", "") not in allow_consumers:
            continue
        c_out_elems = int(ck.arguments[-1][1]) if ck.arguments and ck.arguments[-1][0] == "integer" else 0
        if p_out_elems > 0 and c_out_elems > p_out_elems:
            continue

        # Ensure reordering P right before C does not cross any write to P's inputs.
        blocked = False
        for mi in range(pi + 1, ci):
            me = entries[mi]
            if not me["alive"]:
                continue
            _, mw = _buf_rw(me["kernel"])
            if mw & p_reads:
                blocked = True
                break
        if blocked:
            continue

        # Check chain length and resulting source size so verifier stays fast.
        existing_c_len = len(chains_by_idx.get(ci, ()))
        existing_p_len = len(chains_by_idx.get(pi, ()))
        if existing_c_len + existing_p_len + 1 > max_chain_len:
            continue

        # Check load-site count in consumer so we don't duplicate expensive producer work.
        try:
            # Verify producer is inlineable and count load sites in consumer.
            c_src = ck.source.decode("utf-8") if isinstance(ck.source, bytes) else str(ck.source)
            # Find parameter name(s) in consumer corresponding to out_st.
            c_args = [pos for pos, a in enumerate(ck.arguments) if a[0] == "buffer" and a[1] == out_st]
            if len(c_args) != 1:
                continue
            joined = fusion_inline.inline_kernel(pk, ck, (out_st, 0))
            j_src = joined.source.decode("utf-8") if isinstance(joined.source, bytes) else str(joined.source)
            if j_src.count("\n") > max_body_lines:
                continue
            # Estimate site count from _in suffix occurrences or load count.
            head_line = next(l for l in c_src.splitlines() if "gpu.func" in l)
            params_part = head_line[head_line.index("(") + 1:head_line.rindex(")")]
            pname = params_part.split(",")[c_args[0]].strip().split(":")[0].strip().lstrip("%")
            sites = len(re.findall(r"memref\.load\s+%" + re.escape(pname) + r"\[", c_src))
            if sites == 0 or sites > max_sites:
                continue
        except Exception:
            continue

        fused_name = sanitize_ident(f"{ce['cur_sid']}_in{pe['abs_idx']}", default="fused", allow_dot_dash=True)
        src = joined.source.decode("utf-8") if isinstance(joined.source, bytes) else str(joined.source)
        # If producer itself was the result of an earlier auto_inline chain, prepend its ops!
        chain = chains_by_idx.pop(pi, [])
        chain.append({
            "prod": pe["cur_sid"],
            "cons": ce["cur_sid"],
            "name": fused_name,
            "candidate": src,
            "steps": [[st[0], list(st[1]), list(st[2]), list(st[3])] for st in getattr(joined, "steps", ())],
            "policy": getattr(joined, "policy", "exact"),
            "try_vec4": bool(try_vec4 and getattr(ck, "family", "") == "elementwise"),
        })
        chains_by_idx.setdefault(ci, []).extend(chain)
        ce["cur_sid"] = fused_name
        ce["kernel"] = joined
        pe["alive"] = False

    for ci, chain in chains_by_idx.items():
        if chain:
            entries[ci]["orig_kernel"].notes["archived_inline"] = chain


def mark_archived_inlines(inline_groups, raw_items, *, try_vec4: bool = False):
    """Synthesize certified session.fuse(mode='drop', candidate=...) chains for archived inline groups."""
    import fusion_inline
    from runtime.export.program_builder import sanitize_ident

    by_abs = {item["abs_idx"]: item for item in raw_items if item.get("kind") == "stage" and "abs_idx" in item}
    for g in inline_groups:
        first, count, plan = int(g["first"]), int(g["count"]), g.get("plan") or {}
        sub_plans = plan.get("plans") or []
        counts = plan.get("counts") or [1] * len(sub_plans)
        producers = sorted(int(p) for p in (plan.get("producers") or []))
        if not producers or len(sub_plans) != len(counts):
            continue
        members = [first + sum(int(c) for c in counts[:i]) for i in range(len(counts))]
        if any(m not in by_abs for m in members):
            continue
        active = {
            m: [(sanitize_ident(e["stage_id"], default="stage", allow_dot_dash=True), e["kernel"])
                for e in by_abs[m]["kernels"]]
            for m in members
        }
        anchor_kernel = by_abs[members[0]]["kernels"][0]["kernel"]
        chain = []
        for p in producers:
            if p not in active or len(active[p]) != 1:
                continue
            prod_id, prod_k = active[p][0]
            writables = [b["argument"] for b in prod_k.contract.get("buffers", ()) if b.get("writable")]
            if len(writables) != 1:
                continue
            out_arg = prod_k.arguments[writables[0]]
            if out_arg[0] != "buffer":
                continue
            out = out_arg[1:]
            hits = [
                (s, ki, sid, sk)
                for s in sorted(active) if s > p
                for ki, (sid, sk) in enumerate(active[s])
                if any(a[0] == "buffer" and a[1] == out[0] for a in sk.arguments)
            ]
            if len(hits) != 1:
                continue
            cons_s, cons_ki, cons_id, cons_k = hits[0]
            if any(k in (cons_k.notes or {}) for k in (
                "tf32_mma_bmm", "conv_nhwc_splitk", "nhwc_bn_stats_cta",
                "krsc_pack_smem", "stem_im2col_cta", "direct_tn",
            )):
                continue
            try:
                joined = fusion_inline.inline_kernel(prod_k, cons_k, out)
            except Exception:
                continue
            fused_name = sanitize_ident(f"{cons_id}_in{p}", default="fused", allow_dot_dash=True)
            src = joined.source.decode("utf-8") if isinstance(joined.source, bytes) else str(joined.source)
            chain.append({
                "prod": prod_id,
                "cons": cons_id,
                "name": fused_name,
                "candidate": src,
                "steps": [[st[0], list(st[1]), list(st[2]), list(st[3])] for st in getattr(joined, "steps", ())],
                "policy": getattr(joined, "policy", "exact"),
                "try_vec4": bool(try_vec4 and getattr(cons_k, "family", "") == "elementwise"),
            })
            active[cons_s][cons_ki] = (fused_name, joined)
            active.pop(p, None)
        if chain:
            anchor_kernel.notes["archived_inline"] = chain
