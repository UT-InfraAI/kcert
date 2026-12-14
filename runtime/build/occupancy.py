"""Resident blocks per multiprocessor, and the persistent grid they imply (#600).

A persistent kernel (a grid-stride loop over output tiles, such as the printed ``wgmma`` GEMMs) is correct for every
grid size: its refinement theorems quantify over the plan's grid. The grid only decides performance. The best grid
fills every multiprocessor with as many blocks as can be resident at once, which depends on the built binary.

``resident_blocks`` applies the occupancy rules of the CUDA occupancy calculator to the profile's limits
(``runtime/target_profiles.json``) and the inspected resources of one cubin:

- blocks: at most ``resident_blocks_per_sm``;
- warps: ``resident_warps_per_sm`` divided by the block's warps;
- registers: each warp allocates ``registers_per_thread * 32`` rounded up to ``register_allocation_unit`` from one
  of the SM's ``register_sub_partitions`` (4) sub-partitions, each with ``registers_per_block / 4`` (16,384)
  registers, so an SM holds ``4 * floor(16384 / per_warp)`` warps (#1115). A block launches only if
  ``per_warp * roundUp(warps, 4) <= registers_per_block`` (the hardware check of CUDA's ``cuda_occupancy.h``,
  ``cudaOccMaxBlocksPerSMRegsLimit``); otherwise no block is resident;
- shared memory: each block allocates its static and dynamic bytes plus ``workgroup_reserved_bytes_per_block``
  (the 1 KB CUDA reserves), rounded up to ``workgroup_allocation_unit``, out of ``workgroup_bytes_per_sm``.

The resident count is the smallest of the four. The warp, block, per-SM shared memory and reservation limits
equal the Rocq profile constants (``spec/profiles/*_v0/Limits.v``; test/local/test_target_profiles.py). The two
allocation units are the CUDA occupancy calculator's values for compute capabilities 8.0 and 9.0. They are a
performance model, not a proof premise: no theorem depends on the grid this module chooses.
"""
from __future__ import annotations

from typing import Any

from runtime import profiles

GRID_LIMIT = 65535  # the persistent-grid range of the printed wgmma request


def _round_up(value: int, unit: int) -> int:
    return -(-value // unit) * unit


def launch_registers_per_block(profile: str, threads_per_block: int, registers_per_thread: int) -> int:
    """The registers the hardware launch check assumes for one block: the warp count rounded up to the sub-partitions."""
    limits = profiles.profile(profile)["limits"]
    per_warp = _round_up(registers_per_thread * 32, limits["register_allocation_unit"])
    return per_warp * _round_up(-(-threads_per_block // 32), limits["register_sub_partitions"])


def resident_blocks(profile: str, threads_per_block: int, registers_per_thread: int, static_workgroup_bytes: int,
                    dynamic_workgroup_bytes: int = 0) -> dict[str, Any]:
    """The resident blocks per multiprocessor of one binary, with the count each limit allows."""
    limits = profiles.profile(profile)["limits"]
    for name, value in (("threads_per_block", threads_per_block), ("registers_per_thread", registers_per_thread),
                        ("static_workgroup_bytes", static_workgroup_bytes),
                        ("dynamic_workgroup_bytes", dynamic_workgroup_bytes)):
        if type(value) is not int or value < 0:
            raise ValueError(f"occupancy: {name} must be a nonnegative integer")
    if not 0 < threads_per_block <= limits["block_threads"]:
        raise ValueError("occupancy: the block thread count is outside the profile")
    if registers_per_thread > limits["registers_per_thread"]:
        raise ValueError("occupancy: the register count is outside the profile")
    warps = -(-threads_per_block // 32)
    shared = static_workgroup_bytes + dynamic_workgroup_bytes
    if shared > limits["optin_workgroup_bytes_per_block"]:
        raise ValueError("occupancy: the shared memory exceeds the per-block opt-in budget")
    allowed = {"blocks": limits["resident_blocks_per_sm"], "warps": limits["resident_warps_per_sm"] // warps}
    if registers_per_thread:
        per_warp = _round_up(registers_per_thread * 32, limits["register_allocation_unit"])
        partitions = limits["register_sub_partitions"]
        if launch_registers_per_block(profile, threads_per_block, registers_per_thread) > limits["registers_per_block"]:
            allowed["registers"] = 0
        else:
            allowed["registers"] = (limits["registers_per_block"] // partitions // per_warp) * partitions // warps
    per_block = _round_up(shared + limits["workgroup_reserved_bytes_per_block"], limits["workgroup_allocation_unit"])
    allowed["shared_memory"] = limits["workgroup_bytes_per_sm"] // per_block
    count = min(allowed.values())
    return {"profile": profile, "threads_per_block": threads_per_block, "registers_per_thread": registers_per_thread,
            "workgroup_bytes": shared, "allowed": allowed, "blocks_per_sm": count,
            "limited_by": sorted(name for name, value in allowed.items() if value == count)}


def persistent_grid(profile: str, multiprocessors: int, threads_per_block: int, registers_per_thread: int,
                    static_workgroup_bytes: int, dynamic_workgroup_bytes: int = 0) -> dict[str, Any]:
    """Resident blocks per multiprocessor times the multiprocessor count, within the request's grid range."""
    if type(multiprocessors) is not int or multiprocessors <= 0:
        raise ValueError("occupancy: the multiprocessor count must be positive")
    occupancy = resident_blocks(profile, threads_per_block, registers_per_thread, static_workgroup_bytes,
                                dynamic_workgroup_bytes)
    if occupancy["blocks_per_sm"] < 1:
        raise ValueError("occupancy: no block of this binary can be resident")
    grid = min(occupancy["blocks_per_sm"] * multiprocessors, GRID_LIMIT)
    return {**occupancy, "multiprocessors": multiprocessors, "grid": grid}


def receipt_occupancy(profile: str, receipt: dict[str, Any], binding: dict[str, Any], multiprocessors: int) -> dict[str, Any]:
    """``persistent_grid`` from a build receipt's inspected resources and its launch binding."""
    resources = receipt["resources"]
    threads = binding["block_dim"][0] * binding["block_dim"][1] * binding["block_dim"][2]
    return persistent_grid(profile, multiprocessors, threads, resources["reg_count"], resources["static_smem_bytes"],
                           binding.get("dynamic_smem_bytes", 0))


def check_occupancy_request(profile: str, binding: dict[str, Any], requested: int) -> None:
    """Refuse a request no binary could meet: more resident warps or blocks than the profile allows."""
    threads = binding["block_dim"][0] * binding["block_dim"][1] * binding["block_dim"][2]
    limits = profiles.profile(profile)["limits"]
    if requested * -(-threads // 32) > limits["resident_warps_per_sm"] or requested > limits["resident_blocks_per_sm"]:
        raise ValueError("occupancy: the requested blocks per SM exceed the profile's resident warps or blocks")


def requested_occupancy(profile: str, receipt: dict[str, Any], binding: dict[str, Any], requested: int) -> dict[str, Any]:
    """The outcome of an occupancy request (``min_blocks_per_sm``, emit/OccupancyHint.v) on one build.

    The request is a launch-bounds hint (``.minnctapersm`` with the ``.maxntid`` of the known block size). ptxas
    may meet it by allocating fewer registers, and may then spill. The record states what the binary reaches,
    with its local and stack bytes, so a spilling or unmet request is reported, not hidden."""
    check_occupancy_request(profile, binding, requested)
    threads = binding["block_dim"][0] * binding["block_dim"][1] * binding["block_dim"][2]
    resources = receipt["resources"]
    reached = resident_blocks(profile, threads, resources["reg_count"], resources["static_smem_bytes"],
                              binding.get("dynamic_smem_bytes", 0))
    return {"min_blocks_per_sm": requested, "threads_per_block": threads,
            "registers_per_thread": resources["reg_count"], "local_bytes_per_thread": resources["local_bytes"],
            "stack_bytes_per_thread": resources["stack_bytes"], "blocks_per_sm": reached["blocks_per_sm"],
            "met": reached["blocks_per_sm"] >= requested}
