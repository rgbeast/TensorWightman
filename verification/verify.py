#!/usr/bin/env python3
"""Compile and kernel-check Tensor Wightman using a prepared Lean 4.35 environment."""

import argparse
import sys

sys.dont_write_bytecode = True

from build import (Installation, ROOT, TENSOR_OUT, build, check_result, fingerprint,
                   finish_report, options, require, tensor_inputs, tensor_sources)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    args = parser.parse_args()
    if (args.save or args.match) and args.through != "all":
        parser.error("--save and --match require a complete run")

    modules, graph = tensor_sources()
    before = fingerprint(ROOT, tensor_inputs(modules))
    inst = Installation(args)
    print(inst.version, flush=True)
    lib, _ = build(inst, ROOT, TENSOR_OUT, modules, graph, args.resume)
    if args.through == "compile":
        return

    print("Replaying every safe tensor declaration in the kernel", flush=True)
    result = inst.command(["--run", "verification/Replay.lean", *graph], [lib], capture=True)
    check_result(result, "Kernel replay passed")
    if args.through == "kernel":
        return
    examples = sorted((ROOT / "examples").glob("*.lean"))
    require(examples, "Missing examples")
    for path in examples:
        print(f"Checking {path.name}", flush=True)
        output = inst.command([str(path.relative_to(ROOT))], [lib], capture=True)
        require("sorryAx" not in output and "warning:" not in output, output)
    after, _ = tensor_sources()
    require(before == fingerprint(ROOT, tensor_inputs(after)), "Inputs changed during verification")
    record = [inst.toolchain, f"Mathlib {inst.pins['mathlib']}",
              f"Independent examples {len(examples)}", result, f"Input digest SHA-256 {before}"]
    print(record[-1], flush=True)
    finish_report(ROOT / "verification/checks.txt", record, args)


if __name__ == "__main__":
    main()
