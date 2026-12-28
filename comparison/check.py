#!/usr/bin/env python3
"""Check the optional comparison with the scalar OSReconstruction records."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import time
from urllib.request import urlopen

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "verification"))
from build import (ROOT, TENSOR_OUT, Installation, build, check_result, environment_options,
                   fingerprint, finish_report, key, require, tensor_inputs, tensor_sources)

WORK = ROOT / ".lake/comparison"
CLIENTS = ("OSComparison", "OSBoundary", "OSProduction")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MANIFEST = HERE / "sources.tsv"
SOURCES = {
    "xiyin137/OSreconstruction": "cf0904e34a7c146a9f312f601e3707dca4a87697",
    "mrdouglasny/gaussian-field": "e28a381288f0c6cdd275f9fd84cfb1b20feea957",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    rows = {}
    for line in MANIFEST.read_text(encoding="utf-8").splitlines():
        module, url, digest = line.split("\t")
        require(re.fullmatch(r"\w+(?:\.\w+)*", module) and module not in rows,
                f"Invalid or duplicate module {module}")
        require(any(url.startswith(f"https://raw.githubusercontent.com/{repo}/{rev}/")
                    for repo, rev in SOURCES.items()), f"Unpinned repository for {module}")
        require(url.endswith("/" + module.replace(".", "/") + ".lean")
                and re.fullmatch("[a-f0-9]{64}", digest), f"Invalid source for {module}")
        rows[module] = url, digest
    require(len(rows) == 39, "Incomplete comparison manifest")
    return rows


def download(module, url, digest, path):
    print(f"Downloading {module}", flush=True)
    for attempt in range(3):
        try:
            with urlopen(url, timeout=45) as stream:
                data = stream.read()
            break
        except OSError:
            if attempt == 2:
                raise
            time.sleep(1 + attempt)
    require(hashlib.sha256(data).hexdigest() == digest, f"Download mismatch on {module}")
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_bytes(data)


def sources(args):
    base = args.sources.resolve() if args.sources else WORK / "sources"
    paths = {}
    for m, (url, digest) in inventory().items():
        path = base / (m.replace(".", "/") + ".lean")
        if not path.exists() and args.fetch:
            download(m, url, digest, path)
        require(path.is_file(), f"Missing {path}. Supply --sources DIR or use --fetch.")
        require(sha(path) == digest, f"Source mismatch on {m}")
        paths[m] = path
    return base, paths


def compile_one(inst, name, base, path, libs, inputs, resume):
    out = WORK / "objects"
    obj = out / (name.replace(".", "/") + ".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    log = WORK / "logs" / (name + ".log")
    state = log.with_suffix(".json")
    log.parent.mkdir(exist_ok=True, parents=True)

    def checkpoint():
        files = [p for p in obj.parent.glob(obj.stem + ".*") if p.is_file()]
        return {"inputs": inputs, "log": sha(log), "objects": fingerprint(out, files)}

    if not (resume and state.is_file() and log.is_file() and obj.is_file()
            and json.loads(state.read_text()) == checkpoint()):
        print(f"Compiling {name}", flush=True)
        state.unlink(missing_ok=True)
        args = ["--root=" + str(base), "-o", str(obj), str(path.relative_to(base))]
        text = inst.command(args, [out, *libs], cwd=base, capture=True)
        require(obj.is_file(), f"No object for {name}")
        log.write_text(text, encoding="utf-8")
        state.write_text(json.dumps(checkpoint(), sort_keys=True) + "\n")
    return log.read_text(encoding="utf-8")


def axiom_reports(m, path, output):
    total = path.read_text(encoding="utf-8").count("#print axioms ")
    names = set()
    for line in output.splitlines():
        hit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        require(hit and set(hit[2].split(", ")) <= AXIOMS, f"Unexpected output for {m}\n{line}")
        names.add(hit[1])
    require(0 < total == len(names) == len(output.splitlines()), f"Invalid reports for {m}")
    return total


def inputs():
    return [MANIFEST, HERE / "check.py", HERE / "Replay.lean",
            *(HERE / (m + ".lean") for m in CLIENTS)]


def verify(args):
    before = fingerprint(HERE, inputs())
    root, upstream = sources(args)
    print(f"Verified the SHA-256 digests of {len(upstream)} upstream files", flush=True)
    if args.fetch_only:
        return
    inst = Installation(args)
    modules, graph = tensor_sources()
    tensor_hash = fingerprint(ROOT, tensor_inputs(modules))
    lib, lib_key = build(inst, ROOT, TENSOR_OUT, modules, graph, args.resume)
    out = WORK / "objects"
    expected = set(CLIENTS).union(upstream)
    present = {p.relative_to(out).with_suffix("").as_posix().replace("/", ".")
               for p in out.rglob("*.olean")}
    require(present <= expected, f"Unlisted comparison objects in {out}")
    record = [inst.toolchain, "Mathlib " + inst.pins["mathlib"],
              "Library input SHA-256 " + tensor_hash, "Comparison input SHA-256 " + before]
    state = inst.id
    warnings = 0
    for m, path in upstream.items():
        state = key([state, m, sha(path)])
        text = compile_one(inst, m, root, path, [], state, args.resume)
        warnings += text.count("warning:")
    record += [f"Upstream files {len(upstream)}, original warnings {warnings}",
               "Source manifest SHA-256 " + sha(MANIFEST)]
    state = key([state, lib_key])
    total = 0
    logs = []
    for m in CLIENTS:
        path = HERE / (m + ".lean")
        state = key([state, m, sha(path)])
        text = compile_one(inst, m, HERE, path, [lib], state, args.resume)
        count = axiom_reports(m, path, text)
        total += count
        logs.extend(text.splitlines())
        record.append(f"{m} axiom reports {count}")
    reports = "\n".join(logs) + "\n"
    (WORK / "axioms.txt").write_text(reports, encoding="utf-8")
    record += [f"Named axiom reports {total}, no comparison warnings",
               "Reports SHA-256 " + sha(WORK / "axioms.txt")]
    print("\n".join(record), flush=True)
    print("Replaying the comparison and its upstream proof dependencies", flush=True)
    replay = inst.command(["--run", "comparison/Replay.lean", *CLIENTS, "--support", *upstream],
                          [out, lib], capture=True)
    check_result(replay, "Comparison kernel replay passed")
    record.append(replay)
    after, _ = tensor_sources()
    require(tensor_hash == fingerprint(ROOT, tensor_inputs(after))
            and before == fingerprint(HERE, inputs()), "Inputs changed during verification")
    for m, (_, digest) in inventory().items():
        require(sha(upstream[m]) == digest, f"Source changed during verification for {m}")
    finish_report(HERE / "checks.txt", record, args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    environment_options(parser)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--fetch", action="store_true", help="download missing pinned upstream files")
    group.add_argument("--sources", type=Path, help="offline source tree in module-name layout")
    parser.add_argument("--fetch-only", action="store_true",
                        help="stop after preparing and checking the upstream files")
    args = parser.parse_args()
    if args.fetch_only and (args.match or args.save):
        parser.error("--save and --match require a complete run")
    verify(args)


if __name__ == "__main__":
    main()
