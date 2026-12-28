"""Build with a prepared Lean 4.35 installation and read-only package objects.

The project object directory is separate from Lake's output. A resumed run
checks both the source/dependency keys and all the Lean object parts.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "TensorWightman"
CONFIG = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
IMPORT = re.compile(r"^(?:public )?import[ \t]+([\w.]+)[ \t]*$", re.MULTILINE)
PARTS = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
TENSOR_OUT = ROOT / ".lake/verify"


def require(test, message):
    if not test:
        raise SystemExit(message)


def fingerprint(base, files):
    digest = sha256()
    for path in sorted(files):
        data = path.read_bytes()
        digest.update(path.relative_to(base).as_posix().encode() + b"\0")
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
    return digest.hexdigest()


def key(value):
    return sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def scratch_env(folder):
    folder.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR", "LEAN_GITHASH"):
        env.pop(name, None)
    for name in ("TMP", "TEMP", "TMPDIR"):
        env[name] = str(folder)
    env.update(LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0", PYTHONDONTWRITEBYTECODE="1")
    return env


def run(cmd, cwd, env, capture=False):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, stderr=subprocess.STDOUT,
                          stdout=subprocess.PIPE if capture else None)
    if proc.returncode:
        if proc.stdout:
            print(proc.stdout, file=sys.stderr)
        raise SystemExit(f"{cmd[0]} failed with status {proc.returncode}")
    return proc.stdout.strip() if capture else ""


def order(modules, allowed=()):
    """Return a deterministic dependency order and reject incomplete inputs."""
    graph = {}
    for name, path in modules.items():
        source = path.read_text(encoding="utf-8")
        imports = IMPORT.findall(source)
        require(source.startswith("module\n") and imports, f"Invalid module header in {path}")
        for dep in imports:
            require(dep in modules or dep.startswith("Mathlib.") or dep in allowed,
                    f"Unknown import {dep} in {path}")
        graph[name] = [d for d in imports if d in modules]
    result = {}
    visiting = set()

    def visit(name):
        if name in result:
            return
        require(name not in visiting, f"Import cycle at {name}")
        visiting.add(name)
        for dep in graph[name]:
            visit(dep)
        visiting.remove(name)
        result[name] = graph[name]

    for name in sorted(graph):
        visit(name)
    return result


def tensor_sources():
    files = [ROOT / f"{PACKAGE}.lean", *sorted((ROOT / PACKAGE).rglob("*.lean"))]
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in files}
    graph = order(modules)
    seen, todo = set(), [PACKAGE]
    while todo:
        current = todo.pop()
        if current not in seen:
            seen.add(current)
            todo.extend(graph[current])
    require(seen == modules.keys(), f"Unreachable modules {sorted(modules.keys() - seen)}")
    return modules, graph


def tensor_inputs(modules):
    return [*modules.values(), *sorted((ROOT / "examples").glob("*.lean")),
            *(ROOT / name for name in CONFIG), Path(__file__).resolve(),
            ROOT / "verification/Replay.lean", ROOT / "verification/verify.py"]


def environment_options(parser: argparse.ArgumentParser):
    layout = parser.add_mutually_exclusive_group()
    layout.add_argument("--lean-env", type=Path, default=os.environ.get("LEAN_ENV"),
                        help="prepared directory containing toolchain/ and mathlib4/")
    layout.add_argument("--lake-deps", action="store_true",
                        help="use Lean on PATH and this checkout's Lake dependencies (default)")
    parser.add_argument("--resume", action="store_true",
                        help="reuse matching, locally trusted verification checkpoints")
    report = parser.add_mutually_exclusive_group()
    report.add_argument("--save", action="store_true", help="record a successful complete run")
    report.add_argument("--match", action="store_true", help="compare with the published report")


def options(parser: argparse.ArgumentParser):
    environment_options(parser)
    parser.add_argument("--through", choices=("compile", "kernel", "all"), default="all",
                        help="optionally stop before kernel replay or before the examples")


def finish_report(path, lines, args):
    text = "\n".join(lines) + "\n"
    if args.save:
        path.write_text(text, encoding="utf-8")
    if args.match:
        require(path.is_file() and path.read_text(encoding="utf-8") == text,
                "Verification succeeded but the report differs from " + path.name)
        print("Report agrees with " + path.name, flush=True)


class Installation:
    def __init__(self, args):
        self.env = scratch_env(TENSOR_OUT / "tmp")
        if args.lake_deps or args.lean_env is None:
            self.lean = "lean"
            self.packages = ROOT / ".lake/packages"
            self.mathlib = self.packages / "mathlib"
        else:
            home = args.lean_env.resolve()
            self.lean = str(home / "toolchain/bin/lean")
            self.mathlib = home / "mathlib4"
            self.packages = self.mathlib / ".lake/packages"
        self.version = run([self.lean, "--version"], ROOT, self.env, True)
        check = run([self.lean, "--githash"], ROOT, self.env, True)
        pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
        require(check == COMMIT and f"version {pin}," in self.version, self.version)
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        self.paths = []
        self.pins = {}
        for package in manifest["packages"]:
            name, rev = package["name"], package["rev"]
            require(package["type"] == "git" and re.fullmatch("[a-f0-9]{40}", rev),
                    f"Unpinned dependency {name}")
            repo = self.mathlib if name == "mathlib" else self.packages / name
            require((repo / ".git").exists(), f"No prepared Git checkout at {repo}")
            actual = run(["git", "rev-parse", "HEAD"], repo, self.env, True)
            require(actual == rev, f"{name} expected {rev}, got {actual}")
            dirty = run(["git", "status", "--porcelain", "--untracked-files=no"],
                        repo, self.env, True)
            require(not dirty, f"Modified tracked files in {repo}")
            self.pins[name] = rev
            lib = repo / ".lake/build/lib/lean"
            if lib.is_dir():
                self.paths.append(lib)
        require((self.mathlib / ".lake/build/lib/lean/Mathlib").is_dir(),
                f"Missing Mathlib build at {self.mathlib}")
        self.toolchain = f"Lean {pin} commit {check}"
        self.id = key([self.version, self.pins])

    def command(self, args, libs, cwd=ROOT, capture=False):
        env = dict(self.env, LEAN_PATH=os.pathsep.join(map(str, [*libs, *self.paths])))
        return run([self.lean, "-j2", *args], cwd, env, capture)


def parts(out, name):
    stem = name.replace(".", "/")
    return [out / (stem + suffix) for suffix in PARTS]


def build(installation, root, folder, modules, graph, resume, *, libs=(), prior=""):
    """Compile in import order. Includes all split object parts in local checkpoints."""
    out = folder / "lib/lean"
    state = folder / "checkpoints"
    state.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    expected = {parts(out, name)[0] for name in modules}
    unexpected = set(out.rglob("*.olean")) - expected
    require(not unexpected, f"Unlisted Lean objects in {out}: {sorted(unexpected)}")
    keys = {}
    for index, (name, deps) in enumerate(graph.items(), 1):
        path = modules[name]
        files = parts(out, name)
        record = state / (name + ".json")
        source = sha256(path.read_bytes()).hexdigest()
        inputs = key([installation.id, prior, name, source, [keys[m] for m in deps]])
        if resume and record.is_file() and all(p.is_file() for p in files):
            cached = json.loads(record.read_text())
            if cached["inputs"] == inputs and cached["outputs"] == fingerprint(out, files):
                keys[name] = key(cached)
                continue
        print(f"[{index}/{len(modules)}] {name}", flush=True)
        record.unlink(missing_ok=True)
        files[0].parent.mkdir(parents=True, exist_ok=True)
        source_root = root if name.startswith("TensorWightman.") else path.parent
        command = ["--root=" + str(source_root), "-o", str(files[0]), str(path.relative_to(root))]
        result = installation.command(command, [out, *libs], cwd=root, capture=True)
        if result:
            print(result, flush=True)
        require("warning:" not in result and "sorryAx" not in result,
                f"Unexpected diagnostic compiling {name}")
        require(all(p.is_file() for p in files), f"Missing output parts for {name}")
        require(source == sha256(path.read_bytes()).hexdigest(), f"Source changed during build {name}")
        checkpoint = {"inputs": inputs, "outputs": fingerprint(out, files)}
        temporary = record.with_suffix(".new")
        temporary.write_text(json.dumps(checkpoint, sort_keys=True) + "\n")
        temporary.replace(record)
        keys[name] = key(checkpoint)
    return out, key(keys)


def check_result(result, ending):
    require(result.endswith(ending), result or f"Missing result, expected {ending}")
    require("sorryAx" not in result and "warning:" not in result, result)
    print(result, flush=True)
