#!/usr/bin/env python3
"""Resolve the paper's Lean references to lines in the public release."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
REPO = "https://github.com/rgbeast/TensorWightman"
TAG = "v1.0.0"
DECL = re.compile(
    r"^(?:@\[[^\n]*?\]\s*)?(?:(?:noncomputable|protected|private|public|partial)\s+)*"
    r"(?:lemma|theorem|def|abbrev|structure|inductive|class)\s+([^\s:({\[]+)", re.M
)


def resolve(kind, module, name):
    folder = "TensorWightman" if kind == "lean" else "comparison"
    path = ROOT / folder / (module + ".lean")
    source = path.read_text(encoding="utf-8")
    matches = [m for m in DECL.finditer(source) if m[1] == name]
    if len(matches) != 1:
        raise ValueError(f"{path.name} has {len(matches)} declarations named {name}")
    line = source[:matches[0].start(1)].count("\n") + 1
    return f"{REPO}/blob/{TAG}/{folder}/{module}.lean\\#L{line}"


def main():
    text = "\n".join(f.read_text(encoding="utf-8") for f in sorted(PAPER.glob("*.tex")))
    keys = set(re.findall(r"\\bibitem\{([^{}]+)\}", text))
    refs = {k for group in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^{}]+)\}", text)
            for k in group.split(",")}
    if keys != refs:
        raise ValueError(f"Uncited {keys - refs}, unresolved {refs - keys}")
    links = set(re.findall(r"\\(lean|adapter)\{(\w+)\}\{([\w.']+)\}", text))
    errors = []
    for kind, module, name in sorted(links):
        try:
            url = resolve(kind, module, name)
        except (ValueError, OSError) as error:
            errors.append(str(error))
            continue
        print(r"\expandafter\def\csname dest:" + module + ":" + name + r"\endcsname{" + url + "}")
    if errors:
        raise SystemExit("\n".join(errors))


if __name__ == "__main__":
    main()
