#!/usr/bin/env python3
"""AST zero-float gate for verification scripts.

Verifies (float_literals, float_calls, float_imports) == (0, 0, 0) on every
exact verification script (excluding hp_check.py which uses mpmath arbitrary
precision).
"""
import ast
import sys
from pathlib import Path

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "random", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex", "pow"}


def check_file(path: Path) -> tuple[int, int, int, list[str]]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_lits = 0
    float_calls = 0
    float_imps = 0
    details: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
            details.append(f"line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in FORBIDDEN_CALLS:
                float_calls += 1
                details.append(f"line {node.lineno}: forbidden call {fn.id}()")
            elif isinstance(fn, ast.Attribute) and fn.attr in {"float", "float64", "float32"}:
                float_calls += 1
                details.append(f"line {node.lineno}: forbidden attr .{fn.attr}()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    float_imps += 1
                    details.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    float_imps += 1
                    details.append(f"line {node.lineno}: forbidden from-import {node.module}")
    return float_lits, float_calls, float_imps, details


def main() -> int:
    targets = [Path(a) for a in sys.argv[1:]]
    if not targets:
        repo = Path(__file__).resolve().parent.parent
        targets = [
            repo / "scripts" / "verify_zero_float.py",
            repo / "scripts" / "check_tex_parity.py",
            repo / "tests" / "test_matroids.py",
        ]
    ok = True
    for t in targets:
        fl, fc, fi, details = check_file(t)
        print(f"AST {t.name}: ({fl}, {fc}, {fi})")
        for d in details:
            print(f"  - {d}")
        if (fl, fc, fi) != (0, 0, 0):
            ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
