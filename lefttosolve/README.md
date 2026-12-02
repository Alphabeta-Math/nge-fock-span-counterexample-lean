# LeftToSolve checker compatibility package

This package is reserved for the complete statement and its disproof at the current upstream checker pin: formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The native Steps2–4 project at the repository root keeps its existing Lean4.36.0-rc2 pin and continuing coordinator. Its proof credit is independent of this compatibility package. No source result is credited by creating this directory.

The local ignored `.lake/packages` symlink reuses the exact prebuilt reputable Mathlib cache from the existing checker checkout. On a fresh host, run `lake update` and `lake exe cache get` here. Do not rebuild upstream libraries. Statement/disproof sources and exact compiler/axiom receipts will be added after the full native endpoint is verified; they are not complete yet.
