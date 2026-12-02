# Reproduction

English: install pdfLaTeX with AMS,hyperref,TikZ, then run `python3 scripts/build_english.py`. Build receipt binds exact TeX/PDF/log bytes. The local preparation downloaded texlive-pictures and texlive-latex-recommended Debianpackages and unpacked them in /tmp/nge-latex-deps without changing the system; TEXINPUTS can point at that tree.

Originalsource: `python3 scripts/fetch_source.py` downloads and verifies the exact sourcePDF. Exact arithmetic: `python3 scripts/verify_zigzag.py` uses only Python’s standardlibrary. It checks the generic Laurent-polynomial obstruction under both source grading readings, exact t=1/t=2 specializations, and 54 independent differential-relation cases. Its certificate agrees with English v3: L=t²([H]+[y²])−t[xy] gives 0,0,+2 on the matching vectors and specified image. Here H=p2^(2), E=y²−H, and the nested vector is xy+yz+t^(-1)H+cE, with c=1 under the displayed rule and c=t under the worked-example exponents. The script checks L(base)=L(E)=0; Laurent-linearity proves the arbitrary-c identity, independently of its five sample c checks. The script’s auxiliary Y2=2H−y² is not H. These are computation checks, not Lean verification. See the [v2 computation review](research/exact-computation-review-v2.md) for the coordinate conversion and reading limits, and the [research index](research/README.md) for preserved historical records.

Lean: pinned Lean4.36.0-rc2 and Mathlib65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. The native workflow owns compiler, recursive-axiom and final coordinator evidence; `deferCloseout` does not assert Step5 completion. The local .lake/packages symlink reuses an existing exact-pinned Mathlib cache and is ignored by Git. On a new host obtain the pinned dependencies and Mathlib cache once, then follow [verified native preparation](verified-native-preparation.md): restore the owner14+59 and native/support archives, install the aggregate root, and run its single import/recursive-axiom check. Do not rebuild all Mathlib, owner proofs or native modules. The snapshot gate remains closed until all22 native receipts and the continuing coordinator's exact graph are verified; merely adding the preparation script creates no successful audit receipt.

The exact14module closure of the owner's group-dot evaluation is vendored in
`vendor/mackey-core`, with its compiled archive, source/artifact/pin manifest
and a successful fresh recursive axiom audit in `evidence/owner-reuse`.
For an isolated owner-only replay, `python3 scripts/prepare_owner.py` restores
these artifacts and repeats their import audit. The combined delivery path
above restores them without this additional standalone audit. Neither path
grants native endpoint credit; actual uses belong to the native proof ledger.

English v3 includes `english/full-source-appendix.tex`; the build receipt now binds both TeX inputs. Current reviews are the two v3 reports. The earlier v2 source/PDF/receipt/log are archived in `evidence/checkpoints/full-source-v3`.

The owner’s verified one-sided tableau coset theorem is staged as a second exact closure of59modules. For an isolated replay, `python3 scripts/prepare_tableau_owner.py` restores it and repeats its import/axiom audit; skip that separate audit when using the combined delivery path. See `docs/owner-tableau-reuse.md`. This staging does not grant native proof credit.

The isolated `lefttosolve/` package pins Lean4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474 for the current upstream checker. It contains the compiled necessary proof chain and exact closed-statement connection. The complete statement and flattened disproof passed the actual local checker. See evidence/submission/disproof-compat/verification.json and evidence/submission/current-protocol/disproof-verdict.json.

In the compatibility package, after obtaining its separately pinned Mathlib cache, compile `NgeSubmission/Source.lean` first and `NgeSubmission/Disproof.lean` second with `lake env lean -j1 -o .lake/build/lib/lean/NgeSubmission/Source.olean NgeSubmission/Source.lean` and the analogous Disproof command. The proof/audit receipts record the exact successful commands; `NgeSubmission.lean` is a one-line import entrypoint. The submitted one-file sources are under `submission/`.
