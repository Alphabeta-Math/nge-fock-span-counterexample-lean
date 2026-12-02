# Reproduction

English: install pdfLaTeX with AMS,hyperref,TikZ, then run `python3 scripts/build_english.py`. Build receipt binds exact TeX/PDF/log bytes. The local preparation downloaded texlive-pictures and texlive-latex-recommended Debianpackages and unpacked them in /tmp/nge-latex-deps without changing the system; TEXINPUTS can point at that tree.

Originalsource: `python3 scripts/fetch_source.py` downloads and verifies the exact sourcePDF. Exact arithmetic: `python3 scripts/verify_zigzag.py` uses only Python’s standardlibrary. It checks the generic Laurent-polynomial obstruction under both source grading readings, exact t=1/t=2 specializations, and 54 independent differential-relation cases. Its certificate now agrees with English v2: L=t²([H]+[y²])−t[xy] gives 0,0,+2 on the matching vectors and specified image. Here H=p2^(2), E=y²−H, and the nested vector is xy+yz+t^(-1)H+cE, with c=1 under the displayed rule and c=t under the worked-example exponents. The script checks L(base)=L(E)=0; Laurent-linearity proves the arbitrary-c identity, independently of its five sample c checks. The script’s auxiliary Y2=2H−y² is not H. These are computation checks, not Lean verification. See the [v2 computation review](research/exact-computation-review-v2.md) for the coordinate conversion and reading limits, and the [research index](research/README.md) for preserved historical records.

Lean: pinned Lean4.36.0-rc2 and Mathlib65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. Native Lean translation and verification remain pending. The native workflow owns Steps2–4; no proofcompletion is asserted before its compiler and recursiveAXreceipts. The local .lake/packages symlink reuses an existing exactpinned Mathlibcache and is ignored byGit. On a new host run lake update and lake exe cache get to download the reputable pinned library artifacts. Do not rebuild all Mathlib or all ownerproofs. Exactowner reuse will be recorded in EXTERNAL_PROOFS.md and native evidence where applicable.

The exact14module closure of the owner's group-dot evaluation is vendored in
`vendor/mackey-core`, with its compiled archive, source/artifact/pin manifest
and a successful fresh recursive axiom audit in `evidence/owner-reuse`.
After obtaining Mathlib's cache, run `python3 scripts/prepare_owner.py` to
restore these exact artifacts and repeat the import audit. This grants no
native endpoint credit; actual uses belong to the native proof ledger.

English v3 includes `english/full-source-appendix.tex`; the build receipt now binds both TeX inputs. Current reviews are the two v3 reports. The earlier v2 source/PDF/receipt/log are archived in `evidence/checkpoints/full-source-v3`.

The owner’s verified one-sided tableau coset theorem is staged as a second exact closure: `python3 scripts/prepare_tableau_owner.py` restores its59modules and repeats its import/axiom audit. See `docs/owner-tableau-reuse.md`. This staging does not grant native proof credit.

The isolated `lefttosolve/` package pins Lean4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474 for the current upstream checker. It will contain only the necessary complete statement/disproof connection after native verification; its creation is not a completed proof.
