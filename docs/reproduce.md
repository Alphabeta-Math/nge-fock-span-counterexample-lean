# Reproduction

English: install pdfLaTeX with AMS,hyperref,TikZ, then run `python3 scripts/build_english.py`. Build receipt binds exact TeX/PDF/log bytes. The local preparation downloaded texlive-pictures and texlive-latex-recommended Debianpackages and unpacked them in /tmp/nge-latex-deps without changing the system; TEXINPUTS can point at that tree.

Originalsource: `python3 scripts/fetch_source.py` downloads and verifies the exact sourcePDF. Exact arithmetic: `python3 scripts/verify_zigzag.py` uses only Python’s standardlibrary. It checks the generic Laurent-polynomial obstruction, bothactualmatchingvectors, t1/t2specializations and54independent differential-relation cases. Its coefficientfunctional is the negative of the manuscript’s functional; its certificate is−2 instead of2. These are computation checks, not Lean verification.

Lean: pinned Lean4.36.0-rc2 and Mathlib65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. Native workflow owns Steps2–4; no proofcompletion is asserted before its compiler and recursiveAXreceipts. The local .lake/packages symlink reuses an existing exactpinned Mathlibcache and is ignored byGit. On a new host run lake update and lake exe cache get to download the reputable pinned library artifacts. Do not rebuild all Mathlib or all ownerproofs. Exactowner reuse will be recorded in EXTERNAL_PROOFS.md and native evidence where applicable.

The exact14module closure of the owner's group-dot evaluation is vendored in
`vendor/mackey-core`, with its compiled archive, source/artifact/pin manifest
and a successful fresh recursive axiom audit in `evidence/owner-reuse`.
After obtaining Mathlib's cache, run `python3 scripts/prepare_owner.py` to
restore these exact artifacts and repeat the import audit. This grants no
native endpoint credit; actual uses belong to the native proof ledger.
