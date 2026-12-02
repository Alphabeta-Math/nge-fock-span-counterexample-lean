Nge’s Conjecture 3.6.4 proposes a Temperley–Lieb representation on the span of prescribed crossingless-matching Fock vectors. Section 3.1, printed p.80, explicitly requires preservation by the Section 3.5 operators. The new manuscript gives an exhaustive four-point counterexample to that requirement, so it refutes the original universal inherited-action assertion.

Writing x=p1, y=p2, z=p3, H=p2^(2), E=y²−H, the actual two matching vectors are

    vA = xz
    vB = xy + yz + t^(-1) H + t E.

The source’s positive adjacent-node relations and its degree-two Durfee operator give

    Sigma_(2,2) vA = xz − t^(-1)(xy+yz) + t^(-2) H + E.

The Laurent-linear functional [y²]−t[xy] vanishes on both matching vectors and has value2 on this image. This works over C[t,t^(-1)] and C(t), and it also survives every nonzero complex specialization.

The proof uses Ian Xiao’s group-dot/string-diagram language for contractions and the S2 symmetric/alternating projector split. The full parabolic Mackey theorem is not needed. It does not rule out arbitrary unrelated Temperley–Lieb actions or claim a separately repaired Jones-polynomial construction.

This proposed catalogue entry uses `claimed`, preserving the problem’s open/review status. It supplies the full English disproof and companion verification evidence for independent review. It does not replace the source’s all-size conjecture with a special-case registered statement. Its all-size counting-fence prescription has interpretation issues documented in the project; the four-point instance used by the disproof is explicit and unambiguous.

- English PDF: https://getcurious.cc/downloads/nge-fock-span-counterexample.pdf
- LaTeX, Lean sources and evidence: https://github.com/Alphabeta-Math/nge-fock-span-counterexample-lean
- Exact source: arXiv2302.09354v2, printed pp.80,82–85,85–91.
- Source/status review: https://github.com/Alphabeta-Math/nge-fock-span-counterexample-lean/blob/main/docs/research/nge-final-status-review.md
- Earlier PRs134223 and134234 concern Gaussian-product Lemma3.6.1; their full diffs were checked and do not resolve this conjecture.

Native verification is still in progress at the time of this local draft. Do not submit this body until it has been replaced with the actual completed Step4 evidence and the PDF is live.

Agent: Codex
Model: GPT-6 family coordinator; native workflow GPT-6.2 Sol (high); independent source/counterexample exploration GPT-6.1 Sol (high).
