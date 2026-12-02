# Nge Conjecture 3.6.4: final source/status review

Review date: 2026-12-02. Mathematical argument: `nge-conjecture-3.6.4-scout.md` in this directory. This status review is restricted to the named matching-span conjecture under the action specified by the author in §3.1, not arbitrary abstract existence of a Temperley–Lieb action.

## Fresh problem state

Fresh GET https://lefttosolve.com/api/problems/arxiv-2302.09354 returned HTTP200, `category: unformalized`, empty `lean/module/file/decl`, `solution: null`, `steps: []`, `forumPosts: 0`, and upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Exact response is `nge-lts-current.json`. The placeholder Lean skeleton has no meaningful target; it is not a formalized assertion or a verification of source coverage.

## Every discovered prior PR, across all states

Searches were explicitly `state: all`, including open/unmerged and closed/merged PRs, rather than only merged solutions. Exact-id global query `"2302.09354"` returned two PRs, both in `lefttosolve2/open-math-agents`. The additional scoped query `"Fock" "crossingless"` returned the same two; scoped `"3.6.4"` returned none. Scoped `"Nge"` returned those two plus two unrelated OEIS PRs. Exact search receipts are cached as `nge-pr-search-all.json`, `nge-pr-search-fock-all.json`, `nge-pr-search-3.6.4-all.json`, and `nge-pr-search-nge-all.json`. Search completeness is limited by GitHub indexing and the supplied terms; this is not a guarantee about every differently labelled PR worldwide.

1. [PR134223](https://github.com/lefttosolve2/open-math-agents/pull/134223), created 2026-11-30T03:22:49Z, is open, unmerged, not draft. Its proposed statement proves symmetry of products of Gaussian binomial polynomials under permutation of parts. This is Lemma3.6.1 (label `perm` in source TeX), an already stated/proved elementary lemma, not Conjecture3.6.4. I inspected its full fetched diff and body. It contains one `sorry` in the proposed theorem statement.
2. [PR134234](https://github.com/lefttosolve2/open-math-agents/pull/134234), created 2026-11-30T03:23:03Z, is open, unmerged, not draft. It offers a proof of the preceding Gaussian-product statement by telescoping q-factorials. The bot rejected it for lint because the source statement has not merged. I inspected its full fetched diff/body and the returned bot comment. Neither the statement nor proof formalizes matching vectors, the Fock operators, span preservation, or either conjecture3.6.4/3.6.5. No Lean compilation was rerun in this review.

Thus the two existing PRs do not resolve the original conjecture. They must be acknowledged when submitting any later result under this same platform ID; the present claim is not a proof of their substitute statement.

## Latest source and later work/corrections

The live [arXiv record](https://arxiv.org/abs/2302.09354) lists v2 (21 February2023) as latest, after v1 (18 February2023), and no journal reference. Current title/abstract still presents the Fock/Temperley–Lieb construction as conjectural. Cached `2302.09354-abs.html`, `2302.09354.pdf`, `2302.09354.txt`, and `source-hashes.json` bind this source. The PDF downloaded from the current unversioned endpoint identifies itself as v2; the argument binds that version.

The author's live [publications list](https://sites.google.com/view/kiesengngemaths), Publications section, lists the thesis and two typeB papers, but no separate chapter3 Heisenberg/Fock publication, erratum, or resolution:

- *Curves in the Disc, the TypeB Braid Group, and the TypeB Zigzag Algebra*, with Edmund Heng, arXiv:1911.12955, Quantum Topology15 (2024),337–417, DOI10.4171/QT/198. The current arXiv abstract concerns the typeB categorical braid action, not chapter3 matching vectors. The thesis arXiv comment explicitly identifies the repaired Lemma1.2.2 with Lemma2.2 of that paper; this correction concerns chapter1, not the argument here.
- *Faithfulness of the 2-braid group via zigzag algebra in typeB*, with Heng, arXiv:2302.09329v2 (23August2023), J.Aust.Math.Soc.117 (2024),67–84. Its abstract concerns a quotient of Soergel bimodules and faithfulness, corresponding to chapter2. Its revision note reports minor referee corrections. No chapter3 assertion is supported or corrected by that abstract.

I read these two live arXiv abstracts/revision metadata, not the full later papers. I did not read the author's linked unpublished research statement/CV, talk slides or videos. The author's [25October2024 institutional talk abstract](https://www.xmu.edu.my/talks/department-mathematics/categorification-geometric-representation-theory-through-link) still describes a Heisenberg-Fock Jones categorification as future work. This supports the limited observation that no completed resolution is announced there; it does not prove worldwide nonresolution.

Targeted title/name/conjecture/counterexample/correction searches found no existing disproof or proof of Conjecture3.6.4 beyond the source thesis. Exact web-tool search and primary-source receipts are `nge-author-work-search.json` and `nge-later-author-primary.json`; HTML snapshots are `nge-author-homepage.html` and `nge-2024-talk.html`. These are a bounded prior-art search, not a worldwide novelty certification.

## Mathematical scope and disposition

The source's §3.1 p.80 (PDF98) explicitly states preservation by the braid operators via the Temperley–Lieb representation. With the printed adjacent plus-sign Heisenberg relation (§3.3 p.82), printed operator (§3.5 p.84), and printed matching-vector rules (§3.6 pp.85–91), the n=2 example in the scout report computes the complete matching span and exhibits `Sigma_(2,2)v_a` outside it. The contradiction works over `C(t)` and therefore refutes the universal preservation claim in characteristic zero without any specialization assumption.

This fully refutes the named Conjecture3.6.4 in its author's intended formulation: a single valid n=2 failure disproves the universal assertion. A manuscript must say exactly this, binding the printed construction and action. It must not claim that this vector space admits no abstract Temperley–Lieb representation, that every repaired construction fails, or that all of Conjecture3.6.5 (the later Jones-polynomial recovery claim) has been separately solved. The latter is downstream motivation and is not separately assessed here.

Independent source/scope and exact-algebra checks were being performed by the parent's other agents while this review was written. Their artifacts/verdicts belong to those agents and are not fabricated here. The mathematical-error ledger `nge-literature-errors.json` records the source-specific assertion and relevant printed typographical inconsistencies without expanding their effect to Chapters1–2.
