# Verified owner tableau supplier

The full-source Gaussian lemma can reuse `OneSidedTableauCosetRepresentatives`
from Ian Xiao's verified Mackey/string-diagram repository, revision
`e365e037251b6961dd46aad7dd37066d28745dcf`.

Take the ordered row blocks to be the nonempty consecutive origin blocks,
and take the column blocks to be singleton token positions. The right-hand
Young subgroup is trivial. The theorem supplies the unique one-sided coset
representatives and their ordered rank formula. These are the block-sorted
representatives used by English Lemma6. Zero-sized origin blocks can be
omitted; their symmetric group and factorial are trivial. Inversion-length
additivity and the Gaussian weights are additional obligations, proved in
Lemma6; the ungraded owner theorem does not imply those weights by itself.

The exact 59-module import closure is vendored under `vendor/mackey-core`.
Every source byte was compared with `git archive` at the pinned revision.
The original successful compiler receipt binds the supplier source hash
`affc164d7a2217f7782a8ccee04ce99fa5f91ff75e4a7e30f29e4705a8fbf82d`
and artifact hash
`63e947683e11c38d971913ab69289cdfa2bfb0d4c6d1e5e595976d580e74e689`.
All artifacts were copied from that existing build; no upstream rebuild
was performed. The fresh import audit in the owner workspace reports only
`propext`, `Classical.choice`, and `Quot.sound`.

Sources, artifact hashes, original receipt, archive and fresh audit are in
`evidence/owner-tableau-reuse`. On a fresh checkout with the pinned Mathlib
cache, `python3 scripts/prepare_tableau_owner.py` restores the archive and
audits the imported declaration again. The native proof using it must still
compile and pass its own recursive axiom audit. Staging this supplier grants
no native endpoint credit. The owner explicitly authorized reuse of their
own proofs; no otherwise undeclared public upstream license is invented.
