# Pure source compatibility receipt

This directory records the isolated Lean4.33.1/Mathlib0df444a compatibility
check of `lefttosolve/NgeSubmission/Source.lean`. It grants no native proof
credit and contains no proof of the conjecture or its negation.

The exported positive predicate is copied from the current accepted native
endpoint's explicit local-let body. `accepted-endpoint-type.txt` binds the
complete native negative type; `accepted-claim-body.txt` binds its copied
positive body; `extraction.json` describes the exact extraction and the sole
missing-API backport. The body itself is unchanged.

Mathlib4.33 lacks `YoungDiagram.ofPartition`; the source supplies the exact
upstream definition from the pinned native Mathlib65d730f file, using the
older existing `ofRowLens` and sorted-multiset APIs. `formalT` is explicitly
noncomputable because its Laurent monomials are noncomputable. This changes
no mathematical value or quantifier.

`compile-source.json` and `.log` record a successful direct single-module
compile with `lean -j1` under the shared project compilation lock. No upstream
library was built or updated. The native4.36 toolchain and Mathlib pin are
recorded separately in `pins.json` and were not edited.

`DefinitionConnection.lean` checks by `rfl` that the exact accepted negative
type equals the universally contextual negation of the exported positive
predicate, and that the closed official proposition is exactly one existential
Jones unit over the formal Laurent ring in displayed mode. Its compiler log
also prints recursive axiom dependencies for the named connections and source
definitions. The connection compile receipt records its actual result.

`submission/StatementCandidate.lean.in` is a separate official one-file
statement template. It contains pure definitions plus exactly one intentional
`main` body hole and is outside the verified library. The library source has
no admitted declarations or counterexample theorem. Individual public
vector/operator exports are deferred: preserving the complete accepted
local-let predicate takes priority in this preparation step.

Final result: both source and connection compilations passed. The two named
connections and printed source definitions use only `propext`,
`Classical.choice`, and `Quot.sound`; see `verification.json` for exact
recursive axiom lists and input/artifact hashes. The current native type
still matches the bound snapshot, and the copied positive body is byte-exact.

A later comment-only source-review refresh added two self-contained module-header
paragraphs to both the pure source and standalone template: the canonical paid
batch interpretation and the displayed/worked grading discrepancy. Every byte
from the first namespace through the final definition/main statement is unchanged.
`comment-disclosure-refresh.json` and `.patch` record this, and `verification.json`
binds the current full-file hashes. No recompilation was performed or claimed.
The historical compiler receipts retain their actual pre-comment input hashes;
the compiled definitions, connection declarations and axiom evidence are unchanged.
