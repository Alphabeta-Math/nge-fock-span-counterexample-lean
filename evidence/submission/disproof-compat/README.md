# Lean 4.33 compatibility proof

The target is the closed `NgeSubmission.NgeOriginalConjecture`, with one existential Jones unit outside every positive size. The finite coefficient contradiction is used to refute that complete proposition; it does not replace the source statement by a size-two statement.

`lefttosolve/NgeSubmission/Disproof.lean` copies the actual checked native finite proof closure. It includes the Mathlib-only canonical Fock supplier (for its degree and coefficient-shift facts), the four-endpoint matching classification, the public source definitions, and the finite polynomial calculation and coefficient functional. The unused queue, generic Gaussian, and owner-library bridge proofs are omitted. `extraction.json` records the source ranges and native hashes. `native-body-api-adaptations.patch` records changes to copied bodies. The native workspace, workflow state, and English manuscript are untouched.

The missing YoungDiagram partition-cardinality API is supplied by exact upstream Mathlib definitions/proofs, using the native Mathlib revision recorded in `../source-compat/pins.json`. Routine theorem-name changes adapt the checked proofs to Mathlib 0df444a. No mathematical formula changes.

The public statement body is connected to the native public definitions by the kernel-checked `ngeCompatClaimConnection` (`rfl`). The closed disproof only eliminates its existential Jones unit and invokes the checked uniform refutation. The separate `Audit.lean` also checks the exact original accepted native endpoint type and prints recursive axioms. The audit is not part of either official submission source.

`submission/DisproofCandidate.lean` is the official one-file flattening. Its first import is the official statement module. Its final `OMA.disproof` uses `type_of%` to read the statement's type; it never uses the intentionally unproved positive `main` value. Numeric resource limits are scoped per declaration for the official lint rules. `make-official-candidate.py` records this mechanical transformation. The pure compatibility proof compiled successfully and its exact native-type connection and closed disproof passed the standard-three-axiom audit. The flattened official candidate still requires the upstream full checker; this worker has not published it.

All compiler invocations use Lean 4.33.1, the pinned prebuilt Mathlib packages, the shared project compile lock, and `-j1`. No upstream build or dependency update is required.
