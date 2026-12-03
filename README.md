# A two-arc obstruction to Nge’s Fock-span conjecture

## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

**✓ Lean verified**: native Steps 2–4; all 22 endpoints.

A counterexample to Nge’s matching-span Conjecture3.6.4 (arxiv2302.09354v2), with the inherited action specified in §3.1. The independently accepted eleven-page English v3 includes the explicit all-size construction, full compatible Temperley–Lieb assertion, and its uniform refutation. All 22 native endpoints have compiled and passed recursive axiom audits; the continuing coordinator has verified the final proof graph.

The symmetric-channel functional t²([H]+[y²])−t[xy] vanishes on both four-point matching vectors for every alternating coefficient and takes the value2 on the specified braid image. It covers both source grading readings. Xiao’s eligible group dots and adjunction diagrams organize contractions; the all-size construction uses Young-parabolic Grassmannian sampling with a disclosed paid postorder convention. The generalized Mackey theorem is not needed.

[English source](english/nge-fock-span-counterexample.tex) · [All-size appendix](english/full-source-appendix.tex) · [PDF](english/nge-fock-span-counterexample.pdf) · [Source/status review](docs/research/nge-final-status-review.md) · [Final English review](docs/research/english-independent-review-v3.md) · [Independent mathematical review](docs/research/full-source-mathematical-review-v3.md) · [Source findings](docs/literature-errors.md) · [Resolution and verification report](docs/final-report.md).

[LeftToSolve PR #183196](https://github.com/lefttosolve2/open-math-agents/pull/183196) submits the full statement and disproof. It is open; upstream review remains pending.

The owner selected a full original statement-and-proof submission. The earlier catalogue-notice draft is canceled. LeftToSolve’s current batch route permits the complete statement and its disproof in one PR, with source review and a 48-hour credit hold. The separate `lefttosolve/` package retains the checker’s Lean4.33.1 pin; native proof work keeps its existing Lean4.36.0-rc2 pin.

Native Steps 2–4 are complete at the pinned Lean 4.36.0-rc2/Mathlib revision. Only `propext`, `Classical.choice` and `Quot.sound` occur in the registered proofs. The complete statement and disproof also passed the local LeftToSolve checker on Lean 4.33.1. Upstream acceptance remains subject to its review process.

[Article](https://raw.githubusercontent.com/Alphabeta-Math/nge-fock-span-counterexample-lean/main/english/nge-fock-span-counterexample.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/nge-fock-span-counterexample-lean)

## Dependency overview

20 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  CreationPolynomialFockRealization["Free creation-polynomial<br/>realization of the source Fock<br/>space"]
  EligibleLinearGroupDotLabel["Eligible linear group-dot labels"]
  OrdinaryAdjunctionCupAndCap["Ordinary induction–restriction<br/>cup and multiplication cap"]
  InheritedActionNecessaryCondition["Necessary preservation condition<br/>for Conjecture 3.6.4"]
  TwoBoxCreationSchurIdentity["The two-box creation Schur<br/>identity"]
  FourEndpointCrossinglessMatchings["Exhaustion of crossingless<br/>perfect matchings on four points"]
  FourEndpointMarkedCrossConfigurations["Four-endpoint marked-cross<br/>configurations and their<br/>spreading factors"]
  ActualPrescribedMatchingVectors["The actual prescribed matching<br/>vectors"]
  SpecifiedDegreeTwoBraidOperator["The specified degree-two braid<br/>operator"]
  TwoAnnihilationContractionAndAlternatingSplit["Double annihilation and the<br/>alternating annihilator"]
  ContractionsAndBraidImage["Contractions and braid image"]
  CreationPolynomialIndependence["Injective creation-polynomial<br/>realization and independence"]
  CoefficientCertificateOfNoninvariance["Coefficient certificate of<br/>noninvariance"]
  FullObstructionToTheConjecturedInheritedAction["Full obstruction to the<br/>conjectured inherited action"]
  ObstructionAtEveryNonzeroComplexSpecialization["Obstruction at every nonzero<br/>complex specialization"]
  CanonicalAllSizeSurplusAndDepthIdentities["Surplus and depth identities"]
  YoungParabolicGaussianSampling["Parabolic Gaussian sampling"]
  CanonicalPaidPostorderConfigurationSampling["Configuration sampling and paid<br/>regrouping"]
  CanonicalAllSizeFockShiftIdentities["Canonical Fock shift identities"]
  OriginalAllSizeInheritedTemperleyLiebConjectureRefutation["Full all-size inherited TL<br/>conjecture refutation"]
  CreationPolynomialFockRealization --> InheritedActionNecessaryCondition
  CreationPolynomialFockRealization --> TwoBoxCreationSchurIdentity
  TwoBoxCreationSchurIdentity --> FourEndpointMarkedCrossConfigurations
  FourEndpointCrossinglessMatchings --> FourEndpointMarkedCrossConfigurations
  FourEndpointMarkedCrossConfigurations --> ActualPrescribedMatchingVectors
  TwoBoxCreationSchurIdentity --> SpecifiedDegreeTwoBraidOperator
  ActualPrescribedMatchingVectors --> ContractionsAndBraidImage
  SpecifiedDegreeTwoBraidOperator --> ContractionsAndBraidImage
  TwoAnnihilationContractionAndAlternatingSplit --> ContractionsAndBraidImage
  TwoBoxCreationSchurIdentity --> CreationPolynomialIndependence
  ContractionsAndBraidImage --> CoefficientCertificateOfNoninvariance
  CreationPolynomialIndependence --> CoefficientCertificateOfNoninvariance
  InheritedActionNecessaryCondition --> FullObstructionToTheConjecturedInheritedAction
  CoefficientCertificateOfNoninvariance --> FullObstructionToTheConjecturedInheritedAction
  CoefficientCertificateOfNoninvariance --> ObstructionAtEveryNonzeroComplexSpecialization
  EligibleLinearGroupDotLabel --> YoungParabolicGaussianSampling
  CanonicalAllSizeSurplusAndDepthIdentities --> CanonicalPaidPostorderConfigurationSampling
  YoungParabolicGaussianSampling --> CanonicalPaidPostorderConfigurationSampling
  CanonicalAllSizeFockShiftIdentities --> OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
  FourEndpointCrossinglessMatchings --> OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
```

[Proof dependency graph](proof-graph.json) includes exact Lean suppliers and coverage.

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- FockCounterexample/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

See [reproduction instructions](docs/reproduce.md) and [verified artifact restoration](docs/verified-native-preparation.md). Restore the exact compiled native and owner closures, then check `import FockCounterexample`; no upstream or full owner rebuild is needed. The native workflow stops after verified Step 4, as requested; Step 5 remains deferred.

## English disclosure revision

The [editorial revision receipt](publication/ai-usage-disclaimer/citation-revision.json) records the current PDF and source hashes. The mathematical bodies and all tracked Lean sources are unchanged. Earlier review, build and publication hashes describe their historical snapshots.
