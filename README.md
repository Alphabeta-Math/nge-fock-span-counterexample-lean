# A two-arc obstruction to Nge’s Fock-span conjecture

A counterexample to Nge’s matching-span Conjecture3.6.4 (arxiv2302.09354v2), with the inherited action specified in §3.1. The independently accepted eleven-page English v3 includes the explicit all-size construction, full compatible Temperley–Lieb assertion, and its uniform refutation. Native Lean verification is in progress.

The symmetric-channel functional t²([H]+[y²])−t[xy] vanishes on both four-point matching vectors for every alternating coefficient and takes the value2 on the specified braid image. It covers both source grading readings. Xiao’s eligible group dots and adjunction diagrams organize contractions; the all-size construction uses Young-parabolic Grassmannian sampling with a disclosed paid postorder convention. The generalized Mackey theorem is not needed.

[English source](english/nge-fock-span-counterexample.tex) · [All-size appendix](english/full-source-appendix.tex) · [PDF](english/nge-fock-span-counterexample.pdf) · [Source/status review](docs/research/nge-final-status-review.md) · [Final English review](docs/research/english-independent-review-v3.md) · [Independent mathematical review](docs/research/full-source-mathematical-review-v3.md) · [Source findings](docs/literature-errors.md).

The owner selected a full original statement-and-proof submission. The earlier catalogue-notice draft is canceled. LeftToSolve requires its complete statement to merge before a proof PR; the project will prepare and verify both. The separate `lefttosolve/` package retains the checker’s Lean4.33.1 pin; native proof work keeps its existing Lean4.36.0-rc2 pin.

Formal verification in progress.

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
  ObstructionAtUnitSpecialization["Four-point vectors and<br/>obstruction at t = 1"]
  CanonicalAllSizeSurplusAndDepthIdentities["Surplus and depth identities"]
  YoungParabolicGaussianSampling["Parabolic Gaussian sampling"]
  CanonicalPaidPostorderConfigurationSampling["Configuration sampling and paid<br/>regrouping"]
  CanonicalAllSizeFockShiftIdentities["Canonical Fock shift identities"]
  CreationPolynomialFockRealization --> InheritedActionNecessaryCondition
  CreationPolynomialFockRealization --> TwoBoxCreationSchurIdentity
  TwoBoxCreationSchurIdentity --> FourEndpointMarkedCrossConfigurations
  FourEndpointCrossinglessMatchings --> FourEndpointMarkedCrossConfigurations
  FourEndpointMarkedCrossConfigurations --> ActualPrescribedMatchingVectors
  TwoBoxCreationSchurIdentity --> SpecifiedDegreeTwoBraidOperator
  OrdinaryAdjunctionCupAndCap --> TwoAnnihilationContractionAndAlternatingSplit
  SpecifiedDegreeTwoBraidOperator --> TwoAnnihilationContractionAndAlternatingSplit
  ActualPrescribedMatchingVectors --> ContractionsAndBraidImage
  TwoAnnihilationContractionAndAlternatingSplit --> ContractionsAndBraidImage
  TwoBoxCreationSchurIdentity --> CreationPolynomialIndependence
  ContractionsAndBraidImage --> CoefficientCertificateOfNoninvariance
  CreationPolynomialIndependence --> CoefficientCertificateOfNoninvariance
  InheritedActionNecessaryCondition --> FullObstructionToTheConjecturedInheritedAction
  CoefficientCertificateOfNoninvariance --> FullObstructionToTheConjecturedInheritedAction
  CoefficientCertificateOfNoninvariance --> ObstructionAtEveryNonzeroComplexSpecialization
  ObstructionAtEveryNonzeroComplexSpecialization --> ObstructionAtUnitSpecialization
  EligibleLinearGroupDotLabel --> YoungParabolicGaussianSampling
  CanonicalAllSizeSurplusAndDepthIdentities --> CanonicalPaidPostorderConfigurationSampling
  YoungParabolicGaussianSampling --> CanonicalPaidPostorderConfigurationSampling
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

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.
