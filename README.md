# A two-arc obstruction to Nge’s Fock-span conjecture

A two-arc counterexample to Nge’s matching-span Conjecture3.6.4 (arxiv2302.09354v2), with the inherited action expressly specified in §3.1. The English argument is complete; native Lean translation and verification are in progress.

The coefficient functional [p2²]−t[p1p2] vanishes on both four-point matching vectors and takes the value2 on the specified braid image. Xiao’s string-diagram/group-dot language organizes contractions and the S2 symmetric/alternating split; the generalized Mackey theorem is not essential.

[English source](english/nge-fock-span-counterexample.tex) · [PDF](english/nge-fock-span-counterexample.pdf) · [Source/status review](docs/research/nge-final-status-review.md) · [Independent mathematical review](docs/research/independent-new-target-review.md) · [Source findings](docs/literature-errors.md).

Formal verification in progress.

1 saved translations await fresh independent review before proof authoring.

[Article](https://raw.githubusercontent.com/Alphabeta-Math/nge-fock-span-counterexample-lean/main/english/nge-fock-span-counterexample.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/nge-fock-span-counterexample-lean)

## Dependency overview

17 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  CreationPolynomialFockRealization["Free creation-polynomial<br/>realization of the source Fock<br/>space"]
  EligibleLinearGroupDotLabel["Eligible linear group-dot labels"]
  OrdinaryAdjunctionCupAndCap["Ordinary induction–restriction<br/>cup and multiplication cap"]
  InheritedActionNecessaryCondition["Necessary preservation condition<br/>for Conjecture 3.6.4"]
  TwoBoxCreationSchurIdentity["The two-box creation Schur<br/>identity"]
  TwoStrandGroupAlgebraProjectors["Symmetric and alternating<br/>two-strand projectors"]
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
  CreationPolynomialFockRealization --> InheritedActionNecessaryCondition
  CreationPolynomialFockRealization --> TwoBoxCreationSchurIdentity
  EligibleLinearGroupDotLabel --> TwoStrandGroupAlgebraProjectors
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
```

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- FockCounterexample/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.
