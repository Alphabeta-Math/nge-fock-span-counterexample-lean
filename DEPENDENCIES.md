# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  CreationPolynomialFockRealization["CreationPolynomialFockRealization"]
  EligibleLinearGroupDotLabel["EligibleLinearGroupDotLabel"]
  OrdinaryAdjunctionCupAndCap["OrdinaryAdjunctionCupAndCap"]
  InheritedActionNecessaryCondition["InheritedActionNecessaryCondition"]
  CreationPolynomialFockRealization --> InheritedActionNecessaryCondition
  TwoBoxCreationSchurIdentity["TwoBoxCreationSchurIdentity"]
  CreationPolynomialFockRealization --> TwoBoxCreationSchurIdentity
  TwoStrandGroupAlgebraProjectors["TwoStrandGroupAlgebraProjectors"]
  EligibleLinearGroupDotLabel --> TwoStrandGroupAlgebraProjectors
  FourEndpointCrossinglessMatchings["FourEndpointCrossinglessMatchings"]
  FourEndpointMarkedCrossConfigurations["FourEndpointMarkedCrossConfigurations"]
  FourEndpointCrossinglessMatchings --> FourEndpointMarkedCrossConfigurations
  TwoBoxCreationSchurIdentity --> FourEndpointMarkedCrossConfigurations
  ActualPrescribedMatchingVectors["ActualPrescribedMatchingVectors"]
  FourEndpointCrossinglessMatchings --> ActualPrescribedMatchingVectors
  FourEndpointMarkedCrossConfigurations --> ActualPrescribedMatchingVectors
  CreationPolynomialFockRealization --> ActualPrescribedMatchingVectors
  SpecifiedDegreeTwoBraidOperator["SpecifiedDegreeTwoBraidOperator"]
  CreationPolynomialFockRealization --> SpecifiedDegreeTwoBraidOperator
  TwoBoxCreationSchurIdentity --> SpecifiedDegreeTwoBraidOperator
  TwoAnnihilationContractionAndAlternatingSplit["TwoAnnihilationContractionAndAlternatingSplit"]
  SpecifiedDegreeTwoBraidOperator --> TwoAnnihilationContractionAndAlternatingSplit
  OrdinaryAdjunctionCupAndCap --> TwoAnnihilationContractionAndAlternatingSplit
  ContractionsAndBraidImage["ContractionsAndBraidImage"]
  SpecifiedDegreeTwoBraidOperator --> ContractionsAndBraidImage
  TwoAnnihilationContractionAndAlternatingSplit --> ContractionsAndBraidImage
  ActualPrescribedMatchingVectors --> ContractionsAndBraidImage
  CreationPolynomialIndependence["CreationPolynomialIndependence"]
  CreationPolynomialFockRealization --> CreationPolynomialIndependence
  TwoBoxCreationSchurIdentity --> CreationPolynomialIndependence
  CoefficientCertificateOfNoninvariance["CoefficientCertificateOfNoninvariance"]
  ActualPrescribedMatchingVectors --> CoefficientCertificateOfNoninvariance
  ContractionsAndBraidImage --> CoefficientCertificateOfNoninvariance
  CreationPolynomialIndependence --> CoefficientCertificateOfNoninvariance
  TwoBoxCreationSchurIdentity --> CoefficientCertificateOfNoninvariance
  FullObstructionToTheConjecturedInheritedAction["FullObstructionToTheConjecturedInheritedAction"]
  InheritedActionNecessaryCondition --> FullObstructionToTheConjecturedInheritedAction
  ActualPrescribedMatchingVectors --> FullObstructionToTheConjecturedInheritedAction
  CoefficientCertificateOfNoninvariance --> FullObstructionToTheConjecturedInheritedAction
  ObstructionAtEveryNonzeroComplexSpecialization["ObstructionAtEveryNonzeroComplexSpecialization"]
  ActualPrescribedMatchingVectors --> ObstructionAtEveryNonzeroComplexSpecialization
  ContractionsAndBraidImage --> ObstructionAtEveryNonzeroComplexSpecialization
  CoefficientCertificateOfNoninvariance --> ObstructionAtEveryNonzeroComplexSpecialization
  ObstructionAtUnitSpecialization["ObstructionAtUnitSpecialization"]
  ObstructionAtEveryNonzeroComplexSpecialization --> ObstructionAtUnitSpecialization
  ActualPrescribedMatchingVectors --> ObstructionAtUnitSpecialization
  ContractionsAndBraidImage --> ObstructionAtUnitSpecialization
  CanonicalAllSizeSurplusAndDepthIdentities["CanonicalAllSizeSurplusAndDepthIdentities"]
  YoungParabolicGaussianSampling["YoungParabolicGaussianSampling"]
  EligibleLinearGroupDotLabel --> YoungParabolicGaussianSampling
  CanonicalPaidPostorderConfigurationSampling["CanonicalPaidPostorderConfigurationSampling"]
  CanonicalAllSizeSurplusAndDepthIdentities --> CanonicalPaidPostorderConfigurationSampling
  YoungParabolicGaussianSampling --> CanonicalPaidPostorderConfigurationSampling
  CanonicalAllSizeFockShiftIdentities["CanonicalAllSizeFockShiftIdentities"]
  OriginalAllSizeInheritedTemperleyLiebConjectureRefutation["OriginalAllSizeInheritedTemperleyLiebConjectureRefutation"]
  CanonicalAllSizeSurplusAndDepthIdentities --> OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
  YoungParabolicGaussianSampling --> OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
  CanonicalPaidPostorderConfigurationSampling --> OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
  CanonicalAllSizeFockShiftIdentities --> OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
  FourEndpointCrossinglessMatchings --> OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
```
