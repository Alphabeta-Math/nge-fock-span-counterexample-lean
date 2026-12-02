import Lean
import FockCounterexample.CreationPolynomialFockRealization
import FockCounterexample.EligibleLinearGroupDotLabel
import FockCounterexample.OrdinaryAdjunctionCupAndCap
import FockCounterexample.FourEndpointCrossinglessMatchings
import FockCounterexample.InheritedActionNecessaryCondition
import FockCounterexample.TwoBoxCreationSchurIdentity
import FockCounterexample.TwoStrandGroupAlgebraProjectors
import FockCounterexample.FourEndpointMarkedCrossConfigurations
import FockCounterexample.SpecifiedDegreeTwoBraidOperator
import FockCounterexample.CreationPolynomialIndependence
import FockCounterexample.ActualPrescribedMatchingVectors
import FockCounterexample.TwoAnnihilationContractionAndAlternatingSplit
import FockCounterexample.ContractionsAndBraidImage
import FockCounterexample.CoefficientCertificateOfNoninvariance
import FockCounterexample.FullObstructionToTheConjecturedInheritedAction
import FockCounterexample.ObstructionAtEveryNonzeroComplexSpecialization
import FockCounterexample.ObstructionAtUnitSpecialization
import FockCounterexample.CanonicalAllSizeSurplusAndDepthIdentities
import FockCounterexample.CanonicalAllSizeFockShiftIdentities
import FockCounterexample.YoungParabolicGaussianSampling
import FockCounterexample.CanonicalPaidPostorderConfigurationSampling
import FockCounterexample.OriginalAllSizeInheritedTemperleyLiebConjectureRefutation

open Lean Elab Command

def proofRefs (ci : ConstantInfo) : Array Name :=
  (ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]

def ownerModule (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map (fun i => env.allImportedModuleNames[i.toNat]!)).getD .anonymous

partial def inspectRefs (env : Environment) (moduleName : Name) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then inspectRefs env moduleName rest seen
    else
      let next :=
        if ownerModule env n == moduleName then
          (env.find? n).map (fun ci => (ci.type.getUsedConstants ++ proofRefs ci).toList) |>.getD []
        else []
      inspectRefs env moduleName (next ++ rest) (seen.insert n)

def auditRows (phase : String) (refs : NameSet) : CommandElabM Unit := do
  for n in refs.toArray do
    let m := ownerModule (← getEnv) n
    let line := ((← findDeclarationRanges? n).map (·.selectionRange.pos.line)).getD 0
    logInfo m!"{phase}\t{m}\t{n}\t{line}"

elab "#audit_deps " n:ident : command => do
  let env ← getEnv
  let name := n.getId
  let some ci := env.find? name | throwError "missing {name}"
  let some _ := ci.value? (allowOpaque := true) | throwError "no body for {name}"
  let modName := ownerModule env name
  logInfo m!"ENDPOINT\t{name}"
  auditRows "type" ci.type.getUsedConstantsAsSet
  auditRows "body" (inspectRefs env modName (proofRefs ci).toList)
#print axioms CreationPolynomialFockRealization
#audit_deps CreationPolynomialFockRealization
#print axioms EligibleLinearGroupDotLabel
#audit_deps EligibleLinearGroupDotLabel
#print axioms OrdinaryAdjunctionCupAndCap
#audit_deps OrdinaryAdjunctionCupAndCap
#print axioms FourEndpointCrossinglessMatchings
#audit_deps FourEndpointCrossinglessMatchings
#print axioms InheritedActionNecessaryCondition
#audit_deps InheritedActionNecessaryCondition
#print axioms TwoBoxCreationSchurIdentity
#audit_deps TwoBoxCreationSchurIdentity
#print axioms TwoStrandGroupAlgebraProjectors
#audit_deps TwoStrandGroupAlgebraProjectors
#print axioms FourEndpointMarkedCrossConfigurations
#audit_deps FourEndpointMarkedCrossConfigurations
#print axioms SpecifiedDegreeTwoBraidOperator
#audit_deps SpecifiedDegreeTwoBraidOperator
#print axioms CreationPolynomialIndependence
#audit_deps CreationPolynomialIndependence
#print axioms ActualPrescribedMatchingVectors
#audit_deps ActualPrescribedMatchingVectors
#print axioms TwoAnnihilationContractionAndAlternatingSplit
#audit_deps TwoAnnihilationContractionAndAlternatingSplit
#print axioms ContractionsAndBraidImage
#audit_deps ContractionsAndBraidImage
#print axioms CoefficientCertificateOfNoninvariance
#audit_deps CoefficientCertificateOfNoninvariance
#print axioms FullObstructionToTheConjecturedInheritedAction
#audit_deps FullObstructionToTheConjecturedInheritedAction
#print axioms ObstructionAtEveryNonzeroComplexSpecialization
#audit_deps ObstructionAtEveryNonzeroComplexSpecialization
#print axioms ObstructionAtUnitSpecialization
#audit_deps ObstructionAtUnitSpecialization
#print axioms CanonicalAllSizeSurplusAndDepthIdentities
#audit_deps CanonicalAllSizeSurplusAndDepthIdentities
#print axioms CanonicalAllSizeFockShiftIdentities
#audit_deps CanonicalAllSizeFockShiftIdentities
#print axioms YoungParabolicGaussianSampling
#audit_deps YoungParabolicGaussianSampling
#print axioms CanonicalPaidPostorderConfigurationSampling
#audit_deps CanonicalPaidPostorderConfigurationSampling
#print axioms OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
#audit_deps OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
#print axioms NgeOriginalConjecture
#audit_deps NgeOriginalConjecture
#print axioms ngeOriginalConjectureConnection
#audit_deps ngeOriginalConjectureConnection
#print axioms ngeOriginalConjectureRefuted
#audit_deps ngeOriginalConjectureRefuted
#print axioms ngeAcceptedTypeConnection
#audit_deps ngeAcceptedTypeConnection
#print axioms FockCounterexample.AllSizeSource.FullInheritedTLClaim
#audit_deps FockCounterexample.AllSizeSource.FullInheritedTLClaim
#print axioms FockCounterexample.AllSizeSource.samplingForest
#audit_deps FockCounterexample.AllSizeSource.samplingForest
#print axioms FockCounterexample.AllSizeSource.sourceDepth
#audit_deps FockCounterexample.AllSizeSource.sourceDepth
#print axioms FockCounterexample.AllSizeSource.sourceSurplus
#audit_deps FockCounterexample.AllSizeSource.sourceSurplus
#print axioms GaussianSamplingAux.regularLabel
#audit_deps GaussianSamplingAux.regularLabel
