import Lean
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
#print axioms FockCounterexample.AllSizeSource.sourcePaidSample
#audit_deps FockCounterexample.AllSizeSource.sourcePaidSample
#print axioms FockCounterexample.AllSizeSource.sourceLocalGaussianFactors
#audit_deps FockCounterexample.AllSizeSource.sourceLocalGaussianFactors
#print axioms FockCounterexample.AllSizeSource.sourcePhi
#audit_deps FockCounterexample.AllSizeSource.sourcePhi
#print axioms FockCounterexample.AllSizeSource.paidPostorder
#audit_deps FockCounterexample.AllSizeSource.paidPostorder
#check ngeOriginalConjectureRefuted
#check ngeOriginalConjectureConnection
