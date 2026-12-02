import Lean
import Proofs.OneSidedTableauCosetRepresentatives
import FockCounterexample.FourEndpointCrossinglessMatchings
import FockCounterexample.EligibleLinearGroupDotLabel
import FockCounterexample.SpecifiedDegreeTwoBraidOperator
import FockCounterexample.CoefficientCertificateOfNoninvariance
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open Lean Elab Command
elab "#whereSupplier " id:ident : command => do
  let n := id.getId
  let m ← findModuleOf? n
  let line := ((← findDeclarationRanges? n).map (·.selectionRange.pos.line)).getD 0
  logInfo m!"SUP\t{n}\t{m.getD Name.anonymous}\t{line}"

#whereSupplier OneSidedTableauCosetRepresentatives
#whereSupplier SimpleGraph.Subgraph.isPerfectMatching_iff
#whereSupplier Finset.mem_filter
#whereSupplier Finset.card_lt_card
#whereSupplier Finset.card_eq_sum_card_fiberwise
#whereSupplier Finset.sum_fiberwise_of_maps_to
#whereSupplier Finset.sum_comm
#whereSupplier Fintype.card_congr
#whereSupplier Equiv.Perm.mem_range_ofSubtype_iff
#whereSupplier MulAction.mem_stabilizer_set
#whereSupplier QuotientGroup.rightRel_apply
#whereSupplier Finset.orderIsoOfFin
#whereSupplier Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb
#whereSupplier Fintype.prod_sum
#whereSupplier Finset.prod_pow_eq_pow_sum
#whereSupplier Fintype.sum_equiv
#whereSupplier MvPolynomial.aeval_X
#whereSupplier MvPolynomial.aeval_unique
#whereSupplier MvPolynomial.induction_on
#whereSupplier MvPolynomial.isWeightedHomogeneous_X
#whereSupplier MvPolynomial.IsWeightedHomogeneous.induction_on
#whereSupplier MvPolynomial.IsWeightedHomogeneous.mul
#whereSupplier MvPolynomial.IsWeightedHomogeneous.prod
#whereSupplier Polynomial.coeff_mul
#whereSupplier Polynomial.coeff_monomial_apply
#whereSupplier Polynomial.lcoeff
#whereSupplier LinearMap.restrict
#whereSupplier Matrix.det_apply
#whereSupplier Matrix.det_fin_zero
#whereSupplier Matrix.det_fin_one
#whereSupplier Matrix.det_fin_two
#whereSupplier YoungDiagram.card_ofPartition
#whereSupplier YoungDiagram.rowLens_ofPartition_eq_sort_parts
#whereSupplier YoungDiagram.sum_rowLens_eq_card
#whereSupplier YoungDiagram.card_transpose
#whereSupplier MvPolynomial.lcoeff
#whereSupplier MvPolynomial.coeff_monomial
#whereSupplier LaurentPolynomial.isUnit_T
#whereSupplier LaurentPolynomial.T_add
#whereSupplier Submodule.span_le
#whereSupplier LinearMap.mem_ker
#whereSupplier Submodule.mem_comap
#whereSupplier MackeyDiagrams.Dot
#whereSupplier MackeyDiagrams.Dot.id
#whereSupplier Equiv.Perm.subtypePerm
#whereSupplier Equiv.Perm.ofSubtype_apply_coe
#whereSupplier YoungDiagram.equivPartition
#whereSupplier YoungDiagram.rowLens_ofRowLens_eq_self
#whereSupplier Polynomial.eval₂_monomial
#whereSupplier Int.toNat_of_nonneg
#whereSupplier Fintype.card_subtype
#whereSupplier Finset.sum_attach
#whereSupplier Finset.sum_congr
#whereSupplier Finset.mem_product
