import FockCounterexample.CreationPolynomialFockRealization

example : (CreationPolynomialFockRealization.2.1 3 :
    MvPolynomial (Fin 3 × PNat) (LaurentPolynomial Complex)) = 1 := rfl

example (i : Fin 3 × PNat) : CreationPolynomialFockRealization.2.2.1 3 i =
    MvPolynomial.X i := rfl

example : CreationPolynomialFockRealization.2.2.2.2.2.1 3 2 =
    MvPolynomial.weightedHomogeneousSubmodule (LaurentPolynomial Complex)
      (fun a : Fin 3 × PNat => a.2.val) 2 := rfl
