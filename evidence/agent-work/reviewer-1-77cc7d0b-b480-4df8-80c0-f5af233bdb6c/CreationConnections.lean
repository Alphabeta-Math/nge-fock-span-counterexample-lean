import FockCounterexample.CreationPolynomialFockRealization

abbrev R := LaurentPolynomial Complex
abbrev I := Fin 3 × PNat

example : CreationPolynomialFockRealization.1 = (LaurentPolynomial.T : Int → R) := rfl

example (i : I) :
    CreationPolynomialFockRealization.2.2.1 3 i = (MvPolynomial.X i : MvPolynomial I R) := rfl

example : CreationPolynomialFockRealization.2.1 3 = (1 : MvPolynomial I R) := rfl
