import FockCounterexample.CreationPolynomialFockRealization

abbrev R := LaurentPolynomial Complex
abbrev Fock (r : Nat) := MvPolynomial (Fin r × PNat) R

example (r : Nat) (i : Fin r × PNat) :
    _root_.CreationPolynomialFockRealization.2.2.1 r i =
      (MvPolynomial.X i : Fock r) := rfl

example (r : Nat) :
    _root_.CreationPolynomialFockRealization.2.1 r = (1 : Fock r) := rfl

example (r m : Nat) :
    _root_.CreationPolynomialFockRealization.2.2.2.2.2.1 r m =
      MvPolynomial.weightedHomogeneousSubmodule R (fun i : Fin r × PNat => i.2.val) m := rfl
