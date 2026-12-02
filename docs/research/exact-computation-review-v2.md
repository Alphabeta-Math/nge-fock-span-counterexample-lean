# Exact-computation review v2

**Decision: accept the revised calculation and certificate.** No script bug was found and no script edit was made. This review replaces the earlier computational review's claim that the worked-example grading was the literal displayed grading. The generic noninvariance result survives both readings.

## Source precision

Re-read the current complete script and revised English TeX, the earlier independent English review, and the version-bound source material from printed pp.79–91. In particular, visually inspected the retained rendering of original printed p.90 / PDF p.108. Its displayed spreading rule evaluates only φ at t²: θ(t)φ(t²)t^(−ℓ). For the nested four-point matching, φ=1, ℓ=1 and θ_(2)=1, θ_(11)=t; hence the literal vector is xy+yz+t^(−1)H+E. The worked alternating example's final simplified exponents on that page instead agree with squaring θ's parameter too, giving xy+yz+t^(−1)H+tE in this small case. The revised script correctly defaults to the literal case and separately checks the worked case. The earlier review accepted the worked reading alone and must not serve as current evidence for the literal coefficient.

This is a confirmed internal source grading discrepancy, scoped to the alternating coefficient. Neither reading changes the symmetric coefficient t^(−1), the source's positive adjacent commutator, or the specified Σ operator. No general all-n matching recipe or correctness of the source's general counting lemmas is assumed here: the two matchings and their four total marked configurations are computed directly. The scope is failure of the specified inherited action, not exclusion of arbitrary unrelated TL actions.

## Coordinate conversion and uniform certificate

Use x=x1, y=x2, z=x3, H=p2^(2), and E=y²−H. The script's **auxiliary** variable Y2 is not H: it is Y2=2H−y². Thus H=(y²+Y2)/2 and E=(y²−Y2)/2. For a polynomial A y²+B Y2, its H coefficient in the (H,E) basis is A+B. In the free complete-generator basis its coefficients are [y²]=A−B and [H]=2B, whose sum is also A+B. Therefore `basis_coordinates(v)[3]` correctly implements [H]_complete+[y²]_complete, and

    L(v)=t²([H]_complete v+[y²]_complete v)−t[xy]v.

In particular L(Y2)=t² and L(E)=0. Treating auxiliary Y2 as H would give the wrong coordinate conversion; the current script does not do that.

The direct independent calculation used the free complete-generator basis (xz,xy,yz,H,y²), over Q[t,t^(−1),c]:

    v_A       = (1,0,0,0,0),
    base      = (0,1,1,t^(−1),0),
    E         = (0,0,0,−1,1),
    v_B(c)    = (0,1,1,t^(−1)−c,c),
    Σ_22(v_A) = (1,−t^(−1),−t^(−1),t^(−2)−1,1).

These give L(v_A)=L(base)=L(E)=0 and L(Σ_22(v_A))=2. Since coefficient extraction and multiplication by Laurent scalars are R-linear, L(base+cE)=L(base)+cL(E)=0 for **every** Laurent c. This is the uniform argument; it does not extrapolate from the script's five sample parameters. The same argument holds after fraction-field extension. Free-Fock independence follows from the source's independent creation generators x,y,z,H; replacing y²,H by H,E is invertible.

## Executed verification

* `python3 scripts/verify_zigzag.py` passed with both grading readings, exact t=1 and t=2 specializations, all 54 source-relation differential checks, and certificate value 2.
* A separately written Q[t,t^(−1),c] sparse-polynomial calculation in complete-generator coordinates verified the arbitrary-c identities above exactly.
* Forty-eight further rational coefficient combinations compared direct complete-coordinate extraction with the script's auxiliary-coordinate implementation. All passed, as did explicit L(Y2)=t² and L(E)=0 checks.
* At t=2 the literal and worked nested vectors have (H,E) coordinates (1/2,1) and (1/2,2), respectively. The image has mixed coefficients −1/2 and (H,E) coordinates (1/4,1); both certificates equal 2. At t=1 the two readings coincide.

The script's coefficient routine is implemented on the five-dimensional relevant submodule and asserts complete coverage there. The English proof explicitly extends the same coefficient extraction to the full free Fock polynomial ring. This distinction causes no gap in the checked nonmembership argument. The generic q helper is deliberately restricted to first-creation-variable input; its application here is only to v_A=xz. The separate t=1 differential model supplies the additional degree-two relation checks.

No Lean builds, native proof changes, state edits, or new agents were used. Executing the script deterministically regenerated its exact-computation JSON. This is mathematical and computational review, not native endpoint acceptance or formal verification credit. The revised English proof was read for the affected argument; this review does not recertify its PDF layout or later-work status search.

## Bound inputs

* `scripts/verify_zigzag.py`: `0a0076200140cd7525f0f55d44a64ca76bd7d66ef4f11d7511b94fe795171f55`
* `evidence/exact-computation/zigzag-results.json`: `34eed7bd1099720b66b6649f133fe38ba22e10fc52344487b12553c30ff46ec4`
* `source/2302.09354v2.pdf`: `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`
* `english/nge-fock-span-counterexample.tex`: `a08869d86f86c90972d36804c9ea2deb615fccc885f300aa89989a7ea95f6b7b`
