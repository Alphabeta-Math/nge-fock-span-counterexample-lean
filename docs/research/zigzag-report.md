# Independent n=2 obstruction to the specified zigzag/Fock action

**Result.** The two crossingless-matching vectors in degree 2 for type A_3 do not span a space preserved by the operator Σ_{2,2} defined in §3.5 of Nge, *From Homological Algebra to Topology via Type B Zigzag Algebra and Heisenberg Algebra*, [arXiv:2302.09354v2](https://arxiv.org/pdf/2302.09354v2). This is a counterexample to the inherited-action interpretation of Conjecture 3.6.4, explicitly motivated in §3.1. It does not exclude an unrelated Temperley–Lieb action on an abstract vector space. No Lean verification is claimed.

## Exact source binding and reading limits

The consulted v2 PDF has SHA256 `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`. I read the local extracted text for printed pp.79–91 / PDF pp.97–109, and inspected the rendered page containing the defining §3.5 operator. I did not review the rest of the thesis or claim a full literature/status search.

* §3.1, printed pp.79–80 / PDF pp.97–98: links the contemplated TL representation to preservation of the matching-vector span by the chapter's braid operators.
* §3.3, printed pp.82–83 / PDF pp.100–101: adjacent q-p commutation has a **plus** term; same-vertex coefficients are shifted quantum integers. The generating functions imply p_i^(11)=(p_i^(1))²−p_i^(2), and similarly q_i^(11)=(q_i^(1))²−q_i^(2).
* §3.4, printed pp.83–84 / PDF pp.101–102: positive q operators annihilate the vacuum; Fock space is the polynomial ring in the independent creation generators p_i^(m).
* §3.5, printed p.84 / PDF p.102: d_empty=0, d_(1)=1, d_(2)=2, d_(11)=0; the q label in each summand is the transpose partition.
* §3.6, printed pp.85–91 / PDF pp.103–109: marked-cross construction, φ, θ, spreading factor and the final matching vectors. Conjecture 3.6.4 appears on printed p.91 / PDF p.109.

## Matching vectors derived from the construction

Write x_i=p_i^(1), h_i=p_i^(2), e_i=p_i^(11)=x_i²−h_i, suppressing v0. The two matchings on four ordered endpoints are A={(1,2),(3,4)} and B={(1,4),(2,3)}. The script independently enumerates one marked cross from each arc.

For A, the only indices are (1,3), with depths (0,0), so v_A=x1*x3. For B, the inner arc has index 2 and depth 0; the outer arc can have index 1, 2 or 3, with depths 0, 1 or 0. Every marked configuration has multiplicity one, hence φ=1. The unequal-index configurations contribute x1*x2 and x2*x3. For repeated index 2, x2²=h2+e2; θ_(2)=1 and θ_(11)=t. After the prescribed substitution t→t² and multiplication by t^(-1), the repeated-index contribution is t^(-1)h2+t e2. Thus

    v_A = x1*x3,
    v_B = x1*x2+x2*x3+t^(-1)h2+t e2.

## Operator calculation and exact nonmembership certificate

The §3.5 definition gives

    Σ_{2,2}=1−t^(-1)x2*q2^(1)+t^(-2)h2*q2^(11)+e2*q2^(2).

Normal ordering with the source's adjacent plus relation yields

    q2^(1)(x1*x3)=x1+x3,
    q2^(2)(x1*x3)=1,
    q2^(11)(x1*x3)=1.

Therefore

    Σ_{2,2}(v_A)=x1*x3−t^(-1)(x1*x2+x2*x3)+t^(-2)h2+e2.

The five elements (x1*x3,x1*x2,x2*x3,h2,e2) are independent. Indeed e2=x2²−h2, so a relation among them becomes a relation among the five distinct free-Fock monomials x1*x3,x1*x2,x2*x3,x2²,h2. This uses source freeness and an invertible change of coordinates, rather than assuming h2 and e2 are unrelated symbols.

On their span define the Laurent-linear functional

    L_t(v)=t*coefficient(x1*x2)−coefficient(e2).

Then L_t(v_A)=0, L_t(v_B)=t−t=0, but L_t(Σ_{2,2}(v_A))=−1−1=−2. This is a generic Laurent-polynomial obstruction in characteristic zero; there is no specialization/pole inference. Consequently Σ_{2,2}(v_A) does not belong to span(v_A,v_B), even over Q(t) or C(t). Equivalently, the forced candidate v_A−t^(-1)v_B differs from the actual image by 2t^(-2)h2+2e2.

At t=1:

    v_B=x2(x1+x2+x3),
    Σ(v_A)=x1*x3−x1*x2−x2*x3+x2².

At t=2 the coordinates of v_B and Σ(v_A) in the five-element basis are (0,1,1,1/2,2) and (1,−1/2,−1/2,1/4,1). The certificate equals −2 in both specializations.

## Independent arithmetic check

`verify_zigzag.py` uses only the Python standard library and exact Fraction arithmetic. It derives the matching vectors from marked-cross configurations, checks the generic formula and functional, and checks t=1 and t=2 exactly. A second t=1 route uses power-sum coordinates y_i=2h_i−x_i², with

    D1_i=2∂/∂x_i+Σ_adj ∂/∂x_j,
    D2_i=4∂/∂y_i−2Σ_adj ∂/∂y_j,
    q_i^(2)=(D1_i²+D2_i)/2,
    q_i^(11)=(D1_i²−D2_i)/2.

These follow from the degree-2 contraction kernels (1−zw)^(-2), (1+zw), and 1 prescribed by §3.3. The script checks this independent differential model against 54 source relation cases, including q^(2)h_j and q^(11)h_j; then recomputes the t=1 image. All assertions passed. Run `python3 verify_zigzag.py` to reproduce. `zigzag-results.json` records exact coefficients, marked configurations, source/script hashes and locators; `ZIGZAG-SHA256SUMS` binds artifacts.

## Source-error disposition

Confirmed, scoped mathematical failure: the inherited §3.5 action does not preserve the matching-vector span at n=2, contrary to the §3.1 stability claim motivating Conjecture 3.6.4. The source's terse Conjecture 3.6.4 says TL representation without restating the action; the concrete counterexample applies to the explicit chapter action. No claim is made here that Conjecture 3.5.1's braid relations fail, or that an abstract TL action cannot exist. No correction has been established; changing signs or operator normalization would be a different construction and requires separate work.
