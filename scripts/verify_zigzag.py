#!/usr/bin/env python3
"""Portable exact n=2 check for arXiv:2302.09354v2, using Fraction only.

Laurent variables: t,x1,x2,x3,y1,y2,y3; x_i=p_i^(1),
h_i=(x_i^2+y_i)/2=p_i^(2), e_i=(x_i^2-y_i)/2=p_i^(11).
The change of generators is invertible over Q, so polynomial coefficients
are genuine free-Fock coefficients, not an imposed finite quotient.
"""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json

NV = 7
ZERO = (0,) * NV


def clean(p):
    return {m: F(c) for m, c in p.items() if c}


def const(c):
    return clean({ZERO: c})


def variable(i):
    m = list(ZERO)
    m[i] = 1
    return {tuple(m): F(1)}


def add(*polys):
    r = defaultdict(F)
    for p in polys:
        for m, c in p.items():
            r[m] += c
    return clean(r)


def scale(c, p):
    return clean({m: c * a for m, a in p.items()})


def mul(p, q):
    r = defaultdict(F)
    for m, a in p.items():
        for n, b in q.items():
            r[tuple(x + y for x, y in zip(m, n))] += a * b
    return clean(r)


def derivative(p, i):
    r = {}
    for m, c in p.items():
        if m[i]:
            n = list(m)
            n[i] -= 1
            r[tuple(n)] = c * m[i]
    return clean(r)


def substitute_t(p, value):
    r = defaultdict(F)
    for m, c in p.items():
        r[(0,) + m[1:]] += c * F(value) ** m[0]
    return clean(r)


def same(p, q):
    assert p == q, (encode(p), encode(q))


def encode(p):
    return [{"exponents_t_x1_x2_x3_y1_y2_y3": list(m), "coefficient": str(c)}
            for m, c in sorted(p.items())]


T = variable(0)
TI = {(-1, 0, 0, 0, 0, 0, 0): F(1)}
X = [None] + [variable(i) for i in range(1, 4)]
Y = [None] + [variable(i + 3) for i in range(1, 4)]
H = [None] + [scale(F(1, 2), add(mul(X[i], X[i]), Y[i])) for i in range(1, 4)]
E = [None] + [scale(F(1, 2), add(mul(X[i], X[i]), scale(-1, Y[i]))) for i in range(1, 4)]


def c1(i, j):
    if i == j:
        return add(T, TI)
    return const(1 if abs(i - j) == 1 else 0)


def d1_generic(p, i):
    return add(*(mul(c1(i, j), derivative(p, j)) for j in range(1, 4)))


def q_x_only(p, i, shape):
    """Normal ordering from §3.3 for a polynomial in p_j^(1) only.

    q^(1) p_j = p_j q^(1)+c1(i,j); q^(2) p_j =
    p_j q^(2)+c1(i,j) q^(1). All positive q kill v0.
    Hence q^(2) on x-only input is D1^2/2; q^(11)=q1^2-q2.
    """
    assert all(not any(m[4:]) for m in p)
    first = d1_generic(p, i)
    if shape == (1,):
        return first
    second = d1_generic(first, i)
    return scale(F(1, 2), second)


def q_t1(p, i, shape):
    """Independent differential realization on power-sum coordinates at t=1.

    H_j(z)=(1+x_j z+h_j z^2+...), with h_j=(x_j²+y_j)/2.
    §3.3 gives contraction kernels (1-zw)^(-2) for i=j,
    (1+zw) for adjacent vertices, and 1 otherwise.
    Thus Q_i(w)=exp(w D1+w² D2/2+...), with
    D1=2∂x_i+Σ_adj∂x_j and D2=4∂y_i-2Σ_adj∂y_j.
    These suffice exactly on weighted degree ≤2.
    """
    def d1(v):
        return add(*(scale(2 if i == j else 1 if abs(i-j) == 1 else 0,
                           derivative(v, j)) for j in range(1, 4)))
    def d2(v):
        return add(*(scale(4 if i == j else -2 if abs(i-j) == 1 else 0,
                           derivative(v, j + 3)) for j in range(1, 4)))
    if shape == (1,):
        return d1(p)
    return scale(F(1, 2), add(d1(d1(p)), scale(1 if shape == (2,) else -1, d2(p))))


def sigma(v, i, q):
    # d_empty=0,d_(1)=1,d_(2)=2,d_(11)=0, directly from §3.5.
    return add(v, scale(-1, mul(TI, mul(X[i], q(v, i, (1,))))),
               mul(mul(TI, TI), mul(H[i], q(v, i, (1, 1)))),
               mul(E[i], q(v, i, (2,))))


def matching_vector(arcs, square_tableau_weight=False):
    """Derive n=2 vectors under the display or worked-example grading."""
    arcs = sorted(arcs, key=lambda a: (a[1]-a[0], a[0]))
    choices = []
    for a, b in arcs:
        choices.append([(i, sum(c <= i < d and d-c < b-a for c, d in arcs))
                        for i in range(a, b)])
    v, configurations = {}, []
    for crosses in product(*choices):
        indices = sorted(i for i, depth in crosses)
        ell = sum(depth for i, depth in crosses)
        # All three nested configurations, and the sole disjoint one, have
        # cardinality one; their Gaussian multiplicity phi is therefore 1.
        if indices[0] == indices[1]:
            i = indices[0]
            # The display substitutes t² only in phi. The worked example's
            # simplified exponents also substitute it in theta. Check both.
            weight = {( -ell, 0, 0, 0, 0, 0, 0): F(1)}
            theta = mul(T, T) if square_tableau_weight else T
            term = mul(weight, add(H[i], mul(theta, E[i])))
        else:
            assert ell == 0
            term = mul(X[indices[0]], X[indices[1]])
        v = add(v, term)
        configurations.append({"marked_crosses_i_ell": list(crosses), "term": encode(term)})
    return v, configurations


def basis_coordinates(v):
    """Return coefficients in (x1x3,x1x2,x2x3,h2,e2); assert full coverage."""
    basis = [mul(X[1], X[3]), mul(X[1], X[2]), mul(X[2], X[3]), H[2], E[2]]
    def coefficient_on(monomial):
        out = {}
        for m, c in v.items():
            if m[1:] == monomial[1:]:
                out[(m[0],) + (0,)*6] = c
        return clean(out)
    def monomial_of(p):
        assert len(p) == 1
        return next(iter(p))
    cross = [coefficient_on(monomial_of(p)) for p in basis[:3]]
    xx = coefficient_on(monomial_of(mul(X[2], X[2])))
    yy = coefficient_on(monomial_of(Y[2]))
    coords = cross + [add(xx, yy), add(xx, scale(-1, yy))]
    same(v, add(*(mul(c, b) for c, b in zip(coords, basis))))
    return coords


def certificate(v):
    # L_t=t²*[H]_Schur−t*[x1x2]. In complete-creation coordinates,
    # [H]_Schur=[H]_monomial+[x2²]_monomial. In particular L_t(E)=0.
    c = basis_coordinates(v)
    return add(mul(mul(T, T), c[3]), scale(-1, mul(T, c[1])))


def main():
    a, ca = matching_vector([(1, 2), (3, 4)])
    b, cb = matching_vector([(1, 4), (2, 3)])
    b_worked, cb_worked = matching_vector([(1, 4), (2, 3)], True)
    same(a, mul(X[1], X[3]))
    base = add(mul(X[1], X[2]), mul(X[2], X[3]), mul(TI, H[2]))
    same(b, add(base, E[2]))
    same(b_worked, add(base, mul(T, E[2])))
    image = sigma(a, 2, q_x_only)
    proposed = add(a, scale(-1, mul(TI, add(mul(X[1], X[2]), mul(X[2], X[3])))),
                   mul(mul(TI, TI), H[2]), E[2])
    same(image, proposed)
    same(certificate(a), {})
    same(certificate(b), {})
    same(certificate(b_worked), {})
    same(certificate(base), {})
    same(certificate(E[2]), {})
    same(certificate(image), const(2))
    for parameter in [{}, const(1), T, TI, add(mul(mul(T,T),T),scale(2,TI))]:
        same(certificate(add(base, mul(parameter,E[2]))), {})
    residual = add(image, scale(-1, a), mul(TI, b_worked))
    same(residual, scale(2, add(mul(mul(TI, TI), H[2]), E[2])))
    # Validate the independent differential model against all creation inputs
    # of weighted degree ≤2 needed for the source relations.
    relation_checks = 0
    for i, j in product(range(1, 4), repeat=2):
        c = 2 if i == j else 1 if abs(i-j) == 1 else 0
        same(q_t1(X[j], i, (1,)), const(c)); relation_checks += 1
        same(q_t1(H[j], i, (1,)), scale(c, X[j])); relation_checks += 1
        same(q_t1(H[j], i, (2,)), const(3 if i == j else 0)); relation_checks += 1
        same(q_t1(H[j], i, (1, 1)), const(1 if i == j or abs(i-j) == 1 else 0)); relation_checks += 1
        for k in range(j, 4):
            ck = 2 if i == k else 1 if abs(i-k) == 1 else 0
            same(q_t1(mul(X[j], X[k]), i, (2,)), const(c*ck)); relation_checks += 1
    at_one = sigma(substitute_t(a, 1), 2, q_t1)
    same(substitute_t(at_one, 1), substitute_t(image, 1))
    specializations = {}
    for value in [1, 2]:
        specialized = [substitute_t(v, value) for v in [a, b, b_worked, image]]
        same(substitute_t(certificate(image), value), const(2))
        specializations[str(value)] = {
            "v_A": encode(specialized[0]), "v_B_literal": encode(specialized[1]),
            "v_B_worked": encode(specialized[2]),
            "Sigma_2_2_v_A": encode(specialized[3]), "certificate_value": "2",
            "basis_coordinates": [[encode(c) for c in basis_coordinates(v)] for v in specialized]}
    here = Path(__file__).resolve().parent
    pdf = here.parent / "source" / "2302.09354v2.pdf"
    result = {"status": "generic obstruction verified under both source gradings; t=1 differential cross-check passed",
              "scope": "Refutes stability under the specified §3.5 operators, not existence of an unrelated TL action; no Lean verification.",
              "source": {"url": "https://arxiv.org/pdf/2302.09354v2", "pdf_sha256": sha256(pdf.read_bytes()).hexdigest() if pdf.exists() else None,
                         "locators": ["§3.1 printed pp.79–80 / PDF pp.97–98: inherited braid stability", "§3.3 printed pp.82–83 / PDF pp.100–101: relations, Schur generating functions", "§3.4–3.5 printed pp.83–84 / PDF pp.101–102: free Fock space and Sigma", "§3.6 printed pp.85–91 / PDF pp.103–109: matching vectors; Conjecture 3.6.4"]},
              "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
              "independent_t1_relation_checks": relation_checks,
              "basis": ["x1*x3", "x1*x2", "x2*x3", "h2", "e2"],
              "configurations": {"disjoint": ca, "nested_literal": cb, "nested_worked": cb_worked},
              "generic_basis_coordinates": {name: [encode(c) for c in basis_coordinates(v)] for name, v in [("v_A",a),("v_B_literal",b),("v_B_worked",b_worked),("Sigma_2_2_v_A",image)]},
              "certificate": "L=t²*([H]_monomial+[x2²]_monomial)−t*[x1*x2]; L(v_A)=L(v_B_literal)=L(v_B_worked)=0; L(E)=0; L(Sigma_2,2(v_A))=2",
              "uniform_parameter_argument": "v_B(c)=base+cE; L(base)=L(E)=0 and L is Laurent-linear, hence L(v_B(c))=0 for arbitrary Laurent c. Five parameter instances also checked.",
              "specializations": specializations}
    output = here.parent / "evidence" / "exact-computation"
    output.mkdir(parents=True, exist_ok=True)
    (output / "zigzag-results.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k:result[k] for k in ["status", "script_sha256", "independent_t1_relation_checks", "certificate"]}, sort_keys=True))


if __name__ == "__main__":
    main()
