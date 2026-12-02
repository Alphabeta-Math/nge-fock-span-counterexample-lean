# Full-universal source-statement design: first-pass assessment

This is statement-design advice only, dated 2 December 2026. It is not a Lean translation, accepted endpoint, proof receipt, new prerequisite request, or workflow-state change. No Lean build or proof authoring was performed. The existing 17-item native proof plan is untouched.

## Conclusion and actual unresolved design obligations

The original universal range must be retained: every integer `n >= 1`, every node `1 <= i <= 2n-1`, and the span of the vectors for **all** crossingless matchings of `2n` ordered boundary points. An official positive statement saying only that the two four-point vectors have an invariant span would be a special case and would not faithfully state the source assertion. The finite counterexample is a legitimate witness to the negation of the full universal assertion, not a replacement for that assertion.

A formulation quantified over concrete, completely checked recipe traces is viable in principle. It must quantify over a complete choice of recipe data for every attained content of every matching, and the meaning of “legal trace” must be expanded into explicit combinatorial conditions. It may not be a supplied opaque predicate, a numeric factorization of a fiber cardinality, an assumed vector formula, or a certificate of the desired invariance/independence. The trace approach does not require a theorem that the recipe terminates or is choice-independent for every n merely to use one complete n=2 family as a counterexample.

**There is a real first-pass gap:** the source's all-size counting-fence/elimination prose does not yet determine an unambiguous executable transition relation. In particular the rectangle/row convention and the column-regrouping update on printed pp.86–88 need an explicitly justified reading. I cannot certify an exact all-n Lean definition of that relation from this first pass. These missing semantics must be resolved openly before registering a definition advertised as a fully faithful translation. The unambiguous Fock/operator definitions and the n=2 traces below remain available; this gap does not undermine the English counterexample.

## Source, authority, and reading limits

Canonical source: Kie Seng Nge, *From Homological Algebra to Topology via Type B Zigzag Algebra and Heisenberg Algebra*, arXiv:2302.09354v2, 21 February 2023, local `source/2302.09354v2.pdf`, SHA256 `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`.

Read the project CLAUDE.md, the entire accepted English manuscript, its independent English review, `docs/research/formalization-scope-notes.md`, and the fresh `submission/original-agent-brief.txt`. Revisited the original §§3.1 and 3.3–3.6, especially the source PDF images of printed pp.86–88 and the defining passages on pp.83–84 and90–91. The inherited-action interpretation is anchored in §3.1 p.80. Conjecture3.6.4 is on p.91. The original brief requires the same quantifiers and ranges and explicitly excludes special-case replacements; it permits a standard reading of an ambiguous source if that reading is stated and cited.

This design concerns the full-universal **span-preservation assertion in §3.1**, a necessary condition of Conjecture3.6.4. A positive preservation theorem alone would not establish all braid/Temperley–Lieb relations, nor the separate Jones-recovery Conjecture3.6.5. Conversely a counterexample to this necessary condition refutes the specified inherited-action conjecture. That distinction must remain explicit in submission comments and theorem documentation.

## 1. Ambient Fock space and coefficients, for every n

Fix the source coefficient ring `R = C[t,t^-1]`; one can also record the faithfully extended statement over `C(t)`, but should not silently change the original coefficient ring or quantify over arbitrary characteristics. For `n >= 1`, let `I_n = {1,...,2n-1}`. Use the free creation-polynomial ring

`F_n = R[h_(j,k) : j in I_n, k >= 1]`.

Its vacuum is `1`, `h_(j,0)=1`, and `h_(j,k)=0` for negative k. Give `h_(j,k)` weighted degree k and use its weighted degree-n component. This is the source's §3.4 free positive-creation realization, not an unrelated finite-coordinate model. Defining all operators on the full polynomial ring and restricting their degree is convenient.

For each node i define the polynomial-valued shift algebra homomorphism `Q_i(u)` by

`Q_i(u)(h_(j,m)) = sum_(r=0..m) c_(i,j,r) h_(j,m-r) u^r`,

where:

- i=j: `c_(i,i,r) = t^(-r)+t^(-r+2)+...+t^r`, the printed shifted quantum-integer **sum** `[r+1]`;
- adjacent nodes: `c_0=c_1=1`, all `c_r=0` for r>1;
- nonadjacent distinct nodes: `c_0=1`, all positive `c_r=0`.

Then `q_i^(a)(f) = [u^a] Q_i(u)(f)` is an explicit R-linear map. Each polynomial has a finite expansion in u. It gives `q_i^(0)=id`, positive q's kill the vacuum, and has the positive adjacent sign. Its commutation formulas are checked directly on multiplying a creation generator; no desired braid relation is assumed. The source's inconsistent rational expression for `[r+1]` is already recorded in the literature-error ledger; the sum fixes the intended convention.

For a partition lambda, define creation Schur polynomial

`s_(i,lambda) = det( h_(i,lambda_a-a+b) )_(a,b=1..length(lambda))`,

including empty determinant1. Define its annihilation partner by the corresponding determinant of the complete annihilation operators q_i^(k), interpreted by sums over permutations and compositions. Use zero for negative k. A fixed composition order makes this syntactically complete; the coefficient shifts commute, as required by the source annihilation algebra. This is the source Jacobi–Trudi construction on p.83, not a new partition label with prescribed low-degree values.

Let r be the Durfee-square size. Set

`d_lambda = |top horizontal part outside r x r| - |bottom vertical part outside r x r| + r`.

Equivalently `d_lambda = 2 sum_(a<=r) lambda_a - |lambda| - r^2 + r`. This is an integer and can be negative. The empty value is0. Define the full source operator, for every n and every i in I_n,

`Sigma_(i,n)(f) = sum_(lambda partition, |lambda|<=n) (-1)^(d_lambda) t^(-d_lambda) s_(i,lambda) * q_i^(lambda^transpose)(f)`.

Integer powers are powers of Laurent units. This retains the transpose of the annihilation partition and the full truncation range, not just the four partitions needed at n=2. Each summand preserves weighted degree; one need not prove that these Sigma's braid in order to state preservation or disprove it.

## 2. Matchings, arcs, levels, crosses, configurations

A crossingless matching on2n ordered points is a perfect matching of `{1,...,2n}` represented by its arcs `(a,b)` with a<b, with no two arcs `(a,b),(c,d)` satisfying `a<c<b<d` (nor its exchanged version). Each endpoint occurs once. This formalizes the planar, below-the-baseline convention in the source diagrams and the accepted English manuscript; it is not a general collection of arbitrary arcs embedded in a3-sphere.

For an arc r=(a,b), noncrossing forces b-a odd. It crosses precisely the vertical lines j with `a<=j<b`. Put `m_r=(b-a-1)/2` and `level(r)=n-m_r`, as in §3.6.1 step2. Enumerating the arcs by increasing endpoint gap and then left to right reproduces step1. One can instead use the arcs themselves as labels and supply this enumeration only for source comparison; relabelling arc identifiers is immaterial to configurations and must not change geometry.

A distinguished cross is `(r,j,ell(r,j))` with `a_r<=j<b_r`. For the source below-baseline geometry its depth is

`ell(r,j) = #{s=(c,d) in matching : a_r<c<=j<d<b_r}`.

This counts the inner arcs crossing the same line and places their crosses above the outer one. It is the source's top-to-bottom numbering in §3.6.1 step3. A configuration chooses exactly one allowed j_r on each arc r. Its content is `k_j=#{r:j_r=j}`, with total n. Its total depth is `ell(config)=sum_r ell(r,j_r)`.

Let `K(c)` be the finite image of all configurations under their content map. A recipe-family field is required only for `k in K(c)`; it does not invent vectors for unattained contents. Use configurations as actual finite choices with arc incidence, not tuples of node labels without incidence.

## 3. What an explicit counting-fence trace would have to contain

A trace for `(c,k)` starts with an actual configuration of that content. It must retain the complete initial cross diagram and carry finite states sufficient to replay §3.6.2 step7a:

- retained arc/row identifiers and their surviving cross segments;
- the remaining marked configuration, remaining multiplicities, and the actual line/column labels or regrouping classes used in the next fence;
- axis-aligned candidate rectangles with bounds in the level/column diagram, their actual cross intersections, and which row segments are effective (contain marks) or potential;
- for every nonempty subset of remaining marks, its minimal allowed counting rectangle, with the explicit singleton one-by-one exception on p.86;
- the fence, computed as the inclusion-maximal rectangles arising from those subsets;
- each forced short-arc deletion, or each selected single-index step, its affected rectangle, its top/bottom-level witness, the number y of effective row segments, the number z of corresponding marks to choose, the factor `[y choose z]`, and the exact next retained rows/marks/regrouping;
- a terminal one-rectangle elimination sequence (not just its numeric factor product), followed by the empty state.

A valid transition must check the corresponding geometric membership, extremal-level/single-rectangle conditions, content decrements, deletion of the selected marks and their entire curve rows, and the recomputation of the next fence. A step cannot delete an unrelated row or increase/relabel the content arbitrarily. A trace must be finite and actually terminate. Its Gaussian factor is the product of its recorded Gaussian factors. These are finite local data and checks; neither existence of such a trace for every input nor agreement of all traces need be made hypotheses of individual traces.

**Do not weaken this to** `product binomial(y,z)=card(fiber)`. Equal ordinary cardinalities do not imply equal Gaussian products: `choose(4,1)=choose(4,3)=4` happens to give equal Gaussian factors, but `choose(4,1)=choose(2,1)^2=4` gives `1+q+q^2+q^3` versus `(1+q)^2`. A bare numeric factorization would admit extra outputs not sanctioned by the source. Even adding the correct numeric cardinality as an extra check does not replace the required geometric recipe trace. Neither an assumed spreading-polynomial equality nor a proof of invariance belongs in trace legality.

### Exact semantics still needing justification

The source does not fully settle these transition details in the inspected text:

1. On p.86 it defines a counting rectangle by containing complete rows or empty rows, yet gives a singleton a one-by-one rectangle by definition. In Figure3.6.1.2 a displayed larger fence rectangle spans a full short row while intersecting proper segments of longer lower rows. Thus “complete rows” cannot simply mean every entire original arc-row that it meets. A faithful formalization must identify the intended **lattice-segment** convention and exactly what minimality/containment means after truncation; treating every geometric bounding box as legal, or requiring every met original row to be wholly contained, is not justified by the source.
2. On p.88 a “single p_i” must lie at a highest/lowest curve level and in exactly one counting rectangle, but the prose then says to count `p_i^(k_i)`, delete all single p_i's and their rows, and continue with other single p_j's. It does not explicitly say which non-single occurrences of that same index are selected/deleted when their rectangles overlap.
3. The regrouping instruction on p.88 says remaining p_j's in the chosen rectangle are regarded as coming from the same column for the next fence. It does not give an exact geometric quotient/re-embedding, the effect on rectangle inclusion, or the multiplicity update. A formalization needs a concrete combinatorial rule, not a freely supplied next state tagged legal.
4. The terminal single-rectangle case on p.87 is described as obvious counting; the precise allowed order and successive y,z values must be supplied as ordinary sequential sampling without replacement. One cannot replace this with any q-multinomial factorization that has the right specialization atq=1 without checking source compatibility.
5. Lemma3.6.2 asserts order/preimage independence on p.89, and step7d says total depth is independent of the initial configuration. These are stated results, not part of the definition of a legal trace. Do not smuggle their conclusions into the certificate. Using a trace's actual initial depth avoids needing a global depth-independence theorem for that trace.

These are source-interpretation obligations, not established mathematical errors or a claim that the intended recipe cannot be formalized. The first-pass assessment does not settle them by inventing a convention. The original brief permits selecting and disclosing a standard reading, but that reading must genuinely implement the source and should be reviewed before submission.

## 4. Gaussian/major-index weights and explicit output

Define the ordinary Gaussian polynomial without division, for example

`Gaussian(y,z;q) = sum_(mu fits in z x (y-z)) q^(|mu|)` for0<=z<=y.

This is the standard product-expression convention on source p.88, correcting its documented factorial-denominator typo. A trace never takes an out-of-range binomial. Its `phi_D(c,k;q)` is the product over its legal recorded steps.

For a partition lambda of k, let

`theta_lambda(q) = sum_(T standard Young tableau of shape lambda) q^(maj(T))`,

with `maj(T)=sum{a : a+1 lies in a lower row than a}`. Empty shape contributes1. For a multipartition `(lambda_j)` with `|lambda_j|=k_j`, multiply the theta factors. Use the source's graded Schur decomposition, one resulting Schur term with its theta weight; do not add a second ungraded dimension multiplier. At repeated indices this is exactly the role played by theta, and an extra coefficient `f^lambda` would double count it atq=1.

For a complete recipe choice D, the explicit output is

`v_D(c) = sum_(k in K(c)) sum_(lambda_j partition k_j)
  t^(-ell_D(c,k)) * phi_D(c,k;t^2)
  * product_j theta_(lambda_j)(t^2) * product_j s_(j,lambda_j)`.

This finite sum records the source's t->t^2 substitution on the whole theta*phi factor, followed by the depth shift; its worked example on p.90 fixes that placement. It does not sum the same content once for every initial marked configuration. A chosen initial configuration/trace gives the one coefficient attached to a content; the fiber cardinality is represented through phi. Every output is weighted degree n.

## 5. Quantifier design: faithful operational reading and distinctions

Let `RecipeFamily(n)` consist of one explicit legal completed trace D(c,k) for every matching c and every attained content `k in K(c)`, and no invariance or equality assertions. Once the all-size local legality rules have been fixed and disclosed, a concrete **arbitrary-legal-choice operational reading** of the full preservation clause is

`forall n>=1, forall D : RecipeFamily(n), forall i in I_n,
   Sigma_(i,n)(span_R {v_D(c) : c a crossingless matching on2n})
     <= span_R {v_D(c) : c a crossingless matching on2n}`.

Equivalently quantify the image of every span element; it also suffices to require each generator's image to belong to that same span. This retains all n and all original nodes and matchings. The extra D quantifier exposes the source's arbitrary recipe choices instead of hiding an implementation choice in an opaque global function. It does not assume all-size trace existence or choice-independence, so its n=2 negation only needs the actual complete n=2 family.

However, **the relationship to the source must not be overstated**:

- The source presents v_c as a single well-defined vector and states order/preimage independence. If that independence is established, the D-quantified statement is the same preservation condition on every existing complete recipe family. Without it, the D-quantified formulation explicitly chooses the “every legal realization of the arbitrary recipe” reading; it is not automatically definitionally equivalent to a conjecture about an independently fixed canonical v_c.
- Quantifying existentially over D (“some recipe family has invariant span”) is weaker than requiring all arbitrary choices to work. Fixing one global implementation is likewise an implementation-specific statement unless its choice is justified.
- Taking the span of vectors from **all** traces is a different statement: enlarging the span can make preservation easier. It must not silently replace the one-vector-per-matching span. It need not be stronger or equivalent to the D-quantified condition.
- If no complete trace family exists for some n, the D-quantified preservation clause at that n is vacuous. It therefore does not assert the author's all-size construction is defined. Adding `Nonempty(RecipeFamily(n))` as a conjunction gives an explicit stronger construction-plus-preservation statement; it must be labelled as including that additional obligation, not concealed as the original preservation clause. A counterexample at n=2 refutes either universal statement without proving all-size nonemptiness.
- Supplied Brauer representatives generally encode a mathematically explicit representative property. Trace data are analogous only after every source-legality field is given a transparent predicate. Merely calling input “source-certified” does not grant that property or resolve the ambiguities above.

Thus the recommended statement documentation must name its precise operational reading, the source's p.80 preservation sentence, all ranges, the explicit recipe rules, and its relationship to Lemma3.6.2. It must not advertise a proved all-n normalization theorem. If exact equivalence with the source's single v_c is required by a reviewer, the unresolved recipe/choice issue must be reported rather than bypassed.

## 6. A complete actual n=2 specialization needs no global recipe theorem

The two matchings are A=(12)(34) and B=(14)(23). The index set is1,2,3 and no other matching is allowed. These matchings exhaust the full n=2 quantified range.

- A: each arc crosses only its own line,1 or3. Both are forced short-arc steps, each contributes `[1 choose1]=1`, and deletion leaves the empty state. The only attained content has k_1=k_3=1. Total depth0 gives v_A=xz.
- B: the inner arc (2,3) has only line2 and is forced. Delete that marked cross and its curve row, retaining its contribution1. The outer arc (1,4) has allowed lines1,2,3. For each of the three attained contents choose its corresponding cross. One remaining marked cross uses the source's explicit singleton one-by-one convention; its choice among the sole remaining effective curve row has factor `[1 choose1]=1` and completes the trace. There is no overlapping-fence regrouping, non-single elimination, or nontrivial terminal multichoice to settle.
- Outer line1 or3 gives contents(1,1,0) or(0,1,1), with initial total depth0 and terms xy,yz. Outer line2 gives content(0,2,0), with initial depths0,1. Its two partitions are(2),(11), theta weights1,q. Thus v_B=xy+yz+t^-1 H+t E, with H=h_(2,2), E=y^2-H.

All local choices in these cases produce those same results for direct, finite reasons. This is not an invocation of a global Lemma3.6.2 or an assumed normalization. If an implementation chooses to quantify over every legal n=2 family, the finite exhaustion and these forced factors show the same two output vectors. For the universal arbitrary-family statement it is enough to supply this one complete family as its negating witness.

The full operator definition at n=i=2 specializes by enumerating every partition of size<=2 and retaining the transpose to

`Sigma_(2,2)=1-t^-1 y q_2+t^-2 H q_2^(11)+E q_2^(2)`.

The canonical shift sends x->x+u and z->z+u, so its coefficients are q_2(xz)=x+z and q_2^(2)(xz)=1; the inverse-series identity gives q_2^(11)(xz)=1. These are exactly the current native finite endpoints, not unverified replacement actions.

The accepted certificate `L=[y^2]-t[xy]` has values0,0,2 on v_A,v_B,Sigma(v_A). Hence the explicitly instantiated `RecipeFamily(2)` contradicts the fully quantified preservation statement. This step needs no all-n implementation to evaluate other families, no proof that every all-n trace exists, and no assumed desired span-membership/independence outcome. A complete formal statement nevertheless needs its all-n **definitions** to be transparent and source-faithful before registration.

## Proposed next decision

Keep the existing finite verification plan and original universal conclusion. Develop the unambiguous Fock/partition/matching definitions as submission infrastructure only under normal statement review. Before claiming an exact all-n recipe implementation, settle and document the five local-semantic issues above, using the original diagrams and the standard reading allowed by the submission brief. If that reading cannot be justified, report the statement ambiguity to the submission reviewer. Do not register the finite special case, an opaque supplied legality predicate, or the span over all trace outputs as though it were literally the original conjecture.
