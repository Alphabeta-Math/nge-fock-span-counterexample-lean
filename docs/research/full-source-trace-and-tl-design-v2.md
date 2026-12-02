# Full source trace and Temperley–Lieb statement: revised design assessment

Dated 2 December 2026. This is mathematical statement-design work, not an accepted Lean translation, proof receipt, new endpoint, native workflow transition, or publication. No Lean/state/engine files were edited. The original 17-item native verification continues separately. The owner has selected the full statement-and-proof submission route; a curation notice or a registered four-point special case is not a substitute.

## Decision at this pass

A full all-size statement can expose one chosen legal construction for each matching, including one actual recipe trace for each attained content, and then form the span of those chosen vectors. This is the correct data shape. It is **not** the span of all outputs of all traces. Every arbitrary choice must be represented by explicit data and transparent local legality checks, rather than by an opaque “source-certified” predicate or numerical Gaussian factor list.

The full Fock action, partitions, matchings, crosses, contents, major-index weights and n=2 specialization admit concrete definitions. There are also exact laminar formulas for ordinary configuration cardinality, depth, and a canonical parabolic q-enumerator, proved below. The q-enumerator has not yet been identified with every source-allowed fence output. However, I have **not** proved a globally faithful fence/deletion/regrouping transition relation or its equivalence to the source recipe. A tempting all-occurrences deletion rule fails a small combinatorial test; this is a rejected implementation reading, not a source error. There is likewise no specified relation between the source's Kauffman parameter A and Heisenberg parameter t. Consequently this pass does not certify a completed faithful full-positive Lean statement ready for registration. The two gaps must be resolved or explicitly presented to statement reviewers; neither may be hidden in a definition.

The source's terse Conjecture3.6.4 asserts a Temperley–Lieb representation, not merely preservation. A full positive statement must include the intended algebra action/factorization and compatibility with the specified operators. The n=2 noninvariance disproves any such compatible action, but that logical fact does not make an arbitrary necessary condition definitionally equivalent to the full positive conjecture.

## Version, source passages, and correction of the earlier design

Canonical source is local `source/2302.09354v2.pdf`, SHA256 `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`, arXiv:2302.09354v2 (21 February2023). This pass reread the complete counting-fence recipe and associated proof discussion on printed pp.85–91/PDF103–109, and §§3.1,3.3–3.5 needed for the action. The source's fence discussion cites no external fence algorithm. Andrews–Eriksson [AE04] is cited for Gaussian-polynomial background, and Licata [Lic19] concerns the operator via private communication; neither supplies a public specification of the missing regrouping update here. I have not inspected an external implementation or unpublished correspondence.

Relevant exact locators:

- §3.1, pp.79–80/PDF97–98: Kauffman braid-to-TL assignment, and explicit requirement that the subspace be preserved by the braid operators via that representation.
- §3.3, pp.82–83/PDF100–101: positive adjacent-node relation; complete/inverse generating series and Schur labels.
- §3.4 and3.5, pp.83–85/PDF101–103: free creation-polynomial Fock realization and full partition sum defining Sigma and Sigma-prime.
- §3.6.1 steps1–4, pp.85–86/PDF103–104: curves, levels, distinguished crosses, rectangles and fences; Figure3.6.1.2.
- §3.6.2 step7a, pp.87–88/PDF105–106: short-arc deletion, single marks, factors and regrouping; step7b p.88: Gaussian factors.
- Lemma3.6.2, p.89/PDF107: asserted order/preimage independence; step7c–d p.90/PDF108: tableau weights and grading; step8 and Conjecture3.6.4 p.91/PDF109.

The older `full-source-statement-design.md` is a historical first pass. Its claim that the displayed definition substitutes t² into theta is superseded. The literal displayed rule is `theta(t) phi(t²) t^(-ell)`; the worked alternating example simplifies as though theta were also evaluated at t². The current design retains a reading parameter epsilon in{1,2}, with theta evaluated at `t^epsilon`; literal epsilon1 gives c1, worked epsilon2 gives ct at n=2. The source's global existence/choice assertions are not assumed in trace legality. Current English and computation v2 reviews document the grading comparison independently.

## A. Fully explicit objects independent of the fence gap

Use `R=C[t,t^-1]`, positive n, nodes `I_n={1,...,2n-1}`, and

`F_n = R[h_(j,m) : j in I_n, m>=1]`.

Here h_(j,0)=1, negative-index h=0, the vacuum is1, and h_(j,m) has weighted degree m. Work on the weighted degree-n component while defining operators on the full ring.

The generating shift is the algebra homomorphism `Q_i(u):F_n -> F_n[u]` given by

`h_(j,m) |-> sum_(r=0..m) c_(i,j,r) h_(j,m-r) u^r`.

For i=j, `c_(i,i,r)=sum_(s=0..r) t^(-r+2s)`; for adjacent distinct nodes `c_0=c_1=1` and higher c=0; for distant nodes c_0=1 and higher c=0. Set `q_i^(a)=[u^a]Q_i(u)`. The printed quantum-integer sum, rather than the inconsistent rational-expression typo, determines the same-node coefficient. These explicit maps satisfy the source q-p relations directly. They are not maps prescribed only on the counterexample.

For partition lambda define the creation Schur polynomial and annihilation Schur operator by their Jacobi–Trudi determinants with h and q, respectively, with empty determinant1 and negative index0. Determinants of annihilation operators mean the explicit permutation sum of compositions; their commuting coefficient shifts justify the usual determinant conventions.

For Durfee size r put

`d_lambda = 2 sum_(a<=r)lambda_a - |lambda| - r² + r in Z`.

Then the full specified positive operator is

`Sigma_(i,n) = sum_(lambda partition, |lambda|<=n)
 (-1)^d_lambda t^(-d_lambda) multiplication(s_(i,lambda)) o q_(i,lambda^transpose)`.

The source's Sigma-prime is defined from its separately printed coefficients, not silently declared to be the inverse. Full compatibility can demand both positive and negative commuting squares; the counterexample already contradicts the positive one. No braid, Hecke or inverse identity is assumed by these definitions.

A matching c is a fixed-point-free involution on2n ordered endpoints, equivalently n pairs(a,b),a<b, with no interleaving pair a<c<b<d. An arc r=(a,b) crosses exactly j with a<=j<b. Put

`I_r={a,...,b-1}`, `level(r)=n-(b-a-1)/2`.

The oddness of b-a follows from perfect noncrossing matching. Label arcs by increasing(b-a,a), or retain the arcs as identifiers and define this enumeration for source comparison.

A distinguished cross is(r,j) with j in I_r and depth

`ell(r,j)=#{s=(c,d) : a<c<=j<d<b}`.

A configuration alpha chooses one such j=alpha(r) per arc. Its content is `k_j=#{r:alpha(r)=j}`. Let K(c) be the finite image of this content map, and C(c,k) the actual finite fiber of configurations. A trace must start from an element of C(c,k), not merely a tuple with the right numeric sum.

For lambda a partition, `theta_lambda(q)=sum_(T standard tableau of shape lambda)q^maj(T)`, with descents a for which a+1 is in a lower row, and major index the sum of descents. The Gaussian polynomial is defined division-free by summing `q^|mu|` over partitions fitting in z by(y-z), for0<=z<=y. This fixes the documented factorial-denominator typo by the source's own product expression. No desired vector equality is part of these definitions.

## B. Exact laminar combinatorics: two proved reductions

The intervals I_r are laminar: two are nested or disjoint. For k in K(c) define

`D_r=#{s : I_s is a proper subset of I_r}`,

`a_r(k)=sum_(j in I_r)k_j-D_r`.

### Ordinary fiber cardinality

There is the exact formula

`card C(c,k) = product_r a_r(k) / product_j(k_j!)`.

Here the quotient is an integer; this is not a definition of the source Gaussian polynomial.

Proof: give the k_j copies of each content label j distinct slot labels(j,1),...,(j,k_j). Process arcs by increasing interval size, with any tie order. At arc r every previously processed proper descendant has consumed one slot in I_r. Every other previously processed arc is disjoint from r and consumes no slot in I_r; ancestors have not been processed. Thus precisely a_r(k) slots remain for r, independently of earlier choices. An attained content ensures every a_r>=1. There are product_r a_r(k) labelled assignments. Forgetting the slot label on each occurrence gives exactly product_j k_j! assignments over every actual configuration: each group of k_j rows marked j can biject to its labelled slots in k_j! ways. Division yields the formula. This proves the claimed number without a fence theorem or a numeric-factor-list definition.

### Depth is determined by content

Put `h_j=#{r:j in I_r}` and `P=sum_r D_r`, the number of strict ancestor–descendant pairs. Then every alpha in C(c,k) satisfies

`sum_r ell(r,alpha(r)) = sum_j k_j h_j - n - P`.

Proof: for a marked cross on r at j, all arc rows crossing j form a chain. They consist of r itself, all its ancestors, and exactly ell(r,j) inner rows crossing j. Thus `h_j=1+ancestors(r)+ell(r,j)`. Sum over marked arcs. The sum of ancestor counts is P and the content converts the sum of h_j into sum_j k_j h_j. This supplies an actual all-size depth-independence argument independently of the source's informal counting-fence discussion.

### The q-capacity ratio is a positive polynomial: independent validation of root's parabolic proof

Define `[m]_q=1+...+q^(m-1)`. Root supplied the following proof lead after the initial finite experiments; it has been independently checked here. It proves that

`Phi_flag(c,k;q) = product_r [a_r(k)]_q / product_j [k_j]_q!`

is a polynomial with nonnegative integer coefficients. It does **not**, by itself, identify that polynomial with the source's fence-based phi.

Order the rows/arcs innermost first, by increasing interval length and then left endpoint. Expand each color j into k_j consecutive ordered slots `(j,1),...,(j,k_j)`, with all slots ordered lexicographically. A legal labelled assignment is a permutation word `w=(w_1,...,w_n)` of these slots, assigning row r only to a slot whose color lies in I_r.

At processing step r, available slots in I_r form one contiguous block **within the ordered list of all remaining slots**. Its size is a_r(k), by the ordinary counting proof. The number of remaining slots strictly to its left is

`B_r = sum_(j<a_r_left_endpoint) k_j
       - #{previous rows whose intervals lie strictly left of I_r}`.

This depends only on the fixed row order and k. Every earlier row is a descendant or disjoint from r, so previous choices cannot alter B_r or a_r. The ordinary Lehmer code of the word w gives

`inv(w)=sum_r B_r + sum_r(rank_of_chosen_slot_inside_its_legal_block-1)`.

Every choice of a within-block rank in `{1,...,a_r}` remains completable: the future positive block sizes are likewise fixed. Therefore, with `B=sum_r B_r`,

`sum_(legal labelled w) q^inv(w) = q^B product_r[a_r]_q`.

Let `P=product_j S_(k_j)` permute labels inside each consecutive color block. For the word convention `w(row)=slot`, P acts on slot VALUES, hence the legal set is **left-P stable**, not right-P stable. Standard parabolic length additivity writes each legal word uniquely as `p*d`, where p is in P and d is the minimal LEFT coset representative. Equivalently use inverse assignments `w^-1(slot)=row`: inversion number is unchanged, and then the same argument uses RIGHT cosets. The orientation must be fixed consistently in a formal proof.

Consequently

`sum_(legal labelled w)q^inv(w)
 = (product_j[k_j]_q!) * sum_(minimal legal representatives d)q^inv(d)`.

Greedy selection of the leftmost available legal slot has Lehmer digits B_r, hence total length B. It assigns each color's token labels in increasing order as rows are processed: when that color is chosen, its smallest remaining token is chosen. Thus this greedy word is a minimal left-P representative. All legal words, including all minimal representatives, have length at least B. It follows that

`Phi_flag(c,k;q)
 = sum_(minimal legal representatives d)q^(inv(d)-B)`.

The right side is a finite polynomial with nonnegative integer coefficients, with at least one constant term. This proves polynomiality and gives a genuine canonical constrained parabolic quotient grading. It is not a guessed inversion statistic inferred only from ordinary cardinality. The assignment-to-coset identification and length normalization are explicit.

For the source's Figure3.6.1.1 example with residual colors3,4,5 after the three forced short arcs, capacities are3,2,1 and the ratio gives `[3]_q[2]_q`, exactly the printed step7b polynomial. For residual colors3,4,4 it gives `[3]_q`, again matching p.88. Its degree is

`sum_r(a_r-1)-sum_j binom(k_j,2)=ell(c,k)-sum_j binom(k_j,2)`.

The equality `sum_r(a_r-1)=ell(c,k)` follows from the incidence count above. This matches the source's degree discussion in Lemma3.6.3. Earlier independent finite experiments checked all1661 attained-content cases in all noncrossing matchings through n5, with no failures of exact polynomial division, nonnegativity or q1 cardinality; the receipt is `/tmp/nge-laminar-qflag-firstpass.json`. These experiments now corroborate the proved parabolic formula but remain separate from source comparison.

### What is still needed to identify Phi_flag with source phi

Source step7b explicitly assigns the Poincare polynomial of Gr(z,y) to each recorded binomial sampling step. Such a polynomial is the length generating function for Grassmannian cosets of `S_y/(S_z x S_(y-z))`. This makes the owner parabolic language directly relevant to a possible bridge.

A real bridge theorem would prove that every source-allowed fence sample partitions **the same constrained minimal-coset set** above into a Grassmannian choice times the next constrained set, with Coxeter length additive after the fixed base shifts are removed. Then each recorded factor would be the correct `[y choose z]_q`, the terminal one-rectangle case would be an ordinary parabolic q-multinomial decomposition, and induction would give `phi_trace=Phi_flag`.

Neither matching the ungraded fiber cardinality nor identifying a local factor as a Grassmannian polynomial proves that every global fence decomposition has that graded product. The exact deletion/regrouping state transition remains necessary to write and prove the local bijection and length identity. In particular a newly invented row-ordered algorithm is not automatically one of the source's column/fence sampling routes, even though its grading is canonical and its formulas match the source examples. A deterministic all-n definition using Phi_flag may be an attractive **proposed standard reading**, but advertising it as source-equivalent requires the missing bridge or an explicit reviewed interpretation; this assessment does not invent that equivalence.

## C. Fence semantics: what is concrete and what is not settled

A transparent trace state can retain original arc IDs, original marked colors, the set of retained rows, and an ordered partition of colors used only for the source's regrouped columns. Original colors remain attached to marks, so regrouping cannot change the final content k, Schur factors, or initial depth. Every factor must be derived from an actual geometric step in this state, and termination must be part of the finite trace data.

Before any regrouping, one plausible concrete reading is:

1. Embed cross(r,j) at its original column j and level(r).
2. For each nonempty subset M of remaining marks, take its minimal axis-aligned grid bounding box.
3. Admit the box when its restriction to each row is a complete horizontal slice or empty, and omit subsets for which no such counting rectangle exists. The singleton rule gives its one-by-one cell. A possible alternative is to extend width to the full top lattice segment, restricting all lower rows to that width; this also agrees with the pictured large rectangles in the tested example.
4. Take inclusion-maximal admitted boxes as the fence. A mark is exclusive when it lies in exactly one maximal box and has the appropriate highest/lowest level required by step7a.

The “complete slice” reading is consistent with Figure3.6.1.2's rectangle through the full c4 row and proper slices of c5,c6. It avoids the plainly inappropriate rule that every met **original** row must lie wholly in the rectangle. But agreement on the one picture does not prove that either width/minimality convention is the source's standard rule for every subset. The text does not provide a separate specification resolving this.

A useful lemma under the full-grid-box reading is that if a color-i mark lies in a unique maximal rectangle R, every remaining color-i mark lies in R: any same-column pair gives a valid width-one box, and a maximal box containing the pair must be R by uniqueness. This identifies where the total k_i is located, but it does **not** justify deleting every color-i row.

### A specific rejected deletion interpretation

The naive rule “choose an exclusive color i, record `[y_R choose k_i]`, delete all k_i rows marked i, then ordinary re-fence” is not a safe source translation.

Consider fully nested arcs(1,8),(2,7),(3,6),(4,5), with marks, in outer-to-inner order,(3,6,3,4). The short inner4 is forced and removed. The remaining content is3,3,6 and the exact fiber has two configurations: the third/shortest remaining arc must carry3, and the two outer arcs can carry(3,6) or(6,3). Under the tested box fence, the inner3 is exclusive to a narrow rectangle while the outer3 is shared with a wider rectangle containing6. Taking y=2,k_3=2 gives binomial factor1. Deleting **both**3 rows leaves one row and gives total1, losing the actual factor2. The capacity quotient gives `[2]_q`.

This is a counterexample to that proposed formalization rule only. The source actually says to delete “all the single p_i's,” so deleting only exclusive occurrences may be intended. In this example retaining the shared outer3 leaves a two-row terminal rectangle and recovers `[2 choose1]_q`. However, a general proof that this reading plus the required regrouping preserves the intended factors has not been established here.

### The exact outstanding transition obligations

A complete executable legality relation must answer all of these, with no opaque field:

- Whether minimal boxes use arbitrary complete row slices, top-row-width closure, or another explicit closure; how “possibly empty” subsets are handled.
- Whether a single-color step counts all k_i occurrences in its unique rectangle but deletes only the individually exclusive ones, or some other precisely specified subset. The distinction is essential in the example above.
- When the other single colors in a selected rectangle must be processed, and which choices are permitted rather than forced.
- Which remaining column labels are identified in the step7a regrouping, whether the color classes must be intervals in their current order, and exactly which new crosses are created for other retained rows.
- In particular, after merging columns, a row meeting some but not all members of a merged class could be given a cross by a union rule or refused one by an intersection rule. These rules agree inside a completely filled processed rectangle but can differ on other retained rows. The source prose inspected does not specify the outside update.
- The precise terminal one-rectangle sampling sequence and its actual y,z values, instead of allowing an arbitrary numerical factorization of the fiber size.

A checker can expose candidate rules, and proofs of ordinary sample-space bijections can support them, but a supplied list with `product choose=card C(c,k)` is not a legal recipe trace. For example ordinary4 can be factored as choose(4,1) or choose(2,1)^2, whose Gaussian polynomials differ. A supplied proposition asserting the source's order-independence is equally not a local recipe definition. The now-proved parabolic q-capacity polynomial above provides a strong all-size comparison target: prove that each admitted fence step preserves its graded quotient decomposition, with the terminal q-multinomial case checked explicitly. The equality to each actual source trace remains unproved.

## D. One chosen construction per matching: correct quantifiers

Assuming an explicit legality relation has been settled, a `FiberTrace(c,k)` is a finite actual initial configuration plus a finite sequence of the fully specified legal states/transitions, ending empty, with each Gaussian factor read from its local step. A `MatchingTrace(c)` chooses one FiberTrace for each `k in K(c)`. A `Family(n)` chooses one MatchingTrace for every matching on2n. A global family chooses such data for every positive n.

No such object contains desired span-membership, invariance, vector-independence, choice-independence or all-size recipe-correctness outcomes. Trace validity checks actual local source-allowed processing, not just a list of factors. No globally canonical choice theorem is needed to **refute** a proposed action on every actual family at n2.

For epsilon1 or2 define exactly

`v_(D,epsilon)(c) = sum_(k in K(c)) sum_(lambda_j partition k_j)
  t^(-ell(c,k)) phi_(D,c,k)(t²)
  * product_j theta_(lambda_j)(t^epsilon)
  * product_j s_(j,lambda_j)`.

This is one vector per matching, with one trace per content. It is not a sum over multiple initial configurations of the same content. The depth formula above eliminates any hidden initial-depth choice. Epsilon1 is the literal displayed convention; epsilon2 is the worked-example convention. The universal counterexample is uniform in the ambiguous coefficient, so neither reading is discarded.

Three distinct claims must not be conflated:

1. `forall n forall D:Family(n), CompatibleAction(D)`: every allowed realization works. This is the natural operational interpretation of arbitrary choices, but equivalence to the source's asserted single v_c uses either its choice-independence theorem or a reviewed source-reading explanation. It is not definitionally automatic.
2. `forall n exists D:Family(n), CompatibleAction(D)`: at least one complete realization works. This is weaker if choice-independence is not established. The n2 argument can refute even this weaker assertion by checking every permitted n2 recipe output; that makes it a useful necessary-existence consequence, not an automatically faithful replacement for the original full-positive claim.
3. A single chosen global D with an action: fixing such a D is faithful only if it is an actual complete source-legal choice, with its choice convention disclosed. It must not use a made-up fallback vector when a trace is unavailable. Taking the span over all traces is a fourth, different statement and is not authorized.

For a negative theorem, proving `forall D:Family(2), not CompatibleAction(D)` avoids assuming the existence of a global family. It also avoids proving global choice-independence. Nonetheless the definition of Family(n) for arbitrary n must be complete and source-faithful for the registered all-size statement. A globally empty or accidentally over-restricted legality relation cannot be excused by the ease of its negative theorem.

## E. Full Temperley–Lieb factorization and the parameter gap

A concrete TL algebra on2n strands over a commutative coefficient ring S with loop scalar delta is the quotient of the free associative S-algebra on U_1,...,U_(2n-1) by

`U_i²=delta U_i`,

`U_i U_(i+1) U_i=U_i` and the exchanged adjacent relation,

`U_i U_j=U_j U_i` for |i-j|>1.

A full representation is a unital S-algebra homomorphism from this quotient to End_S(W). Equivalently give endomorphisms satisfying these exact relations. This explicitly represents the algebra requirement; merely giving ambient operators that preserve W does not do so.

On source p.79 the actual Kauffman assignment is

`pi_A(sigma_i)=A U_i + A^(-1) Id`.

With the standard loop convention `delta=-(A²+A^(-2))`, its inverse is `A^(-1)U_i+A Id`, as follows directly by multiplying and using the quadratic relation. A compatible inherited action requires the commuting square

`inclusion o rho(pi_A(sigma_i)) = Sigma_(i,n) o inclusion`

for every generator, with scalar extension if that is the source's parameter setting. If the source Sigma-prime is intended as the negative action, it also requires its corresponding inverse commuting square. The positive square alone implies preservation and is contradicted by n2.

**Missing source datum:** the inspected source does not say how A relates to t, whether the braid operators have been writhe-normalized by a common scalar, or in which extension ring the Kauffman parameter lives. Setting A=t, A=t^(-1), or A²=t^(-1) without evidence would be an invented convention. Requiring A to be a unit already in R could improperly exclude a needed square-root extension. Treating A as an independent Laurent variable with t fixed can likewise impose a relationship the source never stated. The informal TL_(n+1) indexing in the motivation must also be reconciled with the actual A_(2n-1) node set, whose natural braid/TL strand count is2n.

A transparent, **weaker necessary factorization envelope** is to allow a nontrivial faithful R-algebra S, a unit a in S, and (if allowing an unspecified normalization) a unit r in S, then require a TL representation with loop `-(a²+a^-2)` and

`Sigma_i|_W = r*(a rho(U_i)+a^-1 Id)`,

`SigmaPrime_i|_W = r^-1*(a^-1 rho(U_i)+a Id)`.

All objects and squares are explicit. A single common a,r across n is the natural global parameter convention; allowing them to vary with n is a still weaker existence consequence. This envelope is still impossible by the n2 coefficient certificate after any such nontrivial complex-algebra extension: the functional is S-linear, kills both matching vectors, and takes value2, which remains nonzero. This observation proves a broad negative result, but **does not establish equivalence** of the envelope to the original fixed Kauffman/source normalization. It must not be submitted as literally the original positive conjecture without that distinction and review.

An even stronger diagrammatic statement could require rho(U_i) on v_c to agree with the standard cup/cap reconnection of matching c (with a loop scalar when i,i+1 are already joined). Source p.79 motivates this action on matching diagrams. However, the terse Conjecture3.6.4 does not explicitly assert that the map c->v_c is an intertwiner with this exact link-pattern action. Adding that condition without explanation may strengthen the source beyond bare inherited TL factorization. It is not needed for the disproof.

The strongest **currently justified source consequence** is therefore the all-n preservation clause with the actual Sigma, and any full intended TL factorization necessarily implies it. A faithful full-positive registered statement still needs the precise recipe legality and the A/t/normalization convention; a negative proof of the necessary clause cannot erase either definition-level obligation.

## F. Why the n2 obstruction survives every genuinely legal choice

For A=(12)(34), both arcs are forced short arcs; the only content gives xz. For B=(14)(23), inner(2,3) is forced to column2 and removed. For each outer choice1,2,3 only one retained marked row remains. Its singleton one-by-one rectangle and factor[1 choose1]=1 give a complete trace without overlapping fences, shared occurrences, or nontrivial regrouping. Thus every legitimate n2 reading of the source recipe has the same configurations, factors, and symmetric coefficient, irrespective of the unresolved all-size transition details.

The complete vectors are

`v_A=xz`, `v_B(c)=xy+yz+t^-1 H+cE`, `E=y²-H`,

with c1 literal and ct worked. The original full partition sum specializes to

`Sigma_(2,2)=Id-t^-1 y q_2+t^-2 H q_2^(11)+E q_2^(2)`.

Its canonical adjacent shift on xz gives q_2(xz)=x+z, q_2^(2)(xz)=q_2^(11)(xz)=1, so

`Sigma_(2,2)v_A=xz-t^-1(xy+yz)+t^-2H+E`.

The current certificate

`L(f)=t²([H]f+[y²]f)-t[xy]f`

has values0,0,2 on these vectors and the image, for every Laurent c. It therefore excludes every compatible inherited endomorphism and every TL factorization satisfying the positive commuting square, under both source grading readings and after faithful scalar extension. It does not assume a global normalization theorem, action, arbitrary representation impossibility, or desired membership outcome.

## Next mathematical obligations before full registration

1. Fix an explicitly stated standard counting-rectangle convention supported by the source diagram and prose, then finish the **actual** exclusive-occurrence deletion and regrouping transition relation. Test it against the rejected n4 example and source p88 examples; prove its q-factor behavior rather than identifying phi from numeric cardinality alone.
2. Either prove that the chosen deterministic trace construction agrees with all source-allowed outputs, or disclose and obtain statement review of the arbitrary-choice operational interpretation. No claim of equivalence is presently available from this pass.
3. State and source the coefficient/normalization setting for the intended TL factorization. If only the necessary existential-factorization envelope can be stated unambiguously, label it a consequence rather than register it as the exact full-positive conjecture.
4. Keep the full range of positive n, all2n-1 nodes, all matchings, and complete actual trace data. Continue the finite native verification independently; its certificates cannot supply the missing all-size definition or parameter identification.
