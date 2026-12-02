# Canonical laminar parabolic q-count

Internal English lemma and proof, 2 December 2026. Root supplied the labelled-slot/parabolic proof strategy; this note gives its complete combinatorial argument and independently checks the permutation conventions. It is not a Lean proof, native endpoint acceptance, a source-bridge theorem, or a publication claim.

**Scope.** The polynomial defined below is a canonical length-graded count of the actual marked-cross configurations of a crossingless matching. It has the capacity-ratio formula and nonnegative integer coefficients. It has **not yet been proved equal to Nge's all-size counting-fence polynomial** phi. Equality of ordinary cardinalities, and agreement of examples, do not establish that source bridge. This distinction is essential throughout.

## 1. Matchings, configurations, and notation

Fix an integer n>=1. Let c be a crossingless perfect matching on the ordered endpoints1,...,2n. Write each of its n arcs as r=(a_r,b_r), with a_r<b_r. Each endpoint belongs to exactly one arc. Crossingless means there are no two arcs r,s with

`a_r<a_s<b_r<b_s`.

For each arc put

`I_r={a_r,a_r+1,...,b_r-1} subset {1,...,2n-1}`.

These intervals specify the vertical lines crossed by the arc. Two distinct intervals are either disjoint or strictly nested. Indeed, partial overlap would interleave the corresponding endpoints, and equality would make the arcs identical. Thus this interval family is laminar.

A marked-cross configuration is a map alpha assigning to each arc r one integer alpha(r) in I_r. Its content is the vector k=(k_1,...,k_(2n-1)), where

`k_j=#{r:alpha(r)=j}`.

Then all k_j are nonnegative and sum_j k_j=n. Fix an **attained** content k, meaning that the finite fiber

`C(c,k)={alpha : alpha(r) in I_r for every r, and content(alpha)=k}`

is nonempty. This attainment condition is a concrete combinatorial condition, not a desired invariance or normalization assumption.

For each arc define its number of strict descendants and its content capacity by

`D_r=#{s:I_s is a proper subset of I_r}`,

`A_r=sum_(j in I_r) k_j-D_r`.

Order the arcs as r_1,...,r_n by increasing interval length b_r-a_r, breaking ties by increasing a_r. Every proper descendant precedes its ancestor. For any row r_l, every preceding row is either a proper descendant or disjoint; no ancestor precedes it. Define

`B_l=sum_(j<a_(r_l)) k_j
     - #{h<l:b_(r_h)<=a_(r_l)}`,

and `B=sum_(l=1..n)B_l`. The second term counts preceding arc intervals strictly to the left of I_(r_l). Endpoints of different arcs are distinct, so the weak endpoint inequality introduces no boundary ambiguity. B_l will be shown to be a nonnegative integer. The order is fixed throughout; it is part of the canonical q-count and is not asserted to be Nge's elimination order.

For m>=1 put `[m]_q=1+q+...+q^(m-1)` and `[m]_q!=product_(h=1..m)[h]_q`, with `[0]_q!=1`. The indeterminate q is independent of the source Laurent parameter t at this stage.

## 2. Labelled slots and the relevant Young subgroup

Replace the k_j copies of each color j by distinct slots

`(j,1),...,(j,k_j)`.

Order all n slots lexicographically, first by j and then by the second coordinate, and identify this ordered set with1,...,n. For a slot s write color(s)=j. The slots of a fixed color are a consecutive block; an empty color contributes an empty block.

A legal labelled assignment is a permutation word

`w=(w_1,...,w_n)`

of the n slots such that color(w_l) belongs to I_(r_l) for every l. Thus the position l is an arc/row, while its value w_l is a labelled slot. Write L(c,k) for the set of legal words. Forgetting the second slot coordinate gives a configuration in C(c,k).

Let

`P=product_j S_(k_j) <= S_n`

be the Young subgroup permuting slots inside each consecutive color block. It acts on slot **values**. With ordinary composition of permutations, `(p*w)_l=p(w_l)`, so L(c,k) is stable under **left multiplication** by P. Using right cosets with this word convention would be an error. One may instead use the inverse word w^(-1), which sends slots to arc positions; inversion number is unchanged by inversion, and the equivalent discussion then uses right cosets.

For a word w let inv(w) be its ordinary inversion number:

`inv(w)=#{(l,h):l<h and w_l>w_h}`.

For every configuration alpha there is a unique legal word d(alpha) obtained by labelling its occurrences of each color in increasing arc-position order: the first row marked j receives(j,1), the second receives(j,2), and so on. Let M(c,k) be this set of canonically labelled words. In each color block, the successive slot values appear in increasing order of their positions. These are precisely the minimal **left** P-coset representatives occurring in L(c,k), as proved in Section4.

## 3. The capacity and Lehmer-code lemma

**Lemma1.** For every l, after any legal assignment of slots to the preceding rows r_1,...,r_(l-1):

1. the remaining slots whose colors lie in I_(r_l) form a consecutive block in the ordered list of all remaining slots;
2. that block has exactly A_(r_l) elements;
3. exactly B_l remaining slots lie strictly to its left.

In particular A_r>=1 for every r, B_l>=0, and all possible successive choices of a rank from1 to A_(r_l) determine a unique legal complete word.

**Proof.**

1. Before any deletion, the slots with colors in I_(r_l), an integer interval, form a consecutive block in the complete slot list. Deleting some slots preserves the fact that its surviving members form a consecutive block **among the remaining slots**: no remaining slot of a color outside that interval can lie between two surviving slots of colors inside it.
2. Each preceding proper descendant s has I_s strictly contained in I_(r_l) and necessarily consumes exactly one slot inside I_(r_l). Every preceding row disjoint from r_l consumes a slot outside I_(r_l). Every strict descendant precedes r_l, and no ancestor does. Therefore precisely D_(r_l) slots in I_(r_l) have been consumed, independently of the actual earlier choices. The number remaining is its initial number sum_(j in I_(r_l))k_j minus D_(r_l), namely A_(r_l).
3. Initially there are sum_(j<a_(r_l))k_j slots to the left. Among preceding rows, precisely those whose intervals are disjoint and lie strictly left consume one such slot. Descendants consume an inside slot and disjoint right rows consume a right slot. This gives exactly the displayed B_l, independently of previous choices.
4. Choose any one legal complete word, which exists by attainment of k. Applying the preceding counts to its prefixes shows A_r>=1 and B_l>=0 for every row. These numbers depend only on c,k and the fixed row order. Therefore the same counts hold after **every** legal partial assignment. At each next step a slot of every rank1,...,A_(r_l) inside the legal block is available. Choosing it extends the legal partial assignment. Induction reaches n distinct slots after n rows, hence a permutation of all slots. Conversely every complete legal word uniquely specifies these ranks. This proves the last assertion. ∎

For a legal word w, let s_l(w) be the rank of its chosen slot w_l within its legal block when row l is processed. Its rank within the **entire remaining slot list** is B_l+s_l(w).

**Lemma2 (exact Lehmer decomposition).** Every legal word satisfies

`inv(w)=B+sum_(l=1..n)(s_l(w)-1)`.

Consequently

`sum_(w in L(c,k)) q^inv(w)=q^B product_r[A_r]_q`.

**Proof.** At position l, the number of slots smaller than w_l which have not yet been used is its rank in the remaining list minus1. Each such smaller slot occurs at a later position and gives exactly one inversion beginning at l. Every inversion is counted in this way exactly once. By Lemma1 the count is B_l+s_l(w)-1. Summing gives the first formula. The possible rank sequences are the full Cartesian product of the ranges1,...,A_(r_l), by Lemma1. Summing q to that inversion number therefore factors as

`q^B product_l(sum_(s=1..A_(r_l)) q^(s-1))`,

which is the second formula. ∎

This also proves the ordinary labelled cardinality `card L(c,k)=product_r A_r`. Forgetting the slot labels gives exactly product_j k_j! words over every configuration, so

`card C(c,k)=product_r A_r / product_j k_j!`.

No q-deformation is inferred from this ordinary formula; the graded formula has already been derived directly from the Lehmer code.

## 4. Parabolic length additivity proved in the word convention

**Lemma3.** Every legal word has a unique expression

`w=p*d`, with p in P and d in M(c,k),

and

`inv(w)=inv(p)+inv(d)`.

Moreover `sum_(p in P)q^inv(p)=product_j[k_j]_q!`.

**Proof.**

1. The colors in each word position determine one configuration alpha. Its canonical labelling d=d(alpha) is fixed. For each color j, the labels actually used by w at the increasing positions of that color give a unique permutation p_j of1,...,k_j. Combine these permutations on the consecutive slot blocks to form p in P. Then w=p*d. Conversely p and d reconstruct w, so the expression is unique.
2. Consider an ordered pair of positions l<h. If their colors differ, whether w_l>w_h depends only on their colors and is unaffected by permuting the labels within a color. Such inversions are the same in w and d. If their colors are equal, d_l<d_h by canonical labelling, so d has no inversion on that pair. The inversions of w among the positions of color j are exactly the inversions of the permutation word p_j. Thus

   `inv(w)=inv(d)+sum_j inv(p_j)`.

   Since P permutes separate consecutive slot blocks, its permutation p has no cross-block inversion, and `inv(p)=sum_j inv(p_j)`. This proves the length-additivity formula directly. It implies that d is the unique shortest element of the left coset P*d: inv(p)>=0, with equality only for the identity. Hence the stated “minimal left representative” description has been proved rather than assumed.
3. The length generating polynomial for S_m is `[m]_q!`. To see this, remove the largest entry m from a permutation word. If it occupied position h, it formed m-h inversions with later entries and no other inversions involving m. For each smaller permutation its m possible insertion positions contribute `1+q+...+q^(m-1)=[m]_q`. Induction from m0 gives the factorial formula. Applying it independently to each p_j yields the final product. ∎

It follows that

`sum_(w in L(c,k))q^inv(w)
 = (product_j[k_j]_q!) * sum_(d in M(c,k))q^inv(d)`.

This is the relevant finite Young-subgroup/parabolic decomposition. It is elementary group combinatorics, with length recorded by q; no Hecke-algebra action or q-deformed projector has been assumed.

## 5. Canonical nonnegative q-count and its ratio formula

**Theorem4 (canonical laminar parabolic q-count).** For every attained content k, define

`Phi_can(c,k;q)=sum_(d in M(c,k))q^(inv(d)-B)`.

All displayed exponents are nonnegative integers. This polynomial has nonnegative integer coefficients and constant term1, and in the rational-function field Q(q) it satisfies

`Phi_can(c,k;q)
 = product_r[A_r]_q / product_j[k_j]_q!`.

In particular the displayed quotient is an integer polynomial. At q1 its value is card C(c,k).

**Proof.**

1. By Lemma2 every legal word, in particular every d in M(c,k), has inversion number at least B. Thus the definition uses nonnegative exponents and is a finite polynomial in Z[q] with nonnegative coefficients.
2. Consider the greedy word g which chooses the leftmost available legal slot at every step. Lemma1 shows that it exists and is a complete legal word. Its within-block ranks are all1, so Lemma2 gives inv(g)=B. Whenever g chooses color j, it chooses the smallest remaining labelled slot of color j: all remaining slots of that color are inside the same legal interval, and its leftmost legal slot cannot skip a smaller available label of that chosen color. Therefore the labels of each color are assigned in increasing row-position order. This means g is canonically labelled, hence belongs to M(c,k).
3. If a legal word has inversion number B, Lemma2 forces all its within-block ranks to be1. It must therefore be the same greedy word g. Thus exactly one member of M(c,k) contributes a constant term; that term is1.
4. Equate Lemma2's labelled generating polynomial with Lemma3's parabolic decomposition:

   `q^B product_r[A_r]_q
    = (product_j[k_j]_q!) * sum_(d in M(c,k))q^inv(d)`

   `= q^B (product_j[k_j]_q!) Phi_can(c,k;q)`.

   The ring Z[q] is an integral domain, and q^B is nonzero. Cancel it to obtain the polynomial identity

   `product_r[A_r]_q=(product_j[k_j]_q!) Phi_can(c,k;q)`.

   Every q-factorial in the denominator is nonzero. Division in Q(q) gives the ratio formula. The nonnegative polynomial on its left is already explicitly defined, so polynomiality has not been inferred from numerical experimentation.
5. Canonical labelling gives a bijection between C(c,k) and M(c,k). At q1 every summand in Phi_can is1, proving its specialization. ∎

The fixed row order specifies the actual normalized inversion enumerator. The ratio formula also shows that this polynomial is independent of any tie-breaking order that still puts all strict descendants first and has the analogous block-count property. In this note the canonical `(interval length,left endpoint)` order is fixed, so no unnecessary source-independent choice theorem is required.

## 6. Depth independence and the degree formula

At a cross(r,j), define the source top-to-bottom depth by

`ell(r,j)=#{s:I_s is a proper subset of I_r and j in I_s}`.

This agrees with the planar matching geometry: all rows crossing a common vertical line form one nested chain, and the inner arcs lie above the outer arc. Let

`h_j=#{r:j in I_r}`,

`anc(r)=#{s:I_r is a proper subset of I_s}`,

`P=sum_r anc(r)=sum_r D_r`.

The equality defining P is a double count of strict ancestor–descendant pairs.

**Lemma5 (content determines total depth).** Every alpha in C(c,k) satisfies

`ell(alpha):=sum_r ell(r,alpha(r))
 =sum_j k_j h_j-n-P`.

Consequently total depth depends only on c and k, and

`sum_r(A_r-1)=ell(alpha)`.

**Proof.**

1. Fix j in I_r. Each arc whose interval contains j is r itself, an ancestor of r, or a strict descendant of r containing j. Laminarity excludes every other possibility. Hence

   `h_j=1+anc(r)+ell(r,j)`.
2. Substitute j=alpha(r) and sum over all n arcs. The left side becomes sum_j k_j h_j by the definition of content. The first term on the right sums to n and the second sums to P. The remaining sum is ell(alpha), giving the first formula and independence.
3. By the capacity definition and finite-sum interchange,

   `sum_r(A_r-1)
    =sum_r sum_(j in I_r)k_j-sum_r D_r-n`

   `=sum_j k_j h_j-P-n`,

   which is the first formula again. ∎

**Corollary6 (degree).** The nonzero polynomial Phi_can is monic and has degree

`ell(c,k)-sum_j binom(k_j,2)`.

It is palindromic in that degree.

**Proof.** Each q-integer `[m]_q` is monic of degree m-1 and satisfies `[m]_(q^-1)=q^(-(m-1))[m]_q`. The numerator of the polynomial identity in Theorem4 therefore has degree sum_r(A_r-1); the q-factorial product has degree sum_j k_j(k_j-1)/2. The degree of their nonzero quotient is their difference, which is the displayed expression by Lemma5. Monicity follows by comparing leading coefficients. Applying q->q^-1 to the same ratio gives `Phi_can(q^-1)=q^(-degree)Phi_can(q)`, which is palindromicity. ∎

These exact identities explain why the capacity expression agrees with the size/degree patterns discussed by Nge. They do not identify Nge's graded factors with this canonical polynomial.

## 7. Gaussian polynomials as the local parabolic factors

For0<=z<=y define the Gaussian polynomial by

`Gaussian(y,z;q)
 =sum_(1<=a_1<...<a_z<=y)q^(sum_(l=1..z)(a_l-l))`.

For z0 the empty subset contributes1. This is a nonnegative integer polynomial. It is the usual Grassmannian/rectangle-partition Gaussian: the differences a_l-l encode a partition fitting in z by(y-z), up to reversing their order, with the same total size.

It also satisfies

`Gaussian(y,z;q)=[y]_q!/([z]_q![y-z]_q!)`.

For completeness, apply the elementary parabolic argument of Lemma3 to the Young subgroup S_z x S_(y-z) in S_y. A minimal left representative is determined by the positions a_1<...<a_z of the smaller block of values1,...,z. Its only inversions are a larger-block value before a smaller-block value; their number is sum_l(a_l-l). Thus the S_y length polynomial `[y]_q!` factors as `[z]_q![y-z]_q!` times the displayed subset polynomial, proving the identity.

Source §3.6.2 step7b, printed p.88/PDF106, replaces a recorded binomial(y,z) by the graded cohomology polynomial of Gr(z,y), with the standard Gaussian product expression. The subset/permutation formula above is its finite parabolic length model. It corrects the source's separately documented factorial-denominator typo in accordance with that product expression, without choosing a new grading.

A source bridge would prove that each **actual** fence/elimination/regrouping step decomposes the constrained minimal-representative set in Theorem4 into such a local Grassmannian choice and the next constrained set, with lengths additive after the corresponding minimal shifts are removed. The local y,z and the next set must be derived from the printed geometry. This step has not been proved here. One cannot conclude it merely because an ordinary fiber has a product-of-binomials cardinality: binomial(4,1)=binomial(2,1)^2=4, while the associated q-polynomials are `1+q+q²+q³` and `(1+q)^2`.

## 8. Four endpoints: forced actual source outputs

The matching intervals at n2 have only the following two possibilities:

- A={(1,2),(3,4)}. Its sole configuration selects columns1 and3; total depth0. Every source step is a forced short-arc deletion with factor Gaussian(1,1)=1. Thus Phi_can=1 and the actual source factor phi=1 in this case, for directly checked reasons.
- B={(1,4),(2,3)}. The inner arc is forced to column2. The outer arc chooses1,2,or3, giving exactly three attained contents. Each content fiber has cardinality1. After the inner short arc is deleted, one marked row remains; the explicit source singleton rectangle and factor Gaussian(1,1)=1 complete the trace. All these source phi factors are1. The capacity formula likewise gives Phi_can=1: for the repeated2 content the capacities are2,1 and division by[2]_q! cancels them; for mixed contents both capacities are1.

These statements are actual direct checks of the source's permitted finite construction, not an application of the unproved global source bridge. There are no overlapping fences or nontrivial regrouping updates in these cases.

Let x=p_1^(1), y=p_2^(1), z=p_3^(1), H=p_2^(2), and E=p_2^(1,1)=y²-H in the source free creation-polynomial Fock ring over C[t,t^-1]. The mixed outer choices give xy and yz, with depth0. The repeated2 choice has depths0,1 and total1. Its two tableau-major-index polynomials are theta_(2)(t)=1 and theta_(1,1)(t)=t.

Thus the literal displayed grading rule theta(t)phi(t²)t^(-ell) gives

`v_A=xz`, `v_B(1)=xy+yz+t^-1 H+E`.

The worked alternating example's simplified exponents instead use theta(t²)phi(t²)t^(-ell), giving

`v_B(t)=xy+yz+t^-1 H+tE`.

Both source readings are retained in the reviewed English v2 manuscript. In the unified notation `v_B(c)=xy+yz+t^-1H+cE`, the current coefficient functional

`L=t²([H]+[y²])-t[xy]`

annihilates v_A and v_B(c) for every Laurent c, and has value2 on the source-specified image `xz-t^-1(xy+yz)+t^-2H+E`. This finite obstruction remains independent of the all-size source-bridge theorem under investigation.

## 9. A concrete arc-forest factorization and queue bijection

The following refinement was supplied by the independent route reviewer and independently checked here. It makes Phi_can an explicit **product of Gaussian multinomials**, with an actual combinatorial sampling algorithm. This is stronger than knowing only its ordinary cardinality or positivity. It still requires the source comparison stated at the end of this section.

### Forest and local counts

Make the laminar arc family into a rooted forest: a non-root arc's parent is its smallest strictly containing arc, and its children are its maximal proper subinterval arcs. Write T_v for the subtree rooted at v, and

`s_v=card T_v=D_v+1`,

`K_v=sum_(j in I_v)k_j`,

`b_v=K_v-s_v=A_v-1`.

All b_v are nonnegative, by Lemma1. A column j covered by some arc has a unique smallest covering arc, denoted host(j). Call j a **direct column** of that host. Any uncovered column has k_j=0, because k is attained. The children intervals and direct columns partition I_v, so

`K_v=sum_(w child of v)K_w + sum_(host(j)=v)k_j`,

`s_v=1+sum_(w child of v)s_w`.

Subtracting gives the exact local identity

`b_v+1=sum_(w child of v)b_w + sum_(host(j)=v)k_j`.

For every root v, b_v=0. Indeed different roots are disjoint, their subtrees partition all n arcs, and all positive-content columns are covered by their intervals. Hence sum_root K_v=sum_j k_j=n=sum_root s_v. Every K_v-s_v is nonnegative, so each such difference is0.

Order the local origins at v geometrically from left to right: one origin for each child interval, and one for each direct column. These are disjoint intervals/singletons partitioning I_v. Omit zero-count origins if convenient. Their multiplicities are respectively b_w and k_j, and their total is b_v+1.

For nonnegative m_1,...,m_h with sum m, define

`GaussianMultinom(m;m_1,...,m_h;q)
 =sum_(origin words of content(m_1,...,m_h))q^inv(origin word)`.

Here the origin alphabet is ordered1,...,h and inv is ordinary word inversion number. By the same color-block argument as Lemma3,

`GaussianMultinom(m;m_1,...,m_h;q)=[m]_q!/product_l[m_l]_q!`.

It is also a product of ordinary Gaussian polynomials obtained by inserting the origin blocks successively. For example, with M_l=m_1+...+m_l, the product over l of Gaussian(M_l,m_l;q) telescopes to that ratio. Thus this is an explicit finite sequence of Grassmannian sampling factors, not an arbitrary numeric factorization.

**Theorem7 (forest product).** With the origin multiplicities just defined,

`Phi_can(c,k;q)
 =product_(v arc) GaussianMultinom(b_v+1;
            (b_w)_(children w),(k_j)_(direct columns j);q)`.

**Proof.** Substitute the q-factorial formula for every local multinomial. The numerator is product_v[b_v+1]_q!. In the denominator, each non-root node w occurs once as a child and contributes[b_w]_q!, and every covered original column j occurs once as a direct column and contributes[k_j]_q!. Uncovered positive-content columns do not exist, and a zero-content factorial is1. For every non-root v the numerator factorial divided by its child occurrence factorial is[b_v+1]_q. For a root, b_v=0 and its numerator[1]_q! is1=[b_v+1]_q, so the same resulting product formula holds without a child denominator. The total product is therefore

`product_v[b_v+1]_q / product_j[k_j]_q!`

`=product_v[A_v]_q / product_j[k_j]_q!`,

which is Phi_can by Theorem4. Every cancellation is an identity of nonzero polynomials or rational functions with the resulting polynomial already supplied. ∎

### An actual configuration-to-queues bijection

The local multinomials enumerate the following complete sampling data. Process the forest bottom-up.

- Child w has returned an ordered surplus queue Q_w of exactly b_w **colors**, each lying in I_w.
- A direct column j contributes its queue consisting of k_j identical copies of j.
- Choose a local origin word with the multiplicities in the local identity above. Read this word, repeatedly taking the next color from that origin's queue. This shuffles all origin queues while preserving the internal order of every child queue. It produces a color queue of length b_v+1.
- Assign the head of that queue to arc v. Return its ordered tail Q_v, of length b_v, to v's parent.

At roots the returned tail is empty, by b_root0. Thus every original color token is eventually consumed by exactly one arc. No token changes its color, every token assigned to v lies in I_v, and the original k_j tokens of each color are used exactly once. The resulting assignment is an element of C(c,k).

Conversely take any actual configuration alpha in C(c,k). For each v form the list Q_v of colors alpha(r) assigned to **strict ancestors** r of v whose chosen color lies in I_v, ordering these ancestors from nearest to farthest. This queue has length b_v: all s_v arcs in T_v choose within I_v, incomparable arcs cannot choose there, and exactly K_v total chosen colors lie there. Thus the K_v-s_v remaining occurrences are precisely these ancestor occurrences.

At v prepend alpha(v) to Q_v. The resulting list has b_v+1 entries. Each entry belongs to a unique origin region (a child interval or a direct column), so it gives a unique local origin word. Restrict this list to a child interval I_w. Its entries are alpha(v), if that belongs to I_w, followed by the colors of more distant ancestors which belong to I_w; that is exactly Q_w, in the same nearest-to-farthest ancestor order. Restriction to a direct-column region gives only its repeated fixed color j. Therefore this origin word is an allowed shuffle preserving each supplied queue.

These constructions are inverse: the downward inverse determines every origin word from the actual recipient arcs, and the upward reconstruction consumes the head for the specified arc at every node. In particular no token labels on equal direct colors have created spurious configurations. We have proved a bijection

`C(c,k) <-> product_v {local origin words of the specified content}`.

Give a queue choice the weight q to the sum of the inversion numbers of its local origin words. The local choices have independent fixed content, so their weight generating polynomial is the product in Theorem7, and hence is exactly Phi_can. This equality of polynomials is proved by the factorial telescoping; the present argument does not need an additional unproved assertion that the local weight equals `inv(d)-B` pointwise for every configuration.

### A fully defined paid twin-column reduction

The same identity has a useful local invariant, clarifying what a safe column collapse must record. In a residual laminar incidence state, suppose columns j_1,...,j_h have **identical support among all retained arc rows**, with multiplicities m_1,...,m_h. Replace them by one macrocolumn with that same support and multiplicity m=sum m_l.

Every retained row's content capacity K and descendant count is unchanged by this merge: it sees either all these columns or none. The numerator of the capacity ratio is unchanged. The original denominator contains product_l[m_l]_q!, while the merged denominator contains[m]_q!. Thus

`Phi_before = GaussianMultinom(m;m_1,...,m_h;q)*Phi_after_merge`.

A **paid** merge records this exact local Gaussian factor before identifying the columns. An unpaid collapse would in general erase a necessary factor and is not this operation.

Next suppose a retained leaf arc v is incident only to this macrocolumn. Its row capacity is m. Consume one token for v, delete that row, and decrease the macrocolumn multiplicity from m to m-1. The numerator loses the factor[m]_q. The denominator changes from[m]_q! to[m-1]_q!, also losing exactly[m]_q. For each retained ancestor row, K decreases by1 and its strict-descendant count decreases by1, leaving its capacity unchanged. Disjoint rows are unchanged. Therefore this consume-and-delete step preserves the residual capacity ratio.

The bottom-up forest algorithm uses exactly these two explicit operations. After every proper descendant of v is processed, each child contributes its macrocolumn of multiplicity b_w, and each direct column contributes k_j. Their supports in the retained forest are all the same chain consisting of v and its ancestors. Therefore they are twins. Pay their local Gaussian multinomial, merge them, consume one token for leaf v, and pass the remaining b_v tokens as its macrocolumn. This is a complete transparent all-size combinatorial trace relation for the **canonical forest construction**.

### Exact source comparison still required

There is a promising geometric match. In any actual configuration, after all proper descendants of v have been removed, the effective marks inside I_v are those on v and its ancestors that were marked inside I_v. Their number is

`K_v-(s_v-1)=b_v+1`.

Child interval I_w carries b_w of these remaining marks and is represented by its macrocolumn; each direct column carries its k_j marks. The retained v/ancestor rows contain the full interval I_v, so the corresponding rectangle has no partial original row inside its horizontal slice. This explains the local effective-segment count and the child-column regrouping suggested by source p.88. Forced original short arcs appear as one-color local multinomials with factor1.

However, the source's prose describes counting single occurrences, partially deleting their rows, and regrouping overlaps; it does not explicitly say “perform every paid twin merge bottom-up, then consume the top leaf.” A proof or a reviewed standard-reading argument must identify this canonical forest construction with an actual permitted refinement/order of that source procedure. The factorization, queue bijection, transparent twin operations and correct n2 outputs make this comparison concrete; they do **not** license an automatic statement that every source-allowed fence trace has the same weight. This is the remaining source-bridge obligation, not a missing proof of the canonical polynomial theorem.

## 10. Owner parabolic/string-diagram interpretation and limits

The labelled slots may be drawn as n ordered strings, with adjacent consecutive strings of a common color j grouped into a Young-subgroup block S_(k_j). Forgetting the internal token order is the passage to the relevant parabolic cosets; the canonical representatives sort the strings inside each color block. Inversion number records crossings of the permutation diagram, and the length-additivity proof separates crossings between color blocks from crossings internal to each block. The Gaussian factors are the Grassmannian two-block case of this same combinatorics.

This is a direct, sound use of the owner's parabolic/string-diagram organization. It supplies transparent group labels and the exact coset decomposition used by the proof. It does not assert a functor between the owner's bimodule category and Nge's Heisenberg category, a q-deformed group-dot projector, or a faithful evaluation of all diagrams. The n2 symmetric/alternating group-dot split remains the separately justified S2 projector language used by the English manuscript. The present all-size proof is elementary finite symmetric-group combinatorics; no full generalized Mackey theorem is assumed or rebuilt.

The important remaining assertion is `phi_Nge_trace(c,k;q)=Phi_can(c,k;q)` for the actual fully specified source trace relation. Neither that equality nor an interpretation resolving the source's deletion/regrouping ambiguities is claimed by this note. Until it is supplied or a disclosed standard reading is accepted, Phi_can must not silently replace Nge's phi in a registered full-positive statement.
