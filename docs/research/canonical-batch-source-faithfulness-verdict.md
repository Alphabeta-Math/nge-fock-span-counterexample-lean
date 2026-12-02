# Independent source-faithfulness verdict: canonical paid batch reading

2 December2026. This is an independent interpretive assessment requested by root, not Lean acceptance or a theorem identifying every possible partial execution of the source prose. No Lean, state, engine, English manuscript, or source-error ledger was edited.

**Verdict: yes, as an explicitly disclosed deterministic batch refinement of the source's ambiguous outline.** The postorder paid contiguous-twin construction is a defensible standard reading for fixing one all-size source construction. It must not be described as a proof that all printed/possible partial single-mark orders yield the same polynomial, or as a literal reproduction of each atomic deletion in an otherwise fully specified source algorithm. The source does not specify that atomic algorithm sufficiently to support either stronger assertion.

## Source reread and exact basis of the verdict

I reread the actual PDF images of Nge arXiv:2302.09354v2, printed pp.86–88/PDF104–106, including Figure3.6.1.2 and the entirety of step7a and7b. The local source PDF has SHA256 `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`.

The source provides these ingredients:

1. Page86 defines counting rectangles, effective versus potential lattice segments, smallest marked-subset rectangles and their inclusion-maximal fence. The figure uses complete horizontal slices of longer lower rows; it does not require every met original arc row to be wholly contained.
2. Page87 step7a describes an outline for counting the actual configuration fiber. It allows choosing an initial configuration; it removes forced short arcs with factor1; and in a one-rectangle situation it counts arrangements of the effective rows by a product of binomial factors.
3. Page88 step7a chooses a highest/lowest single occurrence in a unique rectangle, records its effective-row binomial choice, continues counting other single groups, then makes the remaining roles—including residual occurrences of the initially chosen color—one column for the next fence. It does not give the internal paid/unpaid bookkeeping of that collapse.
4. Page88 step7b assigns to the recorded choices the Grassmannian Gaussian factors, rather than merely asking for an arbitrary polynomial with the correct value atq1. The displayed Gaussian/multinomial identities explain the legitimate subdivision of a full multicolor choice into ordered two-block choices.

No inspected clause says that a still-unresolved internal order may be discarded without its factor, or prohibits resolving a complete local arrangement into Grassmannian choices **before** forgetting its internal column roles. The latter is the batch refinement adopted here. The source's instruction to retain residual roles in one column is consistent with a macrocolumn carrying an ordered surplus queue.

## Why the canonical batches are actual source-shaped counting objects

Use the arc forest and notation of `laminar-parabolic-qcount.md`. At a postorder leaf v, every strict descendant has already been processed. The child intervals have become macrocolumns, while the direct original columns remain their own roles. Each of these columns has exactly the same support in the retained rows: v and its ancestors. The positive-multiplicity roles form a contiguous geometric block, since they all lie inside I_v and no column outside I_v lies between them. Zero-count roles can be retained without affecting any factor.

In an actual initial configuration there are exactly

`y_v=K_v-(s_v-1)=b_v+1`

effective marks inside I_v after descendant consumption. They occupy v and precisely the ancestors whose selected marks lie inside I_v. All those retained arc intervals contain the entire slice I_v. Potential ancestor rows between them likewise contain that horizontal slice. Thus the local effective segment count and the full rectangular slice are concrete source geometry, not an arbitrary y value selected to fit a desired factorization.

The mark on v is highest among the retained rows of this component. Under the complete-slice rectangle reading it lies in a unique maximal counting rectangle: every marked subset compatible with that top row lies inside I_v; the bounding rectangle of all remaining marks inside I_v is valid, contains every smaller compatible box, and cannot be extended horizontally outside I_v while retaining the top v row's complete slice. Empty columns outside the actual marked hull do not create an extra marked-subset box. This gives the source's required single-occurrence witness.

The local role multiplicities are exactly b_w for child macrocolumns w and k_j for direct columns j, summing to y_v. The batch records the entire ordered shuffle of those roles among these effective rows, by successive Gaussian choices. This is the explicit q-multinomial

`[y_v]_q!/(product_child[b_w]_q! * product_direct[k_j]_q!)`.

It is a sequence of actual Grassmannian choices of subsets of a fixed row set. The queue/configuration bijection proves that the global batches enumerate exactly the original marked-cross configurations. The paid-twinmerge invariant proves their Gaussian factor conservation; it is not an inference from ordinary binomial values.

After this payment, the roles may be collapsed into one macrocolumn without losing their recorded relative arrangement. Its head is assigned to v and its ordered tail of length b_v is passed outward. At a parent, the new Gaussian choice concerns the relative arrangement of the **macrocolumns**, not the already-paid internal arrangement inside a child. Thus the algorithm does not count the same internal choice twice. The exact global factorial telescoping independently confirms this separation.

## What “batch refinement” means here

The source's partial loop deletes resolved single occurrences and then collapses the remaining roles. Our deterministic reading first resolves the full local multicolor shuffle, records its complete Gaussian weight, and retains unresolved ancestor recipients in an ordered macroqueue until their rows are consumed in postorder. This changes the bookkeeping granularity and may postpone an ancestor row's physical deletion; it does not change the initial configuration space, allowable crosses, column contents, local Grassmannian grading, or final color assignments. The explicit queue bijection and local paid-merge identities justify the refinement mathematically.

Accordingly I find **no printed mathematical violation** by this paid batch reading. A stricter requirement that every canonical atomic step be one literal iteration of the source's informally described partial-delete loop has not been proved. The manuscript/statement should call this a disclosed canonical refinement rather than say the source already printed this algorithm verbatim.

This verdict is stronger than the earlier conclusion “no all-size definition is available”: an explicit source-shaped canonical construction, with complete actual combinatorial and Gaussian sampling data, is now available. It is narrower than “every imaginable fence order has the same output”: the latter remains unproved and is unnecessary when fixing the chosen standard construction.

## Required statement comment

Suggested substance for the full-statement documentation:

> Section3.6.2(7a), pp.87–88, leaves the single-mark deletion and column-regrouping bookkeeping implicit. We use the following deterministic batch refinement. Process the laminar arc tree in postorder. Before collapsing a contiguous family of columns with identical retained-row support, record the full Gaussian multinomial of their ordered Grassmannian sampling choices and keep their ordered surplus as the macrocolumn data. Then consume the current leaf arc and continue outward. The explicit queue bijection and parabolic length calculation justify this construction. It fixes one legal graded counting realization; we do not assume equivalence of all partially specified source execution orders.

The literal p.90 grading rule must still be distinguished from the worked-example exponents. The chosen standard reading can use the literal rule, while the n2 theorem continues to cover both. No all-size invariance, choice-independence, Fock independence, or membership outcome belongs in the construction certificate.

## Limits and remaining review requirements

- This is an interpretive source-faithfulness verdict under the submission protocol's permission to disclose a standard reading of ambiguous source text. It is not an attribution that Nge explicitly defined the paid ledger or proved our parabolic/queue lemmas.
- The canonical q-count and forest factorization are independently proved in `laminar-parabolic-qcount.md`; all-size arbitrary partial-order equivalence is not supplied by this verdict.
- A bare numeric factor list, unpaid twin collapse, deletion of all occurrences of a color merely because one occurrence is single, or union-of-all-trace spans remain invalid substitutes. The canonical construction has actual rows, crosses, geometric role blocks, queues, Gaussian samplings and one chosen output per matching/content.
- The exact inherited Temperley–Lieb algebra and the source's A/t/normalization setting must still be disclosed and reviewed separately. This counting verdict does not identify those parameters or turn preservation alone into the full positive TL claim.
- Native compiler, axiom, endpoint and statement-review evidence remain necessary. No such credit is granted here.
