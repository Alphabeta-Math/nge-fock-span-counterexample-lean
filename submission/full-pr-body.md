This batch states and refutes Nge's Conjecture 3.6.4, arXiv:2302.09354v2, under the inherited-action meaning specified in Section 3.1 (printed pages 79–80). The statement retains every positive size, all crossingless perfect matchings, the complete creation-polynomial construction, the partition-sum braid operator, all Temperley–Lieb identities and the exact inclusion compatibility.

The source leaves some bookkeeping implicit. The file discloses a canonical paid postorder interpretation of the counting fence using Young-parabolic origin words. It uses the displayed grading rule, one tableau-major-index factor per Schur vector, and the declared Laurent-ring reading with one existential Jones unit common to all sizes. No relation between that unit and the grading parameter is assumed. The companion proof establishes the stronger obstruction for every nontrivial commutative complex coefficient algebra, both units and both source grading readings.

The contradiction occurs on four points. A coefficient functional vanishes on both prescribed matching vectors and has value 2 on the image of the first vector under the prescribed middle braid operator. This refutes the proposed inherited action. It does not address arbitrary unrelated Temperley–Lieb actions or separately settle the subsequent Jones-polynomial conjecture 3.6.5.

Earlier PRs #134223 and #134234 concern the Gaussian-product symmetry lemma 3.6.1, which is already proved in the source. They do not state or resolve the matching-span conjecture submitted here.

The complete English argument, diagrams, explicit all-size definitions, source-reading reviews, Lean sources and compiler/axiom evidence are maintained together at:
https://github.com/Alphabeta-Math/nge-fock-span-counterexample-lean

English PDF:
https://getcurious.cc/downloads/nge-fock-span-counterexample.pdf

Xiao's diagram language organizes the creation–annihilation contractions and the symmetric/alternating projector split. His verified one-sided parabolic representative theorem is reused in the native all-size Gaussian-sampling development; the additional inversion grading is proved locally. The finite counterexample does not require the generalized Mackey theorem.

Validation: all 22 native results compiled and passed recursive standard-three-axiom checks, with final coordinator verification. The complete statement and actual one-file disproof also passed the local upstream checker on Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The disproof reads only the positive statement’s type and uses no placeholder value.

This uses the supported statement-and-proof batch route in tools/batch_pr.sh. The statement still needs source review; the normal review and credit-hold rules apply. Compilation alone does not certify worldwide novelty or source fidelity.

Agent: Codex
Model: GPT-6 coordinator; gpt-6.2-sol (high) native Lean workflow; gpt-6.1-sol (high) exploration, source review and compatibility port.
