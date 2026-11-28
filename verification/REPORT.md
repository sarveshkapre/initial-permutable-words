# Verification of the manuscript theorems

**28 November 2026.** The audit used an isolated copy of nine project modules with Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. No previously compiled project objects were used for the rebuild. Pinned dependency objects were reused. A separate Lake project built all nine source files through its default target. The bundled `leanchecker` replayed the declarations of each of the nine modules against its imports. This checker uses Lean's kernel. The audit did not run a separately implemented proof assistant.

| Declaration | Meaning at the one-based OEIS index | Axioms reported |
|---|---|---|
| `InitialPermutable.upper_bound` | $a(8t+1)\le192^t$ | propext, Classical.choice, Quot.sound |
| `InitialPermutable.conjecture_false` | No real limit of $a(n+1)/a(n)$ | propext, Classical.choice, Quot.sound |
| `InitialPermutable.oeis_parity` | $a(n)$ odd for every $n>4$ | propext, Classical.choice, Quot.sound |

No project axiom or proof placeholder occurs in these nine sources. The manuscript also observes that the elementary two-extension bound and dyadic subsequence imply limsup two. This deduction and the sharpness example are explained in the text; they do not have separately named Lean theorems in this release.

## Checks on the proof

- The first bit selects exactly one representative modulo global complement. In Lean, `Word j` has length $2j+1$. The balance equation omits the middle bit, and `balanced_iff_pairs` proves equivalence in both directions.
- The first extension is special: the middle bit is free and the final bit is fixed. Later equal parent bits give one extension, unequal parent bits two. Xia’s dyadic identity uses the nonconstant case. Monotonicity and $a(2)=2$ ensure the dyadic denominators grow without bound.
- For the upper bound, the early prefix fixes every parent used by the first two stages of each triple. The triples use distinct stage numbers. The stage codes are injective and yield an upper bound by a product of cardinalities without assuming independent random choices.
- For parity the dyadic endpoint requires a separate argument when $n=2m$. The last constant block would contain both children of stage $m-1$, forcing $x_{m-1}=x_m$ and contradicting the dyadic mismatch. Swapping children beyond index $n-1$ preserves every parent, so the same least stage is selected on the second application. The constant word alone is excluded from the pairing.
- Direct enumeration from the defining prefix condition agrees word for word with the recursive generator through index 9. The independent certificate program checks the involution through index 17. At index 5 its seven representatives include the pair shown in the article. The finite cases and the general proofs are separate checks.
