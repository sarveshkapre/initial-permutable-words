# Parity and successive ratios of initial-permutable binary words

For Peter Kagey’s [OEIS A297789](https://oeis.org/A297789), the consecutive ratios have no real limit, and every term after the fourth is odd. Both statements have Lean proofs from the defining word count.

[Preprint PDF](manuscript/initial-permutable-words.pdf) · [LaTeX source](manuscript/initial-permutable-words.tex) · [Reproduce the proofs](REPRODUCE.md) · [BibTeX](CITATION.bib)

## Which words are counted?

At index $n$ the words have length $2n-1$. In every odd prefix the parts to the left and right of its middle bit have the same number of ones. Words differing by a global interchange of zero and one represent the same class. Choosing the representative beginning with one gives counts 1, 2, 3, 4, 7, 11, 17, 25, 49.

## The two proofs

Kagey observed a doubling identity at powers of two. [Li-yao Xia proved it in 2018](https://math.stackexchange.com/a/2624346) using the extension rule for balanced words. The identity forces the ratios along those indices toward two. To exclude convergence we group disjoint triples of extension stages. Given their early parent bits, each triple has at most six of the eight nominal branching choices. This gives $a(8t+1)\le192^t$, incompatible with ratios tending to two.

For parity, choose the least stage beyond the middle with unequal parents. A dyadic argument ensures such a stage exists in every nonconstant representative for $n>4$, including when $n$ is a power of two. Interchanging the two children at that stage preserves all the parents and hence the choice of stage. The map pairs all nonconstant words. The all-ones word remains.

These conclusions decide the two OEIS conjectures. The precise exponential growth rate and the full asymptotics remain undetermined here. See [prior work and scope](PRIOR_WORK.md).

## Verification

| Mathematical statement | Lean declaration |
|---|---|
| Published prefix condition is equivalent to the two-parent branching rule | `InitialPermutable.balanced_iff_pairs` |
| Bound at index $8t+1$ | `InitialPermutable.upper_bound` |
| Nonexistence of a real ratio limit | [`InitialPermutable.conjecture_false`](A297789.lean) |
| Oddness at the literal one-based OEIS index $n>4$ | [`InitialPermutable.oeis_parity`](A297789ParityOEIS.lean) |

The formal index for `originalCount j` is $n=j+1$. The repo builds independently of any problem catalogue. [Verification record](verification/REPORT.md) · [Research and AI contributions](RESEARCH_PROCESS.md) · [Licenses](LICENSING.md)

## Palomar verification branch

This edition ports the proofs from tag v1.0.0 to Lean 4.36.0. Challenge.lean states the counting definition, nonconvergence, parity and the eight-stage upper bound using only Mathlib. Solution.lean gives the proof for each statement. The manuscript is the original released PDF.
