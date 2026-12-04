# Parity and successive ratios of initial-permutable binary words

For Peter Kagey’s [OEIS A297789](https://oeis.org/A297789), the consecutive ratios have no real limit, and every term after the fourth is odd. Both statements have Lean proofs from the defining word count.

[Preprint PDF](manuscript/initial-permutable-words.pdf) · [LaTeX source](manuscript/initial-permutable-words.tex) · [Reproduce the proofs](REPRODUCE.md) · [Palomar proof record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000003&version=1) · [BibTeX](CITATION.bib)

## Which words are counted?

At index $n$ the words have length $2n-1$. In every odd prefix the parts to the left and right of its middle bit have the same number of ones. Words differing by a global interchange of zero and one represent the same class. Choosing the representative beginning with one gives counts 1, 2, 3, 4, 7, 11, 17, 25, 49.

## The two proofs

At every power of two $m\ge4$, exchanging the bits at positions $m-1,m$ pairs the nonconstant words counted by $a(m-1)$. Each pair gives three extensions, so $2a(m)=3a(m-1)-1$. The step into $m$ has ratio approaching $3/2$. Kagey observed the successor identity $a(m+1)=2a(m)-1$, and [Li-yao Xia proved it in 2018](https://math.stackexchange.com/a/2624346). That next ratio approaches $2$, the upper limit of the full sequence. A separate argument groups disjoint triples of extension stages and gives $a(8t+1)\le192^t$.

For parity, choose the least stage beyond the middle with unequal parents. A dyadic argument ensures such a stage exists in every nonconstant representative for $n>4$, including when $n$ is a power of two. Interchanging the two children at that stage preserves all the parents and hence the choice of stage. The map pairs all nonconstant words. The all-ones word remains.

These conclusions decide the two OEIS conjectures. The precise exponential growth rate and the full asymptotics remain undetermined here. See [prior work and scope](PRIOR_WORK.md).

## Verification

| Mathematical statement | Lean declaration |
|---|---|
| Published prefix condition is equivalent to the two-parent branching rule | `InitialPermutable.balanced_iff_pairs` |
| Bound at index $8t+1$ | `InitialPermutable.upper_bound` |
| Predecessor identity | [`dyadic_predecessor`](A297789Oscillation.lean#L98) |
| Both consecutive dyadic ratio limits | [`dyadic_ratio_limits`](A297789Oscillation.lean#L119) |
| Exact upper limit | [`ratio_limsup`](A297789Oscillation.lean#L177) |
| Nonexistence of a real ratio limit | [`InitialPermutable.conjecture_false`](A297789.lean) |
| Oddness at the literal one-based OEIS index $n>4$ | [`InitialPermutable.oeis_parity`](A297789ParityOEIS.lean) |

The formal index for `originalCount j` is $n=j+1$. The repo builds independently of any problem catalogue. [Verification record](verification/REPORT.md) · [Research and AI contributions](RESEARCH_PROCESS.md) · [Licenses](LICENSE.md)
