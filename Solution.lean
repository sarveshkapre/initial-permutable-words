module

public import A297789ParityOEIS

@[expose] public section

open Filter Finset
open scoped Topology

namespace WordResults

/-- The index is shifted by one. Fixing the first bit selects one word per complement pair. -/
noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {w : Fin (2*n+1) → Fin 2 //
    let bit := fun i : ℕ => if h : i < 2*n+1 then (w ⟨i,h⟩).val else 0
    let prefixTotal := fun k : ℕ => ∑ i ∈ range k, bit i
    bit 0 = 1 ∧ ∀ k ≤ n, prefixTotal (k+1) + prefixTotal k = prefixTotal (2*k+1)}

theorem nonconvergence :
    ¬ ∃ L : ℝ, Tendsto (fun n => (count (n+1) : ℝ) / (count n : ℝ)) atTop (𝓝 L) := by
  exact InitialPermutable.conjecture_false

theorem parity (index : ℕ) (h : 4 < index) : Odd (count (index-1)) := by
  exact InitialPermutable.oeis_parity index h

theorem upperBound (t : ℕ) : count (8*t) ≤ 192^t := by
  change InitialPermutable.originalCount (8*t) ≤ 192^t
  rw [InitialPermutable.original_eq]
  exact InitialPermutable.upper_bound t

end WordResults
