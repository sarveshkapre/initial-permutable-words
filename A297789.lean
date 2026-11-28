module

public import A297789Upper
public import A297789Dyadic

@[expose] public section

namespace InitialPermutable

open Filter
open scoped Topology

/-- The OEIS count at index `n+1` using the original odd-prefix condition.
Fixing the first bit to one chooses one representative modulo complement. -/
noncomputable def originalCount (n : ℕ) : ℕ :=
  Nat.card {w : Word n // bit w 0 = 1 ∧ balanced w}

theorem original_eq (n : ℕ) : originalCount n = count n := by
  unfold originalCount count
  apply Nat.card_congr
  refine ⟨fun w => ⟨w.val, w.property.1, (balanced_iff_pairs w.val).mp w.property.2⟩,
    fun w => ⟨w.val, w.property.1, (balanced_iff_pairs w.val).mpr w.property.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The ratios conjectured to converge in OEIS A297789 have no real limit. -/
theorem conjecture_false :
    ¬ ∃ L : ℝ, Tendsto (ratios originalCount) atTop (𝓝 L) := by
  have he : originalCount = count := funext original_eq
  rw [he]
  exact no_ratio_limit_of_growth_gap count count_pos dyadic_subsequence upper_bound

#print axioms conjecture_false

end InitialPermutable
