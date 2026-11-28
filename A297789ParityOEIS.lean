module

public import A297789
public import A297789Parity

@[expose] public section

namespace InitialPermutable

/-- The positive index is the literal index of the published sequence. -/
theorem oeis_parity (index : ℕ) (h : 4 < index) : Odd (originalCount (index-1)) := by
  rw [original_eq]
  exact parity_conjecture (by omega)

#print axioms oeis_parity

end InitialPermutable
