module

public import A297789Counting

@[expose] public section

namespace InitialPermutable

noncomputable section

def appendPair {n : ℕ} (w : Word n) (b c : Fin 2) : Word (n+1) :=
  fun i => if h : i.val < 2*n+1 then w ⟨i.val,h⟩ else if i.val = 2*n+1 then b else c

theorem bit_append_old {n : ℕ} (w : Word n) (b c : Fin 2) {i : ℕ}
    (h : i < 2*n+1) : bit (appendPair w b c) i = bit w i := by
  simp [bit, appendPair, h, show i < 2*(n+1)+1 by omega]

theorem bit_append_first {n : ℕ} (w : Word n) (b c : Fin 2) :
    bit (appendPair w b c) (2*n+1) = b.val := by
  simp [bit, appendPair, show 2*n+1 < 2*(n+1)+1 by omega]

theorem bit_append_second {n : ℕ} (w : Word n) (b c : Fin 2) :
    bit (appendPair w b c) (2*n+2) = c.val := by
  simp [bit, appendPair, show 2*n+2 < 2*(n+1)+1 by omega,
    show ¬ 2*n+2 < 2*n+1 by omega]

abbrev Choice {n : ℕ} (w : Valid n) := {b : Fin 2 // admissibleFirst (parents w (n+1)).val b}

def prependChoice {n : ℕ} (hn : 1 ≤ n) (w : Valid n) (b : Choice w) : Valid (n+1) := by
  let c : Fin 2 := ⟨(parents w (n+1)).val - b.val.val, by
    have := b.property.2
    omega⟩
  refine ⟨appendPair w.val b.val c, ?_, ?_⟩
  · rw [bit_append_old w.val _ _ (by omega)]
    exact w.property.1
  · intro k hk hkn
    by_cases h : k ≤ n
    · rw [bit_append_old w.val _ _ (show 2*k-1 < 2*n+1 by omega),
        bit_append_old w.val _ _ (show 2*k < 2*n+1 by omega),
        bit_append_old w.val _ _ (show k-1 < 2*n+1 by omega),
        bit_append_old w.val _ _ (show k < 2*n+1 by omega)]
      exact w.property.2 k hk h
    · have hk' : k = n+1 := by omega
      subst k
      rw [show 2*(n+1)-1=2*n+1 by omega, show 2*(n+1)=2*n+2 by omega,
        bit_append_first, bit_append_second,
        bit_append_old w.val _ _ (show n+1-1 < 2*n+1 by omega),
        bit_append_old w.val _ _ (show n+1 < 2*n+1 by omega)]
      have hs := b.property.1
      change b.val.val + ((parents w (n+1)).val-b.val.val) = (parents w (n+1)).val
      exact Nat.add_sub_of_le hs

theorem restrict_prepend {n : ℕ} (hn : 1 ≤ n) (w : Valid n) (b : Choice w) :
    restrict (Nat.le_succ n) (prependChoice hn w b) = w := by
  apply Subtype.ext
  apply ext_of_bits
  intro i hi
  change bit (restrictWord (Nat.le_succ n) (prependChoice hn w b).val) i = bit w.val i
  rw [bit_restrictWord (Nat.le_succ n) _ hi]
  exact bit_append_old w.val _ _ hi

theorem first_prepend {n : ℕ} (hn : 1 ≤ n) (w : Valid n) (b : Choice w) :
    first (prependChoice hn w b) (n+1) = b.val := by
  apply Fin.ext
  change bit (prependChoice hn w b).val (2*(n+1)-1) = _
  rw [show 2*(n+1)-1=2*n+1 by omega]
  exact bit_append_first _ _ _

def extension_equiv {n : ℕ} (hn : 1 ≤ n) : Valid (n+1) ≃ (Σ w : Valid n, Choice w) := by
  let f (w : Valid (n+1)) : Σ u : Valid n, Choice u := by
    refine ⟨restrict (Nat.le_succ n) w, ⟨first w (n+1), ?_⟩⟩
    rw [parents_restrict (Nat.le_succ n) w (n+1) (by omega)]
    exact first_admissible w (by omega) le_rfl
  let g (x : Σ w : Valid n, Choice w) : Valid (n+1) := prependChoice hn x.1 x.2
  refine ⟨f,g,?_,?_⟩
  · intro w
    apply pairs_determine_word
    intro k hk hkn
    by_cases h : k ≤ n
    · have hh : first (g (f w)) k = first w k := by
        rw [← first_restrict (Nat.le_succ n) (g (f w)) k h]
        change first (restrict (Nat.le_succ n) (prependChoice hn (f w).1 (f w).2)) k = _
        rw [restrict_prepend]
        exact first_restrict (Nat.le_succ n) w k h
      exact congrArg Fin.val hh
    · have he : k = n+1 := by omega
      subst k
      exact congrArg Fin.val (first_prepend hn (f w).1 (f w).2)
  · rintro ⟨w,b⟩
    apply Sigma.ext (restrict_prepend hn w b)
    have hp (x : Fin 2) : admissibleFirst
        (parents (restrict (Nat.le_succ n) (prependChoice hn w b)) (n+1)).val x ↔
        admissibleFirst (parents w (n+1)).val x := by rw [restrict_prepend]
    exact (Subtype.heq_iff_coe_eq hp).mpr (first_prepend hn w b)

end
end InitialPermutable
