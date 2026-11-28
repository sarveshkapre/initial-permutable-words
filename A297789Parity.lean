module

public import A297789Counting

@[expose] public section

namespace InitialPermutable

noncomputable section

private def SplitStage {n : ℕ} (w : Valid n) (k : ℕ) : Prop :=
  n + 1 < 2*k ∧ k ≤ n ∧ bit w.val (k-1) ≠ bit w.val k

private theorem exists_splitStage {n : ℕ} (hn : 4 ≤ n) (w : Valid n)
    (hw : bit w.val 0 ≠ bit w.val 1) : ∃ k, SplitStage w k := by
  let j := Nat.log 2 n
  let m := 2^j
  have hm : m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have htwo : n < 2*m := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    simpa [m, j, pow_succ, mul_comm] using h
  by_cases hstrict : n + 1 < 2*m
  · exact ⟨m, hstrict, hm, fun he => hw ((dyadic_parents_equal w j (by omega)).mp he)⟩
  · have hn_eq : n + 1 = 2*m := by omega
    have hm4 : 4 ≤ m := by
      have hj : 2 ≤ j := Nat.le_log_of_pow_le (by decide) hn
      exact Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hj
    by_contra! h
    have tail_eq : ∀ i, m ≤ i → i ≤ n → bit w.val i = bit w.val m := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro hi hni
        by_cases e : i+1 = m
        · simp [e]
        · have he := h (i+1)
          unfold SplitStage at he
          have hab : bit w.val ((i+1)-1) = bit w.val (i+1) := by
            by_contra hc
            exact he ⟨by omega, by omega, hc⟩
          rw [show i+1-1 = i by omega] at hab
          exact hab.symm.trans (ih (by omega) (by omega))
    have hsum := w.property.2 (m-1) (by omega) (by omega)
    have hleft := tail_eq (2*(m-1)-1) (by omega) (by omega)
    have hright := tail_eq (2*(m-1)) (by omega) (by omega)
    rw [hleft, hright] at hsum
    have hnear := bit_bound w.val ((m-1)-1)
    have hfar := bit_bound w.val (m-1)
    have hc := bit_bound w.val m
    have he : bit w.val (m-1) = bit w.val m := by omega
    exact hw ((dyadic_parents_equal w j (by omega)).mp he)

private abbrev Nonconstant (n : ℕ) := {w : Valid n // bit w.val 0 ≠ bit w.val 1}

private def splitStage {n : ℕ} (hn : 4 ≤ n) (w : Nonconstant n) : ℕ := by
  classical
  exact Nat.find (exists_splitStage hn w.val w.property)

private theorem splitStage_spec {n : ℕ} (hn : 4 ≤ n) (w : Nonconstant n) :
    SplitStage w.val (splitStage hn w) := by
  classical
  exact Nat.find_spec (exists_splitStage hn w.val w.property)

private theorem splitStage_pos {n : ℕ} (hn : 4 ≤ n) (w : Nonconstant n) :
    1 ≤ splitStage hn w := by
  have h := (splitStage_spec hn w).1
  omega

private def swapChildren {n k : ℕ} (w : Word n) (hk : 1 ≤ k) (hkn : k ≤ n) : Word n :=
  fun i => w (Equiv.swap ⟨2*k-1, by omega⟩ ⟨2*k, by omega⟩ i)

private theorem bit_swapChildren_first {n k : ℕ} (w : Word n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    bit (swapChildren w hk hkn) (2*k-1) = bit w (2*k) := by
  simp [bit, swapChildren, show 2*k-1 < 2*n+1 by omega, show 2*k < 2*n+1 by omega]

private theorem bit_swapChildren_second {n k : ℕ} (w : Word n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    bit (swapChildren w hk hkn) (2*k) = bit w (2*k-1) := by
  simp [bit, swapChildren, show 2*k-1 < 2*n+1 by omega, show 2*k < 2*n+1 by omega]

private theorem bit_swapChildren_other {n k i : ℕ} (w : Word n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hl : i ≠ 2*k-1) (hr : i ≠ 2*k) : bit (swapChildren w hk hkn) i = bit w i := by
  unfold bit
  split
  · unfold swapChildren
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hl (congrArg Fin.val h))
      (fun h => hr (congrArg Fin.val h))]
  · rfl

private def pairWord {n : ℕ} (hn : 4 ≤ n) (w : Nonconstant n) : Nonconstant n := by
  let k := splitStage hn w
  have hk : 1 ≤ k := splitStage_pos hn w
  have hkn : k ≤ n := (splitStage_spec hn w).2.1
  have hafter : n + 1 < 2*k := (splitStage_spec hn w).1
  let v := swapChildren w.val.val hk hkn
  have initial (i : ℕ) (hi : i ≤ n) : bit v i = bit w.val.val i :=
    bit_swapChildren_other _ hk hkn (by omega) (by omega)
  refine ⟨⟨v, (initial 0 (by omega)).trans w.val.property.1, ?_⟩, ?_⟩
  · intro l hl hln
    rw [initial (l-1) (by omega), initial l hln]
    by_cases hlk : l = k
    · subst l
      rw [bit_swapChildren_first, bit_swapChildren_second, add_comm]
      exact w.val.property.2 k hk hkn
    · rw [bit_swapChildren_other _ hk hkn (by omega) (by omega),
        bit_swapChildren_other _ hk hkn (by omega) (by omega)]
      exact w.val.property.2 l hl hln
  · simpa only [initial 0 (by omega), initial 1 (by omega)] using w.property

private theorem pairWord_raw {n : ℕ} (hn : 4 ≤ n) (w : Nonconstant n) :
    (pairWord hn w).val.val = swapChildren w.val.val (splitStage_pos hn w)
      (splitStage_spec hn w).2.1 := rfl

private theorem pairWord_initial {n : ℕ} (hn : 4 ≤ n) (w : Nonconstant n)
    (i : ℕ) (hi : i ≤ n) : bit (pairWord hn w).val.val i = bit w.val.val i := by
  rw [pairWord_raw]
  have hafter := (splitStage_spec hn w).1
  exact bit_swapChildren_other _ (splitStage_pos hn w) (splitStage_spec hn w).2.1
    (by omega) (by omega)

private theorem pairWord_stage {n : ℕ} (hn : 4 ≤ n) (w : Nonconstant n) :
    splitStage hn (pairWord hn w) = splitStage hn w := by
  classical
  unfold splitStage
  apply Nat.find_congr'
  intro k
  by_cases hk : k ≤ n
  · simp [SplitStage, hk, pairWord_initial hn w _ hk, pairWord_initial hn w (k-1) (by omega)]
  · simp [SplitStage, hk]

private theorem pairWord_involutive {n : ℕ} (hn : 4 ≤ n) :
    Function.Involutive (pairWord hn : Nonconstant n → Nonconstant n) := by
  intro w
  apply Subtype.ext
  apply Subtype.ext
  funext i
  simp only [pairWord_raw, swapChildren, pairWord_stage, Equiv.swap_apply_self]

private def FirstZero {n : ℕ} (hn : 4 ≤ n) (w : Nonconstant n) : Prop :=
  bit w.val.val (2 * splitStage hn w - 1) = 0

private theorem pairWord_firstZero {n : ℕ} (hn : 4 ≤ n) (w : Nonconstant n) :
    FirstZero hn (pairWord hn w) ↔ ¬ FirstZero hn w := by
  unfold FirstZero
  rw [pairWord_stage]
  let k := splitStage hn w
  rw [pairWord_raw, bit_swapChildren_first]
  change bit w.val.val (2*k) = 0 ↔ ¬ (bit w.val.val (2*k-1) = 0)
  have ⟨hafter, hkn, hne⟩ := splitStage_spec hn w
  change n+1 < 2*k at hafter
  change k ≤ n at hkn
  change bit w.val.val (k-1) ≠ bit w.val.val k at hne
  have hs := w.val.property.2 k (by omega) hkn
  have h0 := bit_bound w.val.val (k-1)
  have h1 := bit_bound w.val.val k
  have h2 := bit_bound w.val.val (2*k-1)
  have h3 := bit_bound w.val.val (2*k)
  omega

private theorem nonconstant_even {n : ℕ} (hn : 4 ≤ n) : Even (Nat.card (Nonconstant n)) := by
  classical
  let e : {w : Nonconstant n // FirstZero hn w} ≃ {w : Nonconstant n // ¬ FirstZero hn w} :=
    { toFun := fun w => ⟨pairWord hn w.val, fun h => (pairWord_firstZero hn w.val).mp h w.property⟩
      invFun := fun w => ⟨pairWord hn w.val, (pairWord_firstZero hn w.val).mpr w.property⟩
      left_inv := fun w => Subtype.ext (pairWord_involutive hn w.val)
      right_inv := fun w => Subtype.ext (pairWord_involutive hn w.val) }
  rw [← Nat.card_congr (Equiv.sumCompl (FirstZero hn)), Nat.card_sum, ← Nat.card_congr e]
  exact ⟨_, rfl⟩

private theorem constant_card {n : ℕ} (hn : 4 ≤ n) :
    Nat.card {w : Valid n // ¬ (bit w.val 0 ≠ bit w.val 1)} = 1 := by
  classical
  let w : Word n := fun _ => 1
  have hw (i : ℕ) (hi : i < 2*n+1) : bit w i = 1 := by simp [bit, hi, w]
  have hv : pairs w := by
    intro k hk hkn
    rw [hw _ (by omega), hw _ (by omega), hw _ (by omega), hw _ (by omega)]
  let d : {v : Valid n // ¬ (bit v.val 0 ≠ bit v.val 1)} :=
    ⟨⟨w, hw 0 (by omega), hv⟩, fun h => h ((hw 0 (by omega)).trans (hw 1 (by omega)).symm)⟩
  let : Unique {w : Valid n // ¬ (bit w.val 0 ≠ bit w.val 1)} :=
    { default := d
      uniq v := by
        apply Subtype.ext
        apply Subtype.ext
        apply ext_of_bits
        intro i hi
        exact (constant_if_first_equal v.val (by simpa using v.property) i hi).trans (hw i hi).symm }
  exact Nat.card_unique

/-- The count at OEIS index `n+1` is odd for every index greater than four. -/
theorem parity_conjecture {n : ℕ} (hn : 4 ≤ n) : Odd (count n) := by
  classical
  unfold count
  rw [← Nat.card_congr (Equiv.sumCompl (fun w : Valid n => bit w.val 0 ≠ bit w.val 1)),
    Nat.card_sum, constant_card hn]
  obtain ⟨k, hk⟩ := nonconstant_even hn
  change Odd (Nat.card (Nonconstant n) + 1)
  exact ⟨k, by omega⟩

end

#print axioms parity_conjecture

end InitialPermutable
