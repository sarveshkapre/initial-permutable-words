module

public import Mathlib

@[expose] public section

namespace InitialPermutable

open Finset

/-- Length `2*n+1`, so the resulting count at `n` is OEIS index `n+1`. -/
abbrev Word (n : ℕ) := Fin (2*n+1) → Fin 2

def bit {n : ℕ} (w : Word n) (i : ℕ) : ℕ :=
  if h : i < 2*n+1 then (w ⟨i,h⟩).val else 0

def prefixSum {n : ℕ} (w : Word n) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, bit w i

def balanced {n : ℕ} (w : Word n) : Prop :=
  ∀ k ≤ n, prefixSum w (k+1) + prefixSum w k = prefixSum w (2*k+1)

def pairs {n : ℕ} (w : Word n) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → bit w (2*k-1) + bit w (2*k) = bit w (k-1) + bit w k

private theorem prefix_succ {n : ℕ} (w : Word n) (k : ℕ) :
    prefixSum w (k+1) = prefixSum w k + bit w k := sum_range_succ _ _

theorem balanced_iff_pairs {n : ℕ} (w : Word n) : balanced w ↔ pairs w := by
  constructor
  · intro hb k hk hn
    have hprev := hb (k-1) (by omega)
    have hnow := hb k hn
    rw [show k-1+1=k by omega, show 2*(k-1)+1=2*k-1 by omega] at hprev
    rw [prefix_succ w k, prefix_succ w (2*k)] at hnow
    have hs := prefix_succ w (k-1)
    have ht := prefix_succ w (2*k-1)
    rw [show k-1+1=k by omega] at hs
    rw [show 2*k-1+1=2*k by omega] at ht
    omega
  · intro hp k
    induction k with
    | zero => simp [prefixSum]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hnow := hp (k+1) (by omega) hk
      rw [show 2*(k+1)-1=2*k+1 by omega, show (k+1)-1=k by omega] at hnow
      rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega, prefix_succ w ((2*k+1)+1),
        prefix_succ w (2*k+1), prefix_succ w (k+1)]
      rw [show 2*k+1+1=2*(k+1) by omega]
      have hsum := prefix_succ w k
      omega

abbrev Valid (n : ℕ) := {w : Word n // bit w 0 = 1 ∧ pairs w}

noncomputable def count (n : ℕ) : ℕ := Nat.card (Valid n)

theorem bit_bound {n : ℕ} (w : Word n) (i : ℕ) : bit w i ≤ 1 := by
  unfold bit
  split
  · have := (w ⟨i, by assumption⟩).isLt
    omega
  · omega

theorem ext_of_bits {n : ℕ} {v w : Word n}
    (h : ∀ i < 2*n+1, bit v i = bit w i) : v = w := by
  funext i
  apply Fin.ext
  simpa [bit, i.isLt] using h i.val i.isLt

theorem pairs_determine_word {n : ℕ} {v w : Valid n}
    (h : ∀ k, 1 ≤ k → k ≤ n → bit v.val (2*k-1) = bit w.val (2*k-1)) : v = w := by
  apply Subtype.ext
  apply ext_of_bits
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih
  ·
    intro hi
    by_cases heq : i = 0
    · subst i
      exact v.property.1.trans w.property.1.symm
    by_cases hodd : i%2 = 1
    · have hi' : i = 2*(i/2+1)-1 := by omega
      conv_lhs => rw [hi']
      conv_rhs => rw [hi']
      exact h (i/2+1) (by omega) (by omega)
    · let k := i/2
      have hk : i = 2*k := by omega
      have hk0 : 1 ≤ k := by omega
      have hk1 : k ≤ n := by omega
      have hv := v.property.2 k hk0 hk1
      have hw := w.property.2 k hk0 hk1
      rw [h k hk0 hk1, ih k (by omega) (by omega), ih (k-1) (by omega) (by omega)] at hv
      rw [hk]
      omega

theorem constant_if_first_equal {n : ℕ} (w : Valid n)
    (he : bit w.val 0 = bit w.val 1) : ∀ i < 2*n+1, bit w.val i = 1 := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih
  ·
    intro hi
    rcases i with _ | _ | i
    · exact w.property.1
    · exact he.symm.trans w.property.1
    · let k := (i+3)/2
      have hk : 1 ≤ k := by omega
      have hkn : k ≤ n := by omega
      have hp := w.property.2 k hk hkn
      rw [ih k (by omega) (by omega), ih (k-1) (by omega) (by omega)] at hp
      have ha := bit_bound w.val (2*k-1)
      have hb := bit_bound w.val (2*k)
      have hindex : i+2 = 2*k-1 ∨ i+2 = 2*k := by omega
      rcases hindex with hindex | hindex <;> rw [hindex] <;> omega

theorem dyadic_parents_equal {n : ℕ} (w : Valid n) (j : ℕ) (hj : 2^j ≤ 2*n) :
    bit w.val (2^j-1) = bit w.val (2^j) ↔ bit w.val 0 = bit w.val 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < 2^j := pow_pos (by decide) _
    have hle : 2^j ≤ n := by rw [pow_succ] at hj; omega
    have eq := w.property.2 (2^j) hpos hle
    rw [pow_succ, mul_comm (2^j) 2, ← ih (by omega)]
    have h1 := bit_bound w.val (2 * 2^j - 1)
    have h2 := bit_bound w.val (2 * 2^j)
    have h3 := bit_bound w.val (2^j - 1)
    have h4 := bit_bound w.val (2^j)
    omega

/-- A pair with prescribed sum is determined by its first bit. -/
abbrev admissibleFirst (s : ℕ) (b : Fin 2) : Prop := b.val ≤ s ∧ s ≤ b.val+1

/-- First bits at consecutive stages and at the stage whose parents meet
at the boundary of those two pairs. -/
abbrev Triple (s t : Fin 3) :=
  {x : Fin 2 × Fin 2 × Fin 2 //
    admissibleFirst s.val x.1 ∧ admissibleFirst t.val x.2.1 ∧
    admissibleFirst (s.val - x.1.val + x.2.1.val) x.2.2}

theorem triple_card (s t : Fin 3) : Fintype.card (Triple s t) ≤ 6 := by
  fin_cases s <;> fin_cases t <;> decide +kernel

#print axioms balanced_iff_pairs
#print axioms dyadic_parents_equal
#print axioms triple_card

end InitialPermutable
