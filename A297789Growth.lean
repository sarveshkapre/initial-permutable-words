module

public import Mathlib

@[expose] public section

namespace InitialPermutable

open Filter
open scoped Topology

noncomputable def ratios (b : ℕ → ℕ) (n : ℕ) : ℝ := (b (n+1) : ℝ) / (b n : ℝ)

/-- A subsequential ratio of two and a strict growth gap along multiples
of eight are incompatible with convergence of the ratios. -/
theorem no_ratio_limit_of_growth_gap (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hsub : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      Tendsto (ratios b ∘ f) atTop (𝓝 2))
    (hbound : ∀ t, b (8*t) ≤ 192^t) :
    ¬ ∃ L : ℝ, Tendsto (ratios b) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  obtain ⟨f,hf,hf'⟩ := hsub
  have he : L = 2 := tendsto_nhds_unique (hL.comp hf) hf'
  subst L
  let q : ℝ := 199/100
  have hq0 : 0 ≤ q := by norm_num [q]
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hL).1 q (by norm_num [q]))
  have hstep (n : ℕ) (hn : N ≤ n) : q * (b n : ℝ) ≤ (b (n+1) : ℝ) := by
    have hn' : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hpos n
    exact (lt_div_iff₀ hn').mp (hN n hn) |>.le
  have hiter (d : ℕ) : q^d ≤ (b (8*N+d) : ℝ) := by
    induction d with
    | zero =>
      rw [pow_zero]
      have hp : 1 ≤ b (8*N+0) := by have := hpos (8*N+0); omega
      exact_mod_cast hp
    | succ d ih =>
      rw [pow_succ, mul_comm (q^d) q]
      exact (mul_le_mul_of_nonneg_left ih hq0).trans (hstep (8*N+d) (by omega))
  have hq : (1 : ℝ) < q^8/192 := by norm_num [q]
  have hcontra (t : ℕ) : (q^8/192)^t ≤ (192 : ℝ)^N := by
    have hb : (b (8*(N+t)) : ℝ) ≤ (192 : ℝ)^(N+t) := by
      exact_mod_cast hbound (N+t)
    rw [mul_add, pow_add] at hb
    have hi := (hiter (8*t)).trans hb
    rw [pow_mul] at hi
    rw [div_pow]
    exact (div_le_iff₀ (by positivity)).mpr hi
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨t,ht'⟩ := eventually_atTop.mp (ht.eventually_gt_atTop ((192 : ℝ)^N))
  exact (not_lt_of_ge (hcontra t)) (ht' t le_rfl)

#print axioms no_ratio_limit_of_growth_gap

end InitialPermutable
