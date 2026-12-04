import A297789

/-! Two explicit subsequential limits of the successive ratios in OEIS A297789.
The imported count at index n is the OEIS term at index n + 1. -/

namespace InitialPermutable

open Finset Filter
open scoped Topology

noncomputable section

/-- At length 2n+1, exchange positions n+1 and n+2 (numbering from zero). -/
private def exchange {n : ℕ} (hn : 2 ≤ n) (w : Word n) : Word n :=
  fun i => w (Equiv.swap ⟨n+1, by omega⟩ ⟨n+2, by omega⟩ i)

private theorem exchange_left {n : ℕ} (hn : 2 ≤ n) (w : Word n) :
    bit (exchange hn w) (n+1) = bit w (n+2) := by
  simp [bit, exchange, show n+1 < 2*n+1 by omega, show n+2 < 2*n+1 by omega]

private theorem exchange_right {n : ℕ} (hn : 2 ≤ n) (w : Word n) :
    bit (exchange hn w) (n+2) = bit w (n+1) := by
  simp [bit, exchange, show n+1 < 2*n+1 by omega, show n+2 < 2*n+1 by omega]

private theorem exchange_other {n i : ℕ} (hn : 2 ≤ n) (w : Word n)
    (hl : i ≠ n+1) (hr : i ≠ n+2) : bit (exchange hn w) i = bit w i := by
  unfold bit
  split
  · unfold exchange
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hl (congrArg Fin.val h))
      (fun h => hr (congrArg Fin.val h))]
  · rfl

/-- If the exchanged positions are siblings, this is an involution on valid words. -/
private def siblingPerm {n k : ℕ} (hn : 2 ≤ n) (hk : 2*k = n+2) : Equiv.Perm (Valid n) := by
  let f (w : Valid n) : Valid n := by
    refine ⟨exchange hn w.val, (exchange_other hn _ (by omega) (by omega)).trans w.property.1, ?_⟩
    intro l hl hln
    rw [exchange_other hn _ (i := l-1) (by omega) (by omega),
      exchange_other hn _ (i := l) (by omega) (by omega)]
    have h := w.property.2 l hl hln
    by_cases he : l = k
    · rw [show 2*l-1 = n+1 by omega, show 2*l = n+2 by omega] at h ⊢
      rw [exchange_left, exchange_right, add_comm]
      exact h
    · rw [exchange_other hn _ (by omega) (by omega), exchange_other hn _ (by omega) (by omega)]
      exact h
  have twice (w : Valid n) : f (f w) = w := by
    apply Subtype.ext
    funext i
    simp [f, exchange]
  exact ⟨f, f, twice, twice⟩

private def extensions {n : ℕ} (w : Valid n) : ℕ :=
  if (parents w (n+1)).val = 1 then 2 else 1

private theorem paired_count {n k j : ℕ} (hn : 2 ≤ n) (hk : 2*k = n+2)
    (hj : 2^j = n+2) : 2 * count (n+1) + 1 = 3 * count n := by
  classical
  let σ := siblingPerm hn hk
  have at_left (w : Valid n) : bit (σ w).val (n+1) = bit w.val (n+2) :=
    exchange_left hn w.val
  have fixed (w : Valid n) : bit (σ w).val n = bit w.val n :=
    exchange_other hn w.val (by omega) (by omega)
  have pointwise (w : Valid n) :
      extensions w + extensions (σ w) + (if w = constantWord n then 1 else 0) = 3 := by
    unfold extensions parents
    simp only [Nat.add_sub_cancel, fixed, at_left]
    by_cases hw : w = constantWord n
    · rw [show (if w = constantWord n then 1 else 0) = 1 by simp [hw]]
      subst w
      simp [constantWord, bit, show n < 2*n+1 by omega,
        show n+1 < 2*n+1 by omega, show n+2 < 2*n+1 by omega]
    · have unequal : bit w.val (n+1) ≠ bit w.val (n+2) := by
        intro h
        have hd := dyadic_parents_equal w j (by omega)
        rw [hj, show n+2-1=n+1 by omega] at hd
        exact hw ((constant_characterization (by omega) w).mp (hd.mp h))
      have := bit_bound w.val n
      have := bit_bound w.val (n+1)
      have := bit_bound w.val (n+2)
      simp only [hw, ite_false, add_zero]
      split <;> split <;> omega
  have total : (∑ w : Valid n, extensions w) = count (n+1) :=
    (extension_count (by omega : 1 ≤ n)).symm
  have permuted : (∑ w : Valid n, extensions (σ w)) = ∑ w : Valid n, extensions w :=
    Equiv.sum_comp σ extensions
  have h := Finset.sum_congr (s₁ := (univ : Finset (Valid n))) rfl (fun w _ => pointwise w)
  simp only [sum_add_distrib, permuted, total] at h
  simpa [two_mul, count, Nat.card_eq_fintype_card, mul_comm] using h

private theorem four_le_dyadic (j : ℕ) : 4 ≤ (2:ℕ)^(j+2) := by
  rw [pow_add]
  have := Nat.one_le_pow j 2 (by decide)
  omega

/-- For m = 2^(j+2), twice a(m) plus one equals three times a(m-1). -/
theorem dyadic_predecessor (j : ℕ) :
    2 * originalCount (2^(j+2)-1) + 1 = 3 * originalCount (2^(j+2)-2) := by
  simp only [original_eq]
  have hm := four_le_dyadic j
  have h := paired_count (n := 2^(j+2)-2) (k := 2^(j+1)) (j := j+2)
    (by omega) (by rw [pow_succ (2:ℕ) (j+1)] at hm ⊢; omega) (by omega)
  rwa [show 2^(j+2)-2+1 = 2^(j+2)-1 by omega] at h

private theorem denom_tendsto {d : ℕ → ℕ} (hd : ∀ j, 2^(j+1)-1 ≤ d j) :
    Tendsto (fun j => (count (d j) : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  obtain ⟨N, hx⟩ := exists_nat_ge x
  filter_upwards [eventually_ge_atTop N] with j hj
  have hp : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hm := count_mono_from_one (n := 2^(j+1)-1) (m := d j)
    (by rw [pow_succ]; omega) (hd j)
  have hl := dyadic_count_unbounded j
  exact hx.trans (by exact_mod_cast (show N ≤ count (d j) by omega))

/-- Adjacent ratios immediately before and after powers of two tend to 3/2 and 2. -/
theorem dyadic_ratio_limits :
    Tendsto (fun j : ℕ => ratios originalCount (2^(j+2)-2)) atTop (𝓝 (3/2 : ℝ)) ∧
    Tendsto (fun j : ℕ => ratios originalCount (2^(j+2)-1)) atTop (𝓝 (2 : ℝ)) := by
  rw [show originalCount = count from funext original_eq]
  constructor
  · let d (j : ℕ) := 2^(j+2)-2
    have hc := denom_tendsto (d := d) (fun j => by
      dsimp [d]; rw [pow_succ (2:ℕ) (j+1)]; have := pow_pos (show 0<(2:ℕ) by decide) (j+1); omega)
    have he (j : ℕ) : ratios count (d j) = (3 - (count (d j) : ℝ)⁻¹)/2 := by
      have hm := four_le_dyadic j
      have hd : d j + 1 = 2^(j+2)-1 := by dsimp [d]; omega
      have h := dyadic_predecessor j
      simp only [original_eq, ← hd] at h
      have hr : 2*(count (d j+1):ℝ) + 1 = 3*(count (d j):ℝ) := by exact_mod_cast h
      have hp : (0:ℝ) < (count (d j):ℝ) := by exact_mod_cast count_pos _
      unfold ratios
      field_simp
      linarith
    change Tendsto (fun j => ratios count (d j)) atTop _
    simp_rw [he]
    simpa only [Function.comp_apply, sub_zero] using ((tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp hc)).div_const 2 :
      Tendsto (fun j => ((3:ℝ) - (count (d j):ℝ)⁻¹)/2) atTop (𝓝 ((3-0)/2)))
  · let d (j : ℕ) := 2^(j+2)-1
    have hc := denom_tendsto (d := d) (fun j => by
      dsimp [d]; rw [pow_succ (2:ℕ) (j+1)]; omega)
    have he (j : ℕ) : ratios count (d j) = 2 - (count (d j):ℝ)⁻¹ := by
      have hm := four_le_dyadic j
      have hd : d j+1 = 2^(j+2) := by dsimp [d]; omega
      have h : count (d j+1)+1 = 2*count (d j) := by rw [hd]; exact dyadic_double (j+1)
      have hr : (count (d j+1):ℝ)+1 = 2*(count (d j):ℝ) := by exact_mod_cast h
      have hp : (0:ℝ) < (count (d j):ℝ) := by exact_mod_cast count_pos _
      unfold ratios
      field_simp
      linarith
    change Tendsto (fun j => ratios count (d j)) atTop _
    simp_rw [he]
    simpa only [Function.comp_apply, sub_zero] using (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hc) :
      Tendsto (fun j => (2:ℝ) - (count (d j):ℝ)⁻¹) atTop (𝓝 (2-0)))

private theorem dyadic_cofinal (s : ℕ) : Tendsto (fun j : ℕ => 2^(j+2)-s) atTop atTop := by
  have hpow : Tendsto (fun j : ℕ => (2:ℕ)^(j+2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp (tendsto_add_atTop_nat 2)
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [hpow.eventually_ge_atTop (N+s)] with j hj
  omega

/-- A second proof of ratio nonconvergence, using only the two adjacent dyadic steps. -/
theorem no_ratio_limit_by_dyadic_steps :
    ¬ ∃ L : ℝ, Tendsto (ratios originalCount) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hbefore : (3/2:ℝ) = L := tendsto_nhds_unique dyadic_ratio_limits.1 (hL.comp (dyadic_cofinal 2))
  have hafter : (2:ℝ) = L := tendsto_nhds_unique dyadic_ratio_limits.2 (hL.comp (dyadic_cofinal 1))
  linarith

/-- Every word has at most two extensions, and the dyadic successor ratios attain
this upper bound in the limit. -/
theorem ratio_limsup : limsup (ratios originalCount) atTop = 2 := by
  have upper : ∀ᶠ n : ℕ in atTop, ratios originalCount n ≤ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : count (n+1) ≤ 2 * count n := by
      rw [extension_count hn]
      calc
        _ ≤ ∑ _ : Valid n, 2 := sum_le_sum fun _ _ => by split <;> decide
        _ = _ := by simp [count, Nat.card_eq_fintype_card, mul_comm]
    simp only [ratios, original_eq]
    apply (div_le_iff₀ (by exact_mod_cast count_pos n : 0 < (count n : ℝ))).mpr
    exact_mod_cast h
  have lower (n : ℕ) : 0 ≤ ratios originalCount n := by unfold ratios; positivity
  apply le_antisymm (limsup_le_of_le (isCoboundedUnder_le_of_le _ lower) upper)
  apply le_limsup_of_le (show atTop.IsBoundedUnder (· ≤ ·) (ratios originalCount) from ⟨2, upper⟩)
  intro b hb
  exact le_of_tendsto dyadic_ratio_limits.2 ((dyadic_cofinal 1).eventually hb)


end
end InitialPermutable
