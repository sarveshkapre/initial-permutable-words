module

public import A297789Extension
public import A297789Growth

@[expose] public section

namespace InitialPermutable

open Finset Filter
open scoped Topology

noncomputable section

def constantWord (n : ℕ) : Valid n := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · simp [bit]
  · intro k hk hn
    simp [bit, show 2*k-1 < 2*n+1 by omega, show 2*k < 2*n+1 by omega,
      show k-1 < 2*n+1 by omega, show k < 2*n+1 by omega]

theorem count_pos (n : ℕ) : 0 < count n := by
  rw [count, Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨constantWord n⟩

theorem count_one_lower : 2 ≤ count 1 := by
  let f (b : Fin 2) : Valid 1 := by
    refine ⟨fun i => if i.val = 1 then b else 1, ?_, ?_⟩
    · simp [bit]
    · intro k hk hn
      have he : k=1 := by omega
      subst k
      simp [bit, Nat.add_comm]
  rw [count, Nat.card_eq_fintype_card, ← Fintype.card_fin 2]
  apply Fintype.card_le_of_injective f
  intro a b h
  have he := congrArg (fun w : Valid 1 => w.val ⟨1,by decide⟩) h
  exact he

private theorem admissible_card (s : Fin 3) :
    Fintype.card {b : Fin 2 // admissibleFirst s.val b} = if s.val=1 then 2 else 1 := by
  fin_cases s <;> decide +kernel

theorem extension_count {n : ℕ} (hn : 1 ≤ n) :
    count (n+1) = ∑ w : Valid n, if (parents w (n+1)).val=1 then 2 else 1 := by
  rw [count, Nat.card_eq_fintype_card, Fintype.card_congr (extension_equiv hn),
    Fintype.card_sigma]
  exact sum_congr rfl fun w _ => admissible_card (parents w (n+1))

private theorem count_mono_from_one {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    count n ≤ count m := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    apply ih.trans
    have hs : (∑ _w : Valid m, 1) = count m := by
      simp [count, Nat.card_eq_fintype_card]
    rw [extension_count (hn.trans hm), ← hs]
    exact Finset.sum_le_sum fun w _ => by split <;> decide

private theorem constant_characterization {n : ℕ} (hn : 1 ≤ n) (w : Valid n) :
    bit w.val 0 = bit w.val 1 ↔ w = constantWord n := by
  constructor
  · intro he
    apply Subtype.ext
    apply ext_of_bits
    intro i hi
    rw [constant_if_first_equal w he i hi]
    simp [constantWord, bit, hi]
  · rintro rfl
    simp [constantWord, bit, show 1 < 2*n+1 by omega]

theorem dyadic_double (j : ℕ) :
    count (2^(j+1)) + 1 = 2 * count (2^(j+1)-1) := by
  let n := 2^(j+1)-1
  have hp : 2 ≤ 2^(j+1) := by
    rw [pow_succ]
    have h : 0 < (2:ℕ)^j := pow_pos (by decide) _
    omega
  have hn : 1 ≤ n := by unfold n; omega
  have hn' : n+1 = 2^(j+1) := by unfold n; omega
  have hc (w : Valid n) :
      (parents w (n+1)).val ≠ 1 ↔ w = constantWord n := by
    classical
    rw [← constant_characterization hn]
    have h := dyadic_parents_equal w (j+1) (by unfold n; omega)
    rw [← hn'] at h
    have hb1 := bit_bound w.val (n+1-1)
    have hb2 := bit_bound w.val (n+1)
    change bit w.val (n+1-1) + bit w.val (n+1) ≠ 1 ↔ _
    omega
  classical
  rw [← hn', extension_count hn, count, Nat.card_eq_fintype_card]
  have h (w : Valid n) : (if (parents w (n+1)).val=1 then 2 else 1) +
      (if w = constantWord n then 1 else 0) = 2 := by
    by_cases he : w = constantWord n
    · have hp : (parents w (n+1)).val ≠ 1 := (hc w).mpr he
      simp only [hp, ite_false]
      simp [he]
    · have h1 : (parents w (n+1)).val = 1 := by by_contra h'; exact he ((hc w).mp h')
      simp [he,h1]
  have hs : (∑ w : Valid n, if w = constantWord n then 1 else 0) = 1 := by simp
  calc
    _ = ∑ w : Valid n, ((if (parents w (n+1)).val=1 then 2 else 1) +
          (if w = constantWord n then 1 else 0)) := by rw [sum_add_distrib, hs]
    _ = ∑ _w : Valid n, 2 := sum_congr rfl fun w _ => h w
    _ = _ := by simp [sum_const, mul_comm]

private theorem dyadic_count_unbounded (j : ℕ) : j+2 ≤ count (2^(j+1)-1) := by
  induction j with
  | zero => exact count_one_lower
  | succ j ih =>
    change (j+1)+2 ≤ count (2^(j+2)-1)
    have hd := dyadic_double j
    have hpos : 0 < (2:ℕ)^(j+1) := pow_pos (by decide) _
    have hmono := count_mono_from_one (n := 2^(j+1)) (m := 2^(j+2)-1)
      (by omega) (by rw [show j+2 = (j+1)+1 by omega, pow_succ]; omega)
    omega

theorem dyadic_subsequence : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    Tendsto (ratios count ∘ f) atTop (𝓝 2) := by
  let f (j : ℕ) := 2^(j+1)-1
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    have hg : Tendsto (fun j : ℕ => 2^(j+1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [hg.eventually_ge_atTop (N+1)] with j hj
    unfold f
    omega
  have hc : Tendsto (fun j => (count (f j) : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    obtain ⟨M,hM⟩ := exists_nat_ge N
    filter_upwards [eventually_ge_atTop M] with j hj
    have hcast : (M : ℝ) ≤ (count (f j) : ℝ) := by
      exact_mod_cast (hj.trans ((Nat.le_add_right j 2).trans (dyadic_count_unbounded j)))
    exact hM.trans hcast
  have hi := tendsto_inv_atTop_zero.comp hc
  have he (j : ℕ) : (ratios count ∘ f) j = 2 - (count (f j) : ℝ)⁻¹ := by
    have hj : f j + 1 = 2^(j+1) := by unfold f; have := pow_pos (show 0<(2:ℕ) by decide) (j+1); omega
    have hnat : count (f j+1)+1 = 2*count (f j) := by rw [hj]; exact dyadic_double j
    have hreal : (count (f j+1) : ℝ)+1 = 2*(count (f j) : ℝ) := by exact_mod_cast hnat
    have hp : (0:ℝ) < (count (f j) : ℝ) := by exact_mod_cast count_pos (f j)
    simp only [Function.comp_apply, ratios]
    field_simp
    linarith
  refine ⟨f,hf,?_⟩
  have heq : ratios count ∘ f = fun j => 2 - (count (f j) : ℝ)⁻¹ := funext he
  rw [heq]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hi :
    Tendsto (fun j => (2:ℝ) - (count (f j) : ℝ)⁻¹) atTop (𝓝 (2-0)))

#print axioms dyadic_subsequence

end
end InitialPermutable
