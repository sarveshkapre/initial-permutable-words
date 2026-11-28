module

public import A297789Counting

@[expose] public section

namespace InitialPermutable

open Finset

noncomputable section

def unusedStage {t : ℕ} (i : Fin t) (j : Fin 3) : ℕ :=
  4*t + 4*i.val + 1 + (if j.val = 2 then 3 else j.val)

private theorem stage_cover {t k : ℕ} (hkt : k ≤ 8*t) :
    k ≤ 2*t ∨
    (∃ i : Fin t, k = firstStage i ∨ k = firstStage i + 1 ∨ k = lastStage t i) ∨
    ∃ i : Fin t, ∃ j : Fin 3, k = unusedStage i j := by
  by_cases hsmall : k ≤ 2*t
  · exact Or.inl hsmall
  right
  by_cases hmiddle : k ≤ 4*t
  · left
    let d := k-(2*t+1)
    let i : Fin t := ⟨d/2, by dsimp [d]; omega⟩
    refine ⟨i, ?_⟩
    unfold firstStage
    dsimp [i,d]
    omega
  · let d := k-(4*t+1)
    let i : Fin t := ⟨d/4, by dsimp [d]; omega⟩
    by_cases hr : d%4 = 2
    · left
      refine ⟨i, Or.inr (Or.inr ?_)⟩
      unfold lastStage firstStage
      dsimp [i,d] at *
      omega
    · right
      let j : Fin 3 := ⟨if d%4=3 then 2 else d%4, by split <;> omega⟩
      refine ⟨i,j,?_⟩
      unfold unusedStage
      dsimp [i,j]
      split_ifs <;> omega

def early (t : ℕ) : Valid (8*t) → Valid (2*t) := restrict (by omega)

abbrev Fiber {t : ℕ} (u : Valid (2*t)) := {w : Valid (8*t) // early t w = u}

abbrev Codes {t : ℕ} (u : Valid (2*t)) :=
  (Fin t → Fin 3 → Fin 2) × (∀ i : Fin t, Triple (parents u (firstStage i))
    (parents u (firstStage i+1)))

def pack {t : ℕ} {u : Valid (2*t)} (w : Fiber u) : Codes u := by
  refine ⟨fun i j => first w.val (unusedStage i j), fun i => ?_⟩
  let k := firstStage i
  have hk : 1 ≤ k := by unfold k firstStage; omega
  have ht : 2*k+1 ≤ 8*t := by
    have := i.isLt
    unfold k firstStage
    omega
  have hp : parents u k = parents w.val k := by
    have h := parents_restrict (m := 2*t) (by omega) w.val k (by
      have := i.isLt
      unfold k firstStage
      omega)
    change parents (early t w.val) k = parents w.val k at h
    rwa [w.property] at h
  have hq : parents u (k+1) = parents w.val (k+1) := by
    have h := parents_restrict (m := 2*t) (by omega) w.val (k+1) (by
      have := i.isLt
      unfold k firstStage
      omega)
    change parents (early t w.val) (k+1) = parents w.val (k+1) at h
    rwa [w.property] at h
  refine ⟨(first w.val k, first w.val (k+1), first w.val (2*k+1)), ?_⟩
  change admissibleFirst (parents u k).val _ ∧ admissibleFirst (parents u (k+1)).val _ ∧ _
  rw [hp,hq]
  exact (tripleFromWord w.val hk ht).property

theorem pack_injective {t : ℕ} (u : Valid (2*t)) : Function.Injective (@pack t u) := by
  intro v w he
  apply Subtype.ext
  apply pairs_determine_word
  intro k hk hkt
  have hv : early t v.val = early t w.val := v.property.trans w.property.symm
  rcases stage_cover hkt with h | ⟨i,rfl | rfl | rfl⟩ | ⟨i,j,rfl⟩
  · have hf := congrArg (fun x => first x k) hv
    change first (restrict (m := 2*t) _ v.val) k = first (restrict (m := 2*t) _ w.val) k at hf
    rw [first_restrict _ _ _ h, first_restrict _ _ _ h] at hf
    exact congrArg Fin.val hf
  · exact congrArg (fun d : Codes u => (d.2 i).val.1.val) he
  · exact congrArg (fun d : Codes u => (d.2 i).val.2.1.val) he
  · exact congrArg (fun d : Codes u => (d.2 i).val.2.2.val) he
  · exact congrArg (fun d : Codes u => (d.1 i j).val) he

theorem upper_bound (t : ℕ) : count (8*t) ≤ 192^t := by
  classical
  have hf (u : Valid (2*t)) : Fintype.card (Fiber u) ≤ (2^3 * 6)^t := by
    calc
      _ ≤ Fintype.card (Codes u) :=
        Fintype.card_le_of_injective _ (pack_injective u)
      _ = (2^3)^t * ∏ i : Fin t,
          Fintype.card (Triple (parents u (firstStage i)) (parents u (firstStage i+1))) := by
        simp only [Codes, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ]
      _ ≤ (2^3)^t * ∏ i : Fin t, 6 := by
        gcongr
        exact triple_card _ _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv (early t))
  rw [Fintype.card_sigma] at he
  rw [count, Nat.card_eq_fintype_card, ← he]
  calc
    _ ≤ ∑ u : Valid (2*t), (2^3*6)^t := Finset.sum_le_sum fun u _ => hf u
    _ ≤ 2^(2*t) * (2^3*6)^t := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact Nat.mul_le_mul_right _ (count_le_two_pow (2*t))
    _ = _ := by rw [pow_mul, ← mul_pow]; norm_num

#print axioms upper_bound

end
end InitialPermutable
