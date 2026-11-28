module

public import A297789Words

@[expose] public section

namespace InitialPermutable

open Finset

noncomputable section

instance validFintype (n : ℕ) : Fintype (Valid n) := Fintype.ofFinite _

def first {n : ℕ} (w : Valid n) (k : ℕ) : Fin 2 :=
  ⟨bit w.val (2*k-1), by have := bit_bound w.val (2*k-1); omega⟩

def parents {n : ℕ} (w : Valid n) (k : ℕ) : Fin 3 :=
  ⟨bit w.val (k-1) + bit w.val k, by
    have := bit_bound w.val (k-1)
    have := bit_bound w.val k
    omega⟩

theorem first_admissible {n : ℕ} (w : Valid n) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    admissibleFirst (parents w k).val (first w k) := by
  have hs := w.property.2 k hk hkn
  have hb := bit_bound w.val (2*k)
  unfold admissibleFirst first parents
  dsimp
  omega

def restrictWord {m n : ℕ} (hm : m ≤ n) (w : Word n) : Word m :=
  fun i => w ⟨i.val, by have := i.isLt; omega⟩

theorem bit_restrictWord {m n : ℕ} (hm : m ≤ n) (w : Word n) {i : ℕ}
    (hi : i < 2*m+1) : bit (restrictWord hm w) i = bit w i := by
  have hi' : i < 2*n+1 := by omega
  simp [bit, hi, hi', restrictWord]

def restrict {m n : ℕ} (hm : m ≤ n) (w : Valid n) : Valid m := by
  refine ⟨restrictWord hm w.val, ?_, ?_⟩
  · rw [bit_restrictWord hm w.val (by omega)]
    exact w.property.1
  · intro k hk hkm
    rw [bit_restrictWord hm w.val (show 2*k-1 < 2*m+1 by omega),
      bit_restrictWord hm w.val (show 2*k < 2*m+1 by omega),
      bit_restrictWord hm w.val (show k-1 < 2*m+1 by omega),
      bit_restrictWord hm w.val (show k < 2*m+1 by omega)]
    exact w.property.2 k hk (by omega)

theorem parents_restrict {m n : ℕ} (hm : m ≤ n) (w : Valid n) (k : ℕ)
    (hk : k ≤ 2*m) : parents (restrict hm w) k = parents w k := by
  apply Fin.ext
  unfold parents restrict
  dsimp
  rw [bit_restrictWord hm w.val (show k-1 < 2*m+1 by omega),
    bit_restrictWord hm w.val (show k < 2*m+1 by omega)]

theorem first_restrict {m n : ℕ} (hm : m ≤ n) (w : Valid n) (k : ℕ)
    (hk : k ≤ m) : first (restrict hm w) k = first w k := by
  apply Fin.ext
  exact bit_restrictWord hm w.val (show 2*k-1 < 2*m+1 by omega)

theorem count_le_two_pow (n : ℕ) : Fintype.card (Valid n) ≤ 2^n := by
  let f : Valid n → (Fin n → Fin 2) := fun w i => first w (i.val+1)
  have hf : Function.Injective f := by
    intro v w he
    apply pairs_determine_word
    intro k hk hkn
    have hh := congrFun he ⟨k-1, by omega⟩
    change first v (k-1+1) = first w (k-1+1) at hh
    rw [show k-1+1=k by omega] at hh
    exact congrArg Fin.val hh
  simpa using Fintype.card_le_of_injective f hf

def firstStage {t : ℕ} (i : Fin t) : ℕ := 2*t+2*i.val+1
def lastStage (t : ℕ) (i : Fin t) : ℕ := 2*firstStage i+1

def tripleFromWord {n k : ℕ} (w : Valid n) (hk : 1 ≤ k) (hn : 2*k+1 ≤ n) :
    Triple (parents w k) (parents w (k+1)) := by
  refine ⟨(first w k, first w (k+1), first w (2*k+1)), ?_, ?_, ?_⟩
  · exact first_admissible w hk (by omega)
  · exact first_admissible w (by omega) (by omega)
  · have hp := first_admissible w (show 1 ≤ 2*k+1 by omega) hn
    have hpar : (parents w (2*k+1)).val =
        (parents w k).val - (first w k).val + (first w (k+1)).val := by
      have hs := w.property.2 k hk (by omega)
      unfold parents first
      dsimp
      rw [show 2*(k+1)-1=2*k+1 by omega]
      omega
    rwa [hpar] at hp

end
end InitialPermutable
