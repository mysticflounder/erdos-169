import Erdos169.Translate
import Mathlib.Data.Nat.Sqrt

/-!
# A product estimate depending only on the progression length

Write s = ⌊√k⌋. At s ≥ 384 we use G = ⌊s/32⌋. Below that cutoff,
the quartic estimate with G = 5, 7, 10 or 12 covers the nontrivial cases.
The resulting relative loss is at most 64/s whenever s is positive.
-/

namespace Erdos169

private theorem rescale {G s a b c : ℕ} (hG : 5 ≤ G)
    (hcoef : (s - 64) * ((G - 3) * (2 * G)) ≤
      s * ((G - 3) * (2 * G - 1) - 2 * G))
    (h : ((G - 3) * (2 * G - 1) - 2 * G) * a * b ≤ (G - 3) * (2 * G) * c) :
    (s - 64) * a * b ≤ s * c := by
  have hp : 0 < (G - 3) * (2 * G) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = ((s - 64) * ((G - 3) * (2 * G))) * (a * b) := by ring
    _ ≤ _ := Nat.mul_le_mul_right (a * b) hcoef
    _ = s * (((G - 3) * (2 * G - 1) - 2 * G) * a * b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left s h
    _ = _ := by ring

private theorem coefficient {G s : ℕ} (hG : 12 ≤ G) (hs : s < 32 * (G + 1)) :
    (s - 64) * ((G - 3) * (2 * G)) ≤ s * ((G - 3) * (2 * G - 1) - 2 * G) := by
  rw [Nat.sub_mul, Nat.mul_sub (G - 3), Nat.mul_one, Nat.sub_sub, Nat.mul_sub]
  apply Nat.sub_le_sub_left
  refine (Nat.mul_le_mul_right _ hs.le).trans ?_
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hG
  rw [show 12 + g - 3 = g + 9 by omega]
  nlinarith

/-- Uniform product bound without an auxiliary parameter in the conclusion.
The periodic-pattern construction is needed only when ⌊√k⌋ ≥ 384. -/
theorem scale_of_patterns {k : ℕ}
    (hex : ∀ G : ℕ, 2 ≤ G → 1024 * G ^ 2 ≤ k →
      ∃ R : ℕ, ∃ B : Finset ℕ, 0 < R ∧ B ⊆ Finset.range R ∧
        3 * G * B.card ≤ R ∧ Good G k R B)
    (n m : ℕ) :
    (k.sqrt - 64) * rk k n * rk k m ≤ k.sqrt * rk k (n * m) := by
  by_cases h0 : k.sqrt ≤ 64
  · simp [Nat.sub_eq_zero_of_le h0]
  by_cases h5 : k.sqrt < 98
  · apply rescale (G := 5) (by decide) (by norm_num; omega)
    exact exact_scale_quartic (by decide) (Nat.le_sqrt.mp (show 50 ≤ k.sqrt by omega)) n m
  by_cases h7 : k.sqrt < 200
  · apply rescale (G := 7) (by decide) (by norm_num; omega)
    exact exact_scale_quartic (by decide) (Nat.le_sqrt.mp (show 98 ≤ k.sqrt by omega)) n m
  by_cases h10 : k.sqrt < 288
  · apply rescale (G := 10) (by decide) (by norm_num; omega)
    exact exact_scale_quartic (by decide) (Nat.le_sqrt.mp (show 200 ≤ k.sqrt by omega)) n m
  by_cases h12 : k.sqrt < 384
  · apply rescale (G := 12) (by decide) (by norm_num; omega)
    exact exact_scale_quartic (by decide) (Nat.le_sqrt.mp (show 288 ≤ k.sqrt by omega)) n m
  let G := k.sqrt / 32
  have hg : 12 ≤ G := by unfold G; omega
  have hsq : 1024 * G ^ 2 ≤ k := by
    have hs : 32 * G ≤ k.sqrt := Nat.mul_div_le _ _
    calc
      _ = (32 * G) ^ 2 := by ring
      _ ≤ _ := Nat.le_sqrt'.mp hs
  have hg' : 2 ≤ G := by omega
  obtain ⟨R, B, hR, _, hB, good⟩ := hex G hg' hsq
  have hk : 0 < k := lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) hsq
  apply rescale (G := G) (by omega) (coefficient hg (by unfold G; omega))
  exact exact_scale_of_product (by omega) (by omega)
    (fun _ _ hn => product_of_good hg' hk hR hB good hn) n m

end Erdos169
