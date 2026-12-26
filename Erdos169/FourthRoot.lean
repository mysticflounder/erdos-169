import Erdos169.VDW
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The explicit two-colour estimate of Corollary 2 -/

namespace Erdos169

/-- Rounding down half the fourth root gives an admissible integer G
and increases the denominator correction by at most a factor 3/2. -/
private theorem fourth_root_parameter {k : ℕ} (hk : 256 ≤ k) :
    ∃ G : ℕ, 2 ≤ G ∧ 16 * G ^ 4 ≤ k ∧
      2 / (G : ℝ) ≤ 6 / ((k : ℝ) ^ ((1 : ℝ) / 4)) := by
  let x := (k : ℝ) ^ ((1 : ℝ) / 4)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx4 : x ^ 4 = k := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hx : 4 ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hx0
    rw [hx4]
    norm_num
    exact_mod_cast hk
  let G := ⌊x / 2⌋₊
  have hG : 2 ≤ G := Nat.le_floor (by push_cast; linarith)
  have hg : (2 : ℝ) ≤ G := by exact_mod_cast hG
  have hlo : (G : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have hhi : x / 2 < (G : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨G, hG, ?_, ?_⟩
  · have hpow : (16 : ℝ) * G ^ 4 ≤ k := by
      calc
        _ = (2 * (G : ℝ)) ^ 4 := by ring
        _ ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = _ := hx4
    exact_mod_cast hpow
  · change 2 / (G : ℝ) ≤ 6 / x
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith

/-- The finite two-colour corollary for any nonnegative cap satisfying
the parameterized lower bound. -/
theorem fourth_root_of_finite {k : ℕ} {f : ℝ} (hk : 256 ≤ k) (hf0 : 0 ≤ f)
    (hfin : ∀ G : ℕ, 2 ≤ G → 16 * G ^ 4 ≤ k →
      (Real.log (↑(W 2 k - 1 : ℕ) : ℝ) - 1) / (1 + 2 / (G : ℝ)) ≤ f) :
    (Real.log (↑(W 2 k - 1 : ℕ) : ℝ) - 1) / (1 + 6 / ((k : ℝ) ^ ((1 : ℝ) / 4))) ≤ f := by
  obtain ⟨G, hG, hfit, hcorr⟩ := fourth_root_parameter hk
  have hmain := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + 2 / (G : ℝ))).mp (hfin G hG hfit)
  apply (div_le_iff₀ (by positivity)).mpr
  exact hmain.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcorr) hf0)

end Erdos169
