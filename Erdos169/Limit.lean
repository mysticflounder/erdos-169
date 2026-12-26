import Erdos169.Harmonic

/-!
# Lower limit at a fixed number of colours

For each strict lower target a we first fix a radix parameter G. The
positive margin in the coefficient then absorbs both additive errors
once the forcing length is large. The eventual formulation allows the
ratio to be unbounded above.
-/

namespace Erdos169

open Filter

private theorem log_pred_loss {W : ℕ} (hW : 2 ≤ W) :
    Real.log (W : ℝ) - 2 ≤ Real.log (↑(W - 1 : ℕ) : ℝ) - 1 := by
  have hpos : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hp : (0 : ℝ) < ↑(W - 1 : ℕ) := by exact_mod_cast (show 0 < W - 1 by omega)
  have hw : (W : ℝ) ≤ 2 * ↑(W - 1 : ℕ) := by
    exact_mod_cast (show W ≤ 2 * (W - 1) by omega)
  have hlog := Real.log_le_log hpos hw
  rw [Real.log_mul (by norm_num) hp.ne'] at hlog
  linarith only [hlog, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private theorem coefficient_margin {a d : ℝ} (hd : 0 < d) (ha : a < 1 / d) :
    ∃ G : ℕ, 2 ≤ G ∧ 0 < 1 - a * (d + 2 / (G : ℝ)) := by
  have hε : 0 < 1 - a * d := sub_pos.mpr ((lt_div_iff₀ hd).mp ha)
  obtain ⟨G, hg⟩ := exists_nat_gt (max 2 ((a * 2) / (1 - a * d)))
  have hg₂ : (2 : ℝ) < G := lt_of_le_of_lt (le_max_left _ _) hg
  have hg₀ : (0 : ℝ) < G := by linarith
  have h₁ := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hg)
  have h₂ : a * (2 / (G : ℝ)) < 1 - a * d := by
    rw [← mul_div_assoc, div_lt_iff₀ hg₀]
    linarith only [h₁]
  refine ⟨G, by exact_mod_cast hg₂.le, ?_⟩
  linarith only [h₂]

/-- Fixed-r lower limit from the finite harmonic bound. In particular the
r = 2 conclusion says that every a < 1 eventually bounds the ratio below. -/
theorem liminf_of_finite {r : ℕ} {W : ℕ → ℕ} {f : ℕ → ℝ} (hr : 2 ≤ r)
    (hW : ∀ k : ℕ, 3 ≤ k → IsVDW r k (W k))
    (hfin : ∀ G k : ℕ, 2 ≤ G → 16 * G ^ 4 ≤ k →
      (Real.log (↑(W k - 1 : ℕ) : ℝ) - 1) / ((r : ℝ) - 1 + 2 / (G : ℝ)) ≤ f k) :
    ∀ a : ℝ, a < 1 / ((r : ℝ) - 1) →
      ∀ᶠ k in atTop, a ≤ f k / Real.log (W k) := by
  intro a ha
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < (r : ℝ) - 1 := by linarith
  obtain ⟨G, hG, hδ⟩ := coefficient_margin hd ha
  let D := (r : ℝ) - 1 + 2 / (G : ℝ)
  have hD : 0 < D := add_pos hd (by positivity)
  change 0 < 1 - a * D at hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 / (1 - a * D)))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 3,
    eventually_ge_atTop (16 * G ^ 4)] with k hk hk₃ hkG
  have hkW := (hW k hk₃).length_le (by omega)
  have hNW : (N : ℝ) ≤ W k := by exact_mod_cast hk.trans hkW
  have hlog : 2 / (1 - a * D) ≤ Real.log (W k) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hN.le.trans hNW)
  have hpos : 0 < Real.log (W k) := lt_of_lt_of_le (by positivity) hlog
  apply (le_div_iff₀ hpos).mpr
  refine le_trans ?_ (hfin G k hG hkG)
  apply (le_div_iff₀ hD).mpr
  refine le_trans ?_ (log_pred_loss (W := W k) (by omega))
  linarith only [(div_le_iff₀ hδ).mp hlog]

end Erdos169
