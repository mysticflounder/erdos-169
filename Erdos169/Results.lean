import Erdos169.Threshold
import Erdos169.Loss
import Erdos169.Quartic
import Erdos169.Supremum
import Erdos169.FourthRoot
import Erdos169.Limit

/-!
# Harmonic bounds and whole-block deletion for Erdős problem 169

All endpoints here are unconditional given the indicated parameter bounds.
The supremum f includes infinite sets. The limiting assertion is a lower
bound for a liminf and leaves the divergence question open.
-/

namespace Erdos169
open Filter
open scoped ENNReal

/-- Lemma 1, with the stronger sufficient hypothesis k ≥ 4G⁴. -/
theorem lemma_one {G k : ℕ} (hG : 2 ≤ G) (hk : 4 * G ^ 4 ≤ k) :
    Universal G k (modulus G) := by
  have := Nat.le_self_pow (n := 4) (by decide) G
  exact safe_universal hG (by omega) (powers_modulus hG) (quartic_safe hG hk)

/-- Either construction supplies the weighted deletion estimate. -/
theorem retains_of_length {G k : ℕ} (hG : 2 ≤ G)
    (hk : min (4 * G ^ 4) (1024 * G ^ 2) ≤ k) : Retains G k := by
  rcases min_le_iff.mp hk with h | h
  · obtain ⟨R, B, hR, _, hb, good⟩ := quartic_good hG h
    exact retains_of_good hG hR hb good
  · obtain ⟨R, B, hR, _, hb, good⟩ := quadratic_good hG h
    exact retains_of_good hG hR hb good

/-- Theorem 1 with the smaller of the quartic and quadratic thresholds. -/
theorem harmonic_bound {G k r : ℕ} (hG : 2 ≤ G) (hr : 2 ≤ r)
    (hk : min (4 * G ^ 4) (1024 * G ^ 2) ≤ k) :
    ENNReal.ofReal ((Real.log (↑(W r k - 1 : ℕ) : ℝ) - 1) /
      ((r : ℝ) - 1 + 2 / (G : ℝ))) ≤ f k := by
  have h2 := Nat.le_self_pow (n := 2) (by decide) G
  have h4 := Nat.le_self_pow (n := 4) (by decide) G
  have hlen : 2 * G < k := by omega
  exact le_f_of_cap fun _ hf =>
    harmonic_at_vdw hG hlen hr (isVDW_W r k) (retains_of_length hG hk) hf

/-- The finite statement in the manuscript, including all r ≥ 2. -/
theorem theorem_one {G k r : ℕ} (hG : 2 ≤ G) (hr : 2 ≤ r) (hk : 16 * G ^ 4 ≤ k) :
    ENNReal.ofReal ((Real.log (↑(W r k - 1 : ℕ) : ℝ) - 1) /
      ((r : ℝ) - 1 + 2 / (G : ℝ))) ≤ f k :=
  harmonic_bound hG hr (by omega)

/-- Corollary 2, finite part. -/
theorem corollary_two {k : ℕ} (hk : 256 ≤ k) :
    ENNReal.ofReal ((Real.log (↑(W 2 k - 1 : ℕ) : ℝ) - 1) /
      (1 + 6 / ((k : ℝ) ^ ((1 : ℝ) / 4)))) ≤ f k := by
  by_cases h : f k = ∞
  · rw [h]
    exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal h).mpr
  apply fourth_root_of_finite hk ENNReal.toReal_nonneg
  intro G hG hkG
  have hh := (ENNReal.ofReal_le_iff_le_toReal h).mp (theorem_one hG (le_refl 2) hkG)
  norm_num at hh
  exact hh

/-- A real comparison sequence for the lower-limit argument. At infinite
values of f the nonnegative part of the numerator bounds all finite targets. -/
private noncomputable def comparison (r k : ℕ) : ℝ :=
  if f k = ∞ then max 0 (Real.log (↑(W r k - 1 : ℕ) : ℝ) - 1) else (f k).toReal

private theorem comparison_le (r k : ℕ) : ENNReal.ofReal (comparison r k) ≤ f k := by
  unfold comparison
  split
  · next h => rw [h]; exact le_top
  · exact ENNReal.ofReal_toReal_le

private theorem comparison_bound {r : ℕ} (hr : 2 ≤ r) (G k : ℕ) (hG : 2 ≤ G)
    (hk : 16 * G ^ 4 ≤ k) :
    (Real.log (↑(W r k - 1 : ℕ) : ℝ) - 1) / ((r : ℝ) - 1 + 2 / (G : ℝ)) ≤
      comparison r k := by
  unfold comparison
  split
  · have hrr : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hd : 1 ≤ (r : ℝ) - 1 + 2 / (G : ℝ) := by
      linarith [show 0 ≤ 2 / (G : ℝ) by positivity]
    apply (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hd)
  · next h => exact (ENNReal.ofReal_le_iff_le_toReal h).mp (theorem_one hG hr hk)

/-- Fixed-colour lower limit for the full extended-real supremum. -/
theorem multicolour_liminf {r : ℕ} (hr : 2 ≤ r) :
    ENNReal.ofReal (1 / ((r : ℝ) - 1)) ≤
      liminf (fun k => f k / ENNReal.ofReal (Real.log (W r k))) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  have hat : a ≠ ∞ := (ha.trans_le le_top).ne
  have he := liminf_of_finite hr (fun k _ => isVDW_W r k) (comparison_bound hr)
    a.toReal ((ENNReal.lt_ofReal_iff_toReal_lt hat).mp ha)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [he, eventually_ge_atTop 2] with k hk hk2
  have hW : 1 < W r k := hk2.trans (le_W (by omega : 0 < r) k)
  have hlog : 0 < Real.log (W r k) := Real.log_pos (by exact_mod_cast hW)
  have hle := ENNReal.ofReal_le_ofReal hk
  rw [ENNReal.ofReal_toReal hat, ENNReal.ofReal_div_of_pos hlog] at hle
  exact hle.trans (ENNReal.div_le_div_right (comparison_le r k) _)

theorem two_colour_liminf :
    1 ≤ liminf (fun k => f k / ENNReal.ofReal (Real.log (W 2 k))) atTop := by
  have h := multicolour_liminf (le_refl 2)
  norm_num at h
  exact h

end Erdos169
