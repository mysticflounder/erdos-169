import Erdos169.Harmonic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The supremum over all progression-free sets of positive integers

The infinite sum and the supremum take values in the extended nonnegative
reals. The proof uses a finite real cap only in the case of a finite supremum.
-/

namespace Erdos169

open Finset
open scoped ENNReal

/-- The reciprocal sum over A, with positive support enforced in the
definition of the extremum below. -/
noncomputable def reciprocalSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, A.indicator (fun i => (i : ℝ≥0∞)⁻¹) n

/-- The quantity in Erdős problem 169, allowing infinite sets and infinite sums. -/
noncomputable def f (k : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Set ℕ) (_ : 0 ∉ A) (_ : Free k A), reciprocalSum A

/-- The real-valued mass convention assigns zero weight to zero. Erase it
before taking the sum in the extended reals, where zero has infinite inverse. -/
theorem ofReal_mass_le_f {k : ℕ} (S : Finset ℕ) (hs : Free k S) :
    ENNReal.ofReal (mass S) ≤ f k := by
  let T := S.erase 0
  have hzero : 0 ∉ T := notMem_erase _ _
  have ht : Free k T := by
    intro x d hd hall
    exact hs x d hd (fun i hi => (mem_erase.mp (hall i hi)).2)
  have he : mass S = mass T := by
    by_cases h : 0 ∈ S
    · simpa [mass, T] using (sum_erase_add S (fun i => (i : ℝ)⁻¹) h).symm
    · rw [show T = S from erase_eq_of_notMem h]
  refine le_iSup_of_le (T : Set ℕ) (le_iSup_of_le hzero (le_iSup_of_le ht ?_))
  unfold reciprocalSum
  refine le_trans ?_ (ENNReal.sum_le_tsum T)
  rw [he, mass, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have hip : 0 < i := Nat.pos_of_ne_zero (fun h => hzero (h ▸ hi))
  rw [Set.indicator_of_mem (show i ∈ (T : Set ℕ) from hi),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hip), ENNReal.ofReal_natCast]

/-- In the finite branch the supremum itself supplies a real cap. -/
theorem mass_le_f_toReal {k : ℕ} (h : f k ≠ ∞) (S : Finset ℕ) (hs : Free k S) :
    mass S ≤ (f k).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).mp (ofReal_mass_le_f S hs)

/-- Transfer a lower bound for every real cap to the full supremum. -/
theorem le_f_of_cap {k : ℕ} {b : ℝ}
    (hc : ∀ u : ℝ, (∀ S : Finset ℕ, Free k S → mass S ≤ u) → b ≤ u) :
    ENNReal.ofReal b ≤ f k := by
  by_cases h : f k = ∞
  · rw [h]
    exact le_top
  · exact (ENNReal.ofReal_le_iff_le_toReal h).mpr (hc _ (mass_le_f_toReal h))

end Erdos169
