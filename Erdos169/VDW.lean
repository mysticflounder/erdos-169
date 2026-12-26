import Erdos169.Harmonic
import Mathlib.Combinatorics.HalesJewett

/-!
# The finite van der Waerden number

Colour a word on the alphabet Fin k by the colour of its coordinate sum.
A combinatorial line maps to an arithmetic progression whose step is the
number of variable coordinates. All sums have a common finite upper bound
depending only on the cube dimension and k.
-/

namespace Erdos169

open Finset

/-- The first length at which r colours force a monochromatic k-AP. -/
noncomputable def W (r k : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ c : ℕ → Fin r, ¬ ColourFree k n c}

/-- Finite van der Waerden directly from the finite Hales–Jewett theorem. -/
theorem isVDW_W (r k : ℕ) : IsVDW r k (W r k) := by
  classical
  refine ⟨Nat.sInf_mem ?_, fun _ h => Nat.sInf_le h⟩
  obtain ⟨ι, fin, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let height (v : ι → Fin k) := ∑ j, (v j).val
  have hbound (v : ι → Fin k) : height v ≤ Fintype.card ι * k := by
    simpa only [card_univ, smul_eq_mul] using
      sum_le_card_nsmul univ (fun j => (v j).val) k (fun j _ => (v j).isLt.le)
  refine ⟨Fintype.card ι * k + 1, ?_⟩
  intro c hc
  obtain ⟨l, b, hb⟩ := hj (fun v => c (height v))
  let fixed (j : ι) := ((l.idxFun j).map Fin.val).getD 0
  let variableCount (j : ι) : ℕ := if l.idxFun j = none then 1 else 0
  have hd : 0 < ∑ j, variableCount j := by
    obtain ⟨j, h⟩ := l.proper
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, mem_univ j, by simp [variableCount, h]⟩
  have he (i : Fin k) :
      height (l i) = (∑ j, fixed j) + i.val * ∑ j, variableCount j := by
    unfold height
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases h : l.idxFun j <;> simp [fixed, variableCount, h]
  apply hc b (∑ j, fixed j) _ hd
  intro i hi
  rw [← he ⟨i, hi⟩]
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound _)), hb _⟩

/-- The trivial growth bound suffices for normalising by log W. -/
theorem le_W {r : ℕ} (hr : 0 < r) (k : ℕ) : k ≤ W r k :=
  (isVDW_W r k).length_le hr

end Erdos169
