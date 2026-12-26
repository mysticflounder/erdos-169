import Erdos169.Pattern
import Erdos169.Product
import Mathlib.Data.Real.Basic

/-!
# Translating a periodic set of deleted cells

Use only translations that spare zero. For each fixed cell, at most |B|
translations delete it. Averaging works for any nonnegative weights.
-/

namespace Erdos169

open Finset

/-- Addition modulo R is injective on a subset of [0,R). -/
theorem deleting_shifts_le {R : ℕ} {T : Finset ℕ} (hT : T ⊆ range R)
    (B : Finset ℕ) (z : ℕ) :
    (T.filter (fun t => (z + t) % R ∈ B)).card ≤ B.card := by
  let F := T.filter (fun t => (z + t) % R ∈ B)
  have hi : Set.InjOn (fun t : ℕ => (z + t) % R) (F : Set ℕ) := by
    intro t ht u hu h
    have he : t ≡ u [MOD R] := Nat.ModEq.add_left_cancel' z h
    exact he.eq_of_lt_of_lt (mem_range.mp (hT (mem_filter.mp ht).1))
      (mem_range.mp (hT (mem_filter.mp hu).1))
  rw [← card_image_of_injOn hi]
  apply card_le_card
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp ht).2

/-- Choose one translate that protects zero and loses at most a 1/(2G)
fraction of the total weight. -/
theorem weighted_avoid {G R : ℕ} {B : Finset ℕ}
    (hG : 2 ≤ G) (hR : 0 < R) (hB : 3 * G * B.card ≤ R)
    (Z : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ t : ℕ, t < R ∧ t ∉ B ∧
      ((2 : ℝ) * G - 1) * (∑ z ∈ Z, w z) ≤
        2 * G * (∑ z ∈ Z.filter (fun z => (z + t) % R ∉ B), w z) := by
  let T := range R \ B
  let cost (t : ℕ) := ∑ z ∈ Z.filter (fun z => (z + t) % R ∈ B), w z
  let total := ∑ z ∈ Z, w z
  have htotal : 0 ≤ total := Finset.sum_nonneg (fun z _ => hw z)
  have ht : R ≤ T.card + B.card := by
    simpa only [card_range] using
      (Finset.card_le_card_sdiff_add_card (s := range R) (t := B))
  have htpos : T.Nonempty := by
    apply card_pos.mp
    have hlow := Nat.mul_le_mul_right B.card (show 2 ≤ 3 * G by omega)
    omega
  have htcard : 2 * G * B.card ≤ T.card := by
    have hlow := Nat.mul_le_mul_right B.card (show 2 * G + 1 ≤ 3 * G by omega)
    rw [Nat.add_mul, Nat.one_mul] at hlow
    omega
  have hsum : (∑ t ∈ T, cost t) ≤ (B.card : ℝ) * total := by
    unfold cost total
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hw z)
    exact_mod_cast deleting_shifts_le (show T ⊆ range R from sdiff_subset) B z
  have hscaled : (∑ t ∈ T, (2 : ℝ) * G * cost t) ≤ ∑ _ ∈ T, total := by
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 * G by positivity)
      _ = (2 * G * (B.card : ℝ)) * total := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast htcard) htotal
  obtain ⟨t, htt, hcost⟩ := Finset.exists_le_of_sum_le htpos hscaled
  obtain ⟨htR, htB⟩ := mem_sdiff.mp htt
  refine ⟨t, mem_range.mp htR, htB, ?_⟩
  have hadd : cost t + (∑ z ∈ Z.filter (fun z => (z + t) % R ∉ B), w z) = total :=
    Finset.sum_filter_add_sum_filter_not Z (fun z => (z + t) % R ∈ B) w
  change (2 * (G : ℝ) - 1) * total ≤ _
  rw [← hadd] at hcost ⊢
  linarith

/-- The constant weight gives a finite retained set with a cardinality bound. -/
theorem retain_avoid {G R : ℕ} {B : Finset ℕ}
    (hG : 2 ≤ G) (hR : 0 < R) (hB : 3 * G * B.card ≤ R) (Z : Finset ℕ) :
    ∃ (t : ℕ) (W : Finset ℕ), (W : Set ℕ) ⊆ avoid R t B Z ∧
      (2 * G - 1) * Z.card ≤ 2 * G * W.card := by
  obtain ⟨t, _, _, ht⟩ := weighted_avoid hG hR hB Z (fun _ => 1) (fun _ => zero_le_one)
  let W := Z.filter (fun z => (z + t) % R ∉ B)
  refine ⟨t, W, fun _ hz => mem_filter.mp hz, ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at ht
  have hc : ((2 : ℝ) * G - 1) = ((2 * G - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hc] at ht
  exact_mod_cast ht

/-- Pass from a universal periodic deletion pattern to the numerical bound. -/
theorem product_of_good {G k R n m : ℕ} {B : Finset ℕ}
    (hG : 2 ≤ G) (hk : 0 < k) (hR : 0 < R) (hB : 3 * G * B.card ≤ R)
    (good : Good G k R B) (hn : 0 < n) :
    (2 * G - 1) * rk k n * rk k m ≤ 2 * G * rk k (radix G n * m) := by
  obtain ⟨hNM, hgap⟩ := radix_gap hG (le_refl (radix G n))
  obtain ⟨A, ha, hfa, hca⟩ := exists_extremizer hk n
  obtain ⟨Z, hz, hfz, hcz⟩ := exists_extremizer hk m
  obtain ⟨t, W, hw, hcw⟩ := retain_avoid hG hR hB Z
  have ha' : (A : Set ℕ) ⊆ Set.Iio n := fun _ hx => mem_range.mp (ha hx)
  have hf := good _ n A Z t hn hgap hNM ha' hfa hfz
  have hwr : W ⊆ range m := fun _ hx => hz (hw hx).1
  have har : A ⊆ range (radix G n) := ha.trans (range_mono hNM)
  have hcard := block_card_le_rk (hn.trans_le hNM) har hwr hw hf
  rw [← hca, ← hcz]
  calc
    _ = A.card * ((2 * G - 1) * Z.card) := by ring
    _ ≤ A.card * (2 * G * W.card) := Nat.mul_le_mul_left _ hcw
    _ = 2 * G * (A.card * W.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

end Erdos169
