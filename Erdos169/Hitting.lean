import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Finite hitting sets by counting ordered samples

A sample with replacement is a function from Fin s. Counting the functions
missing each member of F avoids any assumptions about disjointness.
-/

namespace Erdos169
open Finset

theorem sample_hits {R K s : ℕ} (F : Finset (Finset ℕ))
    (hF : ∀ S ∈ F, S ⊆ range R ∧ S.card = K)
    (h : F.card * (R - K)^s < R^s) :
    ∃ B : Finset ℕ, B ⊆ range R ∧ B.card ≤ s ∧ ∀ S ∈ F, ∃ x ∈ S, x ∈ B := by
  let all := Fintype.piFinset (fun _ : Fin s => range R)
  let miss := fun S : Finset ℕ => Fintype.piFinset (fun _ : Fin s => range R \ S)
  have hs : (F.biUnion miss).card < all.card := by
    have hbound : ∀ S ∈ F, (miss S).card ≤ (R-K)^s := by
      intro S hS
      obtain ⟨hsub,hcard⟩ := hF S hS
      simp [miss, Fintype.card_piFinset, card_sdiff_of_subset hsub, hcard]
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_card_nsmul F (fun S => (miss S).card) _ hbound)
    simpa [all, Fintype.card_piFinset] using h
  obtain ⟨f, hf, hgood⟩ := exists_mem_notMem_of_card_lt_card hs
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (Fintype.mem_piFinset.mp hf) i
  · exact card_image_le.trans (by simp)
  · intro S hS
    by_contra! hmiss
    apply hgood
    refine mem_biUnion.mpr ⟨S, hS, Fintype.mem_piFinset.mpr fun i => ?_⟩
    exact mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hf i,
      fun hi => hmiss (f i) hi (mem_image_of_mem _ (mem_univ i))⟩

private theorem miss_bound {R K s A b : ℕ} (hR : 0 < R) (hK : K ≤ R)
    (hA : A ≤ 2^b) (hb : b * R < s * K) :
    A * (R - K)^s < R^s := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hA' : (A : ℝ) ≤ Real.exp b := by
    calc
      (A : ℝ) ≤ 2^b := by exact_mod_cast hA
      _ ≤ Real.exp 1 ^ b := by
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ = Real.exp b := by rw [← Real.exp_nat_mul, mul_one]
  have hb' : (b:ℝ) * R < (s:ℝ) * K := by exact_mod_cast hb
  have hs : (b:ℝ) + (s:ℝ) * (-((K:ℝ) / R)) < 0 := by
    rw [mul_neg, ← mul_div_assoc]
    linarith [(lt_div_iff₀ hr).mpr hb']
  have hm : ((R - K : ℕ) : ℝ) / R ≤ Real.exp (-((K:ℝ) / R)) := by
    rw [Nat.cast_sub hK, sub_div, div_self hr.ne']
    exact Real.one_sub_le_exp_neg _
  have hh : (A:ℝ) * (((R-K : ℕ) : ℝ) / R)^s < 1 := by
    calc
      _ ≤ Real.exp b * Real.exp (-((K:ℝ) / R))^s :=
        mul_le_mul hA' (pow_le_pow_left₀ (by positivity) hm s) (by positivity) (by positivity)
      _ = Real.exp ((b:ℝ) + (s:ℝ) * (-((K:ℝ) / R))) := by
        rw [Real.exp_add, Real.exp_nat_mul]
      _ < 1 := by simpa using Real.exp_lt_exp.mpr hs
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hh
  exact_mod_cast hh

/-- Sampling ⌊R/(5G)⌋ times suffices for all distinct words. -/
theorem sparse_hits {G R : ℕ} (hG : 2 ≤ G) (hl : 1024*G^2 ≤ R) (hu : R ≤ 2^(100*G))
    (F : Finset (Finset ℕ)) (hcard : F.card ≤ G^3*R^2)
    (hF : ∀ S ∈ F, S ⊆ range R ∧ S.card = 1024*G^2) :
    ∃ B : Finset ℕ, B ⊆ range R ∧ 5*G*B.card ≤ R ∧ ∀ S ∈ F, ∃ x ∈ S, x ∈ B := by
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hl
  have hb : F.card ≤ 2^(203*G) := by
    calc
      _ ≤ G^3*R^2 := hcard
      _ ≤ (2^G)^3 * (2^(100*G))^2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (Nat.pow_le_pow_left hu _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  let s := R / (5 * G)
  have hs : 203*G * R < s * (1024*G^2) := by
    have hmod : R < 5*G*s + 5*G := by
      have hd : 5*G*s + R % (5*G) = R := Nat.div_add_mod _ _
      have hm := Nat.mod_lt R (show 0 < 5*G by positivity)
      omega
    have hx := Nat.mul_lt_mul_of_pos_left hmod (show 0 < 1024*G by positivity)
    nlinarith [Nat.mul_le_mul_right R hG]
  obtain ⟨B, hsub, hsize, hits⟩ := sample_hits F hF (miss_bound hr hl hb hs)
  exact ⟨B, hsub, (Nat.mul_le_mul_left _ hsize).trans (Nat.mul_div_le _ _), hits⟩

end Erdos169
