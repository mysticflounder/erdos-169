import Erdos169.Upper
import Erdos169.Pattern

/-!
# Periodic deletion at the quartic threshold

Use one common period for the prime powers belonging to primes below G.
In this period, mark every multiple of each such prime power.
-/

namespace Erdos169

open Finset

/-- Every multiple of a tested modulus is marked. Overlaps between the
sets of multiples only decrease the number of marked residues. -/
private theorem prime_pattern {G : ℕ} (hG : 2 ≤ G) :
    ∃ R : ℕ, ∃ B : Finset ℕ, 0 < R ∧ B ⊆ range R ∧ 3 * G * B.card ≤ R ∧
      ∀ l : ℕ, l.Prime → l < G → ∀ x : ℕ, modulus G l ∣ x → x % R ∈ B := by
  let s := (range G).filter Nat.Prime
  let R := ∏ l ∈ s, modulus G l
  let f := fun l => (range (R / modulus G l)).image (fun j => j * modulus G l)
  have hsize (l : ℕ) (hl : l ∈ s) : 4 * G ^ 2 ≤ modulus G l := by
    obtain ⟨hlt, hp⟩ := mem_filter.mp hl
    exact (powers_modulus hG l hp ((mem_range.mp hlt).le.trans (by omega))).1
  have hpos (l : ℕ) (hl : l ∈ s) : 0 < modulus G l :=
    lt_of_lt_of_le (by positivity) (hsize l hl)
  have hdv (l : ℕ) (hl : l ∈ s) : modulus G l ∣ R := dvd_prod_of_mem _ hl
  have hR : 0 < R := Finset.prod_pos hpos
  refine ⟨R, s.biUnion f, hR, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨l, hl, hx'⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx'
    exact mem_range.mpr ((Nat.lt_div_iff_mul_lt_of_dvd (hpos l hl).ne'
      (hdv l hl)).mp (mem_range.mp hj))
  · have hcount (l : ℕ) (hl : l ∈ s) : (f l).card ≤ R / (4 * G ^ 2) := by
      apply card_image_le.trans
      rw [card_range]
      exact Nat.div_le_div_left (hsize l hl) (by positivity)
    have hs : s.card ≤ G := (card_filter_le _ _).trans (card_range G).le
    calc
      3 * G * (s.biUnion f).card ≤ 3 * G * (G * (R / (4 * G ^ 2))) :=
        Nat.mul_le_mul_left _ ((card_biUnion_le_card_mul s f _ hcount).trans
          (Nat.mul_le_mul_right _ hs))
      _ = 3 * G ^ 2 * (R / (4 * G ^ 2)) := by ring
      _ ≤ 4 * G ^ 2 * (R / (4 * G ^ 2)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ R := Nat.mul_div_le _ _
  · intro l hl hlt x hx
    have hls : l ∈ s := mem_filter.mpr ⟨mem_range.mpr hlt, hl⟩
    have hm : modulus G l ∣ x % R := (Nat.dvd_mod_iff (hdv l hls)).mpr hx
    refine mem_biUnion.mpr ⟨l, hls, mem_image.mpr
      ⟨x % R / modulus G l, mem_range.mpr ?_, Nat.div_mul_cancel hm⟩⟩
    rw [Nat.lt_div_iff_mul_lt_of_dvd (hpos l hls).ne' (hdv l hls), Nat.div_mul_cancel hm]
    exact Nat.mod_lt x hR

/-- A single pattern suffices for every allowed product and every translate. -/
theorem quartic_good {G k : ℕ} (hG : 2 ≤ G) (hk : 4 * G ^ 4 ≤ k) :
    ∃ R : ℕ, ∃ B : Finset ℕ, 0 < R ∧ B ⊆ Finset.range R ∧
      3 * G * B.card ≤ R ∧ Good G k R B := by
  obtain ⟨R, B, hR, hB, hcount, hmark⟩ := prime_pattern hG
  refine ⟨R, B, hR, hB, hcount, ?_⟩
  intro M N A Z t hN hgap hNM hsub hA hZ x d hd hall
  have hbase : ∀ i : ℕ, i < k → x + i * d ∈ Blocks M A Z :=
    fun i hi => ⟨(hall i hi).1, (hall i hi).2.1⟩
  obtain ⟨p, q, hq, hqG, hco, _, _, step⟩ :=
    ap_has_stride hG hN hgap hNM hsub hA hZ hd hbase
  obtain ⟨l, hl, hdvd, hfit⟩ := quartic_safe hG hk q hq hqG
  have hlG := lt_of_le_of_lt (Nat.le_of_dvd (show 0 < q by omega) hdvd) hqG
  have hpos : 0 < modulus G l := Nat.pow_pos hl.pos
  have hcop : p.Coprime (modulus G l) := (hco.coprime_dvd_right hdvd).pow_right _
  -- Start the orbit at the translated block index.
  obtain ⟨j, hj, hit⟩ := orbit_hit hpos hcop (x / M + t) 0
  have hjk : j * q < k := by
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q (by omega)) hfit
  have horb := stride_orbit (z := fun i => (x + i * d) / M) step j hjk
  simp only [Nat.zero_mul, Nat.add_zero] at horb
  apply (hall (j * q) hjk).2.2
  apply hmark l hl hlG
  rw [horb, Nat.add_right_comm]
  exact Nat.modEq_zero_iff_dvd.mp hit

end Erdos169
