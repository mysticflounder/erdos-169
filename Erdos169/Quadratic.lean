import Erdos169.Words
import Erdos169.Period
import Erdos169.Family
import Erdos169.Hitting
import Erdos169.Scale

/-! # Whole-block deletion at quadratic length

One congruence class handles words whose slope is coprime to P.
A sparse hitting set handles all remaining words, including all translates.
-/

namespace Erdos169
open Finset

private theorem multiples {G P R : ℕ} (hP : 8 * G < P) (hPR : P ∣ R) :
    ∃ C : Finset ℕ, C ⊆ range R ∧ 8 * G * C.card ≤ R ∧
      ∀ x : ℕ, x < R → P ∣ x → x ∈ C := by
  let C := (range (R/P)).image (fun j => j*P)
  have he : R / P * P = R := Nat.div_mul_cancel hPR
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_right (mem_range.mp hj)
      (by omega : 0 < P)).trans_eq he)
  · have hc : C.card ≤ R/P := card_image_le.trans (card_range _).le
    exact (Nat.mul_le_mul hP.le hc).trans ((Nat.mul_comm P _).trans he).le
  · intro x hx hd
    refine mem_image.mpr ⟨x/P,mem_range.mpr ?_,Nat.div_mul_cancel hd⟩
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    rwa [he, Nat.div_mul_cancel hd]

/-- A single periodic set of block indices suffices at every admissible radix. -/
theorem quadratic_pattern {G : ℕ} (hG : 2 ≤ G) :
    ∃ R : ℕ, ∃ B : Finset ℕ, 0 < R ∧ B ⊆ range R ∧
      3*G*B.card ≤ R ∧ ∀ k : ℕ, 1024*G^2 ≤ k → Good G k R B := by
  obtain ⟨P,R,hP,hlo,hhi,hPR,hbound,hu,hfac⟩ := period_exists hG
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hbound
  obtain ⟨F,hcard,hprop,hmem⟩ := word_family (G:=G) (K:=1024*G^2) hR
  obtain ⟨B,hsub,hsmall,hhit⟩ := sparse_hits hG hbound hu F hcard hprop
  obtain ⟨C,hcsub,hc,hcmem⟩ := multiples hlo hPR
  refine ⟨R,B ∪ C,hR,union_subset hsub hcsub, ?_, ?_⟩
  · have hsum := Nat.mul_le_mul_left G (card_union_le B C)
    nlinarith
  intro k hk M N A Z t hN hgap hNM hsubA hA hZ x d hd hall
  have hall' : ∀ i, i<k → x+i*d ∈ Blocks M A Z :=
    fun i hi => ⟨(hall i hi).1,(hall i hi).2.1⟩
  obtain ⟨z,a,p,q,hq,hqlt,ha,hcop,hw⟩ := word_of_ap hG hN hgap hNM hsubA hA hZ hd hall' R
  have hmiss (i : ℕ) (hi : i < 1024*G^2) : word R (z+t) a p q i ∉ B ∪ C := by
    rw [← word_translate, ← hw i (hi.trans_le hk), Nat.mod_add_mod]
    exact (hall i (hi.trans_le hk)).2.2
  by_cases hp : P ∣ p
  · have hinj := word_injective (z:=z+t) (a:=a) hlo hPR hfac hq hqlt hcop hp
    obtain ⟨y,hy,hyB⟩ := hhit _ (hmem (z+t) a p q hq hqlt ha hinj)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact hmiss i (mem_range.mp hi) (mem_union_left _ hyB)
  · obtain ⟨i,hi,hdv⟩ := word_early_hit (z:=z+t) hG hP hhi hPR hq hqlt ha hp
    exact hmiss i hi (mem_union_right _ (hcmem _ (Nat.mod_lt _ hR) hdv))

theorem quadratic_good {G k : ℕ} (hG : 2 ≤ G) (hk : 1024*G^2 ≤ k) :
    ∃ R : ℕ, ∃ B : Finset ℕ, 0 < R ∧ B ⊆ range R ∧
      3*G*B.card ≤ R ∧ Good G k R B := by
  obtain ⟨R, B, hR, hs, hb, hgood⟩ := quadratic_pattern hG
  exact ⟨R, B, hR, hs, hb, hgood k hk⟩

theorem quadratic_product {G k n m : ℕ} (hG : 2 ≤ G) (hk : 1024*G^2 ≤ k) (hn : 0 < n) :
    (2*G-1) * rk k n * rk k m ≤ 2*G * rk k (radix G n * m) := by
  obtain ⟨R,B,hR,_,hB,g⟩ := quadratic_good hG hk
  exact product_of_good hG (lt_of_lt_of_le (by positivity) hk) hR hB g hn

theorem quadratic_exact_scale {G k : ℕ} (hG : 5 ≤ G) (hk : 1024*G^2 ≤ k) (n m : ℕ) :
    ((G-3)*(2*G-1)-2*G) * rk k n * rk k m ≤ (G-3)*(2*G) * rk k (n*m) :=
  exact_scale_of_product hG (by omega) (fun _ _ hn => quadratic_product (by omega) hk hn) n m

/-- At the exact output length nm, the relative loss is at most 64/⌊√k⌋ for k ≥ 1. -/
theorem sqrt_product (k n m : ℕ) :
    (k.sqrt - 64) * rk k n * rk k m ≤ k.sqrt * rk k (n * m) :=
  scale_of_patterns (fun _ hG hk => quadratic_good hG hk) n m

end Erdos169
