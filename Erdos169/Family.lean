import Erdos169.Pattern
import Erdos169.Upper

/-!
# A finite family of block-index patterns

The period R identifies intercepts modulo R and slopes modulo qR.
Keep only words with K distinct entries, viewed as sets for the hitting argument.
-/

namespace Erdos169

/-- Changing the starting block translates the whole word. -/
theorem word_translate {R z a p q i : ℕ} (t : ℕ) :
    (word R z a p q i + t) % R = word R (z+t) a p q i := by
  unfold word
  rw [Nat.mod_add_mod, Nat.add_right_comm]

private theorem word_reduce {R z a p q : ℕ} (hq : 0 < q) :
    word R (z % R) a (p % (q * R)) q = word R z a p q := by
  funext i
  have hs : a + i * p = a + i * (p % (q * R)) + q * (R * (i * (p / (q * R)))) := by
    calc
      _ = a + i * (p % (q * R) + q * R * (p / (q * R))) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  unfold word
  rw [Nat.mod_add_mod, hs, Nat.add_mul_div_left _ _ hq, ← Nat.add_assoc,
    Nat.add_mul_mod_self_left]

/-- All injective words of length K fit in a family of at most G³R² sets. -/
theorem word_family {G R K : ℕ} (hR : 0 < R) :
    ∃ F : Finset (Finset ℕ), F.card ≤ G^3 * R^2 ∧
      (∀ S ∈ F, S ⊆ Finset.range R ∧ S.card = K) ∧
      ∀ z a p q : ℕ, 2 ≤ q → q < G → a < q →
        Set.InjOn (word R z a p q) (Set.Iio K) →
        (Finset.range K).image (word R z a p q) ∈ F := by
  let box := Finset.range R ×ˢ (Finset.range G ×ˢ (Finset.range (G * R) ×ˢ Finset.range G))
  let values : ℕ × ℕ × ℕ × ℕ → Finset ℕ :=
    fun v => (Finset.range K).image (word R v.1 v.2.1 v.2.2.1 v.2.2.2)
  let F := (box.image values).filter fun S => S.card = K
  refine ⟨F, ?_, ?_, ?_⟩
  · have hbox : box.card = G ^ 3 * R ^ 2 := by
      simp only [box, Finset.card_product, Finset.card_range]
      ring
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hbox.le)
  · intro S hS
    obtain ⟨hmem, hcard⟩ := Finset.mem_filter.mp hS
    refine ⟨?_, hcard⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hmem
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hR)
  · intro z a p q hq hqG ha inj
    have hq0 : 0 < q := by omega
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨(z % R, a, p % (q * R), q), ?_, ?_⟩
      · simp only [box, Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.mod_lt _ hR, ha.trans hqG,
          (Nat.mod_lt p (Nat.mul_pos hq0 hR)).trans (Nat.mul_lt_mul_of_pos_right hqG hR), hqG⟩
      · dsimp only [values]
        rw [word_reduce hq0]
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      rwa [Finset.coe_range]

/-- On the progression of indices j*q, a slope coprime to P hits zero
modulo P in the first P steps. The reduction modulo R preserves this hit. -/
theorem word_early_hit {G P R z a p q : ℕ} (hG : 2 ≤ G) (hP : P.Prime)
    (hple : P ≤ 16 * G) (hPR : P ∣ R) (hq : 2 ≤ q) (hqlt : q < G)
    (ha : a < q) (hp : ¬ P ∣ p) :
    ∃ i < 1024 * G^2, P ∣ word R z a p q i := by
  obtain ⟨j, hj, hhit⟩ := orbit_hit hP.pos (hP.coprime_iff_not_dvd.mpr hp).symm z 0
  refine ⟨j * q, ?_, ?_⟩
  · calc
      j * q ≤ 16 * G * G := Nat.mul_le_mul (hj.le.trans hple) hqlt.le
      _ = 16 * G ^ 2 := by rw [Nat.mul_assoc, pow_two]
      _ < 1024 * G ^ 2 := Nat.mul_lt_mul_of_pos_right (by decide)
        (Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < 2) hG))
  · unfold word
    rw [Nat.dvd_mod_iff hPR, Nat.mul_right_comm j q p,
      Nat.add_mul_div_right _ _ (by omega : 0 < q), Nat.div_eq_of_lt ha, Nat.zero_add]
    exact Nat.modEq_zero_iff_dvd.mp hhit

end Erdos169
