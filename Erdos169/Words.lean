import Erdos169.Upper
import Erdos169.Pattern

/-!
# Quotient words for whole-block deletion

The first stride is a floor sequence with an offset independent of the
index. The quotient recurrence propagates that formula along the progression.
For slopes divisible by the auxiliary modulus P, reduction modulo P recovers
the discarded remainder, after which a prime power in R separates the indices.
-/

namespace Erdos169

/-- Scaled discrepancy on the initial stride after shifting the intercept
by the positive part of the approximation error. -/
private theorem drift_bounds {q i p d M N : ℕ} (hi : i < q)
    (h₁ : q * d ≤ p * M + (M - N)) (h₂ : p * M ≤ q * d + (M - N)) :
    q * (i * d) ≤ q * (q * d - p * M) + i * p * M ∧
    q * (q * d - p * M) + i * p * M ≤ q * (i * d) + q * (M - N) := by
  by_cases h : p * M ≤ q * d
  · have he := Nat.sub_add_cancel h
    have hu := Nat.mul_le_mul_left q (show q * d - p * M ≤ M - N by omega)
    have hl := Nat.mul_le_mul_right (q * d - p * M) hi.le
    constructor <;> nlinarith only [hu, hl, congrArg (fun t => i * t) he,
      Nat.zero_le (i * (q * d - p * M))]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero, Nat.zero_add]
    constructor
    · nlinarith only [Nat.mul_le_mul_left i (le_of_not_ge h)]
    · nlinarith only [Nat.mul_le_mul_left i h₂, Nat.mul_le_mul_right (M - N) hi.le]

/-- The gap keeps the positive shift inside the same cell for i < q. -/
private theorem floor_prefix {q i p d M N x : ℕ} (hM : 0 < M) (hq : 0 < q)
    (hi : i < q) (h₁ : q * d ≤ p * M + (M - N)) (h₂ : p * M ≤ q * d + (M - N))
    (hNM : N ≤ M) (hrem : (x + i * d) % M < N) :
    (x + i * d) / M = x / M + (((x % M + (q * d - p * M)) * q / M) + i * p) / q := by
  let w := q * x + (q * (q * d - p * M) + i * p * M)
  have hw : (x + i * d) / M = w / (M * q) := by
    obtain ⟨hl, hu⟩ := drift_bounds hi h₁ h₂
    have hx := Nat.div_add_mod (x + i * d) M
    have hxl := Nat.div_mul_le_self (x + i * d) M
    have hxu : x + i * d + (M - N) < ((x + i * d) / M + 1) * M := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((x + i * d) / M)]
      omega
    symm
    apply Nat.div_eq_of_lt_le
    · unfold w
      nlinarith only [hl, Nat.mul_le_mul_left q hxl]
    · unfold w
      nlinarith only [hu, Nat.mul_lt_mul_of_pos_left hxu hq]
  have hw' : w = M * (q * (x / M) + i * p) + (x % M + (q * d - p * M)) * q := by
    unfold w
    nlinarith only [congrArg (fun t => q * t) (Nat.mod_add_div x M)]
  rw [hw, hw', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hM, Nat.add_assoc,
    Nat.mul_add_div hq, Nat.add_comm (i * p)]

/-- Each progression produces a quotient word with an integral offset below q. -/
theorem word_of_ap {G M N k x d : ℕ} {A Z : Set ℕ}
    (hG : 2 ≤ G) (hN : 0 < N) (hgap : M ≤ (M - N) * G) (hNM : N ≤ M)
    (hsub : A ⊆ Set.Iio N) (hA : Free k A) (hZ : Free k Z) (hd : 0 < d)
    (hall : ∀ i : ℕ, i < k → x + i * d ∈ Blocks M A Z) (R : ℕ) :
    ∃ z a p q : ℕ, 2 ≤ q ∧ q < G ∧ a < q ∧ p.Coprime q ∧
      ∀ i : ℕ, i < k → (x + i * d) / M % R = word R z a p q i := by
  obtain ⟨p, q, hq, hqG, hco, h₁, h₂, step⟩ :=
    ap_has_stride hG hN hgap hNM hsub hA hZ hd hall
  have hM := hN.trans_le hNM
  have hq' : 0 < q := by omega
  have hqd : q * d ≤ p * M + (M - N) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < G by omega)
    rw [Nat.add_mul]
    exact h₁.trans (Nat.add_le_add_left hgap _)
  have hpm : p * M ≤ q * d + (M - N) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < G by omega)
    rw [Nat.add_mul]
    exact h₂.trans (Nat.add_le_add_left hgap _)
  by_cases hk : k = 0
  · exact ⟨0, 0, p, q, hq, hqG, hq', hco, fun _ hi => by omega⟩
  have hx : x % M < N := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      (show (x + 0 * d) % M < N from hsub (hall 0 (by omega)).1)
  let a := (x % M + (q * d - p * M)) * q / M
  have ha : a < q := by
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    rw [Nat.mul_comm q M]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hq'
  refine ⟨x / M, a, p, q, hq, hqG, ha, hco, ?_⟩
  have hword (i : ℕ) (hi : i < k) :
      (x + i * d) / M = x / M + (a + i * p) / q := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < q
      · exact floor_prefix hM hq' h hqd hpm hNM (hsub (hall i hi).1)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
      rw [step _ hi, ih j (by omega) (by omega), Nat.add_mul, ← Nat.add_assoc a,
        Nat.add_mul_div_left _ _ hq', Nat.add_assoc]
  intro i hi
  unfold word
  rw [hword i hi]

/-- A collision of two quotient residues forces equality of the small
remainders modulo q. A large prime power dividing R then separates i and j. -/
theorem word_injective {G P R z a p q : ℕ} (hP : 8 * G < P) (hPR : P ∣ R)
    (hR : ∀ l : ℕ, l.Prime → l ≤ G → ∃ e : ℕ, l ^ e ∣ R ∧ 1024 * G ^ 2 ≤ l ^ e)
    (hq : 2 ≤ q) (hqlt : q < G) (hcop : p.Coprime q) (hp : P ∣ p) :
    Set.InjOn (word R z a p q) (Set.Iio (1024 * G ^ 2)) := by
  intro i hi j hj hij
  have hqi : 0 < q := by omega
  have hdiv : (a + i * p) / q ≡ (a + j * p) / q [MOD R] :=
    Nat.ModEq.add_left_cancel' z hij
  have hnum : a + i * p ≡ a + j * p [MOD P] := by
    have hpi := hp.modEq_zero_nat.mul_left i
    have hpj := hp.modEq_zero_nat.mul_left j
    rw [Nat.mul_zero] at hpi hpj
    exact (hpi.trans hpj.symm).add_left a
  have hrem : (a + i * p) % q = (a + j * p) % q := by
    have h := (hdiv.mul_left q).of_dvd hPR
    have hmod : (a + i * p) % q ≡ (a + j * p) % q [MOD P] := by
      apply h.add_left_cancel
      rw [Nat.div_add_mod, Nat.div_add_mod]
      exact hnum
    exact hmod.eq_of_lt_of_lt ((Nat.mod_lt _ hqi).trans (by omega))
      ((Nat.mod_lt _ hqi).trans (by omega))
  have hmul : i * p ≡ j * p [MOD R] := by
    apply Nat.ModEq.add_left_cancel' a
    have h := (hdiv.mul_left q).add_right ((a + i * p) % q)
    rw [Nat.div_add_mod, hrem, Nat.div_add_mod] at h
    exact h
  obtain ⟨l, hl, hlq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  obtain ⟨e, hle, hbound⟩ := hR l hl ((Nat.le_of_dvd hqi hlq).trans hqlt.le)
  have hc := ((hcop.coprime_dvd_right hlq).pow_right e).symm
  have he := Nat.ModEq.cancel_right_of_coprime hc (hmul.of_dvd hle)
  exact he.eq_of_lt_of_lt (lt_of_lt_of_le hi hbound) (lt_of_lt_of_le hj hbound)

end Erdos169
