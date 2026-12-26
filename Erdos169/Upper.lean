import Erdos169.Basic

/-!
# The upper direction of the prime-power threshold

The short circular gap in `approx` forces the quotient sequence to advance
by exactly p at stride q. For q = 1 this contradicts freeness of one factor.
For q ≥ 2 the first P terms on that stride hit the forbidden class modulo P.
-/

namespace Erdos169

/-- If both remainders land below N, the gap rules out either extra carry. -/
theorem quotient_step {G M N x d p q : ℕ} (hG : 2 ≤ G)
    (hgap : M ≤ (M - N) * G) (hNM : N ≤ M)
    (h₁ : q * d * G ≤ p * M * G + M) (h₂ : p * M * G ≤ q * d * G + M)
    (hx : x % M < N) (hy : (x + q * d) % M < N) :
    (x + q * d) / M = x / M + p := by
  have hqd : q * d ≤ p * M + (M - N) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < G by omega)
    rw [Nat.add_mul]
    exact h₁.trans (Nat.add_le_add_left hgap _)
  have hpm : p * M ≤ q * d + (M - N) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < G by omega)
    rw [Nat.add_mul]
    exact h₂.trans (Nat.add_le_add_left hgap _)
  have hx' := Nat.mod_add_div x M
  have hy' := Nat.mod_add_div (x + q * d) M
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    rw [Nat.mul_succ, Nat.mul_add, Nat.mul_comm M p]
    omega
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    rw [Nat.mul_succ, Nat.mul_add, Nat.mul_comm M p]
    omega

/-- Iterate the stride relation starting at the zeroth term. -/
theorem stride_orbit {z : ℕ → ℕ} {q p k : ℕ}
    (hs : ∀ i : ℕ, i + q < k → z (i + q) = z i + p)
    (j : ℕ) (hj : j * q < k) : z (j * q) = z 0 + j * p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul] at hj ⊢
    rw [hs _ hj, ih (by omega), Nat.succ_mul, Nat.add_assoc]

/-- A unit step modulo m reaches any target within m terms. -/
theorem orbit_hit {p m : ℕ} (hm : 0 < m) (hco : p.Coprime m) (z c : ℕ) :
    ∃ j : ℕ, j < m ∧ z + j * p ≡ c [MOD m] := by
  letI : NeZero m := ⟨hm.ne'⟩
  let u := ((c : ZMod m) - z) * (p : ZMod m)⁻¹
  refine ⟨u.val, u.val_lt, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  unfold u
  rw [mul_assoc, mul_comm _ (p : ZMod m), ZMod.coe_mul_inv_eq_one p hco,
    mul_one, add_sub_cancel]

/-- A progression in a product of two free sets would have a reduced
stride with denominator at least two. The conclusion retains both the
approximation inequalities and the exact quotient recurrence. -/
theorem ap_has_stride {G M N k x d : ℕ} {A Z : Set ℕ}
    (hG : 2 ≤ G) (hN : 0 < N) (hgap : M ≤ (M - N) * G) (hNM : N ≤ M)
    (hsub : A ⊆ Set.Iio N) (hA : Free k A) (hZ : Free k Z) (hd : 0 < d)
    (hall : ∀ i : ℕ, i < k → x + i * d ∈ Blocks M A Z) :
    ∃ p q : ℕ, 2 ≤ q ∧ q < G ∧ p.Coprime q ∧
      q * d * G ≤ p * M * G + M ∧ p * M * G ≤ q * d * G + M ∧
      ∀ i : ℕ, i + q < k → (x + (i + q) * d) / M = (x + i * d) / M + p := by
  obtain ⟨p, q, hq, hqG, hco, h₁, h₂⟩ := approx hG (hN.trans_le hNM) d
  let z := fun i : ℕ => (x + i * d) / M
  have step : ∀ i : ℕ, i + q < k → z (i + q) = z i + p := by
    intro i hi
    have hlo : (x + i * d) % M < N := hsub (hall i (by omega)).1
    have hhi : (x + (i + q) * d) % M < N := hsub (hall (i + q) hi).1
    unfold z
    rw [Nat.add_mul, ← Nat.add_assoc] at hhi ⊢
    exact quotient_step hG hgap hNM h₁ h₂ hlo hhi
  by_cases hone : q = 1
  · subst q
    have horb (j : ℕ) (hj : j < k) : (x + j * d) / M = x / M + j * p := by
      simpa only [z, Nat.mul_one, Nat.zero_mul, Nat.add_zero] using
        stride_orbit step j (by simpa only [Nat.mul_one] using hj)
    exfalso
    rcases Nat.eq_zero_or_pos p with hp | hp
    · -- The entire progression lies in one block.
      subst p
      apply hA (x % M) d hd
      intro i hi
      have he := Nat.mod_add_div (x + i * d) M
      rw [horb i hi, Nat.mul_zero, Nat.add_zero] at he
      have he₀ := Nat.mod_add_div x M
      have hm : x % M + i * d = (x + i * d) % M := by omega
      rw [hm]
      exact (hall i hi).1
    · -- The quotient sequence itself is a forbidden progression.
      apply hZ (x / M) p hp
      intro i hi
      rw [← horb i hi]
      exact (hall i hi).2
  · exact ⟨p, q, by omega, hqG, hco, h₁, h₂, step⟩

/-- The strict threshold guarantees freeness for every choice of residues. -/
theorem safe_universal {G k : ℕ} {P : ℕ → ℕ} (hG : 2 ≤ G) (_hk : 3 ≤ k)
    (hp : Powers G P) (hs : Safe G k P) : Universal G k P := by
  intro M N A Z c hN hgap hNM hsub hA hZ x d hd hall
  have hbase : ∀ i : ℕ, i < k → x + i * d ∈ Blocks M A Z :=
    fun i hi => ⟨(hall i hi).1, (hall i hi).2.1⟩
  obtain ⟨p, q, hq, hqG, hco, _, _, step⟩ :=
    ap_has_stride hG hN hgap hNM hsub hA hZ hd hbase
  obtain ⟨l, hl, hdvd, hfit⟩ := hs q hq hqG
  have hlq := Nat.le_of_dvd (show 0 < q by omega) hdvd
  have hlG : l ≤ 2 * G := by omega
  obtain ⟨e, he⟩ := (hp l hl hlG).2
  have hP : 0 < P l := by rw [he]; exact pow_pos hl.pos e
  have hcop : p.Coprime (P l) := by
    rw [he]
    exact (hco.coprime_dvd_right hdvd).pow_right e
  obtain ⟨j, hj, hit⟩ := orbit_hit hP hcop (x / M) (c l)
  have hjk : j * q < k := by
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q (by omega)) hfit
  have horb := stride_orbit (z := fun i => (x + i * d) / M) step j hjk
  simp only [Nat.zero_mul, Nat.add_zero] at horb
  apply (hall (j * q) hjk).2.2 l hl hlG
  rw [horb]
  exact hit

end Erdos169
