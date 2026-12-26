import Erdos169.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The lower direction of the prime-power threshold

When the denominator test fails, a slope chosen by the Chinese remainder
theorem gives a progression with low digits G * (i % q) and upper digits
i * t + i / q. We specify a missed residue for every tested prime.
-/

namespace Erdos169

/-- An increasing sequence of length k in a monotone list of k entries
uses the entries in order, even if the list is allowed to have ties. -/
private theorem positions {f : ℕ → ℕ} {x d k : ℕ} (hf : Monotone f) (hd : 0 < d)
    (h : ∀ i < k, ∃ j < k, x + i * d = f j) :
    ∀ i < k, x + i * d = f i := by
  have h' : ∀ i : ℕ, ∃ j : ℕ, i < k → j < k ∧ x + i * d = f j := by
    intro i
    by_cases hi : i < k
    · obtain ⟨j, hj⟩ := h i hi
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun hlt => (hi hlt).elim⟩
  obtain ⟨j, hj⟩ := Classical.axiomOfChoice h'
  have step (i : ℕ) (hi : i + 1 < k) : j i < j (i + 1) := by
    by_contra! he
    have hle := hf he
    rw [← (hj i (by omega)).2, ← (hj (i + 1) hi).2, Nat.succ_mul] at hle
    omega
  have shift (i n : ℕ) (hn : i + n < k) : j i + n ≤ j (i + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := step (i + n) hn
      exact Nat.lt_of_le_of_lt (ih (by omega)) hs
  intro i hi
  have hlo := shift 0 i (by omega)
  rw [Nat.zero_add] at hlo
  have hhi := shift i (k - 1 - i) (by omega)
  have hend := (hj (i + (k - 1 - i)) (by omega)).1
  have he : j i = i := by omega
  exact (hj i hi).2.trans (congrArg f he)

/-- Split the moduli according to whether their prime divides q. The slope
factor is 1 modulo q times the first product and 0 modulo the second. -/
private theorem slope {G q : ℕ} {P : ℕ → ℕ} (hq : 2 ≤ q) (hp : Powers G P) :
    ∃ t : ℕ, ∀ l : ℕ, l.Prime → l ≤ 2 * G →
      (l ∣ q → P l ∣ t) ∧ (¬ l ∣ q → P l ∣ 1 + q * t) := by
  let D := (Finset.range (2 * G + 1)).filter fun l => l.Prime ∧ l ∣ q
  let B := (Finset.range (2 * G + 1)).filter fun l => l.Prime ∧ ¬ l ∣ q
  let X := ∏ l ∈ D, P l
  let Y := ∏ l ∈ B, P l
  have co : Nat.Coprime (q * X) Y := by
    refine Nat.coprime_prod_right_iff.mpr fun l hl => ?_
    obtain ⟨hlG, hlp, hln⟩ := Finset.mem_filter.mp hl
    obtain ⟨e, he⟩ := (hp l hlp (Nat.le_of_lt_succ (Finset.mem_range.mp hlG))).2
    rw [he]
    refine Nat.Coprime.mul_left (hlp.coprime_pow_of_not_dvd hln) ?_
    refine Nat.coprime_prod_left_iff.mpr fun p hpd => ?_
    obtain ⟨hpg, hpp, hpdv⟩ := Finset.mem_filter.mp hpd
    obtain ⟨a, ha⟩ := (hp p hpp (Nat.le_of_lt_succ (Finset.mem_range.mp hpg))).2
    rw [ha]
    exact Nat.coprime_pow_primes _ _ hpp hlp (fun hpl => hln (hpl ▸ hpdv))
  obtain ⟨v, hv, hv'⟩ := Nat.chineseRemainder co 1 0
  have hvq : v % q = 1 := by
    have he : v % q = 1 % q := hv.of_dvd (dvd_mul_right q X)
    exact he.trans (Nat.mod_eq_of_lt hq)
  have hvpos : 1 ≤ v := by
    have := Nat.mod_le v q
    omega
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hvpos).mp hv.symm
  have he : 1 + q * (X * u) = v := by
    rw [← Nat.mul_assoc, ← hu]
    omega
  refine ⟨X * u, fun l hl hlg => ⟨fun hld => ?_, fun hln => ?_⟩⟩
  · have hD : l ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlg), hl, hld⟩
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem P hD) _
  · have hB : l ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlg), hl, hln⟩
    rw [he]
    exact (Finset.dvd_prod_of_mem P hB).trans (Nat.modEq_zero_iff_dvd.mp hv')

private theorem split_index (q t i : ℕ) :
    q * (i * t + i / q) + i % q = i * (1 + q * t) := by
  calc
    _ = q * (i * t) + (i % q + q * (i / q)) := by ring
    _ = _ := by rw [Nat.mod_add_div]; ring

/-- The zeroth and first entries would force the common difference to be t.
The carry at index q then contradicts the putative progression. -/
private theorem high_free {q k : ℕ} (hq : 2 ≤ q) (hqk : q < k) (t : ℕ) :
    Free k {z | ∃ i < k, z = i * t + i / q} := by
  intro x d hd hx
  have hm : Monotone (fun i : ℕ => i * t + i / q) :=
    fun _ _ h => Nat.add_le_add (Nat.mul_le_mul_right t h) (Nat.div_le_div_right h)
  have H := positions hm hd (x := x) (k := k) hx
  have h0 := H 0 (by omega)
  have h1 := H 1 (by omega)
  have hq' := H q hqk
  simp only [Nat.zero_mul, Nat.zero_div, Nat.add_zero] at h0
  simp only [Nat.one_mul, Nat.div_eq_of_lt (show 1 < q from hq), Nat.add_zero] at h1
  rw [h0, Nat.zero_add] at h1
  rw [h0, Nat.zero_add, h1, Nat.div_self (by omega : 0 < q)] at hq'
  omega

/-- A failed denominator smaller than k supplies a counterexample. -/
private theorem bad_denominator {G k q : ℕ} {P : ℕ → ℕ}
    (hq : 2 ≤ q) (hqG : q < G) (hqk : q < k) (hp : Powers G P)
    (hbad : ∀ l : ℕ, l.Prime → l ∣ q → k ≤ q * (P l - 1)) :
    ¬ Universal G k P := by
  intro hu
  obtain ⟨t, ht⟩ := slope hq hp
  let M := G * q
  let N := M - q
  let A : Set ℕ := {a | ∃ j < q, a = G * j}
  let Z : Set ℕ := {z | ∃ i < k, z = i * t + i / q}
  let c : ℕ → ℕ := fun l => if l ∣ q then P l - 1 else 1
  have hG : 0 < G := by omega
  have hq0 : 0 < q := by omega
  have hM : q < M := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < G) hq0
  have hg : M - N = q := by unfold N; omega
  have hlo (j : ℕ) (hj : j < q) : G * j < N := by
    have hstep := Nat.mul_le_mul_left G (show j + 1 ≤ q from hj)
    rw [Nat.mul_succ] at hstep
    unfold N M
    omega
  have hA : A ⊆ Set.Iio N := by
    rintro _ ⟨j, hj, rfl⟩
    exact hlo j hj
  have ha : Free k A := by
    intro x d hd hx
    have H := positions (f := fun j => G * j) (fun _ _ h => Nat.mul_le_mul_left G h)
      hd (k := k) (x := x) (by
        intro i hi
        obtain ⟨j, hj, he⟩ := hx i hi
        exact ⟨j, by omega, he⟩)
    have hlt : x + q * d < N := hA (hx q hqk)
    rw [H q hqk] at hlt
    change M < M - q at hlt
    omega
  have hsurvive (i : ℕ) (hi : i < k) : i * t + i / q ∈ cut G P c Z := by
    refine ⟨⟨i, hi, rfl⟩, ?_⟩
    intro l hl hlg hmod
    have hlb := (hp l hl hlg).1
    have hlarge : G ≤ G ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ hG
    by_cases hld : l ∣ q
    · -- The residue of the upper digit is i / q and misses the last class.
      have ht0 := (ht l hl hlg).1 hld
      have hiq : i / q < P l - 1 := by
        apply (Nat.div_lt_iff_lt_mul hq0).mpr
        rw [Nat.mul_comm]
        exact lt_of_lt_of_le hi (hbad l hl hld)
      have he := ((ht0.modEq_zero_nat.mul_left i).add_right (i / q)).symm.trans hmod
      simp only [c, if_pos hld, Nat.mul_zero, Nat.zero_add, Nat.ModEq,
        Nat.mod_eq_of_lt (show i / q < P l by omega),
        Nat.mod_eq_of_lt (show P l - 1 < P l by omega)] at he
      omega
    · -- Residue 1 would force the modulus to divide q + i % q, in [q, 2q).
      have ht0 := (ht l hl hlg).2 hld
      have hf := (hmod.mul_left q).add_right (i % q)
      rw [split_index, show c l = 1 by simp [c, hld], Nat.mul_one] at hf
      have hdv := Nat.modEq_zero_iff_dvd.mp
        (hf.symm.trans (dvd_mul_of_dvd_right ht0 i).modEq_zero_nat)
      have hle := Nat.le_of_dvd (by omega : 0 < q + i % q) hdv
      have hr := Nat.mod_lt i hq0
      omega
  have hub := hu M N A Z c (by unfold N; omega)
    (by rw [hg]; exact le_of_eq (Nat.mul_comm G q))
    (Nat.sub_le _ _) hA ha (high_free hq hqk t)
  refine hub 0 (G * (1 + q * t)) (Nat.mul_pos hG (by omega)) ?_
  intro i hi
  have he : 0 + i * (G * (1 + q * t)) = G * (i % q) + M * (i * t + i / q) := by
    rw [Nat.zero_add, Nat.mul_left_comm i G, ← split_index]
    unfold M
    ring
  have hr := Nat.mod_lt i hq0
  have hr' : G * (i % q) < M := Nat.mul_lt_mul_of_pos_left hr hG
  rw [he]
  change (_ % M ∈ A) ∧ (_ / M ∈ cut G P c Z)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr', Nat.add_mul_div_left _ _ (by omega : 0 < M),
      Nat.div_eq_of_lt hr', Nat.zero_add]
  exact ⟨⟨i % q, hr, rfl⟩, hsurvive i hi⟩

/-- Necessity for the universal whole-block deletion guarantee. -/
theorem universal_safe {G k : ℕ} {P : ℕ → ℕ} (hG : 2 ≤ G) (hk : 3 ≤ k)
    (hp : Powers G P) (hu : Universal G k P) : Safe G k P := by
  intro q hq hqG
  by_contra! hbad
  by_cases hqk : q < k
  · exact bad_denominator hq hqG hqk hp hbad hu
  · -- If k ≤ q < G, denominator 2 also fails and is strictly smaller than k.
    refine bad_denominator (q := 2) le_rfl (by omega) hk hp ?_ hu
    intro l hl hld
    have hl2 := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hld
    have hlarge : G ≤ G ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have := (hp l hl (by omega)).1
    omega

end Erdos169
