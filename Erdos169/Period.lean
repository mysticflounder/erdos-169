import Erdos169.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# An exponential bound for the common period

Multiplying the primorials at successively halved arguments supplies all
prime powers up to G. Raising that product to the power 24 gives a large
prime-power factor for each prime up to G.
-/

namespace Erdos169

/-- A common multiple of all prime powers up to n, of size at most 16^n. -/
private theorem common_multiple (n : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (4 * n) ∧
      ∀ l e : ℕ, l.Prime → l ^ e ≤ n → l ^ e ∣ D := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · refine ⟨1, by decide, by decide, ?_⟩
      intro l e hl hle
      exact (Nat.not_lt_of_ge hle (Nat.pow_pos hl.pos)).elim
    obtain ⟨d, hd, hdu, hdiv⟩ := ih (n / 2) (Nat.div_lt_self hn (by decide))
    refine ⟨primorial n * d, Nat.mul_pos (primorial_pos n) hd, ?_, ?_⟩
    · calc
        _ ≤ 4 ^ n * 2 ^ (4 * (n / 2)) := Nat.mul_le_mul (primorial_le_4_pow n) hdu
        _ = 2 ^ (2 * n + 4 * (n / 2)) := by rw [pow_add, pow_mul 2 2]; rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    intro l e hl hle
    cases e with
    | zero => simp
    | succ a =>
      have hln : l ≤ n := (Nat.le_self_pow (Nat.succ_ne_zero a) l).trans hle
      have hdv : l ∣ primorial n := Finset.dvd_prod_of_mem (fun p : ℕ => p)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hln), hl⟩)
      have hhalf : l ^ a ≤ n / 2 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        rw [pow_succ] at hle
        exact (Nat.mul_le_mul_left _ hl.two_le).trans hle
      rw [pow_succ']
      exact Nat.mul_dvd_mul hdv (hdiv l a hl hhalf)

/-- The prime P covers slopes coprime to P. For slopes divisible by P, the
period R provides a large divisor supported on every candidate prime. -/
theorem period_exists {G : ℕ} (hG : 2 ≤ G) :
    ∃ P R : ℕ, P.Prime ∧ 8 * G < P ∧ P ≤ 16 * G ∧ P ∣ R ∧ 1024 * G ^ 2 ≤ R ∧
      R ≤ 2 ^ (100 * G) ∧ ∀ l : ℕ, l.Prime → l ≤ G →
        ∃ e : ℕ, l ^ e ∣ R ∧ 1024 * G ^ 2 ≤ l ^ e := by
  obtain ⟨P, hP, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * G) (by omega)
  obtain ⟨D, hD, hu, hdiv⟩ := common_multiple G
  let R := P * D ^ 24
  have hR : 0 < R := Nat.mul_pos hP.pos (Nat.pow_pos hD)
  have hlarge (l : ℕ) (hl : l.Prime) (hlG : l ≤ G) :
      ∃ e : ℕ, l ^ e ∣ R ∧ 1024 * G ^ 2 ≤ l ^ e := by
    let a := Nat.log l G
    have hpow : l ^ a ∣ D := hdiv l a hl (Nat.pow_log_le_self l (by omega))
    have hleast : l ≤ l ^ a := Nat.le_self_pow (Nat.log_pos hl.one_lt hlG).ne' l
    have hsquare : G ≤ (l ^ a) ^ 2 := by
      have hnext : G < l ^ (a + 1) := Nat.lt_pow_succ_log_self hl.one_lt G
      rw [pow_succ] at hnext
      rw [pow_two]
      exact hnext.le.trans (Nat.mul_le_mul_left _ hleast)
    refine ⟨a * 24, ?_, ?_⟩
    · rw [pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpow 24) _
    calc
      1024 * G ^ 2 ≤ G ^ 10 * G ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hG 10)
      _ = G ^ 12 := by rw [← pow_add]
      _ ≤ ((l ^ a) ^ 2) ^ 12 := Nat.pow_le_pow_left hsquare 12
      _ = l ^ (a * 24) := by rw [← pow_mul, pow_mul l a 24]
  refine ⟨P, R, hP, hlo, by omega, dvd_mul_right _ _, ?_, ?_, hlarge⟩
  · obtain ⟨e, hdv, hle⟩ := hlarge 2 Nat.prime_two hG
    exact hle.trans (Nat.le_of_dvd hR hdv)
  · have hpb : P ≤ 2 ^ (4 * G) := by
      calc
        P ≤ 16 * G := by omega
        _ ≤ 2 ^ 4 * 2 ^ G := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ ≤ 2 ^ (4 * G) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      R ≤ 2 ^ (4 * G) * (2 ^ (4 * G)) ^ 24 :=
        Nat.mul_le_mul hpb (Nat.pow_le_pow_left hu 24)
      _ = 2 ^ (100 * G) := by rw [← pow_mul, ← pow_add]; congr 1; omega

end Erdos169
