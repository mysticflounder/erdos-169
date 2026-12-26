import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Arithmetic progressions in products of blocks

Low digits and block indices are natural numbers. In particular, both alphabets
may contain zero. A forbidden progression always has positive common difference.
-/

namespace Erdos169

def Free (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ x d : ℕ, 0 < d → (∀ i : ℕ, i < k → x + i * d ∈ A) → False

/-- The quotient is the block index and the remainder is the low digit. -/
def Blocks (M : ℕ) (A Z : Set ℕ) : Set ℕ := {x | x % M ∈ A ∧ x / M ∈ Z}

/-- Remove a single congruence class of block indices for every tested prime. -/
def cut (G : ℕ) (P c : ℕ → ℕ) (Z : Set ℕ) : Set ℕ :=
  {z | z ∈ Z ∧ ∀ l : ℕ, l.Prime → l ≤ 2*G → ¬ (z ≡ c l [MOD P l])}

/-- For every potential denominator, a complete prime-power orbit fits. -/
def Safe (G k : ℕ) (P : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q < G → ∃ l : ℕ, l.Prime ∧ l ∣ q ∧ q * (P l - 1) < k

/-- Uniformity includes every allowed radix, both alphabets and all residue choices. -/
def Universal (G k : ℕ) (P : ℕ → ℕ) : Prop :=
  ∀ (M N : ℕ) (A Z : Set ℕ) (c : ℕ → ℕ), 0 < N → M ≤ (M-N)*G →
    N ≤ M → A ⊆ Set.Iio N → Free k A → Free k Z → Free k (Blocks M A (cut G P c Z))

def Powers (G : ℕ) (P : ℕ → ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ≤ 2*G → 4*G^2 ≤ P l ∧ ∃ e : ℕ, P l = l^e

/-- The least power of a prime l that is at least 4G². -/
def modulus (G l : ℕ) : ℕ := l ^ Nat.clog l (4 * G^2)

theorem powers_modulus {G : ℕ} (_hG : 2 ≤ G) : Powers G (modulus G) := by
  intro l hl _
  exact ⟨Nat.le_pow_clog hl.one_lt _, _, rfl⟩

/-- Dirichlet at order G−1 with the denominators cleared. -/
theorem approx {G M : ℕ} (hG : 2 ≤ G) (hM : 0 < M) (d : ℕ) :
    ∃ p q : ℕ, 0 < q ∧ q < G ∧ p.Coprime q ∧
      q*d*G ≤ p*M*G + M ∧ p*M*G ≤ q*d*G + M := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le
    ((d : ℝ) / M) (n := G - 1) (by omega)
  have hg : (↑(G - 1 : ℕ) : ℝ) + 1 = G := by
    exact_mod_cast (show G - 1 + 1 = G by omega)
  rw [Rat.cast_def, hg, abs_le] at hr
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hg' : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  obtain ⟨h₁, h₂⟩ := hr
  field_simp at h₁ h₂
  have hn : 0 ≤ r.num := by
    by_contra! h
    have hi : (r.num : ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    have hg2 : (2 : ℝ) ≤ G := by exact_mod_cast hG
    have hneg := mul_le_mul_of_nonneg_right hi (mul_nonneg hm.le hg'.le)
    nlinarith [show (0 : ℝ) ≤ d * (r.den : ℝ) * G by positivity]
  refine ⟨r.num.natAbs, r.den, r.den_pos, by omega, r.reduced, ?_, ?_⟩
  · have ht : (r.den : ℝ)*d*G ≤ (r.num : ℝ)*M*G + M := by linarith
    rw [← Int.natAbs_of_nonneg hn] at ht
    exact_mod_cast ht
  · have ht : (r.num : ℝ)*M*G ≤ (r.den : ℝ)*d*G + M := by linarith
    rw [← Int.natAbs_of_nonneg hn] at ht
    exact_mod_cast ht

theorem modulus_lt {G l : ℕ} (hG : 2 ≤ G) (hl : l.Prime) :
    modulus G l < 4 * G^2 * l := by
  have hx : 1 < 4*G^2 := by nlinarith
  have h := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_pred_clog_lt_self hl.one_lt hx) hl.pos
  rw [← pow_succ, ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos (Nat.clog_pos hl.one_lt hx)] at h
  exact h

/-- Only primes strictly below G are needed as divisors of candidate strides. -/
theorem quartic_safe {G k : ℕ} (hG : 2 ≤ G) (hk : 4*G^4 ≤ k) :
    Safe G k (modulus G) := by
  intro q hq hlt
  obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  have hlq := Nat.le_of_dvd (by omega : 0 < q) hd
  refine ⟨l, hl, hd, ?_⟩
  calc
    q * (modulus G l - 1) ≤ q * modulus G l := Nat.mul_le_mul_left q (Nat.sub_le _ _)
    _ < q * (4 * G^2 * l) := Nat.mul_lt_mul_of_pos_left (modulus_lt hG hl) (by omega)
    _ ≤ G * (4 * G^2 * G) := Nat.mul_le_mul hlt.le (Nat.mul_le_mul_left _ (hlq.trans hlt.le))
    _ = 4 * G^4 := by ring
    _ ≤ k := hk

end Erdos169
