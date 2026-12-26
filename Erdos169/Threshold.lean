import Erdos169.Upper
import Erdos169.Lower

/-!
# Exact threshold for the prime-power deletion rule

For each denominator q, take the smallest prime-power modulus among
its prime divisors. The corresponding orbit ends at index q * (P - 1).
The maximum of those indices is the final obstructed length when G ≥ 3.
For G = 2 the denominator range is empty and the threshold is zero.
-/

namespace Erdos169

/-- The earliest index completing a full orbit along stride q. -/
def cost (G q : ℕ) : ℕ :=
  if h : q.primeFactors.Nonempty then
    q.primeFactors.inf' h (fun l => q * (modulus G l - 1))
  else 0

/-- Maximum over 2 ≤ q < G. The empty maximum in the naturals is zero. -/
def threshold (G : ℕ) : ℕ := (Finset.Ico 2 G).sup (cost G)

private theorem cost_lt {G q k : ℕ} (hq : 2 ≤ q) :
    cost G q < k ↔ ∃ l : ℕ, l.Prime ∧ l ∣ q ∧ q * (modulus G l - 1) < k := by
  rw [cost, dif_pos (Nat.nonempty_primeFactors.mpr hq), Finset.inf'_lt_iff]
  simp only [Nat.mem_primeFactors_of_ne_zero (by omega : q ≠ 0), and_assoc]

theorem threshold_lt {G k : ℕ} (hk : 0 < k) :
    threshold G < k ↔ Safe G k (modulus G) := by
  rw [threshold, Finset.sup_lt_iff (show (⊥ : ℕ) < k from hk)]
  constructor
  · intro h q hq hqG
    exact (cost_lt hq).mp (h q (Finset.mem_Ico.mpr ⟨hq, hqG⟩))
  · intro h q hmem
    obtain ⟨hq, hqG⟩ := Finset.mem_Ico.mp hmem
    exact (cost_lt hq).mpr (h q hq hqG)

/-- For lengths at least three, the strict inequality is necessary and sufficient. -/
theorem exact_threshold {G k : ℕ} (hG : 2 ≤ G) (hk : 3 ≤ k) :
    Universal G k (modulus G) ↔ threshold G < k := by
  rw [threshold_lt (by omega : 0 < k)]
  exact ⟨universal_safe hG hk (powers_modulus hG),
    safe_universal hG hk (powers_modulus hG)⟩

/-- A bounded test for use in numerical certificates. It suffices to try
powers through exponent E when even base 2 reaches the required size. -/
theorem threshold_test {G E k : ℕ} (hE : 4 * G ^ 2 ≤ 2 ^ E) (hk : 0 < k) :
    threshold G < k ↔ ∀ q < G, 2 ≤ q → ∃ l < G, l.Prime ∧ l ∣ q ∧
      ∃ e ≤ E, 4 * G ^ 2 ≤ l ^ e ∧ q * (l ^ e - 1) < k := by
  rw [threshold_lt hk]
  constructor
  · intro h q hqG hq
    obtain ⟨l, hl, hd, hfit⟩ := h q hq hqG
    have hlq := Nat.le_of_dvd (by omega : 0 < q) hd
    refine ⟨l, hlq.trans_lt hqG, hl, hd, Nat.clog l (4 * G ^ 2), ?_,
      Nat.le_pow_clog hl.one_lt _, hfit⟩
    exact (Nat.clog_le_iff_le_pow hl.one_lt).mpr (hE.trans (Nat.pow_le_pow_left hl.two_le E))
  · intro h q hq hqG
    obtain ⟨l, _, hl, hd, e, _, he, hfit⟩ := h q hqG hq
    have hle : modulus G l ≤ l ^ e :=
      Nat.pow_le_pow_right hl.pos ((Nat.clog_le_iff_le_pow hl.one_lt).mpr he)
    exact ⟨l, hl, hd, lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.sub_le_sub_right hle 1)) hfit⟩

-- Test both sides of the boundary with kernel reduction.
private theorem check_value {G E n : ℕ} (hE : 4 * G ^ 2 ≤ 2 ^ E) (hn : 0 < n)
    (hhi : ∀ q < G, 2 ≤ q → ∃ l < G, l.Prime ∧ l ∣ q ∧
      ∃ e ≤ E, 4 * G ^ 2 ≤ l ^ e ∧ q * (l ^ e - 1) < n + 1)
    (hlo : ¬ (∀ q < G, 2 ≤ q → ∃ l < G, l.Prime ∧ l ∣ q ∧
      ∃ e ≤ E, 4 * G ^ 2 ≤ l ^ e ∧ q * (l ^ e - 1) < n)) :
    threshold G = n := by
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((threshold_test hE (Nat.succ_pos n)).mpr hhi))
    (Nat.not_lt.mp fun h => hlo ((threshold_test hE hn).mp h))

example : threshold 2 = 0 := by decide +kernel
theorem threshold_three : threshold 3 = 126 := by apply check_value (E := 6) <;> decide +kernel
example : threshold 4 = 240 := by apply check_value (E := 6) <;> decide +kernel
example : threshold 5 = 726 := by apply check_value (E := 7) <;> decide +kernel
example : threshold 6 = 3120 := by apply check_value (E := 8) <;> decide +kernel
example : threshold 10 = 16800 := by apply check_value (E := 9) <;> decide +kernel

-- The last failure and first success for G = 3.
example : ¬ Universal 3 126 (modulus 3) ∧ Universal 3 127 (modulus 3) := by
  rw [exact_threshold (by decide) (by decide), exact_threshold (by decide) (by decide),
    threshold_three]
  decide

end Erdos169
