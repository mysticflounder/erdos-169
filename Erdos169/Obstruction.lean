import Erdos169.Basic
import Mathlib.Algebra.Order.Floor.Div

/-!
# A lower bound for every rule that deletes whole blocks

At radix qG the low digits 0, G, …, (q−1)G concatenate into one progression
through any uninterrupted run of upper digits. Counting disjoint runs gives
a lower bound on the deletions required even when the retained set can be
chosen after seeing both alphabets.
-/

namespace Erdos169

open Finset

private theorem free_of_small_card {k : ℕ} {s : Finset ℕ} (hs : s.card < k) :
    Free k (s : Set ℕ) := by
  intro x d hd hall
  have hinj : Function.Injective (fun i : ℕ => x + i * d) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  have hsub : (range k).image (fun i => x + i * d) ⊆ s := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact hall i (mem_range.mp hi)
  have h := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_range] at h
  exact hs.not_ge h

/-- A run of length L with Lq ≥ k cannot survive intact. -/
theorem missing_in_run {q G k L : ℕ} {W : Finset ℕ}
    (hq : 0 < q) (hG : 0 < G) (hlen : k ≤ L * q)
    (hf : Free k (Blocks (q * G) ((range q).image (fun i => i * G)) W))
    (a : ℕ) : ∃ j : ℕ, j < L ∧ a + j ∉ W := by
  by_contra h
  have hrun (j : ℕ) (hj : j < L) : a + j ∈ W := by
    by_contra hm
    exact h ⟨j, hj, hm⟩
  apply hf (q * a * G) G hG
  intro i hi
  rw [← Nat.add_mul]
  constructor
  · rw [Nat.mul_mod_mul_right, Nat.mul_add_mod]
    exact mem_image.mpr ⟨i % q, mem_range.mpr (Nat.mod_lt i hq), rfl⟩
  · rw [Nat.mul_div_mul_right _ _ hG, Nat.mul_add_div hq]
    exact hrun (i / q) ((Nat.div_lt_iff_lt_mul hq).mpr (hi.trans_le hlen))

/-- Each complete length-L run in the partition of [0,n) has a missing
index. Dividing the missing indices by L recovers every run number. -/
theorem disjoint_run_bound {L n : ℕ} {W : Finset ℕ} (hL : 0 < L)
    (hmiss : ∀ a : ℕ, ∃ j : ℕ, j < L ∧ a + j ∉ W) :
    n / L ≤ (range n \ W).card := by
  have hsub : range (n / L) ⊆ (range n \ W).image (fun z => z / L) := by
    intro i hi
    have hb : (i + 1) * L ≤ n := (Nat.le_div_iff_mul_le hL).mp (mem_range.mp hi)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i L] at hb
    obtain ⟨j, hj, hm⟩ := hmiss (L * i)
    refine mem_image.mpr ⟨L * i + j, mem_sdiff.mpr ⟨mem_range.mpr (by omega), hm⟩, ?_⟩
    rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hj, Nat.add_zero]
  simpa only [card_range] using (card_le_card hsub).trans card_image_le

/-- The explicit obstruction at q = G − 1. The last inequality counts
the original blocks absent from W. It applies even if W is allowed to
include extra indices outside the initial interval. -/
theorem whole_block_obstruction {G k : ℕ} (hG : 3 ≤ G) (hk : G - 1 < k) :
    let q := G - 1
    let M := q * G
    let N := q * (G - 1)
    let A := (range q).image (fun i => i * G)
    let Z := range (k - 1)
    0 < N ∧ N ≤ M ∧ M ≤ (M - N) * G ∧ (A : Set ℕ) ⊆ Set.Iio N ∧
    Free k (A : Set ℕ) ∧ Free k (Z : Set ℕ) ∧ Z.card = k - 1 ∧
    ∀ W : Finset ℕ, Free k (Blocks M A W) → (k - 1) / (k ⌈/⌉ q) ≤ (Z \ W).card := by
  intro q M N A Z
  have hq : 0 < q := by unfold q; omega
  have hg : 0 < G := by omega
  have hM : q ≤ M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hg
  have he : N = M - q := by unfold N M; rw [Nat.mul_sub, Nat.mul_one]
  refine ⟨Nat.mul_pos hq hq, by omega, ?_, ?_, ?_, ?_, card_range _, ?_⟩
  · rw [he, Nat.sub_sub_self hM]
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    have hb := Nat.mul_le_mul_right G (show i + 1 ≤ q from mem_range.mp hi)
    rw [Nat.add_mul, Nat.one_mul] at hb
    change i * G < N
    unfold M at he
    have : q < G := by unfold q; omega
    omega
  · apply free_of_small_card
    exact lt_of_le_of_lt card_image_le (by rw [card_range]; exact hk)
  · apply free_of_small_card
    rw [card_range]
    omega
  · intro W hf
    have hlen : k ≤ (k ⌈/⌉ q) * q := by
      rw [Nat.mul_comm]
      exact (ceilDiv_le_iff_le_mul hq).mp le_rfl
    have hL : 0 < k ⌈/⌉ q := by
      by_contra! h
      rw [show k ⌈/⌉ q = 0 by omega, Nat.zero_mul] at hlen
      omega
    exact disjoint_run_bound hL (missing_in_run hq hg hlen hf)

end Erdos169
