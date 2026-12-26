import Erdos169.Obstruction
import Erdos169.Quadratic
import Erdos169.Translate

/-!
# Loss from deleting whole blocks

For k = 1024 G² the worst-case fraction of blocks that must be removed
is between 1/(3072 G) and 1/(2 G). The lower bound permits the thinning
to depend on both input alphabets. The upper bound uses a translate of
one periodic pattern.
-/

namespace Erdos169
open Finset

/-- When k ≥ q², exactly q − 1 disjoint runs of length ⌈k/q⌉ fit in k − 1 cells. -/
private theorem run_count {q k : ℕ} (hq : 0 < q) (hk : q ^ 2 ≤ k) :
    (k - 1) / (k ⌈/⌉ q) = q - 1 := by
  let L := k ⌈/⌉ q
  have hb : k ≤ q * L := (ceilDiv_le_iff_le_mul hq).mp le_rfl
  have hqL : q ≤ L := Nat.le_of_mul_le_mul_left
    (by rw [← pow_two]; exact hk.trans hb) hq
  have hL : 0 < L := hq.trans_le hqL
  have hk0 : 0 < k := (Nat.pow_pos hq).trans_le hk
  have hu : L * q ≤ k + q - 1 := by
    unfold L
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_mul_le_self _ _
  have hlo : q - 1 ≤ (k - 1) / L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm q L]
    omega
  have hhi : (k - 1) / L < q := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
  change (k - 1) / L = q - 1
  omega

/-- At quadratic length there is an admissible pair of finite alphabets
forcing at least G − 2 deletions, a fraction of at least 1/(3072 G). -/
theorem whole_block_loss_lower {G : ℕ} (hG : 3 ≤ G) :
    let k := 1024 * G ^ 2
    ∃ (M N : ℕ) (A Z : Finset ℕ), 0 < N ∧ N ≤ M ∧ M ≤ (M - N) * G ∧
      (A : Set ℕ) ⊆ Set.Iio N ∧ Free k A ∧ Free k Z ∧ Z.card = k - 1 ∧
      ∀ W : Finset ℕ, Free k (Blocks M A W) →
        G - 2 ≤ (Z \ W).card ∧ Z.card ≤ 3072 * G * (Z \ W).card := by
  intro k
  have hg2 : G ≤ G ^ 2 := Nat.le_self_pow (by decide) _
  have hkg : G - 1 < k := by unfold k; omega
  have hq2 : (G - 1) ^ 2 ≤ k :=
    (Nat.pow_le_pow_left (Nat.sub_le G 1) 2).trans (by unfold k; omega)
  obtain ⟨hn, hnm, hgap, hsub, ha, hz, hc, hmiss⟩ := whole_block_obstruction hG hkg
  refine ⟨_, _, _, _, hn, hnm, hgap, hsub, ha, hz, hc, ?_⟩
  intro W hf
  have hlo := hmiss W hf
  rw [run_count (by omega : 0 < G - 1) hq2] at hlo
  refine ⟨hlo, ?_⟩
  rw [hc]
  apply (Nat.sub_le _ 1).trans
  change 1024 * G ^ 2 ≤ _
  calc
    _ = 1024 * G * G := by ring
    _ ≤ 1024 * G * (3 * (G - 2)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3072 * G * (G - 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hlo

/-- Uniform weights turn any good pattern of density at most 1/(3G)
into a thinning that removes at most a 1/(2G) fraction of the blocks. -/
theorem whole_block_loss_of_good {G k R M N : ℕ} {B Z : Finset ℕ} {A : Set ℕ}
    (hG : 2 ≤ G) (hR : 0 < R) (hB : 3 * G * B.card ≤ R) (good : Good G k R B)
    (hN : 0 < N) (hgap : M ≤ (M - N) * G) (hNM : N ≤ M)
    (hsub : A ⊆ Set.Iio N) (hA : Free k A) (hZ : Free k Z) :
    ∃ W ⊆ Z, Free k (Blocks M A W) ∧ 2 * G * (Z \ W).card ≤ Z.card := by
  obtain ⟨t, W, hw, hcount⟩ := retain_avoid hG hR hB Z
  have hW : W ⊆ Z := fun _ hx => (hw hx).1
  refine ⟨W, hW, ?_, ?_⟩
  · intro x d hd hall
    exact good M N A Z t hN hgap hNM hsub hA hZ x d hd
      (fun i hi => ⟨(hall i hi).1, hw (hall i hi).2⟩)
  · rw [card_sdiff_of_subset hW, Nat.mul_sub]
    rw [Nat.sub_mul, Nat.one_mul] at hcount
    omega

/-- The matching upper bound holds on every admissible input, throughout
the entire range k ≥ 1024 G². -/
theorem whole_block_loss_upper {G k M N : ℕ} {Z : Finset ℕ} {A : Set ℕ}
    (hG : 2 ≤ G) (hk : 1024 * G ^ 2 ≤ k)
    (hN : 0 < N) (hgap : M ≤ (M - N) * G) (hNM : N ≤ M)
    (hsub : A ⊆ Set.Iio N) (hA : Free k A) (hZ : Free k Z) :
    ∃ W ⊆ Z, Free k (Blocks M A W) ∧ 2 * G * (Z \ W).card ≤ Z.card := by
  obtain ⟨R, B, hR, _, hB, good⟩ := quadratic_good hG hk
  exact whole_block_loss_of_good hG hR hB good hN hgap hNM hsub hA hZ

end Erdos169
