import Erdos169.Upper
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring

/-!
# The finite product inequality

We choose one small fiber for each forbidden residue and bound their union.
All cardinality bounds use natural numbers, with denominators cleared.
-/

namespace Erdos169

open Finset

/-- All progression-free subsets of the initial interval starting at zero. -/
noncomputable def freeFamily (k N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (range N).powerset.filter (fun A => Free k (A : Set ℕ))

theorem mem_freeFamily {k N : ℕ} {A : Finset ℕ} :
    A ∈ freeFamily k N ↔ A ⊆ range N ∧ Free k (A : Set ℕ) := by
  classical
  simp only [freeFamily, mem_filter, mem_powerset]

/-- The maximum size of a k-AP-free subset of [0,N). -/
noncomputable def rk (k N : ℕ) : ℕ := (freeFamily k N).sup Finset.card

theorem card_le_rk {k N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ range N) (hf : Free k (A : Set ℕ)) :
    A.card ≤ rk k N :=
  Finset.le_sup (f := Finset.card) (mem_freeFamily.mpr ⟨hA, hf⟩)

theorem exists_extremizer {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ range N ∧ Free k (A : Set ℕ) ∧ A.card = rk k N := by
  have hne : (freeFamily k N).Nonempty := by
    refine ⟨∅, mem_freeFamily.mpr ⟨empty_subset _, ?_⟩⟩
    intro x d _ hx
    exact notMem_empty _ (hx 0 hk)
  obtain ⟨A, ha, he⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨A, (mem_freeFamily.mp ha).1, (mem_freeFamily.mp ha).2, he.symm⟩

/-- Translation by one identifies the maximum with the manuscript's
one-based extremum. Both the attainment and upper bound are included. -/
theorem rk_one_based {k : ℕ} (hk : 0 < k) (N : ℕ) :
    IsGreatest {s : ℕ | ∃ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N ∧
      Free k A ∧ A.card = s} (rk k N) := by
  constructor
  · obtain ⟨A, ha, hf, hcard⟩ := exists_extremizer hk N
    refine ⟨A.image Nat.succ, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨a, h, rfl⟩ := mem_image.mp hy
      exact ⟨Nat.succ_pos _, mem_range.mp (ha h)⟩
    · intro x d hd hall
      obtain ⟨a₀, _, he₀⟩ := mem_image.mp (hall 0 hk)
      simp only [Nat.zero_mul, Nat.add_zero] at he₀
      apply hf (x - 1) d hd
      intro i hi
      obtain ⟨a, h, he⟩ := mem_image.mp (hall i hi)
      rw [show x - 1 + i * d = a by omega]
      exact h
    · rw [card_image_of_injective _ Nat.succ_injective, hcard]
  · intro s hs
    obtain ⟨A, ha, hf, rfl⟩ := hs
    have hinj : Set.InjOn (fun x : ℕ => x - 1) (A : Set ℕ) := by
      intro x hx y hy h
      have h₁ := (ha hx).1
      have h₂ := (ha hy).1
      change x - 1 = y - 1 at h
      omega
    rw [← card_image_of_injOn hinj]
    apply card_le_rk
    · intro y hy
      obtain ⟨a, h, rfl⟩ := mem_image.mp hy
      have h₁ := (ha h).1
      have h₂ := (ha h).2
      exact mem_range.mpr (by omega)
    · intro x d hd hall
      apply hf (x + 1) d hd
      intro i hi
      obtain ⟨a, h, he⟩ := mem_image.mp (hall i hi)
      have h₁ := (ha h).1
      change a - 1 = x + i * d at he
      rw [show x + 1 + i * d = a by omega]
      exact h

/-- Among the first B values, one fiber of f has size at most ⌊|Z|/B⌋.
The map is allowed to take other values as well. -/
theorem small_fiber (Z : Finset ℕ) (f : ℕ → ℕ) {B : ℕ} (hB : 0 < B) :
    ∃ c : ℕ, c < B ∧ (Z.filter (fun z => f z = c)).card ≤ Z.card / B := by
  have h : Z.card < (range B).card * (Z.card / B + 1) := by
    rw [card_range, Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hB]
    exact Nat.lt_succ_self _
  obtain ⟨c, hc, hlt⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := f) h
  exact ⟨c, mem_range.mp hc, Nat.le_of_lt_succ hlt⟩

/-- Simultaneous residue choices retaining at least 1 − 1/(2G) of Z.
We count all indices 1 through 2G, so a prime-counting estimate is unnecessary. -/
theorem retain_cells {G : ℕ} {P : ℕ → ℕ} (hG : 2 ≤ G) (hp : Powers G P)
    (Z : Finset ℕ) :
    ∃ (c : ℕ → ℕ) (W : Finset ℕ), (W : Set ℕ) ⊆ cut G P c Z ∧
      (2 * G - 1) * Z.card ≤ 2 * G * W.card := by
  have hB : 0 < 4 * G ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have h (l : ℕ) := small_fiber Z (fun z => z % P l) hB
  let c (l : ℕ) := (h l).choose
  let fiber (i : ℕ) := Z.filter (fun z => z % P (i + 1) = c (i + 1))
  let bad := (range (2 * G)).biUnion fiber
  have hbad : bad.card ≤ 2 * G * (Z.card / (4 * G ^ 2)) := by
    simpa only [card_range] using
      Finset.card_biUnion_le_card_mul (range (2 * G)) fiber (Z.card / (4 * G ^ 2))
        (fun i _ => (h (i + 1)).choose_spec.2)
  refine ⟨c, Z \ bad, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzZ, hzbad⟩ := mem_sdiff.mp hz
    refine ⟨hzZ, ?_⟩
    intro l hl hlG heq
    have hc : c l < P l := lt_of_lt_of_le (h l).choose_spec.1 (hp l hl hlG).1
    change z % P l = c l % P l at heq
    rw [Nat.mod_eq_of_lt hc] at heq
    have hlpos := hl.pos
    apply hzbad
    refine mem_biUnion.mpr ⟨l - 1, mem_range.mpr (by omega), ?_⟩
    unfold fiber
    rw [Nat.sub_add_cancel hlpos]
    exact mem_filter.mpr ⟨hzZ, heq⟩
  · have hdel : 2 * G * bad.card ≤ Z.card := by
      refine (Nat.mul_le_mul_left (2 * G) hbad).trans ?_
      rw [← Nat.mul_assoc, show 2 * G * (2 * G) = 4 * G ^ 2 by ring]
      exact Nat.mul_div_le _ _
    have htot : Z.card ≤ (Z \ bad).card + bad.card := card_le_card_sdiff_add_card
    have hmul := Nat.mul_le_mul_left (2 * G) htot
    rw [Nat.mul_add] at hmul
    rw [Nat.sub_mul, Nat.one_mul]
    omega

/-- Count independent choices of a low digit and a retained upper cell. -/
theorem block_card_le_rk {M k N₂ : ℕ} {A W : Finset ℕ} {Y : Set ℕ}
    (hM : 0 < M) (ha : A ⊆ range M) (hw : W ⊆ range N₂)
    (hy : (W : Set ℕ) ⊆ Y) (hf : Free k (Blocks M A Y)) :
    A.card * W.card ≤ rk k (M * N₂) := by
  let encode (u : ℕ × ℕ) := u.1 + M * u.2
  let decode (x : ℕ) := (x % M, x / M)
  have hinv (u : ℕ × ℕ) (hu : u ∈ A ×ˢ W) : decode (encode u) = u := by
    have huM := mem_range.mp (ha (mem_product.mp hu).1)
    simp only [decode, encode, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hM,
      Nat.mod_eq_of_lt huM, Nat.div_eq_of_lt huM, Nat.zero_add, Prod.mk.eta]
  have hinj : Set.InjOn encode (↑(A ×ˢ W) : Set (ℕ × ℕ)) := by
    intro u hu v hv he
    exact (hinv u hu).symm.trans ((congrArg decode he).trans (hinv v hv))
  rw [← card_product, ← card_image_of_injOn hinj]
  apply card_le_rk
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    rw [mem_range, Nat.mul_comm M, ← Nat.div_lt_iff_lt_mul hM]
    have he : encode u / M = u.2 := congrArg Prod.snd (hinv u hu)
    rw [he]
    exact mem_range.mp (hw (mem_product.mp hu).2)
  · intro x d hd hall
    apply hf x d hd
    intro i hi
    obtain ⟨u, hu, he⟩ := mem_image.mp (hall i hi)
    have he' : decode (x + i * d) = u := by rw [← he, hinv u hu]
    change (decode (x + i * d)).1 ∈ (A : Set ℕ) ∧ (decode (x + i * d)).2 ∈ Y
    rw [he']
    exact ⟨(mem_product.mp hu).1, hy (mem_product.mp hu).2⟩

/-- The radix is the least M with G N ≤ (G − 1) M for G ≥ 2. -/
def radix (G N : ℕ) : ℕ := (G * N) ⌈/⌉ (G - 1)

theorem radix_le_iff {G N M : ℕ} (hG : 2 ≤ G) :
    radix G N ≤ M ↔ G * N ≤ (G - 1) * M :=
  ceilDiv_le_iff_le_mul (by omega)

theorem radix_gap {G N M : ℕ} (hG : 2 ≤ G) (h : radix G N ≤ M) :
    N ≤ M ∧ M ≤ (M - N) * G := by
  have h' := (radix_le_iff hG).mp h
  have hNM : N ≤ M :=
    Nat.le_of_mul_le_mul_left (h'.trans (Nat.mul_le_mul_right M (Nat.sub_le G 1))) (by omega)
  have hM : M ≤ G * M := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right M (show 1 ≤ G by omega)
  refine ⟨hNM, ?_⟩
  rw [Nat.sub_mul, Nat.one_mul] at h'
  rw [Nat.sub_mul, Nat.mul_comm M G, Nat.mul_comm N G]
  omega

/-- The counting argument works with any moduli meeting the hypotheses
of the universal lemma and any sufficiently large radix. -/
theorem product_of_universal {G k M N₁ N₂ : ℕ} {P : ℕ → ℕ}
    (hG : 2 ≤ G) (hk : 0 < k) (hp : Powers G P) (hu : Universal G k P)
    (hN₁ : 0 < N₁) (hm : radix G N₁ ≤ M) :
    (2 * G - 1) * rk k N₁ * rk k N₂ ≤ 2 * G * rk k (M * N₂) := by
  obtain ⟨hNM, hgap⟩ := radix_gap hG hm
  obtain ⟨A, ha, hfa, hca⟩ := exists_extremizer hk N₁
  obtain ⟨Z, hz, hfz, hcz⟩ := exists_extremizer hk N₂
  obtain ⟨c, W, hw, hcw⟩ := retain_cells hG hp Z
  have ha' : (A : Set ℕ) ⊆ Set.Iio N₁ := fun _ hx => mem_range.mp (ha hx)
  have hf := hu M N₁ A Z c hN₁ hgap hNM ha' hfa hfz
  have hwr : W ⊆ range N₂ := fun _ hx => hz (hw hx).1
  have har : A ⊆ range M := ha.trans (range_mono hNM)
  have hcard := block_card_le_rk (hN₁.trans_le hNM) har hwr hw hf
  rw [← hca, ← hcz]
  calc
    _ = A.card * ((2 * G - 1) * Z.card) := by ring
    _ ≤ A.card * (2 * G * W.card) := Nat.mul_le_mul_left _ hcw
    _ = 2 * G * (A.card * W.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

/-- Theorem 3 with the stronger quartic threshold, allowing N₂ = 0. -/
theorem product_bound {G k N₁ N₂ : ℕ} (hG : 2 ≤ G) (hk : 4 * G ^ 4 ≤ k)
    (hN₁ : 0 < N₁) :
    (2 * G - 1) * rk k N₁ * rk k N₂ ≤ 2 * G * rk k (radix G N₁ * N₂) := by
  have hg4 : 0 < G ^ 4 := Nat.pow_pos (by omega)
  have hk3 : 3 ≤ k := by omega
  have hp := powers_modulus hG
  exact product_of_universal hG (by omega) hp
    (safe_universal hG hk3 hp (quartic_safe hG hk)) hN₁ le_rfl

/-- The manuscript's Theorem 3, with the denominator 2G cleared. -/
theorem theorem_three {G k N₁ N₂ : ℕ} (hG : 2 ≤ G) (hk : 16 * G ^ 4 ≤ k)
    (hN₁ : 0 < N₁) :
    (2 * G - 1) * rk k N₁ * rk k N₂ ≤ 2 * G * rk k (radix G N₁ * N₂) :=
  product_bound hG (by omega) hN₁

/-! ## Removing the extra space between blocks -/

theorem rk_mono {k n m : ℕ} (hk : 0 < k) (h : n ≤ m) : rk k n ≤ rk k m := by
  obtain ⟨A, ha, hf, hcard⟩ := exists_extremizer hk n
  rw [← hcard]
  exact card_le_rk (ha.trans (range_mono h)) hf

theorem rk_le {k : ℕ} (hk : 0 < k) (n : ℕ) : rk k n ≤ n := by
  obtain ⟨A, ha, _, hcard⟩ := exists_extremizer hk n
  rw [← hcard]
  simpa using card_le_card ha

theorem rk_full {k n : ℕ} (h : n < k) : rk k n = n := by
  refine le_antisymm (rk_le (by omega) n) ?_
  have hf : Free k (range n : Set ℕ) := by
    intro x d hd hall
    have hi := mem_range.mp (hall n h)
    have hnd := Nat.mul_le_mul_left n (show 1 ≤ d by omega)
    omega
  simpa using card_le_rk (Finset.Subset.refl (range n)) hf

/-- Translate the right half of an extremizer down by the length of the left half. -/
theorem rk_subadditive {k : ℕ} (hk : 0 < k) (n m : ℕ) :
    rk k (n + m) ≤ rk k n + rk k m := by
  obtain ⟨A, ha, hf, hcard⟩ := exists_extremizer hk (n + m)
  rw [← hcard, ← A.filter_card_add_filter_neg_card_eq_card (fun x => x < n)]
  apply Nat.add_le_add
  · apply card_le_rk
    · exact fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    · intro x d hd hall
      exact hf x d hd (fun i hi => (mem_filter.mp (hall i hi)).1)
  · let T := A.filter (fun x => ¬ x < n)
    have hT {a : ℕ} (h : a ∈ T) : n ≤ a := Nat.le_of_not_lt (mem_filter.mp h).2
    have hinj : Set.InjOn (fun x : ℕ => x - n) (T : Set ℕ) := by
      intro x hx y hy h
      have h₁ := hT hx
      have h₂ := hT hy
      change x - n = y - n at h
      omega
    change T.card ≤ _
    rw [← card_image_of_injOn hinj]
    apply card_le_rk
    · intro y hy
      obtain ⟨a, h, rfl⟩ := mem_image.mp hy
      have h₁ := hT h
      have h₂ := mem_range.mp (ha (mem_filter.mp h).1)
      exact mem_range.mpr (by omega)
    · intro x d hd hall
      apply hf (x + n) d hd
      intro i hi
      obtain ⟨a, h, he⟩ := mem_image.mp (hall i hi)
      have h₁ := hT h
      change a - n = x + i * d at he
      rw [show x + n + i * d = a by omega]
      exact (mem_filter.mp h).1

/-- A single omitted class modulo p suffices on an interval no longer than
(k−1)p. A step divisible by p is too large, and every other step hits the class. -/
theorem rk_omit_residue {p k N : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (hN : N ≤ (k - 1) * p) : (p - 1) * N ≤ p * rk k N := by
  obtain ⟨c, hc, hfiber⟩ := small_fiber (range N) (fun z => z % p) hp.pos
  let A := (range N).filter (fun z => ¬ z % p = c)
  have hfree : Free k A := by
    intro x d hd hall
    by_cases hpd : p ∣ d
    · have hk : 0 < k := hp.pos.trans_le hpk
      have hx := mem_range.mp (mem_filter.mp (hall (k - 1) (by omega))).1
      have hlong := hN.trans (Nat.mul_le_mul_left (k - 1) (Nat.le_of_dvd hd hpd))
      omega
    · obtain ⟨j, hj, hit⟩ := orbit_hit hp.pos (hp.coprime_iff_not_dvd.mpr hpd).symm x c
      change (x + j * d) % p = c % p at hit
      rw [Nat.mod_eq_of_lt hc] at hit
      exact (mem_filter.mp (hall j (hj.trans_le hpk))).2 hit
  have hra : A.card ≤ rk k N := card_le_rk (filter_subset _ _) hfree
  have hh := (range N).filter_card_add_filter_neg_card_eq_card (fun z => z % p = c)
  rw [card_range] at hh hfiber
  have htot : N ≤ N / p + rk k N := hh.symm.le.trans (Nat.add_le_add hfiber hra)
  have hmul := Nat.mul_le_mul_left p htot
  rw [Nat.mul_add] at hmul
  have hdiv := Nat.mul_div_le N p
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- Cropping t = ⌈n/G⌉ low digits makes the remaining block fit in n.
Conversely G−3 copies of the cropped length, with padding, still fit in n. -/
theorem crop_lengths {G n : ℕ} (hG : 5 ≤ G) (hn : G ^ 2 ≤ n) :
    ∃ t : ℕ, 0 < t ∧ t < n ∧ radix G (n - t) ≤ n ∧ radix G t * (G - 3) ≤ n := by
  let t := n ⌈/⌉ G
  have hn' : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega)) hn
  have ht : n ≤ G * t := (ceilDiv_le_iff_le_mul (show 0 < G by omega)).mp le_rfl
  have ht' : G * t ≤ n + G - 1 := Nat.mul_div_le _ _
  have htpos : 0 < t := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, Nat.mul_zero] at ht
    omega
  have htn : t < n := by
    have hn2 : 2 ≤ n := by nlinarith
    have hlow : n + G ≤ G * n := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left (ht'.trans_lt (by omega))
  refine ⟨t, htpos, htn, (radix_le_iff (by omega)).mpr ?_, ?_⟩
  · rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul]
    omega
  · have hb : (G - 1) * radix G t ≤ n + 2 * G := by
      have hb' : (G - 1) * radix G t ≤ G * t + (G - 1) - 1 := Nat.mul_div_le _ _
      omega
    have hc : (G - 3) * (n + 2 * G) ≤ (G - 1) * n := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_add, Nat.one_mul,
        show G * (2 * G) = 2 * G ^ 2 by ring]
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < G - 1 by omega)
    calc
      _ = (G - 3) * ((G - 1) * radix G t) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left (G - 3) hb).trans hc

/-- Use the padded estimate twice. First bound the number lost in the cropped
interval, then multiply what remains by the other extremal set. -/
theorem exact_scale_large {G k : ℕ} (hG : 5 ≤ G) (hk : G ≤ k)
    (hprod : ∀ n m : ℕ, 0 < n →
      (2 * G - 1) * rk k n * rk k m ≤ 2 * G * rk k (radix G n * m))
    (n m : ℕ) (hn : G ^ 2 ≤ n) :
    ((G - 3) * (2 * G - 1) - 2 * G) * rk k n * rk k m ≤
      (G - 3) * (2 * G) * rk k (n * m) := by
  have hk' : 0 < k := by omega
  obtain ⟨t, ht, htn, hpad, hrep⟩ := crop_lengths hG hn
  have htail := (hprod t (G - 3) ht).trans (Nat.mul_le_mul_left _ (rk_mono hk' hrep))
  rw [rk_full (show G - 3 < k by omega), Nat.mul_comm _ (G - 3), ← Nat.mul_assoc] at htail
  have hsum := rk_subadditive hk' (n - t) t
  rw [Nat.sub_add_cancel htn.le] at hsum
  have hscaled := Nat.mul_le_mul_left ((G - 3) * (2 * G - 1)) hsum
  rw [Nat.mul_add] at hscaled
  have hkeep : ((G - 3) * (2 * G - 1) - 2 * G) * rk k n ≤
      (G - 3) * (2 * G - 1) * rk k (n - t) := by
    rw [Nat.sub_mul]
    omega
  have hbase := (hprod (n - t) m (by omega)).trans
    (Nat.mul_le_mul_left _ (rk_mono hk' (Nat.mul_le_mul_right m hpad)))
  calc
    _ ≤ _ := Nat.mul_le_mul_right (rk k m) hkeep
    _ = (G - 3) * ((2 * G - 1) * rk k (n - t) * rk k m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (G - 3) hbase
    _ = _ := by ring

/-- A padded bound with loss 1/(2G) gives a bound on the original interval
of length nm, with loss 1/(2G) + 1/(G−3). -/
theorem exact_scale_of_product {G k : ℕ} (hG : 5 ≤ G) (hk : 2 * G ^ 2 ≤ k)
    (hprod : ∀ n m : ℕ, 0 < n →
      (2 * G - 1) * rk k n * rk k m ≤ 2 * G * rk k (radix G n * m))
    (n m : ℕ) :
    ((G - 3) * (2 * G - 1) - 2 * G) * rk k n * rk k m ≤
      (G - 3) * (2 * G) * rk k (n * m) := by
  have hq : 2 * G ≤ G ^ 2 := by nlinarith
  have hk' : G ≤ k := by omega
  rcases le_or_gt (G ^ 2) n with hn | hn
  · exact exact_scale_large hG hk' hprod n m hn
  rcases le_or_gt (G ^ 2) m with hm | hm
  · rw [Nat.mul_right_comm _ (rk k n) (rk k m), Nat.mul_comm n m]
    exact exact_scale_large hG hk' hprod m n hm
  -- Small factors fit below (k−1)p, so one forbidden residue suffices.
  obtain ⟨p, hp, hpG, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul (G ^ 2) (by omega)
  have hlen : n * m ≤ (k - 1) * p := Nat.mul_le_mul (by omega) (by omega)
  have hres := rk_omit_residue hp (hpk.trans hk) hlen
  have hsmall : (2 * G - 1) * (n * m) ≤ 2 * G * rk k (n * m) := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    have hratio : p * (2 * G - 1) ≤ 2 * G * (p - 1) := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.mul_comm p]
      omega
    calc
      _ = (p * (2 * G - 1)) * (n * m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hratio
      _ = 2 * G * ((p - 1) * (n * m)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hres
      _ = _ := by ring
  rw [rk_full (show n < k by omega), rk_full (show m < k by omega), Nat.mul_assoc]
  calc
    _ ≤ _ := Nat.mul_le_mul_right (n * m) (Nat.sub_le ((G - 3) * (2 * G - 1)) (2 * G))
    _ = (G - 3) * ((2 * G - 1) * (n * m)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsmall
    _ = _ := by ring

/-- Exact-scale product estimate at the improved quartic threshold. -/
theorem exact_scale_quartic {G k : ℕ} (hG : 5 ≤ G) (hk : 4 * G ^ 4 ≤ k) (n m : ℕ) :
    ((G - 3) * (2 * G - 1) - 2 * G) * rk k n * rk k m ≤
      (G - 3) * (2 * G) * rk k (n * m) := by
  have hsq : G ^ 2 ≤ G ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  exact exact_scale_of_product hG (by omega)
    (fun _ _ hn => product_bound (by omega) hk hn) n m

end Erdos169
