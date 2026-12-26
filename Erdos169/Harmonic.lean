import Erdos169.Translate
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Harmonic lower bounds from whole-block deletion

The proof uses only finite progression-free sets. For every real upper bound
on their reciprocal sums, their real supremum exists and obeys the stated
inequality. No finiteness theorem for the Erdős reciprocal-sum problem is
required. As usual, the natural number zero contributes zero to the sum.
-/

namespace Erdos169

open Finset

noncomputable def mass (S : Finset ℕ) : ℝ := ∑ x ∈ S, (x : ℝ)⁻¹

private noncomputable def tailWeight (z : ℕ) : ℝ := ((z : ℝ) + 1)⁻¹

/-- The harmonic sum up to N−1 dominates log N. -/
theorem log_le_mass (N : ℕ) : Real.log N ≤ mass (range N) := by
  unfold mass
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have h : (0 : ℝ) < n := by exact_mod_cast hn
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + (1 : ℝ)) / n by positivity)
    rw [Real.log_div (by positivity) h.ne',
      show ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ by field_simp; ring] at ht
    linarith

/-- Centre the positive part of S at zero. Removing the new zero costs
at most one unit of shifted harmonic weight. -/
private theorem centre_tail {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ) (hs : Free k S) :
    ∃ T : Finset ℕ, 0 ∉ T ∧ Free k (↑(insert 0 T : Finset ℕ)) ∧
      mass S - 1 ≤ ∑ z ∈ T, tailWeight z := by
  let E := S.erase 0
  have hm : mass E = mass S := by
    by_cases h : 0 ∈ S
    · simpa [mass, E] using sum_erase_add S (fun i => (i : ℝ)⁻¹) h
    · rw [show E = S from erase_eq_of_notMem h]
  rw [← hm]
  by_cases hne : E.Nonempty
  · let m := E.min' hne
    let f (x : ℕ) := x - m
    let U := E.image f
    have hp : 0 < m := Nat.pos_of_ne_zero (mem_erase.mp (E.min'_mem hne)).1
    have hmin (x : ℕ) (hx : x ∈ E) : m ≤ x := E.min'_le x hx
    have hzero : 0 ∈ U := mem_image.mpr ⟨m, E.min'_mem hne, Nat.sub_self m⟩
    refine ⟨U.erase 0, notMem_erase _ _, ?_, ?_⟩
    · rw [insert_erase hzero]
      intro x d hd hall
      apply hs (x + m) d hd
      intro i hi
      obtain ⟨y, hy, he⟩ := mem_image.mp (hall i hi)
      have := hmin y hy
      unfold f at he
      rw [show x + m + i * d = y by omega]
      exact (mem_erase.mp hy).2
    · have hinj : Set.InjOn f (E : Set ℕ) := by
        intro i hi j hj hij
        have h₁ := hmin i hi
        have h₂ := hmin j hj
        unfold f at hij
        omega
      have hwt : mass E ≤ ∑ z ∈ U, tailWeight z := by
        unfold U mass
        rw [sum_image hinj]
        apply sum_le_sum
        intro i hi
        unfold tailWeight f
        apply inv_anti₀ (by positivity)
        have := hmin i hi
        exact_mod_cast (show i - m + 1 ≤ i by omega)
      have he := sum_erase_add U tailWeight hzero
      rw [show tailWeight 0 = 1 by simp [tailWeight]] at he
      linarith
  · rw [not_nonempty_iff_eq_empty.mp hne]
    refine ⟨∅, by simp, ?_, by simp [mass]⟩
    intro x d hd hall
    have hx : x + d = 0 := by simpa using hall 1 (by omega)
    omega

/-- The harmonic contribution from the products with upper digits 0 and U. -/
private theorem class_mass {k M : ℕ} {A U : Finset ℕ} {f : ℝ}
    (hf : ∀ S : Finset ℕ, Free k S → mass S ≤ f)
    (hM : 0 < M) (hA : A ⊆ range M) (hu : 0 ∉ U)
    (hfree : Free k (Blocks M A (↑(insert 0 U : Finset ℕ)))) :
    ∑ a ∈ A, ((a : ℝ)⁻¹ + (M : ℝ)⁻¹ * ∑ z ∈ U, tailWeight z) ≤ f := by
  let W := insert 0 U
  let encode (v : ℕ × ℕ) := v.1 + M * v.2
  let decode (n : ℕ) := (n % M, n / M)
  have hinv (v : ℕ × ℕ) (hv : v ∈ A ×ˢ W) : decode (encode v) = v := by
    have h := mem_range.mp (hA (mem_product.mp hv).1)
    simp only [decode, encode, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hM,
      Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.zero_add, Prod.mk.eta]
  have hinj : Set.InjOn encode (↑(A ×ˢ W) : Set (ℕ × ℕ)) := by
    intro u hu v hv e
    exact (hinv u hu).symm.trans ((congrArg decode e).trans (hinv v hv))
  have hs : Free k ((A ×ˢ W).image encode) := by
    intro x d hd hall
    apply hfree x d hd
    intro i hi
    obtain ⟨v, hv, e⟩ := mem_image.mp (hall i hi)
    change (decode (x + i * d)).1 ∈ A ∧ (decode (x + i * d)).2 ∈ W
    rw [← e, hinv v hv]
    exact mem_product.mp hv
  refine le_trans ?_ (hf _ hs)
  unfold mass
  rw [sum_image hinj, sum_product]
  apply sum_le_sum
  intro a ha
  unfold W
  rw [sum_insert hu, mul_sum]
  simp only [encode, Nat.mul_zero, Nat.add_zero]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro z hz
  have hzpos : 0 < z := Nat.pos_of_ne_zero (fun h => hu (h ▸ hz))
  have hpos : (0 : ℝ) < ↑(a + M * z) := by positivity
  unfold tailWeight
  rw [← mul_inv]
  apply inv_anti₀ hpos
  push_cast
  rw [mul_add, mul_one, add_comm (↑a : ℝ)]
  exact add_le_add le_rfl (by exact_mod_cast (mem_range.mp (hA ha)).le)

/-- A weighted deletion rule on upper digits. It may depend on T but
the same upper digits must work for every colour class. -/
def Retains (G k : ℕ) : Prop :=
  ∀ T : Finset ℕ, 0 ∉ T → Free k (↑(insert 0 T : Finset ℕ)) →
    ∃ U : Finset ℕ, 0 ∉ U ∧
      (2 * (G : ℝ) - 1) * (∑ z ∈ T, ((z : ℝ) + 1)⁻¹) ≤
        2 * (G : ℝ) * (∑ z ∈ U, ((z : ℝ) + 1)⁻¹) ∧
      ∀ (M N : ℕ) (A : Set ℕ), 0 < N → M ≤ (M - N) * G → N ≤ M →
        A ⊆ Set.Iio N → Free k A → Free k (Blocks M A (↑(insert 0 U : Finset ℕ)))

theorem retains_of_good {G k R : ℕ} {B : Finset ℕ}
    (hG : 2 ≤ G) (hR : 0 < R) (hb : 3 * G * B.card ≤ R)
    (hgood : Good G k R B) : Retains G k := by
  intro T ht hfree
  obtain ⟨t, htR, htb, hwt⟩ :=
    weighted_avoid hG hR hb T tailWeight (fun z => by unfold tailWeight; positivity)
  let U := T.filter (fun z => (z + t) % R ∉ B)
  refine ⟨U, fun h => ht (mem_filter.mp h).1, hwt, ?_⟩
  intro M N A hN hgap hNM hA hfa x d hd hall
  apply hgood M N A (↑(insert 0 T : Finset ℕ)) t hN hgap hNM hA hfa hfree x d hd
  intro i hi
  refine ⟨(hall i hi).1, ?_⟩
  rcases mem_insert.mp (hall i hi).2 with he | h
  · rw [he]
    exact ⟨mem_insert_self _ _, by rwa [Nat.zero_add, Nat.mod_eq_of_lt htR]⟩
  · exact ⟨mem_insert_of_mem (mem_filter.mp h).1, (mem_filter.mp h).2⟩

/-- The colouring excludes a monochromatic k-term progression in [0,N). -/
def ColourFree {r : ℕ} (k N : ℕ) (c : ℕ → Fin r) : Prop :=
  ∀ j : Fin r, Free k ((range N).filter (fun i => c i = j))

/-- The one-step estimate after summing over the r colours. -/
private theorem sum_classes {G k N M r : ℕ} {U : Finset ℕ} {f : ℝ}
    (hf : ∀ S : Finset ℕ, Free k S → mass S ≤ f)
    (hN : 0 < N) (hgap : M ≤ (M - N) * G) (hNM : N ≤ M) (hu : 0 ∉ U)
    (hprod : ∀ (M N : ℕ) (A : Set ℕ), 0 < N → M ≤ (M - N) * G → N ≤ M →
      A ⊆ Set.Iio N → Free k A → Free k (Blocks M A (↑(insert 0 U : Finset ℕ))))
    (c : ℕ → Fin r) (hc : ColourFree k N c) :
    mass (range N) + N * ((M : ℝ)⁻¹ * ∑ z ∈ U, tailWeight z) ≤ (r : ℝ) * f := by
  let w := fun a : ℕ => (a : ℝ)⁻¹ + (M : ℝ)⁻¹ * ∑ z ∈ U, tailWeight z
  have hclass (j : Fin r) : ∑ a ∈ (range N).filter (fun i => c i = j), w a ≤ f := by
    have hsub := filter_subset (fun i => c i = j) (range N)
    exact class_mass hf (hN.trans_le hNM) (hsub.trans (range_mono hNM)) hu
      (hprod M N _ hN hgap hNM (fun _ h => mem_range.mp (hsub h)) (hc j))
  have h := sum_le_sum (s := univ) (fun j _ => hclass j)
  rw [sum_fiberwise (range N) c w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold w at h
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
  exact h

/-- Rounding the radix up preserves the required coefficient when N ≥ 2G. -/
private theorem radix_coefficient {G N M : ℕ} (hG : 2 ≤ G) (hN : 2 * G ≤ N)
    (hM : M = radix G N) :
    (2 * (G : ℝ)) * M * (1 - 2 / (G : ℝ)) ≤ N * (2 * (G : ℝ) - 1) := by
  have hNM : N ≤ M := (radix_gap hG hM.ge).1
  have hmin : (G - 1) * (M - 1) < G * N := by
    by_contra! h
    have h' := (radix_le_iff hG).mpr h
    omega
  have hg : (2 : ℝ) ≤ G := by exact_mod_cast hG
  have hn : (2 : ℝ) * G ≤ N := by exact_mod_cast hN
  have hnm : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hm : ((G : ℝ) - 1) * ((M : ℝ) - 1) < G * (N : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ G),
      ← Nat.cast_sub (by omega : 1 ≤ M)]
    exact_mod_cast hmin
  have hg' : (0 : ℝ) < G := by linarith
  rw [show 2 * (G : ℝ) * M * (1 - 2 / (G : ℝ)) = 2 * G * (M : ℝ) - 4 * M by
    field_simp; ring]
  nlinarith

private theorem harmonic_step {G k r N : ℕ} {f : ℝ}
    (hG : 2 ≤ G) (hk : 2 ≤ k) (hN : 2 * G ≤ N) (hretain : Retains G k)
    (c : ℕ → Fin r) (hc : ColourFree k N c)
    (hf : ∀ S : Finset ℕ, Free k S → mass S ≤ f)
    (S : Finset ℕ) (hs : Free k S) :
    Real.log N - 1 + (1 - 2 / (G : ℝ)) * mass S ≤ (r : ℝ) * f := by
  let M := radix G N
  have hn : 0 < N := by omega
  obtain ⟨hnm, hgap⟩ := radix_gap hG (show radix G N ≤ M from le_rfl)
  have hmr : (0 : ℝ) < M := by exact_mod_cast hn.trans_le hnm
  have hg : (2 : ℝ) ≤ G := by exact_mod_cast hG
  have hgp : (0 : ℝ) < G := by linarith
  have hγ : 0 ≤ 1 - 2 / (G : ℝ) := sub_nonneg.mpr ((div_le_one hgp).mpr hg)
  obtain ⟨T, ht, hft, hwt⟩ := centre_tail hk S hs
  obtain ⟨U, hu, hw, hprod⟩ := hretain T ht hft
  let t := ∑ z ∈ T, tailWeight z
  let u := ∑ z ∈ U, tailWeight z
  change (2 * (G : ℝ) - 1) * t ≤ 2 * (G : ℝ) * u at hw
  have htpos : 0 ≤ t := sum_nonneg (fun z _ => by unfold tailWeight; positivity)
  have hcoef := radix_coefficient hG hN (show M = radix G N from rfl)
  have htail : (1 - 2 / (G : ℝ)) * t ≤ (N : ℝ) * ((M : ℝ)⁻¹ * u) := by
    rw [← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ hmr]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * G by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hcoef htpos,
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) N)]
  have hsum := sum_classes hf hn hgap hnm hu hprod c hc
  have hmass := (mul_le_mul_of_nonneg_left hwt hγ).trans htail
  have hone : 1 - 2 / (G : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  change mass (range N) + N * ((M : ℝ)⁻¹ * u) ≤ (r : ℝ) * f at hsum
  linarith only [hmass, hone, hsum, log_le_mass N]

/-- A lower bound on every real cap on the masses of k-free finite sets.
The use of a supremum below is internal, so no global finiteness assumption
about the reciprocal-sum problem is needed in addition to the given cap. -/
theorem harmonic_of_retains {G k r N : ℕ} {f : ℝ}
    (hG : 2 ≤ G) (hk : 2 ≤ k) (hr : 2 ≤ r) (hN : 2 * G ≤ N)
    (hretain : Retains G k) (c : ℕ → Fin r) (hc : ColourFree k N c)
    (hf : ∀ S : Finset ℕ, Free k S → mass S ≤ f) :
    (Real.log N - 1) / ((r : ℝ) - 1 + 2 / (G : ℝ)) ≤ f := by
  let F := {a : ℝ | ∃ S : Finset ℕ, Free k S ∧ mass S = a}
  have hz : (0 : ℝ) ∈ F := by
    refine ⟨∅, ?_, by simp [mass]⟩
    intro x d _ h
    exact notMem_empty _ (h 0 (by omega))
  have hcap : f ∈ upperBounds F := by
    rintro _ ⟨S, hs, rfl⟩
    exact hf S hs
  obtain ⟨g, hg⟩ := Real.exists_isLUB (show F.Nonempty from ⟨0, hz⟩) ⟨f, hcap⟩
  have hfg (S : Finset ℕ) (h : Free k S) : mass S ≤ g := hg.1 ⟨S, h, rfl⟩
  let γ := 1 - 2 / (G : ℝ)
  have hstep (a : ℝ) (ha : a ∈ F) : Real.log N - 1 + γ * a ≤ (r : ℝ) * g := by
    obtain ⟨S, hs, rfl⟩ := ha
    exact harmonic_step hG hk hN hretain c hc hfg S hs
  have hGr : (2 : ℝ) ≤ G := by exact_mod_cast hG
  have hGp : (0 : ℝ) < G := by linarith
  have hγ : 0 ≤ γ := sub_nonneg.mpr ((div_le_one hGp).mpr hGr)
  have hlim : Real.log N - 1 + γ * g ≤ (r : ℝ) * g := by
    rcases hγ.eq_or_lt with he | hpos
    · simpa only [← he, zero_mul] using hstep 0 hz
    · have hle : g ≤ (r * g - (Real.log N - 1)) / γ := by
        apply hg.2
        intro a ha
        apply (le_div_iff₀ hpos).mpr
        linarith only [hstep a ha]
      linarith only [(le_div_iff₀ hpos).mp hle]
  refine le_trans ?_ (hg.2 hcap)
  have hrr : (2 : ℝ) ≤ r := by exact_mod_cast hr
  apply (div_le_iff₀ (show 0 < (r : ℝ) - 1 + 2 / (G : ℝ) by
    linarith [show 0 < 2 / (G : ℝ) by positivity])).mpr
  unfold γ at hlim
  linarith only [hlim]

/-- A translated periodic rule of the indicated density gives the harmonic
estimate at every interval length admitting a suitable colouring. -/
theorem harmonic_of_good {G k r N R : ℕ} {B : Finset ℕ} {f : ℝ}
    (hG : 2 ≤ G) (hk : 2 ≤ k) (hr : 2 ≤ r) (hN : 2 * G ≤ N)
    (hR : 0 < R) (hb : 3 * G * B.card ≤ R) (hgood : Good G k R B)
    (c : ℕ → Fin r) (hc : ColourFree k N c)
    (hf : ∀ S : Finset ℕ, Free k S → mass S ≤ f) :
    (Real.log N - 1) / ((r : ℝ) - 1 + 2 / (G : ℝ)) ≤ f :=
  harmonic_of_retains hG hk hr hN (retains_of_good hG hR hb hgood) c hc hf

/-- W is the first length for which no r-colouring avoids monochromatic k-APs.
The colour of a natural number outside the indicated range plays no role. -/
def IsVDW (r k W : ℕ) : Prop :=
  IsLeast {n : ℕ | ∀ c : ℕ → Fin r, ¬ ColourFree k n c} W

/-- The forcing interval has room for a progression when colours are available. -/
theorem IsVDW.length_le {r k W : ℕ} (hW : IsVDW r k W) (hr : 0 < r) : k ≤ W := by
  by_contra! h
  apply hW.1 (fun _ => ⟨0, hr⟩)
  intro j x d hd hall
  have hlast := Finset.mem_range.mp (Finset.mem_filter.mp (hall (k - 1) (by omega))).1
  have hstep := Nat.mul_le_mul_left (k - 1) hd
  rw [Nat.mul_one] at hstep
  omega

/-- Specialise the finite bound one step before the first forcing length. -/
theorem harmonic_at_vdw {G k r W : ℕ} {f : ℝ} (hG : 2 ≤ G) (hk : 2 * G < k)
    (hr : 2 ≤ r) (hW : IsVDW r k W) (hretain : Retains G k)
    (hf : ∀ S : Finset ℕ, Free k S → mass S ≤ f) :
    (Real.log (↑(W - 1 : ℕ) : ℝ) - 1) / ((r : ℝ) - 1 + 2 / (G : ℝ)) ≤ f := by
  have hkW := hW.length_le (by omega)
  have hex : ∃ c : ℕ → Fin r, ColourFree k (W - 1) c := by
    by_contra! h
    have hmin := hW.2 (show W - 1 ∈ {n : ℕ | ∀ c : ℕ → Fin r, ¬ ColourFree k n c} from h)
    omega
  obtain ⟨c, hc⟩ := hex
  exact harmonic_of_retains hG (by omega) hr (by omega) hretain c hc hf

end Erdos169
