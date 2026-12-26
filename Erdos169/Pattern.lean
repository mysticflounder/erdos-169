import Erdos169.Basic

namespace Erdos169

/-- Quotient sequence, represented by a rational slope and an integral offset. -/
def word (R z a p q i : ℕ) : ℕ := (z + (a + i * p) / q) % R

/-- A residue pattern translated by t removes entire columns. -/
def avoid (R t : ℕ) (B : Finset ℕ) (Z : Set ℕ) : Set ℕ :=
  {z | z ∈ Z ∧ (z+t)%R ∉ B}

/-- The same pattern works at all eligible radices and after every translation. -/
def Good (G k R : ℕ) (B : Finset ℕ) : Prop :=
  ∀ (M N : ℕ) (A Z : Set ℕ) (t : ℕ), 0 < N → M ≤ (M-N)*G → N ≤ M →
    A ⊆ Set.Iio N → Free k A → Free k Z → Free k (Blocks M A (avoid R t B Z))

end Erdos169
