module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DisjointGolombRulers

def IsSidonFinset (r : Finset ℕ) : Prop :=
  ∀ a ∈ r, ∀ b ∈ r, ∀ c ∈ r, ∀ d ∈ r,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def IsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) : Prop :=
  R.card = I ∧
    (∀ r ∈ R, r ⊆ A ∧ r.card = J ∧ IsSidonFinset r) ∧
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r s

def HasDGRIn (I J : ℕ) (A : Finset ℕ) : Prop :=
  ∃ R : Finset (Finset ℕ), IsDGRFamily I J A R

def IsLeastDGRScope (I J N : ℕ) : Prop :=
  0 < N ∧ HasDGRIn I J (Finset.Icc 1 N) ∧
    ∀ M : ℕ, 0 < M → M < N → ¬ HasDGRIn I J (Finset.Icc 1 M)

end DisjointGolombRulers

namespace DisjointGolombRulers

theorem disjoint_golomb_rulers :
    ¬ (∀ I J : ℕ, 0 < I → 0 < J →
      ∃ N : ℕ, IsLeastDGRScope I J N ∧
        ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → HasDGRIn I J A) := by
  sorry

end DisjointGolombRulers
