module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Complexity rank at most one

The definition of Jaime and Willett (*Complexity rank for C⋆-algebras*, Definitions 2.1–2.3) of a
unital C⋆-algebra of complexity rank at most one, and the form of it with unital finite-dimensional
subalgebras (Definition 1.1 there, and Definition 1.1 of Willett and Yu, *The UCT for C⋆-algebras
with finite complexity*).
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

/-- A C⋆-subalgebra `S` of `A` which is unital and *locally finite-dimensional*, that is, of
complexity rank zero. The unit of `S` need not be the unit of `A`. -/
structure IsLocallyFD (S : NonUnitalStarSubalgebra ℂ A) : Prop where
  isClosed : IsClosed (S : Set A)
  exists_unit : ∃ u ∈ S, ∀ a ∈ S, u * a = a ∧ a * u = a
  approx : ∀ X : Finset A, (∀ x ∈ X, x ∈ S) → ∀ ε : ℝ, 0 < ε →
    ∃ F ≤ S, FiniteDimensional ℂ F ∧ ∀ x ∈ X, ∃ y ∈ F, ‖x - y‖ < ε

/-- A unital C⋆-algebra `A` has *complexity rank at most one* if it decomposes over the class of
unital locally finite-dimensional C⋆-algebras: for every finite `X ⊆ A` and every `ε > 0` there are
C⋆-subalgebras `C`, `D`, `E` of `A` in this class and a positive contraction `h ∈ A` such that

* `‖[h, x]‖ < ε` for all `x ∈ X`;
* `h x ∈_ε C`, `(1 - h) x ∈_ε D` and `h (1 - h) x ∈_ε E` for all `x ∈ X`;
* `E ⊆_ε C` and `E ⊆_ε D`, that is, every element of the unit ball of `E` is within `ε` of the unit
  ball of `C` and of the unit ball of `D`;
* `h e ∈_ε E` for all `e` in the unit ball of `E`.

Positive elements are those of the form `k⋆ k`. -/
def ComplexityRankLEOne (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (C D E : NonUnitalStarSubalgebra ℂ A) (h : A),
      IsLocallyFD C ∧ IsLocallyFD D ∧ IsLocallyFD E ∧ (∃ k : A, h = star k * k) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ < ε ∧ (∃ c ∈ C, ‖h * x - c‖ < ε) ∧
        (∃ d ∈ D, ‖(1 - h) * x - d‖ < ε) ∧ ∃ e ∈ E, ‖h * (1 - h) * x - e‖ < ε) ∧
      (∀ e ∈ E, ‖e‖ ≤ 1 →
        (∃ c ∈ C, ‖c‖ ≤ 1 ∧ ‖e - c‖ < ε) ∧ ∃ d ∈ D, ‖d‖ ≤ 1 ∧ ‖e - d‖ < ε) ∧
      ∀ e ∈ E, ‖e‖ ≤ 1 → ∃ e' ∈ E, ‖h * e - e'‖ < ε

/-- The form of the definition with finite-dimensional C⋆-subalgebras `C`, `D`, `E` of `A` containing
the unit of `A`, and with `h ∈ E`. This is equivalent to `ComplexityRankLEOne`, see
`complexityRankLEOne_iff`. A `StarSubalgebra` contains the unit, and a finite-dimensional one is
closed. -/
def DecomposesOverFD (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (C D E : StarSubalgebra ℂ A) (h : A),
      FiniteDimensional ℂ C ∧ FiniteDimensional ℂ D ∧ FiniteDimensional ℂ E ∧
      h ∈ E ∧ (∃ k : A, h = star k * k) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ < ε ∧ (∃ c ∈ C, ‖h * x - c‖ < ε) ∧
        (∃ d ∈ D, ‖(1 - h) * x - d‖ < ε) ∧ ∃ e ∈ E, ‖h * (1 - h) * x - e‖ < ε) ∧
      ∀ e ∈ E, ‖e‖ ≤ 1 → (∃ c ∈ C, ‖e - c‖ < ε) ∧ ∃ d ∈ D, ‖e - d‖ < ε

end ComplexityRankCornersImpl.ComplexityRankCorners
