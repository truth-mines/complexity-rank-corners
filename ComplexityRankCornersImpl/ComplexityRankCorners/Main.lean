module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Corner
public import ComplexityRankCornersImpl.ComplexityRankCorners.Equivalence
public import ComplexityRankCornersImpl.ComplexityRankCorners.Hereditary

/-!
# Complexity rank at most one passes to corners

This answers Question 6.7 of Jaime and Willett, *Complexity rank for C⋆-algebras*, for `α = 1`.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

/-- **Complexity rank at most one passes to corners.** If a unital C⋆-algebra `A` has complexity rank
at most one, then so has `p A p` for every projection `p ∈ A`. -/
theorem ComplexityRankLEOne.corner (hA : ComplexityRankLEOne A) {p : A} (hp : IsStarProjection p) :
    ComplexityRankLEOne (Corner hp) :=
  complexityRankLEOne_iff.2 ((complexityRankLEOne_iff.1 hA).of_hereditary (Corner.incl hp)
    Corner.incl_injective Corner.mem_range_incl)

end ComplexityRankCornersImpl.ComplexityRankCorners
