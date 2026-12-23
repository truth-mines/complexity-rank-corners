module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Idempotents
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Complexity rank and corners: rank one passes, rank two fails

Problem statement for the sharp `α ≤ 1` vs. `α = 2` dichotomy in Question 6.7 of A. Jaime and
R. Willett (*Complexity rank for C*-algebras*, Münster J. Math. 16 (2023), 51–94,
arXiv:2205.04704), which asks whether having complexity rank at most `α` passes to corners `p A p`.

All definitions match Definitions 2.1–2.3 of Jaime and Willett directly on Mathlib's
`CStarAlgebra`, `Ordinal`, and `IsIdempotentElem.Corner` interfaces:
* `LocallyFD A`: every finite subset of `A` is `ε`-approximated by a finite-dimensional
  `NonUnitalStarSubalgebra` of `A`;
* `DecomposesOver 𝒞 A`: `A` decomposes over unital C*-subalgebras in `𝒞` (modeled as unital
  C*-algebras with injective `NonUnitalStarAlgHom` embeddings into `A`) via a positive contraction
  `h = b⋆ b`, `‖h‖ ≤ 1`;
* `ComplexityRankLE α A`: the transfinite complexity-rank hierarchy `𝒟_α` defined by well-founded
  recursion on `α : Ordinal.{0}`;
* `HasComplexityRank A α`: `α` is the least ordinal with `ComplexityRankLE α A`;
* `Corner hp`: the corner `p A p` at a projection `p : A` (`IsStarProjection p`), equipped with
  its canonical unital C*-algebra structure with unit `p`.

The two audited headline theorems establish:
1. `complexityRankLE_one_corner`: for every unital C*-algebra `A` of complexity rank at most `1`
   and every projection `p ∈ A`, the corner `p A p` has complexity rank at most `1`.
2. `exists_full_corner_not_complexityRankLE_two`: there exists a unital C*-algebra `A` of
   complexity rank `2` with a full projection `p ∈ A` (`∑ i, a i * p * b i = 1`) whose corner
   `p A p` does not have complexity rank at most `2` (in particular, complexity rank is not
   invariant under Morita equivalence).
-/

@[expose] public noncomputable section

namespace ComplexityRankCorners

universe u

/-- A unital C*-algebra `A` is *locally finite-dimensional* (complexity rank `0`) if every finite
subset of `A` is within `ε` of some finite-dimensional C*-subalgebra of `A`. -/
def LocallyFD (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ F : NonUnitalStarSubalgebra ℂ A, FiniteDimensional ℂ F ∧ ∀ x ∈ X, ∃ y ∈ F, ‖x - y‖ < ε

/-- A unital C*-algebra `A` *decomposes over* a class `𝒞` of unital C*-algebras if for every
finite `X ⊆ A` and every `ε > 0` there are unital C*-algebras `C`, `D`, `E` in `𝒞`, injective
`⋆`-homomorphisms `i : C →⋆ₙₐ[ℂ] A`, `j : D →⋆ₙₐ[ℂ] A`, `k : E →⋆ₙₐ[ℂ] A`, and a positive
contraction `h ∈ A` (`h = b⋆ b`, `‖h‖ ≤ 1`) satisfying the approximate commutation, containment,
and absorption estimates of Jaime–Willett Definition 2.1. -/
def DecomposesOver (𝒞 : ∀ (B : Type u) [CStarAlgebra B], Prop) (A : Type u) [CStarAlgebra A] :
    Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (C D E : Type u) (_ : CStarAlgebra C) (_ : CStarAlgebra D) (_ : CStarAlgebra E)
      (i : C →⋆ₙₐ[ℂ] A) (j : D →⋆ₙₐ[ℂ] A) (k : E →⋆ₙₐ[ℂ] A) (h : A),
      (𝒞 C ∧ 𝒞 D ∧ 𝒞 E) ∧
      (Function.Injective i ∧ Function.Injective j ∧ Function.Injective k) ∧
      (∃ b : A, h = star b * b) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ < ε ∧ (∃ c, ‖h * x - i c‖ < ε) ∧
        (∃ d, ‖(1 - h) * x - j d‖ < ε) ∧ ∃ e, ‖h * (1 - h) * x - k e‖ < ε) ∧
      (∀ e, ‖e‖ ≤ 1 →
        (∃ c, ‖c‖ ≤ 1 ∧ ‖k e - i c‖ < ε) ∧ ∃ d, ‖d‖ ≤ 1 ∧ ‖k e - j d‖ < ε) ∧
      ∀ e, ‖e‖ ≤ 1 → ∃ e', ‖h * k e - k e'‖ < ε

/-- The class `𝒟_α` of unital C*-algebras of complexity rank at most `α` (Jaime–Willett
Definition 2.2): `LocallyFD` for `α = 0`, and decomposing over `⋃_{β < α} 𝒟_β` for `α > 0`. -/
def ComplexityRankLE (α : Ordinal.{0}) : ∀ (A : Type u) [CStarAlgebra A], Prop :=
  WellFounded.fix (C := fun _ => ∀ (A : Type u) [CStarAlgebra A], Prop)
    (wellFounded_lt (α := Ordinal.{0}))
    (fun γ rec A _ =>
      if γ = 0 then LocallyFD A
      else DecomposesOver (fun B _ => ∃ β, ∃ hβ : β < γ, rec β hβ B) A)
    α

/-- `A` has *complexity rank* `α` (Jaime–Willett Definition 2.3) if `α` is the least ordinal with
`ComplexityRankLE α A`. -/
def HasComplexityRank (A : Type u) [CStarAlgebra A] (α : Ordinal.{0}) : Prop :=
  ComplexityRankLE α A ∧ ∀ β < α, ¬ ComplexityRankLE β A

/-- The corner `p A p` of a unital C*-algebra `A` at a projection `p` (`IsStarProjection p`),
built on Mathlib's `IsIdempotentElem.Corner` with unit `p`. -/
def Corner {A : Type u} [CStarAlgebra A] {p : A} (hp : IsStarProjection p) : Type u :=
  hp.isIdempotentElem.Corner

namespace Corner

variable {A : Type u} [CStarAlgebra A] {p : A} (hp : IsStarProjection p)

instance : Ring (Corner hp) := inferInstanceAs (Ring hp.isIdempotentElem.Corner)

/-- The canonical inclusion `p A p → A`. -/
def val (x : Corner hp) : A := Subtype.val x

variable {hp}

theorem val_injective : Function.Injective (val hp) := Subtype.val_injective

theorem mem_iff {a : A} : a ∈ Set.range (val hp) ↔ p * a = a ∧ a * p = a := by
  rw [← Subsemigroup.mem_corner_iff hp.isIdempotentElem]
  exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩

theorem val_mul_left (x : Corner hp) : p * x.val = x.val := (mem_iff.1 ⟨x, rfl⟩).1

theorem val_mul_right (x : Corner hp) : x.val * p = x.val := (mem_iff.1 ⟨x, rfl⟩).2

/-- Constructor for an element of `p A p` from an element `a ∈ A` satisfying `p a = a = a p`. -/
def mk (a : A) (h : p * a = a ∧ a * p = a) : Corner hp :=
  ⟨a, (Subsemigroup.mem_corner_iff hp.isIdempotentElem).2 h⟩

/-- The inclusion `p A p →+ A` as an additive monoid homomorphism. -/
def valHom : Corner hp →+ A where
  toFun := val hp
  map_zero' := rfl
  map_add' _ _ := rfl

instance : NormedAddCommGroup (Corner hp) :=
  NormedAddCommGroup.induced (Corner hp) A valHom val_injective

instance : NormedRing (Corner hp) :=
  { (inferInstance : NormedAddCommGroup (Corner hp)), (inferInstance : Ring (Corner hp)) with
    norm_mul_le := fun x y => norm_mul_le x.val y.val }

instance : Star (Corner hp) := ⟨fun x => mk (star x.val) (by
  have h1 := congrArg star x.val_mul_left
  have h2 := congrArg star x.val_mul_right
  rw [star_mul, hp.isSelfAdjoint.star_eq] at h1 h2
  exact ⟨h2, h1⟩)⟩

instance : StarRing (Corner hp) where
  star_involutive x := val_injective (star_star x.val)
  star_mul x y := val_injective (star_mul x.val y.val)
  star_add x y := val_injective (star_add x.val y.val)

instance : SMul ℂ (Corner hp) := ⟨fun c x => mk (c • x.val)
  ⟨by rw [mul_smul_comm, x.val_mul_left], by rw [smul_mul_assoc, x.val_mul_right]⟩⟩

instance : Module ℂ (Corner hp) :=
  Function.Injective.module ℂ valHom val_injective fun _ _ => rfl

instance : Algebra ℂ (Corner hp) :=
  Algebra.ofModule (fun c x y => val_injective (smul_mul_assoc c x.val y.val))
    fun c x y => val_injective (mul_smul_comm c x.val y.val)

instance : NormedAlgebra ℂ (Corner hp) where
  norm_smul_le c x := norm_smul_le c x.val

instance : StarModule ℂ (Corner hp) where
  star_smul c x := val_injective (star_smul c x.val)

instance : CStarRing (Corner hp) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

theorem isometry_val : Isometry (val hp) := AddMonoidHomClass.isometry_of_norm valHom fun _ => rfl

theorem isClosed_range_val : IsClosed (Set.range (val hp)) := by
  have h : Set.range (val hp) = {a | p * a = a} ∩ {a | a * p = a} := Set.ext fun a => mem_iff
  rw [h]
  exact (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
    (isClosed_eq (continuous_id.mul continuous_const) continuous_id)

instance : CompleteSpace (Corner hp) :=
  isometry_val.isUniformInducing.completeSpace isClosed_range_val.isComplete

instance : CStarAlgebra (Corner hp) where

end Corner

/-- **Rank at most one passes to corners (Jaime–Willett Question 6.7, `α = 1`).**
If a unital C*-algebra `A` has complexity rank at most `1` and `p ∈ A` is any projection, then
the corner `p A p` has complexity rank at most `1`. -/
theorem complexityRankLE_one_corner {A : Type u} [CStarAlgebra A]
    (hA : ComplexityRankLE 1 A) {p : A} (hp : IsStarProjection p) :
    ComplexityRankLE 1 (Corner hp) := by
  sorry

/-- **Rank at most two does not pass to corners, not even to full corners (Jaime–Willett
Question 6.7, `α = 2`).** There exists a unital C*-algebra `A` of complexity rank `2` with a full
projection `p ∈ A` (`∑ i, a i * p * b i = 1`) whose corner `p A p` does not have complexity rank
at most `2`. In particular, complexity rank is not invariant under Morita equivalence. -/
theorem exists_full_corner_not_complexityRankLE_two :
    ∃ (A : Type) (_ : CStarAlgebra A) (p : A) (hp : IsStarProjection p),
      HasComplexityRank A 2 ∧ (∃ (n : ℕ) (a b : Fin n → A), ∑ i, a i * p * b i = 1) ∧
        ¬ ComplexityRankLE 2 (Corner hp) := by
  sorry

end ComplexityRankCorners
