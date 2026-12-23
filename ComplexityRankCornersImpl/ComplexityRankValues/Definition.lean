module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Complexity rank

The complexity rank of a unital C⋆-algebra, after Jaime and Willett (*Complexity rank for
C⋆-algebras*, Definitions 2.1–2.3) and Willett and Yu (*The UCT for C⋆-algebras with finite
complexity*).

A C⋆-subalgebra of `A` that is unital with a unit of its own is given as a unital C⋆-algebra `C`
with an injective, not necessarily unital, `⋆`-homomorphism `C → A`.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankValues

universe u

/-- A class of unital C⋆-algebras. -/
abbrev AlgClass := ∀ (A : Type u) [CStarAlgebra A], Prop

/-- `A` is locally finite-dimensional: every finite subset of `A` is, up to `ε`, contained in a
finite-dimensional C⋆-subalgebra. -/
def LocallyFD : AlgClass.{u} := fun A _ =>
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ F : NonUnitalStarSubalgebra ℂ A, FiniteDimensional ℂ F ∧ ∀ x ∈ X, ∃ y ∈ F, ‖x - y‖ < ε

/-- `A` decomposes over the class `𝒞`: for every finite `X ⊆ A` and every `ε > 0` there are
C⋆-subalgebras `C`, `D`, `E` of `A` in the class `𝒞`, embedded by `i`, `j`, `k`, and a positive
contraction `h ∈ A` such that

* `‖[h, x]‖ < ε` for all `x ∈ X`;
* `h x ∈_ε C`, `(1 - h) x ∈_ε D` and `h (1 - h) x ∈_ε E` for all `x ∈ X`;
* `E ⊆_ε C` and `E ⊆_ε D`, that is, every element of the unit ball of `E` is within `ε` of the unit
  ball of `C` and of the unit ball of `D`;
* `h e ∈_ε E` for all `e` in the unit ball of `E`.

Positive elements are those of the form `b⋆ b`. -/
def DecomposesOver (𝒞 : AlgClass.{u}) : AlgClass.{u} := fun A _ =>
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

/-- The class `𝒟_α` of unital C⋆-algebras of complexity rank at most `α`: for `α = 0` the locally
finite-dimensional ones, for `α > 0` those that decompose over `⋃_{β < α} 𝒟_β`. -/
def ComplexityRankLE (α : Ordinal.{0}) (A : Type u) [CStarAlgebra A] : Prop :=
  if α = 0 then LocallyFD A
  else DecomposesOver (fun B _ => ∃ β, ∃ _ : β < α, ComplexityRankLE β B) A
termination_by α

/-- `A` has complexity rank `α`: this is the least ordinal with `A ∈ 𝒟_α`. -/
def HasComplexityRank (A : Type u) [CStarAlgebra A] (α : Ordinal.{0}) : Prop :=
  ComplexityRankLE α A ∧ ∀ β < α, ¬ ComplexityRankLE β A

theorem DecomposesOver.mono {𝒞 𝒞' : AlgClass.{u}} (h : ∀ (B : Type u) [CStarAlgebra B], 𝒞 B → 𝒞' B)
    {A : Type u} [CStarAlgebra A] (hA : DecomposesOver 𝒞 A) : DecomposesOver 𝒞' A := by
  intro X ε hε
  obtain ⟨C, D, E, _, _, _, i, j, k, b, ⟨hC, hD, hE⟩, hrest⟩ := hA X ε hε
  exact ⟨C, D, E, _, _, _, i, j, k, b, ⟨h C hC, h D hD, h E hE⟩, hrest⟩

/-- An algebra decomposes over every class that contains it. -/
theorem DecomposesOver.of_mem {𝒞 : AlgClass.{u}} {A : Type u} [CStarAlgebra A] (hA : 𝒞 A) :
    DecomposesOver 𝒞 A := by
  intro X ε hε
  refine ⟨A, A, A, _, _, _, .id ℂ A, .id ℂ A, .id ℂ A, 0, ⟨hA, hA, hA⟩,
    ⟨Function.injective_id, Function.injective_id, Function.injective_id⟩, ⟨0, by simp⟩, by simp,
    fun x _ => ⟨by simpa, ⟨0, by simpa⟩, ⟨x, by simpa⟩, ⟨0, by simpa⟩⟩,
    fun e he => ⟨⟨e, he, by simpa⟩, e, he, by simpa⟩, fun e _ => ⟨0, by simpa⟩⟩

/-- The classes `𝒟_n` for natural `n`, by recursion on `n`. -/
def RankLE : ℕ → AlgClass.{u}
  | 0 => LocallyFD
  | n + 1 => DecomposesOver (RankLE n)

theorem RankLE.succ {n : ℕ} {A : Type u} [CStarAlgebra A] (h : RankLE n A) : RankLE (n + 1) A :=
  DecomposesOver.of_mem h

theorem RankLE.mono {m n : ℕ} (hmn : m ≤ n) {A : Type u} [CStarAlgebra A] (h : RankLE m A) :
    RankLE n A := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

/-- For natural `n` the two descriptions of `𝒟_n` agree. -/
theorem complexityRankLE_natCast (n : ℕ) (A : Type u) [CStarAlgebra A] :
    ComplexityRankLE (n : Ordinal.{0}) A ↔ RankLE n A := by
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    cases n with
    | zero => rw [ComplexityRankLE]; simp [RankLE]
    | succ n =>
      have h0 : ((n + 1 : ℕ) : Ordinal.{0}) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [ComplexityRankLE, ite_eq_right h0]
      refine ⟨fun h => h.mono ?_, fun h => DecomposesOver.mono ?_ h⟩
      · rintro B _ ⟨β, hβ, hB⟩
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 _))
        have hm : m < n + 1 := by exact_mod_cast hβ
        exact ((ih m hm B).1 hB).mono (Nat.lt_succ_iff.1 hm)
      · intro B _ hB
        exact ⟨n, by exact_mod_cast Nat.lt_succ_self n, (ih n (Nat.lt_succ_self n) B).2 hB⟩

/-- There are no gaps: if some algebra has rank at most `N` but not at most `n`, then some algebra
has rank exactly `n + 1`. -/
theorem exists_rank_succ {n N : ℕ} {A : Type u} [CStarAlgebra A] (hN : RankLE N A)
    (hn : ¬ RankLE n A) :
    ∃ (B : Type u) (_ : CStarAlgebra B), RankLE (n + 1) B ∧ ¬ RankLE n B := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m, n ≤ m → ∀ (B : Type u) [CStarAlgebra B], RankLE m B → RankLE n B := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun B _ h => h
    | succ m _ ih => exact fun B _ h => hcon B _ (DecomposesOver.mono ih h)
  exact hn (key _ (le_max_left n N) A (hN.mono (le_max_right n N)))

end ComplexityRankCornersImpl.ComplexityRankValues
