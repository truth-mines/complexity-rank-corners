module

public import ComplexityRankCornersImpl.ComplexityRankValues.Definition
public import ComplexityRankCornersImpl.ComplexityRankValues.Distance
public import ComplexityRankCornersImpl.ComplexityRankValues.Homotopy
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The vanishing property

Let `J i`, `i ∈ ι`, be closed ideals of `A` and let `z` be an invertible-valued function on the cube
`[0,1]^ι` with `z = 1` where some coordinate is `0` and `z - 1 ∈ J i` where the coordinate `i` is
`1`. The algebra has the property `Ghost ι` if the value of `z` at the corner `(1, …, 1)` is always
joined to `1` by invertible elements of `1 + ⋂ J i`, also in families with parameters. In terms of
K-theory this says that the iterated boundary map from `A / ∑ J i` to `⋂ J i` vanishes.

Locally finite-dimensional algebras have this property for one ideal.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

universe u

variable {A : Type u} [CStarAlgebra A] {ι Y : Type}

/-- The conditions on the faces of the cube. -/
noncomputable def cubeField (J : ι → NonUnitalStarSubalgebra ℂ A)
    (L : Y → NonUnitalStarSubalgebra ℂ A)
    (p : (ι → I) × Y) : NonUnitalStarSubalgebra ℂ A :=
  L p.2 ⊓ (⨅ i, ⨅ _ : p.1 i = 1, J i) ⊓ ⨅ _ : ∃ i, p.1 i = 0, ⊥

theorem mem_cubeField {J : ι → NonUnitalStarSubalgebra ℂ A}
    {L : Y → NonUnitalStarSubalgebra ℂ A} {p : (ι → I) × Y} {x : A} :
    x ∈ cubeField J L p ↔
      x ∈ L p.2 ∧ (∀ i, p.1 i = 1 → x ∈ J i) ∧ ((∃ i, p.1 i = 0) → x = 0) := by
  simp only [cubeField, NonUnitalStarAlgebra.mem_inf, mem_iInf', NonUnitalStarAlgebra.mem_bot,
    and_assoc]

/-- The conditions for loops. -/
noncomputable def loopField (L : Y → NonUnitalStarSubalgebra ℂ A) (p : I × Y) :
    NonUnitalStarSubalgebra ℂ A :=
  L p.2 ⊓ ⨅ _ : p.1 = 0 ∨ p.1 = 1, ⊥

theorem mem_loopField {L : Y → NonUnitalStarSubalgebra ℂ A} {p : I × Y} {x : A} :
    x ∈ loopField L p ↔ x ∈ L p.2 ∧ (p.1 = 0 ∨ p.1 = 1 → x = 0) := by
  simp only [loopField, NonUnitalStarAlgebra.mem_inf, mem_iInf', NonUnitalStarAlgebra.mem_bot]

variable [TopologicalSpace Y]

theorem IsField.cube [Finite ι] {J : ι → NonUnitalStarSubalgebra ℂ A} (hJ : ∀ i, IsCIdeal (J i))
    {L : Y → NonUnitalStarSubalgebra ℂ A} (hL : IsField L) : IsField (cubeField J L) where
  ideal p := ((hL.ideal _).inf (isCIdeal_iInf fun i => isCIdeal_iInf fun _ => hJ i)).inf
    (isCIdeal_iInf fun _ => isCIdeal_bot)
  lsc p₀ := by
    by_cases h0 : ∃ i, p₀.1 i = 0
    · refine Filter.Eventually.of_forall fun p x hx => ?_
      rw [(mem_cubeField.1 hx).2.2 h0]
      exact zero_mem _
    · push Not at h0
      have h1 : ∀ᶠ p : (ι → I) × Y in 𝓝 p₀, ∀ i, p.1 i ≠ 0 := by
        rw [Filter.eventually_all]
        exact fun i =>
          (by fun_prop : Continuous fun p : (ι → I) × Y => p.1 i).continuousAt.eventually_ne
          (h0 i)
      have h2 : ∀ᶠ p : (ι → I) × Y in 𝓝 p₀, ∀ i, p.1 i = 1 → p₀.1 i = 1 := by
        rw [Filter.eventually_all]
        intro i
        by_cases hi : p₀.1 i = 1
        · exact Filter.Eventually.of_forall fun _ _ => hi
        · filter_upwards [(by fun_prop : Continuous fun p : (ι → I) × Y =>
            p.1 i).continuousAt.eventually_ne hi] with p hp hp1 using absurd hp1 hp
      have h3 : ∀ᶠ p : (ι → I) × Y in 𝓝 p₀, L p₀.2 ≤ L p.2 :=
        (continuous_snd.tendsto p₀).eventually (hL.lsc p₀.2)
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 x hx
      rw [mem_cubeField] at hx ⊢
      exact ⟨hp3 hx.1, fun i hi => hx.2.1 i (hp2 i hi), fun ⟨i, hi⟩ => absurd hi (hp1 i)⟩

theorem IsField.loop {L : Y → NonUnitalStarSubalgebra ℂ A} (hL : IsField L) :
    IsField (loopField L) where
  ideal p := (hL.ideal _).inf (isCIdeal_iInf fun _ => isCIdeal_bot)
  lsc p₀ := by
    by_cases h0 : p₀.1 = 0 ∨ p₀.1 = 1
    · refine Filter.Eventually.of_forall fun p x hx => ?_
      rw [(mem_loopField.1 hx).2 h0]
      exact zero_mem _
    · push Not at h0
      filter_upwards [continuous_fst.continuousAt.eventually_ne h0.1,
        continuous_fst.continuousAt.eventually_ne h0.2,
        (continuous_snd.tendsto p₀).eventually (hL.lsc p₀.2)] with p hp1 hp2 hp3 x hx
      rw [mem_loopField] at hx ⊢
      exact ⟨hp3 hx.1, fun h => (h.elim hp1 hp2).elim⟩

theorem IsField.inf_const {L : Y → NonUnitalStarSubalgebra ℂ A} (hL : IsField L)
    {J : NonUnitalStarSubalgebra ℂ A} (hJ : IsCIdeal J) : IsField fun y => L y ⊓ J where
  ideal y := (hL.ideal y).inf hJ
  lsc y₀ := by
    filter_upwards [hL.lsc y₀] with y hy using inf_le_inf_right _ hy

/-- The value of a function on the cube at the corner `(1, …, 1)`. -/
def corner (z : C((ι → I) × Y, A)) : C(Y, A) := z.comp ⟨fun y => (fun _ => 1, y), by fun_prop⟩

/-- The vanishing property for a family of ideals indexed by `ι`. -/
def Ghost (ι : Type) (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (L : Y → NonUnitalStarSubalgebra ℂ A) (J : ι → NonUnitalStarSubalgebra ℂ A),
    IsField L → (∀ i, IsCIdeal (J i)) → ∀ z : C((ι → I) × Y, A),
      IsUnitSection (cubeField J L) z → Null (fun y => L y ⊓ ⨅ i, J i) (corner z)

/-- The vanishing property for loops. -/
def LoopGhost (ι : Type) (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (L : Y → NonUnitalStarSubalgebra ℂ A) (J : ι → NonUnitalStarSubalgebra ℂ A),
    IsField L → (∀ i, IsCIdeal (J i)) → ∀ z : C((ι → I) × (I × Y), A),
      IsUnitSection (cubeField J (loopField L)) z →
        Null (fun p => loopField L p ⊓ ⨅ i, J i) (corner z)

/-- A finite-dimensional C⋆-subalgebra has a unit. -/
theorem exists_unit_of_finiteDimensional (F : NonUnitalStarSubalgebra ℂ A)
    [FiniteDimensional ℂ F] : ∃ e ∈ F, ∀ a ∈ F, e * a = a ∧ a * e = a := by
  classical
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let b := Module.finBasis ℂ F
  let h : F := ∑ k, star (b k) * b k
  have hinj : ∀ a : F, h * a = 0 → a = 0 := by
    intro a ha
    have h1 : ∑ k, star ((b k * a : F) : A) * ((b k * a : F) : A) = 0 := by
      have : star (a : A) * ((h * a : F) : A) = 0 := by rw [ha]; simp
      rw [← this]
      simp only [h, Finset.sum_mul, Finset.mul_sum, NonUnitalStarSubalgebra.coe_mul,
        StarMemClass.coe_star, star_mul, AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun k _ => by noncomm_ring
    have h2 : ∀ k, b k * a = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => star_mul_self_nonneg _).1 h1 k
        (Finset.mem_univ k)
      exact Subtype.ext (star_mul_self_eq_zero.1 this)
    have h3 : ∀ c : F, c * a = 0 := fun c => by
      rw [← b.sum_repr c, Finset.sum_mul]
      exact Finset.sum_eq_zero fun k _ => by rw [smul_mul_assoc, h2, smul_zero]
    have h4 := congrArg (Subtype.val) (h3 (star a))
    exact Subtype.ext (star_mul_self_eq_zero.1 (by simpa using h4))
  have hsurj : Function.Surjective (LinearMap.mulLeft ℂ h) :=
    LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 hinj)
  obtain ⟨e, he⟩ := hsurj h
  have hl : ∀ a : F, e * a = a := fun a => by
    rw [← sub_eq_zero]
    refine hinj _ ?_
    rw [mul_sub, ← mul_assoc]
    change h * e * a - h * a = 0
    rw [show h * e = h from he, sub_self]
  have hr : ∀ a : F, a * star e = a := fun a => by
    have := congrArg star (hl (star a))
    rwa [star_mul, star_star] at this
  have hes : star e = e := (hl (star e)).symm.trans (hr e)
  refine ⟨e, e.2, fun a ha => ⟨congrArg Subtype.val (hl ⟨a, ha⟩), ?_⟩⟩
  have := congrArg Subtype.val (hr ⟨a, ha⟩)
  rwa [hes] at this

end ComplexityRankCornersImpl.ComplexityRankValues
