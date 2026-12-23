module

public import ComplexityRankCornersImpl.ComplexityRankValues.Homotopy
public import ComplexityRankCornersImpl.ComplexityRankValues.Selection

/-!
# Sections in a subalgebra

For an embedding `i : C → A`, not necessarily unital, `push i u = 1 + i (u - 1)` sends invertible
sections in `C` to invertible sections in `A`. Conversely an invertible function in `A` which,
together with its inverse, is close to `1 + i C` is close to `push i u` for an invertible `u`.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {A C : Type*} [CStarAlgebra A] [CStarAlgebra C] (i : C →⋆ₙₐ[ℂ] A)

theorem continuous_hom : Continuous i :=
  AddMonoidHomClass.continuous_of_bound i 1 fun x => by
    simpa using NonUnitalStarAlgHom.norm_apply_le i x

/-- The preimage of an ideal. -/
noncomputable def pull (J : NonUnitalStarSubalgebra ℂ A) : NonUnitalStarSubalgebra ℂ C := J.comap i

variable {i}

theorem mem_pull {J : NonUnitalStarSubalgebra ℂ A} {c : C} : c ∈ pull i J ↔ i c ∈ J := Iff.rfl

theorem IsCIdeal.pull {J : NonUnitalStarSubalgebra ℂ A} (hJ : IsCIdeal J) :
    IsCIdeal (pull i J) where
  isClosed := hJ.isClosed.preimage (continuous_hom i)
  mul_left a x hx := by
    rw [mem_pull, map_mul]
    exact hJ.mul_left _ _ hx

variable {Y : Type*} [TopologicalSpace Y] {L : Y → NonUnitalStarSubalgebra ℂ A}

theorem IsField.pull (hL : IsField L) : IsField fun y => pull i (L y) where
  ideal y := (hL.ideal y).pull
  lsc y₀ := by
    filter_upwards [hL.lsc y₀] with y hy c hc using hy hc

variable (i) in
/-- The function `1 + i (u - 1)`. -/
noncomputable def push (u : C(Y, C)) : C(Y, A) where
  toFun y := 1 + i (u y - 1)
  continuous_toFun := by
    have := continuous_hom i
    fun_prop

theorem push_apply (u : C(Y, C)) (y : Y) : push i u y = 1 + i (u y - 1) := rfl

theorem one_add_mul (a b : C) : (1 + i (a - 1)) * (1 + i (b - 1)) = 1 + i (a * b - 1) := by
  have : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by noncomm_ring
  rw [this, map_add, map_add, map_mul]
  noncomm_ring

theorem isUnit_push {c : C} (hc : IsUnit c) : IsUnit (1 + i (c - 1)) := by
  obtain ⟨u, rfl⟩ := hc
  exact ⟨⟨_, 1 + i (↑u⁻¹ - 1), by rw [one_add_mul]; simp, by rw [one_add_mul]; simp⟩, rfl⟩

theorem IsUnitSection.push {u : C(Y, C)}
    (hu : IsUnitSection (fun y => ComplexityRankValues.pull i (L y)) u) :
    IsUnitSection L (push i u) where
  unit y := isUnit_push (hu.unit y)
  mem y := by
    rw [push_apply, add_sub_cancel_left]
    exact hu.mem y

theorem Null.push {u : C(Y, C)} (hu : Null (fun y => ComplexityRankValues.pull i (L y)) u) :
    Null L (push i u) := by
  obtain ⟨W, hW, h0, h1⟩ := hu
  refine ⟨ComplexityRankValues.push i W, IsUnitSection.push (L := fun p : I × Y => L p.2) hW,
    fun y => ?_, fun y => ?_⟩
  · rw [push_apply, h0]; simp
  · rw [push_apply, h1, push_apply]

theorem isUnit_of_approx (hi : Function.Injective i) {x x' : C}
    (h : ‖(1 + i x) * (1 + i x') - 1‖ < 1) (h' : ‖(1 + i x') * (1 + i x) - 1‖ < 1) :
    IsUnit (1 + x) := by
  have key : ∀ a b : C, ‖(1 + i a) * (1 + i b) - 1‖ < 1 → IsUnit ((1 + a) * (1 + b)) := by
    intro a b hab
    have e : (1 + i a) * (1 + i b) - 1 = i (a + b + a * b) := by
      rw [map_add, map_add, map_mul]; noncomm_ring
    rw [e, NonUnitalStarAlgHom.norm_map i hi] at hab
    have e2 : (1 + a) * (1 + b) = 1 + (a + b + a * b) := by noncomm_ring
    rw [e2]
    exact isUnit_one_add hab
  obtain ⟨u, hu⟩ := key x x' h
  obtain ⟨v, hv⟩ := key x' x h'
  rw [isUnit_iff_exists_and_exists]
  refine ⟨⟨(1 + x') * ↑u⁻¹, ?_⟩, ⟨↑v⁻¹ * (1 + x'), ?_⟩⟩
  · rw [← mul_assoc, ← hu, Units.mul_inv]
  · rw [mul_assoc, ← hv, Units.inv_mul]

/-- Approximation of an invertible function by invertible sections in a subalgebra. -/
theorem exists_unit_approx [CompactSpace Y] [T2Space Y] (hi : Function.Injective i)
    (hL : IsField L) (f f' : C(Y, A)) (hff : ∀ y, f y * f' y = 1) (hff' : ∀ y, f' y * f y = 1)
    {R δ : ℝ} (hR : ∀ y, ‖f y‖ ≤ R) (hR' : ∀ y, ‖f' y‖ ≤ R) (hδ : 0 < δ)
    (hRδ : δ * (2 * R + δ) < 1) (hf : ∀ y, ∃ c, i c ∈ L y ∧ ‖f y - 1 - i c‖ < δ)
    (hf' : ∀ y, ∃ c, i c ∈ L y ∧ ‖f' y - 1 - i c‖ < δ) :
    ∃ u : C(Y, C), IsUnitSection (fun y => ComplexityRankValues.pull i (L y)) u ∧
      ∀ y, ‖f y - ComplexityRankValues.push i u y‖ < δ := by
  let i' : C →L[ℝ] A :=
    { toFun := i
      map_add' := map_add i
      map_smul' := fun r c => by
        simpa using map_smul i (r : ℂ) c
      cont := continuous_hom i }
  let S : Y → Submodule ℝ C := fun y =>
    (ComplexityRankValues.pull i (L y)).toSubmodule.restrictScalars ℝ
  have hS : ∀ y₀, ∀ᶠ y in 𝓝 y₀, S y₀ ≤ S y := fun y₀ => by
    filter_upwards [hL.lsc y₀] with y hy c hc using hy hc
  obtain ⟨x, hx⟩ := exists_section i' S hS (f - 1) (δ := δ) fun y => by
    obtain ⟨c, hc, h⟩ := hf y
    exact ⟨c, hc, h⟩
  obtain ⟨x', hx'⟩ := exists_section i' S hS (f' - 1) (δ := δ) fun y => by
    obtain ⟨c, hc, h⟩ := hf' y
    exact ⟨c, hc, h⟩
  have ha : ∀ y, ‖f y - (1 + i (x y))‖ < δ := fun y => by
    rw [← sub_sub]; exact (hx y).2
  have ha' : ∀ y, ‖f' y - (1 + i (x' y))‖ < δ := fun y => by
    rw [← sub_sub]; exact (hx' y).2
  have prod : ∀ a b p q : A, a * b = 1 → ‖a‖ ≤ R → ‖b‖ ≤ R → ‖a - p‖ < δ → ‖b - q‖ < δ →
      ‖p * q - 1‖ < 1 := by
    intro a b p q hab hra hrb hap hbq
    have hR0 : 0 ≤ R := (norm_nonneg a).trans hra
    have hq : ‖q‖ ≤ R + δ := by
      have : q = b - (b - q) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add hrb hbq.le)
    have e : p * q - 1 = -((a - p) * q) - a * (b - q) := by
      rw [← hab]; noncomm_ring
    rw [e]
    calc _ ≤ ‖(a - p) * q‖ + ‖a * (b - q)‖ := by
          simpa using norm_sub_le (-((a - p) * q)) (a * (b - q))
      _ ≤ δ * (R + δ) + R * δ := by
          refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_) <;> gcongr
      _ < 1 := by linarith
  refine ⟨1 + x, ⟨fun y => ?_, fun y => ?_⟩, fun y => ?_⟩
  · exact isUnit_of_approx hi (prod _ _ _ _ (hff y) (hR y) (hR' y) (ha y) (ha' y))
      (prod _ _ _ _ (hff' y) (hR' y) (hR y) (ha' y) (ha y))
  · change (1 + x y) - 1 ∈ _
    rw [add_sub_cancel_left]
    exact (hx y).1
  · change ‖f y - (1 + i ((1 + x y) - 1))‖ < δ
    rw [add_sub_cancel_left]
    exact ha y

end ComplexityRankCornersImpl.ComplexityRankValues
