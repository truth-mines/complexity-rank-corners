module

public import ComplexityRankCornersImpl.ComplexityRankValues.Homotopy
public import ComplexityRankCornersImpl.ComplexityRankValues.Quotient
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-!
# Bounded null-homotopies

A null-homotopy of `u` can be replaced by one with bounds that depend only on the bounds for `u` and
its inverse. The proof uses the polar decomposition.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {A : Type*} [CStarAlgebra A]

theorem norm_one_le : ‖(1 : A)‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := (1 : A))
  simp only [star_one, mul_one] at h
  nlinarith [norm_nonneg (1 : A)]

/-- Spectrum of `u⋆u` for invertible `u`. -/
theorem spectrum_lower {u : A} (hu : IsUnit u) {R : ℝ} (hR : 0 < R) (h : ‖Ring.inverse u‖ ≤ R)
    {x : ℝ} (hx : x ∈ spectrum ℝ (star u * u)) : 1 / R ^ 2 ≤ x := by
  have hx0 := (spectrum_star_mul_self hx).1
  by_contra hlt
  push Not at hlt
  refine hx ?_
  set v := Ring.inverse u with hv
  have h1 : u * v = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : v * u = 1 := Ring.inverse_mul_cancel _ hu
  have h1' : star v * star u = 1 := by rw [← star_mul, h1, star_one]
  have h2' : star u * star v = 1 := by rw [← star_mul, h2, star_one]
  have hsu : IsUnit (star u) := ⟨⟨star u, star v, h2', h1'⟩, rfl⟩
  have e : algebraMap ℝ A x - star u * u = -(star u * (1 + -(x • (star v * v))) * u) := by
    have : star u * (x • (star v * v)) * u = algebraMap ℝ A x := by
      rw [mul_smul_comm, smul_mul_assoc, Algebra.algebraMap_eq_smul_one]
      congr 1
      calc star u * (star v * v) * u = (star u * star v) * (v * u) := by noncomm_ring
        _ = 1 := by rw [h2, h2', one_mul]
    rw [mul_add, add_mul, mul_neg, neg_mul, this]; noncomm_ring
  change IsUnit (algebraMap ℝ A x - star u * u)
  rw [e]
  refine ((hsu.mul (isUnit_one_add ?_)).mul hu).neg
  rw [norm_neg, norm_smul, CStarRing.norm_star_mul_self, Real.norm_eq_abs, abs_of_nonneg hx0]
  calc x * (‖v‖ * ‖v‖) ≤ x * (R * R) := by gcongr
    _ < 1 / R ^ 2 * (R * R) := by gcongr
    _ = 1 := by field_simp

theorem spectrum_pos {u : A} (hu : IsUnit u) {x : ℝ} (hx : x ∈ spectrum ℝ (star u * u)) :
    0 < x := by
  have := spectrum_lower hu (R := ‖Ring.inverse u‖ + 1) (by positivity) (by linarith) hx
  exact lt_of_lt_of_le (by positivity) this

/-- The inverse absolute value. -/
noncomputable def absInv (u : A) : A := cfc (fun x : ℝ => (√x)⁻¹) (star u * u)

/-- The absolute value. -/
noncomputable def absVal (u : A) : A := cfc (fun x : ℝ => √x) (star u * u)

theorem continuousOn_inv_sqrt {u : A} (hu : IsUnit u) :
    ContinuousOn (fun x : ℝ => (√x)⁻¹) (spectrum ℝ (star u * u)) :=
  Real.continuous_sqrt.continuousOn.inv₀ fun _ hx => (Real.sqrt_pos.2 (spectrum_pos hu hx)).ne'

theorem absInv_mul_absVal {u : A} (hu : IsUnit u) : absInv u * absVal u = 1 := by
  rw [absInv, absVal, ← cfc_mul _ _ _ (continuousOn_inv_sqrt hu), ← cfc_const_one ℝ (star u * u)]
  exact cfc_congr fun x hx => inv_mul_cancel₀ (Real.sqrt_pos.2 (spectrum_pos hu hx)).ne'

theorem absVal_mul_absInv {u : A} (hu : IsUnit u) : absVal u * absInv u = 1 := by
  rw [absInv, absVal, ← cfc_mul _ _ _ (by fun_prop) (continuousOn_inv_sqrt hu),
    ← cfc_const_one ℝ (star u * u)]
  exact cfc_congr fun x hx => mul_inv_cancel₀ (Real.sqrt_pos.2 (spectrum_pos hu hx)).ne'

theorem star_mul_self_polar {u : A} (hu : IsUnit u) :
    star (u * absInv u) * (u * absInv u) = 1 := by
  have hs : star (absInv u) = absInv u := (cfc_predicate _ _ : IsSelfAdjoint (absInv u)).star_eq
  have h1 : star u * u * absInv u = absVal u := by
    have := cfc_mul (fun x : ℝ => x) (fun x : ℝ => (√x)⁻¹) (star u * u) (by fun_prop)
      (continuousOn_inv_sqrt hu)
    rw [cfc_id' ℝ (star u * u)] at this
    rw [absInv, ← this, absVal]
    refine cfc_congr fun x hx => ?_
    have hpos := spectrum_pos hu hx
    change x * (√x)⁻¹ = √x
    rw [← div_eq_mul_inv, Real.div_sqrt]
  calc star (u * absInv u) * (u * absInv u) = absInv u * (star u * u * absInv u) := by
        rw [star_mul, hs]; noncomm_ring
    _ = 1 := by rw [h1, absInv_mul_absVal hu]

theorem isUnit_absInv {u : A} (hu : IsUnit u) : IsUnit (absInv u) :=
  ⟨⟨_, _, absInv_mul_absVal hu, absVal_mul_absInv hu⟩, rfl⟩

theorem norm_absVal_le (u : A) : ‖absVal u‖ ≤ ‖u‖ := by
  refine norm_cfc_le (norm_nonneg _) fun x hx => ?_
  have h := spectrum_star_mul_self hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, h.2⟩

/-- The segment from `1` to the absolute value of `u` consists of invertible elements with bounded
inverses. -/
theorem segment_absVal {u : A} (hu : IsUnit u) {R : ℝ} (hR : 1 ≤ R) (h : ‖Ring.inverse u‖ ≤ R)
    (t : I) : ∃ q : A, (((1 - (t : ℝ) : ℝ) : ℂ) • (1 : A) + ((t : ℝ) : ℂ) • absVal u) * q = 1 ∧
      q * (((1 - (t : ℝ) : ℝ) : ℂ) • (1 : A) + ((t : ℝ) : ℂ) • absVal u) = 1 ∧ ‖q‖ ≤ R := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hR0 : 0 < R := one_pos.trans_le hR
  let f : ℝ → ℝ := fun x => (1 - (t : ℝ)) + t * √x
  have hfc : Continuous f := by fun_prop
  have hf : ∀ x ∈ spectrum ℝ (star u * u), 1 / R ≤ f x := fun x hx => by
    have h1 : 1 / R ≤ √x := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, one_pow]
      exact spectrum_lower hu hR0 h hx
    have h2 : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
    simp only [f]
    nlinarith
  have hfpos : ∀ x ∈ spectrum ℝ (star u * u), 0 < f x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hf x hx)
  have hfi : ContinuousOn (fun x => (f x)⁻¹) (spectrum ℝ (star u * u)) :=
    hfc.continuousOn.inv₀ fun x hx => (hfpos x hx).ne'
  have e : ((1 - (t : ℝ) : ℝ) : ℂ) • (1 : A) + ((t : ℝ) : ℂ) • absVal u = cfc f (star u * u) := by
    rw [Complex.coe_smul, Complex.coe_smul, absVal, ← cfc_smul (t : ℝ) (fun x : ℝ => √x),
      ← Algebra.algebraMap_eq_smul_one, ← cfc_const (1 - (t : ℝ)) (star u * u), ← cfc_add ..]
    rfl
  refine ⟨cfc (fun x => (f x)⁻¹) (star u * u), ?_, ?_, ?_⟩
  · rw [e, ← cfc_mul _ _ _ hfc.continuousOn hfi, ← cfc_const_one ℝ (star u * u)]
    exact cfc_congr fun x hx => mul_inv_cancel₀ (hfpos x hx).ne'
  · rw [e, ← cfc_mul _ _ _ hfi hfc.continuousOn, ← cfc_const_one ℝ (star u * u)]
    exact cfc_congr fun x hx => inv_mul_cancel₀ (hfpos x hx).ne'
  · refine norm_cfc_le hR0.le fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hfpos x hx))]
    calc (f x)⁻¹ ≤ (1 / R)⁻¹ := by gcongr; exact hf x hx
      _ = R := by rw [one_div, inv_inv]

theorem map_absInv {B : Type*} [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) {u : A} (hu : IsUnit u) :
    φ (absInv u) = absInv (φ u) := by
  have hφ : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
    simpa using NonUnitalStarAlgHom.norm_apply_le φ x
  have hs : φ (star u * u) = star (φ u) * φ u := by rw [map_mul, map_star]
  rw [absInv, StarAlgHom.map_cfc φ _ _ (continuousOn_inv_sqrt hu) hφ (.star_mul_self u)
    (by rw [hs]; exact .star_mul_self _), hs, absInv]

theorem map_absVal {B : Type*} [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) (u : A) :
    φ (absVal u) = absVal (φ u) := by
  have hφ : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
    simpa using NonUnitalStarAlgHom.norm_apply_le φ x
  have hs : φ (star u * u) = star (φ u) * φ u := by rw [map_mul, map_star]
  rw [absVal, StarAlgHom.map_cfc φ _ _ (by fun_prop) hφ (.star_mul_self u)
    (by rw [hs]; exact .star_mul_self _), hs, absVal]

theorem absInv_one : absInv (1 : A) = 1 := by
  rw [absInv, star_one, mul_one, cfc_apply_one]; simp

theorem absVal_one : absVal (1 : A) = 1 := by
  rw [absVal, star_one, mul_one, cfc_apply_one]; simp

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  {L : Y → NonUnitalStarSubalgebra ℂ A}

/-- Evaluation at a point. -/
def evalAt {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (z : Z) : C(Z, A) →⋆ₐ[ℂ] A where
  toFun f := f z
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem exists_bounded_null (hL : ∀ y, IsCIdeal (L y)) {u : C(Y, A)} (hu : Null L u) {R : ℝ}
    (hR : 1 ≤ R) (h1 : ∀ y, ‖u y‖ ≤ R) (h2 : ∀ y, ‖Ring.inverse (u y)‖ ≤ R) :
    ∃ g : C(I × Y, A), IsUnitSection (fun p => L p.2) g ∧ (∀ y, g (0, y) = 1) ∧
      (∀ y, g (1, y) = u y) ∧ ∀ p, ‖g p‖ ≤ 2 * R ∧ ‖Ring.inverse (g p)‖ ≤ R := by
  have hus := hu.isUnitSection
  obtain ⟨W, hW, hW0, hW1⟩ := hu
  have hWu : IsUnit W := (ContinuousMap.isUnit_iff_forall_isUnit _).2 hW.unit
  have hq : ∀ p, absInv W p = absInv (W p) := fun p => map_absInv (evalAt p) hWu
  have ha : ∀ y, absVal u y = absVal (u y) := fun y => map_absVal (evalAt y) u
  let P : C(I × Y, A) := ⟨fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) • (1 : A) +
    ((p.1 : ℝ) : ℂ) • absVal u p.2, by fun_prop⟩
  have hP : ∀ p, ∃ q : A, P p * q = 1 ∧ q * P p = 1 ∧ ‖q‖ ≤ R := fun p => by
    obtain ⟨q, hq1, hq2, hq3⟩ := segment_absVal (hus.unit p.2) hR (h2 p.2) p.1
    refine ⟨q, ?_, ?_, hq3⟩
    · change (_ + _ • absVal u p.2) * q = 1; rw [ha]; exact hq1
    · change q * (_ + _ • absVal u p.2) = 1; rw [ha]; exact hq2
  have hU : ∀ p, star (W p * absInv (W p)) * (W p * absInv (W p)) = 1 := fun p =>
    star_mul_self_polar (hW.unit p)
  have hUu : ∀ p, IsUnit (W p * absInv (W p)) := fun p =>
    (hW.unit p).mul (isUnit_absInv (hW.unit p))
  have hUn : ∀ p, ‖W p * absInv (W p)‖ ≤ 1 := fun p => by
    have := CStarRing.norm_star_mul_self (x := W p * absInv (W p))
    rw [hU p] at this
    nlinarith [norm_nonneg (W p * absInv (W p)), norm_one_le (A := A)]
  let g : C(I × Y, A) := W * absInv W * P
  have hg : ∀ p, g p = W p * absInv (W p) * P p := fun p => by
    change W p * absInv W p * P p = _; rw [hq]
  have hgu : ∀ p, IsUnit (g p) := fun p => by
    obtain ⟨q, hq1, hq2, -⟩ := hP p
    rw [hg]; exact (hUu p).mul ⟨⟨P p, q, hq1, hq2⟩, rfl⟩
  refine ⟨g, ⟨hgu, fun p => ?_⟩, fun y => ?_, fun y => ?_, fun p => ⟨?_, ?_⟩⟩
  · obtain ⟨B, _, π, -, hker, -⟩ := exists_quotient (hL p.2)
    have e1 : π (W p) = 1 := by
      have := (hker _).2 (hW.mem p)
      rwa [map_sub, map_one, sub_eq_zero] at this
    have e2 : π (u p.2) = 1 := by
      have := (hker _).2 (hus.mem p.2)
      rwa [map_sub, map_one, sub_eq_zero] at this
    rw [← hker, map_sub, map_one, sub_eq_zero, hg, map_mul, map_mul, map_absInv π (hW.unit p), e1,
      absInv_one, one_mul, one_mul]
    change π (((1 - (p.1 : ℝ) : ℝ) : ℂ) • (1 : A) + ((p.1 : ℝ) : ℂ) • absVal u p.2) = 1
    rw [ha, map_add, map_smul, map_smul, map_one, map_absVal, e2, absVal_one, ← add_smul,
      ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
  · rw [hg, hW0, absInv_one, one_mul, one_mul]
    change ((1 - ((0 : I) : ℝ) : ℝ) : ℂ) • (1 : A) + (((0 : I) : ℝ) : ℂ) • absVal u y = 1
    simp
  · rw [hg, hW1]
    change u y * absInv (u y) * (((1 - ((1 : I) : ℝ) : ℝ) : ℂ) • (1 : A) +
      (((1 : I) : ℝ) : ℂ) • absVal u y) = u y
    rw [ha]
    simp only [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, zero_smul, zero_add,
      Complex.ofReal_one, one_smul]
    rw [mul_assoc, absInv_mul_absVal (hus.unit y), mul_one]
  · rw [hg]
    have hPn : ‖P p‖ ≤ 2 * R := by
      have h3 : ‖absVal u p.2‖ ≤ R := by rw [ha]; exact (norm_absVal_le _).trans (h1 _)
      have ht0 := p.1.2.1
      have ht1 := p.1.2.2
      calc ‖P p‖ ≤ ‖((1 - (p.1 : ℝ) : ℝ) : ℂ) • (1 : A)‖ + ‖((p.1 : ℝ) : ℂ) • absVal u p.2‖ :=
            norm_add_le _ _
        _ ≤ 1 * 1 + 1 * R := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.2 ht1)]
            gcongr
            · linarith
            · exact norm_one_le
        _ ≤ 2 * R := by linarith
    calc _ ≤ ‖W p * absInv (W p)‖ * ‖P p‖ := norm_mul_le _ _
      _ ≤ 1 * (2 * R) := by gcongr; exact hUn p
      _ = 2 * R := one_mul _
  · obtain ⟨q, hq1, hq2, hq3⟩ := hP p
    have hinv : Ring.inverse (g p) = q * star (W p * absInv (W p)) := by
      have e : q * star (W p * absInv (W p)) * g p = 1 := by
        rw [hg]
        calc _ = q * (star (W p * absInv (W p)) * (W p * absInv (W p))) * P p := by noncomm_ring
          _ = 1 := by rw [hU, mul_one, hq2]
      calc Ring.inverse (g p) = q * star (W p * absInv (W p)) * g p * Ring.inverse (g p) := by
            rw [e, one_mul]
        _ = _ := by rw [mul_assoc, Ring.mul_inverse_cancel _ (hgu p), mul_one]
    rw [hinv]
    calc _ ≤ ‖q‖ * ‖star (W p * absInv (W p))‖ := norm_mul_le _ _
      _ ≤ R * 1 := by gcongr; rw [norm_star]; exact hUn p
      _ = R := mul_one _

end ComplexityRankCornersImpl.ComplexityRankValues
