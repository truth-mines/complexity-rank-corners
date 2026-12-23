module

public import ComplexityRankCornersImpl.ComplexityRankValues.Ghost
public import ComplexityRankCornersImpl.ComplexityRankValues.Transfer

/-!
# Locally finite-dimensional algebras have the vanishing property for one ideal

A path is cut down by the unit `e` of the finite-dimensional algebra `F ∩ J`, where `F` contains the
path up to a small error.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

universe u

variable {A : Type u} [CStarAlgebra A]

theorem norm_le_one_of_proj {e : A} (h : star e * e = e) : ‖e‖ ≤ 1 := by
  have := CStarRing.norm_star_mul_self (x := e)
  rw [h] at this
  nlinarith [norm_nonneg e]

theorem isUnit_cutdown {e x x' : A} (hee : e * e = e) (he : ‖e‖ ≤ 1) {δ R : ℝ}
    (h : (1 + x) * (1 + x') = 1) (h' : (1 + x') * (1 + x) = 1) (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R)
    (hex : ‖e * x * (1 - e)‖ ≤ δ) (hex' : ‖e * x' * (1 - e)‖ ≤ δ) (hδ : δ * R < 1) :
    IsUnit (1 + e * x * e) := by
  have key : ∀ a b : A, (1 + a) * (1 + b) = 1 → ‖b‖ ≤ R → ‖e * a * (1 - e)‖ ≤ δ →
      ‖(1 + e * a * e) * (1 + e * b * e) - 1‖ < 1 := by
    intro a b hab hb hea
    have h1 : a + b + a * b = 0 := by
      have : (1 + a) * (1 + b) = 1 + (a + b + a * b) := by noncomm_ring
      rw [this] at hab
      simpa using hab
    have h2 : (1 + e * a * e) * (1 + e * b * e) - 1 = -(e * a * (1 - e) * b * e) := by
      have e1 : (1 + e * a * e) * (1 + e * b * e) - 1 =
          e * (a + b + a * b) * e - e * a * (1 - e * e) * b * e := by noncomm_ring
      rw [e1, h1, hee]; simp
    rw [h2, norm_neg]
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hea
    calc ‖e * a * (1 - e) * b * e‖ ≤ ‖e * a * (1 - e) * b‖ * ‖e‖ := norm_mul_le _ _
      _ ≤ (δ * R) * 1 := by
          gcongr
          · exact mul_nonneg hδ0 ((norm_nonneg b).trans hb)
          · exact (norm_mul_le _ _).trans (by gcongr)
      _ < 1 := by linarith
  exact isUnit_of_approx (i := .id ℂ A) Function.injective_id (key x x' h hx' hex)
    (key x' x h' hx hex')

theorem LocallyFD.ghost (hA : LocallyFD A) : Ghost Unit A := by
  intro Y _ _ _ L J hL hJ z hz
  let z' := invSec z hz.unit
  let R : ℝ := ‖z - 1‖ + ‖z' - 1‖ + ‖z'‖ + 1
  have hR1 : 1 ≤ R := by
    have : 0 ≤ ‖z - 1‖ + ‖z' - 1‖ + ‖z'‖ := by positivity
    linarith
  have hR : ∀ p, ‖z p - 1‖ ≤ R := fun p => by
    have h1 := (z - 1).norm_coe_le_norm p
    have : 0 ≤ ‖z' - 1‖ + ‖z'‖ := by positivity
    exact h1.trans (by linarith)
  have hR' : ∀ p, ‖z' p - 1‖ ≤ R := fun p => by
    have h1 := (z' - 1).norm_coe_le_norm p
    have : 0 ≤ ‖z - 1‖ + ‖z'‖ := by positivity
    exact h1.trans (by linarith)
  have hR'' : ∀ p, ‖z' p‖ ≤ R := fun p => by
    have h1 := z'.norm_coe_le_norm p
    have : 0 ≤ ‖z - 1‖ + ‖z' - 1‖ := by positivity
    exact h1.trans (by linarith)
  let δ : ℝ := 1 / (16 * R)
  have hδ : 0 < δ := by positivity
  have hδR : δ * R = 1 / 16 := by simp only [δ]; field_simp
  classical
  obtain ⟨X, hX⟩ := exists_net (z - 1) hδ
  obtain ⟨X', hX'⟩ := exists_net (z' - 1) hδ
  obtain ⟨F, hF, hFX⟩ := hA (X ∪ X') δ hδ
  have hzF : ∀ p, ∃ f ∈ F, ‖z p - 1 - f‖ ≤ 2 * δ := fun p => by
    obtain ⟨x, hx, hpx⟩ := hX p
    obtain ⟨f, hf, hxf⟩ := hFX x (Finset.mem_union_left _ hx)
    refine ⟨f, hf, ?_⟩
    have : z p - 1 - f = ((z - 1) p - x) + (x - f) := by
      change z p - 1 - f = (z p - 1 - x) + (x - f); abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  have hzF' : ∀ p, ∃ f ∈ F, ‖z' p - 1 - f‖ ≤ 2 * δ := fun p => by
    obtain ⟨x, hx, hpx⟩ := hX' p
    obtain ⟨f, hf, hxf⟩ := hFX x (Finset.mem_union_right _ hx)
    refine ⟨f, hf, ?_⟩
    have : z' p - 1 - f = ((z' - 1) p - x) + (x - f) := by
      change z' p - 1 - f = (z' p - 1 - x) + (x - f); abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  have hFc : IsClosed (F : Set A) := F.toSubmodule.closed_of_finiteDimensional
  -- the unit of `F ∩ J`
  let FJ : NonUnitalStarSubalgebra ℂ A := F ⊓ J ()
  have hFJ : FiniteDimensional ℂ FJ :=
    Submodule.finiteDimensional_of_le (S₁ := FJ.toSubmodule) (S₂ := F.toSubmodule)
      fun x hx => (NonUnitalStarAlgebra.mem_inf.1 hx).1
  obtain ⟨e, heFJ, he⟩ := exists_unit_of_finiteDimensional FJ
  obtain ⟨heF, heJ⟩ := NonUnitalStarAlgebra.mem_inf.1 heFJ
  have hes : star e = e := by
    have h1 := (he _ (star_mem heFJ)).1
    have h2 := congrArg star h1
    rw [star_mul, star_star] at h2
    exact h1.symm.trans h2
  have hee : e * e = e := (he e heFJ).1
  have hn : ‖e‖ ≤ 1 := norm_le_one_of_proj (by rw [hes, hee])
  have hn1 : ‖1 - e‖ ≤ 1 := norm_le_one_of_proj (by
    rw [star_sub, star_one, hes]
    have : (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
    rw [this, hee]; abel)
  have hcom : ∀ f ∈ F, e * f * (1 - e) = 0 := fun f hf => by
    have : e * f ∈ FJ := NonUnitalStarAlgebra.mem_inf.2 ⟨mul_mem heF hf, (hJ ()).mul_right f heJ⟩
    rw [mul_sub, mul_one, (he _ this).2, sub_self]
  have hcut : ∀ x : A, (∃ f ∈ F, ‖x - f‖ ≤ 2 * δ) → ‖e * x * (1 - e)‖ ≤ 2 * δ := by
    rintro x ⟨f, hf, hxf⟩
    have : e * x * (1 - e) = e * (x - f) * (1 - e) := by
      have h1 : e * (x - f) * (1 - e) = e * x * (1 - e) - e * f * (1 - e) := by noncomm_ring
      rw [h1, hcom f hf, sub_zero]
    rw [this]
    calc _ ≤ ‖e‖ * ‖x - f‖ * ‖1 - e‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * (2 * δ) * 1 := by gcongr
      _ = 2 * δ := by ring
  have hw : ∀ p, IsUnit (1 + e * (z p - 1) * e) := fun p =>
    isUnit_cutdown (x' := z' p - 1) hee hn (by
        rw [add_sub_cancel, add_sub_cancel]; exact mul_invSec hz.unit p)
      (by rw [add_sub_cancel, add_sub_cancel]; exact invSec_mul hz.unit p) (hR p) (hR' p)
      (hcut _ (hzF p)) (hcut _ (hzF' p)) (by linarith)
  let W : C(I × Y, A) := ⟨fun q => 1 + e * (z (fun _ => q.1, q.2) - 1) * e, by fun_prop⟩
  have hcorner : IsUnitSection (fun y => L y ⊓ ⨅ i, J i) (corner z) := by
    refine ⟨fun y => hz.unit _, fun y => ?_⟩
    have := mem_cubeField.1 (hz.mem (fun _ => 1, y))
    exact NonUnitalStarAlgebra.mem_inf.2 ⟨this.1, mem_iInf'.2 fun i => this.2.1 i rfl⟩
  have hideal : ∀ y, IsCIdeal (L y ⊓ ⨅ i, J i) := fun y =>
    (hL.ideal y).inf (isCIdeal_iInf hJ)
  have hW : Null (fun y => L y ⊓ ⨅ i, J i) (W.comp ⟨fun y => ((1 : I), y), by fun_prop⟩) := by
    refine ⟨W, ⟨fun q => hw _, fun q => ?_⟩, fun y => ?_, fun y => rfl⟩
    · change 1 + e * (z (fun _ => q.1, q.2) - 1) * e - 1 ∈ _
      rw [add_sub_cancel_left]
      refine NonUnitalStarAlgebra.mem_inf.2 ⟨?_, mem_iInf'.2 fun i => ?_⟩
      · exact (hL.ideal _).mul_right _ ((hL.ideal _).mul_left _ _
          (mem_cubeField.1 (hz.mem (fun _ => q.1, q.2))).1)
      · exact (hJ i).mul_left _ _ heJ
    · change 1 + e * (z (fun _ => 0, y) - 1) * e = 1
      rw [(mem_cubeField.1 (hz.mem (fun _ => 0, y))).2.2 ⟨(), rfl⟩]
      simp
  refine Null.of_near' hideal hcorner hW fun y => ?_
  set p : (Unit → I) × Y := (fun _ => 1, y) with hp
  change ‖1 + e * (z p - 1) * e - z p‖ * ‖z' p‖ < 1
  have hxJ : z p - 1 ∈ J () := (mem_cubeField.1 (hz.mem p)).2.1 () rfl
  obtain ⟨f, hf, hxf⟩ := hzF p
  have h2δ : 0 < 2 * δ := by positivity
  let f' := f * cut f (2 * δ)
  have hf' : f' ∈ FJ := NonUnitalStarAlgebra.mem_inf.2 ⟨mul_mem hf (cut_mem hFc hf h2δ),
    (hJ ()).mul_left _ _ (cut_mem_of_near (hJ ()) (.id ℂ A) hxJ h2δ hxf)⟩
  have hff' : ‖f - f'‖ ≤ 2 * δ := norm_sub_mul_cut_le f h2δ
  have hxf' : ‖z p - 1 - f'‖ ≤ 4 * δ := by
    have : z p - 1 - f' = (z p - 1 - f) + (f - f') := by abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  have hdiff : ‖1 + e * (z p - 1) * e - z p‖ ≤ 8 * δ := by
    have : 1 + e * (z p - 1) * e - z p = e * (z p - 1 - f') * e - (z p - 1 - f') := by
      have h1 : e * f' * e = f' := by rw [(he f' hf').1, (he f' hf').2]
      have h2 : e * (z p - 1 - f') * e = e * (z p - 1) * e - e * f' * e := by noncomm_ring
      rw [h2, h1]; abel
    rw [this]
    calc _ ≤ ‖e * (z p - 1 - f') * e‖ + ‖z p - 1 - f'‖ := norm_sub_le _ _
      _ ≤ 1 * (4 * δ) * 1 + 4 * δ := by
          refine add_le_add ((norm_mul_le _ _).trans ?_) hxf'
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr)
      _ = 8 * δ := by ring
  calc _ ≤ 8 * δ * R := by gcongr; exact hR'' p
    _ < 1 := by linarith

end ComplexityRankCornersImpl.ComplexityRankValues
