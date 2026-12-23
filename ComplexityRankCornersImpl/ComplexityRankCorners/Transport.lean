module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Basic
public import ComplexityRankCornersImpl.ComplexityRankCorners.Projections

/-!
# Finite-dimensional subalgebras of a corner

Let `φ : B → A` be an injective star homomorphism with range `φ(1) A φ(1)`. For a finite-dimensional
star subalgebra `S` of `A`, a projection `e ∈ S`, a unitary `u` and orthogonal projections `r`, `s`
with `u e u⋆ + r + s = φ(1)`, the elements `u e x e u⋆ + λ r + μ s` with `x ∈ S` form a
finite-dimensional star subalgebra of the corner.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- The elements `u e x e u⋆ + λ r + μ s` with `x ∈ S`. -/
def cornerSet (S : StarSubalgebra ℂ A) (e u r s : A) : Set A :=
  {y | ∃ x ∈ S, ∃ l m : ℂ, y = u * (e * x * e) * star u + l • r + m • s}

/-- `cornerSet` as a star subalgebra of `B`. -/
theorem exists_subalgebra (φ : B →⋆ₙₐ[ℂ] A) (hφ : Function.Injective φ)
    (hr : ∀ a, φ 1 * a * φ 1 ∈ Set.range φ) (S : StarSubalgebra ℂ A) [FiniteDimensional ℂ S]
    {e u r s : A} (he : IsStarProjection e) (heS : e ∈ S) (hu : star u * u = 1)
    (hr1 : IsStarProjection r) (hs1 : IsStarProjection s) (hrs : r * s = 0)
    (hgr : u * e * star u * r = 0) (hgs : u * e * star u * s = 0)
    (hsum : u * e * star u + r + s = φ 1) :
    ∃ T : StarSubalgebra ℂ B, FiniteDimensional ℂ T ∧ (∀ b ∈ T, φ b ∈ cornerSet S e u r s) ∧
      ∀ y ∈ cornerSet S e u r s, ∃ b ∈ T, φ b = y := by
  have hee := he.isIdempotentElem.eq
  have hes := he.isSelfAdjoint.star_eq
  have hrr := hr1.isIdempotentElem.eq
  have hr' := hr1.isSelfAdjoint.star_eq
  have hss := hs1.isIdempotentElem.eq
  have hs' := hs1.isSelfAdjoint.star_eq
  have hsr : s * r = 0 := by
    have := congrArg star hrs
    rwa [star_mul, hr', hs', star_zero] at this
  have hrg : r * (u * e * star u) = 0 := by
    have := congrArg star hgr
    simpa only [star_mul, star_star, hr', hes, star_zero, mul_assoc] using this
  have hsg : s * (u * e * star u) = 0 := by
    have := congrArg star hgs
    simpa only [star_mul, star_star, hs', hes, star_zero, mul_assoc] using this
  -- the compressed elements absorb the projection `u e u⋆`
  have ab1 : ∀ x, u * (e * x * e) * star u * (u * e * star u) = u * (e * x * e) * star u := by
    intro x
    calc _ = u * (e * x * e) * (star u * u) * e * star u := by simp only [mul_assoc]
      _ = u * (e * x * (e * e)) * star u := by rw [hu]; simp only [mul_assoc, mul_one]
      _ = _ := by rw [hee]
  have ab2 : ∀ x, u * e * star u * (u * (e * x * e) * star u) = u * (e * x * e) * star u := by
    intro x
    calc _ = u * e * (star u * u) * (e * x * e) * star u := by simp only [mul_assoc]
      _ = u * (e * e * x * e) * star u := by rw [hu]; simp only [mul_assoc, one_mul]
      _ = _ := by rw [hee]
  have z1 : ∀ x, u * (e * x * e) * star u * r = 0 := fun x => by
    rw [← ab1 x, mul_assoc, hgr, mul_zero]
  have z2 : ∀ x, u * (e * x * e) * star u * s = 0 := fun x => by
    rw [← ab1 x, mul_assoc, hgs, mul_zero]
  have z3 : ∀ x, r * (u * (e * x * e) * star u) = 0 := fun x => by
    rw [← ab2 x, ← mul_assoc, hrg, zero_mul]
  have z4 : ∀ x, s * (u * (e * x * e) * star u) = 0 := fun x => by
    rw [← ab2 x, ← mul_assoc, hsg, zero_mul]
  have hmul : ∀ x y, u * (e * x * e) * star u * (u * (e * y * e) * star u) =
      u * (e * (x * e * y) * e) * star u := by
    intro x y
    calc _ = u * (e * x * e) * (star u * u) * (e * y * e) * star u := by simp only [mul_assoc]
      _ = u * (e * x * (e * e) * y * e) * star u := by rw [hu]; simp only [mul_assoc, one_mul]
      _ = _ := by rw [hee]; simp only [mul_assoc]
  have hg1 : u * e * star u = u * (e * 1 * e) * star u := by rw [mul_one, hee]
  have hlift : ∀ y ∈ cornerSet S e u r s, ∃ b, φ b = y := by
    rintro _ ⟨x, -, l, m, rfl⟩
    obtain ⟨b, hb⟩ := hr (u * (e * x * e) * star u + l • r + m • s)
    refine ⟨b, hb.trans ?_⟩
    rw [← hsum]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ab1, ab2, z1, z2, z3, z4, hgr, hgs,
      hrg, hsg, hrr, hss, hrs, hsr, smul_zero, add_zero, zero_add]
  let T : StarSubalgebra ℂ B :=
    { carrier := {b | φ b ∈ cornerSet S e u r s}
      mul_mem' := by
        rintro a b ⟨x, hx, l, m, ha⟩ ⟨y, hy, l', m', hb⟩
        refine ⟨x * e * y, mul_mem (mul_mem hx heS) hy, l * l', m * m', ?_⟩
        rw [map_mul, ha, hb]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hmul, z1, z2, z3, z4, hrr, hss,
          hrs, hsr, smul_zero, add_zero, zero_add, smul_smul, mul_comm]
      add_mem' := by
        rintro a b ⟨x, hx, l, m, ha⟩ ⟨y, hy, l', m', hb⟩
        refine ⟨x + y, add_mem hx hy, l + l', m + m', ?_⟩
        rw [map_add, ha, hb]
        simp only [mul_add, add_mul, add_smul]
        abel
      algebraMap_mem' := by
        intro c
        refine ⟨c • 1, S.smul_mem (one_mem S) c, c, c, ?_⟩
        rw [Algebra.algebraMap_eq_smul_one, map_smul, ← hsum, mul_smul_comm, smul_mul_assoc,
          mul_one, hee, mul_smul_comm, smul_mul_assoc, smul_add, smul_add]
      star_mem' := by
        rintro a ⟨x, hx, l, m, ha⟩
        refine ⟨star x, star_mem hx, star l, star m, ?_⟩
        rw [map_star, ha]
        simp only [star_add, star_mul, star_smul, star_star, hes, hr', hs', mul_assoc] }
  refine ⟨T, ?_, fun b hb => hb, fun y hy => ?_⟩
  · -- `T` is the image of `S × ℂ × ℂ`
    let L : (S × ℂ × ℂ) →ₗ[ℂ] A :=
      { toFun := fun p => u * (e * p.1 * e) * star u + p.2.1 • r + p.2.2 • s
        map_add' := by
          intro p q
          simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add,
            mul_add, add_mul, add_smul]
          abel
        map_smul' := by
          intro c p
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, mul_smul_comm, smul_mul_assoc,
            smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
    let ψ : T →ₗ[ℂ] LinearMap.range L :=
      { toFun := fun b => ⟨φ b.1, by
          obtain ⟨x, hx, l, m, h⟩ := b.2
          exact ⟨(⟨x, hx⟩, l, m), h.symm⟩⟩
        map_add' := fun a b => Subtype.ext (map_add φ _ _)
        map_smul' := fun c a => Subtype.ext (map_smul φ _ _) }
    exact FiniteDimensional.of_injective ψ fun a b h =>
      Subtype.ext (hφ (congrArg Subtype.val h))
  · obtain ⟨b, hb⟩ := hlift y hy
    have hbT : φ b ∈ cornerSet S e u r s := by rw [hb]; exact hy
    exact ⟨b, hbT, hb⟩

theorem exists_scalar {r : A} (hr : IsStarProjection r) {l : ℂ} (h : ‖l • r‖ ≤ 1) :
    ∃ l' : ℂ, ‖l'‖ ≤ 1 ∧ l • r = l' • r := by
  by_cases h0 : r = 0
  · exact ⟨0, by simp, by simp [h0]⟩
  · refine ⟨l, ?_, rfl⟩
    have h1 : ‖r‖ * ‖r‖ = ‖r‖ := by
      rw [← CStarRing.norm_star_mul_self, hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq]
    have h2 : ‖r‖ = 1 := mul_left_cancel₀ (norm_ne_zero_iff.2 h0) (by rw [h1, mul_one])
    rwa [norm_smul, h2, mul_one] at h

/-- Contractions in `cornerSet` have contractive coefficients. -/
theorem exists_normal_form {S : StarSubalgebra ℂ A} {e u r s : A} (he : IsStarProjection e)
    (heS : e ∈ S) (hu : star u * u = 1) (hr1 : IsStarProjection r)
    (hs1 : IsStarProjection s) (hrs : r * s = 0) (hgr : u * e * star u * r = 0)
    (hgs : u * e * star u * s = 0) {y : A} (hy : y ∈ cornerSet S e u r s) (hy1 : ‖y‖ ≤ 1) :
    ∃ x ∈ S, ‖x‖ ≤ 1 ∧ e * x * e = x ∧ ∃ l m : ℂ, ‖l‖ ≤ 1 ∧ ‖m‖ ≤ 1 ∧
      y = u * x * star u + l • r + m • s := by
  obtain ⟨x, hx, l, m, rfl⟩ := hy
  have hee := he.isIdempotentElem.eq
  have hrr := hr1.isIdempotentElem.eq
  have hss := hs1.isIdempotentElem.eq
  have h1 : e * star u * r = 0 := by
    calc e * star u * r = star u * u * (e * star u * r) := by rw [hu, one_mul]
      _ = star u * (u * e * star u * r) := by simp only [mul_assoc]
      _ = 0 := by rw [hgr, mul_zero]
  have h2 : e * star u * s = 0 := by
    calc e * star u * s = star u * u * (e * star u * s) := by rw [hu, one_mul]
      _ = star u * (u * e * star u * s) := by simp only [mul_assoc]
      _ = 0 := by rw [hgs, mul_zero]
  have h1' : r * u * e = 0 := by
    have := congrArg star h1
    simpa only [star_mul, star_star, he.isSelfAdjoint.star_eq, hr1.isSelfAdjoint.star_eq, star_zero,
      mul_assoc] using this
  have h2' : s * u * e = 0 := by
    have := congrArg star h2
    simpa only [star_mul, star_star, he.isSelfAdjoint.star_eq, hs1.isSelfAdjoint.star_eq, star_zero,
      mul_assoc] using this
  have hsr : s * r = 0 := by
    have := congrArg star hrs
    rwa [star_mul, hr1.isSelfAdjoint.star_eq, hs1.isSelfAdjoint.star_eq, star_zero] at this
  set y := u * (e * x * e) * star u + l • r + m • s with hy
  have nu : ‖u‖ ≤ 1 := norm_le_one_of_unitary hu
  have nu' : ‖star u‖ ≤ 1 := by rwa [norm_star]
  have e1 : e * star u * y * (u * e) = e * x * e := by
    calc _ = e * (star u * u) * (e * x * e) * (star u * u) * e + l • (e * star u * r * (u * e)) +
          m • (e * star u * s * (u * e)) := by
            simp only [hy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = e * e * x * (e * e) := by rw [hu, h1, h2]; simp [mul_assoc]
      _ = _ := by rw [hee]
  have e2 : r * y * r = l • r := by
    calc _ = r * u * e * (x * e * star u * r) + l • (r * r * r) + m • (r * s * r) := by
            simp only [hy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [h1', hrr, hrr, hrs]; simp
  have e3 : s * y * s = m • s := by
    calc _ = s * u * e * (x * e * star u * s) + l • (s * r * s) + m • (s * s * s) := by
            simp only [hy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [h2', hss, hss, hsr]; simp
  have ne : ‖e‖ ≤ 1 := he.norm_le
  obtain ⟨l', hl', hl⟩ := exists_scalar hr1 (l := l) (by
    rw [← e2]; exact norm_mul_le_one (norm_mul_le_one hr1.norm_le hy1) hr1.norm_le)
  obtain ⟨m', hm', hm⟩ := exists_scalar hs1 (l := m) (by
    rw [← e3]; exact norm_mul_le_one (norm_mul_le_one hs1.norm_le hy1) hs1.norm_le)
  refine ⟨e * x * e, mul_mem (mul_mem heS hx) heS, ?_, ?_, l', m', hl', hm', by rw [hy, hl, hm]⟩
  · rw [← e1]
    exact norm_mul_le_one (norm_mul_le_one (norm_mul_le_one ne nu') hy1) (norm_mul_le_one nu ne)
  · calc _ = e * e * x * (e * e) := by simp only [mul_assoc]
      _ = _ := by rw [hee]

end ComplexityRankCornersImpl.ComplexityRankCorners
