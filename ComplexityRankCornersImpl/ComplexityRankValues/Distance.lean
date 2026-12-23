module

public import ComplexityRankCornersImpl.ComplexityRankValues.Quotient

/-!
# Elements of a subalgebra close to an ideal

If an element of a C⋆-subalgebra `C` of `A` is within `δ` of a closed ideal `I`, then it is within
`δ` of `C ∩ I`.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankValues

theorem cut_mem_of_near {A C : Type*} [CStarAlgebra A] [CStarAlgebra C]
    {I : NonUnitalStarSubalgebra ℂ A} (hI : IsCIdeal I) (i : C →⋆ₙₐ[ℂ] A) {c : C} {x : A}
    (hx : x ∈ I) {δ : ℝ} (hδ : 0 < δ) (h : ‖x - i c‖ ≤ δ) : i (cut c δ) ∈ I := by
  obtain ⟨B, _, π, -, hker, -⟩ := exists_quotient hI
  rw [← hker]
  let φ : C →⋆ₙₐ[ℂ] B := (.ofClass π : A →⋆ₙₐ[ℂ] B).comp i
  have h1 : ‖φ c‖ ≤ δ := by
    have : φ c = -π (x - i c) := by
      rw [map_sub, (hker x).2 hx, zero_sub, neg_neg]; rfl
    rw [this, norm_neg]
    exact (NonUnitalStarAlgHom.norm_apply_le π _).trans h
  have hφ : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
      simpa using NonUnitalStarAlgHom.norm_apply_le φ x
  have h0 : cutFun δ 0 = 0 := cutFun_of_le (by positivity)
  have hs : φ (star c * c) = star (φ c) * φ c := by rw [map_mul, map_star]
  have hsa : IsSelfAdjoint (φ (star c * c)) := by rw [hs]; exact .star_mul_self _
  change φ (cut c δ) = 0
  rw [cut, ← cfcₙ_eq_cfc (continuous_cutFun hδ).continuousOn h0,
    NonUnitalStarAlgHom.map_cfcₙ φ (cutFun δ) (star c * c) (continuous_cutFun hδ).continuousOn h0
      hφ (.star_mul_self c) hsa, hs, ← cfcₙ_const_zero ℝ (star (φ c) * φ c)]
  refine cfcₙ_congr fun t ht => ?_
  rw [quasispectrum_eq_spectrum_union_zero] at ht
  rcases ht with ht | rfl
  · exact cutFun_of_le ((spectrum_star_mul_self ht).2.trans (by gcongr))
  · exact h0

theorem exists_mem_near {A C : Type*} [CStarAlgebra A] [CStarAlgebra C]
    {I : NonUnitalStarSubalgebra ℂ A} (hI : IsCIdeal I) (i : C →⋆ₙₐ[ℂ] A) {c : C} {x : A}
    (hx : x ∈ I) {δ : ℝ} (hδ : 0 < δ) (h : ‖x - i c‖ ≤ δ) :
    ∃ c' : C, i c' ∈ I ∧ ‖c - c'‖ ≤ δ := by
  refine ⟨c * cut c δ, ?_, norm_sub_mul_cut_le c hδ⟩
  rw [map_mul]
  exact hI.mul_left _ _ (cut_mem_of_near hI i hx hδ h)

end ComplexityRankCornersImpl.ComplexityRankValues
