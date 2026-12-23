module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Closed ideals of a C⋆-algebra and a cut-off by functional calculus

For `a ∈ A` and `δ > 0` the element `cut a δ = g(a⋆a)`, with `g = 0` on `[0, δ²]`, satisfies
`‖a - a * cut a δ‖ ≤ δ`. It lies in every closed ideal that contains `a` and is killed by every
homomorphism `φ` with `‖φ a‖ ≤ δ`.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {A : Type*} [CStarAlgebra A]

/-- Closed two-sided star-closed ideals of `A`. -/
structure IsCIdeal (I : NonUnitalStarSubalgebra ℂ A) : Prop where
  isClosed : IsClosed (I : Set A)
  mul_left : ∀ a : A, ∀ x ∈ I, a * x ∈ I

theorem IsCIdeal.mul_right {I : NonUnitalStarSubalgebra ℂ A} (hI : IsCIdeal I) (a : A) {x : A}
    (hx : x ∈ I) : x * a ∈ I := by
  simpa using star_mem (hI.mul_left (star a) _ (star_mem hx))

theorem isCIdeal_bot : IsCIdeal (⊥ : NonUnitalStarSubalgebra ℂ A) where
  isClosed := by
    rw [NonUnitalStarAlgebra.coe_bot]
    exact isClosed_singleton
  mul_left a x hx := by
    rw [NonUnitalStarAlgebra.mem_bot] at hx ⊢
    simp [hx]

theorem isCIdeal_top : IsCIdeal (⊤ : NonUnitalStarSubalgebra ℂ A) where
  isClosed := by simp
  mul_left a x hx := by simp

theorem IsCIdeal.inf {I J : NonUnitalStarSubalgebra ℂ A} (hI : IsCIdeal I) (hJ : IsCIdeal J) :
    IsCIdeal (I ⊓ J) where
  isClosed := by
    rw [NonUnitalStarAlgebra.coe_inf]
    exact hI.isClosed.inter hJ.isClosed
  mul_left a x hx := by
    rw [NonUnitalStarAlgebra.mem_inf] at hx ⊢
    exact ⟨hI.mul_left a x hx.1, hJ.mul_left a x hx.2⟩

theorem mem_iInf' {ι : Sort*} {I : ι → NonUnitalStarSubalgebra ℂ A} {x : A} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := NonUnitalStarAlgebra.mem_iInf

theorem isCIdeal_iInf {ι : Sort*} {I : ι → NonUnitalStarSubalgebra ℂ A}
    (hI : ∀ i, IsCIdeal (I i)) : IsCIdeal (⨅ i, I i) where
  isClosed := by
    have : ((⨅ i, I i : NonUnitalStarSubalgebra ℂ A) : Set A) = ⋂ i, (I i : Set A) := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i => (hI i).isClosed
  mul_left a x hx := by
    rw [mem_iInf'] at hx ⊢
    exact fun i => (hI i).mul_left a x (hx i)

/-- The function used in `cut`. -/
noncomputable def cutFun (δ t : ℝ) : ℝ := max (t - δ ^ 2) 0 / max t (δ ^ 2)

theorem cutFun_of_le {δ t : ℝ} (h : t ≤ δ ^ 2) : cutFun δ t = 0 := by
  simp [cutFun, max_eq_right (sub_nonpos.2 h)]

theorem continuous_cutFun {δ : ℝ} (hδ : 0 < δ) : Continuous (cutFun δ) := by
  unfold cutFun
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  have : 0 < δ ^ 2 := by positivity
  exact (lt_max_of_lt_right this).ne'

theorem cutFun_mem {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) : 0 ≤ cutFun δ t ∧ cutFun δ t ≤ 1 := by
  have h2 : 0 < δ ^ 2 := by positivity
  have hm : 0 < max t (δ ^ 2) := lt_max_of_lt_right h2
  refine ⟨div_nonneg (le_max_right _ _) hm.le, (div_le_one hm).2 ?_⟩
  exact max_le ((sub_le_self _ h2.le).trans (le_max_left _ _)) (ht.trans (le_max_left _ _))

theorem cutFun_bound {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    t * (1 - cutFun δ t) ^ 2 ≤ δ ^ 2 := by
  have h2 : 0 < δ ^ 2 := by positivity
  rcases le_total t (δ ^ 2) with h | h
  · simpa [cutFun_of_le h] using h
  · have ht' : 0 < t := h2.trans_le h
    have : 1 - cutFun δ t = δ ^ 2 / t := by
      rw [cutFun, max_eq_left (sub_nonneg.2 h), max_eq_left h]
      field_simp
      ring
    rw [this, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg ht h2.le) (sub_nonneg.2 h)]

/-- The cut-off `g(a⋆a)`. -/
noncomputable def cut (a : A) (δ : ℝ) : A := cfc (cutFun δ) (star a * a)

theorem spectrum_star_mul_self {a : A} {t : ℝ} (ht : t ∈ spectrum ℝ (star a * a)) :
    0 ≤ t ∧ t ≤ ‖a‖ ^ 2 := by
  refine ⟨spectrum_star_mul_self_nonneg t ht, ?_⟩
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    simp [spectrum.of_subsingleton] at ht
  have h := spectrum.norm_le_norm_of_mem ht
  rw [CStarRing.norm_star_mul_self] at h
  calc t ≤ ‖t‖ := Real.le_norm_self t
    _ ≤ ‖a‖ ^ 2 := by rw [sq]; exact h

theorem isSelfAdjoint_cut (a : A) (δ : ℝ) : IsSelfAdjoint (cut a δ) := cfc_predicate _ _

theorem norm_one_sub_cut_le (a : A) {δ : ℝ} (hδ : 0 < δ) : ‖1 - cut a δ‖ ≤ 1 := by
  have hc := (continuous_cutFun hδ).continuousOn (s := spectrum ℝ (star a * a))
  have : 1 - cut a δ = cfc (fun t => 1 - cutFun δ t) (star a * a) := by
    rw [cfc_sub (fun _ => (1 : ℝ)) (cutFun δ) (star a * a), cfc_const_one ℝ (star a * a), cut]
  rw [this]
  refine norm_cfc_le zero_le_one fun t ht => ?_
  have := cutFun_mem hδ (spectrum_star_mul_self ht).1
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem norm_sub_mul_cut_le (a : A) {δ : ℝ} (hδ : 0 < δ) : ‖a - a * cut a δ‖ ≤ δ := by
  have hc := (continuous_cutFun hδ).continuousOn (s := spectrum ℝ (star a * a))
  set b := star a * a with hb
  have h1 : 1 - cut a δ = cfc (fun t => 1 - cutFun δ t) b := by
    rw [cfc_sub (fun _ => (1 : ℝ)) (cutFun δ) b, cfc_const_one ℝ b, cut]
  have hsa : star (1 - cut a δ) = 1 - cut a δ := by
    rw [star_sub, star_one, (isSelfAdjoint_cut a δ).star_eq]
  have hb' : IsSelfAdjoint b := .star_mul_self a
  have e2 : b * cfc (fun t => 1 - cutFun δ t) b = cfc (fun t => t * (1 - cutFun δ t)) b := by
    rw [cfc_mul (fun t => t) (fun t => 1 - cutFun δ t) b, cfc_id' ℝ b]
  have h2 : star (a - a * cut a δ) * (a - a * cut a δ) =
      cfc (fun t => t * (1 - cutFun δ t) ^ 2) b := by
    have e : a - a * cut a δ = a * (1 - cut a δ) := by rw [mul_sub, mul_one]
    rw [e, star_mul, hsa, mul_assoc, ← mul_assoc (star a), ← hb, h1, e2,
      ← cfc_mul (fun t => 1 - cutFun δ t) (fun t => t * (1 - cutFun δ t)) b]
    exact congrArg (fun f => cfc f b) (funext fun t => by ring)
  have h3 : ‖a - a * cut a δ‖ * ‖a - a * cut a δ‖ ≤ δ ^ 2 := by
    rw [← CStarRing.norm_star_mul_self, h2]
    refine norm_cfc_le (by positivity) fun t ht => ?_
    have ht0 := (spectrum_star_mul_self ht).1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact cutFun_bound hδ ht0
  nlinarith [norm_nonneg (a - a * cut a δ)]

theorem cut_mem {S : NonUnitalStarSubalgebra ℂ A} (hS : IsClosed (S : Set A)) {a : A}
    (ha : a ∈ S) {δ : ℝ} (hδ : 0 < δ) : cut a δ ∈ S := by
  have h0 : cutFun δ 0 = 0 := cutFun_of_le (by positivity)
  rw [cut, ← cfcₙ_eq_cfc (continuous_cutFun hδ).continuousOn h0]
  exact cfcₙ_mem _ (mul_mem (star_mem ha) ha)

theorem map_cut_eq_zero {B : Type*} [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) {a : A} {δ : ℝ} (hδ : 0 < δ)
    (h : ‖φ a‖ ≤ δ) : φ (cut a δ) = 0 := by
  have hφ : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
      simpa using NonUnitalStarAlgHom.norm_apply_le φ x
  have hc := (continuous_cutFun hδ).continuousOn (s := spectrum ℝ (star a * a))
  have hs : φ (star a * a) = star (φ a) * φ a := by rw [map_mul, map_star]
  have hsa : IsSelfAdjoint (φ (star a * a)) := by rw [hs]; exact .star_mul_self _
  rw [cut, StarAlgHom.map_cfc φ (cutFun δ) (star a * a) hc hφ (.star_mul_self a) hsa, hs,
    ← cfc_const_zero ℝ (star (φ a) * φ a)]
  refine cfc_congr fun t ht => ?_
  exact cutFun_of_le ((spectrum_star_mul_self ht).2.trans (by gcongr))

end ComplexityRankCornersImpl.ComplexityRankValues
