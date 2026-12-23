module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Calculus
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Perturbation of projections and unitaries

Almost projections are close to projections, almost unitaries are close to unitaries, and close
projections are conjugate by a unitary close to `1`. The second part states this for sequences.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

theorem isClosed_of_finiteDimensional (S : StarSubalgebra ℂ A) [h : FiniteDimensional ℂ S] :
    IsClosed (S : Set A) := by
  have : FiniteDimensional ℂ (Subalgebra.toSubmodule S.toSubalgebra) := h
  exact (Subalgebra.toSubmodule S.toSubalgebra).closed_of_finiteDimensional

/-- Elements of finite-dimensional subalgebras have finite spectrum. -/
theorem finite_spectrum (S : StarSubalgebra ℂ A) [h : FiniteDimensional ℂ S] {a : A} (ha : a ∈ S) :
    (spectrum ℝ a).Finite := by
  have : FiniteDimensional ℝ S := Module.Finite.trans ℂ S
  obtain ⟨P, hP, hP0⟩ := IsIntegral.of_finite ℝ (⟨a, ha⟩ : S)
  have h1 : Polynomial.aeval a P = 0 := by
    have h2 : Polynomial.aeval (⟨a, ha⟩ : S) P = 0 := hP0
    have h3 := congrArg (S.subtype.restrictScalars ℝ).toAlgHom h2
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h3
    exact h3
  refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
  have h4 := spectrum.subset_polynomial_aeval a P ⟨t, ht, rfl⟩
  rw [h1] at h4
  have h5 : Polynomial.eval t P = 0 := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · simp [spectrum.of_subsingleton] at ht
    · simpa using h4
  simpa [hP.ne_zero] using h5

/-- The cut-off function: `0` up to `1 / 4` and `1` from `3 / 4` on. -/
def cutoff (t : ℝ) : ℝ := max 0 (min 1 (2 * t - 1 / 2))

theorem continuous_cutoff : Continuous cutoff := by unfold cutoff; fun_prop

theorem cutoff_of_le {t : ℝ} (h : t ≤ 1 / 4) : cutoff t = 0 := by
  unfold cutoff; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)

theorem cutoff_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : cutoff t = 1 := by
  unfold cutoff; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem le_or_ge_of_abs_le {t : ℝ} (h : |t * t - t| ≤ 1 / 8) : t ≤ 1 / 4 ∨ 3 / 4 ≤ t := by
  by_contra! H
  rw [abs_le] at h
  nlinarith [H.1, H.2]

/-- An almost projection is close to a projection. -/
theorem exists_isStarProjection {a : A} (ha : IsSelfAdjoint a) (h : ‖a * a - a‖ ≤ 1 / 8) :
    ∃ e : A, IsStarProjection e ∧ ‖e - a‖ ≤ 2 * ‖a * a - a‖ ∧
      (∀ S : StarSubalgebra ℂ A, IsClosed (S : Set A) → a ∈ S → e ∈ S) ∧
      (∀ g, g * a = a → g * e = e) ∧ ∀ g, a * g = a → e * g = e := by
  have hsq : cfc (fun t : ℝ => t * t - t) a = a * a - a := by
    rw [cfc_sub (fun t : ℝ => t * t) (fun t => t) a, cfc_mul (fun t : ℝ => t) (fun t => t) a,
      cfc_id' ℝ a]
  have hspec : ∀ t ∈ spectrum ℝ a, |t * t - t| ≤ ‖a * a - a‖ := fun t ht => by
    rw [← hsq]
    exact norm_apply_le_norm_cfc (fun t : ℝ => t * t - t) a ht
  have hc := continuous_cutoff
  have hm : Continuous fun t : ℝ => cutoff t * (max t (1 / 8))⁻¹ :=
    hc.mul (Continuous.inv₀ (by fun_prop) fun t => (lt_max_of_lt_right (by norm_num)).ne')
  have hfac : ∀ t : ℝ, t * (cutoff t * (max t (1 / 8))⁻¹) = cutoff t := fun t => by
    rcases le_or_gt t (1 / 4) with h1 | h1
    · rw [cutoff_of_le h1]; ring
    · rw [max_eq_left (by linarith)]
      field_simp
  have e1 : cfc cutoff a = a * cfc (fun t : ℝ => cutoff t * (max t (1 / 8))⁻¹) a := by
    conv_rhs => rw [← cfc_id' ℝ a, cfc_id' ℝ a]
    nth_rewrite 2 [← cfc_id' ℝ a]
    rw [← cfc_mul (fun t : ℝ => t) _ a (by fun_prop) hm.continuousOn]
    exact cfc_congr fun t _ => (hfac t).symm
  have e2 : cfc cutoff a = cfc (fun t : ℝ => cutoff t * (max t (1 / 8))⁻¹) a * a := by
    nth_rewrite 3 [← cfc_id' ℝ a]
    rw [← cfc_mul _ (fun t : ℝ => t) a hm.continuousOn (by fun_prop)]
    exact cfc_congr fun t _ => by rw [mul_comm]; exact (hfac t).symm
  refine ⟨cfc cutoff a, ⟨?_, cfc_predicate _ a⟩, ?_, fun S hS haS => ?_, fun g hg => ?_,
    fun g hg => ?_⟩
  · change cfc cutoff a * cfc cutoff a = cfc cutoff a
    rw [← cfc_mul cutoff cutoff a hc.continuousOn hc.continuousOn]
    refine cfc_congr fun t ht => ?_
    rcases le_or_ge_of_abs_le ((hspec t ht).trans h) with h1 | h1
    · simp [cutoff_of_le h1]
    · simp [cutoff_of_ge h1]
  · nth_rewrite 2 [← cfc_id' ℝ a]
    rw [← cfc_sub cutoff (fun t => t) a hc.continuousOn (by fun_prop)]
    refine norm_cfc_le (by positivity) fun t ht => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hspec t ht) zero_le_two)
    rw [Real.norm_eq_abs, show t * t - t = t * (t - 1) by ring, abs_mul]
    rcases le_or_ge_of_abs_le ((hspec t ht).trans h) with h1 | h1
    · rw [cutoff_of_le h1, zero_sub, abs_neg, abs_of_nonpos (by linarith : t - 1 ≤ 0)]
      nlinarith [abs_nonneg t]
    · rw [cutoff_of_ge h1, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ t)]
      nlinarith [abs_nonneg (t - 1)]
  · exact cfc_mem (𝕜' := ℂ) (s := S) cutoff haS
  · rw [e1, ← mul_assoc, hg]
  · rw [e2, mul_assoc, hg]

/-- An almost unitary is close to a unitary. -/
theorem exists_unitary {v : A} (h1 : ‖star v * v - 1‖ ≤ 1 / 2) (h2 : ‖v * star v - 1‖ ≤ 1 / 2) :
    ∃ r : A, star (v * r) * (v * r) = 1 ∧ v * r * star (v * r) = 1 ∧
      ‖v * r - v‖ ≤ ‖v‖ * (2 * ‖star v * v - 1‖) ∧
      (∀ S : StarSubalgebra ℂ A, IsClosed (S : Set A) → v ∈ S → r ∈ S) ∧
      ∀ g, Commute (star v * v) g → Commute r g := by
  set w := star v * v with hw
  have hwsa : IsSelfAdjoint w := .star_mul_self v
  have hspec : ∀ t ∈ spectrum ℝ w, |t - 1| ≤ ‖w - 1‖ := fun t ht => by
    have e : cfc (fun t : ℝ => t - 1) w = w - 1 := by
      rw [cfc_sub (fun t : ℝ => t) (fun _ => 1) w, cfc_id' ℝ w, cfc_const_one ℝ w]
    rw [← e]
    exact norm_apply_le_norm_cfc (fun t : ℝ => t - 1) w ht
  have hpos : ∀ t : ℝ, 0 < √(max t (1 / 2)) := fun t =>
    Real.sqrt_pos.2 (lt_max_of_lt_right (by norm_num))
  let f : ℝ → ℝ := fun t => (√(max t (1 / 2)))⁻¹
  have hf : Continuous f := Continuous.inv₀ (by fun_prop) fun t => (hpos t).ne'
  have hrw : cfc f w * w = w * cfc f w := (hwsa.commute_cfc (Commute.refl w) f).eq
  have hrr : cfc f w * w * cfc f w = 1 := by
    nth_rewrite 2 [← cfc_id' ℝ w]
    rw [← cfc_mul f (fun t : ℝ => t) w hf.continuousOn (by fun_prop),
      ← cfc_mul (fun t => f t * t) f w (hf.mul continuous_id).continuousOn hf.continuousOn,
      ← cfc_one ℝ w]
    refine cfc_congr fun t ht => ?_
    have h3 := abs_le.1 ((hspec t ht).trans h1)
    have h4 : max t (1 / 2) = t := max_eq_left (by linarith)
    have h5 : (0 : ℝ) < t := by linarith
    simp only [f, h4, Pi.one_apply]
    have := Real.mul_self_sqrt h5.le
    have h6 := (Real.sqrt_pos.2 h5).ne'
    field_simp
    nlinarith
  have hsr : star (cfc f w) = cfc f w := (cfc_predicate f w : IsSelfAdjoint _).star_eq
  have hu : star (v * cfc f w) * (v * cfc f w) = 1 := by
    rw [star_mul, hsr, mul_assoc, ← mul_assoc (star v), ← hw, ← mul_assoc, hrr]
  refine ⟨cfc f w, hu, ?_, ?_, fun S hS hvS => ?_, fun g hg => hwsa.commute_cfc hg f⟩
  · have hv : IsUnit (v * star v) := by
      have : ‖1 - v * star v‖ < 1 := by rw [norm_sub_rev]; linarith
      simpa using isUnit_one_sub_of_norm_lt_one this
    obtain ⟨y, hy⟩ := hv.exists_right_inv
    -- `v r` has a right inverse
    have hr2 : cfc f w * (w * cfc f w) = 1 := by rw [← mul_assoc, hrr]
    have hinv : v * cfc f w * (w * cfc f w * (star v * y)) = 1 := by
      rw [mul_assoc v, ← mul_assoc (cfc f w), hr2, one_mul, ← mul_assoc, hy]
    calc v * cfc f w * star (v * cfc f w)
        = v * cfc f w * star (v * cfc f w) * (v * cfc f w * (w * cfc f w * (star v * y))) := by
          rw [hinv, mul_one]
      _ = v * cfc f w * (star (v * cfc f w) * (v * cfc f w)) * (w * cfc f w * (star v * y)) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hu, mul_one, hinv]
  · rw [show v * cfc f w - v = v * (cfc f w - 1) by rw [mul_sub, mul_one]]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
    rw [show cfc f w - 1 = cfc (fun t => f t - 1) w by
      rw [cfc_sub f (fun _ => 1) w hf.continuousOn (by fun_prop), cfc_const_one ℝ w]]
    refine norm_cfc_le (by positivity) fun t ht => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hspec t ht) zero_le_two)
    have h3 := abs_le.1 ((hspec t ht).trans h1)
    have h5 : (1 / 2 : ℝ) ≤ t := by linarith
    have h6 := Real.sqrt_pos.2 (by linarith : 0 < t)
    have h7 := Real.mul_self_sqrt (by linarith : 0 ≤ t)
    have h8 : 1 / 2 ≤ √t := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    simp only [f, max_eq_left h5, Real.norm_eq_abs]
    rw [show (√t)⁻¹ - 1 = (1 - √t) * (√t)⁻¹ by field_simp, abs_mul, abs_of_pos (inv_pos.2 h6),
      ← div_eq_mul_inv, div_le_iff₀ h6]
    have h9 : |t - 1| = |1 - √t| * (1 + √t) := by
      nth_rewrite 1 [← abs_of_pos (by linarith : 0 < 1 + √t)]
      rw [abs_sub_comm t 1, ← abs_mul]
      congr 1
      linarith
    rw [h9]
    nlinarith [abs_nonneg (1 - √t), mul_nonneg (abs_nonneg (1 - √t)) (by linarith : 0 ≤ √t - 1 / 2),
      mul_nonneg (abs_nonneg (1 - √t)) (mul_self_nonneg √t)]
  · exact cfc_mem (𝕜' := ℂ) (s := S) f (mul_mem (star_mem hvS) hvS)

theorem norm_le_one_of_unitary {u : A} (h : star u * u = 1) : ‖u‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · simp [Subsingleton.elim u 0]
  · have : ‖u‖ * ‖u‖ = 1 := by rw [← CStarRing.norm_star_mul_self, h, norm_one]
    nlinarith [norm_nonneg u]

/-- Close projections are conjugate by a unitary close to `1`. -/
theorem exists_conj {e g : A} (he : IsStarProjection e) (hg : IsStarProjection g)
    (h : ‖e - g‖ ≤ 1 / 16) :
    ∃ u : A, star u * u = 1 ∧ u * star u = 1 ∧ u * e * star u = g ∧ ‖u - 1‖ ≤ 32 * ‖e - g‖ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      by simp⟩
  have he1 := he.isIdempotentElem.eq
  have hg1 := hg.isIdempotentElem.eq
  have he2 := he.isSelfAdjoint.star_eq
  have hg2 := hg.isSelfAdjoint.star_eq
  have ne : ‖e‖ ≤ 1 := he.norm_le
  have ng : ‖g‖ ≤ 1 := hg.norm_le
  set d := ‖e - g‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  set v := g * e + (1 - g) * (1 - e) with hv
  have hsv : star v = e * g + (1 - e) * (1 - g) := by
    simp only [hv, star_add, star_mul, star_sub, star_one, he2, hg2]
  have hv1 : v - 1 = g * (e - g) - (e - g) * e := by
    have h2 : g * (e - g) - (e - g) * e = 2 • (g * e) - g * g - e * e := by noncomm_ring
    rw [h2, he1, hg1, hv]
    noncomm_ring
  have nv1 : ‖v - 1‖ ≤ 2 * d := by
    rw [hv1]
    refine (norm_sub_le _ _).trans ?_
    have a1 := norm_mul_le g (e - g)
    have a2 := norm_mul_le (e - g) e
    nlinarith [norm_nonneg g, norm_nonneg e]
  have nv : ‖v‖ ≤ 2 := by
    have := norm_add_le (v - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith
  have nsv : ‖star v - 1‖ ≤ 2 * d := by
    rw [← star_one, ← star_sub, norm_star]; simpa using nv1
  have n1 : ‖star v * v - 1‖ ≤ 6 * d := by
    rw [show star v * v - 1 = (star v - 1) * v + (v - 1) by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    have := norm_mul_le (star v - 1) v
    nlinarith [norm_nonneg v, norm_nonneg (star v - 1)]
  have n2 : ‖v * star v - 1‖ ≤ 6 * d := by
    rw [show v * star v - 1 = v * (star v - 1) + (v - 1) by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    have := norm_mul_le v (star v - 1)
    nlinarith [norm_nonneg v, norm_nonneg (star v - 1)]
  obtain ⟨r, hu1, hu2, hr, -, hc⟩ := exists_unitary (v := v) (by linarith) (by linarith)
  have hve : v * e = g * v := by
    have a1 : v * e = g * (e * e) + (1 - g) * (e - e * e) := by rw [hv]; noncomm_ring
    have a2 : g * v = g * g * e + (g - g * g) * (1 - e) := by rw [hv]; noncomm_ring
    rw [a1, a2, he1, hg1]; simp
  have hve' : e * star v = star v * g := by
    have := congrArg star hve
    simpa only [star_mul, he2, hg2] using this
  have hre : r * e = e * r := hc e (by
    change star v * v * e = e * (star v * v)
    rw [mul_assoc, hve, ← mul_assoc, ← hve', mul_assoc])
  refine ⟨v * r, hu1, hu2, ?_, ?_⟩
  · rw [mul_assoc v, hre, ← mul_assoc, hve, mul_assoc g, mul_assoc g, hu2, mul_one]
  · have := norm_add_le (v * r - v) (v - 1)
    rw [sub_add_sub_cancel] at this
    nlinarith [norm_nonneg v, norm_nonneg (star v * v - 1)]

/-! ### Sequences -/

/-- The adjoint of a bounded sequence. -/
def adj (a : BSeq A) : BSeq A :=
  ⟨fun n => star (a.1 n), a.2.imp fun _ hr n => by rw [norm_star]; exact hr n⟩

@[simp] theorem adj_apply (a : BSeq A) (n : ℕ) : (adj a).1 n = star (a.1 n) := rfl

theorem cls_adj {a b : BSeq A} (h : cls a = cls b) : cls (adj a) = cls (adj b) := by
  rw [cls_eq_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn
  rwa [adj_apply, adj_apply, ← star_sub, norm_star]

/-- The class of a sequence of self-adjoint elements. -/
def IsSA (q : Q A) : Prop := ∃ a : BSeq A, (∀ n, IsSelfAdjoint (a.1 n)) ∧ cls a = q

theorem IsSA.add {p q : Q A} (hp : IsSA p) (hq : IsSA q) : IsSA (p + q) := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  exact ⟨a + b, fun n => (ha n).add (hb n), map_add _ _ _⟩

theorem IsSA.sub {p q : Q A} (hp : IsSA p) (hq : IsSA q) : IsSA (p - q) := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  exact ⟨a - b, fun n => (ha n).sub (hb n), map_sub _ _ _⟩

theorem SA.isSA (a : SA A) (f : C(ℝ, ℝ)) : IsSA (a.hom f) :=
  ⟨a.fc f, fun n => cfc_predicate f (a.val n), rfl⟩

/-- A self-adjoint class in `Asymp S` is represented by self-adjoint elements of `S n`. -/
theorem IsSA.exists_mem {q : Q A} (hq : IsSA q) {S : ℕ → StarSubalgebra ℂ A}
    (h : q ∈ asympRing S) :
    ∃ a : BSeq A, (∀ n, IsSelfAdjoint (a.1 n)) ∧ (∀ n, a.1 n ∈ S n) ∧ cls a = q := by
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨b, hb, hba⟩ := h
  refine ⟨(1 / 2 : ℂ) • (b + adj b), fun n => ?_, fun n => ?_, ?_⟩
  · simp only [BSeq.smul_apply, BSeq.add_apply, adj_apply, isSelfAdjoint_iff, star_smul,
      star_add, star_star]
    rw [add_comm (star _)]
    simp
  · exact (S n).smul_mem (add_mem (hb n) (star_mem (hb n))) _
  · have h1 : cls (adj b) = cls a := by
      rw [cls_adj hba]
      exact congrArg cls (Subtype.ext (funext fun n => (ha n).star_eq))
    rw [map_smul, map_add, h1, hba, ← two_smul ℂ, smul_smul]
    norm_num

/-- An idempotent self-adjoint class is represented by projections. -/
theorem exists_projections {a : BSeq A} (ha : ∀ n, IsSelfAdjoint (a.1 n))
    (h : cls a * cls a = cls a) :
    ∃ e : BSeq A, (∀ n, IsStarProjection (e.1 n)) ∧ cls e = cls a ∧
      (∀ S : StarSubalgebra ℂ A, IsClosed (S : Set A) → ∀ n, a.1 n ∈ S → e.1 n ∈ S) ∧
      ∀ n g, g * a.1 n = a.1 n → a.1 n * g = a.1 n → g * e.1 n = e.1 n ∧ e.1 n * g = e.1 n := by
  classical
  have key : ∀ n, ∃ e : A, IsStarProjection e ∧
      (‖a.1 n * a.1 n - a.1 n‖ ≤ 1 / 8 → ‖e - a.1 n‖ ≤ 2 * ‖a.1 n * a.1 n - a.1 n‖) ∧
      (∀ S : StarSubalgebra ℂ A, IsClosed (S : Set A) → a.1 n ∈ S → e ∈ S) ∧
      ∀ g, g * a.1 n = a.1 n → a.1 n * g = a.1 n → g * e = e ∧ e * g = e := by
    intro n
    by_cases hn : ‖a.1 n * a.1 n - a.1 n‖ ≤ 1 / 8
    · obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_isStarProjection (ha n) hn
      exact ⟨e, h1, fun _ => h2, h3, fun g hg hg' => ⟨h4 g hg, h5 g hg'⟩⟩
    · exact ⟨0, .zero A, fun h' => absurd h' hn, fun S _ _ => zero_mem S, fun g _ _ => by simp⟩
  choose e h1 h2 h3 h4 using key
  refine ⟨BSeq.of e 1 fun n => (h1 n).norm_le, h1, ?_, fun S hS n => h3 n S hS, fun n g => h4 n g⟩
  rw [← map_mul, cls_eq_iff] at h
  rw [cls_eq_iff]
  intro ε hε
  filter_upwards [h (min (1 / 8) (ε / 2)) (by positivity)] with n hn
  rw [BSeq.mul_apply] at hn
  have h5 := hn.trans_le (min_le_left _ _)
  have h6 := hn.trans_le (min_le_right _ _)
  exact (h2 n h5.le).trans_lt (by linarith)

/-- An almost unitary sequence is close to a unitary sequence. -/
theorem exists_unitaries {S : ℕ → StarSubalgebra ℂ A} (hS : ∀ n, IsClosed (S n : Set A))
    {v : BSeq A} (hv : ∀ n, v.1 n ∈ S n) (h1 : cls (adj v) * cls v = 1)
    (h2 : cls v * cls (adj v) = 1) :
    ∃ u : BSeq A, (∀ n, star (u.1 n) * u.1 n = 1 ∧ u.1 n * star (u.1 n) = 1 ∧ u.1 n ∈ S n) ∧
      cls u = cls v := by
  classical
  have key : ∀ n, ∃ u : A, star u * u = 1 ∧ u * star u = 1 ∧ u ∈ S n ∧
      (‖star (v.1 n) * v.1 n - 1‖ ≤ 1 / 2 → ‖v.1 n * star (v.1 n) - 1‖ ≤ 1 / 2 →
        ‖u - v.1 n‖ ≤ ‖v.1 n‖ * (2 * ‖star (v.1 n) * v.1 n - 1‖)) := by
    intro n
    by_cases hn : ‖star (v.1 n) * v.1 n - 1‖ ≤ 1 / 2 ∧ ‖v.1 n * star (v.1 n) - 1‖ ≤ 1 / 2
    · obtain ⟨r, a1, a2, a3, a4, -⟩ := exists_unitary hn.1 hn.2
      exact ⟨v.1 n * r, a1, a2, mul_mem (hv n) (a4 (S n) (hS n) (hv n)), fun _ _ => a3⟩
    · exact ⟨1, by simp, by simp, one_mem _, fun b1 b2 => absurd ⟨b1, b2⟩ hn⟩
  choose u a1 a2 a3 a4 using key
  have nu : ∀ n, ‖u n‖ ≤ 1 := fun n => norm_le_one_of_unitary (a1 n)
  refine ⟨BSeq.of u 1 nu, fun n => ⟨a1 n, a2 n, a3 n⟩, ?_⟩
  rw [← map_mul, ← map_one cls, cls_eq_iff] at h1 h2
  rw [cls_eq_iff]
  obtain ⟨r, hr⟩ := v.2
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  intro ε hε
  filter_upwards [h1 (min (1 / 2) (ε / (2 * (r + 1)))) (by positivity), h2 (1 / 2) (by norm_num)]
    with n hn hn'
  simp only [BSeq.mul_apply, adj_apply, BSeq.one_apply] at hn hn'
  have h5 := hn.trans_le (min_le_left _ _)
  have h6 := hn.trans_le (min_le_right _ _)
  refine (a4 n h5.le hn'.le).trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at h6
  nlinarith [hr n, norm_nonneg (star (v.1 n) * v.1 n - 1), norm_nonneg (v.1 n)]

/-- Congruent sequences of projections are eventually conjugate by unitaries congruent to `1`. -/
theorem exists_conjs {e g : BSeq A} (he : ∀ n, IsStarProjection (e.1 n))
    (hg : ∀ n, IsStarProjection (g.1 n)) (h : cls e = cls g) :
    ∃ u : BSeq A, (∀ n, star (u.1 n) * u.1 n = 1 ∧ u.1 n * star (u.1 n) = 1) ∧ cls u = 1 ∧
      ∀ᶠ n in atTop, u.1 n * e.1 n * star (u.1 n) = g.1 n := by
  classical
  have key : ∀ n, ∃ u : A, star u * u = 1 ∧ u * star u = 1 ∧ (‖e.1 n - g.1 n‖ ≤ 1 / 16 →
      u * e.1 n * star u = g.1 n ∧ ‖u - 1‖ ≤ 32 * ‖e.1 n - g.1 n‖) := by
    intro n
    by_cases hn : ‖e.1 n - g.1 n‖ ≤ 1 / 16
    · obtain ⟨u, a1, a2, a3, a4⟩ := exists_conj (he n) (hg n) hn
      exact ⟨u, a1, a2, fun _ => ⟨a3, a4⟩⟩
    · exact ⟨1, by simp, by simp, fun h' => absurd h' hn⟩
  choose u a1 a2 a3 using key
  have nu : ∀ n, ‖u n‖ ≤ 1 := fun n => norm_le_one_of_unitary (a1 n)
  rw [cls_eq_iff] at h
  refine ⟨BSeq.of u 1 nu, fun n => ⟨a1 n, a2 n⟩, ?_, ?_⟩
  · rw [← map_one cls, cls_eq_iff]
    intro ε hε
    filter_upwards [h (min (1 / 16) (ε / 32)) (by positivity)] with n hn
    have h6 := hn.trans_le (min_le_right _ _)
    exact ((a3 n (hn.trans_le (min_le_left _ _)).le).2).trans_lt (by linarith)
  · filter_upwards [h (1 / 16) (by norm_num)] with n hn
    exact (a3 n hn.le).1

end ComplexityRankCornersImpl.ComplexityRankCorners
