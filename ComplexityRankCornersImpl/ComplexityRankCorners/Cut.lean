module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Projections
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cutting a spectrum at one point

Let `k` be a sequence of self-adjoint contractions and let `κ` be a ramp from `0` to `1`. Suppose that
the unitary `exp (2 π i κ(k))` lies in `Asymp E` for finite-dimensional `E n`. Put `T = sin² (π κ)`, and
`R = cos² (π κ)` for `κ > 1 / 2`, `R = 0` for `κ ≤ 1 / 2`. Then there is a self-adjoint `y` in `Asymp E`
such that `z = y + R(k)` is a projection and `y = j * T(k) = T(k) * j` for some `j`. It follows that
`g(k) z = g(k)` if `g T = 0` and `g R = g`, and that `g(k) z = z` if `g T = T` and `g R = R`.

In general `z` is not the spectral projection of `k` for `κ > 1 / 2`, since it depends on the choice of
unitaries in `E n`. For example, if `A = E n = ℂ` and `κ(k n) → 1 / 2`, then both `z = 0` and `z = 1`
are possible.

The unitary has the eigenvalue `1` at both ends of the ramp. For this reason a spectral projection of
a unitary of `E n` can be used at the point `-1`, that is, `κ = 1 / 2`.
-/

@[expose] public noncomputable section

open Filter Topology Real

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

/-! ### The functions -/

/-- The ramp from `0` at `a` to `1` at `b`. -/
def ramp (a b : ℝ) : C(ℝ, ℝ) := ⟨fun t => max 0 (min 1 ((t - a) / (b - a))), by fun_prop⟩

theorem ramp_nonneg (a b t : ℝ) : 0 ≤ ramp a b t := le_max_left _ _

theorem ramp_le_one (a b t : ℝ) : ramp a b t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : ramp a b t = 0 := by
  have : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans this)

theorem ramp_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : ramp a b t = 1 := by
  have : 1 ≤ (t - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  change max 0 (min 1 _) = 1
  rw [min_eq_left this, max_eq_right zero_le_one]

/-- `cos (2 π κ)`. -/
def fCo (a b : ℝ) : C(ℝ, ℝ) := ⟨fun t => cos (2 * π * ramp a b t), by fun_prop⟩

/-- `sin (2 π κ)`. -/
def fSi (a b : ℝ) : C(ℝ, ℝ) := ⟨fun t => sin (2 * π * ramp a b t), by fun_prop⟩

/-- `sin² (π κ)`. -/
def fT (a b : ℝ) : C(ℝ, ℝ) := (1 / 2 : ℝ) • (1 - fCo a b)

/-- `cos² (π κ)` for `κ > 1 / 2` and `0` otherwise. -/
def fR (a b : ℝ) : C(ℝ, ℝ) :=
  ⟨fun t => if ramp a b t ≤ 1 / 2 then 0 else (1 + fCo a b t) / 2, by
    refine Continuous.if_le continuous_const (by fun_prop) (ramp a b).continuous continuous_const
      fun t ht => ?_
    change 0 = (1 + cos (2 * π * ramp a b t)) / 2
    rw [ht, show 2 * π * (1 / 2) = π by ring, cos_pi]
    norm_num⟩

/-- The negative part. -/
def negp : C(ℝ, ℝ) := ⟨fun t => max (-t) 0, by fun_prop⟩

theorem fCo_sq_add (a b : ℝ) : fCo a b * fCo a b + fSi a b * fSi a b = 1 := by
  ext t
  change cos _ * cos _ + sin _ * sin _ = 1
  have := cos_sq_add_sin_sq (2 * π * ramp a b t)
  nlinarith

theorem fSi_abs_le (a b t : ℝ) : |fSi a b t| ≤ 1 := abs_sin_le_one _

theorem fT_mul_fR (a b : ℝ) :
    fT a b * fR a b = (1 / 4 : ℝ) • (negp.comp (fSi a b) * negp.comp (fSi a b)) := by
  ext t
  change 1 / 2 * (1 - fCo a b t) * (if ramp a b t ≤ 1 / 2 then 0 else (1 + fCo a b t) / 2) =
    1 / 4 * (max (-fSi a b t) 0 * max (-fSi a b t) 0)
  have h1 := ramp_nonneg a b t
  have h2 := ramp_le_one a b t
  have h3 : fCo a b t * fCo a b t + fSi a b t * fSi a b t = 1 := DFunLike.congr_fun (fCo_sq_add a b) t
  split_ifs with h
  · have : 0 ≤ fSi a b t := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    rw [max_eq_right (by linarith)]
    ring
  · push Not at h
    have : fSi a b t ≤ 0 := by
      change sin (2 * π * ramp a b t) ≤ 0
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [max_eq_left (by linarith)]
    linarith

theorem fR_mul_fR (a b : ℝ) : fR a b * fR a b = fR a b - fT a b * fR a b := by
  ext t
  change (if ramp a b t ≤ 1 / 2 then 0 else (1 + fCo a b t) / 2) *
    (if ramp a b t ≤ 1 / 2 then 0 else (1 + fCo a b t) / 2) =
    (if ramp a b t ≤ 1 / 2 then 0 else (1 + fCo a b t) / 2) - 1 / 2 * (1 - fCo a b t) *
      (if ramp a b t ≤ 1 / 2 then 0 else (1 + fCo a b t) / 2)
  split_ifs <;> ring

/-! ### The spectral projection -/

/-- The spectral projection for the negative part of the spectrum of an element of a
finite-dimensional subalgebra. -/
theorem exists_negative_projection (S : StarSubalgebra ℂ A) [FiniteDimensional ℂ S] {s : A}
    (hs : IsSelfAdjoint s) (hsS : s ∈ S) :
    ∃ J : A, J * J = J ∧ IsSelfAdjoint J ∧ J ∈ S ∧ (∀ c, Commute s c → Commute J c) ∧
      J * (s * s) = cfc negp s * cfc negp s := by
  have hfin := finite_spectrum S hsS
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ s) := fun f => hfin.continuousOn f
  have hS := isClosed_of_finiteDimensional S
  let χ : ℝ → ℝ := fun t => if t < 0 then 1 else 0
  refine ⟨cfc χ s, ?_, cfc_predicate χ s, cfc_mem (𝕜' := ℂ) (s := S) χ hsS,
    fun c h => hs.commute_cfc h χ, ?_⟩
  · rw [← cfc_mul χ χ s (hc _) (hc _)]
    refine cfc_congr fun t _ => ?_
    simp only [χ]
    split_ifs <;> simp
  · have h1 : s * s = cfc (fun t : ℝ => t * t) s := by
      rw [cfc_mul (fun t : ℝ => t) (fun t => t) s, cfc_id' ℝ s]
    rw [h1, ← cfc_mul χ _ s (hc _) (hc _), ← cfc_mul negp negp s (hc _) (hc _)]
    refine cfc_congr fun t _ => ?_
    change (if t < 0 then (1 : ℝ) else 0) * (t * t) = max (-t) 0 * max (-t) 0
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring

/-! ### The cut -/

theorem real_smul_eq (r : ℝ) (q : Q A) : r • q = (r : ℂ) • q := by
  obtain ⟨a, rfl⟩ := cls_surjective q
  exact congrArg cls (Subtype.ext (funext fun n => (Complex.coe_smul r (a.1 n)).symm))

theorem cut_algebra {R : Type*} [Ring R] {j q r : R} (hjj : j * j = j) (hjq : j * q = q * j)
    (hqr : q * r = j * q * (1 - q)) (hrq : r * q = q * r) (hrr : r * r = r - j * q * (1 - q)) :
    (j * q + r) * (j * q + r) = j * q + r := by
  have h1 : j * q * r = j * q * (1 - q) := by
    rw [mul_assoc, hqr, ← mul_assoc, ← mul_assoc, hjj]
  have h2 : r * (j * q) = j * q * (1 - q) := by
    have h4 : (1 - q) * j = j * (1 - q) := by rw [sub_mul, mul_sub, one_mul, mul_one, hjq]
    calc r * (j * q) = r * q * j := by rw [hjq, mul_assoc]
      _ = j * q * ((1 - q) * j) := by rw [hrq, hqr, mul_assoc]
      _ = j * (q * j) * (1 - q) := by rw [h4]; simp only [mul_assoc]
      _ = j * q * (1 - q) := by rw [← hjq, ← mul_assoc, hjj]
  have h3 : j * q * (j * q) = j * q * q := by
    rw [mul_assoc j q, ← mul_assoc q j q, ← hjq, ← mul_assoc, ← mul_assoc, hjj]
  rw [add_mul, mul_add, mul_add, h1, h2, h3, hrr]
  noncomm_ring

/-- The cut of the spectrum of `k` at `κ = 1 / 2`. -/
theorem exists_cut (k : SA A) {E : ℕ → StarSubalgebra ℂ A} (hE : ∀ n, FiniteDimensional ℂ (E n))
    (a b : ℝ) (hCo : k.hom (fCo a b) ∈ asympRing E) (hSi : k.hom (fSi a b) ∈ asympRing E) :
    ∃ y ∈ asympRing E, IsSA y ∧ (∃ j, y = j * k.hom (fT a b) ∧ y = k.hom (fT a b) * j) ∧
      (y + k.hom (fR a b)) * (y + k.hom (fR a b)) = y + k.hom (fR a b) := by
  have hcl := fun n => isClosed_of_finiteDimensional (E n)
  obtain ⟨co, hco1, hco2, hco⟩ := (k.isSA (fCo a b)).exists_mem hCo
  obtain ⟨si, hsi1, hsi2, hsi⟩ := (k.isSA (fSi a b)).exists_mem hSi
  have hCS : cls co * cls si = cls si * cls co := by
    rw [hco, hsi, ← map_mul, ← map_mul, mul_comm]
  have hCS1 : cls co * cls co + cls si * cls si = 1 := by
    rw [hco, hsi, ← map_mul, ← map_mul, ← map_add, fCo_sq_add, map_one]
  let v : BSeq A := co + Complex.I • si
  have hv : cls v = cls co + Complex.I • cls si := by rw [map_add, map_smul]
  have hv' : cls (adj v) = cls co - Complex.I • cls si := by
    rw [← map_smul, ← map_sub]
    refine congrArg cls (Subtype.ext (funext fun n => ?_))
    change star (co.1 n + Complex.I • si.1 n) = co.1 n - Complex.I • si.1 n
    rw [star_add, star_smul, (hco1 n).star_eq, (hsi1 n).star_eq, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have hvE : ∀ n, v.1 n ∈ E n := fun n => add_mem (hco2 n) ((E n).smul_mem (hsi2 n) _)
  obtain ⟨u, hu, huv⟩ := exists_unitaries hcl hvE
    (by
      rw [hv, hv', sub_mul, mul_add, mul_add, smul_mul_smul_comm, Complex.I_mul_I, mul_smul_comm,
        smul_mul_assoc, hCS, ← hCS1, neg_one_smul]
      abel)
    (by
      rw [hv, hv', add_mul, mul_sub, mul_sub, smul_mul_smul_comm, Complex.I_mul_I, mul_smul_comm,
        smul_mul_assoc, hCS, ← hCS1, neg_one_smul]
      abel)
  have nu : ∀ n, ‖u.1 n‖ ≤ 1 := fun n => norm_le_one_of_unitary (hu n).1
  -- the real and the imaginary part
  let c : BSeq A := (1 / 2 : ℂ) • (u + adj u)
  let s' : BSeq A := (-Complex.I / 2 : ℂ) • (u - adj u)
  have huv' : cls (adj u) = cls (adj v) := cls_adj huv
  have hc : cls c = k.hom (fCo a b) := by
    rw [map_smul, map_add, huv, huv', hv, hv', ← hco]
    module
  have hs' : cls s' = k.hom (fSi a b) := by
    rw [map_smul, map_sub, huv, huv', hv, hv', ← hsi, add_sub_sub_cancel, ← two_smul ℂ, smul_smul,
      smul_smul, show -Complex.I / 2 * 2 * Complex.I = 1 by
        linear_combination -Complex.I_mul_I, one_smul]
  have hcs : ∀ n, IsSelfAdjoint (c.1 n) := fun n => by
    change star ((1 / 2 : ℂ) • (u.1 n + star (u.1 n))) = _
    rw [star_smul, star_add, star_star, add_comm]
    simp [c, adj]
  have hss : ∀ n, IsSelfAdjoint (s'.1 n) := fun n => by
    change star ((-Complex.I / 2 : ℂ) • (u.1 n - star (u.1 n))) = (-Complex.I / 2 : ℂ) • _
    rw [star_smul, star_sub, star_star, ← neg_sub, smul_neg, ← neg_smul]
    congr 1
    simp [neg_div]
  have hsn : ∀ n, ‖s'.1 n‖ ≤ 1 := fun n => by
    change ‖(-Complex.I / 2 : ℂ) • (u.1 n - star (u.1 n))‖ ≤ 1
    rw [norm_smul]
    have h1 := norm_sub_le (u.1 n) (star (u.1 n))
    rw [norm_star] at h1
    have h2 : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h2]
    linarith [nu n]
  have hcE : ∀ n, c.1 n ∈ E n := fun n =>
    (E n).smul_mem (add_mem (hu n).2.2 (star_mem (hu n).2.2)) _
  have hsE : ∀ n, s'.1 n ∈ E n := fun n =>
    (E n).smul_mem (sub_mem (hu n).2.2 (star_mem (hu n).2.2)) _
  have hcomm : ∀ n, Commute (s'.1 n) (c.1 n) := fun n => by
    have h1 : Commute (u.1 n) (star (u.1 n)) := (hu n).2.1.trans (hu n).1.symm
    exact (((Commute.refl _).add_right h1).sub_left (h1.symm.add_right (Commute.refl _))).smul_left _
      |>.smul_right _
  have hsum : ∀ n, 1 - c.1 n * c.1 n = s'.1 n * s'.1 n := fun n => by
    change 1 - ((1 / 2 : ℂ) • (u.1 n + star (u.1 n))) * ((1 / 2 : ℂ) • (u.1 n + star (u.1 n))) =
      ((-Complex.I / 2 : ℂ) • (u.1 n - star (u.1 n))) *
        ((-Complex.I / 2 : ℂ) • (u.1 n - star (u.1 n)))
    rw [smul_mul_smul_comm, smul_mul_smul_comm, show -Complex.I / 2 * (-Complex.I / 2) = -(1 / 4) by
      linear_combination Complex.I_mul_I / 4, add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub,
      (hu n).1, (hu n).2.1]
    module
  have hJ := fun n => exists_negative_projection (E n) (hss n) (hsE n)
  choose J hJ1 hJ2 hJ3 hJ4 hJ5 using hJ
  let sSA : SA A := ⟨s'.1, hss, hsn⟩
  let j : BSeq A := BSeq.of J 1 fun n => (IsStarProjection.mk (hJ1 n) (hJ2 n)).norm_le
  let θ : BSeq A := (1 / 2 : ℂ) • (1 - c)
  have hθ : cls θ = k.hom (fT a b) := by
    rw [map_smul, map_sub, map_one, hc, fT, map_smul, map_sub, map_one]
    rw [real_smul_eq]
    norm_num
  have hjθ : ∀ n, Commute (J n) (θ.1 n) := fun n =>
    ((Commute.one_right _).sub_right (hJ4 n _ (hcomm n))).smul_right _
  have hjθ' : cls j * cls θ = cls θ * cls j := by
    rw [← map_mul, ← map_mul]
    exact congrArg cls (Subtype.ext (funext fun n => (hjθ n).eq))
  -- the main relation
  have hneg : sSA.hom negp = k.hom (negp.comp (fSi a b)) := by
    have h1 := SA.intertwine sSA (k.comp (fSi a b) (fSi_abs_le a b)) (x := 1)
      (by rw [mul_one, one_mul]; exact hs') negp
    rwa [mul_one, one_mul, SA.comp_hom] at h1
  have hmain : k.hom (fT a b) * k.hom (fR a b) = cls j * cls θ * (1 - cls θ) := by
    rw [← map_mul, fT_mul_fR, map_smul, map_mul, ← hneg, SA.hom_apply, ← map_mul, ← map_one cls,
      ← map_sub, ← map_mul, ← map_mul, real_smul_eq, ← map_smul]
    refine congrArg cls (Subtype.ext (funext fun n => ?_))
    change ((1 / 4 : ℝ) : ℂ) • (cfc negp (s'.1 n) * cfc negp (s'.1 n)) =
      J n * ((1 / 2 : ℂ) • (1 - c.1 n)) * (1 - (1 / 2 : ℂ) • (1 - c.1 n))
    rw [← hJ5 n, ← hsum n, mul_assoc, ← mul_smul_comm]
    congr 1
    have h1 : (1 : A) - (1 / 2 : ℂ) • (1 - c.1 n) = (1 / 2 : ℂ) • (1 + c.1 n) := by module
    rw [h1, smul_mul_smul_comm, show (1 - c.1 n) * (1 + c.1 n) = 1 - c.1 n * c.1 n by noncomm_ring]
    norm_num
  have hjj : cls j * cls j = cls j := by
    rw [← map_mul]
    exact congrArg cls (Subtype.ext (funext fun n => hJ1 n))
  refine ⟨cls j * cls θ, ?_, ⟨j * θ, fun n => ?_, map_mul _ _ _⟩, ⟨cls j, by rw [hθ], by
    rw [hjθ', hθ]⟩, ?_⟩
  · exact mul_mem (cls_mem_asympRing hJ3) (cls_mem_asympRing fun n =>
      (E n).smul_mem (sub_mem (one_mem _) (hcE n)) _)
  · have h1 : IsSelfAdjoint (θ.1 n) := by
      change star ((1 / 2 : ℂ) • (1 - c.1 n)) = (1 / 2 : ℂ) • (1 - c.1 n)
      rw [star_smul, star_sub, star_one, (hcs n).star_eq]
      simp
    exact ((hJ2 n).commute_iff h1).1 (hjθ n)
  · refine cut_algebra hjj hjθ' (by rw [← hmain, hθ]) ?_ ?_
    · rw [hθ, ← map_mul, ← map_mul, mul_comm]
    · rw [← hmain, ← map_mul, ← map_mul, fR_mul_fR, map_sub]

end ComplexityRankCornersImpl.ComplexityRankCorners
