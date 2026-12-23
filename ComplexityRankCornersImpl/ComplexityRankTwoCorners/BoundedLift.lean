module

public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.Edge
public import ComplexityRankCornersImpl.ComplexityRankValues.Vanishing

/-!
# Lifts with bounds

A null-homotopic element `π e` of a quotient lifts to a null-homotopic element whose norm and whose
inverse have the same bounds.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

open ComplexityRankValues

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {L : NonUnitalStarSubalgebra ℂ A}

/-- The function that corrects the absolute value. -/
noncomputable def clipFun (R s : ℝ) : ℝ := max (1 / R) (min (√s) R) * (√s)⁻¹

theorem clipFun_of_mem {R s : ℝ} (hR : 0 < R) (h1 : 1 / R ^ 2 ≤ s) (h2 : s ≤ R ^ 2) :
    clipFun R s = 1 := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h1
  have h3 : √s ≤ R := Real.sqrt_le_iff.2 ⟨hR.le, h2⟩
  have h4 : 1 / R ≤ √s := Real.le_sqrt_of_sq_le (by rw [div_pow, one_pow]; exact h1)
  rw [clipFun, min_eq_left h3, max_eq_right h4, mul_inv_cancel₀ (Real.sqrt_pos.2 hs).ne']

theorem clipFun_pos {R s : ℝ} (hR : 0 < R) (hs : 0 < s) : 0 < clipFun R s :=
  mul_pos (lt_max_of_lt_left (by positivity)) (inv_pos.2 (Real.sqrt_pos.2 hs))

theorem clip_sq {R s : ℝ} (hR : 1 ≤ R) (hs : 0 < s) :
    1 / R ^ 2 ≤ s * clipFun R s ^ 2 ∧ s * clipFun R s ^ 2 ≤ R ^ 2 := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have e : s * clipFun R s ^ 2 = max (1 / R) (min (√s) R) ^ 2 := by
    rw [clipFun, mul_pow, inv_pow, Real.sq_sqrt hs.le]; field_simp
  have h1 : 1 / R ≤ R := ((div_le_one hR0).2 hR).trans hR
  rw [e]
  constructor
  · rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
  · exact pow_le_pow_left₀ (le_trans (by positivity) (le_max_left (1 / R) _))
      (max_le h1 (min_le_right _ _)) 2

theorem continuousOn_clipFun {u : A} (hu : IsUnit u) (R : ℝ) :
    ContinuousOn (clipFun R) (spectrum ℝ (star u * u)) :=
  (by fun_prop : Continuous fun s : ℝ => max (1 / R) (min (√s) R)).continuousOn.mul
    (continuousOn_inv_sqrt hu)

/-- The corrected element. -/
noncomputable def clip (R : ℝ) (u : A) : A := cfc (clipFun R) (star u * u)

theorem map_clip (φ : A →⋆ₐ[ℂ] B) (R : ℝ) {u : A} (hu : IsUnit u) :
    φ (clip R u) = clip R (φ u) := by
  have hs : φ (star u * u) = star (φ u) * φ u := by rw [map_mul, map_star]
  rw [clip, StarAlgHom.map_cfc φ _ _ (continuousOn_clipFun hu R) (continuous_starHom φ)
    (.star_mul_self u) (by rw [hs]; exact .star_mul_self _), hs, clip]

theorem clip_eq_one {R : ℝ} (hR : 0 < R) {u : A} (hu : IsUnit u) (h1 : ‖u‖ ≤ R)
    (h2 : ‖Ring.inverse u‖ ≤ R) : clip R u = 1 := by
  rw [clip, ← cfc_const_one ℝ (star u * u)]
  refine cfc_congr fun s hs => clipFun_of_mem hR (spectrum_lower hu hR h2 hs) ?_
  exact (spectrum_star_mul_self hs).2.trans (by gcongr)

theorem clip_one {R : ℝ} (hR : 1 ≤ R) : clip R (1 : A) = 1 :=
  clip_eq_one (one_pos.trans_le hR) isUnit_one (norm_one_le.trans hR)
    (by rw [Ring.inverse_one]; exact norm_one_le.trans hR)

theorem pnull_clip (hL : IsCIdeal L) {R : ℝ} (hR : 1 ≤ R) {u : A} (hu : IsUnit u)
    (hu1 : u - 1 ∈ L) : PNull L (clip R u) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hc := continuousOn_clipFun hu R
  have hmem : clip R u - 1 ∈ L := by
    obtain ⟨Q, _, π, -, hker, -⟩ := exists_quotient hL
    have e : π u = 1 := by
      have := (hker _).2 hu1
      rwa [map_sub, map_one, sub_eq_zero] at this
    rw [← hker, map_sub, map_one, map_clip π R hu, e, clip_one hR, sub_self]
  refine pnull_iff.2 ⟨⟨fun t => 1 + ((t : ℝ) : ℂ) • (clip R u - 1), by fun_prop⟩, fun t => ?_,
    fun t => ?_, ?_, ?_⟩
  · have ht0 := t.2.1
    have ht1 := t.2.2
    let f : ℝ → ℝ := fun s => (1 - (t : ℝ)) + t * clipFun R s
    have hf : ContinuousOn f (spectrum ℝ (star u * u)) :=
      continuousOn_const.add (continuousOn_const.mul hc)
    have hfp : ∀ s ∈ spectrum ℝ (star u * u), f s ≠ 0 := fun s hs => by
      have := clipFun_pos hR0 (spectrum_pos hu hs)
      rcases ht0.eq_or_lt with h | h
      · simp [f, ← h]
      · have : 0 < (t : ℝ) * clipFun R s := mul_pos h this
        simp only [f]; linarith
    have e : 1 + ((t : ℝ) : ℂ) • (clip R u - 1) = cfc f (star u * u) := by
      have hc' : ContinuousOn (fun s => (t : ℝ) * clipFun R s) (spectrum ℝ (star u * u)) :=
        continuousOn_const.mul hc
      change _ = cfc (fun s => (1 - (t : ℝ)) + (t : ℝ) * clipFun R s) (star u * u)
      rw [cfc_const_add (1 - (t : ℝ)) (fun s => (t : ℝ) * clipFun R s) (star u * u) hc',
        cfc_const_mul (t : ℝ) (clipFun R) (star u * u) hc, ← clip,
        Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
      module
    change IsUnit (1 + ((t : ℝ) : ℂ) • (clip R u - 1))
    rw [e]
    exact (isUnit_cfc_iff f (star u * u) hf).2 hfp
  · change 1 + ((t : ℝ) : ℂ) • (clip R u - 1) - 1 ∈ L
    rw [add_sub_cancel_left]; exact SMulMemClass.smul_mem _ hmem
  · change 1 + (((0 : I) : ℝ) : ℂ) • (clip R u - 1) = 1; simp
  · change 1 + (((1 : I) : ℝ) : ℂ) • (clip R u - 1) = clip R u; simp

theorem star_mul_clip {R : ℝ} {u : A} (hu : IsUnit u) :
    star (u * clip R u) * (u * clip R u) =
      cfc (fun s => s * clipFun R s ^ 2) (star u * u) := by
  have hc := continuousOn_clipFun hu R
  have hs : star (clip R u) = clip R u := (cfc_predicate _ _ : IsSelfAdjoint (clip R u)).star_eq
  have h1 : star u * u * clip R u = cfc (fun s => s * clipFun R s) (star u * u) := by
    rw [cfc_mul (fun s : ℝ => s) (clipFun R) (star u * u) (by fun_prop) hc, cfc_id' ℝ (star u * u)]
    rfl
  calc _ = clip R u * (star u * u * clip R u) := by rw [star_mul, hs]; noncomm_ring
    _ = _ := by
      have hc' : ContinuousOn (fun s => s * clipFun R s) (spectrum ℝ (star u * u)) :=
        continuousOn_id.mul hc
      rw [h1, clip, ← cfc_mul _ _ _ hc hc']
      exact cfc_congr fun s _ => by ring

theorem norm_mul_clip {R : ℝ} (hR : 1 ≤ R) {u : A} (hu : IsUnit u) (hcu : IsUnit (clip R u)) :
    ‖u * clip R u‖ ≤ R ∧ ‖Ring.inverse (u * clip R u)‖ ≤ R := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hc := continuousOn_clipFun hu R
  have hsq : ∀ s ∈ spectrum ℝ (star u * u), 1 / R ^ 2 ≤ s * clipFun R s ^ 2 ∧
      s * clipFun R s ^ 2 ≤ R ^ 2 := fun s hs => clip_sq hR (spectrum_pos hu hs)
  have hf : ContinuousOn (fun s => s * clipFun R s ^ 2) (spectrum ℝ (star u * u)) :=
    continuousOn_id.mul (hc.pow 2)
  have hpos : ∀ s ∈ spectrum ℝ (star u * u), 0 < s * clipFun R s ^ 2 := fun s hs =>
    lt_of_lt_of_le (by positivity) (hsq s hs).1
  set w := u * clip R u with hw
  have hwu : IsUnit w := hu.mul hcu
  have hww : star w * w = cfc (fun s => s * clipFun R s ^ 2) (star u * u) := star_mul_clip hu
  constructor
  · have h1 : ‖w‖ * ‖w‖ ≤ R ^ 2 := by
      rw [← CStarRing.norm_star_mul_self, hww]
      refine norm_cfc_le (by positivity) fun s hs => ?_
      rw [Real.norm_eq_abs, abs_of_pos (hpos s hs)]; exact (hsq s hs).2
    nlinarith [norm_nonneg w]
  · set w' := Ring.inverse w with hw'
    have e1 : w * w' = 1 := Ring.mul_inverse_cancel _ hwu
    have e2 : w' * w = 1 := Ring.inverse_mul_cancel _ hwu
    have e3 : star w * star w' = 1 := by rw [← star_mul, e2, star_one]
    let q := cfc (fun s => (s * clipFun R s ^ 2)⁻¹) (star u * u)
    have hq : star w * w * q = 1 := by
      have hf' : ContinuousOn (fun s => (s * clipFun R s ^ 2)⁻¹) (spectrum ℝ (star u * u)) :=
        hf.inv₀ fun s hs => (hpos s hs).ne'
      rw [hww, ← cfc_mul _ _ _ hf hf',
        ← cfc_const_one ℝ (star u * u)]
      exact cfc_congr fun s hs => mul_inv_cancel₀ (hpos s hs).ne'
    have h2 : w' * star w' = q := by
      have e4 : w' * star w' * (star w * w) = 1 := by
        have e5 : star w' * star w = 1 := by rw [← star_mul, e1, star_one]
        calc _ = w' * (star w' * star w) * w := by noncomm_ring
          _ = 1 := by rw [e5, mul_one, e2]
      calc _ = w' * star w' * (star w * w * q) := by rw [hq, mul_one]
        _ = w' * star w' * (star w * w) * q := by noncomm_ring
        _ = q := by rw [e4, one_mul]
    have h1 : ‖w'‖ * ‖w'‖ ≤ R ^ 2 := by
      rw [← CStarRing.norm_self_mul_star, h2]
      refine norm_cfc_le (by positivity) fun s hs => ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos s hs))]
      calc _ ≤ (1 / R ^ 2)⁻¹ := by gcongr; exact (hsq s hs).1
        _ = R ^ 2 := by rw [one_div, inv_inv]
    nlinarith [norm_nonneg w']

/-- **Lifts with bounds.** -/
theorem exists_bounded_lift {π : A →⋆ₐ[ℂ] B} (hπ : Function.Surjective π) (hL : IsCIdeal L) {b : B}
    (hb : PNull (img π L) b) {R : ℝ} (hR : 1 ≤ R) (h1 : ‖b‖ ≤ R) (h2 : ‖Ring.inverse b‖ ≤ R) :
    ∃ e : A, PNull L e ∧ π e = b ∧ ‖e‖ ≤ R ∧ ‖Ring.inverse e‖ ≤ R := by
  obtain ⟨W, hW, hW0, hW1⟩ := id hb
  obtain ⟨V, hV, hV0, hVW⟩ := exists_lift_path hπ (M := fun _ : Unit => L)
    ⟨fun _ => hL, fun _ => Filter.Eventually.of_forall fun _ => le_rfl⟩ W hW.unit hW0
    fun t y => hW.mem (t, y)
  let e := V (1, ())
  have he : PNull L e := ⟨V, hV, hV0, fun _ => rfl⟩
  have hπe : π e = b := (hVW _).trans (hW1 ())
  have hc := pnull_clip hL hR he.isUnit he.mem
  refine ⟨e * clip R e, he.mul hL hc, ?_, norm_mul_clip hR he.isUnit hc.isUnit⟩
  rw [map_mul, map_clip π R he.isUnit, hπe, clip_eq_one (one_pos.trans_le hR) hb.isUnit h1 h2,
    mul_one]

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
