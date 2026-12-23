module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic

/-!
# The coefficients of the pump

We define the coefficient functions of the pump projection on the unit circle, and the functions
`δ t` that describe the exponentials of its cut.
-/

@[expose] public section

open Topology Complex

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

/-- The unit circle. -/
abbrev Circ := Metric.sphere (0 : ℂ) 1

theorem circ_sq (z : Circ) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h : ‖(z : ℂ)‖ = 1 := by simp
  have := Complex.sq_norm_sub_sq_re (z : ℂ)
  rw [h] at this
  linarith

theorem circ_im (z : Circ) : -1 ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 1 := by
  have := circ_sq z
  constructor <;> nlinarith [sq_nonneg (z : ℂ).re]

/-- A real function on the circle as a complex function. -/
def realFn (f : Circ → ℝ) (hf : Continuous f) : C(Circ, ℂ) := ⟨fun z => (f z : ℂ), by fun_prop⟩

theorem star_realFn (f : Circ → ℝ) (hf : Continuous f) : star (realFn f hf) = realFn f hf := by
  ext z; exact Complex.conj_ofReal _

/-- The positive part of the real part. -/
noncomputable def rp (z : Circ) : ℝ := max (z : ℂ).re 0

/-- The positive part of the imaginary part. -/
noncomputable def ip (z : Circ) : ℝ := max (z : ℂ).im 0

/-- The negative part of the imaginary part. -/
noncomputable def im' (z : Circ) : ℝ := max (-(z : ℂ).im) 0

theorem continuous_rp : Continuous rp := by unfold rp; fun_prop

theorem continuous_ip : Continuous ip := by unfold ip; fun_prop

theorem continuous_im' : Continuous im' := by unfold im'; fun_prop

theorem ip_mul_im' (z : Circ) : ip z * im' z = 0 := by
  unfold ip im'
  rcases le_total (z : ℂ).im 0 with h | h
  · rw [max_eq_right h, zero_mul]
  · rw [max_eq_right (a := -(z : ℂ).im) (by linarith), mul_zero]

theorem ip_sq_add (z : Circ) : ip z ^ 2 + im' z ^ 2 = 1 - (z : ℂ).re ^ 2 := by
  have h1 := circ_sq z
  unfold ip im'
  rcases le_total (z : ℂ).im 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith

theorem rp_mul_sq (z : Circ) : rp z * (ip z ^ 2 + im' z ^ 2) = rp z * (1 - rp z ^ 2) := by
  rw [ip_sq_add]
  unfold rp
  rcases le_total (z : ℂ).re 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]

/-- The weight of `P`. -/
noncomputable def dFn : C(Circ, ℂ) := realFn (fun z => rp z ^ 2) (continuous_rp.pow 2)

/-- The coefficient of `W₁`. -/
noncomputable def s₁Fn : C(Circ, ℂ) :=
  realFn (fun z => rp z * ip z) (continuous_rp.mul continuous_ip)

/-- The coefficient of `W₂`. -/
noncomputable def s₂Fn : C(Circ, ℂ) :=
  realFn (fun z => rp z * im' z) (continuous_rp.mul continuous_im')

/-- The coefficient of `e`. -/
noncomputable def bFn : C(Circ, ℂ) := realFn (fun z => im' z ^ 2) (continuous_im'.pow 2)

theorem fn_ss : s₁Fn * s₂Fn = 0 := by
  ext z
  change ((rp z * ip z : ℝ) : ℂ) * ((rp z * im' z : ℝ) : ℂ) = 0
  rw [← ofReal_mul, show rp z * ip z * (rp z * im' z) = rp z ^ 2 * (ip z * im' z) by ring,
    ip_mul_im', mul_zero, ofReal_zero]

theorem fn_sq : s₁Fn ^ 2 + s₂Fn ^ 2 = dFn * (1 - dFn) := by
  ext z
  change ((rp z * ip z : ℝ) : ℂ) ^ 2 + ((rp z * im' z : ℝ) : ℂ) ^ 2 =
    ((rp z ^ 2 : ℝ) : ℂ) * (1 - ((rp z ^ 2 : ℝ) : ℂ))
  norm_cast
  linear_combination rp z * rp_mul_sq z

theorem fn_bs₁ : bFn * s₁Fn = 0 := by
  ext z
  change ((im' z ^ 2 : ℝ) : ℂ) * ((rp z * ip z : ℝ) : ℂ) = 0
  rw [← ofReal_mul, show im' z ^ 2 * (rp z * ip z) = im' z * rp z * (ip z * im' z) by ring,
    ip_mul_im', mul_zero, ofReal_zero]

theorem fn_bs₂ : bFn * s₂Fn = (1 - dFn) * s₂Fn := by
  ext z
  change ((im' z ^ 2 : ℝ) : ℂ) * ((rp z * im' z : ℝ) : ℂ) =
    (1 - ((rp z ^ 2 : ℝ) : ℂ)) * ((rp z * im' z : ℝ) : ℂ)
  norm_cast
  linear_combination im' z * rp_mul_sq z - rp z * ip z * ip_mul_im' z

theorem fn_bd : bFn * dFn = s₂Fn ^ 2 := by
  ext z
  change ((im' z ^ 2 : ℝ) : ℂ) * ((rp z ^ 2 : ℝ) : ℂ) = ((rp z * im' z : ℝ) : ℂ) ^ 2
  norm_cast
  ring

/-! ### The exponentials -/

/-- `exp (2πit)`. -/
noncomputable def ex (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * I)

theorem ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  rw [ex, ex, ex, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_one : ex 1 = 1 := by
  rw [ex, mul_one]; push_cast; exact Complex.exp_two_pi_mul_I

theorem ex_natCast_mul (n : ℕ) (t : ℝ) : ex (n * t) = ex t ^ n := by
  induction n with
  | zero => simp [ex_zero]
  | succ n ih => rw [pow_succ, ← ih, ← ex_add]; congr 1; push_cast; ring

theorem norm_ex_sub_one_le (t : ℝ) : ‖ex t - 1‖ ≤ 2 * Real.pi * |t| := by
  rw [ex, mul_comm]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- The angle, from `0` at `i` to `1` at `-i`. -/
noncomputable def ang (z : Circ) : ℝ := (1 - (z : ℂ).im) / 2

theorem im_of_re_eq_zero {z : Circ} (h : (z : ℂ).re = 0) : ang z = im' z ^ 2 ∧
    (ang z = 0 ∨ ang z = 1) := by
  have h1 := circ_sq z
  rw [h] at h1
  have h2 : ((z : ℂ).im - 1) * ((z : ℂ).im + 1) = 0 := by linarith
  unfold ang im'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have : (z : ℂ).im = 1 := by linarith
    rw [this]; norm_num
  · have : (z : ℂ).im = -1 := by linarith
    rw [this]; norm_num

/-- The correction term on the column. -/
noncomputable def δFn (t : ℝ) : C(Circ, ℂ) where
  toFun z := if (z : ℂ).re ≤ 0 then ex (t * ang z) - 1 - (ex t - 1) * bFn z else 0
  continuous_toFun := by
    refine continuous_if_le (by fun_prop) continuous_const (Continuous.continuousOn ?_)
      continuousOn_const fun z hz => ?_
    · unfold ex ang; fun_prop
    · obtain ⟨h1, h2⟩ := im_of_re_eq_zero hz
      have hb : bFn z = ((ang z : ℝ) : ℂ) := by rw [h1]; rfl
      rw [hb]
      rcases h2 with h2 | h2 <;> simp [h2, ex_zero]

theorem δFn_of_le (t : ℝ) {z : Circ} (h : (z : ℂ).re ≤ 0) :
    δFn t z = ex (t * ang z) - 1 - (ex t - 1) * bFn z := ite_eq_left h

theorem δFn_of_not_le (t : ℝ) {z : Circ} (h : ¬ (z : ℂ).re ≤ 0) : δFn t z = 0 := ite_eq_right h

theorem rp_of_le {z : Circ} (h : (z : ℂ).re ≤ 0) : rp z = 0 := max_eq_right h

theorem δFn_mul_realFn (t : ℝ) (g : Circ → ℝ) (hg : Continuous g) :
    δFn t * realFn (fun z => rp z * g z) (continuous_rp.mul hg) = 0 := by
  ext z
  change δFn t z * ((rp z * g z : ℝ) : ℂ) = 0
  by_cases h : (z : ℂ).re ≤ 0
  · rw [rp_of_le h, zero_mul, ofReal_zero, mul_zero]
  · rw [δFn_of_not_le t h, zero_mul]

theorem δFn_mul_s₁ (t : ℝ) : δFn t * s₁Fn = 0 := δFn_mul_realFn t _ continuous_ip

theorem δFn_mul_s₂ (t : ℝ) : δFn t * s₂Fn = 0 := δFn_mul_realFn t _ continuous_im'

theorem δFn_mul_d (t : ℝ) : δFn t * dFn = 0 := by
  have h : dFn = realFn (fun z => rp z * rp z) (continuous_rp.mul continuous_rp) := by
    ext z
    change ((rp z ^ 2 : ℝ) : ℂ) = ((rp z * rp z : ℝ) : ℂ)
    rw [sq]
  rw [h]; exact δFn_mul_realFn t _ continuous_rp

theorem δFn_add (s t : ℝ) : δFn (s + t) = δFn s + δFn t +
    algebraMap ℂ C(Circ, ℂ) (ex s - 1) * (δFn t * bFn) +
    algebraMap ℂ C(Circ, ℂ) (ex t - 1) * (δFn s * bFn) + δFn s * δFn t +
    algebraMap ℂ C(Circ, ℂ) (ex s - 1) * algebraMap ℂ C(Circ, ℂ) (ex t - 1) *
      (bFn ^ 2 - (1 - dFn) * bFn) := by
  ext z
  change δFn (s + t) z = δFn s z + δFn t z + (ex s - 1) * (δFn t z * bFn z) +
    (ex t - 1) * (δFn s z * bFn z) + δFn s z * δFn t z +
    (ex s - 1) * (ex t - 1) * (bFn z ^ 2 - (1 - dFn z) * bFn z)
  by_cases h : (z : ℂ).re ≤ 0
  · have hd : dFn z = 0 := by
      change ((rp z ^ 2 : ℝ) : ℂ) = 0
      rw [rp_of_le h]; simp
    rw [δFn_of_le _ h, δFn_of_le _ h, δFn_of_le _ h, hd, add_mul, ex_add, ex_add]
    ring
  · have hb : bFn z ^ 2 = (1 - dFn z) * bFn z := by
      change ((im' z ^ 2 : ℝ) : ℂ) ^ 2 = (1 - ((rp z ^ 2 : ℝ) : ℂ)) * ((im' z ^ 2 : ℝ) : ℂ)
      norm_cast
      have h1 : rp z ≠ 0 := by
        rw [rp, max_eq_left (not_le.1 h).le]; exact (not_le.1 h).ne'
      have h2 : ip z ^ 2 + im' z ^ 2 = 1 - rp z ^ 2 := mul_left_cancel₀ h1 (rp_mul_sq z)
      linear_combination im' z ^ 2 * h2 - ip z * im' z * ip_mul_im' z
    rw [δFn_of_not_le _ h, δFn_of_not_le _ h, δFn_of_not_le _ h, hb]
    ring

theorem δFn_zero : δFn 0 = 0 := by
  ext z
  by_cases h : (z : ℂ).re ≤ 0
  · rw [δFn_of_le _ h, zero_mul, ex_zero]; simp
  · rw [δFn_of_not_le _ h]; rfl

theorem norm_δFn_le (t : ℝ) : ‖δFn t‖ ≤ 4 * Real.pi * |t| := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_
  by_cases h : (z : ℂ).re ≤ 0
  · rw [δFn_of_le _ h]
    obtain ⟨h1, h2⟩ := circ_im z
    have ha : |ang z| ≤ 1 := by unfold ang; rw [abs_le]; constructor <;> linarith
    have hb : ‖bFn z‖ ≤ 1 := by
      change ‖((im' z ^ 2 : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h3 : 0 ≤ im' z := le_max_right _ _
      have h4 : im' z ≤ 1 := max_le (by linarith) zero_le_one
      nlinarith
    have h5 : ‖ex (t * ang z) - 1‖ ≤ 2 * Real.pi * |t| := by
      refine (norm_ex_sub_one_le _).trans ?_
      rw [abs_mul]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) ha
    calc _ ≤ 2 * Real.pi * |t| + 2 * Real.pi * |t| * 1 := by
          refine (norm_sub_le _ _).trans (add_le_add h5 ((norm_mul_le _ _).trans ?_))
          gcongr
          exact norm_ex_sub_one_le t
      _ = _ := by ring
  · rw [δFn_of_not_le _ h, norm_zero]; positivity

/-- The straight line from `1 + δ 1` to the identity avoids `0`. -/
theorem line_ne_zero {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (z : Circ) :
    (1 - s : ℂ) * (1 + δFn 1 z) + s * (z : ℂ) ≠ 0 := by
  intro H
  by_cases h : (z : ℂ).re ≤ 0
  · rw [δFn_of_le _ h, ex_one, sub_self, zero_mul, sub_zero, add_sub_cancel, one_mul] at H
    have e : ex (ang z) = -((Real.cos (Real.pi * (z : ℂ).im) : ℝ) : ℂ) +
        ((Real.sin (Real.pi * (z : ℂ).im) : ℝ) : ℂ) * I := by
      have h1 : 2 * Real.pi * ang z = Real.pi - Real.pi * (z : ℂ).im := by unfold ang; ring
      rw [ex, h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
        Real.sin_pi_sub, ofReal_neg]
    rw [e] at H
    have hre := congrArg Complex.re H
    have him := congrArg Complex.im H
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.neg_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.zero_re, Complex.zero_im] at hre him
    set y := (z : ℂ).im with hy
    set x := (z : ℂ).re with hx
    set C := Real.cos (Real.pi * y)
    set S := Real.sin (Real.pi * y)
    have q1 : (1 - s) * -C + s * x = 0 := by linarith
    have q2 : (1 - s) * S + s * y = 0 := by linarith
    have q3 : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have q4 : x ^ 2 + y ^ 2 = 1 := circ_sq z
    obtain ⟨y1, y2⟩ : -1 ≤ y ∧ y ≤ 1 := circ_im z
    have q5 : 0 ≤ y * S := by
      rcases le_total 0 y with h0 | h0
      · exact mul_nonneg h0 (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (mul_le_of_le_one_right Real.pi_pos.le y2))
      · exact mul_nonneg_of_nonpos_of_nonpos h0 (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h0) (by nlinarith [Real.pi_pos]))
    have q6 : (1 - s) * (y * S) + s * y ^ 2 = 0 := by linear_combination y * q2
    have q7 : s * y ^ 2 = 0 := by
      have := mul_nonneg (sub_nonneg.2 hs1) q5
      have := mul_nonneg hs0 (sq_nonneg y)
      linarith
    rcases mul_eq_zero.1 q7 with h0 | h0
    · rw [h0] at q1 q2
      nlinarith
    · have h1 : y = 0 := pow_eq_zero_iff two_ne_zero |>.1 h0
      have h2 : C = 1 := by simp only [C, h1, mul_zero, Real.cos_zero]
      rw [h2] at q1
      nlinarith
  · rw [δFn_of_not_le _ h, add_zero, mul_one] at H
    have hre := congrArg Complex.re H
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at hre
    have h1 := not_le.1 h
    rcases hs0.eq_or_lt with h2 | h2
    · rw [← h2] at hre; norm_num at hre
    · nlinarith [mul_pos h2 h1]

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
