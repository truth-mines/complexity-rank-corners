module

public import ComplexityRankCornersImpl.ComplexityRankValues.Ideal
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Invertible sections and null-homotopies

Let `Y` be a compact space and `L` a lower semicontinuous family of closed ideals of `A`, indexed by
`Y`. We consider continuous functions `u : Y → A` with invertible values and `u y - 1 ∈ L y`, and
homotopies of such functions.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {A : Type*} [CStarAlgebra A]

section Algebra

variable {J : NonUnitalStarSubalgebra ℂ A}

theorem IsCIdeal.mul_sub_one (hJ : IsCIdeal J) {a b : A} (ha : a - 1 ∈ J) (hb : b - 1 ∈ J) :
    a * b - 1 ∈ J := by
  have : a * b - 1 = (a - 1) * b + (b - 1) := by noncomm_ring
  rw [this]
  exact add_mem (hJ.mul_right b ha) hb

theorem IsCIdeal.inverse_sub_one (hJ : IsCIdeal J) {a : A} (h : IsUnit a) (ha : a - 1 ∈ J) :
    Ring.inverse a - 1 ∈ J := by
  have : Ring.inverse a - 1 = -(Ring.inverse a * (a - 1)) := by
    rw [mul_sub, Ring.inverse_mul_cancel _ h, mul_one, neg_sub]
  rw [this]
  exact neg_mem (hJ.mul_left _ _ ha)

theorem isUnit_one_add {a : A} (h : ‖a‖ < 1) : IsUnit (1 + a) := by
  have := (Units.oneSub (-a) (by simpa using h)).isUnit
  rwa [Units.val_oneSub, sub_neg_eq_add] at this

theorem isUnit_of_near {a b : A} (hb : IsUnit b) (h : ‖a - b‖ * ‖Ring.inverse b‖ < 1) :
    IsUnit a := by
  have : a = (1 + (a - b) * Ring.inverse b) * b := by
    rw [add_mul, one_mul, mul_assoc, Ring.inverse_mul_cancel _ hb]; simp
  rw [this]
  exact (isUnit_one_add ((norm_mul_le _ _).trans_lt h)).mul hb

end Algebra

variable {Y : Type*} [TopologicalSpace Y]

/-- A lower semicontinuous family of closed ideals. -/
structure IsField (L : Y → NonUnitalStarSubalgebra ℂ A) : Prop where
  ideal : ∀ y, IsCIdeal (L y)
  lsc : ∀ y₀, ∀ᶠ y in 𝓝 y₀, L y₀ ≤ L y

/-- Continuous invertible-valued `u` with `u y - 1 ∈ L y`. -/
structure IsUnitSection (L : Y → NonUnitalStarSubalgebra ℂ A) (u : C(Y, A)) : Prop where
  unit : ∀ y, IsUnit (u y)
  mem : ∀ y, u y - 1 ∈ L y

/-- `u` is joined to the constant function `1` by a homotopy of sections. -/
def Null (L : Y → NonUnitalStarSubalgebra ℂ A) (u : C(Y, A)) : Prop :=
  ∃ W : C(I × Y, A), IsUnitSection (fun p => L p.2) W ∧ (∀ y, W (0, y) = 1) ∧ ∀ y, W (1, y) = u y

/-- The pointwise inverse. -/
noncomputable def invSec (u : C(Y, A)) (hu : ∀ y, IsUnit (u y)) : C(Y, A) where
  toFun y := Ring.inverse (u y)
  continuous_toFun := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨v, hv⟩ := hu y
    have := NormedRing.inverse_continuousAt v
    rw [hv] at this
    exact ContinuousAt.comp (f := u) (g := Ring.inverse) this u.continuous.continuousAt

theorem invSec_mul {u : C(Y, A)} (hu : ∀ y, IsUnit (u y)) (y : Y) : invSec u hu y * u y = 1 :=
  Ring.inverse_mul_cancel _ (hu y)

theorem mul_invSec {u : C(Y, A)} (hu : ∀ y, IsUnit (u y)) (y : Y) : u y * invSec u hu y = 1 :=
  Ring.mul_inverse_cancel _ (hu y)

theorem isUnit_invSec {u : C(Y, A)} (hu : ∀ y, IsUnit (u y)) (y : Y) : IsUnit (invSec u hu y) :=
  ⟨⟨_, _, invSec_mul hu y, mul_invSec hu y⟩, rfl⟩

variable {L : Y → NonUnitalStarSubalgebra ℂ A}

theorem IsUnitSection.mul (hL : ∀ y, IsCIdeal (L y)) {u v : C(Y, A)} (hu : IsUnitSection L u)
    (hv : IsUnitSection L v) : IsUnitSection L (u * v) where
  unit y := (hu.unit y).mul (hv.unit y)
  mem y := (hL y).mul_sub_one (hu.mem y) (hv.mem y)

theorem IsUnitSection.inv (hL : ∀ y, IsCIdeal (L y)) {u : C(Y, A)} (hu : IsUnitSection L u) :
    IsUnitSection L (invSec u hu.unit) where
  unit y := isUnit_invSec hu.unit y
  mem y := (hL y).inverse_sub_one (hu.unit y) (hu.mem y)

theorem Null.isUnitSection {u : C(Y, A)} (h : Null L u) : IsUnitSection L u := by
  obtain ⟨W, hW, -, h1⟩ := h
  exact ⟨fun y => h1 y ▸ hW.unit (1, y), fun y => h1 y ▸ hW.mem (1, y)⟩

theorem Null.mono {L' : Y → NonUnitalStarSubalgebra ℂ A} (hLL : ∀ y, L y ≤ L' y) {u : C(Y, A)}
    (h : Null L u) : Null L' u := by
  obtain ⟨W, hW, h0, h1⟩ := h
  exact ⟨W, ⟨hW.unit, fun p => hLL p.2 (hW.mem p)⟩, h0, h1⟩

theorem Null.mul (hL : ∀ y, IsCIdeal (L y)) {u v : C(Y, A)} (hu : Null L u) (hv : Null L v) :
    Null L (u * v) := by
  obtain ⟨W, hW, h0, h1⟩ := hu
  obtain ⟨W', hW', h0', h1'⟩ := hv
  exact ⟨W * W', IsUnitSection.mul (fun p : I × Y => hL p.2) hW hW', fun y => by simp [h0, h0'],
    fun y => by simp [h1, h1']⟩

/-- Null-homotopy is invariant under homotopy. -/
theorem Null.of_homotopic (hL : ∀ y, IsCIdeal (L y)) {u v : C(Y, A)} (H : C(I × Y, A))
    (hH : IsUnitSection (fun p => L p.2) H) (h0 : ∀ y, H (0, y) = v y) (h1 : ∀ y, H (1, y) = u y)
    (hv : Null L v) : Null L u := by
  obtain ⟨W, hW, hW0, hW1⟩ := hv
  have hL' : ∀ p : I × Y, IsCIdeal (L p.2) := fun p => hL p.2
  let c : C(I × Y, A) := H.comp ⟨fun p => ((0 : I), p.2), by fun_prop⟩
  have hc : IsUnitSection (fun p : I × Y => L p.2) c :=
    ⟨fun p => hH.unit _, fun p => hH.mem ((0 : I), p.2)⟩
  refine ⟨W * invSec c hc.unit * H, IsUnitSection.mul hL' (hW.mul hL' (hc.inv hL')) hH,
    fun y => ?_, fun y => ?_⟩
  · change W (0, y) * invSec c hc.unit (0, y) * H (0, y) = 1
    rw [hW0, one_mul]
    exact invSec_mul hc.unit (0, y)
  · change W (1, y) * invSec c hc.unit (1, y) * H (1, y) = u y
    have : W (1, y) = c (1, y) := by rw [hW1, ← h0]; rfl
    rw [this, mul_invSec hc.unit (1, y), one_mul, h1]

/-- Close sections are homotopic; the bound uses the inverse of the section `u` itself. -/
theorem Null.of_near' (hL : ∀ y, IsCIdeal (L y)) {u v : C(Y, A)} (hu : IsUnitSection L u)
    (hv : Null L v) (h : ∀ y, ‖v y - u y‖ * ‖Ring.inverse (u y)‖ < 1) : Null L u := by
  have hvs := hv.isUnitSection
  let H : C(I × Y, A) := ⟨fun p => u p.2 + ((1 - (p.1 : ℝ) : ℝ) : ℂ) • (v p.2 - u p.2), by fun_prop⟩
  refine Null.of_homotopic hL H ⟨fun p => ?_, fun p => ?_⟩ (fun y => ?_) (fun y => ?_) hv
  · refine isUnit_of_near (hu.unit p.2) (lt_of_le_of_lt ?_ (h p.2))
    change ‖u p.2 + ((1 - (p.1 : ℝ) : ℝ) : ℂ) • (v p.2 - u p.2) - u p.2‖ * _ ≤ _
    rw [add_sub_cancel_left, norm_smul]
    gcongr
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 p.1.2.2)]
    linarith [p.1.2.1]
  · change u p.2 + ((1 - (p.1 : ℝ) : ℝ) : ℂ) • (v p.2 - u p.2) - 1 ∈ L p.2
    have : u p.2 + ((1 - (p.1 : ℝ) : ℝ) : ℂ) • (v p.2 - u p.2) - 1 =
        (u p.2 - 1) + ((1 - (p.1 : ℝ) : ℝ) : ℂ) • ((v p.2 - 1) - (u p.2 - 1)) := by
      rw [sub_sub_sub_cancel_right]; abel
    rw [this]
    exact add_mem (hu.mem _) (SMulMemClass.smul_mem _ (sub_mem (hvs.mem _) (hu.mem _)))
  · change u y + ((1 - ((0 : I) : ℝ) : ℝ) : ℂ) • (v y - u y) = v y
    simp
  · change u y + ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) • (v y - u y) = u y
    simp

/-- The values of a continuous function on a compact space have a finite `δ`-net. -/
theorem exists_net {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (f : C(Z, A)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ X : Finset A, ∀ z, ∃ x ∈ X, ‖f z - x‖ < δ := by
  obtain ⟨t, -, htf, ht⟩ := (isCompact_range f.continuous).finite_cover_balls hδ
  refine ⟨htf.toFinset, fun z => ?_⟩
  obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.1 (ht ⟨z, rfl⟩)
  exact ⟨x, htf.mem_toFinset.2 hx, by rwa [Metric.mem_ball, dist_eq_norm] at hz⟩

/-- A path of invertible functions that starts at `1` is a finite product of functions close
to `1`. -/
theorem exists_factorization [CompactSpace Y] (W : C(I × Y, A)) (hW : ∀ p, IsUnit (W p))
    (h0 : ∀ y, W (0, y) = 1) {η : ℝ} (hη : 0 < η) :
    ∃ l : List C(I × Y, A), (∀ v ∈ l, (∀ p, ‖v p‖ < η) ∧ (∀ y, v (0, y) = 0) ∧
      ∀ y, ∀ J : NonUnitalStarSubalgebra ℂ A, IsCIdeal J → (∀ t, W (t, y) - 1 ∈ J) →
        ∀ t, v (t, y) ∈ J) ∧
      ∀ p, (l.map fun v => 1 + v p).prod = W p := by
  let F : C((I × I) × Y, A) := ⟨fun q => W (q.1.1, q.2) * invSec W hW (q.1.2, q.2) - 1, by fun_prop⟩
  have hF : ∀ t y, F ((t, t), y) = 0 := fun t y => by
    change W (t, y) * invSec W hW (t, y) - 1 = 0
    rw [mul_invSec hW, sub_self]
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.curry.continuous) η hη
  have hsmall : ∀ a b : I, |(a : ℝ) - b| < δ → ∀ y, ‖F ((a, b), y)‖ < η := fun a b hab y => by
    have h1 : dist (a, b) (b, b) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      exact hab
    have h2 := (ContinuousMap.dist_apply_le_dist (f := F.curry (a, b)) (g := F.curry (b, b)) y
      ).trans_lt (hδF h1)
    change dist (F ((a, b), y)) (F ((b, b), y)) < η at h2
    rwa [hF, dist_zero_right] at h2
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let g : ℕ → I := fun i => Set.projIcc 0 1 zero_le_one ((i : ℝ) / (N + 1))
  have hg : ∀ i, |(g (i + 1) : ℝ) - g i| < δ := fun i => by
    refine lt_of_le_of_lt ?_ hN
    have h1 := abs_max_sub_max_le_abs (min 1 (((i + 1 : ℕ) : ℝ) / (N + 1)))
      (min 1 ((i : ℝ) / (N + 1))) 0
    have h2 := abs_min_sub_min_le_max 1 (((i + 1 : ℕ) : ℝ) / (N + 1)) 1 ((i : ℝ) / (N + 1))
    have h3 : ((i + 1 : ℕ) : ℝ) / (N + 1) - (i : ℝ) / (N + 1) = 1 / (N + 1) := by
      push_cast; ring
    rw [h3, sub_self, abs_zero, max_eq_right (abs_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ 1 / (N + 1) by positivity)] at h2
    simp only [g, Set.coe_projIcc]
    rw [max_comm 0, max_comm 0]
    exact h1.trans h2
  have key : ∀ i : ℕ, ∃ l : List C(I × Y, A), (∀ v ∈ l, (∀ p, ‖v p‖ < η) ∧
      (∀ y, v (0, y) = 0) ∧ ∀ y, ∀ J : NonUnitalStarSubalgebra ℂ A, IsCIdeal J →
        (∀ t, W (t, y) - 1 ∈ J) → ∀ t, v (t, y) ∈ J) ∧
      ∀ p : I × Y, (l.map fun v => 1 + v p).prod = W (min p.1 (g i), p.2) := by
    intro i
    induction i with
    | zero =>
      refine ⟨[], by simp, fun p => ?_⟩
      have : g 0 = 0 := by simp [g]
      rw [this, min_eq_right unitInterval.nonneg', h0]
      rfl
    | succ i ih =>
      obtain ⟨l, hl, hlp⟩ := ih
      let v : C(I × Y, A) :=
        F.comp ⟨fun p => ((min p.1 (g (i + 1)), min p.1 (g i)), p.2), by fun_prop⟩
      refine ⟨v :: l, fun w hw => ?_, fun p => ?_⟩
      · rcases List.mem_cons.1 hw with rfl | hw
        · refine ⟨fun p => hsmall _ _ ?_ _, fun y => ?_, fun y J hJ hWJ t => ?_⟩
          · have := abs_min_sub_min_le_max (p.1 : ℝ) (g (i + 1)) p.1 (g i)
            rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
            exact lt_of_le_of_lt (by simpa using this) (hg i)
          · change F ((min 0 (g (i + 1)), min 0 (g i)), y) = 0
            rw [min_eq_left unitInterval.nonneg', min_eq_left unitInterval.nonneg', hF]
          · exact hJ.mul_sub_one (hWJ _) (hJ.inverse_sub_one (hW _) (hWJ _))
        · exact hl w hw
      · rw [List.map_cons, List.prod_cons, hlp]
        change (1 + (W (min p.1 (g (i + 1)), p.2) * invSec W hW (min p.1 (g i), p.2) - 1)) *
          W (min p.1 (g i), p.2) = _
        rw [add_sub_cancel, mul_assoc, invSec_mul hW, mul_one]
  obtain ⟨l, hl, hlp⟩ := key (N + 1)
  refine ⟨l, hl, fun p => ?_⟩
  have : g (N + 1) = 1 := by
    have h : ((N + 1 : ℕ) : ℝ) / (N + 1) = 1 := by
      push_cast; exact div_self (by positivity)
    simp only [g, h]
    exact Subtype.ext (by simp)
  rw [hlp, this, min_eq_left unitInterval.le_one']

end ComplexityRankCornersImpl.ComplexityRankValues
