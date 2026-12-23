module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Matrix coefficients of operators on `ℓ²(Γ)`

Operators on `ℓ²(Γ)` are determined by their matrix coefficients, and a bounded kernel with
uniformly finite rows and columns defines a bounded operator.
-/

@[expose] public section

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ComplexityRankCornersImpl.ComplexityRankValues

/-- The Hilbert space `ℓ²(Γ)`. -/
noncomputable abbrev Hil (Γ : Type) := lp (fun _ : Γ => ℂ) 2

/-- The bounded operators on `ℓ²(Γ)`. -/
noncomputable abbrev Op (Γ : Type) := Hil Γ →L[ℂ] Hil Γ

variable {Γ : Type}

open Classical in
/-- The standard basis vectors. -/
noncomputable def bas (y : Γ) : Hil Γ := lp.single 2 y (1 : ℂ)

/-- The matrix coefficients of an operator. -/
noncomputable def coef (a : Op Γ) (x y : Γ) : ℂ := (a (bas y) : Γ → ℂ) x

open Classical in
theorem bas_apply (x y : Γ) : (bas y : Γ → ℂ) x = if x = y then 1 else 0 := by
  rw [bas, lp.single_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

theorem norm_bas (y : Γ) : ‖bas y‖ = 1 := by
  classical
  rw [bas, lp.norm_single (by norm_num)]
  simp

theorem inner_bas (x : Γ) (v : Hil Γ) : ⟪bas x, v⟫_ℂ = (v : Γ → ℂ) x := by
  classical
  rw [bas, lp.inner_single_left]
  simp

theorem coef_eq_inner (a : Op Γ) (x y : Γ) : coef a x y = ⟪bas x, a (bas y)⟫_ℂ :=
  (inner_bas x _).symm

theorem norm_coef_le (a : Op Γ) (x y : Γ) : ‖coef a x y‖ ≤ ‖a‖ := by
  rw [coef_eq_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_bas, one_mul]
  simpa [norm_bas] using a.le_opNorm (bas y)

theorem coef_star (a : Op Γ) (x y : Γ) : coef (star a) x y = conj (coef a y x) := by
  rw [coef_eq_inner, coef_eq_inner, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

theorem hasSum_bas (v : Hil Γ) : HasSum (fun z => (v : Γ → ℂ) z • bas z) v := by
  classical
  have h : ∀ z, lp.single 2 z ((v : Γ → ℂ) z) = (v : Γ → ℂ) z • bas z := fun z => by
    rw [bas, ← lp.single_smul, smul_eq_mul, mul_one]
  simpa only [h] using lp.hasSum_single (p := 2) (by norm_num) v

theorem coef_mul (a b : Op Γ) (x y : Γ) :
    HasSum (fun z => coef a x z * coef b z y) (coef (a * b) x y) := by
  have h := (hasSum_bas (b (bas y))).mapL ((innerSL ℂ (bas x)).comp a)
  simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply, smul_eq_mul] at h
  rw [coef_eq_inner, mul_apply_eq_comp]
  refine h.congr_fun fun z => ?_
  rw [coef_eq_inner a, coef, mul_comm]

theorem op_ext {a b : Op Γ} (h : ∀ x y, coef a x y = coef b x y) : a = b := by
  have h1 : ∀ y, a (bas y) = b (bas y) := fun y => by
    ext x; exact h x y
  ext1 v
  have ha := (hasSum_bas v).mapL a
  have hb := (hasSum_bas v).mapL b
  simp only [map_smul, h1] at ha hb
  exact ha.unique hb

/-- A relation with at most `N` entries in every row and every column. -/
def Sparse (N : ℕ) (R : Γ → Γ → Prop) : Prop :=
  (∀ x, ∃ s : Finset Γ, s.card ≤ N ∧ ∀ y, R x y → y ∈ s) ∧
    ∀ y, ∃ s : Finset Γ, s.card ≤ N ∧ ∀ x, R x y → x ∈ s

/-- A bounded kernel supported on a sparse relation defines a bounded operator. -/
theorem exists_op {N : ℕ} {R : Γ → Γ → Prop} (hR : Sparse N R) {M : ℝ} (hM : 0 ≤ M)
    (K : Γ → Γ → ℂ) (hK : ∀ x y, ‖K x y‖ ≤ M) (hKR : ∀ x y, ¬ R x y → K x y = 0) :
    ∃ b : Op Γ, (∀ x y, coef b x y = K x y) ∧ ‖b‖ ≤ N * M := by
  classical
  obtain ⟨h1, h2⟩ := hR
  choose s hs hsR using h1
  choose t ht htR using h2
  have hNM : 0 ≤ N * M := by positivity
  -- the key estimate on finite sets of rows
  have key : ∀ (v : Hil Γ) (F : Finset Γ),
      ∑ x ∈ F, ‖∑ y ∈ s x, K x y * (v : Γ → ℂ) y‖ ^ 2 ≤ (N * M * ‖v‖) ^ 2 := by
    intro v F
    have e1 : ∀ x, ‖∑ y ∈ s x, K x y * (v : Γ → ℂ) y‖ ^ 2 ≤
        N * M ^ 2 * ∑ y ∈ s x with R x y, ‖(v : Γ → ℂ) y‖ ^ 2 := by
      intro x
      have a1 : ∑ y ∈ s x, K x y * (v : Γ → ℂ) y =
          ∑ y ∈ s x with R x y, K x y * (v : Γ → ℂ) y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : R x y
        · simp [h]
        · simp [h, hKR x y h]
      have a2 : ‖∑ y ∈ s x with R x y, K x y * (v : Γ → ℂ) y‖ ≤
          M * ∑ y ∈ s x with R x y, ‖(v : Γ → ℂ) y‖ := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul]
        gcongr
        exact hK x y
      have a3 := sq_sum_le_card_mul_sum_sq (s := (s x).filter (R x ·))
        (f := fun y => ‖(v : Γ → ℂ) y‖)
      have a4 : (((s x).filter (R x ·)).card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (hs x)
      rw [a1]
      calc _ ≤ (M * ∑ y ∈ s x with R x y, ‖(v : Γ → ℂ) y‖) ^ 2 := by gcongr
        _ = M ^ 2 * (∑ y ∈ s x with R x y, ‖(v : Γ → ℂ) y‖) ^ 2 := by ring
        _ ≤ M ^ 2 * (N * ∑ y ∈ s x with R x y, ‖(v : Γ → ℂ) y‖ ^ 2) := by
            gcongr
            exact a3.trans (by gcongr)
        _ = _ := by ring
    let G := F.biUnion s
    have e2 : ∑ x ∈ F, ∑ y ∈ s x with R x y, ‖(v : Γ → ℂ) y‖ ^ 2 ≤
        N * ∑ y ∈ G, ‖(v : Γ → ℂ) y‖ ^ 2 := by
      have b1 : ∀ x ∈ F, ∑ y ∈ s x with R x y, ‖(v : Γ → ℂ) y‖ ^ 2 ≤
          ∑ y ∈ G, if R x y then ‖(v : Γ → ℂ) y‖ ^ 2 else 0 := by
        intro x hx
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => by positivity
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨Finset.mem_biUnion.2 ⟨x, hx, hy.1⟩, hy.2⟩
      refine (Finset.sum_le_sum b1).trans ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact (Finset.card_le_card fun x hx => htR y x (Finset.mem_filter.1 hx).2).trans (ht y)
    have e3 : ∑ y ∈ G, ‖(v : Γ → ℂ) y‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) v G
      simpa using this
    calc _ ≤ ∑ x ∈ F, N * M ^ 2 * ∑ y ∈ s x with R x y, ‖(v : Γ → ℂ) y‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => e1 x
      _ = N * M ^ 2 * ∑ x ∈ F, ∑ y ∈ s x with R x y, ‖(v : Γ → ℂ) y‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ N * M ^ 2 * (N * ‖v‖ ^ 2) := by gcongr; exact e2.trans (by gcongr)
      _ = _ := by ring
  have hmem : ∀ v : Hil Γ, Memℓp (fun x => ∑ y ∈ s x, K x y * (v : Γ → ℂ) y) 2 := fun v =>
    memℓp_gen' (C := (N * M * ‖v‖) ^ 2) fun F => by simpa using key v F
  let T : Hil Γ →ₗ[ℂ] Hil Γ :=
    { toFun := fun v => ⟨_, hmem v⟩
      map_add' := fun v w => by
        ext x
        change ∑ y ∈ s x, K x y * ((v : Γ → ℂ) y + (w : Γ → ℂ) y) = _ + _
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext x
        change ∑ y ∈ s x, K x y * (c * (v : Γ → ℂ) y) = c * ∑ y ∈ s x, K x y * (v : Γ → ℂ) y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring }
  have hT : ∀ v, ‖T v‖ ≤ N * M * ‖v‖ := fun v =>
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun F => by
      have h := key v F
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
      exact h
  refine ⟨T.mkContinuous _ hT, fun x y => ?_, T.mkContinuous_norm_le hNM hT⟩
  change ∑ z ∈ s x, K x z * (bas y : Γ → ℂ) z = K x y
  simp only [bas_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hKR x y fun hxy => h (hsR x y hxy)).symm

end ComplexityRankCornersImpl.ComplexityRankValues
