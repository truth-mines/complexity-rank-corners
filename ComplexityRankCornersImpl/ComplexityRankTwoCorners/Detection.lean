module

public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.BoundedLift
public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.Plane

/-!
# The shift on a column is not null-homotopic

Let `I₁`, `I₂` be the ideals of operators in the uniform Roe algebra of `ℤ²` that are concentrated
near the half planes `x ≥ 0` and `x ≤ 0`. The operator that shifts the column `x = -1` and fixes the
other columns is not null-homotopic in the invertible elements of `1 + I₁ ⊓ I₂`. Otherwise we cut a
path along `y ≥ 0`; this gives an invertible operator that differs from a proper isometry by an
operator that is approximated by finite matrices.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

open ComplexityRankValues

/-! ### Two identities -/

theorem commutator_sub {R : Type*} [Ring R] (q a b : R) :
    q * a - a * q - (q * b - b * q) = q * (a - b) - (a - b) * q := by noncomm_ring

theorem cut_mul_cut {R : Type*} [Ring R] (a b q : R) :
    (1 + (a - 1) * q) * (1 + (b - 1) * q) - (1 + (a * b - 1) * q) =
      (a - 1) * (q * (b - 1) - (b - 1) * q) * q + (a - 1) * (b - 1) * (q * q - q) := by
  noncomm_ring

/-! ### Perturbations of the identity by finite matrices -/

section Finite

variable {Γ : Type}

theorem proj_finset_apply (b : Finset Γ) (v : Hil Γ) :
    proj (b : Set Γ) v = ∑ x ∈ b, (v : Γ → ℂ) x • bas x := by
  classical
  ext z
  rw [← inner_bas z (∑ x ∈ b, (v : Γ → ℂ) x • bas x), inner_sum]
  have h : ∀ x, inner ℂ (bas z) ((v : Γ → ℂ) x • bas x) = if z = x then (v : Γ → ℂ) x else 0 := by
    intro x
    rw [inner_smul_right, inner_bas, bas_apply]; split_ifs <;> simp
  simp only [h, Finset.sum_ite_eq]
  by_cases hz : z ∈ b
  · rw [ite_eq_left hz, proj_apply_of_mem (Finset.mem_coe.2 hz)]
  · rw [ite_eq_right hz, proj_apply_of_notMem fun h => hz (Finset.mem_coe.1 h)]

/-- An injective operator `1 + k` is surjective if `k` is close to a finite block of rows. -/
theorem surjective_of_box (b : Finset Γ) {k : Op Γ} (hk : ‖k - proj (b : Set Γ) * k‖ < 1)
    (hinj : Function.Injective (1 + k : Op Γ)) : Function.Surjective (1 + k : Op Γ) := by
  set r := k - proj (b : Set Γ) * k with hr
  obtain ⟨⟨u, q, huq, hqu⟩, hu⟩ := isUnit_one_add hk
  replace hu : u = 1 + r := hu
  subst hu
  set F : Op Γ := q * (proj (b : Set Γ) * k) with hF
  have e1 : (1 + r) * (1 + F) = 1 + k := by
    rw [mul_add, mul_one, hF, ← mul_assoc, huq, one_mul, hr]; abel
  let V : Submodule ℂ (Hil Γ) := (Submodule.span ℂ (bas '' (b : Set Γ))).map q.toLinearMap
  have : FiniteDimensional ℂ (Submodule.span ℂ (bas '' (b : Set Γ))) :=
    FiniteDimensional.span_of_finite ℂ (b.finite_toSet.image _)
  have hV : ∀ v, F v ∈ V := fun v => by
    refine Submodule.mem_map.2 ⟨proj (b : Set Γ) (k v), ?_, rfl⟩
    rw [proj_finset_apply]
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨x, Finset.mem_coe.2 hx, rfl⟩)
  let G : V →ₗ[ℂ] V := LinearMap.restrict (1 + F : Op Γ).toLinearMap fun v hv => add_mem hv (hV v)
  have hG : Function.Injective G := by
    intro v w hvw
    have h1 : (1 + F : Op Γ) v = (1 + F : Op Γ) w := congrArg Subtype.val hvw
    refine Subtype.ext (hinj ?_)
    rw [← e1, mul_apply_eq_comp, mul_apply_eq_comp, h1]
  have hGs : Function.Surjective G := LinearMap.injective_iff_surjective.1 hG
  intro y
  obtain ⟨⟨w, hw⟩, hw'⟩ := hGs ⟨F (q y), hV _⟩
  have h2 : (1 + F : Op Γ) w = F (q y) := congrArg Subtype.val hw'
  refine ⟨q y - w, ?_⟩
  rw [← e1, mul_apply_eq_comp, map_sub, h2]
  have h3 : (1 + F : Op Γ) (q y) - F (q y) = q y := by
    change q y + F (q y) - F (q y) = q y
    abel
  rw [h3, ← mul_apply_eq_comp, huq]; rfl

end Finite

/-! ### The ideals -/

theorem natLip_left : NatLip fun x : ℤ × ℤ => (-x.1).toNat := fun n x y h => by
  have := near_plane.1 h; dsimp only; omega

theorem natLip_right : NatLip fun x : ℤ × ℤ => x.1.toNat := fun n x y h => by
  have := near_plane.1 h; dsimp only; omega

theorem natLip_height : NatLip fun x : ℤ × ℤ => x.2.natAbs := fun n x y h => by
  have := near_plane.1 h; dsimp only; omega

/-- Operators concentrated near `x ≥ 0`. -/
noncomputable def I₁ : NonUnitalStarSubalgebra ℂ RoeZ := nearIdeal _ natLip_left

/-- Operators concentrated near `x ≤ 0`. -/
noncomputable def I₂ : NonUnitalStarSubalgebra ℂ RoeZ := nearIdeal _ natLip_right

/-- Operators concentrated near `y = 0`. -/
noncomputable def K₀ : NonUnitalStarSubalgebra ℂ RoeZ := nearIdeal _ natLip_height

theorem isCIdeal_I₁ : IsCIdeal I₁ := isCIdeal_nearIdeal _ _

theorem isCIdeal_I₂ : IsCIdeal I₂ := isCIdeal_nearIdeal _ _

theorem isCIdeal_K₀ : IsCIdeal K₀ := isCIdeal_nearIdeal _ _

/-- The upper half plane. -/
def upper : Set (ℤ × ℤ) := {x | 0 ≤ x.2}

/-- The projection onto the upper half plane commutes with the Roe algebra modulo `K₀`. -/
theorem commutator_mem (a : RoeZ) : projR upper * a - a * projR upper ∈ K₀ := by
  classical
  refine mem_nearIdeal.2 fun ε hε => ?_
  obtain ⟨b, ⟨n, hb⟩, hab⟩ := exists_approx a.2 (show 0 < ε / 2 by positivity)
  have hQ := coef_proj upper
  have hc : ∀ x y, coef (proj upper * b - b * proj upper) x y =
      ((if x ∈ upper then (1 : ℂ) else 0) - if y ∈ upper then (1 : ℂ) else 0) * coef b x y :=
    fun x y => by rw [coef_sub, coef_diag_mul hQ, coef_mul_diag hQ]; ring
  have h0 : ∀ x y, coef (proj upper * b - b * proj upper) x y ≠ 0 →
      x.2.natAbs ≤ n ∧ y.2.natAbs ≤ n := fun x y h => by
    rw [hc] at h
    have h1 := near_plane.1 (hb x y (right_ne_zero_of_mul h)).2
    have h2 := left_ne_zero_of_mul h
    by_cases hx : 0 ≤ x.2 <;> by_cases hy : 0 ≤ y.2
    · exact absurd (by simp [upper, hx, hy]) h2
    · omega
    · omega
    · exact absurd (by simp [upper, hx, hy]) h2
  have hS := coef_proj (strip (fun x : ℤ × ℤ => x.2.natAbs) n)
  refine ⟨n, proj upper * b - b * proj upper, op_ext fun x y => ?_, op_ext fun x y => ?_, ?_⟩
  · rw [coef_diag_mul hS]
    by_cases h : coef (proj upper * b - b * proj upper) x y = 0
    · rw [h, mul_zero]
    · rw [ite_eq_left (show x ∈ strip (fun x : ℤ × ℤ => x.2.natAbs) n from (h0 x y h).1), one_mul]
  · rw [coef_mul_diag hS]
    by_cases h : coef (proj upper * b - b * proj upper) x y = 0
    · rw [h, zero_mul]
    · rw [ite_eq_left (show y ∈ strip (fun x : ℤ × ℤ => x.2.natAbs) n from (h0 x y h).2), mul_one]
  · change ‖proj upper * (a : Op (ℤ × ℤ)) - (a : Op (ℤ × ℤ)) * proj upper -
      (proj upper * b - b * proj upper)‖ < ε
    have e : proj upper * (a : Op (ℤ × ℤ)) - (a : Op (ℤ × ℤ)) * proj upper -
        (proj upper * b - b * proj upper) =
        proj upper * ((a : Op (ℤ × ℤ)) - b) - ((a : Op (ℤ × ℤ)) - b) * proj upper :=
      commutator_sub _ _ _
    rw [e]
    calc _ ≤ 1 * ‖(a : Op (ℤ × ℤ)) - b‖ + ‖(a : Op (ℤ × ℤ)) - b‖ * 1 :=
          (norm_sub_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (by gcongr; exact norm_proj_le _))
            ((norm_mul_le _ _).trans (by gcongr; exact norm_proj_le _)))
      _ < ε := by linarith

/-! ### The shift -/

/-- The translation `(x, y) ↦ (x, y + 1)`. -/
def up : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.refl ℤ).prodCongr (Equiv.addRight 1)

theorem up_apply (x : ℤ × ℤ) : up x = (x.1, x.2 + 1) := rfl

/-- The shift in the direction of `y`. -/
noncomputable def shift : RoeZ := ⟨equivOp up, equivOp_mem (n := 1) fun x => near_plane.2 (by
  rw [up_apply]; push_cast; omega)⟩

/-- The column `x = -1`. -/
def column : Set (ℤ × ℤ) := {x | x.1 = -1}

open Classical in
/-- The one-sided shift on the column. -/
noncomputable def step (x : ℤ × ℤ) : ℤ × ℤ := if x.1 = -1 ∧ 0 ≤ x.2 then (x.1, x.2 + 1) else x

theorem step_injective : Function.Injective step := by
  intro x y h
  unfold step at h
  split_ifs at h with h1 h2 h2
  all_goals
    rw [Prod.ext_iff] at h ⊢
    omega

theorem step_ne (x : ℤ × ℤ) : step x ≠ (-1, 0) := by
  unfold step
  intro h
  split_ifs at h with h1
  all_goals
    rw [Prod.ext_iff] at h
    omega

/-- The cut of the shift on the column. -/
noncomputable def cutShift : RoeZ := 1 + (shift - 1) * projR column * projR upper

theorem cutShift_bas (x : ℤ × ℤ) : (cutShift : Op (ℤ × ℤ)) (bas x) = bas (step x) := by
  classical
  change bas x + (equivOp up - 1) (proj column (proj upper (bas x))) = _
  rw [proj_bas]
  by_cases h1 : 0 ≤ x.2
  · rw [ite_eq_left (show x ∈ upper from h1), proj_bas]
    by_cases h2 : x.1 = -1
    · rw [ite_eq_left (show x ∈ column from h2), step, ite_eq_left ⟨h2, h1⟩]
      change bas x + (equivOp up (bas x) - bas x) = _
      rw [equivOp_bas, up_apply]; abel
    · rw [ite_eq_right (show ¬ x ∈ column from h2), map_zero, add_zero, step,
        ite_eq_right fun h => h2 h.1]
  · rw [ite_eq_right (show ¬ x ∈ upper from h1), map_zero, map_zero, add_zero, step,
      ite_eq_right fun h => h1 h.2]

theorem coef_star_cutShift (x y : ℤ × ℤ) [Decidable (y = step x)] :
    coef (star (cutShift : Op (ℤ × ℤ))) x y = if y = step x then 1 else 0 := by
  classical
  rw [coef_star, coef, cutShift_bas, bas_apply]
  split_ifs <;> simp

theorem star_cutShift_mul : star (cutShift : Op (ℤ × ℤ)) * (cutShift : Op (ℤ × ℤ)) = 1 := by
  classical
  refine op_ext_bas fun y => ?_
  rw [mul_apply_eq_comp, cutShift_bas]
  ext x
  change coef _ x (step y) = (bas y : ℤ × ℤ → ℂ) x
  rw [coef_star_cutShift, bas_apply]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (step_injective h').symm]

theorem star_cutShift_bas : star (cutShift : Op (ℤ × ℤ)) (bas (-1, 0)) = 0 := by
  classical
  ext x
  change coef _ x (-1, 0) = 0
  rw [coef_star_cutShift, ite_eq_right fun h => step_ne x h.symm]

/-! ### The obstruction -/

theorem projR_column_mem : projR column ∈ I₁ ⊓ I₂ :=
  ⟨projR_mem_nearIdeal natLip_left (R := 1) fun x hx => by
      have : x.1 = -1 := hx
      omega,
    projR_mem_nearIdeal natLip_right (R := 0) fun x hx => by
      have : x.1 = -1 := hx
      omega⟩

/-- Elements of `I₁ ⊓ I₂ ⊓ K₀` are approximated by finite blocks of rows. -/
theorem exists_finset_near {k : RoeZ} (h1 : k ∈ I₁) (h2 : k ∈ I₂) (h3 : k ∈ K₀) :
    ∃ b : Finset (ℤ × ℤ),
      ‖(k : Op (ℤ × ℤ)) - proj (b : Set (ℤ × ℤ)) * (k : Op (ℤ × ℤ))‖ < 1 := by
  classical
  let ρ : Fin 3 → ℤ × ℤ → ℕ := ![fun x => (-x.1).toNat, fun x => x.1.toNat, fun x => x.2.natAbs]
  obtain ⟨R, hR⟩ := near_box ρ Finset.univ (x := (k : Op (ℤ × ℤ))) (fun i _ => by
    fin_cases i
    · exact mem_nearIdeal.1 h1
    · exact mem_nearIdeal.1 h2
    · exact mem_nearIdeal.1 h3) 1 one_pos
  let b : Finset (ℤ × ℤ) := Finset.Icc (-R : ℤ) R ×ˢ Finset.Icc (-R : ℤ) R
  have hb : boxSet ρ Finset.univ R = (b : Set (ℤ × ℤ)) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · intro h
      have q1 : (-x.1).toNat ≤ R := h 0 (Finset.mem_univ _)
      have q2 : x.1.toNat ≤ R := h 1 (Finset.mem_univ _)
      have q3 : x.2.natAbs ≤ R := h 2 (Finset.mem_univ _)
      omega
    · intro h i _
      fin_cases i
      · change (-x.1).toNat ≤ R; omega
      · change x.1.toNat ≤ R; omega
      · change x.2.natAbs ≤ R; omega
  have := hR R le_rfl
  rw [hb] at this
  exact ⟨b, this⟩

/-- No invertible element of `1 + I₁ ⊓ I₂` agrees with the one-sided shift modulo `K₀`. -/
theorem false_of_lift {g : RoeZ} (hg : IsUnit g) (h12 : g - 1 ∈ I₁ ⊓ I₂) (h3 : cutShift - g ∈ K₀) :
    False := by
  obtain ⟨⟨u, h, huh, hhu⟩, rfl⟩ := hg
  change u - 1 ∈ I₁ ⊓ I₂ at h12
  change cutShift - u ∈ K₀ at h3
  have hJ := isCIdeal_I₁.inf isCIdeal_I₂
  have h4 : cutShift - u ∈ I₁ ⊓ I₂ := by
    have e : cutShift - u = (shift - 1) * projR column * projR upper - (u - 1) := by
      rw [cutShift]; abel
    rw [e]
    exact sub_mem (hJ.mul_right _ (hJ.mul_left _ _ projR_column_mem)) h12
  set k := h * (cutShift - u) with hk
  have hk1 : 1 + k = h * cutShift := by rw [hk, mul_sub, hhu]; abel
  obtain ⟨b, hb⟩ := exists_finset_near (k := k) (isCIdeal_I₁.mul_left _ _ h4.1)
    (isCIdeal_I₂.mul_left _ _ h4.2) (isCIdeal_K₀.mul_left _ _ h3)
  have hk1' : (1 + (k : Op (ℤ × ℤ))) = (h : Op (ℤ × ℤ)) * (cutShift : Op (ℤ × ℤ)) :=
    congrArg Subtype.val hk1
  have huh' : (u : Op (ℤ × ℤ)) * (h : Op (ℤ × ℤ)) = 1 := congrArg Subtype.val huh
  have hleft : star (cutShift : Op (ℤ × ℤ)) * (u : Op (ℤ × ℤ)) * (1 + (k : Op (ℤ × ℤ))) = 1 := by
    rw [hk1', mul_assoc, ← mul_assoc (u : Op (ℤ × ℤ)), huh', one_mul, star_cutShift_mul]
  have hinj : Function.Injective (1 + (k : Op (ℤ × ℤ)) : Op (ℤ × ℤ)) := by
    intro v w hvw
    have := congrArg (star (cutShift : Op (ℤ × ℤ)) * (u : Op (ℤ × ℤ))) hvw
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, hleft] at this
  obtain ⟨v, hv⟩ := surjective_of_box b hb hinj ((h : Op (ℤ × ℤ)) (bas (-1, 0)))
  rw [hk1', mul_apply_eq_comp] at hv
  have huh2 : ∀ w, (u : Op (ℤ × ℤ)) ((h : Op (ℤ × ℤ)) w) = w := fun w => by
    rw [← mul_apply_eq_comp, huh']; rfl
  have h5 : (cutShift : Op (ℤ × ℤ)) v = bas (-1, 0) := by rw [← huh2 (bas (-1, 0)), ← hv, huh2]
  have h6 : v = 0 := by
    have : star (cutShift : Op (ℤ × ℤ)) ((cutShift : Op (ℤ × ℤ)) v) = v := by
      rw [← mul_apply_eq_comp, star_cutShift_mul]; rfl
    rw [← this, h5, star_cutShift_bas]
  have h7 : bas ((-1, 0) : ℤ × ℤ) = 0 := by rw [← h5, h6, map_zero]
  have h8 := norm_bas ((-1, 0) : ℤ × ℤ)
  rw [h7, norm_zero] at h8
  exact zero_ne_one h8

/-- **The shift on a column is not null-homotopic in `1 + I₁ ⊓ I₂`.** -/
theorem not_pnull_shift : ¬ PNull (I₁ ⊓ I₂) (1 + (shift - 1) * projR column) := by
  intro H
  obtain ⟨W, h1, h2, h3, h4⟩ := pnull_iff.1 H
  obtain ⟨B, _, π, hπ, hker, -⟩ := exists_quotient isCIdeal_K₀
  have hJ := isCIdeal_I₁.inf isCIdeal_I₂
  set Q : RoeZ := projR upper with hQ
  have hQQ : Q * Q = Q := by rw [hQ, projR_mul, Set.inter_self]
  have hmul : ∀ a b : RoeZ, π (1 + (a - 1) * Q) * π (1 + (b - 1) * Q) =
      π (1 + (a * b - 1) * Q) := fun a b => by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, hker]
    have e : (1 + (a - 1) * Q) * (1 + (b - 1) * Q) - (1 + (a * b - 1) * Q) =
        (a - 1) * (Q * (b - 1) - (b - 1) * Q) * Q + (a - 1) * (b - 1) * (Q * Q - Q) :=
      cut_mul_cut _ _ _
    rw [e, hQQ, sub_self, mul_zero, add_zero]
    exact isCIdeal_K₀.mul_right _ (isCIdeal_K₀.mul_left _ _ (commutator_mem _))
  have hnull : PNull (img π (I₁ ⊓ I₂)) (π cutShift) := by
    refine pnull_iff.2 ⟨⟨fun t => π (1 + (W t - 1) * Q), (continuous_starHom π).comp (by fun_prop)⟩,
      fun t => ?_, fun t => ?_, ?_, ?_⟩
    · obtain ⟨⟨a, a', e1, e2⟩, ha⟩ := h1 t
      replace ha : a = W t := ha
      change IsUnit (π (1 + (W t - 1) * Q))
      rw [← ha]
      refine ⟨⟨π (1 + (a - 1) * Q), π (1 + (a' - 1) * Q), ?_, ?_⟩, rfl⟩
      · rw [hmul, e1, sub_self, zero_mul, add_zero, map_one]
      · rw [hmul, e2, sub_self, zero_mul, add_zero, map_one]
    · refine mem_img.2 ⟨(W t - 1) * Q, hJ.mul_right _ (h2 t), ?_⟩
      change _ = π (1 + (W t - 1) * Q) - 1
      rw [map_add, map_one, add_sub_cancel_left]
    · change π (1 + (W 0 - 1) * Q) = 1
      rw [h3, sub_self, zero_mul, add_zero, map_one]
    · change π (1 + (W 1 - 1) * Q) = π cutShift
      rw [h4, add_sub_cancel_left, cutShift]
  obtain ⟨g, hg, hgπ, -, -⟩ := exists_bounded_lift hπ hJ hnull
    (R := 1 + ‖π cutShift‖ + ‖Ring.inverse (π cutShift)‖)
    (by linarith [norm_nonneg (π cutShift), norm_nonneg (Ring.inverse (π cutShift))])
    (by linarith [norm_nonneg (Ring.inverse (π cutShift))]) (by linarith [norm_nonneg (π cutShift)])
  exact false_of_lift hg.isUnit hg.mem ((hker _).1 (by rw [map_sub, hgπ, sub_self]))

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
