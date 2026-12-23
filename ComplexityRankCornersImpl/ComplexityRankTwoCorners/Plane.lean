module

public import ComplexityRankCornersImpl.ComplexityRankValues.BoxIdeal
public import ComplexityRankCornersImpl.ComplexityRankValues.RoeLocal
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Int.Interval

/-!
# The uniform Roe algebra of `ℤ²`

The uniform Roe algebra of `ℤ²` has complexity rank at most two. We also define the operators that
permute the basis and the projections onto subsets as elements of this algebra.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

open ComplexityRankValues

/-- The maximum metric on `ℤ²`. -/
instance : Coarse (ℤ × ℤ) where
  near n x y := (x.1 ≤ y.1 + n ∧ y.1 ≤ x.1 + n) ∧ x.2 ≤ y.2 + n ∧ y.2 ≤ x.2 + n
  refl n x := by omega
  symm h := by omega
  mono hmn _ _ h := by omega
  trans h h' := by push_cast; omega

theorem near_plane {n : ℕ} {x y : ℤ × ℤ} : Near n x y ↔
    (x.1 ≤ y.1 + n ∧ y.1 ≤ x.1 + n) ∧ x.2 ≤ y.2 + n ∧ y.2 ≤ x.2 + n := Iff.rfl

instance : BoundedGeometry (ℤ × ℤ) where
  card n := (2 * n + 1) * (2 * n + 1)
  sparse n := by
    have key : ∀ x : ℤ × ℤ, ∃ s : Finset (ℤ × ℤ),
        s.card ≤ (2 * n + 1) * (2 * n + 1) ∧ ∀ y, Near n x y → y ∈ s := by
      intro x
      refine ⟨Finset.Icc (x.1 - n) (x.1 + n) ×ˢ Finset.Icc (x.2 - n) (x.2 + n), ?_, fun y hy => ?_⟩
      · rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
        exact Nat.mul_le_mul (by omega) (by omega)
      · have := near_plane.1 hy
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        omega
    refine ⟨key, fun y => ?_⟩
    obtain ⟨s, hs, h⟩ := key y
    exact ⟨s, hs, fun x hx => h x hx.symm⟩

/-- The uniform Roe algebra of `ℤ²`. -/
noncomputable abbrev RoeZ := ↥(roe (⊤ : Setoid (ℤ × ℤ)))

/-- The uniform Roe algebra of `ℤ²` has complexity rank at most two. -/
theorem rankLE_roeZ : RankLE 2 RoeZ := by
  refine rankLE_roe_of_bounded (ι := Bool) (f := fun b x => cond b x.1 x.2)
    (fun b n x y h => ?_) (fun s hs => ?_) Finset.univ ⊤ fun b hb => absurd (Finset.mem_univ b) hb
  · have := near_plane.1 h
    cases b
    · exact this.2.1
    · exact this.1.1
  · obtain ⟨m, hm⟩ := hs true
    obtain ⟨n, hn⟩ := hs false
    refine ⟨m + n, fun x y h => near_plane.2 ?_⟩
    have h1 : x.1 ≤ y.1 + m := hm x y h
    have h2 : y.1 ≤ x.1 + m := hm y x (s.symm h)
    have h3 : x.2 ≤ y.2 + n := hn x y h
    have h4 : y.2 ≤ x.2 + n := hn y x (s.symm h)
    push_cast
    omega

/-! ### Permutation operators -/

section Perm

variable {Γ : Type}

theorem exists_equivOp (r : Γ ≃ Γ) : ∃ w : Op Γ, ∀ y, w (bas y) = bas (r y) := by
  classical
  obtain ⟨w, hw, -⟩ := exists_op (N := 1) (R := fun x y => x = r y)
    ⟨fun x => ⟨{r.symm x}, by simp, fun y h => by simp [h]⟩,
      fun y => ⟨{r y}, by simp, fun x h => by simp [h]⟩⟩ zero_le_one
    (fun x y => if x = r y then (1 : ℂ) else 0) (fun x y => by split_ifs <;> simp)
    fun x y h => ite_eq_right h
  refine ⟨w, fun y => ?_⟩
  ext x
  change coef w x y = _
  rw [hw, bas_apply]

/-- The unitary operator that permutes the basis by `r`. -/
noncomputable def equivOp (r : Γ ≃ Γ) : Op Γ := (exists_equivOp r).choose

theorem equivOp_bas (r : Γ ≃ Γ) (y : Γ) : equivOp r (bas y) = bas (r y) :=
  (exists_equivOp r).choose_spec y

theorem equivOp_mul (r r' : Γ ≃ Γ) : equivOp r * equivOp r' = equivOp (r'.trans r) :=
  op_ext_bas fun y => by
    rw [mul_apply_eq_comp, equivOp_bas, equivOp_bas, equivOp_bas, Equiv.trans_apply]

theorem equivOp_refl : equivOp (Equiv.refl Γ) = 1 :=
  op_ext_bas fun y => by rw [equivOp_bas]; rfl

theorem star_equivOp (r : Γ ≃ Γ) : star (equivOp r) = equivOp r.symm := by
  classical
  refine op_ext fun x y => ?_
  rw [coef_star, coef, coef, equivOp_bas, equivOp_bas, bas_apply, bas_apply]
  by_cases h : y = r x
  · rw [ite_eq_left h, ite_eq_left (by rw [h, Equiv.symm_apply_apply]), map_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [h', Equiv.apply_symm_apply]), map_zero]

theorem equivOp_proj (r : Γ ≃ Γ) {S T : Set Γ} (h : ∀ x, r x ∈ T ↔ x ∈ S) :
    equivOp r * proj S = proj T * equivOp r := by
  classical
  refine op_ext_bas fun y => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, equivOp_bas, proj_bas, proj_bas]
  by_cases hy : y ∈ S
  · rw [ite_eq_left hy, ite_eq_left ((h y).2 hy), equivOp_bas]
  · rw [ite_eq_right hy, ite_eq_right fun h' => hy ((h y).1 h'), map_zero]

theorem equivOp_mem [Coarse Γ] {r : Γ ≃ Γ} {n : ℕ} (hn : ∀ x, Near n (r x) x) :
    equivOp r ∈ roe (⊤ : Setoid Γ) := by
  classical
  refine roeAlg_le _ ⟨n, fun x y h => ⟨trivial, ?_⟩⟩
  rw [coef, equivOp_bas, bas_apply] at h
  have hxy : x = r y := by
    by_contra h'
    exact h (by simp [h'])
  rw [hxy]
  exact hn y

/-- The projection onto `ℓ²(S)` in the Roe algebra. -/
noncomputable def projR [Coarse Γ] (S : Set Γ) : ↥(roe (⊤ : Setoid Γ)) :=
  ⟨proj S, roeAlg_le _ (proj_mem _ _)⟩

variable [Coarse Γ]

theorem projR_mul (S T : Set Γ) : projR S * projR T = projR (S ∩ T) := Subtype.ext (proj_mul _ _)

theorem star_projR (S : Set Γ) : star (projR S) = projR S := Subtype.ext (star_proj _)

theorem projR_empty : projR (∅ : Set Γ) = 0 := by
  classical
  refine Subtype.ext (op_ext_bas fun y => ?_)
  change proj ∅ (bas y) = 0
  rw [proj_bas, ite_eq_right (Set.notMem_empty y)]

theorem projR_mem_nearIdeal {ρ : Γ → ℕ} (hρ : NatLip ρ) {S : Set Γ} {R : ℕ}
    (h : ∀ x ∈ S, ρ x ≤ R) : projR S ∈ nearIdeal ρ hρ := by
  refine mem_nearIdeal.2 fun ε hε => ⟨R, proj S, ?_⟩
  obtain ⟨h1, h2⟩ := proj_mul_of_subset (show S ⊆ strip ρ R from h)
  refine ⟨h1, h2, ?_⟩
  change ‖proj S - proj S‖ < ε
  rw [sub_self, norm_zero]; exact hε

end Perm

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
