module

public import ComplexityRankCornersImpl.ComplexityRankValues.Ideal
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotient C⋆-algebras

The quotient of a unital C⋆-algebra by a closed ideal is a C⋆-algebra.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {A : Type*} [CStarAlgebra A] {I : NonUnitalStarSubalgebra ℂ A}

/-- A closed ideal as an `Ideal`. -/
def IsCIdeal.toIdeal (hI : IsCIdeal I) : Ideal A where
  carrier := I
  add_mem' := add_mem
  zero_mem' := zero_mem I
  smul_mem' a x hx := hI.mul_left a x hx

/-- The quotient of a C⋆-algebra by a closed ideal. -/
def IsCIdeal.Quo (hI : IsCIdeal I) : Type _ := A ⧸ hI.toIdeal

namespace IsCIdeal.Quo

variable (hI : IsCIdeal I)

instance : hI.toIdeal.IsTwoSided := ⟨fun b ha => hI.mul_right b ha⟩

instance : IsClosed (hI.toIdeal : Set A) := hI.isClosed

noncomputable instance : Ring hI.Quo := inferInstanceAs (Ring (A ⧸ hI.toIdeal))

noncomputable instance : NormedAddCommGroup hI.Quo :=
  inferInstanceAs (NormedAddCommGroup (A ⧸ hI.toIdeal))

noncomputable instance : Algebra ℂ hI.Quo := inferInstanceAs (Algebra ℂ (A ⧸ hI.toIdeal))

instance : CompleteSpace hI.Quo := inferInstanceAs (CompleteSpace (A ⧸ hI.toIdeal))

/-- The quotient map. -/
def mk : A →ₐ[ℂ] hI.Quo := Ideal.Quotient.mkₐ ℂ hI.toIdeal

theorem mk_surjective : Function.Surjective (mk hI) := Ideal.Quotient.mk_surjective

theorem mk_eq_zero {a : A} : mk hI a = 0 ↔ a ∈ I := Ideal.Quotient.eq_zero_iff_mem

theorem mk_eq {a b : A} : mk hI a = mk hI b ↔ a - b ∈ I := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]

theorem norm_mk_le (a : A) : ‖mk hI a‖ ≤ ‖a‖ :=
  Submodule.Quotient.norm_mk_le hI.toIdeal a

theorem norm_mk_lt (q : hI.Quo) {ε : ℝ} (hε : 0 < ε) : ∃ a, mk hI a = q ∧ ‖a‖ < ‖q‖ + ε :=
  Submodule.Quotient.norm_mk_lt (S := hI.toIdeal) q hε

noncomputable instance : NormedRing hI.Quo where
  __ := (inferInstance : NormedAddCommGroup hI.Quo)
  __ := (inferInstance : Ring hI.Quo)
  norm_mul_le x y := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : Filter.Tendsto (fun δ : ℝ => (‖x‖ + δ) * (‖y‖ + δ)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (‖x‖ * ‖y‖)) := by
      have : Continuous fun δ : ℝ => (‖x‖ + δ) * (‖y‖ + δ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hδ0⟩ := ((hc.eventually_lt_const (lt_add_of_pos_right _ hε)).and
      self_mem_nhdsWithin).exists
    obtain ⟨a, rfl, ha⟩ := norm_mk_lt hI x hδ0
    obtain ⟨b, rfl, hb⟩ := norm_mk_lt hI y hδ0
    calc ‖mk hI a * mk hI b‖ = ‖mk hI (a * b)‖ := by rw [map_mul]
      _ ≤ ‖a‖ * ‖b‖ := (norm_mk_le hI _).trans (norm_mul_le _ _)
      _ ≤ (‖mk hI a‖ + δ) * (‖mk hI b‖ + δ) := by gcongr
      _ ≤ _ := hδ.le

noncomputable instance : NormedAlgebra ℂ hI.Quo where
  __ := (inferInstance : Algebra ℂ hI.Quo)
  norm_smul_le c x := by
    have := (Submodule.Quotient.normedSpace hI.toIdeal ℂ).norm_smul_le c x
    exact this

noncomputable instance : Star hI.Quo where
  star := Function.surjInv (mk_surjective hI) |> fun s q => mk hI (star (s q))

theorem star_mk (a : A) : star (mk hI a) = mk hI (star a) := by
  change mk hI (star (Function.surjInv (mk_surjective hI) (mk hI a))) = _
  rw [mk_eq, ← star_sub]
  exact star_mem ((mk_eq hI).1 (Function.surjInv_eq (mk_surjective hI) (mk hI a)))

noncomputable instance : StarRing hI.Quo where
  star_involutive q := by
    obtain ⟨a, rfl⟩ := mk_surjective hI q
    rw [star_mk, star_mk, star_star]
  star_mul p q := by
    obtain ⟨a, rfl⟩ := mk_surjective hI p
    obtain ⟨b, rfl⟩ := mk_surjective hI q
    rw [← map_mul, star_mk, star_mk, star_mk, star_mul, map_mul]
  star_add p q := by
    obtain ⟨a, rfl⟩ := mk_surjective hI p
    obtain ⟨b, rfl⟩ := mk_surjective hI q
    rw [← map_add, star_mk, star_mk, star_mk, star_add, map_add]

instance : StarModule ℂ hI.Quo where
  star_smul c q := by
    obtain ⟨a, rfl⟩ := mk_surjective hI q
    rw [← map_smul, star_mk, star_mk, star_smul, map_smul]

instance : CStarRing hI.Quo where
  norm_mul_self_le q := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, rfl⟩ := mk_surjective hI q
    obtain ⟨m, hm, hmn⟩ := norm_mk_lt hI (star (mk hI a) * mk hI a) (half_pos hε)
    have hi : star a * a - m ∈ I := by
      rw [← mk_eq, hm, star_mk, map_mul]
    set i := star a * a - m with hi'
    set e := cut i (ε / 2) with he
    have heI : e ∈ I := cut_mem hI.isClosed hi (half_pos hε)
    have hes : star (1 - e) = 1 - e := by
      rw [star_sub, star_one, (isSelfAdjoint_cut i _).star_eq]
    have hq : mk hI a = mk hI (a * (1 - e)) := by
      rw [mk_eq, mul_sub, mul_one, sub_sub_cancel]
      exact hI.mul_left a e heI
    have h1 := norm_one_sub_cut_le i (half_pos hε)
    have h2 := norm_sub_mul_cut_le i (half_pos hε)
    have e1 : star (a * (1 - e)) * (a * (1 - e)) = (1 - e) * m * (1 - e) +
        (1 - e) * (i - i * e) := by
      rw [star_mul, hes, hi']
      noncomm_ring
    calc ‖mk hI a‖ * ‖mk hI a‖ ≤ ‖a * (1 - e)‖ * ‖a * (1 - e)‖ := by
          rw [hq]; gcongr <;> exact norm_mk_le hI _
      _ = ‖(1 - e) * m * (1 - e) + (1 - e) * (i - i * e)‖ := by
          rw [← CStarRing.norm_star_mul_self, e1]
      _ ≤ 1 * ‖m‖ * 1 + 1 * (ε / 2) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_mul_le _ _).trans ?_
            gcongr
            refine (norm_mul_le _ _).trans ?_
            gcongr
          · refine (norm_mul_le _ _).trans ?_
            gcongr
      _ ≤ ‖star (mk hI a) * mk hI a‖ + ε := by linarith

noncomputable instance : CStarAlgebra hI.Quo where

/-- The quotient map as a `⋆`-homomorphism. -/
def mkStar : A →⋆ₐ[ℂ] hI.Quo := { mk hI with map_star' := fun a => (star_mk hI a).symm }

end IsCIdeal.Quo

/-- Existence of quotient C⋆-algebras. -/
theorem exists_quotient.{u} {A : Type u} [CStarAlgebra A] {I : NonUnitalStarSubalgebra ℂ A}
    (hI : IsCIdeal I) : ∃ (B : Type u) (_ : CStarAlgebra B) (π : A →⋆ₐ[ℂ] B),
      Function.Surjective π ∧ (∀ a, π a = 0 ↔ a ∈ I) ∧
      ∀ b, ∀ ε : ℝ, 0 < ε → ∃ a, π a = b ∧ ‖a‖ < ‖b‖ + ε :=
  ⟨hI.Quo, inferInstance, IsCIdeal.Quo.mkStar hI, IsCIdeal.Quo.mk_surjective hI,
    fun _ => IsCIdeal.Quo.mk_eq_zero hI, fun b _ hε => IsCIdeal.Quo.norm_mk_lt hI b hε⟩

end ComplexityRankCornersImpl.ComplexityRankValues
