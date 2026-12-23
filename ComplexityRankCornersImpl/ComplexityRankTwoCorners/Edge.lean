module

public import ComplexityRankCornersImpl.ComplexityRankValues.Steps
public import ComplexityRankCornersImpl.ComplexityRankValues.Lift
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Null-homotopic elements and the edge property

`PNull L u` says that `u` is joined to `1` in the invertible elements of `1 + L`. An algebra has the
*edge property* if for closed ideals `L`, `J` every `u ∈ 1 + J` with `PNull L u` satisfies
`PNull (L ⊓ J) u`. In terms of K-theory this is an unstabilized form of injectivity of `K₁(L ∩ J) → K₁(L)`.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

open ComplexityRankValues

universe u

variable {A : Type*} [CStarAlgebra A]

/-- `u` is joined to `1` in the invertible elements of `1 + L`. -/
def PNull (L : NonUnitalStarSubalgebra ℂ A) (u : A) : Prop :=
  Null (Y := Unit) (fun _ => L) (.const Unit u)

theorem pnull_iff {L : NonUnitalStarSubalgebra ℂ A} {u : A} :
    PNull L u ↔ ∃ W : C(I, A), (∀ t, IsUnit (W t)) ∧ (∀ t, W t - 1 ∈ L) ∧ W 0 = 1 ∧ W 1 = u := by
  constructor
  · rintro ⟨W, hW, h0, h1⟩
    exact ⟨W.comp ⟨fun t => (t, ()), by fun_prop⟩, fun t => hW.unit _, fun t => hW.mem (t, ()),
      h0 (), h1 ()⟩
  · rintro ⟨W, h1, h2, h3, h4⟩
    exact ⟨W.comp ⟨Prod.fst, by fun_prop⟩, ⟨fun p => h1 _, fun p => h2 _⟩, fun _ => h3, fun _ => h4⟩

variable {L J : NonUnitalStarSubalgebra ℂ A} {u v : A}

theorem PNull.isUnit (h : PNull L u) : IsUnit u := (Null.isUnitSection h).unit ()

theorem PNull.mem (h : PNull L u) : u - 1 ∈ L := (Null.isUnitSection h).mem ()

theorem PNull.mono (hLJ : L ≤ J) (h : PNull L u) : PNull J u := Null.mono (fun _ => hLJ) h

theorem PNull.mul (hL : IsCIdeal L) (hu : PNull L u) (hv : PNull L v) : PNull L (u * v) :=
  Null.mul (fun _ => hL) hu hv

/-- An element of `1 + L` close to a null-homotopic one is null-homotopic. -/
theorem PNull.of_near (hL : IsCIdeal L) (hu : IsUnit u) (hu1 : u - 1 ∈ L) (hv : PNull L v)
    (h : ‖v - u‖ * ‖Ring.inverse u‖ < 1) : PNull L u :=
  Null.of_near' (fun _ => hL) ⟨fun _ => hu, fun _ => hu1⟩ hv fun _ => h

/-- Null-homotopy is invariant under homotopy. -/
theorem PNull.of_homotopic (hL : IsCIdeal L) (H : C(I, A)) (hH : ∀ t, IsUnit (H t))
    (hH1 : ∀ t, H t - 1 ∈ L) (hv : PNull L (H 0)) : PNull L (H 1) :=
  Null.of_homotopic (fun _ => hL) (H.comp ⟨Prod.fst, by fun_prop⟩)
    ⟨fun p => hH _, fun p => hH1 _⟩ (fun _ => rfl) (fun _ => rfl) hv

theorem PNull.push {C : Type*} [CStarAlgebra C] {i : C →⋆ₙₐ[ℂ] A} {c : C}
    (h : PNull (pull i L) c) : PNull L (1 + i (c - 1)) := Null.push h

/-- A power of `1 + x` with small `x`. -/
theorem pnull_pow (hL : IsCIdeal L) {x : A} (hx : x ∈ L) (h : ‖x‖ < 1) (n : ℕ) :
    PNull L ((1 + x) ^ n) := by
  have h1 : PNull L (1 + x) := by
    refine pnull_iff.2 ⟨⟨fun t => 1 + ((t : ℝ) : ℂ) • x, by fun_prop⟩, fun t => ?_, fun t => ?_, ?_,
      ?_⟩
    · refine isUnit_one_add (lt_of_le_of_lt ?_ h)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    · change 1 + ((t : ℝ) : ℂ) • x - 1 ∈ L
      rw [add_sub_cancel_left]; exact SMulMemClass.smul_mem _ hx
    · change 1 + (((0 : I) : ℝ) : ℂ) • x = 1; simp
    · change 1 + (((1 : I) : ℝ) : ℂ) • x = 1 + x; simp
  induction n with
  | zero =>
    rw [pow_zero]
    exact pnull_iff.2 ⟨1, fun _ => isUnit_one, fun _ => by simp, rfl, rfl⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hL h1

/-- The edge property. -/
def Edge (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ L J : NonUnitalStarSubalgebra ℂ A, IsCIdeal L → IsCIdeal J → ∀ u : A, PNull L u → u - 1 ∈ J →
    PNull (L ⊓ J) u

/-! ### Locally finite-dimensional algebras -/

open Polynomial in
/-- An element of a finite-dimensional subalgebra has finite spectrum. -/
theorem finite_spectrum {F : NonUnitalStarSubalgebra ℂ A} [FiniteDimensional ℂ F] {f : A}
    (hf : f ∈ F) : (spectrum ℂ f).Finite := by
  let T : F →ₗ[ℂ] F := LinearMap.mulLeft ℂ (⟨f, hf⟩ : F)
  have hint : IsIntegral ℂ T := Algebra.IsIntegral.isIntegral T
  have key : ∀ q : ℂ[X], ((aeval T q ⟨f, hf⟩ : F) : A) = aeval f (q * X) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply, add_mul, map_add, ← hp, ← hq]; rfl
    | monomial n a =>
      have h1 : ∀ n, (((T ^ n) ⟨f, hf⟩ : F) : A) = f ^ (n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Module.End.mul_apply, pow_succ' f (n + 1), ← ih]; rfl
      rw [aeval_monomial, monomial_mul_X, aeval_monomial, Module.algebraMap_end_eq_smul_id,
        Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, ← h1, ← Algebra.smul_def]
      rfl
  have h0 : aeval f (minpoly ℂ T * X) = 0 := by rw [← key, minpoly.aeval]; rfl
  have hne : minpoly ℂ T * X ≠ 0 := mul_ne_zero (minpoly.ne_zero hint) X_ne_zero
  refine ((minpoly ℂ T * X).roots.toFinset.finite_toSet).subset fun z hz => ?_
  have h1 := spectrum.subset_polynomial_aeval f (minpoly ℂ T * X) ⟨z, hz, rfl⟩
  rw [h0] at h1
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    simp [spectrum.of_subsingleton] at hz
  rw [spectrum.zero_eq] at h1
  simpa [hne] using h1

/-- `1 + f` is joined to `1` if `f` has finite spectrum. -/
theorem pnull_of_finite_spectrum {f : A} (hf : f ∈ L) (hs : (spectrum ℂ f).Finite)
    (hu : IsUnit (1 + f)) : PNull L (1 + f) := by
  let B : Set ℂ := (fun z => -z⁻¹) '' spectrum ℂ f
  have hB : ∀ z ∉ B, IsUnit (1 + z • f) := by
    intro z hz
    by_cases h0 : z = 0
    · simp [h0]
    · have h1 : -z⁻¹ ∉ spectrum ℂ f := fun h => hz ⟨_, h, by simp⟩
      rw [spectrum.notMem_iff] at h1
      have e : 1 + z • f = (-z) • (algebraMap ℂ A (-z⁻¹) - f) := by
        rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, neg_mul_neg, mul_inv_cancel₀ h0,
          one_smul, neg_smul, sub_neg_eq_add]
      rw [e]
      exact h1.smul (Units.mk0 (-z) (neg_ne_zero.2 h0))
  have hB0 : (0 : ℂ) ∉ B \ {0, 1} := fun h => h.2 (by simp)
  have hB1 : (1 : ℂ) ∉ B \ {0, 1} := fun h => h.2 (by simp)
  have hpc : IsPathConnected ((B \ {0, 1})ᶜ : Set ℂ) :=
    Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
      ((hs.image _).subset Set.sdiff_subset).countable
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 0 hB0 1 hB1
  have hall : ∀ z ∉ B \ {0, 1}, IsUnit (1 + z • f) := fun z hz => by
    by_cases h : z ∈ ({0, 1} : Set ℂ)
    · rcases h with rfl | h
      · simp
      · rw [Set.mem_singleton_iff.1 h, one_smul]; exact hu
    · exact hB z fun h' => hz ⟨h', h⟩
  refine pnull_iff.2 ⟨⟨fun t => 1 + γ t • f, by fun_prop⟩, fun t => hall _ (hγ t), fun t => ?_, ?_,
    ?_⟩
  · change 1 + γ t • f - 1 ∈ L
    rw [add_sub_cancel_left]; exact SMulMemClass.smul_mem _ hf
  · change 1 + γ 0 • f = 1; simp
  · change 1 + γ 1 • f = 1 + f; simp

/-- In a locally finite-dimensional algebra all invertible elements of `1 + L` are joined to `1`. -/
theorem LocallyFD.pnull {A : Type u} [CStarAlgebra A] (hA : LocallyFD A)
    {L : NonUnitalStarSubalgebra ℂ A} (hL : IsCIdeal L) {u : A} (hu : IsUnit u) (hu1 : u - 1 ∈ L) :
    PNull L u := by
  let R := ‖Ring.inverse u‖ + 1
  have hR : 0 < R := by positivity
  let δ : ℝ := 1 / (4 * R)
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hF, h⟩ := hA {u - 1} δ hδ
  obtain ⟨f, hf, hfu⟩ := h (u - 1) (Finset.mem_singleton_self _)
  have hFc : IsClosed (F : Set A) := F.toSubmodule.closed_of_finiteDimensional
  let f' := f * cut f δ
  have hf' : f' ∈ F := mul_mem hf (cut_mem hFc hf hδ)
  have hfL : f' ∈ L := hL.mul_left _ _ (cut_mem_of_near hL (.id ℂ A) hu1 hδ hfu.le)
  have hff : ‖f - f'‖ ≤ δ := norm_sub_mul_cut_le f hδ
  have hn : ‖1 + f' - u‖ ≤ 2 * δ := by
    have e : 1 + f' - u = -((u - 1 - f) + (f - f')) := by abel
    rw [e, norm_neg]
    exact (norm_add_le _ _).trans (by linarith)
  have hlt : ‖1 + f' - u‖ * ‖Ring.inverse u‖ < 1 := by
    calc _ ≤ 2 * δ * R := by gcongr; exact (lt_add_one _).le
      _ = 1 / 2 := by simp only [δ]; field_simp; norm_num
      _ < 1 := by norm_num
  exact PNull.of_near hL hu hu1
    (pnull_of_finite_spectrum hfL (finite_spectrum hf') (isUnit_of_near hu hlt)) hlt

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
