module

public import ComplexityRankCornersImpl.ComplexityRankValues.Asymptotic
public import ComplexityRankCornersImpl.ComplexityRankValues.Definition
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Decompositions along a filter

We choose decompositions of `A` for all finite sets and all `ε = 1 / (n + 1)`, and show that they
satisfy the rules of the asymptotic calculus.
-/

@[expose] public section

open Topology Filter

namespace ComplexityRankCornersImpl.ComplexityRankValues

universe u

variable {A : Type u} [CStarAlgebra A]

/-- `S` is the image of an algebra in the class `𝒞`. -/
def Realized (𝒞 : AlgClass.{u}) (S : NonUnitalStarSubalgebra ℂ A) : Prop :=
  ∃ (C : Type u) (_ : CStarAlgebra C) (i : C →⋆ₙₐ[ℂ] A), 𝒞 C ∧ Function.Injective i ∧
    ∀ a, a ∈ S ↔ ∃ c, i c = a

/-- A decomposition of `A` with respect to `X` and `ε`, in terms of subalgebras of `A`. -/
structure Cover (𝒞 : AlgClass.{u}) (X : Finset A) (ε : ℝ) (S T U : NonUnitalStarSubalgebra ℂ A)
    (h : A) : Prop where
  real_left : Realized 𝒞 S
  real_right : Realized 𝒞 T
  real_inter : Realized 𝒞 U
  norm_le : ‖h‖ ≤ 1
  comm : ∀ x ∈ X, ‖h * x - x * h‖ < ε
  left : ∀ x ∈ X, ∃ c ∈ S, ‖h * x - c‖ < ε
  right : ∀ x ∈ X, ∃ c ∈ T, ‖(1 - h) * x - c‖ < ε
  inter : ∀ x ∈ X, ∃ c ∈ U, ‖h * (1 - h) * x - c‖ < ε
  inter_left : ∀ e ∈ U, ‖e‖ ≤ 1 → ∃ c ∈ S, ‖e - c‖ < ε
  inter_right : ∀ e ∈ U, ‖e‖ ≤ 1 → ∃ c ∈ T, ‖e - c‖ < ε
  inter_mul : ∀ e ∈ U, ‖e‖ ≤ 1 → ∃ c ∈ U, ‖h * e - c‖ < ε

theorem DecomposesOver.exists_cover {𝒞 : AlgClass.{u}} (hA : DecomposesOver 𝒞 A) (X : Finset A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S T U : NonUnitalStarSubalgebra ℂ A) (h : A), Cover 𝒞 X ε S T U h := by
  obtain ⟨C, D, E, _, _, _, i, j, k, h, ⟨hC, hD, hE⟩, ⟨hi, hj, hk⟩, -, hh, hX, hball, hmul⟩ :=
    hA X ε hε
  have hS : ∀ c, i c ∈ NonUnitalStarAlgHom.range i := fun c => ⟨c, rfl⟩
  have hT : ∀ c, j c ∈ NonUnitalStarAlgHom.range j := fun c => ⟨c, rfl⟩
  have hU : ∀ c, k c ∈ NonUnitalStarAlgHom.range k := fun c => ⟨c, rfl⟩
  refine ⟨NonUnitalStarAlgHom.range i, NonUnitalStarAlgHom.range j, NonUnitalStarAlgHom.range k, h,
    ⟨C, _, i, hC, hi, fun _ => Iff.rfl⟩, ⟨D, _, j, hD, hj, fun _ => Iff.rfl⟩,
    ⟨E, _, k, hE, hk, fun _ => Iff.rfl⟩, hh, fun x hx => (hX x hx).1, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, ⟨c, hc⟩, -, -⟩ := hX x hx
    exact ⟨_, hS c, hc⟩
  · obtain ⟨-, -, ⟨c, hc⟩, -⟩ := hX x hx
    exact ⟨_, hT c, hc⟩
  · obtain ⟨-, -, -, ⟨c, hc⟩⟩ := hX x hx
    exact ⟨_, hU c, hc⟩
  · rintro _ ⟨e, rfl⟩ he
    obtain ⟨⟨c, -, hc⟩, -⟩ := hball e (by rwa [← NonUnitalStarAlgHom.norm_map k hk])
    exact ⟨_, hS c, hc⟩
  · rintro _ ⟨e, rfl⟩ he
    obtain ⟨-, ⟨c, -, hc⟩⟩ := hball e (by rwa [← NonUnitalStarAlgHom.norm_map k hk])
    exact ⟨_, hT c, hc⟩
  · rintro _ ⟨e, rfl⟩ he
    obtain ⟨c, hc⟩ := hmul e (by rwa [← NonUnitalStarAlgHom.norm_map k hk])
    exact ⟨_, hU c, hc⟩

theorem DecomposesOver.exists_family {𝒞 : AlgClass.{u}} (hA : DecomposesOver 𝒞 A) :
    ∃ (S T U : Finset A × ℕ → NonUnitalStarSubalgebra ℂ A) (h : Finset A × ℕ → A),
      ∀ i, Cover 𝒞 i.1 (1 / ((i.2 : ℝ) + 1)) (S i) (T i) (U i) (h i) := by
  choose S T U h H using fun i : Finset A × ℕ =>
    hA.exists_cover i.1 (ε := 1 / ((i.2 : ℝ) + 1)) (by positivity)
  exact ⟨S, T, U, h, H⟩

omit [CStarAlgebra A] in
theorem eventually_mem (a : A) : ∀ᶠ i : Finset A × ℕ in atTop, a ∈ i.1 := by
  filter_upwards [eventually_ge_atTop (({a} : Finset A), 0)] with i hi
  exact hi.1 (Finset.mem_singleton_self a)

omit [CStarAlgebra A] in
theorem eventually_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i : Finset A × ℕ in atTop, 1 / ((i.2 : ℝ) + 1) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop ((∅ : Finset A), n)] with i hi
  refine lt_of_le_of_lt ?_ hn
  have : (n : ℝ) ≤ i.2 := by exact_mod_cast hi.2
  gcongr

theorem ball_scale {U S : NonUnitalStarSubalgebra ℂ A} {h : A} {ε : ℝ}
    (H : ∀ e ∈ U, ‖e‖ ≤ 1 → ∃ c ∈ S, ‖h * e - c‖ < ε) {K : ℝ} (hK : 0 < K) {e : A} (he : e ∈ U)
    (heK : ‖e‖ ≤ K) : ∃ c ∈ S, ‖h * e - c‖ < K * ε := by
  have hK0 : ((K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hKn : ‖((K : ℝ) : ℂ)‖ = K := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
  obtain ⟨c, hc, h1⟩ := H (((K : ℝ) : ℂ)⁻¹ • e) (SMulMemClass.smul_mem _ he) (by
    rw [norm_smul, norm_inv, hKn, inv_mul_le_iff₀ hK, mul_one]; exact heK)
  refine ⟨((K : ℝ) : ℂ) • c, SMulMemClass.smul_mem _ hc, ?_⟩
  have e1 : h * e - ((K : ℝ) : ℂ) • c = ((K : ℝ) : ℂ) • (h * (((K : ℝ) : ℂ)⁻¹ • e) - c) := by
    rw [smul_sub, mul_smul_comm, smul_inv_smul₀ hK0]
  rw [e1, norm_smul, hKn]
  gcongr

section Family

variable {𝒞 : AlgClass.{u}} {S T U : Finset A × ℕ → NonUnitalStarSubalgebra ℂ A}
  {h : Finset A × ℕ → A} (H : ∀ i, Cover 𝒞 i.1 (1 / ((i.2 : ℝ) + 1)) (S i) (T i) (U i) (h i))

include H

theorem family_comm (a : A) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop, ‖h i * a - a * h i‖ < δ := by
  filter_upwards [eventually_mem a, eventually_small hδ] with i h1 h2
  exact ((H i).comm a h1).trans h2

theorem family_left (a : A) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ c ∈ S i, ‖h i * a - c‖ < δ := by
  filter_upwards [eventually_mem a, eventually_small hδ] with i h1 h2
  obtain ⟨c, hc, h3⟩ := (H i).left a h1
  exact ⟨c, hc, h3.trans h2⟩

theorem family_right (a : A) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ c ∈ T i, ‖(1 - h i) * a - c‖ < δ := by
  filter_upwards [eventually_mem a, eventually_small hδ] with i h1 h2
  obtain ⟨c, hc, h3⟩ := (H i).right a h1
  exact ⟨c, hc, h3.trans h2⟩

theorem family_inter (a : A) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ c ∈ U i, ‖h i * (1 - h i) * a - c‖ < δ := by
  filter_upwards [eventually_mem a, eventually_small hδ] with i h1 h2
  obtain ⟨c, hc, h3⟩ := (H i).inter a h1
  exact ⟨c, hc, h3.trans h2⟩

/-- Bounded elements of the intersection are close to both subalgebras. -/
theorem family_ball {K : ℝ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ e ∈ U i, ‖e‖ ≤ K →
      (∃ c ∈ S i, ‖e - c‖ < δ) ∧ (∃ c ∈ T i, ‖e - c‖ < δ) ∧ ∃ c ∈ U i, ‖h i * e - c‖ < δ := by
  filter_upwards [eventually_small (A := A) (show 0 < δ / K by positivity)] with i hi e he heK
  have h1 : K * (1 / ((i.2 : ℝ) + 1)) < δ := by
    calc _ < K * (δ / K) := by gcongr
      _ = δ := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc, h2⟩ := ball_scale (h := 1) (S := S i)
      (by simpa only [one_mul] using (H i).inter_left) hK he heK
    exact ⟨c, hc, by rw [one_mul] at h2; exact h2.trans h1⟩
  · obtain ⟨c, hc, h2⟩ := ball_scale (h := 1) (S := T i)
      (by simpa only [one_mul] using (H i).inter_right) hK he heK
    exact ⟨c, hc, by rw [one_mul] at h2; exact h2.trans h1⟩
  · obtain ⟨c, hc, h2⟩ := ball_scale (H i).inter_mul hK he heK
    exact ⟨c, hc, h2.trans h1⟩

theorem norm_one_sub_le (i : Finset A × ℕ) : ‖1 - h i‖ ≤ 2 := by
  have h1' : ‖(1 : A)‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := (1 : A))
    simp only [star_one, mul_one] at h
    nlinarith [norm_nonneg (1 : A)]
  exact (norm_sub_le _ _).trans (by linarith [(H i).norm_le])

theorem asym_left : Asym atTop h S h where
  norm_le i := (H i).norm_le
  comm := family_comm H
  bdd i := (H i).norm_le.trans one_le_two
  gen := family_left H
  gcomm' := family_comm H
  mul Z F bF hF := by
    have h1 : AsIn (Z := Z) atTop S fun i _ => h i := fun δ hδ => by
      filter_upwards [family_left H 1 δ hδ] with i hi _
      simpa only [mul_one] using hi
    exact h1.mul hF ⟨1, zero_le_one, fun i _ => (H i).norm_le⟩ bF

theorem asym_right : Asym atTop h T fun i => 1 - h i where
  norm_le i := (H i).norm_le
  comm := family_comm H
  bdd := norm_one_sub_le H
  gen := family_right H
  gcomm' a δ hδ := by
    filter_upwards [family_comm H a δ hδ] with i hi
    have e : (1 - h i) * a - a * (1 - h i) = -(h i * a - a * h i) := by noncomm_ring
    rwa [e, norm_neg]
  mul Z F bF hF := by
    have h1 : AsIn (Z := Z) atTop T fun i _ => 1 - h i := fun δ hδ => by
      filter_upwards [family_right H 1 δ hδ] with i hi _
      simpa only [mul_one] using hi
    have h2 := hF.add (h1.mul hF ⟨2, zero_le_two, fun i _ => norm_one_sub_le H i⟩ bF).neg
    refine cast (congrArg _ (funext fun i => funext fun z => ?_)) h2
    noncomm_ring

theorem asym_inter : Asym atTop h U fun i => h i * (1 - h i) where
  norm_le i := (H i).norm_le
  comm := family_comm H
  bdd i := (norm_mul_le _ _).trans (by
    calc _ ≤ 1 * 2 := mul_le_mul (H i).norm_le (norm_one_sub_le H i) (norm_nonneg _) zero_le_one
      _ = 2 := one_mul _)
  gen := family_inter H
  gcomm' a δ hδ := by
    filter_upwards [family_comm H a (δ / 3) (by positivity)] with i hi
    have e : h i * (1 - h i) * a - a * (h i * (1 - h i)) =
        (h i * a - a * h i) * (1 - h i) - h i * (h i * a - a * h i) := by noncomm_ring
    rw [e]
    calc _ ≤ ‖h i * a - a * h i‖ * ‖1 - h i‖ + ‖h i‖ * ‖h i * a - a * h i‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖h i * a - a * h i‖ * 2 + 1 * ‖h i * a - a * h i‖ := by
          gcongr
          exacts [norm_one_sub_le H i, (H i).norm_le]
      _ < δ := by linarith
  mul Z F bF hF := by
    obtain ⟨M, hM, hMF⟩ := bF
    intro δ hδ
    filter_upwards [hF (min 1 (δ / 2)) (by positivity),
      family_ball H (show 0 < M + 1 by positivity) (half_pos hδ)] with i h1 h2 z
    obtain ⟨c, hc, h3⟩ := h1 z
    have hcn : ‖c‖ ≤ M + 1 := by
      have : c = F i z - (F i z - c) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add (hMF i z) (h3.le.trans (min_le_left _ _)))
    obtain ⟨-, -, d, hd, h4⟩ := h2 c hc hcn
    refine ⟨d, hd, ?_⟩
    have e : h i * F i z - d = h i * (F i z - c) + (h i * c - d) := by noncomm_ring
    rw [e]
    calc _ ≤ ‖h i‖ * ‖F i z - c‖ + ‖h i * c - d‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * ‖F i z - c‖ + ‖h i * c - d‖ := by gcongr; exact (H i).norm_le
      _ < 1 * (δ / 2) + δ / 2 := by gcongr; exact h3.trans_le (min_le_right _ _)
      _ = δ := by ring

end Family

end ComplexityRankCornersImpl.ComplexityRankValues
