module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Approximation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Two forms of the definition

Complexity rank at most one is equivalent to the form of the definition with finite-dimensional
C⋆-subalgebras containing the unit of `A`. This is part of Corollary 2.13 and Proposition 2.15 of
Jaime and Willett; the inclusions `E ⊆_ε C` and `E ⊆_ε D` stay approximate, so the perturbation
theorem of Christensen is not needed.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

/-! ### Finite-dimensional pieces of locally finite-dimensional algebras -/

/-- A finite-dimensional subalgebra with an element close to the unit `u` contains `u`. -/
theorem unit_mem {F : NonUnitalStarSubalgebra ℂ A} [FiniteDimensional ℂ F] {u y : A}
    (huu : u * u = u) (hu : ∀ a ∈ F, u * a = a) (hy : y ∈ F) (hyu : y * u = y) (h : ‖u - y‖ < 1) :
    u ∈ F := by
  have small : ∀ z : A, u * z = z → y * z = 0 → z = 0 := by
    intro z hz h0
    by_contra hne
    have h1 : ‖z‖ ≤ ‖u - y‖ * ‖z‖ := by
      calc ‖z‖ = ‖(u - y) * z‖ := by rw [sub_mul, hz, h0, sub_zero]
        _ ≤ _ := norm_mul_le _ _
    nlinarith [norm_pos_iff.2 hne]
  let L : F →ₗ[ℂ] F := LinearMap.mulLeft ℂ (⟨y, hy⟩ : F)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    exact Subtype.ext (small z (hu z z.2) (congrArg Subtype.val hz))
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨y, hy⟩
  have hv' : y * (v : A) = y := congrArg Subtype.val hv
  have h0 := small (v - u) (by rw [mul_sub, hu v v.2, huu]) (by rw [mul_sub, hv', hyu, sub_self])
  rw [← sub_eq_zero.1 h0]
  exact v.2

/-- Finitely many elements close to a locally finite-dimensional algebra are close to one of its
finite-dimensional subalgebras. -/
theorem IsLocallyFD.exists_near {S : NonUnitalStarSubalgebra ℂ A} (hS : IsLocallyFD S)
    {ι : Type*} (I : Finset ι) (f : ι → A) {ε δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i ∈ I, ∃ c ∈ S, ‖f i - c‖ < ε) :
    ∃ F ≤ S, FiniteDimensional ℂ F ∧ ∀ i ∈ I, ∃ c ∈ F, ‖f i - c‖ < ε + δ := by
  classical
  choose! c hc hfc using h
  obtain ⟨F, hFS, hF, h1⟩ := hS.approx (I.image c) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact hc i hi) δ hδ
  refine ⟨F, hFS, hF, fun i hi => ?_⟩
  obtain ⟨y, hy, h2⟩ := h1 _ (Finset.mem_image_of_mem c hi)
  exact ⟨y, hy, (norm_sub_le_norm_sub_add_norm_sub _ (c i) _).trans_lt
    (add_lt_add (hfc i hi) h2)⟩

/-- The unit ball of a finite-dimensional subalgebra has a finite net. -/
theorem exists_net (E : NonUnitalStarSubalgebra ℂ A) [hE : FiniteDimensional ℂ E] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : Finset A, (∀ x ∈ N, x ∈ E ∧ ‖x‖ ≤ 1) ∧ ∀ e ∈ E, ‖e‖ ≤ 1 → ∃ x ∈ N, ‖e - x‖ < ε := by
  classical
  have : FiniteDimensional ℂ E.toSubmodule := hE
  have : ProperSpace E.toSubmodule := FiniteDimensional.proper ℂ _
  obtain ⟨t, ht, htf, hcov⟩ := (isCompact_closedBall (0 : E.toSubmodule) 1).finite_cover_balls hε
  refine ⟨htf.toFinset.image Subtype.val, fun x hx => ?_, fun e he he1 => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have := ht (htf.mem_toFinset.1 hy)
    rw [mem_closedBall_zero_iff] at this
    exact ⟨y.2, this⟩
  · have h1 : (⟨e, he⟩ : E.toSubmodule) ∈ Metric.closedBall (0 : E.toSubmodule) 1 := by
      rw [mem_closedBall_zero_iff]; exact he1
    obtain ⟨y, hy, h2⟩ := Set.mem_iUnion₂.1 (hcov h1)
    rw [mem_ball_iff_norm] at h2
    exact ⟨y, Finset.mem_image_of_mem _ (htf.mem_toFinset.2 hy), h2⟩

/-- A finite-dimensional subalgebra `F` of `S` close to finitely many elements and to the unit ball
of a finite-dimensional algebra `E`. -/
theorem IsLocallyFD.exists_near_ball {S E : NonUnitalStarSubalgebra ℂ A} (hS : IsLocallyFD S)
    [FiniteDimensional ℂ E] (X : Finset A) (f : A → A) {ε : ℝ} (hε : 0 < ε)
    (hX : ∀ x ∈ X, ∃ c ∈ S, ‖f x - c‖ < ε) (hE : ∀ e ∈ E, ‖e‖ ≤ 1 → ∃ c ∈ S, ‖e - c‖ < ε) :
    ∃ F : NonUnitalStarSubalgebra ℂ A, FiniteDimensional ℂ F ∧
      (∀ x ∈ X, ∃ c ∈ F, ‖f x - c‖ ≤ 3 * ε) ∧ ∀ e ∈ E, ‖e‖ ≤ 1 → ∃ c ∈ F, ‖e - c‖ ≤ 3 * ε := by
  classical
  obtain ⟨N, hN, hNe⟩ := exists_net E hε
  obtain ⟨F, -, hF, h1⟩ := hS.exists_near (X.image f ∪ N) id hε (by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact hX y hy
    · exact hE x (hN x hx).1 (hN x hx).2)
  refine ⟨F, hF, fun x hx => ?_, fun e he he1 => ?_⟩
  · obtain ⟨c, hc, h2⟩ := h1 (f x) (Finset.mem_union_left _ (Finset.mem_image_of_mem f hx))
    exact ⟨c, hc, by simp only [id] at h2; linarith⟩
  · obtain ⟨x, hx, h2⟩ := hNe e he he1
    obtain ⟨c, hc, h3⟩ := h1 x (Finset.mem_union_right _ hx)
    refine ⟨c, hc, (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_⟩
    simp only [id] at h3
    linarith

/-- The algebra `S + ℂ 1`. -/
theorem exists_unitization (S : NonUnitalStarSubalgebra ℂ A) [hS : FiniteDimensional ℂ S] :
    ∃ T : StarSubalgebra ℂ A, FiniteDimensional ℂ T ∧ (∀ a ∈ S, a ∈ T) ∧
      ∀ y ∈ T, ∃ a ∈ S, ∃ m : ℂ, y = a + m • (1 : A) := by
  let T : StarSubalgebra ℂ A :=
    { carrier := {y | ∃ a ∈ S, ∃ m : ℂ, y = a + m • (1 : A)}
      mul_mem' := by
        rintro _ _ ⟨a, ha, l, rfl⟩ ⟨b, hb, m, rfl⟩
        refine ⟨a * b + m • a + l • b, add_mem (add_mem (mul_mem ha hb) (S.smul_mem m ha))
          (S.smul_mem l hb), m * l, ?_⟩
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
          smul_smul]
        abel
      add_mem' := by
        rintro _ _ ⟨a, ha, l, rfl⟩ ⟨b, hb, m, rfl⟩
        exact ⟨a + b, add_mem ha hb, l + m, by rw [add_smul]; abel⟩
      algebraMap_mem' := fun c => ⟨0, zero_mem _, c, by rw [zero_add, Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by
        rintro _ ⟨a, ha, l, rfl⟩
        exact ⟨star a, star_mem ha, star l, by rw [star_add, star_smul, star_one]⟩ }
  refine ⟨T, ?_, fun a ha => ⟨a, ha, 0, by simp⟩, fun y hy => hy⟩
  have h1 : FiniteDimensional ℂ S.toSubmodule := hS
  have h2 : FiniteDimensional ℂ (S.toSubmodule ⊔ Submodule.span ℂ {(1 : A)} : Submodule ℂ A) :=
    inferInstance
  have h3 : Subalgebra.toSubmodule T.toSubalgebra ≤ S.toSubmodule ⊔ Submodule.span ℂ {(1 : A)} := by
    rintro _ ⟨a, ha, l, rfl⟩
    exact Submodule.add_mem_sup ha (Submodule.smul_mem _ l (Submodule.mem_span_singleton_self 1))
  exact Submodule.finiteDimensional_of_le h3

/-! ### One step -/

theorem ComplexityRankLEOne.exists_step (hA : ComplexityRankLEOne A) (X : Finset A) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (C D E : NonUnitalStarSubalgebra ℂ A) (u h : A),
      FiniteDimensional ℂ C ∧ FiniteDimensional ℂ D ∧ FiniteDimensional ℂ E ∧
      IsStarProjection u ∧ u ∈ E ∧ (∀ a ∈ E, u * a = a ∧ a * u = a) ∧
      (∃ k : A, h = star k * k) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ ≤ ε ∧ (∃ c ∈ C, ‖h * x - c‖ ≤ ε) ∧
        (∃ d ∈ D, ‖(1 - h) * x - d‖ ≤ ε) ∧ ∃ e ∈ E, ‖h * (1 - h) * x - e‖ ≤ ε) ∧
      (∀ e ∈ E, ‖e‖ ≤ 1 → (∃ c ∈ C, ‖e - c‖ ≤ ε) ∧ ∃ d ∈ D, ‖e - d‖ ≤ ε) ∧
      ∃ e ∈ E, ‖h * u - e‖ ≤ ε := by
  classical
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨C, D, E, h, hC, hD, hE, hpos, hle, hX, hball, hhE⟩ := hA X (ε / 3) h3
  obtain ⟨u, huE, hu⟩ := hE.exists_unit
  have hus : star u = u := by
    have h1 : u * star u = star u := (hu _ (star_mem huE)).1
    have h2 := congrArg star h1
    rwa [star_mul, star_star, h1] at h2
  have hup : IsStarProjection u := ⟨(hu u huE).1, hus⟩
  obtain ⟨E₁, hE₁E, fE, hE₁⟩ := hE.exists_near
    (X.image (fun x => h * (1 - h) * x) ∪ {h * u, u}) id h3 (ε := ε / 3) (by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with ⟨x, hx, rfl⟩ | rfl | rfl
      · exact (hX x hx).2.2.2
      · exact hhE u huE hup.norm_le
      · exact ⟨y, huE, by simpa using h3⟩)
  have huE₁ : u ∈ E₁ := by
    obtain ⟨y, hy, h1⟩ := hE₁ u (by simp)
    simp only [id] at h1
    exact unit_mem (hu u huE).1 (fun a ha => (hu a (hE₁E ha)).1) hy (hu y (hE₁E hy)).2
      (by linarith)
  obtain ⟨C₁, fC, hC₁, hC₁'⟩ := hC.exists_near_ball (E := E₁) X (fun x => h * x) h3
    (fun x hx => (hX x hx).2.1) fun e he he1 => by
      obtain ⟨c, hc, -, h1⟩ := (hball e (hE₁E he) he1).1
      exact ⟨c, hc, h1⟩
  obtain ⟨D₁, fD, hD₁, hD₁'⟩ := hD.exists_near_ball (E := E₁) X (fun x => (1 - h) * x) h3
    (fun x hx => (hX x hx).2.2.1) fun e he he1 => by
      obtain ⟨c, hc, -, h1⟩ := (hball e (hE₁E he) he1).2
      exact ⟨c, hc, h1⟩
  have e3 : 3 * (ε / 3) = ε := by ring
  rw [e3] at hC₁ hC₁' hD₁ hD₁'
  refine ⟨C₁, D₁, E₁, u, h, fC, fD, fE, hup, huE₁, fun a ha => hu a (hE₁E ha), hpos, hle,
    fun x hx => ⟨by linarith [(hX x hx).1], hC₁ x hx, hD₁ x hx, ?_⟩,
    fun e he he1 => ⟨hC₁' e he he1, hD₁' e he he1⟩, ?_⟩
  · obtain ⟨e, he, h1⟩ := hE₁ (h * (1 - h) * x)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    exact ⟨e, he, by simp only [id] at h1; linarith⟩
  · obtain ⟨e, he, h1⟩ := hE₁ (h * u) (by simp)
    exact ⟨e, he, by simp only [id] at h1; linarith⟩

/-! ### Positive contractions in subalgebras -/

/-- A class of positive contractions that is in `asympRing T` is represented by positive contractions
in `T n`. -/
theorem exists_positive {T : ℕ → StarSubalgebra ℂ A} (hT : ∀ n, FiniteDimensional ℂ (T n))
    (h : SA A) (hpos : ∀ n, ∃ k : A, h.val n = star k * k) (hm : cls h.seq ∈ asympRing T) :
    ∃ g : BSeq A, (∀ n, g.1 n ∈ T n) ∧ (∀ n, ∃ k : A, g.1 n = star k * k) ∧ (∀ n, ‖g.1 n‖ ≤ 1) ∧
      cls g = cls h.seq := by
  obtain ⟨a, haT, hah⟩ := hm
  obtain ⟨b, hb1, hba, hbt⟩ := exists_contraction h.le hah
  have hbT : ∀ n, b.1 n ∈ T n := fun n => by
    obtain ⟨t, ht⟩ := hbt n
    rw [ht]; exact (T n).smul_mem (haT n) t
  let c : SA A := ⟨fun n => (1 / 2 : ℂ) • (b.1 n + star (b.1 n)), fun n => by
      rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm (star _)]; simp,
    fun n => by
      rw [norm_smul]
      have := norm_add_le (b.1 n) (star (b.1 n))
      rw [norm_star] at this
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h2]
      linarith [hb1 n]⟩
  have hcT : ∀ n, c.val n ∈ T n := fun n =>
    (T n).smul_mem (add_mem (hbT n) (star_mem (hbT n))) _
  have hc : cls c.seq = cls h.seq := by
    have h1 : cls (adj b) = cls h.seq := by
      rw [cls_adj (hba.trans hah)]
      exact congrArg cls (Subtype.ext (funext fun n => (h.sa n).star_eq))
    have h2 : c.seq = (1 / 2 : ℂ) • (b + adj b) := rfl
    rw [h2, map_smul, map_add, h1, hba, hah, ← two_smul ℂ, smul_smul]
    norm_num
  let f : C(ℝ, ℝ) := ⟨fun t => min √t 1, by fun_prop⟩
  have hf0 : ∀ t, 0 ≤ f t := fun t => le_min (Real.sqrt_nonneg t) zero_le_one
  have hf1 : ∀ t, ‖f t‖ ≤ 1 := fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]; exact min_le_right _ _
  have hfsa : ∀ n, star ((c.fc f).1 n) = (c.fc f).1 n := fun n => cfc_predicate f (c.val n)
  have hfn : ∀ n, ‖(c.fc f).1 n‖ ≤ 1 := fun n => norm_cfc_le zero_le_one fun t _ => hf1 t
  refine ⟨c.fc f * c.fc f, fun n => ?_, fun n => ⟨(c.fc f).1 n, ?_⟩, fun n =>
    norm_mul_le_one (hfn n) (hfn n), ?_⟩
  · have := isClosed_of_finiteDimensional (T n)
    have h1 : cfc f (c.val n) ∈ T n := cfc_mem (𝕜' := ℂ) (s := T n) f (hcT n)
    exact mul_mem h1 h1
  · rw [hfsa]; rfl
  · have h1 : c.hom (f * f) = h.hom (f * f) := by
      have := SA.intertwine c h (x := 1) (by rw [mul_one, one_mul, hc]) (f * f)
      rwa [mul_one, one_mul] at this
    have h2 : cls (c.fc f * c.fc f) = c.hom (f * f) := by rw [map_mul, map_mul]; rfl
    rw [h2, h1, ← SA.hom_id]
    refine congrArg cls (Subtype.ext (funext fun n => cfc_congr fun t ht => ?_))
    have ht1 : t ≤ 1 := (norm_le_one_of_mem_spectrum (h.le n) ht).2
    have ht0 : 0 ≤ t := by
      obtain ⟨k, hk⟩ := hpos n
      rw [hk] at ht
      exact spectrum_star_mul_self_nonneg t ht
    change min √t 1 * min √t 1 = t
    rw [min_eq_left (Real.sqrt_le_one.2 ht1), Real.mul_self_sqrt ht0]

end ComplexityRankCornersImpl.ComplexityRankCorners
