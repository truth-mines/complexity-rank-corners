module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Split
public import ComplexityRankCornersImpl.ComplexityRankCorners.Approximation

/-!
# Hereditary subalgebras

The property `DecomposesOverFD` passes from `A` to `B` if there is an injective star homomorphism
`φ : B → A` with range `φ(1) A φ(1)`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- The property `DecomposesOverFD` passes to corners. Here `B` is identified with the corner
`φ(1) A φ(1)` by an injective star homomorphism `φ : B → A`. -/
theorem DecomposesOverFD.of_hereditary (φ : B →⋆ₙₐ[ℂ] A) (hφ : Function.Injective φ)
    (hr : ∀ a, φ 1 * a * φ 1 ∈ Set.range φ) (hA : DecomposesOverFD A) :
    DecomposesOverFD B := by
  classical
  intro X ε hε
  have hp : IsStarProjection (φ 1) :=
    ⟨by rw [IsIdempotentElem, ← map_mul, one_mul], by rw [isSelfAdjoint_iff, ← map_star, star_one]⟩
  have hpp : φ 1 * φ 1 = φ 1 := hp.isIdempotentElem.eq
  choose C D E h hCf hDf hEf hhE hhpos hhle hX hball using fun n : ℕ =>
    hA (insert (φ 1) (X.image φ)) (1 / ((n : ℝ) + 1)) (by positivity)
  let hs : SA A := ⟨h, fun n => by
    obtain ⟨k, hk⟩ := hhpos n
    rw [hk]; exact .star_mul_self k, hhle⟩
  have hEC : asympRing E ≤ asympRing C := asympRing_le fun n e he h1 => (hball n e he h1).1
  have hED : asympRing E ≤ asympRing D := asympRing_le fun n e he h1 => (hball n e he h1).2
  let Xq : Set (Q A) := {q | ∃ y ∈ insert (φ 1) (X.image φ), q = cls (const y)}
  have hXφ : ∀ y ∈ insert (φ 1) (X.image φ), φ 1 * y = y ∧ y * φ 1 = y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨hpp, hpp⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← map_mul, ← map_mul, one_mul, mul_one]
      exact ⟨rfl, rfl⟩
  obtain ⟨z₁, z₂, F, G, S⟩ := exists_split hEf hEC hED hs hhE hp (X := Xq)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul, cls_eq]
      exact squeeze_zero_norm (fun n => (hX n y hy).1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_mul]
      refine mem_asympRing_of_approx (r := 1) fun n => ?_
      obtain ⟨c, hc, h1⟩ := (hX n y hy).2.1
      exact ⟨c, hc, by rw [one_mul]; exact h1.le⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_one cls, ← map_sub, ← map_mul]
      refine mem_asympRing_of_approx (r := 1) fun n => ?_
      obtain ⟨c, hc, h1⟩ := (hX n y hy).2.2.1
      exact ⟨c, hc, by rw [one_mul]; exact h1.le⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_one cls, ← map_sub, ← map_mul, ← map_mul]
      refine mem_asympRing_of_approx (r := 1) fun n => ?_
      obtain ⟨c, hc, h1⟩ := (hX n y hy).2.2.2
      exact ⟨c, hc, by rw [one_mul]; exact h1.le⟩)
    ⟨_, Finset.mem_insert_self _ _, rfl⟩
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul]
      exact ⟨congrArg cls (Subtype.ext (funext fun _ => (hXφ y hy).1)),
        congrArg cls (Subtype.ext (funext fun _ => (hXφ y hy).2))⟩)
  set P : Q A := cls (const (φ 1)) with hP
  have hPP : P * P = P := by
    rw [hP, ← map_mul]; exact congrArg cls (Subtype.ext (funext fun _ => hpp))
  have hPsa : IsSA P := ⟨const (φ 1), fun _ => hp.isSelfAdjoint, rfl⟩
  -- exact projections
  obtain ⟨p₁, hp₁, hp₁c, h01, h10⟩ := exists_proj_below S.sa₁ S.idem₁ (g := const (φ 1))
    (fun _ => hp) S.left₁ S.right₁
  obtain ⟨p₂, hp₂, hp₂c, h12, h21⟩ := exists_proj_below S.sa₂ S.idem₂ (g := p₁) hp₁
    (by rw [hp₁c, S.mul₁₂]) (by rw [hp₁c, S.mul₂₁])
  simp only [const_apply] at h01 h10
  have h02 : ∀ n, φ 1 * p₂.1 n = p₂.1 n := fun n => by rw [← h12 n, ← mul_assoc, h01]
  have h20 : ∀ n, p₂.1 n * φ 1 = p₂.1 n := fun n => by rw [← h21 n, mul_assoc, h10]
  have h11 := fun n => (hp₁ n).isIdempotentElem.eq
  have h22 := fun n => (hp₂ n).isIdempotentElem.eq
  obtain ⟨eC, heC, heCc, heCm⟩ := exists_proj_mem S.sa₁ S.idem₁ hCf S.memC₁
  obtain ⟨eD, heD, heDc, heDm⟩ := exists_proj_mem (hPsa.sub S.sa₂)
    (S.idemD hPP) hDf S.memD₂
  obtain ⟨eE, heE, heEc, heEm⟩ := exists_proj_mem (S.sa₁.sub S.sa₂)
    S.idemE hEf S.memE
  have hq₁ : ∀ n, IsStarProjection ((const (φ 1) - p₁).1 n) := fun n =>
    (hp₁ n).sub_of_mul_eq_right hp (h01 n)
  have hq₂ : ∀ n, IsStarProjection ((const (φ 1) - p₂).1 n) := fun n =>
    (hp₂ n).sub_of_mul_eq_right hp (h02 n)
  have hq₃ : ∀ n, IsStarProjection ((p₁ - p₂).1 n) := fun n =>
    (hp₂ n).sub_of_mul_eq_right (hp₁ n) (h12 n)
  obtain ⟨uC, huC, huC1, relC⟩ := exists_conjs heC hp₁ (heCc.trans hp₁c.symm)
  obtain ⟨uD, huD, huD1, relD⟩ := exists_conjs heD hq₂ (by rw [heDc, map_sub, hp₂c])
  obtain ⟨uE, huE, huE1, relE⟩ := exists_conjs heE hq₃ (by rw [heEc, map_sub, hp₁c, hp₂c])
  let SC : ℕ → Set A := fun n =>
    cornerSet (C n) (eC.1 n) (uC.1 n) ((const (φ 1) - p₁).1 n) ((0 : BSeq A).1 n)
  let SD : ℕ → Set A := fun n =>
    cornerSet (D n) (eD.1 n) (uD.1 n) (p₂.1 n) ((0 : BSeq A).1 n)
  let SE : ℕ → Set A := fun n =>
    cornerSet (E n) (eE.1 n) (uE.1 n) (p₂.1 n) ((const (φ 1) - p₁).1 n)
  have ort : ∀ n, p₂.1 n * (const (φ 1) - p₁).1 n = 0 := fun n => by
    change p₂.1 n * (φ 1 - p₁.1 n) = 0
    rw [mul_sub, h20, h21, sub_self]
  have relE' : ∀ n, uE.1 n * eE.1 n * star (uE.1 n) = (p₁ - p₂).1 n →
      uE.1 n * eE.1 n * star (uE.1 n) * p₂.1 n = 0 ∧
      uE.1 n * eE.1 n * star (uE.1 n) * (const (φ 1) - p₁).1 n = 0 := fun n hn => by
    rw [hn]
    change (p₁.1 n - p₂.1 n) * p₂.1 n = 0 ∧ (p₁.1 n - p₂.1 n) * (φ 1 - p₁.1 n) = 0
    constructor
    · rw [sub_mul, h12, h22, sub_self]
    · rw [sub_mul, mul_sub, mul_sub, h10, h20, h11, h21, sub_self, sub_self, sub_self]
  -- the unit ball of `E'`
  let SE' : ℕ → Set A := fun n =>
    {y | y = 0 ∨ uE.1 n * eE.1 n * star (uE.1 n) = (p₁ - p₂).1 n ∧ y ∈ SE n}
  have form : ∀ a : BSeq A, (∀ n, a.1 n ∈ SE' n) → (∀ n, ‖a.1 n‖ ≤ 1) →
      ∃ q ∈ asympRing E, (z₁ - z₂) * q * (z₁ - z₂) = q ∧ ∃ (l m : ℕ → ℂ) (hl : ∀ n, ‖l n‖ ≤ 1)
        (hm : ∀ n, ‖m n‖ ≤ 1),
        cls a = q + cls (scal l hl) * z₂ + cls (scal m hm) * (P - z₁) := by
    intro a ha ha1
    have := exists_class_form (r := p₂) (s := const (φ 1) - p₁) heE heEm (fun n => (huE n).1) huE1
      hp₂ hq₁ ort ha1 fun n => (ha n).imp id fun h => ⟨(relE' n h.1).1, (relE' n h.1).2, h.2⟩
    rwa [heEc, map_sub, hp₁c, hp₂c] at this
  have one0 : ∀ n : ℕ, ‖(fun _ => (0 : ℂ) : ℕ → ℂ) n‖ ≤ 1 := by simp
  have ballC : ∀ᶠ n in atTop, ∀ e ∈ SE' n, ‖e‖ ≤ 1 → ∃ c ∈ SC n, ‖e - c‖ < ε := by
    refine eventually_forall_ball (S := SE') (T := SC) (fun n => Or.inl rfl) (fun a ha ha1 => ?_) hε
    obtain ⟨q, hq, hzq, l, m, hl, hm, h1⟩ := form a ha ha1
    have h2 := mem_corner (e := eC) (r := const (φ 1) - p₁) (s := 0) huC1
      (add_mem (hEC hq) (mul_mem (scal_mem hl C) S.memC₂)) hm one0
    rw [heCc, map_sub, hp₁c, map_zero, mul_zero, add_zero] at h2
    rw [S.compC hzq (scal_comm hl)] at h2
    rw [h1]
    exact h2
  have ballD : ∀ᶠ n in atTop, ∀ e ∈ SE' n, ‖e‖ ≤ 1 → ∃ c ∈ SD n, ‖e - c‖ < ε := by
    refine eventually_forall_ball (S := SE') (T := SD) (fun n => Or.inl rfl) (fun a ha ha1 => ?_) hε
    obtain ⟨q, hq, hzq, l, m, hl, hm, h1⟩ := form a ha ha1
    have h2 := mem_corner (e := eD) (r := p₂) (s := 0) huD1
      (add_mem (hED hq) (mul_mem (scal_mem hm D) S.memD₁)) hl one0
    rw [heDc, hp₂c, map_zero, mul_zero, add_zero] at h2
    rw [S.compD hPP hzq (scal_comm hm)] at h2
    rw [h1, add_right_comm]
    exact h2
  -- the new positive contraction
  obtain ⟨c, hcs, hc1, hcG⟩ := S.lift
  have hGE : G ∈ Asymp SE := by
    have h1 := mem_corner (e := eE) (r := p₂) (s := const (φ 1) - p₁) huE1 S.memF
      (l := fun _ => 1) (m := fun _ => 0) (by simp) one0
    have e0 : cls (scal (fun _ => 0) one0 : BSeq A) = 0 := by
      rw [← map_zero cls]
      exact congrArg cls (Subtype.ext (funext fun n => zero_smul ℂ (1 : A)))
    have e1 : cls (scal (fun _ => 1) (by simp) : BSeq A) = 1 := by
      rw [← map_one cls]
      exact congrArg cls (Subtype.ext (funext fun n => one_smul ℂ (1 : A)))
    rwa [e0, e1, zero_mul, one_mul, add_zero, heEc, hp₂c, S.GF] at h1
  obtain ⟨g₀, hg₀, hg₀G⟩ := hGE
  obtain ⟨g, hg1, hgg₀, hgt⟩ := exists_contraction hc1 (hg₀G.trans hcG.symm)
  have hgE : ∀ n, g.1 n ∈ SE n := fun n => by
    obtain ⟨t, ht⟩ := hgt n
    rw [ht]; exact cornerSet_smul (hg₀ n) t
  have hgG : cls g = G := hgg₀.trans hg₀G
  have hgG' : cls (adj g) = G := by
    rw [cls_adj (hgG.trans hcG.symm), ← hcG]
    exact congrArg cls (Subtype.ext (funext fun n => (hcs n).star_eq))
  have hhG : cls (adj g * g) = G * G := by rw [map_mul, hgG, hgG']
  have hmem : ∀ y ∈ X, cls (const (φ y)) ∈ Xq := fun y hy =>
    ⟨φ y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ hy), rfl⟩
  have hXP : ∀ y ∈ X, P * cls (const (φ y)) = cls (const (φ y)) ∧
      cls (const (φ y)) * P = cls (const (φ y)) := fun y hy => by
    have := hXφ (φ y) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ hy))
    rw [hP, ← map_mul, ← map_mul]
    exact ⟨congrArg cls (Subtype.ext (funext fun _ => this.1)),
      congrArg cls (Subtype.ext (funext fun _ => this.2))⟩
  have ev1 : ∀ᶠ n in atTop, ∀ y ∈ X, ‖(adj g * g).1 n * φ y - φ y * (adj g * g).1 n‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro y hy
    refine cls_eq_iff.1 (?_ : cls (adj g * g * const (φ y)) = cls (const (φ y) * (adj g * g))) ε hε
    rw [map_mul, map_mul (cls) (const (φ y)), hhG]
    exact S.comm _ (hmem y hy)
  have ev2 : ∀ᶠ n in atTop, ∀ y ∈ X, ∃ c ∈ SC n, ‖(adj g * g).1 n * φ y - c‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro y hy
    refine eventually_exists (a := adj g * g * const (φ y)) ?_ hε
    rw [map_mul, hhG]
    exact mem_corner' huC1 (S.C_mem _ (hmem y hy)) (by rw [heCc]; exact S.fixC (hmem y hy))
  have ev3 : ∀ᶠ n in atTop, ∀ y ∈ X, ∃ c ∈ SD n, ‖(φ 1 - (adj g * g).1 n) * φ y - c‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro y hy
    refine eventually_exists (a := (const (φ 1) - adj g * g) * const (φ y)) ?_ hε
    rw [map_mul, map_sub, hhG]
    exact mem_corner' huD1 (S.D_mem _ (hmem y hy))
      (by rw [heDc]; exact S.fixD hPP (hmem y hy) (hXP y hy))
  have ev4 : ∀ᶠ n in atTop, ∀ y ∈ X, ∃ c ∈ SE n,
      ‖(adj g * g).1 n * (φ 1 - (adj g * g).1 n) * φ y - c‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro y hy
    refine eventually_exists (a := adj g * g * (const (φ 1) - adj g * g) * const (φ y)) ?_ hε
    rw [map_mul, map_mul, map_sub, hhG]
    exact mem_corner' huE1 (S.E_mem _ (hmem y hy))
      (by rw [heEc]; exact S.fixE (hmem y hy) (hXP y hy))
  obtain ⟨n, bC, bD, v1, v2, v3, v4, rC, rD, rE⟩ := (ballC.and (ballD.and (ev1.and (ev2.and
    (ev3.and (ev4.and (relC.and (relD.and relE)))))))).exists
  have hCn := hCf n
  have hDn := hDf n
  have hEn := hEf n
  have z0 : IsStarProjection ((0 : BSeq A).1 n) := .zero A
  obtain ⟨TC, fC, -, hTC⟩ := exists_subalgebra φ hφ hr (C n) (r := (const (φ 1) - p₁).1 n)
    (s := (0 : BSeq A).1 n) (heC n) (heCm n) (huC n).1 (hq₁ n) z0 (mul_zero _)
    (by rw [rC]; change p₁.1 n * (φ 1 - p₁.1 n) = 0; rw [mul_sub, h10, h11, sub_self])
    (mul_zero _) (by rw [rC]; change p₁.1 n + (φ 1 - p₁.1 n) + 0 = φ 1; abel)
  obtain ⟨TD, fD, -, hTD⟩ := exists_subalgebra φ hφ hr (D n) (r := p₂.1 n)
    (s := (0 : BSeq A).1 n) (heD n) (heDm n) (huD n).1 (hp₂ n) z0 (mul_zero _)
    (by rw [rD]; change (φ 1 - p₂.1 n) * p₂.1 n = 0; rw [sub_mul, h02, h22, sub_self])
    (mul_zero _) (by rw [rD]; change φ 1 - p₂.1 n + p₂.1 n + 0 = φ 1; abel)
  obtain ⟨TE, fE, hTE', hTE⟩ := exists_subalgebra φ hφ hr (E n) (r := p₂.1 n)
    (s := (const (φ 1) - p₁).1 n) (heE n) (heEm n) (huE n).1 (hp₂ n) (hq₁ n) (ort n)
    (relE' n rE).1 (relE' n rE).2
    (by rw [rE]; change p₁.1 n - p₂.1 n + p₂.1 n + (φ 1 - p₁.1 n) = φ 1; abel)
  obtain ⟨k, hk, hkg⟩ := hTE _ (hgE n)
  have nφ : ∀ b : B, ‖b‖ = ‖φ b‖ := fun b => (NonUnitalStarAlgHom.norm_map φ hφ b).symm
  have hφh : φ (star k * k) = (adj g * g).1 n := by rw [map_mul, map_star, hkg]; rfl
  refine ⟨TC, TD, TE, star k * k, fC, fD, fE, mul_mem (star_mem hk) hk, ⟨k, rfl⟩, ?_, ?_, ?_⟩
  · have h1 : ‖k‖ ≤ 1 := by rw [nφ, hkg]; exact hg1 n
    exact norm_mul_le_one (by rwa [norm_star]) h1
  · intro y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [nφ, map_sub, map_mul, map_mul φ y, hφh]
      exact v1 y hy
    · obtain ⟨c, hc, h1⟩ := v2 y hy
      obtain ⟨b, hb, rfl⟩ := hTC c hc
      exact ⟨b, hb, by rw [nφ, map_sub, map_mul, hφh]; exact h1⟩
    · obtain ⟨c, hc, h1⟩ := v3 y hy
      obtain ⟨b, hb, rfl⟩ := hTD c hc
      exact ⟨b, hb, by rw [nφ, map_sub, map_mul, map_sub, hφh]; exact h1⟩
    · obtain ⟨c, hc, h1⟩ := v4 y hy
      obtain ⟨b, hb, rfl⟩ := hTE c hc
      exact ⟨b, hb, by rw [nφ, map_sub, map_mul, map_mul, map_sub, hφh]; exact h1⟩
  · intro e he he1
    have h1 : φ e ∈ SE' n := Or.inr ⟨rE, hTE' e he⟩
    rw [nφ] at he1
    constructor
    · obtain ⟨c, hc, h2⟩ := bC _ h1 he1
      obtain ⟨b, hb, rfl⟩ := hTC c hc
      exact ⟨b, hb, by rw [nφ, map_sub]; exact h2⟩
    · obtain ⟨c, hc, h2⟩ := bD _ h1 he1
      obtain ⟨b, hb, rfl⟩ := hTD c hc
      exact ⟨b, hb, by rw [nφ, map_sub]; exact h2⟩

end ComplexityRankCornersImpl.ComplexityRankCorners
