module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Definition

/-!
# Equivalence of the two forms of the definition

Let `u` be the unit of the finite-dimensional algebra `E₁` and `h` the almost central element. In
`Q A` the class of `(1 - u) h` is a projection. It is represented by projections `p ≤ 1 - u`, and
`E₁ + ℂ p + ℂ (1 - u - p)` is a finite-dimensional algebra that contains `1` and almost contains `h`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

/-- The algebra in the definition is enlarged by the projections `p` and `1 - u - p`. -/
theorem exists_enlarged {S : StarSubalgebra ℂ A} [FiniteDimensional ℂ S] {u p : A}
    (hu : IsStarProjection u) (huS : u ∈ S) (hp : IsStarProjection p) (h1 : (1 - u) * p = p) :
    ∃ T : StarSubalgebra ℂ A, FiniteDimensional ℂ T ∧
      ∀ y, y ∈ T ↔ y ∈ cornerSet S u 1 p (1 - u - p) := by
  have hup : u * p = 0 := by
    rw [← h1, ← mul_assoc, mul_sub, mul_one, hu.isIdempotentElem.eq, sub_self, zero_mul]
  have hpu : p * u = 0 := by
    have := congrArg star hup
    rwa [star_mul, hu.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq, star_zero] at this
  have hs : IsStarProjection (1 - u - p) := hp.sub_of_mul_eq_right hu.one_sub h1
  obtain ⟨T, hT, hT1, hT2⟩ := exists_subalgebra (NonUnitalStarAlgHom.id ℂ A) (fun _ _ h => h)
    (fun a => ⟨_, rfl⟩) S hu huS (u := 1) (by rw [star_one, one_mul]) hp hs
    (by rw [mul_sub, mul_sub, mul_one, hpu, hp.isIdempotentElem.eq, sub_zero, sub_self])
    (by rw [star_one, one_mul, mul_one, hup])
    (by rw [star_one, one_mul, mul_one, mul_sub, mul_sub, mul_one, hup, hu.isIdempotentElem.eq,
      sub_self, sub_zero])
    (by change 1 * u * star 1 + p + (1 - u - p) = 1; rw [star_one, one_mul, mul_one]; abel)
  refine ⟨T, hT, fun y => ⟨fun hy => hT1 y hy, fun hy => ?_⟩⟩
  obtain ⟨b, hb, rfl⟩ := hT2 y hy
  exact hb

theorem ComplexityRankLEOne.decomposesOverFD (hA : ComplexityRankLEOne A) :
    DecomposesOverFD A := by
  classical
  intro X ε hε
  choose C₁ D₁ E₁ u h fC fD fE hu huE hE hpos hle hX hball hhu using fun n : ℕ =>
    hA.exists_step (insert 1 X) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  choose SC fSC hSC _ using fun n => exists_unitization (C₁ n) (hS := fC n)
  choose SD fSD hSD _ using fun n => exists_unitization (D₁ n) (hS := fD n)
  choose SE fSE hSE hSE' using fun n => exists_unitization (E₁ n) (hS := fE n)
  let hs : SA A := ⟨h, fun n => by
    obtain ⟨k, hk⟩ := hpos n
    rw [hk]; exact .star_mul_self k, hle⟩
  set U : BSeq A := BSeq.of u 1 fun n => (hu n).norm_le with hU
  set H := cls hs.seq with hH
  set e := cls U with he
  have uu : ∀ n, u n * u n = u n := fun n => (hu n).isIdempotentElem.eq
  have ee : e * e = e := by
    rw [he, ← map_mul]; exact congrArg cls (Subtype.ext (funext uu))
  -- sequences in `E₁`
  have absorb : ∀ q ∈ Asymp fun n => (E₁ n : Set A), e * q = q ∧ q * e = q := by
    rintro _ ⟨a, ha, rfl⟩
    rw [he, ← map_mul, ← map_mul]
    exact ⟨congrArg cls (Subtype.ext (funext fun n => (hE n _ (ha n)).1)),
      congrArg cls (Subtype.ext (funext fun n => (hE n _ (ha n)).2))⟩
  have incC : ∀ q ∈ Asymp fun n => (E₁ n : Set A), q ∈ asympRing SC := by
    rintro _ ⟨a, ha, rfl⟩
    refine cls_mem_of_ball (S := fun n => (E₁ n : Set A)) (K := 1)
      (fun n x hx t => (E₁ n).smul_mem t hx) (fun n y hy hy1 => ?_) ha
    obtain ⟨c, hc, h1⟩ := (hball n y hy hy1).1
    exact ⟨c, hSC n c hc, by rw [one_mul]; exact h1⟩
  have incD : ∀ q ∈ Asymp fun n => (E₁ n : Set A), q ∈ asympRing SD := by
    rintro _ ⟨a, ha, rfl⟩
    refine cls_mem_of_ball (S := fun n => (E₁ n : Set A)) (K := 1)
      (fun n x hx t => (E₁ n).smul_mem t hx) (fun n y hy hy1 => ?_) ha
    obtain ⟨c, hc, h1⟩ := (hball n y hy hy1).2
    exact ⟨c, hSD n c hc, by rw [one_mul]; exact h1⟩
  have heE : e ∈ Asymp fun n => (E₁ n : Set A) := ⟨U, huE, rfl⟩
  have hHe : H * e ∈ Asymp fun n => (E₁ n : Set A) := by
    rw [hH, he, ← map_mul]
    exact mem_Asymp_of_approx (r := 1) fun n => by rw [one_mul]; exact hhu n
  -- the element `h` commutes with `u` asymptotically
  have hcomm : e * H = H * e := by
    have h1 : cls (U * (hs.seq * U)) = cls (hs.seq * U) := by
      rw [map_mul, map_mul]; exact (absorb _ hHe).1
    have h2 := cls_adj h1
    have h3 : adj (U * (hs.seq * U)) = U * hs.seq * U := Subtype.ext (funext fun n => by
      change star (u n * (h n * u n)) = u n * h n * u n
      rw [star_mul, star_mul, (hu n).isSelfAdjoint.star_eq, (hs.sa n).star_eq])
    have h4 : adj (hs.seq * U) = U * hs.seq := Subtype.ext (funext fun n => by
      change star (h n * u n) = u n * h n
      rw [star_mul, (hu n).isSelfAdjoint.star_eq, (hs.sa n).star_eq])
    rw [h3, h4, map_mul, map_mul] at h2
    rw [← h2, mul_assoc]
    exact (absorb _ hHe).1
  -- memberships
  have hxC : ∀ x ∈ insert 1 X, H * cls (const x) ∈ asympRing SC := fun x hx => by
    rw [hH, ← map_mul]
    refine mem_asympRing_of_approx (r := 1) fun n => ?_
    obtain ⟨c, hc, h1⟩ := (hX n x hx).2.1
    exact ⟨c, hSC n c hc, by rw [one_mul]; exact h1⟩
  have hxD : ∀ x ∈ insert 1 X, (1 - H) * cls (const x) ∈ asympRing SD := fun x hx => by
    rw [hH, ← map_one cls, ← map_sub, ← map_mul]
    refine mem_asympRing_of_approx (r := 1) fun n => ?_
    obtain ⟨c, hc, h1⟩ := (hX n x hx).2.2.1
    exact ⟨c, hSD n c hc, by rw [one_mul]; exact h1⟩
  have hxE : ∀ x ∈ insert 1 X, H * (1 - H) * cls (const x) ∈ Asymp fun n => (E₁ n : Set A) :=
    fun x hx => by
      rw [hH, ← map_one cls, ← map_sub, ← map_mul, ← map_mul]
      refine mem_Asymp_of_approx (r := 1) fun n => ?_
      obtain ⟨c, hc, h1⟩ := (hX n x hx).2.2.2
      exact ⟨c, hc, by rw [one_mul]; exact h1⟩
  have c1 : cls (const (1 : A)) = 1 := map_one cls
  have hHC : H ∈ asympRing SC := by
    simpa only [c1, mul_one] using hxC 1 (Finset.mem_insert_self _ _)
  have hHD : H ∈ asympRing SD := by
    have h1 := hxD 1 (Finset.mem_insert_self _ _)
    rw [c1, mul_one] at h1
    simpa using sub_mem (one_mem (asympRing SD)) h1
  -- the class of `(1 - u) h` is a projection
  have hz0 : (1 - e) * (H * (1 - H)) = 0 := by
    have h1 := (absorb _ (hxE 1 (Finset.mem_insert_self _ _))).1
    rw [c1, mul_one] at h1
    rw [sub_mul, one_mul, h1, sub_self]
  have h1e : (1 - e) * (1 - e) = 1 - e := by
    rw [sub_mul, mul_sub, mul_sub, ee]; simp
  have hcomm' : H * (1 - e) = (1 - e) * H := by
    rw [mul_sub, sub_mul, hcomm, mul_one, one_mul]
  have hz : (1 - e) * H * ((1 - e) * H) = (1 - e) * H := by
    rw [mul_sub H, mul_one, mul_sub, sub_eq_zero] at hz0
    calc _ = (1 - e) * (H * (1 - e)) * H := by simp only [mul_assoc]
      _ = (1 - e) * (1 - e) * (H * H) := by rw [hcomm']; simp only [mul_assoc]
      _ = _ := by rw [h1e, ← hz0]
  have hzsa : IsSA ((1 - e) * H) := by
    refine ⟨(1 - U) * hs.seq * (1 - U), fun n => ?_, ?_⟩
    · change star ((1 - u n) * h n * (1 - u n)) = (1 - u n) * h n * (1 - u n)
      rw [star_mul, star_mul, star_sub, star_one, (hu n).isSelfAdjoint.star_eq, (hs.sa n).star_eq,
        mul_assoc]
    · rw [map_mul, map_mul, map_sub, map_one, mul_assoc]
      change (1 - e) * (H * (1 - e)) = _
      rw [hcomm', ← mul_assoc, h1e]
  have hUc : cls (1 - U) = 1 - e := by rw [map_sub, map_one]
  obtain ⟨p, hp, hpc, hp1, -⟩ := exists_proj_below hzsa hz (g := 1 - U)
    (fun n => (hu n).one_sub) (by rw [hUc, ← mul_assoc, h1e])
    (by rw [hUc, mul_assoc, hcomm', ← mul_assoc, h1e])
  have hp1' : ∀ n, (1 - u n) * p.1 n = p.1 n := hp1
  choose T fT hT using fun n => (have := fSE n
    exists_enlarged (hu n) (hSE n _ (huE n)) (hp n) (hp1' n))
  have hET : ∀ n, ∀ a ∈ E₁ n, ∀ l : ℂ, a + l • p.1 n ∈ T n := fun n a ha l => by
    rw [hT]
    exact ⟨a, hSE n a ha, l, 0, by
      rw [(hE n a ha).1, (hE n a ha).2, star_one, one_mul, mul_one, zero_smul, add_zero]⟩
  have hET0 : ∀ q ∈ Asymp fun n => (E₁ n : Set A), q ∈ Asymp fun n => (T n : Set A) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, fun n => by simpa using hET n _ (ha n) 0, rfl⟩
  have hHT : H ∈ asympRing T := by
    obtain ⟨a, ha, hac⟩ := hHe
    refine ⟨a + p, fun n => by simpa using hET n _ (ha n) 1, ?_⟩
    rw [map_add, hac, hpc, sub_mul, one_mul, hcomm]; abel
  obtain ⟨g, hgT, hgpos, hg1, hgH⟩ := exists_positive fT hs hpos hHT
  -- the unit ball of `T`
  have form : ∀ a : BSeq A, (∀ n, a.1 n ∈ (T n : Set A)) → (∀ n, ‖a.1 n‖ ≤ 1) →
      ∃ q ∈ Asymp fun n => (E₁ n : Set A), ∃ (l m : ℕ → ℂ) (hl : ∀ n, ‖l n‖ ≤ 1)
        (hm : ∀ n, ‖m n‖ ≤ 1),
        cls a = q + cls (scal l hl) * ((1 - e) * H) +
          cls (scal m hm) * (1 - e - (1 - e) * H) := by
    intro a ha ha1
    have hup : ∀ n, u n * p.1 n = 0 := fun n => by
      rw [← hp1' n, ← mul_assoc, mul_sub, mul_one, uu, sub_self, zero_mul]
    have hpu : ∀ n, p.1 n * u n = 0 := fun n => by
      have := congrArg star (hup n)
      rwa [star_mul, (hu n).isSelfAdjoint.star_eq, (hp n).isSelfAdjoint.star_eq, star_zero] at this
    obtain ⟨q, ⟨x, hx, hxq⟩, hq, l, m, hl, hm, h1⟩ := exists_class_form (E := SE) (e := U) (u := 1)
      (r := p) (s := 1 - U - p) hu (fun n => hSE n _ (huE n))
      (fun n => by change star (1 : A) * 1 = 1; rw [star_one, one_mul]) (map_one cls) hp
      (fun n => (hp n).sub_of_mul_eq_right (hu n).one_sub (hp1' n))
      (fun n => by
        change p.1 n * (1 - u n - p.1 n) = 0
        rw [mul_sub, mul_sub, mul_one, hpu, (hp n).isIdempotentElem.eq, sub_zero, sub_self])
      ha1 fun n => Or.inr ⟨by
        change 1 * u n * star 1 * p.1 n = 0
        rw [star_one, one_mul, mul_one, hup], by
        change 1 * u n * star 1 * (1 - u n - p.1 n) = 0
        rw [star_one, one_mul, mul_one, mul_sub, mul_sub, mul_one, hup, uu, sub_self, sub_zero],
        (hT n _).1 (ha n)⟩
    refine ⟨q, ⟨U * x * U, fun n => ?_, by rw [map_mul, map_mul, hxq]; exact hq⟩, l, m, hl, hm, ?_⟩
    · obtain ⟨b, hb, t, ht⟩ := hSE' n _ (hx n)
      change u n * x.1 n * u n ∈ E₁ n
      rw [ht, mul_add, add_mul, (hE n b hb).1, (hE n b hb).2, mul_smul_comm, mul_one,
        smul_mul_assoc, uu]
      exact add_mem hb ((E₁ n).smul_mem t (huE n))
    · rw [h1, hpc, map_sub, hUc, hpc]
  have ball : ∀ S : ℕ → StarSubalgebra ℂ A, H ∈ asympRing S →
      (∀ q ∈ Asymp fun n => (E₁ n : Set A), q ∈ asympRing S) →
      ∀ᶠ n in atTop, ∀ y ∈ (T n : Set A), ‖y‖ ≤ 1 → ∃ c ∈ (S n : Set A), ‖y - c‖ < ε := by
    intro S hHS inc
    refine eventually_forall_ball (S := fun n => (T n : Set A)) (T := fun n => (S n : Set A))
      (fun n => zero_mem (T n)) (fun a ha ha1 => ?_) hε
    obtain ⟨q, hq, l, m, hl, hm, h1⟩ := form a ha ha1
    have h2 : (1 - e) * H ∈ asympRing S := mul_mem (sub_mem (one_mem _) (inc e heE)) hHS
    rw [h1]
    exact add_mem (add_mem (inc q hq) (mul_mem (scal_mem hl S) h2))
      (mul_mem (scal_mem hm S) (sub_mem (sub_mem (one_mem _) (inc e heE)) h2))
  have ev1 : ∀ᶠ n in atTop, ∀ x ∈ X, ‖g.1 n * x - x * g.1 n‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro x hx
    refine cls_eq_iff.1 (?_ : cls (g * const x) = cls (const x * g)) ε hε
    rw [map_mul, map_mul, hgH, ← map_mul, ← map_mul, cls_eq]
    exact squeeze_zero_norm (fun n => (hX n x (Finset.mem_insert_of_mem hx)).1)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ev2 : ∀ᶠ n in atTop, ∀ x ∈ X, ∃ c ∈ (SC n : Set A), ‖g.1 n * x - c‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro x hx
    refine eventually_exists (S := fun n => (SC n : Set A)) (a := g * const x) ?_ hε
    rw [map_mul, hgH]
    exact hxC x (Finset.mem_insert_of_mem hx)
  have ev3 : ∀ᶠ n in atTop, ∀ x ∈ X, ∃ c ∈ (SD n : Set A), ‖(1 - g.1 n) * x - c‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro x hx
    refine eventually_exists (S := fun n => (SD n : Set A)) (a := (1 - g) * const x) ?_ hε
    rw [map_mul, map_sub, map_one, hgH]
    exact hxD x (Finset.mem_insert_of_mem hx)
  have ev4 : ∀ᶠ n in atTop, ∀ x ∈ X, ∃ c ∈ (T n : Set A),
      ‖g.1 n * (1 - g.1 n) * x - c‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro x hx
    refine eventually_exists (S := fun n => (T n : Set A)) (a := g * (1 - g) * const x) ?_ hε
    rw [map_mul, map_mul, map_sub, map_one, hgH]
    exact hET0 _ (hxE x (Finset.mem_insert_of_mem hx))
  obtain ⟨n, bC, bD, v1, v2, v3, v4⟩ := ((ball SC hHC incC).and ((ball SD hHD incD).and
    (ev1.and (ev2.and (ev3.and ev4))))).exists
  exact ⟨SC n, SD n, T n, g.1 n, fSC n, fSD n, fT n, hgT n, hgpos n, hg1 n,
    fun x hx => ⟨v1 x hx, v2 x hx, v3 x hx, v4 x hx⟩, fun y hy hy1 => ⟨bC y hy hy1, bD y hy hy1⟩⟩

/-! ### The converse -/

theorem isLocallyFD_of_finiteDimensional (S : StarSubalgebra ℂ A) [hS : FiniteDimensional ℂ S] :
    IsLocallyFD S.toNonUnitalStarSubalgebra where
  isClosed := isClosed_of_finiteDimensional S
  exists_unit := ⟨1, one_mem S, fun a _ => ⟨one_mul a, mul_one a⟩⟩
  approx _ hX ε hε := ⟨_, le_rfl, hS, fun x hx => ⟨x, hX x hx, by simpa using hε⟩⟩

/-- An approximation of a contraction can be chosen to be a contraction. -/
theorem exists_contraction_near {S : StarSubalgebra ℂ A} {e c : A} (he : ‖e‖ ≤ 1) (hc : c ∈ S)
    {ε : ℝ} (h : ‖e - c‖ < ε / 2) : ∃ c' ∈ S, ‖c'‖ ≤ 1 ∧ ‖e - c'‖ < ε := by
  rcases le_or_gt ‖c‖ 1 with h1 | h1
  · exact ⟨c, hc, h1, by linarith [norm_nonneg (e - c)]⟩
  · have h0 : 0 < ‖c‖ := one_pos.trans h1
    refine ⟨((‖c‖⁻¹ : ℝ) : ℂ) • c, S.smul_mem hc _, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · have e1 : c - ((‖c‖⁻¹ : ℝ) : ℂ) • c = ((1 - ‖c‖⁻¹ : ℝ) : ℂ) • c := by
        push_cast; rw [sub_smul, one_smul]
      have e2 : ‖c - ((‖c‖⁻¹ : ℝ) : ℂ) • c‖ = ‖c‖ - 1 := by
        rw [e1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
          rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le), sub_mul, one_mul,
          inv_mul_cancel₀ h0.ne']
      have e3 := norm_sub_le_norm_sub_add_norm_sub e c (((‖c‖⁻¹ : ℝ) : ℂ) • c)
      have e4 := norm_sub_norm_le c e
      rw [norm_sub_rev c e] at e4
      linarith

theorem DecomposesOverFD.complexityRankLEOne (hA : DecomposesOverFD A) :
    ComplexityRankLEOne A := by
  intro X ε hε
  obtain ⟨C, D, E, h, fC, fD, fE, hhE, hpos, hle, hX, hball⟩ := hA X (ε / 2) (by positivity)
  refine ⟨C.toNonUnitalStarSubalgebra, D.toNonUnitalStarSubalgebra, E.toNonUnitalStarSubalgebra, h,
    isLocallyFD_of_finiteDimensional C, isLocallyFD_of_finiteDimensional D,
    isLocallyFD_of_finiteDimensional E, hpos, hle, fun x hx => ?_, fun e he he1 => ?_,
    fun e he _ => ⟨h * e, mul_mem hhE he, by simpa using hε⟩⟩
  · obtain ⟨h1, ⟨c, hc, h2⟩, ⟨d, hd, h3⟩, y, hy, h4⟩ := hX x hx
    exact ⟨by linarith, ⟨c, hc, by linarith⟩, ⟨d, hd, by linarith⟩, y, hy, by linarith⟩
  · obtain ⟨⟨c, hc, h1⟩, d, hd, h2⟩ := hball e he he1
    exact ⟨exists_contraction_near he1 hc h1, exists_contraction_near he1 hd h2⟩

/-- The two forms of the definition of complexity rank at most one are equivalent. -/
theorem complexityRankLEOne_iff : ComplexityRankLEOne A ↔ DecomposesOverFD A :=
  ⟨ComplexityRankLEOne.decomposesOverFD, DecomposesOverFD.complexityRankLEOne⟩

/-- Finite-dimensional C⋆-algebras have complexity rank at most one. -/
example [hA : FiniteDimensional ℂ A] : ComplexityRankLEOne A := by
  have ht : FiniteDimensional ℂ (⊤ : StarSubalgebra ℂ A) :=
    FiniteDimensional.finiteDimensional_submodule (⊤ : Submodule ℂ A)
  have h1 : ‖(1 : A)‖ ≤ 1 := (IsStarProjection.one A).norm_le
  refine complexityRankLEOne_iff.2 fun X ε hε => ⟨⊤, ⊤, ⊤, 1, ht, ht, ht, trivial, ⟨1, by simp⟩, h1,
    fun x _ => ⟨by simpa using hε, ⟨1 * x, trivial, by simpa using hε⟩,
      ⟨(1 - 1) * x, trivial, by simpa using hε⟩, 1 * (1 - 1) * x, trivial, by simpa using hε⟩,
    fun e _ _ => ⟨⟨e, trivial, by simpa using hε⟩, e, trivial, by simpa using hε⟩⟩

end ComplexityRankCornersImpl.ComplexityRankCorners
