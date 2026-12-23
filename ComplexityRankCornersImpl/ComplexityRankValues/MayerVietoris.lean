module

public import ComplexityRankCornersImpl.ComplexityRankValues.Glue
public import ComplexityRankCornersImpl.ComplexityRankValues.Products

/-!
# The vanishing property passes through decompositions

If `A` decomposes over a class of algebras that have the vanishing property for `ι`, then `A` has
the vanishing property for loops with respect to `ι ⊕ ι`.
-/

@[expose] public section

open Topology Filter unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

universe u

variable {A : Type u} [CStarAlgebra A]

section Products

variable {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']

theorem prodSec_sub_one_mem {K : NonUnitalStarSubalgebra ℂ A} (hK : IsCIdeal K)
    {b : List C(Z, A)} {z : Z} (h : ∀ v ∈ b, v z ∈ K) : prodSec b z - 1 ∈ K := by
  induction b with
  | nil => rw [prodSec_nil, ContinuousMap.one_apply, sub_self]; exact zero_mem _
  | cons v b ih =>
    rw [prodSec_cons]
    refine hK.mul_sub_one ?_ (ih fun w hw => h w (List.mem_cons_of_mem _ hw))
    change 1 + v z - 1 ∈ K
    rw [add_sub_cancel_left]
    exact h v List.mem_cons_self

theorem prodSec_eq_one {b : List C(Z, A)} {z : Z} (h : ∀ v ∈ b, v z = 0) : prodSec b z = 1 := by
  induction b with
  | nil => rfl
  | cons v b ih =>
    rw [prodSec_cons]
    change (1 + v z) * prodSec b z = 1
    rw [h v List.mem_cons_self, add_zero, one_mul, ih fun w hw => h w (List.mem_cons_of_mem _ hw)]

theorem prodSec_map {T : C(Z, A) → C(Z', A)} {z : Z} {z' : Z'} (hT : ∀ v, T v z' = v z)
    (b : List C(Z, A)) : prodSec (b.map T) z' = prodSec b z := by
  rw [prodSec_apply, prodSec_apply, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun v _ => congrArg (1 + ·) (hT v))

/-- The straight path from `0` to the end point of a path. -/
noncomputable def ramp (v : C(I × Z, A)) : C(I × Z, A) :=
  ⟨fun p => ((p.1 : ℝ) : ℂ) • v (1, p.2), by fun_prop⟩

theorem ramp_apply (v : C(I × Z, A)) (p : I × Z) : ramp v p = ((p.1 : ℝ) : ℂ) • v (1, p.2) := rfl

theorem norm_ramp_le {v : C(I × Z, A)} {M : ℝ} (hv : ∀ p, ‖v p‖ ≤ M) (p : I × Z) :
    ‖ramp v p‖ ≤ M := by
  rw [ramp_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans (hv _)

/-- The straight path from `ramp v` to `v`. -/
noncomputable def interp (v : C(I × Z, A)) : C(I × (I × Z), A) :=
  ⟨fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) • ramp v p.2 + ((p.1 : ℝ) : ℂ) • v p.2, by fun_prop⟩

theorem interp_apply (v : C(I × Z, A)) (p : I × (I × Z)) :
    interp v p = ((1 - (p.1 : ℝ) : ℝ) : ℂ) • ramp v p.2 + ((p.1 : ℝ) : ℂ) • v p.2 := rfl

theorem norm_interp_le {v : C(I × Z, A)} {M : ℝ} (hv : ∀ p, ‖v p‖ ≤ M) (p : I × (I × Z)) :
    ‖interp v p‖ ≤ M := by
  have h0 := p.1.2.1
  have h1 := p.1.2.2
  rw [interp_apply]
  calc _ ≤ ‖((1 - (p.1 : ℝ) : ℝ) : ℂ) • ramp v p.2‖ + ‖((p.1 : ℝ) : ℂ) • v p.2‖ := norm_add_le _ _
    _ ≤ (1 - (p.1 : ℝ)) * M + p.1 * M := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
        gcongr
        exacts [norm_ramp_le hv _, hv _]
    _ = M := by ring

theorem null_of_ramp {N : Z → NonUnitalStarSubalgebra ℂ A} (hN : ∀ y, IsCIdeal (N y))
    {v : List C(I × Z, A)} (h0 : ∀ w ∈ v, ∀ y, w (0, y) = 0) (hn : Half v)
    (hm : ∀ w ∈ v, ∀ p, w p ∈ N p.2) (h1 : ∀ y, prodSec v (1, y) = 1)
    (hnull : Null (loopField N) (prodSec (v.map ramp))) : Null (loopField N) (prodSec v) := by
  have hF : ∀ p, IsCIdeal (loopField N p) := fun p =>
    (hN _).inf (isCIdeal_iInf fun _ => isCIdeal_bot)
  have hhalf : Half (v.map interp) := by
    intro x hx p
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact norm_interp_le (hn w hw) p
  refine Null.of_homotopic hF (prodSec (v.map interp)) ⟨hhalf.isUnit, fun p => ?_⟩
    (fun p => ?_) (fun p => ?_) hnull
  · obtain ⟨r, s, y⟩ := p
    refine mem_loopField.2 ⟨prodSec_sub_one_mem (hN y) fun x hx => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact add_mem (SMulMemClass.smul_mem _ (SMulMemClass.smul_mem _ (hm w hw (1, y))))
        (SMulMemClass.smul_mem _ (hm w hw (s, y)))
    · rintro (h | h)
      · have h : s = 0 := h
        subst h
        rw [sub_eq_zero]
        refine prodSec_eq_one fun x hx => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
        rw [interp_apply, ramp_apply]
        change _ • (((0 : I) : ℝ) : ℂ) • w (1, y) + _ • w (0, y) = 0
        rw [h0 w hw]; simp
      · have h : s = 1 := h
        subst h
        rw [sub_eq_zero, prodSec_map (T := interp) (z := (1, y)) (fun w => ?_) v, h1]
        rw [interp_apply, ramp_apply]
        change ((1 - (r : ℝ) : ℝ) : ℂ) • (((1 : I) : ℝ) : ℂ) • w (1, y) + ((r : ℝ) : ℂ) • w (1, y) =
          w (1, y)
        rw [Set.Icc.coe_one, Complex.ofReal_one, one_smul, ← add_smul, ← Complex.ofReal_add,
          sub_add_cancel, Complex.ofReal_one, one_smul]
  · rw [prodSec_apply, prodSec_apply, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun w _ => congrArg (1 + ·) ?_)
    rw [interp_apply]; simp
  · refine prodSec_map (fun w => ?_) v
    rw [interp_apply]; simp

end Products

/-- **The decomposition step.** -/
theorem loopGhost_of_decomposes {ι : Type} [Finite ι] {𝒞 : AlgClass.{u}}
    (h𝒞 : ∀ (C : Type u) [CStarAlgebra C], 𝒞 C → Ghost ι C) (hA : DecomposesOver 𝒞 A) :
    LoopGhost (ι ⊕ ι) A := by
  classical
  intro Y _ _ _ L J hL hJ z hz
  let J₁ : ι → NonUnitalStarSubalgebra ℂ A := fun a => J (.inl a)
  let J₂ : ι → NonUnitalStarSubalgebra ℂ A := fun a => J (.inr a)
  have hJ₁ : ∀ a, IsCIdeal (J₁ a) := fun a => hJ _
  have hJ₂ : ∀ a, IsCIdeal (J₂ a) := fun a => hJ _
  let M := cubeField J₁ (cubeField J₂ L)
  have hM : IsField M := (hL.cube hJ₂).cube hJ₁
  -- separate the two halves of the coordinates
  let e : C(I × ((ι → I) × ((ι → I) × Y)), (ι ⊕ ι → I) × (I × Y)) :=
    ⟨fun p => (Sum.elim p.2.1 p.2.2.1, (p.1, p.2.2.2)), by
      refine (continuous_pi fun i => ?_).prodMk (by fun_prop)
      rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop⟩
  let Z := z.comp e
  have hZm : ∀ s q, Z (s, q) - 1 ∈ M q ∧ (s = 0 ∨ s = 1 → Z (s, q) = 1) := by
    rintro s ⟨t₁, t₂, y⟩
    obtain ⟨m1, m2, m3⟩ := mem_cubeField.1 (hz.mem (e (s, (t₁, (t₂, y)))))
    obtain ⟨m4, m5⟩ := mem_loopField.1 m1
    exact ⟨mem_cubeField.2 ⟨mem_cubeField.2 ⟨m4, fun a ha => m2 (.inr a) ha,
      fun ⟨a, ha⟩ => m3 ⟨.inr a, ha⟩⟩, fun a ha => m2 (.inl a) ha, fun ⟨a, ha⟩ => m3 ⟨.inl a, ha⟩⟩,
      fun h => sub_eq_zero.1 (m5 h)⟩
  obtain ⟨v, hv, hvZ⟩ := exists_factorization Z (fun p => hz.unit _)
    (fun q => (hZm 0 q).2 (.inl rfl)) (η := 1 / 2) (by norm_num)
  have hvZ' : ∀ p, prodSec v p = Z p := fun p => by rw [prodSec_apply, hvZ]
  have hvm : ∀ w ∈ v, ∀ p, w p ∈ M p.2 := fun w hw p =>
    (hv w hw).2.2 p.2 _ (hM.ideal p.2) (fun t => (hZm t p.2).1) p.1
  have hvh : Half v := fun w hw p => ((hv w hw).1 p).le
  let en : C(I × ((ι → I) × ((ι → I) × Y)), A) → C((ι → I) × ((ι → I) × Y), A) := fun w =>
    w.comp ⟨fun q => (1, q), by fun_prop⟩
  let a := v.map en
  let b := v.map ramp
  have ha : Half a := by
    intro x hx p
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact hvh w hw (1, p)
  have hb : Half b := by
    intro x hx p
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact norm_ramp_le (hvh w hw) p
  have hbm : ∀ x ∈ b, ∀ p, x p ∈ M p.2 := by
    intro x hx p
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact SMulMemClass.smul_mem _ (hvm w hw (1, p.2))
  have hb0 : ∀ x ∈ b, ∀ q, x (0, q) = 0 := by
    intro x hx q
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [ramp_apply]; simp
  have hba : ∀ w q, ramp w (1, q) = en w q := fun w q => by
    rw [ramp_apply]
    change (((1 : I) : ℝ) : ℂ) • w (1, q) = w (1, q)
    simp
  have ha1 : ∀ q, prodSec a q = 1 := fun q => by
    rw [show prodSec a q = prodSec v (1, q) from prodSec_map (T := en) (fun _ => rfl) v, hvZ',
      (hZm 1 q).2 (.inr rfl)]
  have hbe : ∀ q, prodSec b (1, q) = 1 := fun q => by
    rw [← ha1 q, prodSec_apply, prodSec_apply, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun w _ => congrArg (1 + ·) (hba w q))
  have hce : ∀ h q, cutSec h b (1, q) = cutSec h a q := fun h q => by
    rw [cutSec, cutSec, prodSec_apply, prodSec_apply, List.map_map, List.map_map, List.map_map,
      List.map_map]
    exact congrArg List.prod (List.map_congr_left fun w _ =>
      congrArg (fun x => 1 + h * x) (hba w q))
  -- the constants
  let R : ℝ := 2 ^ v.length
  have hR1 : 1 ≤ R := one_le_pow₀ one_le_two
  let R₂ : ℝ := (4 * R + 8) * R ^ 2
  have hR₂1 : 1 ≤ R₂ := by
    have : 1 ≤ R ^ 2 := one_le_pow₀ hR1
    change 1 ≤ (4 * R + 8) * R ^ 2
    nlinarith
  let δ₂ : ℝ := 1 / (8 * R₂ ^ 2)
  have hδ₂0 : 0 < δ₂ := by positivity
  let δ : ℝ := δ₂ / (2 * R₂ + 2)
  have hδ0 : 0 < δ := by positivity
  have hδ₂ : δ₂ = δ * (2 * R₂ + 2) := by
    change δ₂ = δ₂ / (2 * R₂ + 2) * (2 * R₂ + 2)
    field_simp
  have hsmall : 2 * δ₂ * (2 * R₂ + 2 * δ₂) * R₂ < 1 := by
    have h1 : δ₂ * R₂ ^ 2 = 1 / 8 := by
      change 1 / (8 * R₂ ^ 2) * R₂ ^ 2 = 1 / 8
      field_simp
    have h2 : δ₂ ≤ 1 / 8 := by
      rw [← h1]
      exact le_mul_of_one_le_right hδ₂0.le (one_le_pow₀ hR₂1)
    have h3 : δ₂ * R₂ ≤ 1 / 8 := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hδ₂0.le
    calc _ = 4 * (δ₂ * R₂ ^ 2) + 4 * δ₂ * (δ₂ * R₂) := by ring
      _ ≤ 4 * (1 / 8) + 4 * (1 / 8) * (1 / 8) := by rw [h1]; gcongr
      _ < 1 := by norm_num
  -- a fine decomposition
  obtain ⟨S, T, U, h, H⟩ := (DecomposesOver.mono (𝒞' := fun C _ => Ghost ι C) h𝒞 hA).exists_family
  have HS := asym_left H
  have HT := asym_right H
  have HU := asym_inter H
  have hh : ∀ i, ‖h i‖ ≤ 1 := fun i => (H i).norm_le
  have hac : ∀ i, Half (a.map (lmul (h i))) := fun i => ha.lmul (hh i)
  have hbc : ∀ i, Half (b.map (lmul (h i))) := fun i => hb.lmul (hh i)
  have hacu : ∀ i q, IsUnit (cutSec (h i) a q) := fun i => (hac i).isUnit
  have hbcu : ∀ i q, IsUnit (cutSec (h i) b q) := fun i => (hbc i).isUnit
  have U1 : Abs atTop U fun i q => cutSec (h i) a q - 1 := by
    refine cast (congrArg _ (funext fun i => funext fun q => ?_)) (abs_cutSec_sub HU a)
    rw [ha1, sub_self, mul_zero, sub_zero]
  have U2 : Abs atTop U fun i q => Ring.inverse (cutSec (h i) a q) - 1 := by
    refine cast (congrArg _ (funext fun i => funext fun q => ?_)) (HU.inverse_cutSec_mul ha U1).neg
    rw [mul_sub, Ring.inverse_mul_cancel _ (hacu i q), mul_one, neg_sub]
  have S1 := abs_cutSec_sub_one HS b
  have S2 : Abs atTop S fun i q => Ring.inverse (cutSec (h i) b q) - 1 := by
    refine cast (congrArg _ (funext fun i => funext fun q => ?_)) (HS.inverse_cutSec_mul hb S1).neg
    rw [mul_sub, Ring.inverse_mul_cancel _ (hbcu i q), mul_one, neg_sub]
  have T0 := abs_prodSec_sub_cutSec HT b
  have T1 : Abs atTop T fun i q => Ring.inverse (cutSec (h i) b q) * prodSec b q - 1 := by
    refine cast (congrArg _ (funext fun i => funext fun q => ?_)) (HT.inverse_cutSec_mul hb T0)
    rw [mul_sub, Ring.inverse_mul_cancel _ (hbcu i q)]
  have T2 : Abs atTop T fun i q => invSec (prodSec b) hb.isUnit q * cutSec (h i) b q - 1 := by
    refine cast (congrArg _ (funext fun i => funext fun q => ?_))
      (T0.const_mul (invSec (prodSec b) hb.isUnit)).neg
    rw [mul_sub, invSec_mul, neg_sub]
  obtain ⟨i, ⟨u1, u2⟩, ⟨s1, s2⟩, ⟨t1, t2⟩, hball⟩ :=
    (((U1.asIn δ hδ0).and (U2.asIn δ hδ0)).and (((S1.asIn δ hδ0).and (S2.asIn δ hδ0)).and
      (((T1.asIn δ hδ0).and (T2.asIn δ hδ0)).and
        (family_ball H (K := 4 * R + 7) (by positivity) hδ0)))).exists
  let c := cutSec (h i) b
  have hcu : ∀ p, IsUnit (c p) := (hbc i).isUnit
  have hlen : ∀ {x : C(I × ((ι → I) × ((ι → I) × Y)), A)}
      {l : List C(I × ((ι → I) × ((ι → I) × Y)), A)},
      l.length = v.length → Half l → x = prodSec l → ∀ p, ‖x p‖ ≤ R ∧ ‖Ring.inverse (x p)‖ ≤ R := by
    rintro x l hl hhl rfl p
    have := hhl.norm_le p
    rwa [hl] at this
  have hbn := hlen (l := b) (by simp [b]) hb rfl
  have hcn := hlen (x := c) (l := b.map (lmul (h i))) (by simp [b]) (hbc i) rfl
  have hcm : ∀ p, c p - 1 ∈ M p.2 := fun p => prodSec_sub_one_mem (hM.ideal _) fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (hM.ideal _).mul_left _ _ (hbm w hw p)
  have hbm' : ∀ p, prodSec b p - 1 ∈ M p.2 := fun p =>
    prodSec_sub_one_mem (hM.ideal _) fun x hx => hbm x hx p
  have hglue := null_of_cover (H i).real_left (H i).real_right (H i).real_inter hL hJ₁ hJ₂
    c (invSec c hcu) (prodSec b) (invSec (prodSec b) hb.isUnit)
    (mul_invSec hcu) (invSec_mul hcu) (mul_invSec hb.isUnit) (invSec_mul hb.isUnit)
    hcm (fun p => (hM.ideal _).inverse_sub_one (hcu p) (hcm p))
    hbm' (fun p => (hM.ideal _).inverse_sub_one (hb.isUnit p) (hbm' p))
    (fun q => prodSec_eq_one fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      rw [lmul_apply, hb0 w hw, mul_zero])
    (fun q => prodSec_eq_one fun x hx => hb0 x hx q) hbe hR1 (fun p => (hcn p).1)
    (fun p => (hcn p).2) (fun p => (hbn p).1) (fun p => (hbn p).2) (R₂ := R₂) rfl hδ0 hδ₂ hsmall
    (fun q => by change ∃ e ∈ U i, ‖cutSec (h i) b (1, q) - 1 - e‖ < δ; rw [hce]; exact u1 q)
    (fun q => by
      change ∃ e ∈ U i, ‖Ring.inverse (cutSec (h i) b (1, q)) - 1 - e‖ < δ
      rw [hce]; exact u2 q)
    s1 s2 t1 t2 (fun e he hen => ⟨(hball e he hen).1, (hball e he hen).2.1⟩)
  -- restrict the factorization to the corner
  let N : Y → NonUnitalStarSubalgebra ℂ A := fun y => L y ⊓ ⨅ a, J a
  have hN : ∀ y, IsCIdeal (N y) := fun y => (hL.ideal y).inf (isCIdeal_iInf hJ)
  let r : C(I × Y, I × ((ι → I) × ((ι → I) × Y))) :=
    ⟨fun p => (p.1, (fun _ => 1, (fun _ => 1, p.2))), by fun_prop⟩
  let v' := v.map fun w => w.comp r
  have hcorner : corner z = prodSec v' := by
    ext p
    rw [show prodSec v' p = prodSec v (r p) from
      prodSec_map (T := fun w => w.comp r) (fun _ => rfl) v, hvZ']
    change z (fun _ => 1, p) = z (e (r p))
    congr 1
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with i | i <;> rfl
  have hMr : ∀ {x : A} {y : Y}, x ∈ M (fun _ => 1, (fun _ => 1, y)) → x ∈ N y := fun {x y} hx => by
    obtain ⟨h1, h2, -⟩ := mem_cubeField.1 hx
    obtain ⟨h3, h4, -⟩ := mem_cubeField.1 h1
    refine NonUnitalStarAlgebra.mem_inf.2 ⟨h3, mem_iInf'.2 fun a => ?_⟩
    rcases a with a | a
    exacts [h2 a rfl, h4 a rfl]
  have hramp : (prodSec b).comp r = prodSec (v'.map ramp) := by
    ext p
    change prodSec (v.map ramp) (r p) = _
    rw [prodSec_apply, prodSec_apply, List.map_map, List.map_map, List.map_map]
    rfl
  have hnull : Null (loopField N) (prodSec v') := by
    refine null_of_ramp hN (fun x hx y => ?_) (fun x hx p => ?_) (fun x hx p => ?_) (fun y => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact (hv w hw).2.1 _
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact hvh w hw _
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact hMr (hvm w hw (r p))
    · rw [show prodSec v' (1, y) = prodSec v (r (1, y)) from
        prodSec_map (T := fun w => w.comp r) (fun _ => rfl) v, hvZ']
      exact (hZm 1 _).2 (.inr rfl)
    · rw [← hramp]
      refine Null.mono (fun p x hx => ?_) hglue
      obtain ⟨h1, h2⟩ := NonUnitalStarAlgebra.mem_inf.1 hx
      obtain ⟨h3, h4⟩ := mem_loopField.1 h1
      obtain ⟨h5, h6⟩ := NonUnitalStarAlgebra.mem_inf.1 h3
      refine mem_loopField.2 ⟨NonUnitalStarAlgebra.mem_inf.2 ⟨h5, mem_iInf'.2 fun a => ?_⟩, h4⟩
      rcases a with a | a
      exacts [mem_iInf'.1 h6 a, mem_iInf'.1 h2 a]
  rw [hcorner]
  refine Null.mono (fun p x hx => ?_) hnull
  obtain ⟨h1, h2⟩ := mem_loopField.1 hx
  obtain ⟨h3, h4⟩ := NonUnitalStarAlgebra.mem_inf.1 h1
  exact NonUnitalStarAlgebra.mem_inf.2 ⟨mem_loopField.2 ⟨h3, h2⟩, h4⟩

end ComplexityRankCornersImpl.ComplexityRankValues
