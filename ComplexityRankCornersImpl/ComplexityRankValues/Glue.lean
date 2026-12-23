module

public import ComplexityRankCornersImpl.ComplexityRankValues.Cover
public import ComplexityRankCornersImpl.ComplexityRankValues.Steps

/-!
# The gluing argument for one decomposition

Here a single, sufficiently fine, decomposition of `A` is fixed. If its three subalgebras have the
vanishing property for `ι`, then certain loops in `A` are null-homotopic.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

universe u

variable {A : Type u} [CStarAlgebra A] {ι : Type} [Finite ι]
  {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

theorem near_loopField {C : Type u} [CStarAlgebra C] {i : C →⋆ₙₐ[ℂ] A} {Z : Type}
    {K : Z → NonUnitalStarSubalgebra ℂ A} (hK : ∀ q, IsCIdeal (K q)) {f : I × Z → A} {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ p, f p - 1 ∈ K p.2) (hn : ∀ p, ∃ c, ‖f p - 1 - i c‖ < δ)
    (h0 : ∀ q, f (0, q) = 1) (h1 : ∀ q, ‖f (1, q) - 1‖ < 2 * δ) (p : I × Z) :
    ∃ c, i c ∈ loopField K p ∧ ‖f p - 1 - i c‖ < 2 * δ := by
  obtain ⟨s, q⟩ := p
  by_cases hs0 : s = 0
  · subst hs0
    exact ⟨0, by rw [map_zero]; exact zero_mem _, by rw [h0, map_zero]; simpa using hδ⟩
  by_cases hs1 : s = 1
  · subst hs1
    exact ⟨0, by rw [map_zero]; exact zero_mem _, by rw [map_zero, sub_zero]; exact h1 q⟩
  obtain ⟨c, hc, hc'⟩ := exists_near_ideal (hK q) (h (s, q)) hδ (hn (s, q))
  exact ⟨c, mem_loopField.2 ⟨hc, fun h => (h.elim hs0 hs1).elim⟩, hc'⟩

/-- **The gluing argument.** -/
theorem null_of_cover {S T U : NonUnitalStarSubalgebra ℂ A}
    (hS : Realized (fun C _ => Ghost ι C) S) (hT : Realized (fun C _ => Ghost ι C) T)
    (hU : Realized (fun C _ => Ghost ι C) U)
    {L : Y → NonUnitalStarSubalgebra ℂ A} (hL : IsField L)
    {J₁ J₂ : ι → NonUnitalStarSubalgebra ℂ A} (hJ₁ : ∀ a, IsCIdeal (J₁ a))
    (hJ₂ : ∀ a, IsCIdeal (J₂ a))
    (c c' w w' : C(I × ((ι → I) × ((ι → I) × Y)), A))
    (hc1 : ∀ p, c p * c' p = 1) (hc2 : ∀ p, c' p * c p = 1)
    (hw1 : ∀ p, w p * w' p = 1) (hw2 : ∀ p, w' p * w p = 1)
    (hcm : ∀ p, c p - 1 ∈ cubeField J₁ (cubeField J₂ L) p.2)
    (hcm' : ∀ p, c' p - 1 ∈ cubeField J₁ (cubeField J₂ L) p.2)
    (hwm : ∀ p, w p - 1 ∈ cubeField J₁ (cubeField J₂ L) p.2)
    (hwm' : ∀ p, w' p - 1 ∈ cubeField J₁ (cubeField J₂ L) p.2)
    (hc0 : ∀ q, c (0, q) = 1) (hw0 : ∀ q, w (0, q) = 1) (hwe : ∀ q, w (1, q) = 1)
    {R R₂ δ δ₂ : ℝ} (hR1 : 1 ≤ R) (hcR : ∀ p, ‖c p‖ ≤ R) (hcR' : ∀ p, ‖c' p‖ ≤ R)
    (hwR : ∀ p, ‖w p‖ ≤ R) (hwR' : ∀ p, ‖w' p‖ ≤ R) (hR₂ : R₂ = (4 * R + 8) * R ^ 2)
    (hδ : 0 < δ) (hδ₂ : δ₂ = δ * (2 * R₂ + 2)) (hsmall : 2 * δ₂ * (2 * R₂ + 2 * δ₂) * R₂ < 1)
    (hcU : ∀ q, ∃ e ∈ U, ‖c (1, q) - 1 - e‖ < δ) (hcU' : ∀ q, ∃ e ∈ U, ‖c' (1, q) - 1 - e‖ < δ)
    (hcS : ∀ p, ∃ e ∈ S, ‖c p - 1 - e‖ < δ) (hcS' : ∀ p, ∃ e ∈ S, ‖c' p - 1 - e‖ < δ)
    (hcT : ∀ p, ∃ e ∈ T, ‖c' p * w p - 1 - e‖ < δ)
    (hcT' : ∀ p, ∃ e ∈ T, ‖w' p * c p - 1 - e‖ < δ)
    (hball : ∀ e ∈ U, ‖e‖ ≤ 4 * R + 7 → (∃ d ∈ S, ‖e - d‖ < δ) ∧ ∃ d ∈ T, ‖e - d‖ < δ) :
    Null (fun p => loopField (fun y => L y ⊓ ⨅ a, J₁ a) p ⊓ ⨅ a, J₂ a)
      (w.comp ⟨fun p : I × Y => (p.1, (fun _ => 1, (fun _ => 1, p.2))), by fun_prop⟩) := by
  obtain ⟨E, _, k, hE, hk, hUk⟩ := hU
  obtain ⟨C, _, i, hC, hi, hSi⟩ := hS
  obtain ⟨D, _, j, hD, hj, hTj⟩ := hT
  have hRR : R ≤ R₂ := by rw [hR₂]; nlinarith [mul_nonneg (sub_nonneg.2 hR1) (sub_nonneg.2 hR1)]
  have hRR2 : R * R ≤ R₂ := by
    rw [hR₂]
    nlinarith [mul_nonneg (sub_nonneg.2 hR1) (sub_nonneg.2 hR1)]
  have hRR3 : (4 * R + 8) * R ≤ R₂ := by
    rw [hR₂]; nlinarith [mul_nonneg (sub_nonneg.2 hR1) (sub_nonneg.2 hR1)]
  have hRR4 : 4 * R + 8 ≤ R₂ := by
    refine le_trans ?_ hRR3
    nlinarith
  have hR₂1 : 1 ≤ R₂ := hR1.trans hRR
  have hδδ : δ * R₂ ≤ δ₂ := by rw [hδ₂]; nlinarith [mul_pos hδ (one_pos.trans_le hR₂1)]
  have hδ₂0 : 0 < δ₂ := lt_of_lt_of_le (mul_pos hδ (one_pos.trans_le hR₂1)) hδδ
  have hδle : δ ≤ δ₂ := le_trans (by nlinarith) hδδ
  have hsmall' : 2 * δ₂ * (2 * R₂ + 2 * δ₂) < 1 := by
    refine lt_of_le_of_lt ?_ hsmall
    exact le_mul_of_one_le_right (by positivity) hR₂1
  have hδ1 : δ ≤ 1 := by nlinarith
  -- the value at the end of the path
  let P : C((ι → I) × ((ι → I) × Y), A) := c.comp ⟨fun q => (1, q), by fun_prop⟩
  let P' : C((ι → I) × ((ι → I) × Y), A) := c'.comp ⟨fun q => (1, q), by fun_prop⟩
  have hL₁ : IsField (cubeField J₂ L) := hL.cube hJ₂
  have hM : IsField (cubeField J₁ (cubeField J₂ L)) := hL₁.cube hJ₁
  have hUk' : ∀ {x : A}, (∃ e ∈ U, ‖x - e‖ < δ) → ∃ e, ‖x - k e‖ < δ := by
    rintro x ⟨e, he, h⟩
    obtain ⟨e', rfl⟩ := (hUk e).1 he
    exact ⟨e', h⟩
  obtain ⟨G, G', hG1, hG2, hGm, hGm', hG0, hGe, hGb, hGb'⟩ :=
    exists_bounded_homotopy (R := R) (δ := 2 * δ) hE hk hL₁ hJ₁ P P' (fun q => hc1 _)
      (fun q => hc2 _) hR1 (fun q => hcR _) (fun q => hcR' _) (by positivity)
      (by refine lt_of_le_of_lt ?_ hsmall'; gcongr)
      (fun q => exists_near_ideal (hM.ideal q) (hcm (1, q)) hδ (hUk' (hcU q)))
      (fun q => exists_near_ideal (hM.ideal q) (hcm' (1, q)) hδ (hUk' (hcU' q)))
  have h1n : ‖(1 : A)‖ ≤ 1 := norm_one_le
  have hGn : ∀ p, ‖G p‖ ≤ 4 * R + 8 := fun p => by
    have : G p = (G p - 1) + 1 := by abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith [(hGb p).2])
  have hGn' : ∀ p, ‖G' p‖ ≤ 4 * R + 8 := fun p => by
    have : G' p = (G' p - 1) + 1 := by abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith [(hGb' p).2])
  have hGST : ∀ p, (∃ d ∈ S, ‖G p - 1 - d‖ < δ) ∧ ∃ d ∈ T, ‖G p - 1 - d‖ < δ := fun p => by
    obtain ⟨⟨e, he⟩, h2⟩ := hGb p
    exact hball (G p - 1) ((hUk _).2 ⟨e, he⟩) h2
  have hGST' : ∀ p, (∃ d ∈ S, ‖G' p - 1 - d‖ < δ) ∧ ∃ d ∈ T, ‖G' p - 1 - d‖ < δ := fun p => by
    obtain ⟨⟨e, he⟩, h2⟩ := hGb' p
    exact hball (G' p - 1) ((hUk _).2 ⟨e, he⟩) h2
  -- the two factors
  let r : C(I × ((ι → I) × Y), I × ((ι → I) × ((ι → I) × Y))) :=
    ⟨fun p => (p.1, (fun _ => 1, p.2)), by fun_prop⟩
  let f₁ : C(I × ((ι → I) × Y), A) := c.comp r * G'
  let f₁' : C(I × ((ι → I) × Y), A) := G * c'.comp r
  let f₂ : C(I × ((ι → I) × Y), A) := G * (c'.comp r * w.comp r)
  let f₂' : C(I × ((ι → I) × Y), A) := (w'.comp r * c.comp r) * G'
  have e₁ : ∀ p, f₁ p = c (r p) * G' p := fun _ => rfl
  have e₁' : ∀ p, f₁' p = G p * c' (r p) := fun _ => rfl
  have e₂ : ∀ p, f₂ p = G p * (c' (r p) * w (r p)) := fun _ => rfl
  have e₂' : ∀ p, f₂' p = (w' (r p) * c (r p)) * G' p := fun _ => rfl
  let K : (ι → I) × Y → NonUnitalStarSubalgebra ℂ A := cubeField J₂ fun y => L y ⊓ ⨅ a, J₁ a
  have hL₂ : IsField fun y => L y ⊓ ⨅ a, J₁ a := hL.inf_const (isCIdeal_iInf hJ₁)
  have hK : ∀ q, IsCIdeal (K q) := (hL₂.cube hJ₂).ideal
  have hKr : ∀ {x : A} {p : I × ((ι → I) × Y)}, x ∈ cubeField J₁ (cubeField J₂ L) (r p).2 →
      x ∈ K p.2 := fun {x p} hx => by
    obtain ⟨h1, h2, -⟩ := mem_cubeField.1 hx
    obtain ⟨h3, h4, h5⟩ := mem_cubeField.1 h1
    exact mem_cubeField.2
      ⟨NonUnitalStarAlgebra.mem_inf.2 ⟨h3, mem_iInf'.2 fun a => h2 a rfl⟩, h4, h5⟩
  have hKG : ∀ {x : A} {q : (ι → I) × Y}, x ∈ cubeField J₂ L q ⊓ ⨅ a, J₁ a → x ∈ K q :=
      fun {x q} hx => by
    obtain ⟨h1, h2⟩ := NonUnitalStarAlgebra.mem_inf.1 hx
    obtain ⟨h3, h4, h5⟩ := mem_cubeField.1 h1
    exact mem_cubeField.2 ⟨NonUnitalStarAlgebra.mem_inf.2 ⟨h3, h2⟩, h4, h5⟩
  have hconv : ∀ {F : Type u} [CStarAlgebra F] {m : F →⋆ₙₐ[ℂ] A} {V : NonUnitalStarSubalgebra ℂ A},
      (∀ a, a ∈ V ↔ ∃ c, m c = a) → ∀ {x y : A}, ‖x‖ ≤ R₂ → ‖y‖ ≤ R₂ →
        (∃ c ∈ V, ‖x - 1 - c‖ < δ) → (∃ c ∈ V, ‖y - 1 - c‖ < δ) →
          ∃ c, ‖x * y - 1 - m c‖ < δ₂ := by
    intro F _ m V hV x y hx hy h1 h2
    obtain ⟨e, he, h3⟩ := exists_near_mul hδ1 hx hy h1 h2
    obtain ⟨e', rfl⟩ := (hV e).1 he
    exact ⟨e', by rw [hδ₂]; exact h3⟩
  have hr1 : ∀ q : (ι → I) × Y, r (1, q) = (1, (fun _ => 1, q)) := fun _ => rfl
  have hr0 : ∀ q : (ι → I) × Y, r (0, q) = (0, (fun _ => 1, q)) := fun _ => rfl
  have hc0' : ∀ q, c' (0, q) = 1 := fun q => by simpa [hc0] using hc1 (0, q)
  have hw0' : ∀ q, w' (0, q) = 1 := fun q => by simpa [hw0] using hw1 (0, q)
  have hwe' : ∀ q, w' (1, q) = 1 := fun q => by simpa [hwe] using hw1 (1, q)
  have hG0' : ∀ q, G' (0, q) = 1 := fun q => by simpa [hG0] using hG1 (0, q)
  have hPG : ∀ q : (ι → I) × Y, ‖c (1, (fun _ => 1, q)) * G' (1, q) - 1‖ < 2 * δ₂ := fun q => by
    have e : c (1, (fun _ => 1, q)) * G' (1, q) - 1 =
        (corner P q - G (1, q)) * G' (1, q) := by rw [sub_mul, hG1]; rfl
    rw [e]
    calc _ ≤ ‖corner P q - G (1, q)‖ * ‖G' (1, q)‖ := norm_mul_le _ _
      _ ≤ (2 * δ) * (4 * R + 8) := by gcongr; exacts [(hGe q).le, hGn' _]
      _ ≤ 2 * (δ * R₂) := by rw [mul_assoc]; gcongr
      _ < 2 * δ₂ := by
        rw [hδ₂]
        nlinarith [mul_pos hδ (one_pos.trans_le hR₂1)]
  have hGP : ∀ q : (ι → I) × Y, ‖G (1, q) * c' (1, (fun _ => 1, q)) - 1‖ < 2 * δ₂ := fun q => by
    have e : G (1, q) * c' (1, (fun _ => 1, q)) - 1 =
        -((corner P q - G (1, q)) * c' (1, (fun _ => 1, q))) := by
      rw [sub_mul]
      have : corner P q * c' (1, (fun _ => 1, q)) = 1 := hc1 _
      rw [this, neg_sub]
    rw [e, norm_neg]
    calc _ ≤ ‖corner P q - G (1, q)‖ * ‖c' (1, (fun _ => 1, q))‖ := norm_mul_le _ _
      _ ≤ (2 * δ) * R := by gcongr; exacts [(hGe q).le, hcR' _]
      _ ≤ 2 * (δ * R₂) := by rw [mul_assoc]; gcongr
      _ < 2 * δ₂ := by
        rw [hδ₂]
        nlinarith [mul_pos hδ (one_pos.trans_le hR₂1)]
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hcw : ∀ p, ‖c' p * w p‖ ≤ R * R := fun p =>
    (norm_mul_le _ _).trans (mul_le_mul (hcR' p) (hwR p) (norm_nonneg _) hR0)
  have hwc : ∀ p, ‖w' p * c p‖ ≤ R * R := fun p =>
    (norm_mul_le _ _).trans (mul_le_mul (hwR' p) (hcR p) (norm_nonneg _) hR0)
  have b₁ : ∀ p, ‖f₁ p‖ ≤ R₂ := fun p => by
    refine (norm_mul_le _ _).trans ((mul_le_mul (hcR (r p)) (hGn' p) (norm_nonneg _) hR0).trans ?_)
    linarith
  have b₁' : ∀ p, ‖f₁' p‖ ≤ R₂ := fun p =>
    (norm_mul_le _ _).trans ((mul_le_mul (hGn p) (hcR' (r p)) (norm_nonneg _) (by positivity)).trans
      hRR3)
  have b₂ : ∀ p, ‖f₂ p‖ ≤ R₂ := fun p => by
    refine (norm_mul_le _ _).trans ((mul_le_mul (hGn p) (hcw (r p)) (norm_nonneg _)
      (by positivity)).trans ?_)
    rw [hR₂, sq]
  have b₂' : ∀ p, ‖f₂' p‖ ≤ R₂ := fun p => by
    refine (norm_mul_le _ _).trans ((mul_le_mul (hwc (r p)) (hGn' p) (norm_nonneg _)
      (by positivity)).trans ?_)
    rw [hR₂]; linarith
  have i₁ : ∀ p, f₁ p * f₁' p = 1 := fun p => by
    rw [e₁, e₁']
    calc _ = c (r p) * (G' p * G p) * c' (r p) := by noncomm_ring
      _ = 1 := by rw [hG2, mul_one, hc1]
  have i₁' : ∀ p, f₁' p * f₁ p = 1 := fun p => by
    rw [e₁, e₁']
    calc _ = G p * (c' (r p) * c (r p)) * G' p := by noncomm_ring
      _ = 1 := by rw [hc2, mul_one, hG1]
  have i₂ : ∀ p, f₂ p * f₂' p = 1 := fun p => by
    rw [e₂, e₂']
    calc _ = G p * (c' (r p) * (w (r p) * w' (r p)) * c (r p)) * G' p := by noncomm_ring
      _ = 1 := by rw [hw1, mul_one, hc2, mul_one, hG1]
  have i₂' : ∀ p, f₂' p * f₂ p = 1 := fun p => by
    rw [e₂, e₂']
    calc _ = w' (r p) * (c (r p) * (G' p * G p) * c' (r p)) * w (r p) := by noncomm_ring
      _ = 1 := by rw [hG2, mul_one, hc1, mul_one, hw2]
  have m₁ : ∀ p, f₁ p - 1 ∈ K p.2 := fun p =>
    (hK _).mul_sub_one (hKr (hcm (r p))) (hKG (hGm' p))
  have m₁' : ∀ p, f₁' p - 1 ∈ K p.2 := fun p =>
    (hK _).mul_sub_one (hKG (hGm p)) (hKr (hcm' (r p)))
  have m₂ : ∀ p, f₂ p - 1 ∈ K p.2 := fun p =>
    (hK _).mul_sub_one (hKG (hGm p)) ((hK _).mul_sub_one (hKr (hcm' (r p))) (hKr (hwm (r p))))
  have m₂' : ∀ p, f₂' p - 1 ∈ K p.2 := fun p =>
    (hK _).mul_sub_one ((hK _).mul_sub_one (hKr (hwm' (r p))) (hKr (hcm (r p)))) (hKG (hGm' p))
  have hs2 : 2 * δ₂ * (2 * R₂ + 2 * δ₂) < 1 := hsmall'
  obtain ⟨g₁, hg₁, hfg₁⟩ := exists_null_near hC hi hL₂ hJ₂ f₁ f₁' i₁ i₁' b₁ b₁'
    (show 0 < 2 * δ₂ by positivity) hs2
    (near_loopField hK hδ₂0 m₁ (fun p => hconv hSi ((hcR _).trans hRR) ((hGn' p).trans hRR4)
        (hcS _) (hGST' p).1)
      (fun q => by rw [e₁, hr0, hc0, hG0', one_mul])
      (fun q => by rw [e₁, hr1]; exact hPG q))
    (near_loopField hK hδ₂0 m₁' (fun p => hconv hSi ((hGn p).trans hRR4) ((hcR' _).trans hRR)
        (hGST p).1 (hcS' _))
      (fun q => by rw [e₁', hr0, hc0', hG0, one_mul])
      (fun q => by rw [e₁', hr1]; exact hGP q))
  obtain ⟨g₂, hg₂, hfg₂⟩ := exists_null_near hD hj hL₂ hJ₂ f₂ f₂' i₂ i₂' b₂ b₂'
    (show 0 < 2 * δ₂ by positivity) hs2
    (near_loopField hK hδ₂0 m₂ (fun p => hconv hTj ((hGn p).trans hRR4) ((hcw _).trans hRR2)
        (hGST p).2 (hcT _))
      (fun q => by rw [e₂, hr0, hc0', hG0, hw0, one_mul, one_mul])
      (fun q => by rw [e₂, hr1, hwe, mul_one]; exact hGP q))
    (near_loopField hK hδ₂0 m₂' (fun p => hconv hTj ((hwc _).trans hRR2) ((hGn' p).trans hRR4)
        (hcT' _) (hGST' p).2)
      (fun q => by rw [e₂', hr0, hc0, hG0', hw0', one_mul, one_mul])
      (fun q => by rw [e₂', hr1, hwe', one_mul]; exact hPG q))
  -- the product of the two null-homotopic functions is close to `w`
  have hF : ∀ p : I × Y, IsCIdeal (loopField (fun y => L y ⊓ ⨅ a, J₁ a) p ⊓ ⨅ a, J₂ a) := fun p =>
    (hL₂.loop.ideal p).inf (isCIdeal_iInf hJ₂)
  let q₀ : Y → (ι → I) × ((ι → I) × Y) := fun y => (fun _ => 1, (fun _ => 1, y))
  have hwu : ∀ p, IsUnit (w p) := fun p => ⟨⟨w p, w' p, hw1 p, hw2 p⟩, rfl⟩
  refine Null.of_near' hF ⟨fun p => hwu _, fun p => ?_⟩ (hg₁.mul hF hg₂) fun p => ?_
  · obtain ⟨s, y⟩ := p
    obtain ⟨h1, h2, -⟩ := mem_cubeField.1 (hwm (s, q₀ y))
    obtain ⟨h3, h4, -⟩ := mem_cubeField.1 h1
    refine NonUnitalStarAlgebra.mem_inf.2 ⟨mem_loopField.2 ⟨NonUnitalStarAlgebra.mem_inf.2
      ⟨h3, mem_iInf'.2 fun a => h2 a rfl⟩, ?_⟩, mem_iInf'.2 fun a => h4 a rfl⟩
    rintro (h | h)
    · change w (s, q₀ y) - 1 = 0
      rw [show s = 0 from h, hw0, sub_self]
    · change w (s, q₀ y) - 1 = 0
      rw [show s = 1 from h, hwe, sub_self]
  · obtain ⟨s, y⟩ := p
    change ‖g₁ (s, y) * g₂ (s, y) - w (s, q₀ y)‖ * ‖Ring.inverse (w (s, q₀ y))‖ < 1
    have hinv : Ring.inverse (w (s, q₀ y)) = w' (s, q₀ y) := by
      calc _ = w' (s, q₀ y) * w (s, q₀ y) * Ring.inverse (w (s, q₀ y)) := by rw [hw2, one_mul]
        _ = _ := by rw [mul_assoc, Ring.mul_inverse_cancel _ (hwu _), mul_one]
    rw [hinv]
    have h1 := (hfg₁ s y).le
    have h2 := (hfg₂ s y).le
    set x₁ := f₁ (s, (fun _ => 1, y)) with hx₁
    set x₂ := f₂ (s, (fun _ => 1, y)) with hx₂
    have e : w (s, q₀ y) = x₁ * x₂ := by
      rw [hx₁, hx₂, e₁, e₂]
      change _ = c (s, q₀ y) * G' (s, (fun _ => 1, y)) *
        (G (s, (fun _ => 1, y)) * (c' (s, q₀ y) * w (s, q₀ y)))
      calc w (s, q₀ y) = c (s, q₀ y) * c' (s, q₀ y) * w (s, q₀ y) := by rw [hc1, one_mul]
        _ = c (s, q₀ y) * (G' (s, (fun _ => 1, y)) * G (s, (fun _ => 1, y))) *
            c' (s, q₀ y) * w (s, q₀ y) := by rw [hG2, mul_one]
        _ = _ := by noncomm_ring
    have hg2n : ‖g₂ (s, y)‖ ≤ R₂ + 2 * δ₂ := by
      have : g₂ (s, y) = x₂ - (x₂ - g₂ (s, y)) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add (b₂ _) h2)
    have h3 : ‖g₁ (s, y) * g₂ (s, y) - w (s, q₀ y)‖ ≤ 2 * δ₂ * (2 * R₂ + 2 * δ₂) := by
      have e' : g₁ (s, y) * g₂ (s, y) - w (s, q₀ y) =
          -((x₁ - g₁ (s, y)) * g₂ (s, y) + x₁ * (x₂ - g₂ (s, y))) := by rw [e]; noncomm_ring
      rw [e', norm_neg]
      calc _ ≤ ‖x₁ - g₁ (s, y)‖ * ‖g₂ (s, y)‖ + ‖x₁‖ * ‖x₂ - g₂ (s, y)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 2 * δ₂ * (R₂ + 2 * δ₂) + R₂ * (2 * δ₂) := by gcongr; exact b₁ _
        _ = _ := by ring
    calc _ ≤ 2 * δ₂ * (2 * R₂ + 2 * δ₂) * R₂ := by
          gcongr
          exact (hwR' _).trans hRR
      _ < 1 := hsmall

end ComplexityRankCornersImpl.ComplexityRankValues
