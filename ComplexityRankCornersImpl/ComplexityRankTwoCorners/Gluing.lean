module

public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.Step

/-!
# The Mayer–Vietoris step: gluing

We carry out the gluing for one sufficiently fine cover, and then deduce the criterion for algebras
that decompose over algebras with the edge property.
-/

@[expose] public section

open Topology Filter unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

open ComplexityRankValues

universe u

variable {A : Type u} [CStarAlgebra A] {L J : NonUnitalStarSubalgebra ℂ A}

/-- The criterion on the small algebras: if `∏ (1 + h v)` is close to `1 + m` modulo `J`, with `m`
in the image of `E ∩ L`, then `1 + m` is null-homotopic there. -/
def Conn (𝒞 : AlgClass.{u}) (L : NonUnitalStarSubalgebra ℂ A) (b : List A) {B : Type u}
    [CStarAlgebra B] (π : A →⋆ₐ[ℂ] B) (ε : ℝ) : Prop :=
  ∀ (E E' : Type u) [CStarAlgebra E] [CStarAlgebra E'] (k : E →⋆ₙₐ[ℂ] A) (q : E →⋆ₐ[ℂ] E')
    (g : E' →⋆ₙₐ[ℂ] B) (h : A) (m : E'), 𝒞 E → Function.Surjective q → Function.Injective g →
    (∀ c, g (q c) = π (k c)) → ‖h‖ ≤ 1 → m ∈ img q (pull k L) → IsUnit (1 + m) →
    ‖π (cutProd h b) - (1 + g m)‖ < ε → (∃ y, ‖h * k 1 - k y‖ < ε) →
    PNull (img q (pull k L)) (1 + m)

theorem small_consts {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (h : 100 * K ^ 11 * δ ≤ 1) :
    δ * (2 * K + δ) < 1 ∧ K * δ ≤ 1 / 2 ∧ δ ≤ 1 ∧
      5 * K ^ 3 * (δ * (2 * K ^ 2 + 2)) * (2 * K ^ 3 + 5 * K ^ 3 * (δ * (2 * K ^ 2 + 2))) *
        K ^ 3 < 1 := by
  have p : ∀ n ≤ 11, K ^ n * δ ≤ 1 / 100 := fun n hn => by
    have : K ^ n * δ ≤ K ^ 11 * δ := by gcongr
    linarith
  have h0 : δ ≤ 1 / 100 := by simpa using p 0 (by norm_num)
  have h1 : K * δ ≤ 1 / 100 := by simpa using p 1 (by norm_num)
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨by nlinarith, by linarith, by linarith, ?_⟩
  have h2 : 5 * K ^ 3 * (δ * (2 * K ^ 2 + 2)) ≤ 20 * (K ^ 5 * δ) := by
    have : 1 ≤ K ^ 2 := one_le_pow₀ hK
    calc _ ≤ 5 * K ^ 3 * (δ * (2 * K ^ 2 + 2 * K ^ 2)) := by gcongr; linarith
      _ = _ := by ring
  have h3 : 20 * (K ^ 5 * δ) ≤ K ^ 3 := by
    have := p 5 (by norm_num)
    have : 1 ≤ K ^ 3 := one_le_pow₀ hK
    linarith
  calc _ ≤ 20 * (K ^ 5 * δ) * (2 * K ^ 3 + K ^ 3) * K ^ 3 := by gcongr; exact h2.trans h3
    _ = 60 * (K ^ 11 * δ) := by ring
    _ < 1 := by have := p 11 le_rfl; linarith

theorem exists_mem_near_of_map {B : Type u} [CStarAlgebra B] {π : A →⋆ₐ[ℂ] B}
    (hker : ∀ a, π a = 0 ↔ a ∈ J) {x : A} {δ : ℝ} (hδ : 0 < δ) (h : ‖π x‖ ≤ δ) :
    ∃ j ∈ J, ‖x - j‖ ≤ δ := by
  obtain ⟨a, -, h1, h2⟩ := exists_small_lift (S := ⊤) (π := π) isCIdeal_top.isClosed
    (a := x) NonUnitalStarAlgebra.mem_top hδ h
  exact ⟨x - a, (hker _).1 (by rw [map_sub, h1, sub_self]), by rwa [sub_sub_cancel]⟩

/-- The element of the small algebra. -/
theorem exists_inter {𝒞 : AlgClass.{u}} {b : List A} {B : Type u} [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] B} (hker : ∀ a, π a = 0 ↔ a ∈ J) {ε : ℝ} (hconn : Conn 𝒞 L b π ε)
    (hL : IsCIdeal L) (hJ : IsCIdeal J) {E : Type u} [CStarAlgebra E] {k : E →⋆ₙₐ[ℂ] A} (hE : 𝒞 E)
    {h : A} (hh : ‖h‖ ≤ 1) {c' x x' : A} (hc1 : cutProd h b * c' = 1)
    (hc2 : c' * cutProd h b = 1) {R δ : ℝ} (hR1 : 1 ≤ R) (hcR : ‖cutProd h b‖ ≤ R) (hcR' : ‖c'‖ ≤ R)
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hδ1 : δ ≤ 1) (hδR : R * δ ≤ 1 / 2) (hδ2 : δ * (2 * R + δ) < 1)
    (hx : π x = π (cutProd h b - 1)) (hx' : π x' = π (c' - 1)) (hxL : x ∈ L) (hxL' : x' ∈ L)
    (hy : ∃ y, ‖x - k y‖ < δ / 2) (hy' : ∃ y, ‖x' - k y‖ < δ / 2)
    (hone : ∃ y, ‖h * k 1 - k y‖ < δ) :
    ∃ e : E, PNull (pull k L) e ∧ ‖e‖ ≤ 2 * R + 3 ∧ ‖Ring.inverse e‖ ≤ 2 * R + 3 ∧
      ∃ j ∈ J, ‖cutProd h b - (1 + k (e - 1)) - j‖ ≤ δ := by
  obtain ⟨y, hyL, hy⟩ := exists_near_ideal hL hxL (half_pos hδ) hy
  obtain ⟨y', -, hy'⟩ := exists_near_ideal hL hxL' (half_pos hδ) hy'
  rw [mul_div_cancel₀ _ two_ne_zero] at hy hy'
  obtain ⟨E', _, q, hq, hqk, -⟩ := exists_quotient (hJ.pull (i := k))
  obtain ⟨g, hg, hgq⟩ := exists_descend q hq ((.ofClass π : A →⋆ₙₐ[ℂ] B).comp k) fun c => by
    rw [hqk, mem_pull, ← hker]; rfl
  replace hgq : ∀ c, g (q c) = π (k c) := hgq
  have h1 : ‖π (cutProd h b) - (1 + g (q y))‖ < δ := by
    have e : π (cutProd h b) - (1 + g (q y)) = π (x - k y) := by
      rw [map_sub, hx, map_sub, map_one, hgq]; abel
    rw [e]; exact (norm_map_le π _).trans_lt hy
  have h2 : ‖π c' - (1 + g (q y'))‖ < δ := by
    have e : π c' - (1 + g (q y')) = π (x' - k y') := by
      rw [map_sub, hx', map_sub, map_one, hgq]; abel
    rw [e]; exact (norm_map_le π _).trans_lt hy'
  have hprod : ∀ {a a' z z' : B}, a * a' = 1 → ‖a‖ ≤ R → ‖a'‖ ≤ R → ‖a - z‖ < δ → ‖a' - z'‖ < δ →
      ‖z * z' - 1‖ < 1 := by
    intro a a' z z' haa ha ha' hz hz'
    have e : z * z' - 1 = (a - z) * (a' - z') - a * (a' - z') - (a - z) * a' := by
      rw [← haa]; noncomm_ring
    rw [e]
    calc _ ≤ ‖a - z‖ * ‖a' - z'‖ + ‖a‖ * ‖a' - z'‖ + ‖a - z‖ * ‖a'‖ :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
      _ ≤ δ * δ + R * δ + δ * R := by gcongr
      _ = δ * (2 * R + δ) := by ring
      _ < 1 := hδ2
  have hπ1 : π (cutProd h b) * π c' = 1 := by rw [← map_mul, hc1, map_one]
  have hπ2 : π c' * π (cutProd h b) = 1 := by rw [← map_mul, hc2, map_one]
  have hn1 := (norm_map_le π (cutProd h b)).trans hcR
  have hn2 := (norm_map_le π c').trans hcR'
  have hu : IsUnit (1 + q y) := isUnit_of_approx hg (hprod hπ1 hn1 hn2 h1 h2)
    (hprod hπ2 hn2 hn1 h2 h1)
  have hm : q y ∈ img q (pull k L) := mem_img.2 ⟨y, hyL, rfl⟩
  obtain ⟨z, hz⟩ := hone
  have hnull := hconn E E' k q g h (q y) hE hq hg hgq hh hm hu (h1.trans_le hδε)
    ⟨z, hz.trans_le hδε⟩
  obtain ⟨n1, n2⟩ := norm_bounds_of_near hg hu hπ2 hR1 hn1 hn2 hδR hδ1
    (by rw [add_sub_cancel_left]; exact h1.le)
  obtain ⟨e, he, hqe, n3, n4⟩ := exists_bounded_lift hq hL.pull hnull (by linarith) n1 n2
  refine ⟨e, he, n3, n4, exists_mem_near_of_map hker hδ ?_⟩
  have e1 : π (cutProd h b - (1 + k (e - 1))) = π (cutProd h b) - (1 + g (q y)) := by
    rw [map_sub, map_add, map_one, ← hgq, map_sub, hqe, map_one, add_sub_cancel_left]
  rw [e1]; exact h1.le

/-- Gluing for one cover. -/
theorem pnull_of_paths {S T : NonUnitalStarSubalgebra ℂ A} (hS : Realized (fun C _ => Edge C) S)
    (hT : Realized (fun C _ => Edge C) T) (hL : IsCIdeal L) (hJ : IsCIdeal J)
    (c c' w w' G G' : C(I, A)) (hc1 : ∀ t, c t * c' t = 1) (hc2 : ∀ t, c' t * c t = 1)
    (hw1 : ∀ t, w t * w' t = 1) (hw2 : ∀ t, w' t * w t = 1)
    (hG1 : ∀ t, G t * G' t = 1) (hG2 : ∀ t, G' t * G t = 1) (hc0 : c 0 = 1) (hw0 : w 0 = 1)
    (hG0 : G 0 = 1) (hcL : ∀ t, c t - 1 ∈ L) (hwL : ∀ t, w t - 1 ∈ L) (hGL : ∀ t, G t - 1 ∈ L)
    {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hsmall : 100 * K ^ 11 * δ ≤ 1)
    (bc : ∀ t, ‖c t‖ ≤ K) (bc' : ∀ t, ‖c' t‖ ≤ K) (bw : ∀ t, ‖w t‖ ≤ K) (bw' : ∀ t, ‖w' t‖ ≤ K)
    (bG : ∀ t, ‖G t‖ ≤ K) (bG' : ∀ t, ‖G' t‖ ≤ K)
    (hcS : ∀ t, ∃ e ∈ S, ‖c t - 1 - e‖ < δ) (hcS' : ∀ t, ∃ e ∈ S, ‖c' t - 1 - e‖ < δ)
    (hcT : ∀ t, ∃ e ∈ T, ‖c' t * w t - 1 - e‖ < δ) (hcT' : ∀ t, ∃ e ∈ T, ‖w' t * c t - 1 - e‖ < δ)
    (hGS : ∀ t, ∃ e ∈ S, ‖G t - 1 - e‖ < δ) (hGS' : ∀ t, ∃ e ∈ S, ‖G' t - 1 - e‖ < δ)
    (hGT : ∀ t, ∃ e ∈ T, ‖G t - 1 - e‖ < δ) (hGT' : ∀ t, ∃ e ∈ T, ‖G' t - 1 - e‖ < δ)
    (hwJ : w 1 - 1 ∈ J) (hj : ∃ j ∈ J, ‖c 1 - G 1 - j‖ ≤ δ) : PNull (L ⊓ J) (w 1) := by
  obtain ⟨-, -, hδ1, hsm⟩ := small_consts hK hδ hsmall
  have hK0 : 0 < K := one_pos.trans_le hK
  have hK12 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  have hK23 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have b2 : ∀ {x y : A}, ‖x‖ ≤ K → ‖y‖ ≤ K → ‖x * y‖ ≤ K ^ 2 := fun hx hy =>
    (norm_mul_le _ _).trans (by rw [sq]; gcongr)
  have b3 : ∀ {x y : A}, ‖x‖ ≤ K → ‖y‖ ≤ K ^ 2 → ‖x * y‖ ≤ K ^ 3 := fun hx hy =>
    (norm_mul_le _ _).trans (by rw [pow_succ' K 2]; gcongr)
  have b3' : ∀ {x y : A}, ‖x‖ ≤ K ^ 2 → ‖y‖ ≤ K → ‖x * y‖ ≤ K ^ 3 := fun hx hy =>
    (norm_mul_le _ _).trans (by rw [pow_succ K 2]; gcongr)
  set δ₂ := δ * (2 * K ^ 2 + 2) with hδ₂
  have hδ₂0 : 0 < δ₂ := by positivity
  have hsm1 : 5 * K ^ 3 * δ₂ * (2 * K ^ 3 + 5 * K ^ 3 * δ₂) < 1 :=
    (le_mul_of_one_le_right (by positivity) hK3).trans_lt hsm
  obtain ⟨j, hjJ, hj⟩ := hj
  -- the path in the first half
  obtain ⟨v₁, hv₁, hv₁'⟩ := exists_pnull_near hS hL hJ (c * G') (G * c')
    (fun t => by
      change c t * G' t * (G t * c' t) = 1
      rw [mul_assoc, ← mul_assoc (G' t), hG2, one_mul, hc1])
    (fun t => by
      change G t * c' t * (c t * G' t) = 1
      rw [mul_assoc, ← mul_assoc (c' t), hc2, one_mul, hG1])
    (by
      change c 0 * G' 0 = 1
      have := hG1 0
      rw [hG0, one_mul] at this
      rw [hc0, this, mul_one])
    (fun t => hL.mul_sub_one (hcL t) (by
      have e : G' t - 1 = -(G' t * (G t - 1)) := by rw [mul_sub, hG2, mul_one, neg_sub]
      rw [e]; exact neg_mem (hL.mul_left _ _ (hGL t)))) hK3
    (fun t => (b2 (bc t) (bG' t)).trans hK23) (fun t => (b2 (bG t) (bc' t)).trans hK23) hδ₂0
    (fun t => exists_near_mul hδ1 ((bc t).trans hK12) ((bG' t).trans hK12) (hcS t) (hGS' t))
    (fun t => exists_near_mul hδ1 ((bG t).trans hK12) ((bc' t).trans hK12) (hGS t) (hcS' t))
    ⟨j * G' 1, hJ.mul_right _ hjJ, by
      have e : (c * G') 1 - 1 - j * G' 1 = (c 1 - G 1 - j) * G' 1 := by
        change c 1 * G' 1 - 1 - j * G' 1 = _
        rw [sub_mul, sub_mul, hG1]
      rw [e]
      calc _ ≤ δ * K := (norm_mul_le _ _).trans (by gcongr; exact bG' 1)
        _ ≤ δ₂ := by rw [hδ₂]; gcongr; linarith⟩ hsm1
  -- the path in the second half
  obtain ⟨v₂, hv₂, hv₂'⟩ := exists_pnull_near hT hL hJ (G * (c' * w)) (w' * c * G')
    (fun t => by
      change G t * (c' t * w t) * (w' t * c t * G' t) = 1
      calc _ = G t * (c' t * (w t * w' t) * c t) * G' t := by noncomm_ring
        _ = 1 := by rw [hw1, mul_one, hc2, mul_one, hG1])
    (fun t => by
      change w' t * c t * G' t * (G t * (c' t * w t)) = 1
      calc _ = w' t * (c t * (G' t * G t) * c' t) * w t := by noncomm_ring
        _ = 1 := by rw [hG2, mul_one, hc1, mul_one, hw2])
    (by
      change G 0 * (c' 0 * w 0) = 1
      have := hc1 0
      rw [hc0, one_mul] at this
      rw [hG0, this, hw0, mul_one, mul_one])
    (fun t => hL.mul_sub_one (hGL t) (hL.mul_sub_one (by
      have e : c' t - 1 = -(c' t * (c t - 1)) := by rw [mul_sub, hc2, mul_one, neg_sub]
      rw [e]; exact neg_mem (hL.mul_left _ _ (hcL t))) (hwL t))) hK3
    (fun t => b3 (bG t) (b2 (bc' t) (bw t))) (fun t => b3' (b2 (bw' t) (bc t)) (bG' t)) hδ₂0
    (fun t => exists_near_mul hδ1 ((bG t).trans hK12) (b2 (bc' t) (bw t)) (hGT t) (hcT t))
    (fun t => exists_near_mul hδ1 (b2 (bw' t) (bc t)) ((bG' t).trans hK12) (hcT' t) (hGT' t))
    ⟨w 1 - 1 - j * (c' 1 * w 1), sub_mem hwJ (hJ.mul_right _ hjJ), by
      have e : (G * (c' * w)) 1 - 1 - (w 1 - 1 - j * (c' 1 * w 1)) =
          -((c 1 - G 1 - j) * (c' 1 * w 1)) := by
        change G 1 * (c' 1 * w 1) - 1 - (w 1 - 1 - j * (c' 1 * w 1)) = _
        have : c 1 * (c' 1 * w 1) = w 1 := by rw [← mul_assoc, hc1, one_mul]
        rw [sub_mul, sub_mul, this]; abel
      rw [e, norm_neg]
      calc _ ≤ δ * K ^ 2 := (norm_mul_le _ _).trans (by gcongr; exact b2 (bc' 1) (bw 1))
        _ ≤ δ₂ := by rw [hδ₂]; gcongr; linarith⟩ hsm1
  -- the product
  have hw : w 1 = (c * G') 1 * (G * (c' * w)) 1 := by
    change w 1 = c 1 * G' 1 * (G 1 * (c' 1 * w 1))
    calc w 1 = c 1 * (G' 1 * G 1) * c' 1 * w 1 := by rw [hG2, mul_one, hc1, one_mul]
      _ = _ := by noncomm_ring
  set x₁ := (c * G') 1
  set x₂ := (G * (c' * w)) 1
  have n₁ : ‖x₁‖ ≤ K ^ 3 := (b2 (bc 1) (bG' 1)).trans hK23
  have n₂ : ‖x₂‖ ≤ K ^ 3 := b3 (bG 1) (b2 (bc' 1) (bw 1))
  set δ₃ := 5 * K ^ 3 * δ₂
  have hinv : Ring.inverse (w 1) = w' 1 := by
    have h1 : IsUnit (w 1) := ⟨⟨w 1, w' 1, hw1 1, hw2 1⟩, rfl⟩
    calc _ = Ring.inverse (w 1) * (w 1 * w' 1) := by rw [hw1, mul_one]
      _ = w' 1 := by rw [← mul_assoc, Ring.inverse_mul_cancel _ h1, one_mul]
  have hI := hL.inf hJ
  refine PNull.of_near hI ⟨⟨w 1, w' 1, hw1 1, hw2 1⟩, rfl⟩ ⟨hwL 1, hwJ⟩ (hv₁.mul hI hv₂) ?_
  rw [hinv]
  have e : v₁ * v₂ - w 1 = (x₁ - v₁) * (x₂ - v₂) - x₁ * (x₂ - v₂) - (x₁ - v₁) * x₂ := by
    rw [hw]; noncomm_ring
  calc _ ≤ δ₃ * (2 * K ^ 3 + δ₃) * K ^ 3 := by
        gcongr
        · rw [e]
          calc _ ≤ ‖x₁ - v₁‖ * ‖x₂ - v₂‖ + ‖x₁‖ * ‖x₂ - v₂‖ + ‖x₁ - v₁‖ * ‖x₂‖ :=
                (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
                  (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
            _ ≤ δ₃ * δ₃ + K ^ 3 * δ₃ + δ₃ * K ^ 3 := by gcongr
            _ = _ := by ring
        · exact (bw' 1).trans (hK12.trans hK23)
    _ < 1 := hsm

/-- **The Mayer–Vietoris step.** -/
theorem pnull_of_decomposes {𝒞 : AlgClass.{u}} (h𝒞 : ∀ (C : Type u) [CStarAlgebra C], 𝒞 C → Edge C)
    (hA : DecomposesOver 𝒞 A) (hL : IsCIdeal L) (hJ : IsCIdeal J) {B : Type u} [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] B} (hker : ∀ a, π a = 0 ↔ a ∈ J) {b : List A} (hbL : ∀ v ∈ b, v ∈ L)
    (hb : ∀ v ∈ b, ‖v‖ ≤ 1 / 2) (huJ : (b.map fun v => 1 + v).prod - 1 ∈ J) {ε : ℝ} (hε : 0 < ε)
    (hconn : Conn 𝒞 L b π ε) : PNull (L ⊓ J) (b.map fun v => 1 + v).prod := by
  classical
  obtain ⟨S, T, U, h, H⟩ := hA.exists_family
  have hreal : ∀ {S : NonUnitalStarSubalgebra ℂ A}, Realized 𝒞 S → Realized (fun C _ => Edge C) S :=
    fun ⟨C, i1, i, hC, hi⟩ => ⟨C, i1, i, h𝒞 C hC, hi⟩
  have hbt := half_line hb
  set R : ℝ := 2 ^ b.length
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  set K : ℝ := 4 * R + 8 with hKdef
  have hK : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  set δ : ℝ := min ε (1 / (100 * K ^ 11)) with hδdef
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hsmall : 100 * K ^ 11 * δ ≤ 1 := by
    calc _ ≤ 100 * K ^ 11 * (1 / (100 * K ^ 11)) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  have hlen : (b.map (line (A := A))).length = b.length := List.length_map _
  have hbh : ∀ i, Half ((b.map line).map (lmul (h i))) := fun i => hbt.lmul (H i).norm_le
  have hcu : ∀ i t, IsUnit (cutSec (h i) (b.map line) t) := fun i t => (hbh i).isUnit t
  have hwu : ∀ t, IsUnit (prodSec (b.map line) t) := fun t => hbt.isUnit t
  have E1 := (abs_cutSec_sub_one (asym_left H) (b.map line)).asIn δ hδ
  have E1' := ((asym_left H).inverse_cutSec_mul hbt
    (abs_cutSec_sub_one (asym_left H) (b.map line))).neg.asIn δ hδ
  have hT := abs_prodSec_sub_cutSec (asym_right H) (b.map line)
  have E2 := ((asym_right H).inverse_cutSec_mul hbt hT).asIn δ hδ
  have E2' := (hT.const_mul (invSec _ hwu)).neg.asIn δ hδ
  have hU := abs_cutSec_sub (asym_inter H) (b.map line)
  have E3 := hU.asIn (δ / 2) (half_pos hδ)
  have E3' := ((asym_inter H).inverse_cutSec_mul hbt hU).neg.asIn (δ / 2) (half_pos hδ)
  obtain ⟨i, F1, F1', F2, F2', F3, F3', F4⟩ := (E1.and (E1'.and (E2.and (E2'.and (E3.and
    (E3'.and (family_ball H hK0 hδ))))))).exists
  set c := cutSec (h i) (b.map line) with hc
  set w := prodSec (b.map line) with hw
  set c' := invSec c (hcu i) with hc'
  set w' := invSec w hwu with hw'
  have hw1 : w 1 = (b.map fun v => 1 + v).prod := prodSec_line_one b
  have hc1 : c 1 = cutProd (h i) b := cutSec_line_one _ b
  have hcc : ∀ t, c t * c' t = 1 := mul_invSec _
  have hcc' : ∀ t, c' t * c t = 1 := invSec_mul _
  have hww : ∀ t, w t * w' t = 1 := mul_invSec _
  have hww' : ∀ t, w' t * w t = 1 := invSec_mul _
  have bc : ∀ t, ‖c t‖ ≤ R ∧ ‖c' t‖ ≤ R := fun t => by
    have := (hbh i).norm_le t
    rwa [List.length_map, hlen] at this
  have bw : ∀ t, ‖w t‖ ≤ R ∧ ‖w' t‖ ≤ R := fun t => by
    have := hbt.norm_le t
    rwa [hlen] at this
  have hcL : ∀ t, c t - 1 ∈ L := cutSec_line_mem hL _ hbL
  have hwL : ∀ t, w t - 1 ∈ L := prodSec_line_mem hL hbL
  have hwJ : w 1 - 1 ∈ J := by rwa [hw1]
  obtain ⟨E, _, k, hE, hk, hkU⟩ := (H i).real_inter
  have hRK : R ≤ K := by linarith
  obtain ⟨s1, s2, s3, -⟩ := small_consts hK hδ hsmall
  set x := c 1 - 1 - h i * (w 1 - 1) with hx
  have hπx : π x = π (c 1 - 1) := by
    rw [hx, map_sub, (hker _).2 (hJ.mul_left _ _ hwJ), sub_zero]
  have hxL : x ∈ L := sub_mem (hcL 1) (hL.mul_left _ _ (hwL 1))
  have e' : ∀ t, c' t - 1 = -(c' t * (c t - 1)) := fun t => by
    rw [mul_sub, hcc', mul_one, neg_sub]
  have hone : ‖k 1‖ ≤ K :=
    ((NonUnitalStarAlgHom.norm_apply_le k 1).trans norm_one_le).trans hK
  obtain ⟨-, -, z, hzU, hz⟩ := F4 (k 1) ((hkU _).2 ⟨1, rfl⟩) hone
  obtain ⟨z, rfl⟩ := (hkU _).1 hzU
  have hkn : ∀ {a : A} {η : ℝ}, (∃ e ∈ U i, ‖a - e‖ < η) → ∃ y, ‖a - k y‖ < η := by
    rintro a η ⟨e, he, h⟩
    obtain ⟨y, rfl⟩ := (hkU _).1 he
    exact ⟨y, h⟩
  obtain ⟨e, he, n1, n2, hj⟩ := exists_inter (c' := c' 1) (x := x) (x' := -(c' 1 * x)) (R := R)
    (δ := δ) hker hconn hL hJ hE (H i).norm_le (by rw [← hc1]; exact hcc 1)
    (by rw [← hc1]; exact hcc' 1) hR1 (by rw [← hc1]; exact (bc 1).1) (bc 1).2 hδ
    (min_le_left _ _) s3 ((mul_le_mul_of_nonneg_right hRK hδ.le).trans s2)
    (lt_of_le_of_lt (by gcongr) s1) (by rw [← hc1]; exact hπx)
    (by rw [map_neg, map_mul, hπx, ← map_mul, ← map_neg, ← e']) hxL
    (neg_mem (hL.mul_left _ _ hxL)) (hkn (F3 1)) (hkn (F3' 1)) ⟨z, hz⟩
  obtain ⟨G, G', hG1, hG2, hGL, hGL', hG0, hGe, hGb, hGb'⟩ :=
    exists_bounded_push (K := fun _ => L) hk (fun _ => hL.pull) (fun _ x hx => mem_pull.1 hx) he
      (by linarith : (1 : ℝ) ≤ 2 * R + 3) (fun _ => n1) (fun _ => n2)
  have hb1 : ∀ {a : A}, ‖a - 1‖ ≤ 2 * (2 * R + 3) + 1 → ‖a‖ ≤ K := fun {a} ha => by
    calc ‖a‖ = ‖(a - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ (2 * (2 * R + 3) + 1) + 1 := (norm_add_le _ _).trans (add_le_add ha norm_one_le)
      _ = K := by rw [hKdef]; ring
  have hb2 : 2 * (2 * R + 3) + 1 ≤ K := by linarith
  have hball : ∀ {a : A}, ((∃ y, k y = a - 1) ∧ ‖a - 1‖ ≤ 2 * (2 * R + 3) + 1) →
      (∃ c ∈ S i, ‖a - 1 - c‖ < δ) ∧ ∃ c ∈ T i, ‖a - 1 - c‖ < δ := fun ha => by
    obtain ⟨q1, q2, -⟩ := F4 _ ((hkU _).2 ha.1) (ha.2.trans hb2)
    exact ⟨q1, q2⟩
  let ι : C(I, I × Unit) := ⟨fun t => (t, ()), by fun_prop⟩
  have := pnull_of_paths (hreal (H i).real_left) (hreal (H i).real_right) hL hJ c c' w w'
    (G.comp ι) (G'.comp ι) hcc hcc' hww hww' (fun t => hG1 _) (fun t => hG2 _)
    (cutSec_line_zero _ b) (prodSec_line_zero b) (hG0 ()) hcL hwL (fun t => hGL _) hK hδ hsmall
    (fun t => (bc t).1.trans hRK) (fun t => (bc t).2.trans hRK) (fun t => (bw t).1.trans hRK)
    (fun t => (bw t).2.trans hRK) (fun t => hb1 (hGb _).2) (fun t => hb1 (hGb' _).2)
    F1 (fun t => by rw [e']; exact F1' t)
    (fun t => by
      have q : c' t * w t - 1 = c' t * (w t - c t) := by rw [mul_sub, hcc']
      rw [q]; exact F2 t)
    (fun t => by
      have q : w' t * c t - 1 = -(w' t * (w t - c t)) := by rw [mul_sub, hww', neg_sub]
      rw [q]; exact F2' t)
    (fun t => (hball (hGb _)).1) (fun t => (hball (hGb' _)).1) (fun t => (hball (hGb _)).2)
    (fun t => (hball (hGb' _)).2) hwJ (by
      change ∃ j ∈ J, ‖c 1 - G (1, ()) - j‖ ≤ δ
      rw [hGe (), hc1]; exact hj)
  rwa [hw1] at this

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
