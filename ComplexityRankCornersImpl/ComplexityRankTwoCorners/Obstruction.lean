module

public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.Gluing

/-!
# Obstructions to complexity rank one and two

* An algebra of complexity rank at most one has the edge property.
* Let `A` have complexity rank at most two, let `I₁`, `I₂` be closed ideals, and let `v ∈ I₁` be a
  small element that is equal to the scalar `ω - 1` modulo `I₂`, where `ω ^ N = 1`. Then
  `(1 + v) ^ N` is null-homotopic in the invertible elements of `1 + I₁ ⊓ I₂`.
-/

@[expose] public section

open Topology Filter unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

open ComplexityRankValues

universe u

variable {A : Type u} [CStarAlgebra A]

/-- An algebra of complexity rank at most one has the edge property. -/
theorem RankLE.edge (hA : RankLE 1 A) : Edge A := by
  intro L J hL hJ u hu huJ
  obtain ⟨B, _, π, -, hker, -⟩ := exists_quotient hJ
  obtain ⟨W, hW, h0, h1⟩ := id hu
  obtain ⟨l, hl, hlW⟩ := exists_factorization W hW.unit h0 (by norm_num : (0 : ℝ) < 1 / 2)
  let b : List A := l.map fun v => v (1, ())
  have hb : (b.map fun v => 1 + v).prod = u := by
    rw [List.map_map]
    exact (hlW (1, ())).trans (h1 ())
  have key := pnull_of_decomposes (𝒞 := LocallyFD) (b := b) (ε := 1)
    (fun C _ hC L J hL hJ u hu huJ => LocallyFD.pnull hC (hL.inf hJ) hu.isUnit ⟨hu.mem, huJ⟩)
    hA hL hJ hker (fun v hv => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      exact (hl w hw).2.2 () L hL (fun t => hW.mem (t, ())) 1)
    (fun v hv => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      exact ((hl w hw).1 (1, ())).le)
    (by rwa [hb]) one_pos
    (fun E E' _ _ k q g h m hE hq _ _ _ hm hu _ _ =>
      LocallyFD.pnull (hE.quotient q hq) (hL.pull.img hq) hu (by rwa [add_sub_cancel_left]))
  rwa [hb] at key

theorem norm_hom {E B : Type*} [CStarAlgebra E] [CStarAlgebra B] {g : E →⋆ₙₐ[ℂ] B}
    (hg : Function.Injective g) (x : E) : ‖g x‖ = ‖x‖ := NonUnitalStarAlgHom.norm_map g hg x

theorem push_pow {E B : Type*} [CStarAlgebra E] [CStarAlgebra B] (g : E →⋆ₙₐ[ℂ] B) (x : E)
    (n : ℕ) : 1 + g ((1 + x) ^ n - 1) = (1 + g x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih, ← ComplexityRankValues.one_add_mul, add_sub_cancel_left]

theorem norm_pow_le_pow {B : Type*} [CStarAlgebra B] {a : B} {M : ℝ} (ha : ‖a‖ ≤ M) (n : ℕ) :
    ‖a ^ n‖ ≤ M ^ n := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  induction n with
  | zero => simpa using norm_one_le (A := B)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (by gcongr)

/-- Powers of `1 + z h` compared with powers inside a subalgebra with unit `P`. -/
theorem norm_pow_sub_le {B : Type*} [CStarAlgebra B] {a b P : B} {η : ℝ} (ha : ‖a‖ ≤ 2)
    (hb : ‖b‖ ≤ 2) (hP : ‖P‖ ≤ 1) (hbP : ∀ n : ℕ, P * (b ^ n * P) = b ^ n * P)
    (h : ‖(a - b) * P‖ ≤ η) (n : ℕ) : ‖a ^ n * P - b ^ n * P‖ ≤ n * 2 ^ n * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans h
  have hbn : ∀ n : ℕ, ‖b ^ n * P‖ ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simpa using hP
    | succ n ih =>
      rw [pow_succ', mul_assoc, pow_succ']
      exact (norm_mul_le _ _).trans (by gcongr)
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) * P - b ^ (n + 1) * P =
        a * (a ^ n * P - b ^ n * P) + (a - b) * P * (b ^ n * P) := by
      rw [mul_assoc (a - b), hbP, pow_succ', pow_succ']; noncomm_ring
    rw [e]
    calc _ ≤ 2 * (n * 2 ^ n * η) + η * 2 ^ n :=
          (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (by gcongr))
            ((norm_mul_le _ _).trans (by gcongr; exact hbn n)))
      _ ≤ (n + 1 : ℕ) * 2 ^ (n + 1) * η := by
          push_cast
          have : 0 ≤ (2 : ℝ) ^ n * η := by positivity
          rw [pow_succ]; nlinarith

/-- **The obstruction to complexity rank two.** -/
theorem RankLE.pnull_pow_two (hA : RankLE 2 A) {I₁ I₂ : NonUnitalStarSubalgebra ℂ A}
    (hI₁ : IsCIdeal I₁) (hI₂ : IsCIdeal I₂) {v : A} {ω : ℂ} {N : ℕ} (hω : ω ^ N = 1)
    (hωn : ‖ω - 1‖ ≤ 1 / 4) (hv : v ∈ I₁) (hv2 : v - (ω - 1) • (1 : A) ∈ I₂) (hvn : ‖v‖ ≤ 1 / 2) :
    PNull (I₁ ⊓ I₂) ((1 + v) ^ N) := by
  obtain ⟨B, _, π, -, hker, -⟩ := exists_quotient hI₂
  have hπv : π v = (ω - 1) • (1 : B) := by
    have := (hker _).2 hv2
    rwa [map_sub, map_smul, map_one, sub_eq_zero] at this
  have hb : ((List.replicate N v).map fun v => 1 + v).prod = (1 + v) ^ N := by
    rw [List.map_replicate, List.prod_replicate]
  have hcut : ∀ h : A, π (cutProd h (List.replicate N v)) = (1 + (ω - 1) • π h) ^ N := fun h => by
    rw [cutProd, List.map_replicate, List.prod_replicate, map_pow, map_add, map_one, map_mul, hπv,
      mul_smul_comm, mul_one]
  set c : ℝ := 2 ^ N * (N * 2 ^ N + 1) with hcdef
  have hc1 : 1 ≤ c := by
    have h1 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have h2 : (0 : ℝ) ≤ N * 2 ^ N := by positivity
    nlinarith
  have hε : 0 < 1 / (4 * c) := by positivity
  have hε1 : 1 / (4 * c) ≤ 1 / 4 := by gcongr; linarith
  have key := pnull_of_decomposes (𝒞 := RankLE 1) (b := List.replicate N v) (ε := 1 / (4 * c))
    (fun C _ hC => RankLE.edge hC) hA hI₁ hI₂ hker
    (fun w hw => by rwa [List.eq_of_mem_replicate hw])
    (fun w hw => by rwa [List.eq_of_mem_replicate hw]) (by
      rw [hb, ← hker, map_sub, map_pow, map_add, map_one, hπv]
      have : (1 : B) + (ω - 1) • (1 : B) = ω • (1 : B) := by module
      rw [this, smul_pow, one_pow, hω, one_smul, sub_self]) hε ?_
  · rwa [hb] at key
  intro E E' _ _ k q g h m hE hq hg hgq hh hm hu hs hy
  obtain ⟨y, hy⟩ := hy
  set ε := 1 / (4 * c) with hεdef
  have hE' : Edge E' := RankLE.edge (RankLE.quotient 1 E E' q hq hE)
  have hM : IsCIdeal (img q (pull k I₁)) := hI₁.pull.img hq
  set P := g 1 with hP
  have hPn : ‖P‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le g 1).trans norm_one_le
  have hgP : ∀ z, g z * P = g z := fun z => by rw [hP, ← map_mul, mul_one]
  have hPg : ∀ z, P * g z = g z := fun z => by rw [hP, ← map_mul, one_mul]
  have hy1 : ‖π h * P - g (q y)‖ ≤ ε := by
    have e : π h * P - g (q y) = π (h * k 1 - k y) := by
      rw [map_sub, map_mul, ← hgq, ← hgq, map_one]
    rw [e]; exact (norm_map_le π _).trans hy.le
  have hπh : ‖π h‖ ≤ 1 := (norm_map_le π h).trans hh
  have hyn : ‖g (q y)‖ ≤ 2 := by
    have e : g (q y) = π h * P - (π h * P - g (q y)) := by abel
    rw [e]
    calc _ ≤ 1 * 1 + ε := (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (by gcongr)) hy1)
      _ ≤ 2 := by linarith
  set x : E' := (ω - 1) • q y with hx
  have hxn : ‖x‖ ≤ 1 / 2 := by
    rw [hx, norm_smul, ← norm_hom hg]
    calc ‖ω - 1‖ * ‖g (q y)‖ ≤ 1 / 4 * 2 := by gcongr
      _ = 1 / 2 := by norm_num
  set a : B := 1 + (ω - 1) • π h with ha
  have han : ‖a‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have : ‖ω - 1‖ * ‖π h‖ ≤ 1 / 4 * 1 := by gcongr
    linarith [norm_one_le (A := B)]
  have hbn : ‖1 + g x‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_hom hg]
    linarith [norm_one_le (A := B)]
  have hbP : ∀ n : ℕ, (1 + g x) ^ n * P = g ((1 + x) ^ n) := fun n => by
    rw [← push_pow, add_mul, one_mul, hgP, map_sub, ← hP]; abel
  have hd := norm_pow_sub_le (η := ε) han hbn hPn (fun n => by rw [hbP, hPg]) (by
    have e : (a - (1 + g x)) * P = (ω - 1) • (π h * P - g (q y)) := by
      rw [ha, hx, map_smul, add_sub_add_left_eq_sub, sub_mul, smul_mul_assoc, smul_mul_assoc, hgP,
        smul_sub]
    rw [e, norm_smul]
    calc _ ≤ 1 / 4 * ε := by gcongr
      _ ≤ ε := by linarith) N
  rw [hcut] at hs
  have hnear : ‖(1 + x) ^ N - (1 + m)‖ ≤ (N * 2 ^ N + 1) * ε := by
    rw [← norm_hom hg, ← mul_one ((1 + x) ^ N - (1 + m)), map_mul, ← hP, map_sub, sub_mul, hgP,
      ← hbP, map_add, ← hP]
    have e : (1 + g x) ^ N * P - (P + g m) * P =
        (a ^ N - (1 + g m)) * P - (a ^ N * P - (1 + g x) ^ N * P) := by
      have : P * P = P := hPg 1
      rw [add_mul, sub_mul, add_mul, one_mul, this]; abel
    rw [e]
    calc _ ≤ ε * 1 + N * 2 ^ N * ε := (norm_sub_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (by gcongr)) hd)
      _ = _ := by ring
  have hux : IsUnit (1 + x) := isUnit_one_add_half hxn
  have hinv : ‖Ring.inverse (1 + x) ^ N‖ ≤ 2 ^ N :=
    norm_pow_le_pow (norm_inverse_one_add_le hxn) N
  have hsmall : 2 ^ N * ((N * 2 ^ N + 1) * ε) = 1 / 4 := by
    rw [hεdef, ← mul_assoc, ← hcdef]; field_simp
  have hinv' : ‖Ring.inverse (1 + m)‖ ≤ 2 * 2 ^ N :=
    norm_inverse_le_of_near (a := (1 + x) ^ N) (b := 1 + m)
      (pow_mul_pow_eq_one N (Ring.inverse_mul_cancel _ hux)) (Ring.mul_inverse_cancel _ hu)
      hinv (by positivity) (by rw [hsmall]; norm_num) hnear
  have h1 : PNull ⊤ (1 + m) := PNull.of_near isCIdeal_top hu NonUnitalStarAlgebra.mem_top
    (pnull_pow isCIdeal_top (x := x) NonUnitalStarAlgebra.mem_top (by linarith) N) (by
      calc _ ≤ (N * 2 ^ N + 1) * ε * (2 * 2 ^ N) := by gcongr
        _ = 2 * (2 ^ N * ((N * 2 ^ N + 1) * ε)) := by ring
        _ < 1 := by rw [hsmall]; norm_num)
  exact (hE' ⊤ _ isCIdeal_top hM _ h1 (by rwa [add_sub_cancel_left])).mono inf_le_right

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
