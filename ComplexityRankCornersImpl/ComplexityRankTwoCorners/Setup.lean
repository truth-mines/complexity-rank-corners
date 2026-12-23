module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Corner
public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.Coefficients
public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.Obstruction
public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.PumpAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The pump projection in a C⋆-algebra

From a unitary `u` and operators `P`, `W₁`, `W₂`, `χ`, `e` that commute with `u` we obtain a full
projection `p`. If the corner of `p` has complexity rank at most two, or if the algebra itself has
complexity rank at most one, then `1 + (u - 1) e` is null-homotopic in `1 + J₁ ⊓ J₂` for two ideals
`J₁` and `J₂`.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

open ComplexityRankValues ComplexityRankCorners

universe u

/-- The inclusion of the circle. -/
def idFn : C(Circ, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The functional calculus of a unitary element. -/
theorem exists_calculus {A : Type*} [CStarAlgebra A] {u : A} (hu : u ∈ unitary A) :
    ∃ Φ : C(Circ, ℂ) →⋆ₐ[ℂ] A, Φ idFn = u ∧
      ∀ b, Commute u b → Commute (star u) b → ∀ f, Commute (Φ f) b := by
  have hn : IsStarNormal u := ⟨by
    rw [Commute, SemiconjBy, (Unitary.mem_iff.1 hu).1, (Unitary.mem_iff.1 hu).2]⟩
  let r : C(spectrum ℂ u, Circ) :=
    ⟨fun x => ⟨x, spectrum.subset_circle_of_unitary hu x.2⟩, by fun_prop⟩
  refine ⟨(cfcHom hn).comp (ContinuousMap.compStarAlgHom' ℂ ℂ r), ?_, fun b h1 h2 f =>
    Commute.cfcHom hn h1 h2 _⟩
  exact cfcHom_id hn

/-- The operators of the pump. -/
structure Setup (A : Type u) [CStarAlgebra A] where
  /-- The unitary element. -/
  u : A
  /-- The projection. -/
  P : A
  /-- The first involution. -/
  W₁ : A
  /-- The second involution. -/
  W₂ : A
  /-- The cut. -/
  χ : A
  /-- The defect of the cut. -/
  e : A
  hu : u ∈ unitary A
  uP : Commute u P
  uW₁ : Commute u W₁
  uW₂ : Commute u W₂
  uχ : Commute u χ
  ue : Commute u e
  sP : star P = P
  sW₁ : star W₁ = W₁
  sW₂ : star W₂ = W₂
  sχ : star χ = χ
  se : star e = e
  PP : P * P = P
  WW₁ : W₁ * W₁ = 1
  WW₂ : W₂ * W₂ = 1
  PW₁ : P * W₁ = W₁ - W₁ * P
  PW₂ : P * W₂ = W₂ - W₂ * P
  χχ : χ * χ = χ
  ee : e * e = e
  χe : χ * e = 0
  eχ : e * χ = 0
  Pe : P * e = 0
  χP : χ * P = P * χ
  eP : e * P = 0
  χW₁ : χ * W₁ = W₁ * χ
  χW₂ : (χ + e) * W₂ = W₂ * (χ + e)

namespace Setup

variable {A : Type u} [CStarAlgebra A] (S : Setup A)

/-- The functional calculus of `u`. -/
noncomputable def Φ : C(Circ, ℂ) →⋆ₐ[ℂ] A := (exists_calculus S.hu).choose

theorem Φ_id : S.Φ idFn = S.u := (exists_calculus S.hu).choose_spec.1

theorem Φ_comm {b : A} (h : Commute S.u b) (hb : star b = b) (f : C(Circ, ℂ)) :
    Commute (S.Φ f) b :=
  (exists_calculus S.hu).choose_spec.2 b h (by have := h.star_star; rwa [hb] at this) f

/-- The elements that commute with the functions of `u`. -/
noncomputable def Cen : Subalgebra ℂ A := Subalgebra.centralizer ℂ (Set.range S.Φ)

theorem mem_cen {b : A} (h : ∀ f, Commute (S.Φ f) b) : b ∈ S.Cen :=
  Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ ⟨f, rfl⟩; exact h f)

/-- The functions of `u` as elements of `Cen`. -/
noncomputable def ΦC : C(Circ, ℂ) →+* S.Cen :=
  (S.Φ : C(Circ, ℂ) →+* A).codRestrict S.Cen fun f => S.mem_cen fun g => by
    rw [Commute, SemiconjBy]
    change S.Φ g * S.Φ f = S.Φ f * S.Φ g
    rw [← map_mul, ← map_mul, mul_comm]

noncomputable instance : Algebra C(Circ, ℂ) S.Cen :=
  S.ΦC.toAlgebra' fun f x => Subtype.ext
    (Subalgebra.mem_centralizer_iff ℂ |>.1 x.2 _ ⟨f, rfl⟩)

/-- The operators and the coefficients of the pump. -/
noncomputable def pump : Pump C(Circ, ℂ) S.Cen where
  P := ⟨S.P, S.mem_cen (S.Φ_comm S.uP S.sP)⟩
  W₁ := ⟨S.W₁, S.mem_cen (S.Φ_comm S.uW₁ S.sW₁)⟩
  W₂ := ⟨S.W₂, S.mem_cen (S.Φ_comm S.uW₂ S.sW₂)⟩
  χ := ⟨S.χ, S.mem_cen (S.Φ_comm S.uχ S.sχ)⟩
  e := ⟨S.e, S.mem_cen (S.Φ_comm S.ue S.se)⟩
  d := dFn
  s₁ := s₁Fn
  s₂ := s₂Fn
  b := bFn
  PP := Subtype.ext S.PP
  WW₁ := Subtype.ext S.WW₁
  WW₂ := Subtype.ext S.WW₂
  PW₁ := Subtype.ext S.PW₁
  PW₂ := Subtype.ext S.PW₂
  χχ := Subtype.ext S.χχ
  ee := Subtype.ext S.ee
  χe := Subtype.ext S.χe
  eχ := Subtype.ext S.eχ
  Pe := Subtype.ext S.Pe
  χP := Subtype.ext S.χP
  eP := Subtype.ext S.eP
  χW₁ := Subtype.ext S.χW₁
  χW₂ := Subtype.ext S.χW₂
  ss := fn_ss
  sq := fn_sq
  bs₁ := fn_bs₁
  bs₂ := fn_bs₂
  bd := fn_bd

/-- The pump projection. -/
noncomputable def p : A := (S.pump.p : S.Cen)

theorem p_eq : S.p = S.Φ (1 - dFn) * 1 + S.Φ (2 * dFn - 1) * S.P + S.Φ s₁Fn * S.W₁ +
    S.Φ s₂Fn * S.W₂ := rfl

theorem isStarProjection_p : IsStarProjection S.p where
  isIdempotentElem := congrArg Subtype.val S.pump.p_mul_p
  isSelfAdjoint := by
    have h : ∀ {f : C(Circ, ℂ)} {b : A}, star f = f → Commute S.u b → star b = b →
        star (S.Φ f * b) = S.Φ f * b := fun hf hu hb => by
      rw [star_mul, hb, ← map_star, hf, (S.Φ_comm hu hb _).eq]
    have h1 : star dFn = dFn := star_realFn _ _
    have h2 : star (1 - dFn) = 1 - dFn := by rw [star_sub, star_one, h1]
    have h3 : star (2 * dFn - 1) = 2 * dFn - 1 := by
      rw [star_sub, star_one, star_mul, h1, star_ofNat, mul_comm]
    have h4 : star s₁Fn = s₁Fn := star_realFn _ _
    have h5 : star s₂Fn = s₂Fn := star_realFn _ _
    rw [IsSelfAdjoint, p_eq, star_add, star_add, star_add, h h2 (Commute.one_right _) (star_one A),
      h h3 S.uP S.sP, h h4 S.uW₁ S.sW₁, h h5 S.uW₂ S.sW₂]

/-- The projection `p` is full. -/
theorem full : ∃ a b : Fin 4 → A, ∑ i, a i * S.p * b i = 1 := by
  refine ⟨![S.P, S.W₁ * (1 - S.P), S.W₁ * S.P, 1 - S.P],
    ![S.P, (1 - S.P) * S.W₁, S.P * S.W₁, 1 - S.P], ?_⟩
  have h : S.P * S.p * S.P + S.W₁ * (1 - S.P) * S.p * ((1 - S.P) * S.W₁) +
      (S.W₁ * S.P * S.p * (S.P * S.W₁) + (1 - S.P) * S.p * (1 - S.P)) = 1 :=
    congrArg Subtype.val S.pump.full
  refine Eq.trans ?_ h
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  abel

/-! ### The exponentials of the cut -/

/-- The logarithmic derivative of the exponentials. -/
noncomputable def V (t : ℝ) : S.Cen :=
  algebraMap ℂ C(Circ, ℂ) (ex t - 1) • S.pump.X + δFn t • S.pump.e

theorem one_add_V_mul (s t : ℝ) : (1 + S.V s) * (1 + S.V t) = 1 + S.V (s + t) := by
  have h : ∀ t, algebraMap ℂ C(Circ, ℂ) (ex t - 1) = algebraMap ℂ C(Circ, ℂ) (ex t) - 1 :=
    fun t => by rw [map_sub, map_one]
  have key := S.pump.mul_formula (w := algebraMap ℂ C(Circ, ℂ) (ex s))
    (w' := algebraMap ℂ C(Circ, ℂ) (ex t)) (δFn_mul_s₂ s) (δFn_mul_s₂ t)
  rw [← h, ← h, ← map_mul, ← ex_add, ← h] at key
  have e : δFn (s + t) = δFn s + δFn t +
      algebraMap ℂ C(Circ, ℂ) (ex s - 1) * (δFn t * S.pump.b) +
      algebraMap ℂ C(Circ, ℂ) (ex t - 1) * (δFn s * S.pump.b) + δFn s * δFn t +
      algebraMap ℂ C(Circ, ℂ) (ex s - 1) * algebraMap ℂ C(Circ, ℂ) (ex t - 1) *
        (S.pump.b ^ 2 - (1 - S.pump.d) * S.pump.b) := δFn_add s t
  rw [← e] at key
  simp only [V, ← add_assoc]
  exact key

theorem V_zero : S.V 0 = 0 := by
  rw [V, ex_zero, sub_self, map_zero, zero_smul, δFn_zero, zero_smul, add_zero]

theorem V_one : S.V 1 = δFn 1 • S.pump.e := by
  rw [V, ex_one, sub_self, map_zero, zero_smul, zero_add]

theorem one_add_V_pow (t : ℝ) (n : ℕ) : (1 + S.V t) ^ n = 1 + S.V (n * t) := by
  induction n with
  | zero => simp [V_zero]
  | succ n ih => rw [pow_succ, ih, one_add_V_mul]; congr 2; push_cast; ring

theorem p_mul_V (t : ℝ) : S.pump.p * S.V t = S.V t := by
  rw [V, mul_add, mul_smul_comm, S.pump.p_mul_X,
    S.pump.p_mul_e (δFn_mul_d t) (δFn_mul_s₁ t) (δFn_mul_s₂ t)]

theorem V_mul_p (t : ℝ) : S.V t * S.pump.p = S.V t := by
  rw [V, add_mul, smul_mul_assoc, S.pump.X_mul_p,
    S.pump.e_mul_p (δFn_mul_d t) (δFn_mul_s₁ t) (δFn_mul_s₂ t)]

theorem coe_V (t : ℝ) : (S.V t : A) = (ex t - 1) • (S.pump.X : A) + S.Φ (δFn t) * S.e := by
  change S.Φ (algebraMap ℂ C(Circ, ℂ) (ex t - 1)) * (S.pump.X : A) + _ = _
  rw [AlgHomClass.commutes, ← Algebra.smul_def]
  rfl

theorem norm_V_le (t : ℝ) :
    ‖(S.V t : A)‖ ≤ 4 * Real.pi * |t| * (‖(S.pump.X : A)‖ + ‖S.e‖) := by
  rw [coe_V]
  calc _ ≤ 2 * Real.pi * |t| * ‖(S.pump.X : A)‖ + 4 * Real.pi * |t| * ‖S.e‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans ?_))
        · rw [norm_smul]; gcongr; exact norm_ex_sub_one_le t
        · gcongr
          exact (NonUnitalStarAlgHom.norm_apply_le S.Φ _).trans (norm_δFn_le t)
    _ ≤ 4 * Real.pi * |t| * ‖(S.pump.X : A)‖ + 4 * Real.pi * |t| * ‖S.e‖ := by
        gcongr; norm_num
    _ = _ := by ring

/-! ### The ideals -/

variable {S} {J₁ J₂ : NonUnitalStarSubalgebra ℂ A} (h₁ : IsCIdeal J₁) (h₂ : IsCIdeal J₂)
  (hχ : S.χ ∈ J₁) (he₁ : S.e ∈ J₁) (he₂ : S.e ∈ J₂) (hc : 1 - (S.χ + S.e) ∈ J₂)

include h₁ hχ he₁ in
theorem X_mem : (S.pump.X : A) ∈ J₁ := by
  have h : (S.pump.X : A) = S.Φ (1 - dFn) * S.χ + S.Φ (2 * dFn - 1) * (S.P * S.χ) +
      S.Φ s₁Fn * (S.W₁ * S.χ) + S.Φ s₂Fn * (S.W₂ * S.χ) + S.Φ s₂Fn * (S.W₂ * S.e) +
      S.Φ bFn * S.e := rfl
  rw [h]
  have m := h₁.mul_left
  exact add_mem (add_mem (add_mem (add_mem (add_mem (m _ _ hχ) (m _ _ (m _ _ hχ)))
    (m _ _ (m _ _ hχ))) (m _ _ (m _ _ hχ))) (m _ _ (m _ _ he₁))) (m _ _ he₁)

include h₂ he₂ hc in
theorem p_sub_X_mem : (S.pump.X : A) - S.p ∈ J₂ := by
  have h : (S.pump.X : A) = S.p * (S.χ + S.e) - S.Φ (1 - dFn - bFn) * S.e -
      S.Φ s₁Fn * (S.W₁ * S.e) := congrArg Subtype.val S.pump.X_eq
  have e : (S.pump.X : A) - S.p = -(S.p * (1 - (S.χ + S.e))) - S.Φ (1 - dFn - bFn) * S.e -
      S.Φ s₁Fn * (S.W₁ * S.e) := by rw [h, mul_sub, mul_one]; abel
  rw [e]
  have m := h₂.mul_left
  exact sub_mem (sub_mem (neg_mem (m _ _ hc)) (m _ _ he₂)) (m _ _ (m _ _ he₂))

include h₁ hχ he₁ in
theorem V_mem (t : ℝ) : (S.V t : A) ∈ J₁ := by
  rw [coe_V]
  exact add_mem (SMulMemClass.smul_mem _ (X_mem h₁ hχ he₁)) (h₁.mul_left _ _ he₁)

include h₂ he₂ hc in
theorem V_sub_mem (t : ℝ) : (S.V t : A) - (ex t - 1) • S.p ∈ J₂ := by
  have e : (S.V t : A) - (ex t - 1) • S.p =
      (ex t - 1) • ((S.pump.X : A) - S.p) + S.Φ (δFn t) * S.e := by
    rw [coe_V, smul_sub]; abel
  rw [e]
  exact add_mem (SMulMemClass.smul_mem _ (p_sub_X_mem h₂ he₂ hc)) (h₂.mul_left _ _ he₂)

/-- The end point of the exponentials is homotopic to `1 + (u - 1) e`. -/
theorem pnull_of_V_one {J : NonUnitalStarSubalgebra ℂ A} (hJ : IsCIdeal J) (he : S.e ∈ J)
    (h : PNull J (1 + (S.V 1 : A))) : PNull J (1 + (S.u - 1) * S.e) := by
  let f : C(I, C(Circ, ℂ)) := ⟨fun s => ((1 - ((s : ℝ) : ℂ)) • (1 + δFn 1) + ((s : ℝ) : ℂ) • idFn),
    by fun_prop⟩
  have hf : ∀ s, IsUnit (f s) := fun s =>
    ContinuousMap.isUnit_iff_forall_ne_zero _ |>.2 fun z => line_ne_zero s.2.1 s.2.2 z
  have hmul : ∀ a b : C(Circ, ℂ), (1 + S.Φ (a - 1) * S.e) * (1 + S.Φ (b - 1) * S.e) =
      1 + S.Φ (a * b - 1) * S.e := fun a b => by
    have e1 : S.e * (S.Φ (b - 1) * S.e) = S.Φ (b - 1) * S.e := by
      rw [← mul_assoc, ← (S.Φ_comm S.ue S.se _).eq, mul_assoc, S.ee]
    have e2 : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by ring
    have e3 : (1 + S.Φ (a - 1) * S.e) * (1 + S.Φ (b - 1) * S.e) = 1 + S.Φ (a - 1) * S.e +
        S.Φ (b - 1) * S.e + S.Φ (a - 1) * (S.e * (S.Φ (b - 1) * S.e)) := by noncomm_ring
    rw [e3, e1, e2, map_add, map_add, map_mul]
    noncomm_ring
  have key := PNull.of_homotopic hJ
    ⟨fun s => 1 + S.Φ (f s - 1) * S.e, by
      have := continuous_starHom S.Φ
      fun_prop⟩ (fun s => by
      obtain ⟨⟨a, a', q1, q2⟩, ha⟩ := hf s
      replace ha : a = f s := ha
      change IsUnit (1 + S.Φ (f s - 1) * S.e)
      rw [← ha]
      refine ⟨⟨1 + S.Φ (a - 1) * S.e, 1 + S.Φ (a' - 1) * S.e, ?_, ?_⟩, rfl⟩
      · rw [hmul, q1, sub_self, map_zero, zero_mul, add_zero]
      · rw [hmul, q2, sub_self, map_zero, zero_mul, add_zero]) (fun s => by
      change 1 + S.Φ (f s - 1) * S.e - 1 ∈ J
      rw [add_sub_cancel_left]
      exact hJ.mul_left _ _ he) (by
      change PNull J (1 + S.Φ (f 0 - 1) * S.e)
      have e : f 0 - 1 = δFn 1 := by
        change (1 - (((0 : I) : ℝ) : ℂ)) • (1 + δFn 1) + (((0 : I) : ℝ) : ℂ) • idFn - 1 = _
        simp
      rw [e]
      rw [V_one] at h
      exact h)
  have e : f 1 - 1 = idFn - 1 := by
    change (1 - (((1 : I) : ℝ) : ℂ)) • (1 + δFn 1) + (((1 : I) : ℝ) : ℂ) • idFn - 1 = _
    simp
  change PNull J (1 + S.Φ (f 1 - 1) * S.e) at key
  rwa [e, map_sub, Φ_id, map_one] at key

variable (S) in
theorem exists_small : ∃ N : ℕ, 0 < N ∧ ‖(S.V (1 / N) : A)‖ ≤ 1 / 2 ∧ ‖ex (1 / N) - 1‖ ≤ 1 / 4 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.pi * (‖(S.pump.X : A)‖ + ‖S.e‖) * 2 +
    2 * Real.pi * 4)
  have h0 : 0 ≤ 4 * Real.pi * (‖(S.pump.X : A)‖ + ‖S.e‖) * 2 := by positivity
  have h1 : 0 < 2 * Real.pi * 4 := by positivity
  have hN0 : (0 : ℝ) < N := by linarith
  have ha : |(1 / N : ℝ)| = 1 / N := abs_of_pos (by positivity)
  refine ⟨N, by exact_mod_cast hN0, (S.norm_V_le _).trans ?_, (norm_ex_sub_one_le _).trans ?_⟩
  · rw [ha, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hN0]; linarith
  · rw [ha, mul_one_div, div_le_iff₀ hN0]; linarith

theorem V_pow_eq {N : ℕ} (hN : 0 < N) : (1 + (S.V (1 / N) : A)) ^ N = 1 + (S.V 1 : A) := by
  have h : (1 + S.V (1 / N)) ^ N = 1 + S.V 1 := by
    rw [one_add_V_pow, mul_one_div_cancel (by exact_mod_cast hN.ne')]
  exact congrArg Subtype.val h

include h₁ h₂ hχ he₁ he₂ hc in
/-- **The obstruction for the corner.** -/
theorem pnull_of_corner (hB : RankLE 2 (Corner S.isStarProjection_p)) :
    PNull (J₁ ⊓ J₂) (1 + (S.u - 1) * S.e) := by
  obtain ⟨N, hN, hn, hω⟩ := S.exists_small
  set t : ℝ := 1 / N
  let i := Corner.incl S.isStarProjection_p
  let v : Corner S.isStarProjection_p := Corner.mk (S.V t : A)
    ⟨congrArg Subtype.val (S.p_mul_V t), congrArg Subtype.val (S.V_mul_p t)⟩
  have hiv : i v = S.V t := rfl
  have key := RankLE.pnull_pow_two hB (I₁ := pull i J₁) (I₂ := pull i J₂) (v := v) (ω := ex t)
    (N := N) h₁.pull h₂.pull (by
      rw [← ex_natCast_mul, mul_one_div_cancel (by exact_mod_cast hN.ne'), ex_one]) hω
    (mem_pull.2 (V_mem h₁ hχ he₁ t)) (mem_pull.2 (V_sub_mem h₂ he₂ hc t)) hn
  have h3 : PNull (J₁ ⊓ J₂) (1 + i ((1 + v) ^ N - 1)) :=
    PNull.push (key.mono fun x hx => mem_pull_inf.2 hx)
  rw [push_pow, hiv, V_pow_eq hN] at h3
  exact pnull_of_V_one (h₁.inf h₂) ⟨he₁, he₂⟩ h3

include h₁ h₂ hχ he₁ he₂ in
/-- **The obstruction for the algebra.** -/
theorem pnull_of_rank_one (hA : RankLE 1 A) : PNull (J₁ ⊓ J₂) (1 + (S.u - 1) * S.e) := by
  obtain ⟨N, hN, hn, -⟩ := S.exists_small
  have h3 := pnull_pow h₁ (V_mem h₁ hχ he₁ (1 / N)) (by linarith) N
  rw [V_pow_eq hN] at h3
  refine pnull_of_V_one (h₁.inf h₂) ⟨he₁, he₂⟩ (RankLE.edge hA J₁ J₂ h₁ h₂ _ h3 ?_)
  rw [add_sub_cancel_left, V_one]
  exact h₂.mul_left _ _ he₂

end Setup

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
