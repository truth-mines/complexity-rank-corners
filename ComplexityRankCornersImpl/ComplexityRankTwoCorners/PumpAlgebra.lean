module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-!
# The algebra of the pump projection

Let `P` be an idempotent and let `W₁`, `W₂` be two involutions that exchange `P` and `1 - P`. With
suitable commuting coefficients `p = d P + (1 - d) (1 - P) + s₁ W₁ + s₂ W₂` is an idempotent. We cut
`p` along an idempotent `χ` that commutes with `P` and `W₁`, whereas `χ + e` commutes with `W₂`. The
result `X` satisfies `X² = X + κ e`.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

/-- The operators and the coefficients of the pump. The coefficient `d` stands for `c²`. -/
structure Pump (R M : Type*) [CommRing R] [Ring M] [Algebra R M] where
  /-- The idempotent. -/
  P : M
  /-- The first involution. -/
  W₁ : M
  /-- The second involution. -/
  W₂ : M
  /-- The cut. -/
  χ : M
  /-- The defect of the cut. -/
  e : M
  /-- The weight of `P`. -/
  d : R
  /-- The coefficient of `W₁`. -/
  s₁ : R
  /-- The coefficient of `W₂`. -/
  s₂ : R
  /-- The coefficient of `e`. -/
  b : R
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
  ss : s₁ * s₂ = 0
  sq : s₁ ^ 2 + s₂ ^ 2 = d * (1 - d)
  bs₁ : b * s₁ = 0
  bs₂ : b * s₂ = (1 - d) * s₂
  bd : b * d = s₂ ^ 2

namespace Pump

variable {R M : Type*} [CommRing R] [Ring M] [Algebra R M] (T : Pump R M)

/-- The pump projection. -/
def p : M := (1 - T.d) • (1 : M) + (2 * T.d - 1) • T.P + T.s₁ • T.W₁ + T.s₂ • T.W₂

/-- The cut projection. -/
def X : M := (1 - T.d) • T.χ + (2 * T.d - 1) • (T.P * T.χ) + T.s₁ • (T.W₁ * T.χ) +
  T.s₂ • (T.W₂ * T.χ) + T.s₂ • (T.W₂ * T.e) + T.b • T.e

theorem p_mul_p : T.p * T.p = T.p := by
  simp only [p, mul_add, add_mul, smul_mul_smul_comm, one_mul, mul_one, T.PP, T.WW₁, T.WW₂, T.PW₁,
    T.PW₂]
  linear_combination (norm := module) T.sq • (1 : M) + T.ss • (T.W₁ * T.W₂ + T.W₂ * T.W₁)

theorem PP' (x : M) : T.P * (T.P * x) = T.P * x := by rw [← mul_assoc, T.PP]

theorem WW₁' (x : M) : T.W₁ * (T.W₁ * x) = x := by rw [← mul_assoc, T.WW₁, one_mul]

theorem WW₂' (x : M) : T.W₂ * (T.W₂ * x) = x := by rw [← mul_assoc, T.WW₂, one_mul]

theorem PW₁' (x : M) : T.P * (T.W₁ * x) = T.W₁ * x - T.W₁ * (T.P * x) := by
  rw [← mul_assoc, T.PW₁, sub_mul, mul_assoc]

theorem PW₂' (x : M) : T.P * (T.W₂ * x) = T.W₂ * x - T.W₂ * (T.P * x) := by
  rw [← mul_assoc, T.PW₂, sub_mul, mul_assoc]

theorem p_mul_X : T.p * T.X = T.X := by
  simp only [p, X, mul_add, add_mul, smul_mul_smul_comm, one_mul, T.PP', T.WW₁', T.WW₂', T.PW₁',
    T.PW₂', T.Pe, mul_zero, sub_zero, smul_zero, add_zero]
  linear_combination (norm := module) T.sq • T.χ + T.bs₂ • (T.W₂ * T.e) - T.bd • T.e +
    T.bs₁ • (T.W₁ * T.e) +
    T.ss • (T.W₁ * (T.W₂ * T.χ) + T.W₁ * (T.W₂ * T.e) + T.W₂ * (T.W₁ * T.χ))

theorem X_eq : T.X = T.p * (T.χ + T.e) - (1 - T.d - T.b) • T.e - T.s₁ • (T.W₁ * T.e) := by
  simp only [p, X, mul_add, add_mul, smul_mul_assoc, one_mul, T.Pe, smul_zero]
  module

theorem cut_mul_X : (T.χ + T.e) * T.X = T.X := by
  have h1 : T.e * (T.W₁ * T.χ) = 0 := by rw [← T.χW₁, ← mul_assoc, T.eχ, zero_mul]
  have h2 : T.χ * (T.W₁ * T.χ) = T.W₁ * T.χ := by rw [← mul_assoc, T.χW₁, mul_assoc, T.χχ]
  have h3 : T.χ * (T.P * T.χ) = T.P * T.χ := by rw [← mul_assoc, T.χP, mul_assoc, T.χχ]
  have h4 : T.e * (T.P * T.χ) = 0 := by rw [← mul_assoc, T.eP, zero_mul]
  have h5 : (T.χ + T.e) * (T.χ + T.e) = T.χ + T.e := by
    rw [mul_add, add_mul, add_mul, T.χχ, T.eχ, T.χe, T.ee]; abel
  have h6 : (T.χ + T.e) * (T.W₂ * T.χ + T.W₂ * T.e) = T.W₂ * T.χ + T.W₂ * T.e := by
    rw [← mul_add, ← mul_assoc, T.χW₂, mul_assoc, h5]
  have hX : T.X = (1 - T.d) • T.χ + (2 * T.d - 1) • (T.P * T.χ) + T.s₁ • (T.W₁ * T.χ) +
      T.s₂ • (T.W₂ * T.χ + T.W₂ * T.e) + T.b • T.e := by rw [X]; module
  rw [hX, mul_add, mul_add, mul_smul_comm, mul_smul_comm T.b, h6, mul_add, mul_add, mul_smul_comm,
    mul_smul_comm, mul_smul_comm, add_mul, add_mul, add_mul, add_mul, h1, h2, h3, h4, T.χχ, T.eχ,
    T.χe, T.ee]
  simp only [add_zero, zero_add]

theorem e_mul_X : T.e * T.X = T.s₂ • (T.e * T.W₂) + T.b • T.e := by
  have h1 : T.e * (T.W₁ * T.χ) = 0 := by rw [← T.χW₁, ← mul_assoc, T.eχ, zero_mul]
  have h4 : T.e * (T.P * T.χ) = 0 := by rw [← mul_assoc, T.eP, zero_mul]
  have h6 : T.e * (T.W₂ * T.χ) + T.e * (T.W₂ * T.e) = T.e * T.W₂ := by
    rw [← mul_add, ← mul_add, ← T.χW₂, ← mul_assoc, mul_add, T.eχ, T.ee, zero_add]
  rw [← h6, X]
  simp only [mul_add, mul_smul_comm, h1, h4, T.eχ, T.ee, smul_zero, zero_add, smul_add]

theorem X_mul_e : T.X * T.e = T.s₂ • (T.W₂ * T.e) + T.b • T.e := by
  simp only [X, add_mul, smul_mul_assoc, mul_assoc, T.χe, T.ee, mul_zero, smul_zero, zero_add]

/-- `X` is idempotent up to a multiple of `e`. -/
theorem X_mul_X : T.X * T.X = T.X + (T.b ^ 2 - (1 - T.d) * T.b) • T.e := by
  nth_rewrite 1 [X_eq]
  rw [sub_mul, sub_mul, mul_assoc, cut_mul_X, p_mul_X, smul_mul_assoc, smul_mul_assoc, mul_assoc,
    e_mul_X, mul_add, mul_smul_comm, mul_smul_comm]
  linear_combination (norm := module) T.bs₂ • (T.e * T.W₂) - T.ss • (T.W₁ * (T.e * T.W₂)) -
    T.bs₁ • (T.W₁ * T.e)

theorem p_mul_e {δ : R} (h : δ * T.d = 0) (h₁ : δ * T.s₁ = 0) (h₂ : δ * T.s₂ = 0) :
    T.p * (δ • T.e) = δ • T.e := by
  simp only [p, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, T.Pe, smul_zero]
  linear_combination (norm := module) -(h • T.e) + h₁ • (T.W₁ * T.e) + h₂ • (T.W₂ * T.e)

theorem X_eq' : T.X = (1 - T.d) • T.χ + (2 * T.d - 1) • (T.χ * T.P) + T.s₁ • (T.χ * T.W₁) +
    T.s₂ • (T.χ * T.W₂) + T.s₂ • (T.e * T.W₂) + T.b • T.e := by
  have h : T.χ * T.W₂ + T.e * T.W₂ = T.W₂ * T.χ + T.W₂ * T.e := by
    rw [← add_mul, T.χW₂, mul_add]
  rw [X, T.χP, T.χW₁]
  linear_combination (norm := module) -(T.s₂ • h)

theorem X_mul_p : T.X * T.p = T.X := by
  have a1 : ∀ x, x * T.P * T.P = x * T.P := fun x => by rw [mul_assoc, T.PP]
  have a2 : ∀ x, x * T.W₁ * T.W₁ = x := fun x => by rw [mul_assoc, T.WW₁, mul_one]
  have a3 : ∀ x, x * T.W₂ * T.W₂ = x := fun x => by rw [mul_assoc, T.WW₂, mul_one]
  have a4 : ∀ x, x * T.W₁ * T.P = x * T.W₁ - x * T.P * T.W₁ := fun x => by
    rw [mul_assoc x T.P, T.PW₁, mul_sub, mul_assoc]; abel
  have a5 : ∀ x, x * T.W₂ * T.P = x * T.W₂ - x * T.P * T.W₂ := fun x => by
    rw [mul_assoc x T.P, T.PW₂, mul_sub, mul_assoc]; abel
  rw [X_eq', p]
  simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, a1, a2, a3, a4, a5, T.eP, zero_mul,
    sub_zero, smul_zero, add_zero]
  linear_combination (norm := module) T.sq • T.χ + T.bs₂ • (T.e * T.W₂) - T.bd • T.e +
    T.bs₁ • (T.e * T.W₁) +
    T.ss • (T.χ * T.W₁ * T.W₂ + T.χ * T.W₂ * T.W₁ + T.e * T.W₂ * T.W₁)

theorem e_mul_p {δ : R} (h : δ * T.d = 0) (h₁ : δ * T.s₁ = 0) (h₂ : δ * T.s₂ = 0) :
    δ • T.e * T.p = δ • T.e := by
  simp only [p, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, T.eP, smul_zero]
  linear_combination (norm := module) -(h • T.e) + h₁ • (T.e * T.W₁) + h₂ • (T.e * T.W₂)

/-- Products of elements of the form `1 + (w - 1) X + δ e`. -/
theorem mul_formula {w w' δ δ' : R} (h : δ * T.s₂ = 0) (h' : δ' * T.s₂ = 0) :
    (1 + (w - 1) • T.X + δ • T.e) * (1 + (w' - 1) • T.X + δ' • T.e) =
      1 + (w * w' - 1) • T.X + (δ + δ' + (w - 1) * (δ' * T.b) + (w' - 1) * (δ * T.b) + δ * δ' +
        (w - 1) * (w' - 1) * (T.b ^ 2 - (1 - T.d) * T.b)) • T.e := by
  simp only [mul_add, add_mul, smul_mul_smul_comm, one_mul, mul_one, T.X_mul_X, T.X_mul_e,
    T.e_mul_X, T.ee]
  linear_combination (norm := module) (w - 1) • (h' • (T.W₂ * T.e)) + (w' - 1) • (h • (T.e * T.W₂))

/-- The projection `p` is full. -/
theorem full : T.P * T.p * T.P + T.W₁ * (1 - T.P) * T.p * ((1 - T.P) * T.W₁) +
    (T.W₁ * T.P * T.p * (T.P * T.W₁) + (1 - T.P) * T.p * (1 - T.P)) = 1 := by
  have h1 : T.P * T.p * T.P = T.d • T.P := by
    simp only [p, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, T.PP, T.PW₁, T.PW₂,
      sub_mul, mul_assoc, sub_self, smul_zero]
    module
  have h2 : (1 - T.P) * T.p * (1 - T.P) = (1 - T.d) • (1 - T.P) := by
    simp only [p, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, T.PP, T.PW₁,
      T.PW₂, sub_mul, mul_sub, mul_assoc]
    module
  have h3 : T.W₁ * T.P * T.W₁ = 1 - T.P := by
    rw [mul_assoc, T.PW₁, mul_sub, T.WW₁, ← mul_assoc, T.WW₁, one_mul]
  have e1 : T.W₁ * (1 - T.P) * T.p * ((1 - T.P) * T.W₁) =
      T.W₁ * ((1 - T.P) * T.p * (1 - T.P)) * T.W₁ := by noncomm_ring
  have e2 : T.W₁ * T.P * T.p * (T.P * T.W₁) = T.W₁ * (T.P * T.p * T.P) * T.W₁ := by noncomm_ring
  have h4 : T.W₁ * (1 - T.P) * T.W₁ = T.P := by
    rw [mul_sub, mul_one, sub_mul, T.WW₁, h3, sub_sub_cancel]
  rw [e1, e2, h1, h2, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h3, h4]
  module

end Pump

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
