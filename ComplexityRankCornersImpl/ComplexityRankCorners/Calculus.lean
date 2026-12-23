module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Asymptotic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Functional calculus of sequences of self-adjoint contractions

A sequence `a` of self-adjoint contractions gives a homomorphism `f ↦ a.hom f` from the continuous
functions on the line to `Q A`. If `a x = x b` in `Q A`, then `f(a) x = x f(b)` for all `f`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

theorem norm_le_one_of_mem_spectrum {a : A} (ha : ‖a‖ ≤ 1) {t : ℝ} (ht : t ∈ spectrum ℝ a) :
    t ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · simp [spectrum.of_subsingleton] at ht
  · have := (spectrum.norm_le_norm_of_mem ht).trans ha
    exact abs_le.1 this

/-- A sequence of self-adjoint contractions. -/
structure SA (A : Type*) [CStarAlgebra A] where
  /-- The entries. -/
  val : ℕ → A
  sa : ∀ n, IsSelfAdjoint (val n)
  le : ∀ n, ‖val n‖ ≤ 1

namespace SA

/-- The sequence as a bounded sequence. -/
def seq (a : SA A) : BSeq A := BSeq.of a.val 1 a.le

theorem exists_bound (f : C(ℝ, ℝ)) : ∃ r : ℝ, 0 ≤ r ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f t‖ ≤ r := by
  obtain ⟨r, hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (f.continuous.continuousOn
    (s := Set.Icc (-1 : ℝ) 1))
  exact ⟨r, (norm_nonneg _).trans (hr 0 (by norm_num)), hr⟩

theorem norm_cfc_sub_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : A}
    (h1 : ‖a‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - g t| ≤ r) : ‖cfc f a - cfc g a‖ ≤ r := by
  rw [← cfc_sub f g a]
  exact norm_cfc_le hr fun t ht => h t (norm_le_one_of_mem_spectrum h1 ht)

/-- The functional calculus of a sequence. -/
def fc (a : SA A) (f : C(ℝ, ℝ)) : BSeq A :=
  BSeq.of (fun n => cfc f (a.val n)) (exists_bound f).choose fun n =>
    norm_cfc_le (exists_bound f).choose_spec.1 fun t ht =>
      (exists_bound f).choose_spec.2 t (norm_le_one_of_mem_spectrum (a.le n) ht)

/-- The functional calculus of a sequence as a homomorphism to `Q A`. -/
def hom (a : SA A) : C(ℝ, ℝ) →ₐ[ℝ] Q A where
  toFun f := cls (a.fc f)
  map_one' := by
    rw [← map_one cls]
    exact congrArg cls (Subtype.ext (funext fun n => cfc_one ℝ (a.val n) (a.sa n)))
  map_mul' f g := by
    rw [← map_mul]
    exact congrArg cls (Subtype.ext (funext fun n => cfc_mul f g (a.val n)))
  map_zero' := by
    rw [← map_zero cls]
    exact congrArg cls (Subtype.ext (funext fun n => cfc_zero ℝ (a.val n)))
  map_add' f g := by
    rw [← map_add]
    exact congrArg cls (Subtype.ext (funext fun n => cfc_add (a.val n) f g))
  commutes' r :=
    congrArg cls (Subtype.ext (funext fun n => cfc_const r (a.val n) (a.sa n)))

theorem hom_apply (a : SA A) (f : C(ℝ, ℝ)) : a.hom f = cls (a.fc f) := rfl

theorem hom_id (a : SA A) : a.hom (ContinuousMap.id ℝ) = cls a.seq :=
  congrArg cls (Subtype.ext (funext fun n => cfc_id ℝ (a.val n) (a.sa n)))

theorem hom_polynomial (a : SA A) (P : Polynomial ℝ) :
    a.hom P.toContinuousMap = Polynomial.aeval (cls a.seq) P := by
  rw [← hom_id, Polynomial.aeval_algHom_apply]
  congr 1
  ext t
  simp [Polynomial.aeval_continuousMap_apply]

/-- If `a x = x b` then `f(a) x = x f(b)`. -/
theorem intertwine (a b : SA A) {x : Q A} (h : cls a.seq * x = x * cls b.seq) (f : C(ℝ, ℝ)) :
    a.hom f * x = x * b.hom f := by
  have hP : ∀ P : Polynomial ℝ,
      a.hom P.toContinuousMap * x = x * b.hom P.toContinuousMap := by
    intro P
    rw [hom_polynomial, hom_polynomial]
    induction P using Polynomial.induction_on with
    | C r => rw [Polynomial.aeval_C, Polynomial.aeval_C]; exact Algebra.commutes r x
    | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
    | monomial n r ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval (cls b.seq)), Polynomial.aeval_X,
        Polynomial.aeval_X, mul_assoc, h, ← mul_assoc, ih, mul_assoc]
  obtain ⟨X, rfl⟩ := cls_surjective x
  obtain ⟨r, hr⟩ := X.2
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  rw [hom_apply, hom_apply, ← map_mul, ← map_mul, cls_eq_iff]
  intro ε hε
  set η := ε / (4 * (r + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηr : η * r ≤ ε / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨P, hPf⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f f.continuous.continuousOn η hη0
  have h1 := hP P
  rw [hom_apply, hom_apply, ← map_mul, ← map_mul, cls_eq_iff] at h1
  have key : ∀ c : SA A, ∀ n, ‖(c.fc f).1 n - (c.fc P.toContinuousMap).1 n‖ ≤ η := fun c n =>
    norm_cfc_sub_le f.continuous P.toContinuousMap.continuous (c.le n) hη0.le fun t ht => by
      rw [abs_sub_comm]
      exact (hPf t ht).le
  filter_upwards [h1 (ε / 2) (by positivity)] with n hn
  have e : (a.fc f * X).1 n - (X * b.fc f).1 n =
      ((a.fc f).1 n - (a.fc P.toContinuousMap).1 n) * X.1 n +
        ((a.fc P.toContinuousMap * X).1 n - (X * b.fc P.toContinuousMap).1 n) -
        X.1 n * ((b.fc f).1 n - (b.fc P.toContinuousMap).1 n) := by
    simp only [BSeq.mul_apply]
    noncomm_ring
  have e1 : ‖((a.fc f).1 n - (a.fc P.toContinuousMap).1 n) * X.1 n‖ ≤ η * r :=
    (norm_mul_le _ _).trans (mul_le_mul (key a n) (hr n) (norm_nonneg _) hη0.le)
  have e2 : ‖X.1 n * ((b.fc f).1 n - (b.fc P.toContinuousMap).1 n)‖ ≤ η * r := by
    rw [mul_comm η]
    exact (norm_mul_le _ _).trans (mul_le_mul (hr n) (key b n) (norm_nonneg _) hr0)
  rw [e]
  refine (norm_sub_le _ _).trans_lt ?_
  have := norm_add_le (((a.fc f).1 n - (a.fc P.toContinuousMap).1 n) * X.1 n)
    ((a.fc P.toContinuousMap * X).1 n - (X * b.fc P.toContinuousMap).1 n)
  linarith

/-- The zero sequence. -/
def zero : SA A := ⟨fun _ => 0, fun _ => .zero A, fun _ => by simp⟩

theorem zero_hom (f : C(ℝ, ℝ)) : (zero : SA A).hom f = algebraMap ℝ (Q A) (f 0) :=
  congrArg cls (Subtype.ext (funext fun _ => cfc_apply_zero))

/-- If `x b = 0` and `f 0 = 0` then `x f(b) = 0`. -/
theorem mul_hom_eq_zero (b : SA A) {x : Q A} (h : x * cls b.seq = 0) {f : C(ℝ, ℝ)} (hf : f 0 = 0) :
    x * b.hom f = 0 := by
  have h0 : cls (zero : SA A).seq = 0 := by
    rw [← map_zero cls]; rfl
  rw [← intertwine zero b (by rw [h0, zero_mul, h]) f, zero_hom, hf, map_zero, zero_mul]

theorem hom_mul_eq_zero (b : SA A) {x : Q A} (h : cls b.seq * x = 0) {f : C(ℝ, ℝ)} (hf : f 0 = 0) :
    b.hom f * x = 0 := by
  have h0 : cls (zero : SA A).seq = 0 := by
    rw [← map_zero cls]; rfl
  rw [intertwine b zero (by rw [h0, mul_zero, h]) f, zero_hom, hf, map_zero, mul_zero]

/-- The functional calculus of a sequence stays in closed star subalgebras. -/
theorem hom_mem {S : ℕ → StarSubalgebra ℂ A} (hS : ∀ n, IsClosed (S n : Set A)) (a : SA A)
    (ha : ∀ n, a.val n ∈ S n) (f : C(ℝ, ℝ)) : a.hom f ∈ asympRing S :=
  cls_mem_asympRing fun n => by
    have := hS n
    exact cfc_mem (𝕜' := ℂ) (s := S n) f (ha n)

/-- The sequence `f(a)` for a function `f` with values in `[-1, 1]`. -/
def comp (a : SA A) (f : C(ℝ, ℝ)) (hf : ∀ t, |f t| ≤ 1) : SA A where
  val n := cfc f (a.val n)
  sa n := cfc_predicate f (a.val n)
  le _ := norm_cfc_le zero_le_one fun t _ => hf t

theorem comp_hom (a : SA A) (f : C(ℝ, ℝ)) (hf : ∀ t, |f t| ≤ 1) (g : C(ℝ, ℝ)) :
    (a.comp f hf).hom g = a.hom (g.comp f) :=
  congrArg cls (Subtype.ext (funext fun n => (cfc_comp g f (a.val n) (a.sa n)).symm))

end SA

end ComplexityRankCornersImpl.ComplexityRankCorners
