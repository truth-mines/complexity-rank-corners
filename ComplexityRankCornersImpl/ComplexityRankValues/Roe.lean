module

public import ComplexityRankCornersImpl.ComplexityRankValues.Kernel
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform Roe algebras with a block structure

Let `Γ` be a set with a notion of points at distance at most `n`, for example `ι → ℕ`. For an
equivalence relation `s` on `Γ` let `roe s` be the closure of the operators on `ℓ²(Γ)` of finite
propagation whose matrix coefficients vanish outside of `s`.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {ι Γ : Type}

/-- A set with a notion of points at distance at most `n`. -/
class Coarse (Γ : Type) where
  /-- Points at distance at most `n`. -/
  near : ℕ → Γ → Γ → Prop
  refl (n : ℕ) (x : Γ) : near n x x
  symm {n : ℕ} {x y : Γ} : near n x y → near n y x
  mono {m n : ℕ} (hmn : m ≤ n) {x y : Γ} : near m x y → near n x y
  trans {m n : ℕ} {x y z : Γ} : near m x y → near n y z → near (m + n) x z

/-- Points at distance at most `n`. -/
def Near [Coarse Γ] (n : ℕ) (x y : Γ) : Prop := Coarse.near n x y

section Near

variable [Coarse Γ]

theorem Near.refl (n : ℕ) (x : Γ) : Near n x x := Coarse.refl n x

theorem Near.symm {n : ℕ} {x y : Γ} (h : Near n x y) : Near n y x := Coarse.symm h

theorem Near.mono {m n : ℕ} (hmn : m ≤ n) {x y : Γ} (h : Near m x y) : Near n x y :=
  Coarse.mono hmn h

theorem Near.trans {m n : ℕ} {x y z : Γ} (h : Near m x y) (h' : Near n y z) : Near (m + n) x z :=
  Coarse.trans h h'

end Near

/-- The balls of radius `n` have uniformly bounded cardinality. -/
class BoundedGeometry (Γ : Type) [Coarse Γ] where
  /-- A bound for the number of points in a ball. -/
  card : ℕ → ℕ
  sparse (n : ℕ) : Sparse (card n) (Near n (Γ := Γ))

/-- A bound for the number of points in a ball. -/
def ballCard (Γ : Type) [Coarse Γ] [BoundedGeometry Γ] (n : ℕ) : ℕ := BoundedGeometry.card Γ n

theorem sparse_near [Coarse Γ] [BoundedGeometry Γ] (n : ℕ) :
    Sparse (ballCard Γ n) (Near n (Γ := Γ)) := BoundedGeometry.sparse n

/-- The maximum metric on `ι → ℕ`. -/
instance : Coarse (ι → ℕ) where
  near n x y := ∀ i, x i ≤ y i + n ∧ y i ≤ x i + n
  refl n x := fun _ => ⟨by omega, by omega⟩
  symm h := fun i => (h i).symm
  mono hmn _ _ h := fun i => by have := h i; omega
  trans h h' := fun i => by have := h i; have := h' i; omega

theorem near_iff {n : ℕ} {x y : ι → ℕ} : Near n x y ↔ ∀ i, x i ≤ y i + n ∧ y i ≤ x i + n := Iff.rfl

instance [Fintype ι] : BoundedGeometry (ι → ℕ) where
  card n := (2 * n + 1) ^ Fintype.card ι
  sparse n := by
    classical
    have key : ∀ x : ι → ℕ, ∃ s : Finset (ι → ℕ),
        s.card ≤ (2 * n + 1) ^ Fintype.card ι ∧ ∀ y, Near n x y → y ∈ s := by
      intro x
      refine ⟨Fintype.piFinset fun i => Finset.Icc (x i - n) (x i + n), ?_, fun y hy => ?_⟩
      · rw [Fintype.card_piFinset, ← Finset.card_univ, ← Finset.prod_const]
        refine Finset.prod_le_prod fun i _ => ?_
        rw [Nat.card_Icc]; omega
      · rw [Fintype.mem_piFinset]
        exact fun i => Finset.mem_Icc.2 (by have := near_iff.1 hy i; omega)
    refine ⟨key, fun y => ?_⟩
    obtain ⟨s, hs, h⟩ := key y
    exact ⟨s, hs, fun x hx => h x hx.symm⟩

theorem coef_add (a b : Op Γ) (x y : Γ) : coef (a + b) x y = coef a x y + coef b x y := rfl

theorem coef_sub (a b : Op Γ) (x y : Γ) : coef (a - b) x y = coef a x y - coef b x y := rfl

theorem coef_smul (c : ℂ) (a : Op Γ) (x y : Γ) : coef (c • a) x y = c * coef a x y := rfl

open Classical in
theorem coef_one (x y : Γ) : coef (1 : Op Γ) x y = if x = y then 1 else 0 := bas_apply x y

theorem coef_mul_ne_zero {a b : Op Γ} {x y : Γ} (h : coef (a * b) x y ≠ 0) :
    ∃ z, coef a x z ≠ 0 ∧ coef b z y ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine h ((coef_mul a b x y).unique ?_)
  have : (fun z => coef a x z * coef b z y) = fun _ => 0 := funext fun z => by
    by_cases hz : coef a x z = 0
    · rw [hz, zero_mul]
    · rw [hcon z hz, mul_zero]
  rw [this]
  exact hasSum_zero

theorem norm_le_of_sparse {N : ℕ} {R : Γ → Γ → Prop} (hR : Sparse N R) {M : ℝ} (hM : 0 ≤ M)
    {a : Op Γ} (h : ∀ x y, ‖coef a x y‖ ≤ M) (h0 : ∀ x y, ¬ R x y → coef a x y = 0) :
    ‖a‖ ≤ N * M := by
  obtain ⟨b, hb, hbn⟩ := exists_op hR hM (coef a) h h0
  rwa [op_ext hb] at hbn

open Classical in
/-- `d` is the diagonal operator with entries `f`. -/
abbrev IsDiag (d : Op Γ) (f : Γ → ℂ) : Prop := ∀ x y, coef d x y = if x = y then f x else 0

open Classical in
theorem exists_diag (f : Γ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M) :
    ∃ b : Op Γ, (∀ x y, coef b x y = if x = y then f x else 0) ∧ ‖b‖ ≤ M := by
  have hs : Sparse 1 (fun x y : Γ => x = y) :=
    ⟨fun x => ⟨{x}, by simp, fun y h => by simp [h]⟩,
      fun y => ⟨{y}, by simp, fun x h => by simp [h]⟩⟩
  obtain ⟨b, hb, hbn⟩ := exists_op hs hM (fun x y => if x = y then f x else 0)
    (fun x y => by split_ifs <;> simp [hf, hM]) (fun x y h => by simp [h])
  exact ⟨b, hb, by simpa using hbn⟩

open Classical in
theorem coef_diag_mul {d : Op Γ} {f : Γ → ℂ} (hd : ∀ x y, coef d x y = if x = y then f x else 0)
    (a : Op Γ) (x y : Γ) : coef (d * a) x y = f x * coef a x y := by
  refine (coef_mul d a x y).unique ?_
  have := hasSum_single (f := fun z => coef d x z * coef a z y) x fun z hz => by
    rw [hd, ite_eq_right hz.symm, zero_mul]
  simpa [hd] using this

open Classical in
theorem coef_mul_diag {d : Op Γ} {f : Γ → ℂ} (hd : ∀ x y, coef d x y = if x = y then f x else 0)
    (a : Op Γ) (x y : Γ) : coef (a * d) x y = coef a x y * f y := by
  refine (coef_mul a d x y).unique ?_
  have := hasSum_single (f := fun z => coef a x z * coef d z y) y fun z hz => by
    rw [hd, ite_eq_right hz, mul_zero]
  simpa [hd] using this

variable [Coarse Γ]

/-- The matrix coefficients of `a` vanish outside of `s` and `a` has propagation at most `n`. -/
def Prop' (s : Setoid Γ) (n : ℕ) (a : Op Γ) : Prop :=
  ∀ x y, coef a x y ≠ 0 → s x y ∧ Near n x y

/-- The operators of finite propagation supported on `s`. -/
def roeAlg (s : Setoid Γ) : StarSubalgebra ℂ (Op Γ) where
  carrier := {a | ∃ n, Prop' s n a}
  mul_mem' := by
    rintro a b ⟨m, ha⟩ ⟨n, hb⟩
    refine ⟨m + n, fun x y h => ?_⟩
    obtain ⟨z, hz, hz'⟩ := coef_mul_ne_zero h
    exact ⟨s.trans (ha x z hz).1 (hb z y hz').1, (ha x z hz).2.trans (hb z y hz').2⟩
  add_mem' := by
    rintro a b ⟨m, ha⟩ ⟨n, hb⟩
    refine ⟨m + n, fun x y h => ?_⟩
    by_cases h1 : coef a x y = 0
    · have h2 : coef b x y ≠ 0 := fun h2 => h (by rw [coef_add, h1, h2, add_zero])
      exact ⟨(hb x y h2).1, (hb x y h2).2.mono (by omega)⟩
    · exact ⟨(ha x y h1).1, (ha x y h1).2.mono (by omega)⟩
  algebraMap_mem' c := by
    classical
    refine ⟨0, fun x y h => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, coef_smul, coef_one] at h
    by_cases hxy : x = y
    · subst hxy; exact ⟨s.refl x, Near.refl 0 x⟩
    · simp [hxy] at h
  star_mem' := by
    rintro a ⟨n, ha⟩
    refine ⟨n, fun x y h => ?_⟩
    rw [coef_star] at h
    have := ha y x fun h0 => h (by rw [h0, map_zero])
    exact ⟨s.symm this.1, this.2.symm⟩

/-- The closure of `roeAlg s`; for the full relation this is the uniform Roe algebra of `Γ`. -/
noncomputable def roe (s : Setoid Γ) : StarSubalgebra ℂ (Op Γ) :=
  (roeAlg s).topologicalClosure

instance (s : Setoid Γ) : IsClosed (roe s : Set (Op Γ)) :=
  (roeAlg s).isClosed_topologicalClosure

theorem roeAlg_le (s : Setoid Γ) : roeAlg s ≤ roe s := (roeAlg s).le_topologicalClosure

theorem roe_mono {s t : Setoid Γ} (h : s ≤ t) : roe s ≤ roe t :=
  StarSubalgebra.topologicalClosure_mono fun _ ⟨n, ha⟩ =>
    ⟨n, fun x y hxy => ⟨h (ha x y hxy).1, (ha x y hxy).2⟩⟩

theorem exists_approx {s : Setoid Γ} {a : Op Γ} (ha : a ∈ roe s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ roeAlg s, ‖a - b‖ < δ := by
  have : a ∈ closure (roeAlg s : Set (Op Γ)) := by
    rwa [← StarSubalgebra.topologicalClosure_coe]
  obtain ⟨b, hb, h⟩ := Metric.mem_closure_iff.1 this δ hδ
  exact ⟨b, hb, by rwa [dist_eq_norm] at h⟩

theorem coef_eq_zero_of_mem {s : Setoid Γ} {a : Op Γ} (ha : a ∈ roe s) {x y : Γ}
    (h : ¬ s x y) : coef a x y = 0 := by
  by_contra h0
  obtain ⟨b, ⟨n, hb⟩, hab⟩ := exists_approx ha (norm_pos_iff.2 h0)
  have hb0 : coef b x y = 0 := by
    by_contra h1
    exact h (hb x y h1).1
  have := norm_coef_le (a - b) x y
  rw [coef_sub, hb0, sub_zero] at this
  linarith

open Classical in
theorem diag_mem {d : Op Γ} {f : Γ → ℂ}
    (hd : ∀ x y, coef d x y = if x = y then f x else 0) (s : Setoid Γ) : d ∈ roeAlg s := by
  refine ⟨0, fun x y h => ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact ⟨s.refl x, Near.refl 0 x⟩
  · simp [hd, hxy] at h

end ComplexityRankCornersImpl.ComplexityRankValues
