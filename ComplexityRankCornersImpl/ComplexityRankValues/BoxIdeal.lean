module

public import ComplexityRankCornersImpl.ComplexityRankValues.Homotopy
public import ComplexityRankCornersImpl.ComplexityRankValues.Roe
public import ComplexityRankCornersImpl.ComplexityRankValues.Winding
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix

/-!
# Operators concentrated near a coordinate hyperplane

For a function `ρ : Γ → ℕ` that changes slowly the operators in the uniform Roe algebra of `Γ` that
are concentrated near `{x | ρ x = 0}` form a closed ideal, for example `ρ x = x i` for a coordinate
`i` of `ℕ^ι`. The intersection of the ideals of all coordinates consists of operators that are
approximated by finite matrices. A determinant argument shows that a certain loop in this
intersection is not null-homotopic.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {Γ ι : Type}

theorem op_ext_bas {a b : Op Γ} (h : ∀ y, a (bas y) = b (bas y)) : a = b :=
  op_ext fun x y => by rw [coef, coef, h y]

open Classical in
theorem exists_proj (S : Set Γ) :
    ∃ b : Op Γ, (∀ x y, coef b x y = if x = y then (if x ∈ S then (1 : ℂ) else 0) else 0) ∧
      ‖b‖ ≤ 1 :=
  exists_diag (fun x => if x ∈ S then (1 : ℂ) else 0) zero_le_one fun x => by split_ifs <;> simp

/-- The projection onto `ℓ²(S)`. -/
noncomputable def proj (S : Set Γ) : Op Γ := (exists_proj S).choose

open Classical in
theorem coef_proj (S : Set Γ) (x y : Γ) :
    coef (proj S) x y = if x = y then (if x ∈ S then (1 : ℂ) else 0) else 0 :=
  (exists_proj S).choose_spec.1 x y

theorem norm_proj_le (S : Set Γ) : ‖proj S‖ ≤ 1 := (exists_proj S).choose_spec.2

open Classical in
theorem proj_bas (S : Set Γ) (y : Γ) : proj S (bas y) = if y ∈ S then bas y else 0 := by
  ext x
  change coef (proj S) x y = _
  rw [coef_proj]
  split_ifs with h1 h2 h2
  · subst h1; rw [bas_apply]; simp
  · subst h1; exact absurd ‹_› h2
  · subst h1; exact absurd ‹_› ‹_›
  · subst h1; rfl
  · rw [bas_apply]; simp [h1]
  · rfl

theorem proj_mul (S T : Set Γ) : proj S * proj T = proj (S ∩ T) := by
  classical
  refine op_ext_bas fun y => ?_
  rw [mul_apply_eq_comp, proj_bas, proj_bas]
  by_cases h1 : y ∈ T
  · rw [ite_eq_left h1, proj_bas]
    by_cases h2 : y ∈ S
    · rw [ite_eq_left h2, ite_eq_left (show y ∈ S ∩ T from ⟨h2, h1⟩)]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.1]
  · rw [ite_eq_right h1, map_zero, ite_eq_right fun h => h1 h.2]

theorem star_proj (S : Set Γ) : star (proj S) = proj S := by
  classical
  refine op_ext fun x y => ?_
  rw [coef_star, coef_proj, coef_proj]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

theorem one_sub_proj (S : Set Γ) : 1 - proj S = proj Sᶜ := by
  classical
  refine op_ext fun x y => ?_
  rw [coef_sub, coef_one, coef_proj, coef_proj]
  by_cases h : x = y
  · by_cases h' : x ∈ S <;> simp [h', ← h]
  · simp [h]

theorem norm_one_sub_proj_le (S : Set Γ) : ‖1 - proj S‖ ≤ 1 := by
  rw [one_sub_proj]; exact norm_proj_le _

theorem proj_mul_of_subset {S T : Set Γ} (h : S ⊆ T) :
    proj T * proj S = proj S ∧ proj S * proj T = proj S := by
  rw [proj_mul, proj_mul, Set.inter_eq_right.2 h, Set.inter_eq_left.2 h]
  exact ⟨rfl, rfl⟩

theorem proj_apply_of_mem {S : Set Γ} {x : Γ} (hx : x ∈ S) (v : Hil Γ) :
    (proj S v : Γ → ℂ) x = (v : Γ → ℂ) x := by
  classical
  rw [← inner_bas, ← inner_bas, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, star_proj, proj_bas, ite_eq_left hx]

theorem proj_apply_of_notMem {S : Set Γ} {x : Γ} (hx : x ∉ S) (v : Hil Γ) :
    (proj S v : Γ → ℂ) x = 0 := by
  classical
  rw [← inner_bas, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, star_proj, proj_bas, ite_eq_right hx, inner_zero_left]

theorem proj_mem [Coarse Γ] (S : Set Γ) (s : Setoid Γ) : proj S ∈ roeAlg s := by
  classical
  exact diag_mem (coef_proj S) s

/-! ### The ideals -/

/-- A function that changes by at most `n` between points at distance `n`. -/
def NatLip [Coarse Γ] (ρ : Γ → ℕ) : Prop := ∀ ⦃n : ℕ⦄ ⦃x y : Γ⦄, Near n x y → ρ x ≤ ρ y + n

/-- The points with `ρ x ≤ R`. -/
def strip (ρ : Γ → ℕ) (R : ℕ) : Set Γ := {x | ρ x ≤ R}

theorem strip_mono (ρ : Γ → ℕ) {R R' : ℕ} (h : R ≤ R') : strip ρ R ⊆ strip ρ R' :=
  fun _ hx => le_trans hx h

/-- `x` is approximated by operators that live on strips. -/
def NearFace (ρ : Γ → ℕ) (x : Op Γ) : Prop :=
  ∀ ε > 0, ∃ (R : ℕ) (y : Op Γ), proj (strip ρ R) * y = y ∧ y * proj (strip ρ R) = y ∧
    ‖x - y‖ < ε

theorem strip_absorb {ρ : Γ → ℕ} {R R' : ℕ} (h : R ≤ R') {y : Op Γ}
    (h1 : proj (strip ρ R) * y = y) (h2 : y * proj (strip ρ R) = y) :
    proj (strip ρ R') * y = y ∧ y * proj (strip ρ R') = y := by
  obtain ⟨h3, h4⟩ := proj_mul_of_subset (strip_mono ρ h)
  constructor
  · rw [← h1, ← mul_assoc, h3]
  · rw [← h2, mul_assoc, h4]

theorem strip_shift [Coarse Γ] {ρ : Γ → ℕ} (hρ : NatLip ρ) {n R : ℕ} {s : Setoid Γ} {b : Op Γ}
    (hb : Prop' s n b) :
    proj (strip ρ (R + n)) * (b * proj (strip ρ R)) = b * proj (strip ρ R) := by
  classical
  refine op_ext fun x y => ?_
  have h1 : ∀ x y, coef (proj (strip ρ (R + n))) x y =
      if x = y then (if x ∈ strip ρ (R + n) then (1 : ℂ) else 0) else 0 := coef_proj _
  have h2 : ∀ x y, coef (proj (strip ρ R)) x y =
      if x = y then (if x ∈ strip ρ R then (1 : ℂ) else 0) else 0 := coef_proj _
  rw [coef_diag_mul h1, coef_mul_diag h2]
  by_cases hy : y ∈ strip ρ R
  · by_cases h0 : coef b x y = 0
    · rw [h0]; simp
    · have hx : x ∈ strip ρ (R + n) :=
        (hρ (hb x y h0).2).trans (Nat.add_le_add_right hy n)
      simp [hx]
  · simp [hy]

theorem NearFace.mul_left [Coarse Γ] {ρ : Γ → ℕ} (hρ : NatLip ρ) {s : Setoid Γ} {a x : Op Γ}
    (ha : a ∈ roe s) (hx : NearFace ρ x) : NearFace ρ (a * x) := by
  intro ε hε
  obtain ⟨b, ⟨n, hb⟩, hab⟩ := exists_approx ha (show 0 < ε / (2 * (‖x‖ + 1)) by positivity)
  obtain ⟨R, y, h1, h2, h3⟩ := hx (ε / (2 * (‖b‖ + 1))) (by positivity)
  refine ⟨R + n, b * y, ?_, ?_, ?_⟩
  · calc _ = proj (strip ρ (R + n)) * (b * proj (strip ρ R)) * y := by
          nth_rewrite 1 [← h1]; simp only [mul_assoc]
      _ = b * (proj (strip ρ R) * y) := by rw [strip_shift hρ hb, mul_assoc]
      _ = b * y := by rw [h1]
  · rw [mul_assoc, (strip_absorb (Nat.le_add_right R n) h1 h2).2]
  · have e : a * x - b * y = (a - b) * x + b * (x - y) := by rw [sub_mul, mul_sub]; abel
    have h4 : ε / (2 * (‖x‖ + 1)) * (‖x‖ + 1) = ε / 2 := by field_simp
    have h5 : (‖b‖ + 1) * (ε / (2 * (‖b‖ + 1))) = ε / 2 := by field_simp
    rw [e]
    calc _ ≤ ‖a - b‖ * ‖x‖ + ‖b‖ * ‖x - y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ε / (2 * (‖x‖ + 1)) * ‖x‖ + ‖b‖ * (ε / (2 * (‖b‖ + 1))) := by gcongr
      _ < ε / (2 * (‖x‖ + 1)) * (‖x‖ + 1) + (‖b‖ + 1) * (ε / (2 * (‖b‖ + 1))) := by
          gcongr <;> linarith
      _ = ε := by rw [h4, h5]; ring

theorem NearFace.add {ρ : Γ → ℕ} {x x' : Op Γ} (hx : NearFace ρ x) (hx' : NearFace ρ x') :
    NearFace ρ (x + x') := by
  intro ε hε
  obtain ⟨R, y, h1, h2, h3⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨R', y', h1', h2', h3'⟩ := hx' (ε / 2) (half_pos hε)
  obtain ⟨a1, a2⟩ := strip_absorb (le_max_left R R') h1 h2
  obtain ⟨b1, b2⟩ := strip_absorb (le_max_right R R') h1' h2'
  refine ⟨max R R', y + y', by rw [mul_add, a1, b1], by rw [add_mul, a2, b2], ?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem NearFace.star {ρ : Γ → ℕ} {x : Op Γ} (hx : NearFace ρ x) : NearFace ρ (star x) := by
  intro ε hε
  obtain ⟨R, y, h1, h2, h3⟩ := hx ε hε
  refine ⟨R, Star.star y, ?_, ?_, ?_⟩
  · conv_rhs => rw [← h2, star_mul, star_proj]
  · conv_rhs => rw [← h1, star_mul, star_proj]
  · have : ‖Star.star x - Star.star y‖ = ‖x - y‖ :=
      (congrArg norm (star_sub x y)).symm.trans (norm_star _)
    rwa [this]

theorem NearFace.of_near {ρ : Γ → ℕ} {x : Op Γ}
    (h : ∀ ε > 0, ∃ x', NearFace ρ x' ∧ ‖x - x'‖ < ε) : NearFace ρ x := by
  intro ε hε
  obtain ⟨x', hx', h1⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨R, y, h2, h3, h4⟩ := hx' (ε / 2) (half_pos hε)
  refine ⟨R, y, h2, h3, ?_⟩
  have e : x - y = (x - x') + (x' - y) := by abel
  rw [e]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem nearFace_zero (ρ : Γ → ℕ) : NearFace ρ 0 := fun ε hε => ⟨0, 0, by simp, by simp, by simpa⟩

/-- The ideal of operators concentrated near the set `ρ x = 0`. -/
noncomputable def nearIdeal [Coarse Γ] (ρ : Γ → ℕ) (hρ : NatLip ρ) :
    NonUnitalStarSubalgebra ℂ ↥(roe (⊤ : Setoid Γ)) where
  carrier := {x | NearFace ρ (x : Op Γ)}
  add_mem' hx hy := NearFace.add hx hy
  zero_mem' := nearFace_zero ρ
  mul_mem' {x _} _ hy := NearFace.mul_left hρ x.2 hy
  smul_mem' c x hx := by
    have h := NearFace.mul_left hρ (algebraMap ℂ ↥(roe (⊤ : Setoid Γ)) c).2 hx
    have e : ((algebraMap ℂ ↥(roe (⊤ : Setoid Γ)) c * x : ↥(roe (⊤ : Setoid Γ))) :
        Op Γ) = ((c • x : ↥(roe (⊤ : Setoid Γ))) : Op Γ) := by
      rw [← Algebra.smul_def]
    change NearFace ρ ((c • x : ↥(roe (⊤ : Setoid Γ))) : Op Γ)
    rw [← e]
    exact h
  star_mem' hx := NearFace.star hx

theorem mem_nearIdeal [Coarse Γ] {ρ : Γ → ℕ} {hρ : NatLip ρ} {x : ↥(roe (⊤ : Setoid Γ))} :
    x ∈ nearIdeal ρ hρ ↔ NearFace ρ (x : Op Γ) := Iff.rfl

theorem nearFace_sub_one [Coarse Γ] {ρ : Γ → ℕ} {hρ : NatLip ρ} {x : ↥(roe (⊤ : Setoid Γ))}
    (h : x - 1 ∈ nearIdeal ρ hρ) :
    NearFace ρ ((x : Op Γ) - 1) := by
  have h' := mem_nearIdeal.1 h
  rwa [AddSubgroupClass.coe_sub, OneMemClass.coe_one] at h'

theorem isCIdeal_nearIdeal [Coarse Γ] (ρ : Γ → ℕ) (hρ : NatLip ρ) : IsCIdeal (nearIdeal ρ hρ) where
  isClosed := by
    refine isClosed_of_closure_subset fun x hx => NearFace.of_near fun ε hε => ?_
    obtain ⟨x', hx', h⟩ := Metric.mem_closure_iff.1 hx ε hε
    exact ⟨x', hx', by rw [dist_eq_norm] at h; exact h⟩
  mul_left a _ hx := NearFace.mul_left hρ a.2 hx

/-- The ideal of operators concentrated near the face `x i = 0`. -/
noncomputable abbrev faceIdeal (i : ι) : NonUnitalStarSubalgebra ℂ ↥(roe (⊤ : Setoid (ι → ℕ))) :=
  nearIdeal (fun x => x i) fun _ _ _ h => (near_iff.1 h i).1

theorem isCIdeal_faceIdeal (i : ι) : IsCIdeal (faceIdeal i) := isCIdeal_nearIdeal _ _

/-! ### Finite boxes -/

/-- The points with `ρ i x ≤ R` for all `i ∈ F`. -/
def boxSet (ρ : ι → Γ → ℕ) (F : Finset ι) (R : ℕ) : Set Γ := {x | ∀ i ∈ F, ρ i x ≤ R}

theorem near_box (ρ : ι → Γ → ℕ) (F : Finset ι) {x : Op Γ} (hx : ∀ i ∈ F, NearFace (ρ i) x) :
    ∀ η > 0, ∃ R₀ : ℕ, ∀ R ≥ R₀, ‖x - proj (boxSet ρ F R) * x‖ < η := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro η hη
    refine ⟨0, fun R _ => ?_⟩
    have h1 : proj (boxSet ρ (∅ : Finset ι) R) = 1 := by
      refine op_ext_bas fun y => ?_
      rw [proj_bas, ite_eq_left (show y ∈ boxSet ρ (∅ : Finset ι) R by simp [boxSet])]
      rfl
    rw [h1, one_mul, sub_self, norm_zero]; exact hη
  | insert i F hi ih =>
    intro η hη
    obtain ⟨R₁, h1⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj)) (η / 2) (half_pos hη)
    obtain ⟨R₂, y, h2, h3, h4⟩ := hx i (Finset.mem_insert_self _ _) (η / 2) (half_pos hη)
    refine ⟨max R₁ R₂, fun R hR => ?_⟩
    have h5 := h1 R (le_trans (le_max_left _ _) hR)
    have h6 := (strip_absorb (le_trans (le_max_right _ _) hR) h2 h3).1
    have h7 : proj (boxSet ρ (insert i F) R) = proj (boxSet ρ F R) * proj (strip (ρ i) R) := by
      rw [proj_mul]
      congr 1
      ext z
      simp only [boxSet, strip, Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq,
        Set.mem_inter_iff]
      exact and_comm
    have h8 : ‖x - proj (strip (ρ i) R) * x‖ ≤ ‖x - y‖ := by
      have e : x - proj (strip (ρ i) R) * x = (1 - proj (strip (ρ i) R)) * (x - y) := by
        have : (1 - proj (strip (ρ i) R)) * (x - y) =
            x - proj (strip (ρ i) R) * x - (y - proj (strip (ρ i) R) * y) := by
          rw [sub_mul, one_mul, mul_sub]; abel
        rw [this, h6, sub_self, sub_zero]
      rw [e]
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_proj_le _))
    have e : x - proj (boxSet ρ (insert i F) R) * x = (x - proj (boxSet ρ F R) * x) +
        proj (boxSet ρ F R) * (x - proj (strip (ρ i) R) * x) := by
      rw [h7, mul_sub, mul_assoc]; abel
    rw [e]
    calc _ ≤ ‖x - proj (boxSet ρ F R) * x‖ +
          ‖proj (boxSet ρ F R)‖ * ‖x - proj (strip (ρ i) R) * x‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ ‖x - proj (boxSet ρ F R) * x‖ + 1 * ‖x - y‖ := by gcongr; exact norm_proj_le _
      _ < η := by linarith

theorem near_box_uniform {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (F : Finset ι)
    (X : C(Z, Op (ι → ℕ))) (hX : ∀ z, ∀ i ∈ F, NearFace (fun x => x i) (X z)) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ, ∀ z, ‖X z - proj (boxSet (fun i (x : ι → ℕ) => x i) F R) * X z‖ < η := by
  choose R₀ hR₀ using fun z => near_box (fun i (x : ι → ℕ) => x i) F (hX z) (η / 2) (half_pos hη)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun z => {z' | ‖X z' - X z‖ < η / 2})
    fun z => by
      have h1 : Continuous fun z' => ‖X z' - X z‖ := by fun_prop
      exact h1.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hη)
  refine ⟨t.sup R₀, fun z' => ?_⟩
  have hz' : z' ∈ ⋃ z ∈ t, {z' | ‖X z' - X z‖ < η / 2} := by rw [ht]; trivial
  obtain ⟨z, hz, h1⟩ := Set.mem_iUnion₂.1 hz'
  have h2 := hR₀ z (t.sup R₀) (Finset.le_sup hz)
  have e : X z' - proj (boxSet (fun i (x : ι → ℕ) => x i) F (t.sup R₀)) * X z' =
      (1 - proj (boxSet (fun i (x : ι → ℕ) => x i) F (t.sup R₀))) * (X z' - X z) +
        (X z - proj (boxSet (fun i (x : ι → ℕ) => x i) F (t.sup R₀)) * X z) := by
    rw [sub_mul, one_mul, mul_sub]; abel
  rw [e]
  calc _ ≤ ‖1 - proj (boxSet (fun i (x : ι → ℕ) => x i) F (t.sup R₀))‖ * ‖X z' - X z‖ +
        ‖X z - proj (boxSet (fun i (x : ι → ℕ) => x i) F (t.sup R₀)) * X z‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * ‖X z' - X z‖ + ‖X z - proj (boxSet (fun i (x : ι → ℕ) => x i) F (t.sup R₀)) * X z‖ := by
        gcongr; exact norm_one_sub_proj_le _
    _ < 1 * (η / 2) + η / 2 := by gcongr; exact h1
    _ = η := by ring

/-! ### The determinant -/

theorem continuous_coef (x y : Γ) : Continuous fun a : Op Γ => coef a x y := by
  have : (fun a : Op Γ => coef a x y) = fun a => innerSL ℂ (bas x) (a (bas y)) := by
    funext a; rw [innerSL_apply_apply, coef_eq_inner]
  rw [this]
  fun_prop

/-- The determinant of a finite block. -/
noncomputable def blockDet [DecidableEq Γ] (b : Finset Γ) (w : Op Γ) : ℂ :=
  (Matrix.of fun x y : b => coef w x y).det

/-- A finite block of an invertible operator that is close to `1 + ` a finite block is
invertible. -/
theorem det_ne_zero (b : Finset Γ) {w w' : Op Γ} (hw : w' * w = 1) {M η : ℝ}
    (hM : ‖w'‖ ≤ M) (hη : M * η < 1)
    (h : ‖(w - 1) - proj (b : Set Γ) * (w - 1)‖ ≤ η) [DecidableEq Γ] :
    blockDet b w ≠ 0 := by
  intro hdet
  rw [blockDet] at hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set u : Hil Γ := ∑ y : b, v y • bas (y : Γ) with hu
  have hcoord : ∀ (a : Op Γ) (x : Γ), (a u : Γ → ℂ) x = ∑ y : b, coef a x y * v y := fun a x => by
    rw [← inner_bas, hu, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, inner_smul_right, ← coef_eq_inner, mul_comm]
  have hu0 : u ≠ 0 := fun h0 => hv0 (funext fun x => by
    have h1 := hcoord 1 x
    have h2 : ((1 : Op Γ) u : Γ → ℂ) x = 0 := by rw [h0, map_zero]; rfl
    rw [h2] at h1
    have h3 : ∑ y : b, coef (1 : Op Γ) x y * v y = v x := by
      classical
      rw [Finset.sum_eq_single x]
      · rw [coef_one]; simp
      · intro y _ hy
        rw [coef_one, ite_eq_right fun h => hy (Subtype.ext h.symm), zero_mul]
      · exact fun h => absurd (Finset.mem_univ x) h
    rw [h3] at h1
    exact h1.symm)
  have h1 : proj (b : Set Γ) (w u) = 0 := by
    ext x
    by_cases hx : x ∈ (b : Set Γ)
    · rw [proj_apply_of_mem hx, hcoord]
      exact congrFun hv ⟨x, hx⟩
    · rw [proj_apply_of_notMem hx]; rfl
  have h2 : proj (b : Set Γ) u = u := by
    classical
    rw [hu, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, proj_bas, ite_eq_left (show (y : Γ) ∈ (b : Set Γ) from y.2)]
  have h3 : w u = ((w - 1) - proj (b : Set Γ) * (w - 1)) u := by
    simp only [sub_apply, mul_apply_eq_comp, one_apply_eq_self, map_sub, h1, h2]
    abel
  have h4 : u = w' (w u) := by
    rw [← mul_apply_eq_comp, hw]; rfl
  have h5 : ‖u‖ ≤ M * η * ‖u‖ := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
    calc ‖u‖ = ‖w' (w u)‖ := by rw [← h4]
      _ ≤ ‖w'‖ * ‖w u‖ := w'.le_opNorm _
      _ ≤ M * (η * ‖u‖) := by
          gcongr
          rw [h3]
          exact ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
      _ = _ := by ring
  have h6 : 0 < ‖u‖ := norm_pos_iff.2 hu0
  nlinarith

theorem continuous_blockDet [DecidableEq Γ] (b : Finset Γ) : Continuous (blockDet b) :=
  Continuous.matrix_det (continuous_matrix fun x y => continuous_coef (x : Γ) y)

theorem blockDet_of_isDiag [DecidableEq Γ] (b : Finset Γ) {w : Op Γ} {g : Γ → ℂ} (h : IsDiag w g) :
    blockDet b w = ∏ x : b, g x := by
  have hdiag : (Matrix.of fun x y : b => coef w x y) = Matrix.diagonal fun x : b => g x := by
    ext x y
    rw [Matrix.of_apply, h, Matrix.diagonal_apply]
    by_cases h : x = y
    · rw [ite_eq_left (congrArg _ h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h (Subtype.ext h'), ite_eq_right h]
  rw [blockDet, hdiag, Matrix.det_diagonal]

theorem blockDet_one [DecidableEq Γ] (b : Finset Γ) : blockDet b (1 : Op Γ) = 1 := by
  rw [blockDet_of_isDiag b (g := fun _ => 1) coef_one, Finset.prod_const_one]

theorem exists_box [Finite ι] {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (X : C(Z, Op (ι → ℕ))) (hX : ∀ z i, NearFace (fun x => x i) (X z)) {η : ℝ} (hη : 0 < η) :
    ∃ b : Finset (ι → ℕ), 0 ∈ b ∧ ∀ z, ‖X z - proj (b : Set (ι → ℕ)) * X z‖ < η := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := near_box_uniform (Finset.univ : Finset ι) X (fun z i _ => hX z i) hη
  let b : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (R + 1)
  have hbox : boxSet (fun i (x : ι → ℕ) => x i) (Finset.univ : Finset ι) R = (b : Set (ι → ℕ)) := by
    ext x; simp [boxSet, b]
  rw [hbox] at hR
  exact ⟨b, by simp [b], hR⟩

theorem false_of_box [DecidableEq Γ] (b : Finset Γ) {o : Γ} (ho : o ∈ b) (W W' : C(I × I, Op Γ))
    (hW : ∀ p, W' p * W p = 1) {M η : ℝ} (hM : ∀ p, ‖W' p‖ ≤ M) (hMη : M * η < 1)
    (hb : ∀ p, ‖(W p - 1) - proj (b : Set Γ) * (W p - 1)‖ ≤ η)
    (h0 : ∀ s, W (0, s) = 1) (h1 : ∀ t, W (t, 0) = 1) (h2 : ∀ t, W (t, 1) = 1)
    {g : I → Γ → ℂ} (h3 : ∀ s, IsDiag (W (1, s)) (g s))
    (hg0 : ∀ s, g s o = Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I))
    (hg : ∀ s x, x ≠ o → g s x = 1) : False := by
  let f : C(I × I, ℂ) := ⟨fun p => blockDet b (W p), (continuous_blockDet b).comp W.continuous⟩
  have hf : ∀ p, f p = blockDet b (W p) := fun _ => rfl
  have hne : ∀ p, f p ≠ 0 := fun p => by
    rw [hf]; exact det_ne_zero b (hW p) (hM p) hMη (hb p)
  refine no_winding f hne (fun s => by rw [hf, h0, blockDet_one])
    (fun t => by rw [hf, h1, blockDet_one]) (fun t => by rw [hf, h2, blockDet_one]) fun s => ?_
  rw [hf, blockDet_of_isDiag b (h3 s), Finset.prod_eq_single ⟨o, ho⟩]
  · exact hg0 s
  · exact fun x _ hx => hg s x fun h => hx (Subtype.ext h)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The winding number obstruction.** -/
theorem false_of_null_loop [Finite ι] (W : C(I × I, Op (ι → ℕ))) (hu : ∀ p, IsUnit (W p))
    (h0 : ∀ s, W (0, s) = 1) (ha : ∀ t, W (t, 0) = 1) (hb : ∀ t, W (t, 1) = 1)
    (hK : ∀ p i, NearFace (fun x => x i) (W p - 1))
    {g : I → (ι → ℕ) → ℂ} (h1 : ∀ s, IsDiag (W (1, s)) (g s))
    (hg0 : ∀ s, g s 0 = Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I))
    (hg : ∀ s x, x ≠ 0 → g s x = 1) : False := by
  classical
  have hM0 : 0 < ‖invSec W hu‖ + 1 := by positivity
  obtain ⟨b, h0b, hR⟩ := exists_box (⟨fun p => W p - 1, by fun_prop⟩ : C(I × I, Op (ι → ℕ))) hK
    (show 0 < 1 / (2 * (‖invSec W hu‖ + 1)) by positivity)
  have hMη : (‖invSec W hu‖ + 1) * (1 / (2 * (‖invSec W hu‖ + 1))) < 1 := by
    have : (‖invSec W hu‖ + 1) * (1 / (2 * (‖invSec W hu‖ + 1))) = 1 / 2 := by field_simp
    rw [this]; norm_num
  exact false_of_box b h0b W (invSec W hu) (invSec_mul hu)
    (fun p => ((invSec W hu).norm_coe_le_norm p).trans (le_add_of_nonneg_right zero_le_one)) hMη
    (fun p => (hR p).le) h0 ha hb h1 hg0 hg

end ComplexityRankCornersImpl.ComplexityRankValues
