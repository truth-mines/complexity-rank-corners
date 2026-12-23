module

public import ComplexityRankCornersImpl.ComplexityRankValues.Asymptotic

/-!
# Substituting `h` into a product

For a list `b` of functions with `‖b_k‖ ≤ 1/2` we compare `∏ (1 + h b_k)` with `1` modulo `C`, with
`∏ (1 + b_k)` modulo `D`, and with both modulo `E`.
-/

@[expose] public section

open Topology Filter

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {A 𝓘 : Type*} [CStarAlgebra A] {l : Filter 𝓘} {Z : Type} [TopologicalSpace Z]

/-- The product `∏ (1 + b_k)`. -/
def prodSec (b : List C(Z, A)) : C(Z, A) := (b.map fun v => 1 + v).prod

theorem prodSec_nil : prodSec ([] : List C(Z, A)) = 1 := rfl

theorem prodSec_cons (v : C(Z, A)) (b : List C(Z, A)) :
    prodSec (v :: b) = (1 + v) * prodSec b := by simp [prodSec]

theorem prodSec_apply (b : List C(Z, A)) (z : Z) :
    prodSec b z = (b.map fun v => 1 + v z).prod := by
  induction b with
  | nil => rfl
  | cons v b ih => rw [prodSec_cons, List.map_cons, List.prod_cons, ← ih]; rfl

/-- Multiplication by an element of `A`. -/
def lmul (h : A) (v : C(Z, A)) : C(Z, A) := ⟨fun z => h * v z, by fun_prop⟩

theorem lmul_apply (h : A) (v : C(Z, A)) (z : Z) : lmul h v z = h * v z := rfl

/-- The product `∏ (1 + h b_k)`. -/
def cutSec (h : A) (b : List C(Z, A)) : C(Z, A) := prodSec (b.map (lmul h))

theorem cutSec_cons (h : A) (v : C(Z, A)) (b : List C(Z, A)) :
    cutSec h (v :: b) = (1 + lmul h v) * cutSec h b := by
  rw [cutSec, List.map_cons, prodSec_cons]; rfl

/-- All members of the list are at most `1/2` in norm. -/
def Half (b : List C(Z, A)) : Prop := ∀ v ∈ b, ∀ z, ‖v z‖ ≤ 1 / 2

theorem Half.lmul {b : List C(Z, A)} (hb : Half b) {h : A} (hh : ‖h‖ ≤ 1) :
    Half (b.map (lmul h)) := by
  intro w hw z
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hh).trans (hb v hv z))

theorem isUnit_one_add_half {a : A} (ha : ‖a‖ ≤ 1 / 2) : IsUnit (1 + a) :=
  isUnit_one_add (ha.trans_lt (by norm_num))

theorem Half.isUnit {b : List C(Z, A)} (hb : Half b) (z : Z) : IsUnit (prodSec b z) := by
  induction b with
  | nil => exact isUnit_one
  | cons v b ih =>
    rw [prodSec_cons]
    exact (isUnit_one_add_half (hb v List.mem_cons_self z)).mul
      (ih fun w hw => hb w (List.mem_cons_of_mem _ hw))

theorem inverse_mul_of_isUnit {a b : A} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul]

theorem Half.inverse_cons {v : C(Z, A)} {b : List C(Z, A)} (hb : Half (v :: b)) (z : Z) :
    Ring.inverse (prodSec (v :: b) z) = Ring.inverse (prodSec b z) * Ring.inverse (1 + v z) := by
  rw [prodSec_cons]
  exact inverse_mul_of_isUnit (isUnit_one_add_half (hb v List.mem_cons_self z))
    (Half.isUnit (fun w hw => hb w (List.mem_cons_of_mem _ hw)) z)

theorem Half.norm_le {b : List C(Z, A)} (hb : Half b) (z : Z) :
    ‖prodSec b z‖ ≤ 2 ^ b.length ∧ ‖Ring.inverse (prodSec b z)‖ ≤ 2 ^ b.length := by
  have h1' : ‖(1 : A)‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := (1 : A))
    simp only [star_one, mul_one] at h
    nlinarith [norm_nonneg (1 : A)]
  induction b with
  | nil => exact ⟨by simpa [prodSec] using h1', by simpa [prodSec] using h1'⟩
  | cons v b ih =>
    have hv := hb v List.mem_cons_self z
    obtain ⟨i1, i2⟩ := ih fun w hw => hb w (List.mem_cons_of_mem _ hw)
    constructor
    · rw [prodSec_cons, List.length_cons, pow_succ']
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact (norm_add_le (1 : A) (v z)).trans (by linarith)
    · rw [hb.inverse_cons, List.length_cons, pow_succ]
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact norm_inverse_one_add_le hv

variable [CompactSpace Z] {S : 𝓘 → NonUnitalStarSubalgebra ℂ A} {F : 𝓘 → Z → A} {h g : 𝓘 → A}

theorem Asym.inverse_cutSec_mul (H : Asym l h S g) {b : List C(Z, A)} (hb : Half b)
    (hF : Abs l S F) : Abs l S fun i z => Ring.inverse (cutSec (h i) b z) * F i z := by
  induction b generalizing F with
  | nil => simpa [cutSec, prodSec] using hF
  | cons v b ih =>
    have h1 := ih (fun w hw => hb w (List.mem_cons_of_mem _ hw))
      (H.inverse_mul (hb v List.mem_cons_self) hF)
    have e : ∀ i z, Ring.inverse (cutSec (h i) (v :: b) z) * F i z =
        Ring.inverse (cutSec (h i) b z) * (Ring.inverse (1 + h i * v z) * F i z) := fun i z => by
      rw [cutSec, List.map_cons, Half.inverse_cons (v := lmul (h i) v)
        (by simpa using hb.lmul (H.norm_le i)), mul_assoc]
      rfl
    simp only [e]
    exact h1

/-- Modulo `C`. -/
theorem abs_cutSec_sub_one (H : Asym l h S h) (b : List C(Z, A)) :
    Abs l S fun i z => cutSec (h i) b z - 1 := by
  induction b with
  | nil =>
    have := H.abs_gen (0 : C(Z, A))
    simpa [cutSec, prodSec] using this
  | cons v b ih =>
    have := (H.one_add_mul v ih).add (H.abs_gen v)
    refine cast (congrArg _ (funext fun i => funext fun z => ?_)) this
    rw [cutSec_cons]
    change (1 + h i * v z) * (cutSec (h i) b z - 1) + h i * v z =
      (1 + h i * v z) * cutSec (h i) b z - 1
    noncomm_ring

/-- Modulo `D`. -/
theorem abs_prodSec_sub_cutSec (H : Asym l h S fun i => 1 - h i) (b : List C(Z, A)) :
    Abs l S fun i z => prodSec b z - cutSec (h i) b z := by
  induction b with
  | nil =>
    have := H.abs_gen (0 : C(Z, A))
    simpa [cutSec, prodSec] using this
  | cons v b ih =>
    have := (H.one_add_mul v ih).add (H.abs_gen (v * prodSec b))
    refine cast (congrArg _ (funext fun i => funext fun z => ?_)) this
    rw [cutSec_cons, prodSec_cons]
    change (1 + h i * v z) * (prodSec b z - cutSec (h i) b z) + (1 - h i) * (v z * prodSec b z) =
      (1 + v z) * prodSec b z - (1 + h i * v z) * cutSec (h i) b z
    noncomm_ring

theorem Asym.abs_twist (H : Asym l h S fun i => h i * (1 - h i)) (v w : C(Z, A)) :
    Abs l S fun i z => h i * (v z * ((1 - h i) * w z)) := by
  have b1 : Bdd (Z := Z) fun i _ => 1 - h i := by
    simpa only [sub_eq_add_neg, ContinuousMap.one_apply] using
      (Bdd.const (𝓘 := 𝓘) (1 : C(Z, A))).add H.bdd_h.neg
  refine (H.abs_gen (v * w)).of_sub_small
    (H.bdd_h.mul ((Bdd.const v).mul (b1.mul (Bdd.const w)))) ?_
  have h1 := ((small_comm zero_le_one H.norm_le H.comm v).mul_right
    (Bdd.const (𝓘 := 𝓘) w)).mul_left H.bdd_h
  intro δ hδ
  filter_upwards [h1 δ hδ] with i hi z
  have e : h i * (v z * ((1 - h i) * w z)) - h i * (1 - h i) * (v * w) z =
      h i * ((h i * v z - v z * h i) * w z) := by
    rw [ContinuousMap.mul_apply]; noncomm_ring
  rw [e]
  exact hi z

/-- Modulo `E`. -/
theorem abs_cutSec_sub (H : Asym l h S fun i => h i * (1 - h i)) (b : List C(Z, A)) :
    Abs l S fun i z => cutSec (h i) b z - 1 - h i * (prodSec b z - 1) := by
  induction b with
  | nil =>
    have := H.abs_gen (0 : C(Z, A))
    simpa [cutSec, prodSec] using this
  | cons v b ih =>
    have := (H.one_add_mul v ih).add (H.abs_twist v (prodSec b - 1)).neg
    refine cast (congrArg _ (funext fun i => funext fun z => ?_)) this
    rw [cutSec_cons, prodSec_cons]
    change (1 + h i * v z) * (cutSec (h i) b z - 1 - h i * (prodSec b z - 1)) +
      -(h i * (v z * ((1 - h i) * (prodSec b z - 1)))) =
      (1 + h i * v z) * cutSec (h i) b z - 1 - h i * ((1 + v z) * prodSec b z - 1)
    noncomm_ring

end ComplexityRankCornersImpl.ComplexityRankValues
