module

public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.BoundedLift
public import ComplexityRankCornersImpl.ComplexityRankValues.MayerVietoris

/-!
# The Mayer–Vietoris step

Let `A` decompose over algebras with the edge property. We give a criterion for a product
`u = ∏ (1 + v)` with `v ∈ L` and `u ∈ 1 + J` to be null-homotopic in `1 + L ⊓ J`: the product
`∏ (1 + h v)` has to be null-homotopic modulo `J` inside the small algebras `E`.
-/

@[expose] public section

open Topology Filter unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

open ComplexityRankValues

universe u

variable {A : Type u} [CStarAlgebra A] {L J : NonUnitalStarSubalgebra ℂ A}

theorem exists_mem_inf_near (hL : IsCIdeal L) (hJ : IsCIdeal J) {x j : A} (hx : x ∈ L)
    (hj : j ∈ J) {δ : ℝ} (hδ : 0 < δ) (h : ‖x - j‖ ≤ δ) : ∃ x' ∈ L ⊓ J, ‖x - x'‖ ≤ δ := by
  obtain ⟨Q, _, π, -, hker, -⟩ := exists_quotient hJ
  have h1 : ‖π x‖ ≤ δ := by
    have e : π x = π (x - j) := by rw [map_sub, (hker j).2 hj, sub_zero]
    rw [e]; exact (norm_map_le π _).trans h
  obtain ⟨a, ha, h2, h3⟩ := exists_small_lift hL.isClosed hx hδ h1
  exact ⟨x - a, ⟨sub_mem hx ha, (hker _).1 (by rw [map_sub, h2, sub_self])⟩, by
    rwa [sub_sub_cancel]⟩

open Classical in
/-- Paths in `L` that start at `0` and end in `J`. -/
noncomputable def endField (L J : NonUnitalStarSubalgebra ℂ A) (t : I) :
    NonUnitalStarSubalgebra ℂ A :=
  if t = 0 then ⊥ else if t = 1 then L ⊓ J else L

theorem endField_zero : endField L J 0 = ⊥ := ite_eq_left rfl

theorem endField_one : endField L J 1 = L ⊓ J := by
  rw [endField, ite_eq_right one_ne_zero, ite_eq_left rfl]

theorem endField_of_ne {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) : endField L J t = L := by
  rw [endField, ite_eq_right h0, ite_eq_right h1]

theorem endField_le (t : I) : endField L J t ≤ L := by
  by_cases h0 : t = 0
  · rw [h0, endField_zero]; exact bot_le
  by_cases h1 : t = 1
  · rw [h1, endField_one]; exact inf_le_left
  · exact (endField_of_ne h0 h1).le

theorem isField_endField (hL : IsCIdeal L) (hJ : IsCIdeal J) : IsField (endField L J) where
  ideal t := by
    by_cases h0 : t = 0
    · rw [h0, endField_zero]; exact isCIdeal_bot
    by_cases h1 : t = 1
    · rw [h1, endField_one]; exact hL.inf hJ
    · rw [endField_of_ne h0 h1]; exact hL
  lsc t := by
    by_cases h0 : t = 0
    · rw [h0, endField_zero]; exact Eventually.of_forall fun _ => bot_le
    by_cases h1 : t = 1
    · filter_upwards [isOpen_ne.mem_nhds h0] with s hs
      by_cases h : s = 1
      · rw [h1, h]
      · rw [h1, endField_one, endField_of_ne hs h]; exact inf_le_left
    · filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with s hs hs'
      rw [endField_of_ne h0 h1, endField_of_ne hs hs']

theorem near_endField {C : Type u} [CStarAlgebra C] {i : C →⋆ₙₐ[ℂ] A} (hL : IsCIdeal L)
    (hJ : IsCIdeal J) {x : I → A} (h0 : x 0 = 1) (hxL : ∀ t, x t - 1 ∈ L) {R δ : ℝ} (hR1 : 1 ≤ R)
    (hδ : 0 < δ) (hxS : ∀ t, ∃ c, ‖x t - 1 - i c‖ < δ)
    (hxJ : ∃ j ∈ J, ‖x 1 - 1 - j‖ ≤ R * δ) (t : I) :
    ∃ c, i c ∈ endField L J t ∧ ‖x t - 1 - i c‖ < 5 * R * δ := by
  have hRδ : δ ≤ R * δ := le_mul_of_one_le_left hδ.le hR1
  by_cases ht0 : t = 0
  · refine ⟨0, by rw [map_zero]; exact zero_mem _, ?_⟩
    rw [ht0, h0, sub_self, map_zero, sub_zero, norm_zero]
    positivity
  by_cases ht1 : t = 1
  · obtain ⟨j, hj, hjx⟩ := hxJ
    obtain ⟨x', hx', hxx⟩ := exists_mem_inf_near hL hJ (hxL 1) hj (by positivity) hjx
    obtain ⟨c, hc⟩ := hxS 1
    have h1 : ‖x' - i c‖ < R * δ + δ := by
      have e : x' - i c = (x 1 - 1 - i c) - (x 1 - 1 - x') := by abel
      rw [e]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    obtain ⟨d, hd, hd'⟩ := exists_near_ideal (hL.inf hJ) hx' (by positivity) ⟨c, h1⟩
    rw [ht1, endField_one]
    refine ⟨d, hd, ?_⟩
    have e : x 1 - 1 - i d = (x 1 - 1 - x') + (x' - i d) := by abel
    rw [e]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · rw [endField_of_ne ht0 ht1]
    obtain ⟨c, hc, h⟩ := exists_near_ideal hL (hxL t) hδ (hxS t)
    exact ⟨c, hc, h.trans_le (by linarith)⟩

theorem mem_pull_inf {C : Type u} [CStarAlgebra C] {i : C →⋆ₙₐ[ℂ] A} {c : C} :
    c ∈ pull i (L ⊓ J) ↔ c ∈ pull i L ⊓ pull i J := by
  rw [mem_pull, NonUnitalStarAlgebra.mem_inf, NonUnitalStarAlgebra.mem_inf, mem_pull, mem_pull]

/-- A path close to a subalgebra with the edge property. -/
theorem exists_pnull_near {S : NonUnitalStarSubalgebra ℂ A}
    (hS : Realized (fun C _ => Edge C) S) (hL : IsCIdeal L) (hJ : IsCIdeal J) (X X' : C(I, A))
    (h1 : ∀ t, X t * X' t = 1) (h2 : ∀ t, X' t * X t = 1) (h0 : X 0 = 1) (hXL : ∀ t, X t - 1 ∈ L)
    {R δ : ℝ} (hR1 : 1 ≤ R) (hR : ∀ t, ‖X t‖ ≤ R) (hR' : ∀ t, ‖X' t‖ ≤ R) (hδ : 0 < δ)
    (hXS : ∀ t, ∃ c ∈ S, ‖X t - 1 - c‖ < δ) (hXS' : ∀ t, ∃ c ∈ S, ‖X' t - 1 - c‖ < δ)
    (hXJ : ∃ j ∈ J, ‖X 1 - 1 - j‖ ≤ δ) (hsmall : 5 * R * δ * (2 * R + 5 * R * δ) < 1) :
    ∃ v, PNull (L ⊓ J) v ∧ ‖X 1 - v‖ < 5 * R * δ := by
  obtain ⟨C, _, i, hC, hi, hSi⟩ := hS
  have hRδ : δ ≤ R * δ := le_mul_of_one_le_left hδ.le hR1
  have e' : ∀ t, X' t - 1 = -(X' t * (X t - 1)) := fun t => by rw [mul_sub, h2, mul_one, neg_sub]
  have hn : ∀ {x : A}, (∃ c ∈ S, ‖x - c‖ < δ) → ∃ c, ‖x - i c‖ < δ := by
    rintro x ⟨c, hc, h⟩
    obtain ⟨d, rfl⟩ := (hSi c).1 hc
    exact ⟨d, h⟩
  obtain ⟨j, hj, hjX⟩ := hXJ
  have hf := near_endField (i := i) (x := X) hL hJ h0 hXL hR1 hδ (fun t => hn (hXS t))
    ⟨j, hj, hjX.trans hRδ⟩
  have hf' := near_endField (i := i) (x := X') hL hJ
    (by have := h1 0; rwa [h0, one_mul] at this)
    (fun t => by rw [e']; exact neg_mem (hL.mul_left _ _ (hXL t))) hR1 hδ (fun t => hn (hXS' t))
    ⟨-(X' 1 * j), neg_mem (hJ.mul_left _ _ hj), by
      have e : X' 1 - 1 - -(X' 1 * j) = -(X' 1 * (X 1 - 1 - j)) := by
        rw [e', mul_sub _ (X 1 - 1)]; abel
      rw [e, norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul (hR' 1) hjX (norm_nonneg _) (by linarith))⟩
  obtain ⟨u, hu, huX⟩ := exists_unit_approx hi (isField_endField hL hJ) X X' h1 h2 hR hR'
    (by positivity) hsmall hf hf'
  have hu0 : u 0 = 1 := by
    have := hu.mem 0
    rw [endField_zero, mem_pull, NonUnitalStarAlgebra.mem_bot, ← map_zero i] at this
    exact sub_eq_zero.1 (hi this)
  have hu1 : u 1 - 1 ∈ pull i L ⊓ pull i J := by
    have := hu.mem 1
    rwa [endField_one, mem_pull_inf] at this
  have huL : ∀ t, u t - 1 ∈ pull i L := fun t =>
    mem_pull.2 (endField_le t (mem_pull.1 (hu.mem t)))
  have h3 : PNull (pull i L) (u 1) := pnull_iff.2 ⟨u, hu.unit, huL, hu0, rfl⟩
  have hC' : Edge C := hC
  have h4 : PNull (pull i L ⊓ pull i J) (u 1) :=
    hC' (pull i L) (pull i J) hL.pull hJ.pull (u 1) h3 (NonUnitalStarAlgebra.mem_inf.1 hu1).2
  have h5 : PNull (pull i (L ⊓ J)) (u 1) := h4.mono fun x hx => mem_pull_inf.2 hx
  have h6 : PNull (L ⊓ J) (1 + i (u 1 - 1)) := h5.push
  have h7 := huX 1
  rw [push_apply] at h7
  exact ⟨1 + i (u 1 - 1), h6, h7⟩

/-! ### Lists of elements -/

/-- The straight path from `0` to `v`. -/
noncomputable def line (v : A) : C(I, A) := ⟨fun t => ((t : ℝ) : ℂ) • v, by fun_prop⟩

theorem line_zero (v : A) : line v 0 = 0 := by simp [line]

theorem line_one (v : A) : line v 1 = v := by simp [line]

/-- The product of the `1 + h v`. -/
def cutProd (h : A) (b : List A) : A := (b.map fun v => 1 + h * v).prod

theorem half_line {b : List A} (hb : ∀ v ∈ b, ‖v‖ ≤ 1 / 2) : Half (b.map line) := by
  intro w hw t
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
  change ‖((t : ℝ) : ℂ) • v‖ ≤ 1 / 2
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (hb v hv)

theorem prodSec_line_zero (b : List A) : prodSec (b.map line) 0 = 1 :=
  prodSec_eq_one fun w hw => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
    exact line_zero v

theorem cutSec_line_zero (h : A) (b : List A) : cutSec h (b.map line) 0 = 1 :=
  prodSec_eq_one fun w hw => by
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw'
    rw [lmul_apply, line_zero, mul_zero]

theorem prodSec_line_one (b : List A) :
    prodSec (b.map line) 1 = (b.map fun v => 1 + v).prod := by
  rw [prodSec_apply, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun v _ => congrArg (1 + ·) (line_one v))

theorem cutSec_line_one (h : A) (b : List A) : cutSec h (b.map line) 1 = cutProd h b := by
  rw [cutSec, prodSec_apply, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun v _ => ?_)
  change 1 + h * line v 1 = 1 + h * v
  rw [line_one]

theorem line_mem {v : A} (hv : v ∈ L) (t : I) : line v t ∈ L := SMulMemClass.smul_mem _ hv

theorem prodSec_line_mem (hL : IsCIdeal L) {b : List A} (hb : ∀ v ∈ b, v ∈ L) (t : I) :
    prodSec (b.map line) t - 1 ∈ L :=
  prodSec_sub_one_mem hL fun w hw => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact line_mem (hb v hv) t

theorem cutSec_line_mem (hL : IsCIdeal L) (h : A) {b : List A} (hb : ∀ v ∈ b, v ∈ L) (t : I) :
    cutSec h (b.map line) t - 1 ∈ L :=
  prodSec_sub_one_mem hL fun w hw => by
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw'
    exact hL.mul_left _ _ (line_mem (hb v hv) t)

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
