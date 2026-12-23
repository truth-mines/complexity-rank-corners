module

public import ComplexityRankCornersImpl.ComplexityRankValues.Ghost
public import ComplexityRankCornersImpl.ComplexityRankValues.Polar
public import ComplexityRankCornersImpl.ComplexityRankValues.Transfer

/-!
# Using the vanishing property of a subalgebra

Let `i : C → A` be the inclusion of an algebra with the vanishing property. A function on the cube
with values in `A` that is close to `1 + C` can be compared with one in `1 + C`, and then the
vanishing property for `C` gives null-homotopies in `A`.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

universe u

variable {A C : Type u} [CStarAlgebra A] [CStarAlgebra C] {i : C →⋆ₙₐ[ℂ] A} {ι : Type} [Finite ι]
  {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {L : Y → NonUnitalStarSubalgebra ℂ A}
  {J : ι → NonUnitalStarSubalgebra ℂ A}

omit [Finite ι] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] in
theorem mem_cubeField_pull (hi : Function.Injective i) {p : (ι → I) × Y} {x : C}
    (hx : i x ∈ cubeField J L p) :
    x ∈ cubeField (fun a => pull i (J a)) (fun y => pull i (L y)) p := by
  obtain ⟨h1, h2, h3⟩ := mem_cubeField.1 hx
  exact mem_cubeField.2 ⟨mem_pull.2 h1, fun a ha => mem_pull.2 (h2 a ha), fun h =>
    hi (by rw [h3 h, map_zero])⟩

omit [Finite ι] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] in
theorem pull_inf_iInf_le (y : Y) :
    pull i (L y) ⊓ ⨅ a, pull i (J a) ≤ pull i (L y ⊓ ⨅ a, J a) := by
  intro x hx
  obtain ⟨h1, h2⟩ := NonUnitalStarAlgebra.mem_inf.1 hx
  exact mem_pull.2 (NonUnitalStarAlgebra.mem_inf.2 ⟨mem_pull.1 h1, mem_iInf'.2 fun a =>
    mem_pull.1 (mem_iInf'.1 h2 a)⟩)

/-- The inverse of an element close to an invertible element. -/
theorem norm_inverse_le_of_near {a a' b b' : A} (h1 : a' * a = 1) (h2 : b * b' = 1) {R δ : ℝ}
    (ha : ‖a'‖ ≤ R) (hR : 0 ≤ R) (hδ : R * δ ≤ 1 / 2) (hab : ‖a - b‖ ≤ δ) : ‖b'‖ ≤ 2 * R := by
  have e : b' = a' + a' * (a - b) * b' := by
    calc b' = a' * a * b' := by rw [h1, one_mul]
      _ = a' * (b * b') + a' * (a - b) * b' := by noncomm_ring
      _ = _ := by rw [h2, mul_one]
  have h3 : ‖b'‖ ≤ R + 1 / 2 * ‖b'‖ := by
    calc ‖b'‖ = ‖a' + a' * (a - b) * b'‖ := by rw [← e]
      _ ≤ ‖a'‖ + ‖a'‖ * ‖a - b‖ * ‖b'‖ := (norm_add_le _ _).trans (by
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _))
      _ ≤ R + R * δ * ‖b'‖ := by gcongr
      _ ≤ _ := by gcongr
  linarith

theorem push_inverse {c : C} (hc : IsUnit c) :
    (1 + i (c - 1)) * (1 + i (Ring.inverse c - 1)) = 1 ∧
      (1 + i (Ring.inverse c - 1)) * (1 + i (c - 1)) = 1 := by
  constructor
  · rw [ComplexityRankValues.one_add_mul, Ring.mul_inverse_cancel _ hc, sub_self, map_zero,
      add_zero]
  · rw [ComplexityRankValues.one_add_mul, Ring.inverse_mul_cancel _ hc, sub_self, map_zero,
      add_zero]

theorem norm_le_of_push (hi : Function.Injective i) {c : C} {K : ℝ} (h : ‖1 + i (c - 1)‖ ≤ K) :
    ‖c‖ ≤ K + 2 := by
  have h1 : ‖(1 : A)‖ ≤ 1 := norm_one_le
  have h1' : ‖(1 : C)‖ ≤ 1 := norm_one_le
  have h2 : ‖c - 1‖ ≤ K + 1 := by
    rw [← NonUnitalStarAlgHom.norm_map i hi]
    have : i (c - 1) = 1 + i (c - 1) - 1 := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have : c = (c - 1) + 1 := by abel
  rw [this]
  exact (norm_add_le _ _).trans (by linarith)

theorem norm_push_sub_one_le (hi : Function.Injective i) {c : C} {K : ℝ} (h : ‖c‖ ≤ K) :
    ‖i (c - 1)‖ ≤ K + 1 := by
  rw [NonUnitalStarAlgHom.norm_map i hi]
  exact (norm_sub_le _ _).trans (add_le_add h norm_one_le)

/-- Bounds in `C` for an element whose image is close to an invertible element. -/
theorem norm_bounds_of_near (hi : Function.Injective i) {c : C} (hc : IsUnit c) {a a' : A}
    (ha : a' * a = 1) {R δ : ℝ} (hR1 : 1 ≤ R) (hR : ‖a‖ ≤ R) (hR' : ‖a'‖ ≤ R) (hδ1 : R * δ ≤ 1 / 2)
    (hδ2 : δ ≤ 1) (h : ‖a - (1 + i (c - 1))‖ ≤ δ) :
    ‖c‖ ≤ 2 * R + 3 ∧ ‖Ring.inverse c‖ ≤ 2 * R + 3 := by
  constructor
  · have h1 : ‖1 + i (c - 1)‖ ≤ R + 1 := by
      have : 1 + i (c - 1) = a - (a - (1 + i (c - 1))) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add hR (h.trans hδ2))
    exact (norm_le_of_push hi h1).trans (by linarith)
  · have h1 : ‖1 + i (Ring.inverse c - 1)‖ ≤ 2 * R :=
      norm_inverse_le_of_near ha (push_inverse hc).1 hR' (by linarith) hδ1 h
    exact (norm_le_of_push hi h1).trans (by linarith)

omit [Finite ι] [T2Space Y] in
/-- A null-homotopic section of `1 + C` has a null-homotopy in `A` with bounds. -/
theorem exists_bounded_push (hi : Function.Injective i) {F : Y → NonUnitalStarSubalgebra ℂ C}
    {K : Y → NonUnitalStarSubalgebra ℂ A} (hF : ∀ y, IsCIdeal (F y))
    (hFK : ∀ y, ∀ x ∈ F y, i x ∈ K y) {v : C(Y, C)} (hv : Null F v) {R : ℝ} (hR1 : 1 ≤ R)
    (h1 : ∀ y, ‖v y‖ ≤ R) (h2 : ∀ y, ‖Ring.inverse (v y)‖ ≤ R) :
    ∃ G G' : C(I × Y, A), (∀ p, G p * G' p = 1) ∧ (∀ p, G' p * G p = 1) ∧
      (∀ p, G p - 1 ∈ K p.2) ∧ (∀ p, G' p - 1 ∈ K p.2) ∧
      (∀ y, G (0, y) = 1) ∧ (∀ y, G (1, y) = 1 + i (v y - 1)) ∧
      (∀ p, (∃ c, i c = G p - 1) ∧ ‖G p - 1‖ ≤ 2 * R + 1) ∧
      ∀ p, (∃ c, i c = G' p - 1) ∧ ‖G' p - 1‖ ≤ 2 * R + 1 := by
  obtain ⟨g, hg, hg0, hg1, hgb⟩ := exists_bounded_null hF hv hR1 h1 h2
  have hG : ∀ (w : C(I × Y, C)) (p), push i w p - 1 = i (w p - 1) := fun w p => by
    rw [push_apply, add_sub_cancel_left]
  have hinv : ∀ p, invSec g hg.unit p = Ring.inverse (g p) := fun _ => rfl
  refine ⟨push i g, push i (invSec g hg.unit), fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_,
    fun y => ?_, fun y => ?_, fun p => ⟨⟨g p - 1, (hG _ _).symm⟩, ?_⟩,
    fun p => ⟨⟨invSec g hg.unit p - 1, (hG _ _).symm⟩, ?_⟩⟩
  · rw [push_apply, push_apply, hinv]; exact (push_inverse (hg.unit p)).1
  · rw [push_apply, push_apply, hinv]; exact (push_inverse (hg.unit p)).2
  · rw [hG]; exact hFK _ _ (hg.mem p)
  · rw [hG, hinv]; exact hFK _ _ ((hF p.2).inverse_sub_one (hg.unit p) (hg.mem p))
  · rw [push_apply, hg0, sub_self, map_zero, add_zero]
  · rw [push_apply, hg1]
  · rw [hG]; exact norm_push_sub_one_le hi (hgb p).1
  · rw [hG, hinv]; exact norm_push_sub_one_le hi ((hgb p).2.trans (by linarith))

/-- A null-homotopy with bounds that depend only on `R`. -/
theorem exists_bounded_homotopy (hC : Ghost ι C) (hi : Function.Injective i) (hL : IsField L)
    (hJ : ∀ a, IsCIdeal (J a)) (P P' : C((ι → I) × Y, A)) (hP1 : ∀ p, P p * P' p = 1)
    (hP2 : ∀ p, P' p * P p = 1) {R δ : ℝ} (hR1 : 1 ≤ R) (hR : ∀ p, ‖P p‖ ≤ R)
    (hR' : ∀ p, ‖P' p‖ ≤ R) (hδ : 0 < δ) (hRδ : δ * (2 * R + δ) < 1)
    (hP : ∀ p, ∃ c, i c ∈ cubeField J L p ∧ ‖P p - 1 - i c‖ < δ)
    (hP' : ∀ p, ∃ c, i c ∈ cubeField J L p ∧ ‖P' p - 1 - i c‖ < δ) :
    ∃ G G' : C(I × Y, A), (∀ p, G p * G' p = 1) ∧ (∀ p, G' p * G p = 1) ∧
      (∀ p, G p - 1 ∈ L p.2 ⊓ ⨅ a, J a) ∧ (∀ p, G' p - 1 ∈ L p.2 ⊓ ⨅ a, J a) ∧
      (∀ y, G (0, y) = 1) ∧ (∀ y, ‖corner P y - G (1, y)‖ < δ) ∧
      (∀ p, (∃ c, i c = G p - 1) ∧ ‖G p - 1‖ ≤ 4 * R + 7) ∧
      ∀ p, (∃ c, i c = G' p - 1) ∧ ‖G' p - 1‖ ≤ 4 * R + 7 := by
  obtain ⟨u, hu, hPu⟩ := exists_unit_approx hi (hL.cube hJ) P P' hP1 hP2 hR hR' hδ hRδ hP hP'
  have hδ1 : R * δ ≤ 1 / 2 := by nlinarith
  have hδ2 : δ ≤ 1 := by nlinarith
  have hu' : IsUnitSection (cubeField (fun a => pull i (J a)) fun y => pull i (L y)) u :=
    ⟨hu.unit, fun p => mem_cubeField_pull hi (mem_pull.1 (hu.mem p))⟩
  have hnull := hC Y (fun y => pull i (L y)) (fun a => pull i (J a)) hL.pull (fun a => (hJ a).pull)
    u hu'
  have hF : ∀ y, IsCIdeal (pull i (L y) ⊓ ⨅ a, pull i (J a)) := fun y =>
    ((hL.ideal y).pull).inf (isCIdeal_iInf fun a => (hJ a).pull)
  have hPu' : ∀ p, ‖P p - (1 + i (u p - 1))‖ < δ := fun p => by
    have := hPu p
    rwa [push_apply] at this
  have hb := fun p => norm_bounds_of_near hi (hu.unit p) (hP2 p) hR1 (hR p) (hR' p) hδ1 hδ2
    (hPu' p).le
  obtain ⟨G, G', h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_bounded_push hi hF
    (fun y x hx => mem_pull.1 (pull_inf_iInf_le y hx)) hnull (R := 2 * R + 3) (by linarith)
    (fun y => (hb _).1) (fun y => (hb _).2)
  have hK : 2 * (2 * R + 3) + 1 = 4 * R + 7 := by ring
  rw [hK] at h7 h8
  refine ⟨G, G', h1, h2, h3, h4, h5, fun y => ?_, h7, h8⟩
  rw [h6]
  exact hPu' _

/-- A function close to `1 + C` has a corner that is close to a null-homotopic one. -/
theorem exists_null_near (hC : Ghost ι C) (hi : Function.Injective i) (hL : IsField L)
    (hJ : ∀ a, IsCIdeal (J a)) (f f' : C(I × ((ι → I) × Y), A)) (hf1 : ∀ p, f p * f' p = 1)
    (hf2 : ∀ p, f' p * f p = 1) {R δ : ℝ} (hR : ∀ p, ‖f p‖ ≤ R) (hR' : ∀ p, ‖f' p‖ ≤ R)
    (hδ : 0 < δ) (hRδ : δ * (2 * R + δ) < 1)
    (hf : ∀ p, ∃ c, i c ∈ loopField (cubeField J L) p ∧ ‖f p - 1 - i c‖ < δ)
    (hf' : ∀ p, ∃ c, i c ∈ loopField (cubeField J L) p ∧ ‖f' p - 1 - i c‖ < δ) :
    ∃ w : C(I × Y, A), Null (fun p => loopField L p ⊓ ⨅ a, J a) w ∧
      ∀ s y, ‖f (s, (fun _ => 1, y)) - w (s, y)‖ < δ := by
  obtain ⟨u, hu, hfu⟩ := exists_unit_approx hi (hL.cube hJ).loop f f' hf1 hf2 hR hR' hδ hRδ hf hf'
  let u' : C((ι → I) × (I × Y), C) := u.comp ⟨fun p => (p.2.1, (p.1, p.2.2)), by fun_prop⟩
  have hu' :
      IsUnitSection (cubeField (fun a => pull i (J a)) fun p => pull i (loopField L p)) u' := by
    refine ⟨fun p => hu.unit _, fun p => mem_cubeField_pull hi ?_⟩
    obtain ⟨h1, h2⟩ := mem_loopField.1 (mem_pull.1 (hu.mem (p.2.1, (p.1, p.2.2))))
    obtain ⟨h3, h4, h5⟩ := mem_cubeField.1 h1
    exact mem_cubeField.2 ⟨mem_loopField.2 ⟨h3, h2⟩, h4, h5⟩
  have hnull := hC (I × Y) (fun p => pull i (loopField L p)) (fun a => pull i (J a)) hL.loop.pull
    (fun a => (hJ a).pull) u' hu'
  refine ⟨push i (corner u'), Null.push (hnull.mono fun p => pull_inf_iInf_le p), fun s y => ?_⟩
  exact hfu (s, (fun _ => 1, y))

/-- An element of an ideal that is close to a subalgebra is close to an element of the
intersection. -/
theorem exists_near_ideal {K : NonUnitalStarSubalgebra ℂ A} (hK : IsCIdeal K) {x : A} (hx : x ∈ K)
    {δ : ℝ} (hδ : 0 < δ) (h : ∃ c, ‖x - i c‖ < δ) : ∃ c, i c ∈ K ∧ ‖x - i c‖ < 2 * δ := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc', h2⟩ := exists_mem_near hK i hx hδ hc.le
  refine ⟨c', hc', ?_⟩
  have e : x - i c' = (x - i c) + i (c - c') := by rw [map_sub]; abel
  rw [e]
  have h3 : ‖i (c - c')‖ ≤ ‖c - c'‖ := NonUnitalStarAlgHom.norm_apply_le i _
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Products of elements close to `1 + S`. -/
theorem exists_near_mul {S : NonUnitalStarSubalgebra ℂ A} {x y : A} {K δ : ℝ}
    (hδ1 : δ ≤ 1) (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) (h1 : ∃ c ∈ S, ‖x - 1 - c‖ < δ)
    (h2 : ∃ c ∈ S, ‖y - 1 - c‖ < δ) : ∃ c ∈ S, ‖x * y - 1 - c‖ < δ * (2 * K + 2) := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  have hK : 0 ≤ K := (norm_nonneg _).trans hx
  have hδ0 : 0 < δ := (norm_nonneg _).trans_lt h1
  refine ⟨c + d + c * d, add_mem (add_mem hc hd) (mul_mem hc hd), ?_⟩
  have e : x * y - 1 - (c + d + c * d) = x * (y - 1 - d) + (x - 1 - c) * (1 + d) := by
    noncomm_ring
  have h3 : ‖1 + d‖ ≤ K + 1 := by
    have : 1 + d = y - (y - 1 - d) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add hy (h2.le.trans hδ1))
  rw [e]
  calc _ ≤ ‖x‖ * ‖y - 1 - d‖ + ‖x - 1 - c‖ * ‖1 + d‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ K * δ + δ * (K + 1) := by gcongr
    _ < δ * (2 * K + 2) := by linarith

end ComplexityRankCornersImpl.ComplexityRankValues
