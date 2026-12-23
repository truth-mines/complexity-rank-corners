module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Transport
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Approximation and asymptotic corners

Tools to pass between approximations in `A` and exact membership in `Q A`, and the classes of
sequences in the algebras `cornerSet`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

/-! ### Scalar sequences -/

/-- A bounded sequence of scalars. -/
def scal (l : ℕ → ℂ) (h : ∀ n, ‖l n‖ ≤ 1) : BSeq A :=
  BSeq.of (fun n => l n • 1) ‖(1 : A)‖ fun n => by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (h n)

theorem scal_comm {l : ℕ → ℂ} (h : ∀ n, ‖l n‖ ≤ 1) (q : Q A) :
    cls (scal l h) * q = q * cls (scal l h) := by
  obtain ⟨a, rfl⟩ := cls_surjective q
  rw [← map_mul, ← map_mul]
  refine congrArg cls (Subtype.ext (funext fun n => ?_))
  change l n • (1 : A) * a.1 n = a.1 n * l n • (1 : A)
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem scal_mem {l : ℕ → ℂ} (h : ∀ n, ‖l n‖ ≤ 1) (S : ℕ → StarSubalgebra ℂ A) :
    cls (scal l h) ∈ asympRing S :=
  cls_mem_asympRing fun n => (S n).smul_mem (one_mem _) (l n)

/-! ### Approximation and membership -/

theorem mem_Asymp_of_approx {S : ℕ → Set A} {a : BSeq A} {r : ℝ}
    (h : ∀ n : ℕ, ∃ c ∈ S n, ‖a.1 n - c‖ ≤ r * (1 / ((n : ℝ) + 1))) : cls a ∈ Asymp S := by
  choose c hc hac using h
  have hlim : Tendsto (fun n : ℕ => r * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  obtain ⟨s, hs⟩ := a.2
  have hr : 0 ≤ r := by
    have := (norm_nonneg _).trans (hac 0)
    simpa using this
  have hb : ∀ n, ‖c n‖ ≤ s + r := fun n => by
    have h1 : ‖c n‖ ≤ ‖a.1 n‖ + ‖a.1 n - c n‖ := by
      calc ‖c n‖ = ‖a.1 n - (a.1 n - c n)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have h2 : r * (1 / ((n : ℝ) + 1)) ≤ r :=
      mul_le_of_le_one_right hr (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith [hs n, hac n]
  refine ⟨BSeq.of c _ hb, hc, Eq.symm ?_⟩
  rw [cls_eq]
  exact squeeze_zero_norm hac hlim

theorem mem_asympRing_of_approx {S : ℕ → StarSubalgebra ℂ A} {a : BSeq A} {r : ℝ}
    (h : ∀ n : ℕ, ∃ c ∈ S n, ‖a.1 n - c‖ ≤ r * (1 / ((n : ℝ) + 1))) : cls a ∈ asympRing S :=
  mem_asympRing.2 (mem_Asymp_of_approx (S := fun n => (S n : Set A)) h)

theorem cls_mem_of_ball {S : ℕ → Set A} (hS : ∀ n, ∀ x ∈ S n, ∀ t : ℂ, t • x ∈ S n)
    {T : ℕ → StarSubalgebra ℂ A} {K : ℝ}
    (h : ∀ n : ℕ, ∀ e ∈ S n, ‖e‖ ≤ 1 → ∃ c ∈ T n, ‖e - c‖ ≤ K * (1 / ((n : ℝ) + 1))) {a : BSeq A}
    (ha : ∀ n, a.1 n ∈ S n) : cls a ∈ asympRing T := by
  obtain ⟨s, hs⟩ := a.2
  set r : ℝ := max s 1
  have hr : 0 < r := lt_max_of_lt_right one_pos
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine mem_asympRing_of_approx (r := r * K) fun n => ?_
  obtain ⟨c, hc, hac⟩ := h n ((r : ℂ)⁻¹ • a.1 n) (hS n _ (ha n) _) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_le_iff₀ hr, mul_one]
    exact (hs n).trans (le_max_left _ _))
  refine ⟨(r : ℂ) • c, (T n).smul_mem hc _, ?_⟩
  have e : a.1 n - (r : ℂ) • c = (r : ℂ) • ((r : ℂ)⁻¹ • a.1 n - c) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr', one_smul]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_assoc]
  gcongr

theorem asympRing_le {S T : ℕ → StarSubalgebra ℂ A}
    (h : ∀ n : ℕ, ∀ e ∈ S n, ‖e‖ ≤ 1 → ∃ c ∈ T n, ‖e - c‖ < 1 / ((n : ℝ) + 1)) :
    asympRing S ≤ asympRing T := by
  rintro _ ⟨a, ha, rfl⟩
  refine cls_mem_of_ball (S := fun n => S n) (K := 1) (fun n x hx t => (S n).smul_mem hx t)
    (fun n e he he1 => ?_) ha
  obtain ⟨c, hc, h1⟩ := h n e he he1
  exact ⟨c, hc, by rw [one_mul]; exact h1.le⟩

/-! ### Exact projections -/

theorem exists_proj_mem {z : Q A} (hsa : IsSA z) (hz : z * z = z) {S : ℕ → StarSubalgebra ℂ A}
    (hS : ∀ n, FiniteDimensional ℂ (S n)) (hm : z ∈ asympRing S) :
    ∃ e : BSeq A, (∀ n, IsStarProjection (e.1 n)) ∧ cls e = z ∧ ∀ n, e.1 n ∈ S n := by
  obtain ⟨a, ha, haS, rfl⟩ := hsa.exists_mem hm
  obtain ⟨e, he, hea, heS, -⟩ := exists_projections ha hz
  have := hS
  exact ⟨e, he, hea, fun n => heS (S n) (isClosed_of_finiteDimensional _) n (haS n)⟩

theorem exists_proj_below {z : Q A} (hsa : IsSA z) (hz : z * z = z) {g : BSeq A}
    (hg : ∀ n, IsStarProjection (g.1 n)) (h1 : cls g * z = z) (h2 : z * cls g = z) :
    ∃ e : BSeq A, (∀ n, IsStarProjection (e.1 n)) ∧ cls e = z ∧
      (∀ n, g.1 n * e.1 n = e.1 n) ∧ ∀ n, e.1 n * g.1 n = e.1 n := by
  obtain ⟨a, ha, rfl⟩ := hsa
  have hb : cls (g * a * g) = cls a := by rw [map_mul, map_mul, h1, h2]
  have hgg := fun n => (hg n).isIdempotentElem.eq
  obtain ⟨e, he, hea, -, hge⟩ := exists_projections (a := g * a * g) (fun n => by
    change star (g.1 n * a.1 n * g.1 n) = g.1 n * a.1 n * g.1 n
    rw [star_mul, star_mul, (hg n).isSelfAdjoint.star_eq, (ha n).star_eq, mul_assoc])
    (by rw [hb, hz])
  have h3 := fun n => hge n (g.1 n)
    (by change g.1 n * (g.1 n * a.1 n * g.1 n) = g.1 n * a.1 n * g.1 n
        rw [← mul_assoc, ← mul_assoc, hgg])
    (by change g.1 n * a.1 n * g.1 n * g.1 n = g.1 n * a.1 n * g.1 n
        rw [mul_assoc, hgg])
  exact ⟨e, he, hea.trans hb, fun n => (h3 n).1, fun n => (h3 n).2⟩

/-! ### Asymptotic corners -/

theorem mem_corner {S : ℕ → StarSubalgebra ℂ A} {e u r s : BSeq A} (hu : cls u = 1) {q : Q A}
    (hq : q ∈ asympRing S) {l m : ℕ → ℂ} (hl : ∀ n, ‖l n‖ ≤ 1) (hm : ∀ n, ‖m n‖ ≤ 1) :
    cls e * q * cls e + cls (scal l hl) * cls r + cls (scal m hm) * cls s ∈
      Asymp fun n => cornerSet (S n) (e.1 n) (u.1 n) (r.1 n) (s.1 n) := by
  obtain ⟨a, ha, rfl⟩ := hq
  have hu' : cls (adj u) = 1 := by
    have h1 : cls u = cls (1 : BSeq A) := by rw [hu, map_one]
    rw [cls_adj h1, ← map_one cls]
    exact congrArg cls (Subtype.ext (funext fun n => star_one A))
  refine ⟨u * (e * a * e) * adj u + scal l hl * r + scal m hm * s, fun n =>
    ⟨a.1 n, ha n, l n, m n, ?_⟩, ?_⟩
  · change u.1 n * (e.1 n * a.1 n * e.1 n) * star (u.1 n) + l n • (1 : A) * r.1 n +
      m n • (1 : A) * s.1 n = _
    rw [smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]
  · simp only [map_add, map_mul, hu, hu', one_mul, mul_one]

/-- The form without scalar sequences. -/
theorem mem_corner' {S : ℕ → StarSubalgebra ℂ A} {e u r s : BSeq A} (hu : cls u = 1) {q : Q A}
    (hq : q ∈ asympRing S) (h : cls e * q * cls e = q) :
    q ∈ Asymp fun n => cornerSet (S n) (e.1 n) (u.1 n) (r.1 n) (s.1 n) := by
  have h0 : cls (scal (fun _ => 0) (by simp) : BSeq A) = 0 := by
    rw [← map_zero cls]
    exact congrArg cls (Subtype.ext (funext fun n => zero_smul ℂ (1 : A)))
  have := mem_corner (e := e) (r := r) (s := s) hu hq (l := fun _ => 0) (m := fun _ => 0) (by simp)
    (by simp)
  rwa [h0, zero_mul, zero_mul, add_zero, add_zero, h] at this

theorem exists_contraction {a c : BSeq A} (hc : ∀ n, ‖c.1 n‖ ≤ 1) (h : cls a = cls c) :
    ∃ b : BSeq A, (∀ n, ‖b.1 n‖ ≤ 1) ∧ cls b = cls a ∧ ∀ n, ∃ t : ℂ, b.1 n = t • a.1 n := by
  have key : ∀ n, ∃ b : A, ‖b‖ ≤ 1 ∧ ‖b - a.1 n‖ ≤ ‖a.1 n - c.1 n‖ ∧ ∃ t : ℂ, b = t • a.1 n := by
    intro n
    rcases le_or_gt ‖a.1 n‖ 1 with h1 | h1
    · exact ⟨a.1 n, h1, by simp, 1, (one_smul _ _).symm⟩
    · have h0 : 0 < ‖a.1 n‖ := one_pos.trans h1
      refine ⟨((‖a.1 n‖⁻¹ : ℝ) : ℂ) • a.1 n, ?_, ?_, _, rfl⟩
      · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · have e : ((‖a.1 n‖⁻¹ : ℝ) : ℂ) • a.1 n - a.1 n = ((‖a.1 n‖⁻¹ - 1 : ℝ) : ℂ) • a.1 n := by
          push_cast; rw [sub_smul, one_smul]
        rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
          rw [sub_nonpos]; exact inv_le_one_of_one_le₀ h1.le), neg_sub, sub_mul,
          inv_mul_cancel₀ h0.ne', one_mul]
        linarith [norm_sub_norm_le (a.1 n) (c.1 n), hc n]
  choose b hb hba ht using key
  refine ⟨BSeq.of b 1 hb, hb, ?_, ht⟩
  rw [cls_eq_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact (hba n).trans_lt hn

theorem cornerSet_smul {S : StarSubalgebra ℂ A} {e u r s y : A} (hy : y ∈ cornerSet S e u r s)
    (t : ℂ) : t • y ∈ cornerSet S e u r s := by
  obtain ⟨x, hx, l, m, rfl⟩ := hy
  refine ⟨t • x, S.smul_mem hx t, t * l, t * m, ?_⟩
  simp only [smul_add, smul_smul, mul_smul_comm, smul_mul_assoc]

/-- The class of a bounded sequence in the unit balls of the corner algebras of `E n`. -/
theorem exists_class_form {E : ℕ → StarSubalgebra ℂ A} {e u r s : BSeq A}
    (he : ∀ n, IsStarProjection (e.1 n)) (heE : ∀ n, e.1 n ∈ E n)
    (hu : ∀ n, star (u.1 n) * u.1 n = 1) (hu1 : cls u = 1) (hr : ∀ n, IsStarProjection (r.1 n))
    (hs : ∀ n, IsStarProjection (s.1 n)) (hrs : ∀ n, r.1 n * s.1 n = 0) {a : BSeq A}
    (ha1 : ∀ n, ‖a.1 n‖ ≤ 1)
    (ha : ∀ n, a.1 n = 0 ∨ u.1 n * e.1 n * star (u.1 n) * r.1 n = 0 ∧
      u.1 n * e.1 n * star (u.1 n) * s.1 n = 0 ∧
      a.1 n ∈ cornerSet (E n) (e.1 n) (u.1 n) (r.1 n) (s.1 n)) :
    ∃ q ∈ asympRing E, cls e * q * cls e = q ∧ ∃ (l m : ℕ → ℂ) (hl : ∀ n, ‖l n‖ ≤ 1)
      (hm : ∀ n, ‖m n‖ ≤ 1), cls a = q + cls (scal l hl) * cls r + cls (scal m hm) * cls s := by
  have key : ∀ n, ∃ x ∈ E n, ‖x‖ ≤ 1 ∧ e.1 n * x * e.1 n = x ∧ ∃ l m : ℂ, ‖l‖ ≤ 1 ∧ ‖m‖ ≤ 1 ∧
      a.1 n = u.1 n * x * star (u.1 n) + l • r.1 n + m • s.1 n := by
    intro n
    rcases ha n with h | ⟨h1, h2, h3⟩
    · exact ⟨0, zero_mem _, by simp, by simp, 0, 0, by simp, by simp, by simp [h]⟩
    · exact exists_normal_form (he n) (heE n) (hu n) (hr n) (hs n) (hrs n) h1 h2 h3 (ha1 n)
  choose x hx hx1 hex l m hl hm hal using key
  have hu' : cls (adj u) = 1 := by
    have h1 : cls u = cls (1 : BSeq A) := by rw [hu1, map_one]
    rw [cls_adj h1, ← map_one cls]
    exact congrArg cls (Subtype.ext (funext fun n => star_one A))
  refine ⟨cls (BSeq.of x 1 hx1), cls_mem_asympRing hx, ?_, l, m, hl, hm, ?_⟩
  · rw [← map_mul, ← map_mul]
    exact congrArg cls (Subtype.ext (funext hex))
  · have h1 : a = u * BSeq.of x 1 hx1 * adj u + scal l hl * r + scal m hm * s := by
      refine Subtype.ext (funext fun n => ?_)
      change a.1 n = u.1 n * x n * star (u.1 n) + l n • (1 : A) * r.1 n + m n • (1 : A) * s.1 n
      rw [smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, hal n]
    rw [h1]
    simp only [map_add, map_mul, hu1, hu', one_mul, mul_one]

end ComplexityRankCornersImpl.ComplexityRankCorners
