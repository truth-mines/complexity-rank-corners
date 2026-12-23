module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Congruence.Basic

/-!
# Bounded sequences modulo null sequences

`Q A` is the ring of bounded sequences in a C⋆-algebra `A` modulo the sequences converging to zero.
For a sequence `S` of subsets of `A`, `Asymp S` is the set of the classes of the bounded sequences `a`
with `a n ∈ S n` for all `n`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

theorem norm_mul_le_one {a b : A} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
  (norm_mul_le a b).trans (by simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one)

/-- The algebra of bounded sequences in `A`. -/
def boundedSeq (A : Type*) [CStarAlgebra A] : Subalgebra ℂ (ℕ → A) where
  carrier := {a | ∃ r : ℝ, ∀ n, ‖a n‖ ≤ r}
  mul_mem' := by
    rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r * s, fun n => (norm_mul_le _ _).trans
      (mul_le_mul (hr n) (hs n) (norm_nonneg _) ((norm_nonneg _).trans (hr n)))⟩
  add_mem' := by
    rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r + s, fun n => (norm_add_le _ _).trans (add_le_add (hr n) (hs n))⟩
  algebraMap_mem' c := ⟨‖algebraMap ℂ A c‖, fun _ => le_rfl⟩

/-- The bounded sequences in `A`. -/
abbrev BSeq (A : Type*) [CStarAlgebra A] := boundedSeq A

/-- A bounded sequence. -/
def BSeq.of (a : ℕ → A) (r : ℝ) (h : ∀ n, ‖a n‖ ≤ r) : BSeq A := ⟨a, r, h⟩

@[simp] theorem BSeq.mul_apply (a b : BSeq A) (n : ℕ) : (a * b).1 n = a.1 n * b.1 n := rfl
@[simp] theorem BSeq.add_apply (a b : BSeq A) (n : ℕ) : (a + b).1 n = a.1 n + b.1 n := rfl
@[simp] theorem BSeq.smul_apply (c : ℂ) (a : BSeq A) (n : ℕ) : (c • a).1 n = c • a.1 n := rfl
@[simp] theorem BSeq.one_apply (n : ℕ) : (1 : BSeq A).1 n = 1 := rfl

/-- Two bounded sequences are congruent if their difference converges to zero. -/
def nullCon (A : Type*) [CStarAlgebra A] : RingCon (BSeq A) where
  r a b := Tendsto (fun n => a.1 n - b.1 n) atTop (𝓝 0)
  iseqv :=
    { refl := fun a => by simp
      symm := fun {a b} h => by simpa using h.neg
      trans := fun {a b c} h h' => by simpa using h.add h' }
  mul' := by
    intro a b c d h h'
    obtain ⟨r, hr⟩ := c.2
    obtain ⟨s, hs⟩ := b.2
    have h1 : Tendsto (fun n => (a.1 n - b.1 n) * c.1 n) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun n => ‖a.1 n - b.1 n‖ * r)
        (fun n => (norm_mul_le _ _).trans (by gcongr; exact hr n))
        (by simpa using h.norm.mul_const r)
    have h2 : Tendsto (fun n => b.1 n * (c.1 n - d.1 n)) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun n => s * ‖c.1 n - d.1 n‖)
        (fun n => (norm_mul_le _ _).trans (by gcongr; exact hs n))
        (by simpa using h'.norm.const_mul s)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    change (a.1 n - b.1 n) * c.1 n + b.1 n * (c.1 n - d.1 n) = a.1 n * c.1 n - b.1 n * d.1 n
    noncomm_ring
  add' := by
    intro a b c d h h'
    have h3 := h.add h'
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    change (a.1 n - b.1 n) + (c.1 n - d.1 n) = (a.1 n + c.1 n) - (b.1 n + d.1 n)
    abel

/-- The bounded sequences modulo the null sequences. -/
abbrev Q (A : Type*) [CStarAlgebra A] := (nullCon A).Quotient

instance : Ring (Q A) := inferInstance
instance : Algebra ℂ (Q A) := inferInstance
instance : AddCommGroup (Q A) := inferInstance
instance : AddGroup (Q A) := inferInstance

/-- The class of a bounded sequence. -/
def cls : BSeq A →ₐ[ℂ] Q A := { (nullCon A).mk' with commutes' := fun _ => rfl }

theorem cls_eq {a b : BSeq A} : cls a = cls b ↔ Tendsto (fun n => a.1 n - b.1 n) atTop (𝓝 0) :=
  RingCon.eq (nullCon A)

theorem cls_eq_iff {a b : BSeq A} : cls a = cls b ↔ ∀ ε > 0, ∀ᶠ n in atTop, ‖a.1 n - b.1 n‖ < ε := by
  rw [cls_eq, Metric.tendsto_nhds]
  simp

theorem cls_surjective : Function.Surjective (cls : BSeq A → Q A) := Quot.mk_surjective

/-- The constant sequence. -/
def const (x : A) : BSeq A := BSeq.of (fun _ => x) ‖x‖ fun _ => le_rfl

@[simp] theorem const_apply (x : A) (n : ℕ) : (const x).1 n = x := rfl

/-- The classes of bounded sequences with the `n`-th entry in `S n`. -/
def Asymp (S : ℕ → Set A) : Set (Q A) := {q | ∃ a : BSeq A, (∀ n, a.1 n ∈ S n) ∧ cls a = q}

/-- If every sequence in the unit balls of `S n` lies in `Asymp T`, then the unit balls of `S n` are
eventually `ε`-contained in `T n`. -/
theorem eventually_forall_ball {S T : ℕ → Set A} (h0 : ∀ n, 0 ∈ S n)
    (h : ∀ a : BSeq A, (∀ n, a.1 n ∈ S n) → (∀ n, ‖a.1 n‖ ≤ 1) → cls a ∈ Asymp T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ e ∈ S n, ‖e‖ ≤ 1 → ∃ c ∈ T n, ‖e - c‖ < ε := by
  classical
  let bad : ℕ → A → Prop := fun n e => e ∈ S n ∧ ‖e‖ ≤ 1 ∧ ∀ c ∈ T n, ε ≤ ‖e - c‖
  let e : ℕ → A := fun n => if H : ∃ e, bad n e then H.choose else 0
  have he : ∀ n, e n ∈ S n ∧ ‖e n‖ ≤ 1 := by
    intro n
    by_cases H : ∃ e, bad n e
    · simp only [e, H, dite_eq_left]
      exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
    · simp only [e, H, dite_eq_right, not_false_iff]
      exact ⟨h0 n, by simp⟩
  obtain ⟨c, hc, hce⟩ := h (BSeq.of e 1 fun n => (he n).2) (fun n => (he n).1) fun n => (he n).2
  filter_upwards [cls_eq_iff.1 hce ε hε] with n hn x hx hx1
  by_contra! H
  have hb : ∃ e, bad n e := ⟨x, hx, hx1, H⟩
  have h1 : e n = hb.choose := by simp only [e, hb, dite_eq_left]
  have h2 := hb.choose_spec.2.2 (c.1 n) (hc n)
  rw [← h1, norm_sub_rev] at h2
  exact absurd hn (not_lt.2 h2)

/-- Membership in `Asymp S` gives eventual approximation. -/
theorem eventually_exists {S : ℕ → Set A} {a : BSeq A} (h : cls a ∈ Asymp S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ c ∈ S n, ‖a.1 n - c‖ < ε := by
  obtain ⟨c, hc, hca⟩ := h
  filter_upwards [cls_eq_iff.1 hca ε hε] with n hn
  exact ⟨c.1 n, hc n, by rwa [norm_sub_rev]⟩

/-- For star subalgebras `S n`, `Asymp S` is a subalgebra. -/
def asympRing (S : ℕ → StarSubalgebra ℂ A) : Subalgebra ℂ (Q A) where
  carrier := Asymp fun n => S n
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, fun n => mul_mem (ha n) (hb n), map_mul _ _ _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun n => add_mem (ha n) (hb n), map_add _ _ _⟩
  algebraMap_mem' c := ⟨algebraMap ℂ _ c, fun n => algebraMap_mem (S n) c, cls.commutes c⟩

theorem mem_asympRing {S : ℕ → StarSubalgebra ℂ A} {q : Q A} :
    q ∈ asympRing S ↔ ∃ a : BSeq A, (∀ n, a.1 n ∈ S n) ∧ cls a = q := Iff.rfl

theorem cls_mem_asympRing {S : ℕ → StarSubalgebra ℂ A} {a : BSeq A} (h : ∀ n, a.1 n ∈ S n) :
    cls a ∈ asympRing S := ⟨a, h, rfl⟩

end ComplexityRankCornersImpl.ComplexityRankCorners
