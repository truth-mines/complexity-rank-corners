module

public import ComplexityRankCornersImpl.ComplexityRankValues.Homotopy
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The loop `e^{2πis}` is not null-homotopic in `ℂ \ {0}`
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

theorem no_winding (f : C(I × I, ℂ)) (hf : ∀ p, f p ≠ 0) (h0 : ∀ s, f (0, s) = 1)
    (ha : ∀ t, f (t, 0) = 1) (hb : ∀ t, f (t, 1) = 1) :
    ¬ ∀ s : I, f (1, s) = Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I) := by
  intro h1
  obtain ⟨l, hl, hlp⟩ := exists_factorization f (fun p => (hf p).isUnit) h0 one_pos
  have hv0 : ∀ v ∈ l, v (1, 0) = 0 ∧ v (1, 1) = 0 := fun v hv => by
    have key : ∀ s : I, (∀ t, f (t, s) = 1) → v (1, s) = 0 := fun s hs => by
      have := (hl v hv).2.2 s ⊥ isCIdeal_bot (fun t => by
        rw [hs, sub_self]; exact zero_mem _) 1
      rwa [NonUnitalStarAlgebra.mem_bot] at this
    exact ⟨key 0 ha, key 1 hb⟩
  let G : I → ℂ := fun s => (l.map fun v => Complex.log (1 + v (1, s))).sum
  have hG : Continuous G := by
    refine continuous_list_sum l fun v hv => ?_
    refine Continuous.clog (by fun_prop) fun s => ?_
    exact Complex.mem_slitPlane_of_norm_lt_one ((hl v hv).1 _)
  have hexp : ∀ s, Complex.exp (G s) = f (1, s) := fun s => by
    rw [← hlp (1, s), Complex.exp_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun v hv => ?_)
    refine Complex.exp_log ?_
    exact Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one ((hl v hv).1 _))
  have hG0 : G 0 = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    simp [(hv0 v hv).1]
  have hG1 : G 1 = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    simp [(hv0 v hv).2]
  let k : I → ℝ := fun s => (G s).im / (2 * Real.pi) - s
  have hk : Continuous k := by fun_prop
  have hkint : ∀ s, ∃ n : ℤ, k s = n := fun s => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hexp s).trans (h1 s))
    refine ⟨n, ?_⟩
    have him : (G s).im = 2 * Real.pi * s + n * (2 * Real.pi) := by
      rw [hn]
      simp [Complex.add_im, Complex.mul_im, Complex.mul_re]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    simp only [k, him]
    field_simp
    ring
  have hk0 : k 0 = 0 := by simp [k, hG0]
  have hk1 : k 1 = -1 := by simp [k, hG1]
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hk (c := -1 / 2)
    ⟨1, by rw [hk1]; norm_num⟩ ⟨0, by rw [hk0]; norm_num⟩
  obtain ⟨n, hn⟩ := hkint s
  rw [hs] at hn
  have h2 : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h3 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

end ComplexityRankCornersImpl.ComplexityRankValues
