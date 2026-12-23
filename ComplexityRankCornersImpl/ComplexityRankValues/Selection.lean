module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Approximate sections

A continuous function on a compact space which is pointwise close to a lower semicontinuous family
of subspaces is uniformly close to a continuous section of the family.
-/

@[expose] public section

open Topology

namespace ComplexityRankCornersImpl.ComplexityRankValues

theorem exists_section {Y C A : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (i : C →L[ℝ] A) (S : Y → Submodule ℝ C) (hS : ∀ y₀, ∀ᶠ y in 𝓝 y₀, S y₀ ≤ S y)
    (f : C(Y, A)) {δ : ℝ} (hf : ∀ y, ∃ c ∈ S y, ‖f y - i c‖ < δ) :
    ∃ g : C(Y, C), ∀ y, g y ∈ S y ∧ ‖f y - i (g y)‖ < δ := by
  refine exists_continuous_forall_mem_convex_of_local_const
    (t := fun y => {c | c ∈ S y ∧ ‖f y - i c‖ < δ}) (fun y => ?_) fun y₀ => ?_
  · have : {c | c ∈ S y ∧ ‖f y - i c‖ < δ} =
        (S y : Set C) ∩ i ⁻¹' Metric.ball (f y) δ := by
      ext c; simp [dist_eq_norm, norm_sub_rev]
    rw [this]
    exact (S y).convex.inter ((convex_ball _ _).linear_preimage i.toLinearMap)
  · obtain ⟨c, hc, hcδ⟩ := hf y₀
    refine ⟨c, ?_⟩
    have h1 : ∀ᶠ y in 𝓝 y₀, ‖f y - i c‖ < δ :=
      (by fun_prop : Continuous fun y => ‖f y - i c‖).continuousAt.eventually_lt
        continuousAt_const hcδ
    filter_upwards [hS y₀, h1] with y hy hy1 using ⟨hy hc, hy1⟩

end ComplexityRankCornersImpl.ComplexityRankValues
