module

public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.Detection
public import ComplexityRankCornersImpl.ComplexityRankTwoCorners.Setup

/-!
# Complexity rank at most two does not pass to corners

Question 6.7 of Jaime and Willett, *Complexity rank for C⋆-algebras*, asks whether having
complexity rank at most `α` passes to corners. We show that the answer is negative for `α = 2`: the
uniform Roe algebra of `ℤ²` has complexity rank two, but it contains a full projection whose corner
does not have complexity rank at most two. In particular the complexity rank is not invariant under
Morita equivalence.

On `ℓ²(ℤ²)` let `u` be the shift in the direction of `y`, let `P` be the projection onto the points
with even `x`, and let `W₁`, `W₂` be the involutions `2n ↔ 2n + 1` and `2n - 1 ↔ 2n` of the
coordinate `x`. The projection is `p = c² P + (1 - c²) (1 - P) + s₁ W₁ + s₂ W₂` for functions `c`,
`s₁`, `s₂` of `u`. While the spectral parameter of `u` runs once around the circle, `p` transports
every odd point `x` to the next odd point.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankTwoCorners

open ComplexityRankValues ComplexityRankCorners

/-! ### Involutions of the coordinate `x` -/

/-- `2n ↔ 2n + 1`. -/
def swap₁ (n : ℤ) : ℤ := if n % 2 = 0 then n + 1 else n - 1

/-- `2n - 1 ↔ 2n`. -/
def swap₂ (n : ℤ) : ℤ := if n % 2 = 0 then n - 1 else n + 1

theorem swap₁_swap₁ (n : ℤ) : swap₁ (swap₁ n) = n := by unfold swap₁; split_ifs <;> omega

theorem swap₂_swap₂ (n : ℤ) : swap₂ (swap₂ n) = n := by unfold swap₂; split_ifs <;> omega

/-- `swap₁` on the coordinate `x`. -/
def perm₁ : ℤ × ℤ ≃ ℤ × ℤ :=
  (⟨swap₁, swap₁, swap₁_swap₁, swap₁_swap₁⟩ : ℤ ≃ ℤ).prodCongr (Equiv.refl ℤ)

/-- `swap₂` on the coordinate `x`. -/
def perm₂ : ℤ × ℤ ≃ ℤ × ℤ :=
  (⟨swap₂, swap₂, swap₂_swap₂, swap₂_swap₂⟩ : ℤ ≃ ℤ).prodCongr (Equiv.refl ℤ)

theorem perm₁_apply (x : ℤ × ℤ) : perm₁ x = (swap₁ x.1, x.2) := rfl

theorem perm₂_apply (x : ℤ × ℤ) : perm₂ x = (swap₂ x.1, x.2) := rfl

theorem perm₁_near (x : ℤ × ℤ) : Near 1 (perm₁ x) x := near_plane.2 (by
  rw [perm₁_apply]; unfold swap₁; push_cast; split_ifs <;> omega)

theorem perm₂_near (x : ℤ × ℤ) : Near 1 (perm₂ x) x := near_plane.2 (by
  rw [perm₂_apply]; unfold swap₂; push_cast; split_ifs <;> omega)

/-! ### The operators -/

/-- The permutation operator of a permutation that moves points by at most `1`. -/
noncomputable def permR (r : ℤ × ℤ ≃ ℤ × ℤ) (hr : ∀ x, Near 1 (r x) x) : RoeZ :=
  ⟨equivOp r, equivOp_mem hr⟩

theorem permR_mul_self {r : ℤ × ℤ ≃ ℤ × ℤ} (hr : ∀ x, Near 1 (r x) x) (h : ∀ x, r (r x) = x) :
    permR r hr * permR r hr = 1 :=
  Subtype.ext <| (equivOp_mul r r).trans <| by
    rw [show r.trans r = Equiv.refl _ from Equiv.ext h]; exact equivOp_refl

theorem star_permR {r : ℤ × ℤ ≃ ℤ × ℤ} (hr : ∀ x, Near 1 (r x) x) (h : ∀ x, r (r x) = x) :
    star (permR r hr) = permR r hr :=
  Subtype.ext <| (star_equivOp r).trans <| congrArg equivOp <| Equiv.ext fun x =>
    r.symm_apply_eq.2 (h x).symm

theorem permR_projR {r : ℤ × ℤ ≃ ℤ × ℤ} (hr : ∀ x, Near 1 (r x) x) {M N : Set (ℤ × ℤ)}
    (h : ∀ x, r x ∈ N ↔ x ∈ M) : permR r hr * projR M = projR N * permR r hr :=
  Subtype.ext (equivOp_proj r h)

theorem shift_permR {r : ℤ × ℤ ≃ ℤ × ℤ} (hr : ∀ x, Near 1 (r x) x) (h : ∀ x, up (r x) = r (up x)) :
    Commute shift (permR r hr) :=
  Subtype.ext <| (equivOp_mul up r).trans <| (congrArg equivOp (Equiv.ext h)).trans
    (equivOp_mul r up).symm

theorem shift_projR {M : Set (ℤ × ℤ)} (h : ∀ x, up x ∈ M ↔ x ∈ M) : Commute shift (projR M) :=
  Subtype.ext (equivOp_proj up h)

theorem shift_mem_unitary : shift ∈ unitary RoeZ := by
  have h1 : (star shift : RoeZ) * shift = 1 := Subtype.ext <| by
    change star (equivOp up) * equivOp up = 1
    rw [star_equivOp, equivOp_mul, Equiv.self_trans_symm, equivOp_refl]
  have h2 : shift * star shift = 1 := Subtype.ext <| by
    change equivOp up * star (equivOp up) = 1
    rw [star_equivOp, equivOp_mul, Equiv.symm_trans_self, equivOp_refl]
  exact Unitary.mem_iff.2 ⟨h1, h2⟩

theorem one_sub_projR (M : Set (ℤ × ℤ)) : 1 - projR M = projR Mᶜ := Subtype.ext (one_sub_proj M)

theorem projR_add {M N : Set (ℤ × ℤ)} (h : M ∩ N = ∅) : projR M + projR N = projR (M ∪ N) := by
  classical
  refine Subtype.ext (op_ext_bas fun y => ?_)
  change proj M (bas y) + proj N (bas y) = proj (M ∪ N) (bas y)
  rw [proj_bas, proj_bas, proj_bas]
  by_cases h1 : y ∈ M
  · have h2 : y ∉ N := fun h2 => (h ▸ (⟨h1, h2⟩ : y ∈ M ∩ N) : y ∈ (∅ : Set (ℤ × ℤ)))
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (show y ∈ M ∪ N from Or.inl h1), add_zero]
  · by_cases h2 : y ∈ N
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (show y ∈ M ∪ N from Or.inr h2), zero_add]
    · rw [ite_eq_right h1, ite_eq_right h2,
        ite_eq_right (show ¬ y ∈ M ∪ N from fun h => h.elim h1 h2), zero_add]

/-- The points with even `x`. -/
def evenX : Set (ℤ × ℤ) := {x | x.1 % 2 = 0}

/-- The half plane `x ≥ 0`. -/
def rightX : Set (ℤ × ℤ) := {x | 0 ≤ x.1}

/-- The half plane `x ≥ -1`. -/
def rightX' : Set (ℤ × ℤ) := {x | -1 ≤ x.1}

theorem cut_add : projR rightX + projR column = projR rightX' := by
  have h : rightX ∩ column = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
    have h1 : 0 ≤ x.1 := hx.1
    have h2 : x.1 = -1 := hx.2
    omega
  rw [projR_add h]
  congr 1
  ext x
  change (0 ≤ x.1 ∨ x.1 = -1) ↔ -1 ≤ x.1
  omega

theorem projR_mul_eq_zero {M N : Set (ℤ × ℤ)} (h : ∀ x ∈ M, x ∉ N) : projR M * projR N = 0 := by
  rw [projR_mul, Set.eq_empty_of_forall_notMem fun x (hx : x ∈ M ∩ N) => h x hx.1 hx.2, projR_empty]

theorem even_mul_permR {r : ℤ × ℤ ≃ ℤ × ℤ} (hr : ∀ x, Near 1 (r x) x)
    (h : ∀ x, r x ∈ evenX ↔ x ∈ evenXᶜ) :
    projR evenX * permR r hr = permR r hr - permR r hr * projR evenX := by
  rw [← permR_projR hr h, ← one_sub_projR, mul_sub, mul_one]

/-- The operators of the pump on `ℓ²(ℤ²)`. -/
noncomputable def setup : Setup RoeZ where
  u := shift
  P := projR evenX
  W₁ := permR perm₁ perm₁_near
  W₂ := permR perm₂ perm₂_near
  χ := projR rightX
  e := projR column
  hu := shift_mem_unitary
  uP := shift_projR fun _ => Iff.rfl
  uW₁ := shift_permR _ fun _ => rfl
  uW₂ := shift_permR _ fun _ => rfl
  uχ := shift_projR fun _ => Iff.rfl
  ue := shift_projR fun _ => Iff.rfl
  sP := star_projR _
  sW₁ := star_permR _ fun x => Prod.ext (swap₁_swap₁ x.1) rfl
  sW₂ := star_permR _ fun x => Prod.ext (swap₂_swap₂ x.1) rfl
  sχ := star_projR _
  se := star_projR _
  PP := by rw [projR_mul, Set.inter_self]
  WW₁ := permR_mul_self _ fun x => Prod.ext (swap₁_swap₁ x.1) rfl
  WW₂ := permR_mul_self _ fun x => Prod.ext (swap₂_swap₂ x.1) rfl
  PW₁ := even_mul_permR _ fun x => by
    change swap₁ x.1 % 2 = 0 ↔ ¬ x.1 % 2 = 0
    unfold swap₁; split_ifs <;> omega
  PW₂ := even_mul_permR _ fun x => by
    change swap₂ x.1 % 2 = 0 ↔ ¬ x.1 % 2 = 0
    unfold swap₂; split_ifs <;> omega
  χχ := by rw [projR_mul, Set.inter_self]
  ee := by rw [projR_mul, Set.inter_self]
  χe := projR_mul_eq_zero fun x (h : 0 ≤ x.1) (h' : x.1 = -1) => by omega
  eχ := projR_mul_eq_zero fun x (h : x.1 = -1) (h' : 0 ≤ x.1) => by omega
  Pe := projR_mul_eq_zero fun x (h : x.1 % 2 = 0) (h' : x.1 = -1) => by omega
  χP := by rw [projR_mul, projR_mul, Set.inter_comm]
  eP := projR_mul_eq_zero fun x (h : x.1 = -1) (h' : x.1 % 2 = 0) => by omega
  χW₁ := (permR_projR _ fun x => by
    change 0 ≤ swap₁ x.1 ↔ 0 ≤ x.1
    unfold swap₁; split_ifs <;> omega).symm
  χW₂ := by
    rw [cut_add]
    exact (permR_projR _ fun x => by
      change -1 ≤ swap₂ x.1 ↔ -1 ≤ x.1
      unfold swap₂; split_ifs <;> omega).symm

theorem cut_mem : setup.χ ∈ I₁ := projR_mem_nearIdeal natLip_left (R := 0) fun x hx => by
  have : 0 ≤ x.1 := hx
  omega

theorem one_sub_cut_mem : 1 - (setup.χ + setup.e) ∈ I₂ := by
  change 1 - (projR rightX + projR column) ∈ I₂
  rw [cut_add, one_sub_projR]
  refine projR_mem_nearIdeal natLip_right (R := 0) fun x hx => ?_
  have : ¬ -1 ≤ x.1 := hx
  omega

/-- The uniform Roe algebra of `ℤ²` does not have complexity rank at most one. -/
theorem not_rankLE_one_roeZ : ¬ RankLE 1 RoeZ := fun h =>
  not_pnull_shift (setup.pnull_of_rank_one isCIdeal_I₁ isCIdeal_I₂ cut_mem projR_column_mem.1
    projR_column_mem.2 h)

/-- The corner of the pump projection does not have complexity rank at most two. -/
theorem not_rankLE_two_corner : ¬ RankLE 2 (Corner setup.isStarProjection_p) := fun h =>
  not_pnull_shift (setup.pnull_of_corner isCIdeal_I₁ isCIdeal_I₂ cut_mem projR_column_mem.1
    projR_column_mem.2 one_sub_cut_mem h)

/-- The uniform Roe algebra of `ℤ²` has complexity rank two. -/
theorem hasComplexityRank_roeZ : HasComplexityRank RoeZ 2 := by
  refine ⟨(complexityRankLE_natCast 2 RoeZ).2 rankLE_roeZ, fun β hβ hB => not_rankLE_one_roeZ ?_⟩
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 2))
  have hm : m < 2 := by exact_mod_cast hβ
  exact ((complexityRankLE_natCast m RoeZ).1 hB).mono (Nat.lt_succ_iff.1 hm)

/-- **Complexity rank at most two does not pass to corners, not even to full corners.** There is a
unital C⋆-algebra `A` of complexity rank two with a full projection `p` such that the corner `pAp`
does not have complexity rank at most two. This answers Question 6.7 of Jaime and Willett,
*Complexity rank for C⋆-algebras*, in the negative. -/
theorem exists_full_corner_not_complexityRankLE_two :
    ∃ (A : Type) (_ : CStarAlgebra A) (p : A) (hp : IsStarProjection p),
      HasComplexityRank A 2 ∧ (∃ (n : ℕ) (a b : Fin n → A), ∑ i, a i * p * b i = 1) ∧
        ¬ ComplexityRankLE 2 (Corner hp) :=
  ⟨RoeZ, inferInstance, setup.p, setup.isStarProjection_p, hasComplexityRank_roeZ,
    ⟨4, setup.full⟩, fun h => not_rankLE_two_corner ((complexityRankLE_natCast 2 _).1 h)⟩

end ComplexityRankCornersImpl.ComplexityRankTwoCorners
