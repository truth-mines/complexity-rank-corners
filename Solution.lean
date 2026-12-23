module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Idempotents
public import Mathlib.SetTheory.Ordinal.Basic
import ComplexityRankCornersImpl.ComplexityRankCorners.Main
import ComplexityRankCornersImpl.ComplexityRankTwoCorners.Main

/-!
# Solution bridge for `ComplexityRankCorners`

Connects the standalone implementations in `ComplexityRankCornersImpl.ComplexityRankCorners.Main`
(`α = 1`, positive) and `ComplexityRankCornersImpl.ComplexityRankTwoCorners.Main` (`α = 2`,
negative) to the unified audited problem statement in `Challenge.lean`.
-/

namespace ComplexityRankCorners

universe u

@[expose] public noncomputable section

/-- A unital C*-algebra `A` is *locally finite-dimensional* (complexity rank `0`) if every finite
subset of `A` is within `ε` of some finite-dimensional C*-subalgebra of `A`. -/
def LocallyFD (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ F : NonUnitalStarSubalgebra ℂ A, FiniteDimensional ℂ F ∧ ∀ x ∈ X, ∃ y ∈ F, ‖x - y‖ < ε

/-- A unital C*-algebra `A` *decomposes over* a class `𝒞` of unital C*-algebras if for every
finite `X ⊆ A` and every `ε > 0` there are unital C*-algebras `C`, `D`, `E` in `𝒞`, injective
`⋆`-homomorphisms `i : C →⋆ₙₐ[ℂ] A`, `j : D →⋆ₙₐ[ℂ] A`, `k : E →⋆ₙₐ[ℂ] A`, and a positive
contraction `h ∈ A` (`h = b⋆ b`, `‖h‖ ≤ 1`) satisfying the approximate commutation, containment,
and absorption estimates of Jaime–Willett Definition 2.1. -/
def DecomposesOver (𝒞 : ∀ (B : Type u) [CStarAlgebra B], Prop) (A : Type u) [CStarAlgebra A] :
    Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (C D E : Type u) (_ : CStarAlgebra C) (_ : CStarAlgebra D) (_ : CStarAlgebra E)
      (i : C →⋆ₙₐ[ℂ] A) (j : D →⋆ₙₐ[ℂ] A) (k : E →⋆ₙₐ[ℂ] A) (h : A),
      (𝒞 C ∧ 𝒞 D ∧ 𝒞 E) ∧
      (Function.Injective i ∧ Function.Injective j ∧ Function.Injective k) ∧
      (∃ b : A, h = star b * b) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ < ε ∧ (∃ c, ‖h * x - i c‖ < ε) ∧
        (∃ d, ‖(1 - h) * x - j d‖ < ε) ∧ ∃ e, ‖h * (1 - h) * x - k e‖ < ε) ∧
      (∀ e, ‖e‖ ≤ 1 →
        (∃ c, ‖c‖ ≤ 1 ∧ ‖k e - i c‖ < ε) ∧ ∃ d, ‖d‖ ≤ 1 ∧ ‖k e - j d‖ < ε) ∧
      ∀ e, ‖e‖ ≤ 1 → ∃ e', ‖h * k e - k e'‖ < ε

/-- The class `𝒟_α` of unital C*-algebras of complexity rank at most `α` (Jaime–Willett
Definition 2.2): `LocallyFD` for `α = 0`, and decomposing over `⋃_{β < α} 𝒟_β` for `α > 0`. -/
def ComplexityRankLE (α : Ordinal.{0}) : ∀ (A : Type u) [CStarAlgebra A], Prop :=
  WellFounded.fix (C := fun _ => ∀ (A : Type u) [CStarAlgebra A], Prop)
    (wellFounded_lt (α := Ordinal.{0}))
    (fun γ rec A _ =>
      if γ = 0 then LocallyFD A
      else DecomposesOver (fun B _ => ∃ β, ∃ hβ : β < γ, rec β hβ B) A)
    α

/-- `A` has *complexity rank* `α` (Jaime–Willett Definition 2.3) if `α` is the least ordinal with
`ComplexityRankLE α A`. -/
def HasComplexityRank (A : Type u) [CStarAlgebra A] (α : Ordinal.{0}) : Prop :=
  ComplexityRankLE α A ∧ ∀ β < α, ¬ ComplexityRankLE β A

/-- The corner `p A p` of a unital C*-algebra `A` at a projection `p` (`IsStarProjection p`),
built on Mathlib's `IsIdempotentElem.Corner` with unit `p`. -/
def Corner {A : Type u} [CStarAlgebra A] {p : A} (hp : IsStarProjection p) : Type u :=
  hp.isIdempotentElem.Corner

namespace Corner

variable {A : Type u} [CStarAlgebra A] {p : A} (hp : IsStarProjection p)

instance : Ring (Corner hp) := inferInstanceAs (Ring hp.isIdempotentElem.Corner)

/-- The canonical inclusion `p A p → A`. -/
def val (x : Corner hp) : A := Subtype.val x

variable {hp}

theorem val_injective : Function.Injective (val hp) := Subtype.val_injective

theorem mem_iff {a : A} : a ∈ Set.range (val hp) ↔ p * a = a ∧ a * p = a := by
  rw [← Subsemigroup.mem_corner_iff hp.isIdempotentElem]
  exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩

theorem val_mul_left (x : Corner hp) : p * x.val = x.val := (mem_iff.1 ⟨x, rfl⟩).1

theorem val_mul_right (x : Corner hp) : x.val * p = x.val := (mem_iff.1 ⟨x, rfl⟩).2

/-- Constructor for an element of `p A p` from an element `a ∈ A` satisfying `p a = a = a p`. -/
def mk (a : A) (h : p * a = a ∧ a * p = a) : Corner hp :=
  ⟨a, (Subsemigroup.mem_corner_iff hp.isIdempotentElem).2 h⟩

/-- The inclusion `p A p →+ A` as an additive monoid homomorphism. -/
def valHom : Corner hp →+ A where
  toFun := val hp
  map_zero' := rfl
  map_add' _ _ := rfl

instance : NormedAddCommGroup (Corner hp) :=
  NormedAddCommGroup.induced (Corner hp) A valHom val_injective

instance : NormedRing (Corner hp) :=
  { (inferInstance : NormedAddCommGroup (Corner hp)), (inferInstance : Ring (Corner hp)) with
    norm_mul_le := fun x y => norm_mul_le x.val y.val }

instance : Star (Corner hp) := ⟨fun x => mk (star x.val) (by
  have h1 := congrArg star x.val_mul_left
  have h2 := congrArg star x.val_mul_right
  rw [star_mul, hp.isSelfAdjoint.star_eq] at h1 h2
  exact ⟨h2, h1⟩)⟩

instance : StarRing (Corner hp) where
  star_involutive x := val_injective (star_star x.val)
  star_mul x y := val_injective (star_mul x.val y.val)
  star_add x y := val_injective (star_add x.val y.val)

instance : SMul ℂ (Corner hp) := ⟨fun c x => mk (c • x.val)
  ⟨by rw [mul_smul_comm, x.val_mul_left], by rw [smul_mul_assoc, x.val_mul_right]⟩⟩

instance : Module ℂ (Corner hp) :=
  Function.Injective.module ℂ valHom val_injective fun _ _ => rfl

instance : Algebra ℂ (Corner hp) :=
  Algebra.ofModule (fun c x y => val_injective (smul_mul_assoc c x.val y.val))
    fun c x y => val_injective (mul_smul_comm c x.val y.val)

instance : NormedAlgebra ℂ (Corner hp) where
  norm_smul_le c x := norm_smul_le c x.val

instance : StarModule ℂ (Corner hp) where
  star_smul c x := val_injective (star_smul c x.val)

instance : CStarRing (Corner hp) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

theorem isometry_val : Isometry (val hp) := AddMonoidHomClass.isometry_of_norm valHom fun _ => rfl

theorem isClosed_range_val : IsClosed (Set.range (val hp)) := by
  have h : Set.range (val hp) = {a | p * a = a} ∩ {a | a * p = a} := Set.ext fun a => mem_iff
  rw [h]
  exact (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
    (isClosed_eq (continuous_id.mul continuous_const) continuous_id)

instance : CompleteSpace (Corner hp) :=
  isometry_val.isUniformInducing.completeSpace isClosed_range_val.isComplete

instance : CStarAlgebra (Corner hp) where

end Corner

end

noncomputable section

private theorem complexityRankLE_eq (α : Ordinal.{0}) (A : Type u) [CStarAlgebra A] :
    ComplexityRankLE α A =
      if α = 0 then LocallyFD A
      else DecomposesOver (fun B _ => ∃ β, ∃ _ : β < α, ComplexityRankLE β B) A := by
  rw [ComplexityRankLE, WellFounded.fix_eq]
  rfl

private theorem complexityRankLE_natCast (n : ℕ) (A : Type u) [CStarAlgebra A] :
    ComplexityRankLE (n : Ordinal.{0}) A ↔
      ComplexityRankCornersImpl.ComplexityRankValues.RankLE n A := by
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    cases n with
    | zero =>
      rw [complexityRankLE_eq]
      simp [ComplexityRankCornersImpl.ComplexityRankValues.RankLE, LocallyFD,
        ComplexityRankCornersImpl.ComplexityRankValues.LocallyFD]
    | succ n =>
      have h0 : ((n + 1 : ℕ) : Ordinal.{0}) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [complexityRankLE_eq, ite_eq_right h0]
      change ComplexityRankCornersImpl.ComplexityRankValues.DecomposesOver
        (fun B _ => ∃ β, ∃ _ : β < ((n + 1 : ℕ) : Ordinal.{0}), ComplexityRankLE β B) A ↔
        ComplexityRankCornersImpl.ComplexityRankValues.DecomposesOver
          (ComplexityRankCornersImpl.ComplexityRankValues.RankLE n) A
      refine ⟨fun h => h.mono ?_, fun h => h.mono ?_⟩
      · rintro B _ ⟨β, hβ, hB⟩
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 _))
        have hm : m < n + 1 := by exact_mod_cast hβ
        exact ((ih m hm B).1 hB).mono (Nat.lt_succ_iff.1 hm)
      · intro B _ hB
        exact ⟨(n : Ordinal.{0}), by exact_mod_cast Nat.lt_succ_self n,
          (ih n (Nat.lt_succ_self n) B).2 hB⟩

private theorem hasComplexityRank_natCast (n : ℕ) (A : Type u) [CStarAlgebra A] :
    HasComplexityRank A (n : Ordinal.{0}) ↔
      ComplexityRankCornersImpl.ComplexityRankValues.HasComplexityRank A (n : Ordinal.{0}) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(ComplexityRankCornersImpl.ComplexityRankValues.complexityRankLE_natCast n A).2
      ((complexityRankLE_natCast n A).1 h1), fun β hβ hB => ?_⟩
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 n))
    exact h2 m hβ ((complexityRankLE_natCast m A).2
      ((ComplexityRankCornersImpl.ComplexityRankValues.complexityRankLE_natCast m A).1 hB))
  · rintro ⟨h1, h2⟩
    refine ⟨(complexityRankLE_natCast n A).2
      ((ComplexityRankCornersImpl.ComplexityRankValues.complexityRankLE_natCast n A).1 h1),
      fun β hβ hB => ?_⟩
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 n))
    exact h2 m hβ ((ComplexityRankCornersImpl.ComplexityRankValues.complexityRankLE_natCast m A).2
      ((complexityRankLE_natCast m A).1 hB))

private theorem isLocallyFD_range {A C : Type u} [CStarAlgebra A] [CStarAlgebra C]
    (i : C →⋆ₙₐ[ℂ] A) (hi : Function.Injective i)
    (hC : ComplexityRankCornersImpl.ComplexityRankValues.LocallyFD C) :
    ComplexityRankCornersImpl.ComplexityRankCorners.IsLocallyFD i.range where
  isClosed := by
    have hiso : Isometry i := AddMonoidHomClass.isometry_of_norm i (NonUnitalStarAlgHom.norm_map i hi)
    refine IsSeqClosed.isClosed fun u a hu ha => ?_
    choose v hv using hu
    have hvu : (fun n => i (v n)) = u := funext hv
    have hcauchy : CauchySeq v := Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq ε hε
      exact ⟨N, fun m hm n hn => by
        rw [← hiso.dist_eq, show i (v m) = u m from hv m, show i (v n) = u n from hv n]
        exact hN m hm n hn⟩
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hci : Filter.Tendsto u Filter.atTop (nhds (i c)) := by
      rw [← hvu]
      exact (hiso.continuous.tendsto c).comp hc
    rw [tendsto_nhds_unique ha hci]
    exact ⟨c, rfl⟩
  exists_unit := ⟨i 1, ⟨1, rfl⟩, fun a ⟨c, hc⟩ => by
    subst hc
    change i 1 * i c = i c ∧ i c * i 1 = i c
    exact ⟨by rw [← map_mul, one_mul], by rw [← map_mul, mul_one]⟩⟩
  approx X hX ε hε := by
    classical
    let lift : {x : A // x ∈ X} → C := fun x => (hX x.1 x.2).choose
    have hlift : ∀ x : {x : A // x ∈ X}, i (lift x) = x.1 := fun x => (hX x.1 x.2).choose_spec
    obtain ⟨F, hFfin, hFapp⟩ := hC (X.attach.image lift) ε hε
    refine ⟨F.map i, ?_, ?_, ?_⟩
    · rintro _ ⟨c, -, rfl⟩
      exact ⟨c, rfl⟩
    · change FiniteDimensional ℂ (F.map i).toSubmodule
      let f : F →ₗ[ℂ] A :=
        { toFun := fun x => i x.1
          map_add' := fun x y => map_add i x.1 y.1
          map_smul' := fun c x => map_smul i c x.1 }
      have hmap : (F.map i).toSubmodule = LinearMap.range f := by
        ext a
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩,
          by rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩⟩
      rw [hmap]
      exact LinearMap.finiteDimensional_range f
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hFapp (lift ⟨x, hx⟩) (Finset.mem_image_of_mem lift (Finset.mem_attach X ⟨x, hx⟩))
      refine ⟨i y, ⟨y, hy, rfl⟩, ?_⟩
      have hx' : i (lift ⟨x, hx⟩) = x := hlift ⟨x, hx⟩
      rw [← hx', ← map_sub, NonUnitalStarAlgHom.norm_map i hi]
      exact hxy

private structure SubCStar {A : Type u} [CStarAlgebra A]
    (S : NonUnitalStarSubalgebra ℂ A)
    (hS : ComplexityRankCornersImpl.ComplexityRankCorners.IsLocallyFD S) : Type u where
  val : A
  mem : val ∈ S

namespace SubCStar

variable {A : Type u} [CStarAlgebra A]

private theorem val_injective {S : NonUnitalStarSubalgebra ℂ A}
    {hS : ComplexityRankCornersImpl.ComplexityRankCorners.IsLocallyFD S} :
    Function.Injective (SubCStar.val (S := S) (hS := hS)) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  cases h
  rfl

private def oneVal (S : NonUnitalStarSubalgebra ℂ A)
    (hS : ComplexityRankCornersImpl.ComplexityRankCorners.IsLocallyFD S) : A :=
  hS.exists_unit.choose

private theorem oneVal_mem {S : NonUnitalStarSubalgebra ℂ A}
    {hS : ComplexityRankCornersImpl.ComplexityRankCorners.IsLocallyFD S} :
    oneVal S hS ∈ S :=
  hS.exists_unit.choose_spec.1

private theorem oneVal_mul {S : NonUnitalStarSubalgebra ℂ A}
    {hS : ComplexityRankCornersImpl.ComplexityRankCorners.IsLocallyFD S}
    {a : A} (ha : a ∈ S) : oneVal S hS * a = a :=
  (hS.exists_unit.choose_spec.2 a ha).1

private theorem mul_oneVal {S : NonUnitalStarSubalgebra ℂ A}
    {hS : ComplexityRankCornersImpl.ComplexityRankCorners.IsLocallyFD S}
    {a : A} (ha : a ∈ S) : a * oneVal S hS = a :=
  (hS.exists_unit.choose_spec.2 a ha).2

variable {S : NonUnitalStarSubalgebra ℂ A}
  {hS : ComplexityRankCornersImpl.ComplexityRankCorners.IsLocallyFD S}

@[instance_reducible]
private def addCommGroupInst : AddCommGroup (SubCStar S hS) :=
  letI : Zero (SubCStar S hS) := ⟨⟨0, S.zero_mem⟩⟩
  letI : Add (SubCStar S hS) := ⟨fun x y => ⟨x.val + y.val, S.add_mem x.mem y.mem⟩⟩
  letI : Neg (SubCStar S hS) := ⟨fun x => ⟨-x.val, S.neg_mem x.mem⟩⟩
  letI : Sub (SubCStar S hS) := ⟨fun x y => ⟨x.val - y.val, S.sub_mem x.mem y.mem⟩⟩
  letI : SMul ℕ (SubCStar S hS) := ⟨fun n x => ⟨n • x.val, nsmul_mem x.mem n⟩⟩
  letI : SMul ℤ (SubCStar S hS) := ⟨fun n x => ⟨n • x.val, zsmul_mem x.mem n⟩⟩
  Function.Injective.addCommGroup SubCStar.val val_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private instance : Ring (SubCStar S hS) :=
  { addCommGroupInst (S := S) (hS := hS) with
    mul := fun x y => ⟨x.val * y.val, S.mul_mem x.mem y.mem⟩
    one := ⟨oneVal S hS, oneVal_mem⟩
    mul_assoc := fun x y z => val_injective (mul_assoc x.val y.val z.val)
    one_mul := fun x => val_injective (oneVal_mul (hS := hS) x.mem)
    mul_one := fun x => val_injective (mul_oneVal (hS := hS) x.mem)
    left_distrib := fun x y z => val_injective (left_distrib x.val y.val z.val)
    right_distrib := fun x y z => val_injective (right_distrib x.val y.val z.val)
    zero_mul := fun x => val_injective (zero_mul x.val)
    mul_zero := fun x => val_injective (mul_zero x.val) }

private def valHom : SubCStar S hS →+ A where
  toFun := SubCStar.val
  map_zero' := rfl
  map_add' _ _ := rfl

private instance : NormedAddCommGroup (SubCStar S hS) :=
  NormedAddCommGroup.induced (SubCStar S hS) A valHom val_injective

private instance : NormedRing (SubCStar S hS) :=
  { (inferInstance : NormedAddCommGroup (SubCStar S hS)),
    (inferInstance : Ring (SubCStar S hS)) with
    norm_mul_le := fun x y => norm_mul_le x.val y.val }

private instance : Star (SubCStar S hS) := ⟨fun x => ⟨star x.val, star_mem x.mem⟩⟩

private instance : StarRing (SubCStar S hS) where
  star_involutive x := val_injective (star_star x.val)
  star_mul x y := val_injective (star_mul x.val y.val)
  star_add x y := val_injective (star_add x.val y.val)

private instance : SMul ℂ (SubCStar S hS) := ⟨fun c x => ⟨c • x.val, S.smul_mem c x.mem⟩⟩

private instance : Module ℂ (SubCStar S hS) :=
  Function.Injective.module ℂ valHom val_injective fun _ _ => rfl

private instance : Algebra ℂ (SubCStar S hS) :=
  Algebra.ofModule (fun c x y => val_injective (smul_mul_assoc c x.val y.val))
    fun c x y => val_injective (mul_smul_comm c x.val y.val)

private instance : NormedAlgebra ℂ (SubCStar S hS) where
  norm_smul_le c x := norm_smul_le c x.val

private instance : StarModule ℂ (SubCStar S hS) where
  star_smul c x := val_injective (star_smul c x.val)

private instance : CStarRing (SubCStar S hS) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

private theorem isometry_val : Isometry (SubCStar.val (S := S) (hS := hS)) :=
  AddMonoidHomClass.isometry_of_norm valHom fun _ => rfl

private instance : CompleteSpace (SubCStar S hS) := by
  refine isometry_val.isUniformInducing.completeSpace (IsClosed.isComplete ?_)
  have hr : Set.range (SubCStar.val (S := S) (hS := hS)) = (S : Set A) := by
    ext a
    exact ⟨by rintro ⟨x, rfl⟩; exact x.mem, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  rw [hr]
  exact hS.isClosed

private instance : CStarAlgebra (SubCStar S hS) where

private def incl : SubCStar S hS →⋆ₙₐ[ℂ] A where
  toFun := SubCStar.val
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

private theorem locallyFD {S : NonUnitalStarSubalgebra ℂ A}
    {hS : ComplexityRankCornersImpl.ComplexityRankCorners.IsLocallyFD S} :
    ComplexityRankCornersImpl.ComplexityRankValues.LocallyFD (SubCStar S hS) := by
  classical
  intro X ε hε
  obtain ⟨F, hFS, hFfin, hFapp⟩ := hS.approx (X.image SubCStar.val)
    (fun a ha => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha; exact x.mem) ε hε
  let F' : NonUnitalStarSubalgebra ℂ (SubCStar S hS) := F.comap incl
  refine ⟨F', ?_, ?_⟩
  · let f : F' →ₗ[ℂ] F :=
      { toFun := fun x => ⟨x.1.val, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Function.Injective f := fun x y h =>
      Subtype.ext (val_injective (congrArg Subtype.val h))
    exact Module.Finite.of_injective f hf
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hFapp x.val (Finset.mem_image_of_mem SubCStar.val hx)
    refine ⟨⟨y, hFS hy⟩, hy, ?_⟩
    exact hxy

end SubCStar

private theorem rankLE_one_iff_complexityRankLEOne (A : Type u) [CStarAlgebra A] :
    ComplexityRankCornersImpl.ComplexityRankValues.RankLE 1 A ↔
      ComplexityRankCornersImpl.ComplexityRankCorners.ComplexityRankLEOne A := by
  constructor
  · intro hA X ε hε
    obtain ⟨C, D, E, _, _, _, i, j, k, h, ⟨hC, hD, hE⟩, ⟨hi, hj, hk⟩, hpos, hle, hX, hball, hmul⟩ :=
      hA X ε hε
    refine ⟨i.range, j.range, k.range, h,
      isLocallyFD_range i hi hC, isLocallyFD_range j hj hD, isLocallyFD_range k hk hE,
      hpos, hle, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hcomm, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ := hX x hx
      exact ⟨hcomm, ⟨i c, ⟨c, rfl⟩, hc⟩, ⟨j d, ⟨d, rfl⟩, hd⟩, ⟨k e, ⟨e, rfl⟩, he⟩⟩
    · rintro _ ⟨e, rfl⟩ he1
      have he' : ‖e‖ ≤ 1 := by rwa [← NonUnitalStarAlgHom.norm_map k hk]
      obtain ⟨⟨c, hc1, hc⟩, ⟨d, hd1, hd⟩⟩ := hball e he'
      exact ⟨⟨i c, ⟨c, rfl⟩, by rwa [NonUnitalStarAlgHom.norm_map i hi], hc⟩,
        ⟨j d, ⟨d, rfl⟩, by rwa [NonUnitalStarAlgHom.norm_map j hj], hd⟩⟩
    · rintro _ ⟨e, rfl⟩ he1
      have he' : ‖e‖ ≤ 1 := by rwa [← NonUnitalStarAlgHom.norm_map k hk]
      obtain ⟨e', he'⟩ := hmul e he'
      exact ⟨k e', ⟨e', rfl⟩, he'⟩
  · intro hA X ε hε
    obtain ⟨C, D, E, h, hC, hD, hE, hpos, hle, hX, hball, hmul⟩ := hA X ε hε
    refine ⟨SubCStar C hC, SubCStar D hD, SubCStar E hE,
      inferInstance, inferInstance, inferInstance,
      SubCStar.incl, SubCStar.incl, SubCStar.incl, h,
      ⟨SubCStar.locallyFD, SubCStar.locallyFD, SubCStar.locallyFD⟩,
      ⟨SubCStar.val_injective, SubCStar.val_injective, SubCStar.val_injective⟩,
      hpos, hle, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hcomm, ⟨c, hcM, hc⟩, ⟨d, hdM, hd⟩, ⟨e, heM, he⟩⟩ := hX x hx
      exact ⟨hcomm, ⟨⟨c, hcM⟩, hc⟩, ⟨⟨d, hdM⟩, hd⟩, ⟨⟨e, heM⟩, he⟩⟩
    · intro e he1
      obtain ⟨⟨c, hcM, hc1, hc⟩, ⟨d, hdM, hd1, hd⟩⟩ := hball e.val e.mem he1
      exact ⟨⟨⟨c, hcM⟩, hc1, hc⟩, ⟨⟨d, hdM⟩, hd1, hd⟩⟩
    · intro e he1
      obtain ⟨e', he'M, he'⟩ := hmul e.val e.mem he1
      exact ⟨⟨e', he'M⟩, he'⟩

end

@[expose] public section

/-- **Rank at most one passes to corners (Jaime–Willett Question 6.7, `α = 1`).**
If a unital C*-algebra `A` has complexity rank at most `1` and `p ∈ A` is any projection, then
the corner `p A p` has complexity rank at most `1`. -/
theorem complexityRankLE_one_corner {A : Type u} [CStarAlgebra A]
    (hA : ComplexityRankLE 1 A) {p : A} (hp : IsStarProjection p) :
    ComplexityRankLE 1 (Corner hp) := by
  have h1A := complexityRankLE_natCast 1 A
  rw [Nat.cast_one] at h1A
  have h1C := complexityRankLE_natCast 1 (Corner hp)
  rw [Nat.cast_one] at h1C
  have h1 : ComplexityRankCornersImpl.ComplexityRankCorners.ComplexityRankLEOne A :=
    (rankLE_one_iff_complexityRankLEOne A).1 (h1A.1 hA)
  have h2 : ComplexityRankCornersImpl.ComplexityRankCorners.ComplexityRankLEOne (Corner hp) :=
    h1.corner hp
  exact h1C.2 ((rankLE_one_iff_complexityRankLEOne (Corner hp)).2 h2)

/-- **Rank at most two does not pass to corners, not even to full corners (Jaime–Willett
Question 6.7, `α = 2`).** There exists a unital C*-algebra `A` of complexity rank `2` with a full
projection `p ∈ A` (`∑ i, a i * p * b i = 1`) whose corner `p A p` does not have complexity rank
at most `2`. In particular, complexity rank is not invariant under Morita equivalence. -/
theorem exists_full_corner_not_complexityRankLE_two :
    ∃ (A : Type) (_ : CStarAlgebra A) (p : A) (hp : IsStarProjection p),
      HasComplexityRank A 2 ∧ (∃ (n : ℕ) (a b : Fin n → A), ∑ i, a i * p * b i = 1) ∧
        ¬ ComplexityRankLE 2 (Corner hp) := by
  obtain ⟨A, inst, p, hp, hrank, hfull, hnot⟩ :=
    ComplexityRankCornersImpl.ComplexityRankTwoCorners.exists_full_corner_not_complexityRankLE_two
  have h2A := hasComplexityRank_natCast 2 A
  rw [Nat.cast_ofNat] at h2A
  have h2C := complexityRankLE_natCast 2 (Corner hp)
  rw [Nat.cast_ofNat] at h2C
  have h2C' := ComplexityRankCornersImpl.ComplexityRankValues.complexityRankLE_natCast 2 (Corner hp)
  rw [Nat.cast_ofNat] at h2C'
  exact ⟨A, inst, p, hp, h2A.2 hrank, hfull, fun h => hnot (h2C'.2 (h2C.1 h))⟩

end

end ComplexityRankCorners
