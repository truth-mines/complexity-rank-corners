module

public import ComplexityRankCornersImpl.ComplexityRankValues.Ghost
public import ComplexityRankCornersImpl.ComplexityRankValues.Quotient
public import ComplexityRankCornersImpl.ComplexityRankValues.Selection
public import Mathlib.Analysis.Normed.Group.ControlledClosure
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Lifting through quotients

If all quotients of `A` have the vanishing property for loops with respect to `ι`, then `A` has the
vanishing property with respect to `ι ⊕ Unit`.
-/

@[expose] public section

open Topology unitInterval

namespace ComplexityRankCornersImpl.ComplexityRankValues

universe u

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (π : A →⋆ₐ[ℂ] B)

theorem norm_map_le (a : A) : ‖π a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le π a

theorem continuous_starHom : Continuous π :=
  AddMonoidHomClass.continuous_of_bound π 1 fun x => by simpa using norm_map_le π x

/-- The image of a subalgebra. -/
noncomputable def img (S : NonUnitalStarSubalgebra ℂ A) : NonUnitalStarSubalgebra ℂ B :=
  S.map (.ofClass π : A →⋆ₙₐ[ℂ] B)

variable {π}

theorem mem_img {S : NonUnitalStarSubalgebra ℂ A} {b : B} : b ∈ img π S ↔ ∃ a ∈ S, π a = b := by
  rw [img, NonUnitalStarSubalgebra.mem_map]; rfl

theorem img_mono {S T : NonUnitalStarSubalgebra ℂ A} (h : S ≤ T) : img π S ≤ img π T := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_img.1 hb
  exact mem_img.2 ⟨a, h ha, rfl⟩

theorem exists_small_lift {S : NonUnitalStarSubalgebra ℂ A} (hS : IsClosed (S : Set A)) {a : A}
    (ha : a ∈ S) {δ : ℝ} (hδ : 0 < δ) (h : ‖π a‖ ≤ δ) : ∃ a' ∈ S, π a' = π a ∧ ‖a'‖ ≤ δ :=
  ⟨a - a * cut a δ, sub_mem ha (mul_mem ha (cut_mem hS ha hδ)), by
    rw [map_sub, map_mul, map_cut_eq_zero π hδ h, mul_zero, sub_zero], norm_sub_mul_cut_le a hδ⟩

theorem isClosed_img {S : NonUnitalStarSubalgebra ℂ A} (hS : IsClosed (S : Set A)) :
    IsClosed (img π S : Set B) := by
  have : CompleteSpace S := hS.completeSpace_coe
  let f : NormedAddGroupHom S B := AddMonoidHom.mkNormedAddGroupHom
    ((π : A →+ B).comp S.toNonUnitalSubalgebra.toNonUnitalSubring.toAddSubgroup.subtype) 1
    fun x => by rw [one_mul]; exact norm_map_le π (x : A)
  let K : AddSubgroup B := (img π S).toNonUnitalSubalgebra.toNonUnitalSubring.toAddSubgroup
  have hsurj : f.SurjectiveOnWith K 1 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_img.1 (show b ∈ img π S from hb)
    by_cases h0 : π a = 0
    · exact ⟨0, by rw [map_zero, h0], by simp⟩
    · obtain ⟨a', ha', h1, h2⟩ := exists_small_lift hS ha (norm_pos_iff.2 h0) le_rfl
      exact ⟨⟨a', ha'⟩, h1, by simpa using h2⟩
  have h2 := controlled_closure_of_complete one_pos one_pos hsurj
  have h3 : (K.topologicalClosure : Set B) ⊆ (img π S : Set B) := by
    intro b hb
    obtain ⟨g, hg, -⟩ := h2 b hb
    exact mem_img.2 ⟨g, g.2, hg⟩
  exact closure_subset_iff_isClosed.1 h3

theorem IsCIdeal.img (hπ : Function.Surjective π) {J : NonUnitalStarSubalgebra ℂ A}
    (hJ : IsCIdeal J) : IsCIdeal (img π J) where
  isClosed := isClosed_img hJ.isClosed
  mul_left b x hx := by
    obtain ⟨a, rfl⟩ := hπ b
    obtain ⟨y, hy, rfl⟩ := mem_img.1 hx
    exact mem_img.2 ⟨a * y, hJ.mul_left a _ hy, map_mul _ _ _⟩

theorem img_inf {L M : NonUnitalStarSubalgebra ℂ A} (hL : IsCIdeal L) (hM : IsCIdeal M) {b : B}
    (h1 : b ∈ img π L) (h2 : b ∈ img π M) : b ∈ img π (L ⊓ M) := by
  have hc : IsClosed (img π (L ⊓ M) : Set B) := isClosed_img (hL.inf hM).isClosed
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  refine ⟨b * cut b (ε / 2), ?_, ?_⟩
  · obtain ⟨x, hx, hxb⟩ := mem_img.1 h1
    obtain ⟨m, hm, hmb⟩ := mem_img.1 (cut_mem (isClosed_img hM.isClosed) h2 (half_pos hε))
    exact mem_img.2 ⟨x * m, ⟨hL.mul_right m hx, hM.mul_left x _ hm⟩, by rw [map_mul, hxb, hmb]⟩
  · rw [dist_eq_norm]
    exact (norm_sub_mul_cut_le b (half_pos hε)).trans_lt (half_lt_self hε)

theorem img_iInf {ι : Type*} [Finite ι] {L : NonUnitalStarSubalgebra ℂ A} (hL : IsCIdeal L)
    {J : ι → NonUnitalStarSubalgebra ℂ A} (hJ : ∀ i, IsCIdeal (J i)) {b : B}
    (h1 : b ∈ img π L) (h2 : ∀ i, b ∈ img π (J i)) : b ∈ img π (L ⊓ ⨅ i, J i) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ M : NonUnitalStarSubalgebra ℂ A, IsCIdeal M ∧ b ∈ img π M ∧
      M ≤ L ∧ ∀ i ∈ s, M ≤ J i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨L, hL, h1, le_rfl, by simp⟩
    | insert a s ha ih =>
      obtain ⟨M, hM, hb, hML, hMs⟩ := ih
      refine ⟨M ⊓ J a, hM.inf (hJ a), img_inf hM (hJ a) hb (h2 a), inf_le_left.trans hML, ?_⟩
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact inf_le_right
      · exact inf_le_left.trans (hMs i hi)
  obtain ⟨M, -, hb, hML, hMs⟩ := key Finset.univ
  exact img_mono (le_inf hML (le_iInf fun i => hMs i (Finset.mem_univ i))) hb

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]

/-- Composition with a homomorphism. -/
noncomputable def compHom (π : A →⋆ₐ[ℂ] B) : C(Z, A) →⋆ₐ[ℂ] C(Z, B) where
  toFun f := ⟨fun z => π (f z), (continuous_starHom π).comp f.continuous⟩
  map_one' := by ext; exact map_one π
  map_mul' _ _ := by ext; exact map_mul π _ _
  map_zero' := by ext; exact map_zero π
  map_add' _ _ := by ext; exact map_add π _ _
  commutes' _ := by ext; exact AlgHomClass.commutes π _
  map_star' _ := by ext; exact map_star π _

/-- The sections of a field of subalgebras. -/
def sections (M : Z → NonUnitalStarSubalgebra ℂ A) : NonUnitalStarSubalgebra ℂ C(Z, A) where
  carrier := {f | ∀ z, f z ∈ M z}
  add_mem' hf hg z := add_mem (hf z) (hg z)
  zero_mem' z := zero_mem (M z)
  mul_mem' hf hg z := mul_mem (hf z) (hg z)
  smul_mem' c _ hf z := SMulMemClass.smul_mem c (hf z)
  star_mem' hf z := star_mem (hf z)

/-- Sections of a field of ideals lift, with the same bound. -/
theorem exists_lift_section [T2Space Z] {M : Z → NonUnitalStarSubalgebra ℂ A} (hM : IsField M)
    (w : C(Z, B)) (hw : ∀ z, w z ∈ img π (M z)) {δ : ℝ} (hδ : 0 < δ) (hwδ : ∀ z, ‖w z‖ ≤ δ) :
    ∃ v : C(Z, A), (∀ z, v z ∈ M z) ∧ (∀ z, π (v z) = w z) ∧ ∀ z, ‖v z‖ ≤ δ := by
  have hS : IsClosed (sections M : Set C(Z, A)) := by
    have : (sections M : Set C(Z, A)) = ⋂ z, {f | f z ∈ M z} := by
      ext f; rw [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_iInter fun z => (hM.ideal z).isClosed.preimage (continuous_eval_const z)
  have hc : w ∈ img (compHom π) (sections M) := by
    have hcl : IsClosed (img (compHom π) (sections M) : Set C(Z, B)) := isClosed_img hS
    refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    let i : A →L[ℝ] B := ⟨(π : A →ₗ[ℂ] B).restrictScalars ℝ, continuous_starHom π⟩
    obtain ⟨g, hg⟩ := exists_section i
      (fun z => (M z).toNonUnitalSubalgebra.toSubmodule.restrictScalars ℝ) hM.lsc w (δ := ε / 2)
      (fun z => by
        obtain ⟨a, ha, h⟩ := mem_img.1 (hw z)
        exact ⟨a, ha, by
          change ‖w z - π a‖ < ε / 2
          rw [h, sub_self, norm_zero]; exact half_pos hε⟩)
    refine ⟨compHom π g, mem_img.2 ⟨g, fun z => (hg z).1, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun z => (hg z).2.le).trans_lt
      (half_lt_self hε)
  obtain ⟨v, hv, hvw⟩ := mem_img.1 hc
  obtain ⟨v', hv', h1, h2⟩ := exists_small_lift hS hv hδ
    (by rw [hvw]; exact (ContinuousMap.norm_le _ hδ.le).2 hwδ)
  refine ⟨v', hv', fun z => ?_, fun z => (v'.norm_coe_le_norm z).trans h2⟩
  rw [hvw] at h1
  exact congrArg (fun f : C(Z, B) => f z) h1

/-- Paths of invertible sections that start at `1` lift. -/
theorem exists_lift_path {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (hπ : Function.Surjective π) {M : Y → NonUnitalStarSubalgebra ℂ A} (hM : IsField M)
    (W : C(I × Y, B)) (hW : ∀ p, IsUnit (W p)) (h0 : ∀ y, W (0, y) = 1)
    (hWM : ∀ t y, W (t, y) - 1 ∈ img π (M y)) :
    ∃ V : C(I × Y, A), IsUnitSection (fun p => M p.2) V ∧ (∀ y, V (0, y) = 1) ∧
      ∀ p, π (V p) = W p := by
  obtain ⟨l, hl, hlW⟩ := exists_factorization W hW h0 (η := 1 / 4) (by norm_num)
  have hMf : IsField fun p : I × Y => M p.2 :=
    ⟨fun p => hM.ideal _, fun p => (continuous_snd.tendsto p).eventually (hM.lsc p.2)⟩
  have key : ∀ l : List C(I × Y, B), (∀ v ∈ l, (∀ p, ‖v p‖ ≤ 1 / 4) ∧ (∀ y, v (0, y) = 0) ∧
      ∀ t y, v (t, y) ∈ img π (M y)) → ∃ V : C(I × Y, A), IsUnitSection (fun p => M p.2) V ∧
        (∀ y, V (0, y) = 1) ∧ ∀ p, π (V p) = (l.map fun v => 1 + v p).prod := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨1, ⟨fun _ => isUnit_one, fun p => by simp⟩, fun _ => rfl,
        fun p => by simp⟩
    | cons v l ih =>
      intro hl
      obtain ⟨V, hV, hV0, hVl⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
      obtain ⟨h1, h2, h3⟩ := hl v List.mem_cons_self
      obtain ⟨a, haM, haπ, han⟩ := exists_lift_section hMf v (fun p => h3 p.1 p.2)
        (by norm_num : (0 : ℝ) < 1 / 4) h1
      let U : C(I × Y, A) := ⟨fun p => 1 + (a p - a (0, p.2)), by fun_prop⟩
      have hU : IsUnitSection (fun p => M p.2) U := by
        refine ⟨fun p => isUnit_one_add ?_, fun p => ?_⟩
        · refine (norm_sub_le _ _).trans_lt ?_
          linarith [han p, han (0, p.2)]
        · change 1 + (a p - a (0, p.2)) - 1 ∈ M p.2
          rw [add_sub_cancel_left]
          exact sub_mem (haM p) (haM (0, p.2))
      refine ⟨U * V, hU.mul hMf.ideal hV, fun y => ?_, fun p => ?_⟩
      · change (1 + (a (0, y) - a (0, y))) * V (0, y) = 1
        rw [sub_self, add_zero, one_mul, hV0]
      · change π ((1 + (a p - a (0, p.2))) * V p) = _
        rw [map_mul, map_add, map_one, map_sub, haπ, haπ, h2, sub_zero, hVl, List.map_cons,
          List.prod_cons]
  obtain ⟨V, hV, hV0, hVl⟩ := key l fun v hv => by
    obtain ⟨h1, h2, h3⟩ := hl v hv
    exact ⟨fun p => (h1 p).le, h2, fun t y => h3 y _ ((hM.ideal y).img hπ) (fun t => hWM t y) t⟩
  exact ⟨V, hV, hV0, fun p => by rw [hVl, hlW]⟩

/-- The final homotopy of the lifting step: `V` is a lift of the null-homotopy in the quotient,
`k` is the last edge of the cube. -/
theorem null_of_lift {Y : Type*} [TopologicalSpace Y] {L K : Y → NonUnitalStarSubalgebra ℂ A}
    (hL : ∀ y, IsCIdeal (L y)) (V : C(I × (I × Y), A)) (hV : IsUnitSection (fun p => L p.2.2) V)
    (hV0 : ∀ p, V (0, p) = 1) (k : C(I × Y, A)) (hk : IsUnitSection (fun p => L p.2) k)
    (hk0 : ∀ y, k (0, y) = 1) (hK : ∀ y, ∀ x ∈ L y, π x = 0 → x ∈ K y)
    (h1 : ∀ r y, π (V (1, (r, y))) = 1) (h0 : ∀ s y, π (V (s, (0, y))) = 1)
    (hVk : ∀ s y, π (V (s, (1, y))) = π (k (s, y))) :
    Null K (k.comp ⟨fun y => (1, y), by fun_prop⟩) := by
  have hVi := hV.inv fun p : I × (I × Y) => hL p.2.2
  let V' := invSec V hV.unit
  have hV' : ∀ p, V' p * V p = 1 := invSec_mul hV.unit
  have hV'' : ∀ p, V p * V' p = 1 := mul_invSec hV.unit
  have hinv : ∀ p, V p = 1 → V' p = 1 := fun p hp => by simpa [hp] using hV' p
  have hinvπ : ∀ p, π (V p) = 1 → π (V' p) = 1 := fun p hp => by
    have := congrArg π (hV' p)
    rwa [map_mul, hp, mul_one, map_one] at this
  let N : C(I × Y, A) :=
    V.comp ⟨fun p => (1, (p.1, p.2)), by fun_prop⟩ *
      V'.comp ⟨fun p => (σ p.1, (0, p.2)), by fun_prop⟩ *
        (V'.comp ⟨fun p => (p.1, (1, p.2)), by fun_prop⟩ * k)
  have hN : ∀ s y, N (s, y) = V (1, (s, y)) * V' (σ s, (0, y)) * (V' (s, (1, y)) * k (s, y)) :=
    fun _ _ => rfl
  refine ⟨N, ⟨fun p => ?_, fun p => ?_⟩, fun y => ?_, fun y => ?_⟩
  · exact ((hV.unit _).mul (hVi.unit _)).mul ((hVi.unit _).mul (hk.unit _))
  · obtain ⟨s, y⟩ := p
    have n1 : V (1, (s, y)) - 1 ∈ L y := hV.mem (1, (s, y))
    have n2 : V' (σ s, (0, y)) - 1 ∈ L y := hVi.mem (σ s, (0, y))
    have n3 : V' (s, (1, y)) - 1 ∈ L y := hVi.mem (s, (1, y))
    have n4 : k (s, y) - 1 ∈ L y := hk.mem (s, y)
    refine hK y _ ?_ ?_
    · rw [hN]
      exact (hL y).mul_sub_one ((hL y).mul_sub_one n1 n2) ((hL y).mul_sub_one n3 n4)
    · have e3 : π (V' (s, (1, y)) * k (s, y)) = 1 := by
        rw [map_mul, ← hVk, ← map_mul, hV', map_one]
      rw [map_sub, map_one, sub_eq_zero, hN, map_mul, map_mul, h1, hinvπ _ (h0 _ _), e3, one_mul,
        one_mul]
  · rw [hN, unitInterval.symm_zero, hV'', one_mul, hk0, hinv _ (hV0 _), mul_one]
  · rw [hN, unitInterval.symm_one, hinv _ (hV0 _), mul_one, ← mul_assoc, hV'', one_mul]
    rfl

/-- **The lifting step.** -/
theorem ghost_of_loopGhost {ι : Type} [Finite ι] {A : Type u} [CStarAlgebra A]
    (h : ∀ (B : Type u) [CStarAlgebra B] (π : A →⋆ₐ[ℂ] B), Function.Surjective π → LoopGhost ι B) :
    Ghost (ι ⊕ Unit) A := by
  intro Y _ _ _ L J hL hJ z hz
  obtain ⟨B, _, π, hπ, hker, -⟩ := exists_quotient (hJ (.inr ()))
  let L' : Y → NonUnitalStarSubalgebra ℂ A := fun y => L y ⊓ ⨅ i, J (.inl i)
  have hL' : IsField L' := hL.inf_const (isCIdeal_iInf fun i => hJ (.inl i))
  -- the cube with the last coordinate as loop parameter
  let e : C((ι → I) × (I × Y), (ι ⊕ Unit → I) × Y) :=
    ⟨fun p => (Sum.elim p.1 fun _ => p.2.1, p.2.2), by
      refine (continuous_pi fun i => ?_).prodMk (by fun_prop)
      rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop⟩
  let zq : C((ι → I) × (I × Y), B) :=
    ⟨fun p => π (z (e p)), (continuous_starHom π).comp (z.comp e).continuous⟩
  have hzq : ∀ p, zq p = π (z (e p)) := fun _ => rfl
  have hfield : IsField fun y => img π (L y) :=
    ⟨fun y => (hL.ideal y).img hπ, fun y => (hL.lsc y).mono fun _ => img_mono⟩
  have hzq' : IsUnitSection (cubeField (fun i => img π (J (.inl i)))
      (loopField fun y => img π (L y))) zq := by
    refine ⟨fun p => (hz.unit _).map π, fun p => ?_⟩
    obtain ⟨m1, m2, m3⟩ := mem_cubeField.1 (hz.mem (e p))
    have hsub : zq p - 1 = π (z (e p) - 1) := by rw [hzq, map_sub, map_one]
    rw [hsub]
    refine mem_cubeField.2 ⟨mem_loopField.2 ⟨mem_img.2 ⟨_, m1, rfl⟩, ?_⟩, fun i hi =>
      mem_img.2 ⟨_, m2 (.inl i) hi, rfl⟩, fun ⟨i, hi⟩ => ?_⟩
    · rintro (h0 | h1)
      · rw [m3 ⟨.inr (), h0⟩, map_zero]
      · exact (hker _).2 (m2 (.inr ()) h1)
    · rw [m3 ⟨.inl i, hi⟩, map_zero]
  obtain ⟨W, hW, hW0, hW1⟩ := h B π hπ Y _ _ hfield (fun i => (hJ (.inl i)).img hπ) zq hzq'
  -- the null-homotopy as a path in the loop parameter
  let W' : C(I × (I × Y), B) := W.comp ⟨fun p => (p.2.1, (p.1, p.2.2)), by fun_prop⟩
  have hWm : ∀ r s y, W (r, (s, y)) - 1 ∈ img π (L' y) ∧
      (s = 0 ∨ s = 1 → W (r, (s, y)) = 1) := fun r s y => by
    obtain ⟨m1, m2⟩ := NonUnitalStarAlgebra.mem_inf.1 (hW.mem (r, (s, y)))
    obtain ⟨m1, m3⟩ := mem_loopField.1 m1
    exact ⟨img_iInf (hL.ideal y) (fun i => hJ (.inl i)) m1 (mem_iInf'.1 m2),
      fun h => sub_eq_zero.1 (m3 h)⟩
  have hL'f : IsField fun p : I × Y => L' p.2 :=
    ⟨fun p => hL'.ideal _, fun p => (continuous_snd.tendsto p).eventually (hL'.lsc p.2)⟩
  obtain ⟨V, hV, hV0, hVπ⟩ := exists_lift_path hπ hL'f W' (fun p => hW.unit _)
    (fun p => (hWm p.1 0 p.2).2 (.inl rfl)) (fun s p => (hWm p.1 s p.2).1)
  let k : C(I × Y, A) := z.comp (e.comp ⟨fun p => (fun _ => 1, p), by fun_prop⟩)
  have hk : ∀ s y, k (s, y) = z (e (fun _ => 1, (s, y))) := fun _ _ => rfl
  have hcorner : corner z = k.comp ⟨fun y => (1, y), by fun_prop⟩ := by
    ext y
    change z (fun _ => 1, y) = z (e (fun _ => 1, (1, y)))
    congr 1
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with i | i <;> rfl
  rw [hcorner]
  refine null_of_lift (π := π) (L := L') hL'.ideal V hV hV0 k ⟨fun p => hz.unit _, fun p => ?_⟩
    (fun y => ?_) (fun y x hx hπx => ?_) (fun r y => ?_) (fun s y => ?_) fun s y => ?_
  · obtain ⟨m1, m2, -⟩ := mem_cubeField.1 (hz.mem (e (fun _ => 1, p)))
    exact NonUnitalStarAlgebra.mem_inf.2 ⟨m1, mem_iInf'.2 fun i => m2 (.inl i) rfl⟩
  · exact sub_eq_zero.1 ((mem_cubeField.1 (hz.mem (e (fun _ => 1, (0, y))))).2.2 ⟨.inr (), rfl⟩)
  · obtain ⟨m1, m2⟩ := NonUnitalStarAlgebra.mem_inf.1 hx
    refine NonUnitalStarAlgebra.mem_inf.2 ⟨m1, mem_iInf'.2 fun i => ?_⟩
    rcases i with i | ⟨⟩
    exacts [mem_iInf'.1 m2 i, (hker x).1 hπx]
  · rw [hVπ]; exact (hWm r 1 y).2 (.inr rfl)
  · rw [hVπ]; exact hW0 (s, y)
  · rw [hVπ]; exact hW1 (s, y)

end ComplexityRankCornersImpl.ComplexityRankValues
