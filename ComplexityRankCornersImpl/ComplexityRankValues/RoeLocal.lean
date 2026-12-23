module

public import ComplexityRankCornersImpl.ComplexityRankValues.Homotopy
public import ComplexityRankCornersImpl.ComplexityRankValues.RoeDecomposition

/-!
# Uniform Roe algebras with uniformly finite blocks

If the classes of `s` are uniformly bounded, then `roe s` is locally finite-dimensional: after a
discretization of the matrix coefficients there are only finitely many different blocks.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {Γ : Type}

/-- The representative of the class of `x`. -/
noncomputable def base (s : Setoid Γ) (x : Γ) : Γ := (Quotient.mk s x).out

theorem base_rel (s : Setoid Γ) (x : Γ) : s (base s x) x := Quotient.mk_out (s := s) x

theorem base_eq {s : Setoid Γ} {x y : Γ} (h : s x y) : base s x = base s y :=
  congrArg Quotient.out (Quotient.sound (s := s) h)

/-- A labelling of the points that is injective on the classes of `s`. -/
def IsLabel (s : Setoid Γ) {K : ℕ} (lab : Γ → Fin K) : Prop :=
  ∀ x y, s x y → lab x = lab y → x = y

/-- Classes contained in sets with at most `K` elements can be labelled by `Fin (K + 1)`. -/
theorem exists_label (s : Setoid Γ) {K : ℕ}
    (h : ∀ x, ∃ t : Finset Γ, t.card ≤ K ∧ ∀ y, s x y → y ∈ t) :
    ∃ lab : Γ → Fin (K + 1), IsLabel s lab := by
  classical
  choose t ht hst using h
  have hmem : ∀ x, x ∈ t (base s x) := fun x => hst _ _ (base_rel s x)
  refine ⟨fun x => Fin.castLE ((ht (base s x)).trans (Nat.le_succ K))
    ((t (base s x)).equivFin ⟨x, hmem x⟩), fun x y hxy hl => ?_⟩
  have key : ∀ (b b' : Γ) (hx : x ∈ t b) (hy : y ∈ t b'), b = b' →
      (((t b).equivFin ⟨x, hx⟩ : Fin _) : ℕ) = ((t b').equivFin ⟨y, hy⟩ : Fin _) → x = y := by
    rintro b _ hx hy rfl h
    exact congrArg Subtype.val ((t b).equivFin.injective (Fin.ext h))
  exact key _ _ (hmem x) (hmem y) (base_eq hxy) (congrArg Fin.val hl)

variable {s : Setoid Γ} {K : ℕ} {lab : Γ → Fin K}

open Classical in
/-- The point with label `l` in the class of `b`. -/
noncomputable def pt (s : Setoid Γ) (lab : Γ → Fin K) (b : Γ) (l : Fin K) : Γ :=
  if h : ∃ z, s b z ∧ lab z = l then h.choose else b

theorem pt_lab (hN : IsLabel s lab) {x z : Γ} (h : s x z) : pt s lab (base s x) (lab z) = z := by
  have hex : ∃ z', s (base s x) z' ∧ lab z' = lab z := ⟨z, s.trans (base_rel s x) h, rfl⟩
  have e : pt s lab (base s x) (lab z) = hex.choose := dite_eq_left hex
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rw [e]
  exact hN _ _ (s.trans (s.symm h1) (s.trans (base_rel s x) h)) h2

/-- The positions that occur in the class of `x`. -/
def positions (s : Setoid Γ) (lab : Γ → Fin K) (x : Γ) : Set (Fin K) :=
  {l | ∃ z, s x z ∧ lab z = l}

theorem positions_eq {x y : Γ} (h : s x y) : positions s lab x = positions s lab y := by
  ext l
  exact ⟨fun ⟨z, h1, h2⟩ => ⟨z, s.trans (s.symm h) h1, h2⟩,
    fun ⟨z, h1, h2⟩ => ⟨z, s.trans h h1, h2⟩⟩

variable [Coarse Γ]

open Classical in
/-- Products are computed by finite sums over positions. -/
theorem coef_mul_eq_sum (hN : IsLabel s lab) {a b : Op Γ} (ha : a ∈ roe s)
    (x y : Γ) : coef (a * b) x y = ∑ l with l ∈ positions s lab x,
      coef a x (pt s lab (base s x) l) * coef b (pt s lab (base s x) l) y := by
  have h1 : HasSum (fun z => coef a x z * coef b z y)
      (∑ z ∈ (Finset.univ.filter (· ∈ positions s lab x)).image (pt s lab (base s x)),
        coef a x z * coef b z y) := by
    refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
    have : ¬ s x z := fun h => hz (Finset.mem_image.2 ⟨lab z,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, z, h, rfl⟩, pt_lab hN h⟩)
    rw [coef_eq_zero_of_mem ha this, zero_mul]
  rw [(coef_mul a b x y).unique h1, Finset.sum_image]
  intro l hl l' hl' h
  obtain ⟨z, hz, rfl⟩ := (Finset.mem_filter.1 hl).2
  obtain ⟨z', hz', rfl⟩ := (Finset.mem_filter.1 hl').2
  have h : pt s lab (base s x) (lab z) = pt s lab (base s x) (lab z') := h
  rw [pt_lab hN hz, pt_lab hN hz'] at h
  rw [h]

/-- The coefficients depend only on the type of the block and on the positions. -/
def Inv (s : Setoid Γ) (lab : Γ → Fin K) {Θ : Type} (κ : Γ → Θ) (b : Op Γ) : Prop :=
  ∀ x y x' y', s x y → s x' y' → κ x = κ x' → lab x = lab x' → lab y = lab y' →
    coef b x y = coef b x' y'

/-- The operators whose coefficients depend only on the type of the block and on the positions. -/
noncomputable def invAlg (hN : IsLabel s lab) {Θ : Type} (κ : Γ → Θ)
    (hκ : ∀ x y, s x y → κ x = κ y)
    (hκ' : ∀ x x', κ x = κ x' → positions s lab x = positions s lab x') :
    NonUnitalStarSubalgebra ℂ ↥(roe s) where
  carrier := {b | Inv s lab κ (b : Op Γ)}
  add_mem' {a b} ha hb x y x' y' h h' h1 h2 h3 := by
    change coef ((a : Op Γ) + (b : Op Γ)) x y =
      coef ((a : Op Γ) + (b : Op Γ)) x' y'
    rw [coef_add, coef_add, ha x y x' y' h h' h1 h2 h3, hb x y x' y' h h' h1 h2 h3]
  zero_mem' _ _ _ _ _ _ _ _ _ := rfl
  smul_mem' c a ha x y x' y' h h' h1 h2 h3 := by
    change coef (c • (a : Op Γ)) x y = coef (c • (a : Op Γ)) x' y'
    rw [coef_smul, coef_smul, ha x y x' y' h h' h1 h2 h3]
  star_mem' {a} ha x y x' y' h h' h1 h2 h3 := by
    change coef (star (a : Op Γ)) x y = coef (star (a : Op Γ)) x' y'
    rw [coef_star, coef_star, ha y x y' x' (s.symm h) (s.symm h')
      (by rw [← hκ x y h, ← hκ x' y' h', h1]) h3 h2]
  mul_mem' {a b} ha hb x y x' y' h h' h1 h2 h3 := by
    classical
    change coef ((a : Op Γ) * (b : Op Γ)) x y =
      coef ((a : Op Γ) * (b : Op Γ)) x' y'
    rw [coef_mul_eq_sum hN a.2, coef_mul_eq_sum hN a.2, hκ' x x' h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := (Finset.mem_filter.1 hl).2
    obtain ⟨z', hz', hlz'⟩ := hl'
    have hl2 : l ∈ positions s lab x := by rw [hκ' x x' h1]; exact ⟨z', hz', hlz'⟩
    obtain ⟨z, hz, hlz⟩ := hl2
    have e1 : pt s lab (base s x) l = z := by rw [← hlz]; exact pt_lab hN hz
    have e2 : pt s lab (base s x') l = z' := by rw [← hlz']; exact pt_lab hN hz'
    have e3 : lab z = lab z' := by rw [hlz, hlz']
    rw [e1, e2, ha x z x' z' hz hz' h1 h2 e3,
      hb z y z' y' (s.trans (s.symm hz) h) (s.trans (s.symm hz') h')
        (by rw [← hκ x z hz, ← hκ x' z' hz', h1]) e3 h3]

theorem finiteDimensional_invAlg (hN : IsLabel s lab) {Θ : Type} [Finite Θ]
    (κ : Γ → Θ) (hκ : ∀ x y, s x y → κ x = κ y)
    (hκ' : ∀ x x', κ x = κ x' → positions s lab x = positions s lab x') :
    FiniteDimensional ℂ (invAlg hN κ hκ hκ') := by
  classical
  -- the types of matrix entries
  let T := {t : Θ × Fin K × Fin K //
    ∃ p : Γ × Γ, s p.1 p.2 ∧ κ p.1 = t.1 ∧ lab p.1 = t.2.1 ∧ lab p.2 = t.2.2}
  let f : invAlg hN κ hκ hκ' →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun b t => coef ((b : ↥(roe s)) : Op Γ) t.2.choose.1 t.2.choose.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun a b hab =>
    Subtype.ext (Subtype.ext (op_ext fun x y => ?_))
  by_cases hxy : s x y
  · let t : T := ⟨(κ x, lab x, lab y), (x, y), hxy, rfl, rfl, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := t.2.choose_spec
    have key : ∀ c : invAlg hN κ hκ hκ', coef ((c : ↥(roe s)) : Op Γ) x y = f c t := fun c =>
      c.2 _ _ _ _ hxy h1 h2.symm h3.symm h4.symm
    rw [key a, key b, hab]
  · rw [coef_eq_zero_of_mem (a : ↥(roe s)).2 hxy, coef_eq_zero_of_mem (b : ↥(roe s)).2 hxy]

/-- A discretization of a disc. -/
theorem exists_disc (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (T : Finset ℂ) (d : ℂ → T), ∀ z, ‖z‖ ≤ M → ‖z - d z‖ < η := by
  classical
  let f : C(Metric.closedBall (0 : ℂ) M, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨T, hT⟩ := exists_net f hη
  let T' : Finset ℂ := insert 0 T
  have : ∀ z : ℂ, ∃ t : T', ‖z‖ ≤ M → ‖z - t‖ < η := fun z => by
    by_cases hz : ‖z‖ ≤ M
    · obtain ⟨t, ht, h⟩ := hT ⟨z, by simpa using hz⟩
      exact ⟨⟨t, Finset.mem_insert_of_mem ht⟩, fun _ => h⟩
    · exact ⟨⟨0, Finset.mem_insert_self _ _⟩, fun h => absurd h hz⟩
  choose d hd using this
  exact ⟨T', d, hd⟩

/-- **Uniformly finite blocks give locally finite-dimensional algebras.** -/
theorem locallyFD_roe [BoundedGeometry Γ] (s : Setoid Γ)
    (hs : ∃ N, ∀ x y, s x y → Near N x y) : LocallyFD ↥(roe s) := by
  classical
  obtain ⟨N, hnear⟩ := hs
  obtain ⟨lab, hN⟩ := exists_label s (K := ballCard Γ N) fun x => by
    obtain ⟨t, ht, h⟩ := (sparse_near N).1 x
    exact ⟨t, ht, fun y hxy => h y (hnear x y hxy)⟩
  intro X ε hε
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ X, ‖(a : Op Γ)‖ ≤ M :=
    ⟨∑ a ∈ X, ‖(a : Op Γ)‖, by positivity, fun a ha =>
      Finset.single_le_sum (f := fun a : ↥(roe s) => ‖(a : Op Γ)‖)
        (fun _ _ => norm_nonneg _) ha⟩
  let η : ℝ := ε / (2 * (ballCard Γ N + 1))
  have hη : 0 < η := by positivity
  have hηε : (ballCard Γ N : ℝ) * η < ε := by
    have : (ballCard Γ N + 1 : ℝ) * η = ε / 2 := by
      change (ballCard Γ N + 1 : ℝ) * (ε / (2 * (ballCard Γ N + 1))) = ε / 2
      field_simp
    nlinarith
  obtain ⟨T, d, hd⟩ := exists_disc M hη
  -- the type of a block
  let Θ := (X → Fin (ballCard Γ N + 1) → Fin (ballCard Γ N + 1) → T) × Set (Fin (ballCard Γ N + 1))
  let κ : Γ → Θ := fun x =>
    (fun a l l' =>
      d (coef ((a : ↥(roe s)) : Op Γ) (pt s lab (base s x) l) (pt s lab (base s x) l')),
      positions s lab x)
  have hκ : ∀ x y, s x y → κ x = κ y := fun x y h => by
    change (_, _) = (_, _)
    rw [base_eq h, positions_eq h]
  have hκ' : ∀ x x', κ x = κ x' → positions s lab x = positions s lab x' := fun x x' h =>
    congrArg Prod.snd h
  refine ⟨invAlg hN κ hκ hκ', finiteDimensional_invAlg hN κ hκ hκ', fun a ha => ?_⟩
  -- the discretization of `a`
  let K : Γ → Γ → ℂ := fun x y =>
    if s x y then (d (coef (a : Op Γ) x y) : ℂ) else 0
  have hKs : ∀ x y, s x y → K x y = d (coef (a : Op Γ) x y) := fun x y h => ite_eq_left h
  have hKn : ∀ x y, ¬ s x y → K x y = 0 := fun x y h => ite_eq_right h
  have hac : ∀ x y, ‖coef (a : Op Γ) x y‖ ≤ M := fun x y =>
    (norm_coef_le _ _ _).trans (hM a ha)
  have hKM : ∀ x y, ‖K x y‖ ≤ M + η := fun x y => by
    by_cases h : s x y
    · rw [hKs x y h]
      have : ((d (coef (a : Op Γ) x y) : T) : ℂ) = coef (a : Op Γ) x y -
          (coef (a : Op Γ) x y - d (coef (a : Op Γ) x y)) := by ring
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add (hac x y) (hd _ (hac x y)).le)
    · rw [hKn x y h, norm_zero]; positivity
  obtain ⟨b, hb, -⟩ := exists_op (sparse_near N) (by positivity : 0 ≤ M + η) K hKM
    fun x y h => hKn x y fun h' => h (hnear x y h')
  have hbs : b ∈ roe s := roeAlg_le s ⟨N, fun x y h => by
    rw [hb] at h
    have hxy : s x y := by
      by_contra h'
      exact h (hKn x y h')
    exact ⟨hxy, hnear x y hxy⟩⟩
  refine ⟨⟨b, hbs⟩, ?_, ?_⟩
  · intro x y x' y' h h' h1 h2 h3
    change coef b x y = coef b x' y'
    rw [hb, hb, hKs x y h, hKs x' y' h']
    have e := congrFun (congrFun (congrFun (congrArg Prod.fst h1) ⟨a, ha⟩) (lab x)) (lab y)
    change d (coef (a : Op Γ) (pt s lab (base s x) (lab x)) (pt s lab (base s x) (lab y))) =
      d (coef (a : Op Γ) (pt s lab (base s x') (lab x)) (pt s lab (base s x') (lab y))) at e
    rw [pt_lab hN (s.refl x), pt_lab hN h, h2, h3, pt_lab hN (s.refl x'), pt_lab hN h'] at e
    rw [e]
  · change ‖(a : Op Γ) - b‖ < ε
    refine (norm_le_of_sparse (sparse_near N) hη.le (fun x y => ?_) fun x y h => ?_).trans_lt hηε
    · rw [coef_sub, hb]
      by_cases h : s x y
      · rw [hKs x y h]; exact (hd _ (hac x y)).le
      · rw [hKn x y h, coef_eq_zero_of_mem a.2 h, sub_zero, norm_zero]; exact hη.le
    · have h' : ¬ s x y := fun h' => h (hnear x y h')
      rw [coef_sub, hb, hKn x y h', coef_eq_zero_of_mem a.2 h', sub_zero]

/-- The complexity rank of a block algebra is at most the number of unbounded coordinates, provided
that bounds for all the coordinates give bounds for the distance. -/
theorem rankLE_roe_of_bounded [BoundedGeometry Γ] {ι : Type} {f : ι → Γ → ℤ} (hf : ∀ i, Lip (f i))
    (hf' : ∀ s : Setoid Γ, (∀ i, Bd s (f i)) → ∃ N, ∀ x y, s x y → Near N x y) (F : Finset ι) :
    ∀ s : Setoid Γ, (∀ i ∉ F, Bd s (f i)) → RankLE F.card ↥(roe s) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun s hs => locallyFD_roe s (hf' s fun i => hs i (Finset.notMem_empty i))
  | insert i F hi ih =>
    intro s hs
    rw [Finset.card_insert_of_notMem hi]
    refine decomposesOver_roe s (hf i) fun t ht hti => ih t fun j hj => ?_
    by_cases hji : j = i
    · subst hji; exact hti
    · exact (hs j fun h => (Finset.mem_insert.1 h).elim hji hj).mono ht

/-- The uniform Roe algebra of `ℕ^ι` has complexity rank at most the cardinality of `ι`. -/
theorem rankLE_roe_top {ι : Type} [Fintype ι] :
    RankLE (Fintype.card ι) ↥(roe (⊤ : Setoid (ι → ℕ))) := by
  refine rankLE_roe_of_bounded (f := fun i x => (x i : ℤ))
    (fun i n x y h => by have := (near_iff.1 h i).1; push_cast; omega) (fun s hs => ?_)
    Finset.univ ⊤ fun i hi => absurd (Finset.mem_univ i) hi
  choose n hn using hs
  refine ⟨∑ i, n i, fun x y h => near_iff.2 fun i => ?_⟩
  have h1 : (x i : ℤ) ≤ y i + n i := hn i x y h
  have h2 : (y i : ℤ) ≤ x i + n i := hn i y x (s.symm h)
  have h3 : n i ≤ ∑ i, n i :=
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

end ComplexityRankCornersImpl.ComplexityRankValues
