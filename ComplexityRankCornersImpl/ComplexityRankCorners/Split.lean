module

public import ComplexityRankCornersImpl.ComplexityRankCorners.Cut

/-!
# Splitting a projection

Let `h` be almost central for `X ∪ {p}` with approximate decompositions in `C`, `D` and `E`. Two cuts
with disjoint ramps give projections `z₂ ≤ z₁ ≤ p` in `Q A` such that `z₁` and `z₂` are in `Asymp C`,
the projections `p - z₁` and `p - z₂` are in `Asymp D` and `z₁ - z₂` is in `Asymp E`.
-/

@[expose] public noncomputable section

open Filter Topology Real

namespace ComplexityRankCornersImpl.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

theorem exists_factor_left {f : C(ℝ, ℝ)} {a : ℝ} (ha : 0 < a) (hf : ∀ t ≤ a, f t = 0) :
    ∃ g : C(ℝ, ℝ), f = g * ContinuousMap.id ℝ ∧ ∀ t, f t = 0 → g t = 0 := by
  refine ⟨⟨fun t => f t * (max t a)⁻¹, f.continuous.mul (Continuous.inv₀ (by fun_prop) fun t =>
    (lt_max_of_lt_right ha).ne')⟩, ?_, fun t ht => by change f t * _ = 0; rw [ht, zero_mul]⟩
  ext t
  change f t = f t * (max t a)⁻¹ * t
  rcases le_or_gt t a with h | h
  · rw [hf t h]; ring
  · rw [max_eq_left h.le]
    have : t ≠ 0 := (ha.trans h).ne'
    field_simp

theorem exists_factor_right {f : C(ℝ, ℝ)} {b : ℝ} (hb : b < 1) (hf : ∀ t, b ≤ t → f t = 0) :
    ∃ g : C(ℝ, ℝ), f = g * (1 - ContinuousMap.id ℝ) := by
  have hb' : 0 < 1 - b := by linarith
  refine ⟨⟨fun t => f t * (max (1 - t) (1 - b))⁻¹, f.continuous.mul (Continuous.inv₀ (by fun_prop)
    fun t => (lt_max_of_lt_right hb').ne')⟩, ?_⟩
  ext t
  change f t = f t * (max (1 - t) (1 - b))⁻¹ * (1 - t)
  rcases le_or_gt b t with h | h
  · rw [hf t h]; ring
  · rw [max_eq_left (by linarith)]
    have : 1 - t ≠ 0 := by linarith
    field_simp

theorem fCo_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : fCo a b t = 1 := by
  change cos (2 * π * ramp a b t) = 1
  rw [ramp_of_le hab h, mul_zero, cos_zero]

theorem fCo_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : fCo a b t = 1 := by
  change cos (2 * π * ramp a b t) = 1
  rw [ramp_of_ge hab h, mul_one, cos_two_pi]

theorem fSi_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : fSi a b t = 0 := by
  change sin (2 * π * ramp a b t) = 0
  rw [ramp_of_le hab h, mul_zero, sin_zero]

theorem fSi_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : fSi a b t = 0 := by
  change sin (2 * π * ramp a b t) = 0
  rw [ramp_of_ge hab h, mul_one, sin_two_pi]

theorem fT_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : fT a b t = 0 := by
  change 1 / 2 * (1 - fCo a b t) = 0
  rw [fCo_of_le hab h]; ring

theorem fT_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : fT a b t = 0 := by
  change 1 / 2 * (1 - fCo a b t) = 0
  rw [fCo_of_ge hab h]; ring

theorem fR_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : fR a b t = 0 := by
  change (if ramp a b t ≤ 1 / 2 then 0 else (1 + fCo a b t) / 2) = 0
  rw [ramp_of_le hab h, ite_eq_left (by norm_num)]

theorem fR_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : fR a b t = 1 := by
  change (if ramp a b t ≤ 1 / 2 then 0 else (1 + fCo a b t) / 2) = 1
  rw [ramp_of_ge hab h, ite_eq_right (by norm_num), fCo_of_ge hab h]
  norm_num

/-- The data of a split projection. Here `P` is the class of `p`, and `G` is the class of a ramp
between the two cuts. -/
structure Split (E C D : ℕ → StarSubalgebra ℂ A) (P : Q A) (X : Set (Q A)) (z₁ z₂ F G : Q A) :
    Prop where
  sa₁ : IsSA z₁
  sa₂ : IsSA z₂
  idem₁ : z₁ * z₁ = z₁
  idem₂ : z₂ * z₂ = z₂
  left₁ : P * z₁ = z₁
  right₁ : z₁ * P = z₁
  memC₁ : z₁ ∈ asympRing C
  memC₂ : z₂ ∈ asympRing C
  memD₁ : P - z₁ ∈ asympRing D
  memD₂ : P - z₂ ∈ asympRing D
  memE : z₁ - z₂ ∈ asympRing E
  memF : F ∈ asympRing E
  lift : ∃ c : BSeq A, (∀ n, IsSelfAdjoint (c.1 n)) ∧ (∀ n, ‖c.1 n‖ ≤ 1) ∧ cls c = G
  GF : (z₁ - z₂) * F * (z₁ - z₂) + z₂ = G
  G₁ : G * z₁ = G
  G₁' : z₁ * G = G
  G₂ : G * z₂ = z₂
  G₂' : z₂ * G = z₂
  comm : ∀ x ∈ X, G * G * x = x * (G * G)
  C_mem : ∀ x ∈ X, G * G * x ∈ asympRing C
  D_mem : ∀ x ∈ X, (P - G * G) * x ∈ asympRing D
  E_mem : ∀ x ∈ X, G * G * (P - G * G) * x ∈ asympRing E

namespace Split

variable {E C D : ℕ → StarSubalgebra ℂ A} {P z₁ z₂ F G : Q A} {X : Set (Q A)}

theorem mul₁₂ (S : Split E C D P X z₁ z₂ F G) : z₁ * z₂ = z₂ := by
  rw [← S.G₂, ← mul_assoc, S.G₁']

theorem mul₂₁ (S : Split E C D P X z₁ z₂ F G) : z₂ * z₁ = z₂ := by
  rw [← S.G₂', mul_assoc, S.G₁]

theorem left₂ (S : Split E C D P X z₁ z₂ F G) : P * z₂ = z₂ := by
  rw [← S.mul₁₂, ← mul_assoc, S.left₁]

theorem right₂ (S : Split E C D P X z₁ z₂ F G) : z₂ * P = z₂ := by
  rw [← S.mul₂₁, mul_assoc, S.right₁]

theorem PG (S : Split E C D P X z₁ z₂ F G) : P * (G * G) = G * G := by
  rw [← mul_assoc, ← S.G₁', ← mul_assoc P, S.left₁]

theorem GP (S : Split E C D P X z₁ z₂ F G) : G * G * P = G * G := by
  rw [mul_assoc, ← S.G₁, mul_assoc G z₁ P, S.right₁]

theorem GG₁ (S : Split E C D P X z₁ z₂ F G) : G * G * z₁ = G * G := by rw [mul_assoc, S.G₁]
theorem GG₁' (S : Split E C D P X z₁ z₂ F G) : z₁ * (G * G) = G * G := by rw [← mul_assoc, S.G₁']
theorem GG₂ (S : Split E C D P X z₁ z₂ F G) : G * G * z₂ = z₂ := by rw [mul_assoc, S.G₂, S.G₂]
theorem GG₂' (S : Split E C D P X z₁ z₂ F G) : z₂ * (G * G) = z₂ := by
  rw [← mul_assoc, S.G₂', S.G₂']

theorem idemD (S : Split E C D P X z₁ z₂ F G) (hP : P * P = P) :
    (P - z₂) * (P - z₂) = P - z₂ := by
  rw [sub_mul, mul_sub, mul_sub, hP, S.left₂, S.right₂, S.idem₂]; abel

theorem idemE (S : Split E C D P X z₁ z₂ F G) : (z₁ - z₂) * (z₁ - z₂) = z₁ - z₂ := by
  rw [sub_mul, mul_sub, mul_sub, S.mul₁₂, S.mul₂₁, S.idem₁, S.idem₂]; abel

theorem compC (S : Split E C D P X z₁ z₂ F G) {q l : Q A} (hq : (z₁ - z₂) * q * (z₁ - z₂) = q)
    (hl : ∀ x, l * x = x * l) : z₁ * (q + l * z₂) * z₁ = q + l * z₂ := by
  have h : z₁ * q * z₁ = q := by
    calc _ = z₁ * (z₁ - z₂) * q * ((z₁ - z₂) * z₁) := by
          nth_rewrite 1 [← hq]; simp only [mul_assoc]
      _ = _ := by rw [mul_sub, sub_mul z₁ z₂ z₁, S.idem₁, S.mul₁₂, S.mul₂₁, hq]
  rw [mul_add, add_mul, h, ← mul_assoc z₁, ← hl, mul_assoc _ z₁, S.mul₁₂, mul_assoc, S.mul₂₁]

theorem compD (S : Split E C D P X z₁ z₂ F G) (hP : P * P = P) {q m : Q A}
    (hq : (z₁ - z₂) * q * (z₁ - z₂) = q) (hm : ∀ x, m * x = x * m) :
    (P - z₂) * (q + m * (P - z₁)) * (P - z₂) = q + m * (P - z₁) := by
  have e1 : (P - z₂) * (z₁ - z₂) = z₁ - z₂ := by
    rw [sub_mul, mul_sub, mul_sub, S.left₁, S.left₂, S.mul₂₁, S.idem₂, sub_self, sub_zero]
  have e2 : (z₁ - z₂) * (P - z₂) = z₁ - z₂ := by
    rw [sub_mul, mul_sub, mul_sub, S.right₁, S.right₂, S.mul₁₂, S.idem₂, sub_self, sub_zero]
  have h : (P - z₂) * q * (P - z₂) = q := by
    calc _ = (P - z₂) * (z₁ - z₂) * q * ((z₁ - z₂) * (P - z₂)) := by
          nth_rewrite 1 [← hq]; simp only [mul_assoc]
      _ = _ := by rw [e1, e2, hq]
  have e3 : (P - z₂) * (P - z₁) = P - z₁ := by
    rw [sub_mul, mul_sub, mul_sub, hP, S.left₁, S.right₂, S.mul₂₁, sub_self, sub_zero]
  have e4 : (P - z₁) * (P - z₂) = P - z₁ := by
    rw [sub_mul, mul_sub, mul_sub, hP, S.left₂, S.right₁, S.mul₁₂]; abel
  rw [mul_add, add_mul, h, ← mul_assoc (P - z₂), ← hm, mul_assoc _ (P - z₂), e3, mul_assoc, e4]

theorem comm' (S : Split E C D P X z₁ z₂ F G) {x : Q A} (hx : x ∈ X) (h : P * x = x ∧ x * P = x) :
    (P - G * G) * x = x * (P - G * G) := by
  rw [sub_mul, mul_sub, h.1, h.2, S.comm x hx]

theorem fixC (S : Split E C D P X z₁ z₂ F G) {x : Q A} (hx : x ∈ X) :
    z₁ * (G * G * x) * z₁ = G * G * x := by
  rw [← mul_assoc, S.GG₁', S.comm x hx, mul_assoc, S.GG₁]

theorem fixD (S : Split E C D P X z₁ z₂ F G) (hP : P * P = P) {x : Q A} (hx : x ∈ X)
    (h : P * x = x ∧ x * P = x) :
    (P - z₂) * ((P - G * G) * x) * (P - z₂) = (P - G * G) * x := by
  have e1 : (P - z₂) * (P - G * G) = P - G * G := by
    rw [sub_mul, mul_sub, mul_sub, hP, S.PG, S.right₂, S.GG₂', sub_self, sub_zero]
  have e2 : (P - G * G) * (P - z₂) = P - G * G := by
    rw [sub_mul, mul_sub, mul_sub, hP, S.left₂, S.GP, S.GG₂]; abel
  rw [← mul_assoc, e1, S.comm' hx h, mul_assoc, e2]

theorem fixE (S : Split E C D P X z₁ z₂ F G) {x : Q A} (hx : x ∈ X) (h : P * x = x ∧ x * P = x) :
    (z₁ - z₂) * (G * G * (P - G * G) * x) * (z₁ - z₂) = G * G * (P - G * G) * x := by
  have h0 : z₂ * (P - G * G) = 0 := by rw [mul_sub, S.right₂, S.GG₂', sub_self]
  have h1 : (P - G * G) * z₂ = 0 := by rw [sub_mul, S.left₂, S.GG₂, sub_self]
  have h2 : (P - G * G) * z₁ = z₁ - G * G := by rw [sub_mul, S.left₁, S.GG₁]
  have e1 : (z₁ - z₂) * (G * G * (P - G * G)) = G * G * (P - G * G) := by
    rw [← mul_assoc, sub_mul, S.GG₁', S.GG₂', sub_mul, h0, sub_zero]
  have e2 : G * G * (P - G * G) * (z₁ - z₂) = G * G * (P - G * G) := by
    rw [mul_assoc, mul_sub _ z₁ z₂, h1, h2, sub_zero, mul_sub, mul_sub, S.GG₁, S.GP]
  have e3 : G * G * (P - G * G) * x = x * (G * G * (P - G * G)) := by
    rw [mul_assoc, S.comm' hx h, ← mul_assoc, S.comm x hx, mul_assoc]
  rw [← mul_assoc, e1, e3, mul_assoc, e2]

end Split

theorem exists_split {E C D : ℕ → StarSubalgebra ℂ A} (hE : ∀ n, FiniteDimensional ℂ (E n))
    (hEC : asympRing E ≤ asympRing C) (hED : asympRing E ≤ asympRing D) (h : SA A)
    (hhE : ∀ n, h.val n ∈ E n) {p : A} (hp : IsStarProjection p) {X : Set (Q A)}
    (hcomm : ∀ x ∈ X, cls h.seq * x = x * cls h.seq)
    (hXC : ∀ x ∈ X, cls h.seq * x ∈ asympRing C)
    (hXD : ∀ x ∈ X, (1 - cls h.seq) * x ∈ asympRing D)
    (hXE : ∀ x ∈ X, cls h.seq * (1 - cls h.seq) * x ∈ asympRing E)
    (hPX : cls (const p) ∈ X) (hPx : ∀ x ∈ X, cls (const p) * x = x ∧ x * cls (const p) = x) :
    ∃ z₁ z₂ F G, Split E C D (cls (const p)) X z₁ z₂ F G := by
  set H := cls h.seq with hH
  set P := cls (const p) with hP
  have hPP : P * P = P := (hPx P hPX).1
  have hcl := fun n => isClosed_of_finiteDimensional (E n)
  -- the compression of `h`
  have np : ‖p‖ ≤ 1 := hp.norm_le
  let k : SA A := ⟨fun n => p * h.val n * p, fun n => by
      rw [isSelfAdjoint_iff, star_mul, star_mul, hp.isSelfAdjoint.star_eq, (h.sa n).star_eq,
        mul_assoc],
    fun n => norm_mul_le_one (norm_mul_le_one np (h.le n)) np⟩
  have hK : cls k.seq = P * H * P := by
    rw [hP, hH, ← map_mul, ← map_mul]; rfl
  have hHP : H * P = P * H := hcomm P hPX
  have hKP : cls k.seq * P = P * H := by rw [hK, mul_assoc, hPP, mul_assoc, hHP, ← mul_assoc, hPP]
  have hhom : ∀ f, h.hom f ∈ asympRing E := fun f => h.hom_mem hcl hhE f
  have hhx : ∀ f, ∀ x ∈ X, h.hom f * x = x * h.hom f := fun f x hx =>
    SA.intertwine h h (hcomm x hx) f
  have hk1 : ∀ f, k.hom f * P = h.hom f * P := fun f => by
    rw [SA.intertwine k h hKP f, hhx f P hPX]
  have hk2 : ∀ f : C(ℝ, ℝ), f 0 = 0 → k.hom f * P = k.hom f := fun f hf => by
    have := k.hom_mul_eq_zero (x := 1 - P) (by rw [mul_sub, mul_one, hK, mul_assoc _ P P, hPP,
      sub_self]) hf
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  have hk3 : ∀ f : C(ℝ, ℝ), f 0 = 0 → P * k.hom f = k.hom f := fun f hf => by
    have := k.mul_hom_eq_zero (x := 1 - P) (by rw [sub_mul, one_mul, hK, ← mul_assoc, ← mul_assoc,
      hPP, sub_self]) hf
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  have hk : ∀ f : C(ℝ, ℝ), f 0 = 0 → k.hom f = h.hom f * P := fun f hf => by
    rw [← hk1, hk2 f hf]
  -- memberships
  have mC : ∀ f : C(ℝ, ℝ), ∀ a > 0, (∀ t ≤ a, f t = 0) → ∀ x ∈ X, h.hom f * x ∈ asympRing C := by
    intro f a ha hf x hx
    obtain ⟨g, hg, -⟩ := exists_factor_left ha hf
    rw [hg, map_mul, SA.hom_id, mul_assoc]
    exact mul_mem (hEC (hhom g)) (hXC x hx)
  have mD : ∀ f : C(ℝ, ℝ), ∀ b < 1, (∀ t, b ≤ t → f t = 0) → ∀ x ∈ X,
      h.hom f * x ∈ asympRing D := by
    intro f b hb hf x hx
    obtain ⟨g, hg⟩ := exists_factor_right hb hf
    rw [hg, map_mul, map_sub, map_one, SA.hom_id, mul_assoc]
    exact mul_mem (hED (hhom g)) (hXD x hx)
  have mE : ∀ f : C(ℝ, ℝ), ∀ a > 0, ∀ b < 1, (∀ t ≤ a, f t = 0) → (∀ t, b ≤ t → f t = 0) →
      ∀ x ∈ X, h.hom f * x ∈ asympRing E := by
    intro f a ha b hb hf hf' x hx
    obtain ⟨g, hg, hg0⟩ := exists_factor_left ha hf
    obtain ⟨g', hg'⟩ := exists_factor_right hb fun t ht => hg0 t (hf' t ht)
    have e : f = g' * (ContinuousMap.id ℝ * (1 - ContinuousMap.id ℝ)) := by
      rw [hg, hg']; ring
    rw [e, map_mul, map_mul, map_sub, map_one, SA.hom_id, mul_assoc]
    exact mul_mem (hhom g') (hXE x hx)
  -- the cuts
  have cut : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ y ∈ asympRing E, IsSA y ∧
      (∃ j, y = j * k.hom (fT a b) ∧ y = k.hom (fT a b) * j) ∧
      (y + k.hom (fR a b)) * (y + k.hom (fR a b)) = y + k.hom (fR a b) := by
    intro a b ha hab hb
    refine exists_cut k hE a b ?_ ?_
    · have h1 : k.hom (fCo a b - 1) ∈ asympRing E := by
        rw [hk _ (by change fCo a b 0 - 1 = 0; rw [fCo_of_le hab ha.le, sub_self])]
        exact mE _ a ha b hb (fun t ht => by change fCo a b t - 1 = 0; rw [fCo_of_le hab ht, sub_self])
          (fun t ht => by change fCo a b t - 1 = 0; rw [fCo_of_ge hab ht, sub_self]) P hPX
      rw [map_sub, map_one] at h1
      simpa using add_mem h1 (one_mem (asympRing E))
    · rw [hk _ (fSi_of_le hab ha.le)]
      exact mE _ a ha b hb (fun t ht => fSi_of_le hab ht) (fun t ht => fSi_of_ge hab ht) P hPX
  have w1 : (1 / 5 : ℝ) < 2 / 5 := by norm_num
  have w2 : (3 / 5 : ℝ) < 4 / 5 := by norm_num
  have w3 : (2 / 5 : ℝ) < 3 / 5 := by norm_num
  obtain ⟨y₁, hy₁E, hy₁sa, ⟨j₁, hj₁, hj₁'⟩, hz₁⟩ := cut (1 / 5) (2 / 5) (by norm_num) w1 (by norm_num)
  obtain ⟨y₂, hy₂E, hy₂sa, ⟨j₂, hj₂, hj₂'⟩, hz₂⟩ := cut (3 / 5) (4 / 5) (by norm_num) w2 (by norm_num)
  set T₁ := fT (1 / 5) (2 / 5)
  set T₂ := fT (3 / 5) (4 / 5)
  set R₁ := fR (1 / 5) (2 / 5)
  set R₂ := fR (3 / 5) (4 / 5)
  let g : C(ℝ, ℝ) := ramp (2 / 5) (3 / 5)
  have g0 : ∀ t ≤ (2 / 5 : ℝ), g t = 0 := fun t ht => ramp_of_le w3 ht
  have g1 : ∀ t, (3 / 5 : ℝ) ≤ t → g t = 1 := fun t ht => ramp_of_ge w3 ht
  have e1 : g * T₁ = 0 := by
    ext t
    change g t * T₁ t = 0
    rcases le_total t (2 / 5) with ht | ht
    · rw [g0 t ht, zero_mul]
    · rw [show T₁ t = 0 from fT_of_ge w1 ht, mul_zero]
  have e2 : g * R₁ = g := by
    ext t
    change g t * R₁ t = g t
    rcases le_total t (2 / 5) with ht | ht
    · rw [g0 t ht, zero_mul]
    · rw [show R₁ t = 1 from fR_of_ge w1 ht, mul_one]
  have e3 : g * T₂ = T₂ := by
    ext t
    change g t * T₂ t = T₂ t
    rcases le_total t (3 / 5) with ht | ht
    · rw [show T₂ t = 0 from fT_of_le w2 ht, mul_zero]
    · rw [g1 t ht, one_mul]
  have e4 : g * R₂ = R₂ := by
    ext t
    change g t * R₂ t = R₂ t
    rcases le_total t (3 / 5) with ht | ht
    · rw [show R₂ t = 0 from fR_of_le w2 ht, mul_zero]
    · rw [g1 t ht, one_mul]
  set z₁ := y₁ + k.hom R₁ with hz₁d
  set z₂ := y₂ + k.hom R₂ with hz₂d
  set G := k.hom g with hG
  have G₁ : G * z₁ = G := by
    rw [hz₁d, mul_add, hj₁', ← mul_assoc, hG, ← map_mul, ← map_mul, e1, e2, map_zero, zero_mul,
      zero_add]
  have G₁' : z₁ * G = G := by
    rw [hz₁d, add_mul, hj₁, mul_assoc, hG, ← map_mul, ← map_mul, mul_comm T₁, mul_comm R₁, e1, e2,
      map_zero, mul_zero, zero_add]
  have G₂ : G * z₂ = z₂ := by
    rw [hz₂d, mul_add, hj₂', ← mul_assoc, hG, ← map_mul, ← map_mul, e3, e4]
  have G₂' : z₂ * G = z₂ := by
    rw [hz₂d, add_mul, hj₂, mul_assoc, hG, ← map_mul, ← map_mul, mul_comm T₂, mul_comm R₂, e3, e4]
  have z12 : z₁ * z₂ = z₂ := by rw [← G₂, ← mul_assoc, G₁']
  have z21 : z₂ * z₁ = z₂ := by rw [← G₂', mul_assoc, G₁]
  have T₁0 : T₁ 0 = 0 := fT_of_le w1 (by norm_num)
  have R₁0 : R₁ 0 = 0 := fR_of_le w1 (by norm_num)
  have R₂0 : R₂ 0 = 0 := fR_of_le w2 (by norm_num)
  have hPz₁ : P * z₁ = z₁ := by
    rw [hz₁d, mul_add, hk3 _ R₁0, hj₁', ← mul_assoc, hk3 _ T₁0]
  have hz₁P : z₁ * P = z₁ := by
    rw [hz₁d, add_mul, hk2 _ R₁0, hj₁, mul_assoc, hk2 _ T₁0]
  have hPz₂ : P * z₂ = z₂ := by rw [← z12, ← mul_assoc, hPz₁]
  have hz₂P : z₂ * P = z₂ := by rw [← z21, mul_assoc, hz₁P]
  have hg00 : (g * g) 0 = 0 := by change g 0 * g 0 = 0; rw [g0 0 (by norm_num), zero_mul]
  have hGG : ∀ x ∈ X, G * G * x = h.hom (g * g) * x := fun x hx => by
    rw [hG, ← map_mul, hk _ hg00, mul_assoc, (hPx x hx).1]
  have hPGG : ∀ x ∈ X, (P - G * G) * x = h.hom (1 - g * g) * x := fun x hx => by
    rw [sub_mul, hGG x hx, (hPx x hx).1, map_sub, map_one, sub_mul, one_mul]
  have memD : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∀ y ∈ asympRing E,
      P - (y + k.hom (fR a b)) ∈ asympRing D := by
    intro a b ha hab hb y hy
    have e : P - (y + k.hom (fR a b)) = h.hom (1 - fR a b) * P - y := by
      rw [hk _ (fR_of_le hab ha.le), map_sub, map_one, sub_mul, one_mul]; abel
    rw [e]
    exact sub_mem (mD _ b hb (fun t ht => by
      change 1 - fR a b t = 0; rw [fR_of_ge hab ht, sub_self]) P hPX) (hED hy)
  have memC : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∀ y ∈ asympRing E,
      y + k.hom (fR a b) ∈ asympRing C := by
    intro a b ha hab hb y hy
    rw [hk _ (fR_of_le hab ha.le)]
    exact add_mem (hEC hy) (mC _ a ha (fun t ht => fR_of_le hab ht) P hPX)
  refine ⟨z₁, z₂, h.hom g, G, ?_⟩
  exact
    { sa₁ := hy₁sa.add (k.isSA _)
      sa₂ := hy₂sa.add (k.isSA _)
      idem₁ := hz₁
      idem₂ := hz₂
      left₁ := hPz₁
      right₁ := hz₁P
      memC₁ := memC _ _ (by norm_num) w1 (by norm_num) y₁ hy₁E
      memC₂ := memC _ _ (by norm_num) w2 (by norm_num) y₂ hy₂E
      memD₁ := memD _ _ (by norm_num) w1 (by norm_num) y₁ hy₁E
      memD₂ := memD _ _ (by norm_num) w2 (by norm_num) y₂ hy₂E
      memE := by
        have e : z₁ - z₂ = y₁ - y₂ + h.hom (R₁ - R₂) * P := by
          rw [hz₁d, hz₂d, hk _ R₁0, hk _ R₂0, map_sub, sub_mul]; abel
        rw [e]
        refine add_mem (sub_mem hy₁E hy₂E) (mE _ (1 / 5) (by norm_num) (4 / 5) (by norm_num)
          (fun t ht => ?_) (fun t ht => ?_) P hPX)
        · change R₁ t - R₂ t = 0
          rw [show R₁ t = 0 from fR_of_le w1 ht, show R₂ t = 0 from fR_of_le w2 (by linarith),
            sub_self]
        · change R₁ t - R₂ t = 0
          rw [show R₁ t = 1 from fR_of_ge w1 (by linarith), show R₂ t = 1 from fR_of_ge w2 ht,
            sub_self]
      memF := hhom g
      lift := ⟨k.fc g, fun n => cfc_predicate g (k.val n), fun n =>
        norm_cfc_le zero_le_one fun t _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
          exact ramp_le_one _ _ _, rfl⟩
      GF := by
        have e : (z₁ - z₂) * h.hom g = (z₁ - z₂) * G := by
          have : (z₁ - z₂) * P = z₁ - z₂ := by rw [sub_mul, hz₁P, hz₂P]
          rw [← this, mul_assoc, mul_assoc, ← hhx g P hPX, ← hk _ (g0 0 (by norm_num)),
            hk3 _ (g0 0 (by norm_num))]
        rw [e, sub_mul, G₁', G₂', sub_mul, mul_sub, mul_sub, G₁, G₂, z21, hz₂]
        abel
      G₁ := G₁
      G₁' := G₁'
      G₂ := G₂
      G₂' := G₂'
      comm := fun x hx => by
        rw [hGG x hx, hhx _ x hx, hG, ← map_mul, hk _ hg00, hhx _ P hPX, ← mul_assoc, (hPx x hx).2]
      C_mem := fun x hx => by
        rw [hGG x hx]
        exact mC _ (2 / 5) (by norm_num) (fun t ht => by
          change g t * g t = 0; rw [g0 t ht, zero_mul]) x hx
      D_mem := fun x hx => by
        rw [hPGG x hx]
        exact mD _ (3 / 5) (by norm_num) (fun t ht => by
          change 1 - g t * g t = 0; rw [g1 t ht]; norm_num) x hx
      E_mem := fun x hx => by
        have e : G * G * (P - G * G) * x = h.hom (g * g * (1 - g * g)) * x := by
          have : (P - G * G) * x = x * h.hom (1 - g * g) := by rw [hPGG x hx, hhx _ x hx]
          rw [mul_assoc, this, ← mul_assoc, hGG x hx, mul_assoc, ← hhx _ x hx, ← mul_assoc,
            ← map_mul]
        rw [e]
        exact mE _ (2 / 5) (by norm_num) (3 / 5) (by norm_num) (fun t ht => by
          change g t * g t * (1 - g t * g t) = 0; rw [g0 t ht]; ring) (fun t ht => by
          change g t * g t * (1 - g t * g t) = 0; rw [g1 t ht]; ring) x hx }

end ComplexityRankCornersImpl.ComplexityRankCorners
