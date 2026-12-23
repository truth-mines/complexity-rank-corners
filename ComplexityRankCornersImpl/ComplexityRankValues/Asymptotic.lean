module

public import ComplexityRankCornersImpl.ComplexityRankValues.Homotopy

/-!
# Families that asymptotically lie in subalgebras

Along a filter we have contractions `h i ∈ A` that asymptotically commute with `A`, and subalgebras
`S i`. We study families of functions `F i : Z → A` that are uniformly close to `S i`, and their
behaviour under multiplication by `1 + h y` and its inverse.
-/

@[expose] public section

open Topology Filter

namespace ComplexityRankCornersImpl.ComplexityRankValues

variable {A 𝓘 Z : Type*} [CStarAlgebra A] {l : Filter 𝓘}

/-- `F i z` is uniformly close to `S i`. -/
def AsIn (l : Filter 𝓘) (S : 𝓘 → NonUnitalStarSubalgebra ℂ A) (F : 𝓘 → Z → A) : Prop :=
  ∀ δ > 0, ∀ᶠ i in l, ∀ z, ∃ c ∈ S i, ‖F i z - c‖ < δ

/-- `F i z` is uniformly small. -/
def Small (l : Filter 𝓘) (F : 𝓘 → Z → A) : Prop := ∀ δ > 0, ∀ᶠ i in l, ∀ z, ‖F i z‖ < δ

/-- `F i z` is uniformly bounded. -/
def Bdd (F : 𝓘 → Z → A) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ i z, ‖F i z‖ ≤ M

variable {S : 𝓘 → NonUnitalStarSubalgebra ℂ A} {F G : 𝓘 → Z → A}

theorem Bdd.mul (hF : Bdd F) (hG : Bdd G) : Bdd fun i z => F i z * G i z := by
  obtain ⟨M, hM, h⟩ := hF
  obtain ⟨N, hN, h'⟩ := hG
  exact ⟨M * N, by positivity, fun i z => (norm_mul_le _ _).trans
    (mul_le_mul (h i z) (h' i z) (norm_nonneg _) hM)⟩

theorem Bdd.add (hF : Bdd F) (hG : Bdd G) : Bdd fun i z => F i z + G i z := by
  obtain ⟨M, hM, h⟩ := hF
  obtain ⟨N, hN, h'⟩ := hG
  exact ⟨M + N, by positivity, fun i z => (norm_add_le _ _).trans (add_le_add (h i z) (h' i z))⟩

theorem Bdd.neg (hF : Bdd F) : Bdd fun i z => -F i z := by
  obtain ⟨M, hM, h⟩ := hF
  exact ⟨M, hM, fun i z => by simpa using h i z⟩

theorem Bdd.const [TopologicalSpace Z] [CompactSpace Z] (x : C(Z, A)) :
    Bdd (𝓘 := 𝓘) fun _ z => x z :=
  ⟨‖x‖, norm_nonneg _, fun _ z => x.norm_coe_le_norm z⟩

theorem Small.mul_right (hF : Small l F) (hG : Bdd G) : Small l fun i z => F i z * G i z := by
  obtain ⟨M, hM, h⟩ := hG
  intro δ hδ
  filter_upwards [hF (δ / (M + 1)) (by positivity)] with i hi z
  calc ‖F i z * G i z‖ ≤ ‖F i z‖ * ‖G i z‖ := norm_mul_le _ _
    _ ≤ ‖F i z‖ * (M + 1) := by gcongr; exact (h i z).trans (by linarith)
    _ < δ / (M + 1) * (M + 1) := by gcongr; exact hi z
    _ = δ := by field_simp

theorem Small.mul_left (hF : Small l F) (hG : Bdd G) : Small l fun i z => G i z * F i z := by
  obtain ⟨M, hM, h⟩ := hG
  intro δ hδ
  filter_upwards [hF (δ / (M + 1)) (by positivity)] with i hi z
  calc ‖G i z * F i z‖ ≤ ‖G i z‖ * ‖F i z‖ := norm_mul_le _ _
    _ ≤ (M + 1) * ‖F i z‖ := by gcongr; exact (h i z).trans (by linarith)
    _ < (M + 1) * (δ / (M + 1)) := by gcongr; exact hi z
    _ = δ := by field_simp

theorem AsIn.of_sub_small (hF : AsIn l S F) (h : Small l fun i z => G i z - F i z) :
    AsIn l S G := by
  intro δ hδ
  filter_upwards [hF (δ / 2) (half_pos hδ), h (δ / 2) (half_pos hδ)] with i h1 h2 z
  obtain ⟨c, hc, hcz⟩ := h1 z
  refine ⟨c, hc, ?_⟩
  have : G i z - c = (G i z - F i z) + (F i z - c) := by abel
  rw [this]
  exact (norm_add_le _ _).trans_lt (by linarith [h2 z])

theorem AsIn.add (hF : AsIn l S F) (hG : AsIn l S G) : AsIn l S fun i z => F i z + G i z := by
  intro δ hδ
  filter_upwards [hF (δ / 2) (half_pos hδ), hG (δ / 2) (half_pos hδ)] with i h1 h2 z
  obtain ⟨c, hc, hcz⟩ := h1 z
  obtain ⟨d, hd, hdz⟩ := h2 z
  refine ⟨c + d, add_mem hc hd, ?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem AsIn.neg (hF : AsIn l S F) : AsIn l S fun i z => -F i z := by
  intro δ hδ
  filter_upwards [hF δ hδ] with i h1 z
  obtain ⟨c, hc, hcz⟩ := h1 z
  exact ⟨-c, neg_mem hc, by rwa [neg_sub_neg, norm_sub_rev]⟩

theorem AsIn.mul (hF : AsIn l S F) (hG : AsIn l S G) (bF : Bdd F) (bG : Bdd G) :
    AsIn l S fun i z => F i z * G i z := by
  obtain ⟨M, hM, hMF⟩ := bF
  obtain ⟨N, hN, hNG⟩ := bG
  intro δ hδ
  let η : ℝ := min 1 (δ / (M + N + 2))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η * (M + N + 2) ≤ δ := by
    calc η * (M + N + 2) ≤ δ / (M + N + 2) * (M + N + 2) := by gcongr; exact min_le_right _ _
      _ = δ := by field_simp
  filter_upwards [hF η hη, hG η hη] with i h1 h2 z
  obtain ⟨c, hc, hcz⟩ := h1 z
  obtain ⟨d, hd, hdz⟩ := h2 z
  refine ⟨c * d, mul_mem hc hd, ?_⟩
  have hd' : ‖d‖ ≤ N + 1 := by
    have : d = G i z - (G i z - d) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (hNG i z) (hdz.le.trans (min_le_left _ _)))
  have : F i z * G i z - c * d = F i z * (G i z - d) + (F i z - c) * d := by noncomm_ring
  rw [this]
  calc _ ≤ ‖F i z‖ * ‖G i z - d‖ + ‖F i z - c‖ * ‖d‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ M * η + η * (N + 1) := by gcongr; exact hMF i z
    _ < η * (M + N + 2) := by linarith
    _ ≤ δ := hη1

theorem AsIn.of_approx (h : ∀ δ > 0, ∃ G : 𝓘 → Z → A, AsIn l S G ∧ ∀ i z, ‖F i z - G i z‖ ≤ δ) :
    AsIn l S F := by
  intro δ hδ
  obtain ⟨G, hG, hFG⟩ := h (δ / 2) (half_pos hδ)
  filter_upwards [hG (δ / 2) (half_pos hδ)] with i h1 z
  obtain ⟨c, hc, hcz⟩ := h1 z
  refine ⟨c, hc, ?_⟩
  have : F i z - c = (F i z - G i z) + (G i z - c) := by abel
  rw [this]
  exact (norm_add_le _ _).trans_lt (by linarith [hFG i z])

variable [TopologicalSpace Z] [CompactSpace Z]

/-- Pointwise statements extend to continuous functions on compact spaces. -/
theorem AsIn.of_pointwise {T : 𝓘 → A → A} {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ i a b, ‖T i a - T i b‖ ≤ M * ‖a - b‖)
    (h : ∀ a : A, ∀ δ > 0, ∀ᶠ i in l, ∃ c ∈ S i, ‖T i a - c‖ < δ) (x : C(Z, A)) :
    AsIn l S fun i z => T i (x z) := by
  intro δ hδ
  have hη : 0 < δ / (2 * (M + 1)) := by positivity
  obtain ⟨X, hX⟩ := exists_net x hη
  have : ∀ᶠ i in l, ∀ a ∈ X, ∃ c ∈ S i, ‖T i a - c‖ < δ / 2 :=
    (eventually_all_finset X).2 fun a _ => h a _ (half_pos hδ)
  filter_upwards [this] with i hi z
  obtain ⟨a, ha, hza⟩ := hX z
  obtain ⟨c, hc, hac⟩ := hi a ha
  refine ⟨c, hc, ?_⟩
  have e : T i (x z) - c = (T i (x z) - T i a) + (T i a - c) := by abel
  rw [e]
  have h1 : ‖T i (x z) - T i a‖ ≤ δ / 2 := by
    calc _ ≤ M * ‖x z - a‖ := hT i _ _
      _ ≤ (M + 1) * (δ / (2 * (M + 1))) := by gcongr; linarith
      _ = δ / 2 := by field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The data of a decomposition along a filter, for one of the three subalgebras. The family
`g i` is `h i`, `1 - h i` or `h i (1 - h i)`. -/
structure Asym (l : Filter 𝓘) (h : 𝓘 → A) (S : 𝓘 → NonUnitalStarSubalgebra ℂ A) (g : 𝓘 → A) :
    Prop where
  norm_le : ∀ i, ‖h i‖ ≤ 1
  comm : ∀ a : A, ∀ δ > 0, ∀ᶠ i in l, ‖h i * a - a * h i‖ < δ
  bdd : ∀ i, ‖g i‖ ≤ 2
  gen : ∀ a : A, ∀ δ > 0, ∀ᶠ i in l, ∃ c ∈ S i, ‖g i * a - c‖ < δ
  gcomm' : ∀ a : A, ∀ δ > 0, ∀ᶠ i in l, ‖g i * a - a * g i‖ < δ
  mul : ∀ (Z : Type) (F : 𝓘 → Z → A), Bdd F → AsIn l S F → AsIn l S fun i z => h i * F i z

/-- `x F` is asymptotically in `S` for all functions `x`. -/
def Abs (l : Filter 𝓘) (S : 𝓘 → NonUnitalStarSubalgebra ℂ A) (F : 𝓘 → Z → A) : Prop :=
  Bdd F ∧ ∀ x : C(Z, A), AsIn l S fun i z => x z * F i z

theorem small_comm {h : 𝓘 → A} {M : ℝ} (hM : 0 ≤ M) (hh : ∀ i, ‖h i‖ ≤ M)
    (hc : ∀ a : A, ∀ δ > 0, ∀ᶠ i in l, ‖h i * a - a * h i‖ < δ) (x : C(Z, A)) :
    Small l fun i z => h i * x z - x z * h i := by
  have := AsIn.of_pointwise (l := l) (S := fun _ => ⊥) (T := fun i a => h i * a - a * h i)
    (M := 2 * M) (by positivity) (fun i a b => ?_) (fun a δ hδ => ?_) x
  · intro δ hδ
    filter_upwards [this δ hδ] with i hi z
    obtain ⟨c, hc, hcz⟩ := hi z
    rw [NonUnitalStarAlgebra.mem_bot] at hc
    simpa [hc] using hcz
  · have e : h i * a - a * h i - (h i * b - b * h i) = h i * (a - b) - (a - b) * h i := by
      noncomm_ring
    rw [e]
    calc _ ≤ ‖h i‖ * ‖a - b‖ + ‖a - b‖ * ‖h i‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * ‖a - b‖ + ‖a - b‖ * M := by gcongr <;> exact hh i
      _ = _ := by ring
  · filter_upwards [hc a δ hδ] with i hi
    exact ⟨0, zero_mem _, by simpa using hi⟩

omit [CompactSpace Z] in
theorem Abs.asIn (hF : Abs l S F) : AsIn l S F := by simpa using hF.2 1

omit [CompactSpace Z] in
theorem Abs.add (hF : Abs l S F) (hG : Abs l S G) : Abs l S fun i z => F i z + G i z :=
  ⟨hF.1.add hG.1, fun x => by simpa only [mul_add] using (hF.2 x).add (hG.2 x)⟩

omit [CompactSpace Z] in
theorem Abs.neg (hF : Abs l S F) : Abs l S fun i z => -F i z :=
  ⟨hF.1.neg, fun x => by simpa only [mul_neg] using (hF.2 x).neg⟩

theorem Abs.const_mul (y : C(Z, A)) (hF : Abs l S F) : Abs l S fun i z => y z * F i z :=
  ⟨(Bdd.const y).mul hF.1, fun x => by
    simpa only [ContinuousMap.mul_apply, mul_assoc] using hF.2 (x * y)⟩

theorem Abs.of_sub_small (hF : Abs l S F) (hG : Bdd G) (h : Small l fun i z => G i z - F i z) :
    Abs l S G :=
  ⟨hG, fun x => (hF.2 x).of_sub_small
    (by simpa only [mul_sub] using h.mul_left (Bdd.const (𝓘 := 𝓘) x))⟩

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {F G : 𝓘 → Z → A} {h g : 𝓘 → A}

omit [TopologicalSpace Z] [CompactSpace Z] in
theorem Asym.bdd_h (H : Asym l h S g) : Bdd (Z := Z) fun i _ => h i :=
  ⟨1, zero_le_one, fun i _ => H.norm_le i⟩

theorem Asym.abs_gen (H : Asym l h S g) (y : C(Z, A)) : Abs l S fun i z => g i * y z := by
  have bg : Bdd (Z := Z) fun i _ => g i := ⟨2, zero_le_two, fun i _ => H.bdd i⟩
  refine ⟨bg.mul (Bdd.const y), fun x => ?_⟩
  have h1 : AsIn l S fun i z => g i * (x * y) z :=
    AsIn.of_pointwise (T := fun i a => g i * a) zero_le_two (fun i a b => by
      rw [← mul_sub]
      exact (norm_mul_le _ _).trans (by gcongr; exact H.bdd i)) H.gen (x * y)
  refine h1.of_sub_small ?_
  have h2 := ((small_comm zero_le_two H.bdd H.gcomm' x).mul_right (Bdd.const y))
  intro δ hδ
  filter_upwards [h2 δ hδ] with i hi z
  have e : x z * (g i * y z) - g i * (x * y) z = -((g i * x z - x z * g i) * y z) := by
    rw [ContinuousMap.mul_apply]; noncomm_ring
  rw [e, norm_neg]
  exact hi z

theorem Asym.h_mul (H : Asym l h S g) (hF : Abs l S F) : Abs l S fun i z => h i * F i z := by
  refine ⟨H.bdd_h.mul hF.1, fun x => ?_⟩
  have h1 := H.mul Z _ ((Bdd.const x).mul hF.1) (hF.2 x)
  refine h1.of_sub_small ?_
  have h2 := (small_comm zero_le_one H.norm_le H.comm x).mul_right hF.1
  intro δ hδ
  filter_upwards [h2 δ hδ] with i hi z
  have e : x z * (h i * F i z) - h i * (x z * F i z) = -((h i * x z - x z * h i) * F i z) := by
    noncomm_ring
  rw [e, norm_neg]
  exact hi z

theorem Asym.one_add_mul (H : Asym l h S g) (y : C(Z, A)) (hF : Abs l S F) :
    Abs l S fun i z => (1 + h i * y z) * F i z := by
  simpa only [_root_.one_add_mul, mul_assoc] using hF.add (H.h_mul (hF.const_mul y))

omit [CompactSpace Z] in
theorem norm_h_mul_le (H : Asym l h S g) {y : C(Z, A)} (hy : ∀ z, ‖y z‖ ≤ 1 / 2) (i : 𝓘) (z : Z) :
    ‖h i * y z‖ ≤ 1 / 2 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (H.norm_le i)).trans (hy z))

theorem norm_inverse_one_add_le {a : A} (ha : ‖a‖ ≤ 1 / 2) : ‖Ring.inverse (1 + a)‖ ≤ 2 := by
  have hu := isUnit_one_add (ha.trans_lt (by norm_num))
  set b := Ring.inverse (1 + a) with hb
  have h1 : b = 1 - a * b := by
    have := Ring.mul_inverse_cancel _ hu
    rw [← hb, _root_.one_add_mul] at this
    rw [← this]; abel
  have h1' : ‖(1 : A)‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := (1 : A))
    simp only [star_one, mul_one] at h
    nlinarith [norm_nonneg (1 : A)]
  have h2 : ‖b‖ ≤ 1 + 1 / 2 * ‖b‖ := by
    calc ‖b‖ = ‖1 - a * b‖ := by rw [← h1]
      _ ≤ ‖(1 : A)‖ + ‖a‖ * ‖b‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ _ := by gcongr
  linarith

theorem Asym.inverse_mul (H : Asym l h S g) {y : C(Z, A)} (hy : ∀ z, ‖y z‖ ≤ 1 / 2)
    (hF : Abs l S F) : Abs l S fun i z => Ring.inverse (1 + h i * y z) * F i z := by
  have hinv : ∀ i z, ‖Ring.inverse (1 + h i * y z)‖ ≤ 2 := fun i z =>
    norm_inverse_one_add_le (norm_h_mul_le H hy i z)
  have binv : Bdd fun i z => Ring.inverse (1 + h i * y z) := ⟨2, zero_le_two, hinv⟩
  -- the partial sums of the Neumann series
  let P : ℕ → 𝓘 → Z → A := fun n => Nat.rec (fun i z => F i z)
    (fun _ G i z => F i z + -(h i * (y z * G i z))) n
  have hP : ∀ n, Abs l S (P n) := fun n => by
    induction n with
    | zero => exact hF
    | succ n ih => exact hF.add (H.h_mul (ih.const_mul y)).neg
  obtain ⟨M, hM, hMF⟩ := hF.1
  have herr : ∀ n i z, ‖Ring.inverse (1 + h i * y z) * F i z - P n i z‖ ≤ 3 * M * (1 / 2) ^ n := by
    intro n i z
    set b := Ring.inverse (1 + h i * y z) with hb
    have hu := isUnit_one_add ((norm_h_mul_le H hy i z).trans_lt (by norm_num))
    have h1 : b * F i z = F i z - h i * y z * (b * F i z) := by
      have := Ring.mul_inverse_cancel _ hu
      rw [← hb, _root_.one_add_mul] at this
      have h2 : b = 1 - h i * y z * b := by rw [← this]; abel
      nth_rewrite 1 [h2]
      noncomm_ring
    induction n with
    | zero =>
      change ‖b * F i z - F i z‖ ≤ _
      calc _ ≤ ‖b‖ * ‖F i z‖ + ‖F i z‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ 2 * M + M := by gcongr; exacts [hinv i z, hMF i z, hMF i z]
        _ = _ := by ring
    | succ n ih =>
      have e : b * F i z - P (n + 1) i z = -(h i * y z * (b * F i z - P n i z)) := by
        change b * F i z - (F i z + -(h i * (y z * P n i z))) = _
        nth_rewrite 1 [h1]
        noncomm_ring
      rw [e, norm_neg]
      calc _ ≤ ‖h i * y z‖ * ‖b * F i z - P n i z‖ := norm_mul_le _ _
        _ ≤ 1 / 2 * (3 * M * (1 / 2) ^ n) := by gcongr; exact norm_h_mul_le H hy i z
        _ = _ := by ring
  refine ⟨binv.mul hF.1, fun x => AsIn.of_approx fun δ hδ => ?_⟩
  have hlim : Tendsto (fun n : ℕ => ‖x‖ * (3 * M * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (3 * M)).const_mul ‖x‖
    simpa using this
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const hδ).exists
  refine ⟨_, (hP n).2 x, fun i z => ?_⟩
  rw [← mul_sub]
  calc _ ≤ ‖x z‖ * ‖Ring.inverse (1 + h i * y z) * F i z - P n i z‖ := norm_mul_le _ _
    _ ≤ ‖x‖ * (3 * M * (1 / 2) ^ n) := by
        gcongr
        exacts [x.norm_coe_le_norm z, herr n i z]
    _ ≤ δ := hn

end ComplexityRankCornersImpl.ComplexityRankValues
