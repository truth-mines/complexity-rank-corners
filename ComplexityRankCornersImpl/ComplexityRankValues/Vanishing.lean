module

public import ComplexityRankCornersImpl.ComplexityRankValues.Base
public import ComplexityRankCornersImpl.ComplexityRankValues.Lift
public import ComplexityRankCornersImpl.ComplexityRankValues.MayerVietoris
public import ComplexityRankCornersImpl.ComplexityRankValues.Transfer

/-!
# Algebras of finite complexity rank have the vanishing property

Quotients do not increase the complexity rank. With the steps for decompositions and for quotients,
this gives the vanishing property, for a finite index set that depends on `n`, for all algebras of
complexity rank at most `n`.
-/

@[expose] public section

namespace ComplexityRankCornersImpl.ComplexityRankValues

universe u

/-- A homomorphism descends to an injective homomorphism of the quotient by its kernel. -/
theorem exists_descend {C C' B : Type*} [CStarAlgebra C] [CStarAlgebra C'] [CStarAlgebra B]
    (q : C →⋆ₐ[ℂ] C') (hq : Function.Surjective q) (f : C →⋆ₙₐ[ℂ] B)
    (hker : ∀ c, q c = 0 ↔ f c = 0) :
    ∃ g : C' →⋆ₙₐ[ℂ] B, Function.Injective g ∧ ∀ c, g (q c) = f c := by
  have hwd : ∀ c d, q c = q d → f c = f d := fun c d h => by
    rw [← sub_eq_zero, ← map_sub, ← hker, map_sub, h, sub_self]
  let s := Function.surjInv hq
  have hs : ∀ c', q (s c') = c' := Function.surjInv_eq hq
  have hg : ∀ c, f (s (q c)) = f c := fun c => hwd _ _ (hs _)
  let g : C' →⋆ₙₐ[ℂ] B :=
    { toFun := fun c' => f (s c')
      map_smul' := fun a x => by
        rw [MonoidHom.id_apply, ← map_smul]; exact hwd _ _ (by rw [hs, map_smul, hs])
      map_zero' := by rw [← map_zero q, hg, map_zero]
      map_add' := fun x y => by rw [← map_add]; exact hwd _ _ (by rw [hs, map_add, hs, hs])
      map_mul' := fun x y => by rw [← map_mul]; exact hwd _ _ (by rw [hs, map_mul, hs, hs])
      map_star' := fun x => by rw [← map_star]; exact hwd _ _ (by rw [hs, map_star, hs]) }
  refine ⟨g, (injective_iff_map_eq_zero g).2 fun x hx => ?_, hg⟩
  have : f (s x) = 0 := hx
  rw [← hs x]
  exact (hker _).2 this

/-- The quotient of a subalgebra of `A` as a subalgebra of a quotient of `A`. -/
theorem exists_quotient_sub {𝒞 : AlgClass.{u}}
    (h𝒞 : ∀ (C C' : Type u) [CStarAlgebra C] [CStarAlgebra C'] (q : C →⋆ₐ[ℂ] C'),
      Function.Surjective q → 𝒞 C → 𝒞 C')
    {A B C : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C] (π : A →⋆ₐ[ℂ] B)
    (i : C →⋆ₙₐ[ℂ] A) (hC : 𝒞 C) :
    ∃ (C' : Type u) (_ : CStarAlgebra C') (q : C →⋆ₐ[ℂ] C') (i' : C' →⋆ₙₐ[ℂ] B),
      𝒞 C' ∧ Function.Surjective q ∧ Function.Injective i' ∧ ∀ c, i' (q c) = π (i c) := by
  let f : C →⋆ₙₐ[ℂ] B := (NonUnitalStarAlgHom.ofClass π : A →⋆ₙₐ[ℂ] B).comp i
  obtain ⟨C', _, q, hq, hker, -⟩ := exists_quotient (isCIdeal_bot.pull (i := f))
  obtain ⟨i', hi', hc⟩ := exists_descend q hq f fun c => by
    rw [hker, mem_pull, NonUnitalStarAlgebra.mem_bot]
  exact ⟨C', _, q, i', h𝒞 C C' q hq hC, hq, hi', hc⟩

theorem exists_ball_lift {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {π : A →⋆ₐ[ℂ] B}
    (hπ : Function.Surjective π) {b : B} (hb : ‖b‖ ≤ 1) : ∃ a, π a = b ∧ ‖a‖ ≤ 1 := by
  obtain ⟨a, rfl⟩ := hπ b
  obtain ⟨a', -, h1, h2⟩ := exists_small_lift (S := (⊤ : NonUnitalStarSubalgebra ℂ A))
    isCIdeal_top.isClosed (a := a) trivial one_pos hb
  exact ⟨a', h1, h2⟩

theorem DecomposesOver.quotient {𝒞 : AlgClass.{u}}
    (h𝒞 : ∀ (C C' : Type u) [CStarAlgebra C] [CStarAlgebra C'] (q : C →⋆ₐ[ℂ] C'),
      Function.Surjective q → 𝒞 C → 𝒞 C')
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (π : A →⋆ₐ[ℂ] B) (hπ : Function.Surjective π)
    (hA : DecomposesOver 𝒞 A) : DecomposesOver 𝒞 B := by
  classical
  intro X ε hε
  let s := Function.surjInv hπ
  have hs : ∀ b, π (s b) = b := Function.surjInv_eq hπ
  obtain ⟨C, D, E, _, _, _, i, j, k, h, ⟨hC, hD, hE⟩, -, ⟨b, hb⟩, hh, hX, hball, hmul⟩ :=
    hA (X.image s) ε hε
  obtain ⟨C', _, p, i', hC', hp, hi', hci⟩ := exists_quotient_sub h𝒞 π i hC
  obtain ⟨D', _, q, j', hD', hq, hj', hcj⟩ := exists_quotient_sub h𝒞 π j hD
  obtain ⟨E', _, r, k', hE', hr, hk', hck⟩ := exists_quotient_sub h𝒞 π k hE
  have hn : ∀ {a : A}, ‖a‖ < ε → ‖π a‖ < ε := fun ha => (norm_map_le π _).trans_lt ha
  refine ⟨C', D', E', _, _, _, i', j', k', π h, ⟨hC', hD', hE'⟩, ⟨hi', hj', hk'⟩,
    ⟨π b, by rw [hb, map_mul, map_star]⟩, (norm_map_le π h).trans hh,
    fun x hx => ?_, fun e he => ?_,
    fun e he => ?_⟩
  · obtain ⟨h1, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ := hX (s x) (Finset.mem_image_of_mem s hx)
    refine ⟨?_, ⟨p c, ?_⟩, ⟨q d, ?_⟩, ⟨r e, ?_⟩⟩
    · simpa only [map_sub, map_mul, hs] using hn h1
    · simpa only [map_sub, map_mul, hs, hci] using hn hc
    · simpa only [map_sub, map_mul, map_one, hs, hcj] using hn hd
    · simpa only [map_sub, map_mul, map_one, hs, hck] using hn he
  · obtain ⟨e, rfl, he1⟩ := exists_ball_lift hr he
    obtain ⟨⟨c, hc1, hc⟩, ⟨d, hd1, hd⟩⟩ := hball e he1
    refine ⟨⟨p c, (norm_map_le p c).trans hc1, ?_⟩, ⟨q d, (norm_map_le q d).trans hd1, ?_⟩⟩
    · simpa only [map_sub, hci, hck] using hn hc
    · simpa only [map_sub, hcj, hck] using hn hd
  · obtain ⟨e, rfl, he1⟩ := exists_ball_lift hr he
    obtain ⟨c, hc⟩ := hmul e he1
    exact ⟨r c, by simpa only [map_sub, map_mul, hck] using hn hc⟩

theorem LocallyFD.quotient {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (π : A →⋆ₐ[ℂ] B)
    (hπ : Function.Surjective π) (hA : LocallyFD A) : LocallyFD B := by
  classical
  intro X ε hε
  let s := Function.surjInv hπ
  have hs : ∀ b, π (s b) = b := Function.surjInv_eq hπ
  obtain ⟨F, hF, h⟩ := hA (X.image s) ε hε
  refine ⟨img π F, ?_, fun x hx => ?_⟩
  · let f : F →ₗ[ℂ] img π F :=
      { toFun := fun a => ⟨π a, mem_img.2 ⟨a, a.2, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add π _ _)
        map_smul' := fun c a => Subtype.ext (map_smul π _ _) }
    refine Module.Finite.of_surjective f fun x => ?_
    obtain ⟨a, ha, hax⟩ := mem_img.1 x.2
    exact ⟨⟨a, ha⟩, Subtype.ext hax⟩
  · obtain ⟨y, hy, hxy⟩ := h (s x) (Finset.mem_image_of_mem s hx)
    refine ⟨π y, mem_img.2 ⟨y, hy, rfl⟩, ?_⟩
    have := (norm_map_le π (s x - y)).trans_lt hxy
    rwa [map_sub, hs] at this

/-- Quotients do not increase the complexity rank. -/
theorem RankLE.quotient (n : ℕ) : ∀ (A B : Type u) [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B), Function.Surjective π → RankLE n A → RankLE n B := by
  induction n with
  | zero => exact fun A B _ _ π hπ hA => LocallyFD.quotient π hπ hA
  | succ n ih => exact fun A B _ _ π hπ hA => DecomposesOver.quotient ih π hπ hA

/-- The index set for complexity rank `n`. -/
def Idx : ℕ → Type
  | 0 => Unit
  | n + 1 => (Idx n ⊕ Idx n) ⊕ Unit

instance instFiniteIdx : ∀ n, Finite (Idx n)
  | 0 => inferInstanceAs (Finite Unit)
  | n + 1 =>
    have := instFiniteIdx n
    inferInstanceAs (Finite ((Idx n ⊕ Idx n) ⊕ Unit))

/-- **The vanishing theorem.** An algebra of complexity rank at most `n` has the vanishing property
for `Idx n`. -/
theorem RankLE.ghost (n : ℕ) : ∀ (A : Type u) [CStarAlgebra A], RankLE n A → Ghost (Idx n) A := by
  induction n with
  | zero => exact fun A _ hA => LocallyFD.ghost hA
  | succ n ih =>
    intro A _ hA
    exact ghost_of_loopGhost fun B _ π hπ =>
      loopGhost_of_decomposes ih (RankLE.quotient (n + 1) A B π hπ hA)

end ComplexityRankCornersImpl.ComplexityRankValues
