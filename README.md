# Complexity Rank and Corners (Jaime–Willett Question 6.7: Rank 1 Passes, Rank 2 Fails)

Standalone Lean 4 (`v4.35.0`) formalization over Mathlib settling the sharp $\alpha \le 1$ versus $\alpha = 2$ dichotomy in Question 6.7 of A. Jaime and R. Willett (*Complexity rank for $C^*$-algebras*, Münster J. Math. 16 (2023), 51–94, `arXiv:2205.04704`): *"Does having complexity rank at most $\alpha$ pass to corners? This would be interesting to know even for $\alpha = 1$."*

- **Affirmative for $\alpha = 1$ (`complexityRankLE_one_corner`)**: If a unital $C^*$-algebra $A$ has complexity rank at most $1$ and $p \in A$ is any projection (`IsStarProjection p`), then the corner $p A p$ has complexity rank at most $1$. No separability, simplicity, or UCT hypotheses are required.
- **Negative for $\alpha = 2$ (`exists_full_corner_not_complexityRankLE_two`)**: There exists a unital $C^*$-algebra $A$ of exact complexity rank $2$—explicitly the uniform Roe algebra $C^*_u(\mathbb{Z}^2)$—with a full projection $p \in A$ ($\sum_{i=1}^4 a_i p b_i = 1$) whose corner $p A p$ does **not** have complexity rank at most $2$. Since a full corner is Morita equivalent to $A$, complexity rank is not invariant under Morita equivalence.

## Audited Problem Statement (`Challenge.lean`)

`Challenge.lean` imports only Mathlib and defines five audited concepts in namespace `ComplexityRankCorners`:

- `LocallyFD`: locally finite-dimensional unital $C^*$-algebras (complexity rank $0$).
- `DecomposesOver`: decomposition of a unital $C^*$-algebra over a class of unital $C^*$-subalgebras via a positive contraction $h = b^* b$, $\|h\| \le 1$ (Jaime–Willett Definition 2.1).
- `ComplexityRankLE`: transfinite complexity-rank hierarchy $\mathcal{D}_\alpha$ defined by well-founded recursion on $\alpha : \mathrm{Ordinal}.\{0\}$ (Definition 2.2).
- `HasComplexityRank`: least ordinal $\alpha$ with `ComplexityRankLE α A` (Definition 2.3).
- `Corner hp`: the corner $p A p$ built on Mathlib's `IsIdempotentElem.Corner` with its canonical unital $C^*$-algebra structure (unit $p$, induced norm).

Both headline theorems in `comparator.json` are stated against these exact shared definitions:

1. `ComplexityRankCorners.complexityRankLE_one_corner`:
   `ComplexityRankLE 1 A → ComplexityRankLE 1 (Corner hp)` (universe-polymorphic in `A : Type u`).
2. `ComplexityRankCorners.exists_full_corner_not_complexityRankLE_two`:
   `∃ (A : Type) (_ : CStarAlgebra A) (p : A) (hp : IsStarProjection p), HasComplexityRank A 2 ∧ (∃ (n : ℕ) (a b : Fin n → A), ∑ i, a i * p * b i = 1) ∧ ¬ ComplexityRankLE 2 (Corner hp)`.

## Implementation Overview

The proof spans 48 internal modules under `ComplexityRankCornersImpl/` (all with `module` headers):

- **Rank $\le 1$ permanence (`ComplexityRankCornersImpl/ComplexityRankCorners/`)**: Proves equivalence between rank-one decompositions and finite-dimensional unital subalgebra decompositions (`Equivalence.lean`), works in the asymptotic sequence algebra $Q(A) = \ell^\infty(\mathbb{N}, A)/c_0(\mathbb{N}, A)$ without Christensen's perturbation theorem or Lin's theorem, applies explicit spectral cuts on two disjoint ramp windows $[1/5, 2/5]$ and $[3/5, 4/5]$ (`Cut.lean`, `Split.lean`), and transports compressed subalgebras into hereditary subalgebras and corners (`Transport.lean`, `Hereditary.lean`, `Main.lean`). `Solution.lean` bridges `ComplexityRankLE 1 A ↔ ComplexityRankLEOne A`.
- **Rank $2$ full-corner counterexample (`ComplexityRankCornersImpl/ComplexityRankTwoCorners/` and `ComplexityRankCornersImpl/ComplexityRankValues/`)**: Develops an unstabilized two-ideal null-homotopy obstruction (`Edge.lean`, `Step.lean`, `Gluing.lean`, `BoundedLift.lean`, `Obstruction.lean`) for rank $\le 1$ and rank $\le 2$; constructs a discrete Thouless-pump full projection $p \in C^*_u(\mathbb{Z}^2)$ (`PumpAlgebra.lean`, `Coefficients.lean`, `Setup.lean`); shows $C^*_u(\mathbb{Z}^2)$ has exact complexity rank $2$ (`Plane.lean`, `Main.lean`); shows (`Setup.lean`, `pnull_of_corner`) that assuming `RankLE 2` for $p C^*_u(\mathbb{Z}^2) p$ yields a corner null-homotopy that pushes forward via `PNull.push` and `pnull_of_V_one` to a null-homotopy of the column shift $1 + (u - 1) e$ among invertibles in $1 + (I_1 \cap I_2)$ inside the ambient algebra $C^*_u(\mathbb{Z}^2)$; and contradicts this by proving non-null-homotopy in $1 + (I_1 \cap I_2) \subseteq C^*_u(\mathbb{Z}^2)$ via a one-sided shift proper-isometry argument (`Detection.lean`, `not_pnull_shift`, `Main.lean`).

## Scope and Limitations

- **Ordinals $\alpha \ge 3$**: Permanence for $\alpha = 0$ is elementary and not restated; whether complexity rank at most $\alpha$ passes to corners for $\alpha \ge 3$ remains open and out of scope.
- **Exact rank of the corner**: The counterexample establishes `¬ ComplexityRankLE 2 (Corner hp)` without determining the exact complexity rank of $p C^*_u(\mathbb{Z}^2) p$.
- **Morita equivalence**: Fullness is formalized algebraically as $\sum_i a_i p b_i = 1$; the standard theorem that full corners are Morita equivalent to $A$ is external literature context.

## Verification and Trust Boundary

- Lean toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.
- Zero `sorry` outside `Challenge.lean`, zero `axiom`, zero `native_decide`, zero `_private` constants in `Challenge.lean`.
- Both headline theorems depend strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Build: `lake build Challenge Solution`.

## Provenance and Licensing

- Licensed under the **MIT License** (see `LICENSE`).
- Adapted from `tomato414941/truth-mines` (`TruthMines/ComplexityRankCorners/` at commit `c65c78de2f402901011e263c3e6f367eef06dad7`, `TruthMines/ComplexityRankTwoCorners/` at commit `241e07bf8b584fe2a4836c846b867cf4c90537f7`, and companion manuscript `papers/complexity-rank-corners` at commit `c7719512e8704a555828ff4893abed97ea007acb`).
- Human sponsor, responsible maintainer, and submitter: **Toru Tanaka** (ORCID `0009-0000-1892-9641`). AI systems (OpenAI Codex, Anthropic Claude, Google Gemini) were used across proof discovery, Lean 4 formalization, manuscript drafting, and standalone packaging/auditing; no independent human mathematical peer review is claimed.
