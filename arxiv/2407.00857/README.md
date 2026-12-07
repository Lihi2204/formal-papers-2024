# *$K$-frames for Super Hilbert Spaces* (`arXiv:2407.00857v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record compiled claims in `main.tex` (`arXiv:2407.00857v2`) where the literal statement does not hold under the paper's standing assumptions, together with compiling Lean 4 counterexamples and the amended statements proved in this formalization.

### 1. Proposition 1.19 (, `main.tex:175–181`)

- **Compiled statement**: For $K \in B(H)$ and a $K$-orthonormal basis $\{x_n\}_{n \ge 1}$ for $H$, (i) $\{K^* x_n\}_{n \ge 1}$ is a $K^*$-orthonormal basis for $H$ if and only if (ii) $K$ is a co-isometry.
- **Note**: Implication `(i) → (ii)` does not hold, because `(i)` holds unconditionally for *every* $K \in B(H)$ and every $K$-orthonormal basis $\{x_n\}$ (`Papers.arxiv_2407_00857.IsKOrthonormalBasis.isKOrthonormalBasis_adjoint`). Indeed, `frameOp x = K ∘L K.adjoint` is an orthogonal projection fixing every `x n` and satisfying `frameOp x ∘L K = K`, which forces `{K^* x_n}` to be orthonormal and a Parseval $K^*$-frame without requiring $K$ to be a co-isometry.
- **Compiling counterexample**: `Papers.arxiv_2407_00857.counterexample_prop1_19` (`KDualityAndBases.lean`) constructs the unilateral right shift `K = basisRightShift e ≠ 0` and `x n = K (e n)` on `lp (fun _ : ℕ ↦ ℂ) 2`, showing that `x` is a $K$-orthonormal basis and `n ↦ K.adjoint (x n)` is a $K^*$-orthonormal basis while `¬ IsCoisometry K` (since `K.adjoint (e 0) = 0`).
- **Amended statements**: `IsKOrthonormalBasis.isCoisometry_iff_isOrthonormalBasisSeq` proves `IsCoisometry K ↔ IsOrthonormalBasisSeq 𝕜 x`, and `IsKOrthonormalBasis.isOperatorIsometry_iff_isOrthonormalBasisSeq_adjoint` proves `IsOperatorIsometry K ↔ IsOrthonormalBasisSeq 𝕜 (fun i ↦ K.adjoint (x i))`.

### 2. Proposition 2.26 (, `main.tex:694–709`) and Corollary 2.27 (`main.tex:711–719`)

- **Compiled statements**: Proposition 2.26 asserts that for a $(K \oplus L)$-orthonormal basis $\{x_n \oplus y_n\}_{n \ge 1}$, (i) $\{K^* x_n \oplus L^* y_n\}_{n \ge 1}$ is a $(K^* \oplus L^*)$-orthonormal basis if and only if (ii) $K$ and $L$ are both co-isometries. Corollary 2.27 assumes (i) and applies Proposition 2.26 (line 716) to conclude that $(\{x_n\}, \{y_n\})$ is a complete strongly disjoint pair of Parseval frames with closed ranges $R(\theta_1), R(\theta_2) \subset \ell^2$ satisfying $R(\theta_1) = R(\theta_2)^\perp$.
- **Note**: Inheriting the unconditional adjoint stability of Proposition 1.19, `(i)` holds for *every* $(K \oplus L)$-orthonormal basis regardless of whether $K$ or $L$ is a co-isometry (`Papers.arxiv_2407_00857.IsKOrthonormalBasis.directSumSeq_adjoint`). Consequently, `(i) → (ii)` in Proposition 2.26 and Corollary 2.27 as stated fail whenever $K$ or $L$ is not a co-isometry.
- **Compiling counterexamples**: `Papers.arxiv_2407_00857.counterexample_prop2_26` and `counterexample_cor2_27` (`OrthonormalBases.lean`) take `K = basisEvenShift e ≠ 0`, `L = basisOddShift e ≠ 0`, `x = evenBasisMask e`, and `y = oddBasisMask e` on `lp (fun _ : ℕ ↦ ℂ) 2`. Here `directSumSeq x y` is a $(K \oplus L)$-orthonormal basis and its adjoint image is a $(K^* \oplus L^*)$-orthonormal basis, yet `¬ IsCoisometry K`, `¬ IsCoisometry L`, `¬ IsParsevalFrameSeq ℂ x`, `¬ IsParsevalFrameSeq ℂ y`, and `¬ IsOrthonormalBasisSeq ℂ (directSumSeq x y)`.
- **Amended statements**: For Proposition 2.26, `IsKOrthonormalBasis.isCoisometry_and_iff_isOrthonormalBasisSeq_directSumSeq` and `IsKOrthonormalBasis.isOperatorIsometry_and_iff_isOrthonormalBasisSeq_directSumSeq_adjoint` characterize `IsCoisometry K ∧ IsCoisometry L` and `IsOperatorIsometry K ∧ IsOperatorIsometry L` via `directSumSeq x y` and its adjoint image being ordinary orthonormal basis sequences. Corollary 2.27 is formalized under the explicit co-isometry assumption `IsCoisometry K ∧ IsCoisometry L` in `IsKOrthonormalBasis.isCompleteStronglyDisjointParsevalPair`, `isClosed_range_analysisOp_left`, `isClosed_range_analysisOp_right`, and `range_analysisOp_eq_orthogonal`, with concrete non-vacuity witness `example_cor2_27_lp`.

### 3. Lemma 2.19 (, `main.tex:515–539`)

- **Compiled statement**: For arbitrary subsets $A, B \subset H$ of a Hilbert space $H$, $\overline{A} = B^\perp$ if and only if $A \perp B$ and $A^\perp \cap B^\perp = (0)$.
- **Note**: Line 537 of the proof invokes the orthogonal decomposition $H = \overline{A} \oplus^\perp A^\perp$, which requires $A$ (or $\overline{A}$) to be a linear subspace. For a general subset $A \subset H$, the pointwise topological closure $\overline{A}$ need not be a linear subspace, whereas $B^\perp$ always is.
- **Compiling counterexample**: `Papers.arxiv_2407_00857.counterexample_pointwise_closure_ne_orthogonal_lp` (`DualityMinimal.lean`) takes `A = Set.range (lpSingleHilbertBasis ℂ ℕ)` and `B = {0}` in `lp (fun _ : ℕ ↦ ℂ) 2`: then every element of `A` is orthogonal to every element of `B`, `(Submodule.span ℂ A)ᗮ ⊓ (Submodule.span ℂ B)ᗮ = ⊥`, yet `0 ∉ closure A` so `closure A ≠ ((Submodule.span ℂ B)ᗮ : Set H)`.
- **Amended statements**: `topologicalClosure_eq_orthogonal_iff` establishes `A.topologicalClosure = Bᗮ ↔ (∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫_𝕜 = 0) ∧ Aᗮ ⊓ Bᗮ = ⊥` for `A B : Submodule 𝕜 H` (used directly in Proposition 2.20 on the subspaces `LinearMap.range (analysisOp x)` and `LinearMap.range (analysisOp y)`), and `topologicalClosure_span_eq_orthogonal_iff` proves the closed-span equivalence `(Submodule.span 𝕜 A).topologicalClosure = (Submodule.span 𝕜 B)ᗮ ↔ (∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫_𝕜 = 0) ∧ (Submodule.span 𝕜 A)ᗮ ⊓ (Submodule.span 𝕜 B)ᗮ = ⊥` for arbitrary subsets `A B : Set H`.

## Source & Attribution

- **Title**: *$K-$frames for Super Hilbert Spaces*
- **Author(s)**: Najib Khachiaa
- **Copyright**: Copyright © 2024 Najib Khachiaa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00857 (`arXiv:2407.00857v2`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This project formalizes the mathematical content of Najib Khachiaa's preprint *"$K-$frames for Super Hilbert Spaces"* (`arXiv:2407.00857v2`, `main.tex`) in Lean 4. Every definition, lemma, proposition, theorem, corollary, and constructed example across Sections 1 and 2.1–2.4 is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Super Hilbert spaces $H_1 \oplus H_2$ are modeled directly on Mathlib's $L^2$-product Hilbert space `WithLp 2 (H₁ × H₂)`, sequence spaces on `lp (fun _ : ι ↦ 𝕜) 2` over arbitrary scalar fields `[RCLike 𝕜]`, and block operators $K \oplus L$ on `ContinuousLinearMap.blockOp K 0 0 L`, building directly on upstream `PaperLib` infrastructure for Douglas factorization (`DouglasFactorization`), frame synthesis/analysis operators (`FrameSynthesis`), minimal frames (`MinimalFrame`), and $2 \times 2$ block operators (`BlockOperator`).

## Module Map

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2407_00857/Preliminaries.lean) | Section 1 (`main.tex:60–108`) | `douglas_theorem_tfae`, `IsBesselSeq`, `analysisOp`, `synthesisOp`, `frameOp`, `IsFrameSeq`, `IsKFrame`, `IsParsevalKFrame`, `basisRightShift` shift witness |
| [`KDualityAndBases.lean`](Papers/arxiv_2407_00857/KDualityAndBases.lean) | Section 1 (`main.tex:110–181`) | Loewner/range/$K$-duality characterizations (`isKFrame_iff_exists_loewner_le_frameOp`, `isKFrame_iff_range_le_range_synthesisOp`, `isKFrame_iff_exists_isKDualFrame`), `IsKMinimalFrame`, `IsKOrthonormalBasis`, isometric parametrization (`isKOrthonormalBasis_iff_exists_isOperatorIsometry`), `counterexample_prop1_19`, and sharp co-isometry/isometry equivalences |
| [`SuperFrames.lean`](Papers/arxiv_2407_00857/SuperFrames.lean) | Section 2.1 (`main.tex:183–419`) | Orthogonal projections `projFstOp`/`projSndOp`, Bessel & operator decompositions on `WithLp 2 (H₁ × H₂)`, $M$-frame and $(K \oplus L)$-frame bounds, separable existence (`exists_isKFrame_directSumSeq`), diagonal obstruction (`isKFrame_directSumSeq_self_iff`), orthogonal-range sufficiency + projection example, range-into-kernel obstruction, non-minimality & Riesz-basis corollaries |
| [`DualityMinimal.lean`](Papers/arxiv_2407_00857/DualityMinimal.lean) | Sections 2.2–2.3 (`main.tex:423–593`) | Componentwise $(K \oplus L)$-duality (`IsKDualFrame.of_directSumSeq`), cross-term vanishing iff (`isKFrame_and_isKDualFrame_directSumSeq_iff`) + counterexample, $M$-minimal kernel intersection (`isKMinimalFrame_directSumSeq_iff_ker_inf_eq_bot`), closed-span orthogonal criterion (`topologicalClosure_eq_orthogonal_iff`) + point-set counterexample, and even/odd masked minimal frame (`isKMinimalFrame_directSumSeq_evenMaskSeq_oddMaskSeq`) |
| [`OrthonormalBases.lean`](Papers/arxiv_2407_00857/OrthonormalBases.lean) | Section 2.4 (`main.tex:602–719`) | `not_orthonormal_directSumSeq`, degenerate & non-degenerate $(K \oplus L)$-orthonormal basis criteria, block isometry/co-isometry characterizations, unconditional adjoint stability (`IsKOrthonormalBasis.directSumSeq_adjoint`), `counterexample_prop2_26`, `counterexample_cor2_27`, sharp co-isometry/isometry equivalences, `IsCompleteStronglyDisjointParsevalPair`, closed-range & exact orthogonal-complement equalities, and `example_cor2_27_lp` |
| [`../arxiv-2407.00857.lean`](Papers/arxiv_2407_00857/) | Umbrella export | Re-exports all five modules inside `Papers.arxiv_2407_00857` |

## Scope & Formalization Notes

- **Axioms and completeness**: All formalized definitions, theorems, and examples depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s.
- **Generalizations and explicit non-degeneracy assumptions**:
  - Families are indexed over arbitrary types `{ι : Type*}` where the paper writes $n \ge 1$ (specializing to `ℕ` for separable existence and concrete $\ell^2(\mathbb{N}, \mathbb{C})$ witnesses).
  - Non-degeneracy hypotheses omitted tacitly in the paper are stated explicitly where mathematically required: `[Nontrivial H]` in Proposition 1.15 (`isKMinimalFrame_iff_existsUnique_isKDualFrame`), `[Nontrivial H₂]` in Corollary 2.15 (`not_isFrameSeq_directSumSeq_of_isRieszBasis`), and `[Nonempty ι]` in Proposition 2.22 (`not_orthonormal_directSumSeq`).
  - Redundant hypotheses in Proposition 2.16 (`IsKFrame (directSumOp K L) (directSumSeq x y)`) and Proposition 2.23(i),(ii),(iii)(a) ($L \neq 0$, $K \neq 0$) are dropped since the stated conclusions hold unconditionally.
- **Source statement discrepancies**: Three statements in `arXiv:2407.00857v2` (Proposition 1.19, Lemma 2.19, and Proposition 2.26 / Corollary 2.27) require reformulation or an additional co-isometry hypothesis; compiling counterexamples on $\ell^2(\mathbb{N}, \mathbb{C})$ and repaired sharp theorems are documented in `## Formalization Notes`.
