# Formalization of `arXiv:2409.09060v1` — *Noncommutative Donoho-Elad-Gribonval-Nielsen-Fuchs Sparsity Theorem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: K. Mahesh Krishna, *Noncommutative Donoho-Elad-Gribonval-Nielsen-Fuchs Sparsity Theorem* ([`arXiv:2409.09060v1`](https://arxiv.org/abs/2409.09060); *Mathematical Inequalities and Applications*, Vol. 28, No. 3 (2025), 531–539, DOI: [`10.7153/mia-2025-28-33`](https://doi.org/10.7153/mia-2025-28-33))
- **Source**: `DONOHOELAD.tex`
- **Root module**: [`Papers/arxiv_2409_09060.lean`](Papers/arxiv_2409_09060/) (`Papers.arxiv_2409_09060`)
- **Scope & Axioms**: Complete, `sorry`-free formalization of both Section 1 (classical Hilbert-space sparsity over `ℝ` and `ℂ`) and Section 2 (noncommutative sparsity on left Hilbert `C*`-modules over arbitrary unital `C*`-algebras) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No substantive mathematical adjustments or divergences from `arXiv:2409.09060v1` were required. All definitions, problems, and theorems in Sections 1 and 2 are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). To accommodate zero mutual coherence (such as orthonormal families) without division by zero, Theorems 1.3, 2.6, and 2.7 are stated both in an extended-nonnegative-real (`ℝ≥0∞`) form (where `1 / 0 = ⊤`) and in a positive-coherence real form matching the displayed inequalities in the preprint.

## Source & Attribution

- **Title**: *Noncommutative Donoho-Elad-Gribonval-Nielsen-Fuchs Sparsity Theorem*
- **Author(s)**: K. Mahesh Krishna
- **Source**: [https://arxiv.org/abs/2409.09060](https://arxiv.org/abs/2409.09060) (formalized version: `arXiv:2409.09060v1`, 2024-09-02; published in *Mathematical Inequalities and Applications*, Volume 28, Number 3 (2025), 531–539, DOI: [https://doi.org/10.7153/mia-2025-28-33](https://doi.org/10.7153/mia-2025-28-33))
- **Copyright**: Copyright © 2024 K. Mahesh Krishna (retained by the original author under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2409_09060.lean` and `Papers/arxiv_2409_09060/*.lean`) and accompanying `README.md` files are an AI-generated formalization adapted from the source preprint: informal mathematical definitions, problems, and theorems were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holder.

## Mathematical Overview

1. **Classical Finite-Dimensional Hilbert-Space Sparsity (`HilbertSparsity.lean`)**:
   - Models Section 1 over any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) on `InnerProductSpace 𝕜 H`, reusing `FiniteFrame.IsFrame` (`PaperLib.Analysis.InnerProductSpace.FiniteFrame`) and `TauCeti.analysisMap` / `TauCeti.synthesisMap` (`TauCeti.Analysis.InnerProductSpace.Frame`), with all paper declarations in `namespace Papers.arxiv_2409_09060.FiniteFrame`.
   - Proves that every inner product space admitting a finite frame is automatically finite-dimensional (`Papers.arxiv_2409_09060.FiniteFrame.IsFrame.finiteDimensional`) with surjective synthesis operator (`Papers.arxiv_2409_09060.FiniteFrame.IsFrame.surjective_synthesisMap`), formalizes normalized frames (`Papers.arxiv_2409_09060.FiniteFrame.IsNormalizedFrame`), Problems 1.1 and 1.2 (`Papers.arxiv_2409_09060.FiniteFrame.IsUniqueL0Solution`, `Papers.arxiv_2409_09060.FiniteFrame.IsUniqueL1Solution`), the classical null space property (`Papers.arxiv_2409_09060.FiniteFrame.HasNullSpaceProperty`), and Theorem 1.3 (`Papers.arxiv_2409_09060.FiniteFrame.isUniqueL1Solution_and_isUniqueL0Solution_of_coherence_ennreal`, `Papers.arxiv_2409_09060.FiniteFrame.isUniqueL1Solution_and_isUniqueL0Solution_of_coherence`).
   - Verifies both positive 1-sparse recovery and exact boundary sharpness at `‖c‖₀ = 2 = ⌈3 / 2⌉` on the 3-vector normalized Mercedes-Benz tight frame in `EuclideanSpace ℝ (Fin 2)`.
2. **Left Hilbert `C*`-Modules & Frank–Larson Modular Frames (`ModularFrame.lean`)**:
   - Models left Hilbert `C*`-modules over an arbitrary (generally noncommutative) unital `C*`-algebra `A` directly on Mathlib's `CStarModule A E` and standard module `C⋆ᵐᵒᵈ(A, ι → A)` (`Mathlib.Analysis.CStarAlgebra.Module.Constructions`), where `⟪b, a⟫_A = ∑ j, a j * star (b j)` and `‖a‖ = √‖∑ j, a j * star (a j)‖`, with all paper declarations in `namespace Papers.arxiv_2409_09060.CStarModule`.
   - Defines the coordinate `ℓ₁` norm (`l1Norm`), `ℓ₀` support cardinality (`l0Count`), canonical basis (`stdBasis`), coordinate restriction (`restrict`), modular `A`-linear analysis and synthesis morphisms (`modularAnalysisLinearMap`, `modularSynthesisLinearMap`), bundled adjointable frame operator (`modularFrameEnd : AdjointableEnd A E`), mutual coherence (`mutualCoherence`), and Frank–Larson modular and unit-inner-product frames (`HasModularFrameBounds`, `IsModularFrame`, `HasUnitInnerProduct`, `IsUnitInnerProductFrame`).
   - Proves via continuous functional calculus in `AdjointableEnd A E` that `modularFrameEnd` is invertible for every modular frame on a complete Hilbert `C*`-module (`IsModularFrame.isUnit_modularFrameEnd`), entailing synthesis surjectivity (`IsModularFrame.surjective_modularSynthesisLinearMap`) and algebraic finite generation (`IsModularFrame.module_finite : Module.Finite A E`).
3. **Modular Null Space Property & Noncommutative Sparsity Theorem (`NoncommutativeSparsity.lean`)**:
   - Formalizes Problems 2.2 (`IsUniqueModularL0Solution`) and 2.3 (`IsUniqueModularL1Solution`), Definition 2.4 (`HasModularNullSpaceProperty`), and the exact equivalence Theorem 2.5 (`hasModularNullSpaceProperty_iff_isUniqueModularL1Solution`) inside `namespace Papers.arxiv_2409_09060.CStarModule`.
   - Establishes the synthesis-kernel identity and entrywise norm bound (Equation (4), `one_add_inv_mutualCoherence_mul_norm_le_of_mem_ker`), the modular `ℓ₁` sparsity Theorem 2.6 (`isUniqueModularL1Solution_of_coherence_ennreal`, `isUniqueModularL1Solution_of_coherence`), and the Noncommutative Donoho–Elad–Gribonval–Nielsen–Fuchs Sparsity Theorem 2.7 (`isUniqueModularL0Solution_of_coherence_ennreal`, `isUniqueModularL0Solution_of_coherence`, and `IsUnitInnerProductFrame.exists_synthesis_and_unique_l1_l0_of_coherence`) in both extended-real (`ℝ≥0∞`, where `1 / 0 = ⊤` covers orthogonal frames seamlessly) and positivity-guarded real forms (`0 < mutualCoherence A τ`).
   - Provides the specialization bridge at `A = ℂ` (`complexCoeffEquiv`, `isUniqueModularL0Solution_complex_iff`, `isUniqueModularL1Solution_complex_iff`) and constructs an overcomplete 17-vector unit-inner-product frame in `M₂(ℂ)¹⁶` (`CStarMatrix (Fin 2) (Fin 2) ℂ`) with noncommuting Pauli-matrix Gram inner products, nontrivial synthesis kernel, exact coherence `1 / 4`, and certified recovery of a 2-sparse vector with noncommuting matrix coefficients (`unique_modular_l1_l0_noncommTwoSparseCoeff`).

## Source-to-Lean Correspondence

All paper declarations live in `namespace Papers.arxiv_2409_09060` (under sub-namespaces `FiniteFrame` and `CStarModule`).

| Compiled Source Item (`DONOHOELAD.tex`) | Lean Module | Key Declarations (under `Papers.arxiv_2409_09060`) |
|:--- |:--- |:--- |
| Sec. 1, frames, normalized frames, `θ_τ`, `θ_τ*` (lines 96–107, 124) | [`HilbertSparsity.lean`](Papers/arxiv_2409_09060/HilbertSparsity.lean) | `FiniteFrame.isFrame_iff_exists_pos`, `FiniteFrame.IsNormalizedFrame`, `FiniteFrame.IsFrame.finiteDimensional`, `FiniteFrame.IsFrame.surjective_synthesisMap` |
| Sec. 1, Problem 1.1 (lines 109–122) & Problem 1.2 (lines 125–130) | [`HilbertSparsity.lean`](Papers/arxiv_2409_09060/HilbertSparsity.lean) | `FiniteFrame.l0Count`, `FiniteFrame.l1Norm`, `FiniteFrame.IsUniqueL0Solution`, `FiniteFrame.IsUniqueL1Solution`, `FiniteFrame.HasNullSpaceProperty`, `FiniteFrame.hasNullSpaceProperty_iff_isUniqueL1Solution` |
| Sec. 1, Theorem 1.3 (lines 133–140) | [`HilbertSparsity.lean`](Papers/arxiv_2409_09060/HilbertSparsity.lean) | `FiniteFrame.mutualCoherence`, `FiniteFrame.isUniqueL1Solution_and_isUniqueL0Solution_of_coherence_ennreal`, `FiniteFrame.isUniqueL1Solution_and_isUniqueL0Solution_of_coherence`, `FiniteFrame.IsNormalizedFrame.exists_synthesis_and_unique_l1_l0_of_coherence` |
| Sec. 1, Definition 1.4 (left Hilbert `C*`-module, lines 142–151) | [`ModularFrame.lean`](Papers/arxiv_2409_09060/ModularFrame.lean) | `CStarModule` (`Mathlib`), `CStarModule.one_op_smul`, `CStarModule.norm_inner_symm` |
| Sec. 2, Definition 2.1 & unit inner product frames (lines 160–169) | [`ModularFrame.lean`](Papers/arxiv_2409_09060/ModularFrame.lean) | `CStarModule.HasModularFrameBounds`, `CStarModule.IsModularFrame`, `CStarModule.isModularFrame_iff_exists_pos`, `CStarModule.HasUnitInnerProduct`, `CStarModule.IsUnitInnerProductFrame`, `CStarModule.IsModularFrame.surjective_modularSynthesisLinearMap`, `CStarModule.IsModularFrame.module_finite` |
| Sec. 2, standard module `𝒜ⁿ`, `‖·‖₂`, `‖·‖₁`, `θ_τ`, `θ_τ*`, `d_M` (lines 170–189, 203–206) | [`ModularFrame.lean`](Papers/arxiv_2409_09060/ModularFrame.lean) | `CStarModule.pi_inner_apply_eq_sum_mul_star`, `CStarModule.pi_norm_eq_sqrt_norm_sum_mul_star`, `CStarModule.stdBasis`, `CStarModule.l1Norm`, `CStarModule.l0Count`, `CStarModule.restrict`, `CStarModule.modularAnalysisLinearMap`, `CStarModule.modularSynthesisLinearMap`, `CStarModule.isAdjointPair_modularAnalysis_modularSynthesis` |
| Sec. 2, Problem 2.2 (lines 191–196) & Problem 2.3 (lines 197–202) | [`NoncommutativeSparsity.lean`](Papers/arxiv_2409_09060/NoncommutativeSparsity.lean) | `CStarModule.IsUniqueModularL0Solution`, `CStarModule.IsUniqueModularL1Solution` |
| Sec. 2, Definition 2.4 (modular NSP, lines 207–212) & Theorem 2.5 (lines 214–262) | [`NoncommutativeSparsity.lean`](Papers/arxiv_2409_09060/NoncommutativeSparsity.lean) | `CStarModule.HasModularNullSpaceProperty`, `CStarModule.hasModularNullSpaceProperty_iff_isUniqueModularL1Solution` |
| Sec. 2, Theorem 2.6, Equations (3) and (4) (lines 264–314) | [`NoncommutativeSparsity.lean`](Papers/arxiv_2409_09060/NoncommutativeSparsity.lean) | `CStarModule.one_add_inv_mutualCoherence_mul_norm_le_of_mem_ker`, `CStarModule.hasModularNullSpaceProperty_of_coherence`, `CStarModule.isUniqueModularL1Solution_of_coherence_ennreal`, `CStarModule.isUniqueModularL1Solution_of_coherence` |
| Sec. 2, Theorem 2.7 (Noncommutative DEGN Sparsity Theorem, lines 315–329) | [`NoncommutativeSparsity.lean`](Papers/arxiv_2409_09060/NoncommutativeSparsity.lean) | `CStarModule.isUniqueModularL0Solution_of_coherence_ennreal`, `CStarModule.isUniqueModularL0Solution_of_coherence`, `CStarModule.IsUnitInnerProductFrame.exists_synthesis_and_unique_l1_l0_of_coherence_ennreal`, `CStarModule.IsUnitInnerProductFrame.exists_synthesis_and_unique_l1_l0_of_coherence`, `CStarModule.unique_modular_l1_l0_noncommTwoSparseCoeff` |

## Module Breakdown

| Module | Description |
|:--- |:--- |
| [`Papers/arxiv_2409_09060/ModularFrame.lean`](Papers/arxiv_2409_09060/ModularFrame.lean) | Left Hilbert `C*`-modules, `C⋆ᵐᵒᵈ(A, ι → A)` norms/restrictions, Frank–Larson modular frames, frame-operator invertibility & finite generation |
| [`Papers/arxiv_2409_09060/HilbertSparsity.lean`](Papers/arxiv_2409_09060/HilbertSparsity.lean) | Section 1 Hilbert-space normalized frames, classical NSP, Donoho–Elad–Gribonval–Nielsen–Fuchs theorem, Mercedes-Benz witness & sharpness |
| [`Papers/arxiv_2409_09060/NoncommutativeSparsity.lean`](Papers/arxiv_2409_09060/NoncommutativeSparsity.lean) | Section 2 modular `ℓ₀`/`ℓ₁` problems, modular NSP equivalence, noncommutative sparsity theorems, `A = ℂ` bridge & `M₂(ℂ)¹⁶` 2-sparse witness |
| [`Papers/arxiv_2409_09060.lean`](Papers/arxiv_2409_09060/) | Top-level paper umbrella |
