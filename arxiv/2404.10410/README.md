# On the Stability of Generalized Hyperbolic Operators (`arXiv:2404.10410`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nilson C. Bernardes Jr., *"On the Stability of Generalized Hyperbolic Operators"* (`arXiv:2404.10410`).

## Source & Attribution

- **Title**: *On the Stability of Generalized Hyperbolic Operators*
- **Author(s)**: Nilson C. Bernardes Jr. (arXiv metadata: Nilson C. Bernardes)
- **Copyright**: Copyright © 2026 Nilson C. Bernardes Jr. (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.10410 (`arXiv:2404.10410v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, theorems, proofs, and remarks in `Manuscript.tex` (compiled lines 1–1043) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over arbitrary real or complex Banach spaces (`[RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]`):

- **Main Theorem (`Theorem Main`)**: Every invertible generalized hyperbolic operator on a Banach space is time-dependent stable (`theorem_main`), and indeed uniformly time-dependent stable (`theorem_uniform_main`).
- **Quantitative & Structural Refinements (`Theorem Main2`)**:
  - **Part (A)**: Existence of a `p`-independent Lipschitz threshold $\varepsilon > 0$ guaranteeing a conjugating homeomorphism $h$ with $\|h - I_X\|_\infty < \infty$ (`theorem_main2_partA`).
  - **Part (B)**: Quantitative proximity $\|h - I_X\|_\infty < \delta$ whenever both $\|L_j\|_\infty < \varepsilon$ and $\mathrm{Lip}(L_j) < \varepsilon$ (`theorem_main2_partB`).
  - **Uniqueness Dichotomy**: Uniqueness of the bounded-from-identity conjugating homeomorphism (for $p \ge 1$) holds if and only if $T$ is hyperbolic (`IsHyperbolic.eq_ghConjugacyEquiv`, `not_unique_conjugacy_of_not_isHyperbolic`, `theorem_main2_uniqueness_iff_isHyperbolic`).
  - **Lipschitz & Uniform Dependence**: Explicit $p$-independent Lipschitz bound $\|h_{\mathcal{L}} - h_{\mathcal{L}'}\|_\infty \le \frac{2ab(1+t)}{(1-\delta)(1-t)} D(\mathcal{L}, \mathcal{L}')$ (`supNorm_ghConjugacyEquiv_sub_le`, `theorem_main2_lipschitz_choice_partA`, `theorem_main2_lipschitz_choice_partB`).
- **Concluding Remarks**:
  - Uniform-homeomorphism (`UniformEquiv`) version of Theorem `Main2` (`theorem_main2_uniform_partA`, `theorem_main2_uniform_partB`, `theorem_uniform_main`).
  - Quantitative multi-step bound $\|h_{\mathcal{L}} - I_X\|_\infty \le \frac{ab(1+t)}{1-t} \max_{0 \le j < p} \|S_j - T\|_\infty$ and absolute structural stability (`supNorm_ghConjugacyEquiv_sub_id_le_perturbation`, `IsGeneralizedHyperbolic.isAbsolutelyStructurallyStable`).
  - Concrete instantiations on both a finite-dimensional hyperbolic diagonal operator and an infinite-dimensional non-hyperbolic generalized hyperbolic bilateral weighted shift.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2404_10410.lean`](Papers/arxiv_2404_10410/) | Top-level module re-exporting all six components |
| [`Defs.lean`](Papers/arxiv_2404_10410/Defs.lean) | Supremum norm (`IsBoundedMap`, `supNorm`), `complexSpectrum`, `IsHyperbolic`, `IsGeneralizedHyperbolic`, `IsStructurallyStable`, `IsTimeDependentStable`, `IsUniformTimeDependentStable`, `compPerturbed`, `compPerturbedRev` |
| [`SpectralSplitting.lean`](Papers/arxiv_2404_10410/SpectralSplitting.lean) | Gelfand spectral-radius decay bounds, closed subspace `ghSubspaceY`, Riesz projection proof of `IsHyperbolic.isGeneralizedHyperbolic`, and nonzero fixed-point construction when `¬ IsHyperbolic T` |
| [`ConjugacySpaces.lean`](Papers/arxiv_2404_10410/ConjugacySpaces.lean) | Skew-product spaces `X × ZMod p`, periodic Banach spaces `SpaceF`, `SpaceG`, `spaceFu`, `spaceGu`, cohomological operator `cohomDiffCLM`, explicit series inverse `cohomInvCLM`, and nonlinear operators `nonlinearPhi1`, `nonlinearPhi2` |
| [`MainTheorem.lean`](Papers/arxiv_2404_10410/MainTheorem.lean) | Fixed-point conjugacy `ghConjugacyEquiv`, uniform displacement estimate, `theorem_main2_partA`, `theorem_main2_partB`, and `theorem_main` |
| [`UniquenessAndRemarks.lean`](Papers/arxiv_2404_10410/UniquenessAndRemarks.lean) | Uniqueness dichotomy, $p$-independent Lipschitz dependence of $\mathcal{L} \mapsto h_{\mathcal{L}}$, uniform-homeomorphism version, and absolute structural stability |
| [`ConcreteExamples.lean`](Papers/arxiv_2404_10410/ConcreteExamples.lean) | Concrete finite-dimensional hyperbolic diagonal operator and infinite-dimensional non-hyperbolic generalized hyperbolic bilateral weighted shift |

## Source Correspondence

| Source Location (`Manuscript.tex`) | Lean Declaration(s) |
| :--- | :--- |
| `Theorem Main` (lines 205–207) | `theorem_main` |
| Section 2, norms & Lipschitz constants (lines 234–238) | `IsBoundedMap`, `supNorm`, `Metric.IsLipschitz`, `Metric.lipschitzSeminorm` |
| Section 2, hyperbolicity & generalized hyperbolicity (lines 244–265) | `complexSpectrum`, `IsHyperbolic`, `IsGeneralizedHyperbolic`, `IsHyperbolic.isGeneralizedHyperbolic` |
| Section 2, structural stability (lines 277–283) | `IsStructurallyStable`, `IsTimeDependentStable.isStructurallyStable` |
| Section 2, time-dependent stability (lines 287–294) | `IsTimeDependentStable` |
| `Theorem Main2` (A)–(B) (lines 304–324) | `theorem_main2_partA`, `theorem_main2_partB` |
| `Theorem Main2`, uniqueness (lines 325, 764–855) | `IsHyperbolic.eq_ghConjugacyEquiv`, `IsHyperbolic.theorem_main2_partA_unique`, `IsHyperbolic.theorem_main2_partB_unique`, `not_unique_conjugacy_of_not_isHyperbolic`, `theorem_main2_uniqueness_iff_isHyperbolic` |
| `Theorem Main2` & `Remark` `\label{LipConstant}` (lines 326–335, 857–908) | `supNorm_ghConjugacyEquiv_sub_le`, `theorem_main2_lipschitz_choice_partA`, `theorem_main2_lipschitz_choice_partB` |
| `Remark`, uniform homeomorphisms (lines 910–923) | `theorem_main2_uniform_partA`, `theorem_main2_uniform_partB`, `theorem_uniform_main`, `IsHyperbolic.uniformEquiv_eq_ghConjugacyEquiv`, `not_unique_uniformConjugacy_of_not_isHyperbolic` |
| `Remark`, absolute structural stability (lines 925–941) | `IsAbsolutelyStructurallyStable`, `supNorm_ghConjugacyEquiv_sub_id_le_perturbation`, `IsGeneralizedHyperbolic.isAbsolutelyStructurallyStable` |

## Formalization Notes

Source checked: `Manuscript.tex` (compiled lines 1–1043, `arXiv:2404.10410`, Nilson C. Bernardes Jr., *"On the Stability of Generalized Hyperbolic Operators"*).
