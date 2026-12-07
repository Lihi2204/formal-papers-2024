# Noncommutative Donoho–Stark–Elad–Bruckstein–Ricaud–Torrésani Uncertainty Principle

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Mahesh Krishna, *"Noncommutative Donoho-Stark-Elad-Bruckstein-Ricaud-Torr\'{e}sani Uncertainty Principle"*, `arXiv:2406.08504v2`.

## Formalization Notes

- **Author**: K. Mahesh Krishna
- **Source**: `arXiv:2406.08504v2` (`https://arxiv.org/abs/2406.08504`)

None.

## Source & Attribution

- **Title**: *Noncommutative Donoho-Stark-Elad-Bruckstein-Ricaud-Torr\'{e}sani Uncertainty Principle*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2024 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08504 (`arXiv:2406.08504v2`, version `arXiv:2406.08504v2`); arXiv math.OA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, construction, lemma, theorem, and conjecture in the compiled preprint `arXiv:2406.08504v2` (`UNCERTAINTY.tex`) is formalized inside `namespace Papers.arxiv_2406_08504` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved assumptions:

- **Section 1 (Classical Finite-Dimensional Support Uncertainty & Hilbert $C^*$-Modules)**:
  - Unitary discrete Fourier transform (`discreteFourierTransform`, `euclideanDFT`) and the Donoho–Stark uncertainty principle (`donoho_stark_uncertainty`, `donoho_stark_uncertainty_euclidean`).
  - Orthonormal basis analysis and the Elad–Bruckstein uncertainty principle (`elad_bruckstein_uncertainty`, `elad_bruckstein_uncertainty_repr`).
  - Finite Parseval frame reconstruction (`parseval_sum_inner_smul`) and the Ricaud–Torrésani uncertainty principle (`ricaud_torresani_uncertainty`).
  - Left-linear $C^*$-module inner product (`cstarLeftInner`), Paschke's noncommutative Cauchy–Schwarz inequality (`noncommutative_cauchy_schwarz`), and the standard Hilbert sequence $C^*$-module $\ell^2(\iota, \mathcal{A})$ (`CStarModule.HilbertSeq` in `PaperLib/Analysis/CStarAlgebra/HilbertSeq.lean`).
- **Section 2 (Modular Parseval Frames, Noncommutative Uncertainty & Prime-Dimension Fourier Uncertainty)**:
  - Modular Parseval frames (`IsModularParsevalFrame`) and the Frank–Larson adjointable analysis/synthesis isometry (`modularAnalysisAdjointable`) into $\ell^2(\iota, \mathcal{A})$ with norm-convergent frame reconstruction (`IsModularParsevalFrame.hasSum_reconstruction`).
  - The Noncommutative Donoho–Stark–Elad–Bruckstein–Ricaud–Torrésani uncertainty principle (`noncommutative_uncertainty_principle`, `noncommutative_uncertainty_principle_nat`, and the finite-support real form `noncommutative_uncertainty_principle_finite`, Abstract `\label{UE}`), together with strict positivity and upper bound $0 < \sup_{n, m} \|\langle \tau_n, \omega_m \rangle\|^2 \le 1$ on nonzero modules (`supModularInnerSq_pos_and_le_one`) and specialization to the classical Ricaud–Torrésani theorem at $\mathcal{A} = \mathbb{C}$ (`ricaud_torresani_of_noncommutative`).
  - Tao's prime-order uncertainty principle (`tao_uncertainty_principle`) via Chebotarev's theorem on roots of unity (`PaperLib.Analysis.Fourier.PrimeUncertainty`).
  - The $C^*$-algebra-valued discrete Fourier transform (`noncommFourierTransform`) and an unconditional proof of the concluding prime-dimension noncommutative uncertainty conjecture (`noncommutative_tao_uncertainty`, as well as `noncommutative_tao_uncertainty_cstar` without the invariant basis number assumption) via Hahn–Banach continuous linear functionals and Tao's prime-order uncertainty principle.

## Module Structure

- `Papers/arxiv_2406_08504.lean` — Top-level umbrella exporting all formalization modules.
- `Papers/arxiv_2406_08504/FiniteUncertainty.lean` — Classical Donoho–Stark, Elad–Bruckstein, and Ricaud–Torrésani uncertainty principles on finite-dimensional Hilbert spaces, with Fourier and Mercedes–Benz Parseval frame witnesses.
- `Papers/arxiv_2406_08504/ModularUncertainty.lean` — Left Hilbert $C^*$-module inner product, Paschke Cauchy–Schwarz inequality, Frank–Larson adjointable analysis/synthesis operators, main noncommutative uncertainty principle, recovery of Ricaud–Torrésani, and infinite-dimensional $M_2(\mathbb{C})$ modular frame witnesses.
- `Papers/arxiv_2406_08504/PrimeUncertainty.lean` — Prime-order Tao uncertainty principle, $C^*$-algebra-valued discrete Fourier transform, unconditional proof of the prime-dimension noncommutative uncertainty conjecture, and noncommuting $M_2(\mathbb{C})$ witnesses.
- `## Formalization Notes` — Formalization notes record (`None.`).
