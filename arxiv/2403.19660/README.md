# Discrete Linear Canonical Transform on Graphs: Uncertainty Principle and Sampling

Lean 4 formalization of the mathematical theory of Yu Zhang and Bing-Zhao Li,
*"Discrete Linear Canonical Transform on Graphs: Uncertainty Principle and Sampling"*
(`arXiv:2403.19660v1`).

## Formalization Notes

Source: Yu Zhang and Bing-Zhao Li, *"Discrete Linear Canonical Transform on Graphs: Uncertainty
Principle and Sampling"*, `arXiv:2403.19660v1`
(`elsarticle-template.tex`).

All counterexamples and amended statements below are formalized under standard Lean axioms in
`namespace Papers.arxiv_2403_19660`.

1. **Principal-branch inverse trigonometric relation on $\mathrm{SL}(2, \mathbb{R})$
   (Section 2.1, Definition 1, Eq. (5))**
   - *Source statement*: For $\mathbf{M} = \begin{bmatrix} a & b \\ c & d \end{bmatrix}$ with
     $a, b, c, d \in \mathbb{R}$ and $ad - bc = 1$, Eq. (5) writes
     $\alpha = \frac{2}{\pi}\cos^{-1}(a / \beta) = \frac{2}{\pi}\sin^{-1}(b / \beta)$ where $\beta = \sqrt{a^2 + b^2}$.
   - *Discrepancy*: Principal-branch $\arccos : [-1, 1] \to [0, \pi]$ and
     $\arcsin : [-1, 1] \to [-\pi / 2, \pi / 2]$ coincide on the unit circle $(a / \beta, b / \beta)$
     only in the first quadrant $a \ge 0 \land b \ge 0$. Whenever $a < 0$ or $b < 0$ (including
     rotation parameter matrices in Remark 2 with $\sin \alpha < 0$ or $\cos \alpha < 0$),
     $\arccos(a / \beta) \neq \arcsin(b / \beta)$.
   - *Counterexample & repair*: `exists_sl2_arccos_ne_arcsin_with_glctAngle` and
     `exists_sl2_arccos_ne_arcsin` (`Counterexamples.lean`) exhibit
     $\mathbf{M} = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix} \in \mathrm{SL}(2, \mathbb{R})$,
     for which $\beta = 1$ and $\arccos(a / \beta) = \pi / 2 \neq -\pi / 2 = \arcsin(b / \beta)$.
     In `GLCT.lean`, `glctAngle` is defined via `Complex.arg (a + b * I)`, satisfying
     `cos_glctAngle` and `sin_glctAngle` globally on $\mathrm{SL}(2, \mathbb{R})$ and agreeing
     with $\arccos(a / \beta)$ for $b \ge 0$ (`glctAngle_eq_arccos_of_nonneg`) and with
     $\arcsin(b / \beta)$ for $a \ge 0$ (`glctAngle_eq_arcsin_of_nonneg`).

2. **Spectral-dissipation condition for non-vanishing sampled vertex energy
   (Section 3.3, unnumbered display)**
   - *Source statement*: For a unit graph signal with spectral energy concentration
     $(\eta^{\mathbf{M}})^2 < 1$ on $\mathcal{F}$, Subsection 3.3 states that checking
     $1 - \lambda_{\max}(\mathbf{B}^{\mathbf{M}} \bar{\mathbf{D}} \mathbf{B}^{\mathbf{M}}) > (\eta^{\mathbf{M}})^2$
     ensures $\zeta^2 \neq 0$ (non-zero energy on the sampled vertex set $\mathcal{S}$).
   - *Discrepancy*: The right-hand side omits $1 -$, comparing
     $1 - \lambda_{\max}(\mathbf{B}^{\mathbf{M}} \bar{\mathbf{D}} \mathbf{B}^{\mathbf{M}})$
     against spectral concentration $(\eta^{\mathbf{M}})^2$ rather than spectral dissipation
     $1 - (\eta^{\mathbf{M}})^2$. Under the printed inequality, $\zeta^2 = 0$ remains possible
     whenever $(\eta^{\mathbf{M}})^2 \le \lambda_{\max}(\mathbf{B}^{\mathbf{M}} \bar{\mathbf{D}} \mathbf{B}^{\mathbf{M}}) < 1 - (\eta^{\mathbf{M}})^2$.
   - *Counterexample & repair*: `exists_glct_dissipation_printed_cond_with_zero_vertexSpread`
     (`Counterexamples.lean`) constructs a two-vertex unitary GLCT operator via `glctUnitary`,
     nonempty proper subsets $\mathcal{S} = \{0\}$ and $\mathcal{F} = \{0\}$, and a unit signal
     $\mathbf{x}$ with $\lambda_{\max}(\mathbf{B}^{\mathbf{M}} \bar{\mathbf{D}} \mathbf{B}^{\mathbf{M}}) = 9 / 25 \in (0, 1)$,
     $(\eta^{\mathbf{M}})^2 = 9 / 25 \in (0, 1)$, and
     $1 - \lambda_{\max}(\mathbf{B}^{\mathbf{M}} \bar{\mathbf{D}} \mathbf{B}^{\mathbf{M}}) = 16 / 25 > 9 / 25 = (\eta^{\mathbf{M}})^2$,
     yet $\zeta^2 = 0$. In `UncertaintyPrinciple.lean`,
     `vertexSpread_sq_pos_of_one_sub_localizationMaxEig_gt` proves from the upper-left inequality
     of Theorem 1 that
     $1 - \lambda_{\max}(\mathbf{B}^{\mathbf{M}} \bar{\mathbf{D}} \mathbf{B}^{\mathbf{M}}) > 1 - (\eta^{\mathbf{M}})^2$
     (equivalently $(\eta^{\mathbf{M}})^2 > \lambda_{\max}(\mathbf{B}^{\mathbf{M}} \bar{\mathbf{D}} \mathbf{B}^{\mathbf{M}})$)
     guarantees $\zeta^2 > 0$.

3. **Pseudoinverse singular values and Frobenius norm in MinFro / MinPinv / Table 1
   (Section 4.4, Strategy 1 Eq. (26), Strategy 5 Eq. (30), and Table 1 Rows 1 & 5)**
   - *Source statement*: Strategy 5 (MinPinv, Eq. (30)) writes
     $\lambda_i(\mathbf{B}^{\mathbf{M}} \mathbf{D} \mathbf{B}^{\mathbf{M}}) = \sigma_i^2(\mathbf{B}^{\mathbf{M}} \mathbf{D}) = \sigma_i^2(\mathbf{\Sigma}_{\mathcal{F}} \mathbf{O}^{\mathbf{M}} \mathbf{D}) = \sigma_i^2(\mathbf{P})$
     for $\mathbf{P} = (\mathbf{D} \mathbf{O}^{-\mathbf{M}}_{|\mathcal{F}|})^{\dagger}$; Strategy 1
     (MinFro, Eq. (26)) and Table 1 Row 1 equate A-optimal minimization of
     $\mathrm{tr}[(\mathbf{B}^{\mathbf{M}} \mathbf{D} \mathbf{B}^{\mathbf{M}})^{-1}]$ and
     $\|\mathbf{P}\|_F$ with $\min_{\mathbf{D}} \|\mathbf{\Sigma}_{\mathcal{F}} \mathbf{O}^{\mathbf{M}} \mathbf{D}\|_F$;
     and Table 1 Row 5 pairs E-optimal $\min \|(\mathbf{D} \mathbf{B}^{\mathbf{M}})^{\dagger}\|_2$
     with $\min \sum_{i=1}^{|\mathcal{F}|} \sigma_i^2(\mathbf{\Sigma}_{\mathcal{F}} \mathbf{O}^{\mathbf{M}} \mathbf{D})$.
   - *Discrepancy*: For a qualified sampling operator $\mathbf{D}$, the nonzero singular values of
     $\mathbf{P} = (\mathbf{D} \mathbf{O}^{-\mathbf{M}}_{|\mathcal{F}|})^{\dagger}$ are the
     reciprocals $\sigma_i(\mathbf{D} \mathbf{O}^{-\mathbf{M}}_{|\mathcal{F}|})^{-1}$ rather than
     $\sigma_i(\mathbf{\Sigma}_{\mathcal{F}} \mathbf{O}^{\mathbf{M}} \mathbf{D}_{\mathcal{S}})$.
     Consequently, $\|\mathbf{\Sigma}_{\mathcal{F}} \mathbf{O}^{\mathbf{M}} \mathbf{D}_{\mathcal{S}}\|_F^2 = \sum_{i=1}^{|\mathcal{F}|} \sigma_i^2(\mathbf{D} \mathbf{O}^{-\mathbf{M}}_{|\mathcal{F}|}) = \mathrm{tr}(\mathbf{B}^{\mathbf{M}} \mathbf{D}_{\mathcal{S}} \mathbf{B}^{\mathbf{M}})$
     is the T-optimal / MaxSig quantity (which is maximized in Eq. (32) and Table 1 Row 7), and
     minimizing it reverses preferences relative to minimizing $\|\mathbf{P}\|_F$, the reduced
     inverse-Gram trace $\mathrm{tr}((\mathbf{O}^{\mathbf{M}}_{\mathcal{F}} \mathbf{D}_{\mathcal{S}} \mathbf{O}^{-\mathbf{M}}_{\mathcal{F}})^{-1})$,
     and $\|(\mathbf{D} \mathbf{B}^{\mathbf{M}})^{\dagger}\|_2$.
   - *Counterexample & repair*: `exists_glct_sampling_objective_discrepancy` and
     `exists_optimalSampling_objective_reversal` (`Counterexamples.lean`) exhibit a three-vertex
     unitary GLCT operator, proper spectral support $\mathcal{F} = \{0\}$, and two qualified
     single-vertex sampling operators $\mathbf{D}_1, \mathbf{D}_2$ where $\mathbf{D}_1$ strictly
     minimizes $\|\mathbf{P}\|_F^2$, $\mathrm{tr}((\mathbf{O}^{\mathbf{M}}_{\mathcal{F}} \mathbf{D}_{\mathcal{S}} \mathbf{O}^{-\mathbf{M}}_{\mathcal{F}})^{-1})$,
     and $\|(\mathbf{D} \mathbf{B}^{\mathbf{M}})^{\dagger}\|_2$, whereas $\mathbf{D}_2$ strictly
     minimizes $\|\mathbf{\Sigma}_{\mathcal{F}} \mathbf{O}^{\mathbf{M}} \mathbf{D}_{\mathcal{S}}\|_F^2$,
     and $\sigma_0^2(\mathbf{\Sigma}_{\mathcal{F}} \mathbf{O}^{\mathbf{M}} \mathbf{D}_{\mathcal{S}_1}) \neq \sigma_0^2(\mathbf{P}_1)$.
     In `OptimalSampling.lean`, `aOptimalTraceInv_eq_minFroPinvSq` and
     `minFroPinvSq_eq_minPinvSumSq` establish
     $\mathrm{tr}((\mathbf{O}^{\mathbf{M}}_{\mathcal{F}} \mathbf{D}_{\mathcal{S}} \mathbf{O}^{-\mathbf{M}}_{\mathcal{F}})^{-1}) = \|\mathbf{P}\|_F^2 = \sum_i \sigma_i^2(\mathbf{P})$,
     `eOptimalOpNorm_le_iff_maxSigMinVal_le` proves E-optimality is equivalent to MaxSigMin
     (Eq. (31), Table 1 Row 6), and `tOptimalTrace_eq_sum_norm_sq_spectralDiag_mul` together with
     `tOptimalTrace_eq_maxSigSumSq` proves
     $\mathrm{tr}(\mathbf{B}^{\mathbf{M}} \mathbf{D}_{\mathcal{S}} \mathbf{B}^{\mathbf{M}}) = \|\mathbf{\Sigma}_{\mathcal{F}} \mathbf{O}^{\mathbf{M}} \mathbf{D}_{\mathcal{S}}\|_F^2 = \sum_i \sigma_i^2(\mathbf{D} \mathbf{O}^{-\mathbf{M}}_{|\mathcal{F}|})$.

## Source & Attribution

- **Title**: *Discrete Linear Canonical Transform on Graphs: Uncertainty Principle and Sampling*
- **Author(s)**: Yu Zhang, Bing-Zhao Li
- **Copyright**: Copyright © 2024 Yu Zhang, Bing-Zhao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19660 (`arXiv:2403.19660v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside in `namespace Papers.arxiv_2403_19660` and depend exclusively on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems or unproved conjecture hypotheses.

- **Formalized scope (Sections 2–4 and Appendices A–B)**: every compiled definition, lemma,
  theorem, mathematical remark, noisy recovery error bound, optimal experimental design
  equivalence (Strategies 1–7 and Table 1), and the greedy sampling set selection procedure
  (Algorithm 1) in `elsarticle-template.tex` (`arXiv:2403.19660v1`),
  stated on canonical finite-dimensional complex Euclidean spaces (`EuclideanSpace ℂ ι`),
  $\mathrm{SL}(2, \mathbb{R})$ parameter matrices (`Matrix.SpecialLinearGroup (Fin 2) ℝ`),
  unitary matrices (`Matrix.unitaryGroup ι ℂ`), and Moore–Penrose pseudoinverses (`Matrix.pinv`).
- **Empirical boundary (Section 5)**: Section 5 reports numerical simulations and dataset
  experiments (GSPBox reconstructions on a 500-node sensor network and Roman vehicular traffic,
  thresholded blog classification, and $K$-means clustering with silhouette plots on the IEEE
  118-bus power grid) containing no mathematical theorems and is not formalized.
- **Statement discrepancies**: three compiled formula discrepancies in Section 2.1 Eq. (5),
  Section 3.3, and Section 4.4 (Eq. (26), Strategy 5, and Table 1) are documented in `## Formalization Notes`
  alongside explicit finite-dimensional counterexamples and amended statements.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_19660/GLCT.lean` | Section 2 & Subsection 3.1: $\mathrm{SL}(2, \mathbb{R})$ parameter map (`glctScale`, `glctChirp`, `glctAngle`), three-stage unitary GLCT & IGLCT (`glctMatrix`, `glctInvMatrix`, `glctUnitary`, `glctTransform`, `iglctTransform`), GFRFT/GFT specializations (Remark 2), localization projectors (`vertexProj`, `spectralDiag`, `spectralProj`), and rectangular sampling/interpolation (`samplingMatrix`, `sampledSignal`, `interpRecovery`). |
| `Papers/arxiv_2403_19660/UncertaintyPrinciple.lean` | Section 3 & Appendices A–B: joint vertex-spectral perfect localization and unit-eigenvalue/norm equivalences (Lemma 1), spherical angular distance triangle inequality, GLCT `Real.arccos` and upper-right curve bounds (Lemma 2), four-corner admissible region and boundary attainability (Theorem 1), and spectral-dissipation sampling bounds (Subsection 3.3). |
| `Papers/arxiv_2403_19660/SamplingRecovery.lean` | Subsections 4.1–4.3: $\mathbf{M}$-bandlimited signal subspace (`bandlimitedSubspace`, Definition 2), span and idempotent-projection characterization of perfect recovery (Theorem 2), operator-norm vertex-projector inversion, Moore–Penrose pseudoinverse factorization and full-rank recovery (Theorem 3 & Remark 4), and sampled GLCT shift operators (Theorem 4). |
| `Papers/arxiv_2403_19660/OptimalSampling.lean` | Subsection 4.4: noisy sampling perturbation bounds, reduced bandlimited Gram matrix (`sampledGramMatrix`), A-, D-, E-, and T-optimal design equivalences across Strategies 1–7 and Table 1, and greedy subset selection (`greedySamplingStep`, `greedySamplingSet`, Algorithm 1). |
| `Papers/arxiv_2403_19660/Counterexamples.lean` | Explicit counterexamples on canonical carriers for the three statement discrepancies in `## Formalization Notes` and a joint non-degenerate `Fin 3` witness simultaneously satisfying the hypotheses of Sections 2–4. |
| `Papers/arxiv_2403_19660.lean` | Top-level umbrella module re-exporting all five modules. |
