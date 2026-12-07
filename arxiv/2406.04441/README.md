# Schrödinger Semigroups and the Hörmander Hypoellipticity Condition (`arXiv:2406.04441v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicola Garofalo and Alessandra Lunardi, *"Schrödinger semigroups and the Hörmander hypoellipticity condition"*, `arXiv:2406.04441v1` (2024), built on `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

All compiled sections and results of `arXiv:2406.04441v1` (`main.tex`, lines 1–1168) are formalized in full, including:
- Section 1 model equations (Ornstein–Uhlenbeck, degenerate Kolmogorov, and Kramers);
- Section 2 drift elimination (Lemma 2.1), complex Gaussian Fourier transforms (Proposition 2.2), Fresnel integral (Lemma 2.3), semigroup laws (Proposition 2.7), commutation (Lemma 2.5), kernel normalization (Proposition 2.8), and the Schwartz Cauchy problem (Proposition 2.4);
- Section 3 $L^2(\mathbb{R}^m)$ strongly continuous semigroup extension, infinitesimal generator $\mathscr{L}_2$, and Schwartz core (Theorem 3.1);
- Section 4 $L^1 \to L^\infty$ bound (Proposition 4.2), exponent necessity (Theorem 4.1(i)), and the sharp Beckner $L^p \to L^{p'}$ dispersive estimate (Theorem 4.1(ii), Eq. (4.1), Eq. (1.4), exact operator norm, Gaussian maximizers, and Section 1 applications Eq. (1.9), Eq. (1.13));
- Section 5 Hardy uncertainty principle (Theorem 5.1) with critical-threshold and non-commutation witnesses.

## Formalization Notes

Three minor source divergences in `main.tex` (`arXiv:2406.04441v1`) are repaired with explicit standard-Lean-axioms counterexamples while keeping all downstream theorems intact:

1. **Section 1, Kramers covariance determinant (`main.tex:429`, `arXiv:2406.04441v1`)**:
   For $Q = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, integrating $e^{sB} Q e^{sB^\star}$ from $0$ to $t$ gives $\det Q(t) = \frac{t^2}{4} + \frac{1}{8}(\cos(2t) - 1) > 0$ for $t > 0$, without the extra $\pi^2$ factor printed at `main.tex:429`.
   - Formalized repair and disproofs: `Papers.arxiv_2406_04441.det_covMatrix_kramers`, `Papers.arxiv_2406_04441.det_covMatrix_kramers_ne_pi_sq_mul` (at $t = 1$), and `Papers.arxiv_2406_04441.det_covMatrix_kramers_ne_pi_sq_mul_of_pos` (for all $t > 0$) in [ModelExamples.lean](Papers/arxiv_2406_04441/ModelExamples.lean). Downstream Hörmander condition (`hormanderCondition_kramers`) holds unchanged.

2. **Section 2, Lemma 2.3 (Eq. (2.7), `main.tex:530–536`, `arXiv:2406.04441v1`)**:
   For real symmetric positive definite $A \in \mathbb{M}_{m \times m}(\mathbb{R})$, the multidimensional Fresnel limit is $e^{i \pi m / 4} \pi^{m/2} / \sqrt{\det A}$ (with $\pi$ in the phase exponent, as used later at `main.tex:777`), rather than $e^{i m / 4} \pi^{m/2} / \sqrt{\det A}$ printed in Eq. (2.7) (`main.tex:534`).
   - Formalized repair and disproof: `Papers.arxiv_2406_04441.lemma_fresnel_quadratic` (recalling `MeasureTheory.tendsto_setIntegral_cexp_I_mul_quadratic` in `FresnelIntegral.lean`) and `Papers.arxiv_2406_04441.fresnel_phase_erratum_witness` in [SchwartzSemigroup.lean](Papers/arxiv_2406_04441/SchwartzSemigroup.lean). Downstream Proposition 2.8 holds unchanged.

3. **Section 5, spatial distortion Fourier redisguise (Eq. (5.4) and Eq. (5.5), `main.tex:1024–1037`, `arXiv:2406.04441v1`)**:
   Equations (5.4) and (5.5) write $\widehat{\psi_t}(t^{-1} K(t)^{-1} x)$ and $|\widehat{\psi_s}(s^{-1} y)| = (4\pi)^{m/2}\sqrt{\det Q(s)}\,|\mathcal{T}(s)\varphi(K(s)y)|$, implicitly identifying $(4\pi)^{-1} Q(t)^{-1} e^{tB}$ with $t^{-1} K(t)^{-1} = (4\pi)^{-1} e^{tB} Q(t)^{-1}$. Whenever $Q(t)$ and $e^{tB}$ fail to commute (already for the degenerate Kolmogorov system in $\mathbb{R}^2$ at $t = 1$), the frequency argument carries the unimodular conjugation factor $U(t)^{-1}$, where $U(t) = e^{tB} Q(t)^{-1} e^{-tB} Q(t)$ and $\det U(t) = 1$, yielding
   $$\mathcal{T}(t)\varphi(x) = (4\pi)^{-\frac{m}{2}} \frac{e^{-\frac{i \pi m}{4}}}{\sqrt{\det Q(t)}} e^{i \frac{\langle Q(t)^{-1} e^{tB} x, e^{tB} x\rangle}{4}} \widehat{\psi_t}\bigl(U(t)^{-1} t^{-1} K(t)^{-1} x\bigr),$$
   which preserves Theorem 5.1 via unimodular linear change of variables ($\det U(s) = 1$).
   - Formalized repair and disproofs: `Papers.arxiv_2406_04441.distortionConjMat`, `Papers.arxiv_2406_04441.det_distortionConjMat`, `Papers.arxiv_2406_04441.schrodingerSemigroup_fourier_redisguise`, `Papers.arxiv_2406_04441.distortionConjMat_kolmogorov_one_ne_one`, and `Papers.arxiv_2406_04441.schrodingerSemigroup_fourier_redisguise_unconjugated_ne` in [HardyUncertainty.lean](Papers/arxiv_2406_04441/HardyUncertainty.lean). Downstream Theorem 5.1 (`Papers.arxiv_2406_04441.schrodinger_hardy_uncertainty`, `schrodinger_hardy_uncertainty_L2`, `schrodinger_hardy_uncertainty_schwartz`) holds unchanged.

- **Regularity & dimension conventions**:
  - `[NeZero m]` ($m \ge 1$) in Theorem 4.1(i) and Theorem 5.1 matches the paper's positive-integer ambient dimension $m \in \mathbb{N}_{\ge 1}$ (essential since $m = 0$ fails, as witnessed by `MeasureTheory.exists_nonzero_hardy_uncertainty_gt_subsingleton`).
  - `Papers.arxiv_2406_04441.schrodingerSemigroup_unique_schwartz` makes explicit the time-continuity hypothesis `ContinuousOn f (Set.Ici 0)` into $\mathscr{S}(\mathbb{R}^m, \mathbb{C})$ up to $t = 0^+$, matching Proposition 2.4 (`main.tex:553, 609–612`).

## Module Map

- `Papers/arxiv-2406.04441.lean`: top-level module exporting all formalized paper modules.
- [Papers/arxiv_2406_04441/Defs.lean](Papers/arxiv_2406_04441/Defs.lean): covariance matrix $Q(t)$, cocycle identity, quadratic monotonicity (Lemma 2.6), Hörmander condition equivalence, generator $\mathscr{L}$, fundamental kernel $\mathcal{S}(x,y,t)$, solution operator $\mathcal{T}(t)$, and spatial distortion $K(t)$.
- [Papers/arxiv_2406_04441/DriftElimination.lean](Papers/arxiv_2406_04441/DriftElimination.lean): Lemma 2.1 (drift elimination) on $(0,\infty)$ and $\mathbb{R}$.
- [Papers/arxiv_2406_04441/ModelExamples.lean](Papers/arxiv_2406_04441/ModelExamples.lean): Ornstein–Uhlenbeck, degenerate Kolmogorov, and Kramers examples from Section 1.
- [Papers/arxiv_2406_04441/SchwartzSemigroup.lean](Papers/arxiv_2406_04441/SchwartzSemigroup.lean): Proposition 2.2, Lemma 2.3, Eq. (2.15), Lemma 2.5, Proposition 2.7, and Proposition 2.8.
- [Papers/arxiv_2406_04441/SchwartzContinuity.lean](Papers/arxiv_2406_04441/SchwartzContinuity.lean): Schwartz-space, pointwise, and initial $L^2$ continuity of $\mathcal{T}(t)$ at $t = 0$.
- [Papers/arxiv_2406_04441/CauchyProblem.lean](Papers/arxiv_2406_04441/CauchyProblem.lean): Proposition 2.4 (time derivative Eq. (2.18), existence, uniqueness, and Ornstein–Uhlenbeck witness).
- [Papers/arxiv_2406_04441/L2Semigroup.lean](Papers/arxiv_2406_04441/L2Semigroup.lean): Theorem 3.1 (part 1, Eq. (3.1), Eq. (3.2), unique strongly continuous $L^2(\mathbb{R}^m)$ extension, `TauCeti` $C_0$-semigroup wrapper, and growth bound).
- [Papers/arxiv_2406_04441/SchwartzCore.lean](Papers/arxiv_2406_04441/SchwartzCore.lean): Theorem 3.1 (part 2, generator $\mathscr{L}_2$, domain $D_2$, `TauCeti` complex generator equivalence, Schwartz core, and Ornstein–Uhlenbeck witness).
- [Papers/arxiv_2406_04441/SharpDispersive.lean](Papers/arxiv_2406_04441/SharpDispersive.lean): Proposition 4.2, Eq. (4.5), Theorem 4.1(i), Theorem 4.1(ii) (sharp Beckner bound Eq. (4.1)/Eq. (1.4), strict sharpness over Eq. (4.3), exact operator norm, Gaussian maximizer, and Section 1 applications Eq. (1.9), Eq. (1.13)).
- [Papers/arxiv_2406_04441/HardyUncertainty.lean](Papers/arxiv_2406_04441/HardyUncertainty.lean): spatial distortion redisguise Eq. (5.4) (with $U(t)^{-1}$ conjugation repair and Kolmogorov $n = 1$ disproof of the unconjugated Eq. (5.4) / Eq. (5.5) identities), Theorem 5.1, and Ornstein–Uhlenbeck critical-threshold witness.
- `PaperLib/Analysis/Fourier/FresnelIntegral.lean`: 1D and multidimensional improper Fresnel integrals.
- `PaperLib/Analysis/Fourier/ComplexDetSqrt.lean`: analytic square root of $\det A$ for symmetric complex matrices with positive semidefinite real part.
- `PaperLib/Analysis/Fourier/ComplexGaussian.lean`: complex symmetric Gaussian Fourier transform pairing (general and purely imaginary cases).
- `PaperLib/Analysis/Fourier/ExponentNecessity.lean`: $L^p \to L^q$ Fourier exponent necessity ($p \le 2$ and $q = p'$).
- `PaperLib/Analysis/Fourier/BabenkoBeckner/Tensor.lean`: multidimensional sharp Babenko–Beckner Hausdorff–Young inequality and Gaussian maximizer.
- `PaperLib/Analysis/Fourier/Uncertainty/MultidimHardy.lean`: multidimensional critical and supercritical Hardy uncertainty principles.

## Source & Attribution

- **Title**: *Schrödinger semigroups and the Hörmander hypoellipticity condition*
- **Author(s)**: Nicola Garofalo, Alessandra Lunardi
- **Copyright**: Copyright © 2024 Nicola Garofalo, Alessandra Lunardi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04441 (`arXiv:2406.04441v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
