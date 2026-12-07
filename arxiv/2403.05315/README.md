# Chebyshev Centers and Radii for Sets Induced by Quadratic Matrix Inequalities

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Amir Shakouri, Henk J. van Waarde, and M. Kanat Camlibel, *"Chebyshev centers and radii for sets induced by quadratic matrix inequalities"* (`arXiv:2403.05315v4`).

## Formalization Notes

The notes below record mathematical statements in `sn-article.tex` (`arXiv:2403.05315v4`) that require explicit non-degeneracy or scaling hypotheses to hold as stated, together with compiling counterexamples and amended theorems.

### 1. Singleton Collapse in Inner-Ball Radius Formulas (Section 3, lines 600–751; Section 4.1, lines 909–913; Section 4.5, lines 1142–1162)

- **Source locations**:
  - Lemma 12 (lines 683–691): $\mathcal{B}_{\rho}(0) \cap \mathrm{aff}(\mathcal{X}) \subseteq \mathcal{X} \iff \rho \le \sigma_*(L)\sigma_*(R)g(e_1)$ for $\mathcal{X} = \{L S R : S S^\top \le I\}$.
  - Theorem 11 (lines 610–620): $\mathrm{rad}_{\mathrm{in}}\,\mathcal{Z}_p(\Pi) = \sigma_*((\Pi|\Pi_{22})^{1/2})\sigma_p((-\Pi_{22})^{-1/2})g(e_1)$ for $\Pi \in \pmb{\Pi}_{q,p}^-$.
  - Proposition 13, equation (42) (lines 729–751): $\mathrm{rad}_{\mathrm{in}}(\Theta_L \mathcal{Z}_p(\Pi) \Theta_R) = \sigma_*(\Theta_L (-\Pi_{22})^{-1/2})\sigma_*((\Pi|\Pi_{22})^{1/2}\Theta_R)g(e_1)$ for $\Pi \in \pmb{\Pi}_{q,p}^-$.
  - Equation (55) (lines 909–913) and Proposition 18 (lines 1142–1162): the corresponding inner-ball radius formula and upper bound for $\mathcal{Z}_s(N)$.
- **Mathematical issue**: When the set collapses to a single point—specifically when $L = 0$ or $R = 0$ in Lemma 12, when $p = 0$ or $\Pi|\Pi_{22} = 0$ in Theorem 11, when $\Theta_L = 0$ or $(\Pi|\Pi_{22})^{1/2}\Theta_R = 0$ in Proposition 13, or when $N|N_{22} = 0$ in $\mathcal{Z}_s(N)$—its affine hull is that singleton $\{c\}$. Then $\mathcal{B}_{\rho}(c) \cap \mathrm{aff}(\mathcal{X}) = \{c\} \subseteq \mathcal{X}$ holds for every $\rho \ge 0$, so the set of admissible inner radii is $[0, \infty)$ (unbounded above, attaining no finite maximum), whereas the right-hand formula evaluates to $0$.
- **Formalized counterexamples and repairs (`Papers/arxiv_2403_05315/InnerApproximation.lean`, `ArxIdentification.lean`, `DataDrivenControl.lean`)**:
  - Counterexamples: `exists_counterexample_lem_ball_in` ($2 \times 2$ spectral norm with $L = 0, R = I_2, \rho = 1$), `exists_counterexample_th_2` ($\Pi = \mathrm{diag}(0, -I_2) \in \pmb{\Pi}_{2,2}^-$), `exists_counterexample_prop_3_7_rad_in` ($\Pi = \mathrm{diag}(1, 0, -1, -1) \in \pmb{\Pi}_{2,2}^-$ with $\Theta_L = I_2 \ne 0$ and $\Theta_R = \mathrm{diag}(0, 1) \ne 0$ satisfying $(\Pi|\Pi_{22})^{1/2}\Theta_R = 0$), and `exists_counterexample_prop_snr_2_singleton` ($\Phi = \mathrm{diag}(0, -1)$, $Y_+ = 0, Y_- = I_1$, giving $N|N_{22} = 0$ while $1 \le -\Phi_{22}$ and full column rank hold).
  - Adjusted formulations: `lem_ball_in` (requiring `L ≠ 0` and `R ≠ 0`), `th_2_isGreatest` / `th_2` (requiring `[NeZero p]` and `schurComplement₂₂ M ≠ 0`), `prop_3_7_rad_in_isGreatest` / `prop_3_7_rad_in` (requiring `ΘL ≠ 0` and `CFC.sqrt (schurComplement₂₂ M) * ΘR ≠ 0`), `arx_seminormInradius` (requiring `[NeZero (s₁ + s₂)]` and `schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) ≠ 0`), and `prop_snr_2_general` / `prop_snr_2` (requiring `schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) ≠ 0`).

### 2. Missing Precision-Scaling Hypothesis $I \le -\Phi_{22}$ in Experiment-Design Bounds (Section 4.5, lines 1051–1162)

- **Source locations**:
  - Proposition 17 (lines 1051–1117): $\mathrm{rad}\,\mathcal{Z}_s(N) \le \frac{\sqrt{\sigma_1(\Phi|\Phi_{22})}}{\sigma_s([Y_-^\top\ U_-^\top])} g(\mathbf{1})$.
  - Proposition 18 (lines 1142–1162): $\mathrm{rad}_{\mathrm{in}}\,\mathcal{Z}_s(N) \le \frac{\sqrt{\sigma_1(\Phi|\Phi_{22})}}{\sigma_1([Y_-^\top\ U_-^\top])}$.
- **Mathematical issue**: From $N = \begin{bmatrix} I & Y_+ \\ 0 & -D^\top \end{bmatrix} \Phi \begin{bmatrix} I & Y_+ \\ 0 & -D^\top \end{bmatrix}^\top$ with $D = \begin{bmatrix} Y_-^\top & U_-^\top \end{bmatrix}$, we have $-N_{22} = D^\top (-\Phi_{22}) D \ge \lambda_{\min}(-\Phi_{22}) D^\top D$. The proofs equate $\sigma_s(D)$ with $\sqrt{\sigma_s(-N_{22})}$ (line 1116) and $\sigma_1((-N_{22})^{1/2})$ with $\sigma_1(D)$ (line 1157). Those identities hold when $-\Phi_{22} = I$ (and yield valid upper bounds whenever $I \le -\Phi_{22}$), but fail when $-\Phi_{22} < I$, where the general valid upper bounds pick up a factor of $1 / \sqrt{\lambda_{\min}(-\Phi_{22})}$.
- **Formalized counterexample, general bounds, and repairs (`Papers/arxiv_2403_05315/DataDrivenControl.lean`)**:
  - Counterexample: `exists_counterexample_prop_snr_1_and_2` ($p = s_1 = K = 1, s_2 = 0$, $\Phi = \mathrm{diag}(1, -\frac{1}{4}) \in \pmb{\Pi}_{1,1}^-$, $Y_+ = 0, Y_- = I_1$, giving $\sigma_1(D) = \sqrt{\sigma_1(\Phi|\Phi_{22})} = 1$ while $\mathrm{rad}\,\mathcal{Z}_1(N) = \mathrm{rad}_{\mathrm{in}}\,\mathcal{Z}_1(N) = 2 > 1$).
  - General bounds (arbitrary $\Phi \in \pmb{\Pi}_{p,K}^-$ without `1 ≤ -Φ.toBlocks₂₂`): `prop_snr_1_general` and `prop_snr_2_general`, scaling the RHS by $1 / \sqrt{\lambda_{\min}(-\Phi_{22})}$.
  - Adjusted paper-RHS formulations: `prop_snr_1` and `prop_snr_2` adding the noise-precision scaling hypothesis `1 ≤ -Φ.toBlocks₂₂` (plus `schurComplement₂₂ N ≠ 0` in `prop_snr_2` as noted in §1 above).

### 3. Frobenius Norm Typo in Section 4.4 Example (lines 1025–1035)

- **Source location**: Section 4.4 (lines 1025–1035), $\Delta_P^{(2)} = \begin{bmatrix} 1 & 0 \\ 0 & 1 \end{bmatrix}$.
- **Mathematical issue**: The text states $|\Delta_P^{(2)}|_{\mathrm{F}} = 2$, whereas $\sqrt{1^2 + 0^2 + 0^2 + 1^2} = \sqrt{2}$.
- **Formalization (`Papers/arxiv_2403_05315/DataDrivenControl.lean`)**: `deltaP_spectral_vs_frobenius` proves `frobeniusSeminorm 2 2 deltaP2 = Real.sqrt 2`.

## Source & Attribution

- **Title**: *Chebyshev centers and radii for sets induced by quadratic matrix inequalities*
- **Author(s)**: Amir Shakouri, Henk J. van Waarde, M. Kanat Camlibel
- **Copyright**: Copyright © 2025 Amir Shakouri, Henk J. van Waarde, M. Kanat Camlibel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05315v4 (`arXiv:2403.05315v4`); DOI: https://doi.org/10.1007/s00498-025-00424-w
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems, propositions, lemmas, and corollaries in Sections 2–4 of `arXiv:2403.05315v4` are formalized in Lean 4 and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Foundational prerequisites (`PaperLib`)**:
  - `PaperLib/Geometry/Convex/ChebyshevCenter.lean`: Seminorm closed balls, diameters, eccentricities, Chebyshev radii and centers, affine-hull inradii, essential strict convexity (`Seminorm.IsEssentiallyStrictlyConvex`), and uniqueness of Chebyshev centers on compact convex sets.
  - `PaperLib/Analysis/Matrix/UnitarilyInvariantNorm.lean`: Matrix seminorms induced by `TauCeti.UnitarilyInvariantSeminorm`, gauge faithfulness, smallest nonzero singular values (`Matrix.minNonzeroSingularValue`), spectral bounds for pseudoinverses and matrix square roots, multiplicative weak majorization, Horn's triple product inequality, and Ziętak's characterization of essential strict convexity of unitarily invariant matrix balls.
- **Paper formalization (`Papers/arxiv_2403_05315`)**:
  - `Papers/arxiv_2403_05315/ChebyshevPrelims.lean`: Sections 2.1–2.2 & 2.4 (`Proposition 1` on Chebyshev center uniqueness and strict convexity of unitarily invariant matrix norm balls, with concrete `2 × 2` Frobenius, spectral, and nuclear norm witnesses).
  - `Papers/arxiv_2403_05315/QmiSets.lean`: Section 2.3 (QMI block classes `\pmb{\Pi}_{q,p}` and `\pmb{\Pi}_{q,p}^-`, generalized Schur complement `\Pi|\Pi_{22}`, QMI-induced sets `\mathcal{Z}_p(\Pi)`, congruence invariance, `Proposition 2(a)–(c)`, and concrete ellipsoid and coupled QMI witnesses).
  - `Papers/arxiv_2403_05315/OuterApproximation.lean`: Section 3 outer approximations (Lemmas 8–10, Theorem 7, and Proposition 13, equations (39)–(41), on Chebyshev centers, radii, diameters, and unique common center across all unitarily invariant matrix norms).
  - `Papers/arxiv_2403_05315/InnerApproximation.lean`: Section 3 inner-ball approximations (Lemma 12, Theorem 11, and Proposition 13, equation (42), with non-degeneracy guards and singleton-collapse counterexamples).
  - `Papers/arxiv_2403_05315/ArxIdentification.lean`: Sections 4.1–4.3 (ARX trajectory equations, data-consistent sets `\Sigma` and QMI equivalence, Proposition 14(a)–(c), best worst-case estimation, generalized and ordinary least-squares equivalence in Proposition 15, and affine prior knowledge).
  - `Papers/arxiv_2403_05315/DataDrivenControl.lean`: Sections 4.4–4.6 (Proposition 16 on spectral-norm robustness bounds, `2 × 2` spectral-vs-Frobenius norm comparison, Propositions 17–18 on signal-to-noise ratio bounds with both general `λ_min(-Φ_{22})` forms and precision-scaled repairs + counterexamples, and concrete noise-QMI models from Examples 1 and 2).

Three subtle boundary hypotheses omitted in `arXiv:2403.05315v4` (non-degeneracy of inner-ball sets in Section 3 / Section 4, the noise-precision scaling `I ≤ -Φ_{22}` in Propositions 17–18, and a `√2` vs `2` norm evaluation in Section 4.4) are documented with compiling counterexamples and amended statements in `## Formalization Notes`. Monte Carlo plots (`fig1.pdf`–`fig4.pdf`) in Section 4.6 illustrate empirical simulation distributions beyond the theorem statements, while the underlying noise-QMI sets and analytical formulas are formalized.
