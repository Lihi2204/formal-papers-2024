# Extended Invariant Cones as Nonlinear Normal Modes of Inhomogeneous Piecewise Linear Systems

Lean 4 formalization of the mathematical definitions, coordinate transformations, invariant cone
formulations, energy-conservation and scaling identities, Floquet monodromy block structure,
forced response extensions, and shooting/continuation equations from A. Yassine Karoui and
Remco I. Leine, *Extended invariant cones as Nonlinear Normal Modes of inhomogeneous piecewise
linear systems* (`arXiv:2407.16096`).

## Source & Attribution

- **Title**: *Extended invariant cones as Nonlinear Normal Modes of inhomogeneous piecewise linear systems*
- **Author(s)**: A. Yassine Karoui, Remco I. Leine
- **Copyright**: Copyright © 2024 A. Yassine Karoui, Remco I. Leine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16096 (`arXiv:2407.16096`, compiled from `Yassine_ArXiv_v2.tex`); DOI: https://doi.org/10.1016/j.ijnonlinmec.2025.105072; *International Journal of Non-Linear Mechanics*, Volume 174, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms and completeness**: All mathematical definitions, propositions, lemmas, and analytical derivations in Sections 2–5 and Appendix A are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Numerical figures**: The numerical continuation curves, stability bifurcation diagrams, and direct time-integration plots in Subsections 4.2, 5.1, and 5.2 are numerical illustrations in the paper; the underlying analytical equations, Jiang et al. (2004) 2-DOF oscillator matrices, linearized eigenfrequency bounds, energy-matched scaling laws, and vanishing-gap reductions are formalized and proved.
- **Discrepancies noted**: Two minor formula discrepancies in `Yassine_ArXiv_v2.tex` (missing $t^\pm$ time factors in the expanded Saad block-exponential formula of Eq. (36), and the typographical slip $t^- + t^-$ in the angular frequency formula of Subsection 4.2) are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Main Contents |
| :--- | :--- | :--- |
| [`Papers.arxiv_2407_16096.MechanicalLure`](Papers/arxiv_2407_16096/MechanicalLure.lean) | Section 2 (`Definition 1`, `Proposition 1`, Eqs. (1)–(11)) | `2CPL_n` vector fields, hyperplane continuity, rank-one jump characterization, Lur'e normal form, and bilinear multi-DOF mechanical oscillator coordinate transformation $V$. |
| [`Papers.arxiv_2407_16096.HomogeneousCones`](Papers/arxiv_2407_16096/HomogeneousCones.lean) | Section 3 (Eqs. (12)–(26)) | Homogeneous `2CPL_n` flows, crossing subsets $\Sigma^\pm$ and Lie-derivative criteria, degree-0/1 positive homogeneity of first return times and Poincaré maps, invariant cone ray iteration, Jacobian eigenvector theorem, and $(n+3)$-dimensional cone equations. |
| [`Papers.arxiv_2407_16096.AugmentedCones`](Papers/arxiv_2407_16096/AugmentedCones.lean) | Section 4 & Subsection 4.1 (Eqs. (27)–(40)) | Augmentation of autonomous inhomogeneous `2CPL_n` systems to `2CPL_{n+1}`, mechanical energy conservation and quadratic scaling, gap-length ray scaling $\beta^* = \delta / v_{\delta,s}$, Saad block-exponential MIC equivalence, periodic closure, and Floquet monodromy block structure. |
| [`Papers.arxiv_2407_16096.ForcedResponse`](Papers/arxiv_2407_16096/ForcedResponse.lean) | Section 5 (Eqs. (46)–(50)) | Harmonic phase augmentation $(z_c, z_s, z_\delta)$ to homogeneous `2CPL_{n+3}`, exact rotation-block exponential evaluation proving automatic periodicity over $t^- + t^+ = 2\pi/\Omega$, and equivalence of the $(n+6)$-dimensional forced MIC system with full extended periodicity. |
| [`Papers.arxiv_2407_16096.ShootingAndExamples`](Papers/arxiv_2407_16096/ShootingAndExamples.lean) | Subsections 4.2, 5.1–5.2 & Appendix A (Eqs. (41)–(45), (51)–(64)) | Jiang et al. (2004) 2-DOF bilinear oscillator, positive definiteness and linear eigenfrequency bounds, energy-matched cone scaling, $\delta = 0$ homogeneous limit, forced damped benchmark equations, shooting and pseudo-arclength continuation equations, and source-discrepancy counterexamples. |

## Reusable Library Modules

- `PaperLib.Analysis.Matrix.AugmentedExponential`: entire matrix $\varphi_1$ function, differential identity $\frac{\mathrm{d}}{\mathrm{d}t}(t\varphi_1(tA)) = \exp(tA)$, Saad's augmented block-matrix exponential identity, and variation-of-constants solution for affine linear ODEs.
- `PaperLib.Dynamics.HybridSystem.PiecewiseLinearCone`: general continuous two-zone piecewise linear vector fields, rank-one hyperplane jump characterization, Lur'e canonical normal form reduction, first return times, Poincaré maps, and positive-homogeneity ray iteration.

## Formalization Notes

This file documents mathematical discrepancies identified between the compiled LaTeX source
`Yassine_ArXiv_v2.tex` (`arXiv:2407.16096`) and the exact
identities verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Missing Time Factors $t^\pm$ in the Expanded Augmented Poincaré Map (Section 4.1, Eq. (36))

- **Compiled location**: `Yassine_ArXiv_v2.tex`, line 746.
- **Source statement**: Applying Saad's identity $\exp\begin{pmatrix} B & c \\ 0 & 0 \end{pmatrix} = \begin{pmatrix} e^B & \varphi_1(B) c \\ 0 & 1 \end{pmatrix}$ to $\tilde{A}^\pm = \begin{pmatrix} A^\pm & b \\ 0^\top & 0 \end{pmatrix}$, the source writes
  $$e^{t^- \tilde{A}^-} e^{t^+ \tilde{A}^+} v - v = \begin{pmatrix} e^{t^+ A^+} \bigl( e^{t^- A^-} x + \varphi_1(t^- A^-) \tilde{b} \delta \bigr) + \varphi_1(t^+ A^+) \tilde{b} \delta - x \\ 0 \end{pmatrix}.$$
- **Discrepancy**: Multiplying $\tilde{A}^\pm$ by $t^\pm$ scales both upper blocks by $t^\pm$, giving $t^\pm \tilde{A}^\pm = \begin{pmatrix} t^\pm A^\pm & t^\pm b \\ 0^\top & 0 \end{pmatrix}$. Consequently, the upper-right block of $\exp(t^\pm \tilde{A}^\pm)$ is $\varphi_1(t^\pm A^\pm)(t^\pm b) = t^\pm \varphi_1(t^\pm A^\pm) b$, so scalar factors $t^-$ and $t^+$ must multiply $\varphi_1(t^- A^-)$ and $\varphi_1(t^+ A^+)$, respectively (and on the left-hand side the factors appear in order $e^{t^+ \tilde{A}^+} e^{t^- \tilde{A}^-}$, matching Eqs. (33) and (37)).
- **Formal counterexample**: `Papers.arxiv_2407_16096.erratum_saad_time_factor_counterexample` in [`ShootingAndExamples.lean`](Papers/arxiv_2407_16096/ShootingAndExamples.lean) instantiates the valid $1$-dimensional system $A^- = A^+ = (0)$, $b = (1)$, $\delta = 1$, $x = (0)$, $t^- = 2$, $t^+ = 3$, where the true first coordinate of $\exp(t^+ \tilde{A}^+) \exp(t^- \tilde{A}^-) \begin{pmatrix} x \\ \delta \end{pmatrix} - \begin{pmatrix} x \\ \delta \end{pmatrix}$ equals $5$, whereas the untimed $\varphi_1$ expression evaluates to $2 \neq 5$.
- **Repaired formalization**: `Papers.arxiv_2407_16096.augmentedTwoSegmentMap_apply_elim` and `Papers.arxiv_2407_16096.augmentedTwoSegmentMap_sub_self_elim` in [`AugmentedCones.lean`](Papers/arxiv_2407_16096/AugmentedCones.lean) state and prove the exact identity with factors $t^-$ and $t^+$.

### 2. Typographical Slip in the Nonlinear Frequency Formula (Subsection 4.2)

- **Compiled location**: `Yassine_ArXiv_v2.tex`, line 857.
- **Source statement**: "The nonlinear frequency is obtained from the first return times $t^\pm$ by $\omega = 2\pi / (t^- + t^-)$."
- **Discrepancy**: As established in Section 4.1 (line 712, $T_s = t_s^- + t_s^+$) and Section 5 (line 1001, $t^- + t^+ = 2\pi/\Omega$), the full response period across the $\ominus$ and $\oplus$ subregions is $T = t^- + t^+$, so the angular frequency is $\omega = 2\pi / (t^- + t^+)$. Whenever $t^- \neq t^+$ (the generic asymmetric two-zone case $k_n > 0$), $2\pi / (t^- + t^-) \neq 2\pi / (t^- + t^+)$.
- **Formal counterexample**: `Papers.arxiv_2407_16096.erratum_nonlinearFrequency_counterexample` in [`ShootingAndExamples.lean`](Papers/arxiv_2407_16096/ShootingAndExamples.lean) verifies for $t^- = 1$ and $t^+ = 2$ that $\omega = 2\pi / (t^- + t^+) = 2\pi / 3 \neq \pi = 2\pi / (t^- + t^-)$.
- **Repaired formalization**: `Papers.arxiv_2407_16096.nonlinearFrequency` and `Papers.arxiv_2407_16096.two_pi_div_nonlinearFrequency` in [`ShootingAndExamples.lean`](Papers/arxiv_2407_16096/ShootingAndExamples.lean).
