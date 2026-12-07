# The Atmospheric Ekman Spiral for Piecewise-Uniform Eddy Viscosity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author:** Eduard Stefanescu
* **Source:** `arXiv:2409.04052v1` (*Physica Scripta*, DOI: `10.1088/1402-4896/ad6d1b`, 2024)
* **Umbrella module:** `Papers.arxiv_2409_04052` (`Papers/arxiv_2409_04052.lean`)

## Formalization Notes

**Paper:** Eduard Stefanescu, *The atmospheric Ekman spiral for piecewise-uniform eddy viscosity*, `arXiv:2409.04052v1` (*Physica Scripta*, DOI: `10.1088/1402-4896/ad6d1b`, 2024).

All main theorems of `arXiv:2409.04052v1` hold mathematically. During formalization of the compiled source (`maintext.tex`), we recorded the following display and statement discrepancies, each paired with a Lean counterexample satisfying all standing and local assumptions of the paper ($0 < a_1 < \dots < a_{N-1}$, $l_k > 0$, $l_j \ne l_{j+1}$, and $\psi_g \ne 0$) together with the amended statement.

---

### 1. Uppermost-Interface Exponent Sign in Equations (3.8) and (3.9)

* **Source location:** `arXiv:2409.04052v1`, Section 3.1.1, `\label{321}` (`maintext.tex`, line 342) and `\label{323}` (`maintext.tex`, line 351).
* **Description:** After applying the high-altitude condition $A_{N-1,0} = 0$, the $(N - 1)$-st continuity equation in `\eqref{321}` and the $(N - 1)$-st diffusive flux equation in `\eqref{323}` write the right-hand sides with a positive exponent $e^{\frac{(1+i)a_{N-1}}{l_{N-1}}} = \beta_{N-1}$:
  $$A_{N-2,0} e^{\frac{(1+i)a_{N-1}}{l_{N-2}}} + A_{N-2,1} e^{-\frac{(1+i)a_{N-1}}{l_{N-2}}} = A_{N-1,1} e^{\frac{(1+i)a_{N-1}}{l_{N-1}}},$$
  $$l_{N-2} A_{N-2,0} e^{\frac{(1+i)a_{N-1}}{l_{N-2}}} - l_{N-2} A_{N-2,1} e^{-\frac{(1+i)a_{N-1}}{l_{N-2}}} = -l_{N-1} A_{N-1,1} e^{\frac{(1+i)a_{N-1}}{l_{N-1}}}.$$
  In the piecewise ansatz `\eqref{318}` (line 325), the decaying mode on $[a_{N-1}, \infty)$ is $A_{N-1,1} e^{-\frac{(1+i)z}{l_{N-1}}} + \psi_g$, so the interface evaluation at $z = a_{N-1}$ carries the negative exponent $\hat{\beta}_{N-1} = e^{-\frac{(1+i)a_{N-1}}{l_{N-1}}}$, which is the factor used immediately below in rows $N$ and $2N - 1$ (0-indexed: rows $N - 1$ and $2N - 2$) of the $2N \times 2N$ matrix $\mathcal{M}$ (lines 367 and 371).
* **Counterexample:** `EkmanSpiral.multiJumpCoeffs_last_interface_ne_pos_exp_counterexample` (`Papers/arxiv_2409_04052/MultiJumpSolution.lean`) shows at $(N, a_1, l_0, l_1, \psi_g) = (2, 1, 1, 2, 1)$ ($a_1 > 0$, $l_0, l_1 > 0$, $l_0 \ne l_1$, $\psi_g \ne 0$) that the unique boundary-value solution $A = \mathrm{multiJumpCoeffs}\, 1\, ![1]\, ![1, 2]\, 1$ does not satisfy either positive-exponent uppermost-interface equation.
* **Amended statement:** `EkmanSpiral.multiJumpSystemMatrix_mulVec_eq_scalar_iff` and `EkmanSpiral.multiJumpSystemMatrix_mulVec_eq_iff` (`Papers/arxiv_2409_04052/MultiJumpSolution.lean`) establish the exact equivalence between $\mathcal{M}\mathbf{A} = \mathbf{b}$ and the interface continuity and flux equations with $\hat{\beta}_{N-1} = e^{-\frac{(1+i)a_{N-1}}{l_{N-1}}}$.

---

### 2. Omitted Determinant Prefactor in the Transfer Matrix Equation (3.21)

* **Source location:** `arXiv:2409.04052v1`, Section 3.2.3, `\label{2N}` (`maintext.tex`, lines 590–595).
* **Description:** Equation `\eqref{2N}` writes
  $$A_k^{-1} B_k = \begin{bmatrix} -\hat{\alpha}_{k-1}\beta_k (l_k + l_{k-1}) & \hat{\alpha}_{k-1}\hat{\beta}_k (l_k - l_{k-1}) \\ \alpha_{k-1}\beta_k (l_k - l_{k-1}) & -\alpha_{k-1}\hat{\beta}_k (l_k + l_{k-1}) \end{bmatrix},$$
  omitting division by $\det(A_k) = -2 l_{k-1}$ (noted on line 574). The displayed $2 \times 2$ matrix equals $(-2 l_{k-1}) A_k^{-1} B_k$. Because $-2 l_{k-1} \ne 0$ for $l_{k-1} > 0$, this nonzero scalar factor does not affect the non-vanishing of $\lambda_{0,0} + \lambda_{0,1}$ in Theorem 3.3. (In intermediate proof displays of Sections 3.2.2–3.2.3, line 528 writes $l_0 l_1$ for $l_1 l_2$ in the nonzero prefactor exponent denominator, line 529 writes $-l_1 + l_0$ for $l_1 - l_0$ in $y$ whereas line 553 uses $|y/x| > 1$ from the true exponent, line 547 writes $2 l_0 l_1 l_2$ for $2 l_0 l_1 l_2^2$, lines 579 and 587 write $(A_{1,0}, A_{1,1})^T$ and $A_{2,1}$ for $(A_{0,0}, A_{0,1})^T$ and $A_{n,1}$, and lines 605 and 626 write $w_k - y_k$ for $w_k + y_k$ from line 625.)
* **Counterexample:** `EkmanSpiral.stepTransferMatrix_ne_paperUnscaled_counterexample` (`Papers/arxiv_2409_04052/TransferMatrices.lean`) verifies at $(a_1, l_0, l_1) = (1, 1, 2)$ ($a_1 > 0$, $l_0, l_1 > 0$, $l_0 \ne l_1$) that $A_1^{-1} B_1$ (`EkmanSpiral.stepTransferMatrix 1 1 2`) differs from the unscaled matrix (`EkmanSpiral.paperUnscaledTransferMatrix 1 1 2`).
* **Amended statement:** `EkmanSpiral.stepTransferMatrix_apply_zero_zero`, `EkmanSpiral.stepTransferMatrix_apply_zero_one`, `EkmanSpiral.stepTransferMatrix_apply_one_zero`, `EkmanSpiral.stepTransferMatrix_apply_one_one`, and `EkmanSpiral.neg_two_smul_stepTransferMatrix_eq_paperUnscaled` (`Papers/arxiv_2409_04052/TransferMatrices.lean`) give the exact entries of $A_k^{-1} B_k$ and the identity $(-2 l_{k-1}) A_k^{-1} B_k = \mathrm{paperUnscaledTransferMatrix}$, while `EkmanSpiral.multiJump_step_sum_eq` and `EkmanSpiral.multiJump_step_sum_ne_zero_of_ratio_lt` prove the inductive column-sum identity and perturbation criterion with $w_k + y_k$.

---

### 3. Surface Derivative Formula and $(\alpha, \beta)$ Definition in Section 4.1

* **Source location:** `arXiv:2409.04052v1`, Section 4.1 (`maintext.tex`, lines 664–668).
* **Description:** Line 664 writes $\psi'(z) = (1 + i)(A + B)$ for $0 \le z < h$, and line 668 defines $\alpha := (1 + i)e^h$ and $\beta := (1 - i)e^{-h}$ in
  $$\tan(\gamma_0) = \frac{\alpha^2 - \beta^2 + 2\alpha\beta\sin(2h)}{\alpha^2 - \beta^2 - 2\alpha\beta\sin(2h)}.$$
  Differentiating $\psi(z) = A e^{(1+i)z} + B e^{-(1+i)z} + \psi_g$ on $[0, h)$ yields $\psi'(z) = (1 + i)(A e^{(1+i)z} - B e^{-(1+i)z})$, so at the bottom boundary $\psi'(0) = (1 + i)(A - B)$ rather than $(1 + i)(A + B) = -(1 + i)\psi_g$. In line 668, the imaginary unit $i$ is a misprint for the real viscosity parameter $l$: substituting the real parameters $\alpha = (1 + l)e^h$ and $\beta = (1 - l)e^{-h}$ yields the real formula `\eqref{defl}` in Section 5.2 (line 757), whereas literal evaluation with $\alpha_c = (1 + i)e^h$ and $\beta_c = (1 - i)e^{-h}$ yields a complex number with nonzero imaginary part.
* **Counterexamples:**
  * `EkmanSpiral.deriv_oneJumpPsi_zero_ne_one_add_I_mul_add` (`Papers/arxiv_2409_04052/DeflectionAngle.lean`) shows at $(h, l, \psi_g) = (1, 2, 1)$ ($h > 0$, $l > 0$, $l \ne 1$, $\psi_g \ne 0$) that $\psi'(0) \ne (1 + i)(A + B)$.
  * `EkmanSpiral.literal_complex_alpha_beta_ratio_im_ne_zero` and `EkmanSpiral.literal_complex_alpha_beta_ratio_ne_surfaceDeflectionTan` (`Papers/arxiv_2409_04052/DeflectionAngle.lean`) show at $(h, l) = (\pi / 8, 2)$ ($h > 0$, $l > 0$, $l \ne 1$) that the literal complex $(\alpha_c, \beta_c)$ ratio has strictly negative imaginary part and does not equal $\tan(\gamma_0)$.
* **Amended statements:** `EkmanSpiral.deriv_oneJumpPsi_of_lt` and `EkmanSpiral.deriv_oneJumpPsi_zero` (`Papers/arxiv_2409_04052/OneJumpSolution.lean`) prove $\psi'(0) = (1 + i)(A - B)$, and `EkmanSpiral.surfaceDeflectionTan_eq_alpha_beta`, `EkmanSpiral.deriv_oneJumpPsi_zero_im_div_re_eq_surfaceDeflectionTan`, and `EkmanSpiral.tendsto_ekmanDeflectionTan_oneJumpPsi_zero` (`Papers/arxiv_2409_04052/DeflectionAngle.lean`) prove the surface deflection formula with $\alpha = (1 + l)e^h$ and $\beta = (1 - l)e^{-h}$.

---

### 4. Limit Subscript Misprint in the Large-Viscosity Asymptotics

* **Source location:** `arXiv:2409.04052v1`, Section 5.2 (`maintext.tex`, line 781).
* **Description:** Within the $l \to \infty$ derivation (lines 779–782), the intermediate display prints
  $$\lim_{l \to 0} \tan(\gamma_0) = \frac{\sinh(2h) - \sin(2h)}{\sinh(2h) + \sin(2h)},$$
  with subscript $l \to 0$ in place of $l \to \infty$.
* **Counterexample:** `EkmanSpiral.tendsto_surfaceDeflectionTan_l_zero` and `EkmanSpiral.smallViscosityLimitTan_ne_largeViscosityLimitTan_pi_div_eight` (`Papers/arxiv_2409_04052/DeflectionAngle.lean`) establish that at $h = \pi / 8 > 0$, $\lim_{l \to 0} \tan(\gamma_0) = \frac{\sinh(\pi/4) + \sin(\pi/4)}{\sinh(\pi/4) - \sin(\pi/4)}$, which is strictly greater than $1$, whereas $\frac{\sinh(\pi/4) - \sin(\pi/4)}{\sinh(\pi/4) + \sin(\pi/4)} < 1$.
* **Amended statement:** `EkmanSpiral.tendsto_surfaceDeflectionTan_l_atTop` (`Papers/arxiv_2409_04052/DeflectionAngle.lean`) proves $\lim_{l \to \infty} \tan(\gamma_0) = \frac{\sinh(2h) - \sin(2h)}{\sinh(2h) + \sin(2h)}$ for every $h > 0$.

---

### 5. Surface Deflection Range vs. Altitude-Dependent Spiral Oscillation

* **Source location:** `arXiv:2409.04052v1`, Section 5.2 (`maintext.tex`, line 784).
* **Description:** The concluding remark of Section 5.2 writes: "In every case $\gamma(z) \in (0, \frac{\pi}{2})$ which means by Equation \eqref{311}, that $\psi_g$ is to the right of $\psi_0$." As reflected by the reference to the surface wind direction $\psi_0$, the strict range $(0, \pi / 2)$ holds for the **surface** deflection angle $\gamma_0 = \lim_{z \to 0^+} \gamma(z)$, whereas the altitude-dependent angle $\gamma(z)$ oscillates in sign at positive heights as the Ekman spiral winds around the geostrophic wind vector $\psi_g$.
* **Counterexample:** `EkmanSpiral.exists_gt_jump_ekmanDeflectionAngle_notMem_Ioo` and its concrete specialization `EkmanSpiral.exists_gt_one_ekmanDeflectionAngle_notMem_Ioo` (`Papers/arxiv_2409_04052/DeflectionAngle.lean`) prove that for every $h > 0$, $l > 0$, and $\psi_g \ne 0$—and concretely at $(h, l, \psi_g) = (1, 2, 1)$—there exists an altitude $z > h$ where $\Re(\psi(z)/\psi_g) > 0$, $\Im(\psi(z)/\psi_g) < 0$, $\tan(\gamma(z)) < 0$, and $\gamma(z) \notin (0, \pi / 2)$.
* **Amended statements:** `EkmanSpiral.surfaceDeflectionAngle_mem_Ioo` (`Papers/arxiv_2409_04052/DeflectionAngle.lean`) proves $\gamma_0 \in (0, \pi / 2)$ for all $h > 0$ and $l > 0$, and `EkmanSpiral.tendsto_ekmanDeflectionAngle_oneJumpPsi_atTop` proves $\lim_{z \to \infty} \gamma(z) = 0$ for all $l > 0$ and $\psi_g \ne 0$.

---

### Typographical Note

* In Section 2, `\label{6}` (`maintext.tex`, line 274), the high-altitude boundary condition prints $\lim_{z \to \infty} \psi(z) = \psi_z$, a subscript misprint for the geostrophic complex velocity $\psi_g$ (written $\lim_{z \to \infty} \psi(z) = \psi_g$ on line 299 and formalized in `EkmanSpiral.HasEkmanBoundaryConditions`).

## Source & Attribution

- **Title**: *The atmospheric Ekman spiral for piecewise-uniform eddy viscosity*
- **Author(s)**: Eduard Stefanescu
- **Copyright**: Copyright © 2024 Eduard Stefanescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04052 (`arXiv:2409.04052v1`); DOI: https://doi.org/10.1088/1402-4896/ad6d1b
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete formalization of the mathematical definitions, equations, theorems, and asymptotic analyses in `arXiv:2409.04052v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no imported megatheorems or unproved conjecture hypotheses.

Specifically, we formalize:

1. **Dimensional and non-dimensional Ekman governing equations (Section 2):** the mid-latitude Coriolis parameter $f = 2\Omega\sin\theta$, the steady dimensional atmospheric Ekman system $(U - U_g)f = (\nu V')'$, $(V - V_g)f = -(\nu U')'$ with bottom no-slip and high-altitude geostrophic boundary conditions, and its exact equivalence on open altitude domains with the non-dimensional complex boundary-value problem $(K\psi')' - 2i(\psi - \psi_g) = 0$, $\psi(0) = 0$, $\lim_{z \to \infty} \psi(z) = \psi_g$.
2. **Constant-layer ODE classification and weak formulation (Sections 2 and 3.1):** complete classification of classical solutions to $l^2 \psi'' - 2i(\psi - \psi_g) = 0$ on nonempty open convex sets via linear combinations of $e^{\pm (1+i)z/l}$, high-altitude radiation characterization ($C = 0$), compactly supported $C^1$ test functions on $(0, \infty)$, weak solutions on $[0, \infty)$, interval integration by parts, and explicit $C^1$ quartic bump test functions isolating interface flux jumps.
3. **One-jump piecewise-uniform solution and weak BVP uniqueness (Sections 3.1 and 3.2.1):** exact closed-form amplitudes $(A, B, C, D)$ for $K(z) = \mathbb{I}_{[0, h)}(z) + l^2 \mathbb{I}_{(h, \infty)}(z)$, equivalence with the $4 \times 4$ boundary/interface linear system, non-vanishing of the amplitude denominator, one-sided derivatives and vanishing diffusive flux jump $-\psi_-'(h) + l^2\psi_+'(h) = 0$, global uniqueness of the weak boundary-value problem on $[0, \infty)$, and reduction at $l = 1$ to the classical constant-viscosity Ekman spiral.
4. **General $N$-layer step-function eddy viscosity, $2N \times 2N$ system, and transfer matrices (Sections 3.1.1 and 3.2):** $2 \times 2$ interface jump matrices $A_k, B_k$ and transfer products $A_1^{-1} B_1 \cdots A_n^{-1} B_n$; Theorem 3.1 ($4 \times 4$), Theorem 3.2 ($6 \times 6$), and Theorem 3.3 ($2n \times 2n$ small-jump perturbation criterion); an unconditional hyperbolic/Möbius contraction invariant $\|\lambda_{0,0}\| < \|\lambda_{0,1}\|$ proving $\lambda_{0,0} + \lambda_{0,1} \ne 0$ for arbitrary positive viscosity profiles across all $n \in \mathbb{N}$; exact invertibility of the $2N \times 2N$ system matrix $\mathcal{M}$; and global weak-BVP existence and uniqueness on $[0, \infty)$ for $N$-layer step viscosity.
5. **Surface deflection angle, non-$45^\circ$ benchmarks, and extremal limits (Sections 4 and 5):** altitude-dependent wind deflection angle $\gamma(z) = \arctan\!\left(\frac{\Im(\psi(z)/\psi_g)}{\Re(\psi(z)/\psi_g)}\right)$, L'Hôpital's-rule surface limit $\lim_{z \to 0^+} \gamma(z) = \gamma_0$, equivalence of the $(\alpha, \beta)$ and hyperbolic-trigonometric surface formulas, strict sign trichotomy around $\pi / 4$ with concrete atmospheric regimes at $l \in \{0.08, 5\}$ and $h \in \{0.35, 1.1\}$, all single-variable and iterated extremal limits ($h \to 0^+$, $h \to \infty$, $l \to 0^+$ then $h \to 0^+$ or $\infty$, and $l \to \infty$ then $h \to 0^+$ or $\infty$), confinement of $\gamma_0$ to $(0, \pi / 2)$ and full open-range achievability for $l \ne 1$, high-altitude decay $\lim_{z \to \infty} \gamma(z) = 0$, and positive-altitude spiral sign oscillation.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2409_04052/GoverningEquations.lean` | `EkmanSpiral.coriolisParam`, `EkmanSpiral.IsDimensionalEkmanSolutionOn`, `EkmanSpiral.IsComplexEkmanSolutionOn`, `EkmanSpiral.HasEkmanBoundaryConditions`, `EkmanSpiral.isDimensionalEkmanSolutionOn_iff_isComplexEkmanSolutionOn`, `EkmanSpiral.isConstantLayerSolutionOn_iff_existsUnique_ansatz`, `EkmanSpiral.IsWeakEkmanSolution` |
| Section 3.1 | `Papers/arxiv_2409_04052/OneJumpSolution.lean` | `EkmanSpiral.oneJumpViscosity`, `EkmanSpiral.oneJumpDenom_ne_zero`, `EkmanSpiral.oneJump_linear_system_iff`, `EkmanSpiral.oneJumpPsi`, `EkmanSpiral.flux_jump_oneJumpPsi`, `EkmanSpiral.isWeakEkmanSolution_oneJumpPsi`, `EkmanSpiral.eq_oneJumpPsi_of_isWeakEkmanSolution` |
| Sections 3.2.1–3.2.3 | `Papers/arxiv_2409_04052/TransferMatrices.lean` | `EkmanSpiral.leftJumpMatrix`, `EkmanSpiral.rightJumpMatrix`, `EkmanSpiral.stepTransferMatrix`, `EkmanSpiral.oneJumpLambda00_add_oneJumpLambda01_ne_zero`, `EkmanSpiral.twoJumpLambda00_add_twoJumpLambda01_ne_zero`, `EkmanSpiral.multiJumpLambda00_add_multiJumpLambda01_ne_zero`, `EkmanSpiral.exists_eps_multiJumpLambda00_add_multiJumpLambda01_ne_zero` |
| Sections 3, 3.1.1 & 3.2 (`\label{ch3}`, `\label{318}`–`\label{324}`) | `Papers/arxiv_2409_04052/MultiJumpSolution.lean` | `EkmanSpiral.multiJumpViscosity`, `EkmanSpiral.multiJumpPiecewiseAnsatz`, `EkmanSpiral.multiJumpSystemMatrix`, `EkmanSpiral.isUnit_multiJumpSystemMatrix_iff`, `EkmanSpiral.multiJumpCoeffs`, `EkmanSpiral.existsUnique_multiJump_system`, `EkmanSpiral.multiJumpPsi`, `EkmanSpiral.eq_multiJumpPsi_of_isWeakEkmanSolution` |
| Sections 4 & 5 | `Papers/arxiv_2409_04052/DeflectionAngle.lean` | `EkmanSpiral.ekmanDeflectionAngle`, `EkmanSpiral.surfaceDeflectionAngle`, `EkmanSpiral.tendsto_ekmanDeflectionAngle_oneJumpPsi_zero`, `EkmanSpiral.surfaceDeflectionAngle_gt_pi_div_four_iff`, `EkmanSpiral.tendsto_smallViscosityLimitAngle_zero`, `EkmanSpiral.tendsto_largeViscosityLimitAngle_zero`, `EkmanSpiral.exists_surfaceDeflectionAngle_eq` |
