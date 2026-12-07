# Formalization of `arXiv:2403.12546v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Two-Scale Effective Model for Defect-Induced Localization Transitions in Non-Hermitian Systems* by Bryn Davies, Silvio Barandun, Erik Orvehed Hiltunen, Richard V. Craster, and Habib Ammari (`arXiv:2403.12546v1`).

## Source & Attribution

- **Title**: *A two-scale effective model for defect-induced localization transitions in non-Hermitian systems*
- **Author(s)**: Bryn Davies, Silvio Barandun, Erik Orvehed Hiltunen, Richard V. Craster, Habib Ammari
- **Copyright**: Copyright © 2024 Bryn Davies, Silvio Barandun, Erik Orvehed Hiltunen, Richard V. Craster, Habib Ammari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12546 (`arXiv:2403.12546v1`); arXiv cond-mat.mes-hall (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, and counterexamples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. The formalization covers every analytical construction and result in `combined_for_arXiv.tex` (`arXiv:2403.12546v1`), including the Supplemental Material, while noting two formula discrepancies documented with compiling proofs in [Formalization Notes](#formalization-notes). Numerical plots for the 29-site illustrative examples (Figures 1–3) are outside the analytical theorem scope, though the underlying finite-$N$ Dirichlet similarity, real-spectrum, and edge-localization properties are proved for arbitrary $N \in \mathbb{N}$.

## Module Overview

- [`Papers.arxiv_2403_12546.Defs`](Papers/arxiv_2403_12546/Defs.lean): Core definitions of the infinite-lattice Hatano–Nelson Hamiltonian $(H\psi)_n = V_n\psi_n + e^{-\gamma}\psi_{n-1} + e^{\gamma}\psi_{n+1}$, single-site defect potentials $V_n = v + d\delta_{n,0}$ and $V_n = v \pm (2\sinh\gamma + \alpha\epsilon)\delta_{n,0}$, unperturbed Toeplitz symbol $f_H(s) = v - e^{\gamma}s - e^{-\gamma}s^{-1}$ (both on $\mathbb{C}$ and on `UnitAddCircle`), open elliptical skin-effect region $\mathbb{W}$, critical modified standing modes $U^{\pm}(n)$, effective long-scale envelope $f(\eta) = \exp\bigl(-\frac{\alpha}{2\cosh\gamma}\lvert\eta\rvert\bigr)$, and finite $N$-site Dirichlet tridiagonal matrices.
- [`Papers.arxiv_2403_12546.ToeplitzSkin`](Papers/arxiv_2403_12546/ToeplitzSkin.lean): Elliptical image of $S^1$ under $f_H$, circle winding number ($+1$ for $z \in \mathbb{W}$ and $0$ outside the closed ellipse when $\gamma > 0$) and Hardy-space Toeplitz Fredholm index ($-1$ on $\mathbb{W}$), diagonal gauge similarity $S_N(-\gamma) H^{(N)}(V,\gamma) S_N(\gamma) = J^{(N)}(V)$, reality of all complex eigenvalues of $H^{(N)}(V,\gamma)$, exponential boundary localization $\psi_j = e^{-\gamma j}\phi_j$, and containment of all unperturbed finite-lattice eigenvalues inside $\mathbb{W}$.
- [`Papers.arxiv_2403_12546.EffectiveModel`](Papers/arxiv_2403_12546/EffectiveModel.lean): Verification that $U^{\pm}$ are exact eigenmodes at the critical defect sizes $d = \pm 2\sinh\gamma$ with eigenvalues $E = v \pm 2\cosh\gamma$, two-scale Taylor expansion hierarchy at orders $O(1)$, $O(\epsilon)$, and $O(\epsilon^2)$ for both positive and negative defects, weak distributional formulation of $\cosh\gamma\, f_{\eta\eta} + \alpha\delta(\eta)f = \frac{\alpha^2}{4\cosh\gamma}f$ against compactly supported $C^1$ test functions, decay and $L^2(\mathbb{R})$ localization dichotomy if and only if $\alpha > 0$, Fourier transform of $f(\eta)$, and determination of the first-order eigenvalue shifts $E^{(1)} = \pm \alpha\tanh\gamma$.
- [`Papers.arxiv_2403_12546.LocalizationTransition`](Papers/arxiv_2403_12546/LocalizationTransition.lean): Closed-form infinite-lattice defect eigenstates $\psi_n^{\pm} = U^{\pm}(n)\exp(-(\kappa - \gamma)\lvert n\rvert)$ and eigenvalues $E^{\pm} = v \pm 2\cosh\kappa$ with $\kappa = \operatorname{arsinh}(\sinh\gamma + \alpha\epsilon/2)$, localization transition criterion $\psi_n^{\pm} \to 0$ as $\lvert n\rvert \to \infty$ iff $\alpha\epsilon > 0$ (and $E^{\pm} \in \mathbb{W}$ iff $-4\sinh\gamma < \alpha\epsilon < 0$), uniform $O(\epsilon)$ two-scale profile approximation for $\alpha = 1$ and macroscopic-window $O(\epsilon)$ approximation for $\alpha \in \{-1, 1\}$, repaired $O(\epsilon^3)$ eigenvalue expansion with $E^{(2)} = \pm (4\cosh^3\gamma)^{-1}$, and quantitative verification of the $O(\epsilon^2)$ coefficient discrepancy in `arXiv:2403.12546v1`.

## Formalization Notes

This document records two mathematical discrepancies identified in `combined_for_arXiv.tex` (`arXiv:2403.12546v1`, *A Two-Scale Effective Model for Defect-Induced Localization Transitions in Non-Hermitian Systems*), together with the repaired formulations and compiling verifications proved under standard Lean axioms.

### 1. Winding-Number Sign of the Unperturbed Toeplitz Symbol on $\mathbb{W}$

- **Source location**: `combined_for_arXiv.tex:141-145` (Main text, *The unperturbed skin effect*).
- **Discrepancy**: For the unperturbed symbol $f_H(s) = v - e^{\gamma}s - e^{-\gamma}s^{-1}$ with $\gamma > 0$, the text defines $\mathbb{W}$ as *"the set of all $z \in \mathbb{C}$ such that the winding number of $f_H$ around $z$ is negative."* Evaluating $f_H$ along the positively oriented unit circle $s = e^{i\theta}$ gives
  $$f_H(e^{i\theta}) = (v - 2\cosh\gamma\cos\theta) - i(2\sinh\gamma\sin\theta).$$
  For $\gamma > 0$, as $\theta$ increases from $0$ to $2\pi$, $f_H(e^{i\theta})$ traverses the ellipse $\bigl(\frac{\operatorname{Re} z - v}{2\cosh\gamma}\bigr)^2 + \bigl(\frac{\operatorname{Im} z}{2\sinh\gamma}\bigr)^2 = 1$ **counterclockwise** (passing $v - 2\cosh\gamma$, $v - 2i\sinh\gamma$, $v + 2\cosh\gamma$, $v + 2i\sinh\gamma$ in sequence). Consequently, around every interior point $z \in \mathbb{W}$, the standard complex winding number $\operatorname{wind}(f_H - z)$ is **$+1$** (strictly positive), while the Hardy-space Toeplitz operator $T_{f_H - z}$ has Fredholm index $-\operatorname{wind}(f_H - z) = -1 < 0$. Outside the closed ellipse, $\operatorname{wind}(f_H - z) = 0$.
- **Lean verification & repair**:
  - `Papers.arxiv_2403_12546.skinRegion` defines $\mathbb{W}$ directly as the open interior of the ellipse $\bigl(\frac{\operatorname{Re} z - v}{2\cosh\gamma}\bigr)^2 + \bigl(\frac{\operatorname{Im} z}{2\sinh\gamma}\bigr)^2 < 1$.
  - `Papers.arxiv_2403_12546.circleWindingNumber_toeplitzSymbolCircle_sub_of_mem_skinRegion` proves $\operatorname{wind}(f_H - z) = +1$ for all $z \in \mathbb{W}$ and $\gamma > 0$, and `Papers.arxiv_2403_12546.index_continuousToeplitz_sub_of_mem_skinRegion` proves $\operatorname{ind}(T_{f_H - z}) = -1$.
  - `Papers.arxiv_2403_12546.circleWindingNumber_toeplitzSymbolCircle_sub_eq_one_iff` and `Papers.arxiv_2403_12546.erratum_windingNumber_nonneg` verify that for $\gamma > 0$ and any $z \notin f_H(S^1)$, $\operatorname{wind}(f_H - z) = 1 \iff z \in \mathbb{W}$ and $0 \le \operatorname{wind}(f_H - z)$ everywhere off the boundary ellipse.

### 2. Second-Order $O(\epsilon^2)$ Eigenvalue Coefficient in the Asymptotic Expansion

- **Source location**: `combined_for_arXiv.tex:183-186` (Eq. (8)), `350, 367, 387, 395` (Supplemental Material, Section 1, Eqs. (34), (38), (44)), and `459, 468, 482` (Supplemental Material, Section 2, Eqs. (56), (58), (61)).
- **Discrepancy**: For the infinite-lattice Hatano–Nelson operator $(H\psi)_n = V_n\psi_n + e^{-\gamma}\psi_{n-1} + e^{\gamma}\psi_{n+1}$ with single defect $V_n = v \pm (2\sinh\gamma + \alpha\epsilon)\delta_{n,0}$ and $\alpha \in \{-1, 1\}$, the paper writes the eigenvalue expansion
  $$E = v \pm 2\cosh\gamma \pm \epsilon\alpha\tanh\gamma \pm \epsilon^2 \frac{1}{4\cosh\gamma} + O(\epsilon^3).$$
  Solving the exact infinite-lattice eigenvalue equation $H\psi^{\pm} = E^{\pm}\psi^{\pm}$ with $\psi_n^{\pm} = U^{\pm}(n)\exp(-(\kappa - \gamma)\lvert n\rvert)$ and $\kappa = \operatorname{arsinh}(\sinh\gamma + \alpha\epsilon/2)$ yields the closed-form eigenvalue
  $$E^{\pm}(\epsilon) = v \pm 2\cosh\kappa = v \pm \sqrt{4 + (2\sinh\gamma + \alpha\epsilon)^2}.$$
  Expanding around $\epsilon = 0$ for $\alpha^2 = 1$ gives
  $$E^{\pm}(\epsilon) = v \pm 2\cosh\gamma \pm \epsilon\alpha\tanh\gamma \pm \epsilon^2 \frac{1}{4\cosh^3\gamma} + O(\epsilon^3).$$
  The true $O(\epsilon^2)$ coefficient is $\pm \frac{1}{4\cosh^3\gamma}$ rather than $\pm \frac{1}{4\cosh\gamma}$ (arising directly from the $O(\epsilon^2)$ term in $\kappa = \operatorname{arsinh}(\sinh\gamma + \alpha\epsilon/2)$), whereas the leading-order decay rate of the envelope with $\eta = \epsilon n$ remains $\frac{\alpha}{2\cosh\gamma}$ (as proved in `Papers.arxiv_2403_12546.exactDefectEigenvectorPlus_asymptotic_uniform`). In the two-scale derivation (Supplemental Material, Eqs. (20) and (25)–(26) in Section 1, and Eqs. (49) and (52)–(53) in Section 2), omitting the inhomogeneous $O(\epsilon)$ short-scale correction when assuming $\Psi^{(1)}(\eta, n)$ has the same separable form as $\Psi^{(0)}(\eta, n)$ accounts for the missing $\cosh^{-2}\gamma$ factor in $E^{(2)}$. For any $\gamma > 0$, $\cosh\gamma > 1$, so $\frac{1}{4\cosh^3\gamma} \neq \frac{1}{4\cosh\gamma}$.
- **Lean verification & repair**:
  - `Papers.arxiv_2403_12546.hatanoNelsonOp_exactDefectEigenvectorPlus` and `Papers.arxiv_2403_12546.hatanoNelsonOp_exactDefectEigenvectorMinus` verify that $\psi^{\pm}$ are exact eigenstates of the infinite-lattice operator with eigenvalues $E^{\pm}(\epsilon) = v \pm 2\cosh\kappa$.
  - `Papers.arxiv_2403_12546.exactDefectEigenvaluePlus_asymptotic_expansion` and `Papers.arxiv_2403_12546.exactDefectEigenvalueMinus_asymptotic_expansion` prove the repaired $O(\epsilon^3)$ asymptotic expansions with $O(\epsilon^2)$ coefficient $\pm \frac{1}{4\cosh^3\gamma}$.
  - `Papers.arxiv_2403_12546.erratum_second_order_eigenvalue_discrepancy` proves that for every $\gamma > 0$ and $\alpha^2 = 1$, $\frac{1}{4\cosh^3\gamma} \neq \frac{1}{4\cosh\gamma}$ and
    $$\lim_{\epsilon \to 0} \frac{E^{+}(\epsilon) - \bigl(v + 2\cosh\gamma + \epsilon\alpha\tanh\gamma + \frac{\epsilon^2}{4\cosh\gamma}\bigr)}{\epsilon^2} = -\frac{\tanh^2\gamma}{4\cosh\gamma} \neq 0.$$
