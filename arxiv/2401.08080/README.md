# Approximations of the Integral of a Class of Sinusoidal Composite Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alberto Costa, *"Approximations of the integral of a class of sinusoidal composite functions"* (`arXiv:2401.08080v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximations of the integral of a class of sinusoidal composite functions*
- **Author(s)**: Alberto Costa
- **Copyright**: Copyright © 2024 Alberto Costa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08080 (`arXiv:2401.08080v1`, formalized version `arXiv:2401.08080v1`); arXiv `math.NA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The preprint constructs closed-form elementary-plus-Bessel approximations $C_1(x)$ and $C_2(x)$ to the antiderivative $C(x) = \int_0^x \cos(\cos(t))\,\mathrm{d}t$, which lacks an elementary closed form, and analyzes their periodicity, derivative matching, and definite-integral error bounds:

1. **Composite integration rule & initial approximation (`Section 2`)**: Derives the composite-function integration rule $\int f(g(x))\,\mathrm{d}x = F(g(x))/g'(x) - \int F(g(x))(1/g'(x))'\,\mathrm{d}x + R$ (Proposition 1) alongside its integration-by-parts counterpart, applies it to $\cos(\cos(x))$, compares the roots, periods, and extrema of $\sin(\cos(x))$ and $\cos(x)$, and decomposes $\tilde{C}(x) = \tilde{P}(x) + \tilde{L}(x)$ with $\tilde{P}(x) = -\sin(\cos(x))/\sin(x) + \sin(1)\cot(x)$ and $\tilde{L}(x) = \sin(1)x$. Using the entire sine-residual power-series kernel $\Phi(v) = \sum_{n=0}^\infty \frac{(-1)^{n+1}}{(2n+3)!}\sum_{j=0}^n v^j$, $\tilde{P}(x)$ extends smoothly as $\sin(x)\cos(x)\Phi(\cos^2(x))$ across all removable singularities $x \in \pi\mathbb{Z}$.
2. **Linear slope correction (`Section 2.1`)**: Uses $\int_0^\pi \cos(\cos(x))\,\mathrm{d}x = \pi J_0(1)$ to replace $\tilde{L}(x)$ by $L(x) = J_0(1)x$ and proves that $C(x) - J_0(1)x$ and $\tilde{P}(x)$ are both $\pi$-periodic with least positive period $\pi$ (Proposition 2).
3. **Periodic amplitude scaling & $C_1(x)$ (`Section 2.2`)**: Analyzes the derivative discrepancy $\Delta(x) = \cos(\cos(x)) - (\tilde{P}'(x) + L'(x))$, proves its extremal lattice is $D = D_a \cup D_b$ where $D_a = \pi\mathbb{Z}$ and $D_b = \pi\mathbb{Z} + \frac{\pi}{2}$ with $|\Delta(t\pi)| < |\Delta(s\pi + \frac{\pi}{2})|$, determines $k_a = \frac{2(\cos(1) - J_0(1))}{\cos(1) - \sin(1)}$, $k_b = \frac{1 - J_0(1)}{1 - \sin(1)}$, and $k = (k_a + k_b)/2$, and defines $C_1(x) = k\tilde{P}(x) + J_0(1)x$.
4. **Error analysis (`Section 2.3`)**: Expresses $\epsilon(l, u) = |\int_l^u \cos(\cos(x))\,\mathrm{d}x - C_1(u) + C_1(l)|$ via the exact multiplier representation $C(t) = k(t)\tilde{P}(t) + L(t)$, proves the symmetric worst-case bound $|\tilde{P}(\pi/4)|(k_a - k_b) = (\sqrt{2}\sin(\sqrt{2}/2) - \sin(1))(k_a - k_b) \le 9.6 \cdot 10^{-4} < 10^{-3}$, establishes the unconditional global uniform bound $\epsilon(l, u) < 9.6 \cdot 10^{-4}$ for all $l, u \in \mathbb{R}$, and proves exact zero error $\epsilon(h_1\frac{\pi}{2}, h_2\frac{\pi}{2}) = 0$ at half-period endpoints.
5. **Improved approximation $C_2(x)$ & affine scaling (`Sections 3 & 5`)**: Proves the equivalence between $C(x) = k(x)\tilde{P}(x) + L(x)$ and the ODE $\cos(\cos(x)) = k'(x)\tilde{P}(x) + k(x)\tilde{P}'(x) + J_0(1)$, defines the cosine-interpolated multiplier $k_2(x) = \frac{k_a - k_b}{2}\cos(2x) + \frac{k_a + k_b}{2}$ and $C_2(x) = k_2(x)\tilde{P}(x) + J_0(1)x$, proves exact derivative matching $C_2'(x) = \cos(\cos(x))$ across all of $D = D_a \cup D_b$ as well as zero error at half-period endpoints, and proves the affine change-of-variables scaling $\int_l^u A\cos(\cos(mx + q))\,\mathrm{d}x \approx \frac{A}{m}C_i(mu + q) - \frac{A}{m}C_i(ml + q)$ ($m \neq 0$).

Every mathematical definition, proposition, algebraic and analytic derivation, error bound, and affine scaling formula of `arXiv:2401.08080v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Section 4 (`Numerical experiments`, Table 1) consists solely of empirical MATLAB CPU runtimes and random-interval sample averages.

## Module Mapping

| Source Section (`arXiv:2401.08080v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv_2401_08080.lean` | Re-exports all four formalization modules |
| Section 2 (`\label{sec:c}`, Proposition 1, Eqs. (1)–(9)) | `Papers/arxiv_2401_08080/CompositeRule.lean` | `intervalIntegral_comp_eq_div_deriv_sub_integral`, `exists_const_antideriv_comp_eq`, `exactIntegral`, `periodicPart`, `approxInitial`, `sinResidualKernel`, `contDiff_periodicPart`, `periodic_periodicPart_pi` |
| Sections 2.1–2.2 (`\label{sec:l}`, Proposition 2, Eqs. (10)–(22)) | `Papers/arxiv_2401_08080/LinearAndPeriodicCorrection.lean` | `integral_cos_cos_zero_pi`, `linearPart`, `approxLinearCorrected`, `isLeast_pos_period_exactIntegral_sub_linearPart`, `derivDiscrepancy`, `isMaxOn_abs_derivDiscrepancy_univ_iff`, `scaleKa`, `scaleKb`, `scaleK`, `approxFirst` |
| Section 2.3 (`\label{sec:erran}`, Eqs. (23)–(29)) | `Papers/arxiv_2401_08080/ErrorAnalysis.lean` | `approxFirstError`, `exactScale`, `approxFirstError_eq_scale_diff`, `approxFirstError_worst_le_of_scale_mem_Icc`, `abs_periodicPart_pi_div_four_mul_scale_diff_le`, `approxFirstError_lt`, `approxFirstError_best_case` |
| Section 3 (`\label{sec:comcos}`, Eqs. (30)–(34)) & Section 5 | `Papers/arxiv_2401_08080/ImprovedApproximation.lean` | `cos_cos_eq_deriv_scale_on_Ioo`, `scaleSecond`, `approxSecond`, `deriv_approxSecond_eq_cosCos_on_D`, `approxSecondError_int_mul_pi_div_two`, `approxSecondError_lt`, `intervalIntegral_affineCosCos`, `abs_integral_affineCosCos_sub_approxFirstAffine_le` |
