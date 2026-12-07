# Addition Theorems for Spin-Weighted Spherical Harmonics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alessandro Monteverdi and Elizabeth Winstanley, *Some addition theorems for spin-weighted spherical harmonics*, `arXiv:2410.23201v2` (2024).

## Formalization Notes

All notes below refer to the compiled text of `swsh.tex` in `arXiv:2410.23201v2`. Each discrepancy is accompanied by a compiling Lean 4 counterexample on admissible integer-spin quantum numbers and regular spherical coordinates ($\sin \theta \ne 0$, $\sin \theta' \ne 0$, $\sin(\phi - \phi') \ne 0$) in [`Papers/arxiv_2410_23201/Errata.lean`](Papers/arxiv_2410_23201/Errata.lean).

### 1. Phase Factor in the Addition Theorem (`\label{thm:addition}`, eq. `(3.8)`)

- **Source location**: `swsh.tex`, Section III, Proposition 6 (`\label{thm:addition}`, eq. `(3.8)`).
- **Note**: Under Definition 1 (`\label{def:swsh}`, eq. `(3.1)`), ${}_s Y_\ell^m(\theta, \phi) = (-1)^s \sqrt{(2\ell+1)/(4\pi)}\, D_{m,-s}^{\ell *}(\phi, \theta, 0)$, the two-point sum over $m$ satisfies
  $$(-1)^{s'} \sum_{m=-\ell}^{\ell} {}_s Y_\ell^m(\theta, \phi) \, {}_{s'} Y_\ell^{m*}(\theta', \phi') = \sqrt{\frac{2\ell+1}{4\pi}} \, \mathrm{e}^{-\mathrm{i} s \alpha} \, {}_s Y_\ell^{-s'}(\beta, \gamma).$$
  Equation `(3.8)` writes $(-1)^s$ instead of $(-1)^{s'}$ on the left-hand side. When $s - s'$ is even, $(-1)^s = (-1)^{s'}$ and both forms agree (`swsh_addition_theorem_of_even_sub`); when $s - s'$ is odd (which occurs for admissible integer or half-integer spins, e.g. $\ell = 1, s = 0, s' = 1$), the two signs differ by $-1$.
- **Counterexample & amended statement**:
  - Counterexample at $\ell = 1, s = 0, s' = 1, \theta = \pi/4, \phi = \pi/2, \theta' = \pi/4, \phi' = 0$: `erratum_eq_swshaddition_counterexample` (`Errata.lean`).
  - Amended theorem: `swsh_addition_theorem` (`WignerAddition.lean`).

### 2. Sign Propagation in First-Derivative Addition Theorems (`\label{results}`, eqs. `(4.1a)`–`(4.1e)`)

- **Source location**: `swsh.tex`, Section IV, Proposition 9 (`\label{results}`, `\label{eq:addition1}`–`\label{eq:addition5}`, eqs. `(4.1a)`–`(4.1e)`), and Section V derivations (lines 561–816).
- **Discrepancies**:
  1. **Eq. `(4.1a)`**: With the corrected phase $(-1)^{s'}$ on the left-hand side, shifting $s \mapsto s \pm 1$ leaves $(-1)^{s'}$ unchanged, so the right-hand side carries an overall factor $-\tfrac{1}{2}\sqrt{(2\ell+1)/(4\pi)}$ rather than $+\tfrac{1}{2}\sqrt{(2\ell+1)/(4\pi)}$. Moreover, with $(-1)^s$ on the left-hand side as printed, the identity fails whenever $s - s'$ is even and the sum is nonzero (e.g. $\ell = 1, s = 1, s' = 1$).
  2. **Eq. `(4.1b)`**: With $(-1)^{s'}$ on the left-hand side, the $\sin\theta$ terms carry $+\tfrac{1}{2}$ while the $\cos\theta$ term carries $-s$ (equivalently $+\tfrac{1}{2}\sqrt{(2\ell+1)/(4\pi)}\{\dots\sin\theta - 2s\,\mathrm{e}^{-\mathrm{i}s\alpha}{}_s Y_\ell^{-s'}(\beta,\gamma)\cos\theta\}$), reversing the relative sign between the $\sin\theta$ and $\cos\theta$ terms in eq. `(4.1b)`.
  3. **Eq. `(4.1c)`**: Shifting $s' \mapsto s' \pm 1$ negates $(-1)^{s'}$ while shifting $s \mapsto s \pm 1$ leaves it unchanged; thus eq. `(4.1c)` holds with $(-1)^{s'}$ on the left-hand side and the printed $-\tfrac{1}{4}$ right-hand side, whereas with $(-1)^s$ on the left-hand side it fails when $s - s'$ is odd (e.g. $\ell = 1, s = 0, s' = 1$).
  4. **Eq. `(4.1d)`**: Inside $-\sqrt{(2\ell+1)/(4\pi)}\{\dots\}$, the two cross-terms carry $+\frac{s'}{2}\sin\theta\cos\theta'$ and $-\frac{s}{2}\cos\theta\sin\theta'$ (opposite to the signs printed in eq. `(4.1d)`), because shifting $s' \mapsto s' \pm 1$ negates $(-1)^{s'}$ whereas shifting $s \mapsto s \pm 1$ does not.
  5. **Eq. `(4.1e)`**: In the derivation (lines 760–764), multiplying $-\frac{\mathrm{i}}{2}$ by $(\frac{\mathrm{i}}{2}\sin\theta'[\dots] - \mathrm{i}s'\cos\theta' {}_{s'}Y_\ell^m)^* = -\frac{\mathrm{i}}{2}\sin\theta'[\dots]^* + \mathrm{i}s'\cos\theta' {}_{s'}Y_\ell^{m*}$ gives $(-\frac{\mathrm{i}}{2})(-\frac{\mathrm{i}}{2}) = -\frac{1}{4}$ rather than $+\frac{1}{4}$ (lines 764, 777), and shifting $s' \mapsto s' \pm 1$ in the $\sin\theta'$ bracket (lines 777–814) introduces an additional minus sign relative to the unshifted $s'$ in the $\cos\theta'$ bracket. Consequently, with $(-1)^{s'}$ on the left-hand side, the right-hand side is $+\tfrac{1}{4}\sqrt{(2\ell+1)/(4\pi)}\{[\dots]\sin\theta' + 2s'[\dots]\cos\theta'\}$.
- **Counterexamples & amended statements**:
  - Counterexamples: `erratum_eq_addition1_counterexample`, `erratum_eq_addition2_counterexample`, `erratum_eq_addition3_counterexample`, `erratum_eq_addition4_counterexample`, `erratum_eq_addition5_counterexample` (`Errata.lean`).
  - Amended theorems: `swsh_addition_deriv_theta`, `swsh_addition_mul_m`, `swsh_addition_deriv_theta_both`, `swsh_addition_mul_m_sq`, `swsh_addition_mul_m_deriv_theta` (`AdditionTheorems.lean`).

### 3. Eigenvalue Sign in the SWSH Differential Equation (`\label{eq:de}`, eq. `(4.2)`)

- **Source location**: `swsh.tex`, Section IV, Remark after Proposition 9 (`\label{eq:de}`, eq. `(4.2)`).
- **Note**: For ${}_s Y_\ell^m(\theta, \phi)$, the Sturm–Liouville operator
  $$\frac{1}{\sin\theta}\partial_\theta(\sin\theta\,\partial_\theta) - \frac{1}{\sin^2\theta}\left(s^2 - 2\mathrm{i}s\cos\theta\,\partial_\phi - \partial_\phi^2\right)$$
  has eigenvalue $-\ell(\ell+1)$ rather than $+\ell(\ell+1)$ (for instance, at $\ell = 1, s = 0, m = 0$, ${}_0 Y_1^0(\theta, \phi) = \sqrt{3/(4\pi)}\cos\theta$ satisfies $\frac{1}{\sin\theta}\partial_\theta(\sin\theta\,\partial_\theta\cos\theta) = -2\cos\theta$).
- **Counterexample & amended statement**:
  - Counterexample at $\ell = 1, s = 0, m = 0, \theta = \pi/4, \phi = 0$: `erratum_eq_de_counterexample` (`Errata.lean`).
  - Amended theorem: `swsh_differential_equation` (`RaisingLowering.lean`).

### 4. Signs in the Fifth Coincidence Identity (`\label{coincidence}`, eq. `(4.3e)`)

- **Source location**: `swsh.tex`, Section IV, Corollary 10 (`\label{coincidence}`, eq. `(4.3e)`).
- **Note**: Taking $(\theta', \phi') \to (\theta, \phi)$ in the repaired eq. `(4.1e)` negates the entire right-hand side of eq. `(4.3e)` (all four terms flip sign):
  $$\sum_{m=-\ell}^{\ell} m\left[\frac{\partial}{\partial\theta}{}_s Y_\ell^m(\theta, \phi)\right] {}_{s'} Y_\ell^{m*}(\theta, \phi) = \frac{2\ell+1}{16\pi}\left\{\left[2s\,\delta_{s,s'} + \sqrt{(\ell-s'-1)(\ell-s')(\ell+s'+1)(\ell+s'+2)}\,\delta_{s,s'+2} - \sqrt{(\ell-s-1)(\ell-s)(\ell+s+1)(\ell+s+2)}\,\delta_{s+2,s'}\right]\sin\theta + 2s'\left[\sqrt{(\ell-s)(\ell+s+1)}\,\delta_{s+1,s'} - \sqrt{(\ell-s')(\ell+s'+1)}\,\delta_{s,s'+1}\right]\cos\theta\right\}.$$
- **Counterexamples & amended statement**:
  - Counterexamples: `erratum_eq_coincidence5_sin_counterexample` (at $\ell = 1, s = 1, s' = 1, \theta = \pi/2, \phi = 0$) and `erratum_eq_coincidence5_cos_counterexample` (at $\ell = 1, s = 0, s' = 1, \theta = \pi/4, \phi = 0$) (`Errata.lean`).
  - Amended theorem: `swsh_coincidence_mul_m_deriv_theta` (`CoincidenceTheorems.lean`).

### 5. Sign in the Fifth Equal-Spin Coincidence Identity (`\label{QFTresults}`, eq. `(4.4e)`)

- **Source location**: `swsh.tex`, Section IV, Corollary 11 (`\label{QFTresults}`, eq. `(4.4e)`).
- **Note**: Setting $s' = s$ in eq. `(4.3e)` gives
  $$\sum_{m=-\ell}^{\ell} m\left[\frac{\partial}{\partial\theta}{}_s Y_\ell^m(\theta, \phi)\right] {}_s Y_\ell^{m*}(\theta, \phi) = +\frac{(2\ell+1)s}{8\pi}\sin\theta$$
  rather than $-\frac{(2\ell+1)s}{8\pi}\sin\theta$.
- **Counterexample & amended statement**:
  - Counterexample at $\ell = 1, s = 1, \theta = \pi/2, \phi = 0$: `erratum_eq_spin5_counterexample` (`Errata.lean`).
  - Amended theorem: `swsh_same_spin_mul_m_deriv_theta` (`CoincidenceTheorems.lean`).

## Source & Attribution

- **Title**: *Some addition theorems for spin-weighted spherical harmonics*
- **Author(s)**: Alessandro Monteverdi, Elizabeth Winstanley
- **Copyright**: Copyright © 2024 Alessandro Monteverdi, Elizabeth Winstanley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23201 (`arXiv:2410.23201v2`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2410.23201v2` (`swsh.tex`, Sections III–V).
- **Scope**: Formalizes all definitions, ladder identities, Euler-angle parameterizations, two-point addition theorems, coincidence limits, and equal-spin reductions for both integer and half-integer spin weights $s, s', m, \ell$, together with explicit counterexamples and amended statements for five sign/phase discrepancies in the preprint.
- **Namespace**: All declarations live in `namespace Papers.arxiv_2410_23201` and are exported through `Papers/arxiv_2410_23201.lean`.

## Module Overview

- [`Papers/arxiv_2410_23201/WignerD.lean`](Papers/arxiv_2410_23201/WignerD.lean): Integer and half-integer spin quantum numbers (`SpinHalfInt`, `SpinHalfInt.Admissible`), azimuthal summation range `azimRange`, phase factor `negOnePow`, Wigner small-$d$ matrices `wignerSmallD`, Rodrigues formula `wignerSmallD_eq_rodrigues`, Wigner $D$-matrices `wignerDConj`, spin-weighted spherical harmonics `swsh` (${}_s Y_\ell^m(\theta, \phi)$), coincidence value `swsh_zero_zero`, and the $s = 0$ bridge `swsh_zero_eq_sphericalHarmonic` to `SphericalHarmonic.sphericalHarmonic`.
- [`Papers/arxiv_2410_23201/RaisingLowering.lean`](Papers/arxiv_2410_23201/RaisingLowering.lean): Spin-raising and spin-lowering operators `edth` ($\eth_s$) and `edthBar` ($\overline{\eth}_s$), coordinate derivatives of `swsh`, ladder relations `edth_swsh` and `edthBar_swsh`, inversion formulas `deriv_theta_eq_edth` and `deriv_phi_eq_edth` together with their global smooth extensions across the poles (`deriv_theta_swsh_eq_ladder`, `mul_swsh_eq_ladder`), and the second-order differential equation `swsh_differential_equation`.
- [`Papers/arxiv_2410_23201/WignerAddition.lean`](Papers/arxiv_2410_23201/WignerAddition.lean): Relative $\mathrm{SU}(2)$ rotations (`rotZ`, `rotY`, `relRot` on `TauCeti.SU2`), Euler angles `eulerAngles` ($\alpha, \beta, \gamma$) satisfying eqs. `(3.7a)`–`(3.7c)`, homogeneous-polynomial $\mathrm{SU}(2)$ representation matrices `repMatrix`, the SWSH addition theorem `swsh_addition_theorem`, and its coincidence sum `swsh_coincidence_sum`.
- [`Papers/arxiv_2410_23201/AdditionTheorems.lean`](Papers/arxiv_2410_23201/AdditionTheorems.lean): The five first-derivative and azimuthal-weighted two-point addition theorems (`swsh_addition_deriv_theta`, `swsh_addition_mul_m`, `swsh_addition_deriv_theta_both`, `swsh_addition_mul_m_sq`, `swsh_addition_mul_m_deriv_theta`).
- [`Papers/arxiv_2410_23201/CoincidenceTheorems.lean`](Papers/arxiv_2410_23201/CoincidenceTheorems.lean): The five coincidence-limit addition theorems (`swsh_coincidence_deriv_theta` through `swsh_coincidence_mul_m_deriv_theta`), the five equal-spin ($s' = s$) reductions (`swsh_same_spin_deriv_theta` through `swsh_same_spin_mul_m_deriv_theta`), and non-vacuity witnesses (`witness_int_spin_admissible`, `witness_halfInt_spin_admissible`).
- [`Papers/arxiv_2410_23201/Errata.lean`](Papers/arxiv_2410_23201/Errata.lean): Compiling counterexamples on admissible integer-spin configurations refuting the five sign/phase discrepancies in `arXiv:2410.23201v2` (see `## Formalization Notes`).

## Correspondence with `arXiv:2410.23201v2`

| Source location (`swsh.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section III, Definition 1 (`\label{def:swsh}`, eqs. `(3.1)`–`(3.3)`) | `SpinHalfInt`, `wignerSmallD`, `wignerSmallD_eq_rodrigues`, `wignerDConj`, `swsh` |
| Section III, Definition 2 (`\label{def:edth}`, eqs. `(3.4a)`–`(3.4b)`) | `edth`, `edthBar` |
| Section III, Proposition 3 (`\label{thm:raiselower}`, eqs. `(3.5a)`–`(3.5b)`) | `edth_swsh`, `edthBar_swsh` |
| Section III, Lemma 4 (eqs. `(3.6a)`–`(3.6b)`) | `deriv_theta_eq_edth`, `deriv_phi_eq_edth`, `deriv_theta_swsh_eq_ladder`, `mul_swsh_eq_ladder` |
| Section III, Definition 5 (`\label{def:euler}`, eqs. `(3.7a)`–`(3.7c)`) | `eulerAngles`, `cot_eulerAngles_alpha`, `cos_eulerAngles_beta`, `cot_eulerAngles_gamma`, `eulerAngles_self` |
| Section III, Proposition 6 (`\label{thm:addition}`, eq. `(3.8)`) | `swsh_addition_theorem`, `swsh_addition_theorem_of_even_sub` |
| Section III, Lemma 7 (`\label{eq:swsh2}`, eq. `(3.9)`) | `swsh_zero_zero` |
| Section III, Corollary 8 (`\label{thm:corollary}`, eq. `(3.11)`) | `swsh_coincidence_sum` |
| Section IV, Proposition 9 (`\label{results}`, eqs. `(4.1a)`–`(4.1e)`) | `swsh_addition_deriv_theta`, `swsh_addition_mul_m`, `swsh_addition_deriv_theta_both`, `swsh_addition_mul_m_sq`, `swsh_addition_mul_m_deriv_theta` |
| Section IV, Remark (`\label{eq:de}`, eq. `(4.2)`) | `swsh_differential_equation`, `deriv_phi_swsh` |
| Section IV, Corollary 10 (`\label{coincidence}`, eqs. `(4.3a)`–`(4.3e)`) | `swsh_coincidence_deriv_theta`, `swsh_coincidence_mul_m`, `swsh_coincidence_deriv_theta_both`, `swsh_coincidence_mul_m_sq`, `swsh_coincidence_mul_m_deriv_theta` |
| Section IV, Corollary 11 (`\label{QFTresults}`, eqs. `(4.4a)`–`(4.4e)`) | `swsh_same_spin_deriv_theta`, `swsh_same_spin_mul_m`, `swsh_same_spin_deriv_theta_sq`, `swsh_same_spin_mul_m_sq`, `swsh_same_spin_mul_m_deriv_theta` |
