# Conformally Natural Families of Probability Distributions on Hyperbolic Disc with a View on Geometric Deep Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2407.16733v1` by Vladimir Jaćimović and Marijan Marković.

## Source & Attribution

- **Title**: *Conformally Natural Families of Probability Distributions on Hyperbolic Disc with a View on Geometric Deep Learning*
- **Author(s)**: Vladimir Jacimovic, Marijan Markovic
- **Copyright**: Copyright © 2024 Vladimir Jacimovic, Marijan Markovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16733 (`arXiv:2407.16733v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, corollary, remark, and analytical identity in the compiled source `Conf-Nat.tex` (`arXiv:2407.16733v1`, Sections 2–4; Sections 1, 5, and 6 are introductory/concluding prose discussions, and Figures 1–2 are illustrative scatter plots of 100 samples) is formalized inside `namespace Papers.arxiv_2407_16733`.

Three minor statement discrepancies in the compiled preprint (the substitution upper limit $s = b^2$ vs. $\sqrt{b}$ when changing variables $s = r^2$ on $r \in [0, b]$ in Proposition 3.4, Corollary 3.5, and Equations (3.3), (3.5), and (3.6); the exponent $\alpha$ on the Poisson kernel limit in Remark 3.2; and the boundary $|a| = 1$ vs. interior $|a| < 1$ parameter condition for the hyperbolic Laplace–Beltrami eigenfunction equation in Section 4) are documented with concrete counterexamples and amended statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Eq. (2.1): Wrapped Cauchy density & measure on $\mathbb{S}^1$, unimodality, Dirac limit & mean value $= a$ | `Papers/arxiv_2407_16733/WrappedCauchy.lean` | `wrappedCauchyAngularDensity`, `wrappedCauchyDensity`, `wrappedCauchyDensity_circleMap_eq_angular`, `wrappedCauchyDensity_eq_poissonKernel_div`, `wrappedCauchyAngularDensity_symm`, `wrappedCauchyAngularDensity_le_self`, `wrappedCauchyAngularDensity_le_of_le_pi`, `integral_wrappedCauchyDensity_eq_one`, `integral_wrappedCauchyDensity_mean_eq`, `wrappedCauchyCircleMeasure`, `isProbabilityMeasure_wrappedCauchyCircleMeasure`, `tendsto_integral_wrappedCauchyCircleMeasure_dirac`, `map_toCircle_tauCeti_wrappedCauchyMeasure`, `integral_id_wrappedCauchyCircleMeasure` |
| Section 2, Eq. (2.2) & Proposition 2.1: Involutive Möbius maps & Möbius invariance/transitivity of $wC(a)$ | `Papers/arxiv_2407_16733/WrappedCauchy.lean` | `paperMoebius`, `paperInvolutiveMoebius`, `paperInvolutiveMoebius_involutive`, `circleMoebiusJacobian`, `wrappedCauchyDensity_paperMoebius_mul_jacobian`, `wrappedCauchyDensity_eq_uniform_mul_jacobian`, `integral_map_paperMoebius_wrappedCauchyCircleMeasure`, `map_paperMoebius_wrappedCauchyCircleMeasure`, `map_paperInvolutiveMoebius_wrappedCauchyCircleMeasure_zero`, `exists_moebius_map_wrappedCauchyCircleMeasure_eq`, `exists_moebius_wrappedCauchyDensity_trans` |
| Section 2 (line 118): Projective isomorphism $\mathrm{Aut}(\mathbb{B}^2) \simeq PSU(1,1) = SU(1,1)/\{\pm I\}$ | `Papers/arxiv_2407_16733/SU11HomogeneousSpace.lean` | `SU11`, `mem_SU11_iff_entries`, `su11CenterPM`, `PSU11`, `su11ToUnitDiscAut`, `ker_su11ToUnitDiscAut`, `psu11MulEquivUnitDiscAut` |
| Section 3, Proposition 3.1 & Eq. (3.1): Hyperbolic area invariance & normalizing constant $c_\alpha = (\alpha - 1)/\pi$ | `Papers/arxiv_2407_16733/ConformallyNaturalFamily.lean` | `involutiveMoebius`, `unitDiscInvolutiveMoebiusEquiv`, `hyperbolicAreaDensity`, `hyperbolicAreaMeasure`, `integral_hyperbolicArea_comp_aut`, `lintegral_hyperbolicArea_comp_aut`, `confNatNormalizingConst`, `integral_ball_one_sub_norm_involutiveMoebius_sq_rpow_hyperbolicArea` |
| Section 3, Eq. (3.2), Remark 3.2 & Proposition 3.3: Conformally natural family $\mathcal{F}_{\alpha, a}$, boundary Poisson limit & Möbius transitivity | `Papers/arxiv_2407_16733/ConformallyNaturalFamily.lean` | `confNatDensity`, `confNatMeasure`, `integral_confNatDensity_hyperbolicArea_eq_one`, `isProbabilityMeasure_confNatMeasure`, `unitDiscPoissonKernel`, `tendsto_rescaled_confNatDensity_boundary`, `map_confNatMeasure_aut`, `map_comp_involutiveMoebius_confNatMeasure`, `exists_aut_map_confNatMeasure_eq` |
| Section 3, Proposition 3.4 & Eq. (3.3), Eq. (3.4), and Corollary 3.5 & Eq. (3.5): Gauss hypergeometric angular integral & disc probabilities $\mathbb{P}\{|Z| < b\}$ | `Papers/arxiv_2407_16733/DiscProbabilityAndSampling.lean` | `integral_inv_norm_sub_exp_rpow_eq_ordinaryHypergeometric`, `confNatDiscProb`, `confNatHypergeomIntegral`, `paperProbSmallFormula`, `confNatDiscProb_eq_radial_integral`, `confNatDiscProb_eq_hypergeom_integral`, `confNatDiscProb_zero_eq`, `tendsto_confNatDiscProb_zero_atTop` |
| Section 3.1 & Section 3.2, Eqs. (3.6)–(3.7): Inverse-transform sampling on $\mathbb{B}^2$, special case $\alpha = 2$ & ground state | `Papers/arxiv_2407_16733/DiscProbabilityAndSampling.lean` | `paperSamplingRadius`, `paperSamplingRadius_iff`, `trueSamplingRadius`, `trueSamplingRadius_iff`, `volume_trueSamplingRadius_lt_eq_confNatDiscProb_zero`, `sampleConfNatZero`, `sampleConfNat`, `ordinaryHypergeometric_two_two_one`, `integral_two_two_one_rational`, `confNatDiscProb_two_eq`, `confNatDensity_two_zero`, `confNatMeasure_two_zero` |
| Section 3, Section 3.1 & Section 3.2 (lines 279–280, 345–372, 376, 409): Exact 2D sampling pushforward laws, weak Dirac limit $\alpha \to \infty$, parameter identifiability, and non-Dirac-limit property for $\alpha = 2$ | `Papers/arxiv_2407_16733/SamplingAndLimits.lean` | `uniformUnitSquareMeasure`, `map_sampleConfNatZero_uniformUnitSquareMeasure`, `map_sampleConfNat_uniformUnitSquareMeasure`, `volume_paperSamplingRadius_lt_ne_confNatDiscProb_example`, `confNatDiscProb_zero_mono`, `tendsto_integral_confNatMeasure_dirac_atTop`, `confNatMeasure_injective`, `not_exists_aut_map_confNatMeasure_eq_of_ne`, `confNatMeasure_two_hyperbolicBall_le`, `not_tendsto_integral_confNatMeasure_two_dirac` |
| Section 3, Proposition 3.6: Riemannian center of mass (Karcher mean) of $\mathcal{F}_{\alpha, a}$ is $a$ | `Papers/arxiv_2407_16733/CenterOfMassAndPhysics.lean` | `karcherFunctional`, `integrableOn_karcherFunctional`, `karcherFunctional_eq_zero_comp_involutiveMoebius`, `hyperbolicDist_neg_self_eq_two_mul_zero`, `two_mul_hyperbolicDist_zero_sq_le_add_neg`, `karcherFunctional_self_le`, `karcherFunctional_self_lt_of_ne`, `isMinOn_karcherFunctional_iff_eq` |
| Section 4: Harmonicity of Poisson kernel, hyperbolic Laplace–Beltrami eigenfunction equation, and $\mathrm{Aut}(\mathbb{B}^2)/\mathrm{Stab}(0) \simeq \mathbb{B}^2$ coherent-state structure | `Papers/arxiv_2407_16733/CenterOfMassAndPhysics.lean` | `euclLaplacian`, `hypLaplaceBeltrami`, `euclLaplacian_wrappedCauchyDensity_eq_zero`, `hypLaplaceBeltrami_wrappedCauchyDensity_eq_zero`, `confNatKernel`, `hypLaplaceBeltrami_confNatKernel_eq`, `hypLaplaceBeltrami_confNatKernel_of_norm_eq_one`, `hypLaplaceBeltrami_confNatDensity_eq`, `confNatDensity_zero_circle_smul`, `unitDiscAutQuotientStabilizerEquiv`, `stabilizer_unitDiscAut_zero_eq_rotation` |
| Section 4 (line 419): $SO(2) \simeq^* \mathbb{S}^1 \simeq^* \mathrm{Stab}_{SU(1,1)}(0)$, $SU(1,1)/SO(2) \simeq \mathbb{B}^2$, and $SU(1,1)$-coherent-state generation from ground state | `Papers/arxiv_2407_16733/SU11HomogeneousSpace.lean` | `circleMulEquivSU11Stabilizer`, `so2MulEquivCircle`, `so2MulEquivSU11Stabilizer`, `su11QuotientStabilizerEquivUnitDisc`, `map_confNatMeasure_su11`, `map_confNatMeasure_zero_stabilizer`, `exists_su11_map_confNatMeasure_zero` |

## Formalization Notes

This section records three minor statement discrepancies identified while formalizing the compiled source `Conf-Nat.tex` of `arXiv:2407.16733v1` (*Conformally Natural Families of Probability Distributions on Hyperbolic Disc with a View on Geometric Deep Learning*, by Vladimir Jaćimović and Marijan Marković), together with their compiling Lean 4 counterexamples and amended statements inside `namespace Papers.arxiv_2407_16733`.

### 1. Change-of-Variables Upper Limit $s = b^2$ vs. $\sqrt{b}$ in Proposition 3.4, Corollary 3.5, and Equations (3.3), (3.5), (3.6)

- **Compiled source location (`arXiv:2407.16733v1`)**:
  - `Conf-Nat.tex`, Section 3, Proposition 3.4, Equation (3.3) (lines 232–260)
  - `Conf-Nat.tex`, Section 3, Corollary 3.5, Equation (3.5) (lines 267–277)
  - `Conf-Nat.tex`, Subsection 3.1, Steps 3–4 (lines 359–366)
  - `Conf-Nat.tex`, Subsection 3.2, Equation (3.6) (lines 384–389)
- **Note**:
  In the proof of Proposition 3.4 (`Conf-Nat.tex`, lines 256–258), the radial integral over $r \in [0, b]$ is transformed by substituting $s = r^2$ ($ds = d(r^2) = 2r\,dr$):
  $$2(\alpha - 1)(1 - |a|^2)^\alpha \int_0^b r (1 - r^2)^{\alpha - 2} {}_2F_1(\alpha, \alpha, 1, |a|^2 r^2)\,dr = (\alpha - 1)(1 - |a|^2)^\alpha \int_0^b (1 - r^2)^{\alpha - 2} {}_2F_1(\alpha, \alpha, 1, |a|^2 r^2)\,d(r^2).$$
  As $r$ ranges from $0$ to $b$, the variable $s = r^2$ ranges from $0$ to $b^2$. In line 258 and Equation (3.3), the upper limit of integration in $s$ is written as $\sqrt{b}$ instead of $b^2$. This upper limit $\sqrt{b}$ is then propagated into Corollary 3.5 ($1 - (1 - \sqrt{b})^{\alpha - 1}$ instead of $1 - (1 - b^2)^{\alpha - 1}$), the inverse-CDF equation in Subsection 3.1, and the $\alpha = 2$ specialization in Equation (3.6).
  For example, when $\alpha = 2$ and $a = 0$, the product $p(z; 2, 0)\tau(z) = \frac{1}{\pi}(1 - |z|^2)^2 \cdot (1 - |z|^2)^{-2} = \frac{1}{\pi}$ is the uniform Euclidean density on the open unit disc $\mathbb{B}^2$, so the probability of the concentric disc $D_b = \{z : |z| < b\}$ is the ratio of Euclidean areas $\frac{\pi b^2}{\pi} = b^2$ (giving $1/4$ at $b = 1/2$), whereas the $\sqrt{b}$ formula evaluates to $\sqrt{1/2} = 1/\sqrt{2}$.
- **Lean 4 counterexamples**:
  - `Papers.arxiv_2407_16733.confNatDiscProb_ne_paperProbSmallFormula_example` (along with `confNatDiscProb_two_zero_half` and `paperProbSmallFormula_two_zero_half`) in `Papers/arxiv_2407_16733/DiscProbabilityAndSampling.lean` proves that at the admissible parameters $\alpha = 2 > 1$, $a = 0 \in \mathbb{B}^2$, and $b = 1/2 \in (0, 1)$,
    $$\mathbb{P}\{|Z| < 1/2\} = \frac{1}{4} \neq \sqrt{\frac{1}{2}}.$$
  - `Papers.arxiv_2407_16733.volume_paperSamplingRadius_lt_ne_confNatDiscProb_example` in `Papers/arxiv_2407_16733/SamplingAndLimits.lean` proves that for $U_2 \sim \mathrm{Unif}([0, 1))$ at $\alpha = 2$, $\mathbb{P}\{\mathrm{paperSamplingRadius}(2, U_2) < 1/2\} = \sqrt{1/2} \neq 1/4 = \mathbb{P}\{|Z| < 1/2\}$.
- **Amended statements in Lean 4**:
  - `Papers.arxiv_2407_16733.confNatDiscProb_eq_hypergeom_integral` (Proposition 3.4 with upper limit $b^2$, paired with `paperProbSmallFormula_eq_confNatDiscProb_rpow` relating the $\sqrt{b}$ integral to radius $b^{1/4}$).
  - `Papers.arxiv_2407_16733.confNatDiscProb_zero_eq` (Corollary 3.5: $\mathbb{P}\{|Z| < b\} = 1 - (1 - b^2)^{\alpha - 1}$, paired with `paperProbSmallFormula_zero_eq`).
  - `Papers.arxiv_2407_16733.trueSamplingRadius_iff` and `volume_trueSamplingRadius_lt_eq_confNatDiscProb_zero` (Subsection 3.1 radial-CDF inversion, paired with `paperSamplingRadius_iff`), together with the exact two-dimensional measure pushforward laws `map_sampleConfNatZero_uniformUnitSquareMeasure` and `map_sampleConfNat_uniformUnitSquareMeasure` in `Papers/arxiv_2407_16733/SamplingAndLimits.lean`.
  - `Papers.arxiv_2407_16733.confNatDiscProb_two_eq` and `integral_two_two_one_rational` (Subsection 3.2 Equation (3.6) for general upper limit $c \in [0, 1]$, specialized both to $c = b^2$ and to $c = \sqrt{b}$ in `paperProbSmallFormula_two_eq`).

---

### 2. Exponent $\alpha$ on the Poisson Kernel Limit in Remark 3.2

- **Compiled source location (`arXiv:2407.16733v1`)**:
  `Conf-Nat.tex`, Section 3, Remark 3.2 (lines 206–215).
- **Note**:
  Remark 3.2 states that for $z = |z|e^{i\theta} \in \mathbb{B}^2$,
  $$\lim_{a \to e^{i\varphi}} c_\alpha^{-1} (1 - |a|^2)^{-\alpha} p_a(z) = \mathrm{P}(|z|, \theta - \varphi), \qquad \mathrm{P}(r, \Theta) = \frac{1 - r^2}{1 - 2r\cos\Theta + r^2}.$$
  By definition of $p_a(z) = c_\alpha (1 - |a|^2)^\alpha \left(\frac{1 - |z|^2}{|1 - \overline{a}z|^2}\right)^\alpha$, the rescaled quantity is $c_\alpha^{-1} (1 - |a|^2)^{-\alpha} p_a(z) = \left(\frac{1 - |z|^2}{|1 - \overline{a}z|^2}\right)^\alpha$. As $a \to e^{i\varphi}$, the base approaches $\mathrm{P}(|z|, \theta - \varphi)$, so the limit is $\mathrm{P}(|z|, \theta - \varphi)^\alpha$ (or equivalently, the $1/\alpha$-th power of the rescaled density converges to $\mathrm{P}(|z|, \theta - \varphi)$).
- **Lean 4 counterexample**:
  `Papers.arxiv_2407_16733.rescaled_confNatDensity_boundary_erratum_counterexample` in `Papers/arxiv_2407_16733/ConformallyNaturalFamily.lean` verifies at $\alpha = 2 > 1$, $r = 1/2 \in (0, 1)$, and $\theta = \varphi = 0$ that the boundary limit is $\mathrm{P}(1/2, 0)^2 = 9 \neq 3 = \mathrm{P}(1/2, 0)$.
- **Amended statements in Lean 4**:
  `Papers.arxiv_2407_16733.tendsto_rescaled_confNatDensity_boundary` (proving convergence to $\mathrm{P}(r, \theta - \varphi)^\alpha$) and `Papers.arxiv_2407_16733.tendsto_rescaled_confNatDensity_rpow_inv_boundary` (proving convergence of the $1/\alpha$-th power to $\mathrm{P}(r, \theta - \varphi)$).

---

### 3. Boundary ($|a| = 1$) vs. Interior ($|a| < 1$) Parameter in the Section 4 Hyperbolic Laplace–Beltrami Eigenfunction Equation

- **Compiled source location (`arXiv:2407.16733v1`)**:
  `Conf-Nat.tex`, Section 4, paragraph 2 (line 415).
- **Note**:
  Section 4 remarks that the densities (3.2) appear as eigenfunctions of the hyperbolic Laplace–Beltrami operator $\Delta_{\mathrm{hyp}} = \frac{1}{4}(1 - |z|^2)^2 (\partial_x^2 + \partial_y^2)$ on the unit disc corresponding to the eigenvalue $\alpha(\alpha - 1)$, citing De Micheli, Scorza, and Viano (2006). For the kernel $K_{\alpha, a}(z) = \left(\frac{1 - |z|^2}{|1 - \overline{a}z|^2}\right)^\alpha$, direct differentiation yields
  $$\Delta_{\mathrm{hyp}} K_{\alpha, a}(z) = \left(\alpha(\alpha - 1)|g_a(z)|^2 - \alpha(1 - |g_a(z)|^2)\right) K_{\alpha, a}(z).$$
  When $a = \zeta \in \mathbb{S}^1$ lies on the boundary circle ($|a| = 1$, the hyperbolic Poisson kernel power treated in De Micheli, Scorza, and Viano, 2006), $|g_a(z)| = 1$ for all $z \in \mathbb{B}^2$, so $K_{\alpha, a}$ is indeed an eigenfunction of $\Delta_{\mathrm{hyp}}$ with eigenvalue $\alpha(\alpha - 1)$. For interior parameters $a \in \mathbb{B}^2$ ($|a| < 1$), $|g_a(z)| < 1$ varies with $z \in \mathbb{B}^2$ (vanishing at the mode $z = a$, where $\Delta_{\mathrm{hyp}} p(z; \alpha, a)|_{z = a} = -\alpha\,p(a; \alpha, a) < 0$).
- **Lean 4 counterexample**:
  `Papers.arxiv_2407_16733.hypLaplaceBeltrami_confNatDensity_interior_counterexample` in `Papers/arxiv_2407_16733/CenterOfMassAndPhysics.lean` shows that for the interior parameter $a = 0 \in \mathbb{B}^2$ and $\alpha = 2 > 1$, evaluating at $z = 0 \in \mathbb{B}^2$ gives $\Delta_{\mathrm{hyp}} p(\cdot; 2, 0)(0) = -2/\pi \neq 2/\pi = 2(2 - 1)p(0; 2, 0)$.
- **Amended statements in Lean 4**:
  - `Papers.arxiv_2407_16733.hypLaplaceBeltrami_confNatKernel_eq` and `hypLaplaceBeltrami_confNatDensity_eq` (the exact identity valid for all parameters $a$ with $1 - \overline{a}z \neq 0$).
  - `Papers.arxiv_2407_16733.hypLaplaceBeltrami_confNatKernel_of_norm_eq_one` (the exact eigenvalue equation $\Delta_{\mathrm{hyp}} K_{\alpha, a}(z) = \alpha(\alpha - 1) K_{\alpha, a}(z)$ for boundary parameters $|a| = 1$ and $z \in \mathbb{B}^2$).
