# Improved Regularity and Analyticity of Cannone–Karch Solutions of the Three-Dimensional Navier–Stokes Equations on the Torus

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors:** David M. Ambrose, Milton C. Lopes Filho, and Helena J. Nussenzveig Lopes  
**Source:** `arXiv:2402.01038v1` (`improved-regularity-ns-pm_-_Lopes2.tex`)  
**Published Version:** *Monatshefte für Mathematik* (2024), DOI `10.1007/s00605-024-02012-7`

## Formalization Notes

All references below are to the compiled LaTeX source `improved-regularity-ns-pm_-_Lopes2.tex` (`arXiv:2402.01038v1`, stopping at `\end{document}` on line 655). All Lean identifiers below live in `namespace Papers.arxiv_2402_01038`.

### 1. General Implication from $\mathcal{Z}^4$ to Almost-Everywhere $PM^4$ Regularity (Remark 1, lines 231–233)

- **Source statement (`arXiv:2402.01038v1`, Section 3, Remark 1, lines 231–233):**  
  *"Note that, since in particular $v \in \mathcal{Z}^4$, it follows that $v(t,\cdot) \in PM^4$ for almost every time $t\geq 0$, as announced in the introduction."*
- **Discrepancy:**  
  Membership in $\mathcal{Z}^4$ requires $\sup_{k \in \mathbb{Z}^3_*} \int_0^\infty |k|^4 |\hat{v}(t, k)|\,\mathrm{d}t < \infty$ (an $\ell^\infty_k L^1_t$ bound), rather than $\int_0^\infty \sup_{k \in \mathbb{Z}^3_*} |k|^4 |\hat{v}(t, k)|\,\mathrm{d}t < \infty$ (an $L^1_t \ell^\infty_k$ bound). Because the supremum over $k \in \mathbb{Z}^3_*$ sits outside the time integral, different Fourier modes can concentrate on shrinking intervals covering $(0, 1)$ infinitely often while maintaining a uniform $\mathcal{Z}^4$ bound and a $\mathcal{PM}^2$ bound. Consequently, $w \in \mathcal{PM}^2 \cap \mathcal{Z}^4$ does not in general imply $w(t, \cdot) \in PM^4(\mathbb{T}^3)$ for almost every $t \ge 0$.
- **Lean witness and resolution:**  
  - Counterexample: `remark1Counterexample` (`RegularityNotes.lean`) constructs an explicit zero-mean, divergence-free (`isDivergenceFree_remark1Counterexample`), real-valued (`isRealVecDist_remark1Counterexample`) trajectory $w \in X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ with $\|w\|_{\mathcal{PM}^2} \le 1$ and $\|w\|_{\mathcal{Z}^4} \le 2$ whose spatial slice $w(t, \cdot)$ fails `Fourier.MemPseudomeasure 4` at every $t \in (0, 1)$, a set of Lebesgue measure $1$ (`not_memPseudomeasure_four_remark1Counterexample_Ioo`).
  - Valid statement for the Cannone–Karch solution: for the Navier–Stokes solution $v \in X$ itself, Section 4 (`Analyticity.lean`) establishes the stronger property $v(t, \cdot) \in PM^a(\mathbb{T}^3)$ for every $a \ge 0$ and every $t > 0$ (`memPseudomeasure_cannoneKarchSolution`, `cannoneKarchSolution_memPseudomeasure_four_forall_pos`).

### 2. Missing Imaginary Unit $i$ in the Fourier Expansion of $B(F, G)$ (Equation (5), lines 251–258)

- **Source statement (`arXiv:2402.01038v1`, Section 3, Equation (5), lines 251–258):**  
  Under the Fourier series convention $f(x) = \sum_{k \in \mathbb{Z}^3} \hat{f}(k) e^{i k \cdot x}$ in Equation (2) (line 68), Equation (5) writes $\widehat{B(F, G)}(t, k)$ with spatial derivative multipliers $k_j$ instead of $i k_j$, omitting the prefactor $i$.
- **Discrepancy:**  
  Differentiation $\partial_j$ acts on $e^{i k \cdot x}$ by multiplication by $i k_j$, so $\widehat{\mathrm{div}(F \otimes G)}_m(k) = i \sum_{j=1}^3 k_j \widehat{F_m G_j}(k)$ carries an overall factor of $i$. Because $|i| = 1$, every subsequent norm estimate in Subsection 3.2 is unaffected, but the Fourier coefficient formula itself differs by a factor of $i$.
- **Lean witness and resolution:**  
  - Witness: `bHat_missing_I_disproof` (`RegularityNotes.lean`) exhibits divergence-free, real-valued trajectories $F, G \in X$ for which $\widehat{B(F, G)}(1, (1, 1, 0))_0$ has zero real part and nonzero imaginary part, whereas the expression without $i$ is nonzero and real.
  - Exact formula: `fourierCoeffDist_navierStokesBilinear_apply_of_ne_zero` (`Existence.lean`) proves the exact coordinatewise formula including `Complex.I`.

### 3. Linear Heat Semigroup Constant in the Combined $X$-Norm (Equation (6), lines 283–286)

- **Source statement (`arXiv:2402.01038v1`, Subsection 3.1, Equation (6), lines 283–286):**  
  After computing $\|e^{\mu t \Delta} v_0\|_{\mathcal{PM}^2} = \|v_0\|_{PM^2}$ and $\|e^{\mu t \Delta} v_0\|_{\mathcal{Z}^4} = \mu^{-1} \|v_0\|_{PM^2}$, Equation (6) writes $\vertiii{e^{\mu t \Delta} v_0} \le c \|v_0\|_{PM^2}$ with $c = \max\{1, \mu^{-1}\}$.
- **Discrepancy:**  
  Under the sum norm $\vertiii{f} = \|f\|_{\mathcal{PM}^2} + \|f\|_{\mathcal{Z}^4}$ (line 216), the exact value is $\vertiii{e^{\mu t \Delta} v_0} = (1 + \mu^{-1}) \|v_0\|_{PM^2}$, which strictly exceeds $\max\{1, \mu^{-1}\} \|v_0\|_{PM^2}$ whenever $v_0 \neq 0$ and $\mu > 0$. Taking $c = 1 + \mu^{-1}$ (or $c = 2 \max\{1, \mu^{-1}\}$) repairs the bound.
- **Lean witness and resolution:**  
  - Witness: `exists_norm_heat_gt_max_mul` (`Existence.lean`, packaged in `linear_estimate_sharp_constant` in `RegularityNotes.lean`) constructs a nonzero divergence-free, real-valued $v_0 \in PM^2_0(\mathbb{T}^3)$ at $\mu = 1$ with $\max\{1, 1^{-1}\} \|v_0\|_{PM^2} < \vertiii{e^{t \Delta} v_0}$.
  - Amended bounds: `norm_heat_solutionSpaceX` ($\vertiii{e^{\mu t \Delta} v_0} = (1 + \mu^{-1}) \|v_0\|_{PM^2}$) and `norm_heat_solutionSpaceX_le` ($\vertiii{e^{\mu t \Delta} v_0} \le 2 \max\{1, \mu^{-1}\} \|v_0\|_{PM^2}$).

### 4. Sign Omission in the Weighted Bilinear Form Display (Equation (12), lines 428–430)

- **Source statement (`arXiv:2402.01038v1`, Section 4, Equation (12), lines 428–430):**  
  Equation (12) displays $B(F, G) = \int_0^t e^{\mu b(t)|D|} e^{\mu(t-s)\Delta}[\mathbb{P}\mathrm{div}(e^{-\mu b(s)|D|} F \otimes e^{-\mu b(s)|D|} G)(s, \cdot)]\,\mathrm{d}s$ without a leading minus sign.
- **Discrepancy:**  
  Both the weighted Duhamel formula in Equation (11) (line 422) and the Fourier-mode formula in Equation (13) (line 438) carry the minus sign $-\int_0^t \dots$, which is required so that $v = e^{-\mu b(t)|D|} V$ solves the unweighted Navier–Stokes Duhamel equation (3).
- **Lean resolution:**  
  `weightedBilinearSqrt` and `weightedBilinearLinear` (`WeightedEstimates.lean`) include the leading minus sign in accordance with Equations (11) and (13), yielding the exact intertwining identities `backwardExpSqrt_weightedBilinearSqrt` and `backwardExpLinear_weightedBilinearLinear`.

## Source & Attribution

- **Title**: *Improved regularity and analyticity of Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the torus*
- **Author(s)**: David M. Ambrose, Milton C. Lopes Filho, Helena J. Nussenzveig Lopes
- **Copyright**: Copyright © 2024 David M. Ambrose, Milton C. Lopes Filho, Helena J. Nussenzveig Lopes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01038 (`arXiv:2402.01038v1`); DOI: https://doi.org/10.1007/s00605-024-02012-7; *Monatshefte für Mathematik* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the compiled mathematical content (Sections 1–4) of Ambrose, Lopes Filho, and Nussenzveig Lopes (`arXiv:2402.01038v1`).

The paper studies global mild solutions of the three-dimensional incompressible Navier–Stokes equations on the periodic torus $\mathbb{T}^3 = (\mathbb{R} / 2\pi\mathbb{Z})^3$ with small initial data in the critical pseudomeasure space $PM^2_0(\mathbb{T}^3)$:

$$
\begin{cases}
\partial_t v + \mathbb{P}\,\mathrm{div}(v \otimes v) = \mu \Delta v, & (t, x) \in (0, \infty) \times \mathbb{T}^3, \\
\mathrm{div}(v) = 0, & (t, x) \in [0, \infty) \times \mathbb{T}^3, \\
v(0, \cdot) = v_0, & x \in \mathbb{T}^3,
\end{cases}
$$

where $\mu > 0$ is the kinematic viscosity and $\mathbb{P} = \mathbb{I} - \nabla \Delta^{-1} \mathrm{div}$ is the Leray projector onto divergence-free vector fields. Working in the two-norm parabolic Banach space $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ endowed with $\vertiii{f} = \|f\|_{\mathcal{PM}^2} + \|f\|_{\mathcal{Z}^4}$, the formalization establishes:

1. **Critical-space comparison and functional-analytic preliminaries (Sections 1–2):** mutual non-inclusion between $PM^2(\mathbb{T}^3)$ and the derivative-Wiener space $X^{-1}(\mathbb{T}^3)$, three-dimensional $\ell^2$/$\ell^\infty$ lattice norm bounds, the punctured three-dimensional lattice convolution bound $\sum_{j \in \mathbb{Z}^3_* \setminus \{k\}} |j|^{-2} |k - j|^{-2} \le c / |k|$ (Lemma 1), the abstract quadratic Banach fixed-point theorem (Lemma 2), and completeness and norm formulas for $\mathcal{PM}^b$, $\mathcal{Z}^c$, and $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$.
2. **Global existence and parabolic regularity gain in $X$ (Section 3, Theorem 1):** continuity of the heat semigroup $e^{\mu t \Delta} : PM^2_0(\mathbb{T}^3) \to X$ and the Duhamel convective Leray bilinear operator $B : X \times X \to X$, yielding a unique small-data global mild solution $v \in \mathcal{PM}^2 \cap \mathcal{Z}^4$ preserving divergence-freeness and real-valuedness.
3. **Spatial strip analyticity and $PM^a$ regularity at all positive times (Section 4, Theorem 2):** exponential Fourier multiplier estimates (Claims 1 and 2) for the weights $b(t) = \sqrt{t}$ and $b(t) = \alpha t$ ($\alpha \in (0, 1)$), weighted fixed-point solutions $V_{\sqrt{\cdot}} = e^{\mu \sqrt{t} |D|} v$ and $V_{\alpha\cdot} = e^{\mu \alpha t |D|} v$ in $X$, exponential Fourier coefficient decay at rate $R_\alpha = \max\{\mu \sqrt{t}, \mu \alpha t\}$, holomorphic extendability on the complex tube $\mathcal{S}_{R_\alpha} = \{z \in \mathbb{C}^3 : \|\mathrm{Im}(z)\|_2 < R_\alpha\}$, convergent complex and real Taylor power series on Euclidean balls of full radius $R_\alpha$, and membership $v(t, \cdot) \in PM^a(\mathbb{T}^3)$ for every $a \ge 0$ and every $t > 0$.

## Module Structure

| Source Section (`arXiv:2402.01038v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2402_01038`) |
|:--- |:--- |:--- |
| Root export | [`Papers/arxiv_2402_01038.lean`](Papers/arxiv_2402_01038/) | Re-exports all paper modules in `namespace Papers.arxiv_2402_01038` |
| Section 1 (Introduction & Definition 1) & Section 2 (Preliminaries, Lemmas 1–2, Definitions 2–3) | [`Preliminaries.lean`](Papers/arxiv_2402_01038/Preliminaries.lean) | `Torus3`, `ZeroMeanVecPM3`, `SpaceTimePM3`, `SpaceTimeZ3`, `SolutionSpaceX`, `exists_zeroMeanVecPM3_two_not_wienerDeriv`, `exists_wienerDeriv_vec_not_memPseudomeasure_two`, `norm_intVec_linfty_bounds`, `key_lemma_explicit`, `key_lemma`, `fixed_point_lemma`, `fixed_point_lemma_complex` |
| Section 3 (Existence of solutions, Theorem 1) | [`Existence.lean`](Papers/arxiv_2402_01038/Existence.lean) | `convectiveModeSum`, `integral_norm_cubed_mul_convectiveModeSum_le_mul_norm`, `heatSemigroupX`, `navierStokesBilinear`, `IsMildNavierStokesSolution`, `existenceSmallDataRadius`, `cannoneKarchSolution`, `eq_cannoneKarchSolution_of_isMild`, `isDivergenceFree_cannoneKarchSolution`, `isRealVecDist_cannoneKarchSolution`, `existence_theorem` |
| Section 4 (Claims 1–2 & Subsection 4.1, weighted heat semigroups) | [`WeightedHeat.lean`](Papers/arxiv_2402_01038/WeightedHeat.lean) | `claim_one_sqrt`, `claim_one_linear`, `claim_two_sqrt`, `claim_two_linear`, `backwardExpSqrt`, `backwardExpLinear`, `weightedHeatSqrt`, `weightedHeatLinear` |
| Section 4 (Subsection 4.2, weighted Duhamel bilinear operators) | [`WeightedEstimates.lean`](Papers/arxiv_2402_01038/WeightedEstimates.lean) | `weightedBilinearSqrt`, `weightedBilinearLinear`, `norm_weightedBilinearSqrt_le`, `norm_weightedBilinearLinear_le`, `backwardExpSqrt_weightedBilinearSqrt`, `backwardExpLinear_weightedBilinearLinear` |
| Section 4 (Analyticity of solutions, Theorem 2) | [`Analyticity.lean`](Papers/arxiv_2402_01038/Analyticity.lean) | `analyticitySmallDataRadius`, `weightedSolutionSqrt`, `weightedSolutionLinear`, `backwardExpSqrt_weightedSolutionSqrt_eq`, `backwardExpLinear_weightedSolutionLinear_eq`, `hasExpFourierDecay_cannoneKarchSolution`, `memPseudomeasure_cannoneKarchSolution`, `analyticity_theorem`, `analyticity_real_theorem` |
| Source notes & witnesses (Remark 1, Eqs. (5)–(6), Eq. (12)) | [`RegularityNotes.lean`](Papers/arxiv_2402_01038/RegularityNotes.lean) | `remark1Counterexample`, `not_memPseudomeasure_four_remark1Counterexample_Ioo`, `cannoneKarchSolution_memPseudomeasure_four_forall_pos`, `bHat_missing_I_disproof`, `linear_estimate_sharp_constant` |

## Verification

Build and check the full paper target from the workspace root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2402_01038
```
