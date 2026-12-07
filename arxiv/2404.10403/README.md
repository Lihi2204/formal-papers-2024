# Determining the Order of Time and Spatial Fractional Derivatives (`arXiv:2404.10403v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ravshan Ashurov and Ilyoskhuja Sulaymonov, *Determining the order of time and spatial fractional derivatives* (`arXiv:2404.10403v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical adjustments and domain clarifications identified when formalizing the compiled LaTeX source (`main.tex`) of:

- **Title**: *Determining the order of time and spatial fractional derivatives*
- **Authors**: Ravshan Ashurov, Ilyoskhuja Sulaymonov
- **Identifier**: `arXiv:2404.10403v1` (`https://arxiv.org/abs/2404.10403v1`)

Items 1–5 below are accompanied by compiling, `sorry`-free counterexamples and repaired formulations in [`Papers/arxiv_2404_10403/Errata.lean`](Papers/arxiv_2404_10403/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); items 6–8 document routine domain and regularity clarifications made explicit in Lean.

---

### 1. Spatial Regularity Requirement in Definition 2.1 (`main.tex:225`)

- **Compiled statement**: Definition 2.1 requires a solution $u$ of the abstract fractional Cauchy problem $D_t^\rho u(t) + A^\sigma u(t) = 0$ on $(0, T]$ with initial datum $\varphi \in H$ to satisfy $A u \in C((0, T]; H)$, i.e., $u(t) \in D(A^1)$ for all $t \in (0, T]$.
- **Note**: For $\sigma \in (0, 1)$, the abstract evolution equation $D_t^\rho u(t) + A^\sigma u(t) = 0$ only requires $u(t) \in D(A^\sigma)$ (and $A^\sigma u \in C((0, T]; H)$, matching the proof at `main.tex:514`). When $\varphi \in H \setminus D(A^{1 - \sigma})$ and $\sigma < 1$, the Fourier–Mittag-Leffler series $u(t) = \sum_{k=0}^\infty \varphi_k E_\rho(-\lambda_k^\sigma t^\rho) v_k$ satisfies $u(t) \in D(A^\sigma)$ for every $t > 0$ (since $|E_\rho(-\lambda_k^\sigma t^\rho)| \le C / (1 + \lambda_k^\sigma t^\rho)$), yet fails to lie in $D(A^1)$ for any $t > 0$.
- **Counterexample (`Papers.arxiv_2404_10403.erratum_def1_not_mem_domain_A`)**: On $H = \ell^2(\mathbb{N}, \mathbb{R})$ with eigenvalues $\lambda_k = (k + 1)^2$, initial datum $\varphi_k = (k + 1)^{-1} \in \ell^2$, and $\sigma = \rho = 1/2$, the forward series at $t = 1$ lies in $D(A^{1/2})$ (where the $k$-th term has weight $\lambda_k^{1/2} \varphi_k E_{1/2}(-(k + 1)) = O((k + 1)^{-1}) \in \ell^2$) but does not lie in $D(A^1)$ (where $\lambda_k^1 \varphi_k E_{1/2}(-(k + 1)) \asymp 1 \notin \ell^2$).
- **Formalization**: Replace $A u \in C((0, T]; H)$ in Definition 2.1 (`IsForwardSolution` in [`Defs.lean`](Papers/arxiv_2404_10403/Defs.lean)) by $u(t) \in D(A^\sigma)$ for $t \in (0, T]$ and $A^\sigma u \in C((0, T]; H)$, and also prove Remark 2.3 (`exists_unique_strong_forward_solution_with_domain` in [`ForwardProblem.lean`](Papers/arxiv_2404_10403/ForwardProblem.lean)) showing that for any initial datum $\varphi \in H$, the unique strong solution satisfies $u(t) \in D(A^\sigma)$ for every $t \in (0, T]$.

---

### 2. Circular-Arc Derivative Bound Near $t = 1^+$ in Lemma 3.2 (`main.tex:361`)

- **Compiled statement**: Lemma 3.2 asserts that for all $t > 1$, the circular Hankel arc integral $g(\rho) = i\beta \int_{-1}^1 F(e^{i\beta s}, \rho) e^{i\beta s}\,\mathrm{d}s$ ($\beta = \frac{3\pi}{4}\rho$) satisfies $\|g'(\rho)\| \le C \ln t / (\lambda^\sigma t^\rho)^2$.
- **Note**: As $t \to 1^+$, the right-hand side $C \ln t / (\lambda^\sigma t^\rho)^2 \to 0$, whereas the left-hand side $\|g'(\rho)\|$ converges to its value at $t = 1$, which is strictly positive because differentiating the factor $e^{2 i \beta s} / (e^{i \beta s} + \lambda^\sigma t^\rho)$ with respect to $\rho$ leaves a non-vanishing angular derivative even at $t = 1$.
- **Counterexample (`Papers.arxiv_2404_10403.erratum_lem3_not_bound_near_one`)**: For $\lambda = 1$, $\sigma = 1$, and $\rho = 1/2$, we prove $\|g'(1/2)\|_{t=1} > 0$ and continuity of $t \mapsto \|g'(1/2)\|$ at $t = 1$, ruling out any bound of the form $C \ln t / (\lambda^\sigma t^{1/2})^2$ on $(1, \infty)$.
- **Formalization**: Replace $\ln t$ in the numerator by $1 + \ln t$ (`norm_deriv_hankelArc_le` in [`MittagLefflerMonotonicity.lean`](Papers/arxiv_2404_10403/MittagLefflerMonotonicity.lean)), which yields $\|g'(\rho)\| \le C \ln t / (\lambda^\sigma t^\rho)^2$ on $[2, \infty)$ (`norm_deriv_hankelArc_le_of_two_le`, since $1 + \ln t \le (1 / \ln 2 + 1) \ln t$ for $t \ge 2$).

---

### 3. Principal-Part Derivative Bound Near $t = 1^+$ in Lemma 3.3, Eq. (3.6) (`main.tex:391-392`)

- **Compiled statement**: In Lemma 3.3, Eq. (3.6) states that for all $t > 1$ and $\rho \in (0, 1)$, the principal asymptotic term $p(\rho, \sigma, t) = (\Gamma(1 - \rho) \lambda^\sigma t^\rho)^{-1}$ satisfies $\partial_\rho p(\rho, \sigma, t) \le -(\lambda^\sigma t^\rho)^{-1}$.
- **Note**: Using $\Gamma(2 - \rho) = (1 - \rho)\Gamma(1 - \rho)$ and $\Psi(2 - \rho) = \Psi(1 - \rho) + (1 - \rho)^{-1}$, the exact derivative is
  $$\partial_\rho p(\rho, \sigma, t) = -\frac{(1 - \rho)(\ln t - \Psi(2 - \rho)) + 1}{\Gamma(2 - \rho)\lambda^\sigma t^\rho}.$$
  For $t > 1$ close to $1$ and $\rho$ close to $0$, $\ln t - \Psi(2 - \rho) \approx \ln t - \Psi(2) < 0$ (since $\Psi(2) = 1 - \gamma > 0$), so the numerator is strictly less than $\Gamma(2 - \rho)$ and the inequality fails.
- **Counterexample (`Papers.arxiv_2404_10403.erratum_lem1_principal_deriv_near_one`)**: For $\lambda = 1$, $\sigma = 1$, $t = 11/10 > 1$, and $\rho = 1/100 \in (0, 1)$, we prove $\partial_\rho p(1/100, 1, 11/10) > -(1^1 (11/10)^{1/100})^{-1}$.
- **Formalization**: Restrict Eq. (3.6) to $t \ge 2$ (`deriv_mlPrincipalPart_le` in [`MittagLefflerMonotonicity.lean`](Papers/arxiv_2404_10403/MittagLefflerMonotonicity.lean)), matching `main.tex:415` in the paper's proof, where $\Psi(2 - \rho) \le \Psi(2) \le \ln 2 \le \ln t$ and $\Gamma(2 - \rho) \le 1$, which makes $\partial_\rho p(\rho, \sigma, t) \le -(\lambda^\sigma t^\rho)^{-1}$ hold for all $\rho \in (0, 1)$.

---

### 4. Missing $\lambda_1^\sigma$ Factor and Endpoint Strictness in Theorem 2.5, Eq. (2.5) (`main.tex:262-266`)

- **Compiled statement**: Theorem 2.5 states that for $\rho \in [\rho_0, 1)$, the first inverse problem $|(u(t_0), v_1)| = d_0$ has a unique solution if and only if Eq. (2.5) holds:
  $$e^{-\lambda_1^\sigma t_0} \le \frac{d_0}{|\varphi_1|} < E_{\rho_0}(-t_0^{\rho_0}).$$
- **Note**: Two discrepancies appear in Eq. (2.5): (i) the factor $\lambda_1^\sigma$ is omitted inside the argument of $E_{\rho_0}(-\lambda_1^\sigma t_0^{\rho_0})$ on the right-hand side; and (ii) because $\rho \mapsto E_\rho(-\lambda_1^\sigma t_0^\rho)$ is strictly decreasing on $[\rho_0, 1]$ with $\rho \in [\rho_0, 1)$ closed at $\rho_0$ and open at $1$, the value at $\rho = 1$ ($e^{-\lambda_1^\sigma t_0}$) is excluded while the value at $\rho = \rho_0$ ($E_{\rho_0}(-\lambda_1^\sigma t_0^{\rho_0})$) is attained.
- **Counterexample (`Papers.arxiv_2404_10403.erratum_t2_missing_lambda_pow_sigma`)**: For $\lambda_1 = 2$, $\sigma = 1$, $\rho_0 = 1/2$, and any $t_0 \ge 2$, we prove $E_{1/2}(-2 t_0^{1/2}) < E_{1/2}(-t_0^{1/2})$, so any $d_0$ with $d_0 / |\varphi_1| \in (E_{1/2}(-2 t_0^{1/2}), E_{1/2}(-t_0^{1/2}))$ satisfies the published inequality Eq. (2.5) yet admits no solution $\rho \in [1/2, 1)$.
- **Formalization**: State the sharp image condition
  $$e^{-\lambda_1^\sigma t_0} < \frac{d_0}{|\varphi_1|} \le E_{\rho_0}(-\lambda_1^\sigma t_0^{\rho_0})$$
  in `first_inverse_problem_unique_iff` ([`InverseProblemRho.lean`](Papers/arxiv_2404_10403/InverseProblemRho.lean)).

---

### 5. Decoupled Box Inequalities vs. Curvilinear Image in Theorem 2.7, Eqs. (2.5) and (2.7) (`main.tex:293-298`)

- **Compiled statement**: Theorem 2.7 asserts that for $\rho \in [\rho_0, \rho_1]$ and $\sigma > 0$, the two-parameter inverse problem $|(u(t_0), v_1)| = d_0$, $|(u(t_1), v_1)| = d_1$ has a unique solution if and only if $(d_0 / |\varphi_1|, d_1 / |\varphi_1|)$ satisfies the decoupled inequalities Eq. (2.5) and Eq. (2.7) ($E_{\rho_1}(-\lambda_1^\sigma t_1^{\rho_1}) \le d_1 / |\varphi_1| < E_{\rho_0}(-t_1^{\rho_0})$).
- **Note**: In addition to Eq. (2.7) still depending on the unknown parameter $\sigma$ on the left and omitting $\lambda_1^\sigma$ on the right, the image of $[\rho_0, \rho_1] \times (0, \infty)$ under the coupled map $(\rho, \sigma) \mapsto (E_\rho(-\lambda_1^\sigma t_0^\rho), E_\rho(-\lambda_1^\sigma t_1^\rho))$ is a curved region rather than a Cartesian rectangle: fixing $d_1 / |\varphi_1| = E_\rho(-\lambda_1^\sigma t_1^\rho)$ uniquely determines $\sigma = \sigma(\rho)$, restricting $d_0 / |\varphi_1|$ to the one-dimensional interval between $E_{\rho_1}(-\lambda_1^{\sigma(\rho_1)} t_0^{\rho_1})$ and $E_{\rho_0}(-\lambda_1^{\sigma(\rho_0)} t_0^{\rho_0})$.
- **Counterexample (`Papers.arxiv_2404_10403.erratum_t3_box_not_in_image`)**: For $\lambda_1 = 2$, $\rho_0 = 1/4$, $\rho_1 = 3/4$, and any $t_0 > t_1 \ge 2$, we construct explicit $(d_0, d_1) \in (0, E_{1/4}(-t_0^{1/4})) \times (0, E_{1/4}(-t_1^{1/4}))$ (which also lies inside the decoupled product rectangle of Eqs. (2.5) and (2.7) for all sufficiently large $\sigma > 0$) for which no $(\rho, \sigma) \in [1/4, 3/4] \times (0, \infty)$ satisfies both observation equations simultaneously.
- **Formalization**: Formalize both the exact curvilinear image equivalence and the coupled interval solvability criterion in `two_param_inverse_problem_unique_iff_gt_one` and `two_param_inverse_problem_unique_iff_lt_one` ([`InverseProblemTwoParam.lean`](Papers/arxiv_2404_10403/InverseProblemTwoParam.lean)).

---

### 6. Explicit Differentiability Domain for the Caputo Derivative in Eq. (1.2) and Theorems 2.2, 2.5, and 2.7 (`main.tex:101-106`)

- **Compiled statement**: Eq. (1.2) defines $D_t^\rho h(t) = \frac{1}{\Gamma(1 - \rho)} \frac{\mathrm{d}}{\mathrm{d}t} \int_0^t (t - \xi)^{-\rho}(h(\xi) - h(0))\,\mathrm{d}\xi$ for $t > 0$, "provided the right-hand side exists" (`main.tex:106`).
- **Formalization**: Because Lean's `deriv` is totalized (assigning `0` at points of non-differentiability), uniqueness in `forward_problem_unique` / `exists_unique_isForwardSolution_on_Icc` ([`ForwardProblem.lean`](Papers/arxiv_2404_10403/ForwardProblem.lean)), `abs_inner_basis_zero_isForwardSolution` / `first_inverse_problem_unique_iff` ([`InverseProblemRho.lean`](Papers/arxiv_2404_10403/InverseProblemRho.lean)), and `two_param_inverse_problem_unique_iff_gt_one` / `two_param_inverse_problem_unique_iff_lt_one` ([`InverseProblemTwoParam.lean`](Papers/arxiv_2404_10403/InverseProblemTwoParam.lean)) explicitly assumes `DifferentiableOn ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0)) (Set.Ioo 0 T)`. The Fourier–Mittag-Leffler solution is proved to satisfy this regularity in `forwardSeries_differentiableOn_riemannLiouvilleIntegral`.

---

### 7. Explicit Non-Vanishing First Mode $\varphi_1 \neq 0$, $\sigma$-Dependence of $T_0$, and Definition 2.6 Reference (`main.tex:262-267`, `main.tex:288`, `main.tex:293-298`, `main.tex:390`, `main.tex:443`)

- **Compiled statement**: Theorem 2.5 (Eq. (2.5)) and Theorem 2.7 (Eq. (2.7)) divide by $|\varphi_1| = |(\varphi, v_1)|$ without listing $\varphi_1 \neq 0$ explicitly; Lemma 3.3 (`main.tex:390`) and Theorem 2.5 (`main.tex:263`) write $T_0 = T_0(\lambda_1, \rho_0)$ while the proof bound $t^{\rho_0} > C(1/\rho_0 + \ln t) / \lambda^\sigma$ (`main.tex:443`) depends on $\sigma$; and Definition 2.6 (`main.tex:288`) cites Eq. (2.1) where Eq. (2.2) is the forward problem.
- **Formalization**: `first_inverse_problem_unique_iff`, `two_param_inverse_problem_unique_iff_gt_one`, and `two_param_inverse_problem_unique_iff_lt_one` make `hφ0 : b.repr φ 0 ≠ 0` explicit; `deriv_mittagLefflerOne_rho_neg_of_threshold`, `exists_threshold_strictAntiOn_mittagLefflerOne`, and `first_inverse_problem_unique_iff` quantify `∃ T₀ ≥ 2` after fixing $\sigma > 0$ (making $T_0$'s dependence on $(\lambda_1, \sigma, \rho_0)$ explicit); and `IsTwoParamInverseSolution` references the forward problem Eq. (2.2).

---

### 8. Explicit $\lambda_1 \neq 1$ Regime Split and Global Chain-Rule Jacobian Proof in Theorem 2.7 (`main.tex:283`, `main.tex:599-715`)

- **Compiled statement**: Following `main.tex:283` (assuming $\lambda_1 \neq 1$ without loss of generality), Section 5 analyzes the Jacobian determinant $\mathbb{D}(\rho, \sigma)$ in Eq. (5.2) separately for $\lambda_1 > 1$ (`main.tex:602-653`, Eq. (5.3)) and $0 < \lambda_1 < 1$ (`main.tex:655-715`, Eq. (5.4)) using large-argument Hankel asymptotics.
- **Note**: In the regime $0 < \lambda_1 < 1$, the argument $X = \lambda_1^\sigma t^\rho$ becomes arbitrarily small as $\sigma \to \infty$, so a fixed large-argument threshold $T_1$ independent of $\sigma$ does not follow directly from the large-$X$ Hankel remainder bounds (`main.tex:696-703`).
- **Formalization**: We split Theorem 2.7 into `two_param_inverse_problem_unique_iff_gt_one` ($\lambda_1 > 1$) and `two_param_inverse_problem_unique_iff_lt_one` ($0 < \lambda_1 < 1$), and in [`InverseProblemRhoSigma.lean`](Papers/arxiv_2404_10403/InverseProblemRhoSigma.lean) establish the strict Jacobian sign uniformly for all $(\rho, \sigma) \in [\rho_0, \rho_1] \times \mathbb{R}$ via the exact $X = \lambda^\sigma t^\rho$ chain-rule factorization (`inverseJacobianDet_eq_chain_factor`) together with uniform bounds on $|\partial_\rho E_\rho(-X)| / (X |\partial_X E_\rho(-X)|)$ across both small ($0 < X \le 1$) and large ($X \ge 1$) regimes (`exists_bound_rho_div_mul_arg_deriv`), yielding `inverseJacobianDet_pos_of_gt_one` and `inverseJacobianDet_neg_of_lt_one` with separation ratio $c_0(\rho_0, \rho_1) > 1$.

## Source & Attribution

- **Title**: *Determining the order of time and spatial fractional derivatives*
- **Author(s)**: Ravshan Ashurov, Ilyoskhuja Sulaymonov
- **Copyright**: Copyright © 2024 Ravshan Ashurov, Ilyoskhuja Sulaymonov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.10403v1 (`arXiv:2404.10403v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

The paper investigates an abstract fractional Cauchy problem in a separable real Hilbert space $H$:
$$D_t^\rho u(t) + A^\sigma u(t) = 0 \quad (0 < t \le T), \qquad u(0) = \varphi,$$
where $0 < \rho < 1$, $\sigma > 0$, $D_t^\rho$ is the Caputo fractional derivative of order $\rho$, and $A$ is a positive self-adjoint operator with compact resolvent and eigenvalues $0 < \lambda_1 \le \lambda_2 \le \cdots \to \infty$. After establishing existence and uniqueness for the forward problem (Section 4) and asymptotic derivative/monotonicity properties of the Mittag-Leffler function $E_\rho(-\lambda^\sigma t^\rho)$ along a Hankel contour (Section 3), the paper resolves two inverse problems from single-mode Fourier measurements $|\langle v_1, u(t)\rangle|$ (Section 5):

- [`Papers/arxiv_2404_10403.lean`](Papers/arxiv_2404_10403/): Top-level umbrella module re-exporting all submodules below.
- [`Papers/arxiv_2404_10403/Defs.lean`](Papers/arxiv_2404_10403/Defs.lean): Spectral eigenvalue predicate (`IsSpectralEigenvalues`), spectral fractional powers $A^\sigma$ (`fractionalPower`), Caputo derivative from $0$ (`caputoDerivFromZero`), strong forward solution predicates (`IsForwardSolution`, `IsStrictForwardSolution`), Fourier–Mittag-Leffler series (`forwardSeries`), one- and two-parameter inverse problem predicates (`IsFirstInverseSolution`, `IsTwoParamInverseSolution`), Hankel contour integrals (`hankelKernel`, `hankelRayPlus`, `hankelRayMinus`, `hankelArc`), asymptotic splitting (`mlPrincipalPart`, `mlRemainderPart`), and the two-time Jacobian determinant (`inverseJacobianDet`).
- [`Papers/arxiv_2404_10403/ForwardProblem.lean`](Papers/arxiv_2404_10403/ForwardProblem.lean): Scalar fractional mode ODE solution and uniqueness (`scalarMode_caputoDerivFromZero`, `scalarMode_unique`), Hilbert-scale regularity and series convergence (`forwardSeries_memHilbertScale_and_norm_bound`, `forwardSeries_isForwardSolution`), Theorem 2.2 (`forward_problem_unique`, `exists_unique_isForwardSolution_on_Icc`), and Remark 2.3 (`exists_unique_strong_forward_solution_with_domain`).
- [`Papers/arxiv_2404_10403/MittagLefflerContour.lean`](Papers/arxiv_2404_10403/MittagLefflerContour.lean): Decay estimate $|E_\rho(-t)| \le C / (1 + t)$ (`mittagLefflerOne_neg_decay_bound`), Hankel contour asymptotic decomposition $E_\rho(-\lambda^\sigma t^\rho) = p(\rho, \sigma, t) + \operatorname{Re} q(\rho, \sigma, t)$ (`mittagLefflerOne_neg_eq_principal_add_remainder`), and Lemma 3.1 ray derivative bounds (`norm_deriv_hankelRayPlus_le`, `norm_deriv_hankelRayMinus_le`).
- [`Papers/arxiv_2404_10403/MittagLefflerMonotonicity.lean`](Papers/arxiv_2404_10403/MittagLefflerMonotonicity.lean): Lemma 3.2 circular-arc derivative bounds (`norm_deriv_hankelArc_le`, `norm_deriv_hankelArc_le_of_two_le`), Lemma 3.3 principal-part and remainder bounds (`deriv_mlPrincipalPart_le`, `norm_deriv_mlRemainderPart_le`) and strict monotonicity of $\rho \mapsto E_\rho(-\lambda^\sigma t^\rho)$ on $[\rho_0, 1]$ (`deriv_mittagLefflerOne_rho_neg_of_threshold`, `exists_threshold_strictAntiOn_mittagLefflerOne`), and Lemma 3.4 $\sigma$-derivative bound for $q(\rho, \sigma, t)$ (`norm_deriv_sigma_mlRemainderPart_lt`).
- [`Papers/arxiv_2404_10403/InverseProblemRho.lean`](Papers/arxiv_2404_10403/InverseProblemRho.lean): Section 5 (first part) — first-mode Fourier identity (`abs_inner_basis_zero_isForwardSolution`) and Theorem 2.5 (`first_inverse_problem_unique_iff`), establishing necessary and sufficient conditions for unique recovery of $\rho \in [\rho_0, 1)$ from $|\langle v_1, u(t_0)\rangle| = d_0$.
- [`Papers/arxiv_2404_10403/InverseProblemRhoSigma.lean`](Papers/arxiv_2404_10403/InverseProblemRhoSigma.lean): Section 5 (second part, Jacobian analysis) — Jacobian determinant decomposition (`inverseJacobianDet_eq_decomposition`) and strict sign bounds for $\lambda_1 > 1$ and $0 < \lambda_1 < 1$ (`inverseJacobianDet_pos_of_gt_one`, `inverseJacobianDet_neg_of_lt_one`).
- [`Papers/arxiv_2404_10403/InverseProblemTwoParam.lean`](Papers/arxiv_2404_10403/InverseProblemTwoParam.lean): Section 5 (second part, Theorem 2.7) — simultaneous recovery of $(\rho, \sigma) \in [\rho_0, \rho_1] \times (0, \infty)$ from $|\langle v_1, u(t_0)\rangle| = d_0$ and $|\langle v_1, u(t_1)\rangle| = d_1$ (`two_param_inverse_problem_unique_iff_gt_one`, `two_param_inverse_problem_unique_iff_lt_one`) and an intended-domain witness on $\ell^2(\mathbb{N}, \mathbb{R})$ (`two_param_inverse_problem_stdL2_witness`).
- [`Papers/arxiv_2404_10403/Errata.lean`](Papers/arxiv_2404_10403/Errata.lean): Concrete, `sorry`-free counterexamples on genuine carriers for the five source discrepancies documented in `## Formalization Notes`.

## Scope

- Every numbered definition, lemma, proposition, theorem, corollary, and remark in `arXiv:2404.10403v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Five local mathematical discrepancies in the preprint (Items 1–5 of `## Formalization Notes`) are witnessed by explicit counterexamples in [`Errata.lean`](Papers/arxiv_2404_10403/Errata.lean) and repaired in the main theorem statements (`IsForwardSolution`, `norm_deriv_hankelArc_le`, `deriv_mlPrincipalPart_le`, `first_inverse_problem_unique_iff`, and `two_param_inverse_problem_unique_iff_gt_one` / `two_param_inverse_problem_unique_iff_lt_one`), alongside three explicit domain and regularity clarifications (Items 6–8).
