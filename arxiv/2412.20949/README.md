# A Vector Bernstein Inequality for Self-Normalized Martingales (`arXiv:2412.20949v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ingvar Ziemann's paper *"A Vector Bernstein Inequality for Self-Normalized
Martingales"* (`arXiv:2412.20949v2`, submitted 2024-12-30). Every definition, lemma, theorem,
corollary, counterexample, and non-vacuity witness is formalized and verified in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing `arXiv:2412.20949v2`
(Ingvar Ziemann, *"A Vector Bernstein Inequality for Self-Normalized Martingales"*, submitted
2024-12-30), together with formal counterexamples satisfying all standing assumptions of the paper
and the corresponding amended theorems.

---

### 1. Variance Rescaling and $\varepsilon^{-2}$ Prior-Ellipsoid Threshold in Theorem 1

- **Compiled source location (`arXiv:2412.20949v2`)**:
  `sections/paper.tex`, Section 1.1, Theorem 1
  (`\label{thm:selfnormalizedbernstein}`, lines 33–40, eq. `\label{eq:selfnormbern}`), and
  Section 2.2 (`\label{proof:selfnormalizedbernstein}`, lines 166 and 186).
- **Note**:
  Section 2.2 proves Theorem 1 under the unit-variance normalization
  $\sigma_{\mathrm{var},\varepsilon}^2 \triangleq (1 - \varepsilon)^{-1}\sigma_{\mathrm{var}}^2 = 1$
  (line 166: *"In the sequel, we assume that $\sigma_{\mathrm{var},\varepsilon}^2 = 1$ and note
  that the general result can be recovered by rescaling $S_\tau$"*) with prior covariance
  $\Sigma_\pi = e^{-1}(d + 2)V^{-1}$ supported on the ellipsoid
  $E_\pi = \{\lambda \in \mathbb{R}^d : \lambda^\mathsf{T} V \lambda \le e^{-1}(d + 2)\}$.
  Two scaling steps are omitted when translating back to Theorem 1:
  1. **Prior-ellipsoid Bernstein domain exponent ($\varepsilon^{-2}$ vs $\varepsilon^{-1}$)**:
     Lemma 2 (`\label{lem:emartingale}`, line 219) requires
     $\|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2$ on $E_\pi$. Ensuring
     $\lambda^\mathsf{T} V \lambda \le e^{-1}(d + 2) \implies \lambda^\mathsf{T}(B_W^2 B_X^2)\lambda \le \varepsilon^2$
     requires $V \succeq \varepsilon^{-2} e^{-1}(d + 2) B_W^2 B_X^2$ rather than the $\varepsilon^{-1}$
     factor written on line 186 and line 36.
  2. **Rescaling from $\sigma_{\mathrm{var},\varepsilon}^2 = 1$ to general $\sigma_{\mathrm{var}}^2 > 0$**:
     Normalizing $\tilde{W}_k = W_k / \sigma_{\mathrm{var},\varepsilon}$ so that
     $\tilde{\sigma}_{\mathrm{var},\varepsilon}^2 = 1$ rescales both the noise envelope
     $B_W \mapsto \tilde{B}_W = B_W / \sigma_{\mathrm{var},\varepsilon}$ in the lower bound on $V$
     and the walk $\tilde{S}_\tau = S_\tau / \sigma_{\mathrm{var},\varepsilon}$ inside the adaptive
     ellipsoid-shift weight $\alpha$. Without dividing $B_W^2$ by
     $\sigma_{\mathrm{var},\varepsilon}^2$ (and $\|S_\tau\|$ by $\sigma_{\mathrm{var},\varepsilon}$
     when $\sigma_{\mathrm{var},\varepsilon} < 1$), a bounded centered noise sequence with small
     variance $\sigma_{\mathrm{var}}^2 \ll B_W^2$ produces rare jumps of size $B_W$ with probability
     $\sigma_{\mathrm{var}}^2 / B_W^2 > \delta$ on which the right-hand side of
     `\eqref{eq:selfnormbern}` scales as $O(\sigma_{\mathrm{var}}^2 \log(1/\delta))$ while the
     left-hand side stays bounded away from zero.
- **Formal counterexamples**:
  - `Papers.arxiv_2412_20949.exists_counterexample_unrescaled_selfNormalized_bernstein`
    (`Papers/arxiv_2412_20949/Counterexamples.lean`): constructs a 1D bounded predictable covariate
    process ($X_k \equiv 1$, $B_X = 1$) and a non-degenerate centered bounded martingale difference
    sequence ($B_W = 1$, $\sigma_{\mathrm{var}}^2 = 10^{-4} > 0$) at constant stopping time
    $\tau \equiv 1$ with $\delta = 5 \times 10^{-5}, \varepsilon = 1/2, \nu = 1/2 \in (0, 1)$,
    $\Gamma \succeq 0$, and $V \succ 0$ satisfying
    $V_\tau + \Gamma \succeq e(1 + \nu)^2 V \succeq (1 + \nu)^2 \varepsilon^{-1}(d + 2) B_W^2 B_X^2$
    on every sample path, yet `\eqref{eq:selfnormbern}` holds with probability
    $1 - 10^{-4} < 1 - \delta$.
  - `Papers.arxiv_2412_20949.exists_counterexample_unrescaled_bernstein_inv_eps_sq`
    (`Papers/arxiv_2412_20949/Counterexamples.lean`): shows on the same noise process (with
    $\Gamma = 26, V = 12 e^{-1}$) that even replacing $\varepsilon^{-1}$ by $\varepsilon^{-2}$
    still violates the $1 - \delta$ bound if $B_W^2$ is not rescaled by
    $\sigma_{\mathrm{var},\varepsilon}^{-2}$.
  - `Papers.arxiv_2412_20949.exists_counterexample_prior_ellipsoid_inv_eps`
    (`Papers/arxiv_2412_20949/Counterexamples.lean`): shows that under
    $V = \varepsilon^{-1} e^{-1}(d + 2) B_W^2 B_X^2$, the prior ellipsoid $E_\pi$ contains points
    with $\|\lambda\|_{B_W^2 B_X^2}^2 = \varepsilon > \varepsilon^2$ for every
    $\varepsilon \in (0, 1)$, and exhibits a centered bounded martingale step ($\varepsilon = 10^{-2}$)
    for which the stopped exponential moment of Lemma 2 strictly exceeds $1$ on $E_\pi$.
- **Amended statements**:
  - `Papers.arxiv_2412_20949.selfNormalized_bernstein_unit`
    (`Papers/arxiv_2412_20949/MainTheorem.lean`): proves Theorem 1 in the normalized regime
    $\sigma_{\mathrm{var},\varepsilon}^2 = 1$ with the paper's unrescaled `bernsteinAlpha` under
    $V_\tau + \Gamma \succeq e(1 + \nu)^2 V \succeq (1 + \nu)^2 \varepsilon^{-2}(d + 2) B_W^2 B_X^2$.
  - `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein`
    (`Papers/arxiv_2412_20949/MainTheorem.lean`): proves the general-scale vector Bernstein
    inequality for arbitrary $\sigma_{\mathrm{var}}^2 > 0$ under
    $V_\tau + \Gamma \succeq e(1 + \nu)^2 V \succeq (1 + \nu)^2 \varepsilon^{-2}(d + 2)(B_W^2 / \sigma_{\mathrm{var},\varepsilon}^2) B_X^2$
    with variance-normalized weight `bernsteinAlphaScaled` (together with
    `selfNormalized_vector_bernstein_of_condVarSup_eq_zero` for $\sigma_{\mathrm{var}}^2 = 0$ and
    `selfNormalized_vector_bernstein_unrescaled_alpha` recovering the unrescaled `bernsteinAlpha`
    whenever $\sigma_{\mathrm{var},\varepsilon}^2 \ge 1$).

---

### 2. Trace Term $+\,\mathrm{tr}(\Gamma V_T^{-1})$ in the Unregularized Sub-Gaussian Remark

- **Compiled source location (`arXiv:2412.20949v2`)**:
  `sections/paper.tex`, Section 2.1, Remark (lines 156–161, eq. (2.9)).
- **Note**:
  Applying the Gaussian PAC-Bayesian bound directly to the unregularized quadratic decomposition
  `\eqref{eq:the_self_normalized_process}` with posterior
  $\rho = \mathsf{N}(V_T^{-1} S_T, \Sigma_\rho)$ at $\Sigma_\rho = V_T^{-1}$ and prior
  $\pi = \mathsf{N}(0, \Sigma_\pi)$ at $\Sigma_\pi = \Gamma^{-1}$ produces the trace term
  $\mathrm{tr}(\Sigma_\pi^{-1}\Sigma_\rho + V_T \Sigma_\rho - I_d) = \mathrm{tr}(\Gamma V_T^{-1} + I_d - I_d) = \mathrm{tr}(\Gamma V_T^{-1})$
  (unlike the regularized derivation on line 148 where $\Sigma_\rho = (V_T + \Gamma)^{-1}$ cancels
  $\Gamma + V_T$). Omitting $+\,\mathrm{tr}(\Gamma V_T^{-1})$ allows the right-hand side
  $\log(\det V_T / \det \Gamma) + 2u$ to become negative when $\det \Gamma > e^{2u} \det V_T$,
  whereas the left-hand side vanishes whenever $S_T = 0$.
- **Formal counterexample**:
  `Papers.arxiv_2412_20949.exists_counterexample_unregularized_remark`
  (`Papers/arxiv_2412_20949/SubGaussian.lean`): constructs a 1D non-degenerate centered
  1-sub-Gaussian martingale difference sequence ($\mathbf{E}[W_1^2] = 1/8 > 0$) with deterministic
  covariate $X_1 \equiv 1$ ($V_1 = I_1 \succ 0$), $\Gamma = e^4 I_1 \succ 0$, and $u = 1 \ge 0$,
  for which eq. (2.9) without $+\,\mathrm{tr}(\Gamma V_1^{-1})$ holds with probability
  $1/2 < 1 - e^{-1}$.
- **Formalized statement**:
  `Papers.arxiv_2412_20949.unregularized_subGaussian_selfNormalized_bound`
  (`Papers/arxiv_2412_20949/SubGaussian.lean`): proves that with probability at least $1 - e^{-u}$,
  $\|S_T\|_{V_T^{-1}}^2 - \|S_T\|_{V_T^{-1} \Gamma V_T^{-1}}^2 \le \mathrm{tr}(\Gamma V_T^{-1}) + \log(\det V_T / \det \Gamma) + 2u$.

## Source & Attribution

- **Title**: *A Vector Bernstein Inequality for Self-Normalized Martingales*
- **Author(s)**: Ingvar Ziemann
- **Copyright**: Copyright © 2024 Ingvar Ziemann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20949 (`arXiv:2412.20949v2`, formalized version `arXiv:2412.20949v2`, 2024-12-30); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, remarks, and main theorems of `arXiv:2412.20949v2`
inside `namespace Papers.arxiv_2412_20949`:

1. **Self-normalized martingale geometry and PAC-Bayesian deviation principle**:
   - Predictable $\mathbb{R}^d$-valued covariates $X_k$ (`EuclideanSpace ℝ (Fin d)`), martingale
     difference noise $W_k$, vector random walk $S_t = \sum_{k=1}^t W_k X_k$ (`martingaleSum`),
     design covariance $V_t = \sum_{k=1}^t X_k X_k^\mathsf{T}$ (`designCov`), Mahalanobis quadratic
     forms and seminorms (`mahalanobisSq`, `mahalanobisNorm`), and essential conditional variance
     supremum $\sigma_{\mathrm{var}}^2$ (`condVarSup`) with tilted proxy
     $\sigma_{\mathrm{var},\varepsilon}^2 = (1 - \varepsilon)^{-1}\sigma_{\mathrm{var}}^2$
     (`tiltedCondVarSup`).
   - Completion-of-the-square identities (`selfNormQuadForm_eq_sub_mahalanobisSq`,
     `selfNormQuadForm_eq_reg`, `mahalanobisSq_inv_sub_eq_reg`) and Lemma 1
     (`pacBayes_deviation_event`, `pacBayes_deviation_bound`) proved via the Donsker–Varadhan
     variational formula for Kullback–Leibler divergence (`InformationTheory.klDiv`), Tonelli's
     theorem, and Markov's inequality.
2. **Sub-Gaussian warm-up and Abbasi-Yadkori bound**:
   - Exponential supermartingales for conditionally $\sigma_{\mathrm{subG}}^2$-sub-Gaussian noise
     without boundedness assumptions on $X_k$ (`supermartingale_exp_martingaleSum_sub_subGaussian`,
     `integral_exp_stoppedValue_subGaussian_le_one_of_ae_ne_top`).
   - Multivariate Gaussian quadratic-form expectations and KL divergence identities, yielding the
     fixed-time and stopped Abbasi-Yadkori self-normalized tail bounds
     (`subGaussian_selfNormalized_bound`, `abbasi_yadkori_selfNormalized_bound_of_ae_ne_top`,
     `abbasi_yadkori_selfNormalized_bound`), as well as the repaired unregularized sub-Gaussian
     bound retaining $+\,\mathrm{tr}(\Gamma V_T^{-1})$ (`unregularized_subGaussian_selfNormalized_bound`).
3. **Ellipsoidal priors, exponential supermartingales, and Vector Bernstein inequality**:
   - Lebesgue volumes, continuous uniform probability measures `volume[|·]`, exact covariance
     $\mathbf{E}[U U^\mathsf{T}] = \frac{1}{d+2}\Sigma$ (Lemma 3, `covariance_cond_ellipsoid`), and
     exact KL divergence $\mathrm{d}_{\mathrm{KL}}(\rho, \pi) = \frac{1}{2}\log\frac{\det\Sigma_\pi}{\det\Sigma_\rho}$
     for nested ellipsoids (Lemma 4, `toReal_klDiv_cond_ellipsoid`,
     `toReal_klDiv_cond_shiftedEllipsoid`) across all dimensions $d \in \mathbb{N}$.
   - Conditional Bernstein exponential moment bounds and the stopped Bernstein MGF inequality
     (Lemma 2, `stopped_bernstein_mgf_le_one`, `stopped_bernstein_mgf_le_one_nat`).
   - Theorem 1 in both the unit-scale setting $\sigma_{\mathrm{var},\varepsilon}^2 = 1$
     (`selfNormalized_bernstein_unit`) and general variance scale
     (`selfNormalized_vector_bernstein`, `selfNormalized_vector_bernstein_on_event`,
     `selfNormalized_vector_bernstein_nat`, `selfNormalized_vector_bernstein_of_condVarSup_eq_zero`),
     along with convenient $(1 + \alpha^2)$ and $(1 + \frac{1}{2}\alpha)$ corollaries,
     ridge-regression specializations (`selfNormalized_vector_bernstein_ridge`,
     `selfNormalized_vector_bernstein_ridge_subGaussian`), and a concrete two-dimensional Rademacher
     ordinary-least-squares ($\Gamma = 0$) joint inhabitation witness
     (`exists_intended_domain_bernstein_witness`).

Two normalization discrepancies in `arXiv:2412.20949v2` (rescaling from
$\sigma_{\mathrm{var},\varepsilon}^2 = 1$ together with the $\varepsilon^{-2}$ prior-ellipsoid
threshold in Theorem 1, and the trace term $+\,\mathrm{tr}(\Gamma V_T^{-1})$ in the Section 2.1
Remark) are documented with formal counterexamples and sharp amended theorems in
`## Formalization Notes`.

## Module Map

| Paper section (`arXiv:2412.20949v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (setting, eq. (1.1)), Section 1.1 Remark item 4, Section 2 (`\label{lem:PACBAYES}`, eqs. (2.2)–(2.3)) | `Papers/arxiv_2412_20949/Defs.lean` | `vecOuter`, `mahalanobisSq`, `mahalanobisNorm`, `martingaleSum`, `designCov`, `condVarSup`, `tiltedCondVarSup`, `selfNormQuadForm_eq_reg`, `mahalanobisSq_inv_sub_eq_reg`, `div_one_add_two_mul_le_min`, `pacBayes_deviation_bound` |
| Section 1, Section 2.1 (sub-Gaussian warm-up & Remark) | `Papers/arxiv_2412_20949/SubGaussian.lean` | `IsCondSubGaussian`, `integral_exp_stoppedValue_subGaussian_le_one_of_ae_ne_top`, `abbasi_yadkori_selfNormalized_bound_of_ae_ne_top`, `unregularized_subGaussian_selfNormalized_bound`, `exists_counterexample_unregularized_remark` |
| Section 2.2 (ellipsoidal priors & containment), Section 3 | `Papers/arxiv_2412_20949/Ellipsoid.lean` | `ellipsoid`, `shiftedEllipsoid`, `covariance_cond_ellipsoid`, `toReal_klDiv_cond_ellipsoid`, `toReal_klDiv_cond_shiftedEllipsoid`, `bernsteinAlpha`, `shiftedEllipsoid_subset_ellipsoid_of_bernsteinAlpha` |
| Section 1.1, Section 3 | `Papers/arxiv_2412_20949/ExponentialMartingale.lean` | `IsBoundedMartingaleProcess`, `condExp_exp_inner_mul_ae_le`, `supermartingale_bernsteinExpProcess`, `stopped_bernstein_mgf_le_one`, `stopped_bernstein_mgf_le_one_nat` |
| Section 1.1 (`\label{thm:selfnormalizedbernstein}`, Remarks), Section 2.2 | `Papers/arxiv_2412_20949/MainTheorem.lean` | `pacBayes_ellipsoid_selfNormalized_unit_event`, `selfNormalized_bernstein_unit`, `bernsteinAlphaScaled`, `selfNormalized_vector_bernstein`, `selfNormalized_vector_bernstein_ridge_subGaussian`, `exists_intended_domain_bernstein_witness` |
| Discrepancy counterexamples (`## Formalization Notes`) | `Papers/arxiv_2412_20949/Counterexamples.lean` | `exists_counterexample_unrescaled_selfNormalized_bernstein`, `exists_counterexample_unrescaled_bernstein_inv_eps_sq`, `exists_counterexample_prior_ellipsoid_inv_eps` |
| Paper umbrella | `Papers/arxiv_2412_20949.lean` | Re-exports all six modules above |
