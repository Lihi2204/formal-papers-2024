# Formalization of `arXiv:2406.16657v2`: The Coherent State Transform and an Application to the Hyperbolic Laplacian

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Coherent State Transform and an Application to the Hyperbolic Laplacian*
- **Author(s)**: Timon Ruben Weinmann
- **Copyright**: Copyright © 2024 Timon Ruben Weinmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16657 (`arXiv:2406.16657v2`); arXiv math.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes every mathematical definition, construction, lemma, proposition, theorem, and corollary in the compiled body of `main.tex` (`arXiv:2406.16657v2`) inside `namespace Papers.arxiv_2406_16657`, proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or `megatheorem`s.

One minor typographical scaling slip in `arXiv:2406.16657v2` is repaired and documented collegially under [Formalization Notes](#formalization-notes):
- **Lemma 4.2 (`main.tex:534–536, 575, 577`)**: the displayed symbol integrand literally writes $(\lambda - \xi_1^2 - e^{2y_1}\lvert\tilde{\xi}\rvert^2)_+$ after factoring out $\lambda^{1+d/2}$, whereas the proof at `main.tex:543` uses $(1 - \xi_1^2 - e^{2y_1}\lvert\tilde{\xi}\rvert^2 \dots)_+$. [`HyperbolicRemainder.lean`](Papers/arxiv_2406_16657/HyperbolicRemainder.lean) proves the intended $(1 - \xi_1^2 - e^{2y_1}\lvert\tilde{\xi}\rvert^2)_+$ bound (`rieszSum_hyperbolic_remainder_lower`) and downstream `Theorem 4.4` (`rieszSum_hyperbolic_remainder`), while [`HyperbolicErrata.lean`](Papers/arxiv_2406_16657/HyperbolicErrata.lean) witnesses the literal $\lambda$-integrand inequality on the unit ball (`lemma4_2_literal_counterexample`).

External comparative remarks citing prior literature (such as the two-term Lipschitz asymptotic formula of Frank and Larson noted after Theorem 4.1 in `main.tex:528–530`) are contextual references in the paper rather than claims proved here.

## Module Overview

- **Entrypoint**: [`../arxiv-2406.16657.lean`](Papers/arxiv_2406_16657/) — re-exports all 14 modules below.
- **Shared library modules** (`PaperLib/`):
  - [`../../PaperLib/Analysis/InnerProductSpace/OverfillingFamily.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/OverfillingFamily.lean): universe-polymorphic `InnerProductSpace.IsOverfilling`, Berezin trace formula `operatorTrace_eq_integral_of_isPositive`, orthonormal-basis and Fourier-exponential overfilling families.
  - [`../../PaperLib/Analysis/Spectral/WeylRiesz/LipschitzTube.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Spectral/WeylRiesz/LipschitzTube.lean): bounded Lipschitz domain definitions and inner/outer tubular collar volume bounds $O(\varepsilon)$ as $\varepsilon \to 0^+$.
- **Paper modules (`Papers/arxiv_2406_16657/`)**:
  - [`CoherentStates.lean`](Papers/arxiv_2406_16657/CoherentStates.lean): Section 2.1–2.3 overfilling bridges (`Definition 2.1`, `Theorem 2.2`, `Example 2.3`, `Example 2.4`), Liouville measure, smooth symmetric `CoherentWindow`s, `coherentState`, and phase-space overfilling (`Proposition 2.5`).
  - [`CoherentSymbols.lean`](Papers/arxiv_2406_16657/CoherentSymbols.lean): coordinate derivatives, `inner_coherentState_neg_coordSecondDeriv` (`Lemma 2.6`), `inner_coherentState_neg_laplacian` (`Lemma 2.7`), `erodedDomain`, and eroded-domain overfilling `isOverfilling_coherentState_eroded` (`Proposition 2.8`).
  - [`SpectralRiesz.lean`](Papers/arxiv_2406_16657/SpectralRiesz.lean): `rieszSum`, `DirichletEigenData`, Courant–Fischer min-max domain monotonicity `rieszSum_mono_domain`, and Berezin trace representation `rieszSum_eq_integral_of_isOverfilling`.
  - [`EuclideanWeyl.lean`](Papers/arxiv_2406_16657/EuclideanWeyl.lean): `weylConstantEuclidean`, window gradient scaling `gradEnergy_dilate`, `rieszSum_laplacian_lower_bound_eroded`, and `liminf_rieszSum_laplacian_ge` (`Proposition 2.9`).
  - [`EuclideanWeylUpper.lean`](Papers/arxiv_2406_16657/EuclideanWeylUpper.lean): Li–Yau upper bound `rieszSum_laplacian_le_liYau` (`Proposition 2.10`) and Euclidean Dirichlet Weyl law `tendsto_rieszSum_laplacian` (`Corollary 2.11`).
  - [`EuclideanRemainder.lean`](Papers/arxiv_2406_16657/EuclideanRemainder.lean): Euclidean Lipschitz remainder `rieszSum_laplacian_remainder` (`Theorem 4.1`) and non-vacuity witness `unitBall_euclideanWeyl_remainder_witness`.
  - [`HyperbolicTransform.lean`](Papers/arxiv_2406_16657/HyperbolicTransform.lean): `hyperbolicHalfPlane`, `hyperbolicHalfPlaneMeasure` ($y^{-(n+1)}\,dy\,dx$), unitary equivalence `hyperbolicUnitaryₗᵢ`, Laplace–Beltrami conjugation `hyperbolicLaplaceBeltrami_conj` (`Section 3.1`), `hyperbolicCoeff`, `exists_dirichletEigenData_hyperbolic`, `hyperbolicPhaseSymbol`, `weylIntegralHyperbolic`, and window moments `windowMomentC1`/`C2`/`C3`.
  - [`HyperbolicSymbol.lean`](Papers/arxiv_2406_16657/HyperbolicSymbol.lean): covariant symbol of `H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` (`inner_coherentState_hyperbolic`, `Lemma 3.1`).
  - [`HyperbolicLower.lean`](Papers/arxiv_2406_16657/HyperbolicLower.lean): `rieszSum_hyperbolic_lower_bound_eroded` and `liminf_rieszSum_hyperbolic_ge` (`Theorem 3.2`).
  - [`HyperbolicTransformContDiff.lean`](Papers/arxiv_2406_16657/HyperbolicTransformContDiff.lean): `coherentTransform`, its adjoint `adjoint_coherentTransform_eq_integral`, and the $C^2_c(\mathbf{R}^{n+1})$ symbol conjugation identities.
  - [`HyperbolicTransformUpper.lean`](Papers/arxiv_2406_16657/HyperbolicTransformUpper.lean): `H¹(ℝⁿ⁺¹)` density extensions of the coherent state transform symbol conjugation identities `integral_xi0_sq_norm_coherentTransform` (`Lemma 3.3`, for arbitrary `H¹(ℝⁿ⁺¹)` functions) and `integral_exp_xiTilde_sq_norm_coherentTransform` (`Lemma 3.4`, for compactly supported `H¹(ℝⁿ⁺¹)` functions), plus joint non-vacuity witness `coherentTransform_quadraticForm_nonvacuity_witness`.
  - [`HyperbolicUpper.lean`](Papers/arxiv_2406_16657/HyperbolicUpper.lean): `rieszSum_hyperbolic_le_thickening`, `limsup_rieszSum_hyperbolic_le` (`Theorem 3.5`), hyperbolic Weyl law `tendsto_rieszSum_hyperbolic` (`Corollary 3.6`), and non-vacuity witness `unitBall_hyperbolicUpper_witness`.
  - [`HyperbolicRemainder.lean`](Papers/arxiv_2406_16657/HyperbolicRemainder.lean): `rieszSum_hyperbolic_remainder_lower` (repaired `Lemma 4.2`), `rieszSum_hyperbolic_remainder_upper` (`Lemma 4.3`), `rieszSum_hyperbolic_remainder` (`Theorem 4.4`), and non-vacuity witness `unitBall_hyperbolic_remainder_witness`.
  - [`HyperbolicErrata.lean`](Papers/arxiv_2406_16657/HyperbolicErrata.lean): `lemma4_2_literal_counterexample`, witnessing the literal $\lambda$-integrand scaling typo in `Lemma 4.2` on the unit ball `Metric.ball 0 1`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Def 2.1 (`110–113`): Overfilling family | `IsOverfilling` (`InnerProductSpace.IsOverfilling`) | Faithful |
| Eq (`117`): Polarization identity | `inner_eq_integral_of_isOverfilling` | Faithful |
| Thm 2.2 (`130–133`): Berezin trace formula | `operatorTrace_eq_integral_of_isPositive` | Faithful |
| Ex 2.3 (`151–152`): Orthonormal basis on `ℕ` | `isOverfilling_hilbertBasis_nat`, `hilbertBasis_transformₗᵢEquiv`, `hilbertBasis_transformₗᵢ_apply_nat`, `hilbertBasis_hasSum_repr`, `operatorTrace_eq_tsum_of_hilbertBasis` | Faithful |
| Ex 2.4 (`153–156`): Fourier exponentials | `isOverfilling_fourierExpRestrictLp_of_isOpen_isBounded` | Faithful |
| Prop 2.5 (`161–162`): Coherent states overfilling | `isOverfilling_coherentState` | Faithful |
| Lem 2.6 (`171–173`): `⟪e_{ξ,y}, -∂_j² e_{ξ,y}⟫` | `inner_coherentState_neg_coordSecondDeriv` | Faithful |
| Lem 2.7 (`186–188`): `⟪e_{ξ,y}, -Δ e_{ξ,y}⟫` | `inner_coherentState_neg_laplacian` | Faithful |
| Prop 2.8 (`203–206`): Eroded-domain overfilling | `isOverfilling_coherentState_eroded` | Faithful (generalized: drops finite-volume assumption on `Ω`) |
| Prop 2.9 (`213–216`): Euclidean `liminf` Weyl bound | `liminf_rieszSum_laplacian_ge` | Faithful |
| Prop 2.10 (`238–240`): Li–Yau upper bound | `rieszSum_laplacian_le_liYau` | Faithful |
| Cor 2.11 (`260–262`): Euclidean Weyl law | `tendsto_rieszSum_laplacian` | Faithful |
| Sec 3.1 (`273–279`): `y = e^t` unitary & `-Δ_g` | `hyperbolicUnitaryₗᵢ`, `hyperbolicLaplaceBeltrami_conj` | Faithful |
| Lem 3.1 (`284–286`): `⟪e_{ξ,y}, H e_{ξ,y}⟫` | `inner_coherentState_hyperbolic` | Faithful |
| Thm 3.2 (`313–315`): Hyperbolic `liminf` bound | `liminf_rieszSum_hyperbolic_ge` | Faithful |
| Lem 3.3 (`372–375`): `⟪ψ, Φ^* ξ₁² Φψ⟫` | `integral_xi0_sq_norm_coherentTransform`, `integrable_xi0_sq_norm_coherentTransform` | Faithful |
| Lem 3.4 (`405–410`): `⟪ψ, Φ^* e^{2y₁}\lvert\tilde{ξ}\rvert² Φψ⟫` | `integral_exp_xiTilde_sq_norm_coherentTransform`, `integrable_exp_xiTilde_sq_norm_coherentTransform` | Faithful (generalized: drops product-factorization on `g`) |
| Thm 3.5 (`448–450`): Hyperbolic `limsup` bound | `limsup_rieszSum_hyperbolic_le` | Faithful |
| Cor 3.6 (`497–500`): Hyperbolic Weyl law | `tendsto_rieszSum_hyperbolic` | Faithful |
| Thm 4.1 (`524–527`): Euclidean Lipschitz remainder | `rieszSum_laplacian_remainder` | Faithful |
| Lem 4.2 (`534–536`): Hyperbolic lower remainder | `rieszSum_hyperbolic_remainder_lower` | Case-1 scaling typo repaired (`λ` → `1` in symbol; witness in `HyperbolicErrata.lean`) |
| Lem 4.3 (`580–582`): Hyperbolic upper remainder | `rieszSum_hyperbolic_remainder_upper` | Faithful |
| Thm 4.4 (`605–607`): Hyperbolic Lipschitz remainder | `rieszSum_hyperbolic_remainder` | Faithful |

## Formalization Notes

This section records mathematical formalization notes relative to the compiled LaTeX source `main.tex` of Timon Ruben Weinmann, *The Coherent State Transform and an Application to the Hyperbolic Laplacian* (`arXiv:2406.16657v2`).

### 1. Scaling Typo Inside the Leading Integral in Lemma 4.2 (`main.tex`, lines 534–536, 575, and 577)

- **Source statement (`main.tex`, Lemma 4.2, lines 534–536; repeated at lines 575 and 577)**:
  > Assume that $\Omega \subset \mathbf{R}^d$ is open and bounded and that $\partial\Omega$ is Lipschitz-regular. Then the trace of the hyperbolic Laplacian on $\Omega$ with Dirichlet boundary conditions satisfies
  > $$\sum_k (\lambda - \lambda_k)_+ \ge \lambda^{1+d/2} \int_{\mathbf{R}^d \times \Omega} \left(\lambda - \xi_1^2 - e^{2y_1}\lvert\tilde{\xi}\rvert^2\right)_+ \frac{d\xi\,dy}{(2\pi)^d} + O(\lambda^{d/2+2/3}).$$

- **Note (Case 1 benign scaling typo)**:
  After factoring out the prefactor $\lambda^{1+d/2}$ via $\xi \mapsto \sqrt{\lambda}\,\xi$ (as actually written inside the proof at `main.tex`, line 543), the positive part inside the integral is $(1 - \xi_1^2 - e^{2y_1}\lvert\tilde{\xi}\rvert^2)_+$ rather than $(\lambda - \xi_1^2 - e^{2y_1}\lvert\tilde{\xi}\rvert^2)_+$. Retaining $\lambda$ inside the integral yields $\lambda^{2+d}\int_{\mathbf{R}^d\times\Omega}(1-\xi_1^2-e^{2y_1}\lvert\tilde{\xi}\rvert^2)_+\frac{d\xi\,dy}{(2\pi)^d} = \Theta(\lambda^{2+d})$ on any nonempty bounded open set $\Omega$, whereas $\sum_k (\lambda - \lambda_k)_+ = O(\lambda^{1+d/2})$ by Corollary 3.6.

- **Lean witness** (`Papers/arxiv_2406_16657/HyperbolicErrata.lean`):
  - `Papers.arxiv_2406_16657.lemma4_2_literal_counterexample` proves that on the bounded open Lipschitz unit ball $\Omega = B(0, 1) \subset \mathbf{R}^{n+1}$, for every function $f(\lambda) = O(\lambda^{(n+1)/2 + 2/3})$, the literal inequality in Lemma 4.2 fails for arbitrarily large $\lambda$.

- **Sharp repaired formalization and downstream theorems** (`Papers/arxiv_2406_16657/HyperbolicRemainder.lean`):
  - `Papers.arxiv_2406_16657.rieszSum_hyperbolic_remainder_lower` proves the intended estimate with `1` inside $(1 - \xi_1^2 - e^{2y_1}\lvert\tilde{\xi}\rvert^2)_+$, i.e., there exists $C \ge 0$ such that eventually as $\lambda \to \infty$,
    $$\lambda^{1+(n+1)/2} W_{\mathrm{hyp}}(\Omega) - \sum_k (\lambda - \lambda_k)_+ \le C \lambda^{(n+1)/2 + 2/3},$$
    which combines with Lemma 4.3 (`rieszSum_hyperbolic_remainder_upper`) to establish the downstream Theorem 4.4 (`rieszSum_hyperbolic_remainder`).

### 2. Generalizations Relative to Source Hypotheses

- **Window factorization in Lemma 3.4 (`main.tex`, lines 405–410)**:
  In `main.tex` (lines 405–408), Lemma 3.4 assumes that the coherent window factors as $g(z) = g_1(z_1)\tilde{g}(\tilde{z})$ so that $\int e^{2y_1} \partial_{x_j} g(x - y) g(x - y)\,dy = 0$. Even reflection symmetry $g(-z) = g(z)$ already implies $\int_{\mathbf{R}^d} e^{2z_1} \partial_{z_j} g(z) g(z)\,dz = 0$ for every $j \ge 2$ (`integral_exp_partialCoord_mul_self_eq_zero`), so `integral_exp_xiTilde_sq_norm_coherentTransform` is proved for all even windows `g : CoherentWindow (n + 1)` without requiring product factorization, strictly generalizing the source statement.
- **Arbitrary open sets in Proposition 2.8 (`main.tex`, lines 203–206)**:
  `Proposition 2.8` states that $\Omega \subset \mathbf{R}^d$ is an open set of finite measure, whereas the Fubini/isometry proof at `main.tex:196–201` holds on arbitrary open sets $\Omega \subset \mathbf{R}^d$ without using $\lvert\Omega\rvert < \infty$; accordingly `isOverfilling_coherentState_eroded` omits the unused finite-volume hypothesis.
