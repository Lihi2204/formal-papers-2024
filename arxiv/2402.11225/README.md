# Variants of Bernstein's Theorem for Variational Integrals with Linear and Nearly Linear Growth (`arXiv:2402.11225v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Missing Factor `t` in the Appendix Nitsche Integrand Identity (§4, lines 590–593)

- **Source location**: `bernsteinvariante.tex`, Section 4 (Appendix), unnumbered display on lines 590–593 (`arXiv:2402.11225v1`).
- **Note**: For $g(t) := t \ln(1 + t)$, $f(t) := g(\sqrt{t})$, and $\lambda(t) := 2 f''(t) / f'(t)$ ($t > 0$), direct differentiation gives
  $$t \lambda(t) = \frac{\sqrt{t}\, g''(\sqrt{t})}{g'(\sqrt{t})} - 1,$$
  so
  $$\frac{1}{t} \frac{1 + t\lambda(t)}{2 + t\lambda(t)} = \frac{1}{t + \frac{\sqrt{t}}{g''(\sqrt{t})} g'(\sqrt{t})}.$$
  Lines 590–593 of `bernsteinvariante.tex` omit the factor $t$ on the leading term in the denominator, printing
  $$\frac{1}{1 + \frac{\sqrt{t}}{g''(\sqrt{t})} g'(\sqrt{t})}$$
  instead of $\frac{1}{t + \frac{\sqrt{t}}{g''(\sqrt{t})} g'(\sqrt{t})}$. Note that lines 598–600 immediately use $t \leq c_3 t \ln(1 + \sqrt{t})$ to bound the denominator from above by $(1 + c_2) t \ln(1 + \sqrt{t})$, which matches the repaired denominator $t + \frac{\sqrt{t}}{g''(\sqrt{t})} g'(\sqrt{t})$, and the main divergence conclusion Eq. (4.1) remains true.
- **Lean counterexample**: `Papers.arxiv_2402_11225.nitscheIntegrand_unrepaired_counterexample` in [AppendixNitsche.lean](Papers/arxiv_2402_11225/AppendixNitsche.lean) proves at $t = 4$ (where $\sqrt{4} = 2$, $g'(2) = \ln 3 + \frac{2}{3}$, and $g''(2) = \frac{4}{9}$) that
  $$\mathrm{nitscheIntegrand}(4) = \frac{1}{7 + \frac{9}{2}\ln 3} \neq \frac{1}{4 + \frac{9}{2}\ln 3} = \frac{1}{1 + \frac{\sqrt{4}}{g''(\sqrt{4})} g'(\sqrt{4})}.$$
- **Formalized statement**: `Papers.arxiv_2402_11225.nitscheIntegrand_eq_repaired` proves for every $t > 0$ that
  $$\mathrm{nitscheIntegrand}(t) = \frac{1}{t + \frac{\sqrt{t}}{g''(\sqrt{t})} g'(\sqrt{t})},$$
  and `Papers.arxiv_2402_11225.tendsto_integral_nitscheIntegrand_atTop` and `Papers.arxiv_2402_11225.not_integrableOn_nitscheIntegrand` establish Eq. (4.1) from this exact representation.

## Source & Attribution

- **Title**: *Variants of Bernstein's theorem for variational integrals with linear and nearly linear growth*
- **Author(s)**: Michael Bildhauer, Martin Fuchs
- **Copyright**: Copyright © 2024 Michael Bildhauer, Martin Fuchs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.11225 (`arXiv:2402.11225v1`, submitted 2024-02-17, compiled TeX source `bernsteinvariante.tex`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs are translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every structural assumption (Eqs. (1.5)–(1.11)), radial growth consequence (Remark 1.1), splitting counterexample (Remark 1.3), theorem (Theorems 1.1, 1.2, 1.3, and 3.1, including arbitrary linearly independent directions), the Appendix Nitsche integral divergence Eq. (4.1) (with the Section 4 denominator formalization note logged in `## Formalization Notes`), and the smooth regularized profile `f_ε` of Remark 4.1 in `arXiv:2402.11225v1` is formalized in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems (`0` custom axioms) and zero unproved conjecture hypotheses. In Section 4, [AppendixNitsche.lean](Papers/arxiv_2402_11225/AppendixNitsche.lean) proves the integral divergence Eq. (4.1) together with the smoothness, strict Hessian convexity, nearly linear Hessian growth, and regularized integral divergence of `f_ε` used in the paper's application of the classical Nitsche–Nitsche criterion (J. C. C. Nitsche and J. Nitsche, *Ein Kriterium für die Existenz nicht-linearer ganzer Lösungen elliptischer Differentialgleichungen*, *Arch. Math.* 10 (1959), 294–297).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2402_11225.*`) |
| --- | --- | --- |
| §1 Eqs. (1.3)–(1.11), Remarks 1.1–1.3 | [Assumptions.lean](Papers/arxiv_2402_11225/Assumptions.lean) | `partialDeriv`, `IsStrictlyConvexHessian`, `HasNearlyLinearHessianGrowth`, `HasSubpowerSlopeBound`, `HasLinearHessianDecay`, `HasLogLinearSlopeBound`, `strictConvexOn_of_strictlyConvexHessian`, `logLinearGrowth_of_nearlyLinearHessianGrowth`, `linearGrowth_of_linearHessianDecay`, `modelNearlyLinearDensity`, `minimalSurfaceDensity`, `splittingDensity`, `splittingProductFun`, `splittingNearlyLinearDensity`, `splittingNearlyLinearDensity_hessian_le`, `not_hasNearlyLinearHessianGrowth_splittingNearlyLinearDensity`, `jointWitness_nearlyLinear_assumptions`, `jointWitness_linear_assumptions` |
| §2 Eqs. (2.1)–(2.6), Theorem 1.1 | [NearlyLinearBernstein.lean](Papers/arxiv_2402_11225/NearlyLinearBernstein.lean) | `nearlyLinear_integrable_weighted_hessian`, `nearlyLinear_gradient_partial_eq_zero`, `bernstein_nearlyLinear_of_dir`, `bernstein_nearlyLinear`, `bernstein_modelNearlyLinearDensity` |
| §3 Eqs. (3.1)–(3.10), Theorem 3.1, Theorem 1.2 | [LinearBernstein.lean](Papers/arxiv_2402_11225/LinearBernstein.lean) | `bernstein_linear_weight_dir`, `bernstein_linear_weight`, `bernstein_linear_of_dir`, `bernstein_linear`, `bernstein_minimalSurfaceDensity` |
| §1 Theorem 1.3, §3 lines 564–565 | [GeneralDirections.lean](Papers/arxiv_2402_11225/GeneralDirections.lean) | `HasSubpowerSlopeBoundDir`, `HasLogLinearSlopeBoundDir`, `dirLinearEquiv`, `gramInvCLM`, `symm_adjoint_eq_dirLinearEquiv_gramInvCLM`, `bernstein_nearlyLinear_general_dir`, `bernstein_linear_general_dir`, `bernstein_general_dir`, `bernstein_linear_weight_general_dir` |
| §4 Appendix Eq. (4.1), Remark 4.1 | [AppendixNitsche.lean](Papers/arxiv_2402_11225/AppendixNitsche.lean) | `nitscheProfileG`, `nitscheRadialF`, `nitscheLambda`, `nitscheIntegrand`, `nitscheIntegrand_eq_repaired`, `nitscheIntegrand_unrepaired_counterexample`, `tendsto_integral_nitscheIntegrand_atTop`, `not_integrableOn_nitscheIntegrand`, `nitscheRegF`, `nitscheRegDensity`, `contDiff_nitscheRegDensity`, `strictlyConvexHessian_nitscheRegDensity`, `nearlyLinearHessianGrowth_nitscheRegDensity`, `tendsto_integral_nitscheRegIntegrand_atTop` |
| Root export module | [arxiv_2402_11225.lean](Papers/arxiv_2402_11225/) | Public re-export of all five modules |

## Upstream Mathematical Prerequisites (`PaperLib`)

Reusable, paper-independent infrastructure for divergence-form variational PDEs `div[Df(∇ u)] = 0` on `EuclideanSpace ℝ (Fin n)` lives in `namespace DirectionalCaccioppoli`:

- `PaperLib/Analysis/PDE/DirectionalCaccioppoli/VariationalPDE.lean`: `variationalDivOp`, first variation, weak-classical equivalence, `GLₙ(ℝ)` coordinate invariance (`variationalDivOp_comp_linearEquiv`), and differentiated weak Euler–Lagrange equations.
- `PaperLib/Analysis/PDE/DirectionalCaccioppoli/ConvexityGrowth.lean`: strict convexity, gradient monotonicity, and spherical-mean linear and log-linear radial growth bounds.
- `PaperLib/Analysis/PDE/DirectionalCaccioppoli/SubharmonicMax.lean`: linearized second-order operator `ellipticHessianOp`, maximum principle, and cutoff pairings.
- `PaperLib/Analysis/PDE/DirectionalCaccioppoli/WeightedCaccioppoli.lean`: directional slope weights `directionalWeight` and `directionalWeightVec`, weighted directional Caccioppoli inequalities, scaled radial bump cutoffs, global integrability and annulus decay criteria, and planar affine reduction `IsAffinePlanarFun`.
