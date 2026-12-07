# On Local Energy Decay for Solutions to the $b$-Family of Peakon Equations (`arXiv:2408.07043`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Christian Hong, *On local energy decay for solutions to the b-family of peakon equations* (`arXiv:2408.07043`, *Nonlinear Analysis*, 2025).

## Formalization Notes

Source: Christian Hong, *On local energy decay for solutions to the b-family of peakon equations*, `arXiv:2408.07043` (*Nonlinear Analysis*, DOI `10.1016/j.na.2024.113739`, 2025), compiled from `preprint.tex`.

None of the five main theorems (Theorem 1.1, Theorem 1.2, Theorem 1.3, Theorem 1.4, Theorem 1.5) or the five numbered lemmas in `arXiv:2408.07043` require weakened conclusions. Below we record three intermediate-formula discrepancies in `preprint.tex`—each paired with a compiling counterexample on canonical carriers and its sharp amended form in `Papers.arxiv_2408_07043.Counterexamples`—together with two statement-level typo/notation clarifications in Lemma 3.1 and Lemma 4.1.

### 1. Logarithmic Derivative of $\mu_c(t)$ (`preprint.tex`, line 339, (2.4))

- **Compiled text**: For $\mu_c(t) = t^{1-c}\log^2 t$ ((2.3), line 332) and $t > 1$, the third identity of (2.4) (line 339) reads
  $$\frac{\mu_c'(t)}{\mu_c(t)} = \frac{1 - c}{t} + \frac{2 \log t}{t}.$$
- **Note**: Differentiating $\log \mu_c(t) = (1 - c)\log t + 2\log(\log t)$ gives $2/(t\log t)$ rather than $(2\log t)/t$ in the second summand. Evaluating at $c = 1/2$ and $t = e^2 > 1$ yields $\mu_{1/2}'(e^2)/\mu_{1/2}(e^2) = 3/(2e^2) \neq 9/(2e^2)$ (`Papers.arxiv_2408_07043.counterexample_scaleMu_logDeriv`).
- **Formalization**: `Papers.arxiv_2408_07043.scaleMu_logDeriv_eq` proves $\mu_c'(t)/\mu_c(t) = (1 - c)/t + 2/(t\log t)$ for all $c \in \mathbb{R}$ and $t > 1$, which is used directly in the Section 3 virial estimate `virialTwoThirds_m1_le`.

### 2. Derivative Constants for $\psi(x) = \mathrm{sech}^2 x$ (`preprint.tex`, lines 644, 693, 746)

- **Compiled text**: In Section 4.2 (line 644, recalled at line 693) and Section 4.3 (line 746), for $\psi(x) = \mathrm{sech}^2 x$, the text writes $\psi'(x) = \mathrm{sech}\,x\tanh x$, $|\psi'(x)| \le \psi(x)$, and $|\psi''(x)| \le \psi(x)$.
- **Note**: Because $\psi(x) = (\cosh x)^{-2}$, one has $\psi'(x) = -2\tanh x\,\psi(x)$ and $\psi''(x) = (4\tanh^2 x - 2\mathrm{sech}^2 x)\psi(x)$. At $x = 1$, $|\psi'(1)| = 2\tanh(1)\psi(1) > \psi(1)$ since $\tanh 1 > 1/2$ (`Papers.arxiv_2408_07043.counterexample_abs_sechSqWeightDeriv_le`), and at $x = 0$, $|\psi''(0)| = 2 > 1 = \psi(0)$ (`Papers.arxiv_2408_07043.counterexample_abs_sechSqWeightSecondDeriv_le`).
- **Formalization**: `Papers.arxiv_2408_07043.abs_sechSqWeightDeriv_le_two_mul` and `Papers.arxiv_2408_07043.abs_sechSqWeightSecondDeriv_le_four_mul` prove the sharp global bounds $|\psi'(x)| \le 2\psi(x)$ and $|\psi''(x)| \le 4\psi(x)$ on $\mathbb{R}$, leaving the implied constants in Lemma 4.2 and Theorem 1.4 unaffected.

### 3. Comparison of $\mathrm{sech}^2$ with $e^{-|\cdot|}$ and Local $L^1(\Lambda_{1/2}(t))$ Bounds (`preprint.tex`, lines 731, 734, 757)

- **Compiled text**: In the proof of Theorem 1.4 (Section 4.3, line 731), for $\psi(y) = \mathrm{sech}^2 y$, the text writes $1 \ge \psi(x/\lambda_c(t)) = e^{-|x/\lambda_c(t)|} \ge e^{-1}$ on $\Lambda_{1/2}(t)$ and deduces in equations (4.16) (line 733) and (4.19) (line 755) that
  $$e\,\mathcal{E}(t) \ge \|m(t)\|_{L^1(\Lambda_{1/2}(t))} \ge \mathcal{E}(t), \qquad e\,\mathcal{E}(t) \ge \|u(t)\|_{L^1(\Lambda_{1/2}(t))} \ge \mathcal{E}(t),$$
  where $\mathcal{E}(t) = \int_{\mathbb{R}} \psi(x/\lambda_{1/2}(t))\,m(t, x)\,dx$.
- **Note**: First, $\mathrm{sech}^2 y \neq e^{-|y|}$ for $y \neq 0$ (e.g. at $y = 2$, `Papers.arxiv_2408_07043.counterexample_sechSqWeight_eq_expAbsWeight`). Second, because $\mathcal{E}(t)$ integrates over all of $\mathbb{R}$ while $\|m(t)\|_{L^1(\Lambda_{1/2}(t))}$ integrates only over $\Lambda_{1/2}(t)$, the lower bounds $\|m\|_{L^1(\Lambda_{1/2}(t))} \ge \mathcal{E}(t)$ and $\|u\|_{L^1(\Lambda_{1/2}(t))} \ge \mathcal{E}(t)$ fail whenever the mass of $m \ge 0$ lies outside $\Lambda_{1/2}(t)$ (`Papers.arxiv_2408_07043.counterexample_l1_ge_localMomentumVirial`, evaluated at $t = e^{10} > 1$ on $v \in H^2(\mathbb{R})$ with $m(x) = \mathrm{sech}^2(x - 100) > 0$, $m \in L^1(\mathbb{R})$).
- **Formalization**: On $\Lambda_{1/2}(t)$ one has $\mathrm{sech}^2 1 \le \psi(x/\lambda_{1/2}(t)) \le 1$, giving the sharp upper bounds $\|m\|_{L^1(\Lambda_{1/2}(t))} \le (\mathrm{sech}^2 1)^{-1}\mathcal{E}(t)$ and $\|u\|_{L^1(\Lambda_{1/2}(t))} \le (\mathrm{sech}^2 1)^{-1}\int \psi(x/\lambda_{1/2}(t))u(x)\,dx$ (`Papers.arxiv_2408_07043.l1SetNorm_expandingInterval_half_le_inv_sechSqWeight`). Combining these upper bounds with $\lim_{t \to \infty} \mathcal{E}(t) = 0$ (`tendsto_localMomentumVirialFun_zero`, proved via Cauchy–Schwarz and Lemma 4.1) yields $\lim_{t \to \infty} \|m(t)\|_{L^1(\Lambda_{1/2}(t))} = \lim_{t \to \infty} \|u(t)\|_{L^1(\Lambda_{1/2}(t))} = 0$, proving Theorem 1.4 with $L = 0$.

### 4. Parameter Typo in Lemma 3.1 (`preprint.tex`, line 417)

- **Compiled text**: Lemma 3.1 (`preprint.tex`, lines 416–421) assumes $u$ is a nontrivial global solution of (1.13) in $C([0, \infty); H^1(\mathbb{R})) \cap L^\infty([0, \infty); H^1(\mathbb{R}))$ and states: "If $b < 2/3$, we get $\int_{10}^\infty \frac{1}{t \log t} \int \phi'(x/\lambda_c(t))\phi'(x/\lambda_c^q(t))(u^2 + (\partial_x u)^2)\,dx\,dt < +\infty$."
- **Note**: Here $b \in (0, 3)$ is the PDE parameter in (1.13), whereas $c$ is the scaling exponent in $\lambda_c(t)$ (introduced on line 319 with $0 < c < 1$, and used in the proof of Lemma 3.1 to bound $t^{3-3c}$). Writing $b < 2/3$ is a typographical slip for $0 < c < 2/3$.
- **Formalization**: `Papers.arxiv_2408_07043.integrableOn_expAbsWeight_mul_h1_sq_of_bound` repairs the hypothesis to `0 < b`, `b < 3`, `0 < c`, `c < 2 / 3`, drops the unneeded `nontrivial` requirement, and generalizes $q > 1$ to arbitrary `q : ℝ` (alongside the critical `c = 2/3` case `integrableOn_expAbsWeight_two_thirds_h1_sq` used for Theorem 1.3).

### 5. Notation Adjustments in Lemma 4.1 (`preprint.tex`, lines 570–578, 628)

- **Compiled text**: Lemma 4.1 (`preprint.tex`, (4.2), lines 570–578) writes $\int_t^\infty \frac{1}{\lambda_c(t)} \int \phi'(x/\lambda_c(t))(u^2 + (\partial_x u)^2)\,dx < \infty$ for $t \gg 1$ without specifying $c = 1/2$ in the statement or distinguishing the time-integration variable from the lower limit $t$, and the concluding `liminf` at line 628 prints $(\partial_x^2 u)^2$ where $(\partial_x u)^2$ is meant from line 622.
- **Formalization**: `Papers.arxiv_2408_07043.integrableOn_inv_scaleLambda_half_sechSqWeight_h1_sq` and `Papers.arxiv_2408_07043.liminf_sechSqWeight_scaleLambda_half_h1_sq_eq_zero` fix $c = 1/2$ (`scaleLambda (1 / 2)`), integrate over `Ioi a` for any `1 < a`, and use the intended $H^1$ density `(h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2` (with the $H^2$ variant proved separately in `integrableOn_inv_scaleLambda_half_sechSqWeight_h2_sq`).

## Source & Attribution

- **Title**: *On local energy decay for solutions to the b-family of peakon equations*
- **Author(s)**: Christian Hong
- **Copyright**: Copyright © 2025 Christian Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07043v1 (`arXiv:2408.07043v1`); DOI: https://doi.org/10.1016/j.na.2024.113739; *Nonlinear Analysis* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, conservation laws, virial identities, intermediate functional estimates, traveling-wave witnesses, and main asymptotic decay theorems in compiled `preprint.tex` (`arXiv:2408.07043`) are formalized in `Papers/arxiv-2408.07043/` inside `namespace Papers.arxiv_2408_07043` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external `megatheorem` axioms, and zero unproved conjecture hypotheses.

- **Function-space carriers**: Solutions take values in the canonical Sobolev spaces `W1p (volume : Measure ℝ) ⊤ 2` ($H^1(\mathbb{R})$) and `Wkp (volume : Measure ℝ) ⊤ 2 2` ($H^2(\mathbb{R})$) from `TauCeti` and `PaperLib.Analysis.Sobolev.RealLineH2`.
- **Weak formulation and conservative Camassa–Holm solutions**: `IsWeakBFamilySolution b u` formalizes global spacetime distributional weak solutions of $\partial_t u + \partial_x\bigl(\frac{1}{2}u^2 + G(\frac{b}{2}u^2 + \frac{3-b}{2}u_x^2)\bigr) = 0$ on $(0, \infty) \times \mathbb{R}$. For background Theorem 1.1 (`preprint.tex` lines 152–166, citing Alejo–Cortez–Kwak–Muñoz 2019), `IsConservativeCHSolution u` pairs `IsWeakCHSolution u` ($b = 2$) with the distributional local $H^1$ energy conservation law $\partial_t(u^2 + u_x^2) + \partial_x\bigl(u u_x^2 + 2 u G(u^2 + \frac{1}{2}u_x^2)\bigr) = 0$ distinguishing energy-conserving weak solutions (including peakon traveling waves `peakonH1 c`) from dissipative post-wave-breaking weak solutions.
- **Sharp limit identification in Theorem 1.4**: In addition to proving Theorem 1.4 verbatim (`localDecay_th1`, establishing convergence of $\|m(t)\|_{L^1(\Lambda_{1/2}(t))}$ and $\|u(t)\|_{L^1(\Lambda_{1/2}(t))}$ to a common limit $L \in \mathbb{R}$), `LocalDecay.lean` combines Cauchy–Schwarz with Lemma 4.1 to identify $L = 0$ unconditionally (`tendsto_l1SetNorm_expandingInterval_half_h2Momentum_zero` and `tendsto_l1SetNorm_expandingInterval_half_h2ValueL_zero`).

## Formalized Results Inventory

| Source item (`preprint.tex`) | Lean declaration(s) in `Papers.arxiv_2408_07043` | Module |
|:--- |:--- |:--- |
| (1.2) ($I(u), E(u), \int m\,dx$) | `integral_h1ValueL_eq_of_isWeakBFamilySolution`, `norm_eq_of_isConservativeCHSolution`, `integral_h2Momentum_eq_of_nonneg` | `ConservativeCHDecay`, `MomentumConservation` |
| Theorem 1.1 (L152–166) | `tendsto_h1SetNorm_expandingInterval_half_zero_of_isConservativeCHSolution`, `isConservativeCHSolution_peakonH1`, `tendsto_h1SetNorm_expandingInterval_half_zero_peakonH1` | `ConservativeCHEnergyDecay` |
| Theorem 1.2 (L190–212) | `weakDecay_ch`, `weakDecay_dp`, `liminf_h1SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution`, `liminf_l2SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution` | `WeakDecay` |
| (1.14) sign preservation (L234–240) | `h2Momentum_ae_nonneg_of_initial`, `h2Momentum_ae_nonpos_of_initial` | `MomentumSign` |
| Theorem 1.3 (L252–260) | `tendsto_liminf_h1SetNorm_two_thirds_zero` | `WeakDecay` |
| Theorem 1.4 (L264–274) | `localDecay_th1`, `tendsto_l1SetNorm_expandingInterval_half_h2Momentum_zero`, `tendsto_l1SetNorm_expandingInterval_half_h2ValueL_zero` | `LocalDecay` |
| Theorem 1.5 (L286–294) | `tendsto_w1pSetNorm_right_halfline_zero`, `tendsto_w1pSetNorm_left_halfline_zero`, `tendsto_h1SetNorm_right_halfline_zero`, `tendsto_h1SetNorm_left_halfline_zero` | `ExteriorDecay` |
| (2.1) (L311–314) | `eLpNorm_h2ValueL_le_eLpNorm_h2Momentum`, `eLpNorm_h2DerivL_le_eLpNorm_h2Momentum` | `MomentumEvolution` |
| Lemma 2.1 (L349–359) | `RealLineHelmholtz.helmholtzConv1D_expAbsWeight`, `RealLineHelmholtz.helmholtzConv1D_expAbsWeight_ge`, `RealLineHelmholtz.helmholtzConv1D_expAbsWeight_le` | `PaperLib.Analysis.PDE.RealLineHelmholtz.Weights` |
| Lemma 3.1 (L416–421) | `integrableOn_expAbsWeight_mul_h1_sq_of_bound`, `integrableOn_expAbsWeight_two_thirds_h1_sq` | `WeakDecay` |
| Lemma 4.1 (L570–578) | `integrableOn_inv_scaleLambda_half_sechSqWeight_h1_sq`, `integrableOn_inv_scaleLambda_half_sechSqWeight_h2_sq`, `liminf_sechSqWeight_scaleLambda_half_h1_sq_eq_zero` | `LocalWeakDecay`, `LocalEnergyDeriv` |
| Lemma 4.2 (L660–665) | `abs_deriv_localMomentumVirialFun_le` | `LocalEnergyBound` |
| Lemma 5.1 (L783–789) | `exists_hasDerivWithinAt_exteriorVirialFun_le`, `hasDerivWithinAt_tanhStepWeight_h2Momentum_le` | `ExteriorDecay` |

## Module Map

### Shared Foundation (`PaperLib/Analysis/PDE/RealLineHelmholtz/`)
- `Basic.lean`: Screened 1D Helmholtz kernel $G(x) = \frac{1}{2}e^{-|x|}$ and derivative kernel $G'(x) = -\frac{1}{2}\mathrm{sgn}(x)e^{-|x|}$, Young $L^1 \to L^p$ and $L^p \to L^p$ bounds ($1 \le p \le \infty$), classical differentiability $(G * f)' = G' * f$, bounded operators on $L^p(\mathbb{R})$, and half-line exterior tail estimates.
- `Resolvent.lean`: Fubini self-adjointness of $G * \cdot$, mass preservation $\int G * f = \int f$, and exact $H^2(\mathbb{R})$ Sturm–Liouville resolvent inversion $G * (u - u'') = u$, $G' * (u - u'') = u'$.
- `Weights.lean`: Signed exponential weight $\phi(x) = \mathrm{sgn}(x)(1 - e^{-|x|})$, exact resolvent evaluation $G[\phi'(\cdot/\lambda)]$, hyperbolic weights $\tanh$, $\frac{1}{2}(\tanh + 1)$, and $\mathrm{sech}^2$, two-sided convolution bounds for shifted $\mathrm{sech}^2$, asymptotic scales $\lambda_c(t), \mu_c(t), \Lambda_c(t)$, and `liminf` vanishing criteria.

### Paper Formalization (`Papers/arxiv-2408.07043/`)
- `Defs.lean`: Set-restricted $L^1, L^2, H^1, W^{1,p}$ norms, nonlocal $b$-family flux operators, integration by parts, and weak solution predicates.
- `Evolution.lean`: Equivalence between spacetime weak solutions and $L^2(\mathbb{R})$-differentiable curves $u' = -\partial_x F_b(u)$, $L^1$ evolution, and differentiation of weighted pairings.
- `Symmetries.lean`: Spatial odd reflections `reflectH1` and `reflectH2` and explicit peakon traveling-wave weak solutions `peakonH1 c`.
- `WeakDecayAux.lean`, `WeakDecayVirial.lean`, `WeakDecay.lean`: Virial differentiation and proofs of Theorem 1.2, Lemma 3.1, and Theorem 1.3, together with non-vacuity checks on nontrivial peakons.
- `MomentumEvolution.lean`, `MomentumMollifier.lean`, `MomentumSign.lean`, `MomentumConservation.lean`, `Momentum.lean`: Momentum operator $m = u - u_{xx}$ on $H^2(\mathbb{R})$, $L^1 \to L^p$ estimates, Friedrichs commutator and Grönwall proof of momentum sign preservation, conservation of $\int m\,dx$, $L^1$ continuity, weighted momentum differentiation, and the initial-data witness `sechSqMomentumH2`.
- `LocalWeakDecay.lean`, `LocalEnergyDeriv.lean`, `LocalEnergyBound.lean`, `LocalDecay.lean`: Proofs of Lemma 4.1, Lemma 4.2, and Theorem 1.4 (including sharp $L = 0$ decay).
- `ConservativeCHDecay.lean`, `ConservativeCHEnergyDecay.lean`: Conservation laws, proof of Theorem 1.1 for conservative weak Camassa–Holm solutions, and verification that peakon waves `peakonH1 c` satisfy `IsConservativeCHSolution`.
- `ExteriorDecay.lean`: Proofs of Lemma 5.1 and Theorem 1.5 on both $(\sigma t, \infty)$ ($m_0 \ge 0$) and $(-\infty, -\sigma t)$ ($m_0 \le 0$).
- `Counterexamples.lean`: Compiling counterexamples and sharp amended bounds for intermediate formula discrepancies documented in `## Formalization Notes`.
