# On the Non-Local Problem for Boussinesq Type Fractional Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint `arXiv:2404.11486v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three statement discrepancies in the Section 2 preliminary lemmas identified
during the Lean 4 formalization of R. Ashurov, Y. Fayziev, and M. Khudoykulova, *On the non-local
problem for Boussinesq type fractional equation*, `arXiv:2404.11486v1`
(<https://arxiv.org/abs/2404.11486>). Lemmas 2.3–2.5 and the main
existence and uniqueness result of the paper (Theorem 1.2) are unaffected and hold
unconditionally as stated.

---

### Item 1 — Section 2, Wright Kernel and Pskhu–Stanković Transform in Lemma 2.1 and Eq. (2.1) (`main.tex`, lines 225–244 and 259–302 of `arXiv:2404.11486v1`)

#### Source statement

In Section 2 of `arXiv:2404.11486v1` (`main.tex`, line 225), the
Wright function is defined by

$$\phi(\delta, \beta; z) = \sum_{k=0}^\infty \frac{z^k}{k!\,\Gamma(\beta + \delta k)}, \quad
  \delta > -1, \ \beta \in \mathbb{R}, \ z \in \mathbb{C}.$$

Under the standing assumption $1 < \alpha < 2$ (line 227), line 229 defines the integral transform

$$P^{\alpha, \beta} h(t) = t^{\beta - 1} \int_0^\infty h(s)\,
  \phi\!\left(-\alpha, \beta; -\frac{s}{t^\alpha}\right)\mathrm{d}s,$$

Lemma 2.1 (lines 234–239, citing Pskhu [27]) states
$P^{\alpha, \beta} t^{\gamma - 1} = t^{\alpha \gamma + \beta - 1} \Gamma(\gamma) / \Gamma(\alpha \gamma + \beta)$
for $\gamma > 0$, and lines 259–302 apply Eq. (2.1) with $\xi = \alpha \in (1, 2)$.

#### Note

When $1 < \alpha < 2$, the first parameter of $\phi(-\alpha, \beta; -s / t^\alpha)$ is
$\delta = -\alpha \in (-2, -1)$, which falls outside the convergence range $\delta > -1$. By
Stirling's formula and Euler's reflection identity, for every $\alpha \in (1, 2)$, every
$\beta \in \mathbb{R}$, and every $z \ne 0$ (in particular $z = -s / t^\alpha$ for any $s, t > 0$),
the general term of $\sum_{k=0}^\infty z^k / (k!\,\Gamma(\beta - \alpha k))$ is unbounded along
non-pole indices $k$ and the series diverges. In Pskhu's work [27] (`\bibitem{Pskhu}`), the
transform $P^{\xi, \eta}$ is introduced in the sub-diffusion regime $0 < \xi < 1$, where
$-\xi > -1$.

#### Compiling Lean counterexamples

In `Papers/arxiv_2404_11486/WrightPskhu.lean` (under `namespace Papers.arxiv_2404_11486`):

- `not_summable_wrightPhi_term_of_alpha_mem_Ioo` and
  `not_summable_realWrightPhi_term_of_alpha_mem_Ioo`: prove that for every $\alpha \in (1, 2)$,
  $\beta \in \mathbb{R}$, and $z \ne 0$ (or $x \ne 0$), the defining Wright series for
  $\delta = -\alpha$ is not summable.
- `not_summable_pskhuKernel_series_of_alpha_mem_Ioo`: proves divergence of the kernel series at
  $-s / t^\alpha$ for every $\alpha \in (1, 2)$, $\beta \in \mathbb{R}$, $s > 0$, and $t > 0$
  (with concrete specialization `not_summable_realWrightPhi_term_three_halves` at $\alpha = 3 / 2$,
  $\beta = -1 / 2$).

#### Amended statements and impact on downstream results

In `Papers/arxiv_2404_11486/WrightPskhu.lean` and
`Papers/arxiv_2404_11486/MittagLefflerBounds.lean`:

- `pskhuTransform_rpow` and `pskhuTransform_rpow_mul_mittagLeffler` establish Lemma 2.1 and
  Eq. (2.1) for all $0 < \xi < 1$, yielding exponential subordination `pskhuTransform_exp_neg` for
  $0 < \alpha < 1$.
- Applying `pskhuTransform_rpow_mul_mittagLeffler` at half-order $\xi = \alpha / 2 \in (0, 1)$ and
  $\rho = 2$ (where $E_{2, 1}(-s^2) = \cos s$) yields `pskhuTransform_cos`,
  $P^{\alpha / 2,\, \beta - \alpha / 2}[\cos](t) = t^{\beta - 1} E_{\alpha, \beta}(-t^\alpha)$,
  valid across the full range $0 < \alpha < 2$ (including $1 < \alpha < 2$).
- Combining order-$2$ / cosine subordination (`mittagLeffler_one_neg_sq_eq_setIntegral_cos`) with
  Beta-convolution shifts (`mittagLeffler_eq_setIntegral_beta`) establishes Lemmas 2.3–2.5
  (`abs_mittagLeffler_one_neg_rpow_lt_one`, `abs_mittagLeffler_two_neg_rpow_lt_one`, and
  `mittagLeffler_three_neg_rpow_pos_and_lt_half`) unconditionally for all $\alpha \in (1, 2)$ and
  $t > 0$.

---

### Item 2 — Section 2, Lemma 2.2 (`main.tex`, lines 246–250 of `arXiv:2404.11486v1`)

#### Source statement

In Section 2 of `arXiv:2404.11486v1` (`main.tex`, lines 246–250),
Lemma 2.2 (citing Popov and Sedletskiy [29, p. 143]) states:

> There is a function $f(\alpha)$ decreasing on the interval $(1, 2)$ such that for any
> $\alpha \in (1, 2)$ and $\beta > f(\alpha)$ function $E_{\alpha, \beta}(z)$ does not vanish,
> where $f(\alpha)$ satisfies the following inequality: $\alpha < f(\alpha) < \frac{3}{2}\alpha$,
> $1 < \alpha < 2$.

#### Note

Two parameter conventions from Popov and Sedletskiy [29, p. 143] (`\bibitem{Pop}`) do not carry
over verbatim to $\alpha \in (1, 2)$ and $z \in \mathbb{C}$:

1. **Monotonicity direction on $(1, 2)$**: No non-increasing (or strictly decreasing) function
   $f : (1, 2) \to \mathbb{R}$ can satisfy $\alpha < f(\alpha) < \frac{3}{2}\alpha$ on $(1, 2)$;
   for instance, at $\alpha_1 = 6 / 5$ and $\alpha_2 = 19 / 10$, the two-sided inequality forces
   $f(6 / 5) < 9 / 5 < 19 / 10 < f(19 / 10)$. In [29], the Mittag-Leffler function is indexed by
   the growth order $\rho = 1 / \alpha \in (1 / 2, 1)$, so a threshold decreasing in $\rho$ is
   strictly increasing in $\alpha = 1 / \rho \in (1, 2)$.
2. **Real-axis vs complex-plane non-vanishing**: For every $\alpha \in (1, 2)$ and every
   $\beta \in \mathbb{C}$, $E_{\alpha, \beta}(z)$ is an entire function of fractional order
   $1 / \alpha \in (1 / 2, 1)$ that decays to $0$ along the negative real ray; if it had no complex
   zeros it would take the form $\exp(H(z))$ for an entire function $H$ of sublinear growth, which
   Liouville's theorem forces to be constant, contradicting negative-ray decay. In [29, p. 143]
   (and in the proof of Lemma 2.5 on line 308, where $z = -t^\alpha \le 0$), non-vanishing holds
   for real arguments $z = x \in \mathbb{R}$.

#### Compiling Lean counterexamples

In `Papers/arxiv_2404_11486/PopovSedletskiy.lean` (under `namespace Papers.arxiv_2404_11486`):

- `not_exists_antitoneOn_between_self_and_three_halves` and
  `not_exists_strictAntiOn_between_self_and_three_halves`: prove that no non-increasing or strictly
  decreasing function $f$ on $(1, 2)$ satisfies $\alpha < f(\alpha) < \frac{3}{2}\alpha$ for all
  $\alpha \in (1, 2)$.
- `exists_complex_zero_mittagLeffler`: proves that for every $\alpha \in (1, 2)$ and every
  $\beta \in \mathbb{C}$, there exists $z \in \mathbb{C}$ such that $E_{\alpha, \beta}(z) = 0$.

#### Amended statement and impact on downstream results

In `Papers/arxiv_2404_11486/PopovSedletskiy.lean`:

- `exists_strictMonoOn_real_mittagLeffler_pos` and
  `exists_strictMonoOn_real_mittagLeffler_ne_zero` prove that there exists a strictly increasing
  function $f : \mathbb{R} \to \mathbb{R}$ on $(1, 2)$ satisfying
  $\alpha < f(\alpha) < \frac{3}{2}\alpha$ for all $\alpha \in (1, 2)$ such that for every
  $\alpha \in (1, 2)$, every $\beta > f(\alpha)$, and every $x \in \mathbb{R}$,
  $E_{\alpha, \beta}(x) > 0$ (hence $E_{\alpha, \beta}(x) \ne 0$).
- Because $\beta = 3 > \frac{3}{2}\alpha > f(\alpha)$ for all $\alpha \in (1, 2)$ and
  $-t^\alpha \in \mathbb{R}$, Lemma 2.5 (`mittagLeffler_three_neg_rpow_pos_and_lt_half`) holds
  unconditionally as stated.

---

### Item 3 — Section 2, Lemma 2.6 (`main.tex`, lines 311–327 of `arXiv:2404.11486v1`)

#### Source statement and proof step

In Section 2 of `arXiv:2404.11486v1` (`main.tex`, lines 311–327),
Lemma 2.6 states that for $\alpha \in (1, 2)$ there exists $C_0 > 0$ such that for
all $t > 0$,

$$(E_{\alpha, 2}(-t^\alpha))^2 + E_{\alpha, 3}(-t^\alpha)\bigl(1 - E_{\alpha, 1}(-t^\alpha)\bigr) > C_0,$$

and its proof deduces this from an intermediate global lower bound
$E_{\alpha, 3}(-t^\alpha)(1 - E_{\alpha, 1}(-t^\alpha)) > C_0$ on $(0, \infty)$ (lines 323–326).

#### Note

For every $\alpha \in (1, 2)$ and $\beta \in \mathbb{R}$, sectorial asymptotics give
$E_{\alpha, \beta}(-t^\alpha) = O(t^{-\alpha}) \to 0$ as $t \to +\infty$. Consequently,

$$\lim_{t \to +\infty} \Bigl((E_{\alpha, 2}(-t^\alpha))^2 +
  E_{\alpha, 3}(-t^\alpha)\bigl(1 - E_{\alpha, 1}(-t^\alpha)\bigr)\Bigr) = 0,$$

so no single constant $C_0 > 0$ can lower-bound the expression uniformly on all of $(0, \infty)$.
In addition, the intermediate product used in lines 323–326 satisfies
$\lim_{t \to 0^+} E_{\alpha, 3}(-t^\alpha)(1 - E_{\alpha, 1}(-t^\alpha)) = 0$ because
$E_{\alpha, 1}(0) = 1$; near $t = 0$, positivity comes from $(E_{\alpha, 2}(0))^2 = 1$.

#### Compiling Lean counterexamples

In `Papers/arxiv_2404_11486/MittagLefflerBounds.lean` (under `namespace Papers.arxiv_2404_11486`):

- `tendsto_boussinesqDenom_atTop`: proves that for every $\alpha \in (1, 2)$,
  `boussinesqDenom α t` tends to $0$ as $t \to +\infty$.
- `not_exists_pos_lt_boussinesqDenom_Ioi`: proves that for every $\alpha \in (1, 2)$,
  `¬ ∃ C₀ > 0, ∀ t > 0, C₀ < boussinesqDenom α t`.
- `tendsto_mittagLeffler_three_mul_one_sub_nhdsGT_zero`: proves that for every $\alpha > 0$,
  $E_{\alpha, 3}(-t^\alpha)(1 - E_{\alpha, 1}(-t^\alpha)) \to 0$ as $t \to 0^+$.

#### Amended statement and impact on downstream results

In `Papers/arxiv_2404_11486/MittagLefflerBounds.lean` and
`Papers/arxiv_2404_11486/BoussinesqNonlocal.lean`:

- `boussinesqDenom_pos` and `boussinesqModalDenom_pos` prove strict positivity of the spectral
  denominator for all $\alpha \in (1, 2)$ and all $t \ge 0$.
- `exists_pos_le_boussinesqDenom_Icc` and `exists_pos_lt_boussinesqDenom_Ioc` establish a uniform
  positive lower bound $C_0 > 0$ on every compact interval $[0, M]$ ($M \ge 0$) and every bounded
  half-open interval $(0, M]$ ($M > 0$).
- `exists_pos_lt_boussinesqModalDenom` specializes this bound to all modal frequencies
  $\mu \in (0, \nu]$ ($\nu > 0$, $T > 0$) via $t = \mu^{2 / \alpha} T \in (0, \nu^{2 / \alpha} T]$.

Because every modal frequency $\nu_k = \nu \sqrt{\lambda_k / (1 + \lambda_k)}$ of the fractional
Boussinesq equation satisfies $0 < \nu_k < \nu$ (`boussinesqModalFreq_mem_Ioc`), the denominator in
Sections 3 and 4 is evaluated only on the bounded interval $\mu \in (0, \nu]$. All partial-sum
estimates in Section 4 and Theorem 1.2 (`exists_unique_isBoussinesqNonlocalSolution` and
`exists_eigenbasis_and_unique_isBoussinesqNonlocalSolution`) therefore hold unconditionally without
any added hypothesis.

## Source & Attribution

- **Title**: *On the non-local problem for Boussinesq type fractional equation*
- **Author(s)**: Ravshan Ashurov, Yusuf Fayziev, Muattar Khudoykulova
- **Copyright**: Copyright © 2024 Ravshan Ashurov, Yusuf Fayziev, Muattar Khudoykulova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11486 (`arXiv:2404.11486v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $H$ be a complex Hilbert space and $A : D(A) \subset H \to H$ be an unbounded strictly positive
self-adjoint operator with compact inverse $A^{-1}$. For fractional order $1 < \alpha < 2$,
parameter $\nu > 0$, time horizon $T > 0$, and integral datum $\varphi \in D(A)$, the paper
establishes existence, uniqueness, and an explicit Mittag-Leffler eigenfunction expansion for the
non-local time-boundary problem

$$D_t^\alpha u(t) + A D_t^\alpha u(t) + \nu^2 A u(t) = 0 \quad (0 < t < T), \qquad
  u(0) = u(T), \qquad \int_0^T u(t)\,\mathrm{d}t = \varphi,$$

where $D_t^\alpha$ is the left-sided Caputo fractional derivative of order $\alpha$. Whereas the
classical second-order problem ($\alpha = 2$) studied by Alimov and Khalmukhamedov exhibits
small-divisor resonances governed by $\nu T / (2\pi)$, the fractional problem ($1 < \alpha < 2$) is
well-posed for every $T > 0$, $\nu > 0$, and $\varphi \in D(A)$ because the modal frequencies
$\nu_k = \nu \sqrt{\lambda_k / (1 + \lambda_k)}$ remain strictly bounded in $(0, \nu)$ and the
Mittag-Leffler spectral denominator is strictly positive on $[0, \infty)$.

Every definition, preliminary lemma, partial-sum estimate, and main existence-uniqueness theorem in
`arXiv:2404.11486v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiom extensions or unproved hypotheses. Three statement
discrepancies in Section 2 preliminary lemmas (the parameter range $\delta > -1$ in the Wright
kernel of Lemma 2.1, the monotonicity direction and real-axis domain in Lemma 2.2, and the
bounded-interval restriction of the uniform lower bound in Lemma 2.6) are accompanied by compiling
counterexamples and sharp amended theorems documented in `## Formalization Notes`; Lemmas 2.3–2.5
and Theorem 1.2 hold unconditionally as stated.

## Module Architecture & Main Declarations

| Module | Mathematical content | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_11486/SpectralOperator.lean` | Spectral theory of unbounded positive self-adjoint operators $A : D(A) \subset H \to H$ with compact inverse, bounded resolvent factor $(I + A)^{-1}$, domain Hilbert space $(D(A), \lVert \cdot \rVert_1)$, and discrete Dirichlet operator witness on $\ell^2(\mathbb{N}, \mathbb{C})$ | `IsPositiveUnboundedCompactInvOp`, `IsEigenbasisOf`, `exists_eigenbasis_of_isPositiveUnboundedCompactInvOp`, `mem_domain_iff_summable_sq`, `DomainSpace`, `invOneAddOp`, `dirichletSeqOp` |
| `Papers/arxiv_2404_11486/WrightPskhu.lean` | Complex and real Wright functions $\phi(\delta, \beta; z)$, divergence for $\delta = -\alpha < -1$ ($\alpha \in (1, 2)$), super-exponential decay for $0 < \xi < 1$, Pskhu–Stanković integral transform on power and Mittag-Leffler kernels, and half-order cosine subordination | `wrightPhi`, `realWrightPhi`, `not_summable_wrightPhi_term_of_alpha_mem_Ioo`, `not_summable_pskhuKernel_series_of_alpha_mem_Ioo`, `pskhuTransform`, `pskhuTransform_rpow`, `pskhuTransform_rpow_mul_mittagLeffler`, `pskhuTransform_cos` |
| `Papers/arxiv_2404_11486/PopovSedletskiy.lean` | Popov–Sedletskiy non-vanishing threshold analysis for $E_{\alpha, \beta}$ ($\alpha \in (1, 2)$): counterexamples to decreasing thresholds on $(1, 2)$ and complex zero-freeness, and repaired strictly increasing real-axis positivity and non-vanishing threshold | `not_exists_antitoneOn_between_self_and_three_halves`, `exists_complex_zero_mittagLeffler`, `exists_strictMonoOn_real_mittagLeffler_pos`, `exists_strictMonoOn_real_mittagLeffler_ne_zero` |
| `Papers/arxiv_2404_11486/MittagLefflerBounds.lean` | Beta-integral shifts and $(\alpha / 2)$-stable subordinator subordination for $E_{\alpha, \beta}$, strict negative-axis bounds on $E_{\alpha, 1}$, $E_{\alpha, 2}$, $E_{\alpha, 3}$, and positivity, compact lower bounds, and asymptotic decay of the Boussinesq spectral denominator | `mittagLeffler_eq_setIntegral_beta`, `mittagLeffler_neg_eq_subordination_two`, `abs_mittagLeffler_one_neg_rpow_lt_one`, `abs_mittagLeffler_two_neg_rpow_lt_one`, `mittagLeffler_three_neg_rpow_pos_and_lt_half`, `boussinesqDenom_pos`, `exists_pos_lt_boussinesqModalDenom`, `not_exists_pos_lt_boussinesqDenom_Ioi` |
| `Papers/arxiv_2404_11486/CaputoODE.lean` | Order-$\alpha$ Caputo derivative ($\alpha \in (1, 2)$) on Banach spaces, commutation with continuous linear operators, integrals and Caputo derivatives of $E_{\alpha, 1}(w t^\alpha)$ and $t E_{\alpha, 2}(w t^\alpha)$, and endpoint-free uniqueness on $[0, T]$ for $D_t^\alpha h(t) = w \cdot h(t)$ | `caputoDerivBoussinesq`, `ContinuousLinearMap.map_caputoDerivBoussinesq`, `integral_mittagLeffler_one`, `integral_mul_mittagLeffler_two`, `caputoDerivBoussinesq_mittagLeffler_linear_comb`, `exists_eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq_Ioo` |
| `Papers/arxiv_2404_11486/BoussinesqNonlocal.lean` | Solution predicate, Fourier eigenmode projection, $2 \times 2$ Mittag-Leffler algebraic system, uniqueness, partial-sum Parseval estimates, $D(A)$ and Caputo regularity of the infinite series, main existence-uniqueness theorems, and intended-domain witness | `IsBoussinesqNonlocalSolution`, `boussinesqSeriesTerm_eq_formula`, `boussinesqSolution`, `boussinesqModalSystem_iff`, `eqOn_of_isBoussinesqNonlocalSolution`, `norm_applyOp_boussinesqPartialSum_sq_le`, `norm_invOneAddOp_applyOp_boussinesqPartialSum_sq_le`, `exists_unique_isBoussinesqNonlocalSolution`, `exists_eigenbasis_and_unique_isBoussinesqNonlocalSolution`, `dirichletSeqOp_boussinesqNonlocal_nonvacuous` |
| `Papers/arxiv_2404_11486.lean` | Paper-level umbrella re-exporting all six submodules | Re-exports `Papers.arxiv_2404_11486.*` |

## Source-to-Lean Correspondence

- **Section 1 (Introduction)**:
  - Standing operator assumptions and eigenvalue equation (1.1):
    `IsPositiveUnboundedCompactInvOp`, `IsEigenbasisOf`,
    `exists_eigenbasis_of_isPositiveUnboundedCompactInvOp`.
  - Caputo fractional derivative (1.2): `caputoDerivBoussinesq`,
    `caputoDerivBoussinesq_eq_integral`.
  - Definition 1.1: `IsBoussinesqNonlocalSolution`.
  - Theorem 1.2 and series representation (1.7):
    `boussinesqSeriesTerm`, `boussinesqSeriesTerm_eq_formula`, `boussinesqSolution`,
    `exists_unique_isBoussinesqNonlocalSolution`,
    `exists_eigenbasis_and_unique_isBoussinesqNonlocalSolution`, and concrete witness
    `dirichletSeqOp_boussinesqNonlocal_nonvacuous`.
- **Section 2 (Preliminaries)**:
  - Spectral domain $D(A)$ and inner-product space $(D(A), \lVert \cdot \rVert_1)$:
    `mem_domain_iff_summable_sq`, `hasSum_apply_of_mem_domain`, `norm_apply_sq_eq_tsum`,
    `inner_apply_eq_tsum`, `DomainSpace`.
  - Wright function, Pskhu–Stanković transform, Lemma 2.1, and Eq. (2.1):
    `wrightPhi`, `realWrightPhi`,
    `not_summable_wrightPhi_term_of_alpha_mem_Ioo`,
    `not_summable_pskhuKernel_series_of_alpha_mem_Ioo`, `pskhuTransform`, `pskhuTransform_rpow`,
    `pskhuTransform_rpow_mul_mittagLeffler`, `pskhuTransform_exp_neg`, `pskhuTransform_cos`.
  - Lemma 2.2: `not_exists_antitoneOn_between_self_and_three_halves`,
    `exists_complex_zero_mittagLeffler`, `exists_strictMonoOn_real_mittagLeffler_pos`,
    `exists_strictMonoOn_real_mittagLeffler_ne_zero`.
  - Lemmas 2.3–2.5: `abs_mittagLeffler_one_neg_rpow_lt_one`,
    `abs_mittagLeffler_two_neg_rpow_lt_one`, `mittagLeffler_three_neg_rpow_pos_and_lt_half`.
  - Lemma 2.6: `boussinesqDenom_pos`, `exists_pos_le_boussinesqDenom_Icc`,
    `exists_pos_lt_boussinesqDenom_Ioc`, `exists_pos_lt_boussinesqModalDenom`,
    `tendsto_boussinesqDenom_atTop`, `not_exists_pos_lt_boussinesqDenom_Ioi`.
- **Section 3 (Formal Solution and Uniqueness)**:
  - Eigenmode projection (3.1)–(3.4) and Caputo ODE representation (3.5):
    `fourierCoeff_solution_ode_and_nonlocal`,
    `exists_eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq_Ioo`.
  - Algebraic $2 \times 2$ system (3.6) and Cramer formulas (3.7)–(3.8):
    `boussinesqModalSystem_iff`, `boussinesqCoeffA`, `boussinesqCoeffB`.
  - Modal determination and uniqueness:
    `fourierCoeff_eq_boussinesqModalFunc_of_isBoussinesqNonlocalSolution`,
    `eqOn_of_isBoussinesqNonlocalSolution`, `eqOn_zero_of_isBoussinesqNonlocalSolution_zero`.
- **Section 4 (Proof of Theorem 1.2)**:
  - Partial-sum Parseval estimates:
    `norm_applyOp_boussinesqPartialSum_sq_le`,
    `norm_invOneAddOp_applyOp_boussinesqPartialSum_sq_le`.
  - Series convergence, $D(A)$-regularity, and Caputo operator identity
    $D_t^\alpha u(t) = -\nu^2 (I + A)^{-1} A u(t)$: `hasSum_boussinesqSolution`,
    `boussinesqSolution_mem_domain`, `continuousOn_applyOp_boussinesqSolution`,
    `continuousOn_domainSpace_boussinesqSolution`, `caputoDerivBoussinesq_boussinesqSolution_eq`,
    `isBoussinesqNonlocalSolution_boussinesqSolution`.
