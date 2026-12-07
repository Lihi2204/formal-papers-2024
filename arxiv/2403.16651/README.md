# A Short Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart Inequality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2403.16651v1`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record a statement discrepancy encountered while formalizing Henry W. J. Reeve,
*A short proof of the Dvoretzky–Kiefer–Wolfowitz–Massart inequality* (`arXiv:2403.16651v1`,
https://arxiv.org/abs/2403.16651v1).

---

### 1. Theorem 1 (`main.tex` lines 223–227 and 362–373): Discontinuous Distribution Functions

#### Source statement (`arXiv:2403.16651v1`)

For independent random variables $X_1, \dots, X_n$ with distribution function
$F : \mathbb{R} \to [0, 1]$, empirical distribution function
$\hat{F}_n(t) = \frac{1}{n}\sum_{i=1}^n \mathbf{1}_{\{X_i \le t\}}$, any interval
$\mathcal{I} \subseteq \mathbb{R}$, and $\delta \in (0, 1)$, Theorem 1 states:

$$\mathbb{P}\biggl\{\sup_{t \in \mathcal{I}}\bigl\{\hat{F}_n(t) - F(t)\bigr\} > \sup_{t \in \mathcal{I}} \omega\bigl(F(t), \varepsilon(n, \delta)\bigr)\biggr\} \le \delta,$$

where $\varepsilon(n, \delta) = \log(1/\delta)/n$ and $\omega(p, \varepsilon)$ is the binary
Kullback–Leibler modulus of continuity. No continuity assumption is placed on $F$.

#### Explanation of the discrepancy

In Section 1 (`main.tex`, line 362), the proof of Theorem 1 begins by setting

$$\mathcal{P}_\zeta := \mathrm{cl}\bigl(\{F(t) : t \in \mathcal{I}\}\bigr) \cap [\zeta, e^{-\varepsilon} - \zeta]$$

and applying Lemma 3, which requires its input $\mathcal{P}$ to
be a nonempty closed interval contained in $(0, e^{-\varepsilon})$.

When $F$ is continuous on the interval $\mathcal{I}$, the image $\{F(t) : t \in \mathcal{I}\}$ is
connected, so $\mathrm{cl}(\{F(t) : t \in \mathcal{I}\}) = [\inf_{t \in \mathcal{I}} F(t), \sup_{t \in \mathcal{I}} F(t)]$
and $\mathcal{P}_\zeta$ is indeed a closed interval (whenever nonempty). When $F$ has jump
discontinuities on $\mathcal{I}$, however, $\{F(t) : t \in \mathcal{I}\}$ can omit intermediate
values in $(0, 1)$ where $p \mapsto \omega(p, \varepsilon)$ is strictly larger than at the
attained values of $F$. In that case $\mathcal{P}_\zeta$ is disconnected, Lemma 3 cannot be
applied directly to $\mathcal{P}_\zeta$, and the exceedance probability against
$\sup_{t \in \mathcal{I}} \omega(F(t), \varepsilon(n, \delta))$ can strictly exceed $\delta$.

#### Explicit discrete counterexample (`Papers.arxiv_2403_16651.exists_counterexample_discontinuous_cdf_dkwm`)

In `Papers/arxiv_2403_16651/LocalisedInequality.lean`,
`Papers.arxiv_2403_16651.exists_counterexample_discontinuous_cdf_dkwm` constructs:

* Sample size $n = 2$ with independent, identically distributed coordinates $X_1, X_2$ on
  $\Omega = \mathrm{Fin}\,2 \to \mathbb{R}$ under the product measure $\mu = Q \otimes Q$;
* Common three-atom Borel probability measure
  $Q = \frac{1}{10}\delta_0 + \frac{1}{2}\delta_1 + \frac{2}{5}\delta_2$ on $\mathbb{R}$, whose
  distribution function $F = \mathrm{cdf}\,Q$ takes the four values $\{0, \frac{1}{10}, \frac{3}{5}, 1\}$;
* Interval $\mathcal{I} = \mathbb{R}$ and failure parameter $\delta = \frac{2}{5} \in (0, 1)$, so
  $\varepsilon(2, 2/5) = \frac{1}{2}\log(5/2)$.

At $p_1 = \frac{1}{10}$ and $\eta = \frac{2}{5}$,
$\mathrm{kl}(\frac{1}{2} \Vert \frac{1}{10}) = \frac{1}{2}\log(\frac{25}{9}) > \frac{1}{2}\log(\frac{5}{2}) = \varepsilon(2, 2/5)$,
so $\omega(\frac{1}{10}, \varepsilon(2, 2/5)) < \frac{2}{5}$. At $p_2 = \frac{3}{5}$,
$(\frac{3}{5})^2 = \frac{9}{25} < \frac{2}{5} = e^{-2\varepsilon(2, 2/5)}$ implies
$\frac{3}{5} < e^{-\varepsilon(2, 2/5)}$, so $\omega(\frac{3}{5}, \varepsilon(2, 2/5)) < 1 - \frac{3}{5} = \frac{2}{5}$.
Together with $\omega(0, \varepsilon) = \omega(1, \varepsilon) = 0$, this yields

$$\sup_{t \in \mathbb{R}} \omega\bigl(F(t), \varepsilon(2, 2/5)\bigr) < \frac{2}{5}.$$

Meanwhile, on the disjoint events $\{X_1 = 0 \lor X_2 = 0\}$ (probability
$1 - (\frac{9}{10})^2 = \frac{19}{100}$, where $\hat{F}_2(0) - F(0) \ge \frac{1}{2} - \frac{1}{10} = \frac{2}{5}$)
and $\{X_1 = 1 \land X_2 = 1\}$ (probability $(\frac{1}{2})^2 = \frac{25}{100}$, where
$\hat{F}_2(1) - F(1) = 1 - \frac{3}{5} = \frac{2}{5}$), one has
$\sup_{t \in \mathbb{R}}(\hat{F}_2(t) - F(t)) \ge \frac{2}{5}$, giving

$$\mathbb{P}\biggl\{\sup_{t \in \mathbb{R}}\bigl\{\hat{F}_2(t) - F(t)\bigr\} > \sup_{t \in \mathbb{R}} \omega\bigl(F(t), \varepsilon(2, 2/5)\bigr)\biggr\} \ge \frac{19}{100} + \frac{25}{100} = \frac{11}{25} > \frac{2}{5} = \delta.$$

#### Amended statements and impact on downstream corollaries

Two sharp formulations are proved in `Papers/arxiv_2403_16651/LocalisedInequality.lean`:

1. **Unconditional closed-range formulation for arbitrary Borel probability measures $Q$ on
   $\mathbb{R}$** (`Papers.arxiv_2403_16651.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_sSup_Icc_klModulus_le`
   and `Papers.arxiv_2403_16651.measureReal_exists_empiricalCdfOfFintype_sub_cdf_gt_sSup_Icc_klModulus_le`):
   For any nonempty interval $\mathcal{I} \subseteq \mathbb{R}$ with
   $p_{\min} = \inf_{t \in \mathcal{I}} F(t)$ and $p_{\max} = \sup_{t \in \mathcal{I}} F(t)$,

   $$\mathbb{P}\biggl\{\sup_{t \in \mathcal{I}}\bigl\{\hat{F}_n(t) - F(t)\bigr\} > \sup_{p \in [p_{\min}, p_{\max}]} \omega\bigl(p, \varepsilon(n, \delta)\bigr)\biggr\} \le \delta.$$

2. **Verbatim formulation under continuity of $F$ on $\mathcal{I}$**
   (`Papers.arxiv_2403_16651.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_klModulus_le`):
   Whenever $F = \mathrm{cdf}\,Q$ is continuous on the interval $\mathcal{I}$ (`ContinuousOn (cdf Q) I`),
   $\mathrm{cl}(\{F(t) : t \in \mathcal{I}\}) = [p_{\min}, p_{\max}]$ when $\mathcal{I}$ is
   nonempty, so the verbatim inequality of Theorem 1 holds as written.

All three corollaries in `arXiv:2403.16651v1` — Corollary 1, Corollary 2, and Corollary 3,
together with the simultaneous lower-confidence bound —
already bound $\omega(p, \varepsilon)$ uniformly across $[p_{\min}, p_{\max}]$ and therefore hold
**unconditionally for all Borel probability distributions $Q$ on $\mathbb{R}$** (both continuous
and discontinuous) via formulation (1), as formalized in `Papers/arxiv_2403_16651/Corollaries.lean`.

## Source & Attribution

* **Title:** *A short proof of the Dvoretzky–Kiefer–Wolfowitz–Massart inequality*
* **Author:** Henry W. J. Reeve (University of Bristol)
* **Source:** `arXiv:2403.16651v1` (2024-03-25), https://arxiv.org/abs/2403.16651v1
* **Copyright:** Copyright © 2024 Henry W J Reeve (retained from the source preprint under the
  license below).
* **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties of any kind
  (Section 5 of `CC BY 4.0`, Disclaimer of Warranties and Limitation of Liability).
* **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv-2403.16651/`, the
  entry module `Papers/arxiv-2403.16651.lean`, and the accompanying documentation files
  `README.md` constitute an AI-generated formalization adapted from the `arXiv:2403.16651v1`
  LaTeX source.
* **Non-Endorsement Notice:** Nothing in this formalization constitutes or implies endorsement by
  the original author.

## Mathematical Scope

This formalization covers every definition, lemma, theorem, and corollary of `arXiv:2403.16651v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
axioms or open-conjecture hypotheses:

* **Population and empirical distribution functions:** Modeled on arbitrary probability spaces
  $(\Omega, \mu)$ and Borel probability measures $Q$ on $\mathbb{R}$ via `ProbabilityTheory.cdf Q`
  and `ProbabilityTheory.empiricalCdfOfFintype` for nonempty finite i.i.d. samples
  $(X_i)_{i \in \kappa}$ of size $n = |\kappa|$.
* **Localized DKWM inequality (Theorem 1):** As documented in `## Formalization Notes`, when the
  population CDF $F = \mathrm{cdf}\,Q$ has jump discontinuities on an interval
  $\mathcal{I} \subseteq \mathbb{R}$, the set $\mathrm{cl}(\{F(t) : t \in \mathcal{I}\}) \cap [\zeta, e^{-\varepsilon} - \zeta]$
  used in the proof of Theorem 1 need not be connected, and the verbatim threshold
  $\sup_{t \in \mathcal{I}} \omega(F(t), \varepsilon(n, \delta))$ can fail
  (`Papers.arxiv_2403_16651.exists_counterexample_discontinuous_cdf_dkwm`). Both sharp forms are proved:
  (1) the unconditional localized inequality over the closed CDF range interval
  $[\inf_{t \in \mathcal{I}} F(t), \sup_{t \in \mathcal{I}} F(t)]$ for arbitrary Borel probability
  measures $Q$ (`Papers.arxiv_2403_16651.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_sSup_Icc_klModulus_le`),
  and (2) the verbatim inequality whenever $F$ is continuous on $\mathcal{I}$
  (`Papers.arxiv_2403_16651.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_klModulus_le`).
* **Unconditional corollaries (Corollaries 1–3 and simultaneous lower-confidence band):** Because
  Corollaries 1, 2, and 3 bound the binary KL modulus over the full interval
  $[\inf_{t \in \mathcal{I}} F(t), \sup_{t \in \mathcal{I}} F(t)]$, all three corollaries and the
  simultaneous lower-confidence bound hold unconditionally for **every** Borel probability
  measure $Q$ on $\mathbb{R}$ (both continuous and discontinuous), using Massart's rational binary
  KL lower bound and the Fedotov–Harremoës–Topsøe eighth-order refined Pinsker inequality
  (`PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker`), both proved in Lean with
  standard axioms.

## Section-to-Module Mapping

| Source section / item (`arXiv:2403.16651v1`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Introduction — binary KL modulus $\omega(p, \varepsilon)$ and scale $\varepsilon(n, \delta)$ | `Papers/arxiv_2403_16651/ImplicitModulus.lean` | `Papers.arxiv_2403_16651.dkwmEps`, `Papers.arxiv_2403_16651.klModulus`, `Papers.arxiv_2403_16651.continuous_klModulus` |
| Introduction — Theorem 1 | `Papers/arxiv_2403_16651/LocalisedInequality.lean` | `Papers.arxiv_2403_16651.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_sSup_Icc_klModulus_le`, `Papers.arxiv_2403_16651.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_klModulus_le`, `Papers.arxiv_2403_16651.exists_counterexample_discontinuous_cdf_dkwm` |
| Introduction — $\sigma(p)$, $\rho_\varepsilon$, $\varphi_0(p, \varepsilon)$ (Eq. (1)), $\varphi(\mathcal{I}, \varepsilon)$, $\varepsilon_\beta(n, \delta)$, $\mathcal{U}(q, \varepsilon)$ | `Papers/arxiv_2403_16651/InterpretableFunctions.lean` | `Papers.arxiv_2403_16651.bernoulliStdDev`, `Papers.arxiv_2403_16651.dkwmRho`, `Papers.arxiv_2403_16651.dkwmPhi0`, `Papers.arxiv_2403_16651.dkwmPhi0_eq_add_sign_mul_sqrt`, `Papers.arxiv_2403_16651.dkwmPhiInterval`, `Papers.arxiv_2403_16651.dkwmEpsBeta`, `Papers.arxiv_2403_16651.dkwmLowerConfWidth` |
| Introduction & Section 3 — Corollary 1 | `Papers/arxiv_2403_16651/Corollaries.lean` | `Papers.arxiv_2403_16651.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_dkwmPhiInterval_le` |
| Introduction & Section 3 — Corollary 2 | `Papers/arxiv_2403_16651/Corollaries.lean` | `Papers.arxiv_2403_16651.measureReal_sSup_sqrt_mul_empiricalCdfOfFintype_sub_cdf_gt_le`, `Papers.arxiv_2403_16651.measureReal_sSup_sqrt_mul_empiricalCdfOfFintype_sub_cdf_gt_le_exp` |
| Introduction & Section 3 — Corollary 3 and simultaneous lower-confidence band | `Papers/arxiv_2403_16651/Corollaries.lean` | `Papers.arxiv_2403_16651.measureReal_exists_mem_Ioo_ge_bartlMendelson_le`, `Papers.arxiv_2403_16651.measureReal_exists_empiricalCdfOfFintype_sub_cdf_gt_bartlMendelson_le`, `Papers.arxiv_2403_16651.one_sub_le_measureReal_forall_sub_dkwmLowerConfWidth_lt_cdf` |
| Section 1 — Lemma 1 | `Papers/arxiv_2403_16651/LocalisedInequality.lean` | `Papers.arxiv_2403_16651.dkwmRevFiltration`, `Papers.arxiv_2403_16651.dkwmMartingale`, `Papers.arxiv_2403_16651.integral_dkwmMartingale_eq_one`, `Papers.arxiv_2403_16651.condExp_dkwmMartingale_eq`, `Papers.arxiv_2403_16651.martingale_dkwmMartingale_grid` |
| Section 1 — Lemma 2 | `Papers/arxiv_2403_16651/LocalisedInequality.lean` | `Papers.arxiv_2403_16651.dkwmEvent`, `Papers.arxiv_2403_16651.measurableSet_dkwmEvent`, `Papers.arxiv_2403_16651.one_sub_le_measureReal_dkwmEvent` |
| Section 1 & Section 2 — Lemma 3 | `Papers/arxiv_2403_16651/ImplicitModulus.lean` | `Papers.arxiv_2403_16651.dkwmDelta`, `Papers.arxiv_2403_16651.strictConcaveOn_dkwmDelta_fst`, `Papers.arxiv_2403_16651.exists_dkwmDelta_saddlePoint` |
| Section 2 & Section 4 — Sign-monotonicity (Eq. (2)) and the generalized implicit function theorem (Lemma 4) | `Papers/arxiv_2403_16651/ImplicitModulus.lean` | `Papers.arxiv_2403_16651.IsSignMonotonicOn`, `Papers.arxiv_2403_16651.implicitCrossingFun`, `Papers.arxiv_2403_16651.generalised_implicit_function_theorem`, `Papers.arxiv_2403_16651.generalised_implicit_function_theorem_borel` |
| Section 2 — Lemma 5 and Lemma 6 | `Papers/arxiv_2403_16651/ImplicitModulus.lean` | `Papers.arxiv_2403_16651.bijOn_binaryKLDiv_add`, `Papers.arxiv_2403_16651.existsUnique_binaryKLDiv_add_eq`, `Papers.arxiv_2403_16651.binaryKLDiv_add_lt_of_exp_neg_lt`, `Papers.arxiv_2403_16651.continuous_klModulus` |
| Section 2 — Lemma 7 | `Papers/arxiv_2403_16651/LocalisedInequality.lean` | `Papers.arxiv_2403_16651.dkwmExtremeEvent`, `Papers.arxiv_2403_16651.ae_mem_dkwmExtremeEvent`, `Papers.arxiv_2403_16651.measure_dkwmExtremeEvent_eq_one` |
| Section 2 — Lemma 8 | `Papers/arxiv_2403_16651/InterpretableFunctions.lean` | `Papers.arxiv_2403_16651.massartShiftedKLBound`, `Papers.arxiv_2403_16651.dudley_massart_kl_lower_bound`, `Papers.arxiv_2403_16651.dudley_massart_kl_strict_lower_bound` |

## Verification

From the repository root, build, lint, and audit the axioms of the formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2403_16651
```
