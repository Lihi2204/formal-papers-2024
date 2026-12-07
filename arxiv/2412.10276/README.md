# Quantified Cramér–Wold Continuity Theorem for the Kantorovich Transport Distance

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sergey G. Bobkov** and **Friedrich Götze**, *Quantified Cramér–Wold Continuity Theorem for the Kantorovich Transport Distance* (`arXiv:2412.10276`, math.PR, 2026), compiled from `Cramer-Wold9-update.tex`.

## Scope

All results, definitions, intermediate lemmas, and proofs in the compiled source are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All declarations live inside `namespace Papers.arxiv_2412_10276` on canonical `EuclideanSpace ℝ (Fin d)`, `MeasureTheory.Measure`, `TauCeti.wassersteinEDist`, `MeasureTheory.maxSlicedWassersteinEDist`, `MeasureTheory.charFun`, and `TauCeti.Probability.empiricalFiniteMeasure` carriers.

## Module Structure

| Module | Contents | Source Reference |
|:--- |:--- |:--- |
| [`Papers/arxiv_2412_10276.lean`](Papers/arxiv_2412_10276/) | Top-level umbrella importing all submodules | Full paper |
| [`Defs.lean`](Papers/arxiv_2412_10276/Defs.lean) | Exponents $p^*, \alpha(d,p)$, unit-sphere max-sliced $W_1$, Eq. (1.3), 1D CDF formula, $U_r$, and $W^{(r)}$ | Section 1, Eqs. (1.1)–(1.3), (1.5); Section 3 |
| [`Truncation.lean`](Papers/arxiv_2412_10276/Truncation.lean) | Radial cutoff $\psi_r$, truncated Lipschitz function $u_r$, $L^p$ tail estimate, and **Lemma 3.1** | Section 3, Eq. (3.1), Lemma 3.1 |
| [`FourierBounds.lean`](Papers/arxiv_2412_10276/FourierBounds.lean) | Unnormalized Fourier transform, Plancherel pairing, **Lemma 4.1** (Eq. (4.2)), and **Lemma 4.2** | Section 4, Eqs. (4.1)–(4.2), Lemmas 4.1–4.2 |
| [`BallSmoothing.lean`](Papers/arxiv_2412_10276/BallSmoothing.lean) | Uniform ball measure, ball-smoothed measure $\mu_\varepsilon$, Eq. (5.1), $L^p$ moment stability, Eq. (5.2), and $\widehat{\mu_\varepsilon}$ factorization | Section 5, Eqs. (5.1)–(5.2) |
| [`FourierSmoothing.lean`](Papers/arxiv_2412_10276/FourierSmoothing.lean) | Plancherel bound (Eq. (5.3)) and truncated Kantorovich estimate $W^{(r)}(\mu_\varepsilon, \nu_\varepsilon) \le 2M(r/\varepsilon)^{d/2}$ | Section 5, Eq. (5.3) |
| [`MainTheorem.lean`](Papers/arxiv_2412_10276/MainTheorem.lean) | Parameter optimization (Eqs. (5.4)–(5.5)), **Theorem 1.1** (Eqs. (1.4)–(1.5)), bounded-support corollary (Eq. (1.6)), and $L^2$ isotropic corollary | Section 1, Theorem 1.1, Eq. (1.6); Section 5, Eqs. (5.4)–(5.5) |
| [`EmpiricalProcess.lean`](Papers/arxiv_2412_10276/EmpiricalProcess.lean) | Empirical measures $\mu_n, \mu_{n,\theta}$ (Eqs. (2.1)–(2.2)), compact index space $T = U_1([-1,1]) \times S^{d-1}$, dual supremum identity (Eq. (6.1)), and process $\xi(t)$ | Section 2, Eqs. (2.1)–(2.2); Section 6, Eq. (6.1) |
| [`EmpiricalChaining.lean`](Papers/arxiv_2412_10276/EmpiricalChaining.lean) | Hoeffding sub-Gaussian increments, $\psi_2$-norm bound (Eq. (6.2)), covering numbers (Eq. (6.4)), Dudley chaining, **Theorem 2.1** (Eq. (2.4)), Eq. (2.3), and $\alpha \le 2/d$ optimality | Section 2, Eqs. (2.3)–(2.4), Theorem 2.1; Section 6, Eqs. (6.2)–(6.4) |

## Key Formalized Results

- **Equation (1.3)** (`unitSphereMaxSlicedW1_le_wassersteinEDist_toReal` & `unitSphereMaxSlicedW1_eq_maxSlicedWassersteinEDist_toReal`): $\sup_{\|\theta\|=1} W_1(\langle \cdot, \theta \rangle_\# \mu, \langle \cdot, \theta \rangle_\# \nu) \le W_1(\mu, \nu)$ and identification with `MeasureTheory.maxSlicedWassersteinEDist 1 μ ν` in every dimension $d$.
- **Theorem 1.1** (`cramerWold_wassersteinEDist_le`, Eqs. (1.4)–(1.5)): For probability measures $\mu, \nu$ on $\mathbb{R}^d$ with $(\int \|x\|^p \, d\mu)^{1/p} \le b$ and $(\int \|y\|^p \, d\nu)^{1/p} \le b$ ($p > 1$, $b \ge 0$),
  $$W_1(\mu, \nu) \le 18 \, b^{1-\alpha} \sup_{\|\theta\|=1} W_1(\langle \cdot, \theta \rangle_\# \mu, \langle \cdot, \theta \rangle_\# \nu)^\alpha, \qquad \alpha = \frac{2}{d p^* + 2}, \quad p^* = \frac{p}{p-1}.$$
- **Equation (1.6)** (`cramerWold_wassersteinEDist_le_of_supported_unitBall`): Bounded-support limit $W_1(\mu, \nu) \le 18 \sup_{\|\theta\|=1} W_1(\langle \cdot, \theta \rangle_\# \mu, \langle \cdot, \theta \rangle_\# \nu)^{2/(d+2)}$ when $\mu, \nu$ are supported on the unit ball $B_1$.
- **$L^2$ Isotropic Corollary** (`cramerWold_wassersteinEDist_le_of_secondMoment_le_dim`): Specialization $W_1(\mu, \nu) \le 18\sqrt{d} \sup_{\|\theta\|=1} W_1(\langle \cdot, \theta \rangle_\# \mu, \langle \cdot, \theta \rangle_\# \nu)^{1/(d+1)}$ under $\mathbb{E}\|X\|^2 \le d$, $\mathbb{E}\|Y\|^2 \le d$.
- **Theorem 2.1** (`expect_unitSphereMaxSlicedW1_empiricalMeasure_le`, Eq. (2.4)): For i.i.d. observations $X_1, \dots, X_n$ drawn from a distribution $\mu$ supported on the unit ball $B_1$,
  $$\mathbb{E} \sup_{\|\theta\|=1} W_1(\mu_{n,\theta}, \mu_\theta) \le C \sqrt{\frac{d}{n}}$$
  with an explicit universal constant $C > 0$, combined with **Equation (2.3)** (`expect_wassersteinEDist_empiricalMeasure_le`, `expect_wassersteinEDist_empiricalMeasure_le_rate`), automatic integrability of the empirical transport distance (`integrable_wassersteinEDist_empiricalMeasure`), and the asymptotic optimality bound $\alpha \le 2/d$ (`cramerWold_exponent_le_two_div_dim`).
- **Lemma 3.1** (`wassersteinEDist_toReal_le_truncatedWassersteinW1`), **Lemma 4.1** (`integral_norm_sq_unnormFourier_mul_norm_sq_le`), and **Lemma 4.2** (`norm_charFun_sub_le_two_mul_norm_mul_unitSphereMaxSlicedW1`).

## Source & Attribution

- **Title**: *Quantified Cramér-Wold Continuity Theorem for the Kantorovich Transport Distance*
- **Author(s)**: Sergey G. Bobkov, Friedrich Götze
- **Copyright**: Copyright © 2026 Sergey G. Bobkov, Friedrich Götze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10276 (`arXiv:2412.10276v3`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
