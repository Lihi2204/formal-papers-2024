# Formalization of `arXiv:2404.04288`: *On the convergence of Newton series and the asymptotics of finite differences*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All 17 core compiled items (6 definitions, 2 lemmas, 3 propositions, 4 theorems, and 2 corollaries)
in Glenn Bruda, *On the convergence of Newton series and the asymptotics of finite differences*
(`arXiv:2404.04288`, `manuscript.tex`) are mathematically sound and
proved unconditionally in `Papers.arxiv_2404_04288` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Two non-theorem remarks/sharpness examples in the compiled manuscript contain statement
discrepancies under the paper's standing assumptions; both are formally resolved in Lean 4 below.

---

### 1. Conditional Laplace Convergence and the Bessel $J_0$ Remark (`manuscript.tex:265-269`)

- **Source location**: Section 2 remark (`manuscript.tex:265-269`,
  `arXiv:2404.04288`).
- **Compiled claim**: The manuscript asserts that $z \in \mathcal{A}_L(f)$ is necessary in
  Theorem 1—claiming that $z \in \mathcal{C}_L(f)$ does not suffice for
  $\lim_{n \to \infty} \Delta^n[f](z) = 0$—and illustrates this with $f(z) = (1 + z^2)^{-1/2}$ at
  $z = 0$, stating that $\mathcal{L}^{-1} f(t) = J_0(t)$ with $0 \in \mathcal{C}_L(f)$ while
  $$(-1)^n \Delta^n[f](0) = \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{\sqrt{k^2 + 1}} = 1 + c_1 \sqrt{\log n}\cos(\log n + c_2) + O((\log n)^{-1/2})$$
  diverges.
- **Note**:
  1. Theorem 1 holds unconditionally across the entire region of conditional convergence
     $\mathcal{C}_L(T)$: integration by parts on the integral representation from Lemma 1 shows
     that $\lim_{n \to \infty} \Delta_h^n[f](z) = 0$ for every $z \in \mathcal{C}_L(T)$ and $h > 0$.
  2. For $g(t) = J_0(t)$, the improper integral $\int_0^\infty J_0(t)\,dt = 1$ converges (so
     $0 \in \mathcal{C}_L(J_0)$) and $\mathcal{L}[J_0](k) = (k^2 + 1)^{-1/2}$ for all
     $k \in \mathbb{N}$; consequently, $\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{\sqrt{k^2 + 1}} \to 0$
     as $n \to \infty$, contradicting the quoted oscillating asymptotic formula.
- **Formalized proofs & refutations (standard Lean axioms)**:
  - `Papers.arxiv_2404_04288.tendsto_forwardDiff_laplaceCondIntegral_zero` and
    `Papers.arxiv_2404_04288.theorem1_forwardDiff_tendsto_zero_of_cond`
    (`Papers/arxiv_2404_04288/LaplaceAsymptotics.lean`): extension of Theorem 1 to all
    $z \in \mathcal{C}_L(T)$.
  - `Papers.arxiv_2404_04288.not_remark_condConvSet_diverges`
    (`Papers/arxiv_2404_04288/LaplaceAsymptotics.lean`): refutes existence of any counterexample in
    `IsLaplaceSingularDecomp (Set.Ici 0) T` at $z \in \mathcal{C}_L(T)$.
  - `Papers.arxiv_2404_04288.tendsto_integral_besselJ_zero_atTop`,
    `Papers.arxiv_2404_04288.besselJ_zero_mem_laplaceCondConvSet`, and
    `Papers.arxiv_2404_04288.laplaceCondIntegral_besselJ_zero`
    (`Papers/arxiv_2404_04288/BesselRemarkErratum.lean`): establishes $0 \in \mathcal{C}_L(J_0)$
    and $\mathcal{L}[J_0](k) = (k^2 + 1)^{-1/2}$.
  - `Papers.arxiv_2404_04288.tendsto_bessel_alternating_binom_sum_zero` and
    `Papers.arxiv_2404_04288.not_remark_bessel_asymptotic`
    (`Papers/arxiv_2404_04288/BesselRemarkErratum.lean`): proves convergence of the binomial sum to
    $0$ and disproves the claimed asymptotic formula for any $c_1, c_2 \in \mathbb{R}$.

---

### 2. Sharpness Example $f(y) = (y + 1)^{-1}$ for Theorem 4 (`manuscript.tex:637-645`)

- **Source location**: Section 3 sharpness example
  (`manuscript.tex:637-645`, `arXiv:2404.04288`).
- **Compiled claim**: To show that Theorem 4 cannot be sharpened from $o(2^n)$ to $o(\alpha^n)$ for
  $0 < \alpha < 2$, the manuscript takes $f(y) = (y + 1)^{-1}$, asserting that "The inverse Fourier
  transform of $f$ exists and is Lebesgue measurable" while
  $\sum_{k=0}^n \binom{n}{k} \frac{1}{k+1} = \frac{2^{n+1} - 1}{n + 1} \neq o(\alpha^n)$.
- **Note**: While the binomial identity $\sum_{k=0}^n \binom{n}{k}\frac{1}{k+1} =
  \frac{2^{n+1}-1}{n+1}$ and its non-$o(\alpha^n)$ lower bound hold unconditionally, the function
  $f(y) = (y + 1)^{-1}$ has a pole at $y = -1$ and is unbounded on $[-2, 0]$. Under Definition 4
  and Theorem 3/4, any distribution $T \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ decomposing as a
  finite linear combination of $L^1$ functions and Dirac delta derivatives has a continuous Fourier
  transform $\mathcal{F} T$ on $\mathbb{R}$, so no such $T$ can have $(y + 1)^{-1}$ as its Fourier
  transform (even almost everywhere on $[-2, 0]$).
- **Formalized proofs & genuine witness (standard Lean axioms)**:
  - `Papers.arxiv_2404_04288.sum_choose_div_add_one` and
    `Papers.arxiv_2404_04288.not_isLittleO_sum_choose_div_add_one`
    (`Papers/arxiv_2404_04288/FourierDifferences.lean`): proves the combinatorial identity and its
    failure to be $o(\alpha^n)$ for $0 < \alpha < 2$.
  - `Papers.arxiv_2404_04288.not_ae_eq_fourierDecomp_inv_add_one` and
    `Papers.arxiv_2404_04288.not_hasFourierInverse_inv_add_one`
    (`Papers/arxiv_2404_04288/FourierDifferences.lean`): proves no
    `T : 𝓢'(ℝ, ℂ)` satisfying `IsFourierMeasurableDiracDecomp Set.univ T` can have
    `HasFourierInverse T (fun y ↦ (y + 1)⁻¹)` or agree with $(y + 1)^{-1}$ a.e. on $[-2, 0]$.
  - `Papers.arxiv_2404_04288.integrable_pi_mul_exp_neg_two_pi_abs`,
    `Papers.arxiv_2404_04288.hasFourierInverse_pi_mul_exp_neg_two_pi_abs`, and
    `Papers.arxiv_2404_04288.not_isLittleO_inv_one_add_sq_binom_sum`
    (`Papers/arxiv_2404_04288/FourierDifferences.lean`): supplies a genuine $L^1(\mathbb{R})$
    inverse-Fourier witness $g(x) = \pi e^{-2\pi |x|}$ with $\mathcal{F} g(y) = (1 + y^2)^{-1}$
    whose binomial sums $\sum_{k=0}^n \binom{n}{k}(1 + k^2)^{-1}$ are not $o(\alpha^n)$ for any
    $0 < \alpha < 2$, confirming the intended sharpness of Theorem 4.

## Source & Attribution

- **Title**: *On the convergence of Newton series and the asymptotics of finite differences*
- **Author(s)**: Glenn Bruda
- **Copyright**: Copyright © 2024 Glenn Bruda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.04288 (`arXiv:2404.04288v3`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a complete Lean 4 formalization of every compiled definition, lemma,
proposition, theorem, corollary, interpolation property, Euler transformation bound, and
sharpness/divergence example in `manuscript.tex` (`arXiv:2404.04288`).
All proofs compile with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero external `megatheorem` axioms.

### Formalization Notes and Generalizations

1. **Canonical distribution carriers**:
   - In the Laplace sections (Propositions 1–2, Theorems 1–2, Corollary 1), an inverse Laplace
     transform is modeled as a Schwartz distribution `T : 𝓓'((⊤ : Opens ℝ), ℂ)` decomposing via
     `IsLaplaceSingularDecomp A T` into a finite linear combination of regular distributions
     `funcDist (g i)` (`g i` locally integrable) and shifted Dirac derivatives
     `diracDerivDist (m k) (c k)` with `c k ∈ A`. Local integrability is the natural analytic
     requirement for `funcDist (g i)` to exist as a distribution on $\mathbb{R}$ and for its
     Laplace integrals over $(0, R]$ to be defined. Uniqueness of this canonical decomposition
     (`laplaceSingularDecomp_unique`) ensures that `laplaceDistAbsConvSet`,
     `laplaceDistCondConvSet`, `laplaceDistTransform`, and `laplaceDistCondTransform` are invariant.
   - In the Fourier sections (Theorems 3–4, Proposition 3), an inverse Fourier transform is modeled
     as a tempered distribution `T : 𝓢'(ℝ, ℂ)` decomposing via
     `IsFourierMeasurableDiracDecomp A T` into a finite linear combination of $L^1(\mathbb{R})$
     functions (`integrableToTempered`) and shifted Dirac derivatives (`temperedDiracDeriv`),
     with Fourier transform `f : ℝ → ℂ` satisfying `HasFourierInverse T f` (hence `Continuous f`).
     This matches the $L^1$ Fourier integral convention of Definition 4 in the paper.
2. **Conditional extension of Theorem 1 and generalized Corollary 2**:
   - `theorem1_forwardDiff_tendsto_zero_of_cond` unconditionally strengthens Theorem 1 from the region
     of absolute convergence $\mathcal{A}_L(T)$ to the entire region of conditional convergence
     $\mathcal{C}_L(T)$, and `theorem2_hasNewtonSeries_of_cond` adapts Theorem 2 to conditional
     transforms when $z_0 \in \mathcal{A}_L(T)$.
   - `corollary2_ratFunc_hasNewtonSeries` generalizes Corollary 2 by dropping the redundant
     $0 < \mathrm{Re}(z_0)$ constraint: for any `R : RatFunc ℝ`, the Newton series converges on
     $\mathrm{Re}(z) > \mathrm{Re}(z_0)$ whenever $\mathrm{Re}(\sigma) < \mathrm{Re}(z_0)$ for every
     complex pole $\sigma \in R.\mathrm{denom}.\mathrm{rootSet}\,\mathbb{C}$.
3. **Euler transformation boundary ($a > 0$ vs $a \ge 0$)**:
   - Term decay $o(2^{-n})$ (`discussion_eulerTransformTerm_isLittleO`) and tail decay
     (`discussion_eulerTransform_tail_isLittleO`) hold for all singular points $c_k \ge 0$. Equality of
     sums `HasEulerTransform f S` (`discussion_eulerTransform_eq_of_pos_singular`) holds for strictly
     positive singular points $c_k > 0$; at $c_k = 0$ (`T = δ₀`), `discussion_euler_diracZero_sharpness`
     shows that the Euler transform still sums rapidly to $1/2$ while the unaccelerated alternating
     series $\sum (-1)^n$ diverges.
4. **Source remark discrepancies**: Two non-theorem remarks/sharpness examples (`manuscript.tex:265-269`
   and `manuscript.tex:637-645`) are refuted under the paper's standing assumptions; see
   `## Formalization Notes` for details and verified counterexamples.

---

## Module Architecture

- [Papers/arxiv_2404_04288.lean](Papers/arxiv_2404_04288/): Root umbrella importing all 7 submodules.
- [FiniteDifferenceDefs.lean](Papers/arxiv_2404_04288/FiniteDifferenceDefs.lean): Forward/backward/central differences
  (`forwardDiff`, `backwardDiff`, `centralDiff`), reflection and shift identities, Newton series
  (`newtonSeriesTerm`, `HasNewtonSeries`), cosets (`addZCoset`), Euler transformation
  (`eulerTransformTerm`, `HasEulerTransform`), discrete Leibniz rule (`forwardDiff_leibniz`),
  polynomial annihilation, and exponential-polynomial asymptotics.
- [LaplaceDefs.lean](Papers/arxiv_2404_04288/LaplaceDefs.lean): Function and improper Laplace integrals (`laplaceFunc`,
  `laplaceCondIntegral`), convergence sets (`laplaceCondConvSet`, `laplaceAbsConvSet`), Lemma 1,
  singular decompositions (`diracDerivDist`, `funcDist`, `IsLaplaceSingularDecomp`), decomposition
  uniqueness (`laplaceSingularDecomp_unique`), and distributional Laplace transforms.
- [LaplaceAsymptotics.lean](Papers/arxiv_2404_04288/LaplaceAsymptotics.lean): Proposition 1, Theorem 1 and its conditional
  extension, Corollary 1, non-vacuity and sharpness witnesses, and refutation of the Section 2
  conditional-convergence remark.
- [NewtonSeries.lean](Papers/arxiv_2404_04288/NewtonSeries.lean): Generalized binomial series convergence, Newton
  interpolating polynomial identity, Proposition 2, Theorem 2, generalized Corollary 2 for
  `RatFunc ℝ`, divergence of the Newton series of $\sin(\pi z)$, and non-vacuity witnesses.
- [FourierDifferences.lean](Papers/arxiv_2404_04288/FourierDifferences.lean): Complex-argument Fourier transform (`fourierComplex`),
  Lemma 2, tempered-distribution Fourier bridge (`temperedDiracDeriv`, `integrableToTempered`,
  `IsFourierMeasurableDiracDecomp`, `HasFourierInverse`), Theorems 3 and 4, Proposition 3, sharpness
  identities and witnesses, and refutation of the $(y + 1)^{-1}$ inverse-Fourier example.
- [EulerTransform.lean](Papers/arxiv_2404_04288/EulerTransform.lean): Discussion section results on $o(2^{-n})$ term/tail
  decay, Euler sum equality for $c_k > 0$, exact geometric error identity, $a = 0$ sharpness, and
  joint non-vacuity witness.
- [BesselRemarkErratum.lean](Papers/arxiv_2404_04288/BesselRemarkErratum.lean): $\int_0^\infty J_0(t)\,dt = 1$,
  $\mathcal{L}[J_0](k) = (k^2 + 1)^{-1/2}$, convergence of
  $\sum_{k=0}^n \binom{n}{k}\frac{(-1)^k}{\sqrt{k^2+1}} \to 0$, and refutation of the Section 2
  Bessel asymptotic formula.

---

## Source-to-Lean Correspondence

| Compiled Source Item (`manuscript.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| §1 Finite differences (`118-124`) | `forwardDiff`, `backwardDiff`, `centralDiff` | `FiniteDifferenceDefs.lean` |
| Proposition 1 (`127-132`) | `prop1_forwardDiff_tendsto_zero` | `LaplaceAsymptotics.lean` |
| Definition 1: Newton series (`135-140`) | `newtonSeriesTerm`, `HasNewtonSeries` | `FiniteDifferenceDefs.lean` |
| §1 Interpolation property (`142`) | `newtonSeries_partialSum_eq_self` | `NewtonSeries.lean` |
| §1 $\sin(\pi z)$ counterexample (`144`) | `sin_pi_newtonSeries_diverges`, `sin_pi_newtonSeries_partialSum_ne_tendsto` | `NewtonSeries.lean` |
| Proposition 2 (`145-147`) | `prop2_hasNewtonSeries` | `NewtonSeries.lean` |
| Proposition 3 (`152-157`) | `prop3_binom_sum_isLittleO` | `FourierDifferences.lean` |
| Definition 2: $\mathcal{C}_L, \mathcal{A}_L$ (`163-172`) | `laplaceCondConvSet`, `laplaceAbsConvSet`, `laplaceDistCondConvSet`, `laplaceDistAbsConvSet` | `LaplaceDefs.lean` |
| Lemma 1 (`174-194`) | `lemma1_forwardDiff_laplace_cond`, `lemma1_forwardDiff_laplace_abs` | `LaplaceDefs.lean` |
| Definition 3: $\delta^{(m)}$ (`198-200`) | `diracDerivDist`, `temperedDiracDeriv` | `LaplaceDefs.lean`, `FourierDifferences.lean` |
| Theorem 1 (`203-261`) | `theorem1_forwardDiff_tendsto_zero`, `theorem1_forwardDiff_tendsto_zero_of_cond` | `LaplaceAsymptotics.lean` |
| §2 Remark & Bessel $J_0$ (`265-269`, formalization notes) | `not_remark_condConvSet_diverges`, `tendsto_bessel_alternating_binom_sum_zero`, `not_remark_bessel_asymptotic` | `LaplaceAsymptotics.lean`, `BesselRemarkErratum.lean` |
| Corollary 1 (`271-283`) | `corollary1_backwardDiff_tendsto_zero` | `LaplaceAsymptotics.lean` |
| Theorem 2 (`288-360`) | `theorem2_hasNewtonSeries`, `theorem2_hasNewtonSeries_of_cond` | `NewtonSeries.lean` |
| Corollary 2 (`362-384`, generalized) | `corollary2_ratFunc_hasNewtonSeries` | `NewtonSeries.lean` |
| Definition 4: $\mathcal{F} f$ (`392-397`) | `fourierComplex`, `fourierComplex_ofReal` | `FourierDifferences.lean` |
| Lemma 2 (`400-433`) | `lemma2_centralDiff_fourier`, `lemma2_forwardDiff_fourier` | `FourierDifferences.lean` |
| Definition 5: $a + b\mathbb{Z}$ (`443-448`) | `addZCoset` | `FiniteDifferenceDefs.lean` |
| Theorem 3 (`452-600`) | `theorem3_fourier_diffs` | `FourierDifferences.lean` |
| Theorem 4 (`606-635`) | `theorem4_fourier_binom_sums` | `FourierDifferences.lean` |
| §3 Sharpness $(y+1)^{-1}$ (`637-645`, formalization notes) | `sum_choose_div_add_one`, `not_isLittleO_sum_choose_div_add_one`, `not_hasFourierInverse_inv_add_one`, `not_isLittleO_inv_one_add_sq_binom_sum` | `FourierDifferences.lean` |
| §3 Sharpness $f = 1 = \mathcal{F}\delta_0$ (`647-651`) | `hasFourierInverse_delta_zero`, `zero_not_mem_not_addZCoset_one`, `sum_choose_mul_one_eq`, `not_isLittleO_sum_choose_one` | `FourierDifferences.lean` |
| Definition 6 & §4 Discussion (`656-662`) | `eulerTransformTerm`, `HasEulerTransform`, `discussion_eulerTransformTerm_isLittleO`, `discussion_eulerTransform_tail_isLittleO`, `discussion_eulerTransform_eq_of_pos_singular`, `discussion_euler_geom_remainder`, `discussion_euler_diracZero_sharpness` | `FiniteDifferenceDefs.lean`, `EulerTransform.lean` |
