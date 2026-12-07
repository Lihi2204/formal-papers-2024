# Shifting the Ordinates of Zeros of the Riemann Zeta Function

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of William D. Banks, *"Shifting the ordinates of zeros of the Riemann zeta function"* (`arXiv:2405.11084v2`, 2024; published in *Forum Mathematicum*, 2025, DOI `10.1515/forum-2024-0095`, source file `shiftzeta_v2.tex`).

## Formalization Notes

The notes below record statements in William D. Banks,
*Shifting the ordinates of zeros of the Riemann zeta function* (`arXiv:2405.11084v2`,
*Forum Mathematicum*, DOI `10.1515/forum-2024-0095`,
`shiftzeta_v2.tex`) that fail as literally written under their
standing assumptions, together with the verified Lean 4 counterexamples and adjusted formulations
formalized in `Papers/arxiv_2405_11084/`.

### 1. Real-$x$ formulation of Lemma 2.2

* **Source location**: `arXiv:2405.11084v2`, Section 2.2, Lemma 2.2.
* **Mathematical issue**: The statement allows an arbitrary real number $x \ge 10$, whereas the
  proof assumes $x$ is an integer (matching the prime parameter $x$ in the main theorem). Fixing
  any integer $m \ge 10$ with $D_y(m) \ne 0$ (for example $y = 0$, $m = 10$, where
  $D_0(10) = -\log 10 \ne 0$) and letting real $x \to m^+$, the single $n = m$ summand
  $\lvert D_y(m)\rvert / (m^c \lvert\log(x/m)\rvert)$ grows like $(x - m)^{-1} \to \infty$
  while the right-hand side $\log^2 x \to \log^2 m$ remains bounded.
* **Lean 4 counterexample**: `Papers.arxiv_2405_11084.series_bound_near_diagonal_counterexample`
  in [DirichletCoeffs.lean](Papers/arxiv_2405_11084/DirichletCoeffs.lean).
* **Formalization**: Restrict $x$ to integers $m \ge 10$ (matching the proof and downstream prime
  application), proved in `Papers.arxiv_2405_11084.series_bound_near_diagonal` in
  [DirichletCoeffs.lean](Papers/arxiv_2405_11084/DirichletCoeffs.lean).

### 2. Omitted $\log^2(|y| + 2)$ term in the proof and statement of Lemma 2.3

* **Source location**: `arXiv:2405.11084v2`, Section 2.2, Proof of Lemma 2.3 (partial-summation
  estimate for $\sum_{n \le x} \Lambda(n) n^{i y} / n$) and statement of Lemma 2.3.
* **Mathematical issue**: The proof of Lemma 2.3 applies partial summation to the Banks–Sinha
  twisted von Mangoldt asymptotic and asserts the uniform bound
  $\sum_{n \le x} \Lambda(n) n^{i y} / n \ll \lvert y\rvert^{-1} + x^{-1/2}\log^2(x + \lvert y\rvert) + 1$
  for all $y \ne 0$ and $x \ge 2$, and propagates `+ 1` into Lemma 2.3. However, for fixed $y = -t$
  and $x \to \infty$, the sum converges to $-(\zeta'/\zeta)(1 + i t)$, which by Dirichlet's
  simultaneous approximation theorem takes arbitrarily large values on sequences of $t \to \infty$,
  contradicting any uniform $O(\lvert y\rvert^{-1} + 1)$ bound. Similarly, summing unamended
  Lemma 2.3 over dyadic intervals $(N/2, N]$ with $\kappa = e$ and applying Abel summation to
  $\sum_n D_{-t}(n) n^{-1 - \eta - i t} = (\zeta'/\zeta)(1 + \eta + i t)\zeta(1 + \eta)$ as
  $\eta \to 0^+$ yields a contradiction.
* **Lean 4 counterexamples**:
  - `Papers.arxiv_2405_11084.exists_twisted_vonMangoldt_div_sum_unamended_counterexample` in
    [DyadicConvolutionBound.lean](Papers/arxiv_2405_11084/DyadicConvolutionBound.lean) (counterexample to the unamended
    partial-summation estimate in the proof of Lemma 2.3).
  - `Papers.arxiv_2405_11084.dyadic_shifted_convolution_sum_unamended_counterexample` in
    [DyadicConvolutionBound.lean](Papers/arxiv_2405_11084/DyadicConvolutionBound.lean) (counterexample to unamended Lemma 2.3).
* **Formalization**: Partial summation yields the additional factor $\log^2(\lvert y\rvert + 2)$:
  $\sum_{n \le x} \Lambda(n) n^{i y} / n \ll \lvert y\rvert^{-1} + x^{-1/2}\log^2(x + \lvert y\rvert) + \log^2(\lvert y\rvert + 2)$,
  proved in `Papers.arxiv_2405_11084.exists_twisted_vonMangoldt_div_sum_bound`
  ([ShiftedConvolutionSum.lean](Papers/arxiv_2405_11084/ShiftedConvolutionSum.lean)) and propagated into
  `Papers.arxiv_2405_11084.dyadic_shifted_convolution_sum_bound`
  ([DyadicConvolutionBound.lean](Papers/arxiv_2405_11084/DyadicConvolutionBound.lean)). This minor loss leaves all
  downstream estimates unchanged because $\log^2(\lvert y\rvert + 2) = O_y(1) \le \log\log\mathbf{T}$
  for fixed $y \ne 0$ and large $\mathbf{T}$.

### 3. Omitted $(\log^2 x) / t$ term in Lemma 2.4

* **Source location**: `arXiv:2405.11084v2`, Section 2.2, Lemma 2.4.
* **Mathematical issue**: In bounding the region $S_2 = \{n \ge 2 : Y < \lvert n - X\rvert \le 2X\}$
  with $X = t / (2\pi x)$ and $Y = t^{1/2} / (2\pi x)$, the source replaces $n^{-c}$ by $X^{-c}$
  using $n \ll X$, overlooking the range $2 \le n \le X/2$ where $n$ is small and
  $\lvert t - 2\pi n x\rvert \asymp t$. For fixed $x = 10$ as $t \to \infty$, the single $n = 2$
  term decays like $t^{-1}$ whereas the stated bound $(x + t^{1/2}\log t)(\log t) / t^{c + 1/2}$
  decays like $t^{-c}\log^2 t = o(t^{-1})$ since $c = 1 + 1/\log 10 > 1$.
* **Lean 4 counterexample**: `Papers.arxiv_2405_11084.technical_oscillatory_denom_bound_counterexample`
  in [OscillatorySeriesBound.lean](Papers/arxiv_2405_11084/OscillatorySeriesBound.lean).
* **Formalization**: Including the contribution $\ll (\log^2 x) / t$ from $2 \le n \le X / 2$ yields
  $\sum_{n \ge 2} \log n / (n^c (\lvert t - 2\pi n x\rvert + t^{1/2})) \ll (\log^2 x) / t + (x + t^{1/2}\log t)(\log t) / t^{c + 1/2}$,
  proved in `Papers.arxiv_2405_11084.technical_oscillatory_denom_bound`
  ([OscillatorySeriesBound.lean](Papers/arxiv_2405_11084/OscillatorySeriesBound.lean)). Downstream in Sections 3.3–3.5
  this contributes $O((\log^2 p) \mathbf{T}^{c - 1/2}) = O(\mathbf{T}\mathscr{L}^{-\Theta + 1})$,
  which matches the error bound already stated there.

## Source & Attribution

- **Title**: *Shifting the ordinates of zeros of the Riemann zeta function*
- **Author(s)**: William D. Banks
- **Copyright**: Copyright © 2024–2025 William D. Banks (arXiv preprint 2024; *Forum Mathematicum* 2025; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11084v2 (`arXiv:2405.11084v2`, 2024); *Forum Mathematicum* (2025), DOI: https://doi.org/10.1515/forum-2024-0095
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

All modules are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_11084`, on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- Conditional results that assume the Riemann Hypothesis (`RiemannHypothesis` — Theorem 1.1, Theorem 1.2, Lemma 2.3, Lemma 2.6, and the Section 4 lower bound on $N_{0,y}(T)$ and asymptotic for $N_0(T)$) take `(hRH : RiemannHypothesis)` explicitly.
- The Section 4 Linear Independence Conjecture consequence passes `(hLIC : RiemannZeta.LinearIndependenceConjecture)` (defined in `PaperLib.NumberTheory.RiemannHypothesis.LinearIndependence`) explicitly as a hypothesis.
- Three literal statements in `arXiv:2405.11084v2` that fail as written (Lemma 2.2, Lemma 2.3 together with its intermediate partial-summation estimate, and Lemma 2.4) are documented in `## Formalization Notes`, formally refuted by unconditional counterexamples, and replaced by their proved adjusted formulations.

## Module Map

| Module | Paper Section / Result | Summary |
| --- | --- | --- |
| [DirichletCoeffs.lean](Papers/arxiv_2405_11084/DirichletCoeffs.lean) | Sec. 1.2, 2.2 (Lemma 2.2) | Shifted $D_y(n)$ coefficients and L-series identity, sharp integer-$m$ near-diagonal bound and real-$x$ counterexample |
| [OscillatorySeriesBound.lean](Papers/arxiv_2405_11084/OscillatorySeriesBound.lean) | Sec. 2.2, Lemma 2.4 | Oscillatory-denominator series bound with $(\log^2 x)/t$ correction and counterexample |
| [ConditionalZetaBounds.lean](Papers/arxiv_2405_11084/ConditionalZetaBounds.lean) | Sec. 2.2–2.3, Lemma 2.5 | Local partial fraction of $\zeta'/\zeta$, good height estimates, von Koch's $\psi(x)$ error bound under RH |
| [SelbergMellinKernel.lean](Papers/arxiv_2405_11084/SelbergMellinKernel.lean) | Sec. 2.3 (Selberg weight) | Smooth Mellin kernel and transform bounds for Selberg's $\zeta'/\zeta$ representation |
| [SelbergContourBounds.lean](Papers/arxiv_2405_11084/SelbergContourBounds.lean) | Sec. 2.3 (Selberg contour) | Truncated contour bounds for Selberg's explicit formula |
| [SelbergExplicitIdentity.lean](Papers/arxiv_2405_11084/SelbergExplicitIdentity.lean) | Sec. 2.3 (Selberg identity) | Selberg explicit representation of $(\zeta'/\zeta)(s)$ under RH |
| [LittlewoodZetaBound.lean](Papers/arxiv_2405_11084/LittlewoodZetaBound.lean) | Sec. 2.3, 3.1, Lemma 2.6 | Littlewood's conditional bound on $\lvert\zeta(\sigma + it)\rvert$ and shifted-strip estimate on $\mathscr{R}_{\mathbf{T}}$ |
| [ChiFactorAsymptotics.lean](Papers/arxiv_2405_11084/ChiFactorAsymptotics.lean) | Sec. 2.4, Lemma 2.7 | Functional equations of $\zeta$ and $\zeta'/\zeta$, Stirling expansion of $\mathcal{X}(1 - \sigma + it)$ |
| [StationaryPhaseProfiles.lean](Papers/arxiv_2405_11084/StationaryPhaseProfiles.lean) | Sec. 2.4, Lemma 2.8 (phase & weights) | First/second derivative profiles and smooth cutoff weights for Gonek's stationary-phase lemma |
| [StationaryPhaseChangeOfVars.lean](Papers/arxiv_2405_11084/StationaryPhaseChangeOfVars.lean) | Sec. 2.4, Lemma 2.8 (saddle change of vars) | Local quadratic change of variables near the stationary point $t = u$ |
| [StationaryPhaseIntegral.lean](Papers/arxiv_2405_11084/StationaryPhaseIntegral.lean) | Sec. 2.4, Lemma 2.8 | Gonek's stationary-phase oscillatory integral estimate for $m \in \{0, 1\}$ |
| [ConreyGhoshGonek.lean](Papers/arxiv_2405_11084/ConreyGhoshGonek.lean) | Sec. 2.4, Lemma 2.9 | Conrey–Ghosh–Gonek twisted $\mathcal{X}$-integral estimate for $j \in \{0, \pm 1\}$ |
| [TwistedVonMangoldtContour.lean](Papers/arxiv_2405_11084/TwistedVonMangoldtContour.lean) | Sec. 2.2 (twisted Perron contour) | Truncated Perron contour and residue evaluation for $\sum_{n \le u} \Lambda(n) n^{iy}$ under RH |
| [ShiftedConvolutionSum.lean](Papers/arxiv_2405_11084/ShiftedConvolutionSum.lean) | Sec. 2.2 (Proof of Lemma 2.3, amended) | Uniform twisted von Mangoldt asymptotic and amended reciprocal bound (`+\,\log^2(\lvert y\rvert + 2)`) |
| [DyadicConvolutionBound.lean](Papers/arxiv_2405_11084/DyadicConvolutionBound.lean) | Sec. 2.2, Lemma 2.3 | Conditional dyadic bound on $\sum_{t' < n \le t} D_y(n) n^{iy}$ and counterexamples for the unamended partial-summation step and Lemma 2.3 |
| [ContourSetup.lean](Papers/arxiv_2405_11084/ContourSetup.lean) | Sec. 3.1–3.2 (Contour setup & $I_1$) | Contour definitions, zero-free endpoint perturbation, residue theorem decomposition, and right vertical estimate $I_1$ |
| [HorizontalAndReflectedContours.lean](Papers/arxiv_2405_11084/HorizontalAndReflectedContours.lean) | Sec. 3.2 (Bounds on $I_2$, $I_4$, and $I_3$) | Horizontal contour bounds $I_2, I_4$ via Gonek's method and reflected left vertical decomposition $I_3 = J_1 + J_2 + J_3 + O(\mathbf{T}^{1/2}\mathscr{L}^{\lambda + 1})$ |
| [ReflectedJ1Bound.lean](Papers/arxiv_2405_11084/ReflectedJ1Bound.lean) | Sec. 3.3 (Bound on $J_1$) | Conditional bound on $J_1$ via CGG estimate and Lemma 2.3 |
| [ReflectedJ2J3Bounds.lean](Papers/arxiv_2405_11084/ReflectedJ2J3Bounds.lean) | Sec. 3.4–3.5 (Bounds on $J_2$ and $J_3$) | Unconditional bound on $J_2$ and asymptotic evaluation of $J_3$ |
| [MainTheorems.lean](Papers/arxiv_2405_11084/MainTheorems.lean) | Sec. 1.2, 2.1, 3.6 (Theorem 1.1, Theorem 1.2, Lemma 2.1) | Main asymptotic for shifted zeta-zero sums (`Theorem 1.2`), prime selection lemma (`Lemma 2.1`), and short-interval shifted nonvanishing theorem (`Theorem 1.1`) |
| [ConcludingRemarks.lean](Papers/arxiv_2405_11084/ConcludingRemarks.lean) | Sec. 4 (Concluding remarks) | Subexponential lower bound on $N_{0,y}(T)$ under RH, asymptotic for $N_0(T)$, countability of exceptional shifts, and equality $N_{0,y}(T) = N_0(T)$ for rational $y \ne 0$ under LIC |
