# Increasing Stability in the n-Dimensional Inverse Source Problem with Multi-Frequencies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2402.15976v1`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

## Formalization Notes

This document records three closely related scaling and normalization discrepancies encountered
while formalizing Suliang Si, *"Increasing stability in the n-dimensional inverse source problem
with multi-frequencies"* (`arXiv:2402.15976v1`, `main.tex`) under
standard Lean axioms. All three arise from omitting a homogeneity normalization when applying the
harmonic-measure two-constants estimate on a sector; each reduces identically to the printed
statement in the normalized regime ($V = 1$ or $M = 1$) and admits an exact scaling-consistent
formulation across all $V \ge 0$ and $M > 0$.

---

### 1. Lemma 3.3 (`main.tex:352-375`): Sector Two-Constants Bound for General $V > 0$

- **Printed statement (`main.tex:352-360`)**: Let $J(s)$ be analytic in
  $S = \{s \in \mathbb{C} \setminus \{0\} : -\frac{\pi}{4} < \arg s < \frac{\pi}{4}\}$ and continuous
  in $\overline{S}$ satisfying $|J(s)| \le \epsilon$ for $s \in (0, L]$, $|J(s)| \le V$ in $S$, and
  $|J(0)| = 0$. Then there exists a function $\mu(s)$ satisfying (3.11) such that
  $|J(s)| \le V \epsilon^{\mu(s)}$ for all $s \in (L, +\infty)$.
- **Note**: The classical harmonic-measure two-constants inequality yields
  $|J(s)| \le V^{1 - \mu(L, s)} \epsilon^{\mu(L, s)}$ with $\mu(L, s) \in (0, 1)$. When $V \ge 1$,
  $V^{1 - \mu(L, s)} \le V$, so $|J(s)| \le V \epsilon^{\mu(L, s)}$ holds; when $0 < V < 1$,
  however, $V < V^{1 - \mu(L, s)}$. For instance, taking $L = 1$, $V = \frac{1}{4}$,
  $\epsilon = \frac{1}{8}$, and $J(z) = \frac{z}{4(z + 1)}$ gives $J(0) = 0$, $|J(z)| \le \frac{1}{4}$
  on $\overline{S}$, and $|J(x)| \le \frac{1}{8}$ on $[0, 1]$, whereas at $s = \frac{11}{10} \in
  (1, 2^{1/4})$ any $\mu$ satisfying $\mu(s) \ge \frac{1}{2}$ gives
  $V \epsilon^{\mu(s)} \le \frac{1}{4\sqrt{8}} < \frac{11}{84} = |J(\frac{11}{10})|$.
- **Formalized resolution (`Papers/arxiv_2402_15976/AnalyticContinuation.lean`)**:
  - Counterexample: `Papers.arxiv_2402_15976.not_sector_bound_unnormalized`.
  - Sharp amended theorem: `Papers.arxiv_2402_15976.sector_two_constants_bound` (and complex
    slit-sector form `Papers.arxiv_2402_15976.sector_two_constants_bound_complex`), proving
    $\|J(s)\| \le V^{1 - \mu(L, s)} \epsilon^{\mu(L, s)}$ for all $V \ge 0$ and $\epsilon \ge 0$.
  - Normalized $V \ge 1$ specialization:
    `Papers.arxiv_2402_15976.sector_two_constants_bound_of_one_le`.

---

### 2. Lemma 3.4 (`main.tex:377-415`): Low-Frequency Continuation Homogeneity in $M$

- **Printed statement (`main.tex:377-380`)**: Let $f \in \mathcal{C}_{M, d}$. Then there exists a
  constant $C$ depending on $n$ and $R$ such that
  $|I_1(s)| \le C M^2 e^{(2 R + 1) s} \epsilon^{2 \mu(s)}$ for all $s \in (K, \infty)$.
- **Note**: In the proof (`main.tex:384-403`), Lemma 3.3 is applied to
  $J(z) = I_1(z) e^{-(2 R + 1) z}$ with sector bound $V = C M^2$ and segment bound $C \epsilon^2$.
  Substituting into $V^{1 - \mu} (C \epsilon^2)^\mu$ gives
  $C M^{2(1 - \mu)} \epsilon^{2 \mu} = C M^2 (\epsilon / M)^{2 \mu}$, which is homogeneous of degree
  $2$ under $(f, u, M, \epsilon) \mapsto (\lambda f, \lambda u, \lambda M, \lambda \epsilon)$
  ($\lambda > 0$). Without dividing $\epsilon$ by $M$, sending $\lambda \to 0^+$ for any fixed
  nonzero source forces $M^2 \epsilon^{2 \mu} = O(\lambda^{2 + 2\mu})$ while $I_1(s) = \Theta(\lambda^2)$.
- **Formalized resolution (`Papers/arxiv_2402_15976/MainTheorem.lean`,
  `Papers/arxiv_2402_15976/ScalingCounterexamples.lean`)**:
  - Genuine-carrier 3D counterexample:
    `Papers.arxiv_2402_15976.not_lowFreqIntegral_continuation_unnormalized`.
  - Sharp amended theorem: `Papers.arxiv_2402_15976.lowFreqIntegral_sector_continuation`, proving
    $I_1(s) \le C M^2 e^{(2 R + 1) s} (\epsilon / M)^{2 \mu(K, s)}$ for all $M > 0$ and $s > K$.
  - Normalized $M \ge 1$ specialization:
    `Papers.arxiv_2402_15976.lowFreqIntegral_sector_continuation_of_one_le`.

---

### 3. Theorem 2.1 (`main.tex:182-189`, `416-459`): Relative Discrepancy $|\ln(\epsilon / M)|$

- **Printed statement (`main.tex:182-189`)**: Let $f \in \mathcal{C}_{M, d}$ ($n < 4 d$, $K > 1$).
  Then there exists a constant $C > 0$ independent of $K$ and $M$ such that
  $$\|f\|_{L^2(B_R)}^2 \le C\left(\epsilon^2 +
    \frac{M^2}{\bigl(K^{2/3}|\ln \epsilon|^{1/4}\bigr)^{4 d - n}}\right).$$
- **Note**: In `main.tex:422-436`, taking logarithms of the factor $(\epsilon / M)^{2 \mu}$
  from Lemma 3.4 produces $|\ln(\epsilon / M)|$ rather than $|\ln \epsilon|$. Under rescaling
  $(f, u, M, \epsilon) \mapsto (\lambda f, \lambda u, \lambda M, \lambda \epsilon)$ ($\lambda > 0$),
  $\|f\|_{L^2}^2$, $\epsilon^2$, and $M^2$ all scale by $\lambda^2$, whereas $|\ln \epsilon|$ varies
  with $\lambda$: choosing a high-frequency radial shell mode in $\mathbb{R}^3$ with arbitrarily
  small ratio $\epsilon_1 / \|f_1\|_{L^2}$ and rescaling so $\epsilon = \lambda \epsilon_1 = e^{-N}$
  ($N \to \infty$) violates the unnormalized bound for every $C > 0$ even in the small-noise regime
  $0 < \epsilon < e^{-1}$.
- **Formalized resolution (`Papers/arxiv_2402_15976/MainTheorem.lean`,
  `Papers/arxiv_2402_15976/ScalingCounterexamples.lean`)**:
  - Genuine-carrier 3D counterexample:
    `Papers.arxiv_2402_15976.not_increasing_stability_unnormalized`.
  - Sharp amended theorem: `Papers.arxiv_2402_15976.main_theorem_increasing_stability`, proving
    $$\int_{\mathbb{R}^n} \|f(x)\|^2\,dx \le C\left(\epsilon^2 +
      \frac{M^2}{\bigl(K^{2/3}|\ln(\epsilon / M)|^{1/4}\bigr)^{4 d - n}}\right)$$
    for all $M > 0$, $K > 1$, and $\epsilon \ge 0$, with $C = \mathrm{increasingStabilityConst}\;n\;d\;R$
    depending only on $n$, $d$, and $R$.
  - Unit-norm ($M = 1$) specialization:
    `Papers.arxiv_2402_15976.main_theorem_increasing_stability_unit`.

## Source & Attribution

- **Title**: *Increasing stability in the n-dimensional inverse source problem with multi-frequencies*
- **Author(s)**: Suliang Si
- **Copyright**: Copyright © 2024 Suliang Si (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15976 (`arXiv:2402.15976v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, intermediate lemmas (Lemmas 3.1–3.4), and the main
result (Theorem 2.1) of `arXiv:2402.15976v1` in arbitrary spatial dimension $n \ge 1$ (`[NeZero n]`):

- **Source class and PDE carriers** (`Defs.lean`): complex-valued Sobolev source space
  $\mathcal{C}_{M, d}$ (`MemSourceClass`, `sourceClass`) built on the weak Sobolev space
  `TauCeti.Wkp` over `EuclideanSpace ℝ (Fin n)`, radial/outward normal derivative `radialDeriv`,
  outgoing Sommerfeld radiation condition `SatisfiesSommerfeldRadiation`, whole-space and exterior
  Helmholtz solution predicates (`IsRadiatedHelmholtzSolution`, `IsExteriorHelmholtzSolution`),
  exterior Dirichlet-to-Neumann operator `helmholtzDtN`, boundary observation functional
  `boundaryObservation`, multi-frequency discrepancy `multiFreqDiscrepancy`, angular Fourier
  transform `angularFourier`, Plancherel energy split (`plancherel_angularFourier_split`), and
  entire low-frequency integral `analyticLowFreqIntegral`.
- **Green's identity and Rellich exterior uniqueness** (`GaussGreenBall.lean`,
  `RellichIdentity.lean`, `RellichUniqueness.lean`, `ExteriorDtN.lean`): divergence theorem on balls
  and spherical shells, Green's second identity on $B_R$, spherical boundary representation of
  $\widehat{f}(\xi)$ on $\|\xi\| = k$, exterior Rellich multiplier identity (with circular-mean
  Lyapunov and Wirtinger analysis in $n = 2$), well-definedness of $\mathcal{B}_k g = \partial_\nu w$
  on $\partial B_R$, and the low-frequency discrepancy bound $I_1(s) \le C \epsilon^2$ on $[0, K]$.
- **Paley–Wiener and Sobolev Fourier estimates** (`LowFreqBounds.lean`, `HighFreqBounds.lean`):
  entire complex differentiability and exponential-type bound for $I_1(s)$ on $\mathbb{C}$
  (Lemma 3.1), and iterated weak directional integration by parts yielding the high-frequency tail
  estimate $I_2(s) \le C M^2 / s^{4 d - n}$ for $n < 4 d$ (Lemma 3.2).
- **Harmonic measure and increasing stability** (`AnalyticContinuation.lean`, `MainTheorem.lean`):
  conformal Cayley-logarithm harmonic measure on the slit sector $S \setminus [0, L]$, two-regime
  exponent lower bounds (`stabilityExponent_isStabilityExponentBound`), sharp two-constants sector
  continuation (`sector_two_constants_bound`, Lemma 3.3), low-frequency continuation onto
  $(K, +\infty)$ (`lowFreqIntegral_sector_continuation`, Lemma 3.4), and the main multi-frequency
  increasing-stability estimate (`main_theorem_increasing_stability`, Theorem 2.1) together with
  normalized specializations (`V ≥ 1`, `M ≥ 1`, and `M = 1`).
- **Explicit 3D realizations and formalization notes** (`RadialShellWave.lean`,
  `ScalingCounterexamples.lean`): smooth compactly supported radial shell sources and outgoing
  three-dimensional Helmholtz wave fields witnessing all hypotheses, together with scaling
  counterexamples for the unnormalized right-hand sides when $V < 1$ or $M \ne 1$ (see
  `## Formalization Notes`).

## Module Map

| Module | Contents | Source Reference |
| --- | --- | --- |
| `Papers/arxiv_2402_15976/Defs.lean` | Sobolev source class, Helmholtz/Sommerfeld/DtN carriers, Plancherel split | `main.tex:122-259` |
| `Papers/arxiv_2402_15976/GaussGreenBall.lean` | Ball/annulus divergence theorem, Green's second identity, boundary Fourier formula | `main.tex:193-211` |
| `Papers/arxiv_2402_15976/RellichIdentity.lean` | Far-field spherical energy decay and exterior Rellich multiplier identity | `main.tex:131-146` |
| `Papers/arxiv_2402_15976/RellichUniqueness.lean` | Exterior normal-derivative uniqueness on $\partial B_R$ for all $n \ge 1$ | `main.tex:131-146`, `205-210` |
| `Papers/arxiv_2402_15976/ExteriorDtN.lean` | DtN identification $\mathcal{B}_k u = \partial_\nu u$, spherical & $[0, K]$ Fourier bounds | `main.tex:205-249` |
| `Papers/arxiv_2402_15976/LowFreqBounds.lean` | Entire holomorphy and exponential-type growth of $I_1(s)$ (Lemma 3.1) | `main.tex:251-293` |
| `Papers/arxiv_2402_15976/HighFreqBounds.lean` | Weak Sobolev integration by parts and high-frequency tail bound (Lemma 3.2) | `main.tex:305-350` |
| `Papers/arxiv_2402_15976/AnalyticContinuation.lean` | Sector harmonic measure, exponent lower bounds, amended Lemma 3.3 | `main.tex:352-375` |
| `Papers/arxiv_2402_15976/MainTheorem.lean` | Amended Lemma 3.4, main Theorem 2.1, and $M \ge 1$ / $M = 1$ specializations | `main.tex:182-189`, `377-459` |
| `Papers/arxiv_2402_15976/RadialShellWave.lean` | Explicit 3D smooth radial shell sources, outgoing waves, high-mode decay | `main.tex:122-189` |
| `Papers/arxiv_2402_15976/ScalingCounterexamples.lean` | Scaling laws and 3D counterexamples for unnormalized Lemma 3.4 & Theorem 2.1 | `main.tex:182-189`, `377-379` |
