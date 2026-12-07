# First-Order Planar Autoregressive Model (`arXiv:2402.01563v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergiy Shklyar, *"First-order planar autoregressive model"*,
`arXiv:2402.01563v1`.

## Formalization Notes

Formalization notes for Sergiy Shklyar, *"First-order planar autoregressive model"*,
`arXiv:2402.01563v1` (https://arxiv.org/abs/2402.01563; DOI:
https://doi.org/10.15559/24-VMSTA263). Each item below records a compiled statement or display in
`main.tex` whose literal wording requires a boundary hypothesis or
typographical sign/exponent adjustment, together with a Lean counterexample to the literal wording
under the paper's standing assumptions and the amended theorem proved under standard Lean axioms.

---

### 1. Section 2.1, Lemma 1 (`\label{lemma:denominator}`, `main.tex` lines 294–308): Zero-Locus Cardinality on Degenerate $D = 0$ Planes

- **Source statement (`arXiv:2402.01563v1`, `main.tex` lines 305–307)**:
  For $D = (1 - a - b - c)(1 - a + b + c)(1 + a - b + c)(1 + a + b - c)$ and
  $g(\nu_1, \nu_2) = \lvert 1 - a e^{2\pi \mathrm{i}\nu_1} - b e^{2\pi \mathrm{i}\nu_2} - c e^{2\pi \mathrm{i}(\nu_1 + \nu_2)} \rvert^2$
  on $(-1/2, 1/2]^2$, Lemma 1 states both that $g$ attains zero if and only if $D \le 0$, and that
  $g$ "can attain zero not more than at $2$ points on the half-open box $(-\frac{1}{2}, \frac{1}{2}]^2$."
- **Formalization note**:
  The first assertion ($g$ vanishes somewhere on $(-1/2, 1/2]^2$ iff $D \le 0$) holds for all real
  $(a, b, c)$ (`exists_mem_planarFreqBox_planarDenom_eq_zero_iff`). On the boundary $D = 0$, when
  at least two of the four linear factors $f_1, f_2, f_3, f_4$ vanish simultaneously, the
  characteristic equation degenerates along a coordinate line in $(-1/2, 1/2]^2$: for example, at
  $(a, b, c) = (1, 0, 0)$ we have $D = 0 \le 0$ and $g(0, \nu_2) = 0$ for every
  $\nu_2 \in (-1/2, 1/2]$, so the zero locus in $(-1/2, 1/2]^2$ is infinite. Note that in
  Proposition 1 (`main.tex` lines 403–449), the two-dimensional Lebesgue nullity of the zero locus
  (`volume_planarFreqBox_inter_planarDenom_eq_zero`) and the divergence
  $\iint_{(-1/2, 1/2]^2} g(\nu_1, \nu_2)^{-1} \, d\nu_1 \, d\nu_2 = \infty$ for all $D \le 0$
  (`lintegral_inv_planarDenom_eq_top_of_planarDiscriminant_nonpos`) remain valid unconditionally.
- **Lean counterexample and sharp characterization (`Papers/arxiv_2402_01563/Denominator.lean`)**:
  - Counterexample: `Papers.arxiv_2402_01563.infinite_planarDenom_zero_locus_counterexample`
    proves `planarDiscriminant 1 0 0 ≤ 0 ∧ {ν ∈ planarFreqBox | planarDenom 1 0 0 ν = 0}.Infinite`.
  - Sharp characterization:
    `Papers.arxiv_2402_01563.exists_finset_card_le_two_planarDenom_eq_zero_iff` proves that the
    zero locus of $g$ in $(-1/2, 1/2]^2$ has cardinality at most $2$ if and only if at most one of
    $f_1, f_2, f_3, f_4$ vanishes (see `not_degenerate_planarFactors_iff_at_most_one_zero`), and
    `Papers.arxiv_2402_01563.exists_finset_card_le_two_planarDenom_eq_zero_of_planarDiscriminant_ne_zero`
    specializes this to all $(a, b, c)$ with $D \ne 0$.

---

### 2. Section 4.2, Proposition 7 (`\label{prop:gh1h2_ads}`, `main.tex` lines 1159–1172): Signed Factors $\alpha^{|h_1|} \beta^{|h_2|}$ vs. $\lvert\alpha\rvert^{|h_1|} \lvert\beta\rvert^{|h_2|}$

- **Source statement (`arXiv:2402.01563v1`, `main.tex` lines 1163–1165)**:
  Under $f_1, f_2, f_3, f_4 > 0$, equation (24) is printed as
  $$\gamma_X(h_1, h_2) = \frac{\lvert\alpha\rvert^{\lvert h_1\rvert} \lvert\beta\rvert^{\lvert h_2\rvert} \sigma_\epsilon^2}{\sqrt{D}} \qquad \text{if } h_1 h_2 \le 0.$$
- **Formalization note**:
  The absolute-value bars around $\alpha$ and $\beta$ in equation (24) are a typographical
  addition; the proof of Proposition 7 (`main.tex` lines 1201–1207), the axial formulas (12) and
  (14), the corollary identity (25) (`\label{eq:g1-1}`,
  $\gamma_X(1, -1)\gamma_X(0, 0) = \gamma_X(1, 0)\gamma_X(0, 1)$), and downstream applications in
  Section 5.2 all use the signed powers
  $\alpha^{\lvert h_1\rvert} \beta^{\lvert h_2\rvert} \sigma_\epsilon^2 / \sqrt{D}$. Whenever
  $\alpha$ and $\beta$ have opposite signs and $(h_1, h_2) = (1, -1)$ (for instance at causal
  parameters $(a, b, c, \sigma_\epsilon^2) = (-1/2, 1/4, 0, 1)$, where $f_1, f_2, f_3, f_4 > 0$,
  $\alpha < 0$, and $\beta > 0$), $\gamma_X(1, -1) < 0$ whereas
  $\lvert\alpha\rvert \lvert\beta\rvert \sigma_\epsilon^2 / \sqrt{D} > 0$.
- **Lean counterexample and amended theorem (`Papers/arxiv_2402_01563/CausalAutocovariance.lean`)**:
  - Counterexample: `Papers.arxiv_2402_01563.planarAutocov_unsigned_erratum_counterexample`
    constructs a stationary centered Gaussian planar AR(1) field $X$ and white noise $\epsilon$ at
    $(a, b, c, \sigma_\epsilon^2) = (-1/2, 1/4, 0, 1)$ satisfying $f_1, f_2, f_3, f_4 > 0$ and
    $1 \cdot (-1) \le 0$ for which
    $\gamma_X(1, -1) \ne \lvert\alpha\rvert^{\lvert 1\rvert} \lvert\beta\rvert^{\lvert -1\rvert} / \sqrt{D}$.
  - Amended theorem: `Papers.arxiv_2402_01563.planarAutocov_eq_mul_pow_of_mul_nonpos` proves
    $\gamma_X(h_1, h_2) = \alpha^{\lvert h_1\rvert} \beta^{\lvert h_2\rvert} \sigma_\epsilon^2 / \sqrt{D}$
    for all $(h_1, h_2) \in \mathbb{Z}^2$ with $h_1 h_2 \le 0$.

---

### 3. Section 6.2, Dual Innovation Series (`main.tex` lines 2199–2202): Omitted Geometric Factor $\theta^k$

- **Source display (`arXiv:2402.01563v1`, `main.tex` lines 2200–2201)**:
  In the counterexample to Tjøstheim (`0 < |\theta| < 1`), the expansion of
  $\tilde\epsilon_{i, j} = X_{i, j-1} - \theta X_{i-1, j}$ in terms of $\epsilon$ is printed as
  $$\tilde\epsilon_{i, j} = -\theta \epsilon_{i, j} + (1 - \theta^2) \sum_{k=0}^\infty \epsilon_{i+k+1, j-k-1}.$$
- **Formalization note**:
  Substituting $X_{i, j-1} = \sum_{k=0}^\infty \theta^k \epsilon_{i+k+1, j-1-k}$ and
  $X_{i-1, j} = \epsilon_{i, j} + \sum_{k=0}^\infty \theta^{k+1} \epsilon_{i+k+1, j-1-k}$ yields
  the geometric weight $\theta^k$ inside the sum,
  $$\tilde\epsilon_{i, j} = -\theta \epsilon_{i, j} + (1 - \theta^2) \sum_{k=0}^\infty \theta^k \epsilon_{i+k+1, j-k-1},$$
  which the paper itself immediately uses in line 2228 to evaluate the cross-covariance
  $\mathsf{E}\tilde\epsilon_{i, s} \epsilon_{r, j} = \theta^{r - i - 1}(1 - \theta^2)$ for
  $r - i = s - j > 0$. Without the factor $\theta^k$, the constant weights $(1 - \theta^2)$ fail
  square-summability and the partial sums diverge in $L^2(P)$ for every $\lvert\theta\rvert < 1$.
- **Lean counterexample and amended theorem (`Papers/arxiv_2402_01563/TjostheimCounterexample.lean`)**:
  - Counterexample:
    `Papers.arxiv_2402_01563.tjostheimDualNoise_unweighted_erratum_counterexample` proves on a
    canonical i.i.d. $\mathcal{N}(0, 1)$ planar white-noise space that for every
    $\lvert\theta\rvert < 1$, the unweighted coefficients fail square-summability, the $L^2(P)$
    mean-square error of the $N$-term unweighted partial sum diverges to $+\infty$ as
    $N \to \infty$, and at lag $(i + 2, j - 2)$ ($k = 1$)
    $\mathrm{Cov}(\tilde\epsilon_{i, j}, \epsilon_{i+2, j-2}) = \theta(1 - \theta^2) \ne 1 - \theta^2$.
  - Amended theorem: `Papers.arxiv_2402_01563.tjostheimDualNoise_eq_tsum_ae` (and $L^2$ version
    `toLp_tjostheimDualNoise_eq_tsum`) proves
    $\tilde\epsilon_{i, j} = -\theta \epsilon_{i, j} + (1 - \theta^2) \sum_{k=0}^\infty \theta^k \epsilon_{i+k+1, j-k-1}$
    almost surely.

## Source & Attribution

- **Title**: *First-order planar autoregressive model*
- **Author(s)**: Sergiy Shklyar
- **Copyright**: Copyright © 2024 Sergiy Shklyar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01563 (`arXiv:2402.01563v1`); DOI: https://doi.org/10.15559/24-VMSTA263; *Modern Stochastics: Theory and Applications* 2025, Vol. 12, No. 1, 83–121
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, corollaries, remarks, benchmark tables, and proofs from
Sections 1–8 of `arXiv:2402.01563v1` are formalized inside `namespace Papers.arxiv_2402_01563`
and exported via `Papers/arxiv_2402_01563.lean`. Every declaration is verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms
and zero conditional conjecture or preprint hypotheses.

Three minor statement/typographical discrepancies in `arXiv:2402.01563v1` (degenerate $D = 0$
coordinate-line zeros in Lemma 1, absolute-value bars on $\alpha$ and $\beta$ in Proposition 7, and
an omitted $\theta^k$ factor in a Section 6.2 display) are documented in `## Formalization Notes`
alongside compiling counterexamples and sharp amended statements.

## Module Map

| Module | Paper Section(s) | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_01563/Defs.lean` | Sections 1, 2.1, 3.1, 4.1, 6.1 | Coefficient factors $f_1, \ldots, f_4$, discriminant $D$, characteristic polynomial $g_1$, denominator $g$, spectral density, axial decay ratios $\alpha, \beta$, Fourier and causal transfer coefficients, and $L^2(\Omega, P)$ random field predicates (`IsPlanarStationary`, `IsPlanarWhiteNoise`, `IsPlanarARSol`, `HasPlanarSpectralDensity`, `IsPlanarCausal`, `IsPlanarPurelyNondeterministic`). |
| `Papers/arxiv_2402_01563/Denominator.lean` | Section 2.1 (Lemma 1) | Vanishing of $g(\nu_1, \nu_2)$ on $(-1/2, 1/2]^2$ iff $D \le 0$, strict positivity when $D > 0$, $(1, 0, 0)$ infinite zero-locus counterexample, and necessary and sufficient condition for at most $2$ zeros on $(-1/2, 1/2]^2$. |
| `Papers/arxiv_2402_01563/SpectralMeasure.lean` | Section 2.1 | Spatial shift operators $L_x, L_y$, positive definiteness of $\gamma_X$, Bochner spectral measure and Fourier–Stieltjes uniqueness on $(-1/2, 1/2]^2$, and Radon–Nikodym relation $d\lambda_\epsilon = g \, d\lambda_X$. |
| `Papers/arxiv_2402_01563/Existence.lean` | Sections 2.2–2.3 (Propositions 1–2, Remark 1, Corollary 1) | Lebesgue nullity of the zero locus of $g$, divergence of $\iint g^{-1}$ for $D \le 0$, existence iff $D > 0$ on both a constructed jointly Gaussian probability space and a given white-noise space, zero-mean centering, spectral density $\sigma^2 / g$, and two-sided moving-average solution `planarMovingAverageSol`. |
| `Papers/arxiv_2402_01563/Autocovariance.lean` | Sections 3.1–3.2 (Lemma 2) | Spectral integral formulas, axial autocovariances $\gamma_X(0, h_2)$ and $\gamma_X(h_1, 0)$, stationary variance $\sigma^2 / \sqrt{D}$, strict lag-1 bounds $\lvert\gamma_X(1, 0)\rvert, \lvert\gamma_X(0, 1)\rvert < \gamma_X(0, 0)$, and the four-regime Yule–Walker recurrence. |
| `Papers/arxiv_2402_01563/Uniqueness.lean` | Section 3.3 (Proposition 3) | Cross-covariance identity $\mathrm{Cov}(\epsilon_{0,0}, X_{k,l}) = \sigma^2 \psi_{k,l}$, white-noise Hilbert-space orthogonal projector $P_1$, shift commutation, and almost-sure uniqueness of the stationary AR(1) solution. |
| `Papers/arxiv_2402_01563/Causality.lean` | Section 4.1 (Definition 1, Proposition 4) | Wide-sense stationarity of causal fields, necessity and sufficiency of $f_1, f_2, f_3, f_4 > 0$ for quarter-plane causality, and uniqueness of the binomial impulse-response coefficients `planarCausalCoeff`. |
| `Papers/arxiv_2402_01563/CausalAutocovariance.lean` | Section 4.2 (Propositions 5–7) | Causal Yule–Walker equations at $(0, 0)$ and $\max(h_1, h_2) > 0$, joint stationarity and cross-covariance of $(X, \epsilon)$, signed multiplicative autocovariance $\gamma_X(h_1, h_2) = \alpha^{\lvert h_1\rvert}\beta^{\lvert h_2\rvert}\sigma^2/\sqrt{D}$ for $h_1 h_2 \le 0$, unsigned counterexample, and $\gamma_X(1, -1)\gamma_X(0, 0) = \gamma_X(1, 0)\gamma_X(0, 1)$. |
| `Papers/arxiv_2402_01563/Stability.lean` | Section 4.3 (Lemma 3, Remark 2, Proposition 8) | Unconditional and Fourier proofs of the 2D impulse-response recurrence, absolute summability of transfer and causal coefficients, explicit solution `planarQuadrantSol` of the quadrant recurrence with axial boundary values, and bounded-input bounded-output stability. |
| `Papers/arxiv_2402_01563/SpecialCases.lean` | Section 5.1 (Propositions 9–11, Table 1) | Coordinate evenness of $\gamma_X$ iff $a b + c = 0$, separable symmetric case $c = -a b$, transect case $a = -b c$, and verification of all 42 autocovariance entries in Table 1 for $(-0.1, 0.5, 0.2, 0.72)$. |
| `Papers/arxiv_2402_01563/ParameterSymmetry.lean` | Section 5.2 (Definition 2, Lemma 4, Tables 2–4) | Semiparametric parameter identifiability `IsIdentifiableParam`, stationary parameter set $\Theta$, lattice-reflection operators $T_1, \ldots, T_4$, symmetric four-element family, seven-sign classification, and unique causal reflection reparameterization. |
| `Papers/arxiv_2402_01563/Nonidentifiability.lean` | Section 5.2 (Lemma 5, Proposition 12, Corollary 2, Proposition 13) | Causal parameter recovery from $\gamma_X(0,0), \gamma_X(1,0), \gamma_X(0,1), \gamma_X(1,1)$, necessary condition for equal autocovariances, partition of $\Theta$ into classes of size $1, 2, 4$, Gaussian model non-identifiability vs. causal identifiability, and the three-case autocovariance separability dichotomy. |
| `Papers/arxiv_2402_01563/PureNondeterminism.lean` | Section 6.1 (Definition 3, Proposition 14) | Axial closed-span innovation intersections, pure nondeterminism under $1 + c^2 > a^2 + b^2$ via direct and dual causal white-noise innovations, and causal/non-causal Gaussian witnesses. |
| `Papers/arxiv_2402_01563/TjostheimField.lean` | Section 6.2 | Diagonal AR(1) field $X_{i-1, j} = \theta X_{i, j-1} + \epsilon_{i, j}$ for $\lvert\theta\rvert < 1$, continuous positive spectral density, Gaussianity, and mutual independence of anti-diagonal 1D AR(1) slices. |
| `Papers/arxiv_2402_01563/TjostheimCounterexample.lean` | Section 6.2 | Dual unit-variance white noise $\tilde\epsilon_{i, j} = X_{i, j-1} - \theta X_{i-1, j}$, unweighted-series counterexample, triviality of $\overline{\mathrm{span}}_s \tilde\epsilon_{i,s} \cap \overline{\mathrm{span}}_r \epsilon_{r,j}$, and failure of pure nondeterminism for $0 < \lvert\theta\rvert < 1$. |
| `Papers/arxiv_2402_01563/AppendixProbability.lean` | Sections 8.1–8.2 (Lemma 6, Propositions 15–16, Remarks 3–4) | Stationary centered Gaussian field with prescribed even spectral density, and unconditional $L^2$, $L^1$, in-probability, and almost-sure convergence of planar double series. |
| `Papers/arxiv_2402_01563/AppendixFourier.lean` | Section 8.2 (Lemma 7) | Absolute summability of two-dimensional Fourier coefficients of $1$-biperiodic functions with continuous first and mixed partial derivatives. |
| `Papers/arxiv_2402_01563/AppendixIntegration.lean` | Section 8.3 (Lemmas 8–10) | Trigonometric rational integrals, Poisson–Fourier cosine/exponential integrals, and unit-circle rational and higher-pole binomial Fourier integrals. |
