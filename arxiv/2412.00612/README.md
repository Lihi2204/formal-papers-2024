# Formalization of `arXiv:2412.00612`: Radially-Compressed Toeplitz Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies identified while formalizing Trevor Camper, *A Szeg\H{o} Limit Theorem for Radially-Compressed Toeplitz Operators* (`main.tex`, `arXiv:2412.00612v1`). All mathematical claims, repairs, and counterexamples below are verified in Lean 4 under standard Lean axioms.

### 1. Omitted `(N + 1)⁻¹` normalization in Corollaries 4.1 and 4.3 (`main.tex` lines 535 and 563)

- **Compiled statement**: Corollary 4.1 (`main.tex` line 535) and Corollary 4.3 (`main.tex` line 563) write
  $$\lim_{N\to\infty}\mathrm{tr}(\psi(P_N T_\sigma P_N)) = \int_0^{2\pi} \psi(\tilde\sigma(\theta))\,\frac{d\theta}{2\pi}$$
  without the normalizing factor $\frac{1}{N+1}$.
- **Discrepancy and counterexample**: Even for the constant symbol $\sigma \equiv 1$ and $\psi(x) = x$, the unnormalized trace grows linearly:
  $$\mathrm{tr}(P_N T_1 P_N) = N + 1 \to \infty \neq 1.$$
  In `Papers/arxiv_2412_00612/SpecialWeights.lean` (`erratumCor41_unnormalized_trace`) and `Papers/arxiv_2412_00612/Applications.lean` (`erratumCor43_unnormalized_trace`), we prove `Matrix.trace (bergmanWeight.compressedToeplitzMatrix (fun _ : ℂ ↦ (1 : ℝ)) N) = (N + 1 : ℂ)` and `Matrix.trace (fockWeight.compressedToeplitzMatrix (fun _ : ℂ ↦ (1 : ℝ)) N) = (N + 1 : ℂ)` for every `N : ℕ`.
- **Formalization repair**: `bergman_szego_limit` and `fock_szego_limit` in `Papers/arxiv_2412_00612/Applications.lean` include the normalizing factor `((N + 1 : ℝ)⁻¹)` matching Theorem 3.4 (`main.tex` line 472).

### 2. Closed-interval endpoints and omitted radial-limit hypothesis in Corollary 4.2 (`main.tex` lines 540–542)

- **Compiled statement**: Corollary 4.2 (`main.tex` lines 540–542) asserts for any real $\sigma \in L^\infty(\mathbb{D}, \frac{1}{\pi}dz)$ (without stating a radial-limit assumption or endpoint zero-measure condition $|\{\tilde\sigma = \alpha\}| = |\{\tilde\sigma = \beta\}| = 0$) that
  $$\lim_{N\to\infty}\frac{\#\{0\leq j\leq N : \alpha \leq \lambda_j^N(\sigma) \leq \beta\}}{N+1} = \frac{|\{\alpha \leq \tilde\sigma(\theta) \leq \beta\}|}{2\pi}.$$
- **Discrepancy and counterexample**: Even when $\sigma$ is piecewise-continuous and radial with radial limit $\tilde\sigma(\theta) \equiv \tfrac{1}{2}$, closed intervals $[\alpha, \beta]$ can fail if mass concentrates on an endpoint. Using `erratumCor42Symbol z := if ‖z‖ < 1/4 then 1 else ‖z‖^2 / 2` in `Papers/arxiv_2412_00612/SpecialWeights.lean`:
  - `hasRadialLimit_erratumCor42Symbol` proves $\tilde\sigma(\theta) \equiv \tfrac{1}{2}$, so `haarAddCircle_real_erratumCor42Symbol_Icc` gives $|\{\tfrac{1}{2} \leq \tilde\sigma(\theta) \leq \tfrac{1}{2}\}| / (2\pi) = 1$ (and likewise $|\{\tfrac{1}{2} \leq \tilde\sigma(\theta) \leq \beta\}| / (2\pi) = 1$ for any $\beta \in (\tfrac{1}{2}, 1)$);
  - `erratumCor42Symbol_offDiag` and `erratumCor42Symbol_diag_lt_half` prove that $M_N(\sigma)$ is diagonal and every eigenvalue for $j \ge 1$ satisfies $\lambda_j^N(\sigma) < \tfrac{1}{2}$; thus `erratumCor42Symbol_diag_count_le_one` directly tests the degenerate interval $[\tfrac{1}{2}, \tfrac{1}{2}]$ (giving at most $1$ eigenvalue in $[\tfrac{1}{2}, \tfrac{1}{2}]$, so the normalized count converges to $0 \neq 1$), while `erratumCor42Symbol_diag_lt_half` establishes the failure on any nondegenerate interval $[\tfrac{1}{2}, \beta]$ with $\beta \in (\tfrac{1}{2}, 1)$ (where $\inf\sigma = \tfrac{1}{32} < \tfrac{1}{2} < \beta < 1 = \sup\sigma$ and $\alpha > 0$, yet at most the $j = 0$ eigenvalue can lie in $[\tfrac{1}{2}, \beta]$, so the normalized count is at most $1/(N+1) \to 0 \neq 1$).
- **Formalization repair**: `bergman_spectralDensity_Ioo` and `bergman_spectralDensity_Icc` in `Papers/arxiv_2412_00612/Applications.lean` restore `HasRadialLimit 1 σ σtilde` and the endpoint null-measure hypotheses `(haarAddCircle (T := 2 * π)).real {θ | σtilde θ = α} = 0` and `(haarAddCircle (T := 2 * π)).real {θ | σtilde θ = β} = 0`, matching Corollary 3.5 (`main.tex` line 494).

### 3. Domain interval `[-\inf σ, \sup σ]` in Corollary 4.1 (`main.tex` line 533)

- **Compiled statement**: Corollary 4.1 (`main.tex` line 533) states $\psi : [-\inf\sigma, \sup\sigma] \to \mathbb{C}$ continuous. Whenever $\sup\sigma < -\inf\sigma$ (for instance $\sigma \equiv -2$, where $\inf\sigma = \sup\sigma = -2$ so $[-\inf\sigma, \sup\sigma] = [2, -2] = \emptyset$), continuity on $[-\inf\sigma, \sup\sigma]$ holds vacuously while continuity at $-2$ is required: `erratumCor41_negConst_eigenvalues` in `Papers/arxiv_2412_00612/Applications.lean` proves every eigenvalue of $P_N T_{-2} P_N$ equals $-2$.
- **Formalization repair**: `bergman_szego_limit` in `Papers/arxiv_2412_00612/Applications.lean` assumes `σ z ∈ Icc a b` on `‖z‖ < 1`, `σtilde θ ∈ Icc a b`, and `ContinuousOn ψ (Icc a b)`, matching Theorem 3.4 (`main.tex` line 470).

### 4. Omitted endpoint null-measure hypotheses in Corollary 4.4 (`main.tex` lines 567–571)

- **Compiled statement**: Corollary 4.4 (`main.tex` lines 567–571) states that for a real-valued bounded symbol with a radial limit and any $\alpha, \beta \in (\inf\sigma, \sup\sigma)$ with $\alpha < \beta$ and either $\alpha > 0$ or $\beta < 0$,
  $$\lim_{N\to\infty}\frac{\#\{0\leq j\leq N : \alpha < \lambda_j^N(\sigma) < \beta\}}{N+1} = \frac{|\{\alpha < \tilde\sigma(\theta) < \beta\}|}{2\pi},$$
  without assuming that the radial-limit level sets at the endpoints have measure zero.
- **Discrepancy**: Just as in Corollary 3.5 (`main.tex` line 494), the open-interval spectral density limit requires the endpoint null-measure hypotheses $|\tilde\sigma^{-1}(\{\alpha, \beta\})| = 0$ (i.e., $|\{\tilde\sigma = \alpha\}| = |\{\tilde\sigma = \beta\}| = 0$); otherwise eigenvalues can accumulate just inside $(\alpha, \beta)$ from an endpoint of positive boundary measure while $\tilde\sigma$ sits on that endpoint outside $(\alpha, \beta)$.
- **Formalization repair**: `fock_spectralDensity_Ioo` in `Papers/arxiv_2412_00612/Applications.lean` restores `(haarAddCircle (T := 2 * π)).real {θ | σtilde θ = α} = 0` and `(haarAddCircle (T := 2 * π)).real {θ | σtilde θ = β} = 0` (while dropping the unnecessary $\alpha > 0 \lor \beta < 0$ and $(\inf\sigma, \sup\sigma)$ restrictions).

### 5. Minor typographical slips handled in the formalization

- `main.tex` line 397 (proof of Proposition 3.1): writes `μ(|z|) dz / π` in an intermediate equality before simplifying to `∫_0^R \hat{\sigma}(r) dμ_n(r)`; the formalization uses the normalized measure `μ(|z|) dz / (2π)` defined in Section 1 (`main.tex` line 241).
- `main.tex` lines 553 and 557 (Section 4.2): omits the square roots in the denominators `Γ(x + m + 1)Γ(x + 1)` before taking square roots in the subsequent step; `tendsto_Gamma_momentRatio` in `Papers/arxiv_2412_00612/SpecialWeights.lean` proves the exact square-root identity matching `momentWeight`.
- `main.tex` lines 561 and 568 (Corollaries 4.3–4.4): writes `𝔻` for the planar domain `ℂ` of the Segal–Bargmann–Fock space; `fock_szego_limit` and `fock_spectralDensity_Ioo` in `Papers/arxiv_2412_00612/Applications.lean` take symbols on `ℂ`.

## Source & Attribution

- **Title**: *A Szeg\H{o} Limit Theorem for Radially-Compressed Toeplitz Operators*
- **Author(s)**: Trevor Camper
- **Source Copyright**: Copyright © 2024 Trevor Camper (retained under CC BY 4.0).
- **Formalization Copyright**: Copyright © 2026 The Formal Papers contributors (Apache-2.0).
- **Source**: https://arxiv.org/abs/2412.00612 (`arXiv:2412.00612v1`); arXiv math.FA (2024, submitted 2024-11-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all 16 compiled definitions, lemmas, propositions, theorems, corollaries, and the Section 4.1 radial argument equidistribution example in `main.tex` (`arXiv:2412.00612v1`) inside `namespace Papers.arxiv_2412_00612`, verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`.

Where compiled statements in the preprint omit normalizing factors, invert domain endpoints, or state unguarded spectral density bounds, amended statements and compiling genuine-carrier counterexamples are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2412_00612.lean`: Root re-export module for `Papers.arxiv_2412_00612`.
- `Papers/arxiv_2412_00612/RadialMeasures.lean`: Section 1–2 radial moment weights (`RadialMomentWeight`), boundary-escaping probability measures (`radialProbMeasure`, Proposition 2.2), weak and Cesàro boundary convergence (Lemmas 2.3–2.4), and `HasRadialLimit` (Definition 2.5).
- `Papers/arxiv_2412_00612/ToeplitzCompression.lean`: Planar radial measure `diskMeasure`, orthonormal monomials `monomialLp`, weighted Bergman subspace `weightedBergmanSpace`, Toeplitz operators (`toeplitzOp`, Definition 1.1), radial compressions (`compressedToeplitzOp`, `compressedToeplitzMatrix`, Definition 1.2), and the Averaging Theorem (Proposition 3.1).
- `Papers/arxiv_2412_00612/TraceBounds.lean`: Self-adjointness and eigenvalue enclosures for `compressedToeplitzMatrix`, complex continuous functional calculus `hermitianMatrixCfc` and spectral supremum trace bound (Lemma 3.3), and the Janssen–Zelditch monomial trace difference estimate (Lemma 3.2).
- `Papers/arxiv_2412_00612/AngularTraceLimit.lean`: Angular extension `radialExtend`, matrix factorization `compressedToeplitzMatrix_radialExtend_apply`, and Bourget–McMillen density-1 monomial trace limit via Fejér summation.
- `Papers/arxiv_2412_00612/SpecialWeights.lean`: Bergman (`bergmanWeight`) and Segal–Bargmann–Fock (`fockWeight`) radial moment weights, DLMF 5.11.12 Gamma moment-ratio asymptotics, `radialArgSymbol`, and compiling Section 4 counterexamples.
- `Papers/arxiv_2412_00612/SzegoLimit.lean`: Main Szegő limit theorem (`Theorem 3.4`) via polynomial approximation on `[a, b]` and the spectral density / Weyl law (`Corollary 3.5`).
- `Papers/arxiv_2412_00612/Applications.lean`: Section 4.1 Bergman applications (Corollaries 4.1–4.2 and radial argument equidistribution) and Section 4.2 Fock applications (Corollaries 4.3–4.4), together with joint non-vacuity instantiations.
- `## Formalization Notes`: Compiled statement discrepancies and repaired Lean signatures.
