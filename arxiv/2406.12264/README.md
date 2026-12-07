# Projection Methods for Operator Learning and Universal Approximation (`arXiv:2406.12264v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emanuele Zappala, *Projection Methods for Operator Learning and Universal
Approximation* (`arXiv:2406.12264v5`, `Projection_operator_arXiv_v5.tex`).

## Formalization Notes

Notes on statement clarifications and sharpness boundaries observed while formalizing Emanuele
Zappala, *Projection Methods for Operator Learning and Universal Approximation* (`arXiv:2406.12264v5`,
`Projection_operator_arXiv_v5.tex`).

### 1. Section 5: Galerkin Fixed-Point Convergence (lines 473–513)

Applies to:
- **Hypothesis 5.1**
- **Theorem 5.3**

#### Compiled Statement

In `arXiv:2406.12264v5` (`Section 5`, lines 473–509), Hypothesis 5.1 assumes:
1. $T : L^p_\mu(S) \to L^p_\mu(S)$ is completely continuous;
2. the topological index of $T + f$ is nonzero, in the sense that $\deg(\mathbb{1} - f - T, U, 0) \neq 0$
   in some open neighborhood $U$ of zero where $x = f + T(x)$ admits a unique solution;
3. $T$ is Fréchet differentiable;
4. $1$ is not an eigenvalue of the Fréchet derivative of $T$ at $0$.

Theorem 5.3 then states that under assumptions (1)–(2) of Hypothesis 5.1, *for any choice of $n$
(large enough)*, the projected equation $T_n(x_n) + f_n = x_n$ admits a unique solution $x^*_n$,
and $x^*_n \to x^*$ where $x^*$ is a solution to $T(x) + f = x$. Under the additional conditions
(3)–(4) of Hypothesis 5.1, Theorem 5.3 states the convergence rate
$(1 + \varepsilon_n)\|P_n x^* - x^*\|$ with $\varepsilon_n \to 0$.

#### Clarifications and Counterexamples

As stated in `arXiv:2406.12264v5`, four mathematical subtleties arise:
1. **Uniqueness under (1)–(2) alone**: Under Hypothesis 5.1 (1)–(2) (`PaperGalerkinDegHypothesis`)
   without linearization assumptions (3)–(4), topological degree invariance guarantees *existence* of
   projected fixed points $x_n$ converging to $x^*$ (for $n \ge N$, formalized in
   `Papers.arxiv_2406_12264.exists_galerkinFixedPoint_and_tendsto_of_degHypothesis`), but **not**
   uniqueness of $x_n$ in $U$ even for arbitrarily large $n$. In
   `Papers.arxiv_2406_12264.exists_degHypothesis_nonUnique_galerkinFixedPoint`
   (`Papers/arxiv_2406_12264/GalerkinDegSharpness.lean`), we exhibit a rank-2 operator $T$ on
   $L^2(\mathbb{N}, \mathrm{count})$ with $f = 0$ and $U = B(0, 1)$ satisfying
   `PaperGalerkinDegHypothesis` (unique exact fixed point $0$ and Leray–Schauder index $1 \neq 0$),
   yet for every $n \in \mathbb{N}$ the self-adjoint orthogonal projection admits both $0$ and a
   nonzero fixed point $x_n \in B(0, 1)$.
2. **Basepoint of non-resonance**: Krasnosel'skii's Galerkin convergence theorem (1964, Ch. III §3,
   Theorem 3.1) linearizes $T$ at the target fixed point $x^*$
   ($1 \notin \mathrm{spec}(DT(x^*))$) rather than at $0$, and yields existence and uniqueness in a
   closed neighborhood of $x^*$ for all sufficiently large $n \ge N$. In
   `Papers.arxiv_2406_12264.exists_paperGalerkinHypothesis_resonance_at_fixedPoint_rate_fails`
   (`Papers/arxiv_2406_12264/GalerkinBasepointCounterexample.lean`), we exhibit a smooth (`C^∞`),
   rank-1 operator on $L^2([-1, 1])$ with `legendreGalerkinScheme` (self-adjoint orthogonal
   projections) satisfying all seven clauses of `PaperGalerkinHypothesis` on $B(0, 4)$ (with
   $1 \notin \mathrm{spec}(DT(0))$), yet $1 \in \mathrm{spec}(DT(x^*))$ causes the unique
   projected solutions $x_n \to x^*$ to satisfy $\|x_n - x^*\| \ge \|x^* - P_n x^*\|^{2/3}$,
   violating both $C \|x^* - P_n x^*\|$ and $(1 + \varepsilon_n) \|x^* - P_n x^*\|$ bounds.
3. **Sharpness of "large enough $n$" at $n = 0$**: Consistent with the explicit qualifier
   *"for any choice of $n$ (large enough)"* in `Theorem 5.3`, small $n$ can fail because Hypothesis
   5.1 evaluates $DT$ at $0$ and does not constrain small $n$. In
   `Papers.arxiv_2406_12264.not_forall_n_exists_galerkinFixedPoint_counterexample`
   (`Papers/arxiv_2406_12264/GalerkinApplications.lean`), we take $H = L^2([-1, 1])$ with
   `legendreGalerkinScheme`, $T_0(u) = (\langle e_0, u \rangle + \langle e_1, u \rangle) e_0 +
   \langle e_0, u \rangle e_1$, and $f_0 = e_0$. All four clauses of `PaperGalerkinHypothesis` hold
   on $B(0, 4)$ (with index $-1 \neq 0$ and unique exact fixed point $x^* = -e_0 - e_1$), yet the
   $n = 0$ equation has no solution while every $n \ge 1$ succeeds (`exists_counterexampleGalerkinOp_fixedPoint_of_one_le`).
4. **Role of orthogonal projections in the $(1 + \varepsilon_n)$ rate**: In general Banach spaces,
   local linearization yields the quasi-optimal bound $\|x_n - x^*\| \le C \|x^* - P_n x^*\|$
   (`existsUnique_galerkinFixedPoint_nhds_and_tendsto`). The sharp factor $(1 + \varepsilon_n)$
   with $\varepsilon_n \to 0$ requires Hilbert self-adjoint orthogonal projections (`‖P_n‖ = 1`,
   `existsUnique_galerkinFixedPoint_hilbert_one_add_eps`). For uniformly bounded non-self-adjoint
   projections (`bound = 2`) on $L^2(\mathbb{N}, \mathrm{count})$,
   `Papers.arxiv_2406_12264.exists_nonSelfAdjoint_galerkin_rate_gt_six`
   (`Papers/arxiv_2406_12264/GalerkinSharpness.lean`) constructs a rank-1 linear operator satisfying
   `LocalGalerkinHypothesis` where $6 \|x^* - P_n x^*\| < \|x_n - x^*\|$ for every $n \in \mathbb{N}$.

#### Formalization

- **Degree-only Part 1**: `Papers.arxiv_2406_12264.exists_galerkinFixedPoint_and_tendsto_of_degHypothesis`
  (`Papers/arxiv_2406_12264/GalerkinConvergence.lean`) establishes eventual existence and convergence
  $x_n \to x^*$ under `PaperGalerkinDegHypothesis`.
- **Banach quasi-optimal Part 2**: `Papers.arxiv_2406_12264.existsUnique_galerkinFixedPoint_nhds_and_tendsto`
  (`Papers/arxiv_2406_12264/GalerkinConvergence.lean`) establishes local existence, uniqueness in
  $\overline{B}(x^*, r)$, and $\|x_n - x^*\| \le C \|x^* - P_n x^*\|$ under `LocalGalerkinHypothesis`.
- **Hilbert $(1 + \varepsilon_n)$ Part 2**: `Papers.arxiv_2406_12264.existsUnique_galerkinFixedPoint_hilbert_one_add_eps`
  (`Papers/arxiv_2406_12264/GalerkinConvergence.lean`) proves the $(1 + \varepsilon_n)$ rate for
  self-adjoint Hilbert Galerkin projections (`∀ n, IsSelfAdjoint (S.proj n)`).

### 2. Section 4, Hypothesis 4.1 (line 429)

In `arXiv:2406.12264v5` (`Section 4`, line 429), the three-term multivariate polynomial vector
recurrence is printed as
$$\vec{xp_i} = A_i \vec{p}_i + B_i \vec{p}_i + C_i \vec{p}_{i-1},$$
which is a typographical index slip for $A_i \vec{p}_{i+1}$ in the leading degree-$(i+1)$ term
(matching $\mathrm{rank}(A_k) = r_n^{k+1}$ in line 425 and Kowalski 1982). In
`Papers.arxiv_2406_12264.KowalskiHypothesis` (`Papers/arxiv_2406_12264/KowalskiFavard.lean`), the
leading block sum runs over `Fin (rDim (k + 1))` against `pVec (k + 1)`, from which the Favard
linear functional (`kowalskiFunctional`), strict positivity (`kowalskiFunctional_sq_pos`), and
orthonormal polynomial basis (`exists_orthonormalPolySeq_of_kowalski`) are proved directly.

### 3. Section 4: Kowalski's Criterion and `L²` Universal Approximation (lines 440–458)

Applies to:
- **Lemma 4.2**
- **Theorem 4.3**

`KowalskiHypothesis` alone implies block-orthogonality across total degrees and yields a
block-diagonalized `ρ`-orthonormal polynomial basis `pSeq'` (`kowalski_riesz_density_L2_block`
in `Papers/arxiv_2406_12264/HilbertProjection.lean`). For the original sequence `pSeq` itself to
satisfy scalar orthogonality `ℒ(p_i p_k) = δ_{ik} m_k` (`IsOrthogonalPolySeq`), each total-degree
moment block must be diagonal (`KowalskiBlockDiag`), which holds automatically in dimension `d = 1`
(`kowalski_riesz_density_L2_dimOne`, `l2NeuralProjectionUniversal_dimOne`) and is passed
explicitly in arbitrary dimension `d` (`kowalski_riesz_density_L2`, `l2NeuralProjectionUniversal`).
In `Papers.arxiv_2406_12264.exists_dimTwo_kowalskiHypothesis_not_blockDiag_and_not_riesz_orth`
(`Papers/arxiv_2406_12264/KowalskiCounterexample.lean`), we exhibit a `d = 2` polynomial basis
on `hypercubeSet 2` (using `{X₀, X₀ + X₁}` at degree `1` and tensor-Legendre polynomials at all
other degrees) satisfying the unweakened `KowalskiHypothesis` and all `Lemma 4.2` expansion
hypotheses, yet failing `KowalskiBlockDiag` and admitting no `L²` density `ρ` with nonzero `(m k)`
such that `∫ ρ * (p_i * p_k) = δ_{ik} m_k`.

## Source & Attribution

- **Title**: *Projection Methods for Operator Learning and Universal Approximation*
- **Author(s)**: Emanuele Zappala
- **Copyright**: Copyright © 2026 Emanuele Zappala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12264 (`arXiv:2406.12264v5`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, constructions, intermediate lemmas, propositions, theorems, and
corollaries in Sections 2–5 of `arXiv:2406.12264v5` are formalized in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2**: `ε`-separated open ball covers of compact sets,
  interpolating Leray–Schauder projections fixing net centers, locally Lipschitz partition-of-unity
  approximation on open neighborhoods, universal approximation for continuous nonlinear operators
  between general real normed/Banach spaces (`Theorem 2.1`, `Theorem 2.2`, `Corollary 2.3`), and an
  infinite-dimensional `ℓ²(ℕ, ℝ)` witness for a non-uniformly-continuous operator.
- **Section 3**: multivariate Stone–Weierstrass density in `Lᵖ_μ(S)`
  (`1 ≤ p < ∞`), continuous linear extension of `‖·‖_p`-bounded functionals on multivariate
  polynomials, Riesz representation weight densities in `L^q_μ(S)` (`1/p + 1/q = 1`), orthogonal
  polynomial sequences, exact and learned polynomial projections, `NeuralProjectionOperator`
  (`Definition 3.1`), the uniform boundedness criterion, and universal operator approximation in
  `Lᵖ_μ(S)` (`Theorem 3.2`).
- **Section 4**: closed hypercubes `[-1, 1]^d`, Kowalski's algebraic
  three-term vector recurrence criterion (`Hypothesis 4.1`), multivariate Favard functional and
  orthonormalization (`KowalskiFavard.lean`), `L²` Riesz representation (`Lemma 4.2`), Hilbert-space
  universal operator approximation (`Theorem 4.3`), the complete orthonormal polynomial corollary
  (`ρ = 1`), and a concrete `d = 1` Legendre polynomial witness on `L²([-1, 1])`.
- **Section 5**: operator equations `T(x) + f = x` and projected
  Galerkin equations `P_n T(x_n) + P_n f = x_n`, compactness of the Fréchet derivative of a
  completely continuous operator, Fredholm invertibility of `I - L`, uniform operator-norm
  convergence `‖L - P_n L‖ → 0`, degree-only Galerkin existence and convergence (`Theorem 5.3`,
  Part 1), local Krasnosel'skii–Galerkin uniqueness, quasi-optimal Banach convergence, and Hilbert
  `(1 + ε_n)` convergence (`Theorem 5.3`, Part 2), a nonlinear Hammerstein witness (`Remark 5.2`),
  instantiations for complete Hilbert orthonormal sequences and summable polynomial norm ratios, and
  `L²(ℕ, count)` / `L²([-1, 1])` sharpness counterexamples (see `## Formalization Notes`).

Section 1 (`Table 1` comparing neural operator architectures) and Section 6 (`Conclusions and Future
Perspectives`) contain expository commentary and algorithmic outlook rather than formal mathematical
theorems.

## Module Map

- `Papers/arxiv_2406_12264.lean`: root module importing all formalization components.
- `Papers/arxiv_2406_12264/VectorNeuralNetwork.lean`: rectangular Euclidean realizations of
  feedforward neural networks and the multi-output Cybenko universal approximation theorem on
  compact subsets of `EuclideanSpace ℝ (Fin d)`.
- `Papers/arxiv_2406_12264/LeraySchauder.lean`: separated ball covers, interpolating
  Leray–Schauder projections, locally Lipschitz partition-of-unity approximation, and universal
  approximation on normed spaces (`Theorem 2.1`, `Theorem 2.2`, `Corollary 2.3`).
- `Papers/arxiv_2406_12264/LeraySchauderWitness.lean`: infinite-dimensional `ℓ²(ℕ, ℝ)` witness for
  the nonlinear coordinatewise squaring operator over a compact harmonic sequence set.
- `Papers/arxiv_2406_12264/LpProjection.lean`: multivariate polynomial density in `C(S, ℝ)` and
  `Lᵖ_μ(S)`, continuous linear extension, Riesz weight representation, and Hölder multiplication
  bounds.
- `Papers/arxiv_2406_12264/LpNeuralProjection.lean`: orthogonal polynomial sequences, exact and
  learned polynomial projections, `NeuralProjectionOperator` (`Definition 3.1`), uniform
  boundedness criterion, and universal approximation on `Lᵖ_μ(S)` (`Theorem 3.2`).
- `Papers/arxiv_2406_12264/KowalskiFavard.lean`: Kowalski's three-term recurrence (`Hypothesis 4.1`),
  block moment positivity, Favard linear functional construction, and orthonormal polynomial basis
  extraction.
- `Papers/arxiv_2406_12264/HilbertProjection.lean`: hypercubes `[-1, 1]^d`, `L²` Riesz density
  (`Lemma 4.2`), `l2NeuralProjectionUniversal` (`Theorem 4.3`), and `l2OrthonormalPolyUniversal`.
- `Papers/arxiv_2406_12264/HilbertProjectionWitness.lean`: `d = 1` Legendre polynomial witness on
  `L²([-1, 1])` instantiating `KowalskiHypothesis`, `L²` Riesz representation, and universal neural
  projection approximation.
- `Papers/arxiv_2406_12264/KowalskiCounterexample.lean`: `d = 2` counterexample showing
  `KowalskiHypothesis` + `Lemma 4.2` expansion hypotheses do not imply `KowalskiBlockDiag` or
  scalar `ρ`-orthogonality without block-diagonality.
- `Papers/arxiv_2406_12264/GalerkinFixedPoint.lean`: operator equations `T(x) + f = x`, Galerkin
  projection schemes, `PaperGalerkinDegHypothesis`, `PaperGalerkinHypothesis` (`Hypothesis 5.1`),
  `LocalGalerkinHypothesis`, Fréchet derivative compactness, Fredholm invertibility of `I - L`, and
  `‖L - P_n L‖ → 0`.
- `Papers/arxiv_2406_12264/GalerkinConvergence.lean`: degree-only Galerkin convergence
  (`Theorem 5.3`, Part 1), local Krasnosel'skii–Galerkin Banach and Hilbert convergence
  (`Theorem 5.3`, Part 2), the `L²([-1, 1])` Legendre Galerkin scheme, and a nonlinear Hammerstein
  witness (`Remark 5.2`).
- `Papers/arxiv_2406_12264/GalerkinApplications.lean`: `n = 0` sharpness witness for the
  *"large enough `n`"* quantifier in `Theorem 5.3` (`n ≥ 1` succeeds), plus
  `GalerkinProjectionScheme` instantiations for Hilbert orthonormal sequences and summable
  polynomial norm ratios.
- `Papers/arxiv_2406_12264/GalerkinBasepointCounterexample.lean`: `L²([-1, 1])` counterexample
  showing `PaperGalerkinHypothesis` (`1 ∉ spec(DT(0))`) with `1 ∈ spec(DT(x*))` violates both
  `C ‖x* - P_n x*‖` and `(1 + ε_n) ‖x* - P_n x*‖` convergence rates.
- `Papers/arxiv_2406_12264/Ell2SharpnessHelpers.lean`: shared `L²(ℕ, count)` (`ℓ²(ℕ, ℝ)`) basis,
  coordinate, norm, and density helpers for the Section 5 sharpness witnesses.
- `Papers/arxiv_2406_12264/GalerkinSharpness.lean`: non-self-adjoint Galerkin rate sharpness
  witness on `L²(ℕ, count)` (`Theorem 5.3`, Part 2).
- `Papers/arxiv_2406_12264/GalerkinDegSharpness.lean`: non-uniqueness sharpness witness on
  `L²(ℕ, count)` under `PaperGalerkinDegHypothesis` alone (`Theorem 5.3`, Part 1).
