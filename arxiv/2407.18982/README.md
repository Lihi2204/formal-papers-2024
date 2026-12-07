# Low-Latency Privacy-Preserving Deep Learning Design via Secure MPC (`arXiv:2407.18982`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, equations, nonlinear
function approximations, communication coalescing, and security analysis from Sections 2, 4, and 5
of Ke Lin, Yasir Glani, and Ping Luo, *"Low-Latency Privacy-Preserving Deep Learning Design via
Secure MPC"* (`arXiv:2407.18982`). All theorems are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, reusing canonical MPC and
secret-sharing infrastructure from `CslibFrontier` and `Mathlib`. (Section 6 consists of empirical
CrypTen benchmark measurements and plots, which are outside the scope of formal proof.)

## Source & Attribution

- **Title**: *Low-Latency Privacy-Preserving Deep Learning Design via Secure MPC*
- **Author(s)**: Ke Lin, Yasir Glani, Ping Luo
- **Copyright**: Copyright for this paper by its authors (2024). Use permitted under Creative Commons License Attribution 4.0 International (CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.18982 (`arXiv:2407.18982v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2407_18982` and are re-exported by
`Papers/arxiv_2407_18982.lean`:

| Module | Paper Section | Key Formalized Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2407_18982/Defs.lean` | §2.1–§2.2, Alg. 1, §4.1 Eqs. (1)–(2) | Fixed-point encoding/decoding error bound; additive secret sharing and Algorithm 1 binary Beaver multiplication recalled from `CslibFrontier`; `MultivariateShare`, subset cardinality `2^n - 1`, Equation (1) expansion, Equation (2) algebraic reconstruction, and `n = 2` reduction to `beaverMulShare`. |
| `Papers/arxiv_2407_18982/MultivariateMul.lean` | §4.1 Alg. 2, §5 Eq. (3) & Theorem 1 | Ideal TTP preprocessing (`multivariateBeaverFunctionality`), synchronous `m`-party Algorithm 2 (`multivariateMulProtocol`), output correctness, complexity counts (`2^n - 1` vs. `3(n - 1)`), Equation (3) global system & `Θ(2^n ‖𝒫‖)` bounds, Theorem 1 party/coalition/random-input view indistinguishability, full Goldreich `PerfectSemiHonestPrivateProper` (`n ≥ 2`), and concrete 3-party witness over `ZMod 7`. |
| `Papers/arxiv_2407_18982/UnivariatePoly.lean` | §4.2 Alg. 3 | Iterative base-term univariate polynomial evaluation; counterexample to the literal loop bound `i ∈ [0, ⌊n / ‖g‖⌋ - 1]`; repaired loop `i ∈ [0, ⌊n / ‖g‖⌋]` with exact correctness over any commutative ring `R`, secret-shared reconstruction, and round-complexity bound `1 + ⌊n / m⌋ < n`. |
| `Papers/arxiv_2407_18982/NonlinearApprox.lean` | §4.3 | Iterative `d`-ary exponentiation convergence `(1 + x / d^n)^(d^n) → exp x`; Householder logarithm (exact infinite series, order-`(p + 1)` truncation error bound, and global convergence for `y₀ ≥ log x`); Newton-Raphson reciprocal ternary rewrite `2y - xyy` and quadratic convergence; complex-exponential sine/cosine convergence (`d = 2`). |
| `Papers/arxiv_2407_18982/Coalescing.lean` | §4.4, §5 | Two-round and `k`-way communication coalescing for independent synchronous broadcast rounds on `CslibFrontier.Crypto.Protocols.MPC`, exact output invariance, schedule halving (`2 m^2 → m^2`), and `PerfectSemiHonestPrivateProper` preservation via canonical view equivalence. |

## Upstream Reuse

The formalization directly builds on existing canonical definitions and theorems from
`CslibFrontier` and `Mathlib`:

- `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive`
  (`additiveUniformAccessScheme`, `additiveReconstruct_share`, `additiveUniform_viewDist_eq`)
- `CslibFrontier.Crypto.Protocols.MPC.Beaver`
  (`TripleShare`, `beaverMulProtocol`, `beaverMulShare`, `sum_output_beaverMulProtocol`,
  `perfectSemiHonestPrivateProper_beaverMul`)
- `CslibFrontier.Crypto.Protocols.MPC.Basic` & `Broadcast`
  (`Protocol`, `Steps`, `PartyView`, `MultiOracleSpec`, `MultiOracleWorld`,
  `PerfectSemiHonestPrivateProper`, `broadcastSteps`, `allToAllSchedule`)
- `CslibFrontier.Languages.Probabilistic.Sharing` & `Vector`
  (`ProbComp.completeShares`, `ProbComp.completeSharesErase`, `ProbComp.sampleAdditiveShares`,
  `OracleComp.pi`)
- `Mathlib.Analysis.SpecialFunctions.Complex.LogBounds`
  (`Real.tendsto_one_add_div_pow_exp`, `Complex.tendsto_one_add_div_pow_exp`) and
  `Mathlib.Analysis.SpecialFunctions.Log.Deriv` (`Real.hasSum_pow_div_log_of_abs_lt_one`)

## Formalization Notes

- **Algorithm 3 loop upper bound (`\label{alg:univariate_poly}`, `main.tex:350-374`, `arXiv:2407.18982`)**:
  Algorithm 3 takes a coefficient vector `b = (b_0, b_1, ..., b_n)` of length `n + 1` and a base
  power tuple `g = (1, [x], ..., [x^{‖g‖-1}])` of size `m = ‖g‖ ≥ 1`, and specifies the loop
  `for i ∈ [0, ⌊n / ‖g‖⌋ - 1]` with slices `b_{i·m : (i+1)·m}` of length `m` (`main.tex:365-368`).
  Because `m · ⌊n / m⌋ ≤ n`, executing `⌊n / m⌋` iterations accumulates only
  `∑_{j=0}^{m ⌊n/m⌋ - 1} b_j x^j` (`univariatePolyLiteral_eq_partial_sum`), omitting the degree-`n`
  term `b_n x^n` and any remaining tail indices `m ⌊n / m⌋ ≤ j ≤ n`
  (`evalPoly_sub_univariatePolyLiteral`). A compiling counterexample is proved in
  `Papers.arxiv_2407_18982.univariatePolyLiteral_ne_eval_counterexample` (`n = 2`, `m = 2`,
  `P(x) = 1 + x + x^2` at `x = 1` over `ZMod 5`, where the literal loop returns `2` instead of `3`).
  Extending the loop to `i ∈ [0, ⌊n / ‖g‖⌋]` (`n / m + 1` blocks with zero-padding for indices
  `j > n`) repairs the algorithm and yields exact polynomial evaluation over any commutative ring
  `R` and every `m ≥ 1` (`univariatePolyRepaired_eq_eval`, `sum_univariatePolyShareRepaired_eq_eval`).
- **Subset indexing in Equations (1)–(2) (`main.tex:296-315, 338`)**:
  Equations (1) and (2) write cross-term sums informally with ellipses (such as `∑_{i, j, i ≠ j}`);
  consistent with the set definitions of `𝒜_i` (`main.tex:296`) and the exact cardinality `2^n - 1`
  (`main.tex:338`), the formalization indexes cross-terms cleanly over unordered nonempty subsets
  `S ⊆ Fin n`.
- **Standing multi-party hypotheses in Theorem 1 (`main.tex:431, 468-470`)**:
  As standard for multi-party secret sharing over `ZMod Q`, Theorem 1 requires `m ≥ 2` parties
  (more generally any proper coalition `I ≠ Finset.univ`) and a positive modulus `Q ≥ 1`
  (`[NeZero Q]`).
