# The Stability of a Biadditive Functional Equation via a New Direct Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. Lu, Y. Liu, Y. Jin, and Q. Liu, *"The stability of a biadditive functional equation via a new direct method"* (`arXiv:2406.15389v1`), verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical discrepancies were identified in the compiled LaTeX source (`main.tex`, `arXiv:2406.15389v1`) during formalization:

1. **Section 3.2, Proposition 3.2 (lines 356–388): missing `|ρ| < 1` and `2 * |ρ| < |1 + a|` bounds.**
   - *Source statement*: Assumes `a ≠ 1` and `ρ < 2 / 5` for real `a, ρ`, and concludes that any `f : X × X → Y` satisfying Eq. (3.3),
     `‖f(x+y, z-w) + a f((x-y)/a, z+w) - 2f(x,z) + 2f(y,w)‖ ≤ ‖ρ (f(x+y, z-w) + f(x-y, z+w) - 2f(x,z) + 2f(y,w))‖`,
     is biadditive.
   - *Discrepancy & counterexample*: The proof divides by `1 - |ρ|` (requiring `|ρ| < 1`, whereas `ρ < 2 / 5` allows `ρ ≤ -1`) and must rule out `a = -1, ρ = 0` where `(1 + a) f(0, 0) = 0` fails to force `f(0, 0) = 0`. On `X = Y = ℝ` with `a = -1`, `ρ = -2 < 2 / 5`, and `f(x, z) = 1`, the left-hand side is identically `0` and the right-hand side is identically `4`, so the inequality holds everywhere while `f` is not biadditive (`not_isBiadditive_counterexample_prop3_2` in `Papers/arxiv_2406_15389/RhoInequality.lean`). Similarly, `a = -1, ρ = 0, f(x, z) = 1` satisfies `0 ≤ 0` everywhere while failing biadditivity.
   - *Formalized repair*: `isBiadditive_of_norm_rhoBiadditiveDefect_le` assumes `a ≠ 0`, `a ≠ 1`, `|ρ| < 1`, and `2 * |ρ| < |1 + a|` (with `isBiadditive_of_norm_rhoBiadditiveDefect_le_of_eq_one` covering `a = 1`, `|ρ| < 1`).

2. **Section 3.2, Theorem 3.3 (lines 390–523): missing `|ρ| < 1` and strict `2 * |ρ| < |1 + a|`, plus geometric-series constant slip.**
   - *Source statement*: Assumes `a, ρ ∈ ℝ` with `2ρ ≤ |1 + a|` and `r > 2`, and states existence of a unique biadditive `K` with
     `‖f(x, z) - K(x, z)‖ ≤ (2^{3+r} / (2^r - 1)) * ((‖x/2‖^r + ‖z/2‖^r) / (1 - |ρ|))`.
   - *Discrepancies & counterexamples*:
     - **Omission of `|ρ| < 1`**: On `X = Y = ℝ` with `a = 1`, `ρ = -2` (`2ρ = -4 ≤ 2 = |1 + a|`), `r = 3 > 2`, and `f(x, z) = 1`, the inequality holds everywhere (`1 ≤ 4 + |x|^3 + |y|^3 + |z|^3 + |w|^3`), while `1 - |ρ| = -1 < 0` makes the stated upper bound `0` at `(0, 0)` where `|f(0, 0) - K(0, 0)| = 1` (`counterexample_thm3_3_missing_abs_rho` in `Papers/arxiv_2406_15389/RhoInequality.lean`).
     - **Non-strict `2ρ ≤ |1 + a|` vs `2 * |ρ| < |1 + a|`**: Line 409 deduces `f(0, 0) = 0` by setting `x = y = z = w = 0`, which gives `|1 + a| ‖f(0, 0)‖ ≤ 2 |ρ| ‖f(0, 0)‖`. When `a = -1` and `ρ = 0`, we have `a ≠ 0`, `|ρ| < 1`, and `2ρ = 0 ≤ 0 = |1 + a|`, yet `f(x, z) = 1` satisfies the inequality everywhere with `f(0, 0) = 1 ≠ 0`, so `‖f(0, 0) - K(0, 0)‖ = 1 > 0` for every biadditive `K` (`counterexample_thm3_3_non_strict_2rho` in `Papers/arxiv_2406_15389/RhoInequality.lean`).
     - **Geometric-series evaluation**: Lines 475–477 evaluate `∑_{n=0}^∞ (4 / 2^r)^n` as `4 / (1 - 1 / 2^r) = 2^{2+r} / (2^r - 1)` instead of `1 / (1 - 4 / 2^r) = 2^r / (2^r - 4)`, yielding `2^{3+r} / (2^r - 1)` rather than the sharp factor `2^{r+1} / (2^r - 4)`. Since `2^{r+1} / (2^r - 4) ≤ 2^{3+r} / (2^r - 1)` holds iff `5 ≤ 2^r`, `existsUnique_isBiadditive_norm_sub_le_rhoSharp` proves the sharp bound for all `r > 2` and `existsUnique_isBiadditive_norm_sub_le_rhoPaper` deduces the paper's bound whenever `5 ≤ 2^r`.
     - **Proof presentation slips**: Eq. (3.13) (lines 494–498) in the proof of Theorem 3.3 contains a copy-paste fragment from a single-variable functional equation; `RhoInequality.lean` establishes biadditivity of `K` directly from the four-variable `ρ`-inequality.

3. **Minor notation and sign slips in Sections 2 and 3.1 (statements unaffected).**
   - In Section 2, line 143, `\Lambda` writes `|A|` and `|B|` for `|\alpha|` and `|\beta|`.
   - In Section 3.1, line 266, `T\xi(x, y)` writes `-\xi(-x/5, 3y) + 2\xi(3x/5, y) - 2\xi(2x/5, 2y)` with reversed signs on the last two terms relative to Eq. (3.2) (`f(x, y) - (Tf)(x, y)`), and line 302 writes `f_3(x, y) = (-2x/5, 2y)` for `(2x/5, 2y)`. In `SymmetricStability.lean`, `symmThreeCoeffs = ![-2, -1, 2]` and `symmThreeMaps` use the exact signs and coordinates matching Eq. (3.2).

## Source & Attribution

- **Title**: *The stability of a biadditive functional equation via a new direct method*
- **Author(s)**: G. Lu, Y. Liu, Y. Jin, Q. Liu
- **Copyright**: Copyright © 2024 G. Lu, Y. Liu, Y. Jin, Q. Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15389 (`arXiv:2406.15389v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalized Results

All definitions, theorems, and proofs are formalized under standard Lean axioms inside `namespace Papers.arxiv_2406_15389`:

- **Section 2 — Direct-Method Stability in Banach Spaces** ([`DirectMethod.lean`](Papers/arxiv_2406_15389/DirectMethod.lean)):
  - Formalizes the finite-sum linear substitution operator `finDirectOp`, nonnegative bounding operator `finBoundingOp`, and iterate series error bound `finSeriesBound` (`exists_tendsto_finDirectOp_fixedPoint`, `existsUnique_finDirectOp_fixedPoint_norm_sub_le`, corresponding to Remark 2.2), and specializes to the two-term operator `directOp`, `boundingOp`, and `seriesBound` (`exists_tendsto_fixedPoint_norm_sub_le`, `existsUnique_fixedPoint_norm_sub_le`, corresponding to Theorem 2.1).
  - Develops the algebraic characterization of biadditive mappings `IsBiadditive` via `X →+ X →+ Y` (`isBiadditive_iff_exists_addMonoidHom₂`), rational scalar homogeneity, and vanishing of the four-variable El-Fassi defect `biadditiveDefect` (`isBiadditive_iff_biadditiveDefect_eq_zero`), plus an infinite-dimensional benchmark on `ℕ →ᵇ ℝ` (`bcfCubicPerturb_fixedPoint_benchmark`).

- **Section 3.1 — Hyers–Ulam Stability of the Biadditive Functional Equation** ([`SymmetricStability.lean`](Papers/arxiv_2406_15389/SymmetricStability.lean)):
  - Formalizes Theorem 3.1 (`exists_isBiadditive_norm_sub_le_of_symmetric`) and generalizes it to `existsUnique_isBiadditive_norm_sub_le`, establishing existence and uniqueness of the approximating biadditive mapping for `p > 3` without requiring symmetry of `f` or external biadditivity citations, together with an infinite-dimensional non-vacuity witness on `ℕ →ᵇ ℝ` (`bcfProd_symmStability_witness`).

- **Section 3.2 — Homogeneous and Inhomogeneous `ρ`-Biadditive Functional Inequalities** ([`RhoInequality.lean`](Papers/arxiv_2406_15389/RhoInequality.lean)):
  - Formalizes Proposition 3.2 under the sharp scalar hypotheses `a ≠ 0`, `a ≠ 1`, `|ρ| < 1`, and `2 * |ρ| < |1 + a|` (`isBiadditive_of_norm_rhoBiadditiveDefect_le`), as well as the degenerate case `a = 1` (`isBiadditive_of_norm_rhoBiadditiveDefect_le_of_eq_one`).
  - Formalizes Theorem 3.3 under `a ≠ 0`, `|ρ| < 1`, `2 * |ρ| < |1 + a|`, and `r > 2` with the sharp geometric-series bound `rhoSharpBound` (`existsUnique_isBiadditive_norm_sub_le_rhoSharp`) and deduces the paper's error bound `rhoPaperBound` whenever `5 ≤ 2 ^ r` (`existsUnique_isBiadditive_norm_sub_le_rhoPaper`), accompanied by compiling counterexamples on `ℝ` and an infinite-dimensional non-vacuity witness on `ℕ →ᵇ ℝ` (`bcfCubicPerturb_rho_witness`). See `## Formalization Notes` for statement discrepancies in the source preprint.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2406_15389.lean`](Papers/arxiv_2406_15389/) | Root export umbrella |
| [`Papers/arxiv_2406_15389/DirectMethod.lean`](Papers/arxiv_2406_15389/DirectMethod.lean) | Finite-sum & two-term direct method (Section 2), biadditive defect |
| [`Papers/arxiv_2406_15389/SymmetricStability.lean`](Papers/arxiv_2406_15389/SymmetricStability.lean) | Stability of the biadditive equation for `p > 3` (Section 3.1) |
| [`Papers/arxiv_2406_15389/RhoInequality.lean`](Papers/arxiv_2406_15389/RhoInequality.lean) | Exactness & stability of `ρ`-biadditive inequalities (Section 3.2) |
