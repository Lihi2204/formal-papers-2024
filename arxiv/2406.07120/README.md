# Total Positivity of Quasi-Riordan Arrays (`arXiv:2406.07120v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tian-Xiao He and Roksana Słowik, *Total Positivity of Quasi-Riordan Arrays* (`arXiv:2406.07120v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional hypotheses.

## Formalization Notes

The notes below record compiled statement discrepancies identified during the Lean 4 formalization of Tian-Xiao He and Roksana Słowik, *Total Positivity of Quasi-Riordan Arrays* (`arXiv:2406.07120v1`, `TP_of_quasi-Riordan_arrays.tex`), together with the corresponding counterexamples and amended statements proved in `namespace Papers.arxiv_2406_07120`.

### 1. Proposition 2.1 (`TP_of_quasi-Riordan_arrays.tex`, L267–281)

- **Compiled statement**: For $f \in \mathcal{F}_1$, the following four conditions are stated as equivalent: (1) $f$ is a Pólya frequency sequence; (2) the Riordan array $(f/t, t)$ is TP; (3) the Riordan array $(1, f)$ is TP; (4) the quasi-Riordan array $[1, f(t)/t]$ is TP.
- **Note**:
  1. While $(1) \implies (3)$ holds (Chen–Wang, *Linear Algebra Appl.* 569 (2019)), the converse $(3) \implies (1)$ does not hold for general $f \in \mathcal{F}_1$. For the Catalan multiplier series $f(t) = t C(t) = \frac{1 - \sqrt{1 - 4t}}{2} = t + t^2 + 2t^3 + 5t^4 + \cdots \in \mathcal{F}_1$, the Lagrange Riordan array $(1, f)$ has $A$-sequence $(1, 1, 1, \dots)$ and is totally nonnegative (Chen–Liang–Wang, *European J. Combin.* 46 (2015), Corollary 2.2), whereas $f_1 f_3 = 1 \cdot 2 > 1^2 = f_2^2$ violates log-concavity, so $f$ is not a Pólya frequency sequence.
  2. In condition (4), $[1, f(t)/t]$ is written in place of the proper quasi-Riordan array $[1, f(t)]$ of Eq. (17) (L262–264).
- **Lean counterexample and amended statements** (`Papers/arxiv_2406_07120/SpecialCases.lean`):
  - `Papers.arxiv_2406_07120.toeplitz_case_tfae`: proves the equivalence of (1) `IsPolyaFreq (coeff · f)`, (2) total nonnegativity of `(f/t, t)`, (3) total nonnegativity of `[1, f]`, and (4) total nonnegativity of `quasiRiordanMatrix 1 (shift f)`.
  - `Papers.arxiv_2406_07120.isTotallyNonneg_lagrange_of_polyaFreq`: proves $(1) \implies (3)$ for $(1, f)$.
  - `Papers.arxiv_2406_07120.exists_lagrange_isTotallyNonneg_not_polyaFreq`: exhibits $f(t) = t C(t) \in \mathcal{F}_1$ with $(1, f)$ totally nonnegative, $f$ not Pólya frequency, and $[1, f]$ not totally nonnegative.

### 2. Post-Example 3.6 Cancellation Edge Case (`TP_of_quasi-Riordan_arrays.tex`, L498)

- **Compiled statement**: Following Example 3.6, the discussion of Corollary 3.5 states that if $z_1 > 0$, then $g(t) = \frac{1 - z_1 t}{(w_0 z_1 - w_1 z_0) t^2 - (w_0 + z_1) t + 1}$ is not a Pólya frequency formal power series because its numerator has a positive root.
- **Note**: When $w_1 = 0$ (which is permitted by the hypotheses $w_0, w_1, z_0, z_1 \ge 0$ and $w_0 z_1 - w_1 z_0 \ge 0$ of Corollary 3.5 even when $z_0 > 0$ and $z_1 > 0$), the quadratic denominator factors as $(1 - w_0 t)(1 - z_1 t)$ and cancels the numerator factor $1 - z_1 t$, reducing $g(t)$ to $\frac{1}{1 - w_0 t}$, which is a Pólya frequency power series. When $w_1 > 0$ and $z_0 > 0$, no cancellation occurs and $[t^0]g \cdot [t^2]g - ([t^1]g)^2 = 1 \cdot (w_0^2 + w_1 z_0) - w_0^2 = w_1 z_0 > 0$ rules out the Pólya frequency property.
- **Lean counterexample and amended statements** (`Papers/arxiv_2406_07120/SequenceCharacterization.lean`):
  - `Papers.arxiv_2406_07120.twoTermQuasiG_w1_eq_zero` and `Papers.arxiv_2406_07120.isPolyaFreq_twoTermQuasiG_cancellation_counterexample`: verify at $(w_0, w_1, z_0, z_1) = (1, 0, 1, 1)$ that all hypotheses of Corollary 3.5 and $z_1 > 0$ hold while $g(t) = (1 - t)^{-1}$ is Pólya frequency.
  - `Papers.arxiv_2406_07120.not_isPolyaFreq_twoTermQuasiG_of_pos` and `Papers.arxiv_2406_07120.isPolyaFreq_twoTermQuasiG_iff`: prove that under Corollary 3.5's hypotheses, $g(t)$ fails to be Pólya frequency whenever $w_1 > 0$ and $z_0 > 0$, and characterize exactly when $g(t)$ is Pólya frequency (`w₁ = 0 ∨ z₀ = 0`).

### 3. Example 4.6 (L628–670) and Corollary 4.7 (L674–693)

- **Compiled statement**: Example 4.6 claims that $R = \left[1 + t + t^2, \frac{t}{1 - 2t}\right]$ is TP (`Matrix.IsTotallyNonneg`), and Corollary 4.7 claims more generally that for $\alpha > 0$ and $g_0, g_1, g_2 > 0$ with $g_1^2 - 4 g_0 g_2 < 0$ and $g_1 \alpha - g_2 \ge 0$, the array $R = \left[g_0 + g_1 t + g_2 t^2, \frac{t}{1 - \alpha t}\right]$ is TP while $g_0 + g_1 t + g_2 t^2$ is not a Pólya frequency power series.
- **Note**: In the cofactor expansion along column $0$ at L669, expanding a minor of order $n \ge 3$ containing column $0$ and rows $1, 2$ produces cofactors of $[1, f(t)]$ of order $n - 1$ (in particular of order $2$ when $n = 3$), and lower-triangular cofactors of $[1, f(t)]$ are positive rather than zero. Directly from the matrix entries on rows $(1, 2, 3)$ and columns $(0, 1, 2)$,
  $$M^{1,2,3}_{0,1,2} = \det \begin{pmatrix} g_1 & 1 & 0 \\ g_2 & \alpha & 1 \\ 0 & \alpha^2 & \alpha \end{pmatrix} = g_1(\alpha^2 - \alpha^2) - g_2(\alpha - 0) = -g_2 \alpha < 0$$
  for every $\alpha > 0$ and $g_2 > 0$ (evaluating to $-2 < 0$ in Example 4.6). Thus $R$ is never totally nonnegative of all orders under the hypotheses of Corollary 4.7; rather, the $2 \times 2$ minor calculation in L646–667 and L680–692 establishes total nonnegativity of order $2$ ($\mathrm{TP}_2$, `Matrix.IsTotallyNonnegOfOrder 2`). (Note that Corollary 3.5 and Example 3.6 in Section 3 already provide genuine $\mathrm{TP}_\infty$ quasi-Riordan arrays whose column-$0$ series $g$ is not Pólya frequency.)
- **Lean counterexamples and amended statements** (`Papers/arxiv_2406_07120/QuadraticCounterexamples.lean`):
  - `Papers.arxiv_2406_07120.exGNot_minor_123_012` and `Papers.arxiv_2406_07120.not_isTotallyNonneg_exGNot`: prove $M^{1,2,3}_{0,1,2} = -2$ and refute `IsTotallyNonneg` for Example 4.6.
  - `Papers.arxiv_2406_07120.quadPoly_geomShift_minor_123_012` and `Papers.arxiv_2406_07120.not_isTotallyNonneg_quadPoly_geomShift`: prove $M^{1,2,3}_{0,1,2} = -g_2 \alpha$ and refute `IsTotallyNonneg` across the entire parameter domain $\alpha > 0, g_2 > 0$ of Corollary 4.7.
  - `Papers.arxiv_2406_07120.isTotallyNonnegOfOrder_two_quadPoly_geomShift_iff`, `Papers.arxiv_2406_07120.cor_g_not_isTotallyNonnegOfOrder_two`, and `Papers.arxiv_2406_07120.isTotallyNonnegOfOrder_two_exGNot`: prove the sharp order-$2$ characterization `R.IsTotallyNonnegOfOrder 2 ↔ 0 ≤ g₁ * α - g₂` together with `not_isPolyaFreq_quadPolySeries_of_discriminant_neg`.

## Source & Attribution

- **Title**: *Total Positivity of Quasi-Riordan Arrays*
- **Author(s)**: Tian-Xiao He, Roksana Słowik
- **Copyright**: Copyright © 2024 Tian-Xiao He, Roksana Słowik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07120 (`arXiv:2406.07120v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2406_07120/` reside in `namespace Papers.arxiv_2406_07120` and state results on the shared carriers `Combinatorics.RiordanArray`, `Combinatorics.QuasiRiordanArray`, `Combinatorics.quasiRiordanMatrix`, `Combinatorics.quasiRiordanProductionMatrix`, `Matrix.IsTotallyNonneg`, `Matrix.IsTotallyNonnegOfOrder`, and `IsPolyaFreq` from `Mathlib` and `PaperLib` (`PaperLib.Combinatorics.Riordan.QuasiRiordan` and `PaperLib.Combinatorics.Riordan.TotalPositivity`). Following Karlin and Pinkus, the paper uses "totally positive (TP)" for nonnegativity of all minors (`Matrix.IsTotallyNonneg`).

Every definition, theorem, proposition, corollary, example, and mathematical figure statement in the compiled preprint (`TP_of_quasi-Riordan_arrays.tex`, `arXiv:2406.07120v1`) is formalized under standard Lean axioms. Where three compiled claims require mathematical refinement (the Lagrange converse in Proposition 2.1, a numerator-denominator cancellation edge case after Example 3.6, and order-`2` versus full total nonnegativity in Example 4.6 and Corollary 4.7), both the counterexamples on genuine carriers and the sharp valid formulations are proved; see `## Formalization Notes` for details.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_07120/Basic.lean` | Section 1 | Pólya-frequency Cauchy-product and geometric series helpers; quasi-Riordan block decomposition (Definition 1.1), Riordan factorization `(g, f) = [g, f]([1] ⊕ (g, f))` (Theorem 1.2, Corollary 1.3), Mao–Mu–Wang TP transfer (Eq. (16)), and Example 1.4. |
| `Papers/arxiv_2406_07120/SpecialCases.lean` | Section 2 | Toeplitz quasi-Riordan equivalences, Lagrange forward implication, and Catalan converse counterexample (Proposition 2.1); bidiagonal criterion for `[1 + g₁ t, f₁ t + f₂ t²]` (Corollary 2.2); necessary Pólya-frequency condition on `f` (Proposition 2.3). |
| `Papers/arxiv_2406_07120/SequenceCharacterization.lean` | Section 3 | `A`-, `Z`-, and `W`-series and production matrix `J` (Eqs. (18)–(21)), row-shift identity `[g, f] J = \overline{[g, f]}` (Proposition 3.1), TP transfer from `J` (Theorem 3.2, Corollary 3.3), minor characterization of `J` (Theorem 3.4), rational two-term TP family (Corollary 3.5), and Example 3.6 with discriminant and Pólya-frequency analysis. |
| `Papers/arxiv_2406_07120/NonTotalPositivity.lean` | Section 4.1 | Single-pole `2 × 2` minor identity and non-TP criterion (Proposition 4.1), Examples 4.2 and 4.4, universal pole existence (Corollary 4.3), and the two-pole minor and rotated-ellipse exterior characterization (Example 4.5, Figure 1). |
| `Papers/arxiv_2406_07120/QuadraticCounterexamples.lean` | Section 4.2 | Negative-discriminant quadratic polynomial series, sharp order-`2` (`TP₂`) characterization `0 ≤ g₁ α - g₂` and exact `3 × 3` minor `-g₂ α < 0` (Example 4.6, Corollary 4.7), and the `[1 + t², f(t)]` remark. |
| `Papers/arxiv_2406_07120.lean` | Umbrella | Re-exports all five modules. |
