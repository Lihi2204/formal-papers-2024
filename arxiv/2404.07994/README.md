# The Choquet-Like Operator with Respect to an Admissible Order as a Tool for Aggregating Multivalued Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified when formalizing the compiled LaTeX source of
Boczek, Józefiak, Kaluszka, and Okolewski, *"The Choquet-like operator with respect to an
admissible order as a tool for aggregating multivalued data"* (`arXiv:2404.07994v1`). Each item
below cites the exact compiled location in `arXiv:2404.07994v1`, provides a machine-checked
counterexample on intended-domain carriers in `Papers/arxiv_2404_07994/Errata.lean`, and records
the sharp amended statement proved in the formalization.

---

### 1. Missing Range-Closure Hypothesis `C(X, μ) ∈ K` in General Section 4 Characterizations

- **Compiled source (`arXiv:2404.07994v1`)**: Theorem 4.1 (`tw:ag`, Sec. 4, lines 843–856),
  Corollary 4.3 (`cor1:1`, Sec. 4.1, lines 887–935), Corollary 4.5 (`cor:4.5`, Sec. 4.1.1,
  lines 999–1009), Corollary 4.9 (`cor:4.9`, Sec. 4.1.2, lines 1097–1119), Corollary 4.12
  (`cor:4.12`, Sec. 4.2, lines 1223–1267), and Corollary 4.13 (`cor:4.13`, Sec. 4.2.1,
  lines 1294–1302); see also Item 3 for the amended versions of Corollaries 4.10 and 4.11.
- **Note**: By Definition 2.8 (`def:ag`), a `K`-valued aggregation function must map `K^n`
  into `K`, whereas the Choquet-like operator of Definition 3.1 (`def:choquet`) takes values in
  the ambient semigroup `U`. Monotonicity `(M)` and the boundary equalities `C(0, ..., 0) = 0`
  and `C(1, ..., 1) = 1` imply `0 ≤_a C(X, μ) ≤_a 1` in `U`, which guarantees `C(X, μ) ∈ K` when
  `K` is an order interval of `≤_a` (such as `K = [0, 1] ⊆ ℝ₊`), but not when `K` is a proper
  subset of `[0, 1]_{≤_a}`—in particular, not for `K = Int_{[0, 1]}` under the Xu–Yager order
  `≤_{(1/2, 1)}`, where `[0, 0] ≤_{(1/2, 1)} [0, 3/2] ≤_{(1/2, 1)} [1, 1]` while
  `[0, 3/2] ∉ Int_{[0, 1]}` (and similarly for `K = [0, 1]^k`, `k ≥ 2`, under `lexOrderVec k`).
  - Note that Corollaries 4.6, 4.8, and 4.14 (and the scalar case `k = 1` of Corollary 4.11)
    hold unconditionally as stated, because convexity of `Int_{[0, 1]}` and `[0, 1]^k` (together
    with telescoping of the weights or dissimilarities) implies `C(X, μ) ∈ K` automatically.
  - Note also that the *original* (too restrictive) componentwise monotonicity bullet of
    Corollaries 4.10 and 4.11 would force `F^u(x, w) ≤ F^u(1, w)` (resp. `F_j(x, w) ≤ F_j(1, w)`),
    which sums to `1` and thus implies range closure automatically (so the original Corollaries
    4.10 and 4.11 fail in the `⇒` direction per Item 3). Once monotonicity is amended to
    `≤_a`-monotonicity of `x ↦ F(x, a)`, range closure `ChoquetRangeClosed` is also required for
    `K = Int_{[0, 1]}` and `K = [0, 1]^k` (`k ≥ 2`), as witnessed below.
- **Counterexamples (`Papers/arxiv_2404_07994/Errata.lean`)**:
  - `erratum1_iv_satisfies_monoBoundary_I`, `erratum1_iv_not_aggregation_I`,
    `erratum1_iv_satisfies_monoBoundary_II`, `erratum1_iv_not_aggregation_II`: on
    `K = Int_{[0, 1]} ⊆ NonemptyInterval ℝ≥0` with the Xu–Yager order `≤_{(1/2, 1)}`, for every
    `n ≥ 3`, the constant-in-weight map `F([0, 0], a) = [0, 0]`, `F([1, 1], a) = [1/n, 1/n]`,
    `F(x, a) = [0, 3/(2n)]` otherwise satisfies all stated hypotheses and conditions of
    Theorem 4.1, Corollary 4.3, Corollary 4.9, Corollary 4.12, and the repaired (`≤_a`-monotone)
    Corollary 4.10, yet maps `([1/2, 1/2], ..., [1/2, 1/2])` to `[0, 3/2] ∉ Int_{[0, 1]}`.
  - `erratum1_vv_repaired_cor411_counterexample`: on `K = [0, 1]^2` with `lexOrderVec 2`, for
    every `n ≥ 3`, `F((0, 0), a) = (0, 0)`, `F((1, 1), a) = (1/n, 1/n)`,
    `F(x, a) = (0, 3/(2n))` otherwise satisfies `IsChoquetMonoBoundary` (and hence the repaired
    `≤_a`-monotone Corollary 4.11 conditions), yet maps `((1/2, 1/2), ...)` to `(0, 3/2) ∉ [0, 1]^2`.
  - `erratum1_cor45_star_counterexample`: on the star-shaped bounded subset
    `starVecK = {x ∈ [0, 1]^2 | x_0 = x_1 ∨ x_0 = 0 ∨ x_1 = 0}` with `lexOrderVec 2` and `vvMul`,
    `δ(u, v) = |u - v|` satisfies all hypotheses and condition `(rdes:1)` of Corollary 4.5 for
    `n = 3`, yet outputs `(1/3, 2/3) ∉ starVecK`.
  - `erratum1_cor413_star_counterexample`: on the same `starVecK` with `lexOrderVec 2` and
    `vvMul`, the 3-stratum dissimilarity `starStratumDissim` satisfies all hypotheses of
    Corollary 4.13 (`IsDissimilarityFun`, `IsMulLeftDistrib`, `CondC1`, `DissimAddCond`) for
    `n = 3`, yet outputs `(1/2, 1) ∉ starVecK` on `((0, 1), (1, 1), (1, 1))`.
- **Amended statements**:
  - Monotonicity plus boundary conditions are characterized unconditionally by
    `isChoquetMonoBoundary_iff_chain`, `isChoquetMonoBoundary_I_*_iff`,
    `isChoquetMonoBoundary_II_*_iff` (`Aggregation.lean`), `isChoquetMonoBoundary_I_dissim_iff`,
    `isChoquetMonoBoundary_I_sub_iff`, `isChoquetMonoBoundary_I_sub_iv_iff`,
    `isChoquetMonoBoundary_I_sub_vv_iff` (`SpecialC1.lean`), and
    `isChoquetMonoBoundary_II_dissim_iff` (`SpecialC2.lean`).
  - Full `K`-valued aggregation (`IsChoquetAggregation`) is characterized by adjoining
    `ChoquetRangeClosed` in the paired `isChoquetAggregation_*_iff` theorems (and is proved
    unconditionally when `K` is an order interval of `≤_a` via `choquetRangeClosed_of_orderInterval`,
    as well as in Corollaries 4.6, 4.8, 4.14, and the scalar case `isChoquetAggregation_I_sub_real_iff`).

---

### 2. Assumption `0 ⊕ 0 ∈ K` vs. `0 ⊕ 0 = 0` (and `n = 2`) in Remark 4.2 and Corollary 4.9

- **Compiled source (`arXiv:2404.07994v1`)**: Remark 4.2 (`rem:42`, Sec. 4, lines 861–864) and
  Corollary 4.9 (`cor:4.9`, Sec. 4.1.2, lines 1097–1119).
- **Note**:
  1. Lemma 2.7(c) (`lem:3`(c)) shows that under `0 ⊕ 0 ∈ K`, `u ⊕ v = 0` implies `u = v = 0`,
     which yields the forward implication `(b) → L(0, 0, b_1, b_2) = 0`. However, the converse
     implication requires `0 ⊕ ... ⊕ 0 = 0` (equivalently `0 ⊕ 0 = 0`), which does not follow
     from `0 ⊕ 0 ∈ K`.
  2. In Remark 4.2, even when `0 ⊕ 0 = 0`, for `n = 2` the lower boundary condition of Theorem 4.1
     only constrains pairs `(1, b)` and `(b, 0)` and does not constrain `L(0, 0, b_1, b_2)` for
     `0 < b_2 ≤ b_1 < 1`.
- **Counterexamples (`Papers/arxiv_2404_07994/Errata.lean`)**:
  - `erratum2_cor49_shifted_counterexample`: on `ShiftedNNReal` (`ℝ≥0` with usual order and
    shifted addition `a ⊕ b = a + b + 1/10`), `K = [0, 1]`, `n = 3`, we have `0 ⊕ 0 = 1/10 ∈ K`,
    `<` is compatible with `⊕`, and `F(0, a) = 0`, `F(x, a) = 4/15` (`x > 0`) satisfies conditions
    (a)–(d) of Corollary 4.9 as well as `ChoquetRangeClosed`, yet
    `C^I((0, 0, 0), μ) = 0 ⊕ 0 ⊕ 0 = 1/5 ≠ 0`.
  - `erratum2_rem42_n2_counterexample`: on standard `ℝ≥0` (`0 + 0 = 0`) with `n = 2`,
    `L(_, _, b_1, b_2) = 0` if `b_1 = 1 ∨ b_2 = 0` and `1` otherwise satisfies Theorem 4.1(b)
    while `L(0, 0, 1/2, 1/2) = 1 ≠ 0`.
- **Amended statements**: `zero_boundary_iff_forall_eq_zero` (`Aggregation.lean`) and
  `isChoquetMonoBoundary_I_sub_iff` / `isChoquetAggregation_I_sub_iff` (`SpecialC1.lean`),
  assuming `zeroK + zeroK = zeroK` and `3 ≤ n`.

---

### 3. Slope Codomain and Componentwise Monotonicity in Corollaries 4.10 and 4.11

- **Compiled source (`arXiv:2404.07994v1`)**: Corollary 4.10 (Sec. 4.1.2, lines 1143–1158) and
  Corollary 4.11 (Sec. 4.1.2, lines 1194–1207), together with lines 1134–1137.
- **Note**: Corollaries 4.10 and 4.11 impose two conditions that are too restrictive in the
  forward (`⇒`) direction:
  1. Requiring `C^i, D^i : K → [0, 1]` excludes valid affine maps `a ↦ a C^i(x) + D^i(x)` taking
     values in `[0, 1]` with negative slope `C^i(x) < 0` (where `D^i(x) ∈ [0, 1]` and
     `C^i(x) + D^i(x) ∈ [0, 1]`).
  2. Stating that each individual scalar coordinate `x ↦ a C^i(x) + D^i(x)` is non-decreasing with
     respect to `≤_a` (rather than the interval- or vector-valued map `x ↦ F(x, a)` being
     non-decreasing with respect to `≤_a`) fails even for the standard IV and VV Choquet integrals.
     (Once repaired to `≤_a`-monotonicity of `x ↦ F(x, a)`, the reverse direction for
     `IsChoquetAggregation` also requires `ChoquetRangeClosed` when `K` is `Int_{[0, 1]}` or
     `[0, 1]^k` with `k ≥ 2`, as shown in Item 1.)
- **Counterexamples (`Papers/arxiv_2404_07994/Errata.lean`)**:
  - `erratum3_negative_slope_real`: for `k = 1`, `n = 3`, `F(0, a) = 0`, `F(x, a) = 2/10 - a/10`
    (`0 < x < 1`), `F(1, a) = 3/10 + a/10` defines a genuine 3-ary real aggregation function via
    `C^I`, yet admits no representation with `C, D : [0, 1] → [0, 1]` (since `C(1/2) = -1/10`).
  - `erratum3_iv_choquet_not_componentwise_mono` and `erratum3_vv_choquet_not_componentwise_mono`:
    the standard 3-ary IV Choquet integral (under `≤_{(1/2, 1)}`) and VV Choquet integral (under
    `lexOrderVec 2`) are genuine aggregation functions whose individual coordinate maps decrease
    along `[1/5, 2/5] ≤_{(1/2, 1)} [1/10, 7/10]` and `(1/10, 9/10) ≤_lex (2/10, 1/10)`,
    respectively.
- **Amended statements**: `isChoquetMonoBoundary_I_sub_iv_iff`, `isChoquetAggregation_I_sub_iv_iff`,
  `isChoquetMonoBoundary_I_sub_vv_iff`, `isChoquetAggregation_I_sub_vv_iff`, and
  `isChoquetAggregation_I_sub_real_iff` (`SpecialC1.lean`), allowing real-valued `C, D` subject to
  `0 ≤ a C + D ≤ 1` (and lower `≤` upper in the IV case), stating monotonicity for the full
  interval/vector map `x ↦ F(x, a)` with respect to `≤_a`, and adjoining `ChoquetRangeClosed` for
  `Int_{[0, 1]}` and `[0, 1]^k` (`k ≥ 2`).

---

### 4. Monotonicity of Proposition 5.2 (`prop:takac`) and Test Family in Appendix C

- **Compiled source (`arXiv:2404.07994v1`)**: Appendix C, Proposition 5.2 (`prop:takac`,
  lines 1952–1966, cited from Takáč et al., *Fuzzy Sets and Systems* 441 (2022), Prop. 4.18) and
  the subsequent nonexistence proof (lines 1973 and 2040–2050).
- **Note**:
  1. For every `α, β ∈ (0, 1)` with `α ≠ β`, every symmetric binary aggregation function `M_d` on
     `[0, 1]`, and every strictly monotone real dissimilarity function `δ_d`, the map `d(x, y)`
     given by `(tak:1)` satisfies symmetry, `d(0, 1) = 1`, `d(x, x) = 0`, and
     `x ≤_(α, β) y ≤_(α, β) z → d(x, y) ≤_(α, β) d(x, z)` (`takacMap_mono_right` in
     `SpecialC2.lean`), but universally fails the second inequality `d(y, z) ≤_(α, β) d(x, z)` of
     Definition 2.9(d) when `K_α(x) = K_α(y) < K_α(z)`: testing degenerate versus maximal-width
     intervals forces both `M_d(0, 1) = 1` and `M_d(1, 0) = 0`, contradicting symmetry of `M_d`.
  2. In the nonexistence proof showing that `(tak:1)` fails condition `(b)` of Corollary 4.14
     (lines 1968–2064), choosing `x_i = [0, x_i]` with `x_i ∈ (0, 1]` (line 1973) gives
     `K_α(x_i) = α x_i ≤ α`, so for `δ_d(u, v) = |u - v|` the values `A_i = δ_d(α x_i, 0) = α x_i`
     never exceed `α`, preventing the case `A_1 ≤ α < A_2` assumed at lines 2040–2050.
- **Counterexamples (`Papers/arxiv_2404_07994/Errata.lean`)**:
  - `not_isDissimilarityFun_takacMap` (universal refutation for all `α, β, M_d, δ_d`) and
    `erratum4_concrete_takac` (concrete instantiation with `α = 1/2`, `β = 3/4`,
    `M_d(u, v) = (u + v) / 2`, `δ_d(u, v) = |u - v|`).
  - `appendixC_line1973_bound`: proves `|K_α([0, x]) - 0| ≤ α` for all `x ∈ [0, 1]`.
- **Amended statements**: The Appendix C nonexistence theorem itself holds unconditionally and is
  proved in `takacMap_not_dissimAddCond` (`SpecialC2.lean`) by replacing `[0, x_i]` with the
  maximal-width family `[0, t / α]` (`0 < t ≤ α`) and `[(t - α) / (1 - α), 1]` (`α < t < 1`),
  which attains `K_α = t` and `λ_α = 1` across the entire interval `(0, 1)`.

## Source & Attribution

- **Title**: *The Choquet-like operator with respect to an admissible order as a tool for aggregating multivalued data*
- **Author(s)**: Michał Boczek, Tomasz Józefiak, Marek Kaluszka, Andrzej Okolewski
- **Copyright**: Copyright © 2024 Michał Boczek, Tomasz Józefiak, Marek Kaluszka, Andrzej Okolewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07994 (`arXiv:2404.07994v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Root module**: `Papers/arxiv_2404_07994.lean` (`namespace Papers.arxiv_2404_07994`)

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, remarks, and appendix
arguments in `arXiv:2404.07994v1` (Sections 2–4 and Appendices A–C), verified entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or
`sorry`s.

Four statements in `arXiv:2404.07994v1` require mild clarifications or repairs to hold as stated
(omitted range closure in general Section 4 characterizations, `0 ⊕ 0 = 0` and `n ≥ 3` in
Remark 4.2 and Corollary 4.9, slope range and joint monotonicity in Corollaries 4.10–4.11, and
the monotonicity property of Proposition 5.2 in Appendix C). For each item, the formalization proves
the sharp amended statement together with a compiling Lean counterexample to the original
formulation on genuine intended-domain carriers; see `## Formalization Notes` for exact citations and
details.

Remark 4.7 also cites an external uniqueness result (Boczek, Jin, Kaluszka, *Information Sciences*
574 (2021), Cor. 2.7) classifying admissible orders on `Int_{[0, 1]}` compatible with interval
addition and scalar multiplication; the formalization directly verifies the positive specialization
of Corollary 4.6 to every `(α, β)`-order (`isChoquetAggregation_I_dissim_alphaBeta_iff`) without
re-proving the cited external classification theorem.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2.1–2.4: Defs. 2.2–2.4, Lemmas 2.5–2.7, Defs. 2.8–2.9 | `OrderPrelim.lean` | `IsBoundedSubset`, `IsAdmissibleOrder`, `IsOrderCompatAdd`, `IsStrictOrderCompatAdd`, `HasAddCancel`, `isOrderCompatAdd_of_strict`, `isStrictOrderCompatAdd_of_cancel`, `hasAddCancel_of_admissible_strictCompat`, `le_of_add_le_add_right_of_strictCompat`, `eq_zero_of_add_eq_zero_of_strictCompat`, `IsAggregationFun`, `IsDissimilarityFun`, `finSum` |
| Sec. 2.1–2.2, 4.1.1, 4.2.1: Example 2.1, Tables 1–2, `(α, β)`-orders, `(C1)` | `Examples.lean` | `realUnitK`, `intervalPartialOrder`, `ivUnitK`, `ivMul`, `kAlpha`, `alphaBetaOrder`, `isAdmissibleOrder_alphaBetaOrder`, `isStrictOrderCompatAdd_alphaBetaOrder`, `alphaBetaOrder_C1`, `vvUnitK`, `vvMul`, `lexOrderVec`, `isAdmissibleOrder_lexOrderVec` |
| Sec. 3: Def. 3.1, Remark 3.2, `C^I`, `C^II`, `(M)`, `(M')`, range closure | `Defs.lean` | `Capacity`, `IsAdmissiblePerm`, `choquetOp`, `choquetOpI`, `choquetOpII`, `choquetOp_bounds`, `WellDefined`, `MonotoneCond`, `SingleCoordMono`, `IsChoquetMonoBoundary`, `ChoquetRangeClosed`, `IsChoquetAggregation`, `choquetRangeClosed_of_orderInterval` |
| Sec. 3.1 & Appendix A: Theorem 3.4 (`(WD2)`, `(WD3)`, `(WDn)`) | `WellDefinedness.lean` | `WD2`, `WD3`, `WDn`, `wellDefined_two_iff`, `wellDefined_three_iff`, `wellDefined_ge_four_iff` |
| Sec. 3.2 & Appendix B: Lemma 5.1, Theorems 3.6–3.8 | `Monotonicity.lean` | `monotoneCond_of_singleCoordMono`, `monotoneCond_two_iff`, `monotoneCond_three_iff`, `monotoneCond_ge_four_iff` |
| Sec. 3.2 & Sec. 4: Remark 3.9, Theorem 4.1, Remark 4.2, Corollaries 4.3 & 4.12 | `Aggregation.lean` | `wellDefined_three_iff_of_strictCompat`, `wellDefined_ge_four_iff_of_strictCompat`, `isChoquetMonoBoundary_iff_chain`, `isChoquetAggregation_iff_chain`, `zero_boundary_iff_forall_eq_zero`, `isChoquetMonoBoundary_I_*_iff`, `isChoquetAggregation_I_*_iff`, `isChoquetMonoBoundary_II_*_iff`, `isChoquetAggregation_II_*_iff` |
| Sec. 4.1.1 & Sec. 4.2.1: Def. 4.4, left-distributivity, `(C1)` | `MulOps.lean` | `IsMulOp`, `IsOrderCompatMul`, `HasMulCancel`, `IsMulRightDistrib`, `IsMulLeftDistrib`, `CondC1`, `mul_cancel_sum_two`, concrete `ivMul` and `vvMul` verifications |
| Sec. 4.1.1–4.1.2: Corollaries 4.5–4.11, Remark 4.7, bounded Jensen equation | `SpecialC1.lean` | `realDissimDiffCond`, `isChoquetMonoBoundary_I_dissim_iff`, `isChoquetAggregation_I_dissim_iv_iff`, `isChoquetAggregation_I_dissim_alphaBeta_iff`, `isChoquetAggregation_I_dissim_vv_iff`, `isChoquetMonoBoundary_I_sub_iff`, `bounded_jensen_unitInterval`, `isChoquetAggregation_I_sub_iv_iff`, `isChoquetAggregation_I_sub_vv_iff`, `isChoquetAggregation_I_sub_real_iff` |
| Sec. 4.2.1 & Appendix C: Corollaries 4.13–4.14, Proposition 5.2, nonexistence | `SpecialC2.lean` | `DissimAddCond`, `isChoquetMonoBoundary_II_dissim_iff`, `TakacMonoCond`, `cor_4_14_a_iff_b`, `cor_4_14_b_iff_c`, `cor_4_14_a_iff_c`, `lambdaAlpha`, `takacMap`, `takacMap_not_dissimAddCond` |
| Compiled formalization notes counterexamples and non-vacuity witnesses | `Errata.lean` | `erratum1_*`, `erratum2_*`, `erratum3_*`, `not_isDissimilarityFun_takacMap`, `erratum4_concrete_takac`, `appendixC_line1973_bound`, `witness_cor_4_14_aggregation` |
