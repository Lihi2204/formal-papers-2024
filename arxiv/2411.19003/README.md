# Refuting the Direct Sum Conjecture for Total Functions in Deterministic Communication Complexity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simon Mackenzie and Abdallah Saffidine,
*Refuting the Direct Sum Conjecture for Total Functions in Deterministic Communication Complexity*
(`arXiv:2411.19003`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on top of `Mathlib` and `Cslib.Communication` / `Cslib.Finset`.

## Source & Attribution

- **Title**: *Refuting the Direct Sum Conjecture for Total Functions in Deterministic Communication Complexity*
- **Author(s)**: Simon Mackenzie, Abdallah Saffidine
- **Copyright**: Copyright © 2024 Simon Mackenzie, Abdallah Saffidine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19003 (`arXiv:2411.19003v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2411_19003` and are re-exported from
`Papers/arxiv_2411_19003.lean`.

| Paper item | Lean declaration | Summary |
| :--- | :--- | :--- |
| Proposition 2.5 | `BoolGame.ecomplexity_transpose`, `BoolGame.commComplexity_transpose` | `D(Mᵀ) = D(M)` |
| Conjecture 2.6 | `DirectSumConjecture` | Formal statement of the deterministic direct sum conjecture |
| Theorem 2.7 (`th:main`) | `exists_directSum_refutation`, `not_directSumConjecture` | Family `(f_n)` with `D(f_n) > D(f_n^l) / l + C` for arbitrarily large `n, l, C`, refuting `DirectSumConjecture` |
| Proposition 3.8 (`prop:subgames`) | `setComplexity_le_of_setSubgame`, `setCommComplexity_le_of_setSubgame` | `Φ' ⊑ Φ → D(Φ') ≤ D(Φ)` |
| Proposition 3.10 | `standard_lower_bounds_barrier` | Rank, fooling set, monochromatic tiling, and discrepancy lower bounds cannot establish `D(φ_i⟨B⟩) ≥ (i + 1) k` for `2^(k-1) < B < 2^k` |
| Lemma 3.15 (`lem:projection`) | `extract_qProj_subgame` | `ε(A⟨\|Q\|⟩, S, D) ⊑ ε(A⟨p⟩, R, C)` |
| Lemma 3.16 (`lem:TupleSwap`) | `balancing_lemma` | Balancing Lemma for unbalanced row extractions |
| Theorem 3.17 (`thm:product`) | `chung_product_theorem` | Chung–Frankl–Graham–Shearer product theorem via `Cslib.Finset.card_pow_le_prod_card_image_restrict` |
| Corollary 3.18 (`cor:product`) | `grid_product_corollary` | Grid projection lower bound on `Fin n × Fin p` |
| Lemma 3.19 (`lem:NewTupleSet`) | `product_of_projections` | Product of Projections Lemma |
| Lemma 3.20 (`lem:NewTupleMax`) | `max_projection` | Maximum Projection Lemma |
| Lemma 4.4 (`lem:mono`) | `bracketComplexity_mono` | Monotonicity of `D(M[p, x, y])` |
| Lemma 4.5 (`lem:tuple`) | `extended_product_of_projections` | Extended Product of Projection Lemma |
| Lemma 4.6 (`lem:TupleCorollary`) | `bracketComplexity_max_projection` | Extended Maximum Projection Lemma |
| Lemma 4.7 (`lem:swap`) | `bracketComplexity_balancing` | Extended Balancing Lemma |
| Lemma 4.8 (`lem:transposeComp`) | `bracketComplexity_transpose` | `D(M[1, x, y]) = D(Mᵀ[1, y, x])` |
| Lemma 4.9 (`lem:old-partition`) | `bracketComplexity_one_step`, `bracketComplexity_one_step_cases` | One-step partition recurrence |
| Lemma A.1 (`lem:partition-recurrence`) | `partition_recurrence` | Parameterized local partition recurrence |
| Lemma A.2 (`lem:partition`) | `three_rung_partition_row`, `three_rung_partition_col` | Three-rung partition inequalities |
| Lemmas A.3–A.4 | `lambdaVal_row_step`, `lambdaVal_col_step` | Row and column ladder steps for `Λ_M(p, x, y)` |
| Lemma 4.10 (`lem:new-partition`) | `iterated_partition_bundled`, `iterated_partition` | Iterated Partition Lemma |
| Corollary 4.11 (`cor:iterated-partition-seed`) | `iterated_partition_seed` | Seeded form of the Iterated Partition Lemma |
| Lemma 4.12 (`lem:seed-collapse`) | `seed_collapse` | `Λ_M(6, 2^{3-k-a}, 2^{-1}) ≥ 3 + Λ_M(1, 2^{-k-a}, 2^{-3/8})` |
| Theorem 4.13 (`thm:induction-k`) | `induction_step_general` | General one-round alternation lower bound |
| Lemma 4.14 (`lem:phi-row-divisibility`) | `phiSeq_dims_dvd` | `2^{a+2}` divides both dimensions of `φ_i` (`i ≥ 1`) |
| Lemma 4.15 (`lem:shifted-rung-arithmetic`) | `shifted_rung_arithmetic` | Numerical verification for `k = 10000`, `a = 10` |
| Proposition 4.16 (`prop:phi-growth-step`) | `phiSeq_growth_step` | `Λ_{φ_{i+1}}(1, 2^{-k-a}, 2^{-3/8}) ≥ k + Λ_{φ_i}(...)` |
| Lemma 4.17 (`lem:rankclaim`) | `phiZero_bracket_lower_bound` | `D(φ_0[p, x, y]) ≥ ⌈log₂(p + log₂ y)⌉` via rank lower bound |
| Lemma 4.18 (`lem:phi-zero-seed`) | `phiZero_seed_lower_bound` | Reduction from `φ_0⟨Q⟩[1, θ, y]` to `φ_0[⌊Qθ⌋, x, y]` |
| Lemmas 4.19–4.21 | `phiSeq_one_weak_side`, `phiSeq_weak_side_step`, `phiSeq_one_lambda` | Base cases and side-condition propagation for `φ_i` |
| Corollaries 4.22–4.23 | `phiSeq_bundled_lower_bound`, `phiSeq_commComplexity_lower_bound` | `D(φ_i) ≥ k * i` for `i ≥ 1` |
| Observation 5.2 (`obs:transds`) | `ecomplexityFun_directSum_swap`, `funCommComplexity_directSum_transpose` | `D(f^l) = D((fᵀ)^l)` |
| Lemma 5.6 (`lem:subgameLemma`) | `directSum_funcInterlace_eq` | Fiber restriction identity `(f⟨κ⟩)^l(x, y) = f^l(σ(x), τ_u(y))` |
| Theorem 5.7 (`thm:OneRoundUpper`) | `ecomplexityFun_directSum_funcInterlace_le`, `funCommComplexity_directSum_interlace_le` | `D(f⟨κ⟩^l) ≤ D(f^l) + ⌈l log₂ κ⌉` |
| Corollary 5.8 (`cor:upper-bound-phi`) | `phiSeq_directSum_upper_bound` | `D(φ_i^{178 h}) ≤ 178 h + i (178 k h - h)` |
| Theorem 5.9 (`theorem:multForm`) | `phiSeq_directSum_178_le` | `D(φ_i^{178}) ≤ 178 D(φ_i) + 177` |

## Module Structure

- `Papers/arxiv_2411_19003/Basic.lean`: Core definitions (`PartialProtocol`, `BoolGame`,
  `commComplexity`, `setComplexity`, `directSum`, `DirectSumConjecture`, `binaryInterlace`,
  `funcInterlace`, `BoolGame.interlace`, `altGame`), base-`n` decomposition, and Proposition 3.10.
- `Papers/arxiv_2411_19003/Projection.lean`: Matrix extractions, equipartitions, `Q`-projections,
  Balancing Lemma, Chung–Frankl–Graham–Shearer Product Theorem, and projection lemmas.
- `Papers/arxiv_2411_19003/Bracket.lean`: Bracket families `M[p, x, y]`, monotonicity, extended
  projection and balancing lemmas, transposition invariance, and one-step partition lemma.
- `Papers/arxiv_2411_19003/Partition.lean`: Three-rung functional `Λ_M`, local partition recurrence,
  three-rung partition lemma, ladder steps, Iterated Partition Lemma, seed collapse, and general
  one-round alternation theorem.
- `Papers/arxiv_2411_19003/LowerBound.lean`: Fixed parameter specialization (`k = 10000`, `a = 10`,
  `Q = 255 · 2^{k-8}`), rank bootstrap, and the inductive lower bound `D(φ_i) ≥ k · i`.
- `Papers/arxiv_2411_19003/UpperBound.lean`: Direct-sum upper bound, construction of the
  counterexample family `(f_n)`, refutation of `DirectSumConjecture`, additive comparison bound,
  and non-vacuity witnesses.
- `Papers/arxiv_2411_19003.lean`: Root export module.
