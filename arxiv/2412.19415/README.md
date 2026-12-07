# DIPS: Optimal Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling (`arXiv:2412.19415`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jinchao Huang and Sibo Wang, *DIPS: Optimal Dynamic Index for
Poisson $\boldsymbol{\pi}$ps Sampling* (`arXiv:2412.19415`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem
axioms.

## Source & Attribution

- **Title**: *DIPS: Optimal Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling*
- **Author(s)**: Jinchao Huang, Sibo Wang
- **Copyright**: 2025 (KDD '25; `arXiv:2412.19415v1`, Dec 2024)
- **Source**: https://arxiv.org/abs/2412.19415 (`arXiv:2412.19415v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all theoretical definitions, examples, lemmas, and the main theorem of
`arXiv:2412.19415` under `namespace Papers.arxiv_2412_19415`:

- **Exact probabilistic semantics** (`Defs.lean`): Poisson $\pi$ps sampling (`ppsPMF`, Problem 1)
  and subset sampling (`ssPMF`, Problem 2) built directly on `Cslib.Probability.PMF.pi` and
  `Cslib.Probability.PMF.coin`, together with a cost-instrumented probability monad
  `CostedPMF α := PMF (α × ℕ)` tracking exact unit-cost RAM / dictionary step counts alongside
  output distributions.
- **Building blocks** (`BuildingBlocks.lean`): geometric-jump rejection sampling (`geomJumpList`
  and conditioned variant `condGeomJumpList`), the dynamic array with swap-with-last deletion
  (`DynamicWeightArray`), **Lemma 1** (`lemma_bounded_weight_ratio`), and **Lemma 2**
  (`lemma_subcritical_weight`, plus its filtered variant `subcriticalFilteredQuery_spec`).
- **Table lookup** (`TableLookup.lean`): **Example 1** (`example_naive_ceil_fails`), radix-$r$
  digit encoding/updating, precomputed subset table arrays (`tableArray`), **Example 2**
  (`example_table_lookup_concrete`), **Lemma 4** (`lemma_table_lookup`), and the double-logarithmic
  linear space bound (`sharedTableSpace_double_log_le`).
- **De-amortized background rebuilding** (`BackgroundRebuild.lean`): Overmars-style global
  rebuilding (`deamortize : WindowedPPSCore α → DynamicPPSIndex α`) converting any fixed-window
  index into a dynamic index with strict $O(1)$ worst-case update time, $O(n)$ space, $O(n)$
  initialization time, and $O(1)$ expected query time.
- **Size reduction & Main Theorem** (`SizeReductionMath.lean`, `SizeReduction.lean`,
  `SizeReductionQuery.lean`, `Main.lean`): bucket/chunk partitioning, **Lemma 3**
  (`lemma_size_reduction`), two-level composition over the Level-2 lookup table (`dipsIndex`),
  **Theorem 1** (`theorem_dips_main`) with universal constants independent of the key type `α`,
  cardinality $n$, weights $w$, and scaling parameter $c \in (0, 1]$, plus concrete non-degenerate
  joint non-vacuity checks (`dips_concrete_example`, `table_lookup_concrete_example`).

## Main Results

All declarations below reside in `namespace Papers.arxiv_2412_19415`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Problem 1: Poisson $\pi$ps Sampling (`main.tex:241-246`) | `PPSInstance`, `ppsPMF`, `ppsPMF_apply_of_subset` | `Defs.lean` |
| Problem 2: Subset Sampling (`main.tex:254-259`) | `SSInstance`, `ssPMF`, `ssPMF_apply_of_subset`, `ssPMF_iIndepFun` | `Defs.lean` |
| Section 2 Remark: truncated geometric inverse transform (`main.tex:266`) | `truncGeomPMF`, `remark_truncGeom_inverse_transform` | `Defs.lean` |
| Lemma 1 (`wss_grs`, bounded weight ratio, `main.tex:315-320`, `796-868`) | `DynamicWeightArray`, `boundedRatioQuery`, `lemma_bounded_weight_ratio` | `BuildingBlocks.lean` |
| Lemma 2 (`wss_naive`, subcritical weight, `main.tex:324-332`) | `subcriticalFilteredQuery`, `lemma_subcritical_weight` | `BuildingBlocks.lean` |
| Lemma 3 (`wss_sr`, size reduction, `main.tex:363-366`) | `ChunkMethod`, `SizeReductionState`, `SizeReductionState.ChunkMethodFamily`, `lemma_size_reduction` | `SizeReduction.lean`, `SizeReductionQuery.lean` |
| Example 1: naive ceiling round-up fails (`main.tex:466-468`) | `example_naive_ceil_fails` | `TableLookup.lean` |
| Example 2: precomputed array $A_{52}$ (`main.tex:489-491`) | `example_table_lookup_concrete` | `TableLookup.lean` |
| Lemma 4 (`wss_lookup`, table lookup, `main.tex:460-462`) | `TableLookupState`, `sharedTableSpace_le_pow_sq`, `lemma_table_lookup` | `TableLookup.lean` |
| Double-logarithmic space bound (`main.tex:559-562`) | `tableSpace_double_log_linear`, `sharedTableSpace_double_log_le` | `TableLookup.lean` |
| Theorem 1 (`sampling structure for WSS`, `main.tex:564-566`) | `dipsIndex`, `theorem_dips_main` | `Main.lean` |

## Upstream Library Reuse

- `Cslib.Probability.PMF` (`Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.coin`,
  `Cslib.Probability.PMF.pi`)
- `CslibFrontier.Probability.PMF.{Coin,Bind,Bool,Expect}` and `CslibFrontier.Probability.Product`

## Formalization Notes

Every theorem and lemma stated in `arXiv:2412.19415` (Lemmas 1–4 and Theorem 1) is true as stated
and is proved unconditionally in this formalization. While formalizing the accompanying algorithm
pseudocode and proof calculations, two subtle discrepancies in the source proofs/pseudocode were
identified, witnessed under standard Lean axioms, and repaired without weakening any theorem
statement or asymptotic bound, and minor interface refinements were made for modular composition:

1. **Algorithm 3 gating probability (`alg:bwr`, `main.tex:800, 845-858` in `arXiv:2412.19415`)**:
   The pseudocode of Algorithm 3 gates candidate generation by drawing $u \sim \mathrm{Unif}(0, 1)$
   and entering the geometric-jump loop only when $u \le q = W_T / W_{\mathcal{S}}$, using a
   truncated geometric first jump $\lfloor \log(1 - q \cdot \mathrm{Unif}(0, 1)) / \log(1 - \bar{p}) \rfloor$
   with rate $\bar{p} = c\bar{w} / W_{\mathcal{S}}$ followed by rejection probability
   $w(v) / \bar{w}$. On a singleton subset $T = \{v\}$ with $w(v) < \bar{w}$ and $q < \bar{p}$,
   the first jump index is always $0$, so the element is retained with probability
   $(w(v) / W_{\mathcal{S}}) \cdot (w(v) / \bar{w}) \ne c w(v) / W_{\mathcal{S}}$. This is
   witnessed by `Papers.arxiv_2412_19415.alg3_q_counterexample` (`BuildingBlocks.lean`) on the
   valid Lemma 1 instance $\mathcal{S} = \{0, 1\}$, $w(0) = 1.1$, $w(1) = 10$, $c = 1$, $T = \{0\}$,
   $b = 2$, $\bar{w} = 2$. In `boundedRatioQuery` (`BuildingBlocks.lean`), Lemma 1 is proved
   unconditionally by running `geomJumpList` directly with rate $\bar{p} = c\bar{w} / W_{\mathcal{S}}$
   when $\bar{p} \le 1$ (and direct thinning when $\bar{p} > 1$, where $|T| \le b$), giving exact
   `ssPMF` sampling in at most $1 + 3b$ expected steps.

2. **Algorithm 1 within-bucket independence (`alg:sr_init_q`, `main.tex:397-410, 437-441` in
   `arXiv:2412.19415`)**:
   In the proof of Lemma 3, Algorithm 1 queries $\widetilde{\mathcal{D}}(C_i)$ once to select a set
   of buckets $Y_i$, then queries $D(B_j)$ (normalized by $w(B_j)$) for each $j \in Y_i$ and
   retains each sampled element with probability $w(C_i) / W_{\mathcal{S}}$. Although the
   marginal probability calculation in `main.tex:437-440` gives the exact single-element marginal
   $c w(v) / W_{\mathcal{S}}$, conditioning on the single bucket-selection indicator $j \in Y_i$
   couples distinct elements $u, v \in B_j$ whenever $w(B_j) < w(C_i)$: their joint inclusion
   probability exceeds the independent product $(c w(u)/W_{\mathcal{S}})(c w(v)/W_{\mathcal{S}})$.
   This is witnessed by `Papers.arxiv_2412_19415.alg1_joint_independence_counterexample`
   (`SizeReductionMath.lean`) on a 3-element single-chunk instance where
   $\Pr_{\mathrm{Alg1}}[0 \in X \land 1 \in X] = 3/16 \ne 9/64 = \Pr_{\mathrm{PPS}}[0 \in X \land 1 \in X]$.
   To prove Lemma 3 (`lemma_size_reduction`) and Theorem 1 (`theorem_dips_main`) with exact joint
   `ppsPMF` independence and $O(1)$ expected query time, `SizeReductionQuery.lean` partitions the
   positive-weight elements into:
   - at most two heavy buckets $j \in \{j_W, j_W - 1\}$ (each containing $< b^2$ elements,
     `heavyBucket_bounds`), sampled directly via `thinListCosted`;
   - non-heavy buckets in the three significant chunks $C_r, C_{r-1}, C_{r-2}$, where
     $\widetilde{\mathcal{D}}(C_i)$ is queried independently $2b$ times (`repeatUnionCosted`) so
     the resulting selection probability $q_j^* = 1 - (1 - q_j)^{2b}$ dominates the nonempty
     bucket-hit probability $1 - (1 - \bar{p}_j)^{|B_j|}$ (`prob_envelope_ineq`), followed by
     `normalBucketStep` (`condGeomJumpList`) to recover exact independent inclusion probabilities
     within every bucket in $O(b \cdot Q_{\mathcal{M}} + b) = O(1)$ expected time;
   - elements in non-significant chunks $t \le r - 3$, sampled via `subcriticalFilteredQuery` from
     the global positive-weight array in $\le 49$ expected time.

3. **Strengthened update guarantee**:
   The de-amortized global rebuilding wrapper (`BackgroundRebuild.lean`) yields strict $O(1)$
   worst-case step counts for `changeWeight`, `insert`, and `delete` (strengthening the $O(1)$
   expected update guarantee of Lemma 3 and Theorem 1) while handling zero-weight elements
   alongside positive-weight elements.

4. **Explicit chunk interface in `lemma_size_reduction` (`SizeReduction.lean`, `SizeReductionQuery.lean`)**:
   In `lemma_size_reduction`, the chunk-level abstraction (`ChunkMethod` and
   `SizeReductionState.ChunkMethodFamily`) makes explicit `insert` and `delete` operations on
   chunks alongside `changeWeight`, together with deterministic unit-cost update step bounds
   (`updConst`), and generalizes chunk space accounting to `localSpace + sharedSpace` so that a
   single shared Level-2 lookup table (`TableLookup.lean`) can be amortized across all active
   chunks when composing Lemma 3 with Lemma 4 in Theorem 1.

5. **Radix $b^{dm} + 1$ in `TableLookup.lean`**:
   `TableLookupState` encodes rounded weights in radix $r = b^{dm} + 1$ rather than $b^{dm}$.
   This prevents digit overflow when $\lceil w^o(v) \rceil = b^{dm}$ and reserves digit `0` for
   inactive/deleted slots, allowing Lemma 4 (`lemma_table_lookup`) to support dynamic `insert`
   and `delete` operations as well as arbitrary $c \in (0, 1]$.
