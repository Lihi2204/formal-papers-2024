# Efficient Processing of Subsequent Densest Subgraph Query (`arXiv:2402.18883`)

Lean 4 (`v4.36.0`) formalization of Chia-Yang Hung and Chih-Ya Shen,
*Efficient Processing of Subsequent Densest Subgraph Query* (`arXiv:2402.18883`).

## Source & Attribution

- **Title**: *Efficient Processing of Subsequent Densest Subgraph Query*
- **Author(s)**: Chia-Yang Hung, Chih-Ya Shen
- **Copyright**: Copyright © 2024 Chia-Yang Hung, Chih-Ya Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18883 (`arXiv:2402.18883`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, algorithm specifications (Algorithm 1
`DCSEL` and Algorithm 2 `Modified SGSEL`), and all seven compiled lemmas and theorems in
`main.tex` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with all declarations isolated in
`namespace Papers.arxiv_2402_18883`:

- **Formally proved (sound results):** Lemma 1 (`\label{easiest_case}`, `main.tex:307-321`),
  Lemma 2 (`\label{weighted_sum}`, `main.tex:323-335`), the sound DCSEL early-return branch
  (`p₂ < |F₁|`, `main.tex:252-254`), the greedy single-node improvement equivalence
  (`α(F) < α(F ∪ {u}) ↔ α(F) < I_F(u)`, `main.tex:257, 347`), the optimality boundary bound
  (`I_{Fopt}(u) ≤ α(Fopt)`, `main.tex:347`), and unconditional non-degenerate joint-hypothesis
  non-vacuity witnesses.
- **Formally refuted (counterexamples under all standing and local hypotheses):** Theorem 1
  (`main.tex:337-349`), Lemma 3 (`\label{positive_delta_s}`, `main.tex:350-356`), Lemma 4
  (`\label{negative_delta_s}`, `main.tex:358-363`), Theorem 2 (`main.tex:365-370`), and
  Theorem 3 (`main.tex:375-380`). Every counterexample satisfies all standing assumptions of
  Section 3 (finite heterogeneous graph `G = (V, E, S)` with complete topology `E = ⊤` and
  similarity edge weights in `(0, 1]`, similarity threshold `s ∈ (0, 1)`, positive size constraint
  `p > 0`, and an initial `F₁` that is simultaneously the unique exact optimum and the unique
  output of Modified SGSEL under any tie-breaking).

Section 8 of `main.tex` reports empirical runtime and quality experiments on the Cora, Citeseer,
and Pubmed datasets and contains no mathematical claims. The illustrative example at
`main.tex:210` references figure `example_1`, whose image asset is absent from the staged source
tarball (`arXiv:2402.18883`).

## Refuted Key Results

- **Theorem 1** (`main.tex:337-349`, `arXiv:2402.18883`): formally refuted by
  `Papers.arxiv_2402_18883.not_theorem_dcsel_dynamic_size` (and the associated EDCMSP union
  claim by `Papers.arxiv_2402_18883.not_edcmsp_union_thirdApprox`). See
  [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Theorem 1): None (Lemmas 3–4, Theorem 2,
  and Theorem 3 are each directly refuted below).
- **Lemma 3 (`positive_delta_s`)** (`main.tex:350-356`, `arXiv:2402.18883`): formally refuted by
  `Papers.arxiv_2402_18883.not_lemma_positive_delta_s`. See
  [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Lemma 3): None (Theorem 2 is directly
  refuted below).
- **Lemma 4 (`negative_delta_s`)** (`main.tex:358-363`, `arXiv:2402.18883`): formally refuted by
  `Papers.arxiv_2402_18883.not_lemma_negative_delta_s`. See
  [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Lemma 4): None (Theorem 2 is directly
  refuted below).
- **Theorem 2** (`main.tex:365-370`, `arXiv:2402.18883`): formally refuted in both the `Δs > 0`
  and `Δs < 0` regimes by `Papers.arxiv_2402_18883.not_theorem_dynamic_similarity`. See
  [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Theorem 2): None.
- **Theorem 3** (`main.tex:375-380`, `arXiv:2402.18883`): formally refuted by
  `Papers.arxiv_2402_18883.not_theorem_extra_nodes`. See
  [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Theorem 3): None.

## Module Structure

- [Papers/arxiv_2402_18883.lean](Papers/arxiv_2402_18883/): root re-export module.
- [Defs.lean](Papers/arxiv_2402_18883/Defs.lean): `SimilarityGraph`, `cutWeight`, `totalWeight`, `incidentWeight`,
  `avgSimilarity`, MSP/DCMSP/EDCMSP feasibility & optimality, Algorithm 2 (`Modified SGSEL`)
  peeling trace and Algorithm 1 (`DCSEL`) update specifications.
- [SoundResults.lean](Papers/arxiv_2402_18883/SoundResults.lean): proofs of Lemma 1 (`easiest_case`), Lemma 2
  (`weighted_sum`), sound auxiliary claims, and non-degenerate non-vacuity witnesses
  (`easiest_case_nonvacuity`, `weighted_sum_nonvacuity`).
- [SizeCounterexample.lean](Papers/arxiv_2402_18883/SizeCounterexample.lean): 67-vertex counterexample
  `sizeCounterexampleGraph` refuting Theorem 1 and the unconstrained EDCMSP union claim.
- [SimCounterexamples.lean](Papers/arxiv_2402_18883/SimCounterexamples.lean): 34-vertex counterexample `posDeltaSGraph`
  and 141-vertex counterexample `negDeltaSGraph` refuting Lemma 3, Lemma 4, and Theorem 2.
- [ExtraNodesCounterexample.lean](Papers/arxiv_2402_18883/ExtraNodesCounterexample.lean): 96-vertex counterexample
  `extraNodesGraph` refuting Theorem 3 and standing-hypothesis non-vacuity witness
  `standing_hypotheses_nonvacuity`.

## Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2402_18883.*`) | Status |
| :--- | :--- | :--- |
| Heterogeneous graph & `W`, `I_F`, `α` (`main.tex:159-167, 292`) | `SimilarityGraph`, `totalWeight`, `incidentWeight`, `avgSimilarity` | Formalized |
| MSP / DCMSP / EDCMSP (`main.tex:160-167, 215-228`) | `IsMSPFeasible`, `IsDCMSPFeasible`, `IsOptimalDCMSP`, `IsThirdApproxDCMSP` | Formalized |
| Algorithm 1 `DCSEL` & Algorithm 2 `Modified SGSEL` (`main.tex:235-264, 282-304`) | `IsPeelingTrace`, `deterministicPeelingTrace`, `IsModifiedSGSELOutput`, `IsGreedyClosure`, `IsDCSELSizeIncreaseOutput` | Formalized |
| Lemma 1 `\label{easiest_case}` (`main.tex:307-321`) | `easiest_case`, `easiest_case_ratio`, `easiest_case_nonvacuity` | Proved |
| Lemma 2 `\label{weighted_sum}` (`main.tex:323-335`) | `weighted_sum`, `weighted_sum_nonvacuity` | Proved |
| DCSEL early-return branch (`main.tex:252-254`) | `dcsel_reuse_isThirdApprox` | Proved |
| Optimality boundary (`main.tex:347`) | `avgSimilarity_lt_insert_iff`, `incidentWeight_le_avgSimilarity_of_isOptimal` | Proved |
| Theorem 1 (`main.tex:337-349`) & EDCMSP union | `not_theorem_dcsel_dynamic_size`, `not_edcmsp_union_thirdApprox` | Refuted |
| Lemma 3 `\label{positive_delta_s}` (`main.tex:350-356`) | `not_lemma_positive_delta_s` | Refuted |
| Lemma 4 `\label{negative_delta_s}` (`main.tex:358-363`) | `not_lemma_negative_delta_s`, `negDeltaSGraph_newlyEligible` | Refuted |
| Theorem 2 (`main.tex:365-370`) | `not_theorem_dynamic_similarity` | Refuted |
| Theorem 3 (`main.tex:375-380`) | `not_theorem_extra_nodes`, `standing_hypotheses_nonvacuity` | Refuted |

## Formalization Notes

1. **Normalization of `W(F)` (`main.tex:166, 257, 347`):**
   Section 3 writes $W(F) = \sum_{u,v \in F} w[u,v]$, while the single-node update identity
   $\alpha(\mathbb{F} \cup \{u\}) = (W(\mathbb{F}) + I_{\mathbb{F}}(u)) / (|\mathbb{F}| + 1)$
   at `main.tex:347` and the greedy threshold $I_{F_i}(u_i) > \alpha(F_i)$ in Algorithm 1
   (`main.tex:257`) hold specifically for the unordered-pair sum
   $W(F) = \sum_{\{u,v\} \subseteq F} w[u,v] = \frac{1}{2}\sum_{u,v \in F} w[u,v]$. Our
   definition `totalWeight` adopts this standard unordered-pair normalization, making both
   `totalWeight_insert` and `avgSimilarity_lt_insert_iff` exact.

2. **Theorem 1 and EDCMSP union (`main.tex:337-349`, `arXiv:2402.18883`):**
   When the size constraint increases from `p₁` to `p₂ > |F₁|`, Algorithm 1 (DCSEL,
   `main.tex:256-259`) forms `F₁ ∪ F₂` with `F₂ = Modified SGSEL(G \ F₁, s, p₂ - p₁)` and then
   greedily adds vertices satisfying `I_F(u) > α(F)`. However, removing `F₁` destroys cross-edges
   incident to `F₁`, so `Modified SGSEL(G \ F₁, s, p₂ - p₁)` can select a large low-density
   component `F₂` that severely dilutes `α(F₁ ∪ F₂)` regardless of subsequent greedy additions.
   On the 67-vertex graph `Papers.arxiv_2402_18883.sizeCounterexampleGraph` (`A ⊔ B ⊔ H`,
   `|A| = 4`, `|B| = 2`, `|H| = 61`, `s = 1/200`, `p₁ = 3`, `p₂ = 5`):
   - `F₁ = A` (`α = 3/2`) is the unique optimal solution and unique Modified SGSEL output for
     `(s, p₁)` (`sizeCounterexample_opt_p1`, `sizeCounterexample_unique_sgsel_p1`);
   - `F₂ = H` (`α = 3/10`, `|H| = 61`) is the unique optimal solution and unique Modified SGSEL
     output on `V \ A` for `(s, p₂ - p₁ = 2)` (`sizeCounterexample_opt_rem`,
     `sizeCounterexample_unique_sgsel_rem`);
   - `A ∪ B` is feasible for `(s, p₂ = 5)` with `α(A ∪ B) = 17/12`, whereas every subset
     `F ⊇ A ∪ H` (including `F₁ ∪ F₂` and every terminating output of DCSEL's greedy loop) obeys
     `α(F) ≤ 134/325 < 17/36 = α(A ∪ B) / 3`
     (`Papers.arxiv_2402_18883.not_theorem_dcsel_dynamic_size`).
   The same partition `G₁ = A`, `G₂ = B ∪ H` witnesses that the EDCMSP union `F₁ ∪ F₂` does not
   preserve a `1/3`-approximation without Lemma 1's assumption `α(𝔽) ≤ α(OPT₂)`
   (`Papers.arxiv_2402_18883.not_edcmsp_union_thirdApprox`).

3. **Lemma 3 (`\label{positive_delta_s}`, `main.tex:350-356`, `arXiv:2402.18883`):**
   When the similarity threshold increases by `Δs > 0`, the proof of Lemma 3 removes
   `U = {v ∈ V : ∀ u, w[u,v] ≤ s + Δs}` from `F₁` and keeps `F₁ \ U` unchanged whenever
   `|F₁ \ U| ≥ p`. Removing `U` can eliminate almost all weight of `F₁` while leaving a sparse
   feasible remnant `F₁ \ U`, even when another dense component survives intact outside `F₁`. On
   the 34-vertex graph `Papers.arxiv_2402_18883.posDeltaSGraph` (`A ⊔ B ⊔ C`, `s = 1/10`,
   `Δs = 1/2`, `p = 3`), `F₁ = A ∪ B` (`α = 341/60`) is the unique optimal and Modified SGSEL
   solution, `U = B`, `F₁ \ U = A` has `|A| = 4 > 3 = p`, is feasible for `s + Δs = 3/5`, and is
   unchanged by DCSEL's greedy loop in `V \ U`, yet `α(A) = 7/20 < 6/5 = α(C) / 3`
   (`Papers.arxiv_2402_18883.not_lemma_positive_delta_s`).

4. **Lemma 4 (`\label{negative_delta_s}`, `main.tex:358-363`) and Theorem 2 (`main.tex:365-370`, `arXiv:2402.18883`):**
   When the similarity threshold decreases by `Δs < 0`, the proof of Lemma 4 updates `F₁` by
   adding vertices from `(G \ F₁) ∪ U` to `F₁`. When `F₁` is large and sparse while the newly
   unlocked region `U` contains a smaller dense clique `C`, retaining `F₁` as a subset inevitably
   dilutes the average similarity. On the 141-vertex graph
   `Papers.arxiv_2402_18883.negDeltaSGraph` (`A ⊔ {z} ⊔ C`, `|A| = 120`, `|C| = 20`, `s = 4/5`,
   `Δs = -1/2`, `p = 3`), `F₁ = A` is the unique optimal and Modified SGSEL solution for `(s, p)`,
   `U = C` (`α(C) = 57/8`), and **every** superset `F_out ⊇ F₁` satisfies
   `α(F_out) ≤ 24451/12000 < 19/8 = α(C) / 3`
   (`Papers.arxiv_2402_18883.not_lemma_negative_delta_s`). Together with Lemma 3, this refutes
   Theorem 2 in both the positive and negative regimes
   (`Papers.arxiv_2402_18883.not_theorem_dynamic_similarity`).

5. **Theorem 3 (`main.tex:375-380`, `arXiv:2402.18883`):**
   The same dilution obstruction applies when adding a new graph `G'` and extending `F₁` by nodes
   from `(G ∪ G') \ F₁`. On the 96-vertex graph `Papers.arxiv_2402_18883.extraNodesGraph`
   (`G = K₈₀ ∪ {z}`, `G' = K₁₅`, `s = 1/1000`, `p = 3`), `F₁ = K₈₀` (`α = 79/200`) is the unique
   optimal and Modified SGSEL solution on `G`, while on `G ∪ G'` every superset `F_out ⊇ F₁`
   satisfies `α(F_out) ≤ 27321/16000 < 7/3 = α(G') / 3`
   (`Papers.arxiv_2402_18883.not_theorem_extra_nodes`).
