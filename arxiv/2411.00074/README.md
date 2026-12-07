# RPS: A Generic Reservoir Patterns Sampler (`arXiv:2411.00074v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *RPS: A Generic Reservoir Patterns Sampler* by Lamine Diop, Marc Plantevit, and Arnaud Soulet (`arXiv:2411.00074v1`), built on `Mathlib` and `TauCeti` strictly inside `namespace Papers.arxiv_2411_00074`.

## Formalization Notes

The notes below record four minor compiled-source discrepancies identified while formalizing Lamine Diop, Marc Plantevit, and Arnaud Soulet, *"RPS: A Generic Reservoir Patterns Sampler"* (`arXiv:2411.00074v1`), together with their Lean 4 counterexamples and repairs (all proved under standard Lean axioms).

---

### 1. Table 1 Row Label Typo in Example 1 (`tex/problem.tex:96`, `arXiv:2411.00074v1`)

- **Printed source (`tex/problem.tex:96`, Table 1)**:
  The third summary row of Table 1 is labeled
  $$G_{\mathrm{freq}}^{0.1}(\langle\{A\}\{C\}\rangle, \mathcal{D}) = (4) \cdot e^{-(2-1)\cdot 0.1} + (0) \cdot e^{-(2-2)\cdot 0.1} \approx 3.6.$$
- **Note**:
  Under Definition 7 (`def:patGlobUtilunderTemporalBias`, `tex/problem.tex:71-77`) and Table 3 (`tab:summary`, `tex/problem.tex:137-139`), the sequential pattern $\varphi = \langle\{A\}\{C\}\rangle$ has utility $1$ under $F_{\mathrm{freq}}$ and norm $\|\varphi\| = 2$ under $F_{\mathrm{area}}$. Across the batches $\mathbf{B}_1 = \{\gamma_1, \gamma_2\}$ at $t_1 = 1$ (both supporting $\varphi$) and $\mathbf{B}_2 = \{\gamma_3\}$ at $t_2 = 2$ (not supporting $\varphi$), the damped frequency measure evaluates to
  $$G_{\mathrm{freq}}^{0.1}(\varphi, \mathcal{D}) = 2 e^{-0.1} \approx 1.810,$$
  whereas $(4) \cdot e^{-0.1} \approx 3.619$ is the damped **area** measure $G_{\mathrm{area}}^{0.1}(\varphi, \mathcal{D})$.
- **Formalization and repair**:
  `Papers.arxiv_2411_00074.example_toy_seq` (`Utilities.lean`) verifies both values on the exact Table 1 stream and proves
  `globalUtilityDamped NormUtility.area (1 / 10) φ D = 4 * Real.exp (-(1 / 10))`,
  `globalUtilityDamped NormUtility.freq (1 / 10) φ D = 2 * Real.exp (-(1 / 10))`, and their inequality.

---

### 2. Free Variable in the Denominator of Property 5 (`tex/analysis.tex:41`, `arXiv:2411.00074v1`)

- **Printed statement (`tex/analysis.tex:41`, Property 5)**:
  $$\mathbb{P}(\varphi_j = \mathcal{S}[j], \mathcal{D}) = \frac{G_m^\varepsilon(\varphi_j, \mathcal{D})}{\sum_{\varphi \in \mathcal{L}} G_m^\varepsilon(\varphi_j, \mathcal{D})}.$$
- **Note**:
  The denominator sums $G_m^\varepsilon(\varphi_j, \mathcal{D})$ with free variable $\varphi_j$ rather than the bound variable $\varphi$, evaluating to $\frac{G_m^\varepsilon(\varphi_j, \mathcal{D})}{|\mathcal{L}(\mathcal{D})| \cdot G_m^\varepsilon(\varphi_j, \mathcal{D})} = \frac{1}{|\mathcal{L}(\mathcal{D})|}$ whenever $G_m^\varepsilon(\varphi_j, \mathcal{D}) > 0$. The paper's proof (`tex/analysis.tex:49`) and Problem Definition (`tex/problem.tex:158`) write the intended bound variable:
  $$\frac{G_m^\varepsilon(\varphi_j, \mathcal{D})}{\sum_{\varphi \in \mathcal{L}} G_m^\varepsilon(\varphi, \mathcal{D})}.$$
- **Counterexample (`ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2411_00074.counterexample_prop_soundness_denom_typo` constructs the 1-batch unweighted stream `D_area` over `Fin 2` with single transaction $\langle\{0, 1\}\rangle$, norm-based area utility `NormUtility.area`, and $\varepsilon = 0$, proving:
  - `(D_area.language).card = 3` (patterns $\langle\{0\}\rangle$, $\langle\{1\}\rangle$, $\langle\{0, 1\}\rangle$ of areas $1, 1, 2$);
  - the literal printed expression evaluates to `1 / 3`;
  - the target probability `targetPatternProb NormUtility.area 0 D_area φ` equals `1 / 2 ≠ 1 / 3`.
- **Amended theorem (`ReservoirSampler.lean`)**:
  `Papers.arxiv_2411_00074.prop_soundness` and `prop_soundness_eq_targetPatternProb` prove the intended identity matching `tex/analysis.tex:49` and `tex/problem.tex:158`.

---

### 3. Algorithm 2 Initialization and Two-Stage Acceptance (`tex/myalgo.tex:17, 29-35, 45`, `arXiv:2411.00074v1`)

- **Printed pseudocode (`tex/myalgo.tex:17, 29-35, 45`, Algorithm 2)**:
  1. Line 1 initializes $\mathcal{S} \gets \emptyset$, while lines 8–9 call $E \gets \mathrm{getPatternsToRemove}(\mathcal{S}, n_r)$ (selecting $n_r$ distinct indices uniformly from $[1..|\mathcal{S}|]$) and remove $\{\mathcal{S}[j] : j \in E\}$.
  2. Lines 5–7 draw $x \gets \mathrm{random}(0,1)$, branch on `if p > x then`, and set $n_r \gets 1 + \arg_{n_r}[\mathbf{I}_p(n_r, k - n_r) = x]$, computing $1 + \mathrm{Binomial}(k - 1, p)$ via the inverse IBF only after accepting $p > x$.
- **Discrepancies**:
  - **Empty initialization with subset removal (`tex/myalgo.tex:17, 34, 45`)**: On the first positive-weight batch ($p = 1$, $n_r \ge 1$), $\mathcal{S} = \emptyset$ has $|\mathcal{S}| = 0$, so there are no $n_r$-element index subsets to remove (`Papers.arxiv_2411_00074.counterexample_alg2_empty_init_removal` in `ErrataCounterexamples.lean`).
  - **Reused uniform `x` in lines 6–7 (`tex/myalgo.tex:29-32`)**: Conditioning $x \sim \mathrm{Uniform}[0, 1)$ on $x < p$ and feeding the same $x$ to `invIBFCount (k - 1) p x` truncates the upper tail and does not produce slot replacement probability $p$. On `twoBatchCounterStream` ($B_1 = [\langle\{0\}\rangle]$ at $t_1 = 1$, $B_2 = [\langle\{1\}\rangle]$ at $t_2 = 2$, `NormUtility.freq`, $\varepsilon = 0$, reservoir size $k = 3$), batch 2 has acceptance probability $p = 1/2$ and target probability `1 / 2`, whereas `Papers.arxiv_2411_00074.counterexample_alg2_reused_x` proves `alg2SlotProbReusedX 3 (1 / 2) = 5 / 12 ≠ 1 / 2`.
  - **Independent fresh `x'` in lines 6–7 (`tex/myalgo.tex:29-32`)**: Even when line 7 draws an independent uniform $x' \sim \mathrm{Uniform}[0, 1)$ after accepting `p > x` in line 6, conditioning on Bernoulli($p$) acceptance followed by $n_r = 1 + \mathrm{Binomial}(k - 1, p)$ yields per-slot replacement probability $(p + (k - 1) p^2) / k$ (`Papers.arxiv_2411_00074.alg2SlotProbFresh_eq_closed_form`), which strictly differs from $p$ whenever $k \ge 2$ and $0 < p < 1$ (`alg2SlotProbFresh_ne_of_two_le`). On `twoBatchCounterStream` with $k = 3$, `counterexample_alg2_fresh_x` proves `alg2SlotProbFresh 3 (1 / 2) = 1 / 3 ≠ 1 / 2`.
- **Amended algorithm and soundness (`ReservoirSampler.lean`, `ReservoirTransition.lean`)**:
  Following the Step 2 specification (`tex/contribution.tex:76-130`), `rpsStepOpt`, `rpsPrefix`, and `rpsRun` model the reservoir state on `Option (Fin k → ℕ × Pattern ι)` starting from `none`:
  - the first positive-weight batch (where $p = 1$, corresponding to $n_r = k$) initializes all $k$ slots via `sampleMulti`;
  - each subsequent positive-weight batch draws $n_r \sim \mathrm{Binomial}(k, p_i)$ directly via `invIBFCount k p_i x` (`map_invIBFCount_volume_eq_binomial` in `StepOneAndTwo.lean`), uniformly chooses an $n_r$-element index subset (`uniformSubset`), and replaces those slots with $n_r$ draws from `sampleMulti`.
  With this repair, `rpsStepBinomial_eq_slotwise` (`ReservoirTransition.lean`), `prop_step1_soundness` (`prop:Step1Soundness`), and `prop_soundness` (`prop:Soundness`, `ReservoirSampler.lean`) hold for every reservoir size $k$ and every positive-weight data stream.

---

### 4. Stream-Level Insertion and Pattern-Selection Complexity Bounds (`tex/analysis.tex:56-60`, `arXiv:2411.00074v1`)

- **Printed source (`tex/analysis.tex:56-60`)**:
  Citing Theorem 2 of Efraimidis and Spirakis (2006), the complexity analysis states that after observing $n = |\mathcal{D}|$ positive-weight batches, the expected number of post-initialization reservoir insertions is $O(k^2 \log(|\mathcal{D}|/k))$ regardless of pattern language, and derives pattern-selection operation bounds $O(k^2 \log(|\mathcal{D}|/k)) \times (\log |\mathbf{B}|_{\max} + O(\mathrm{Sample}_1))$ (Algorithm 1) and $O(k \log(|\mathcal{D}|/k)) \times (k \log |\mathbf{B}|_{\max} + O(\mathrm{Sample}_k))$.
- **Discrepancies**:
  1. **Damped windows ($\varepsilon > 0$)**: Exponential decay bounds the normalization denominator on uniformly spaced unit-weight batches (`unitSeqStream`) by a geometric sum $< 1 / (1 - e^{-\varepsilon})$, so $p_i > 1 - e^{-\varepsilon} > 0$ at every batch. Thus expected post-initialization insertions grow linearly as $\Omega(k |\mathcal{D}|)$ and expected accepted batches grow as $\Omega(|\mathcal{D}|)$, exceeding any constant multiple of $k^2 \log(|\mathcal{D}|/k)$ and $k \log(|\mathcal{D}|/k)$.
  2. **Growing-weight landmark windows ($\varepsilon = 0$)**: Strict positivity of batch weights alone does not place a stream in the i.i.d. / uniformly ordered regime of Efraimidis–Spirakis Theorem 2. On `expWeightStream` ($w_i = 2^i > 0$, $\varepsilon = 0$), $p_i = 2^i / (2^{i+1} - 1) > 1/2$, so expected insertions are $\Omega(k |\mathcal{D}|)$ and expected accepted batches are $\Omega(|\mathcal{D}|)$.
  3. **Equal-weight landmark windows ($\varepsilon = 0$, constant $w > 0$)**: At step $i \in \{2, \dots, n\}$, $p_i = 1 / i$ and $\mathbb{E}[\mathrm{Binomial}(k, p_i)] = k p_i = k / i$ (not $k^2 / i$). Consequently, exact expected post-initialization insertions equal $k(H_n - 1) = \Theta(k \log |\mathcal{D}|)$ rather than $\Theta(k^2 \log(|\mathcal{D}|/k))$ (the extra $k$ factor is spurious, and when $|\mathcal{D}| < k$ the printed factor $\log(|\mathcal{D}|/k)$ is negative while insertions are strictly positive).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2411_00074.counterexample_complexity_damped`: constructs `unitSeqStream n` for any $\varepsilon > 0$, $k \ge 1$, and constant $C$, proving both expected post-initialization insertions exceed $C k^2 \log(|\mathcal{D}|/k)$ and expected accepted batches exceed $C k \log(|\mathcal{D}|/k)$.
  - `Papers.arxiv_2411_00074.counterexample_complexity_growing_weights`: proves the analogous linear lower bounds at $\varepsilon = 0$ on `expWeightStream n` with strictly positive weights $2^i > 0$.
  - `Papers.arxiv_2411_00074.counterexample_complexity_landmark_spurious_k`: proves on equal-weight unit landmark streams that `expectedPostInitInsertions NormUtility.freq 0 3 (unitSeqStream 2) = 3 / 2` while `3^2 * Real.log (2 / 3) < 0`, and that on `unitSeqStream (k^2)` for arbitrarily large factor $M$, `M * expectedPostInitInsertions < k^2 * Real.log (|D| / k)`.
- **Formalization and sharp bounds (`ReservoirSampler.lean`)**:
  `expectedPostInitInsertions`, `expectedPostInitAcceptedBatches`, `expectedAlg1SelectOps`, and `expectedMultiSelectOps` formalize the exact stream-level expectations, while `expectedPostInitInsertions_landmark_const` ($k(H_n - 1)$ bounded between $k(\log(n+1) - 1)$ and $k \log n$), `expectedPostInitAcceptedBatches_landmark_const_le`, `expectedAlg1SelectOps_landmark_const_le`, and `expectedMultiSelectOps_landmark_const_le` prove the sharp $\Theta(k \log |\mathcal{D}|)$ equal-weight landmark insertion and pattern-selection bounds.

## Source & Attribution

- **Title**: *RPS: A Generic Reservoir Patterns Sampler*
- **Author(s)**: Lamine Diop, Marc Plantevit, Arnaud Soulet
- **Copyright**: Copyright © 2024 Lamine Diop, Marc Plantevit, Arnaud Soulet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00074 (`arXiv:2411.00074v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, no custom axioms, and no external `megatheorem` axioms.

Every compiled mathematical definition, construction, algorithm, property, and example from `RPS.tex` (and its active `\input` modules through `\end{document}`) is formalized, with four minor compiled-source discrepancies documented and proved via explicit counterexamples in `## Formalization Notes` (`tex/problem.tex:96`, `tex/analysis.tex:41`, `tex/myalgo.tex:17, 29-35, 45`, and `tex/analysis.tex:56-60`). The uncompiled orphan file `tex/osa.tex` (commented out at `RPS.tex:293`) is excluded per source compilation rules. Section 4 insertion and pattern-selection complexity claims (`tex/analysis.tex:56-60`) are formalized via single-step and stream-level expectations (`binomialCountPMF_expected_insertions`, `binomialCountPMF_pos_prob_le`, `expectedPostInitInsertions`, `expectedPostInitAcceptedBatches`, `expectedAlg1SelectOps`, `expectedMultiSelectOps`), sharp equal-weight landmark harmonic bounds $k(H_n - 1) = \Theta(k \log |\mathcal{D}|)$ (`expectedPostInitInsertions_landmark_const`), and explicit counterexamples under damped and growing-weight streams (`counterexample_complexity_damped`, `counterexample_complexity_growing_weights`, `counterexample_complexity_landmark_spurious_k`). Section 5 classifier evaluation formulas are formalized via feature binarization and average accuracy (`binarizeFeature`, `binarizeLabeledInstance`, `avgAccuracy`).

## Module Map

Root import umbrella: [`Papers/arxiv_2411_00074.lean`](Papers/arxiv_2411_00074/).

1. [`Patterns.lean`](Papers/arxiv_2411_00074/Patterns.lean) — Itemsets, sequential patterns, generalization order, and first occurrences:
   - `Itemset`, `Pattern`, `Pattern.length`, `Pattern.norm`, `Pattern.isItemset`, `Pattern.isSequence`, generalization order `Pattern.le` (Definition 1, `tex/problem.tex:12-14`).
   - `Occurrence`, lexicographic `LinearOrder`, and `firstOccurrence` (`def:first_occ`, `tex/contribution.tex:141-144`).
   - `subpatterns`, `subpatternsOfNorm`, and `example_firstOccurrence_seq` (`tex/contribution.tex:146-148`).
2. [`Utilities.lean`](Papers/arxiv_2411_00074/Utilities.lean) — Utilities, data streams, damping, global measures, and Example 1:
   - `WeightedItemset`, `StreamInstance`, `StreamInstance.unitUtility`, `NormUtility`, `NormUtility.measure` (`def:HUI`, Table `tab:summary`: `freq`, `area`, `decay`, `minNorm`, `maxNorm`, `invArea`, `interval`).
   - `Batch`, `TimedBatch`, `DataStream`, `DataStream.language`, `damping`, `globalUtility` (`def:patGlobUtil`), `globalUtilityDamped` (`def:patGlobUtilunderTemporalBias`), `totalDampedWeight`, `targetPatternProb` (`Problem Definition`, `tex/problem.tex:156-160`).
   - `example_toy_seq` (`tab:toy_seq`, proving both $G_{\mathrm{area}}^{0.1}$ and $G_{\mathrm{freq}}^{0.1}$ and witnessing the `tex/problem.tex:96` label mismatch) and `example_toy_wItemset` (`tab:toy_wItemset`).
3. [`StepOneAndTwo.lean`](Papers/arxiv_2411_00074/StepOneAndTwo.lean) — Batch acceptance, CBPD–IBF identity, and inverse IBF quantile sampler:
   - `normConst`, `batchAcceptProbSWTP`, `batchAcceptProbDirect`, `prop_dampedWindow` (`prop:dampedWindow`).
   - `cbpd` (`eq:binom`), `prop_cbpd_eq_ibf` (`prop:CBPD-IBF` via `TauCeti.regularizedIncompleteBeta`), `cbpd_eq_binomial_tail` (via `TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta`).
   - `invIBFCount` (`def:inverse_ibf`), `invIBFCount_preimage_eq_Ico`, `volume_invIBFCount_eq`, `map_invIBFCount_volume_eq_binomial`, `binomialCountPMF`, and `volume_invIBFCount_eq_binomialCountPMF`.
4. [`PatternSampler.lean`](Papers/arxiv_2411_00074/PatternSampler.lean) — Step 3 pattern sampler (`alg:op-sample`) and Property 4:
   - `sampleBatchIndex`, `sampleNorm`, `samplePatternOfNorm`, `FirstOccSubpattern`, `firstOccEquivSubpatternsOfNorm`, `sampleFirstOccOfNorm`.
   - `sampleOne`, `prop_step3_patternSelection` (`prop:step_3`, `tex/analysis.tex:25-32`), `sampleMulti`, and `sampleMulti_coord_map_eq_sampleOne`.
5. [`ReservoirTransition.lean`](Papers/arxiv_2411_00074/ReservoirTransition.lean) — Single-batch reservoir transition equivalence:
   - `SubsetOfCard`, `card_subsetOfCard`, `uniformSubset` (`getPatternsToRemove`), `replaceSlots`, `rpsStepBinomial`.
   - `bernoulliBoolPMF`, `slotUpdate`, `rpsStepSlotwise`, `rpsStepBinomial_eq_slotwise`, and `rpsStepBinomial_coord_marginal`.
6. [`ReservoirSampler.lean`](Papers/arxiv_2411_00074/ReservoirSampler.lean) — Repaired multi-batch RPS sampler and main soundness theorems:
   - `rpsStepOpt`, `rpsPrefix`, `rpsRun`, `telescoping_step1_prod`, `rpsPrefix_slot_marginal`.
   - `prop_step1_soundness` (`prop:Step1Soundness`, `tex/analysis.tex:8-11`), `prop_soundness` (`prop:Soundness`, `tex/analysis.tex:39-42, 49`), and `prop_soundness_eq_targetPatternProb`.
   - `binomialCountPMF_expected_insertions`, `binomialCountPMF_pos_prob_le`, `stepAcceptProb`, `expectedPostInitInsertions`, `expectedPostInitAcceptedBatches`, `expectedAlg1SelectOps`, `expectedMultiSelectOps`, `expectedPostInitInsertions_landmark_const` ($k(H_n - 1)$), `expectedPostInitAcceptedBatches_landmark_const_le`, `expectedAlg1SelectOps_landmark_const_le`, and `expectedMultiSelectOps_landmark_const_le`.
   - Intended-domain non-vacuity witnesses `prop_soundness_damped_seq_example` and `prop_soundness_weighted_example`.
   - Online classification binarization and average accuracy (`binarizeFeature`, `binarizeLabeledInstance`, `avgAccuracy`, `tex/experiments.tex:142, 153-154`).
7. [`ErrataCounterexamples.lean`](Papers/arxiv_2411_00074/ErrataCounterexamples.lean) — Formal counterexamples to formalization notes:
   - `D_area`, `counterexample_prop_soundness_denom_typo` (`tex/analysis.tex:41`).
   - `counterexample_alg2_empty_init_removal` (`tex/myalgo.tex:17, 34, 45`).
   - `twoBatchCounterStream`, `alg2CountReusedX`, `alg2SlotProbReusedX`, `counterexample_alg2_reused_x`, `alg2CountPMFFresh`, `alg2SlotProbFresh`, `alg2SlotProbFresh_eq_closed_form`, `alg2SlotProbFresh_ne_of_two_le`, and `counterexample_alg2_fresh_x` (`tex/myalgo.tex:29-32`).
   - `unitSeqBatch`, `unitSeqStream`, `expWeightStream`, `counterexample_complexity_damped`, `counterexample_complexity_growing_weights`, and `counterexample_complexity_landmark_spurious_k` (`tex/analysis.tex:56-60`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2411_00074
lake exe axioms --module Papers.arxiv_2411_00074
```
