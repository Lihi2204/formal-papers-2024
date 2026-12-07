# Generalized Percolation Games on $\mathbb{Z}^2$ and Ergodicity of Associated PCAs (`arXiv:2405.12199`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all definitions, constructions, weight-function inequalities, determinacy and recurrence bridges, ergodicity equivalences, and main theorems of:

> Dhruv Bhasin, Sayar Karmakar, Moumanti Podder, Souvik Roy, *Generalized percolation games on the $2$-dimensional square lattice, and ergodicity of associated probabilistic cellular automata*, `arXiv:2405.12199` (compiled TeX source: `Revised_version_25th_August_2025.tex`).

Every definition, intermediate lemma, and theorem is verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems.

## Source & Attribution

- **Title**: *Generalized percolation games on the $2$-dimensional square lattice, and ergodicity of associated probabilistic cellular automata*
- **Author(s)**: Dhruv Bhasin, Sayar Karmakar, Moumanti Podder, Souvik Roy
- **Copyright**: Copyright © 2025 Dhruv Bhasin, Sayar Karmakar, Moumanti Podder, Souvik Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12199 (`arXiv:2405.12199v3`); arXiv math.PR (2025), submission date 2025-12-17; compiled TeX `Revised_version_25th_August_2025.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Fidelity Notes

- **Canonical carriers**: Random boards are constructed as genuine infinite product measures (`MeasureTheory.Measure.infinitePi`) on `(ℤ × ℤ) → GenLocalLabel` and `(ℤ × ℤ) → BondLocalLabel` wrapped in `MeasureTheory.ProbabilityMeasure`, probabilistic cellular automata via `ProbabilityTheory.Kernel` and `PMF`, and PCA ergodicity via weak convergence on `ProbabilityMeasure (ℤ → A)` (`TopologicalSpace.MetrizableSpace`, `Filter.Tendsto`).
- **Source discrepancies resolved unconditionally**: All main theorems and section results hold as stated. Minor coefficient misprints in compiled Section 9 Eqs. `(9.1)` and `(9.8)` (`L1387`, `L1424`), Lemma 8.5 Eq. `(8.22)` (the `A_5` bound, `L932` equality vs proof `≤`), a sign-change threshold nuance at `0.157175` in Section 9.3 (`L1774`), the small-parameter threshold gap in the source proof of Corollary 2.1 (`L325–338`), and boundary/global regime-disjointness prose notes (`L115–118`, `L316`) are explicitly documented with verified Lean counterexamples and repaired unconditional proofs in [Formalization Notes](#formalization-notes).
- **Root namespace**: All declarations reside strictly inside `Papers.arxiv_2405_12199`, re-exported via `Papers/arxiv-2405.12199.lean`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2405.12199.lean` | Root umbrella re-exporting all 16 leaves. |
| `Papers/arxiv-2405.12199/Defs.lean` | Alphabets `GameState` ($\mathcal{A} = \{L,W\}$), `EnvelopeState` ($\hat{\mathcal{A}} = \{L,D,W\}$), `envelopeEncode`, parameter spaces $\Theta$ (`InGenParamSpace`) and $\Theta'$ (`InBondParamSpace`), regimes `GenUniversalCond`, `GenRegime1`–`GenRegime4`, `BondRegime1Ineq`, `BondRegime2`, `BondRegime3`, general `DeterministicCA` / `ProbCellularAutomaton`, `OneDimPCA`, and `OneDimPCA.isErgodic_toProbCA_iff`. |
| `Papers/arxiv-2405.12199/CylinderPCA.lean` | Spatial shift `shift1D`, reflection `reflect1D`, `IsTransReflInvariant`, consecutive cylinder calculus `cylProb` (Section 8 Lemmas 8.1–8.2), concrete PCAs `genEnvPCA` ($\widehat{G}_{p,q,r}$), `genBasePCA` ($G_{p,q,r}$), `bondEnvPCA` ($\widehat{E}_{r',s'}$), `bondBasePCA` ($E_{r',s'}$), Sections 1.2 & 3.3 reductions (`fourParamEnvTrans_eq_genEnvTrans`, `bondEnvPCA_eq_genEnvPCA`), and Section 3.4 Dobrushin threshold characterizations. |
| `Papers/arxiv-2405.12199/GenPolyBounds.lean` | Generalized weight polynomial coefficients, dissipation coefficient bounds on $[0, 1/50]^3$, pairwise disjointness of `GenRegime1`–`GenRegime4`, simplified sub-regimes `(1.1)` and `(1.2)`, equal-parameter ray, and $r = 0$ reduction. |
| `Papers/arxiv-2405.12199/BondPolyB1B3.lean` | Bond `(B1)` cubic transformation (`BondTransformedIneq`), Section 9.2 step bounds, and Section 9.4 symmetric `(B3)` degree-10 Bernstein certificate (`bondB3PolyLWD_neg`). |
| `Papers/arxiv-2405.12199/BondPolyB2.lean` | Section 9.3 `(B2)` Bernstein negativity certificates across $[0.4564, 1]$, $(0.201383, 0.4564]$, and $(0.157175, 0.201383]$ (`bondB2PolyLD_sub_neg`), plus positive witness `bondB2PolyLD_pos_at_1571752`. |
| `Papers/arxiv-2405.12199/GameBoards.lean` | Lattice moves, site/edge labels, i.i.d. product board measures `genBoardMeasure` and `bondBoardMeasure`, and coordinate/edge independence proofs. |
| `Papers/arxiv-2405.12199/GameDeterminacy.lean` | Perfect-information sequential play strategies, finite-horizon minimax predicates `latticeWinBy` / `latticeLoseBy`, determinacy equivalence, local recurrence bridge `gOutcome_eq_local`, and outcome measurability. |
| `Papers/arxiv-2405.12199/GameRecurrence.lean` | Game outcome predicates (`GenPlayer1Wins`, `GenPlayer2Wins`, `GenIsDraw`, `BondPlayer1Wins`, `BondPlayer2Wins`, `BondIsDraw`) and Section 6.1–6.2 local recurrences (`genOutcome_eq_localGenRule`, `bondOutcome_eq_localBondRule`). |
| `Papers/arxiv-2405.12199/GameBridge.lean` | Diagonal slice laws `genDiagLaw` and `bondDiagLaw`, Section 7 stationarity and spatial invariance (`genDiagLaw_isStationary`, `bondDiagLaw_isStationary`, `genDiagLaw_isTransReflInvariant`, `bondDiagLaw_isTransReflInvariant`), and zero-draw equivalences (`genDrawProb_eq_cylProb_D`, `genAllVerticesNoDraw_iff_cylProb_D_eq_zero`, and bond counterparts). |
| `Papers/arxiv-2405.12199/GeneralizedWeight.lean` | Section 8.3 pushforward expansions (`genEnvPCA_cylProb_D`, `genEnvPCA_cylProb_WD`, `genEnvPCA_cylProb_LWD_eq_sum_blocks`), Lemma 8.5 Eq. `(8.22)` counterexample `not_genLWDBlock5_literal_eq`, and Lemma 8.6 lower bounds. |
| `Papers/arxiv-2405.12199/GenWeightTheorem.lean` | Generalized weight functions $w_0, w_1$, step-9 inequality `(8.64)`, final generalized weight inequality `(8.10)`, unconditional $r = 0$ theorem (`genEnvPCA_zero_edge_stationary_cylProb_D_eq_zero`), and **Theorem 4** (`theorem_generalized_envelope_PCA_D`). |
| `Papers/arxiv-2405.12199/BondWeightB1.lean` | Section 9.2 `(B1)` weight function `bondB1Weight`, pushforward inequality `bondB1Weight_step_le`, `bondEnvPCA_stationary_cylProb_D_eq_zero_B1`, and Eq. `(9.1)` counterexamples `not_bondB1_literal_eq_8_1` and `not_bondB1_literal_eq_9_1`. |
| `Papers/arxiv-2405.12199/BondWeightB2.lean` | Section 9.3 `(B2)` piecewise weight functions `bondB2WeightSub1`–`3`, Eq. `(9.8)` counterexample `not_bondB2_literal_eq_8_8_at_four_twentyfifths`, and `bondEnvPCA_stationary_cylProb_D_eq_zero_B2`. |
| `Papers/arxiv-2405.12199/BondWeight.lean` | Section 9.4 symmetric `(B3)` weight function `bondB3Weight`, `bondB3Weight_step_le`, `bondEnvPCA_stationary_cylProb_D_eq_zero_B3`, and **Theorem 5** (`theorem_bond_envelope_PCA_D`). |
| `Papers/arxiv-2405.12199/ErgodicityEquiv.lean` | Clamping maps, monotone coupling `coupledStep`, weak-convergence characterization `tendsto_iff_forall_wordCyl`, **Lemma 7.1** (`genEnvPCA_isErgodic_iff`, `bondEnvPCA_isErgodic_iff`), finite-horizon truncation, and **Theorem 6** (`genNoDraw_iff_isErgodic`, `bondNoDraw_iff_isErgodic`). |
| `Papers/arxiv-2405.12199/MainResults.lean` | **Theorem 1** (`theorem_three_parameter`, `theorem_three_parameter_unique_regime`), **Corollary 2.1** (`corollary_site_percolation_zero_edge`), **Theorem 2** (`theorem_two_parameter`), **Theorem 3** (`theorem_PCAs`), Section 1 boundaries and simplified sub-regimes (`genSimplifiedSubregime2_boundary_fails_regime4`), Section 1.2/3.3 reduction properties, Section 3.4 Dobrushin comparisons, `genRegimes_not_disjoint_on_full_paramSpace`, and `all_regimes_nonvacuous`. |

## Key Formalized Results

- **Theorem 1** (`theorem_three_parameter`, `theorem_three_parameter_unique_regime`, `genRegime_exists_unique_iff`): For $\varepsilon_1 = \varepsilon_2 = \varepsilon_3 = 1/50$, every $(p, q, r) \in \Theta$ with $p \le \varepsilon_1$, $q \le \varepsilon_2$, $r \le \varepsilon_3$ satisfying `GenUniversalCond` and (uniquely) one of `GenRegime1`–`GenRegime4` has zero draw probability from $(0, 0)$ and almost surely from every vertex of $\mathbb{Z}^2$.
- **Corollary 2.1** (`corollary_site_percolation_zero_edge`): Unconditional Holroyd–Marcovici–Martin $r = 0$ theorem for every $(p, q, 0) \in \Theta$.
- **Theorem 2** (`theorem_two_parameter`): Zero draw probability in the bond percolation game across `(B1)` ($r', s' \le 1/50$ and `BondRegime1Ineq`), `(B2)` ($s' = 0$, $r' > 0.157175$), and `(B3)` ($r' = s' \ge 0.10883$).
- **Theorem 3** (`theorem_PCAs`, `theorem_PCAs_generalized`, `theorem_PCAs_bond`): Ergodicity of $G_{p,q,r}$, $\widehat{G}_{p,q,r}$, $E_{r',s'}$, and $\widehat{E}_{r',s'}$ (in both 1D and general $d = 1$ `ProbCellularAutomaton` form) across all regimes of Theorems 1 and 2.
- **Theorems 4, 5, 6 & Lemma 7.1**: `theorem_generalized_envelope_PCA_D`, `theorem_bond_envelope_PCA_D`, `genNoDraw_iff_isErgodic`, `bondNoDraw_iff_isErgodic`, `genEnvPCA_isErgodic_iff`, `bondEnvPCA_isErgodic_iff`.
- **Boundary transitions, reductions & Dobrushin comparisons**: `genOrigin_draw_prob_one`, `bondOrigin_draw_prob_one`, `genBoundary_add_eq_one`, `genBoundary_r_eq_one`, `bondBoundary_add_eq_one`, `simplified_gen_regime_1`, `simplified_gen_regime_4`, `simplified_gen_equal_ray`, `simplified_bond_regime_1`, `fourParam_reduction_properties`, `bondRegime2_strictly_improves_dobrushin`, `bondRegime3_strictly_improves_dobrushin`, and `all_regimes_nonvacuous`.

## Formalization Notes

Source checked: `Revised_version_25th_August_2025.tex` (`arXiv:2405.12199`).

All main theorems, corollaries, lemmas, and propositions in the paper hold unconditionally and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The following local algebraic misprints, statement-vs-proof slips, and proof-scope discrepancies in the compiled TeX source were identified during formalization, verified with explicit Lean counterexamples, and repaired in full.

### 1. Compiled Section 9 Eq. `(9.1)` sign discrepancy in regime `(B1)` (`Revised_version_25th_August_2025.tex:1387–1392`)

- **Compiled source**: Compiled Section 9.1 Eq. `(9.1)` (the `q = 0` final weight function, `Revised_version_25th_August_2025.tex:1387–1388`) writes `-2(2s' - s'^2)(1 - s')` inside the braced polynomial multiplying `-(1 - r' - s') \mu(LD)` (contributing `+2(2s' - s'^2)(1 - s')(1 - r' - s') \mu(LD)` to `w(\mu)`), and Eq. `(9.2)` (the `q = 0` final weight inequality, `L1392`) claims `w(\widehat{E}_{r',s'}\mu) \le w(\mu) - c\,\mu(DD)` with `c = (1 - r' - s')((1 - s')(2s' - s'^2) - r')^2 / (1 - s')`.
- **Discrepancy**: In the Section 9.2 derivation at Eq. `(9.21)` (`L1516`, via Eqs. `(9.15)` and `(9.20)` at `L1470–1511`), under `p = 2s' - s'^2` and `r = r' / (1 - s')`, the corresponding term inside `{...}` is `+2p`, giving `+2(2s' - s'^2)(1 - s')` (contributing `-2(2s' - s'^2)(1 - s')(1 - r' - s') \mu(LD)`). With the opposite sign printed at `L1387`, Eq. `(9.2)` fails across regime `(B1)` for arbitrarily small open parameter thresholds.
- **Verified counterexamples**:
  - `Papers.arxiv_2405_12199.not_bondB1_literal_eq_8_1` (`BondWeightB1.lean`, naming suffix `_8_1` from pre-revision section numbering of Eq. `(9.1)`) refutes literal Eq. `(9.1)` at `(r', s') = (1/10000, 1/50) \in \Theta'` (`r', s' \le 1/50`, `BondRegime1Ineq`) on the 3-periodic translation- and reflection-invariant probability measure supported on cyclic shifts of `(W, W, D)`.
  - `Papers.arxiv_2405_12199.not_bondB1_literal_eq_9_1` (`BondWeightB1.lean`) strengthens this to every pair of open thresholds `\varepsilon_1, \varepsilon_2 \in (0, 1)`, exhibiting `0 < r' \le \varepsilon_1` and `0 < s' \le \varepsilon_2` inside `\Theta'` satisfying `BondRegime1Ineq r' s'` where the literal Eq. `(9.1)` weight violates Eq. `(9.2)` on the same 3-periodic invariant measure.
- **Repair**: `Papers.arxiv_2405_12199.bondB1Weight` implements the Section 9.2 derived formula from `L1516`, and `Papers.arxiv_2405_12199.bondB1Weight_step_le` proves Eq. `(9.2)` across the small-parameter `(B1)` regime (`r', s' \le 1/50`).

### 2. Compiled Section 9 Eq. `(9.8)` polynomial misprint, `L1774` sign threshold, and inline proof typos in regime `(B2)` (`Revised_version_25th_August_2025.tex:1424, 1774, 1784, 1799`)

- **Compiled source**:
  1. Eq. `(9.8)` (`Revised_version_25th_August_2025.tex:1424–1425`, repeated at `L1799`) prints the `\mu(LD)` coefficient as `r'(2 - 16r' + 20r'^2 + 7r'^3 - 42r'^4 + 51r'^5 - 35r'^6 + 7r'^7 + 13r'^8 - 14r'^9 + 6r'^10 - r'^11)`.
  2. Line `1774` asserts that the derived polynomial `r'(2 - 16r' + 21r'^2 + 4r'^3 - 39r'^4 + 50r'^5 - 35r'^6 + 7r'^7 + 13r'^8 - 14r'^9 + 6r'^10 - r'^11)` from Eq. `(9.56)` (`L1767`) and Eq. `(9.58)` (`L1792`) is strictly negative for all `r' > 0.157175`.
  3. Minor unnumbered inline proof typos in Section 9: Eq. `(9.57)` (the `q = 0` pushforward of `LWLD`, `L1784`) prints `\mu(WWWLD)` instead of `\mu(WWLDD)` (correctly written at `L1780` and `L1788`); `L1429` prints `(1-p)` instead of `(1-r')` in `r'^3(1-p)\mu(LDL)`; and `L1621` prints `-2r(1-r')^2\mu(LDW)` instead of `-2r'(1-r')^2\mu(LDW)`.
- **Discrepancies**:
  1. The printed polynomial in `L1424` and `L1799` (`20r'^2 + 7r'^3 - 42r'^4 + 51r'^5`) differs from the derived polynomial in `L1767` and `L1792` (`21r'^2 + 4r'^3 - 39r'^4 + 50r'^5`, formalized as `Papers.arxiv_2405_12199.bondB2PolyLD`) and violates Eq. `(9.8)` on `(0.157175, 0.201383]`.
  2. Even for the derived polynomial `bondB2PolyLD`, the unique root in `(0.15, 0.20)` lies near `0.157175398`, so `bondB2PolyLD` is strictly positive on `(0.157175, 0.157175398)`.
- **Verified counterexamples**:
  - `Papers.arxiv_2405_12199.not_bondB2_literal_eq_8_8_at_four_twentyfifths` (`BondWeightB2.lean`, naming suffix `_8_8` from pre-revision section numbering of Eq. `(9.8)`) shows that at `r' = 4/25 \in (0.157175, 0.201383]` on the 6-periodic translation- and reflection-invariant probability measure supported on cyclic shifts of `(W, L, D, D, L, W)`, the literal Eq. `(9.8)` inequality (`L1424`) fails.
  - `Papers.arxiv_2405_12199.bondB2PolyLD_pos_at_1571752` (`BondPolyB2.lean`) proves `0 < bondB2PolyLD (1571752 / 10000000)` at `0.1571752 > 0.157175`.
- **Repair**: Retaining a `-(1/5000)\mu(LD)` portion from the strictly negative discarded cylinder terms (`\gamma_2, \gamma_3, \gamma_4, \alpha_3, \beta_2`) in Eq. `(9.58)` (`L1792`) produces the sharp inequality `w_4(\widehat{E}_{r',0}\mu) \le w_4(\mu) + (bondB2PolyLD(r') - 1/5000)\mu(LD) - r'^2\mu(DDD)` (`Papers.arxiv_2405_12199.bondB2WeightSub3_step_le`). By `Papers.arxiv_2405_12199.bondB2PolyLD_sub_neg`, `bondB2PolyLD(r') - 1/5000 < 0` on all of `(0.157175, 0.201383]`, proving `Papers.arxiv_2405_12199.bondEnvPCA_stationary_cylProb_D_eq_zero_B2` and Theorem 2 `(B2)` in full.

### 3. Compiled Section 8 Lemma 8.5 Eq. `(8.22)` (the `A_5` bound) equality-vs-inequality misprint (`Revised_version_25th_August_2025.tex:932, 1012–1014`)

- **Compiled source**: In the statement of Lemma 8.5, Eq. `(8.22)` (the `A_5` bound, `Revised_version_25th_August_2025.tex:932`) prints an exact equality `A_5 = (1-p)p(1-p-q)r(1-r)\mu(WDL)`.
- **Discrepancy**: In the proof of Lemma 8.5 (`L1012–1014`), the paper computes `A_5 = (1-p)p(1-p-q)r(1-r)\mu(WDL) - pr(1-p-q)^2(1-r)^2\mu(DWDL) - (1-p)p(1-p-q)r(1-r)\mu(LWDL) \le (1-p)p(1-p-q)r(1-r)\mu(WDL)` and concludes by proving the `A_5` bound as `≤`. Whenever `p, r, 1 - p - q > 0` and `\mu(DWDL) + \mu(LWDL) > 0`, the two subtracted terms are strictly positive and literal `=` fails.
- **Verified counterexample**: `Papers.arxiv_2405_12199.not_genLWDBlock5_literal_eq` (`GeneralizedWeight.lean`) constructs `(p, q, r) = (1/100, 1/100, 1/100) \in \Theta \cap (0, 1/50]^3` satisfying `GenUniversalCond` and `GenRegime2`, together with the 6-periodic translation- and reflection-invariant probability measure supported on cyclic shifts of `(L, W, D, L, D, W)`, for which `genLWDBlock5 p q r \mu = 0 < (1-p)p(1-p-q)r(1-r)\mu(WDL)`.
- **Repair**: `Papers.arxiv_2405_12199.genLWDBlock5_le` (`GeneralizedWeight.lean`) proves the sharp `≤` bound matching `L1012–1014`, from which `genEnvPCA_cylProb_LWD_le` and Theorem 4 follow unconditionally.

### 4. Corollary 2.1 proof threshold gap (`Revised_version_25th_August_2025.tex:325–338`)

- **Compiled source**: Corollary 2.1 (`Revised_version_25th_August_2025.tex:325–327`) states that for `r = 0` and `p + q > 0`, the generalized percolation game results in a draw with probability `0`. Its proof (`L328–338`) reduces both cases (`p \le q` and `p > q`) to Theorem 1 (`L196–233`), invoking `p, q \le 1/2` (`L329`) and Theorem 1's small-parameter upper bounds `p \le \epsilon_1, q \le \epsilon_2` (`\epsilon_1 = \epsilon_2 = 1/50` at `L307`, or `\epsilon_1, \epsilon_2 \in (0, 1)` in Theorem 1).
- **Discrepancy**: Theorem 1's small-parameter hypotheses exclude valid parameter triples in `\Theta` with `r = 0` (and `L329`'s `p, q \le 1/2` restriction likewise fails across all of `{(p, q, 0) \in \Theta : p + q > 0}`).
- **Verified witness**: `Papers.arxiv_2405_12199.site_percolation_exceeds_open_thresholds` (`MainResults.lean`) exhibits `(0, 1, 0) \in \Theta` (exceeding every `\epsilon_2 \in (0, 1)`) and `(1/4, 3/4, 0) \in \Theta` (exceeding `1/2`).
- **Repair**: The corollary statement itself holds across all `(p, q, 0) \in \Theta` and is proved directly and unconditionally via `Papers.arxiv_2405_12199.genEnvPCA_zero_edge_stationary_cylProb_D_eq_zero` (`GenWeightTheorem.lean`) and `Papers.arxiv_2405_12199.corollary_site_percolation_zero_edge` (`MainResults.lean`) without small-parameter thresholds.

### 5. Section 1 `(1.2)` boundary and Section 2 global regime-disjointness prose (`Revised_version_25th_August_2025.tex:115–118, 316`)

- **Compiled source & discrepancies**:
  1. Section 1 (`L115–118`) describes Eq. `(1.2)` (`q + r \le p` and `5q \ge 4r`) as a stronger version of `(2.1)` and `(2.5)`, whereas along the boundary `r = 0, p = q > 0` the strict inequality `q + r(1 - p - q) < p` of Eq. `(2.5)` fails and the parameter triple instead satisfies Eq. `(2.2)`. Verified by `Papers.arxiv_2405_12199.genSimplifiedSubregime2_boundary_fails_regime4` (`MainResults.lean`) at `(1/100, 1/100, 0)`.
  2. Section 2 (`L316`) asserts that no `(p, q, r) \in \Theta` satisfies more than one of `(2.2)–(2.5)`. Outside the small-parameter cube `[0, 1/50]^3`, this fails at `(3/4, 1/4, 0) \in \Theta`, which satisfies `GenUniversalCond`, `GenRegime1`, and `GenRegime4`. Verified by `Papers.arxiv_2405_12199.genRegimes_not_disjoint_on_full_paramSpace` (`MainResults.lean`).
- **Repair**: `Papers.arxiv_2405_12199.genSimplifiedSubregime2` (`GenPolyBounds.lean`) proves `GenUniversalCond p q r ∧ (GenRegime1 p q r ∨ GenRegime4 p q r)` under `(1.2)` (yielding draw probability `0` and ergodicity in `simplified_gen_regime_4`), and `genRegime_exists_unique_iff` / `theorem_three_parameter_unique_regime` (`MainResults.lean`) establish exact pairwise disjointness across the full small-parameter cube `[0, 1/50]^3`.
