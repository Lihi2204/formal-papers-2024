# Formalization of Grama & Nussbaum (`arXiv:2412.15043v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ion Grama and Michael Nussbaum, *A functional Hungarian construction for sums of independent random variables* (*Ann. I.H.Poincaré-PR* 38, 6 (2002) 923–957; posted as `arXiv:2412.15043v1` in December 2024).

All declarations in `Papers/arxiv_2412_15043/` live inside `namespace Papers.arxiv_2412_15043`, compile with zero `sorry`s, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). There are no figures in the source paper, no open-conjecture axioms, and no external axiomatized pillars.

## Formalization Notes

### Source Notes & Formalization Notes (`arXiv:2412.15043v1`)

All references below refer to the compiled LaTeX source `main.tex` (`arXiv:2412.15043v1`, I. Grama and M. Nussbaum, *A functional Hungarian construction for sums of independent random variables*, *Ann. I.H.Poincaré-PR* 38, 6 (2002) 923–957). Every theorem and proposition in the paper is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the items below record statement or proof typos in `main.tex` together with compiling standard-Lean-axiom counterexamples and verified repairs.

### 1. Remark 2.3 (`main.tex:503`)

- **Compiled source**: Writes `λ ≤ c / C_{max} ≤ c (E' X_i^2)^{-1/2}` under `E' X_i^2 ≤ C_{max}` (or `λ_n^2 C_{max}` with `λ_n ≤ 1`).
- **Note**: For `0 < C_{max} < 1` and `0 < v ≤ C_{max}`, `c / C_{max} > c / √v`. The intended upper bound is `c / √C_{max}`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2412_15043.remark_S_for_norm_raw_counterexample` proves that for every `c > 0`, taking `v = C_{max} = 1 / 4` yields `¬ (c / C_{max} ≤ c * v ^ (-1 / 2))`.
  - `Papers.arxiv_2412_15043.remark_S_for_norm` proves `1 / (8 * √C_{max}) ≤ 1 / (8 * √v)` whenever `v ≤ r^2 C_{max}` with `0 < r ≤ 1`, ensuring `HasSakhanenkoCond (gaussianReal 0 v.toNNReal) λ'` for all `0 < λ' ≤ λ ≤ 1 / (8 * √C_{max})`.

### 2. Proposition 4.2 (`main.tex:684–685, 701–703`)

- **Compiled source**: Lines 684–685 define `B_i = E' X_i^2` (variances) in `α_1 = B_1 / B_2`, `α_2 = B_2 / B_1`, `α_0 = α_1 + α_2`, and `V_0 = α_2 N_1 - α_1 N_2`. Lines 701–703 print `T_0` for `\widetilde{T}_0` and `\widetilde{X}_2 = α_0^{-1}(\widetilde{T}_0 - α_2 \widetilde{X}_0)`.
- **Note**: (a) Using variance ratios instead of standard-deviation ratios `√(v_1 / v_2)` and `√(v_2 / v_1)` breaks orthogonality/independence of `N_0 = N_1 + N_2` and `V_0` whenever `v_1 ≠ v_2`. (b) Subtracting in reverse order yields `-\widetilde{X}_2`, violating both `\widetilde{X}_1 + \widetilde{X}_2 = \widetilde{X}_0` and marginal law equality for asymmetric distributions.
- **Counterexample and formalization**:
  - `Papers.arxiv_2412_15043.prop_R_Q1_raw_counterexample` exhibits explicit counterexamples to both slips: for `(v_1, v_2) = (1, 4)`, raw `V_0` has `∫ N_0 V_0 ∂P = 3 ≠ 0` (`¬ IndepFun N_0 V_0 P`); on asymmetric `{2, -1}` summands with weights `(1/3, 2/3)`, raw `\widetilde{X}_2` assigns mass `2/3` to `1` while `X_2` assigns `0`, violating both `HasLaw` and `\widetilde{X}_1 + \widetilde{X}_2 = \widetilde{X}_0`.
  - `Papers.arxiv_2412_15043.prop_R_Q1` formalizes the amended statement with standard-deviation ratios and `\widetilde{X}_2 = α_0^{-1}(α_2 \widetilde{X}_0 - \widetilde{T}_0)`.

### 3. Auxiliary Construction — Lemma 5.6 (`main.tex:1018–1056, 1197–1205`)

- **Compiled source**: Lemma 5.6 (`main.tex:1048–1056`) states backward conditional quantile reconstruction of `ξ̃_1, ..., ξ̃_n` from `\widetilde{S}_n` and `(η_1, ..., η_n)` without assuming independence between `\widetilde{S}_n` and `(η_1, ..., η_n)`. Section 5.2.3 (`main.tex:1197–1205`) applies this construction with `\widetilde{S}_n = \widetilde{Y}_{m,j}^m`, which depends measurably on `∑_{i ∈ I_{m,j}^m} W_i^m`, alongside the same raw normals `(W_i^m)`.
- **Note**: When `\widetilde{S}_n` depends on `∑_i η_i`, the raw backward quantile transformation fed with `(η_i)` does not preserve the marginal laws `ξ_i`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2412_15043.aux_raw_counterexample` proves on `(gaussianReal 0 1).prod (gaussianReal 0 1)` with `ξ_0 = η_0`, `ξ_1 = η_1`, and `\widetilde{S} = η_0 + η_1` that raw `ξ̃_1` satisfies `ξ̃_1 = (η_0 + η_1)/2 + (1/√2) η_1` a.e., has second moment `1 + 1 / √2 ≠ 1`, and fails `HasLaw ξ̃_1 (gaussianReal 0 1) P`.
  - `Papers.arxiv_2412_15043.lemma_AUX_CNSTR` records the clean statement with explicit `IndepFun Stilde ζ P`, and `Papers.arxiv_2412_15043.lemma_AUX_CNSTR_orthGauss` repairs the Section 5.2.3 step using Gram–Schmidt orthogonalized Gaussians `auxOrthGauss` independent of `∑_i η_i`.

### 4. Level `m = 0` Smoothness in Lemma 5.11 (`main.tex:1308–1364`)

- **Compiled source**: Lemma 5.11 asserts `Y_{k,j}^m ∈ \mathfrak{D}(r)` (which includes characteristic-function integrability (4.3) / `IsSmoothSakhanenkoSum`) for all `m = 0, ..., M` and `k = 0, ..., m`, claiming in the proof that every block `I_{k,j}^m` contains at least one even index from `J_m^2`.
- **Note**: At `m = 0`, `J_0^2 = ∅`, so `I_{0,1}^0` contains only odd indices carrying unsmoothed original variables `X_i`. When the `X_i` are discrete, `Y_{0,1}^0` has a purely atomic distribution and cannot satisfy (4.3).
- **Counterexample and formalization**:
  - `Papers.arxiv_2412_15043.lemma_L_B3_m0_counterexample` constructs `10` i.i.d. symmetric Rademacher `±1` random variables satisfying all Section 2/5.1 hypotheses (`C_{min} = 1/2`, `C_{max} = 2`, `r = 1`, `λ = 1/4`, `n_{min} = 9 < 10 = n`, `M = 0`) for which `mainSourceBlock ... 0 0 0` has an atom of mass `(1/2)^{10}` at `10`, giving a counterexample to `IsSmoothSakhanenkoSum` for all `λ_0, μ_0`.
  - `Papers.arxiv_2412_15043.lemma_L_B3_sakhanenko` proves Sakhanenko membership `IsSakhanenkoSum` for all `0 ≤ m ≤ M`, and `Papers.arxiv_2412_15043.lemma_L_B3_smooth` proves `IsSmoothSakhanenkoSum` for all `1 ≤ m ≤ M`. Both `lemma_L_B4` (`c_3 ≤ B_{0,1}^0` excludes `m = 0`) and `lemma_L_B5` (`k < m` enforces `1 ≤ m`) hold without restriction.

### 5. Minor Typographical Slips in Statements and Proofs

- **Section 5.1 & 5.2.1 (`main.tex:806, 835, 863, 871, 990, 995`)**: `β_m` writes `t_{n_m}^n` for `t_{n_m}^m`; line 835 repeats `I_{k+1,2j-1}^m + I_{k+1,2j-1}^m` for `I_{k+1,2j-1}^m + I_{k+1,2j}^m`; Propositions 5.2 and 5.3 state `k = 0, ..., M - 1` instead of `k = 0, ..., m - 1`; and Lemma 5.5 (and its restatement in Section 6.1, `main.tex:1478`) writes `k = 0, ..., m` instead of `k = 0, ..., m - 1`. Formalized with exact ranges `k < m` in `DyadicBlocking.lean` and `DyadicScheme.lean`.
- **Lemma 5.13 proof (`main.tex:1447`)**: Prints `B^2 = B_1 B_2 / B_0` alongside `B_1^2 = B_{k+1,2j-1}^m`, `B_2^2 = B_{k+1,2j}^m`, `B_0^2 = B_1^2 + B_2^2`, whereas the Section 4 definition `B = B_1 B_2 / B_0` (with standard deviations) gives `B^2 = B_1^2 B_2^2 / B_0^2`. Formalized accurately in `QuantileInequalities.lean`.
- **Section 6.1 & Appendix (`main.tex:1516–1601, 1638–1702, 2182, 2252, 2273`)**: Minor slips in intermediate displays: Lemma 6.2 prints `Y_{k,j}^m` without tilde, `E(...)` for `P(...)`, and uses `λ/3` without recording the normal-variable constraint `min {λ, (8 √C_{max})^{-1}}`; the proof of Lemma 6.3 omits the factor `2` inside the Cauchy–Schwarz step (`main.tex:1555`, yielding `exp{4 t^2 B_{k,j}^m}` directly, though the literal stated inequality with `exp{t^2 B_{k,j}^m}` holds unconditionally via Lemma 6.4) and prints `J_{k+1,2j-1}^m` for `I_{k+1,2j-1}^m` (`main.tex:1579`); Lemma 6.4 repeats index `2j-1` and writes `c_6` for `c_{10}`; Lemma 7.2 prints `λ ≥ 0` while using `4 c_1 / λ^2` (requiring `λ > 0`); and Lemma 7.3 omits normalizing `B_n` factors inside proof lines `2252, 2273`. All theorems (with `0 < λ` in `lemma_L_A2`, and exact `exp{t^2 B_{k,j}^m}` in `lemma_exp_bound`) are proved cleanly in `ExpMoments.lean` and `ExpBasicBound.lean`.
- **Propositions 6.6 and 6.7 (`main.tex:1890, 1902, 1934, 1995, 2034–2046, 2072–2073, 2095–2113`)**: Proposition 6.6 (`1890`) prints `#J_m ≤ 2^{m+1}` (true bound `#J_m < n_{min} 2^{m+1}`, `blockIndices_card_lt`); Proposition 6.7 (`1902`) states `1 ≤ m ≤ M` (holds for `m = 0` too); line `1934` omits `|·|` on `c_0(g)`; lines `1995` and `2034–2046` have reversed `S - \widetilde{S}` vs `\widetilde{S} - S` signs and sign inconsistencies in `U_k^2`, `U_k^3`, and `U_k^4`; lines `2072–2073` drop the factor `2` in the exponents on the right-hand side of the displayed bound in the proof of Proposition 6.7; and lines `2095, 2097, 2107, 2113` write `2^{-k/2}` for `2^{-k}`. Proved in `HaarMGFLeft.lean` and `HaarMGFRight.lean`.

## Source & Attribution

- **Title**: *A functional Hungarian construction for sums of independent random variables*
- **Author(s)**: Ion Grama, Michael Nussbaum
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.15043v1 (`arXiv:2412.15043v1`, posted December 2024; originally published in *Ann. I.H.Poincaré-PR* 38, 6 (2002) 923–957)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

The formalization covers every definition, construction, lemma, proposition, remark, and main theorem in `main.tex` (Sections 2–7) on canonical probability spaces, Gaussian laws (`ProbabilityTheory.gaussianReal`), Haar expansions, and Sakhanenko/KMT quantile couplings (`ProbabilityTheory.HasSakhanenkoCond`, `ProbabilityTheory.IsSakhanenkoSum`, `ProbabilityTheory.IsSmoothSakhanenkoSum`):

- **Main exponential-moment and tail theorems (Section 2)**:
  - `Papers.arxiv_2412_15043.theorem_T3` (Theorem 2.2): functional Hungarian exponential-moment bound under Sakhanenko's condition with sequence parameter `λ_n ≤ λ`, showing the coupled independent sequence `Xtilde` is a measurable function `Φ` of the Gaussian sequence `N`.
  - `Papers.arxiv_2412_15043.theorem_T1` (Theorem 2.1): uniform large-deviation tail inequality over the $1/2$-Hölder ball `holderHalfBall L`.
  - `Papers.arxiv_2412_15043.theorem_T3_2` (Theorem 2.3): rescaled form under variance bounds `λ_n^2 C_min ≤ E' X_i^2 ≤ λ_n^2 C_max` (`0 < λ_n ≤ 1`), proved for `n ≥ n_min` via the dyadic construction and for `2 ≤ n < n_min` via direct coordinatewise 1D quantile coupling (`errorSum_finite_mgf_le`).
  - `Papers.arxiv_2412_15043.cramer_implies_hasSakhanenkoCond` and `Papers.arxiv_2412_15043.theorem_cramer_functional_kmt` (Theorem 2.4): reduction from Cramér's exponential moment bound `E' exp(C₁ |X_i|) ≤ C₂` to Sakhanenko's condition with explicit parameter `min (C₁ / 2) (C_min * C₁^3 / (48 * C₂))` and resulting tail inequality.
  - `Papers.arxiv_2412_15043.remark_S_for_norm` and `Papers.arxiv_2412_15043.remark_S_for_norm_raw_counterexample` (Remark 2.3): repaired variance-scale bound `1 / (8 √C_max) ≤ 1 / (8 √v)` with counterexample when `0 < C_max < 1`.
  - `Papers.arxiv_2412_15043.mainResults_nonvacuity`: concrete joint witness on `(Fin 2 → ℝ, Measure.pi fun _ ↦ gaussianReal 0 1)` with `f x = √x - 1 / 2` jointly instantiating `theorem_T1`, `theorem_T3`, `theorem_T3_2`, and `theorem_cramer_functional_kmt`.

Note on conventions: `HasSakhanenkoCond (P'.map (X i)) lam_n` packages probability normalization, centeredness (`∫ x, x ∂ν = 0`, together with first- and second-moment integrability), and positive variance (`0 < ∫ x, x^2 ∂ν`) alongside Sakhanenko's third-absolute-moment exponential inequality. The main theorems prove the bounds uniformly including boundary cases (`C_min ≤ C_max`, `0 ≤ L`, `lam_n ≤ lam`, and all `x : ℝ`), strictly generalizing the paper's strict inequalities. Several minor typographical slips in intermediate statements and proofs of `main.tex` are recorded with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2412_15043.lean` — Umbrella module re-exporting all 15 sub-modules.
- `Papers/arxiv_2412_15043/Defs.lean` — Uniform grid `designPoint` and $1/2$-Hölder ball `holderHalfBall` with regularity and witness lemmas (Section 2).
- `Papers/arxiv_2412_15043/Haar.lean` — Dyadic intervals, Haar basis, truncated expansions `truncHaar`, and uniform/coefficient bounds `prop_P_HE1`, `prop_P_HE2` (Section 3).
- `Papers/arxiv_2412_15043/QuantileWrappers.lean` — 1D and conditional quantile coupling wrappers `lemma_L_Q1`, `prop_R_Q1`, `lemma_L_Q2`, and `prop_R_Q1_raw_counterexample` (Section 4).
- `Papers/arxiv_2412_15043/DyadicBlocking.lean` — Minimum block size `minBlockSize`, dyadic blocking sets `blockIndices`, time-change maps `blockTimeScale`/`blockTimeInv`, and block variance estimates `prop_IMKJ`, `prop_P_B1`, `prop_P_B2` (Section 5.1).
- `Papers/arxiv_2412_15043/DyadicScheme.lean` — Top-down KMT dyadic quantile scheme `dyadicCoupledSum`/`dyadicCoupledDiff`, `lemma_L_B1`, `lemma_L_B2`, and smooth kernel bridge (Section 5.2.1).
- `Papers/arxiv_2412_15043/AuxConstruction.lean` — Auxiliary backward conditional quantile construction `lemma_AUX_CNSTR`, Gram–Schmidt orthogonalization repair `lemma_AUX_CNSTR_orthGauss`, and `aux_raw_counterexample` (Section 5.2.2).
- `Papers/arxiv_2412_15043/MainConstruction.lean` — Smoothed product arrays `mainSourceElem`, depth-indexed KMT coupling step `mainStep_cnstr` (Section 5.2.3).
- `Papers/arxiv_2412_15043/MainConstructionProps.lean` — Correctness `lemma_CNSTR`, `prop_P_Q3`, final coupled sequence `mainConstructed`, `prop_P_BC1`, and `prop_P_R1` (Sections 5.2.3–5.3).
- `Papers/arxiv_2412_15043/QuantileInequalities.lean` — Smoothness and Sakhanenko membership `lemma_L_B3`, `m = 0` Rademacher counterexample `lemma_L_B3_m0_counterexample`, and block quantile bounds `lemma_L_B4`, `lemma_L_B5` (Section 5.4).
- `Papers/arxiv_2412_15043/ExpMoments.lean` — Appendix exponential moment bounds `lemma_L_A1`–`lemma_L_A3` (Section 7) and Section 6.1 `lemma_L_P1`.
- `Papers/arxiv_2412_15043/ExpBasicBound.lean` — Root and child uniform subexponential/MGF bounds `lemma_L_P2`, `lemma_L_P3`, `lemma_exp_bound`, `lemma_exp_bound_blockErr`, `lemma_basic` (Section 6.1).
- `Papers/arxiv_2412_15043/HaarMGFLeft.lean` — Error sum decomposition, `mgf_m_zero`, and Haar remainder MGF bound `prop_P_M1` (Section 6.2).
- `Papers/arxiv_2412_15043/HaarMGFRight.lean` — Unweighted dyadic child differences and truncated Haar MGF bound `prop_P_M2` (Section 6.2).
- `Papers/arxiv_2412_15043/MGFStepBounds.lean` — Levelwise and total error-sum MGF bounds `levelErrorSum_mgf_le`, `errorSum_mgf_le_of_nMin_le`, `errorSum_finite_mgf_le`, and `theorem_T3_2` (Sections 2 & 6.2).
- `Papers/arxiv_2412_15043/MainResults.lean` — Theorems `theorem_T3`, `theorem_T1`, Cramér specialization `theorem_cramer_functional_kmt`, `remark_S_for_norm` (+ counterexample), and `mainResults_nonvacuity` (Section 2).
