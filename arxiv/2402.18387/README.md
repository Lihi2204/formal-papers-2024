# Precoding for Multi-Cell ISAC: from Coordinated Beamforming to Coordinated Multipoint and Bi-Static Sensing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nithin Babu, Christos Masouros, Constantinos B. Papadias, and Yonina C.
Eldar, *"Precoding for Multi-Cell ISAC: from Coordinated Beamforming to Coordinated Multipoint and
Bi-Static Sensing"* (`arXiv:2402.18387v1`).

## Source & Attribution

- **Title**: *Precoding for Multi-Cell ISAC: from Coordinated Beamforming to Coordinated Multipoint and Bi-Static Sensing*
- **Author(s)**: Nithin Babu, Christos Masouros, Constantinos B. Papadias, Yonina C. Eldar
- **Copyright**: Copyright © 2024 Nithin Babu, Christos Masouros, Constantinos B. Papadias, Yonina C. Eldar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18387 (`arXiv:2402.18387v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Deductive Scope**: Covers all system models (Section II-A–II-B.1), Slepian–Bangs Fisher
  information derivations (Section II-B.2–II-B.3, Propositions 1–2), Block-Level Precoding
  formulations `(P1)`–`(P2)` and their SDR/alternating-optimization subproblems, Proposition 3
  worst-case SINR robustness, exact repaired `(P1.A)` → `(P1)` and `(P2.A)` → `(P2)` feasibility
  bridges for arbitrary CSI radius `0 ≤ δ`, convex feasibility, objective concavity, and
  Algorithm 1 monotonicity (Section III), Symbol-Level Precoding constructive-interference
  geometry, exact SOCP worst-case CI/ICI equivalences (`robustCi_iff_socp`, `robustIci_iff_socp`,
  `compSlp_socp_iff_robustCi`), `(P3)`–`(P4)` formulations, rank-one-to-SDR relaxations, IPM
  complexity, and signaling overhead (Sections IV–V), an explicit intended-domain Section VI joint
  feasibility witness (`numericalSetupWitness`), and counterexamples for source formula
  discrepancies documented under `## Formalization Notes`.
- **Empirical Figures**: Section VI Monte Carlo simulation curves (`Figs. 3–9`) are numerical plots
  rather than deductive theorems and are not formalized; `NumericalWitness.lean` formalizes a
  concrete `J = 2, K = 3, N_tx = 6, N_rx = 6, L = 10, M = 4, δ = 1/100` intended-domain setup.

## Module Map

| Module | Source Sections | Summary |
| :--- | :--- | :--- |
| `Papers.arxiv_2402_18387.SystemModel` | Section II-A–II-B.1 (Eqs. (1)–(7)) | CBF & CoMP channels, beamformers, spherical CSI balls, block selection/zero-padding, bi-static echo signals, `3 × 3` Slepian–Bangs FIM (recalling `InformationTheory.slepianBangsFim` / `slepianBangsEntry` from `PaperLib.InformationTheory.FisherInformation.SlepianBangs`) |
| `Papers.arxiv_2402_18387.FisherInformation` | Section II-B.2–II-B.3 (Propositions 1–2, Eqs. (8)–(18)) | Complex-calculus derivatives of target echo mean, exact CBF & CoMP FIM formulas, noise-plus-clutter covariance positive definiteness |
| `Papers.arxiv_2402_18387.BlockLevelPrecoding` | Section III (Proposition 3, `(P1)`–`(P2)`) | Worst-case CSI quadratic extrema, CBF-BLP & CoMP-BLP formulations `(P1)`–`(P2)`, zero-error & repaired `0 ≤ δ` rank-one bridges, and SDR/convexity properties |
| `Papers.arxiv_2402_18387.BlockLevelAlgorithm` | Section III (Algorithm 1, single-cell reduction) | Algorithm 1 alternating optimization monotonicity, CBF max-update rule, single-cell (`J=1`, `δ=0`) equivalence, BLP non-vacuity |
| `Papers.arxiv_2402_18387.SymbolLevelPrecoding` | Sections IV–V (`(P3)`–`(P4)`, Eqs. (45)–(65)) | M-PSK constructive interference cone, exact SOCP worst-case CI/ICI equivalences, CBF-SLP & CoMP-SLP SDRs, objective concavity, IPM complexity, signaling overhead |
| `Papers.arxiv_2402_18387.SymbolLevelAlgorithm` | Sections IV–V (Eq. (45), CBF-SLP AO, Eq. (63)) | Complete Eq. (45) expansion, CI-cone SINR ratio bounds, CBF-SLP AO monotonicity, IPM complexity monotonicity, SLP AO non-vacuity |
| `Papers.arxiv_2402_18387.NumericalWitness` | Section VI (`J=2, K=3, Ntx=6, L=10, M=4`) | Joint feasibility witness for `(P1)`, `(P2)`, `(P3)`, `(P3.A)`, `(P3.B)`, and `(P4)` with positive-definite echo noise covariances |
| `Papers.arxiv_2402_18387.ErrataCounterexamples` | `## Formalization Notes` items 1–5 | Explicit Lean counterexamples on genuine carriers for source formula discrepancies in `arXiv:2402.18387v1` |

## Statement-Level Fidelity Table

| Section | Source Statement | Formalized Name | File | Status | Binders & Carriers | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| II-A | CBF received signal & SINR (Eqs. (1)–(2), (20)) | `CbfChannel`, `CbfBeamformer`, `cbfRxSignal`, `cbfSinr` | `SystemModel.lean` | Exact | `EuclideanSpace ℂ (Fin Ntx)`, `Matrix (Fin Ntx) (Fin Ntx) ℂ` | Full spherical CSI ball `cbfCsiBall` |
| II-A | CoMP received signal & SINR (Eqs. (3)–(4), (38c)) | `CompChannel`, `CompBeamformer`, `compRxSignal`, `compSinr`, `blockSelect`, `zeroPadVec` | `SystemModel.lean` | Exact | `EuclideanSpace ℂ (Fin (J * Ntx))`, `Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ` | Block selection & zero-padding operators |
| II-B | Bi-static echo signal & `3 × 3` Slepian–Bangs FIM (Eqs. (5)–(7)) | `targetResponse`, `echoSignal`, `slepianBangsEntry`, `slepianBangsFim`, `slepianBangsFim_posSemidef` | `SystemModel.lean`, `PaperLib/.../SlepianBangs.lean` | Exact | `Matrix (Fin Nrx) (Fin Nrx) ℂ`, `Matrix (Fin 3) (Fin 3) ℝ` | Transparent `abbrev`/1-line recall of `InformationTheory.slepianBangsFim` |
| II-B.2 | Proposition 1: CBF FIM entries (Eqs. (8)–(13)) | `cbfF11_eq`, `cbfF12_eq`, `cbfF22_eq`, `cbfFimOfCov_eq_slepianBangsFim` | `FisherInformation.lean` | Repaired | `Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ`, `α : ℂ`, `X : Matrix (Fin Ntx) (Fin L) ℂ` | Restores `‖α‖²` and `star α` conjugates (`## Formalization Notes` §1) |
| II-B.3 | Proposition 2: CoMP FIM entries (Eqs. (14)–(18)) | `compF11_eq`, `compF12_eq`, `compF22_eq`, `compFim_one_cell`, `compFimOfCov_eq_slepianBangsFim` | `FisherInformation.lean` | Repaired | `α : Fin J → ℂ`, `v : Fin J → Fin Ntx → ℂ`, `X : Matrix (Fin (J * Ntx)) (Fin L) ℂ` | Fixes conjugates, swapped `a`/`ȧ` receive-steering factors, & double-sum index/factor (`## Formalization Notes` §2) |
| II-B | Echo-plus-clutter covariance positive definiteness | `cbfNoiseCov_posDef`, `compNoiseCov_posDef` | `FisherInformation.lean` | Exact | `σRSq : ℝ` (`0 < σRSq`), PSD `W` | Unconditional `PosDef` for `σ_R^2 > 0` |
| III-A | Schur complement CRB LMI equivalence (Eq. (19a)) | `schurLmi4_posSemidef_iff_crb_le`, `crb_diag_antitone` | `FisherInformation.lean` | Exact | `F : Matrix (Fin 3) (Fin 3) ℝ` (`F.PosDef`) | Exact `4 × 4` LMI iff `(F⁻¹)_{ll} ≤ t_l` |
| III-A | Proposition 3: worst-case spherical CSI extrema (Eqs. (22)–(23)) | `worstCaseQuad_le`, `worstCaseQuad_isLeast`, `worstCaseQuad_min_isGreatest` | `BlockLevelPrecoding.lean` | Repaired | `h w : EuclideanSpace ℂ (Fin n)`, `δ : ℝ` | Exact minimum `(max 0 (‖hᵀ w‖ - r ‖w‖))²` & counterexamples (`## Formalization Notes` §3) |
| III-A | CBF-BLP `(P1)`, SDR `(P1.A)`, `(P1.B)`, & monotonicity | `CbfP1Feasible`, `CbfP1ASdrFeasible`, `CbfP1ARepairedRankOneFeasible`, `CbfP1BSdrFeasible`, `cbfBlp_rankOne_imp_sdr`, `cbfBlp_sdr_upper_bound`, `cbfP1A_repaired_rankOne_implies_P1`, `algo1Cbf_monotone`, `algo1Cbf_max_update_le` | `BlockLevelPrecoding.lean`, `BlockLevelAlgorithm.lean` | Repaired | `W : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ` | Fixes `(P1.B)` noise variance `σ_C²` (`## Formalization Notes` §5); bridges `(P1.A) → (P1)` at `δ = 0` (`cbfP1A_rankOne_implies_P1_of_zero_err`) and arbitrary `0 ≤ δ` (`cbfP1A_repaired_rankOne_implies_P1`) |
| III-B | CoMP-BLP `(P2)`, SDR `(P2.A)`, `(P2.B)`, single-cell equiv. | `CompP2Feasible`, `CompP2ASdrFeasible`, `CompP2ARepairedRankOneFeasible`, `CompP2BSdrFeasible`, `compBlp_sdr_upper_bound`, `compP2A_repaired_rankOne_implies_P2`, `algo1Comp_monotone`, `compP2Feasible_one_cell_iff_cbfP1Feasible`, `algo1_step_nonvacuous` | `BlockLevelPrecoding.lean`, `BlockLevelAlgorithm.lean` | Repaired | `W : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ` | Fixes `Q_k`, `k : Fin (J * K)` power sum, & `(P2.B)` `γ*` (`## Formalization Notes` §§3–5); bridges `(P2.A) → (P2)` at `δ = 0` and arbitrary `0 ≤ δ` |
| IV-A | M-PSK CI cone & SINR lower bound (Eqs. (45)–(46)) | `mpskAngle`, `vecTransposeMul_slpTxSymbol`, `inCiCone`, `inCiCone_iff_abs_le`, `inCiCone_sinr_lower_bound`, `inCiCone_cbf_sinr_le`, `inCiCone_comp_sinr_le` | `SymbolLevelPrecoding.lean`, `SymbolLevelAlgorithm.lean` | Exact | `Mpsk : ℕ` (`4 ≤ Mpsk`), `z : ℂ` | Complete Eq. (45) expansion and exact CI-cone SINR ratio bounds |
| IV-B–C | Robust CI / ICI SOCP equivalences (Eqs. (49)–(56), (60)–(61)) | `socpCiCond`, `robustCi_iff_socp`, `robustIci_iff_socp`, `cbfSlp_socp_implies_robustCi`, `compSlp_socp_implies_robustCi`, `compSlp_socp_iff_robustCi` | `SymbolLevelPrecoding.lean` | Repaired | `EuclideanSpace ℝ (Fin (2 * n))` | Uses `√J δ` for CoMP stacked CSI ball (`## Formalization Notes` §4) |
| IV-B–C | CBF-SLP `(P3)` / `(P3.A)` / `(P3.B)` & CoMP-SLP `(P4)` SDR & AO | `CbfP3Feasible`, `CbfP3ASdrFeasible`, `CbfP3BSdrFeasible`, `CompP4SdrFeasible`, `cbfSlp_sdr_upper_bound`, `compSlp_sdr_upper_bound`, `concaveOn_slpObjective`, `algo1CbfSlp_monotone`, `algo1CbfSlp_max_update_le`, `algo1CbfSlp_step_nonvacuous` | `SymbolLevelPrecoding.lean`, `SymbolLevelAlgorithm.lean` | Repaired | `x : Fin L → EuclideanSpace ℂ ...`, `R : Fin L → Matrix ...` | Convex feasible sets, objective concavity, rank-one-to-SDR bounds, CBF-SLP AO monotonicity |
| V | IPM iteration complexity & backhaul signaling overhead (Eqs. (63)–(65)) | `ipmIterComplexity`, `ipmIterComplexity_mono_constraints`, `ipmIterComplexity_mono_vars`, `cbfSignalingOverhead`, `compSignalingOverhead`, `compSignalingOverhead_eq_cbf_add` | `SymbolLevelPrecoding.lean`, `SymbolLevelAlgorithm.lean` | Exact | `J K βh βS βdir : ℕ` | Complexity monotonicity & strict inequality `cbf < comp` for `J > 1, K > 0, βS > 0` |
| VI | Intended-domain joint feasibility witness | `numericalSetupWitness` | `NumericalWitness.lean` | Exact | `J = 2, K = 3, Ntx = 6, Nrx = 6, L = 10, Mpsk = 4, δ = 1/100` | Simultaneous feasibility for `(P1)`, `(P2)`, `(P3)`, `(P3.A)`, `(P3.B)`, `(P4)` |

## Formalization Notes

During formalization against `main_copy.tex` (`arXiv:2402.18387v1`), five formula discrepancies and several minor typographical slips were identified. Each discrepancy has a counterexample theorem verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2402_18387/ErrataCounterexamples.lean` and a repaired theorem in the main modules.

### 1. Proposition 1, Eqs. (8)–(9) (`main_copy.tex:159-166`, `arXiv:2402.18387v1`)

- **Discrepancy**: In the CBF Slepian–Bangs FIM entries (`main_copy.tex:144-148`, `159-166`), Eq. (8) writes `α_{mm}^2` instead of `|α_{mm}|^2 = α_{mm}^* α_{mm}` in `F11_{m,cbf}`, and Eq. (9) writes `α_{mm}` instead of `α_{mm}^*` in `F12_{m,cbf}` (omitting the conjugate from `(dμ/dθ_{mm})^H`). For non-real `α_{mm}` (e.g., `α_{mm} = i`), Eq. (8) gives a negative value for `F11` and Eq. (9) conjugates the imaginary part of `F12`.
- **Lean counterexamples** (`ErrataCounterexamples.lean`): `Papers.arxiv_2402_18387.erratum_prop1_cbfF11_ne` (`2 ≠ -2`) and `Papers.arxiv_2402_18387.erratum_prop1_cbfF12_ne` (`-2i ≠ 2i`).
- **Repaired statements** (`FisherInformation.lean`): `cbfF11_eq` (with `Complex.normSq α`) and `cbfF12_eq` (with `star α`).

### 2. Proposition 2, Eqs. (14)–(15) (`main_copy.tex:192-208`, `arXiv:2402.18387v1`)

- **Discrepancy**:
  1. Eqs. (14)–(15) (`main_copy.tex:198-205`) omit complex conjugates on `α_{mm}` and `α_{nm}` (writing `α_{mm}^2` and `α_{mm}` in place of `|α_{mm}|^2` and `α_{mm}^*`, and omitting conjugates on `α_{nm}` in cross-terms).
  2. In the `α_{mm}^* α_{nm}` and `α_{nm}^* α_{mm}` cross-terms of Eq. (14) (`main_copy.tex:199, 201`), `a_{mm}` and `ȧ_{mm}` are swapped between the left and right factors of the quadratic form with `C_{m,cmp}^{-1}`.
  3. The final inter-cell double sum in Eq. (14) (`main_copy.tex:202`) reuses the index `n ≠ m` in both sums instead of independent `n ≠ m` and `n' ≠ m`, prepends a stray factor `α_{mm}`, omits the conjugate on `α_{nm}`, and omits the second-index factor `α_{n'm}`. (Prose at `main_copy.tex:208` also writes `v'_{nm}` where `v'_{mm}` is defined.)
- **Lean counterexamples** (`ErrataCounterexamples.lean`): `Papers.arxiv_2402_18387.erratum_prop2_compF11_ne` (`20` vs. `-2 + 24i` literal and `-2 + 30i` index-disambiguated), `Papers.arxiv_2402_18387.erratum_prop2_compF11_realAlpha_ne` (`0 ≠ 5` literal and `0 ≠ 4` index-disambiguated with real `α = (1, 1, 2)`), and `Papers.arxiv_2402_18387.erratum_prop2_compF12_ne` (`6 - 2i ≠ 6 + 2i`).
- **Repaired statements** (`FisherInformation.lean`): `compF11_eq` and `compF12_eq`.

### 3. Proposition 3, Eq. (22) and CoMP Channel Outer Product `Q_k` (`main_copy.tex:257, 291, 388`, `arXiv:2402.18387v1`)

- **Discrepancy**:
  1. Eq. (22) (`main_copy.tex:257`) equates `min_{‖e_{mk}‖₂ ≤ δ} |(h_{m,mk} + e_{mk})^T w_{mk}|^2` to the nominal value `Re(tr(h_{m,mk}^* h_{m,mk}^T w_{mk} w_{mk}^H))` instead of `(max {0, |h_{m,mk}^T w_{mk}| - δ ‖w_{mk}‖₂})^2`. When `δ > 0` and `h_{m,mk}^T w_{mk} ≠ 0`, the true spherical minimum is strictly smaller, so un-repaired `(P1.A)` feasibility does not imply joint `(P1)` feasibility for `δ > 0`.
  2. Prose following Eq. (40) (`main_copy.tex:388`) writes `Q_k = h_k h_k^H` instead of `Q_k = h_k^* h_k^T`, which gives `|h_k^H w_k|^2` rather than `|h_k^T w_k|^2` for complex vectors.
- **Lean counterexamples** (`ErrataCounterexamples.lean`): `Papers.arxiv_2402_18387.erratum_prop3_cbfMin_ne` (`1/4 < 1`), `Papers.arxiv_2402_18387.erratum_prop3_p1a_sinr_ne` (feasible for un-repaired `(P1.A)` at `δ = 1/2`, yet fails `(P1)`), and `Papers.arxiv_2402_18387.erratum_prop3_compQk_ne` (`0 ≠ 4`).
- **Repaired statements**: `worstCaseQuad_min_isGreatest`, `CbfP1ARepairedRankOneFeasible`, `CompP2ARepairedRankOneFeasible`, `cbfDecoupled_repaired_implies_worstCaseSinr`, `compDecoupled_repaired_implies_worstCaseSinr`, `cbfP1A_repaired_rankOne_implies_P1`, and `compP2A_repaired_rankOne_implies_P2` in `BlockLevelPrecoding.lean`; `normSq_vecTransposeMul_eq_trace` in `SystemModel.lean`.

### 4. CoMP-BLP Per-BS Power Index (`Eqs. (38d), (43a)`) and CoMP-SLP CSI Radius (`Eqs. (60)–(61)`) (`main_copy.tex:376, 412, 576-579`, `arXiv:2402.18387v1`)

- **Discrepancy**:
  1. Eqs. (38d) and (43a) (`main_copy.tex:376, 412`) sum `tr(D_m W_k D_m^H)` over `k = 1, …, K` rather than all `k = 1, …, J K` virtual users.
  2. Eqs. (60)–(61) (`main_copy.tex:576-579`) replace the CoMP stacked CSI ball radius `√J δ` (from Eq. (3), `‖e_k‖² ≤ J δ²` at `main_copy.tex:124-126`) with the single-cell radius `δ`.
- **Lean counterexamples** (`ErrataCounterexamples.lean`): `Papers.arxiv_2402_18387.erratum_compBlp_power_index_ne` (`0 ≠ 1`) and `Papers.arxiv_2402_18387.erratum_compSlp_radius_ne` (`1/2 < 1/√2`).
- **Repaired statements**: `compPerBsPower_def`, `CompP2Feasible`, and `CompP2ASdrFeasible` in `BlockLevelPrecoding.lean`; `compSlp_socp_implies_robustCi`, `CompP4SdrFeasible`, and `CompP4RankOneFeasible` in `SymbolLevelPrecoding.lean`.

### 5. Subproblem `(P1.B)` Noise Variance (`Eq. (37b)`) and `(P2.B)` SINR Threshold (`Eq. (44c)`) (`main_copy.tex:350, 426`, `arXiv:2402.18387v1`)

- **Discrepancy**:
  1. Eq. (37b) (`main_copy.tex:350`) writes `γ^* σ_R^2` (radar noise variance) instead of `γ^* σ_C^2` (communication noise variance).
  2. Eq. (44c) (`main_copy.tex:426`) writes `γ σ_C^2` instead of `γ^* σ_C^2` on the right-hand side.
- **Lean counterexamples** (`ErrataCounterexamples.lean`): `Papers.arxiv_2402_18387.erratum_p1b_noise_variance_ne` and `Papers.arxiv_2402_18387.erratum_p2b_gamma_star_ne`.
- **Repaired statements**: `CbfP1BSdrFeasible`, `CbfP1BRankOneFeasible`, `CompP2BSdrFeasible`, `CompP2BRankOneFeasible` in `BlockLevelPrecoding.lean`; `algo1Cbf_step_le`, `algo1Comp_step_le` in `BlockLevelAlgorithm.lean`.

### 6. Minor Typographical Notes (`arXiv:2402.18387v1`)

- **Eq. (46) (`main_copy.tex:472`)**: Writes `\hat{h}_{m,mks}^T x_{ms}` on the LHS instead of `\tilde{h}_{m,mks}^T x_{ms}`.
- **Eq. (62d) (`main_copy.tex:595`)**: Writes `D'_m` on the right factor instead of `D_m^H`.
- **Eq. (65) (`main_copy.tex:615`)**: Labels the CBF backhaul signaling overhead expression `O_CoMP` rather than `O_CBF`.
- **Lines 388 and 581 (`main_copy.tex:388, 581`)**: Write `2K` instead of `JK` for the total CoMP user count in prose specialized to `J = 2`.
