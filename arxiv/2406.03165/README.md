# Floorplanning with I/O Assignment via Feasibility-Seeking and Superiorization Methods (`arXiv:2406.03165v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document logs compiled mathematical discrepancies in Shan Yu, Yair Censor, and Guojie Luo, *Floorplanning with I/O assignment via feasibility-seeking and superiorization methods* (`arXiv:2406.03165v1`, `tcad.tex`).

### 1. Section V-B-2 (Algorithm 2, line 9): Summability vs. Positive Step-Size Floor

- **Compiled claim**: In Section V-B-2, Algorithm 2 (line 9) defines the perturbation step size at iteration $k$, trial $n$, and decay index $\ell_k$ by
  $$\lambda_{\mathrm{pert}}^{k,n} = \max\bigl(\lambda_{\min},\, \lambda_{\mathrm{init}} \cdot \Lambda^{\ell_k}\bigr) \qquad (\text{Algorithm 2, line 9}).$$
  Property 1 (`tcad.tex`, lines 638–640) states that these step sizes are summable:
  $$\sum_{k=0}^{\infty} \sum_{n=0}^{\mathrm{Num}-1} \lambda_{\mathrm{pert}}^{k,n} < +\infty,$$
  while Property 2 (`tcad.tex`, lines 641–642) specifies a positive lower bound $\lambda_{\min} > 0$ and sets $\lambda_{\min} = 0.1$ in the authors' experimental setting.
- **Note**: Whenever $\mathrm{Num} \ge 1$ and $\lambda_{\min} > 0$, every summand satisfies $\lambda_{\mathrm{pert}}^{k,n} \ge \lambda_{\min} > 0$, so the inner sums are bounded below by $\lambda_{\min}$ and fail to tend to zero. Thus neither the outer series nor the double sum over $\mathbb{N} \times \mathrm{Fin}\,\mathrm{Num}$ converges; in particular, Properties 1 and 2 cannot hold simultaneously when $\lambda_{\min} = 0.1$.
- **Lean disproofs** ([`PerRMAP.lean`](Papers/arxiv_2406_03165/PerRMAP.lean)):
  - `Papers.arxiv_2406_03165.not_summable_pertStepSize_of_pos_lamMin`
  - `Papers.arxiv_2406_03165.not_summable_pertStepSize_prod_of_pos_lamMin`
  - `Papers.arxiv_2406_03165.not_summable_pertStepSize_paper_default` (for $\lambda_{\min} = 1 / 10$)
- **Adjusted formulation** ([`PerRMAP.lean`](Papers/arxiv_2406_03165/PerRMAP.lean)): Setting $\lambda_{\min} = 0$ with $\lambda_{\mathrm{init}} \ge 0$, $\Lambda \in (0, 1)$, and decay-index floor $k \le \ell_{k,n}$ (guaranteed by Algorithm 2, lines 2–6 whenever $\ell_{-1} \ge 0$) restores summability on both $\mathbb{N} \times \mathrm{Fin}\,\mathrm{Num}$ and $\mathbb{N}$, yielding the explicit total step-size and perturbation-displacement upper bound $\mathrm{Num} \cdot \lambda_{\mathrm{init}} / (1 - \Lambda)$:
  - `Papers.arxiv_2406_03165.summable_pertStepSize_zero_lamMin`
  - `Papers.arxiv_2406_03165.tsum_pertStepSize_zero_lamMin_le`
  - `Papers.arxiv_2406_03165.tsum_pertDisplacement_zero_lamMin_le`

### 2. Section IV-B (Example 1, `n4`): Scope of `λ` in Example 1

- **Compiled claim**: In Section IV-B (Example 1, `n4`), after establishing the $\lambda = 1$ deadlock oscillation between the LHS and RHS configurations (`w = [4, 8, 6, 4]`, `h = [4, 4, 4, 4]`, `(W, H) = (8, 12)`), `tcad.tex` (lines 492–493) states that *"The oscillations arise regardless of the value of $\lambda$ and regardless of the scanning order of the constraints sets. This is because MAP, employing orthogonal projections, does not alter the relative positions of modules 1-2-4 and 1-3-4. Consequently, module 1 and module 4 always remain separated, making it impossible to find any feasible solutions for the whole problem."*
- **Note**: Within the paper's standing MAP parameter range $\lambda_n \in (0, 2)$ (`tcad.tex`, line 219), this universal separation/oscillation claim holds for all scan orders when $\lambda_n \in [0, 1]$, but fails under over-relaxation ($\lambda \in (1, 2)$). Specifically, for constant relaxation $\lambda = 8 / 5 \in (0, 2)$ under the periodic lexicographic pair schedule `n4LexSchedule` starting from `n4LHS`, the unique sequential MAP trajectory exists, exits the invariant trap set `n4TrapSet` at step 6 (after sweep 0), moves 1-indexed module 4 (0-indexed `3`) strictly below modules 2 and 3 (0-indexed `1` and `2`) by step 12 (after sweep 1, altering the relative vertical orderings `1-2-4` and `1-3-4`), and converges to the feasible layout `n4Feasible ∈ basicFeasibleSet n4Floorplan` (with modules 1 and 4 placed side-by-side at $y = 0$).
- **Lean disproofs** ([`OscillationN4.lean`](Papers/arxiv_2406_03165/OscillationN4.lean)):
  - `Papers.arxiv_2406_03165.n4LexSchedule` / `Papers.arxiv_2406_03165.n4LexSchedule_isSweepOrder`
  - `Papers.arxiv_2406_03165.n4_overrelax_lex_escapes_and_converges`
- **Adjusted formulation** ([`OscillationN4.lean`](Papers/arxiv_2406_03165/OscillationN4.lean)): Restricting the relaxation sequence to $\lambda_n \in [0, 1]$ preserves `n4TrapSet` for every pair schedule $t : \mathbb{N} \to \mathrm{PairIdx}\,4$ and every trajectory starting in `{n4LHS, n4RHS}`, keeping every iterate at squared Euclidean distance $\ge 32$ from `basicFeasibleSet n4Floorplan` (while at $\lambda = 1$, exact 1-sweep `{n4LHS, n4RHS}` oscillation holds for both bottom-left-to-upper-right and lexicographic orders):
  - `Papers.arxiv_2406_03165.n4_yMod_zero_eq_yMod_three_of_feasible`
  - `Papers.arxiv_2406_03165.n4_relaxedProjSet_subset_trapSet`
  - `Papers.arxiv_2406_03165.n4_traj_mem_trapSet`
  - `Papers.arxiv_2406_03165.relaxedSweepSet_n4_bottomLeft`, `Papers.arxiv_2406_03165.relaxedSweepSet_n4_lex`

## Source & Attribution

- **Title**: *Floorplanning with I/O assignment via feasibility-seeking and superiorization methods*
- **Author(s)**: Shan Yu, Yair Censor, Guojie Luo
- **Copyright**: Copyright © 2024 Shan Yu, Yair Censor, Guojie Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03165 (`arXiv:2406.03165v1`); DOI: https://doi.org/10.1109/TCAD.2024.3408106; IEEE Transactions on Computer-Aided Design of Integrated Circuits and Systems (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical content of `arXiv:2406.03165v1` (`tcad.tex` and its referenced mathematical figures `fig/*.pdf`) in Lean 4 (`v4.36.0`):

- **Coverage**: Every definition, lemma, theorem, counterexample construction (Examples 1–4: `n4`, `n3`, `n3v`, `n5`), and algorithm formula (`RMAP`, superiorization `Perturbation`, `Per-RMAP`, ROA termination, and post-processing decay reset) in Sections II–V and Appendices A–B is formalized in `Papers.arxiv_2406_03165`. Two local repairable statement discrepancies are logged in [Formalization Notes](#formalization-notes): (1) Section V-B-2 (Algorithm 2, line 9; `tcad.tex`, lines 638–642) combines step-size summability (Property 1) with $\lambda_{\min} = 0.1 > 0$ (Property 2), which is disproved for any $\lambda_{\min} > 0$ (`not_summable_pertStepSize_paper_default`) and repaired for $\lambda_{\min} = 0$ (`summable_pertStepSize_zero_lamMin`, `tsum_pertDisplacement_zero_lamMin_le`); (2) Section IV-B Example 1 (`n4`, `tcad.tex`, lines 492–493) states unconditional trapping across all $\lambda$ and scan orders, which holds across all scan orders for $\lambda_n \in [0, 1]$ (`n4_traj_mem_trapSet`) but fails under over-relaxation (`n4_overrelax_lex_escapes_and_converges` exhibits escape and convergence to `n4Feasible` at $\lambda = 8/5 \in (0, 2)$ under `n4LexSchedule`).
- **Empirical evaluations**: Section VI (`tcad.tex`, lines 699–1044) presents C++ runtime and HPWL benchmark experiments (`MCNC`, `GSRC`, soft-module empirical tables, and `ami49` plots) rather than mathematical theorems; the ROA termination metric and the structural `1/9` vs. `2/9` (`11.1%` vs. `22.2%`) `n5` oscillation behavior reflected in the MAP vs. RMAP comparison table in Section VI are covered alongside Algorithms 1–3 and Example 4 (`n5`).

## Module Map

### Reusable Library Addition (`PaperLib`)

- `PaperLib/Analysis/FixedPoint/ParacontractingSequence.lean`:
  Paper-independent Elsner–Koltracht–Neumann (EKN) convergence theory for paracontracting operator sequences on compact subsets and proper metric spaces, firm nonexpansiveness and Chebyshev equivalence of Hilbert convex projections, quadratic descent and paracontractivity of relaxed convex projections `P_{K,λ}`, strong convergence under both constant `λ ∈ (0, 2)` and varying `λ_n ∈ [η, 2 - η]` (`η > 0`), and sharpness/separation witnesses.

### Paper Modules (`Papers.arxiv_2406_03165`)

- [Papers/arxiv_2406_03165.lean](Papers/arxiv_2406_03165/): Root export module re-exporting all nine sub-modules below.
- [Formulation.lean](Papers/arxiv_2406_03165/Formulation.lean): Euclidean coordinate space `CoordSpace`, `RelPos`, `Floorplan`, box/non-overlap/I/O constraints (`boundaryXSet`, `boundaryYSet`, `pairConstraintSet`, `basicFeasibleSet`, `ioFeasibleSet`), HPWL (`netHpwl`, `hpwl`, bounding-box equivalence `netHpwl_eq_sup'_sub_inf'`), set-valued `metricProjSet`/`relaxedProjSet`, `IsLyapunovStable`, `IsSweepOrder`, `IsSequentialMapTraj`, and the common fixed-point lemma `iInter_setValuedFixedPoints_relaxedProjSet`.
- [PieceProjection.lean](Papers/arxiv_2406_03165/PieceProjection.lean): Closed-form 1D clamping (`clampBox`), 1D pair separation (`projGapPair`), exact pairwise piece projection (`projPairPiece`), exact characterizations of `metricProjSet (pairConstraintSet fp i j) z` (both unique minimum and tie-set decompositions), multi-step sweep operators (`relaxedSweepSet`), and die-boundary clamping (`clampToDie`, `clampedRelaxedProjSet`, `clampedSweepSet`).
- [ActiveIndices.lean](Papers/arxiv_2406_03165/ActiveIndices.lean): Active directional indices `activeIndices` (`K_{i,j}`), escaping distance `escapingDist` (`d_esc`), separating distance `separatingDist` (`d_sep`), rough attraction radius (`roughAttractionRadius`, `activeIndices_eq_of_mem_ball_rough`), cardinality bounds `|K_{i,j}(z*)| ∈ {1, 2}` (`card_activeIndices_eq_one_or_two`), and the Appendix B `|K| = 1` attraction radius (`k1AttractionRadius`, `activeIndices_eq_of_mem_ball_k1`).
- [ImprovedRadius.lean](Papers/arxiv_2406_03165/ImprovedRadius.lean): Hyperplane bisector gap `hyperplaneGap`, Appendix B `|K| = 2` attraction radius (`k2AttractionRadius`, `activeIndices_subset_of_mem_ball_k2`), two-coordinate perturbation lemmas (`updateTwo`), and the piecewise combined radius (`improvedAttractionRadius`, `activeIndices_subset_of_mem_ball_improved`).
- [LocalConvergence.lean](Papers/arxiv_2406_03165/LocalConvergence.lean): Global radii (`globalRoughRadius`, `globalImprovedRadius`), Theorem 1 (Stable Local Attractor) for both basic floorplanning (`stable_local_attractor`, `stable_local_attractor_const`, `stable_local_attractor_rough`) and floorplanning with I/O pin assignment (`stable_local_attractor_io`), Lyapunov stability of one-sweep MAP (`isLyapunovStable_sweepMap`), and a concrete 3-module, 2-I/O intended-domain witness (`local_attractor_intended_witness`).
- [OscillationExamples.lean](Papers/arxiv_2406_03165/OscillationExamples.lean): Appendix A Examples 2 (`n3`, scan-order-independent stuck/oscillating behavior across area, position, and random orders) and 3 (`n3v`, closed-form stuck trajectory `(0, (3 - λ)/(2 - λ), 3, 2, 1, 0)` for `λ ∈ (0, 3/2]`, exact 4-state `n3vOscSet` trapping for boundary-clamped sweeps when `λ ∈ (3/2, 2]`, and verification `n3v_unclamped_exits_box` that unclamped over-relaxation exits the die box).
- [OscillationN4.lean](Papers/arxiv_2406_03165/OscillationN4.lean): Section IV-B Example 1 (`n4`: `n4LHS`, `n4RHS`, `n4Mid`, `n4UpperA`, `n4UpperB`), structural necessity `y_0 = y_3` for any feasible layout, exact 1-sweep `{n4LHS, n4RHS}` oscillation under bottom-left and lexicographic orders, arbitrary-order `[0, 1]`-relaxation trapping in `n4TrapSet` at squared distance `≥ 32` from feasibility (`n4_traj_mem_trapSet`), and the over-relaxation escape/convergence counterexample at `λ = 8 / 5` under `n4LexSchedule` (`n4_overrelax_lex_escapes_and_converges`, [Formalization Notes](#formalization-notes) §2).
- [OscillationN5.lean](Papers/arxiv_2406_03165/OscillationN5.lean): Appendix A Example 4 (`n5`: zero-whitespace `3 × 3` pinwheel instance, exact 12-state closed oscillation set `n5OscillationSet` disjoint from `basicFeasibleSet`, full reachability from `n5BadInit`, and 1-step feasibility from `n5GoodInit`).
- [PerRMAP.lean](Papers/arxiv_2406_03165/PerRMAP.lean): Section V algorithms: RMAP softmax weights (`rmapWeight`), count-based preference resets (`resettingPrefStep`), die-boundary convexity preservation, zero-temperature recovery of closest-piece MAP (`tendsto_rmapPairStep_zero_temp`), superiorization perturbation loop (`pertInnerLoop`, `superiorizationIter`) with HPWL monotonicity, non-summability counterexample for `λ_min > 0` (`not_summable_pertStepSize_paper_default`) and repaired summability/displacement theorems for `λ_min = 0` (`summable_pertStepSize_zero_lamMin`, `tsum_pertDisplacement_zero_lamMin_le`), Per-RMAP step (`perRmapStep`), exact ROA zero iff feasibility characterization (`relativeOverlappingArea_eq_zero_iff`), and post-processing decay reset (`postProcDecayReset`).

## Source-to-Lean Correspondence

| Paper Reference (`tcad.tex`, `arXiv:2406.03165v1`) | Lean Declarations (`Papers.arxiv_2406_03165.*`) | Module |
|---|---|---|
| Sec. II-A, Eqs. (1)–(3) | `metricProjSet`, `relaxedProjSet`, `IsSweepOrder` | `Formulation.lean` |
| Sec. III, Conditions 1–3, Eqs. (5)–(14) (`B_i`, `O_{ij}`, `D_p`, `C_{ij}`, HPWL) | `boundaryXSet`, `boundaryYSet`, `nonOverlapSet`, `ioPinSideSet`, `pairConstraintSet`, `basicFeasibleSet`, `ioFeasibleSet`, `netHpwl`, `hpwl`, `netHpwl_eq_sup'_sub_inf'` | `Formulation.lean` |
| Sec. IV-A, Definitions 1–2, Lemma 1 (common fixed points, Eq. (16)) | `setValuedFixedPoints`, `IsLyapunovStable`, `iInter_setValuedFixedPoints_relaxedProjSet` | `Formulation.lean` |
| Sec. IV-A, Definitions 3–5 (active indices, escaping & separating distances) | `activeIndices`, `escapingDist`, `separatingDist`, `separatingDist_pos` | `ActiveIndices.lean` |
| Sec. IV-A, Lemma 2 (rough attraction radius, Eq. (18)) | `roughAttractionRadius`, `activeIndices_eq_of_mem_ball_rough` | `ActiveIndices.lean` |
| Appendix B, Lemma 3 (`|K_t(z*)| ∈ {1, 2}`) | `card_activeIndices_bounds`, `card_activeIndices_eq_one_or_two` | `ActiveIndices.lean` |
| Appendix B, Lemma 4 (`|K| = 1` attraction radius) | `k1AttractionRadius`, `k1AttractionRadius_pos`, `activeIndices_eq_of_mem_ball_k1` | `ActiveIndices.lean` |
| Appendix B, Lemmas 5–6 (`|K| = 2` & combined improved radius) | `hyperplaneGap`, `k2AttractionRadius`, `activeIndices_subset_of_mem_ball_k2`, `improvedAttractionRadius`, `activeIndices_subset_of_mem_ball_improved` | `ImprovedRadius.lean` |
| Sec. IV-A, Theorem 1 (Stable Local Attractor, basic & I/O, Eq. (19)) | `globalRoughRadius`, `globalImprovedRadius`, `stable_local_attractor`, `stable_local_attractor_const`, `stable_local_attractor_rough`, `stable_local_attractor_io`, `isLyapunovStable_sweepMap`, `local_attractor_intended_witness` | `LocalConvergence.lean` |
| Sec. IV-B, Example 1 (`n4`) & Figs. 2–4 | `n4Floorplan`, `n4LHS`, `n4RHS`, `n4_yMod_zero_eq_yMod_three_of_feasible`, `relaxedSweepSet_n4_bottomLeft`, `relaxedSweepSet_n4_lex`, `n4_traj_mem_trapSet`, `n4LexSchedule`, `n4_overrelax_lex_escapes_and_converges` | `OscillationN4.lean` |
| Appendix A, Example 2 (`n3`) | `n3Floorplan`, `n3Init`, `n3AreaStuck`, `n3Feasible`, `relaxedSweepSet_n3_areaOrder`, `relaxedSweepSet_n3_posOrder`, `n3_traj_mem_pair_and_infeasible` | `OscillationExamples.lean` |
| Appendix A, Example 3 (`n3v`) | `n3vFloorplan`, `n3vInit`, `n3vStuckX2`, `n3v_areaSweep_closed_form`, `n3v_tendsto_stuck_of_Ioc`, `n3vOscSet`, `n3v_clampedSweepSet_oscSet_table`, `n3v_clamped_areaOrder_hits_oscSet`, `n3v_unclamped_exits_box` | `OscillationExamples.lean` |
| Appendix A, Example 4 (`n5`) | `n5Floorplan`, `n5BadInit`, `n5GoodInit`, `n5Feasible`, `n5OscillationSet`, `n5OscillationSet_ncard_eq_twelve`, `n5_arbitrary_traj_mem_oscillationSet`, `n5_oscillationSet_reachable_from_badInit`, `n5_goodInit_one_step_feasible` | `OscillationN5.lean` |
| Sec. V-B-1, Algorithm 1 (RMAP) & Eq. (20) | `closestPointPref`, `resettingPrefStep`, `rmapWeight`, `rmapPairStep`, `rmapSweep`, `tendsto_rmapPairStep_zero_temp` | `PerRMAP.lean` |
| Sec. V-B-2, Algorithm 2 (Perturbations in the SM, lines 9–10) | `pertStepSize`, `pertCandidate`, `pertInnerLoop`, `IsValidDecayReset`, `superiorizationIter`, `hpwl_superiorizationIter_le`, `not_summable_pertStepSize_paper_default`, `summable_pertStepSize_zero_lamMin`, `tsum_pertDisplacement_zero_lamMin_le` | `PerRMAP.lean` |
| Sec. V-B-3 & V-C, Algorithm 3 (Per-RMAP, line 5) & Post-Processing | `projStepSize`, `perRmapStep`, `relativeOverlappingArea`, `relativeOverlappingArea_eq_zero_iff`, `postProcDecayReset`, `relativeOverlappingArea_twoModule_benchmark` | `PerRMAP.lean` |

## Standing Mathematical & Modeling Notes

- **Empty directional pieces in `activeIndices` and `separatingDist`**: When a module pair cannot fit side-by-side horizontally (`w_i + w_j > W`) or vertically (`h_i + h_j > H`), those directional pieces `C_{i,j,k}` are empty while `C_{i,j}` may still be nonempty along the orthogonal axis. Defining `activeIndices` by membership in `metricProjSet` and `separatingDist` via `Metric.infDist` onto the union of non-active pieces avoids division/minimum artifacts over empty sets while agreeing with the finite minimum whenever all non-active pieces are nonempty.
- **Standing EKN hypotheses in Theorem 1**: Convergence of sequential MAP to a common fixed point (as invoked via the Elsner–Koltracht–Neumann theorem) relies on each constraint index appearing infinitely often in the schedule `t` (guaranteed by cyclic sweeps `IsSweepOrder`) and relaxation parameters staying bounded away from `0` and `2` (`λ_n ∈ [η, 2 - η]` for `η > 0`, or constant `λ ∈ (0, 2)`); these standing hypotheses are stated explicitly in `stable_local_attractor`, `stable_local_attractor_const`, `stable_local_attractor_rough`, and `stable_local_attractor_io`, while sharpness witnesses in `PaperLib.Analysis.FixedPoint.ParacontractingSequence` show both are needed.
- **Outer die-boundary clamping in Example 3 (`n3v`, `λ ∈ (3/2, 2]`)**: Unclamped over-relaxation from `n3vOsc033` with `λ > 3/2` exits the die box `[0, W - w_i]` (`n3v_unclamped_exits_box`), whereas clamping iterates to the die box (`clampedSweepSet`, matching `fig/n3v-oscillation.pdf` and the text's "Modules are bounded") recovers the exact 4-state cycle `n3vOscSet` (`n3v_clamped_areaOrder_hits_oscSet`).

## Verification Commands

```bash
lake build PaperLib.Analysis.FixedPoint.ParacontractingSequence
lake exe runLinter --no-build PaperLib.Analysis.FixedPoint.ParacontractingSequence
lake exe module-system Papers.arxiv_2406_03165 PaperLib.Analysis.FixedPoint.ParacontractingSequence
lake exe axioms --module Papers.arxiv_2406_03165
lake exe axioms --module PaperLib.Analysis.FixedPoint.ParacontractingSequence
```
