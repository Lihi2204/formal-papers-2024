# Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, and Yan Dai**, *"Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise"*, `arXiv:2402.01567v2` (ICML 2024, PMLR 235).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing the compiled source `main_ICML.tex` of Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, and Yan Dai, *"Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise"* (`arXiv:2402.01567v2`). Each item below cites the exact compiled location in `arXiv:2402.01567v2`, pairs the literal statement with a compiling counterexample on canonical carriers under all standing assumptions, and points to the amended theorem proved in `namespace Papers.arxiv_2402_01567`.

### 1. Coordinate-Wise Comparator Path Length in the 2D Lower Bound (Theorem 3.3)

- **Compiled location**: Theorem 3.3 (`main_ICML.tex`, lines 413–421, specifically line 415) and Appendix C.1 (lines 1069–1105, specifically lines 1077–1083).
- **Note**: In Theorem 3.3 (`main_ICML.tex:415`), the 2D lower bound on `[-1, 1]^2` asserts the existence of unit-norm loss vectors `‖v_t‖ = 1` (`1 ≤ t ≤ T`) and comparators `u_t ∈ [-1, 1]^2` (`0 ≤ t < T`) satisfying pointwise optimality `u_{t-1} ∈ argmin_{w ∈ [-1, 1]^2} ⟪v_t, w⟫` and coordinate-wise path length `Path(u_{0:T-1}[i]) ≤ 1` for `i = 1, 2`, while forcing dynamic regret at least `(T - 3) / 2` against `β`-FTRL`_D` with `β = 1` and `D = 1`. In the proof (`main_ICML.tex:1077–1080`), `u_t` switches once from `(-1, -1)` to `(1, 1)`, which has coordinate-wise jump `|1 - (-1)| = 2` (the width of `[-1, 1]`, rather than `1`). Under literal coordinate-wise path length `≤ 1`, pointwise optimality on `[-1, 1]^2` prevents any coordinate of `v_t` from reversing strict sign (which would force `u` to visit both `-1` and `1` on that coordinate, incurring path length `≥ 2`), and for single-sign unit-bounded losses in 1D, `dftrlClip 1 1 1` incurs dynamic regret at most `1` per coordinate (`≤ 2` in 2D), contradicting `(8 - 3) / 2 = 5 / 2` at `T = 8`.
- **Compiling counterexample**: `Papers.arxiv_2402_01567.counterexample_thm_lower_pathLength_one` (`Papers/arxiv_2402_01567/LowerBounds.lean`).
- **Formalized statement**: `Papers.arxiv_2402_01567.thm_lower` (`Papers/arxiv_2402_01567/LowerBounds.lean`) proves the full 2D lower bound for all `T : ℕ` with coordinate-wise path length `Optimization.pathLength (fun t ↦ u t i) T ≤ 2`.

### 2. Causal Update Index in the Randomized Gradient Query (Theorem 4.1)

- **Compiled location**: Theorem 4.1 (`main_ICML.tex`, lines 501–512, specifically line 505; cf. display `(OLU)` at lines 196–198) vs. Eq. (1) (`main_ICML.tex`, lines 131–133) and Appendix D.1 (lines 1142–1153).
- **Note**: Line 505 writes the stochastic gradient query at iteration `t` (`1 ≤ t ≤ T`) as `g_t = Grad(w_{t-1} + s_t Δ_t, z_t)`, whereas the iterate update (Eq. (1), line 132) is `w_t = w_{t-1} + Δ_{t-1}`, an online learner outputs `Δ_{t-1}` from `g_{1:t-1}` before observing `g_t`, and the proof in Appendix D.1 (`main_ICML.tex:1145–1151`) applies the directional fundamental theorem of calculus to the segment from `w_{t-1}` to `w_t = w_{t-1} + Δ_{t-1}`, which requires `g_t = Grad(w_{t-1} + s_t Δ_{t-1}, z_t)` so that `𝔼[⟪g_t, Δ_{t-1}⟫] = 𝔼[F(w_t) - F(w_{t-1})]`. Even for a non-circular oblivious schedule `(Δ_0, Δ_1, Δ_2) = (0, 1, 0)` on `EuclideanSpace ℝ (Fin 1)` with smooth objective `F(w) = ‖w‖^2 / 2`, noiseless oracle `Grad(w, z) = ∇F(w)`, `w_0 = 0`, `T = 2`, and `u = 0`, evaluating `g_t` at `w_{t-1} + s_t Δ_t` yields `𝔼[F(w_2)] - F(w_0) = 1 / 2` while the right-hand side `𝔼[∑_{t=1}^2 ⟪g_t, u_{t-1}⟫ + R_2(u_{0:1})]` equals `0`.
- **Compiling counterexample**: `Papers.arxiv_2402_01567.counterexample_thm_guarantee_unshifted_update` (`Papers/arxiv_2402_01567/Optimization.lean`).
- **Formalized statement**: `Papers.arxiv_2402_01567.oluRollout` / `oluGrad` (`Papers/arxiv_2402_01567/Defs.lean`) query `gradOracle (w_{t-1} + s_t • Δ_{t-1}) z_t`, and `Papers.arxiv_2402_01567.thm_guarantee` (`Papers/arxiv_2402_01567/Optimization.lean`) proves the exact expected optimization identity for arbitrary `C^1` functions and causal measurable online learners.

### 3. Small-Path-Length Floor on Single-Term Optimal-Tuning Bounds (Corollaries 3.4 and 3.5)

- **Compiled location**: Corollary 3.4 (`main_ICML.tex`, lines 428–435) and Appendix C.2 (lines 1107–1118); Corollary 3.5 (`main_ICML.tex`, lines 443–455) and Appendix C.3 (lines 1120–1137).
- **Note**: Corollaries 3.4 (lines 432–434) and 3.5 (lines 451–454) state single-term regret bounds `O(D^{2/3} G P^{1/3} T^{2/3})` (under `P < D T`), `O(√α M^{3/2} G √(P T))` (under `P < α M T`), and `O(M G P √T)` at `β = 1` without a lower floor on the comparator path length `P = Path(u_{0:T-1})` (whereas Appendix C.3 explicitly annotates `P ≫ α M` at line 1135 when absorbing the additive static-regret term, and in Appendix C.2, lines 1114–1117, absorbing `D G T^{1/3} / √c` into `D^{2/3} G P^{1/3} T^{2/3}` under `c = (P / D)^{2/3}` requires `c ≥ T^{-1/3}`, i.e., `P ≥ D T^{-1/2}`). Without such a lower floor, taking `T = 2`, `v_1 = 1, v_2 = 0`, and `u_0 = -1, u_1 = -1 + ε` with `0 < ε ≤ 1` (`D = 1` and `α = M = 1`) satisfies `|u_t| ≤ 1`, `G = 1`, `M_β ≤ 1` for all `β ∈ (0, 1]`, and `P = ε > 0`, while every learner initialized at `Δ_0 = 0` incurs `dynamicRegret1D = 1` as `ε → 0⁺`, giving a counterexample to any universal constant `C > 0` for the single-term right-hand sides `C ε^{1/3} 2^{2/3}`, `C √(2 ε)`, and `C ε √2`.
- **Compiling counterexamples**: `Papers.arxiv_2402_01567.counterexample_cor_discount_bound_optimal_small_path` and `Papers.arxiv_2402_01567.counterexample_cor_discount_unbound_small_path` (`Papers/arxiv_2402_01567/DynamicRegret.lean`).
- **Amended statements**: `Papers.arxiv_2402_01567.cor_discount_bound_optimal` (under `D T^{-1/2} ≤ P < D T`), `Papers.arxiv_2402_01567.cor_discount_unbound_optimal` (under `α M ≤ P < α M T`), and `Papers.arxiv_2402_01567.cor_discount_unbound_beta_one` (under `α M ≤ P`), complemented by the unreduced multi-term bounds `cor_discount_bound_explicit`, `cor_discount_unbound_explicit`, and `cor_discount_unbound_beta_one_exact` valid for all `P ≥ 0` (`Papers/arxiv_2402_01567/DynamicRegret.lean`).

## Source & Attribution

- **Title**: *Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise*
- **Author(s)**: Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan Dai
- **Copyright**: Copyright © 2024 Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan Dai ("*Proceedings of the 41st International Conference on Machine Learning*, Vienna, Austria. PMLR 235, 2024. Copyright 2024 by the author(s)."; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01567 (`arXiv:2402.01567v2`); *Proceedings of the 41st International Conference on Machine Learning* (ICML 2024), PMLR 235, and arXiv `cs.LG` / `math.OC` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and corollaries compiled in `arXiv:2402.01567v2` (`main_ICML.tex` and `command.tex`) are formalized inside `namespace Papers.arxiv_2402_01567` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional conjecture hypotheses.

- **Empirical simulation plots**: The empirical training-loss curves in Section 4.2 (Figure 2, `figs/adam_0.25.pdf`) are numerical illustrations rather than mathematical theorems; the analytical landscape of the regularized sparse hinge-loss objective (Figure 1) and the 1D sparse non-stationary gradient model (Eqs. (19) and (20)) from Section 4.2 are formalized in `Optimization.lean` and `BaselineComparison.lean`.
- **Statement repairs**: Three statement discrepancies in `arXiv:2402.01567v2` are documented with compiling genuine-carrier counterexamples and amended formulations in `## Formalization Notes`.

## Canonical Mathematical Carriers

- **Euclidean parameter and gradient spaces**: `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) with real inner product `⟪·, ·⟫_ℝ`.
- **Comparator path length**: `Optimization.pathLength` (`PaperLib.Optimization.OnlineConvex.DynamicRegret`).
- **Differentiable objectives and stochastic integration**: `ContDiff ℝ 1 F`, `gradient F`, `MeasureTheory.Measure`, `ProbabilityTheory.IsIIDSample`, `MeasureTheory.pdf.IsUniform`, and `TauCeti.Probability.rademacherMeasure`.
- **Asymptotic rates**: `Asymptotics.IsBigO`, `Asymptotics.IsLittleO`, and `Asymptotics.IsTheta` (`Mathlib.Analysis.Asymptotics.Defs`).

## Module Structure

| Module | Contents | Compiled Source Correspondence |
|:--- |:--- |:--- |
| `Defs.lean` | Dynamic, static, and `β`-discounted regret; OLU objectives `oluObjective` and `oluObjective1D`; `clip`; `quadReg`, `ftrlObj`, `ftrlUpdate`, `scaleFreeFtrl`, `dftrl`, `dftrlClip`, `dftrlClipVec`; causal OLU rollout (`OnlineLearner`, `oluRollout`, `oluIter`, `oluUpdate`, `oluGrad`) | Sections 1–4 (Eqs. (1), (2), (3), (16), (20); displays `(OLU)`, `(FTRL)`, `β`-FTRL, `β`-FTRL`_D`; Definition 3.6) |
| `Partitions.lean` | Discounted second-moment sum `discountedVariance`, gradient envelope `maxAbsOn`, adaptive ratio `discountedMaxRatio`, discrete partitions `IntervalPartition`, and infimal comparator variation `variation` | Sections 3 & B (display `β`-FTRL; Theorems B.3 and B.4) |
| `AdamFtrl.lean` | Scale invariance of `scaleFreeFtrl`, rescaling identity between `dftrl` / `dftrlClip` and `scaleFreeFtrl` (Theorem 2.2), exact trajectory equivalence between `(β_1, β_2)`-Adam (`ε = 0`, no bias correction) and `(β_1, β_2)`-discounted FTRL inside OLU (Proposition 2.3), and `noMomentumUpdate` / `sgdUpdate` / `adagradUpdate` | Section 2.3 (Theorem 2.2, Proposition 2.3, display `(Adam)`, Eq. (4)) & Section 3.2 (Eq. (10)) |
| `ScaleFreeFtrl.lean` | Cutkosky gradient-clipping static regret bound for 1D scale-free FTRL (Theorem A.1), constrained `[-D, D]` variant, and rescaled `β`-discounted regret bounds for `dftrl` and `dftrlClip` | Appendix A & B (Theorems A.1, B.2, and B.6) |
| `DynamicRegret.lean` | Subinterval telescoping (Lemma B.5), discounted-to-dynamic conversion (Theorem B.3), formal and explicit dynamic regret bounds for `dftrl` (`C = 5/2 + √2`) and `dftrlClip` (`C = 4`), discounting-schedule corollaries, and small-path-length counterexamples | Section 3 & Appendices B–C (Lemma B.5; Theorems B.3, B.4, 3.1, and 3.2; Corollaries 3.4 and 3.5) |
| `LowerBounds.lean` | 2D unit-box OLO construction `(lowerBoundLoss, lowerBoundComp)` proving linear dynamic-regret lower bounds for all non-momentum learners (`≥ T - 3`) and undiscounted clipped FTRL (`≥ (T - 3) / 2`), plus `T = 8` counterexample to literal coordinate path length `≤ 1` | Section 3.2 & Appendix C.1 (Theorem 3.3) |
| `Optimization.lean` | Directional fundamental theorem of calculus, expected optimization guarantee `𝔼[F(w_T)] - F(w_0) = 𝔼[oluObjective]` (Theorems 4.1 and 2.1), counterexample to unshifted `Δ_t` query, nonconvex Rademacher OLU witness, and regularized sparse hinge-loss minimizers (Figure 1) | Sections 2.1, 4.1, 4.2 & Appendix D.1 (Theorems 2.1 and 4.1; Figure 1) |
| `BaselineComparison.lean` | Asymptotic `-T + o(T)` OLU guarantee for clipped discounted FTRL with `1 - β_T = Θ(T^{-2/3})` and strict separation against non-momentum (`≥ -3`) and undiscounted (`≥ -T / 2 - 3 / 2`) baselines (Corollary 4.2), plus 1D sparse non-stationary gradient analysis | Sections 4.1 & 4.2 (Corollary 4.2; Eqs. (19) and (20)) |
