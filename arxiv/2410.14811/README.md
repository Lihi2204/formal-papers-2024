# Performance Estimation for Smooth and Strongly Convex Sets

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Performance Estimation for Smooth and Strongly Convex Sets*
- **Author(s)**: Alan Luner, Benjamin Grimmer
- **Copyright**: Copyright © 2026 Alan Luner, Benjamin Grimmer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14811 (`arXiv:2410.14811v3`); DOI: https://doi.org/10.1007/s10107-026-02373-x; *Mathematical Programming* (2026-06-01)
- **Source Revision**: Published *Mathematical Programming* (2026-06-01) LaTeX source corresponding to `arXiv:2410.14811` (no `arXiv:2410.14811vN` version tag is carried in the source files).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the *Mathematical Programming* (2026) / `arXiv:2410.14811` LaTeX source. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate lemmas, propositions, theorems, and corollaries in the compiled LaTeX source (`main.tex` up to `\end{document}`) are formalized in `Papers/arxiv_2410_14811/` strictly inside `namespace Papers.arxiv_2410_14811` and proved **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only**, with zero `sorry`s and zero custom axioms.

- **Excluded `%`-commented material**: the commented-out `% \input{AlternatingProjections}` call in `main.tex:201` and commented `AlternatingProjections` proof/SDP blocks in `Appendix.tex:150-194` are outside the compiled paper and not formalized.
- **Empirical / numerical figures**: solver plots (`Fig_SHData`, `Fig_FWAllSettings_v3`, `Fig_FWDetails_v3`, `Fig_EpiSmooth_EtaTrend_v2`) are empirical outputs and out of scope; all analytical PEP, QCQP, SDP, and McCormick models behind them are formalized.
- **Statement discrepancies**: four boundary/side-condition discrepancies in the compiled source are documented with compiling Lean counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Canonical Shared Carriers & Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Hilbert-space & Euclidean geometry: universe-polymorphic `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`), `EuclideanSpace ℝ (Fin d)`, and epigraph product `WithLp 2 (E × ℝ)`.
- Extended parameters `α β D μ L : ℝ≥0∞` (covering `0` and `⊤` seamlessly).
- Normal cones, indicators, subdifferentials, projections, and ball geometry: `Optimization.normalCone`, `Optimization.erealIndicator`, `Optimization.erealSubdifferential`, `Optimization.metricProj`, `VariationalAnalysis.{IsProperPotential,IsEpsConvex,IsEpsSmooth}`, `TauCeti.HasLipschitzGrad`, `BundleTrustRegion.mem_convexNormalCone_closedBall_iff_of_eq`.
- Geometric & matrix tools: Jung's theorem (`Metric.subset_closedBall_circumcenter_jung`, `Metric.jung_sq_le`), Frank–Wolfe gap (`TauCeti.frankWolfeGap`), Gram matrices (`Matrix.gram`), PSD square-root factorization (`Matrix.PosSemidef.sqrt_mul_transpose_sqrt`), and spectral eigenvalues (`Matrix.IsHermitian.maxEigenvalue`).

## Section-to-Module Map

| Source section / appendix (`arXiv:2410.14811`) | Lean module(s) | Main formalized results |
| :--- | :--- | :--- |
| §2.1 Function preliminaries (`Preliminaries.tex:4-70`) | `Defs.lean`, `FunctionInterp.lean` | `InFuncClass`, `IsFuncInterpolable`, `qHatFunc`, `funcInterpCond`, `funcInterp_iff` (`Thm:func-interp`) |
| §2.2 Set preliminaries (`Preliminaries.tex:71-173`) | `Defs.lean`, `Preliminaries.lean` | `deltaInterior`, `IsSmoothSet`, `IsStronglyConvexSet`, `InSetClass`, `isSmoothSet_zero_iff` (`0`-smooth halfspaces), `isSmoothSet_tfae` (`Prop:SmoothProperties`), `isStronglyConvexSet_iff_exists_add_eq_closedBall` (`(1) ↔ (3)` repaired with `C ≠ Set.univ`), `isStronglyConvexSet_tfae` (`Prop:SCProperties` repaired with `Bornology.IsBounded C`), `isSmoothSet_and_diam_le_iff` (`Lem:SmoothDiam`), `isStronglyConvexSet_and_isSmoothSet_iff` (`Lem:SmoothSCParam`) |
| §3 Set interpolation (`Interpolation.tex:1-238`, `Appendix.tex:1-44`) | `SetInterpolation.lean`, `SetInterpolationSuff.lean`, `FunctionSetLimit.lean` | `isSetInterpolable_iff_indicator`, `interpConditions_of_isSetInterpolable` (`Thm:Interpolation_Necc`), `isSetInterpolable_of_interpConditions_jung` / `_inv_sqrt_two` (`Thm:Interpolation_SuffWithSlack`), `isSetInterpolable_iff_interpConditions_of_noSlack` (`Thm:Interpolation_NoSlack`), `regularSimplex_interp_gap` (`Rem:SCSlack`), `cor_interp_sc` (`Cor:Interp-SC`), `cor_interp_smooth` (`Cor:Interp-Smooth`), `cor_interp_convex` (`Cor:ConvexInterp`), `qHatSet_rescaled_tendsto_qHatFunc` (`Lem:SetFuncConditionsEta`), `isFuncInterpolable_zero_iff_setInterpolable_rescaled` (`Thm:SetFuncInterp_Smooth`) |
| §4 Separating hyperplane (`SeparatingHyperplane.tex:1-65`, `Appendix.tex:45-113`) | `SeparatingHyperplane.lean` | `sepHyperplaneSet_nonempty_iff_notMem_interior` (`SH_C(x)`), `shIterates`, `SHStoppingPEP`, `SHInterpQCQP`, `SHSquaredQCQP`, `SHSDP` (`Eqn:OptSH-QCQP`, `Eqn:SDP_SH`), `sh_const_step_halts_le_shMaxIter`, `sh_minimax_lower_bound`, `thm_sh_minimax_optimal` (`Thm:SH-minimax-optimal`) |
| §5 Frank–Wolfe (`FrankWolfe.tex:1-118`, `Appendix.tex:114-149`) | `FrankWolfe.lean`, `FrankWolfeZeroGrad.lean` | `fwIterates`, `pFWInfinite_le_jaggi`, `fw_interpol_ext_iff` (`Thm:FW-Interpol-Ext`), `fw_interpol_int_iff` (`Prop:FW-Interpol-Int`), `pFWInfiniteExt_eq_pFWQCQP`, `pFWInfiniteZeroGrad_eq_pFWZeroGradQCQP`, `pFWInfinite_eq_max_qcqp` (`Eqn:OptFWFinite`), `pFWQCQP_eq_pFWGramExact_of_le_dim`, `pFWRelaxed`, `pFWSubproblem`, McCormick envelopes (`IsMcCormickEnvelope`, `pFWMcCormickCell`) |
| §6.1 Epismooth gradient methods (`EpiSmooth.tex:1-105`, `Appendix.tex:196-296`) | `EpiSmooth.lean`, `EpiSmoothQuartic.lean`, `EpiSmoothPEP.lean`, `EpiSmoothSDP.lean`, `EpiSmoothConvergence.lean` | `IsEpiGMTrajectory`, `epiBallUB_ge_min`, `epiSmoothMatrix_maxEigenvalue_le_of_isLocallyBallEpiSmoothAt`, `isLocallyBallEpiSmoothAt_of_maxEigenvalue_lt` (`Prop:EpiSmooth-Properties` repaired), `negLog_isLocallyBallEpiSmoothAt`, `quarticComposite_isEpiSmooth`, `quarticComposite_isLocallyBallEpiSmoothAt`, `quarticComposite_not_hasLipschitzGrad`, `pSmoothPEP`, `pEpiSmoothPEP`, `pSmoothPEP_rescale_R`/`_L`, `pEpiSmoothPEP_rescale` (`Lem:PEP-rescaling`), `IsEpiSmoothRepairedSDPFeasible`, `pEpiSmoothRepairedSDP_eq_sq_of_le_dim` (`Eqn:SDP_EpiSmooth_FullVersion` repaired), `thm_epiSmooth_pep_convergence` (`Thm:Epi-Smooth-PEP-Convergence`), `diag_constStepMatrix_isEventuallyEpiSmoothStable`, `diag_constStepMatrix_pSmoothPEP_pos` |

## Formalization Notes

This file records the four statement discrepancies encountered while formalizing Alan Luner and Benjamin Grimmer, *Performance Estimation for Smooth and Strongly Convex Sets* (`arXiv:2410.14811`, DOI `10.1007/s10107-026-02373-x`, *Mathematical Programming*, 2026-06-01; LaTeX source corresponding to `arXiv:2410.14811`, without an `arXiv:2410.14811vN` version tag) under the paper's compiled LaTeX source (`main.tex` up to `\end{document}`), together with compiling counterexamples and repaired statements in Lean 4.

### 1. `Prop:SCProperties` (`Preliminaries.tex:116-127`): properness (`C ≠ Set.univ`) is needed for `(1) ↔ (3)` and boundedness (`Bornology.IsBounded C`) is needed for `(1) ↔ (2) ↔ (3)`

- **Source statement**: For `0 < α < ∞` and any nonempty closed convex set `C`, `Prop:SCProperties` asserts equivalence among: (1) `C` is `α`-strongly convex, (2) normal-cone inequality `⟪z₁ - z₂, n₁ - n₂⟫ ≤ α⁻¹ ‖n₁ - n₂‖^2` on `bdry C`, and (3) existence of a nonempty closed convex set `C₀` with `C₀ + C = B(0, α⁻¹)`.
- **Discrepancy**:
  - For `C = Set.univ`, `frontier Set.univ = ∅`, so conditions (1) and (2) hold vacuously, whereas `C₀ + Set.univ` is either `∅` (if `C₀ = ∅`) or `Set.univ` (if `C₀` is nonempty) and can never equal the bounded ball `B(0, α⁻¹)`.
  - Even among proper closed convex sets (`C ≠ Set.univ`), `(2)` does not imply `(1)` or `(3)` without boundedness: for `C = Set.Iic (0 : ℝ)`, `frontier C = {0}` (`z₁ = z₂ = 0`), so `(2)` holds trivially, while `C` is unbounded and fails both `(1)` and `(3)`.
- **Counterexamples**:
  - `Papers.arxiv_2410_14811.isStronglyConvexSet_univ_not_exists_add_closedBall` (`Papers/arxiv_2410_14811/Preliminaries.lean`) proves that on `ℝ` for every `0 < α < ⊤`, `C = Set.univ` satisfies (1) and (2) while failing (3).
  - `Papers.arxiv_2410_14811.iic_zero_satisfies_sc_cond2` and `Papers.arxiv_2410_14811.not_isStronglyConvexSet_Iic_zero_and_not_exists_add_closedBall` prove that the proper unbounded closed convex halfline `C = Set.Iic 0` satisfies `(2)` yet fails both `(1)` and `(3)`.
- **Repaired theorems**: `Papers.arxiv_2410_14811.isStronglyConvexSet_iff_exists_add_eq_closedBall` proves `(1) ↔ (3)` for every nonempty proper closed convex set (`C ≠ Set.univ`, which implies boundedness via `isBounded_of_isStronglyConvexSet_ne_univ`), and `Papers.arxiv_2410_14811.isStronglyConvexSet_tfae` proves the full three-way equivalence `(1) ↔ (2) ↔ (3)` for nonempty closed convex bounded sets (`Bornology.IsBounded C`).

### 2. `Thm:Interpolation_SuffWithSlack` & `Thm:Interpolation_NoSlack` (`Interpolation.tex:46-52`): empty normal-vector index set `I = ∅`

- **Source statement**: Allowing `I` or `K` to be empty (`Preliminaries.tex:155`), `Thm:Interpolation_SuffWithSlack` and `Thm:Interpolation_NoSlack` state that `S ∈ Interp(α, β, D; λ)` (with `λ = √((d+1)/(2d))` or `λ = 1` when `α = 0` or `D ≥ 2 / α`) implies `S` is `C_{α, β, D}`-interpolable.
- **Discrepancy**: Conditions `(Interp1)` and `(Interp2)` quantify universally over `i ∈ I`, so when `I = ∅` and `α > 0`, they hold vacuously for every `K`, even if `δ_k > α⁻¹` (whereas any `α`-strongly convex proper set is contained in a ball of radius `α⁻¹` and cannot have an interior point of radius `δ_k > α⁻¹`), or when `α > β` or `D < 2 / β`.
- **Counterexample**: `Papers.arxiv_2410_14811.empty_index_interpConditions_not_interpolable` (`Papers/arxiv_2410_14811/SetInterpolationSuff.lean`) proves on `ℝ` with `ι = Empty`, `κ = Unit`, `α = β = D = ⊤`, `x () = 0`, `δ () = 2` that `InterpConditions` holds for every `λ : ℝ` while `IsSetInterpolable` fails (no singleton contains `closedBall 0 2`).
- **Repaired theorems**: `Papers.arxiv_2410_14811.isSetInterpolable_of_interpConditions_jung`, `isSetInterpolable_of_interpConditions_inv_sqrt_two`, and `isSetInterpolable_iff_interpConditions_of_noSlack` add the missing conditions `α ≤ β`, `D = ⊤ ∨ 2 / β ≤ D`, and `α = 0 ∨ Nonempty ι ∨ IsEmpty κ` (alongside the paper's explicit standing assumptions `0 ≤ δ k` and `v i ≠ 0` from `Preliminaries.tex:155, 157`).

### 3. `Prop:EpiSmooth-Properties` (`EpiSmooth.tex:21-27`): boundary equality `L = λ_max(M(x))` is necessary but not sufficient for local `L`-epismoothness

- **Source statement**: For `f ∈ C^2` and `x ∈ dom f`, `Prop:EpiSmooth-Properties` states that `f` is locally `L`-epismooth at `x` if and only if `L ≥ λ_max(M(x))`.
- **Discrepancy**: At equality `L = λ_max(M(x))`, the Hessians `∇^2 f(x)` and `∇^2 b_x(x; L)` match, so higher-order Taylor terms determine whether `f(y) ≤ b_x(y; L)` holds on a neighborhood of `x`. When the fourth-order term of `f - b_x(·; L)` is positive, `L ≥ λ_max(M(x))` holds while local `L`-epismoothness fails.
- **Counterexample**: `Papers.arxiv_2410_14811.prop_epiSmooth_boundary_counterexample` (`Papers/arxiv_2410_14811/EpiSmooth.lean`) exhibits `f(y) = (1/2) ‖y‖^2 + ‖y‖^4` on `EuclideanSpace ℝ (Fin 1)` at `x = 0`, `L = 1`: `f` is convex and `C^2` with `λ_max(M(0)) = 1 = L`, yet `f(y) > b_0(y; 1)` for all `0 < ‖y‖ ≤ 1/2`, so `¬ IsLocallyBallEpiSmoothAt 1 f g 0`.
- **Repaired theorems**: `epiSmoothMatrix_maxEigenvalue_le_of_isLocallyBallEpiSmoothAt` proves necessity `λ_max(M(x)) ≤ L`, and `isLocallyBallEpiSmoothAt_of_maxEigenvalue_lt` proves sufficiency under the strict inequality `λ_max(M(x)) < L`.

### 4. `Eqn:SDP_EpiSmooth_FullVersion` (`Appendix.tex:224-248`): `t_★ f_0 ≤ 0` and `t_k f_0 ≤ 0` fail when `f_0 = 0`

- **Source statement**: The rank-1 SDP `Eqn:SDP_EpiSmooth_FullVersion` replaces `t_★ = -1` and `t_k ≤ 0` with `t_★^2 = 1`, `t_★ f_0 ≤ 0`, and `t_k f_0 ≤ 0`, arguing that if `f_0 = 0` then `b_0 = 0` and hence `f_N = 0`.
- **Discrepancy**: When `f_0 = 0`, both sign constraints `t_★ f_0 ≤ 0` and `t_k f_0 ≤ 0` reduce to `0 ≤ 0` and impose no sign on `t_★` or `t_k`. Choosing `t_★ = t_0 = 1` (sign-flipped) and `t_1 = ... = t_N = -1` permits `G = 0`, `f_0 = 0`, `f_1 = ... = f_N = -2 / L`, satisfying every constraint of `Eqn:SDP_EpiSmooth_FullVersion` for any `N ≥ 1`, `H`, `L > 0`, and `R ≥ 0` with objective `f_N^2 = 4 / L^2 > 0`, strictly exceeding `(p_ES(L, R))^2` (even at `R = 0`, where `p_ES(L, 0) = 0`, and at positive radius `N = 1, H = [1], L = 1, R = 1`, where `p_ES ≤ 1` vs. SDP value `4`).
- **Counterexamples**: `Papers.arxiv_2410_14811.epiSmoothOrigSDP_f0_zero_counterexample` and `Papers.arxiv_2410_14811.epiSmoothOrigSDP_pos_radius_gap` (`Papers/arxiv_2410_14811/EpiSmoothSDP.lean`).
- **Repaired formulation & theorem**: Replacing `Tr(F (t_★ ⊙ f_0)) ≤ 0` and `Tr(F (t_k ⊙ f_0)) ≤ 0` with the strict sign consistency constraint `0 < Tr(F (t_k ⊙ t_★))` for all `k ∈ {0, ..., N}` (`IsEpiSmoothRepairedSDPFeasible`) preserves every feasible trajectory (`pEpiSmoothRepairedSDP_bounds`) and yields exact equality with `(p_ES(L, R))^2` for `d ≥ N + 2` (`pEpiSmoothRepairedSDP_eq_sq_of_le_dim`, `pEpiSmoothRepairedSDP_eq_pEpiSmoothPEP_sq`).
