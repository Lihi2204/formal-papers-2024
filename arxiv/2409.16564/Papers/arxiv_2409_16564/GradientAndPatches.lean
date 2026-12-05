module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2409_16564.AdaptiveAlgorithm
public import Papers.arxiv_2409_16564.SelectionAndMetricDefs
import Papers.arxiv_2409_16564.ParameterAdmissibility
import Papers.arxiv_2409_16564.WaveAndFlow
import Papers.arxiv_2409_16564.WellPosedness

/-!
# Incremental Gradient Descent, Bracket Scaling, and 3D Patch Regularization for PAT

Formalizes the incremental gradient descent step, geometric bracket-precomputation limits and bound
search on `tikhonovMapObj` minimizers, and 3D sub-patch regularization operators from Sections 4.1
and 4.2 of Chao Wang and Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic
tomography* (`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`):

1. **Incremental gradient descent and bracket scaling (`sec:4.1`)**:
   exact Hilbert-space gradients for the least-squares misfit and `tikhonovMapObj`, gradient and
   fixed-point characterizations for `igDescentStep`, and geometric precomputation scaling limits
   and finite-step bound attainment for upper and lower regularization brackets on `tikhonovMapObj`
   minimizers.
2. **Patch-based regularization (`sec:4.2`)**:
   linearity (`extractPatch3DLinear`), Euclidean norm contraction (`norm_extractPatch3D_le`,
   `extractPatch3DCLM`), and continuity of 3D patch extraction `extractPatch3D`, log-prior
   decomposition of `patchRegObj` under normalizing-flow pushforward densities, and recovery of
   `tikhonovMapObj` for full-volume patches.

## Main declarations

* `Papers.arxiv_2409_16564.hasGradientAt_half_norm_sq_sub`,
  `Papers.arxiv_2409_16564.gradient_half_norm_sq_sub`,
  `Papers.arxiv_2409_16564.hasGradientAt_tikhonovMapObj`,
  `Papers.arxiv_2409_16564.igDescentStep_eq_gradient`,
  `Papers.arxiv_2409_16564.igDescentStep_eq_self_iff`,
  `Papers.arxiv_2409_16564.igDescentStep_eq_self_of_stationary`,
  `Papers.arxiv_2409_16564.igDescentStep_eq_self_iff_adjoint_eq_zero`,
  `Papers.arxiv_2409_16564.igDescentStep_eq_self_iff_gradR_eq_zero`,
  `Papers.arxiv_2409_16564.igDescentIter`,
  `Papers.arxiv_2409_16564.alg1Run`,
  `Papers.arxiv_2409_16564.alg1Run_fst_eq_closedIntervalRun`,
  `Papers.arxiv_2409_16564.alg1Run_bracket`,
  `Papers.arxiv_2409_16564.alg1Run_stop_tolerance`: Hilbert-space gradients, fixed-point
  characterizations, and coupled Algorithm 1 execution and finite-step tolerance termination.
* `Papers.arxiv_2409_16564.tendsto_pow_mul_regularizer_atTop`,
  `Papers.arxiv_2409_16564.exists_pow_mul_regularizer_le`,
  `Papers.arxiv_2409_16564.tendsto_pow_mul_regularizer_nhdsWithin_zero`,
  `Papers.arxiv_2409_16564.exists_pow_mul_regularizer_ge`: geometric bracket precomputation
  limits and finite-step bound attainment on `tikhonovMapObj` minimizers.
* `Papers.arxiv_2409_16564.extractPatch3DLinear`,
  `Papers.arxiv_2409_16564.extractPatch3DCLM`,
  `Papers.arxiv_2409_16564.norm_extractPatch3D_le`,
  `Papers.arxiv_2409_16564.opNorm_extractPatch3DCLM_le`,
  `Papers.arxiv_2409_16564.continuous_extractPatch3D`,
  `Papers.arxiv_2409_16564.extractPatch3D_fullVolume`,
  `Papers.arxiv_2409_16564.patchRegObj_eq_add`,
  `Papers.arxiv_2409_16564.patchRegObj_eq_tikhonovMapObj`,
  `Papers.arxiv_2409_16564.patchRegObj_pushforwardDensity_stdGaussian`,
  `Papers.arxiv_2409_16564.patchRegObj_fullVolume_one`,
  `Papers.arxiv_2409_16564.patchRegObj_fullVolume_of_ne_zero`,
  `Papers.arxiv_2409_16564.exists_isMinOn_patchRegObj_of_cover`: 3D patch extraction operators,
  patch-based regularization objective identities, and global minimizer existence under voxel
  coverage.

## Source correspondence

* `sec:4.1`, `alg:1`, `eq:l0-u0`: incremental gradient descent step, coupled Algorithm 1 outer and
  inner loops, and geometric bracket precomputation remark.
* `sec:4.2`, `eq:3.9`, `eq:3.10`: 3D patch extraction, patch-based regularization objective, and
  coercive minimizer existence.

## Formalization notes

Geometric bracket-precomputation existence statements (`exists_pow_mul_regularizer_le`,
`exists_pow_mul_regularizer_ge`) incorporate the coercivity and strict boundary hypotheses
(`Continuous R`, `IsCoercive R`, `∃ x₀, R x₀ < C`, and `C < R xEta` on least-squares minimizers)
documented in `Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`) for `the:1` and
`cor:exist-rx`; none in the incremental gradient or patch-regularization results.
-/

public section

namespace Papers.arxiv_2409_16564

open Filter InnerProductSpace Set TauCeti
open scoped Gradient InnerProductSpace Real Topology

/-! ### 1. Incremental Gradient Descent and Bracket Scaling -/

section IncrementalGradientAndScaling

/-- Exact Hilbert-space gradient of the least-squares data-misfit term
`w ↦ (1 / 2) * ‖F w - y‖ ^ 2`: its gradient at `z` is `F.adjoint (F z - y)`. -/
theorem hasGradientAt_half_norm_sq_sub {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (y : G) (z : E) :
    HasGradientAt (fun w ↦ (1 / 2 : ℝ) * ‖F w - y‖ ^ 2) (F.adjoint (F z - y)) z := by
  have hsub : HasFDerivAt (fun w ↦ F w - y) F z := F.hasFDerivAt.sub_const y
  have hsq : HasFDerivAt (fun w ↦ ‖F w - y‖ ^ 2) (2 • (innerSL ℝ (F z - y)).comp F) z :=
    hsub.norm_sq
  have hhalf : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ‖F w - y‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (F z - y)).comp F)) z :=
    hsq.const_smul (1 / 2 : ℝ)
  have hdual : (1 / 2 : ℝ) • (2 • (innerSL ℝ (F z - y)).comp F) =
      toDual ℝ E (F.adjoint (F z - y)) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      innerSL_apply_apply, toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, ← hdual]
  exact hhalf

/-- Evaluation of `gradient (fun w ↦ (1 / 2 : ℝ) * ‖F w - y‖ ^ 2) z = F.adjoint (F z - y)`. -/
theorem gradient_half_norm_sq_sub {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (y : G) (z : E) :
    gradient (fun w ↦ (1 / 2 : ℝ) * ‖F w - y‖ ^ 2) z = F.adjoint (F z - y) :=
  (hasGradientAt_half_norm_sq_sub F y z).gradient

/-- Gradient of `tikhonovMapObj F R lam y` at `z` when `HasGradientAt R gradRz z`. -/
theorem hasGradientAt_tikhonovMapObj {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) {R : E → ℝ} {gradRz : E} {lam : ℝ} {y : G} {z : E}
    (hR : HasGradientAt R gradRz z) :
    HasGradientAt (tikhonovMapObj F R lam y) (F.adjoint (F z - y) + lam • gradRz) z := by
  have heq : tikhonovMapObj F R lam y =
      fun w ↦ (1 / 2 : ℝ) * ‖F w - y‖ ^ 2 + lam * R w := by
    ext w
    rw [tikhonovMapObj_apply, norm_sub_rev]
  rw [heq, hasGradientAt_iff_hasFDerivAt, map_add, map_smul]
  exact (hasGradientAt_half_norm_sq_sub F y z).hasFDerivAt.add
    (hR.hasFDerivAt.const_smul lam)

/-- Rewriting `igDescentStep` explicitly using `gradient (fun w ↦ (1 / 2) * ‖F w - y‖ ^ 2)`. -/
theorem igDescentStep_eq_gradient {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (gradR : E → E) (y : G) (s t lam : ℝ) (z : E) :
    igDescentStep F gradR y s t lam z =
      let zTilde := z - s • gradient (fun w ↦ (1 / 2 : ℝ) * ‖F w - y‖ ^ 2) z
      zTilde - (t * lam) • gradR zTilde := by
  rw [igDescentStep_def, gradient_half_norm_sq_sub]

/-- Necessary and sufficient fixed-point characterization of `igDescentStep`. -/
theorem igDescentStep_eq_self_iff {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (gradR : E → E) (y : G) (s t lam : ℝ) (z : E) :
    igDescentStep F gradR y s t lam z = z ↔
      s • F.adjoint (F z - y) + (t * lam) • gradR (z - s • F.adjoint (F z - y)) = 0 := by
  rw [igDescentStep_def]
  constructor
  · intro h
    calc
      s • F.adjoint (F z - y) + (t * lam) • gradR (z - s • F.adjoint (F z - y))
        = z - (z - s • F.adjoint (F z - y) -
            (t * lam) • gradR (z - s • F.adjoint (F z - y))) := by abel
      _ = z - z := by rw [h]
      _ = 0 := sub_self z
  · intro h
    calc
      z - s • F.adjoint (F z - y) - (t * lam) • gradR (z - s • F.adjoint (F z - y))
        = z - (s • F.adjoint (F z - y) +
            (t * lam) • gradR (z - s • F.adjoint (F z - y))) := by abel
      _ = z - 0 := by rw [h]
      _ = z := sub_zero z

/-- A simultaneous stationary point of the data misfit and regularizer is a fixed point of
`igDescentStep`. -/
theorem igDescentStep_eq_self_of_stationary {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (gradR : E → E) (y : G) (s t lam : ℝ) {z : E}
    (hdata : F.adjoint (F z - y) = 0) (hreg : gradR z = 0) :
    igDescentStep F gradR y s t lam z = z := by
  rw [igDescentStep_eq_self_iff, hdata, smul_zero, sub_zero, hreg, smul_zero, add_zero]

/-- When `t * lam = 0` and `s ≠ 0`, fixed points of `igDescentStep` are precisely solutions of the
normal equations `F* (F z - y) = 0`. -/
theorem igDescentStep_eq_self_iff_adjoint_eq_zero {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (gradR : E → E) (y : G) {s t lam : ℝ} (hs : s ≠ 0) (htl : t * lam = 0)
    (z : E) :
    igDescentStep F gradR y s t lam z = z ↔ F.adjoint (F z - y) = 0 := by
  rw [igDescentStep_eq_self_iff, htl, zero_smul, add_zero, smul_eq_zero, or_iff_right hs]

/-- At a normal-equation point `F* (F z - y) = 0`, if `t ≠ 0` and `lam ≠ 0`, `z` is a fixed point
of `igDescentStep` if and only if `gradR z = 0`. -/
theorem igDescentStep_eq_self_iff_gradR_eq_zero {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (gradR : E → E) (y : G) (s : ℝ) {t lam : ℝ} (ht : t ≠ 0) (hlam : lam ≠ 0)
    {z : E} (hdata : F.adjoint (F z - y) = 0) :
    igDescentStep F gradR y s t lam z = z ↔ gradR z = 0 := by
  rw [igDescentStep_eq_self_iff, hdata, smul_zero, zero_add, sub_zero, smul_eq_zero,
    or_iff_right (mul_ne_zero ht hlam)]

/-- Inner `J`-step incremental gradient descent update (`alg:1`, `glow_3rd_clean.tex:835-841`),
iterating `igDescentStep F gradR y s t lam` `J` times from `z₀ = x`. -/
noncomputable def igDescentIter {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (gradR : E → E) (y : G) (s t lam : ℝ) (J : ℕ) (x : E) : E :=
  (igDescentStep F gradR y s t lam)^[J] x

theorem igDescentIter_def {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (gradR : E → E) (y : G) (s t lam : ℝ) (J : ℕ) (x : E) :
    igDescentIter F gradR y s t lam J x = (igDescentStep F gradR y s t lam)^[J] x := by rfl

/-- Coupled execution `(st_i, x^i)` of Algorithm 1 (`alg:1`, `glow_3rd_clean.tex:833-848`),
alternating `J` inner incremental gradient steps `x^{i+1} = igDescentIter ... st_i.lam J x^i` with
the adaptive closed-interval update `st_{i+1} = closedIntervalStep st_i (R x^{i+1}) C beta`. -/
noncomputable def alg1Run {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (R : E → ℝ) (gradR : E → E) (y : G) (s t C beta : ℝ) (J : ℕ)
    (st₀ : ClosedIntervalState) (x₀ : E) : ℕ → ClosedIntervalState × E
  | 0 => (st₀, x₀)
  | n + 1 =>
    let cur := alg1Run F R gradR y s t C beta J st₀ x₀ n
    let xNext := igDescentIter F gradR y s t cur.1.lam J cur.2
    (closedIntervalStep cur.1 (R xNext) C beta, xNext)

@[simp, grind =]
theorem alg1Run_zero {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (R : E → ℝ) (gradR : E → E) (y : G) (s t C beta : ℝ) (J : ℕ)
    (st₀ : ClosedIntervalState) (x₀ : E) :
    alg1Run F R gradR y s t C beta J st₀ x₀ 0 = (st₀, x₀) := by rfl

@[simp, grind =]
theorem alg1Run_succ {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (R : E → ℝ) (gradR : E → E) (y : G) (s t C beta : ℝ) (J : ℕ)
    (st₀ : ClosedIntervalState) (x₀ : E) (n : ℕ) :
    alg1Run F R gradR y s t C beta J st₀ x₀ (n + 1) =
      let cur := alg1Run F R gradR y s t C beta J st₀ x₀ n
      let xNext := igDescentIter F gradR y s t cur.1.lam J cur.2
      (closedIntervalStep cur.1 (R xNext) C beta, xNext) := by rfl

/-- The bracket component of `alg1Run` equals `closedIntervalRun` along the sequence of inner-loop
regularizer evaluations `k ↦ R (alg1Run ... (k + 1)).2`. -/
theorem alg1Run_fst_eq_closedIntervalRun {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (R : E → ℝ) (gradR : E → E) (y : G) (s t C beta : ℝ) (J : ℕ)
    (st₀ : ClosedIntervalState) (x₀ : E) (n : ℕ) :
    (alg1Run F R gradR y s t C beta J st₀ x₀ n).1 =
      closedIntervalRun st₀
        (fun k ↦ R (alg1Run F R gradR y s t C beta J st₀ x₀ (k + 1)).2) C beta n := by
  induction n with
  | zero => rw [alg1Run_zero, closedIntervalRun_zero]
  | succ k ih =>
    rw [closedIntervalRun_succ, ← ih, alg1Run_succ]

/-- Every outer iteration of coupled `alg1Run` preserves the bracket ordering `l_n ≤ λ_n ≤ u_n`. -/
theorem alg1Run_bracket {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (R : E → ℝ) (gradR : E → E) (y : G) (s t C : ℝ) {beta : ℝ} (J : ℕ)
    {st₀ : ClosedIntervalState} (x₀ : E) (hl : st₀.lower ≤ st₀.lam) (hu : st₀.lam ≤ st₀.upper)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (n : ℕ) :
    (alg1Run F R gradR y s t C beta J st₀ x₀ n).1.lower ≤
        (alg1Run F R gradR y s t C beta J st₀ x₀ n).1.lam ∧
      (alg1Run F R gradR y s t C beta J st₀ x₀ n).1.lam ≤
        (alg1Run F R gradR y s t C beta J st₀ x₀ n).1.upper := by
  rw [alg1Run_fst_eq_closedIntervalRun]
  exact closedIntervalRun_bracket _ C hl hu hb0 hb1 n

/-- Finite-step stopping theorem for coupled Algorithm 1 (`alg:1`, `glow_3rd_clean.tex:833-848`):
from `st₀.lam = st₀.lower` (or a `beta` / `1 - beta` ratio point) with `st₀.lower ≤ st₀.upper`,
`0 < beta < 1`, `0 ≤ ε₁`, and `0 < ε₂`, there exists an outer iteration `N : ℕ` where either
`|R(x^{N+1}) - C| ≤ ε₁` or `|u_N - l_N| ≤ ε₂`. -/
theorem alg1Run_stop_tolerance {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (R : E → ℝ) (gradR : E → E) (y : G) (s t C beta ε₁ ε₂ : ℝ) (J : ℕ)
    {st₀ : ClosedIntervalState} (x₀ : E) (hle : st₀.lower ≤ st₀.upper)
    (hinit : st₀.lam = st₀.lower ∨ IsRatioPoint st₀ beta ∨ IsRatioPoint st₀ (1 - beta))
    (hb0 : 0 < beta) (hb1 : beta < 1) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 < ε₂) :
    ∃ N : ℕ,
      |R (alg1Run F R gradR y s t C beta J st₀ x₀ (N + 1)).2 - C| ≤ ε₁ ∨
        |(alg1Run F R gradR y s t C beta J st₀ x₀ N).1.upper -
          (alg1Run F R gradR y s t C beta J st₀ x₀ N).1.lower| ≤ ε₂ := by
  obtain ⟨N, hN⟩ := closedIntervalRun_stop_tolerance
    (fun k ↦ R (alg1Run F R gradR y s t C beta J st₀ x₀ (k + 1)).2)
    C beta ε₁ ε₂ hle hinit hb0 hb1 hε₁ hε₂
  refine ⟨N, ?_⟩
  rwa [alg1Run_fst_eq_closedIntervalRun]

/-- Geometric upper-bracket scaling: for `beta > 1` and `lam₀ > 0`, `beta ^ k * lam₀ → +∞` as
`k → ∞`. -/
private theorem tendsto_pow_mul_atTop {beta lam₀ : ℝ} (hb : 1 < beta) (hlam : 0 < lam₀) :
    Tendsto (fun k : ℕ ↦ beta ^ k * lam₀) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const hlam

/-- Geometric lower-bracket scaling: for `0 < beta < 1` and `lam₀ > 0`, `beta ^ k * lam₀ → 0⁺` as
`k → ∞`. -/
private theorem tendsto_pow_mul_nhdsWithin_zero {beta lam₀ : ℝ} (hb0 : 0 < beta) (hb1 : beta < 1)
    (hlam : 0 < lam₀) :
    Tendsto (fun k : ℕ ↦ beta ^ k * lam₀) atTop (𝓝[>] 0) :=
  tendsto_inf.2
    ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1).mul_const lam₀,
     tendsto_principal.2 <| Filter.Eventually.of_forall fun k ↦ mul_pos (pow_pos hb0 k) hlam⟩

/-- Repeatedly multiplying `lam₀ > 0` by `beta > 1` exceeds any upper bound `M`. -/
private theorem exists_pow_mul_ge {beta lam₀ : ℝ} (hb : 1 < beta) (hlam : 0 < lam₀) (M : ℝ) :
    ∃ k : ℕ, M ≤ beta ^ k * lam₀ :=
  ((tendsto_pow_mul_atTop hb hlam).eventually_ge_atTop M).exists

/-- Repeatedly multiplying `lam₀ > 0` by `0 < beta < 1` enters `(0, δ]` in finitely many steps. -/
private theorem exists_pow_mul_le {beta lam₀ : ℝ} (hb0 : 0 < beta) (hb1 : beta < 1)
    (hlam : 0 < lam₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < beta ^ k * lam₀ ∧ beta ^ k * lam₀ ≤ δ := by
  have ht := tendsto_pow_mul_nhdsWithin_zero hb0 hb1 hlam
  obtain ⟨k, hk⟩ := ((tendsto_order.1 (ht.mono_right nhdsWithin_le_nhds)).2 δ hδ).exists
  exact ⟨k, mul_pos (pow_pos hb0 k) hlam, hk.le⟩

/-- Geometric upper-bracket limit on `tikhonovMapObj` minimizers: for `beta > 1` and `lam₀ > 0`,
under `Continuous R` and `IsCoercive R`, there exists a global minimizer `xBar` of `R` such that
`R (xLam (beta ^ k * lam₀)) → R xBar` as `k → ∞`. -/
theorem tendsto_pow_mul_regularizer_atTop {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) (hCoerc : IsCoercive R) {y : G} {xLam : ℝ → E}
    (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F R lam y) Set.univ (xLam lam))
    {beta lam₀ : ℝ} (hb : 1 < beta) (hlam₀ : 0 < lam₀) :
    ∃ xBar : E, IsMinOn R Set.univ xBar ∧
      Tendsto (fun k : ℕ ↦ R (xLam (beta ^ k * lam₀))) atTop (𝓝 (R xBar)) := by
  obtain ⟨xBar, hxBar, htend⟩ := thm_monotonicity_of_R_tendsto_atTop hR hCoerc hmin
  exact ⟨xBar, hxBar, htend.comp (tendsto_pow_mul_atTop hb hlam₀)⟩

/-- Geometric upper-bracket precomputation: for `beta > 1` and `lam₀ > 0`, if `Continuous R`,
`IsCoercive R`, and `∃ x₀ : E, R x₀ < C`, iterating `lam_k = beta ^ k * lam₀` finds `k : ℕ` with
`0 < beta ^ k * lam₀` and `R (xLam (beta ^ k * lam₀)) ≤ C`. -/
theorem exists_pow_mul_regularizer_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) (hCoerc : IsCoercive R) {y : G} {xLam : ℝ → E}
    (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F R lam y) Set.univ (xLam lam))
    {beta lam₀ : ℝ} (hb : 1 < beta) (hlam₀ : 0 < lam₀) {C : ℝ} (hC : ∃ x₀ : E, R x₀ < C) :
    ∃ k : ℕ, 0 < beta ^ k * lam₀ ∧ R (xLam (beta ^ k * lam₀)) ≤ C := by
  obtain ⟨xBar, hxBar, htend⟩ := tendsto_pow_mul_regularizer_atTop hR hCoerc hmin hb hlam₀
  obtain ⟨x₀, hx₀⟩ := hC
  have hlt : R xBar < C := (hxBar (mem_univ x₀)).trans_lt hx₀
  obtain ⟨k, hk⟩ := ((tendsto_order.1 htend).2 C hlt).exists
  exact ⟨k, mul_pos (pow_pos (zero_lt_one.trans hb) k) hlam₀, hk.le⟩

/-- Geometric lower-bracket limit on `tikhonovMapObj` minimizers: on finite-dimensional `E`, for
`0 < beta < 1` and `lam₀ > 0`, under `Continuous R` and `IsCoercive R`, there exists a minimal-`R`
global least-squares minimizer `xUnder` such that `R (xLam (beta ^ k * lam₀)) → R xUnder` as
`k → ∞`. -/
theorem tendsto_pow_mul_regularizer_nhdsWithin_zero {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E →L[ℝ] G} {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) {y : G}
    {xLam : ℝ → E} (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F R lam y) Set.univ (xLam lam))
    {beta lam₀ : ℝ} (hb0 : 0 < beta) (hb1 : beta < 1) (hlam₀ : 0 < lam₀) :
    ∃ xUnder : E, IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ xUnder ∧
      IsMinOn R {x : E | IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x} xUnder ∧
      Tendsto (fun k : ℕ ↦ R (xLam (beta ^ k * lam₀))) atTop (𝓝 (R xUnder)) := by
  obtain ⟨xUnder, hxLS, hxR, htend⟩ :=
    thm_monotonicity_of_R_tendsto_nhdsWithin_zero hR hCoerc hmin
  exact ⟨xUnder, hxLS, hxR, htend.comp (tendsto_pow_mul_nhdsWithin_zero hb0 hb1 hlam₀)⟩

/-- Geometric lower-bracket precomputation: on finite-dimensional `E`, for `0 < beta < 1` and
`lam₀ > 0`, if `Continuous R`, `IsCoercive R`, and `C < R xEta` for every global least-squares
minimizer `xEta`, iterating `lam_k = beta ^ k * lam₀` finds `k : ℕ` with `0 < beta ^ k * lam₀` and
`C ≤ R (xLam (beta ^ k * lam₀))`. -/
theorem exists_pow_mul_regularizer_ge {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G}
    {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) {y : G} {xLam : ℝ → E}
    (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F R lam y) Set.univ (xLam lam))
    {beta lam₀ : ℝ} (hb0 : 0 < beta) (hb1 : beta < 1) (hlam₀ : 0 < lam₀) {C : ℝ}
    (hC : ∀ xEta : E, IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ xEta → C < R xEta) :
    ∃ k : ℕ, 0 < beta ^ k * lam₀ ∧ C ≤ R (xLam (beta ^ k * lam₀)) := by
  obtain ⟨xUnder, hxLS, _, htend⟩ :=
    tendsto_pow_mul_regularizer_nhdsWithin_zero hR hCoerc hmin hb0 hb1 hlam₀
  obtain ⟨k, hk⟩ := ((tendsto_order.1 htend).1 C (hC xUnder hxLS)).exists
  exact ⟨k, mul_pos (pow_pos hb0 k) hlam₀, hk.le⟩

end IncrementalGradientAndScaling

/-! ### 2. Patch-Based Regularization -/

section PatchRegularization

/-- Linear map realizing 3D patch extraction `extractPatch3D hi hj hk`. -/
def extractPatch3DLinear {Mx My Mz Nx Ny Nz i₀ j₀ k₀ : ℕ}
    (hi : i₀ + Nx ≤ Mx) (hj : j₀ + Ny ≤ My) (hk : k₀ + Nz ≤ Mz) :
    EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) where
  toFun := extractPatch3D hi hj hk
  map_add' x y := by
    ext p
    simp [extractPatch3D_apply]
  map_smul' c x := by
    ext p
    simp [extractPatch3D_apply]

@[simp, grind =]
theorem extractPatch3DLinear_apply {Mx My Mz Nx Ny Nz i₀ j₀ k₀ : ℕ}
    (hi : i₀ + Nx ≤ Mx) (hj : j₀ + Ny ≤ My) (hk : k₀ + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    extractPatch3DLinear hi hj hk x = extractPatch3D hi hj hk x := by rfl

/-- Extracting a 3D sub-patch never increases Euclidean `L²` norm:
`‖extractPatch3D hi hj hk x‖ ≤ ‖x‖`. -/
theorem norm_extractPatch3D_le {Mx My Mz Nx Ny Nz i₀ j₀ k₀ : ℕ}
    (hi : i₀ + Nx ≤ Mx) (hj : j₀ + Ny ≤ My) (hk : k₀ + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    ‖extractPatch3D hi hj hk x‖ ≤ ‖x‖ := by
  let idx : (Fin Nx × Fin Ny × Fin Nz) → (Fin Mx × Fin My × Fin Mz) :=
    fun p ↦ (⟨i₀ + p.1.val, by omega⟩, ⟨j₀ + p.2.1.val, by omega⟩, ⟨k₀ + p.2.2.val, by omega⟩)
  have hinj : Function.Injective idx := by
    intro p q hpq
    have h1 : i₀ + p.1.val = i₀ + q.1.val := congrArg (fun r ↦ r.1.val) hpq
    have h2 : j₀ + p.2.1.val = j₀ + q.2.1.val := congrArg (fun r ↦ r.2.1.val) hpq
    have h3 : k₀ + p.2.2.val = k₀ + q.2.2.val := congrArg (fun r ↦ r.2.2.val) hpq
    ext <;> omega
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ p : Fin Nx × Fin Ny × Fin Nz, (extractPatch3D hi hj hk x p) ^ 2
      = ∑ p : Fin Nx × Fin Ny × Fin Nz, (x (idx p)) ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [extractPatch3D_apply]
    _ = ∑ q ∈ Finset.univ.image idx, (x q) ^ 2 := by
        rw [Finset.sum_image (fun p _ q _ hpq ↦ hinj hpq)]
    _ ≤ ∑ q : Fin Mx × Fin My × Fin Mz, (x q) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Continuous linear map realizing 3D patch extraction `extractPatch3D hi hj hk`. -/
noncomputable def extractPatch3DCLM {Mx My Mz Nx Ny Nz i₀ j₀ k₀ : ℕ}
    (hi : i₀ + Nx ≤ Mx) (hj : j₀ + Ny ≤ My) (hk : k₀ + Nz ≤ Mz) :
    EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →L[ℝ]
      EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) :=
  (extractPatch3DLinear hi hj hk).mkContinuous 1 fun x ↦ by
    simpa only [one_mul, extractPatch3DLinear_apply] using norm_extractPatch3D_le hi hj hk x

@[simp, grind =]
theorem extractPatch3DCLM_apply {Mx My Mz Nx Ny Nz i₀ j₀ k₀ : ℕ}
    (hi : i₀ + Nx ≤ Mx) (hj : j₀ + Ny ≤ My) (hk : k₀ + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    extractPatch3DCLM hi hj hk x = extractPatch3D hi hj hk x := by rfl

/-- The operator norm of `extractPatch3DCLM` is at most `1`. -/
theorem opNorm_extractPatch3DCLM_le {Mx My Mz Nx Ny Nz i₀ j₀ k₀ : ℕ}
    (hi : i₀ + Nx ≤ Mx) (hj : j₀ + Ny ≤ My) (hk : k₀ + Nz ≤ Mz) :
    ‖extractPatch3DCLM hi hj hk‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- 3D patch extraction `extractPatch3D` is continuous. -/
theorem continuous_extractPatch3D {Mx My Mz Nx Ny Nz i₀ j₀ k₀ : ℕ}
    (hi : i₀ + Nx ≤ Mx) (hj : j₀ + Ny ≤ My) (hk : k₀ + Nz ≤ Mz) :
    Continuous (extractPatch3D hi hj hk) :=
  (extractPatch3DCLM hi hj hk).continuous

/-- Full-volume patch extraction with offset `(0, 0, 0)` and patch dimensions `(Mx, My, Mz)` is
the identity map. -/
theorem extractPatch3D_fullVolume {Mx My Mz : ℕ}
    (hi : 0 + Mx ≤ Mx) (hj : 0 + My ≤ My) (hk : 0 + Mz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    extractPatch3D hi hj hk x = x := by
  ext p
  rw [extractPatch3D_apply]
  refine congrArg x ?_
  ext <;> simp

/-- Additive log-prior decomposition of `patchRegObj` into quadratic data misfit plus weighted
average negative log-prior across the `M` patches. -/
theorem patchRegObj_eq_add {Mx My Mz Nx Ny Nz M Dy : ℕ}
    (F : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (y : EuclideanSpace ℝ (Fin Dy)) (lam : ℝ)
    (piTheta : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) → ℝ)
    (offsets : Fin M → ℕ × ℕ × ℕ)
    (hi : ∀ m, (offsets m).1 + Nx ≤ Mx)
    (hj : ∀ m, (offsets m).2.1 + Ny ≤ My)
    (hk : ∀ m, (offsets m).2.2 + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    patchRegObj F y lam piTheta offsets hi hj hk x =
      (1 / 2 : ℝ) * ‖y - F x‖ ^ 2 +
        (lam / (M : ℝ)) *
          ∑ m : Fin M, (-Real.log (piTheta (extractPatch3D (hi m) (hj m) (hk m) x))) := by
  rw [patchRegObj_def, norm_sub_rev, Finset.sum_neg_distrib]
  ring

/-- `patchRegObj` equals `tikhonovMapObj` with the patch-averaged negative log-prior regularizer.
-/
theorem patchRegObj_eq_tikhonovMapObj {Mx My Mz Nx Ny Nz M Dy : ℕ}
    (F : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (y : EuclideanSpace ℝ (Fin Dy)) (lam : ℝ)
    (piTheta : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) → ℝ)
    (offsets : Fin M → ℕ × ℕ × ℕ)
    (hi : ∀ m, (offsets m).1 + Nx ≤ Mx)
    (hj : ∀ m, (offsets m).2.1 + Ny ≤ My)
    (hk : ∀ m, (offsets m).2.2 + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    patchRegObj F y lam piTheta offsets hi hj hk x =
      tikhonovMapObj F
        (fun z ↦ (M : ℝ)⁻¹ *
          ∑ m : Fin M, (-Real.log (piTheta (extractPatch3D (hi m) (hj m) (hk m) z))))
        lam y x := by
  rw [patchRegObj_eq_add, tikhonovMapObj_apply]
  ring

/-- Log-prior decomposition of `patchRegObj` when `piTheta` is a `NormalizingFlow` pushforward
density composed with `toLatent` (`M ≠ 0`): the objective equals `tikhonovMapObj` with the
patch-averaged flow regularizer up to the additive Gaussian normalization constant. -/
theorem patchRegObj_pushforwardDensity_stdGaussian {Mx My Mz Nx Ny Nz M Dy D : ℕ}
    (hM : M ≠ 0)
    (F : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (y : EuclideanSpace ℝ (Fin Dy)) (lam : ℝ) (N : NormalizingFlow D)
    (toLatent : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) → EuclideanSpace ℝ (Fin D))
    (offsets : Fin M → ℕ × ℕ × ℕ)
    (hi : ∀ m, (offsets m).1 + Nx ≤ Mx)
    (hj : ∀ m, (offsets m).2.1 + Ny ≤ My)
    (hk : ∀ m, (offsets m).2.2 + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    patchRegObj F y lam (fun p ↦ N.pushforwardDensity (stdGaussianDensity D) (toLatent p))
        offsets hi hj hk x =
      tikhonovMapObj F
        (fun z ↦ (M : ℝ)⁻¹ *
          ∑ m : Fin M, N.regularizer (toLatent (extractPatch3D (hi m) (hj m) (hk m) z)))
        lam y x + lam * ((D : ℝ) / 2) * Real.log (2 * Real.pi) := by
  rw [patchRegObj_eq_tikhonovMapObj, tikhonovMapObj_apply, tikhonovMapObj_apply]
  simp_rw [N.neg_log_pushforwardDensity_stdGaussian, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hM', one_mul]
  ring

/-- Special case `M = 1` with full-volume patch (`Nx = Mx`, `Ny = My`, `Nz = Mz`) and zero offset
recovers the standard `tikhonovMapObj` with `-Real.log ∘ piTheta`. -/
theorem patchRegObj_fullVolume_one {Mx My Mz Dy : ℕ}
    (F : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (y : EuclideanSpace ℝ (Fin Dy)) (lam : ℝ)
    (piTheta : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) → ℝ)
    (offsets : Fin 1 → ℕ × ℕ × ℕ) (h0 : offsets 0 = (0, 0, 0))
    (hi : ∀ m, (offsets m).1 + Mx ≤ Mx)
    (hj : ∀ m, (offsets m).2.1 + My ≤ My)
    (hk : ∀ m, (offsets m).2.2 + Mz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    patchRegObj F y lam piTheta offsets hi hj hk x =
      tikhonovMapObj F (fun z ↦ -Real.log (piTheta z)) lam y x := by
  rw [patchRegObj_eq_tikhonovMapObj, tikhonovMapObj_apply, tikhonovMapObj_apply,
    Fin.sum_univ_one]
  have hpatch : extractPatch3D (hi 0) (hj 0) (hk 0) x = x := by
    ext p
    rw [extractPatch3D_apply]
    have h01 : (offsets 0).1 = 0 := congrArg Prod.fst h0
    have h02 : (offsets 0).2.1 = 0 := congrArg (fun t ↦ t.2.1) h0
    have h03 : (offsets 0).2.2 = 0 := congrArg (fun t ↦ t.2.2) h0
    refine congrArg x ?_
    ext <;> simp [h01, h02, h03]
  rw [hpatch]
  simp

/-- Any nonempty batch (`M ≠ 0`) of full-volume zero-offset patches reduces `patchRegObj` to
`tikhonovMapObj`. -/
theorem patchRegObj_fullVolume_of_ne_zero {Mx My Mz M Dy : ℕ} (hM : M ≠ 0)
    (F : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (y : EuclideanSpace ℝ (Fin Dy)) (lam : ℝ)
    (piTheta : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) → ℝ)
    (offsets : Fin M → ℕ × ℕ × ℕ) (h0 : ∀ m, offsets m = (0, 0, 0))
    (hi : ∀ m, (offsets m).1 + Mx ≤ Mx)
    (hj : ∀ m, (offsets m).2.1 + My ≤ My)
    (hk : ∀ m, (offsets m).2.2 + Mz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    patchRegObj F y lam piTheta offsets hi hj hk x =
      tikhonovMapObj F (fun z ↦ -Real.log (piTheta z)) lam y x := by
  rw [patchRegObj_eq_tikhonovMapObj, tikhonovMapObj_apply, tikhonovMapObj_apply]
  have hpatch : ∀ m : Fin M, extractPatch3D (hi m) (hj m) (hk m) x = x := fun m ↦ by
    ext p
    rw [extractPatch3D_apply]
    have hm1 : (offsets m).1 = 0 := congrArg Prod.fst (h0 m)
    have hm2 : (offsets m).2.1 = 0 := congrArg (fun t ↦ t.2.1) (h0 m)
    have hm3 : (offsets m).2.2 = 0 := congrArg (fun t ↦ t.2.2) (h0 m)
    refine congrArg x ?_
    ext <;> simp [hm1, hm2, hm3]
  simp_rw [hpatch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  field_simp [hM']

/-- Global minimizer existence for `patchRegObj` (`sec:4.2`, `eq:3.9`) under a coercive
`NormalizingFlow` patch prior when the `M` patches (`0 < M`) cover every voxel of the `Mx × My × Mz`
volume and `0 < lam`. -/
theorem exists_isMinOn_patchRegObj_of_cover {Mx My Mz Nx Ny Nz M Dy D : ℕ}
    (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    (F : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (y : EuclideanSpace ℝ (Fin Dy)) (N : NormalizingFlow D) (hCoerc : IsCoercive N.regularizer)
    (toLatent : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) ≃L[ℝ] EuclideanSpace ℝ (Fin D))
    (offsets : Fin M → ℕ × ℕ × ℕ)
    (hi : ∀ m, (offsets m).1 + Nx ≤ Mx)
    (hj : ∀ m, (offsets m).2.1 + Ny ≤ My)
    (hk : ∀ m, (offsets m).2.2 + Nz ≤ Mz)
    (hCover : ∀ q : Fin Mx × Fin My × Fin Mz, ∃ m : Fin M,
      (offsets m).1 ≤ q.1.val ∧ q.1.val < (offsets m).1 + Nx ∧
      (offsets m).2.1 ≤ q.2.1.val ∧ q.2.1.val < (offsets m).2.1 + Ny ∧
      (offsets m).2.2 ≤ q.2.2.val ∧ q.2.2.val < (offsets m).2.2 + Nz) :
    ∃ xMin : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz),
      IsMinOn
        (patchRegObj F y lam
          (fun p ↦ N.pushforwardDensity (stdGaussianDensity D) (toLatent p)) offsets hi hj hk)
        Set.univ xMin := by
  let R₁ : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) → ℝ := fun u ↦ N.regularizer (toLatent u)
  have hR₁_cont : Continuous R₁ := N.continuous_regularizer.comp toLatent.continuous
  have hR₁_coerc : IsCoercive R₁ := by
    rw [isCoercive_iff_tendsto_norm]
    intro B
    obtain ⟨C₀, hC₀⟩ := (isCoercive_iff_tendsto_norm N.regularizer).mp hCoerc B
    let opS : ℝ := max ‖toLatent.symm.toContinuousLinearMap‖ 1
    have hopS : 0 < opS := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    refine ⟨opS * max C₀ 0, fun u hu ↦ hC₀ (toLatent u) ?_⟩
    have hnorm_u : ‖u‖ ≤ opS * ‖toLatent u‖ := by
      calc
        ‖u‖ = ‖toLatent.symm (toLatent u)‖ := by rw [toLatent.symm_apply_apply]
        _ ≤ ‖toLatent.symm.toContinuousLinearMap‖ * ‖toLatent u‖ :=
          toLatent.symm.toContinuousLinearMap.le_opNorm (toLatent u)
        _ ≤ opS * ‖toLatent u‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _)
    exact (le_max_left C₀ 0).trans ((mul_le_mul_iff_of_pos_left hopS).mp (hu.trans hnorm_u))
  obtain ⟨u₀, hu₀Min⟩ := exists_isMinOn_univ_of_continuous_isCoercive hR₁_cont hR₁_coerc
  let Ravg : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) → ℝ := fun z ↦
    (M : ℝ)⁻¹ * ∑ m : Fin M, R₁ (extractPatch3D (hi m) (hj m) (hk m) z)
  have hRavg_cont : Continuous Ravg :=
    continuous_const.mul
      (continuous_finsetSum _ fun m _ ↦ hR₁_cont.comp (continuous_extractPatch3D _ _ _))
  have hnorm_cover : ∀ z : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz),
      ‖z‖ ^ 2 ≤ (Fintype.card (Fin Mx × Fin My × Fin Mz) : ℝ) *
        ∑ m : Fin M, ‖extractPatch3D (hi m) (hj m) (hk m) z‖ ^ 2 := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hq_le : ∀ q : Fin Mx × Fin My × Fin Mz,
        (z q) ^ 2 ≤ ∑ m : Fin M, ‖extractPatch3D (hi m) (hj m) (hk m) z‖ ^ 2 := fun q ↦ by
      obtain ⟨m, hi1, hi2, hj1, hj2, hk1, hk2⟩ := hCover q
      let p : Fin Nx × Fin Ny × Fin Nz :=
        (⟨q.1.val - (offsets m).1, by omega⟩,
         ⟨q.2.1.val - (offsets m).2.1, by omega⟩,
         ⟨q.2.2.val - (offsets m).2.2, by omega⟩)
      have hp_eq : extractPatch3D (hi m) (hj m) (hk m) z p = z q := by
        rw [extractPatch3D_apply]
        refine congrArg z ?_
        ext <;> simp [p] <;> omega
      have hp_le : (z q) ^ 2 ≤ ‖extractPatch3D (hi m) (hj m) (hk m) z‖ ^ 2 := by
        rw [← hp_eq, EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
      exact hp_le.trans
        (Finset.single_le_sum
          (f := fun m' : Fin M ↦ ‖extractPatch3D (hi m') (hj m') (hk m') z‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m))
    calc
      ∑ q : Fin Mx × Fin My × Fin Mz, (z q) ^ 2
        ≤ ∑ _q : Fin Mx × Fin My × Fin Mz,
            (∑ m : Fin M, ‖extractPatch3D (hi m) (hj m) (hk m) z‖ ^ 2) :=
          Finset.sum_le_sum fun q _ ↦ hq_le q
      _ = (Fintype.card (Fin Mx × Fin My × Fin Mz) : ℝ) *
            ∑ m : Fin M, ‖extractPatch3D (hi m) (hj m) (hk m) z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hRavg_coerc : IsCoercive Ravg := by
    rw [isCoercive_iff_tendsto_norm]
    intro B
    obtain ⟨C, hC⟩ := (isCoercive_iff_tendsto_norm R₁).mp hR₁_coerc
      ((M : ℝ) * B - ((M : ℝ) - 1) * R₁ u₀)
    let C' : ℝ := max C 0
    have hC'0 : 0 ≤ C' := le_max_right C 0
    let Q : ℝ := Fintype.card (Fin Mx × Fin My × Fin Mz)
    have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    refine ⟨(Q * (M : ℝ) + 1) * (C' + 1), fun z hz ↦ ?_⟩
    have hex : ∃ m₀ : Fin M, C' ≤ ‖extractPatch3D (hi m₀) (hj m₀) (hk m₀) z‖ := by
      by_contra hno
      push Not at hno
      have hsum_le : ∑ m : Fin M, ‖extractPatch3D (hi m) (hj m) (hk m) z‖ ^ 2 ≤
          (M : ℝ) * C' ^ 2 := by
        calc
          ∑ m : Fin M, ‖extractPatch3D (hi m) (hj m) (hk m) z‖ ^ 2
            ≤ ∑ _m : Fin M, C' ^ 2 := Finset.sum_le_sum fun m _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (hno m).le 2
          _ = (M : ℝ) * C' ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hz_sq_le : ‖z‖ ^ 2 ≤ Q * ((M : ℝ) * C' ^ 2) :=
        (hnorm_cover z).trans (mul_le_mul_of_nonneg_left hsum_le hQ0)
      have hz_sq_ge : ((Q * (M : ℝ) + 1) * (C' + 1)) ^ 2 ≤ ‖z‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hz 2
      have hQM_nn : 0 ≤ Q * (M : ℝ) := mul_nonneg hQ0 hM_pos.le
      nlinarith [sq_nonneg (Q * (M : ℝ)), sq_nonneg C']
    obtain ⟨m₀, hm₀⟩ := hex
    have hm₀_R : (M : ℝ) * B - ((M : ℝ) - 1) * R₁ u₀ ≤
        R₁ (extractPatch3D (hi m₀) (hj m₀) (hk m₀) z) :=
      hC _ ((le_max_left C 0).trans hm₀)
    have hrest : ((M : ℝ) - 1) * R₁ u₀ ≤
        ∑ m ∈ Finset.univ.erase m₀, R₁ (extractPatch3D (hi m) (hj m) (hk m) z) := by
      calc
        ((M : ℝ) - 1) * R₁ u₀
          = ((Finset.univ.erase m₀).card : ℝ) * R₁ u₀ := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ,
              Fintype.card_fin, Nat.cast_sub hM, Nat.cast_one]
        _ = ∑ _m ∈ Finset.univ.erase m₀, R₁ u₀ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.univ.erase m₀, R₁ (extractPatch3D (hi m) (hj m) (hk m) z) :=
            Finset.sum_le_sum fun m _ ↦ hu₀Min (mem_univ _)
    have htot : (M : ℝ) * B ≤ ∑ m : Fin M, R₁ (extractPatch3D (hi m) (hj m) (hk m) z) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
      linarith
    dsimp only [Ravg]
    calc
      B = (M : ℝ)⁻¹ * ((M : ℝ) * B) := by rw [inv_mul_cancel_left₀ hM_pos.ne']
      _ ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, R₁ (extractPatch3D (hi m) (hj m) (hk m) z) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hM_pos.le)
  obtain ⟨xMin, hxMin⟩ := thm_1_existence F hRavg_cont hRavg_coerc y hlam
  refine ⟨xMin, fun z _ ↦ ?_⟩
  have hle : tikhonovMapObj F Ravg lam y xMin ≤ tikhonovMapObj F Ravg lam y z :=
    hxMin (mem_univ z)
  change patchRegObj F y lam _ offsets hi hj hk xMin ≤ patchRegObj F y lam _ offsets hi hj hk z
  rw [patchRegObj_pushforwardDensity_stdGaussian hM.ne',
    patchRegObj_pushforwardDensity_stdGaussian hM.ne']
  linarith

end PatchRegularization

end Papers.arxiv_2409_16564
