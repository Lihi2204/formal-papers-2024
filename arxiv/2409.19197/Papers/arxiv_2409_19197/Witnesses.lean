module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "Smoothness of linearization by mixing parameters of dichotomy, bounded growth and
   perturbation", arXiv:2409.19197, https://arxiv.org/abs/2409.19197, DOI:
   https://doi.org/10.1007/s00030-026-01264-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19197.Smoothness

/-!
# Intended-Domain Saddle Witness, Sharpness, and Erratum Counterexamples

Concrete intended-domain witnesses, Banach-space sharpness, and counterexamples on $[0, \infty)$:

1. **Planar hyperbolic saddle witness**: on `PlanarSpace := EuclideanSpace ℝ (Fin 2)`, the
   autonomous hyperbolic saddle `x' = saddleGen t x` with `saddleGen t x = (-4 x₀, 4 x₁)`,
   nontrivial rank-1 stable projector `saddleProj`, and nonlinear unbounded state-dependent
   perturbation `saddlePert t y = ((1 / 16) e^{-6t} \sin(y₀) + e^{t/2}) e₀` jointly satisfy all
   hypotheses of both topological conjugacy and $C^1$ regularity in the nonuniform regime
   `(K = 1, α = 4, μ = 1/4, K₀ = 1, a = 4, ε = 1/4, L_f = 1/16, θ = 6, M = 2, δ = 1/2, b = 3,`
   `c = 3)` as well as in the uniform regime `(μ = 0, ε = 0)`.
2. **Banach-space `[Nontrivial E]` sharpness and source erratum counterexamples**:
   - `not_growth_add_max_ge_dichotomyRate_subsingleton`: shows `[Nontrivial E]` in
     `growth_add_max_ge_dichotomyRate` cannot be dropped on `EuclideanSpace ℝ (Fin 0)`.
   - `example1_neg_theta_counterexample`: on `PlanarSpace`, a bounded Lipschitz map $f_0$ with
     $\theta = -1 < 0$ violates `HasExpDecayLipOn` for all $(L_f, \theta')$.
   - `clampedAbsSaddlePert` and `lemma3_counterexample_without_P3`: on `PlanarSpace`,
     `saddleGen` and `clampedAbsSaddlePert` satisfy half-line dichotomy, bounded growth,
     `HasExpDecayLipOn`, and `HasExpGrowthBoundOn` with $\varepsilon < \theta$, yet
     $\eta \mapsto y(1, 0, \eta)$ is not differentiable at $0$ without `HasContinuousStateFDeriv`.
   - `remark3_cutoff_exponent_zero_counterexample`: on `PlanarSpace`, `(saddleGen, saddleProj,
     saddlePert)` with $\mu = \varepsilon = 0$ satisfies $\varepsilon \ge \mu$ and all hypotheses of
     Theorems 1 and 2 while $-\alpha + a + \varepsilon = 0$ (`smoothCutoff 4 4 0 3 = ⊤`).

## Main declarations

- `Papers.arxiv_2409_19197.PlanarSpace`, `Papers.arxiv_2409_19197.saddleGen`,
  `Papers.arxiv_2409_19197.saddleProj`, `Papers.arxiv_2409_19197.saddleProj_ne_zero`,
  `Papers.arxiv_2409_19197.saddleProj_ne_id`, `Papers.arxiv_2409_19197.continuousOn_saddleGen`,
  `Papers.arxiv_2409_19197.linEvol_saddleGen_apply`,
  `Papers.arxiv_2409_19197.hasNonuniformExpDichotomyWith_saddleGen_of_mem`,
  `Papers.arxiv_2409_19197.hasNonuniformExpDichotomyWith_saddleGen`,
  `Papers.arxiv_2409_19197.hasNonuniformExpDichotomyWith_saddleGen_zero`,
  `Papers.arxiv_2409_19197.hasNonuniformExpDichotomyHalfLine_saddleGen`,
  `Papers.arxiv_2409_19197.hasNonuniformExpDichotomyHalfLine_saddleGen_zero`,
  `Papers.arxiv_2409_19197.hasNonuniformBoundedGrowthHalfLine_saddleGen_of_nonneg`,
  `Papers.arxiv_2409_19197.hasNonuniformBoundedGrowthHalfLine_saddleGen`,
  `Papers.arxiv_2409_19197.hasNonuniformBoundedGrowthHalfLine_saddleGen_zero`: planar saddle
  generator, rank-1 stable projector, explicit propagator, dichotomy, and bounded growth.
- `Papers.arxiv_2409_19197.saddlePert`,
  `Papers.arxiv_2409_19197.fderiv_saddlePert_zero_ne_zero`,
  `Papers.arxiv_2409_19197.tendsto_norm_saddlePert_zero_atTop`,
  `Papers.arxiv_2409_19197.hasExpDecayLipOn_saddlePert`,
  `Papers.arxiv_2409_19197.hasExpGrowthBoundOn_saddlePert`,
  `Papers.arxiv_2409_19197.hasContinuousStateFDeriv_saddlePert`: nonlinear unbounded perturbation
  satisfying `HasExpDecayLipOn`, `HasExpGrowthBoundOn`, and `HasContinuousStateFDeriv`.
- `Papers.arxiv_2409_19197.saddle_isTopConjHalfLine`,
  `Papers.arxiv_2409_19197.saddle_exists_isTopConjHalfLine`,
  `Papers.arxiv_2409_19197.saddle_isTopConjHalfLine_zero`,
  `Papers.arxiv_2409_19197.saddle_smoothCutoff_eq`,
  `Papers.arxiv_2409_19197.saddle_smoothCutoff_pos`,
  `Papers.arxiv_2409_19197.saddleDiffeomorphConjG`,
  `Papers.arxiv_2409_19197.saddle_exists_isTopConjHalfLine_diffeomorph`,
  `Papers.arxiv_2409_19197.saddle_smoothCutoff_zero_eq`,
  `Papers.arxiv_2409_19197.saddleDiffeomorphConjGZero`: joint non-vacuity instantiations of
  half-line topological conjugacy and $C^1$-diffeomorphism regularity on `[0, ∞)`.
- `Papers.arxiv_2409_19197.TrivialSpace`,
  `Papers.arxiv_2409_19197.not_growth_add_max_ge_dichotomyRate_subsingleton`,
  `Papers.arxiv_2409_19197.example1_neg_theta_counterexample`,
  `Papers.arxiv_2409_19197.clampedAbsSaddlePert`,
  `Papers.arxiv_2409_19197.not_differentiableAt_nonlinFlow_clampedAbsSaddlePert`,
  `Papers.arxiv_2409_19197.lemma3_counterexample_without_P3`,
  `Papers.arxiv_2409_19197.remark3_cutoff_exponent_zero_counterexample`: Banach-space sharpness
  and source erratum counterexamples.

## Source correspondence

Corresponds to `arXiv:2409.19197` (`Version_2025_nuevo.tex`):
- Theorem 1 (`\label{Teo1}`, `\eqref{conditions1}`–`\eqref{conditions3}`, `lines 785–816`):
  verified jointly on `(saddleGen, saddlePert, saddleProj)` via `saddle_isTopConjHalfLine` and
  `saddle_exists_isTopConjHalfLine`.
- Theorem 2 (`\label{Teo2}`, `\eqref{condition4}`,
  `\eqref{thetacondition1}`–`\eqref{thetacondition3}`, `lines 1372–1379`, `1667–1686`): jointly
  instantiated on `(saddleGen, saddlePert, saddleProj)` via `saddleDiffeomorphConjG` on
  $[0, 4 \ln 2)$ and `saddle_exists_isTopConjHalfLine_diffeomorph`.
- Concluding Remark 3 (`line 1784`) and Subsection 5.2, item i) (`lines 1794–1796`): global time
  regime $-\alpha + a + \varepsilon \le 0$ verified in the $(\mu = 0, \varepsilon = 0)$ branch via
  `saddle_smoothCutoff_zero_eq` and `saddleDiffeomorphConjGZero`, and unbounded perturbation growth
  as $t \to \infty$ verified by `tendsto_norm_saddlePert_zero_atTop`.

## Formalization Notes

- **Example 1 (`lines 439–444`)**: fails `(P1)` for every $(L_f, \theta')$ when $\theta < 0$
  (`example1_neg_theta_counterexample`).
- **Lemma 3 (`\label{estimacionderivaY}`, `lines 1346–1352`)**: fails differentiability at $\eta =
  0$ without `(P3)` (`lemma3_counterexample_without_P3`).
- **Concluding Remark 3 (`line 1784`)**: $\varepsilon \ge \mu$ implies $-\alpha + a + \varepsilon
  \ge 0$ rather than $-\alpha + a + \varepsilon > 0$
  (`remark3_cutoff_exponent_zero_counterexample`).
-/

@[expose] public section

open Filter Function Set
open scoped Manifold Topology

namespace Papers.arxiv_2409_19197

open Dynamics

/-! ### 1. Planar Hyperbolic Saddle System and Propagator -/

section SaddleSystem

/-- Planar Euclidean state space $\mathbb{R}^2$ carrying the non-degenerate hyperbolic saddle
witness. -/
abbrev PlanarSpace : Type := EuclideanSpace ℝ (Fin 2)

private noncomputable def e0 : PlanarSpace := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable def e1 : PlanarSpace := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private noncomputable def proj0Op : PlanarSpace →L[ℝ] PlanarSpace :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e0

private noncomputable def proj1Op : PlanarSpace →L[ℝ] PlanarSpace :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e1

@[simp] private lemma e0_zero : e0 0 = 1 := by simp [e0]
@[simp] private lemma e0_one : e0 1 = 0 := by simp [e0]
@[simp] private lemma e1_zero : e1 0 = 0 := by simp [e1]
@[simp] private lemma e1_one : e1 1 = 1 := by simp [e1]

private lemma norm_e0 : ‖e0‖ = 1 := by rw [e0, PiLp.norm_single]; simp

private lemma proj0Op_apply_zero (x : PlanarSpace) : proj0Op x 0 = x 0 := by simp [proj0Op]
private lemma proj0Op_apply_one (x : PlanarSpace) : proj0Op x 1 = 0 := by simp [proj0Op]
private lemma proj1Op_apply_zero (x : PlanarSpace) : proj1Op x 0 = 0 := by simp [proj1Op]
private lemma proj1Op_apply_one (x : PlanarSpace) : proj1Op x 1 = x 1 := by simp [proj1Op]

private lemma proj0Op_add_proj1Op : proj0Op + proj1Op = ContinuousLinearMap.id ℝ PlanarSpace := by
  ext x i
  fin_cases i <;> simp [proj0Op_apply_zero, proj0Op_apply_one, proj1Op_apply_zero,
    proj1Op_apply_one]

/-- Planar hyperbolic saddle linear generator $A(t) (x_0, x_1) = (-4 x_0, 4 x_1)$ on
`PlanarSpace`. -/
noncomputable def saddleGen (_ : ℝ) : PlanarSpace →L[ℝ] PlanarSpace :=
  (-4 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (4 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Definitional expansion of `saddleGen`. -/
lemma saddleGen_def (t : ℝ) :
    saddleGen t =
      (-4 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (4 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
  rfl

private lemma saddleGen_eq_ops (t : ℝ) : saddleGen t = (-4 : ℝ) • proj0Op + (4 : ℝ) • proj1Op :=
  rfl

/-- First coordinate of `saddleGen t x`. -/
@[simp, grind =]
lemma saddleGen_apply_zero (t : ℝ) (x : PlanarSpace) : saddleGen t x 0 = -4 * x 0 := by
  rw [saddleGen_eq_ops]
  simp [proj0Op_apply_zero, proj1Op_apply_zero]

/-- Second coordinate of `saddleGen t x`. -/
@[simp, grind =]
lemma saddleGen_apply_one (t : ℝ) (x : PlanarSpace) : saddleGen t x 1 = 4 * x 1 := by
  rw [saddleGen_eq_ops]
  simp [proj0Op_apply_one, proj1Op_apply_one]

/-- Rank-1 stable invariant projector `saddleProj t x = (x 0) • e₀` for `saddleGen`. -/
noncomputable def saddleProj (_ : ℝ) : PlanarSpace →L[ℝ] PlanarSpace :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Definitional expansion of `saddleProj`. -/
lemma saddleProj_def (t : ℝ) :
    saddleProj t =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
  rfl

private lemma saddleProj_eq_proj0Op (t : ℝ) : saddleProj t = proj0Op := rfl

/-- First coordinate of `saddleProj t x`. -/
@[simp, grind =]
lemma saddleProj_apply_zero (t : ℝ) (x : PlanarSpace) : saddleProj t x 0 = x 0 :=
  proj0Op_apply_zero x

/-- Second coordinate of `saddleProj t x`. -/
@[simp, grind =]
lemma saddleProj_apply_one (t : ℝ) (x : PlanarSpace) : saddleProj t x 1 = 0 :=
  proj0Op_apply_one x

/-- Nontriviality of `saddleProj`: `saddleProj 0 ≠ 0`. -/
theorem saddleProj_ne_zero : saddleProj 0 ≠ 0 := by
  intro h
  have hv := congrArg (fun T : PlanarSpace →L[ℝ] PlanarSpace ↦ T e0 0) h
  simp at hv

/-- Nontriviality of the unstable complement: `saddleProj 0 ≠ Id`. -/
theorem saddleProj_ne_id : saddleProj 0 ≠ ContinuousLinearMap.id ℝ PlanarSpace := by
  intro h
  have hv := congrArg (fun T : PlanarSpace →L[ℝ] PlanarSpace ↦ T e1 1) h
  simp at hv

/-- Half-line continuity of `saddleGen` on `[0, ∞)`. -/
theorem continuousOn_saddleGen : ContinuousOn saddleGen (Ici 0) :=
  continuousOn_const

private noncomputable def saddleEvol (t s : ℝ) : PlanarSpace →L[ℝ] PlanarSpace :=
  Real.exp (-4 * (t - s)) • proj0Op + Real.exp (4 * (t - s)) • proj1Op

private lemma isLinearODEEvol_saddleEvol :
    IsLinearODEEvol (clampA saddleGen) saddleEvol := by
  rw [isLinearODEEvol_iff]
  refine ⟨fun t ↦ ?_, fun t s ↦ ?_⟩
  · simp [saddleEvol, proj0Op_add_proj1Op]
  · have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-4 * (τ - s)))
        (-4 * Real.exp (-4 * (t - s))) t := by
      have hl : HasDerivAt (fun τ : ℝ ↦ -4 * (τ - s)) (-4) t := by
        simpa using ((hasDerivAt_id t).sub_const s).const_mul (-4 : ℝ)
      exact (hl.exp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (4 * (τ - s)))
        (4 * Real.exp (4 * (t - s))) t := by
      have hl : HasDerivAt (fun τ : ℝ ↦ 4 * (τ - s)) 4 t := by
        simpa using ((hasDerivAt_id t).sub_const s).const_mul (4 : ℝ)
      exact (hl.exp).congr_deriv (by ring)
    have hd := (h1.smul_const proj0Op).add (h2.smul_const proj1Op)
    refine hd.congr_deriv ?_
    ext x i
    fin_cases i
    · simp [saddleEvol, proj0Op_apply_zero, proj1Op_apply_zero]
      ring
    · simp [saddleEvol, proj0Op_apply_one, proj1Op_apply_one]
      ring

private lemma linEvol_saddleGen_eq (t s : ℝ) : linEvol saddleGen t s = saddleEvol t s := by
  have heq := eq_of_isLinearODEEvol (continuous_clampA continuousOn_saddleGen)
    (isLinearODEEvol_linEvol continuousOn_saddleGen) isLinearODEEvol_saddleEvol
  exact congrFun (congrFun heq t) s

/-- Explicit coordinate formula for the linear propagator `linEvol saddleGen t s x` for all
`t s : ℝ` and `x : PlanarSpace`. -/
theorem linEvol_saddleGen_apply (t s : ℝ) (x : PlanarSpace) :
    linEvol saddleGen t s x 0 = Real.exp (-4 * (t - s)) * x 0 ∧
      linEvol saddleGen t s x 1 = Real.exp (4 * (t - s)) * x 1 := by
  rw [linEvol_saddleGen_eq t s]
  constructor
  · simp [saddleEvol, proj0Op_apply_zero, proj1Op_apply_zero]
  · simp [saddleEvol, proj0Op_apply_one, proj1Op_apply_one]

private lemma norm_planar_le_of_sq_le {v : PlanarSpace} {C : ℝ} (hC : 0 ≤ C)
    (hv : (v 0) ^ 2 + (v 1) ^ 2 ≤ C ^ 2) : ‖v‖ ≤ C := by
  rw [← Real.sqrt_sq hC, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hv

private lemma planar_sq_sum_eq_norm_sq (x : PlanarSpace) : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
  simpa [Fin.sum_univ_two] using (EuclideanSpace.real_norm_sq_eq x).symm

/-- Nonuniform exponential dichotomy of `saddleGen` with projector `saddleProj`
and constants `(1, 4, μ)` for any `μ ∈ [0, 4)`. -/
theorem hasNonuniformExpDichotomyWith_saddleGen_of_mem {μ : ℝ} (hμ : μ ∈ Ico (0 : ℝ) 4) :
    HasNonuniformExpDichotomyWith saddleGen saddleProj 1 4 μ := by
  rw [hasNonuniformExpDichotomyWith_iff]
  refine ⟨⟨le_rfl, by norm_num, hμ.1, hμ.2⟩, fun t _ ↦ ?_, fun t _ s _ ↦ ?_,
    fun t _ s hs _ ↦ ?_, fun t _ s hs _ ↦ ?_⟩
  · ext x i
    fin_cases i <;> simp
  · ext x i
    fin_cases i
    · change ((saddleProj t) ((linEvol saddleGen t s) x)) 0 =
        ((linEvol saddleGen t s) ((saddleProj s) x)) 0
      rw [saddleProj_apply_zero, (linEvol_saddleGen_apply t s x).1,
        (linEvol_saddleGen_apply t s (saddleProj s x)).1, saddleProj_apply_zero]
    · change ((saddleProj t) ((linEvol saddleGen t s) x)) 1 =
        ((linEvol saddleGen t s) ((saddleProj s) x)) 1
      rw [saddleProj_apply_one, (linEvol_saddleGen_apply t s (saddleProj s x)).2,
        saddleProj_apply_one, mul_zero]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hexp : Real.exp (-4 * (t - s)) ≤ Real.exp (-4 * (t - s) + μ * s) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hμ.1 hs))
    have hcomp0 : ((linEvol saddleGen t s).comp (saddleProj s)) x 0 =
        Real.exp (-4 * (t - s)) * x 0 := by
      simpa [ContinuousLinearMap.comp_apply] using (linEvol_saddleGen_apply t s (saddleProj s x)).1
    have hcomp1 : ((linEvol saddleGen t s).comp (saddleProj s)) x 1 = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using (linEvol_saddleGen_apply t s (saddleProj s x)).2
    refine norm_planar_le_of_sq_le (by positivity) ?_
    rw [hcomp0, hcomp1, zero_pow two_ne_zero, add_zero, mul_pow, one_mul, mul_pow]
    have hsq_exp : Real.exp (-4 * (t - s)) ^ 2 ≤ Real.exp (-4 * (t - s) + μ * s) ^ 2 :=
      sq_le_sq' (by linarith [Real.exp_pos (-4 * (t - s)), Real.exp_pos (-4 * (t - s) + μ * s)])
        hexp
    calc Real.exp (-4 * (t - s)) ^ 2 * x 0 ^ 2
        ≤ Real.exp (-4 * (t - s) + μ * s) ^ 2 * x 0 ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_exp (sq_nonneg _)
      _ ≤ Real.exp (-4 * (t - s) + μ * s) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
      _ = Real.exp (-4 * (t - s) + μ * s) ^ 2 * ‖x‖ ^ 2 := by rw [planar_sq_sum_eq_norm_sq]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hexp : Real.exp (4 * (t - s)) ≤ Real.exp (4 * (t - s) + μ * s) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hμ.1 hs))
    have hq0 : (ContinuousLinearMap.id ℝ PlanarSpace - saddleProj s) x 0 = 0 := by simp
    have hq1 : (ContinuousLinearMap.id ℝ PlanarSpace - saddleProj s) x 1 = x 1 := by simp
    have hcomp0 : ((linEvol saddleGen t s).comp
        (ContinuousLinearMap.id ℝ PlanarSpace - saddleProj s)) x 0 = 0 := by
      simpa [ContinuousLinearMap.comp_apply, hq0] using
        (linEvol_saddleGen_apply t s ((ContinuousLinearMap.id ℝ PlanarSpace - saddleProj s) x)).1
    have hcomp1 : ((linEvol saddleGen t s).comp
        (ContinuousLinearMap.id ℝ PlanarSpace - saddleProj s)) x 1 =
        Real.exp (4 * (t - s)) * x 1 := by
      simpa [ContinuousLinearMap.comp_apply, hq1] using
        (linEvol_saddleGen_apply t s ((ContinuousLinearMap.id ℝ PlanarSpace - saddleProj s) x)).2
    refine norm_planar_le_of_sq_le (by positivity) ?_
    rw [hcomp0, hcomp1, zero_pow two_ne_zero, zero_add, mul_pow, one_mul, mul_pow]
    have hsq_exp : Real.exp (4 * (t - s)) ^ 2 ≤ Real.exp (4 * (t - s) + μ * s) ^ 2 :=
      sq_le_sq' (by linarith [Real.exp_pos (4 * (t - s)), Real.exp_pos (4 * (t - s) + μ * s)]) hexp
    calc Real.exp (4 * (t - s)) ^ 2 * x 1 ^ 2
        ≤ Real.exp (4 * (t - s) + μ * s) ^ 2 * x 1 ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_exp (sq_nonneg _)
      _ ≤ Real.exp (4 * (t - s) + μ * s) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
      _ = Real.exp (4 * (t - s) + μ * s) ^ 2 * ‖x‖ ^ 2 := by rw [planar_sq_sum_eq_norm_sq]

/-- Nonuniform exponential dichotomy of `saddleGen` with projector `saddleProj`
and constants `(1, 4, 1/4)`. -/
theorem hasNonuniformExpDichotomyWith_saddleGen :
    HasNonuniformExpDichotomyWith saddleGen saddleProj 1 4 (1 / 4) :=
  hasNonuniformExpDichotomyWith_saddleGen_of_mem ⟨by norm_num, by norm_num⟩

/-- Uniform exponential dichotomy of `saddleGen` with projector `saddleProj`
and constants `(1, 4, 0)`. -/
theorem hasNonuniformExpDichotomyWith_saddleGen_zero :
    HasNonuniformExpDichotomyWith saddleGen saddleProj 1 4 0 :=
  hasNonuniformExpDichotomyWith_saddleGen_of_mem ⟨le_rfl, by norm_num⟩

/-- Existence of a nonuniform exponential dichotomy on `[0, ∞)` for `saddleGen` with
constants `(1, 4, 1/4)`. -/
theorem hasNonuniformExpDichotomyHalfLine_saddleGen :
    HasNonuniformExpDichotomyHalfLine saddleGen 1 4 (1 / 4) :=
  ⟨saddleProj, hasNonuniformExpDichotomyWith_saddleGen⟩

/-- Existence of a uniform exponential dichotomy on `[0, ∞)` for `saddleGen` with
constants `(1, 4, 0)`. -/
theorem hasNonuniformExpDichotomyHalfLine_saddleGen_zero :
    HasNonuniformExpDichotomyHalfLine saddleGen 1 4 0 :=
  ⟨saddleProj, hasNonuniformExpDichotomyWith_saddleGen_zero⟩

/-- Nonuniform bounded growth of `saddleGen` with constants `(1, 4, ε)` for any
`0 ≤ ε`. -/
theorem hasNonuniformBoundedGrowthHalfLine_saddleGen_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    HasNonuniformBoundedGrowthHalfLine saddleGen 1 4 ε := by
  rw [hasNonuniformBoundedGrowthHalfLine_iff]
  refine ⟨le_rfl, by norm_num, hε, fun t _ s hs ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hle_neg : -4 * (t - s) ≤ 4 * |t - s| + ε * s := by
    have h1 : -(t - s) ≤ |t - s| := neg_le_abs (t - s)
    linarith [mul_nonneg hε hs]
  have hle_pos : 4 * (t - s) ≤ 4 * |t - s| + ε * s := by
    have h1 : t - s ≤ |t - s| := le_abs_self (t - s)
    linarith [mul_nonneg hε hs]
  have hexp1 : Real.exp (-4 * (t - s)) ≤ Real.exp (4 * |t - s| + ε * s) :=
    Real.exp_le_exp.mpr hle_neg
  have hexp2 : Real.exp (4 * (t - s)) ≤ Real.exp (4 * |t - s| + ε * s) :=
    Real.exp_le_exp.mpr hle_pos
  have hsq1 : Real.exp (-4 * (t - s)) ^ 2 ≤ Real.exp (4 * |t - s| + ε * s) ^ 2 :=
    sq_le_sq' (by linarith [Real.exp_pos (-4 * (t - s)), Real.exp_pos (4 * |t - s| + ε * s)]) hexp1
  have hsq2 : Real.exp (4 * (t - s)) ^ 2 ≤ Real.exp (4 * |t - s| + ε * s) ^ 2 :=
    sq_le_sq' (by linarith [Real.exp_pos (4 * (t - s)), Real.exp_pos (4 * |t - s| + ε * s)]) hexp2
  refine norm_planar_le_of_sq_le (by positivity) ?_
  rw [(linEvol_saddleGen_apply t s x).1, (linEvol_saddleGen_apply t s x).2, mul_pow, mul_pow,
    one_mul, mul_pow]
  calc Real.exp (-4 * (t - s)) ^ 2 * x 0 ^ 2 + Real.exp (4 * (t - s)) ^ 2 * x 1 ^ 2
      ≤ Real.exp (4 * |t - s| + ε * s) ^ 2 * x 0 ^ 2 +
          Real.exp (4 * |t - s| + ε * s) ^ 2 * x 1 ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _))
    _ = Real.exp (4 * |t - s| + ε * s) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
    _ = Real.exp (4 * |t - s| + ε * s) ^ 2 * ‖x‖ ^ 2 := by rw [planar_sq_sum_eq_norm_sq]

/-- Nonuniform bounded growth of `saddleGen` with constants `(1, 4, 1/4)`. -/
theorem hasNonuniformBoundedGrowthHalfLine_saddleGen :
    HasNonuniformBoundedGrowthHalfLine saddleGen 1 4 (1 / 4) :=
  hasNonuniformBoundedGrowthHalfLine_saddleGen_of_nonneg (by norm_num)

/-- Uniform bounded growth of `saddleGen` with constants `(1, 4, 0)`. -/
theorem hasNonuniformBoundedGrowthHalfLine_saddleGen_zero :
    HasNonuniformBoundedGrowthHalfLine saddleGen 1 4 0 :=
  hasNonuniformBoundedGrowthHalfLine_saddleGen_of_nonneg le_rfl

end SaddleSystem

/-! ### 2. Nonlinear Unbounded Perturbation and Parameter Verification -/

section SaddlePerturbation

/-- Nonlinear unbounded state-dependent perturbation on `PlanarSpace`:
`saddlePert t y = ((1/16) * exp (-6 * t) * sin (y 0) + exp (t / 2)) • e₀`. -/
noncomputable def saddlePert (t : ℝ) (y : PlanarSpace) : PlanarSpace :=
  ((1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin (y 0) + Real.exp (t / 2)) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional expansion of `saddlePert`. -/
lemma saddlePert_def (t : ℝ) (y : PlanarSpace) :
    saddlePert t y =
      ((1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin (y 0) + Real.exp (t / 2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  rfl

/-- First coordinate of `saddlePert t y`. -/
@[simp, grind =]
lemma saddlePert_apply_zero (t : ℝ) (y : PlanarSpace) :
    saddlePert t y 0 = (1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin (y 0) + Real.exp (t / 2) := by
  simp [saddlePert_def]

/-- Second coordinate of `saddlePert t y`. -/
@[simp, grind =]
lemma saddlePert_apply_one (t : ℝ) (y : PlanarSpace) : saddlePert t y 1 = 0 := by
  simp [saddlePert_def]

private lemma hasFDerivAt_saddlePert_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (v : E) (t : ℝ) (y : E) :
    HasFDerivAt (fun u : E ↦
        ((1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin (L u) + Real.exp (t / 2)) • v)
      ((((1 / 16 : ℝ) * Real.exp (-6 * t) * Real.cos (L y)) • L).smulRight v) y := by
  have hsin : HasFDerivAt (fun u : E ↦ Real.sin (L u)) (Real.cos (L y) • L) y :=
    (Real.hasDerivAt_sin (L y)).comp_hasFDerivAt y L.hasFDerivAt
  have hcoeff : HasFDerivAt
      (fun u : E ↦ (1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin (L u) + Real.exp (t / 2))
      (((1 / 16 : ℝ) * Real.exp (-6 * t)) • (Real.cos (L y) • L)) y :=
    (hsin.const_mul ((1 / 16 : ℝ) * Real.exp (-6 * t))).add_const (Real.exp (t / 2))
  refine (hcoeff.smul_const v).congr_fderiv ?_
  ext u
  simp [mul_assoc]

private lemma hasFDerivAt_saddlePert (t : ℝ) (y : PlanarSpace) :
    HasFDerivAt (saddlePert t)
      (((1 / 16 : ℝ) * Real.exp (-6 * t) * Real.cos (y 0)) • proj0Op) y := by
  have h := hasFDerivAt_saddlePert_gen (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) e0 t y
  refine h.congr_fderiv ?_
  ext u i
  fin_cases i <;> simp [proj0Op, mul_assoc]

/-- Non-constancy of `saddlePert`: its state Fréchet derivative at `(0, 0)` is
nonzero. -/
theorem fderiv_saddlePert_zero_ne_zero : fderiv ℝ (saddlePert 0) 0 ≠ 0 := by
  rw [(hasFDerivAt_saddlePert 0 0).fderiv]
  intro h
  have hv := congrArg (fun T : PlanarSpace →L[ℝ] PlanarSpace ↦ T e0 0) h
  simp [proj0Op_apply_zero] at hv

/-- Unbounded growth of `saddlePert` as `t → ∞` along `y = 0`. -/
theorem tendsto_norm_saddlePert_zero_atTop :
    Tendsto (fun t : ℝ ↦ ‖saddlePert t 0‖) atTop atTop := by
  have heq : (fun t : ℝ ↦ ‖saddlePert t 0‖) = fun t : ℝ ↦ Real.exp (t / 2) := by
    ext t
    change ‖((1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin ((0 : PlanarSpace) 0) +
        Real.exp (t / 2)) • e0‖ = Real.exp (t / 2)
    rw [PiLp.zero_apply, Real.sin_zero, mul_zero, zero_add, norm_smul, norm_e0, mul_one,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [heq]
  exact Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)

/-- Exponentially decaying Lipschitz bound `(P1)` for `saddlePert` with constants
`(1/16, 6)`. -/
theorem hasExpDecayLipOn_saddlePert : HasExpDecayLipOn saddlePert (1 / 16) 6 := by
  rw [hasExpDecayLipOn_iff]
  refine ⟨by norm_num, by norm_num, fun t _ y₁ y₂ ↦ ?_⟩
  have hsub : saddlePert t y₁ - saddlePert t y₂ =
      ((1 / 16 : ℝ) * Real.exp (-6 * t) * (Real.sin (y₁ 0) - Real.sin (y₂ 0))) • e0 := by
    ext i
    fin_cases i <;> simp [saddlePert_apply_zero, saddlePert_apply_one]
    ring
  have hcoord : |y₁ 0 - y₂ 0| ≤ ‖y₁ - y₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) (0 : Fin 2)
  rw [hsub, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_pos (Real.exp_pos (-6 * t))]
  calc (1 / 16 : ℝ) * Real.exp (-6 * t) * |Real.sin (y₁ 0) - Real.sin (y₂ 0)|
      ≤ (1 / 16 : ℝ) * Real.exp (-6 * t) * |y₁ 0 - y₂ 0| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by positivity)
    _ ≤ (1 / 16 : ℝ) * Real.exp (-6 * t) * ‖y₁ - y₂‖ :=
        mul_le_mul_of_nonneg_left hcoord (by positivity)

/-- Exponential growth bound `(P2)` for `saddlePert` with constants `(2, 1/2)`. -/
theorem hasExpGrowthBoundOn_saddlePert : HasExpGrowthBoundOn saddlePert 2 (1 / 2) := by
  rw [hasExpGrowthBoundOn_iff]
  refine ⟨by norm_num, by norm_num, fun t ht y ↦ ?_⟩
  have hexp : Real.exp (-6 * t) ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by linarith)
  have hsin : |Real.sin (y 0)| ≤ 1 := Real.abs_sin_le_one (y 0)
  have hle : |(1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin (y 0) + Real.exp (t / 2)| ≤
      2 * Real.exp (t / 2) := by
    calc |(1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin (y 0) + Real.exp (t / 2)|
        ≤ |(1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin (y 0)| + |Real.exp (t / 2)| :=
          abs_add_le _ _
      _ = (1 / 16 : ℝ) * Real.exp (-6 * t) * |Real.sin (y 0)| + Real.exp (t / 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
            abs_of_pos (Real.exp_pos (-6 * t)), abs_of_pos (Real.exp_pos (t / 2))]
      _ ≤ (1 / 16 : ℝ) * Real.exp (t / 2) * 1 + Real.exp (t / 2) := by
          gcongr
      _ ≤ 2 * Real.exp (t / 2) := by linarith [Real.exp_pos (t / 2)]
  change ‖((1 / 16 : ℝ) * Real.exp (-6 * t) * Real.sin (y 0) + Real.exp (t / 2)) • e0‖ ≤
    2 * Real.exp (1 / 2 * t)
  rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, show (1 / 2 : ℝ) * t = t / 2 by ring]
  exact hle

/-- Continuous state Fréchet differentiability `(P3)` of `saddlePert` on
`[0, ∞) × PlanarSpace`. -/
theorem hasContinuousStateFDeriv_saddlePert : HasContinuousStateFDeriv saddlePert := by
  rw [hasContinuousStateFDeriv_iff]
  have hcoord_cont : Continuous (fun p : ℝ × PlanarSpace ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
  refine ⟨?_, fun t _ y ↦ (hasFDerivAt_saddlePert t y).differentiableAt, ?_⟩
  · have hsc : Continuous (fun p : ℝ × PlanarSpace ↦
        (1 / 16 : ℝ) * Real.exp (-6 * p.1) * Real.sin (p.2 0) + Real.exp (p.1 / 2)) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).mul (Real.continuous_sin.comp hcoord_cont)).add
        (Real.continuous_exp.comp (continuous_fst.div_const 2))
    have hc : Continuous (fun p : ℝ × PlanarSpace ↦ saddlePert p.1 p.2) := by
      simp_rw [saddlePert_def]
      exact hsc.smul continuous_const
    exact hc.continuousOn
  · have heq : EqOn (fun p : ℝ × PlanarSpace ↦ fderiv ℝ (saddlePert p.1) p.2)
        (fun p : ℝ × PlanarSpace ↦
          ((1 / 16 : ℝ) * Real.exp (-6 * p.1) * Real.cos (p.2 0)) • proj0Op)
        (Ici (0 : ℝ) ×ˢ univ) := fun p _ ↦ (hasFDerivAt_saddlePert p.1 p.2).fderiv
    have hc : Continuous (fun p : ℝ × PlanarSpace ↦
        ((1 / 16 : ℝ) * Real.exp (-6 * p.1) * Real.cos (p.2 0)) • proj0Op) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).mul (Real.continuous_cos.comp hcoord_cont)).smul
        continuous_const
    exact hc.continuousOn.congr heq

private lemma exp_recip_mul_le_of_pos {n : ℕ} (hn : 1 < n) :
    (1 / (n : ℝ)) * Real.exp (1 / (n : ℝ)) ≤ 1 / ((n : ℝ) - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have h := Real.add_one_le_exp (-1 / (n : ℝ))
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (1 / (n : ℝ))).le
  rw [add_mul, one_mul, ← Real.exp_add, show -1 / (n : ℝ) + 1 / (n : ℝ) = 0 by ring,
    Real.exp_zero] at hmul
  have hcoef : -1 / (n : ℝ) * Real.exp (1 / (n : ℝ)) + Real.exp (1 / (n : ℝ)) =
      (((n : ℝ) - 1) / (n : ℝ)) * Real.exp (1 / (n : ℝ)) := by
    field_simp
    ring
  rw [hcoef] at hmul
  have hinv := mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_one hn1.le)
  refine hinv.trans_eq' ?_ |>.trans (by simp [mul_one])
  field_simp

/-- First parameter compatibility inequality for `(μ = 1/4, δ = 1/2, b = 3, α = 4)`. -/
theorem saddle_params_cond1 : (1 / 2 : ℝ) + 1 / 4 < min 3 4 := by norm_num

/-- Second parameter compatibility inequalities for `(α = 4, μ = 1/4, ε = 1/4, θ = 6, b = 3)`. -/
theorem saddle_params_cond2 :
    (1 / 4 : ℝ) ≤ 6 ∧ (1 / 4 : ℝ) < 6 ∧ 0 < (4 : ℝ) + 1 / 4 - 6 + 3 ∧
      0 < (4 : ℝ) - 1 / 4 + 6 - 3 := by
  norm_num

/-- Contraction parameter inequality for `(K = 1, α = 4, μ = 1/4, L_f = 1/16, θ = 6, b = 3)`. -/
theorem saddle_params_cond3 :
    1 * (1 / 16 : ℝ) / (4 + 1 / 4 - 6 + 3) + 1 * (1 / 16 : ℝ) / (4 - 1 / 4 + 6 - 3) < 1 := by
  norm_num

/-- Fourth parameter compatibility inequality for `(α = 4, μ = 1/4, θ = 6, a = 4)`. -/
theorem saddle_params_cond4 : 0 < (4 : ℝ) - 1 / 4 + 6 - 4 := by norm_num

/-- First smoothness exponent bound for `(α = 4, μ = 1/4, a = 4, θ = 6)`. -/
theorem saddle_params_theta1 : max ((1 / 4 : ℝ) + 4 - 4) (1 / 4 - (4 - 4)) < 6 := by norm_num

/-- Second smoothness exponent bound for `(μ = 1/4, ε = 1/4, θ = 6)`. -/
theorem saddle_params_theta2 : (1 / 4 : ℝ) + 1 / 4 ≤ 6 := by norm_num

/-- Third smoothness exponent contraction bound for `(K = 1, L_f = 1/16, K₀ = 1, α = 4, μ = 1/4,
a = 4, ε = 1/4, θ = 6, c = 3)`. -/
theorem saddle_params_theta3 :
    1 * (1 / 16 : ℝ) * 1 * Real.exp ((1 / 16) * 1 / (6 - 1 / 4)) *
      max (1 / (6 - (4 - 4) - 1 / 4)) (1 / (6 + (4 - 4) - 1 / 4)) ≤ 1 / 3 := by
  have hexp := exp_recip_mul_le_of_pos (n := 92) (by norm_num)
  norm_num at hexp ⊢
  calc (1 / 16 : ℝ) * Real.exp (1 / 92) * (4 / 23)
      = (1 / 92 : ℝ) * Real.exp (1 / 92) := by ring
    _ ≤ 1 / 91 := hexp
    _ ≤ 1 / 3 := by norm_num

/-- First parameter compatibility inequality in the uniform regime `(μ = 0, δ = 1/2, b = 3,
α = 4)`. -/
theorem saddle_params_zero_cond1 : (1 / 2 : ℝ) + 0 < min 3 4 := by norm_num

/-- Second parameter compatibility inequalities in the uniform regime `(α = 4, μ = 0, ε = 0,
θ = 6, b = 3)`. -/
theorem saddle_params_zero_cond2 :
    (0 : ℝ) ≤ 6 ∧ (0 : ℝ) < 6 ∧ 0 < (4 : ℝ) + 0 - 6 + 3 ∧ 0 < (4 : ℝ) - 0 + 6 - 3 := by
  norm_num

/-- Contraction parameter inequality in the uniform regime `(K = 1, α = 4, μ = 0, L_f = 1/16,
θ = 6, b = 3)`. -/
theorem saddle_params_zero_cond3 :
    1 * (1 / 16 : ℝ) / (4 + 0 - 6 + 3) + 1 * (1 / 16 : ℝ) / (4 - 0 + 6 - 3) < 1 := by
  norm_num

/-- Fourth parameter compatibility inequality in the uniform regime `(α = 4, μ = 0, θ = 6,
a = 4)`. -/
theorem saddle_params_zero_cond4 : 0 < (4 : ℝ) - 0 + 6 - 4 := by norm_num

/-- First smoothness exponent bound in the uniform regime `(α = 4, μ = 0, a = 4, θ = 6)`. -/
theorem saddle_params_zero_theta1 : max ((0 : ℝ) + 4 - 4) (0 - (4 - 4)) < 6 := by norm_num

/-- Second smoothness exponent bound in the uniform regime `(μ = 0, ε = 0, θ = 6)`. -/
theorem saddle_params_zero_theta2 : (0 : ℝ) + 0 ≤ 6 := by norm_num

/-- Third smoothness exponent contraction bound in the uniform regime `(K = 1, L_f = 1/16, K₀ = 1,
α = 4, μ = 0, a = 4, ε = 0, θ = 6, c = 3)`. -/
theorem saddle_params_zero_theta3 :
    1 * (1 / 16 : ℝ) * 1 * Real.exp ((1 / 16) * 1 / (6 - 0)) *
      max (1 / (6 - (4 - 4) - 0)) (1 / (6 + (4 - 4) - 0)) ≤ 1 / 3 := by
  have hexp := exp_recip_mul_le_of_pos (n := 96) (by norm_num)
  norm_num at hexp ⊢
  calc (1 / 16 : ℝ) * Real.exp (1 / 96) * (1 / 6)
      = (1 / 96 : ℝ) * Real.exp (1 / 96) := by ring
    _ ≤ 1 / 95 := hexp
    _ ≤ 1 / 3 := by norm_num

/-- Joint non-vacuity witness: `(conjH saddleGen saddlePert saddleProj 3,
conjG saddleGen saddlePert saddleProj)` is a half-line topological conjugacy for the planar
hyperbolic saddle system `(saddleGen, saddlePert)` with `(μ = 1/4, ε = 1/4)`. -/
theorem saddle_isTopConjHalfLine :
    IsTopConjHalfLine saddleGen saddlePert
      (conjH saddleGen saddlePert saddleProj 3) (conjG saddleGen saddlePert saddleProj) :=
  isTopConjHalfLine_conjH_conjG continuousOn_saddleGen
    hasContinuousStateFDeriv_saddlePert.continuousOn hasNonuniformExpDichotomyWith_saddleGen
    hasNonuniformBoundedGrowthHalfLine_saddleGen hasExpDecayLipOn_saddlePert
    hasExpGrowthBoundOn_saddlePert saddle_params_cond1 saddle_params_cond2 saddle_params_cond3

/-- Existential joint non-vacuity witness for half-line topological conjugacy on
`PlanarSpace` with `(μ = 1/4, ε = 1/4)`. -/
theorem saddle_exists_isTopConjHalfLine :
    ∃ P : ℝ → PlanarSpace →L[ℝ] PlanarSpace,
      HasNonuniformExpDichotomyWith saddleGen P 1 4 (1 / 4) ∧
        IsTopConjHalfLine saddleGen saddlePert
          (conjH saddleGen saddlePert P 3) (conjG saddleGen saddlePert P) :=
  exists_isTopConjHalfLine_of_dichotomy_boundedGrowth (by norm_num) continuousOn_saddleGen
    hasContinuousStateFDeriv_saddlePert.continuousOn hasNonuniformExpDichotomyHalfLine_saddleGen
    hasNonuniformBoundedGrowthHalfLine_saddleGen hasExpDecayLipOn_saddlePert
    hasExpGrowthBoundOn_saddlePert saddle_params_cond1 saddle_params_cond2 saddle_params_cond3

/-- Joint non-vacuity witness for half-line topological conjugacy in the uniform regime
`(μ = 0, ε = 0)` on `PlanarSpace`. -/
theorem saddle_isTopConjHalfLine_zero :
    IsTopConjHalfLine saddleGen saddlePert
      (conjH saddleGen saddlePert saddleProj 3) (conjG saddleGen saddlePert saddleProj) :=
  isTopConjHalfLine_conjH_conjG continuousOn_saddleGen
    hasContinuousStateFDeriv_saddlePert.continuousOn hasNonuniformExpDichotomyWith_saddleGen_zero
    hasNonuniformBoundedGrowthHalfLine_saddleGen_zero hasExpDecayLipOn_saddlePert
    hasExpGrowthBoundOn_saddlePert saddle_params_zero_cond1 saddle_params_zero_cond2
    saddle_params_zero_cond3

/-- Exact finite smoothness cutoff `4 * log 2` for `(α = 4, a = 4, ε = 1/4, c = 3)`. -/
theorem saddle_smoothCutoff_eq :
    smoothCutoff 4 4 (1 / 4) 3 = ((4 * Real.log 2 : ℝ) : WithTop ℝ) := by
  rw [smoothCutoff_of_pos 3 (by norm_num)]
  congr 1
  rw [show (3 : ℝ) - 1 = 2 by norm_num, show (-4 : ℝ) + 4 + 1 / 4 = 1 / 4 by norm_num]
  ring

/-- Positivity of the smoothness cutoff for `(α = 4, a = 4, ε = 1/4, c = 3)`. -/
theorem saddle_smoothCutoff_pos : (0 : WithTop ℝ) < smoothCutoff 4 4 (1 / 4) 3 :=
  smoothCutoff_pos (by norm_num)

/-- Bundled $C^1$-diffeomorphism `conjG saddleGen saddlePert saddleProj t` for
`0 ≤ t < 4 * Real.log 2` in the nonuniform `(μ = 1/4, ε = 1/4)` regime. -/
noncomputable def saddleDiffeomorphConjG {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 4 * Real.log 2) :
    PlanarSpace ≃ₘ^1⟮𝓘(ℝ, PlanarSpace), 𝓘(ℝ, PlanarSpace)⟯ PlanarSpace :=
  diffeomorphConjG continuousOn_saddleGen hasNonuniformExpDichotomyWith_saddleGen
    hasNonuniformBoundedGrowthHalfLine_saddleGen hasExpDecayLipOn_saddlePert
    hasExpGrowthBoundOn_saddlePert hasContinuousStateFDeriv_saddlePert
    saddle_params_cond1 saddle_params_cond2 saddle_params_cond3
    saddle_params_theta1 saddle_params_theta2 saddle_params_theta3 (by norm_num) ht0
    (by rw [saddle_smoothCutoff_eq, WithTop.coe_lt_coe]; exact ht_lt)

/-- Pointwise forward evaluation of `saddleDiffeomorphConjG`. -/
@[simp, grind =]
lemma saddleDiffeomorphConjG_apply {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 4 * Real.log 2)
    (η : PlanarSpace) :
    saddleDiffeomorphConjG ht0 ht_lt η = conjG saddleGen saddlePert saddleProj t η := rfl

/-- Pointwise inverse evaluation of `saddleDiffeomorphConjG`. -/
@[simp, grind =]
lemma saddleDiffeomorphConjG_symm_apply {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 4 * Real.log 2)
    (ξ : PlanarSpace) :
    (saddleDiffeomorphConjG ht0 ht_lt).symm ξ =
      conjH saddleGen saddlePert saddleProj 3 t ξ := rfl

/-- Joint existential witness for half-line topological conjugacy and $C^1$-diffeomorphism
regularity on `[0, t_c)` in the nonuniform `(μ = 1/4, ε = 1/4, b = 3, c = 3)` regime. -/
theorem saddle_exists_isTopConjHalfLine_diffeomorph :
    ∃ P : ℝ → PlanarSpace →L[ℝ] PlanarSpace,
      HasNonuniformExpDichotomyWith saddleGen P 1 4 (1 / 4) ∧
        IsTopConjHalfLine saddleGen saddlePert
          (conjH saddleGen saddlePert P 3) (conjG saddleGen saddlePert P) ∧
        ∃ t_c : ℝ, 0 < t_c ∧ ∀ t ∈ Ico 0 t_c,
          ∃ Φ : PlanarSpace ≃ₘ^1⟮𝓘(ℝ, PlanarSpace), 𝓘(ℝ, PlanarSpace)⟯ PlanarSpace,
            (Φ : PlanarSpace → PlanarSpace) = conjG saddleGen saddlePert P t ∧
              (Φ.symm : PlanarSpace → PlanarSpace) = conjH saddleGen saddlePert P 3 t :=
  exists_isTopConjHalfLine_diffeomorph_of_dichotomy_boundedGrowth continuousOn_saddleGen
    hasNonuniformExpDichotomyHalfLine_saddleGen hasNonuniformBoundedGrowthHalfLine_saddleGen
    hasExpDecayLipOn_saddlePert hasExpGrowthBoundOn_saddlePert hasContinuousStateFDeriv_saddlePert
    saddle_params_cond1 saddle_params_cond2 saddle_params_cond3
    saddle_params_theta1 saddle_params_theta2 saddle_params_theta3 (by norm_num)

/-- Infinite smoothness cutoff `⊤` in the uniform `(α = 4, a = 4, ε = 0, c = 3)` regime. -/
theorem saddle_smoothCutoff_zero_eq : smoothCutoff 4 4 0 3 = ⊤ :=
  smoothCutoff_of_nonpos 3 (by norm_num)

/-- Global half-line $C^1$-diffeomorphism `conjG saddleGen saddlePert saddleProj t` for every
`t ≥ 0` in the uniform `(μ = 0, ε = 0)` regime. -/
noncomputable def saddleDiffeomorphConjGZero {t : ℝ} (ht0 : 0 ≤ t) :
    PlanarSpace ≃ₘ^1⟮𝓘(ℝ, PlanarSpace), 𝓘(ℝ, PlanarSpace)⟯ PlanarSpace :=
  diffeomorphConjG continuousOn_saddleGen hasNonuniformExpDichotomyWith_saddleGen_zero
    hasNonuniformBoundedGrowthHalfLine_saddleGen_zero hasExpDecayLipOn_saddlePert
    hasExpGrowthBoundOn_saddlePert hasContinuousStateFDeriv_saddlePert
    saddle_params_zero_cond1 saddle_params_zero_cond2 saddle_params_zero_cond3
    saddle_params_zero_theta1 saddle_params_zero_theta2 saddle_params_zero_theta3
    (by norm_num) ht0 (by rw [saddle_smoothCutoff_zero_eq]; exact WithTop.coe_lt_top t)

/-- Pointwise forward evaluation of `saddleDiffeomorphConjGZero`. -/
@[simp, grind =]
lemma saddleDiffeomorphConjGZero_apply {t : ℝ} (ht0 : 0 ≤ t) (η : PlanarSpace) :
    saddleDiffeomorphConjGZero ht0 η = conjG saddleGen saddlePert saddleProj t η := rfl

/-- Pointwise inverse evaluation of `saddleDiffeomorphConjGZero`. -/
@[simp, grind =]
lemma saddleDiffeomorphConjGZero_symm_apply {t : ℝ} (ht0 : 0 ≤ t) (ξ : PlanarSpace) :
    (saddleDiffeomorphConjGZero ht0).symm ξ =
      conjH saddleGen saddlePert saddleProj 3 t ξ := rfl

end SaddlePerturbation

/-! ### 3. Banach-Space Sharpness and Erratum Counterexamples -/

section Errata

/-- Trivial zero-dimensional real Euclidean space `EuclideanSpace ℝ (Fin 0)`, used to show that
non-triviality `[Nontrivial E]` cannot be dropped from the dichotomy-growth rate constraint. -/
abbrev TrivialSpace : Type := EuclideanSpace ℝ (Fin 0)

/-- Sharpness of `[Nontrivial E]` in `growth_add_max_ge_dichotomyRate`: on `TrivialSpace`, the zero
generator satisfies half-line dichotomy with `α = 5` and bounded growth with `a = 1, μ = ε = 0`,
violating `α ≤ a + max μ ε`. -/
theorem not_growth_add_max_ge_dichotomyRate_subsingleton :
    ∃ (A : ℝ → TrivialSpace →L[ℝ] TrivialSpace),
      ContinuousOn A (Ici 0) ∧
      HasNonuniformExpDichotomyHalfLine A 1 5 0 ∧
      HasNonuniformBoundedGrowthHalfLine A 1 1 0 ∧
      ¬ ((5 : ℝ) ≤ 1 + max 0 0) := by
  refine ⟨0, continuousOn_const, ⟨0, ?_⟩, ?_, by norm_num⟩
  · rw [hasNonuniformExpDichotomyWith_iff]
    refine ⟨⟨le_rfl, by norm_num, le_rfl, by norm_num⟩, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
      fun t _ s _ _ ↦ ?_, fun t _ s _ _ ↦ ?_⟩
    · rw [show (linEvol (0 : ℝ → TrivialSpace →L[ℝ] TrivialSpace) t s).comp
          ((0 : ℝ → TrivialSpace →L[ℝ] TrivialSpace) s) = 0 by ext x i; exact Fin.elim0 i,
        norm_zero]
      positivity
    · rw [show (linEvol (0 : ℝ → TrivialSpace →L[ℝ] TrivialSpace) t s).comp
          (ContinuousLinearMap.id ℝ TrivialSpace -
            (0 : ℝ → TrivialSpace →L[ℝ] TrivialSpace) s) = 0 by ext x i; exact Fin.elim0 i,
        norm_zero]
      positivity
  · rw [hasNonuniformBoundedGrowthHalfLine_iff]
    refine ⟨le_rfl, zero_lt_one, le_rfl, fun t _ s _ ↦ ?_⟩
    rw [show linEvol (0 : ℝ → TrivialSpace →L[ℝ] TrivialSpace) t s = 0 by
      ext x i; exact Fin.elim0 i, norm_zero]
    positivity

/-- Counterexample for Section 2.1, Example 1 (`lines 439–444`): on `PlanarSpace`, with unit vector
`v₀ = EuclideanSpace.single 0 1`, `f₀ t x = Real.sin (x 0) • v₀` is continuous, globally bounded by
`1`, and `1`-Lipschitz in `x`, yet for `θ = -1 < 0`, `δ = 0`, and `M₀ = 1`,
`f t x = exp (-θ * t) • f₀ t x + (M₀ * exp (δ * t)) • v₀` fails `HasExpDecayLipOn f L_f θ'` for
every `(L_f, θ')`; moreover, when `f₀ = 0` and `v₀ = 0`, the naive constant `0` fails
`HasExpGrowthBoundOn` for every `δ`. -/
theorem example1_neg_theta_counterexample :
    let v₀ : PlanarSpace := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let f₀ : ℝ → PlanarSpace → PlanarSpace := fun _ x ↦ Real.sin (x 0) • v₀
    let f : ℝ → PlanarSpace → PlanarSpace := fun t x ↦
      Real.exp (-(-1 : ℝ) * t) • f₀ t x + ((1 : ℝ) * Real.exp ((0 : ℝ) * t)) • v₀
    Continuous (uncurry f₀) ∧
    (∀ t ≥ 0, ∀ x : PlanarSpace, ‖f₀ t x‖ ≤ 1) ∧
    (∀ t ≥ 0, ∀ x₁ x₂ : PlanarSpace, ‖f₀ t x₁ - f₀ t x₂‖ ≤ 1 * ‖x₁ - x₂‖) ∧
    (∀ L_f θ' : ℝ, ¬ HasExpDecayLipOn f L_f θ') ∧
    (∀ δ : ℝ, ¬ HasExpGrowthBoundOn (fun _ : ℝ ↦ fun _ : PlanarSpace ↦ (0 : PlanarSpace)) 0 δ) := by
  intro v₀ f₀ f
  have hv₀ : v₀ = e0 := rfl
  refine ⟨?_, fun _ _ x ↦ ?_, fun _ _ x₁ x₂ ↦ ?_, fun L_f θ' h ↦ ?_, fun δ h ↦ ?_⟩
  · have hcoord : Continuous (fun p : ℝ × PlanarSpace ↦ p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
    exact (Real.continuous_sin.comp hcoord).smul continuous_const
  · dsimp only [f₀]
    rw [hv₀, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    exact Real.abs_sin_le_one (x 0)
  · dsimp only [f₀]
    rw [← sub_smul, hv₀, norm_smul, norm_e0, mul_one, one_mul, Real.norm_eq_abs]
    exact (Real.abs_sin_sub_sin_le _ _).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) (0 : Fin 2))
  · rw [hasExpDecayLipOn_iff] at h
    rcases h with ⟨_, hθ', hlip⟩
    have hbd : ∀ t ≥ 0, Real.exp t ≤ L_f * (Real.pi / 2) := fun t ht ↦ by
      have hspec := hlip t ht ((Real.pi / 2) • v₀) 0
      have hdiff : f t ((Real.pi / 2) • v₀) - f t 0 = Real.exp t • e0 := by
        ext i
        fin_cases i <;> simp [f, f₀, hv₀]
      have harg : ‖(Real.pi / 2) • v₀ - (0 : PlanarSpace)‖ = Real.pi / 2 := by
        rw [sub_zero, hv₀, norm_smul, norm_e0, mul_one,
          Real.norm_of_nonneg (div_nonneg Real.pi_pos.le zero_le_two)]
      rw [hdiff, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le,
        harg] at hspec
      have hexp_le : Real.exp (-θ' * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ') ht)
      calc Real.exp t
          ≤ L_f * Real.exp (-θ' * t) * (Real.pi / 2) := hspec
        _ ≤ L_f * 1 * (Real.pi / 2) := by gcongr
        _ = L_f * (Real.pi / 2) := by ring
    obtain ⟨t, ht0, hgt⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and
        (Real.tendsto_exp_atTop.eventually_gt_atTop (L_f * (Real.pi / 2)))).exists
    linarith [hbd t ht0]
  · rw [hasExpGrowthBoundOn_iff] at h
    linarith [h.1]

/-- Non-differentiable bounded Lipschitz perturbation on `PlanarSpace`:
`clampedAbsSaddlePert t y = ((1/16) * exp (-6 * t) * min |y 0| 1) • e₀`, satisfying `(P1)` and
`(P2)` without `(P3)`. -/
noncomputable def clampedAbsSaddlePert (t : ℝ) (y : PlanarSpace) : PlanarSpace :=
  ((1 / 16 : ℝ) * Real.exp (-6 * t) * min |y 0| 1) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional expansion of `clampedAbsSaddlePert`. -/
lemma clampedAbsSaddlePert_def (t : ℝ) (y : PlanarSpace) :
    clampedAbsSaddlePert t y =
      ((1 / 16 : ℝ) * Real.exp (-6 * t) * min |y 0| 1) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  rfl

@[simp, grind =]
private lemma clampedAbsSaddlePert_apply_zero (t : ℝ) (y : PlanarSpace) :
    clampedAbsSaddlePert t y 0 = (1 / 16 : ℝ) * Real.exp (-6 * t) * min |y 0| 1 := by
  simp [clampedAbsSaddlePert_def]

@[simp, grind =]
private lemma clampedAbsSaddlePert_apply_one (t : ℝ) (y : PlanarSpace) :
    clampedAbsSaddlePert t y 1 = 0 := by
  simp [clampedAbsSaddlePert_def]

private lemma abs_min_one_sub_le (a b : ℝ) : |min a 1 - min b 1| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_le]; constructor <;> linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_le]; constructor <;> linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma continuousOn_clampedAbsSaddlePert :
    ContinuousOn (uncurry clampedAbsSaddlePert) (Ici 0 ×ˢ univ) := by
  have hcoord : Continuous (fun p : ℝ × PlanarSpace ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
  have hsc : Continuous (fun p : ℝ × PlanarSpace ↦
      (1 / 16 : ℝ) * Real.exp (-6 * p.1) * min |p.2 0| 1) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).mul (hcoord.abs.min continuous_const)
  have hc : Continuous (uncurry clampedAbsSaddlePert) := by
    change Continuous (fun p : ℝ × PlanarSpace ↦ clampedAbsSaddlePert p.1 p.2)
    simp_rw [clampedAbsSaddlePert_def]
    exact hsc.smul continuous_const
  exact hc.continuousOn

private lemma hasExpDecayLipOn_clampedAbsSaddlePert :
    HasExpDecayLipOn clampedAbsSaddlePert (1 / 16) 6 := by
  rw [hasExpDecayLipOn_iff]
  refine ⟨by norm_num, by norm_num, fun t _ y₁ y₂ ↦ ?_⟩
  have hsub : clampedAbsSaddlePert t y₁ - clampedAbsSaddlePert t y₂ =
      ((1 / 16 : ℝ) * Real.exp (-6 * t) * (min |y₁ 0| 1 - min |y₂ 0| 1)) • e0 := by
    ext i
    fin_cases i <;> simp [clampedAbsSaddlePert_apply_zero, clampedAbsSaddlePert_apply_one]
    ring
  have hcoord : |min |y₁ 0| 1 - min |y₂ 0| 1| ≤ ‖y₁ - y₂‖ :=
    (abs_min_one_sub_le _ _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) (0 : Fin 2)))
  rw [hsub, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_pos (Real.exp_pos (-6 * t))]
  exact mul_le_mul_of_nonneg_left hcoord (by positivity)

private lemma hasExpGrowthBoundOn_clampedAbsSaddlePert :
    HasExpGrowthBoundOn clampedAbsSaddlePert 2 (1 / 2) := by
  rw [hasExpGrowthBoundOn_iff]
  refine ⟨by norm_num, by norm_num, fun t ht y ↦ ?_⟩
  have hmin_nn : 0 ≤ min |y 0| 1 := le_min (abs_nonneg _) zero_le_one
  have hmin_le : min |y 0| 1 ≤ 1 := min_le_right _ _
  have hexp_le : Real.exp (-6 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_ge : 1 ≤ Real.exp ((1 / 2 : ℝ) * t) := Real.one_le_exp (by positivity)
  change ‖((1 / 16 : ℝ) * Real.exp (-6 * t) * min |y 0| 1) • e0‖ ≤
    2 * Real.exp ((1 / 2 : ℝ) * t)
  rw [norm_smul, norm_e0, mul_one,
    Real.norm_of_nonneg (mul_nonneg (by positivity) hmin_nn)]
  calc (1 / 16 : ℝ) * Real.exp (-6 * t) * min |y 0| 1
      ≤ (1 / 16 : ℝ) * 1 * 1 := by gcongr
    _ ≤ 2 * Real.exp ((1 / 2 : ℝ) * t) := by linarith

private lemma nonlinFlow_clampedAbsSaddlePert_of_mem_Icc_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (nonlinFlow saddleGen clampedAbsSaddlePert 1 0 (u • e0)) 0 =
      u * Real.exp (-4 + (1 / 96 : ℝ) * (1 - Real.exp (-6))) := by
  let φ : ℝ → ℝ := fun r ↦ -4 * r + (1 / 96 : ℝ) * (1 - Real.exp (-6 * r))
  let γ : ℝ → PlanarSpace := fun r ↦ (u * Real.exp (φ r)) • e0
  have hφ_cont : Continuous φ :=
    (continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
  have hγ_cont : ContinuousOn γ (Ici 0) :=
    ((continuous_const.mul (Real.continuous_exp.comp hφ_cont)).smul continuous_const).continuousOn
  have hγ_init : γ 0 = u • e0 := by
    simp [γ, φ]
  have hγ_deriv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt γ (saddleGen r (γ r) + clampedAbsSaddlePert r (γ r)) (Ici 0) r :=
    fun r hr ↦ by
      have hr0 : 0 ≤ r := hr
      have h1 : HasDerivAt (fun s : ℝ ↦ -6 * s) (-6) r := by
        simpa using (hasDerivAt_id r).const_mul (-6 : ℝ)
      have hφ_d : HasDerivAt φ (-4 + (1 / 16 : ℝ) * Real.exp (-6 * r)) r := by
        have hd := ((hasDerivAt_id r).const_mul (-4 : ℝ)).add
          ((h1.exp.const_sub (1 : ℝ)).const_mul (1 / 96 : ℝ))
        exact hd.congr_deriv (by ring)
      have hsc_d : HasDerivAt (fun s : ℝ ↦ u * Real.exp (φ s))
          (u * (Real.exp (φ r) * (-4 + (1 / 16 : ℝ) * Real.exp (-6 * r)))) r :=
        hφ_d.exp.const_mul u
      have hφ_le : φ r ≤ 0 := by
        have hexp_bound : -6 * r + 1 ≤ Real.exp (-6 * r) := Real.add_one_le_exp (-6 * r)
        dsimp only [φ]
        linarith
      have hval_nn : 0 ≤ u * Real.exp (φ r) := mul_nonneg hu.1 (Real.exp_pos _).le
      have hval_le : u * Real.exp (φ r) ≤ 1 :=
        (mul_le_of_le_one_right hu.1 (Real.exp_le_one_iff.mpr hφ_le)).trans hu.2
      refine (hsc_d.smul_const e0).hasDerivWithinAt.congr_deriv ?_
      ext i
      fin_cases i
      · change ((u * (Real.exp (φ r) * (-4 + (1 / 16 : ℝ) * Real.exp (-6 * r)))) • e0) 0 =
          (saddleGen r (γ r) + clampedAbsSaddlePert r (γ r)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_zero, mul_one,
          saddleGen_apply_zero, clampedAbsSaddlePert_apply_zero, γ, abs_of_nonneg hval_nn,
          min_eq_left hval_le]
        ring
      · change ((u * (Real.exp (φ r) * (-4 + (1 / 16 : ℝ) * Real.exp (-6 * r)))) • e0) 1 =
          (saddleGen r (γ r) + clampedAbsSaddlePert r (γ r)) 1
        simp [γ]
  have huniq := eq_nonlinFlow_of_hasDerivWithinAt_Ici continuousOn_saddleGen
    continuousOn_clampedAbsSaddlePert (by norm_num) (by norm_num)
    (fun _ hr ↦ hasExpDecayLipOn_clampedAbsSaddlePert.lip hr) le_rfl hγ_cont hγ_init hγ_deriv
    1 zero_le_one
  rw [← huniq]
  simp [γ, φ]

private lemma nonlinFlow_clampedAbsSaddlePert_of_mem_Icc_neg {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) :
    (nonlinFlow saddleGen clampedAbsSaddlePert 1 0 (u • e0)) 0 =
      u * Real.exp (-4 - (1 / 96 : ℝ) * (1 - Real.exp (-6))) := by
  let ψ : ℝ → ℝ := fun r ↦ -4 * r - (1 / 96 : ℝ) * (1 - Real.exp (-6 * r))
  let γ : ℝ → PlanarSpace := fun r ↦ (u * Real.exp (ψ r)) • e0
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
  have hγ_cont : ContinuousOn γ (Ici 0) :=
    ((continuous_const.mul (Real.continuous_exp.comp hψ_cont)).smul continuous_const).continuousOn
  have hγ_init : γ 0 = u • e0 := by
    simp [γ, ψ]
  have hγ_deriv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt γ (saddleGen r (γ r) + clampedAbsSaddlePert r (γ r)) (Ici 0) r :=
    fun r hr ↦ by
      have hr0 : 0 ≤ r := hr
      have h1 : HasDerivAt (fun s : ℝ ↦ -6 * s) (-6) r := by
        simpa using (hasDerivAt_id r).const_mul (-6 : ℝ)
      have hψ_d : HasDerivAt ψ (-4 - (1 / 16 : ℝ) * Real.exp (-6 * r)) r := by
        have hd := ((hasDerivAt_id r).const_mul (-4 : ℝ)).sub
          ((h1.exp.const_sub (1 : ℝ)).const_mul (1 / 96 : ℝ))
        exact hd.congr_deriv (by ring)
      have hsc_d : HasDerivAt (fun s : ℝ ↦ u * Real.exp (ψ s))
          (u * (Real.exp (ψ r) * (-4 - (1 / 16 : ℝ) * Real.exp (-6 * r)))) r :=
        hψ_d.exp.const_mul u
      have hψ_le : ψ r ≤ 0 := by
        have hexp_le : Real.exp (-6 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        dsimp only [ψ]
        linarith
      have hval_np : u * Real.exp (ψ r) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hu.2 (Real.exp_pos _).le
      have hneg_le : -(u * Real.exp (ψ r)) ≤ 1 := by
        have hnu : 0 ≤ -u := neg_nonneg.mpr hu.2
        have hnu1 : -u ≤ 1 := by linarith [hu.1]
        calc -(u * Real.exp (ψ r))
            = (-u) * Real.exp (ψ r) := by ring
          _ ≤ (-u) * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hψ_le) hnu
          _ ≤ 1 := by linarith
      refine (hsc_d.smul_const e0).hasDerivWithinAt.congr_deriv ?_
      ext i
      fin_cases i
      · change ((u * (Real.exp (ψ r) * (-4 - (1 / 16 : ℝ) * Real.exp (-6 * r)))) • e0) 0 =
          (saddleGen r (γ r) + clampedAbsSaddlePert r (γ r)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_zero, mul_one,
          saddleGen_apply_zero, clampedAbsSaddlePert_apply_zero, γ, abs_of_nonpos hval_np,
          min_eq_left hneg_le]
        ring
      · change ((u * (Real.exp (ψ r) * (-4 - (1 / 16 : ℝ) * Real.exp (-6 * r)))) • e0) 1 =
          (saddleGen r (γ r) + clampedAbsSaddlePert r (γ r)) 1
        simp [γ]
  have huniq := eq_nonlinFlow_of_hasDerivWithinAt_Ici continuousOn_saddleGen
    continuousOn_clampedAbsSaddlePert (by norm_num) (by norm_num)
    (fun _ hr ↦ hasExpDecayLipOn_clampedAbsSaddlePert.lip hr) le_rfl hγ_cont hγ_init hγ_deriv
    1 zero_le_one
  rw [← huniq]
  simp [γ, ψ]

/-- Non-differentiability at `0` of `η ↦ nonlinFlow saddleGen clampedAbsSaddlePert 1 0 η` on
`PlanarSpace`. -/
theorem not_differentiableAt_nonlinFlow_clampedAbsSaddlePert :
    ¬ DifferentiableAt ℝ
        (fun η : PlanarSpace ↦ nonlinFlow saddleGen clampedAbsSaddlePert 1 0 η) 0 := by
  intro hdiff
  let g : ℝ → ℝ := fun u ↦ (nonlinFlow saddleGen clampedAbsSaddlePert 1 0 (u • e0)) 0
  have hsmul_diff : DifferentiableAt ℝ (fun u : ℝ ↦ u • e0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const e0).differentiableAt
  have hdiff0 : DifferentiableAt ℝ
      (fun η : PlanarSpace ↦ nonlinFlow saddleGen clampedAbsSaddlePert 1 0 η) ((0 : ℝ) • e0) := by
    rwa [zero_smul]
  have hcomp_diff : DifferentiableAt ℝ
      (fun u : ℝ ↦ nonlinFlow saddleGen clampedAbsSaddlePert 1 0 (u • e0)) 0 := by
    simpa only [Function.comp_def] using DifferentiableAt.comp (0 : ℝ) hdiff0 hsmul_diff
  have hg : DifferentiableAt ℝ g 0 := by
    let proj0 : PlanarSpace →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
    exact proj0.differentiableAt.comp (0 : ℝ) hcomp_diff
  let c_pos : ℝ := Real.exp (-4 + (1 / 96 : ℝ) * (1 - Real.exp (-6)))
  let c_neg : ℝ := Real.exp (-4 - (1 / 96 : ℝ) * (1 - Real.exp (-6)))
  have hd_pos : HasDerivWithinAt g c_pos (Ici 0) 0 := by
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ u * c_pos) c_pos (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c_pos).hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsGE zero_lt_one] with u hu
      exact nonlinFlow_clampedAbsSaddlePert_of_mem_Icc_pos hu
    · simpa [g, c_pos] using
        nonlinFlow_clampedAbsSaddlePert_of_mem_Icc_pos ⟨le_rfl, zero_le_one⟩
  have hd_neg : HasDerivWithinAt g c_neg (Iic 0) 0 := by
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ u * c_neg) c_neg (Iic 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c_neg).hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 0)] with u hu
      exact nonlinFlow_clampedAbsSaddlePert_of_mem_Icc_neg hu
    · simpa [g, c_neg] using
        nonlinFlow_clampedAbsSaddlePert_of_mem_Icc_neg ⟨by norm_num, le_rfl⟩
  have h1 : c_pos = deriv g 0 :=
    (HasDerivWithinAt.derivWithin hd_pos (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (HasDerivWithinAt.derivWithin hg.hasDerivAt.hasDerivWithinAt
        (uniqueDiffWithinAt_Ici (0 : ℝ)))
  have h2 : c_neg = deriv g 0 :=
    (HasDerivWithinAt.derivWithin hd_neg (uniqueDiffWithinAt_Iic (0 : ℝ))).symm.trans
      (HasDerivWithinAt.derivWithin hg.hasDerivAt.hasDerivWithinAt
        (uniqueDiffWithinAt_Iic (0 : ℝ)))
  have hexp_eq : c_pos = c_neg := h1.trans h2.symm
  have hlin_eq : -4 + (1 / 96 : ℝ) * (1 - Real.exp (-6)) =
      -4 - (1 / 96 : ℝ) * (1 - Real.exp (-6)) := Real.exp_injective hexp_eq
  have he6 : Real.exp (-6 : ℝ) = 1 := by linarith
  have hneg6 : (-6 : ℝ) = 0 := Real.exp_injective (he6.trans Real.exp_zero.symm)
  norm_num at hneg6

/-- Counterexample for Section 4.1, Lemma 3 (`\label{estimacionderivaY}`, `lines 1346–1352`): on
`PlanarSpace`, `saddleGen` and `clampedAbsSaddlePert` satisfy half-line continuity, nonuniform
exponential dichotomy with nontrivial rank-1 projector (`K = 1, α = 4, μ = 1/4`), nonuniform
bounded growth (`K₀ = 1, a = 4, ε = 1/4`), `(P1)` (`L_f = 1/16, θ = 6`), `(P2)` (`M = 2, δ = 1/2`),
and `ε < θ`, yet `η ↦ nonlinFlow saddleGen clampedAbsSaddlePert 1 0 η` is not differentiable at
`0` without `(P3)`. -/
theorem lemma3_counterexample_without_P3 :
    ContinuousOn saddleGen (Ici 0) ∧
    ContinuousOn (uncurry clampedAbsSaddlePert) (Ici 0 ×ˢ univ) ∧
    HasNonuniformExpDichotomyWith saddleGen saddleProj 1 4 (1 / 4) ∧
    HasNonuniformBoundedGrowthHalfLine saddleGen 1 4 (1 / 4) ∧
    HasExpDecayLipOn clampedAbsSaddlePert (1 / 16) 6 ∧
    HasExpGrowthBoundOn clampedAbsSaddlePert 2 (1 / 2) ∧
    ((1 / 4 : ℝ) < 6) ∧
    ¬ DifferentiableAt ℝ
        (fun η : PlanarSpace ↦ nonlinFlow saddleGen clampedAbsSaddlePert 1 0 η) 0 :=
  ⟨continuousOn_saddleGen, continuousOn_clampedAbsSaddlePert,
    hasNonuniformExpDichotomyWith_saddleGen, hasNonuniformBoundedGrowthHalfLine_saddleGen,
    hasExpDecayLipOn_clampedAbsSaddlePert, hasExpGrowthBoundOn_clampedAbsSaddlePert, by norm_num,
    not_differentiableAt_nonlinFlow_clampedAbsSaddlePert⟩

/-- Counterexample for Section 5.1, Concluding Remark 3 (`line 1784`): on `PlanarSpace`,
`(saddleGen, saddleProj, saddlePert)` in the uniform regime `(K = 1, α = 4, μ = 0, K₀ = 1, a = 4,
ε = 0, L_f = 1/16, θ = 6, M = 2, δ = 1/2, b = 3, c = 3)` satisfies `μ ≤ ε` and all hypotheses of
both topological conjugacy and $C^1$ regularity, yet `-α + a + ε = 0` (`¬ (0 < -α + a + ε)`) and
`smoothCutoff 4 4 0 3 = ⊤`. -/
theorem remark3_cutoff_exponent_zero_counterexample :
    ContinuousOn saddleGen (Ici 0) ∧
    HasNonuniformExpDichotomyWith saddleGen saddleProj 1 4 0 ∧
    HasNonuniformBoundedGrowthHalfLine saddleGen 1 4 0 ∧
    HasExpDecayLipOn saddlePert (1 / 16) 6 ∧
    HasExpGrowthBoundOn saddlePert 2 (1 / 2) ∧
    HasContinuousStateFDeriv saddlePert ∧
    ((0 : ℝ) ≤ 0) ∧
    ((1 / 2 : ℝ) + 0 < min 3 4) ∧
    ((0 : ℝ) ≤ 6 ∧ (0 : ℝ) < 6 ∧ 0 < (4 : ℝ) + 0 - 6 + 3 ∧ 0 < (4 : ℝ) - 0 + 6 - 3) ∧
    (1 * (1 / 16 : ℝ) / (4 + 0 - 6 + 3) + 1 * (1 / 16 : ℝ) / (4 - 0 + 6 - 3) < 1) ∧
    (max ((0 : ℝ) + 4 - 4) (0 - (4 - 4)) < 6) ∧
    ((0 : ℝ) + 0 ≤ 6) ∧
    (1 * (1 / 16 : ℝ) * 1 * Real.exp ((1 / 16) * 1 / (6 - 0)) *
      max (1 / (6 - (4 - 4) - 0)) (1 / (6 + (4 - 4) - 0)) ≤ 1 / 3) ∧
    ((2 : ℝ) < 3) ∧
    ¬ (0 < -(4 : ℝ) + 4 + 0) ∧
    smoothCutoff 4 4 0 3 = ⊤ :=
  ⟨continuousOn_saddleGen, hasNonuniformExpDichotomyWith_saddleGen_zero,
    hasNonuniformBoundedGrowthHalfLine_saddleGen_zero, hasExpDecayLipOn_saddlePert,
    hasExpGrowthBoundOn_saddlePert, hasContinuousStateFDeriv_saddlePert, le_rfl,
    saddle_params_zero_cond1, saddle_params_zero_cond2, saddle_params_zero_cond3,
    saddle_params_zero_theta1, saddle_params_zero_theta2, saddle_params_zero_theta3,
    by norm_num, by norm_num, saddle_smoothCutoff_zero_eq⟩

end Errata

end Papers.arxiv_2409_19197
