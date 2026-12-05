module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import TauCeti.Analysis.Matrix.EuclideanLin
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ProbabilityFlowInvariance
public import Papers.arxiv_2410_23285.ProbabilityFlowJacobian

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import Papers.arxiv_2410_23285.ScoreDerivatives
import Papers.arxiv_2410_23285.CondDensityBounds
import Papers.arxiv_2410_23285.PosteriorComparison
import Papers.arxiv_2410_23285.ScoreFlowExpr
import Papers.arxiv_2410_23285.ScoreFlowCalc
import Papers.arxiv_2410_23285.ScoreFlowU1Bounds

/-!
# Midpoint Flow Helper Bounds and Trace Derivative

Elementary TV-ratio, midpoint schedule, Hermitian log-determinant, and probability-flow trace
derivative bounds used in the one-step deterministic midpoint total-variation estimate of
`arXiv:2410.23285v3` (proved under standard Lean axioms).

## Main declarations

* `probTvDist_map_le_of_density_ratio`
* `schedule_midpoint_identities`
* `step_le_of_delta_step`
* `isHermitian_tildeJ_mat`
* `trace_tildeJ_mat_eq`
* `log_det_one_add_smul_sub_trace_le`
* `traceTildeJDeriv`
* `hasDerivAt_trace_tildeJ_flow`
* `abs_traceTildeJDeriv_le`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 1. Elementary TV, schedule, scalar, and Hermitian-matrix helpers -/

section ElementaryHelpers

/-- Bounds the total variation distance between a pushforward `(tildeLaw P₀ τt).map ψ` and
`tildeLaw P₀ τm` via a pointwise Jacobian-weighted density ratio on a measurable injective
set `E`. -/
lemma probTvDist_map_le_of_density_ratio {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τt τm ε : ℝ} (hτt : τt ∈ Set.Ioo 0 1) (hτm : τm ∈ Set.Ioo 0 1) (hε : 0 ≤ ε)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ_diff : Differentiable ℝ ψ)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E) (hψ_inj : Set.InjOn ψ E)
    (hratio : ∀ x ∈ E, (1 - ε) * tildeDensity P₀ τt x ≤
      tildeDensity P₀ τm (ψ x) *
        |LinearMap.det (fderiv ℝ ψ x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|) :
    probTvDist ((tildeLaw P₀ τt).map ψ) (tildeLaw P₀ τm) ≤
      (tildeLaw P₀ τt).real Eᶜ + ε := by
  let μ := (tildeLaw P₀ τt).map ψ
  let ν := tildeLaw P₀ τm
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hψ_diff.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  by_cases hε1 : 1 ≤ ε
  · exact (probTvDist_le_one μ ν).trans
      (by linarith [measureReal_nonneg (μ := tildeLaw P₀ τt) (s := Eᶜ)])
  push Not at hε1
  have h1ε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
  let c : ℝ≥0∞ := tildeLaw P₀ τt Eᶜ + ENNReal.ofReal ε
  have hle : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → μ A ≤ ν A + c := by
    intro A hA
    let S := E ∩ ψ ⁻¹' A
    have hS_meas : MeasurableSet S := hE_meas.inter (hψ_diff.continuous.measurable hA)
    have hfd : ∀ x ∈ S, HasFDerivWithinAt ψ (fderiv ℝ ψ x) S x := fun x _ ↦
      (hψ_diff x).hasFDerivAt.hasFDerivWithinAt
    have himg_meas : MeasurableSet (ψ '' S) :=
      MeasureTheory.measurable_image_of_fderivWithin hS_meas hfd
        (hψ_inj.mono Set.inter_subset_left)
    have hν_ge : ENNReal.ofReal (1 - ε) * tildeLaw P₀ τt S ≤ ν A := by
      calc ENNReal.ofReal (1 - ε) * tildeLaw P₀ τt S
          = ∫⁻ x in S, ENNReal.ofReal (1 - ε) * ENNReal.ofReal (tildeDensity P₀ τt x) := by
            rw [tildeLaw_eq_withDensity P₀ hτt, withDensity_apply _ hS_meas,
              lintegral_const_mul _
                (contDiff_tildeDensity P₀ hτt).continuous.measurable.ennreal_ofReal]
        _ ≤ ∫⁻ x in S, ENNReal.ofReal |LinearMap.det (fderiv ℝ ψ x :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
              ENNReal.ofReal (tildeDensity P₀ τm (ψ x)) := by
            refine setLIntegral_mono_ae' hS_meas (ae_of_all _ fun x hx ↦ ?_)
            rw [← ENNReal.ofReal_mul h1ε_nn, ← ENNReal.ofReal_mul (abs_nonneg _),
              mul_comm |LinearMap.det _|]
            exact ENNReal.ofReal_le_ofReal (hratio x hx.1)
        _ = ν (ψ '' S) := by
            rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
              hfd (hψ_inj.mono Set.inter_subset_left)
              (fun y ↦ ENNReal.ofReal (tildeDensity P₀ τm y)),
              show ν = tildeLaw P₀ τm from rfl, tildeLaw_eq_withDensity P₀ hτm,
              withDensity_apply _ himg_meas]
        _ ≤ ν A := measure_mono (Set.image_subset_iff.mpr Set.inter_subset_right)
    have hS_le : tildeLaw P₀ τt S ≤ ν A + ENNReal.ofReal ε := by
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add h1ε_nn hε, sub_add_cancel, ENNReal.ofReal_one]
      calc tildeLaw P₀ τt S = ENNReal.ofReal (1 - ε) * tildeLaw P₀ τt S +
            ENNReal.ofReal ε * tildeLaw P₀ τt S := by rw [← add_mul, ← h1, one_mul]
        _ ≤ ν A + ENNReal.ofReal ε * 1 :=
            add_le_add hν_ge (mul_le_mul_right (prob_le_one (μ := tildeLaw P₀ τt)) _)
        _ = ν A + ENNReal.ofReal ε := by rw [mul_one]
    have hμ_le : μ A ≤ tildeLaw P₀ τt Eᶜ + tildeLaw P₀ τt S := by
      rw [show μ A = tildeLaw P₀ τt (ψ ⁻¹' A) from
        Measure.map_apply hψ_diff.continuous.measurable hA]
      exact (measure_mono fun x hx ↦ by
        by_cases hEx : x ∈ E <;> [exact Or.inr ⟨hEx, hx⟩; exact Or.inl hEx]).trans
          (measure_union_le _ _)
    calc μ A ≤ tildeLaw P₀ τt Eᶜ + (ν A + ENNReal.ofReal ε) :=
          hμ_le.trans (add_le_add_right hS_le _)
      _ = ν A + c := by dsimp only [c]; abel
  have hetv : etvDist μ ν ≤ 2 * c := (etvDist_le_two_mul_iff (by simp [measure_univ])).mpr hle
  have h2c_ne : 2 * c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
  rw [probTvDist_def, tvDist]
  calc (1 / 2 : ℝ) * (etvDist μ ν).toReal
      ≤ (1 / 2 : ℝ) * (2 * c).toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono h2c_ne hetv) (by norm_num)
    _ = (tildeLaw P₀ τt).real Eᶜ + ε := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
        dsimp only [c]
        rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hε, Measure.real]; ring

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hpos : 0 < 1 + u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have h1 : u - Real.log (1 + u) ≤ u ^ 2 / (1 + u) := by
    have : (1 + u)⁻¹ - 1 + u = u ^ 2 / (1 + u) := by field_simp [hpos.ne']; ring
    linarith
  have h2 : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg u]
  exact abs_le.mpr
    ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hpos, sq_nonneg u]⟩

/-- Algebraic identities and upper bound relating `tauMid`, `tau`, and `alpha` at step `t ≥ 2`. -/
lemma schedule_midpoint_identities {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) :
    1 - tauMid T C₀ C₁ t = (1 - tau T C₀ C₁ t) / alpha T C₀ C₁ t ∧
    tau T C₀ C₁ t - tauMid T C₀ C₁ t =
      (1 - tau T C₀ C₁ t) * (1 - alpha T C₀ C₁ t) / alpha T C₀ C₁ t ∧
    tau T C₀ C₁ t - tauMid T C₀ C₁ t ≤ 2 * (1 - tau T C₀ C₁ t) * (1 - alpha T C₀ C₁ t) := by
  have h1 : 1 - tauMid T C₀ C₁ t = (1 - tau T C₀ C₁ t) / alpha T C₀ C₁ t := by
    rw [tauMid_def, sub_sub_cancel, tau_def, sub_sub_cancel, alpha_of_two_le T C₀ C₁ ht₁]
    field_simp [(alphaBar_pos hT hC₀ hC₁ hStep t).ne',
      (alphaBar_pos hT hC₀ hC₁ hStep (t - 1)).ne']
  have h2 : tau T C₀ C₁ t - tauMid T C₀ C₁ t =
      (1 - tau T C₀ C₁ t) * (1 - alpha T C₀ C₁ t) / alpha T C₀ C₁ t := by
    rw [tau_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁,
      ← show 1 - tauMid T C₀ C₁ t = alphaBar T C₀ C₁ (t - 1) by rw [tauMid_def, sub_sub_cancel],
      h1]
    ring
  have ha_half : 1 / 2 < alpha T C₀ C₁ t := alpha_gt_half hT hC₀ hC₁ hStep t
  have hprod_nn : 0 ≤ (1 - tau T C₀ C₁ t) * (1 - alpha T C₀ C₁ t) :=
    mul_nonneg (sub_nonneg.mpr (tau_lt_one hT hC₀ hC₁ hStep t).le)
      (sub_nonneg.mpr (alpha_le_one hT hC₀ hC₁ hStep t))
  refine ⟨h1, h2, ?_⟩
  rw [h2, div_le_iff₀ (by linarith : 0 < alpha T C₀ C₁ t)]
  nlinarith

/-- Controls the schedule step size `C₁ * log T / T` by the scaled midpoint parameter
`(1 - alpha) * d * log T / tau`. -/
lemma step_le_of_delta_step {d T : ℕ} {C₀ C₁ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T)
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep4 : C₁ * Real.log T / T ≤ 1 / 4)
    {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    C₁ * Real.log T / T ≤
      4 * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hbar_pos := alphaBar_pos hT hC₀_pos hC₁ hStep t
  have hbar_lt := alphaBar_lt_one hT hC₀_pos hC₁ hStep t
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set c : ℝ := C₁ * Real.log T / T
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hstep_eq : alphaBar T C₀ C₁ (t - 1) =
      alphaBar T C₀ C₁ t * (1 + c * (1 - alphaBar T C₀ C₁ t)) := by
    rw [alphaBar_step C₀ C₁ (by omega : 1 ≤ t) ht₂]; dsimp only [c]; ring
  have hden_pos : 0 < 1 + c * (1 - alphaBar T C₀ C₁ t) := by nlinarith
  have hdiv : (1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t =
      c / (1 + c * (1 - alphaBar T C₀ C₁ t)) := by
    rw [tau_def, alpha_of_two_le T C₀ C₁ ht₁, hstep_eq, div_mul_eq_div_div, div_self hbar_pos.ne',
      one_div, div_eq_div_iff (sub_pos.mpr hbar_lt).ne' hden_pos.ne', sub_mul, one_mul,
      inv_mul_cancel₀ hden_pos.ne']; ring
  have hc_le : c / 2 ≤ (1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t := by
    rw [hdiv]; exact div_le_div_of_nonneg_left hc_nn hden_pos (by nlinarith)
  have h1_le : (1 : ℝ) ≤ 2 * (d : ℝ) * Real.log T := by nlinarith
  have hq_nn : 0 ≤ (1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t :=
    div_nonneg (sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t))
      (tau_pos hT hC₀_pos hC₁ hStep t).le
  calc c = 2 * (c / 2) * 1 := by ring
    _ ≤ 2 * ((1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t) * (2 * (d : ℝ) * Real.log T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by norm_num)) h1_le zero_le_one
          (by positivity)
    _ = 4 * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) := by ring

/-- The matrix representing `tildeJ P₀ τ x` in the standard orthonormal basis is Hermitian. -/
lemma isHermitian_tildeJ_mat {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)).IsHermitian := by
  let M := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hsymm (u v : EuclideanSpace ℝ (Fin d)) :
      ⟪u, tildeJ P₀ τ x v⟫ = ⟪tildeJ P₀ τ x u, v⟫ := by
    rw [tildeJ_def, smul_apply, smul_apply, inner_smul_right, inner_smul_left,
      starRingEnd_apply, star_trivial, isSymmetric_tildeJacobian P₀ hτ x u v]
  have hentry (i j : Fin d) : M i j = ⟪b i, tildeJ P₀ τ x (b j)⟫ := by
    rw [← (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply (tildeJ P₀ τ x),
      Matrix.inner_toEuclideanCLM]
    simp [M, b, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
  rw [Matrix.IsHermitian]; ext i j
  change M.conjTranspose i j = M i j
  rw [Matrix.conjTranspose_apply, star_trivial, hentry j i, hentry i j, hsymm (b j) (b i),
    real_inner_comm]

/-- The matrix trace of `tildeJ P₀ τ x` equals its linear-map trace. -/
lemma trace_tildeJ_mat_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)).trace =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ τ x) := by
  let G := tildeJ P₀ τ x
  let M := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm G
  let bE := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_sum_inner (G : _ →ₗ[ℝ] _) bE, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hGG : G (bE i) i = ∑ j, M i j * bE i j := by
    conv_lhs => rw [← (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply G]
    exact Matrix.toEuclideanCLM_apply_apply M (bE i) i
  rw [Matrix.diag_apply, ← bE.repr_apply_apply, EuclideanSpace.basisFun_repr]
  change M i i = G (bE i) i; rw [hGG]; simp [bE, EuclideanSpace.basisFun_apply]

open scoped Matrix.Norms.Frobenius in
/-- First-order expansion of `log det (1 + δ • M)` for a real Hermitian matrix `M` with small
Frobenius norm `δ * ‖M‖ ≤ 1 / 2`. -/
lemma log_det_one_add_smul_sub_trace_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ) (hδM : δ * ‖M‖ ≤ 1 / 2) :
    0 < (1 + δ • M).det ∧
      |Real.log (1 + δ • M).det - δ * M.trace| ≤ 2 * δ ^ 2 * ‖M‖ ^ 2 := by
  have hsum_sq : ∑ j : Fin d, hM.eigenvalues j ^ 2 = ‖M‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self M,
      show M.transpose = M from by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq,
      ← sq, hM.trace_pow_eq_sum_eigenvalues_pow 2]
    simp
  have htr : M.trace = ∑ j : Fin d, hM.eigenvalues j := by
    simpa using hM.trace_pow_eq_sum_eigenvalues_pow 1
  have hdet_eq : (1 + δ • M).det = ∏ j : Fin d, (1 + δ * hM.eigenvalues j) := by
    simpa [sub_neg_eq_add, neg_smul] using hM.det_one_sub_smul (-δ)
  have hterm_ge (j : Fin d) : -(1 / 2 : ℝ) ≤ δ * hM.eigenvalues j := by
    have heig : |hM.eigenvalues j| ≤ ‖M‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg M)).mp <| by
      rw [sq_abs, ← hsum_sq]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact (abs_le.mp <| by
      rw [abs_mul, abs_of_nonneg hδ]
      exact (mul_le_mul_of_nonneg_left heig hδ).trans hδM).1
  have hfac_pos (j : Fin d) : 0 < 1 + δ * hM.eigenvalues j := by linarith [hterm_ge j]
  refine ⟨by rw [hdet_eq]; exact Finset.prod_pos fun j _ ↦ hfac_pos j, ?_⟩
  rw [hdet_eq, Real.log_prod fun j _ ↦ (hfac_pos j).ne', htr, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  calc |∑ j : Fin d, (Real.log (1 + δ * hM.eigenvalues j) - δ * hM.eigenvalues j)|
      ≤ ∑ j : Fin d, |Real.log (1 + δ * hM.eigenvalues j) - δ * hM.eigenvalues j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d, 2 * (δ * hM.eigenvalues j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ abs_log_one_add_sub_le (hterm_ge j)
    _ = 2 * δ ^ 2 * ‖M‖ ^ 2 := by
        rw [← hsum_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

end ElementaryHelpers

/-! ### 2. Exact trace formula and time derivative along the probability flow -/

section TraceFlowDerivative

private lemma trace_tildeJ_eq_exact {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (y : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ r y) =
      -(d : ℝ) / (r * (1 - r)) +
        r⁻¹ ^ 2 * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y) -
        (1 - r) ^ 2 * ‖u0Expr P₀ r y‖ ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hs1r : 0 < √(1 - r) := Real.sqrt_pos.mpr h1r
  have : IsProbabilityMeasure (posterior P₀ r y) := isProbabilityMeasure_posterior P₀ hr y
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  set μ : EuclideanSpace ℝ (Fin d) := ∫ y₀, (y - √(1 - r) • y₀) ∂(posterior P₀ r y)
  have hres (x₀ : EuclideanSpace ℝ (Fin d)) :
      ‖y - √(1 - r) • x₀‖ ^ 2 = (1 - r) * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 := by
    rw [show y - √(1 - r) • x₀ = √(1 - r) • ((√(1 - r))⁻¹ • y - x₀) by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hs1r.ne', one_smul],
      norm_smul, Real.norm_of_nonneg hs1r.le, mul_pow, Real.sq_sqrt h1r.le]
  have hint_V := integrable_V_posterior P₀ hr.1 y
  have hint_V2 : Integrable (fun x₀ ↦ ‖y - √(1 - r) • x₀‖ ^ 2) (posterior P₀ r y) :=
    integrable_posterior_of_y_poly P₀ hr y (by fun_prop) (C := 1 - r) (m := 2) fun x₀ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), hres x₀]
      nlinarith [sq_nonneg ‖(√(1 - r))⁻¹ • y - x₀‖]
  have hint_bi (i : Fin d) : Integrable (fun x₀ ↦ ⟪b i, y - √(1 - r) • x₀ - μ⟫ *
      ⟪b i, y - √(1 - r) • x₀ - μ⟫) (posterior P₀ r y) := by
    refine (integrable_posterior_of_y_poly P₀ hr y
      (ψ := fun x₀ ↦ ‖y - √(1 - r) • x₀ - μ‖ ^ 2) (by fun_prop)
      (C := 2 * (1 - r) + 2 * ‖μ‖ ^ 2) (m := 2) fun x₀ ↦ ?_).mono'
      (by fun_prop : Continuous fun x₀ ↦ ⟪b i, y - √(1 - r) • x₀ - μ⟫ *
        ⟪b i, y - √(1 - r) • x₀ - μ⟫).aestronglyMeasurable
      (ae_of_all _ fun x₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := abs_real_inner_le_norm (b i) (y - √(1 - r) • x₀ - μ)
        rw [b.orthonormal.1 i, one_mul] at h1
        rw [sq]; exact mul_le_mul h1 h1 (abs_nonneg _) (norm_nonneg _))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri := norm_sub_le (y - √(1 - r) • x₀) μ
    have hsq : ‖y - √(1 - r) • x₀ - μ‖ ^ 2 ≤ 2 * ‖y - √(1 - r) • x₀‖ ^ 2 + 2 * ‖μ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖y - √(1 - r) • x₀‖ - ‖μ‖), norm_nonneg (y - √(1 - r) • x₀ - μ)]
    rw [hres x₀] at hsq; nlinarith [sq_nonneg ‖(√(1 - r))⁻¹ • y - x₀‖, sq_nonneg ‖μ‖]
  have htr_jac : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJacobian P₀ r y) =
      -(d : ℝ) / r + r⁻¹ ^ 2 *
        ((∫ x₀, ‖y - √(1 - r) • x₀‖ ^ 2 ∂(posterior P₀ r y)) - ‖μ‖ ^ 2) := by
    rw [LinearMap.trace_eq_sum_inner _ b]; simp only [ContinuousLinearMap.coe_coe]
    simp_rw [tildeJacobian_eq_covariance P₀ hr y (b _) (b _),
      show ∀ i, ⟪b i, b i⟫ = 1 from fun i ↦ by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow],
      mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hμ_eq : (∫ y₀, (y - √(1 - r) • y₀) ∂(posterior P₀ r y)) = μ := rfl
    simp_rw [hμ_eq]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_bi i]
    simp_rw [show ∀ x₀, ∑ i : Fin d, ⟪b i, y - √(1 - r) • x₀ - μ⟫ *
        ⟪b i, y - √(1 - r) • x₀ - μ⟫ = ‖(y - √(1 - r) • x₀) - μ‖ ^ 2 from fun x₀ ↦ by
      have h := b.sum_sq_norm_inner_right (y - √(1 - r) • x₀ - μ)
      simp only [Real.norm_eq_abs, sq_abs] at h
      simpa only [sq] using h]
    have hexp : ∫ x₀, ‖(y - √(1 - r) • x₀) - μ‖ ^ 2 ∂(posterior P₀ r y) =
        (∫ x₀, ‖y - √(1 - r) • x₀‖ ^ 2 ∂(posterior P₀ r y)) - ‖μ‖ ^ 2 := by
      have hint_in : Integrable (fun x₀ ↦ 2 * ⟪y - √(1 - r) • x₀, μ⟫) (posterior P₀ r y) := by
        simpa only [real_inner_comm _ μ] using (hint_V.const_inner (𝕜 := ℝ) μ).const_mul (2 : ℝ)
      have hint_sub : Integrable
          (fun x₀ ↦ ‖y - √(1 - r) • x₀‖ ^ 2 - 2 * ⟪y - √(1 - r) • x₀, μ⟫) (posterior P₀ r y) :=
        hint_V2.sub hint_in
      rw [show (fun x₀ ↦ ‖(y - √(1 - r) • x₀) - μ‖ ^ 2) = fun x₀ ↦
          (‖y - √(1 - r) • x₀‖ ^ 2 - 2 * ⟪y - √(1 - r) • x₀, μ⟫) + ‖μ‖ ^ 2 from
            funext fun _ ↦ norm_sub_sq_real _ _,
        integral_add hint_sub (integrable_const _), integral_sub hint_V2 hint_in,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      have hinner : ∫ x₀, ⟪y - √(1 - r) • x₀, μ⟫ ∂(posterior P₀ r y) = ‖μ‖ ^ 2 := by
        rw [show (fun x₀ ↦ ⟪y - √(1 - r) • x₀, μ⟫) = fun x₀ ↦ ⟪μ, y - √(1 - r) • x₀⟫ from
          funext fun _ ↦ real_inner_comm _ _, integral_inner (𝕜 := ℝ) hint_V μ,
          real_inner_self_eq_norm_sq]
      rw [hinner]; ring
    rw [hexp]; ring
  have hμ_sq : r⁻¹ ^ 2 * ‖μ‖ ^ 2 = (1 - r) ^ 3 * ‖u0Expr P₀ r y‖ ^ 2 := by
    have hns : ‖tildeScore P₀ r y‖ ^ 2 = r⁻¹ ^ 2 * ‖μ‖ ^ 2 := by
      rw [tildeScore_eq_tweedie P₀ hr y, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr hr.1), mul_pow]
    have hu0 : ‖tildeScore P₀ r y‖ ^ 2 = (1 - r) ^ 3 * ‖u0Expr P₀ r y‖ ^ 2 := by
      rw [u0Expr_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1r.le _), mul_pow,
        ← Real.rpow_natCast ((1 - r) ^ _), ← Real.rpow_mul h1r.le,
        show -(3 : ℝ) / 2 * (2 : ℕ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1r.le,
        Real.rpow_natCast]
      field_simp [(pow_pos h1r 3).ne']
    linarith
  have hscale : ∫ x₀, ‖y - √(1 - r) • x₀‖ ^ 2 ∂(posterior P₀ r y) =
      (1 - r) * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x₀ ↦ hres x₀)
  rw [tildeJ_def, show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((1 - r)⁻¹ • tildeJacobian P₀ r y : _ →ₗ[ℝ] _) = (1 - r)⁻¹ *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJacobian P₀ r y) from map_smul _ _ _,
    htr_jac, mul_sub, hscale, hμ_sq]
  field_simp [hr.1.ne', h1r.ne']; ring

private lemma hasDerivAt_postNormSqFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s ↦ ∫ x₀, ‖(√(1 - s))⁻¹ • probFlow P₀ τ₀ s x - x₀‖ ^ 2
        ∂(posterior P₀ s (probFlow P₀ τ₀ s x)))
      (∫ x₀, (-⟪(√(1 - r))⁻¹ • probFlow P₀ τ₀ r x - x₀,
          u0Expr P₀ r (probFlow P₀ τ₀ r x)⟫ +
        (f1Expr r (probFlow P₀ τ₀ r x) (u0Expr P₀ r (probFlow P₀ τ₀ r x)) x₀ -
          g1Expr P₀ r (probFlow P₀ τ₀ r x)) *
          ‖(√(1 - r))⁻¹ • probFlow P₀ τ₀ r x - x₀‖ ^ 2)
        ∂(posterior P₀ r (probFlow P₀ τ₀ r x))) r := by
  let xStar := fun s ↦ probFlow P₀ τ₀ s x
  let yStar := fun s ↦ (√(1 - s))⁻¹ • xStar s
  let u0 := fun s ↦ u0Expr P₀ s (xStar s)
  have hd := hasDerivAt_posterior_probFlow P₀ hτ₀ hr x
    (φ := fun s x₀ ↦ ‖yStar s - x₀‖ ^ 2) (φ' := fun s x₀ ↦ -⟪yStar s - x₀, u0 s⟫)
    (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop)
    (fun s hs x₀ ↦ by
      have hy := (hasDerivAt_probFlow_div_sqrt_u0 P₀ hτ₀ hs x).sub_const x₀
      refine ((hy.inner ℝ hy).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq])).congr_deriv ?_
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_comm (u0 s)]; ring)
    (fun _ _ _ _ _ ↦ ⟨1, 2, fun s _ x₀ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]; linarith [sq_nonneg ‖yStar s - x₀‖]⟩)
    (fun a b ha _ hb ↦ by
      obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_u0Flow P₀ hτ₀ x).mono fun _ h ↦
          ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩)
      exact ⟨max Cu 0, 1, fun s hs x₀ ↦ by
        rw [Real.norm_eq_abs, abs_neg, pow_one]
        calc |⟪yStar s - x₀, u0 s⟫| ≤ ‖yStar s - x₀‖ * ‖u0 s‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖yStar s - x₀‖ * max Cu 0 :=
              mul_le_mul_of_nonneg_left ((hCu s hs).trans (le_max_left _ _)) (norm_nonneg _)
          _ ≤ max Cu 0 * (1 + ‖yStar s - x₀‖) := by nlinarith [le_max_right Cu 0]⟩)
  simpa only [smul_eq_mul] using hd

/-- Exact formula for the time derivative of `LinearMap.trace (tildeJ P₀ s (probFlow P₀ τ₀ s x))`
evaluated at `(r, y)`. -/
def traceTildeJDeriv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ) * (1 - 2 * r) / (r * (1 - r)) ^ 2 -
    2 * r⁻¹ ^ 3 * (∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y)) +
    r⁻¹ ^ 2 * (∫ x₀, (-⟪(√(1 - r))⁻¹ • y - x₀, u0Expr P₀ r y⟫ +
      (f1Expr r y (u0Expr P₀ r y) x₀ - g1Expr P₀ r y) *
        ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2) ∂(posterior P₀ r y)) +
    2 * (1 - r) * ‖u0Expr P₀ r y‖ ^ 2 -
    2 * (1 - r) ^ 2 * ⟪u0Expr P₀ r y, u1Expr P₀ r y⟫

/-- Time derivative of the trace of `tildeJ` along the probability flow `probFlow P₀ τ₀`. -/
lemma hasDerivAt_trace_tildeJ_flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (tildeJ P₀ s (probFlow P₀ τ₀ s x)))
      (traceTildeJDeriv P₀ r (probFlow P₀ τ₀ r x)) r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hd1 : HasDerivAt (fun s : ℝ ↦ -(d : ℝ) / (s * (1 - s)))
      ((d : ℝ) * (1 - 2 * r) / (r * (1 - r)) ^ 2) r := by
    have hp : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * r) r :=
      (((hasDerivAt_id' r).mul ((hasDerivAt_id' r).const_sub 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine ((hp.inv (mul_ne_zero hr.1.ne' h1r.ne')).const_mul (-(d : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [div_eq_mul_inv]; rfl)
      |>.congr_deriv ?_
    field_simp [hr.1.ne', h1r.ne']
  have hc2 : HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ 2) (-2 * r⁻¹ ^ 3) r := by
    refine ((hasDerivAt_inv hr.1.ne').pow 2).congr_deriv ?_; rw [pow_one, ← inv_pow]; ring
  have hc3 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - r)) r := by
    refine (((hasDerivAt_id' r).const_sub 1).pow 2).congr_deriv ?_; ring
  have hu0_sq : HasDerivAt (fun s ↦ ‖u0Expr P₀ s (probFlow P₀ τ₀ s x)‖ ^ 2)
      (2 * ⟪u0Expr P₀ r (probFlow P₀ τ₀ r x), u1Expr P₀ r (probFlow P₀ τ₀ r x)⟫) r := by
    have hu := hasDerivAt_u0Flow P₀ hτ₀ hr x
    refine ((hu.inner ℝ hu).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq])).congr_deriv ?_
    rw [real_inner_comm (u1Expr _ _ _)]; ring
  have hev : (fun s ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (tildeJ P₀ s (probFlow P₀ τ₀ s x))) =ᶠ[𝓝 r]
      fun s ↦ -(d : ℝ) / (s * (1 - s)) +
        s⁻¹ ^ 2 * (∫ x₀, ‖(√(1 - s))⁻¹ • probFlow P₀ τ₀ s x - x₀‖ ^ 2
          ∂(posterior P₀ s (probFlow P₀ τ₀ s x))) -
        (1 - s) ^ 2 * ‖u0Expr P₀ s (probFlow P₀ τ₀ s x)‖ ^ 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ trace_tildeJ_eq_exact P₀ hs _
  refine (((hd1.add (hc2.mul (hasDerivAt_postNormSqFlow P₀ hτ₀ hr x))).sub
    (hc3.mul hu0_sq)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [traceTildeJDeriv]; ring

private lemma post_res_norm_pow_le {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {c θ r : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hr : r ∈ Set.Ioo 0 1) (hr_lb : (T : ℝ) ^ (-c) ≤ r) {y : EuclideanSpace ℝ (Fin d)}
    (hy : -Real.log (tildeDensity P₀ r y) ≤ θ * d * Real.log T) (m : ℕ) :
    ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ m ∂(posterior P₀ r y) ≤
      ((2 * c + 6) ^ ((m : ℝ) / 2) + (1 + (Nat.factorial m : ℝ)) * 8 ^ ((m : ℝ) / 2)) *
        (θ * d * Real.log T * r / (1 - r)) ^ ((m : ℝ) / 2) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hs1r : 0 < √(1 - r) := Real.sqrt_pos.mpr h1r
  have hlogT : 0 < Real.log T := by linarith [log_ge_half hT]
  have hA_nn : 0 ≤ θ * d * Real.log T * r := by have := hr.1; positivity
  have hsc : ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ m ∂(posterior P₀ r y) =
      (1 - r) ^ (-((m : ℝ) / 2)) * ∫ x₀, ‖y - √(1 - r) • x₀‖ ^ m ∂(posterior P₀ r y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    dsimp only
    rw [show (√(1 - r))⁻¹ • y - x₀ = (√(1 - r))⁻¹ • (y - √(1 - r) • x₀) by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs1r.ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs1r).le, mul_pow,
      Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul h1r.le,
      ← Real.rpow_natCast ((1 - r) ^ _), ← Real.rpow_mul h1r.le]
    congr 2; ring
  rw [hsc]
  have hmom := posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT hc hθ hr hr_lb hy m
  calc (1 - r) ^ (-((m : ℝ) / 2)) * ∫ x₀, ‖y - √(1 - r) • x₀‖ ^ m ∂(posterior P₀ r y)
      ≤ (1 - r) ^ (-((m : ℝ) / 2)) *
          (((2 * c + 6) ^ ((m : ℝ) / 2) + (1 + (Nat.factorial m : ℝ)) * 8 ^ ((m : ℝ) / 2)) *
            (θ * d * r * Real.log T) ^ ((m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hmom (Real.rpow_nonneg h1r.le _)
    _ = ((2 * c + 6) ^ ((m : ℝ) / 2) + (1 + (Nat.factorial m : ℝ)) * 8 ^ ((m : ℝ) / 2)) *
          (θ * d * Real.log T * r / (1 - r)) ^ ((m : ℝ) / 2) := by
        rw [Real.div_rpow hA_nn h1r.le, Real.rpow_neg h1r.le,
          show θ * d * r * Real.log T = θ * d * Real.log T * r by ring]
        ring

private lemma rpow_u0_res_identity {A r : ℝ} (hA : 0 < A) (hr : r ∈ Set.Ioo 0 1) :
    √(A / r) * (1 - r) ^ (-(3 : ℝ) / 2) * √(A * r / (1 - r)) = A / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow hA.le hr.1.le,
    Real.div_rpow (mul_pos hA hr.1).le h1r.le, Real.mul_rpow hA.le hr.1.le]
  have hA1 : A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) = A := by rw [← Real.rpow_add hA]; norm_num
  have h1r2 : (1 - r) ^ (-(3 : ℝ) / 2) / (1 - r) ^ (1 / 2 : ℝ) = ((1 - r) ^ 2)⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg h1r.le, ← Real.rpow_add h1r,
      show -(3 : ℝ) / 2 + -(1 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1r.le,
      Real.rpow_natCast]
  calc A ^ (1 / 2 : ℝ) / r ^ (1 / 2 : ℝ) * (1 - r) ^ (-(3 : ℝ) / 2) *
        (A ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) / (1 - r) ^ (1 / 2 : ℝ))
      = (A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)) *
          ((1 - r) ^ (-(3 : ℝ) / 2) / (1 - r) ^ (1 / 2 : ℝ)) *
          (r ^ (1 / 2 : ℝ) / r ^ (1 / 2 : ℝ)) := by ring
    _ = A / (1 - r) ^ 2 := by
        rw [hA1, h1r2, div_self (Real.rpow_pos_of_pos hr.1 _).ne', mul_one, div_eq_mul_inv]

private lemma abs_g1Expr_le_of_bounds {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {r A Cs C1 C2 : ℝ} (hr : r ∈ Set.Ioo 0 1) (hA : 0 < A)
    (hCs : 0 < Cs) (hC1 : 0 < C1) (hC2 : 0 < C2) {y : EuclideanSpace ℝ (Fin d)}
    (hu0 : ‖u0Expr P₀ r y‖ ≤ Cs * (1 - r) ^ (-(3 : ℝ) / 2) * √(A / r))
    (hM1 : ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ∂(posterior P₀ r y) ≤ C1 * √(A * r / (1 - r)))
    (hM2 : ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y) ≤ C2 * (A * r / (1 - r))) :
    |g1Expr P₀ r y| ≤ ((1 / 2) * C2 + (1 / 2) * Cs * C1) * (A / (r * (1 - r))) := by
  have hr0 : 0 < r := hr.1; have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hi (m : ℕ) : Integrable (fun x₀ ↦ ‖(√(1 - r))⁻¹ • y - x₀‖ ^ m) (posterior P₀ r y) :=
    integrable_posterior_of_y_poly P₀ hr y (by fun_prop) (C := 1) (m := m) fun x₀ ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), one_mul]; linarith
  have hi1 : Integrable (fun x₀ ↦ ‖(√(1 - r))⁻¹ • y - x₀‖) (posterior P₀ r y) := by
    simpa [pow_one] using hi 1
  have hmono : |g1Expr P₀ r y| ≤ (1 / 2) * (r⁻¹ ^ 2 *
      ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y) +
      ((1 - r) / r) * (‖u0Expr P₀ r y‖ *
        ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ∂(posterior P₀ r y))) := by
    rw [g1Expr_def]
    have ht1i : Integrable (fun x₀ ↦ r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2)
        (posterior P₀ r y) := (hi 2).const_mul _
    have ht2i : Integrable (fun x₀ ↦ (1 - r) / r * (‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖))
        (posterior P₀ r y) := (hi1.const_mul _).const_mul _
    have hdom : Integrable (fun x₀ ↦ (1 / 2 : ℝ) * (r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 +
        (1 - r) / r * (‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖))) (posterior P₀ r y) :=
      (ht1i.add ht2i).const_mul _
    have hle := abs_integral_le_integral_abs.trans (integral_mono
      (integrable_posterior_of_y_poly P₀ hr y
        (continuous_abs.comp (continuous_f1Expr_x₀ r y (u0Expr P₀ r y)))
        (C := (1 / 2) * (r⁻¹ ^ 2 + max ‖u0Expr P₀ r y‖ 0 / r)) (m := 2) fun x₀ ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact abs_f1Expr_le hr.1 hr.2 ⟨le_rfl, le_rfl⟩ le_rfl x₀) hdom fun x₀ ↦ by
        rw [f1Expr_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_of_nonneg (by positivity)])
          (by rw [abs_mul, abs_of_pos (div_pos h1r hr0)]
              exact mul_le_mul_of_nonneg_left
                ((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)) (by positivity))))
          (by norm_num))
    rw [integral_const_mul, integral_add ht1i ht2i, integral_const_mul, integral_const_mul,
      integral_const_mul] at hle
    exact hle
  have ht1 : r⁻¹ ^ 2 * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y) ≤
      C2 * (A / (r * (1 - r))) := by
    calc r⁻¹ ^ 2 * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y)
        ≤ r⁻¹ ^ 2 * (C2 * (A * r / (1 - r))) := mul_le_mul_of_nonneg_left hM2 (by positivity)
      _ = C2 * (A / (r * (1 - r))) := by field_simp [hr0.ne', h1r.ne']
  have ht2 : (1 - r) / r * (‖u0Expr P₀ r y‖ *
      ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ∂(posterior P₀ r y)) ≤ Cs * C1 * (A / (r * (1 - r))) := by
    calc (1 - r) / r * (‖u0Expr P₀ r y‖ * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ∂(posterior P₀ r y))
        ≤ (1 - r) / r * ((Cs * (1 - r) ^ (-(3 : ℝ) / 2) * √(A / r)) *
            (C1 * √(A * r / (1 - r)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hu0 hM1 (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity))
            (by positivity)
      _ = Cs * C1 * ((1 - r) / r *
            (√(A / r) * (1 - r) ^ (-(3 : ℝ) / 2) * √(A * r / (1 - r)))) := by ring
      _ = Cs * C1 * (A / (r * (1 - r))) := by
          rw [rpow_u0_res_identity hA hr]; field_simp [hr0.ne', h1r.ne']
  linarith

private lemma abs_postNormSq_deriv_term_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {r A Cs C1 C2 C3 C4 : ℝ} (hr : r ∈ Set.Ioo 0 1) (hA : 1 / 2 ≤ A)
    (hCs : 0 < Cs) (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 < C3) (hC4 : 0 < C4)
    {y : EuclideanSpace ℝ (Fin d)}
    (hu0 : ‖u0Expr P₀ r y‖ ≤ Cs * (1 - r) ^ (-(3 : ℝ) / 2) * √(A / r))
    (hM1 : ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ∂(posterior P₀ r y) ≤ C1 * √(A * r / (1 - r)))
    (hM2 : ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y) ≤ C2 * (A * r / (1 - r)))
    (hM3 : ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 3 ∂(posterior P₀ r y) ≤
      C3 * (A * r / (1 - r)) ^ ((3 : ℝ) / 2))
    (hM4 : ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 4 ∂(posterior P₀ r y) ≤ C4 * (A * r / (1 - r)) ^ 2) :
    |r⁻¹ ^ 2 * ∫ x₀, (-⟪(√(1 - r))⁻¹ • y - x₀, u0Expr P₀ r y⟫ +
      (f1Expr r y (u0Expr P₀ r y) x₀ - g1Expr P₀ r y) *
        ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2) ∂(posterior P₀ r y)| ≤
      (2 * Cs * C1 + (1 / 2) * C4 + (1 / 2) * Cs * C3 +
        ((1 / 2) * C2 + (1 / 2) * Cs * C1) * C2) * (A / (r * (1 - r))) ^ 2 := by
  have hr0 : 0 < r := hr.1; have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hA_pos : 0 < A := by linarith
  have hA2 : A ≤ 2 * A ^ 2 := by nlinarith
  set B : ℝ := A / (r * (1 - r))
  have hg1 := abs_g1Expr_le_of_bounds P₀ hr hA_pos hCs hC1 hC2 hu0 hM1 hM2
  have hi (m : ℕ) : Integrable (fun x₀ ↦ ‖(√(1 - r))⁻¹ • y - x₀‖ ^ m) (posterior P₀ r y) :=
    integrable_posterior_of_y_poly P₀ hr y (by fun_prop) (C := 1) (m := m) fun x₀ ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), one_mul]; linarith
  have hi1 : Integrable (fun x₀ ↦ ‖(√(1 - r))⁻¹ • y - x₀‖) (posterior P₀ r y) := by
    simpa [pow_one] using hi 1
  have hpt (x₀ : EuclideanSpace ℝ (Fin d)) :
      |-⟪(√(1 - r))⁻¹ • y - x₀, u0Expr P₀ r y⟫ +
        (f1Expr r y (u0Expr P₀ r y) x₀ - g1Expr P₀ r y) * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2| ≤
      ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖ +
        ((1 / 2) * r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 4 +
         (1 / 2) * ((1 - r) / r) * ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 3 +
         |g1Expr P₀ r y| * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2) := by
    have h1 : |-⟪(√(1 - r))⁻¹ • y - x₀, u0Expr P₀ r y⟫| ≤
        ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖ := by
      rw [abs_neg]; exact (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)
    have h2 : |f1Expr r y (u0Expr P₀ r y) x₀| ≤
        (1 / 2) * r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 +
        (1 / 2) * ((1 - r) / r) * ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖ := by
      rw [f1Expr_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h12 : |r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 +
          (1 - r) / r * ⟪(√(1 - r))⁻¹ • y - x₀, u0Expr P₀ r y⟫| ≤
          r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 +
          (1 - r) / r * (‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖) :=
        (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (by positivity)])
          (by rw [abs_mul, abs_of_pos (div_pos h1r hr0)]
              exact mul_le_mul_of_nonneg_left
                ((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)) (by positivity)))
      linarith
    have h3 : |(f1Expr r y (u0Expr P₀ r y) x₀ - g1Expr P₀ r y) *
          ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2| ≤
        (1 / 2) * r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 4 +
        (1 / 2) * ((1 - r) / r) * ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 3 +
        |g1Expr P₀ r y| * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(√(1 - r))⁻¹ • y - x₀‖)]
      nlinarith [abs_sub (f1Expr r y (u0Expr P₀ r y) x₀) (g1Expr P₀ r y),
        sq_nonneg ‖(√(1 - r))⁻¹ • y - x₀‖, norm_nonneg ((√(1 - r))⁻¹ • y - x₀)]
    exact (abs_add_le _ _).trans (add_le_add h1 h3)
  have h1i : Integrable (fun x₀ ↦ ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖)
      (posterior P₀ r y) := hi1.const_mul _
  have h4i : Integrable (fun x₀ ↦ (1 / 2) * r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 4)
      (posterior P₀ r y) := (hi 4).const_mul _
  have h3i : Integrable (fun x₀ ↦ (1 / 2) * ((1 - r) / r) * ‖u0Expr P₀ r y‖ *
      ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 3) (posterior P₀ r y) := (hi 3).const_mul _
  have h2i : Integrable (fun x₀ ↦ |g1Expr P₀ r y| * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2)
      (posterior P₀ r y) := (hi 2).const_mul _
  have h43i : Integrable (fun x₀ ↦ (1 / 2) * r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 4 +
      (1 / 2) * ((1 - r) / r) * ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 3)
      (posterior P₀ r y) := h4i.add h3i
  have h432i : Integrable (fun x₀ ↦ (1 / 2) * r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 4 +
      (1 / 2) * ((1 - r) / r) * ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 3 +
      |g1Expr P₀ r y| * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2) (posterior P₀ r y) := h43i.add h2i
  have hdom : Integrable (fun x₀ ↦ ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖ +
      ((1 / 2) * r⁻¹ ^ 2 * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 4 +
       (1 / 2) * ((1 - r) / r) * ‖u0Expr P₀ r y‖ * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 3 +
       |g1Expr P₀ r y| * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2)) (posterior P₀ r y) :=
    h1i.add h432i
  have hlhs : Integrable (fun x₀ ↦ |-⟪(√(1 - r))⁻¹ • y - x₀, u0Expr P₀ r y⟫ +
      (f1Expr r y (u0Expr P₀ r y) x₀ - g1Expr P₀ r y) * ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2|)
      (posterior P₀ r y) :=
    hdom.mono' (continuous_abs.comp ((by fun_prop : Continuous fun x₀ ↦
      -⟪(√(1 - r))⁻¹ • y - x₀, u0Expr P₀ r y⟫).add
        (((continuous_f1Expr_x₀ r y (u0Expr P₀ r y)).sub continuous_const).mul
          (by fun_prop)))).aestronglyMeasurable
      (ae_of_all _ fun x₀ ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt x₀)
  have hmono := abs_integral_le_integral_abs.trans (integral_mono hlhs hdom hpt)
  rw [integral_add h1i h432i, integral_add h43i h2i, integral_add h4i h3i,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hP1 : r⁻¹ ^ 2 * (‖u0Expr P₀ r y‖ * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ∂(posterior P₀ r y)) ≤
      2 * Cs * C1 * B ^ 2 := by
    calc r⁻¹ ^ 2 * (‖u0Expr P₀ r y‖ * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ∂(posterior P₀ r y))
        ≤ r⁻¹ ^ 2 * ((Cs * (1 - r) ^ (-(3 : ℝ) / 2) * √(A / r)) *
            (C1 * √(A * r / (1 - r)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hu0 hM1 (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity))
            (by positivity)
      _ = Cs * C1 * (r⁻¹ ^ 2 * (√(A / r) * (1 - r) ^ (-(3 : ℝ) / 2) *
            √(A * r / (1 - r)))) := by ring
      _ = Cs * C1 * (A / (r ^ 2 * (1 - r) ^ 2)) := by
          rw [rpow_u0_res_identity hA_pos hr]; field_simp [hr0.ne', h1r.ne']
      _ ≤ Cs * C1 * (2 * A ^ 2 / (r ^ 2 * (1 - r) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA2 (by positivity))
            (by positivity)
      _ = 2 * Cs * C1 * B ^ 2 := by dsimp only [B]; rw [div_pow, mul_pow]; ring
  have hP4 : r⁻¹ ^ 2 * ((1 / 2) * r⁻¹ ^ 2 *
      ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 4 ∂(posterior P₀ r y)) ≤ (1 / 2) * C4 * B ^ 2 := by
    calc r⁻¹ ^ 2 * ((1 / 2) * r⁻¹ ^ 2 * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 4 ∂(posterior P₀ r y))
        ≤ r⁻¹ ^ 2 * ((1 / 2) * r⁻¹ ^ 2 * (C4 * (A * r / (1 - r)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM4 (by positivity))
            (by positivity)
      _ = (1 / 2) * C4 * B ^ 2 := by dsimp only [B]; field_simp [hr0.ne', h1r.ne']
  have hP3 : r⁻¹ ^ 2 * ((1 / 2) * ((1 - r) / r) * ‖u0Expr P₀ r y‖ *
      ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 3 ∂(posterior P₀ r y)) ≤ (1 / 2) * Cs * C3 * B ^ 2 := by
    have h32 : (A * r / (1 - r)) ^ ((3 : ℝ) / 2) = (A * r / (1 - r)) * √(A * r / (1 - r)) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one]
    calc r⁻¹ ^ 2 * ((1 / 2) * ((1 - r) / r) * ‖u0Expr P₀ r y‖ *
          ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 3 ∂(posterior P₀ r y))
        ≤ r⁻¹ ^ 2 * ((1 / 2) * ((1 - r) / r) * (Cs * (1 - r) ^ (-(3 : ℝ) / 2) * √(A / r)) *
            (C3 * ((A * r / (1 - r)) * √(A * r / (1 - r))))) := by
          rw [← h32]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hu0 (by positivity))
              hM3 (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) (by positivity))
            (by positivity)
      _ = (1 / 2) * Cs * C3 * (r⁻¹ ^ 2 * ((1 - r) / r) * (A * r / (1 - r)) *
            (√(A / r) * (1 - r) ^ (-(3 : ℝ) / 2) * √(A * r / (1 - r)))) := by ring
      _ = (1 / 2) * Cs * C3 * B ^ 2 := by
          rw [rpow_u0_res_identity hA_pos hr]; dsimp only [B]
          field_simp [hr0.ne', h1r.ne']
  have hP2 : r⁻¹ ^ 2 * (|g1Expr P₀ r y| *
      ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y)) ≤
      ((1 / 2) * C2 + (1 / 2) * Cs * C1) * C2 * B ^ 2 := by
    calc r⁻¹ ^ 2 * (|g1Expr P₀ r y| * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y))
        ≤ r⁻¹ ^ 2 * ((((1 / 2) * C2 + (1 / 2) * Cs * C1) * B) * (C2 * (A * r / (1 - r)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hg1 hM2 (integral_nonneg fun _ ↦ sq_nonneg _)
            (by positivity)) (by positivity)
      _ = ((1 / 2) * C2 + (1 / 2) * Cs * C1) * C2 * B ^ 2 := by
          dsimp only [B]; field_simp [hr0.ne', h1r.ne']
  rw [abs_mul, abs_of_pos (by positivity : 0 < r⁻¹ ^ 2)]
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ r⁻¹ ^ 2)
  linarith

/-- Pointwise bound on `|traceTildeJDeriv P₀ r y|` on high-density points. -/
lemma abs_traceTildeJDeriv_le {c : ℝ} (hc : 0 ≤ c) :
    ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {θ r : ℝ},
      1 ≤ d → 2 ≤ T → 1 ≤ θ → r ∈ Set.Ioo 0 1 → (T : ℝ) ^ (-c) ≤ r →
      ∀ {y : EuclideanSpace ℝ (Fin d)},
      -Real.log (tildeDensity P₀ r y) ≤ θ * d * Real.log T →
      |traceTildeJDeriv P₀ r y| ≤ C * (θ * d * Real.log T / (r * (1 - r))) ^ 2 := by
  obtain ⟨Cu1, hCu1_pos, hu1_bd⟩ := norm_u1Expr_le_of_neg_log_density hc
  let Cm : ℕ → ℝ := fun m ↦
    (2 * c + 6) ^ ((m : ℝ) / 2) + (1 + (Nat.factorial m : ℝ)) * 8 ^ ((m : ℝ) / 2)
  let Cs : ℝ := √(2 * c + 6) + 2 * √8
  have hCm_pos (m : ℕ) : 0 < Cm m := by dsimp only [Cm]; positivity
  have hCs_pos : 0 < Cs := by dsimp only [Cs]; positivity
  let Ctot : ℝ := 4 + 4 * Cm 2 + (2 * Cs * Cm 1 + (1 / 2) * Cm 4 + (1 / 2) * Cs * Cm 3 +
    ((1 / 2) * Cm 2 + (1 / 2) * Cs * Cm 1) * Cm 2) + 4 * Cs ^ 2 + 2 * Cs * Cu1
  refine ⟨Ctot, by
    dsimp only [Ctot]
    have := hCm_pos 1; have := hCm_pos 2; have := hCm_pos 3; have := hCm_pos 4; positivity,
    fun {d T} P₀ _ {θ r} hd hT hθ hr hr_lb {y} hy ↦ ?_⟩
  have hr0 : 0 < r := hr.1; have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogT : 1 / 2 ≤ Real.log T := log_ge_half hT
  set A : ℝ := θ * d * Real.log T
  have hA_ge : 1 / 2 ≤ A := by
    have : 1 ≤ θ * d := by nlinarith
    dsimp only [A]; nlinarith
  have hA_pos : 0 < A := by linarith
  have hA2 : A ≤ 2 * A ^ 2 := by nlinarith
  set B : ℝ := A / (r * (1 - r))
  have hB_pos : 0 < B := by positivity
  have hM (m : ℕ) := post_res_norm_pow_le P₀ hd hT hc hθ hr hr_lb hy m
  have hu0 : ‖u0Expr P₀ r y‖ ≤ Cs * (1 - r) ^ (-(3 : ℝ) / 2) * √(A / r) := by
    rw [u0Expr_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1r.le _)]
    have hsc := norm_tildeScore_le_of_neg_log_density P₀ hd hT hc hθ hr hr_lb hy
    exact (mul_le_mul_of_nonneg_left hsc (Real.rpow_nonneg h1r.le _)).trans_eq (by ring)
  have hu1 : ‖u1Expr P₀ r y‖ ≤ Cu1 * (1 - r)⁻¹ * B ^ ((3 : ℝ) / 2) :=
    hu1_bd P₀ hd hT hθ hr hr_lb hy
  have hT1 : |(d : ℝ) * (1 - 2 * r) / (r * (1 - r)) ^ 2| ≤ 4 * B ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
      abs_of_pos (pow_pos (mul_pos hr0 h1r) 2)]
    have h12r : |1 - 2 * r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hdA : (d : ℝ) ≤ 2 * A := by
      have : 1 ≤ 2 * θ * Real.log T := by nlinarith
      dsimp only [A]; nlinarith
    calc (d : ℝ) * |1 - 2 * r| / (r * (1 - r)) ^ 2
        ≤ (4 * A ^ 2) * 1 / (r * (1 - r)) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul (by nlinarith) h12r (abs_nonneg _) (by positivity)) (by positivity)
      _ = 4 * B ^ 2 := by dsimp only [B]; rw [div_pow]; ring
  have hT2a : |2 * r⁻¹ ^ 3 * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y)| ≤
      4 * Cm 2 * B ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))]
    have hM2 : ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y) ≤
        Cm 2 * (A * r / (1 - r)) := by
      simpa [Cm, A, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] using hM 2
    have hA1r : A * (1 - r) ≤ 2 * A ^ 2 := by nlinarith
    calc 2 * r⁻¹ ^ 3 * ∫ x₀, ‖(√(1 - r))⁻¹ • y - x₀‖ ^ 2 ∂(posterior P₀ r y)
        ≤ 2 * r⁻¹ ^ 3 * (Cm 2 * (A * r / (1 - r))) :=
          mul_le_mul_of_nonneg_left hM2 (by positivity)
      _ = 2 * Cm 2 * (A / (r ^ 2 * (1 - r))) := by field_simp [hr0.ne', h1r.ne']
      _ ≤ 2 * Cm 2 * (2 * A ^ 2 / (r ^ 2 * (1 - r) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by have := hCm_pos 2; positivity)
          rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hr0) h1r)
            (mul_pos (sq_pos_of_pos hr0) (sq_pos_of_pos h1r))]
          exact (mul_le_mul_of_nonneg_right hA1r
            (mul_pos (sq_pos_of_pos hr0) h1r).le).trans_eq' (by ring) |>.trans_eq (by ring)
      _ = 4 * Cm 2 * B ^ 2 := by dsimp only [B]; rw [div_pow, mul_pow]; ring
  have hT2b := abs_postNormSq_deriv_term_le P₀ hr hA_ge hCs_pos (hCm_pos 1) (hCm_pos 2)
    (hCm_pos 3) (hCm_pos 4) hu0
    (by simpa [Cm, A, pow_one, Real.sqrt_eq_rpow] using hM 1)
    (by simpa [Cm, A, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] using hM 2)
    (by simpa [Cm, A] using hM 3)
    (by simpa [Cm, A, show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast] using hM 4)
  have hT3a : |2 * (1 - r) * ‖u0Expr P₀ r y‖ ^ 2| ≤ 4 * Cs ^ 2 * B ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hu0_sq : ‖u0Expr P₀ r y‖ ^ 2 ≤ Cs ^ 2 * (1 - r) ^ (-3 : ℝ) * (A / r) := by
      calc ‖u0Expr P₀ r y‖ ^ 2 ≤ (Cs * (1 - r) ^ (-(3 : ℝ) / 2) * √(A / r)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hu0 2
        _ = Cs ^ 2 * ((1 - r) ^ (-(3 : ℝ) / 2)) ^ 2 * (√(A / r)) ^ 2 := by ring
        _ = Cs ^ 2 * (1 - r) ^ (-3 : ℝ) * (A / r) := by
            rw [Real.sq_sqrt (div_nonneg hA_pos.le hr0.le), ← Real.rpow_natCast ((1 - r) ^ _),
              ← Real.rpow_mul h1r.le]; norm_num
    have hAr : A * r ≤ 2 * A ^ 2 := by nlinarith [hr.2]
    calc 2 * (1 - r) * ‖u0Expr P₀ r y‖ ^ 2
        ≤ 2 * (1 - r) * (Cs ^ 2 * (1 - r) ^ (-3 : ℝ) * (A / r)) :=
          mul_le_mul_of_nonneg_left hu0_sq (by positivity)
      _ = 2 * Cs ^ 2 * (A / (r * (1 - r) ^ 2)) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1r.le, Real.rpow_natCast]
          field_simp [hr0.ne', h1r.ne']
      _ ≤ 2 * Cs ^ 2 * (2 * A ^ 2 / (r ^ 2 * (1 - r) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (mul_pos hr0 (sq_pos_of_pos h1r))
            (mul_pos (sq_pos_of_pos hr0) (sq_pos_of_pos h1r))]
          exact (mul_le_mul_of_nonneg_right hAr
            (mul_pos hr0 (sq_pos_of_pos h1r)).le).trans_eq' (by ring) |>.trans_eq (by ring)
      _ = 4 * Cs ^ 2 * B ^ 2 := by dsimp only [B]; rw [div_pow, mul_pow]; ring
  have hT3b : |2 * (1 - r) ^ 2 * ⟪u0Expr P₀ r y, u1Expr P₀ r y⟫| ≤ 2 * Cs * Cu1 * B ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 - r) ^ 2)]
    have hfac : (1 - r) ^ 2 * (1 - r) ^ (-(3 : ℝ) / 2) * √(A / r) * (1 - r)⁻¹ =
        B ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hA_pos.le hr0.le]
      dsimp only [B]
      rw [Real.div_rpow hA_pos.le (mul_pos hr0 h1r).le, Real.mul_rpow hr0.le h1r.le]
      have h1r_eq : (1 - r) ^ 2 * (1 - r) ^ (-(3 : ℝ) / 2) * (1 - r)⁻¹ =
          ((1 - r) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast (1 - r) 2, ← Real.rpow_neg_one (1 - r),
          ← Real.rpow_add h1r, ← Real.rpow_add h1r, ← Real.rpow_neg h1r.le]
        congr 1; norm_num
      calc (1 - r) ^ 2 * (1 - r) ^ (-(3 : ℝ) / 2) *
            (A ^ (1 / 2 : ℝ) / r ^ (1 / 2 : ℝ)) * (1 - r)⁻¹
          = ((1 - r) ^ 2 * (1 - r) ^ (-(3 : ℝ) / 2) * (1 - r)⁻¹) *
              (A ^ (1 / 2 : ℝ) / r ^ (1 / 2 : ℝ)) := by ring
        _ = A ^ (1 / 2 : ℝ) / (r ^ (1 / 2 : ℝ) * (1 - r) ^ (1 / 2 : ℝ)) := by
            rw [h1r_eq]
            field_simp [(Real.rpow_pos_of_pos hr0 _).ne', (Real.rpow_pos_of_pos h1r _).ne']
    calc 2 * (1 - r) ^ 2 * |⟪u0Expr P₀ r y, u1Expr P₀ r y⟫|
        ≤ 2 * (1 - r) ^ 2 * (Cs * (1 - r) ^ (-(3 : ℝ) / 2) * √(A / r) *
            (Cu1 * (1 - r)⁻¹ * B ^ ((3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul hu0 hu1 (norm_nonneg _) (by positivity))) (by positivity)
      _ = 2 * Cs * Cu1 * (B ^ (1 / 2 : ℝ) * B ^ ((3 : ℝ) / 2)) := by rw [← hfac]; ring
      _ = 2 * Cs * Cu1 * B ^ 2 := by
          rw [← Real.rpow_add hB_pos, show (1 / 2 : ℝ) + (3 : ℝ) / 2 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
  have htri : ∀ a₁ a₂ a₃ a₄ a₅ : ℝ, |a₁ - a₂ + a₃ + a₄ - a₅| ≤
      |a₁| + |a₂| + |a₃| + |a₄| + |a₅| := fun a₁ a₂ a₃ a₄ a₅ ↦ by
    have h1 := abs_sub (a₁ - a₂ + a₃ + a₄) a₅
    have h2 := abs_add_le (a₁ - a₂ + a₃) a₄
    have h3 := abs_add_le (a₁ - a₂) a₃
    have h4 := abs_sub a₁ a₂
    linarith
  rw [traceTildeJDeriv]
  exact (htri _ _ _ _ _).trans (by dsimp only [Ctot]; linarith)

end TraceFlowDerivative

end

end Papers.arxiv_2410_23285
