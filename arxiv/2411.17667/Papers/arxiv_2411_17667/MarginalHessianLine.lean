module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.MarginalLSI

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Marginal Potential, Cumulant Generating Function, and Directional Second Derivative

Formalizes the tilting potential `h(w)` (`eq. 539`), marginal cumulant generating function
(`eq. 544`), log-density identity for `p*(ξ)` on `B`, and directional second derivative of
`log p*(ξ + t u)` at `t = 0` from Section 4.3 of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 507--559).

## Main declarations

- `Papers.«arxiv-2411.17667».marginalTiltPot` and `Papers.«arxiv-2411.17667».marginalCGF`.
- `Papers.«arxiv-2411.17667».log_constrainedMarginalDensity_eq`.
- `Papers.«arxiv-2411.17667».deriv2_log_constrainedMarginalDensity_line`.

## Source correspondence

- Section 4.3 (`lines 509--559`): directional second derivative of `log p*(ξ)`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-! ### 1. Marginal Score, Hessian, and Variance Criterion (Lemma 3, Corollaries 1 & 2) -/

/-- Potential `h(w) = -β ℓ(w) - (ρ/2) ‖X w‖^2 - Z(w)` (`eq. 539`). -/
def marginalTiltPot {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  -β * sqLoss x y c ψ w - (ρ / 2) * ‖dataLinearMap x w‖ ^ 2 - logCouplingNormConst x ρ δ w

theorem marginalTiltPot_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    marginalTiltPot x y c ψ β ρ δ w =
      -β * sqLoss x y c ψ w - (ρ / 2) * ‖dataLinearMap x w‖ ^ 2 -
        logCouplingNormConst x ρ δ w := rfl

/-- Cumulant generating function `log ∫ p(w) exp(h(w) + ρ ⟪ξ, X w⟫) dw` (`eq. 544`). -/
def marginalCGF {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : ℝ :=
  Real.log (∫ w, Real.exp (marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ξ, dataLinearMap x w⟫)
    ∂continuousPriorMeasure K d)

theorem marginalCGF_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    marginalCGF x y c ψ β ρ δ ξ =
      Real.log (∫ w, Real.exp (marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ξ, dataLinearMap x w⟫)
        ∂continuousPriorMeasure K d) := rfl

theorem log_constrainedMarginalDensity_eq {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ constraintSetB x ρ δ) :
    Real.log (constrainedMarginalDensity x y c ψ β ρ δ ξ) =
      -(ρ / 2) * ‖ξ‖ ^ 2 + marginalCGF x y c ψ β ρ δ ξ +
        (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
        Real.log (posteriorNormConst x y c ψ β) := by
  let A := dataLinearMap (K := K) x
  have hZ_pos (w : EuclideanSpace ℝ (Fin K × Fin d)) : 0 < couplingNormConst x ρ δ w :=
    couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1.le w
  have hZ_cont : Continuous (logCouplingNormConst x ρ δ) :=
    (contDiff_logCouplingNormConst hN hK h₁ x hρ hδ0 hδ1.le).continuous
  let g : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
    fun w ↦ marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ξ, A w⟫
  have hg_cont : Continuous g := by
    dsimp only [g, marginalTiltPot, A]
    have h1 : Continuous (fun w ↦ -β * sqLoss x y c ψ w) :=
      continuous_const.mul (continuous_sqLoss x y c hψ)
    have h2 : Continuous (fun w ↦ (ρ / 2) * ‖A w‖ ^ 2) :=
      continuous_const.mul (A.continuous.norm.pow 2)
    have h3 : Continuous (fun w ↦ ρ * ⟪ξ, A w⟫) :=
      continuous_const.mul ((innerSL ℝ ξ).continuous.comp A.continuous)
    exact ((h1.sub h2).sub hZ_cont).add h3
  have hg_int : Integrable (fun w ↦ Real.exp (g w)) (continuousPriorMeasure K d) := by
    have := isProbabilityMeasure_continuousPriorMeasure K d
    obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
      (Real.continuous_exp.comp hg_cont).continuousOn
    refine Integrable.of_mem_Icc (-M) M
      (Real.continuous_exp.comp hg_cont).measurable.aemeasurable ?_
    filter_upwards [ae_mem_productL1Ball_continuousPriorMeasure K d] with w hw
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM w hw)
  have hZξ_pos : 0 < ∫ w, Real.exp (g w) ∂continuousPriorMeasure K d := integral_exp_pos hg_int
  have hm_eq : constrainedMarginalDensity x y c ψ β ρ δ ξ =
      ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) * Real.exp (-(ρ / 2) * ‖ξ‖ ^ 2) /
          posteriorNormConst x y c ψ β) *
        ∫ w, Real.exp (g w) ∂continuousPriorMeasure K d := by
    rw [constrainedMarginalDensity_def, continuousPriorMeasure_def,
      Convex.integral_uniformBodyMeasure_eq, smul_eq_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_indicator (measurableSet_productL1Ball K d)]
    congr 1; ext w
    by_cases hw : w ∈ productL1Ball K d
    · rw [Set.indicator_of_mem hw, posteriorDensity_of_mem x y c ψ β hw,
        constrainedForwardDensity_def, Set.indicator_of_mem hξ,
        forwardGaussianDensity_eq_rpow_exp x hρ w ξ]
      have hnorm : -(ρ / 2) * ‖ξ - A w‖ ^ 2 =
          -(ρ / 2) * ‖ξ‖ ^ 2 + (-(ρ / 2) * ‖A w‖ ^ 2 + ρ * ⟪ξ, A w⟫) := by
        rw [norm_sub_sq_real]; ring
      dsimp only [g, marginalTiltPot, A]
      rw [logCouplingNormConst_def,
        show -β * sqLoss x y c ψ w - (ρ / 2) * ‖A w‖ ^ 2 -
            Real.log (couplingNormConst x ρ δ w) + ρ * ⟪ξ, A w⟫ =
          (-β * sqLoss x y c ψ w - (ρ / 2) * ‖A w‖ ^ 2 + ρ * ⟪ξ, A w⟫) -
            Real.log (couplingNormConst x ρ δ w) by ring,
        Real.exp_sub, Real.exp_log (hZ_pos w)]
      have hexp_l : Real.exp (-β * sqLoss x y c ψ w) *
          Real.exp (-(ρ / 2) * ‖ξ - A w‖ ^ 2) =
          Real.exp (-(ρ / 2) * ‖ξ‖ ^ 2) *
            Real.exp (-β * sqLoss x y c ψ w - (ρ / 2) * ‖A w‖ ^ 2 + ρ * ⟪ξ, A w⟫) := by
        rw [← Real.exp_add, ← Real.exp_add, hnorm]
        congr 1; ring
      have hpow_ne : (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) ≠ 0 := by positivity
      calc (volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β *
              Real.exp (-β * sqLoss x y c ψ w) *
              ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) * Real.exp (-(ρ / 2) * ‖ξ - A w‖ ^ 2) /
                couplingNormConst x ρ δ w)
          = ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β *
              ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) / couplingNormConst x ρ δ w)) *
              (Real.exp (-β * sqLoss x y c ψ w) * Real.exp (-(ρ / 2) * ‖ξ - A w‖ ^ 2)) := by ring
        _ = ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β *
              ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) / couplingNormConst x ρ δ w)) *
              (Real.exp (-(ρ / 2) * ‖ξ‖ ^ 2) *
                Real.exp (-β * sqLoss x y c ψ w - (ρ / 2) * ‖A w‖ ^ 2 + ρ * ⟪ξ, A w⟫)) := by
            rw [hexp_l]
        _ = _ := by
            field_simp [(hZ_pos w).ne', (posteriorNormConst_pos x y c hψ β).ne']
    · rw [Set.indicator_of_notMem hw, posteriorDensity_of_notMem x y c ψ β hw, zero_mul]
  have hpow_pos : 0 < (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) := by positivity
  have hpost_pos : 0 < posteriorNormConst x y c ψ β := posteriorNormConst_pos x y c hψ β
  rw [hm_eq, Real.log_mul (div_pos (mul_pos hpow_pos (Real.exp_pos _)) hpost_pos).ne' hZξ_pos.ne',
    Real.log_div (mul_pos hpow_pos (Real.exp_pos _)).ne' hpost_pos.ne',
    Real.log_mul hpow_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow (by positivity),
    marginalCGF]
  ring

theorem constrainedReverseMeasure_eq_tilted_marginal {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    constrainedReverseMeasure x y c ψ β ρ δ ξ =
      (continuousPriorMeasure K d).tilted
        (fun w ↦ marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ξ, dataLinearMap x w⟫) := by
  rw [constrainedReverseMeasure_def, posteriorMeasure_def,
    tilted_tilted (integrable_exp_neg_mul_sqLoss x y c hψ β)]
  have heq : (fun w ↦ -β * sqLoss x y c ψ w) +
      (fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2 - logCouplingNormConst x ρ δ w) =
      fun w ↦ -(ρ / 2) * ‖ξ‖ ^ 2 +
        (marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ξ, dataLinearMap x w⟫) := by
    ext w
    dsimp only [Pi.add_apply, marginalTiltPot]
    rw [norm_sub_sq_real]
    ring
  rw [heq, Measure.tilted_const_add]

/-- **Lemma 3 & Corollary 1 (`lines 512--562`, extended `φ_ext` form on `ℝ^{NK}`)**: Directional
first and second derivatives of
`φ_ext(ξ) = -(ρ/2) ‖ξ‖^2 + marginalCGF ξ + (NK/2) log(ρ/(2π)) - log Z_post` for
every `ξ ∈ ℝ^{NK}` equal `-ρ ⟪ξ, u⟫ + ρ E_{p*}[⟪u, X w⟫ | ξ]` and
`-ρ ‖u‖^2 + ρ^2 Var_{p*}[⟪u, X w⟫ | ξ]`. -/
theorem deriv2_marginalExt_line {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ u : EuclideanSpace ℝ (Fin N × Fin K)) :
    let φ_ext : EuclideanSpace ℝ (Fin N × Fin K) → ℝ := fun ζ ↦
      -(ρ / 2) * ‖ζ‖ ^ 2 + marginalCGF x y c ψ β ρ δ ζ +
        (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
        Real.log (posteriorNormConst x y c ψ β)
    DifferentiableAt ℝ (fun t : ℝ ↦ φ_ext (ξ + t • u)) 0 ∧
      DifferentiableAt ℝ (deriv (fun t : ℝ ↦ φ_ext (ξ + t • u))) 0 ∧
      deriv (fun t : ℝ ↦ φ_ext (ξ + t • u)) 0 =
        -ρ * ⟪ξ, u⟫ +
          ρ * ∫ w, ⟪u, dataLinearMap x w⟫ ∂constrainedReverseMeasure x y c ψ β ρ δ ξ ∧
      deriv (deriv (fun t : ℝ ↦ φ_ext (ξ + t • u))) 0 =
        -ρ * ‖u‖ ^ 2 +
          ρ ^ 2 * variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
            (constrainedReverseMeasure x y c ψ β ρ δ ξ) := by
  let A := dataLinearMap (K := K) x
  let P := continuousPriorMeasure K d
  have := isProbabilityMeasure_continuousPriorMeasure K d
  have hZ_cont : Continuous (logCouplingNormConst x ρ δ) :=
    (contDiff_logCouplingNormConst hN hK h₁ x hρ hδ0 hδ1.le).continuous
  let h : EuclideanSpace ℝ (Fin K × Fin d) → ℝ := marginalTiltPot x y c ψ β ρ δ
  have hh_cont : Continuous h := by
    dsimp only [h, marginalTiltPot, A]
    have h1 : Continuous (fun w ↦ -β * sqLoss x y c ψ w) :=
      continuous_const.mul (continuous_sqLoss x y c hψ)
    have h2 : Continuous (fun w ↦ (ρ / 2) * ‖A w‖ ^ 2) :=
      continuous_const.mul (A.continuous.norm.pow 2)
    exact (h1.sub h2).sub hZ_cont
  let φ : ℝ → ℝ := fun t ↦ ∫ w, Real.exp (h w + ρ * ⟪ξ + t • u, A w⟫) ∂P
  let φ₁ : ℝ → ℝ := fun t ↦ ∫ w, (ρ * ⟪u, A w⟫) * Real.exp (h w + ρ * ⟪ξ + t • u, A w⟫) ∂P
  let φ₂ : ℝ → ℝ := fun t ↦ ∫ w, (ρ * ⟪u, A w⟫) ^ 2 * Real.exp (h w + ρ * ⟪ξ + t • u, A w⟫) ∂P
  obtain ⟨M_h, hM_h⟩ :=
    (isCompact_productL1Ball K d).exists_bound_of_continuousOn hh_cont.continuousOn
  obtain ⟨M_A, hM_A⟩ :=
    (isCompact_productL1Ball K d).exists_bound_of_continuousOn A.continuous.continuousOn
  have h_ae : ∀ᵐ w ∂P, w ∈ productL1Ball K d := ae_mem_productL1Ball_continuousPriorMeasure K d
  have h_bound (t : ℝ) (ht : |t| ≤ 1) :
      ∀ᵐ w ∂P, Real.exp (h w + ρ * ⟪ξ + t • u, A w⟫) ≤
        Real.exp (M_h + ρ * (‖ξ‖ + ‖u‖) * M_A) := by
    filter_upwards [h_ae] with w hw
    refine Real.exp_le_exp.mpr ?_
    have hh_le : h w ≤ M_h := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_h w hw)
    have hA_le : ‖A w‖ ≤ M_A := hM_A w hw
    have hξt : ‖ξ + t • u‖ ≤ ‖ξ‖ + ‖u‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg u])
    have hlin : ⟪ξ + t • u, A w⟫ ≤ (‖ξ‖ + ‖u‖) * M_A :=
      (real_inner_le_norm _ _).trans (mul_le_mul hξt hA_le (norm_nonneg _) (by positivity))
    nlinarith
  have hφ_int (t : ℝ) (ht : |t| ≤ 1) :
      Integrable (fun w ↦ Real.exp (h w + ρ * ⟪ξ + t • u, A w⟫)) P := by
    refine Integrable.of_mem_Icc 0 (Real.exp (M_h + ρ * (‖ξ‖ + ‖u‖) * M_A))
      (Real.continuous_exp.comp (hh_cont.add (continuous_const.mul
        ((innerSL ℝ (ξ + t • u)).continuous.comp A.continuous)))).measurable.aemeasurable ?_
    filter_upwards [h_bound t ht] with w hw
    exact ⟨(Real.exp_pos _).le, hw⟩
  have hφ_pos (t : ℝ) (ht : |t| ≤ 1) : 0 < φ t := integral_exp_pos (hφ_int t ht)
  let B_const : ℝ := Real.exp (M_h + ρ * (‖ξ‖ + ‖u‖) * M_A)
  have hφ_deriv (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) : HasDerivAt φ (φ₁ t) t := by
    have ht1 : |t| ≤ 1 := (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht : |t| < 1).le
    have hrad : 0 < 1 - |t| :=
      sub_pos.mpr (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball t (1 - |t|))
      (F := fun s w ↦ Real.exp (h w + ρ * ⟪ξ + s • u, A w⟫))
      (F' := fun s w ↦ (ρ * ⟪u, A w⟫) * Real.exp (h w + ρ * ⟪ξ + s • u, A w⟫))
      (bound := fun w ↦ (ρ * ‖u‖ * ‖A w‖) * B_const)
      (Metric.ball_mem_nhds t hrad)
      (Filter.Eventually.of_forall fun s ↦ (Real.continuous_exp.comp (hh_cont.add
        (continuous_const.mul ((innerSL ℝ (ξ + s • u)).continuous.comp
          A.continuous)))).aestronglyMeasurable)
      (hφ_int t ht1)
      ((continuous_const.mul ((innerSL ℝ u).continuous.comp A.continuous)).mul
        (Real.continuous_exp.comp (hh_cont.add (continuous_const.mul
          ((innerSL ℝ (ξ + t • u)).continuous.comp A.continuous))))).aestronglyMeasurable
      (?_)
      (by
        refine (integrable_const (ρ * ‖u‖ * M_A * B_const)).mono'
          ((continuous_const.mul A.continuous.norm).mul continuous_const).aestronglyMeasurable ?_
        filter_upwards [h_ae] with w hw
        rw [Real.norm_of_nonneg (by positivity)]
        have hA_le : ‖A w‖ ≤ M_A := hM_A w hw
        gcongr)
      (ae_of_all _ fun w ↦ ?_)).2
    · filter_upwards [h_ae] with w hw
      intro s hs
      have hs1 : |s| ≤ 1 := by
        have h1 : |s - t| < 1 - |t| := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
        have htri : |s| ≤ |s - t| + |t| := by simpa using abs_add_le (s - t) t
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hρ, abs_of_pos (Real.exp_pos _)]
      have hlin : |⟪u, A w⟫| ≤ ‖u‖ * ‖A w‖ := abs_real_inner_le_norm _ _
      have hexp_le : Real.exp (h w + ρ * ⟪ξ + s • u, A w⟫) ≤ B_const := by
        have hh_le : h w ≤ M_h :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_h w hw)
        have hA_le : ‖A w‖ ≤ M_A := hM_A w hw
        have hξs : ‖ξ + s • u‖ ≤ ‖ξ‖ + ‖u‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg u])
        have hlin2 : ⟪ξ + s • u, A w⟫ ≤ (‖ξ‖ + ‖u‖) * M_A :=
          (real_inner_le_norm _ _).trans (mul_le_mul hξs hA_le (norm_nonneg _) (by positivity))
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact (by gcongr : ρ * |⟪u, A w⟫| * Real.exp (h w + ρ * ⟪ξ + s • u, A w⟫) ≤
        ρ * (‖u‖ * ‖A w‖) * B_const).trans_eq (by ring)
    · intro s _
      have hexp_fn : (fun s' : ℝ ↦ Real.exp (h w + ρ * ⟪ξ + s' • u, A w⟫)) =
          fun s' ↦ Real.exp ((h w + ρ * ⟪ξ, A w⟫) + (ρ * ⟪u, A w⟫) * s') := by
        ext s'; congr 1
        simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]; ring
      have hs_eq : h w + ρ * ⟪ξ + s • u, A w⟫ = h w + ρ * ⟪ξ, A w⟫ + ρ * ⟪u, A w⟫ * s := by
        simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]; ring
      rw [hexp_fn, hs_eq]
      have hd_lin : HasDerivAt (fun s' : ℝ ↦ (h w + ρ * ⟪ξ, A w⟫) + (ρ * ⟪u, A w⟫) * s')
          (ρ * ⟪u, A w⟫) s := by
        simpa using ((hasDerivAt_id s).const_mul (ρ * ⟪u, A w⟫)).const_add (h w + ρ * ⟪ξ, A w⟫)
      convert hd_lin.exp using 1
      ring
  have hφ₁_deriv : HasDerivAt φ₁ (φ₂ 0) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball (0 : ℝ) 1)
      (F := fun s w ↦ (ρ * ⟪u, A w⟫) * Real.exp (h w + ρ * ⟪ξ + s • u, A w⟫))
      (F' := fun s w ↦ (ρ * ⟪u, A w⟫) ^ 2 * Real.exp (h w + ρ * ⟪ξ + s • u, A w⟫))
      (bound := fun w ↦ (ρ * ‖u‖ * ‖A w‖) ^ 2 * B_const)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Filter.Eventually.of_forall fun s ↦ ((continuous_const.mul
        ((innerSL ℝ u).continuous.comp A.continuous)).mul (Real.continuous_exp.comp
        (hh_cont.add (continuous_const.mul ((innerSL ℝ (ξ + s • u)).continuous.comp
          A.continuous))))).aestronglyMeasurable)
      (by
        refine (integrable_const (ρ * ‖u‖ * M_A * B_const)).mono'
          ((continuous_const.mul ((innerSL ℝ u).continuous.comp A.continuous)).mul
            (Real.continuous_exp.comp (hh_cont.add (continuous_const.mul
              ((innerSL ℝ (ξ + (0 : ℝ) • u)).continuous.comp
                A.continuous))))).aestronglyMeasurable ?_
        filter_upwards [h_ae, h_bound 0 (by simp)] with w hw hbw
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hρ, abs_of_pos (Real.exp_pos _)]
        have hlin : |⟪u, A w⟫| ≤ ‖u‖ * M_A :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM_A w hw) (norm_nonneg _))
        have hMA : 0 ≤ M_A := (norm_nonneg _).trans (hM_A w hw)
        exact (by gcongr : ρ * |⟪u, A w⟫| * Real.exp (h w + ρ * ⟪ξ + (0 : ℝ) • u, A w⟫) ≤
          ρ * (‖u‖ * M_A) * B_const).trans_eq (by ring))
      (((continuous_const.mul ((innerSL ℝ u).continuous.comp A.continuous)).pow 2).mul
        (Real.continuous_exp.comp (hh_cont.add (continuous_const.mul
          ((innerSL ℝ (ξ + (0 : ℝ) • u)).continuous.comp
            A.continuous))))).aestronglyMeasurable
      (?_)
      (by
        refine (integrable_const ((ρ * ‖u‖ * M_A) ^ 2 * B_const)).mono'
          (((continuous_const.mul A.continuous.norm).pow 2).mul
            continuous_const).aestronglyMeasurable ?_
        filter_upwards [h_ae] with w hw
        rw [Real.norm_of_nonneg (by positivity)]
        have hA_le : ‖A w‖ ≤ M_A := hM_A w hw
        have : 0 ≤ M_A := (norm_nonneg _).trans hA_le
        gcongr)
      (ae_of_all _ fun w ↦ ?_)).2
    · filter_upwards [h_ae] with w hw
      intro s hs
      have hs1 : |s| ≤ 1 := (by simpa [Real.dist_eq] using Metric.mem_ball.mp hs : |s| < 1).le
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_of_pos hρ, abs_of_pos (Real.exp_pos _)]
      have hlin : |⟪u, A w⟫| ≤ ‖u‖ * ‖A w‖ := abs_real_inner_le_norm _ _
      have hexp_le : Real.exp (h w + ρ * ⟪ξ + s • u, A w⟫) ≤ B_const := by
        have hh_le : h w ≤ M_h :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_h w hw)
        have hA_le : ‖A w‖ ≤ M_A := hM_A w hw
        have hξs : ‖ξ + s • u‖ ≤ ‖ξ‖ + ‖u‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg u])
        have hlin2 : ⟪ξ + s • u, A w⟫ ≤ (‖ξ‖ + ‖u‖) * M_A :=
          (real_inner_le_norm _ _).trans (mul_le_mul hξs hA_le (norm_nonneg _) (by positivity))
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact (by gcongr : (ρ * |⟪u, A w⟫|) ^ 2 * Real.exp (h w + ρ * ⟪ξ + s • u, A w⟫) ≤
        (ρ * (‖u‖ * ‖A w‖)) ^ 2 * B_const).trans_eq (by ring)
    · intro s _
      have hexp_fn : (fun s' : ℝ ↦ (ρ * ⟪u, A w⟫) * Real.exp (h w + ρ * ⟪ξ + s' • u, A w⟫)) =
          fun s' ↦ (ρ * ⟪u, A w⟫) * Real.exp ((h w + ρ * ⟪ξ, A w⟫) + (ρ * ⟪u, A w⟫) * s') := by
        ext s'; congr 2
        simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]; ring
      have hs_eq : h w + ρ * ⟪ξ + s • u, A w⟫ = h w + ρ * ⟪ξ, A w⟫ + ρ * ⟪u, A w⟫ * s := by
        simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]; ring
      rw [hexp_fn, hs_eq]
      have hd_lin : HasDerivAt (fun s' : ℝ ↦ (h w + ρ * ⟪ξ, A w⟫) + (ρ * ⟪u, A w⟫) * s')
          (ρ * ⟪u, A w⟫) s := by
        simpa using ((hasDerivAt_id s).const_mul (ρ * ⟪u, A w⟫)).const_add (h w + ρ * ⟪ξ, A w⟫)
      convert (hd_lin.exp).const_mul (ρ * ⟪u, A w⟫) using 1
      ring
  have hd_quad (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ -(ρ / 2) * ‖ξ + s • u‖ ^ 2) (-ρ * (⟪ξ, u⟫ + t * ‖u‖ ^ 2)) t := by
    have heq : (fun s : ℝ ↦ -(ρ / 2) * ‖ξ + s • u‖ ^ 2) =
        fun s ↦ -(ρ / 2) * ‖ξ‖ ^ 2 - ρ * ⟪ξ, u⟫ * s - (ρ / 2) * ‖u‖ ^ 2 * s ^ 2 := by
      ext s; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
      ring
    rw [heq]
    convert ((((hasDerivAt_id' t).const_mul (ρ * ⟪ξ, u⟫)).const_sub
      (-(ρ / 2) * ‖ξ‖ ^ 2)).sub ((hasDerivAt_pow 2 t).const_mul ((ρ / 2) * ‖u‖ ^ 2))) using 1
    ring
  have hd_log_line (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ -(ρ / 2) * ‖ξ + s • u‖ ^ 2 + Real.log (φ s) +
          (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
          Real.log (posteriorNormConst x y c ψ β))
        (-ρ * (⟪ξ, u⟫ + t * ‖u‖ ^ 2) + φ₁ t / φ t) t := by
    have ht1 : |t| ≤ 1 := (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht : |t| < 1).le
    have hlog := (hφ_deriv t ht).log (hφ_pos t ht1).ne'
    convert (((hd_quad t).add hlog).add_const
      ((((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)))).sub_const
      (Real.log (posteriorNormConst x y c ψ β)) using 1
  have hrev_eq := constrainedReverseMeasure_eq_tilted_marginal x y c hψ β ρ δ ξ
  have hφ0_pos : 0 < φ 0 := hφ_pos 0 (by simp)
  let F : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
    fun w ↦ Real.exp (marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ξ, A w⟫)
  have hφ0 : φ 0 = ∫ w, F w ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by simp [F, h])
  have hφ10 : φ₁ 0 = ρ * ∫ w, F w * ⟪u, A w⟫ ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      simp only [F, h, zero_smul, add_zero]; ring)
  have hφ20 : φ₂ 0 = ρ ^ 2 * ∫ w, F w * ⟪u, A w⟫ ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      simp only [F, h, zero_smul, add_zero]; ring)
  have hZ_ne : (∫ w, F w ∂P) ≠ 0 := by simpa [hφ0] using hφ0_pos.ne'
  have hrhs2 : (∫ w, (Real.exp (marginalTiltPot x y c ψ β ρ δ w +
        ρ * ⟪ξ, dataLinearMap x w⟫) /
        ∫ w', Real.exp (marginalTiltPot x y c ψ β ρ δ w' +
          ρ * ⟪ξ, dataLinearMap x w'⟫) ∂continuousPriorMeasure K d) •
        ⟪u, A w⟫ ∂continuousPriorMeasure K d) =
      (∫ w, F w ∂P)⁻¹ * ∫ w, F w * ⟪u, A w⟫ ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv, F, P, A]
    ring
  have hmean_eq : φ₁ 0 / φ 0 =
      ρ * ∫ w, ⟪u, A w⟫ ∂constrainedReverseMeasure x y c ψ β ρ δ ξ := by
    rw [hrev_eq, integral_tilted, hrhs2, hφ0, hφ10]
    field_simp [hZ_ne]
  have hvar_eq : (φ₂ 0 * φ 0 - φ₁ 0 ^ 2) / φ 0 ^ 2 =
      ρ ^ 2 * variance (fun w ↦ ⟪u, A w⟫) (constrainedReverseMeasure x y c ψ β ρ δ ξ) := by
    have hprob_rev : IsProbabilityMeasure (constrainedReverseMeasure x y c ψ β ρ δ ξ) := by
      rw [hrev_eq]
      exact isProbabilityMeasure_tilted (by simpa [h, A] using hφ_int 0 (by simp))
    have hint_lin : Integrable (fun w ↦ ⟪u, A w⟫) (constrainedReverseMeasure x y c ψ β ρ δ ξ) := by
      rw [hrev_eq]
      refine Integrable.of_mem_Icc (-‖u‖ * M_A) (‖u‖ * M_A)
        (((innerSL ℝ u).continuous.comp A.continuous).measurable.aemeasurable) ?_
      have hac := tilted_absolutelyContinuous P
        (fun w ↦ marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ξ, A w⟫)
      filter_upwards [hac.ae_le h_ae] with w hw
      have hA_le : ‖A w‖ ≤ M_A := hM_A w hw
      have habs : |⟪u, A w⟫| ≤ ‖u‖ * M_A :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hA_le (norm_nonneg _))
      rw [abs_le] at habs
      exact ⟨by linarith, habs.2⟩
    have hmem2 : MemLp (fun w ↦ ⟪u, A w⟫) 2 (constrainedReverseMeasure x y c ψ β ρ δ ξ) :=
      MemLp.of_bound hint_lin.aestronglyMeasurable (‖u‖ * M_A) (by
        have hac := tilted_absolutelyContinuous P
          (fun w ↦ marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ξ, A w⟫)
        rw [hrev_eq]
        filter_upwards [hac.ae_le h_ae] with w hw
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hM_A w hw) (norm_nonneg _)))
    rw [variance_eq_sub hmem2, hrev_eq, integral_tilted, integral_tilted]
    have hrhs1 : (∫ w, (Real.exp (marginalTiltPot x y c ψ β ρ δ w +
          ρ * ⟪ξ, dataLinearMap x w⟫) /
          ∫ w', Real.exp (marginalTiltPot x y c ψ β ρ δ w' +
            ρ * ⟪ξ, dataLinearMap x w'⟫) ∂continuousPriorMeasure K d) •
          ((fun w ↦ ⟪u, A w⟫) ^ 2) w ∂continuousPriorMeasure K d) =
        (∫ w, F w ∂P)⁻¹ * ∫ w, F w * ⟪u, A w⟫ ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only [Pi.pow_apply, smul_eq_mul, div_eq_mul_inv, F, P, A]
      ring
    rw [hφ0, hφ10, hφ20, hrhs1, hrhs2]
    field_simp [hZ_ne]
  have hev_d1 : deriv (fun t : ℝ ↦ -(ρ / 2) * ‖ξ + t • u‖ ^ 2 + Real.log (φ t) +
      (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
      Real.log (posteriorNormConst x y c ψ β)) =ᶠ[𝓝 0]
      fun t ↦ -ρ * (⟪ξ, u⟫ + t * ‖u‖ ^ 2) + φ₁ t / φ t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht_ball
    exact (hd_log_line t ht_ball).deriv
  have hd_lin0 : HasDerivAt (fun t : ℝ ↦ -ρ * (⟪ξ, u⟫ + t * ‖u‖ ^ 2)) (-ρ * ‖u‖ ^ 2) 0 := by
    have heq : (fun t : ℝ ↦ -ρ * (⟪ξ, u⟫ + t * ‖u‖ ^ 2)) =
        fun t ↦ -ρ * ⟪ξ, u⟫ + (-ρ * ‖u‖ ^ 2) * t := by ext t; ring
    rw [heq]
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (-ρ * ‖u‖ ^ 2)).const_add (-ρ * ⟪ξ, u⟫) using 1
    ring
  have hd_quot0 : HasDerivAt (fun t : ℝ ↦ φ₁ t / φ t) ((φ₂ 0 * φ 0 - φ₁ 0 ^ 2) / φ 0 ^ 2) 0 := by
    have hq := hφ₁_deriv.div (hφ_deriv 0 (Metric.mem_ball_self zero_lt_one))
      (hφ_pos 0 (by simp)).ne'
    convert hq using 1
    ring
  have hfun_eq : (fun t : ℝ ↦ -(ρ / 2) * ‖ξ + t • u‖ ^ 2 +
        marginalCGF x y c ψ β ρ δ (ξ + t • u) +
        (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
        Real.log (posteriorNormConst x y c ψ β)) =
      fun t ↦ -(ρ / 2) * ‖ξ + t • u‖ ^ 2 + Real.log (φ t) +
        (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
        Real.log (posteriorNormConst x y c ψ β) := by
    ext t
    simp only [marginalCGF, φ, P, h, A]
  dsimp only
  rw [hfun_eq]
  refine ⟨(hd_log_line 0 (Metric.mem_ball_self zero_lt_one)).differentiableAt,
    hev_d1.differentiableAt_iff.mpr (hd_lin0.fun_add hd_quot0).differentiableAt, ?_, ?_⟩
  · rw [(hd_log_line 0 (Metric.mem_ball_self zero_lt_one)).deriv, zero_mul, add_zero, hmean_eq]
  · rw [hev_d1.deriv_eq, (hd_lin0.fun_add hd_quot0).deriv, hvar_eq]

/-- **Lemma 3 & Corollary 1 (`lines 512--562`)**: Directional first and second derivatives of
`log p*(ξ)` for `ξ ∈ interior B` equal `ρ * E_{p*}[⟪u, X w⟫ | ξ] - ρ * ⟪ξ, u⟫` and
`-ρ * ‖u‖^2 + ρ^2 * Var_{p*}[⟪u, X w⟫ | ξ]`. -/
theorem deriv2_log_constrainedMarginalDensity_line {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ interior (constraintSetB x ρ δ))
    (u : EuclideanSpace ℝ (Fin N × Fin K)) :
    DifferentiableAt ℝ
        (fun t : ℝ ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (ξ + t • u))) 0 ∧
      DifferentiableAt ℝ
        (deriv (fun t : ℝ ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (ξ + t • u)))) 0 ∧
      deriv (fun t : ℝ ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (ξ + t • u))) 0 =
        -ρ * ⟪ξ, u⟫ +
          ρ * ∫ w, ⟪u, dataLinearMap x w⟫ ∂constrainedReverseMeasure x y c ψ β ρ δ ξ ∧
      deriv (deriv (fun t : ℝ ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (ξ +
        t • u)))) 0 =
        -ρ * ‖u‖ ^ 2 +
          ρ ^ 2 * variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
            (constrainedReverseMeasure x y c ψ β ρ δ ξ) := by
  let φ_ext : EuclideanSpace ℝ (Fin N × Fin K) → ℝ := fun ζ ↦
    -(ρ / 2) * ‖ζ‖ ^ 2 + marginalCGF x y c ψ β ρ δ ζ +
      (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
      Real.log (posteriorNormConst x y c ψ β)
  have hcont_line : Continuous (fun t : ℝ ↦ ξ + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem_int : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • u ∈ interior (constraintSetB x ρ δ) :=
    hcont_line.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hξ)
  have hev_eq :
      (fun t : ℝ ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (ξ + t • u))) =ᶠ[𝓝 0]
        fun t ↦ φ_ext (ξ + t • u) := by
    filter_upwards [hmem_int] with t ht
    exact log_constrainedMarginalDensity_eq hN hK h₁ x y c hψ β hρ hδ0 hδ1 (interior_subset ht)
  have hev_d1 :
      deriv (fun t : ℝ ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (ξ + t • u))) =ᶠ[𝓝 0]
        deriv (fun t : ℝ ↦ φ_ext (ξ + t • u)) := by
    filter_upwards [hmem_int] with t ht
    have hev_t :
        (fun s : ℝ ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (ξ + s • u))) =ᶠ[𝓝 t]
          fun s ↦ φ_ext (ξ + s • u) := by
      filter_upwards [hcont_line.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds ht)] with s hs
      exact log_constrainedMarginalDensity_eq hN hK h₁ x y c hψ β hρ hδ0 hδ1 (interior_subset hs)
    exact hev_t.deriv_eq
  obtain ⟨hd1, hd2, h1, h2⟩ := deriv2_marginalExt_line hN hK h₁ x y c hψ β hρ hδ0 hδ1 ξ u
  exact ⟨hev_eq.differentiableAt_iff.mpr hd1, hev_d1.differentiableAt_iff.mpr hd2,
    hev_eq.deriv_eq.trans h1, hev_d1.deriv_eq.trans h2⟩


end Papers.arxiv_2411_17667

end
