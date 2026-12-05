module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Papers.arxiv_2403_15678.GaussianProcess

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conservative Bias Gain, Conservativeness Probability Regularity, and Expectation Shifts

Monotonicity, large-bias saturation, level-set/slice/joint-density continuity of the
conservativeness probability $\psi(\beta)$, and active-subspace expectation decomposition with
linear bias thresholds from Sections 3.1 and 3.2 of `arXiv:2403.15678v1`, formalized in Lean under
standard Lean axioms.

## Main declarations

* `ActiveSubspace.exists_pos_rowSum_ngprPrecision`,
  `ActiveSubspace.gprBiasGain_squaredExpKernel_pos`,
  `ActiveSubspace.continuous_gprBiasGain_squaredExpKernel`,
  `ActiveSubspace.continuous_biasedGprMean_squaredExpKernel`,
  `ActiveSubspace.exists_pos_le_gprBiasGain_squaredExpKernel_on_isBounded`,
  `ActiveSubspace.integral_gprBiasGain_squaredExpKernel_pos`.
* `ActiveSubspace.conservativenessProb_mono`,
  `ActiveSubspace.isConservativeSurrogate_and_conservativenessProb_eq_one_of_large_bias`,
  `ActiveSubspace.continuous_conservativenessProb_of_levelSet_ae_zero`,
  `ActiveSubspace.levelSet_signedMargin_ae_zero_of_slice_zero`,
  `ActiveSubspace.continuous_conservativenessProb_of_slice_zero`,
  `ActiveSubspace.conservativenessProb_eq_iterated_integral_and_continuous_of_jointDensity`,
  `ActiveSubspace.conservativenessProb_monotone_eventually_one_continuous`.
* `ActiveSubspace.integral_signedMargin_eq_activeSubspace`,
  `ActiveSubspace.integral_signedMargin_squaredExpKernel_eq`,
  `ActiveSubspace.le_integral_signedMargin_squaredExpKernel_iff`,
  `ActiveSubspace.exists_linear_bias_integral_signedMargin_ge`.

## Source correspondence

* Sections 2.1 and 3.1 (`\label{thm:possum}`, `\label{eq:predmean}`, `\label{thm:increase}`,
  `draft.tex:230-238, 267-270, 310-330`): `ActiveSubspace.exists_pos_rowSum_ngprPrecision`,
  `ActiveSubspace.gprBiasGain_squaredExpKernel_pos`,
  `ActiveSubspace.conservativenessProb_mono`,
  `ActiveSubspace.isConservativeSurrogate_and_conservativenessProb_eq_one_of_large_bias`,
  `ActiveSubspace.continuous_conservativenessProb_of_slice_zero`,
  `ActiveSubspace.conservativenessProb_eq_iterated_integral_and_continuous_of_jointDensity`,
  `ActiveSubspace.conservativenessProb_monotone_eventually_one_continuous`.
* Section 3.2 (`\label{thm:bias}`, `draft.tex:335-358`):
  `ActiveSubspace.integral_signedMargin_eq_activeSubspace`,
  `ActiveSubspace.integral_signedMargin_squaredExpKernel_eq`,
  `ActiveSubspace.le_integral_signedMargin_squaredExpKernel_iff`,
  `ActiveSubspace.exists_linear_bias_integral_signedMargin_ge`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Matrix Real Topology ENNReal

namespace Papers.arxiv_2403_15678

namespace ActiveSubspace

/-! ### 1. Strict Positivity, Continuity, and Expectation of `gprBiasGain` -/

section BiasGainPositivity

variable {α : Type*} {d D s : ℕ}

private theorem integrable_of_integral_eq_one {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_int : ∫ x, ρ x = 1) : Integrable ρ volume := by
  by_contra hni; linarith [integral_undef hni]

/-- Whenever $s \ge 1$, $\det(K + \sigma^2 I)$ is invertible, and every row sum of
$M = (K + \sigma^2 I)^{-1}$ is nonnegative, at least one row sum of $M$ is strictly positive. -/
theorem exists_pos_rowSum_ngprPrecision [NeZero s] {k : α → α → ℝ} {yTr : Fin s → α} {σ : ℝ}
    (hdet : IsUnit (kernelMatrix k yTr + (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ)).det)
    (hpos : HasNonnegPrecisionRowSums k yTr σ) :
    ∃ i : Fin s, 0 < ∑ j : Fin s, ngprPrecision k yTr σ i j := by
  by_contra hnot; push Not at hnot
  let A : Matrix (Fin s) (Fin s) ℝ := kernelMatrix k yTr + (σ ^ 2) • 1
  have hrow_zero : ngprPrecision k yTr σ *ᵥ (fun _ : Fin s ↦ (1 : ℝ)) = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
    exact le_antisymm (hnot i) (hasNonnegPrecisionRowSums_iff.mp hpos i)
  have hmul : A *ᵥ (ngprPrecision k yTr σ *ᵥ fun _ : Fin s ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    rw [ngprPrecision_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  rw [hrow_zero, Matrix.mulVec_zero] at hmul
  have h01 := congrFun hmul 0; norm_num at h01

/-- Under precision row-sum nonnegativity, `ActiveSubspace.gprBiasGain` for
`ActiveSubspace.squaredExpKernel` ($s \ge 1$, $\theta \ge 0$, $\sigma \ne 0$) is positive on
$\mathbb{R}^d$. -/
theorem gprBiasGain_squaredExpKernel_pos [NeZero s] {yTr : Fin s → EuclideanSpace ℝ (Fin d)}
    {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0)
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < gprBiasGain (squaredExpKernel θ) yTr σ y := by
  have hdet : IsUnit (kernelMatrix (squaredExpKernel θ) yTr +
      (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ)).det :=
    (kernelMatrix (squaredExpKernel θ) yTr + (σ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ))
      |>.isUnit_iff_isUnit_det.mp (posDef_kernelMatrix_squaredExpKernel_add_sq yTr hθ hσ).isUnit
  obtain ⟨i₀, hi₀⟩ := exists_pos_rowSum_ngprPrecision hdet hpos
  rw [gprBiasGain_eq_sum_rowSums]
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (squaredExpKernel_pos θ y (yTr i)).le
      (hasNonnegPrecisionRowSums_iff.mp hpos i))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (squaredExpKernel_pos θ y (yTr i₀)) hi₀⟩

/-- Continuity of the left section `y ↦ squaredExpKernel θ y y₀`. -/
theorem continuous_squaredExpKernel_left (θ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y ↦ squaredExpKernel θ y y₀) := by
  rw [show (fun y ↦ squaredExpKernel θ y y₀) = fun y ↦ Real.exp (-(θ * ‖y - y₀‖ ^ 2)) from
    funext fun y ↦ squaredExpKernel_def θ y y₀]
  exact Real.continuous_exp.comp
    (continuous_neg.comp (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2)))

private theorem continuous_gprMean [TopologicalSpace α] {k : α → α → ℝ} {yTr : Fin s → α}
    (hk : ∀ i : Fin s, Continuous (fun y ↦ k y (yTr i))) (σ : ℝ) (fTr : Fin s → ℝ) :
    Continuous (gprMean k yTr σ fTr) := by
  rw [show gprMean k yTr σ fTr =
      fun y ↦ ∑ i : Fin s, k y (yTr i) * (ngprPrecision k yTr σ *ᵥ fTr) i by
    ext y; simp [gprMean_def, dotProduct]]
  exact continuous_finsetSum Finset.univ fun i _ ↦ (hk i).mul continuous_const

private theorem continuous_gprBiasGain [TopologicalSpace α] {k : α → α → ℝ} {yTr : Fin s → α}
    (hk : ∀ i : Fin s, Continuous (fun y ↦ k y (yTr i))) (σ : ℝ) :
    Continuous (gprBiasGain k yTr σ) := by
  rw [show gprBiasGain k yTr σ =
      fun y ↦ ∑ i : Fin s, k y (yTr i) * (ngprPrecision k yTr σ *ᵥ fun _ ↦ 1) i by
    ext y; simp [gprBiasGain_def, dotProduct]]
  exact continuous_finsetSum Finset.univ fun i _ ↦ (hk i).mul continuous_const

/-- Continuity of `ActiveSubspace.biasedGprMean` when all kernel sections are continuous. -/
theorem continuous_biasedGprMean [TopologicalSpace α] {k : α → α → ℝ} {yTr : Fin s → α}
    (hk : ∀ i : Fin s, Continuous (fun y ↦ k y (yTr i))) (σ : ℝ) (fTr : Fin s → ℝ) (β : ℝ) :
    Continuous (biasedGprMean k yTr σ fTr β) := by
  rw [show biasedGprMean k yTr σ fTr β = gprMean k yTr σ (fTr + fun _ ↦ β) from
    funext fun y ↦ biasedGprMean_def k yTr σ fTr β y]
  exact continuous_gprMean hk σ (fTr + fun _ ↦ β)

/-- `ActiveSubspace.gprBiasGain` is continuous on $\mathbb{R}^d$ for
`ActiveSubspace.squaredExpKernel`. -/
theorem continuous_gprBiasGain_squaredExpKernel (θ : ℝ)
    (yTr : Fin s → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Continuous (gprBiasGain (squaredExpKernel θ) yTr σ) :=
  continuous_gprBiasGain (fun i ↦ continuous_squaredExpKernel_left θ (yTr i)) σ

/-- `ActiveSubspace.biasedGprMean` is continuous on $\mathbb{R}^d$ for
`ActiveSubspace.squaredExpKernel`. -/
theorem continuous_biasedGprMean_squaredExpKernel (θ : ℝ)
    (yTr : Fin s → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (fTr : Fin s → ℝ) (β : ℝ) :
    Continuous (biasedGprMean (squaredExpKernel θ) yTr σ fTr β) :=
  continuous_biasedGprMean (fun i ↦ continuous_squaredExpKernel_left θ (yTr i)) σ fTr β

/-- Uniform positive lower bound on $x \mapsto V(W_1^\top x)$ over bounded $X \subseteq
\mathbb{R}^D$ under `ActiveSubspace.HasNonnegPrecisionRowSums` ($s \ge 1$, $\theta \ge 0$,
$\sigma \ne 0$). -/
theorem exists_pos_le_gprBiasGain_squaredExpKernel_on_isBounded [NeZero s] (hd : d ≤ D)
    (W : Matrix (Fin D) (Fin D) ℝ) {X : Set (EuclideanSpace ℝ (Fin D))}
    (hX : Bornology.IsBounded X) {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ}
    (hθ : 0 ≤ θ) (hσ : σ ≠ 0) (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) :
    ∃ c > 0, ∀ x ∈ X, c ≤ gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) := by
  by_cases hne : X.Nonempty
  · obtain ⟨x₀, _, hx₀_min⟩ := hX.isCompact_closure.exists_isMinOn hne.closure
      (((continuous_gprBiasGain_squaredExpKernel θ yTr σ).comp
        (activeProj hd W).continuous).continuousOn)
    exact ⟨gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x₀),
      gprBiasGain_squaredExpKernel_pos hθ hσ hpos (activeProj hd W x₀),
      fun x hx ↦ hx₀_min (subset_closure hx)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ hx ↦ by simp [hne] at hx⟩

private theorem integrable_gprMean_squaredExpKernel_mul_rho (hd : d ≤ D)
    (W : Matrix (Fin D) (Fin D) ℝ) {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_int : Integrable ρ volume)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ : ℝ} (hθ : 0 ≤ θ) (σ : ℝ) (w : Fin s → ℝ) :
    Integrable (fun x ↦ gprMean (squaredExpKernel θ) yTr σ w (activeProj hd W x) * ρ x) volume := by
  have hcont : Continuous (fun x ↦ gprMean (squaredExpKernel θ) yTr σ w (activeProj hd W x)) :=
    (continuous_gprMean (fun i ↦ continuous_squaredExpKernel_left θ (yTr i)) σ w).comp
      (activeProj hd W).continuous
  refine hρ_int.bdd_mul (c := ∑ i : Fin s, |(ngprPrecision (squaredExpKernel θ) yTr σ *ᵥ w) i|)
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [gprMean_def, Real.norm_eq_abs, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_pos (squaredExpKernel_pos θ (activeProj hd W x) (yTr i))]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (squaredExpKernel_le_one hθ (activeProj hd W x) (yTr i))

/-- Integrability and strict positivity of $\int V(W_1^\top x)\,\rho(x)\,\mathrm{d}x > 0$ for any
probability density $\rho \ge 0$ with $\int \rho = 1$, $s \ge 1$, $\theta \ge 0$, $\sigma \ne 0$,
and precision row-sum nonnegativity. -/
theorem integral_gprBiasGain_squaredExpKernel_pos [NeZero s] (hd : d ≤ D)
    (W : Matrix (Fin D) (Fin D) ℝ) {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_int : ∫ x, ρ x = 1) {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ}
    (hθ : 0 ≤ θ) (hσ : σ ≠ 0) (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) :
    Integrable (fun x ↦ gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x) volume ∧
      0 < ∫ x, gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x := by
  have hint : Integrable
      (fun x ↦ gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x) volume := by
    rw [show (fun x ↦ gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x) =
        fun x ↦ gprMean (squaredExpKernel θ) yTr σ (fun _ ↦ 1) (activeProj hd W x) * ρ x by
      ext x; rw [gprBiasGain_def, gprMean_def]]
    exact integrable_gprMean_squaredExpKernel_mul_rho hd W
      (integrable_of_integral_eq_one hρ_int) hθ σ (fun _ ↦ 1)
  have hnn : (0 : EuclideanSpace ℝ (Fin D) → ℝ) ≤
      fun x ↦ gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x :=
    fun x ↦ mul_nonneg (gprBiasGain_squaredExpKernel_pos hθ hσ hpos (activeProj hd W x)).le
      (hρ_nonneg x)
  refine ⟨hint, lt_of_le_of_ne (integral_nonneg hnn) fun hzero ↦ ?_⟩
  have hρ_ae : ρ =ᵐ[volume] 0 := ((integral_eq_zero_iff_of_nonneg hnn hint).mp hzero.symm).mono
    fun x hx ↦ (mul_eq_zero.mp hx).resolve_left
      (gprBiasGain_squaredExpKernel_pos hθ hσ hpos (activeProj hd W x)).ne'
  linarith [integral_eq_zero_of_ae hρ_ae]

end BiasGainPositivity

/-! ### 2. Monotonicity, Saturation, and Continuity of `conservativenessProb` -/

section ConservativenessProbProperties

variable {d D s : ℕ} (hd : d ≤ D)

private theorem isFiniteMeasure_rhoMeasure {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) : IsFiniteMeasure (rhoMeasure ρ) := by
  refine ⟨?_⟩
  rw [rhoMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nonneg)]
  exact ENNReal.ofReal_lt_top

private theorem rhoMeasure_eq_zero_of_forall_rho_eq_zero {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_meas : AEMeasurable ρ volume) {S : Set (EuclideanSpace ℝ (Fin D))}
    (hS : ∀ x ∈ S, ρ x = 0) : (rhoMeasure ρ) S = 0 := by
  let g : EuclideanSpace ℝ (Fin D) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ρ x)
  have hnull : NullMeasurableSet {x | g x = 0} volume :=
    hρ_meas.ennreal_ofReal.nullMeasurable (measurableSet_singleton 0)
  have hz : (rhoMeasure ρ) {x | g x = 0} = 0 := by
    rw [rhoMeasure_def, withDensity_apply₀ _ hnull,
      lintegral_congr_ae ((ae_restrict_mem₀ hnull).mono fun _ hx ↦ hx)]; simp
  exact measure_mono_null (fun x hx ↦ by simp [g, hS x hx]) hz

private theorem measureReal_eq_one_of_compl_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Set Ω} (hcompl : P Sᶜ = 0) : P.real S = 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ P S := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le S Sᶜ
      _ = P S := by rw [hcompl, add_zero]
  simp [Measure.real, le_antisymm ((measure_mono (Set.subset_univ S)).trans_eq measure_univ) h1]

private theorem nonempty_of_integral_rho_eq_one {X : Set (EuclideanSpace ℝ (Fin D))}
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_int : ∫ x, ρ x = 1) (hρ_supp : ∀ x ∉ X, ρ x = 0) :
    X.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hρ0 : ρ = 0 := funext fun x ↦ hρ_supp x (by simp [hemp])
  rw [hρ0, Pi.zero_def, integral_zero] at hρ_int; norm_num at hρ_int

/-- **Monotonicity of `ActiveSubspace.conservativenessProb`**: when $(K + \sigma^2 I)^{-1}$ has
nonnegative row sums, $k(y, y_{\mathrm{tr}, i}) \ge 0$, and $\rho \ge 0$ is integrable, $\psi$ is
monotone nondecreasing. -/
theorem conservativenessProb_mono (W : Matrix (Fin D) (Fin D) ℝ)
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hpos : HasNonnegPrecisionRowSums k yTr σ)
    (hk : ∀ y (i : Fin s), 0 ≤ k y (yTr i)) (fTr : Fin s → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : Monotone (conservativenessProb hd W ρ k yTr σ fTr f) := by
  have hfin : IsFiniteMeasure (rhoMeasure ρ) := isFiniteMeasure_rhoMeasure hρ_nonneg hρ_int
  intro β₁ β₂ hβ; rw [conservativenessProb_def, conservativenessProb_def]
  refine measureReal_mono (fun x (hx : 0 < signedMargin hd W k yTr σ fTr f β₁ x) ↦ ?_)
    (measure_ne_top (rhoMeasure ρ) _)
  have hgain : 0 ≤ gprBiasGain k yTr σ (activeProj hd W x) :=
    gprBiasGain_nonneg hpos (hk (activeProj hd W x))
  have hdiff : signedMargin hd W k yTr σ fTr f β₂ x = signedMargin hd W k yTr σ fTr f β₁ x +
      (β₂ - β₁) * gprBiasGain k yTr σ (activeProj hd W x) := by
    rw [signedMargin_eq_zero_add_mul_gprBiasGain hd W k yTr σ fTr f β₂ x,
      signedMargin_eq_zero_add_mul_gprBiasGain hd W k yTr σ fTr f β₁ x]; ring
  change 0 < signedMargin hd W k yTr σ fTr f β₂ x; nlinarith

/-- **Large-bias conservativeness saturation**: on bounded $X$ with probability density $\rho$
supported in $X$ and $f$ continuous on $\overline{X}$, under precision row-sum nonnegativity for
`ActiveSubspace.squaredExpKernel` ($s \ge 1$, $\theta \ge 0$, $\sigma \ne 0$), there exists
$\beta_0$ such that every $\beta > \beta_0$ gives $S^{(\beta)} > 0$ on $X$, conservative surrogate
domination on $X$, and $\psi(\beta) = 1$. -/
theorem isConservativeSurrogate_and_conservativenessProb_eq_one_of_large_bias [NeZero s]
    (W : Matrix (Fin D) (Fin D) ℝ) {X : Set (EuclideanSpace ℝ (Fin D))}
    (hX : Bornology.IsBounded X) {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_int : ∫ x, ρ x = 1) (hρ_supp : ∀ x ∉ X, ρ x = 0)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0)
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContinuousOn f (closure X)) :
    ∃ β₀ : ℝ, ∀ β > β₀,
      (∀ x ∈ X, 0 < signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β x) ∧
      Optimization.IsConservativeSurrogate X f
        (fun x ↦ biasedGprMean (squaredExpKernel θ) yTr σ fTr β (activeProj hd W x)) ∧
      conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f β = 1 := by
  have hρ_integrable : Integrable ρ volume := integrable_of_integral_eq_one hρ_int
  have hprob : IsProbabilityMeasure (rhoMeasure ρ) :=
    isProbabilityMeasure_rhoMeasure hρ_nonneg hρ_int
  obtain ⟨c, hc_pos, hc_le⟩ :=
    exists_pos_le_gprBiasGain_squaredExpKernel_on_isBounded hd W hX hθ hσ hpos
  have hU_cont : ContinuousOn
      (fun x ↦ -signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x) (closure X) := by
    rw [show (fun x ↦ -signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x) =
        fun x ↦ f x - biasedGprMean (squaredExpKernel θ) yTr σ fTr 0 (activeProj hd W x) by
      ext x; rw [signedMargin_def]; ring]
    exact hf.sub (((continuous_biasedGprMean_squaredExpKernel θ yTr σ fTr 0).comp
      (activeProj hd W).continuous).continuousOn)
  obtain ⟨x₁, _, hx₁_max⟩ := hX.isCompact_closure.exists_isMaxOn
    (nonempty_of_integral_rho_eq_one hρ_int hρ_supp).closure hU_cont
  let M : ℝ := max 0 (-signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x₁)
  refine ⟨M / c, fun β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := (div_nonneg (le_max_left _ _) hc_pos.le).trans_lt hβ
  have hMc : M < β * c := (div_lt_iff₀ hc_pos).mp hβ
  have hpt : ∀ x ∈ X, 0 < signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β x := fun x hx ↦ by
    have h0_le : -signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x ≤ M :=
      (hx₁_max (subset_closure hx)).trans (le_max_right _ _)
    have hgain_ge := mul_le_mul_of_nonneg_left (hc_le x hx) hβ_pos.le
    rw [signedMargin_eq_zero_add_mul_gprBiasGain]; linarith
  refine ⟨hpt, Optimization.isConservativeSurrogate_iff.mpr fun x hx ↦ ?_, ?_⟩
  · have hpos_x := hpt x hx; rw [signedMargin_def] at hpos_x; linarith
  · rw [conservativenessProb_def]
    exact measureReal_eq_one_of_compl_eq_zero (rhoMeasure ρ)
      (rhoMeasure_eq_zero_of_forall_rho_eq_zero hρ_integrable.aemeasurable
        fun x hx ↦ hρ_supp x fun hxX ↦ hx (hpt x hxX))

private theorem measurable_signedMargin (W : Matrix (Fin D) (Fin D) ℝ)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} (σ : ℝ) (fTr : Fin s → ℝ)
    (hk : ∀ i : Fin s, Continuous (fun y ↦ k y (yTr i)))
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Measurable f) (β : ℝ) :
    Measurable (signedMargin hd W k yTr σ fTr f β) := by
  rw [show signedMargin hd W k yTr σ fTr f β =
      fun x ↦ biasedGprMean k yTr σ fTr β (activeProj hd W x) - f x from
    funext fun x ↦ signedMargin_def hd W k yTr σ fTr f β x]
  exact ((continuous_biasedGprMean hk σ fTr β).comp (activeProj hd W).continuous).measurable.sub hf

/-- **Continuity of `ActiveSubspace.conservativenessProb` from null zero-margin level sets**: if
$\rho \ge 0$ is integrable, $f$ is measurable, each $y \mapsto k(y, y_{\mathrm{tr}, i})$ is
continuous, and $\mu_\rho(\{S^{(\beta)} = 0\}) = 0$ for all $\beta$, then $\psi$ is continuous. -/
theorem continuous_conservativenessProb_of_levelSet_ae_zero (W : Matrix (Fin D) (Fin D) ℝ)
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hk : ∀ i : Fin s, Continuous (fun y ↦ k y (yTr i))) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Measurable f)
    (hlevel : ∀ β : ℝ, (rhoMeasure ρ) {x | signedMargin hd W k yTr σ fTr f β x = 0} = 0) :
    Continuous (conservativenessProb hd W ρ k yTr σ fTr f) := by
  let P : Measure (EuclideanSpace ℝ (Fin D)) := rhoMeasure ρ
  have hfin : IsFiniteMeasure P := isFiniteMeasure_rhoMeasure hρ_nonneg hρ_int
  let ind : ℝ → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun β ↦ Set.indicator {x | 0 < signedMargin hd W k yTr σ fTr f β x} (fun _ ↦ (1 : ℝ))
  have hind_meas : ∀ β : ℝ, Measurable (ind β) := fun β ↦ measurable_const.indicator
    (measurableSet_Ioi.preimage (measurable_signedMargin hd W σ fTr hk hf β))
  have hψ_eq : ∀ β : ℝ, conservativenessProb hd W ρ k yTr σ fTr f β = ∫ x, ind β x ∂P := fun β ↦ by
    have hm : MeasurableSet {x | 0 < signedMargin hd W k yTr σ fTr f β x} :=
      measurableSet_Ioi.preimage (measurable_signedMargin hd W σ fTr hk hf β)
    rw [conservativenessProb_def]; symm; simpa [ind] using integral_indicator_const (1 : ℝ) hm
  rw [continuous_iff_seqContinuous]; intro u β₀ hu
  change Tendsto (fun n ↦ conservativenessProb hd W ρ k yTr σ fTr f (u n)) atTop
    (𝓝 (conservativenessProb hd W ρ k yTr σ fTr f β₀))
  simp_rw [hψ_eq]
  refine tendsto_integral_of_dominated_convergence (f := ind β₀) (fun _ ↦ (1 : ℝ))
    (fun n ↦ (hind_meas (u n)).aestronglyMeasurable)
    (integrable_const (1 : ℝ) : Integrable (fun _ ↦ (1 : ℝ)) P)
    (fun n ↦ Eventually.of_forall fun x ↦ by
      simp only [ind, Set.indicator_apply]; split_ifs <;> norm_num) ?_
  have hae_ne : ∀ᵐ x ∂P, signedMargin hd W k yTr σ fTr f β₀ x ≠ 0 := by
    rw [ae_iff]; simpa only [Classical.not_not] using hlevel β₀
  filter_upwards [hae_ne] with x hx_ne
  have hS_tend : Tendsto (fun n ↦ signedMargin hd W k yTr σ fTr f (u n) x) atTop
      (𝓝 (signedMargin hd W k yTr σ fTr f β₀ x)) := by
    have hcont_β : Continuous (fun β ↦ signedMargin hd W k yTr σ fTr f β x) := by
      rw [show (fun β ↦ signedMargin hd W k yTr σ fTr f β x) =
          fun β ↦ signedMargin hd W k yTr σ fTr f 0 x +
            β * gprBiasGain k yTr σ (activeProj hd W x) from
        funext fun β ↦ signedMargin_eq_zero_add_mul_gprBiasGain hd W k yTr σ fTr f β x]
      exact continuous_const.add (continuous_id.mul continuous_const)
    exact (hcont_β.tendsto β₀).comp hu
  rcases lt_or_gt_of_ne hx_ne with hneg | hpos
  · rw [show ind β₀ x = 0 from Set.indicator_of_notMem
      (show x ∉ {y | 0 < signedMargin hd W k yTr σ fTr f β₀ y} from not_lt.mpr hneg.le)
      (fun _ ↦ (1 : ℝ))]
    exact tendsto_const_nhds.congr' ((hS_tend.eventually (eventually_lt_nhds hneg)).mono
      fun n hn ↦ (Set.indicator_of_notMem
        (show x ∉ {y | 0 < signedMargin hd W k yTr σ fTr f (u n) y} from not_lt.mpr hn.le)
        (fun _ ↦ (1 : ℝ))).symm)
  · rw [show ind β₀ x = 1 from Set.indicator_of_mem
      (show x ∈ {y | 0 < signedMargin hd W k yTr σ fTr f β₀ y} from hpos) (fun _ ↦ (1 : ℝ))]
    exact tendsto_const_nhds.congr' ((hS_tend.eventually (eventually_gt_nhds hpos)).mono
      fun n hn ↦ (Set.indicator_of_mem
        (show x ∈ {y | 0 < signedMargin hd W k yTr σ fTr f (u n) y} from hn)
        (fun _ ↦ (1 : ℝ))).symm)

/-- **Inactive-slice sufficient condition for null zero-margin level sets**: for orthogonal $W$,
continuous kernel sections, and measurable $f$, if for almost every $y \in \mathbb{R}^d$ every
slice level set $\{z \mid f(W_1 y + W_2 z) = c\}$ is Lebesgue-null, then
$\mu_\rho(\{S^{(\beta)} = 0\}) = 0$ for all $\beta$. -/
theorem levelSet_signedMargin_ae_zero_of_slice_zero
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hk : ∀ i : Fin s, Continuous (fun y ↦ k y (yTr i))) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Measurable f)
    (hslice : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ c : ℝ, volume {z : EuclideanSpace ℝ (Fin (D - d)) | f (reconstruct hd W y z) = c} = 0)
    (β : ℝ) : (rhoMeasure ρ) {x | signedMargin hd W k yTr σ fTr f β x = 0} = 0 := by
  let Z : Set (EuclideanSpace ℝ (Fin D)) := {x | signedMargin hd W k yTr σ fTr f β x = 0}
  have hZ_meas : MeasurableSet Z :=
    (measurableSet_singleton 0).preimage (measurable_signedMargin hd W σ fTr hk hf β)
  let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)) →
      EuclideanSpace ℝ (Fin D) := fun p ↦ reconstruct hd W p.1 p.2
  have hmp : MeasurePreserving φ volume volume := measurePreserving_uncurry_reconstruct hd hW
  have hvol_Z : volume Z = 0 := by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable hZ_meas, Measure.volume_eq_prod,
      Measure.prod_apply (hZ_meas.preimage hmp.measurable)]
    have hae_zero : (fun y : EuclideanSpace ℝ (Fin d) ↦
        volume (Prod.mk y ⁻¹' (φ ⁻¹' Z))) =ᵐ[volume] 0 := hslice.mono fun y hy ↦ by
      have hsec : Prod.mk y ⁻¹' (φ ⁻¹' Z) = {z : EuclideanSpace ℝ (Fin (D - d)) |
          f (reconstruct hd W y z) = biasedGprMean k yTr σ fTr β y} := by
        ext z; simp only [Set.mem_preimage, Z, φ, Set.mem_ofPred_eq, signedMargin_def,
          activeProj_reconstruct hd hW, sub_eq_zero]; exact eq_comm
      dsimp only; rw [hsec]; exact hy (biasedGprMean k yTr σ fTr β y)
    rw [lintegral_congr_ae hae_zero]; simp
  rw [rhoMeasure_def]; exact withDensity_absolutelyContinuous volume _ hvol_Z

/-- **Continuity of `ActiveSubspace.conservativenessProb` from inactive-slice nondegeneracy**. -/
theorem continuous_conservativenessProb_of_slice_zero
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hk : ∀ i : Fin s, Continuous (fun y ↦ k y (yTr i))) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Measurable f)
    (hslice : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ c : ℝ, volume {z : EuclideanSpace ℝ (Fin (D - d)) | f (reconstruct hd W y z) = c} = 0) :
    Continuous (conservativenessProb hd W ρ k yTr σ fTr f) :=
  continuous_conservativenessProb_of_levelSet_ae_zero hd W hρ_nonneg hρ_int hk fTr hf
    (levelSet_signedMargin_ae_zero_of_slice_zero hd hW ρ hk fTr hf hslice)

/-- **Combined monotonicity, saturation, and continuity of `ActiveSubspace.conservativenessProb`**
for `ActiveSubspace.squaredExpKernel` on bounded $X$ with orthogonal $W$ and null slice levels. -/
theorem conservativenessProb_monotone_eventually_one_continuous [NeZero s]
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin D))} (hX : Bornology.IsBounded X)
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x = 1)
    (hρ_supp : ∀ x ∉ X, ρ x = 0) {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ}
    (hθ : 0 ≤ θ) (hσ : σ ≠ 0) (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ)
    (fTr : Fin s → ℝ) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f)
    (hslice : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ c : ℝ, volume {z : EuclideanSpace ℝ (Fin (D - d)) | f (reconstruct hd W y z) = c} = 0) :
    Monotone (conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f) ∧
      (∃ β₀ : ℝ, ∀ β > β₀, conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f β = 1) ∧
      Continuous (conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f) := by
  have hρ_integrable : Integrable ρ volume := integrable_of_integral_eq_one hρ_int
  obtain ⟨β₀, hβ₀⟩ := isConservativeSurrogate_and_conservativenessProb_eq_one_of_large_bias
    hd W hX hρ_nonneg hρ_int hρ_supp hθ hσ hpos fTr hf.continuousOn
  exact ⟨conservativenessProb_mono hd W hρ_nonneg hρ_integrable hpos
      (fun y i ↦ (squaredExpKernel_pos θ y (yTr i)).le) fTr f,
    ⟨β₀, fun β hβ ↦ (hβ₀ β hβ).2.2⟩,
    continuous_conservativenessProb_of_slice_zero hd hW hρ_nonneg hρ_integrable
      (fun i ↦ continuous_squaredExpKernel_left θ (yTr i)) fTr hf.measurable hslice⟩


/-- **Iterated-integral representation and continuity of `ActiveSubspace.conservativenessProb`
under a joint $(U, V)$ density**: when $(S^{(0)}(X), V(W_1^\top X))$ has a nonnegative integrable
joint density $f_{UV}$ on $\mathbb{R}^2$ under `ActiveSubspace.rhoMeasure ρ`,
$\psi(\beta) = \int_{-\infty}^\infty \int_{-\beta v}^\infty f_{UV}(u, v)\,\mathrm{d}u\,\mathrm{d}v$
and $\psi$ is continuous on $\mathbb{R}$. -/
theorem conservativenessProb_eq_iterated_integral_and_continuous_of_jointDensity
    (W : Matrix (Fin D) (Fin D) ℝ)
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hk : ∀ i : Fin s, Continuous (fun y ↦ k y (yTr i))) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Measurable f)
    {fUV : ℝ × ℝ → ℝ} (hUV_nn : ∀ p, 0 ≤ fUV p) (hUV_int : Integrable fUV volume)
    (hUV_map : Measure.map
      (fun x ↦ (signedMargin hd W k yTr σ fTr f 0 x, gprBiasGain k yTr σ (activeProj hd W x)))
      (rhoMeasure ρ) = volume.withDensity (fun p ↦ ENNReal.ofReal (fUV p))) :
    (∀ β : ℝ, conservativenessProb hd W ρ k yTr σ fTr f β =
      ∫ v : ℝ, ∫ u in Set.Ioi (-(β * v)), fUV (u, v)) ∧
    Continuous (conservativenessProb hd W ρ k yTr σ fTr f) := by
  let Φ : EuclideanSpace ℝ (Fin D) → ℝ × ℝ :=
    fun x ↦ (signedMargin hd W k yTr σ fTr f 0 x, gprBiasGain k yTr σ (activeProj hd W x))
  have hΦ_meas : Measurable Φ :=
    (measurable_signedMargin hd W σ fTr hk hf 0).prodMk
      ((continuous_gprBiasGain hk σ).comp (activeProj hd W).continuous).measurable
  refine ⟨fun β ↦ ?_, continuous_conservativenessProb_of_levelSet_ae_zero hd W hρ_nonneg hρ_int
    hk fTr hf fun β ↦ ?_⟩
  · let H : Set (ℝ × ℝ) := {p | 0 < p.1 + β * p.2}
    have hH_meas : MeasurableSet H :=
      measurableSet_Ioi.preimage (measurable_fst.add (measurable_const.mul measurable_snd))
    have hpre : {x | 0 < signedMargin hd W k yTr σ fTr f β x} = Φ ⁻¹' H := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, H, Φ]
      rw [signedMargin_eq_zero_add_mul_gprBiasGain]
    rw [conservativenessProb_def, hpre, Measure.real,
      ← Measure.map_apply hΦ_meas hH_meas, hUV_map, withDensity_apply _ hH_meas,
      ← ofReal_integral_eq_lintegral_ofReal hUV_int.restrict (Eventually.of_forall hUV_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hH_meas fun p _ ↦ hUV_nn p),
      ← integral_indicator hH_meas]
    have hprod_int : Integrable (H.indicator fUV) (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using hUV_int.indicator hH_meas
    calc
      ∫ p : ℝ × ℝ, H.indicator fUV p
        = ∫ p : ℝ × ℝ, H.indicator fUV p ∂(volume.prod volume) := by rw [Measure.volume_eq_prod]
      _ = ∫ v : ℝ, ∫ u : ℝ, H.indicator fUV (u, v) := MeasureTheory.integral_prod_symm _ hprod_int
      _ = ∫ v : ℝ, ∫ u in Set.Ioi (-(β * v)), fUV (u, v) := by
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp only; rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : -(β * v) < u
        · have hp : (u, v) ∈ H := by simp only [H, Set.mem_ofPred_eq]; linarith
          simp [hu, hp]
        · have hp : (u, v) ∉ H := by simp only [H, Set.mem_ofPred_eq]; linarith
          simp [hu, hp]
  · let L : Set (ℝ × ℝ) := {p | p.1 + β * p.2 = 0}
    have hL_meas : MeasurableSet L :=
      (measurableSet_singleton 0).preimage
        (measurable_fst.add (measurable_const.mul measurable_snd))
    have hpre : {x | signedMargin hd W k yTr σ fTr f β x = 0} = Φ ⁻¹' L := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, L, Φ]
      rw [signedMargin_eq_zero_add_mul_gprBiasGain]
    have hvol_L : (volume : Measure (ℝ × ℝ)) L = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hL_meas]
      have hsec : ∀ v : ℝ, (volume : Measure ℝ) ((fun u ↦ (u, v)) ⁻¹' L) = 0 := fun v ↦ by
        have heq : (fun u : ℝ ↦ (u, v)) ⁻¹' L = {-(β * v)} := by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, L, Set.mem_ofPred_eq]
          constructor <;> intro h <;> linarith
        rw [heq]; simp
      simp [hsec]
    rw [hpre, ← Measure.map_apply hΦ_meas hL_meas, hUV_map]
    exact withDensity_absolutelyContinuous volume _ hvol_L

end ConservativenessProbProperties

/-! ### 3. Active-Subspace Expectation Identity and Linear Bias Threshold -/

section ExpectedMarginAndLinearBias

variable {d D s : ℕ} (hd : d ≤ D)

/-- **Active-subspace expectation decomposition of `ActiveSubspace.signedMargin`**: for orthogonal
$W$, $\theta \ge 0$, nonnegative integrable $\rho$, and $f \cdot \rho$ integrable,
$\int S^{(\beta)}(x) \rho(x)\,\mathrm{d}x =
\int (\mu^{(\beta)}(y) - f_{\mathrm{AS}}(y)) p_Y(y)\,\mathrm{d}y$. -/
theorem integral_signedMargin_eq_activeSubspace
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {ρ f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_int : Integrable ρ volume) (hfρ_int : Integrable (fun x ↦ f x * ρ x) volume)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ : ℝ} (hθ : 0 ≤ θ) (σ : ℝ)
    (fTr : Fin s → ℝ) (β : ℝ) :
    ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β x * ρ x =
      ∫ y, (biasedGprMean (squaredExpKernel θ) yTr σ fTr β y -
        activeSubspaceFun hd W ρ f y) * marginalActiveDensity hd W ρ y := by
  let g := signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β
  have hgρ_int : Integrable (fun x ↦ g x * ρ x) volume := by
    rw [show (fun x ↦ g x * ρ x) = fun x ↦
        gprMean (squaredExpKernel θ) yTr σ (fTr + fun _ ↦ β) (activeProj hd W x) * ρ x -
          f x * ρ x by ext x; dsimp only [g]; rw [signedMargin_def, biasedGprMean_def, sub_mul]]
    exact (integrable_gprMean_squaredExpKernel_mul_rho hd W hρ_int hθ σ
      (fTr + fun _ ↦ β)).sub hfρ_int
  rw [← integral_activeSubspaceFun_mul_marginalActiveDensity hd hW hρ_nonneg hρ_int hgρ_int]
  have hmp := measurePreserving_uncurry_reconstruct hd hW
  let e : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d))) ≃ᵐ
      EuclideanSpace ℝ (Fin D) :=
    (MeasurableEquiv.toLp 2 _).trans (reconstructEquiv hd hW).toMeasurableEquiv
  have hρ_sl : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Integrable (fun z ↦ jointDensity hd W ρ y z) volume := by
    have hp : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)) ↦
        jointDensity hd W ρ p.1 p.2) volume := by
      simpa only [Function.comp_def, e, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
        LinearIsometryEquiv.coe_toMeasurableEquiv, reconstructEquiv_apply, jointDensity_def] using
        (hmp.integrable_comp_emb e.measurableEmbedding).mpr hρ_int
    simpa [Measure.volume_eq_prod] using hp.prod_right_ae
  have hf_sl : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Integrable (fun z ↦ f (reconstruct hd W y z) * jointDensity hd W ρ y z) volume := by
    have hp : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)) ↦
        f (reconstruct hd W p.1 p.2) * jointDensity hd W ρ p.1 p.2) volume := by
      simpa only [Function.comp_def, e, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
        LinearIsometryEquiv.coe_toMeasurableEquiv, reconstructEquiv_apply, jointDensity_def] using
        (hmp.integrable_comp_emb e.measurableEmbedding).mpr hfρ_int
    simpa [Measure.volume_eq_prod] using hp.prod_right_ae
  refine integral_congr_ae ((hρ_sl.and hf_sl).mono fun y ⟨hyρ, hyf⟩ ↦ ?_)
  dsimp only
  by_cases hpy : marginalActiveDensity hd W ρ y = 0
  · simp [hpy]
  · congr 1
    rw [activeSubspaceFun_def, activeSubspaceFun_def]
    have hdiff : (fun z ↦ g (reconstruct hd W y z) * condInactiveDensity hd W ρ y z) =
        fun z ↦ biasedGprMean (squaredExpKernel θ) yTr σ fTr β y *
          condInactiveDensity hd W ρ y z -
          f (reconstruct hd W y z) * condInactiveDensity hd W ρ y z := by
      ext z; simp only [g, signedMargin_def, activeProj_reconstruct hd hW, sub_mul]
    have hc_int : Integrable (fun z ↦ condInactiveDensity hd W ρ y z) volume := by
      simp_rw [condInactiveDensity_def]; exact hyρ.div_const _
    have hfc_int : Integrable
        (fun z ↦ f (reconstruct hd W y z) * condInactiveDensity hd W ρ y z) volume := by
      simp_rw [condInactiveDensity_def, ← mul_div_assoc]; exact hyf.div_const _
    have hint_one : ∫ z, condInactiveDensity hd W ρ y z = 1 := by
      simp_rw [condInactiveDensity_def, div_eq_mul_inv]
      rw [integral_mul_const, ← marginalActiveDensity_def, mul_inv_cancel₀ hpy]
    rw [hdiff, integral_sub (hc_int.const_mul _) hfc_int, integral_const_mul, hint_one, mul_one]

/-- Affine expectation expansion $\int S^{(\beta)}(x) \rho(x)\,\mathrm{d}x =
\int S^{(0)}(x) \rho(x)\,\mathrm{d}x + \beta \int V(W_1^\top x) \rho(x)\,\mathrm{d}x$. -/
theorem integral_signedMargin_squaredExpKernel_eq (W : Matrix (Fin D) (Fin D) ℝ)
    {ρ f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_int : Integrable ρ volume)
    (hfρ_int : Integrable (fun x ↦ f x * ρ x) volume)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ : ℝ} (hθ : 0 ≤ θ) (σ : ℝ)
    (fTr : Fin s → ℝ) (β : ℝ) :
    ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β x * ρ x =
      (∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x * ρ x) +
        β * ∫ x, gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x := by
  have h0_int : Integrable
      (fun x ↦ signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x * ρ x) volume := by
    rw [show (fun x ↦ signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x * ρ x) =
        fun x ↦ gprMean (squaredExpKernel θ) yTr σ fTr (activeProj hd W x) * ρ x - f x * ρ x by
      ext x; rw [signedMargin_def, biasedGprMean_zero, sub_mul]]
    exact (integrable_gprMean_squaredExpKernel_mul_rho hd W hρ_int hθ σ fTr).sub hfρ_int
  have hV_int : Integrable
      (fun x ↦ gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x) volume := by
    rw [show (fun x ↦ gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x) =
        fun x ↦ gprMean (squaredExpKernel θ) yTr σ (fun _ ↦ 1) (activeProj hd W x) * ρ x by
      ext x; rw [gprBiasGain_def, gprMean_def]]
    exact integrable_gprMean_squaredExpKernel_mul_rho hd W hρ_int hθ σ (fun _ ↦ 1)
  rw [show (fun x ↦ signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β x * ρ x) =
      fun x ↦ signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x * ρ x +
        β * (gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x) by
      ext x; rw [signedMargin_eq_zero_add_mul_gprBiasGain]; ring,
    integral_add h0_int (hV_int.const_mul β), integral_const_mul]

/-- **Necessary and sufficient bias inequality for target expected margin**: under precision
row-sum nonnegativity for `ActiveSubspace.squaredExpKernel` ($s \ge 1$, $\theta \ge 0$,
$\sigma \ne 0$), $\mathbb{E}_\rho[S^{(\beta)}] \ge \varepsilon$ iff
$\beta \ge (\varepsilon - \mathbb{E}_\rho[S^{(0)}]) / \mathbb{E}_\rho[V \circ W_1^\top]$. -/
theorem le_integral_signedMargin_squaredExpKernel_iff [NeZero s] (W : Matrix (Fin D) (Fin D) ℝ)
    {ρ f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x = 1)
    (hfρ_int : Integrable (fun x ↦ f x * ρ x) volume)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0)
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ)
    (fTr : Fin s → ℝ) (ε β : ℝ) :
    ε ≤ ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β x * ρ x ↔
      (ε - ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x * ρ x) /
        (∫ x, gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x) ≤ β := by
  have hV_pos := (integral_gprBiasGain_squaredExpKernel_pos hd W hρ_nonneg hρ_int hθ hσ hpos).2
  rw [integral_signedMargin_squaredExpKernel_eq hd W (integrable_of_integral_eq_one hρ_int)
    hfρ_int hθ σ fTr β, div_le_iff₀ hV_pos]
  constructor <;> intro h <;> linarith

/-- **Linear bias threshold achieving positive expected signed margin**: under precision row-sum
nonnegativity for `ActiveSubspace.squaredExpKernel` ($s \ge 1$, $\theta \ge 0$, $\sigma \ne 0$),
there exist $a > 0$ and $b \in \mathbb{R}$ such that every $\varepsilon > 0$ satisfies
$\mathbb{E}_\rho[S^{(a \varepsilon + b)}] = \varepsilon$, and every $\beta \ge a \varepsilon + b$
satisfies $\varepsilon \le \mathbb{E}_\rho[S^{(\beta)}]$. -/
theorem exists_linear_bias_integral_signedMargin_ge [NeZero s] (W : Matrix (Fin D) (Fin D) ℝ)
    {ρ f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x = 1)
    (hfρ_int : Integrable (fun x ↦ f x * ρ x) volume)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0)
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) (fTr : Fin s → ℝ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ ε > 0,
      ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f (a * ε + b) x * ρ x = ε ∧
        ∀ β ≥ a * ε + b,
          ε ≤ ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β x * ρ x ∧
            0 < ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β x * ρ x := by
  let I₀ : ℝ := ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f 0 x * ρ x
  let IV : ℝ := ∫ x, gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x) * ρ x
  have hIV_pos : 0 < IV :=
    (integral_gprBiasGain_squaredExpKernel_pos hd W hρ_nonneg hρ_int hθ hσ hpos).2
  refine ⟨IV⁻¹, -I₀ / IV, inv_pos.mpr hIV_pos, fun ε hε ↦ ?_⟩
  have hthresh : IV⁻¹ * ε + -I₀ / IV = (ε - I₀) / IV := by ring
  have heq_ε : ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr f
      (IV⁻¹ * ε + -I₀ / IV) x * ρ x = ε := by
    rw [integral_signedMargin_squaredExpKernel_eq hd W (integrable_of_integral_eq_one hρ_int)
      hfρ_int hθ σ fTr, hthresh]
    change I₀ + (ε - I₀) / IV * IV = ε; rw [div_mul_cancel₀ _ hIV_pos.ne']; ring
  refine ⟨heq_ε, fun β hβ ↦ ?_⟩
  have hge := (le_integral_signedMargin_squaredExpKernel_iff hd W hρ_nonneg hρ_int hfρ_int
    hθ hσ hpos fTr ε β).mpr (hthresh ▸ hβ)
  exact ⟨hge, hε.trans_le hge⟩

end ExpectedMarginAndLinearBias
end ActiveSubspace

end Papers.arxiv_2403_15678
