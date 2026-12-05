module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Edwin Fong, David T.
   Frazier, Jeremias Knoblauch, "Predictive performance of power posteriors", arXiv:2408.08806,
   https://arxiv.org/abs/2408.08806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Core Definitions for Predictive Performance of Power and Generalized Posteriors

Measure-theoretic foundations under standard Lean axioms for tempered generalized Bayes (Gibbs)
posteriors, centered empirical-objective posteriors, power posteriors, posterior and plug-in
predictive distributions, restricted posterior mixtures, and normalized total-variation, squared
Hellinger, and Kullback–Leibler predictive inequalities.

## Main declarations

* `Papers.arxiv_2408_08806.IsParamDivergence`, `Papers.arxiv_2408_08806.paramBall`:
  point-separating nonnegative parameter divergences $d : \Theta \times \Theta \to [0, \infty)$ and
  closed divergence balls $\{ \theta \in \Theta : d(\theta, \theta^\star) \le r \}$, specialized to
  metric spaces via `isParamDivergence_dist` and `paramBall_dist_eq_closedBall`.
* `Papers.arxiv_2408_08806.temperedLossPartition`,
  `Papers.arxiv_2408_08806.temperedLossDensity`,
  `Papers.arxiv_2408_08806.temperedLossPosterior`: generalized Bayesian (Gibbs) posteriors
  $\pi_n^{(\tau)}(\mathrm{d}\theta) \propto \exp(-\tau L(\theta))\,\pi(\mathrm{d}\theta)$ with shift
  invariance and set-probability evaluation.
* `Papers.arxiv_2408_08806.centeredGibbsPartition`,
  `Papers.arxiv_2408_08806.centeredGibbsPosterior`: centered empirical-objective Gibbs partition
  $Z_n = \int_\Theta \exp(n\tau(L_n(\theta) - L_n(\theta^\star)))\,\mathrm{d}\pi(\theta)$ and
  normalized posterior, bridged by shift invariance to uncentered Gibbs posteriors.
* `Papers.arxiv_2408_08806.powerPartition`, `Papers.arxiv_2408_08806.powerDensity`,
  `Papers.arxiv_2408_08806.powerPosterior`: power posteriors
  $\pi_n^{(\tau)}(\mathrm{d}\theta) \propto f_\theta(y)^\tau\,\pi(\mathrm{d}\theta)$ and their
  almost-everywhere positivity bridge `powerPosterior_eq_temperedLossPosterior` to negative
  log-likelihood Gibbs posteriors.
* `Papers.arxiv_2408_08806.predictiveDensity`, `Papers.arxiv_2408_08806.modelMeasure`,
  `Papers.arxiv_2408_08806.predictiveMeasure`, `Papers.arxiv_2408_08806.restrictedPosterior`:
  posterior, prior, plug-in Dirac, and restricted-event predictive densities and probability
  measures, together with Fubini normalization and the restricted-posterior density lower bound
  `mul_predictiveDensity_restrictedPosterior_le`.
* `Papers.arxiv_2408_08806.predictiveTvDist`,
  `Papers.arxiv_2408_08806.predictiveHellingerSq`: $[0, 1]$-normalized total-variation distance
  and squared Hellinger distance, Radon–Nikodym density integral formulas, Le Cam's inequality,
  mixture convexity (`predictiveTvDist_modelMeasure_predictiveMeasure_le` and
  `predictiveHellingerSq_modelMeasure_predictiveMeasure_le`), and the restricted-mixture
  Kullback–Leibler inequalities in both `ℝ≥0∞` and `ℝ`
  (`klDiv_modelMeasure_predictiveMeasure_le_lintegral_restrictedPosterior`,
  `klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem`,
  `klDiv_modelMeasure_predictiveMeasure_le_of_nnreal_bound`, and
  `toReal_klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem`).

## Source correspondence

* `tex/body.tex` (arXiv:2408.08806):
  power posterior (`eq:power-posterior`, Section 1), posterior/prior/plug-in predictive densities
  (Section 2.1), parameter divergence and divergence balls (Section 3.1), generalized Bayes
  posteriors (Section 3.3), and predictive Kullback–Leibler formulation (Section 4).
* `tex/supp.tex` (arXiv:2408.08806):
  loss-based Gibbs posterior notation (Section A.1), Hellinger–total-variation comparison and
  mixture Jensen inequality (Section A.2, lines 35–48), restricted posterior factorization and
  Kullback–Leibler mixture bound (`eq:inequality-Pintau-pAepsn` and `eq:kld`, lines 108–138), and
  centered empirical-objective Gibbs normalization (`eq:restricted_posterior_def`, lines 200–205
  and 315–317).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_08806

/-! ### Parameter divergences and closed divergence neighborhoods -/

section ParamDivergence
variable {Θ : Type*}

/-- A nonnegative point-separating parameter divergence $d : \Theta \times \Theta \to [0, \infty)$
satisfying $d(\theta, \theta') \ge 0$ and $d(\theta, \theta') = 0 \implies \theta = \theta'$. -/
structure IsParamDivergence (d : Θ → Θ → ℝ) : Prop where
  /-- Nonnegativity of the parameter divergence on all pairs. -/
  nonneg : ∀ θ θ', 0 ≤ d θ θ'
  /-- Definiteness: vanishing divergence implies equality of parameters. -/
  eq_of_eq_zero : ∀ {θ θ'}, d θ θ' = 0 → θ = θ'

/-- Characterization of `IsParamDivergence` by nonnegativity and point separation. -/
@[simp, grind =] theorem isParamDivergence_iff {d : Θ → Θ → ℝ} :
    IsParamDivergence d ↔ (∀ θ θ', 0 ≤ d θ θ') ∧ (∀ ⦃θ θ'⦄, d θ θ' = 0 → θ = θ') :=
  ⟨fun h ↦ ⟨h.nonneg, fun _ _ h0 ↦ h.eq_of_eq_zero h0⟩, fun h ↦ ⟨h.1, fun h0 ↦ h.2 h0⟩⟩
/-- Distinct parameters have strictly positive divergence under `IsParamDivergence`. -/
theorem IsParamDivergence.pos_of_ne {d : Θ → Θ → ℝ} (hd : IsParamDivergence d) {θ θ' : Θ}
    (hne : θ ≠ θ') : 0 < d θ θ' :=
  lt_of_le_of_ne (hd.nonneg θ θ') fun h0 ↦ hne (hd.eq_of_eq_zero h0.symm)
/-- Metric distance on any `MetricSpace` forms a parameter divergence. -/
theorem isParamDivergence_dist (Θ : Type*) [MetricSpace Θ] :
    IsParamDivergence (dist : Θ → Θ → ℝ) := ⟨fun _ _ ↦ dist_nonneg, dist_eq_zero.mp⟩
/-- Squared metric distance on any `MetricSpace` forms a parameter divergence. -/
theorem isParamDivergence_sq_dist (Θ : Type*) [MetricSpace Θ] :
    IsParamDivergence (fun θ θ' : Θ ↦ dist θ θ' ^ 2) :=
  ⟨fun _ _ ↦ sq_nonneg _, fun h0 ↦ dist_eq_zero.mp (sq_eq_zero_iff.mp h0)⟩

/-- Closed parameter-divergence ball $\{ \theta \in \Theta : d(\theta, \theta^\star) \le r \}$ of
radius `r` around a reference parameter `θStar`. -/
def paramBall (d : Θ → Θ → ℝ) (θStar : Θ) (r : ℝ) : Set Θ := {θ | d θ θStar ≤ r}
/-- Definitional unfolding of `paramBall`. -/
theorem paramBall_def (d : Θ → Θ → ℝ) (θStar : Θ) (r : ℝ) :
    paramBall d θStar r = {θ | d θ θStar ≤ r} := by rfl
/-- Membership characterization for `paramBall`. -/
@[simp, grind =] theorem mem_paramBall_iff {d : Θ → Θ → ℝ} {θStar θ : Θ} {r : ℝ} :
    θ ∈ paramBall d θStar r ↔ d θ θStar ≤ r := by simp [paramBall_def]
/-- Membership in the complement of `paramBall` corresponds to strict divergence excess. -/
@[grind =] theorem mem_compl_paramBall_iff {d : Θ → Θ → ℝ} {θStar θ : Θ} {r : ℝ} :
    θ ∈ (paramBall d θStar r)ᶜ ↔ r < d θ θStar := by simp [mem_paramBall_iff]
/-- Monotonicity of `paramBall` in the radius `r`. -/
theorem paramBall_mono {d : Θ → Θ → ℝ} {θStar : Θ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    paramBall d θStar r₁ ⊆ paramBall d θStar r₂ := by
  intro θ hθ; rw [mem_paramBall_iff] at hθ ⊢; exact le_trans hθ hr
/-- Measurability of `paramBall d θStar r` when `θ ↦ d θ θStar` is measurable. -/
theorem measurableSet_paramBall [MeasurableSpace Θ] {d : Θ → Θ → ℝ} {θStar : Θ}
    (hd : Measurable fun θ ↦ d θ θStar) (r : ℝ) : MeasurableSet (paramBall d θStar r) := by
  rw [paramBall_def]; exact measurableSet_le hd measurable_const
/-- Whenever $d(\theta^\star, \theta^\star) = 0$ and $r \ge 0$, `θStar ∈ paramBall d θStar r`. -/
theorem mem_paramBall_self_of_eq_zero {d : Θ → Θ → ℝ} {θStar : Θ} (h0 : d θStar θStar = 0)
    {r : ℝ} (hr : 0 ≤ r) : θStar ∈ paramBall d θStar r := by simpa [mem_paramBall_iff, h0] using hr
/-- Under `IsParamDivergence`, any negative-radius ball is empty. -/
theorem paramBall_eq_empty_of_neg {d : Θ → Θ → ℝ} (hd : IsParamDivergence d) (θStar : Θ)
    {r : ℝ} (hr : r < 0) : paramBall d θStar r = ∅ := by
  ext θ; simp only [mem_paramBall_iff, mem_empty_iff_false, iff_false, not_le]
  exact lt_of_lt_of_le hr (hd.nonneg θ θStar)
/-- Under `IsParamDivergence` with $d(\theta^\star, \theta^\star) = 0$, the zero-radius ball is
`{θStar}`. -/
theorem paramBall_eq_singleton_zero {d : Θ → Θ → ℝ} (hd : IsParamDivergence d) {θStar : Θ}
    (h0 : d θStar θStar = 0) : paramBall d θStar 0 = {θStar} := by
  ext θ; simp only [mem_paramBall_iff, mem_singleton_iff]
  exact ⟨fun hle ↦ hd.eq_of_eq_zero (le_antisymm hle (hd.nonneg θ θStar)),
    fun h ↦ by subst h; exact h0.le⟩
/-- On a `MetricSpace`, `paramBall dist θStar r` coincides with `Metric.closedBall θStar r`. -/
theorem paramBall_dist_eq_closedBall [MetricSpace Θ] (θStar : Θ) (r : ℝ) :
    paramBall (dist : Θ → Θ → ℝ) θStar r = Metric.closedBall θStar r := by
  ext θ; simp [paramBall_def, Metric.mem_closedBall]
end ParamDivergence

/-! ### Tempered Gibbs posteriors, centered Gibbs posteriors, and power posteriors -/

section TemperedAndPowerPosteriors
variable {Θ : Type*} [MeasurableSpace Θ]
/-- Partition function $Z_\pi(\tau, L) = \int_\Theta \exp(-\tau L(\theta))\,\mathrm{d}\pi(\theta)$
of the tempered generalized Bayes posterior with temperature `τ` and loss `L`. -/
noncomputable def temperedLossPartition (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) : ℝ :=
  ProbabilityTheory.gibbsPartition π (fun θ ↦ τ * L θ)
/-- Definitional unfolding of `temperedLossPartition`. -/
theorem temperedLossPartition_def (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) :
    temperedLossPartition π τ L = ProbabilityTheory.gibbsPartition π (fun θ ↦ τ * L θ) := by rfl
/-- Integral representation of `temperedLossPartition`. -/
theorem temperedLossPartition_eq_integral (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) :
    temperedLossPartition π τ L = ∫ θ, Real.exp (-(τ * L θ)) ∂π :=
  ProbabilityTheory.gibbsPartition_eq_integral π (fun θ ↦ τ * L θ)
/-- Normalized Radon–Nikodym density of the tempered generalized Bayes posterior relative to `π`. -/
noncomputable def temperedLossDensity (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) (θ : Θ) : ℝ :=
  ProbabilityTheory.gibbsDensity π (fun θ' ↦ τ * L θ') θ
/-- Definitional unfolding of `temperedLossDensity`. -/
theorem temperedLossDensity_def (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) :
    temperedLossDensity π τ L = ProbabilityTheory.gibbsDensity π (fun θ ↦ τ * L θ) := by rfl
/-- Pointwise evaluation of `temperedLossDensity`. -/
@[simp, grind =] theorem temperedLossDensity_apply (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) (θ : Θ) :
    temperedLossDensity π τ L θ = (temperedLossPartition π τ L)⁻¹ * Real.exp (-(τ * L θ)) :=
  ProbabilityTheory.gibbsDensity_apply π (fun θ' ↦ τ * L θ') θ
/-- Tempered generalized Bayes (Gibbs) posterior measure
$\pi^{(\tau)}(\mathrm{d}\theta) \propto \exp(-\tau L(\theta))\,\pi(\mathrm{d}\theta)$. -/
noncomputable def temperedLossPosterior (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) : Measure Θ :=
  ProbabilityTheory.gibbsPosterior π (fun θ ↦ τ * L θ)
/-- Definitional unfolding of `temperedLossPosterior`. -/
theorem temperedLossPosterior_def (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) :
    temperedLossPosterior π τ L = ProbabilityTheory.gibbsPosterior π (fun θ ↦ τ * L θ) := by rfl
/-- Evaluation of `temperedLossPosterior` on a measurable set `s`. -/
theorem temperedLossPosterior_apply (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) {s : Set Θ}
    (hs : MeasurableSet s) : temperedLossPosterior π τ L s =
      ∫⁻ θ in s, ENNReal.ofReal (temperedLossDensity π τ L θ) ∂π :=
  ProbabilityTheory.gibbsPosterior_apply π (fun θ ↦ τ * L θ) hs
/-- Strict positivity of `temperedLossPartition` on a nonzero prior measure `π`. -/
theorem temperedLossPartition_pos {π : Measure Θ} [NeZero π] {τ : ℝ} {L : Θ → ℝ}
    (hint : Integrable (fun θ ↦ Real.exp (-(τ * L θ))) π) :
    0 < temperedLossPartition π τ L := ProbabilityTheory.gibbsPartition_pos hint
/-- Whenever $\exp(-\tau L)$ is `π`-integrable on a nonzero prior `π`, `temperedLossPosterior` is a
probability measure. -/
theorem isProbabilityMeasure_temperedLossPosterior {π : Measure Θ} [NeZero π] {τ : ℝ} {L : Θ → ℝ}
    (hint : Integrable (fun θ ↦ Real.exp (-(τ * L θ))) π) :
    IsProbabilityMeasure (temperedLossPosterior π τ L) :=
  ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hint
/-- Real-valued probability mass of `temperedLossPosterior` on a measurable set `s`. -/
theorem temperedLossPosterior_real_apply {π : Measure Θ} {τ : ℝ} {L : Θ → ℝ} {s : Set Θ}
    (hs : MeasurableSet s) (hint : Integrable (fun θ ↦ Real.exp (-(τ * L θ))) π) :
    (temperedLossPosterior π τ L).real s =
      (∫ θ in s, Real.exp (-(τ * L θ)) ∂π) / temperedLossPartition π τ L := by
  have hZ_nn : 0 ≤ temperedLossPartition π τ L := by
    rw [temperedLossPartition_eq_integral]; exact integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hd_int : IntegrableOn (temperedLossDensity π τ L) s π := by
    rw [show temperedLossDensity π τ L =
        fun θ ↦ (temperedLossPartition π τ L)⁻¹ * Real.exp (-(τ * L θ)) from
      funext (temperedLossDensity_apply π τ L)]
    exact (hint.const_mul _).integrableOn
  have hd_nn : ∀ θ, 0 ≤ temperedLossDensity π τ L θ := fun θ ↦ by
    rw [temperedLossDensity_apply]; exact mul_nonneg (inv_nonneg.mpr hZ_nn) (Real.exp_nonneg _)
  rw [measureReal_def, temperedLossPosterior_apply π τ L hs,
    ← ofReal_integral_eq_lintegral_ofReal hd_int (ae_of_all _ hd_nn),
    ENNReal.toReal_ofReal (integral_nonneg hd_nn)]
  simp_rw [temperedLossDensity_apply, integral_const_mul, div_eq_inv_mul]
/-- Shifting the loss `L` by an additive constant `c` leaves `temperedLossPosterior` unchanged. -/
theorem temperedLossPosterior_add_const (π : Measure Θ) (τ : ℝ) (L : Θ → ℝ) (c : ℝ) :
    temperedLossPosterior π τ (fun θ ↦ L θ + c) = temperedLossPosterior π τ L := by
  rw [temperedLossPosterior_def, temperedLossPosterior_def, ProbabilityTheory.gibbsPosterior_def,
    ProbabilityTheory.gibbsPosterior_def,
    show (fun θ ↦ τ * (L θ + c)) = fun θ ↦ τ * L θ + τ * c from funext fun _ ↦ by ring,
    ProbabilityTheory.weightedGibbsPosterior_add_const]
/-- At zero temperature $\tau = 0$, the tempered posterior over a probability prior `π` recovers
`π`. -/
@[simp, grind =] theorem temperedLossPosterior_zero (π : Measure Θ) [IsProbabilityMeasure π]
    (L : Θ → ℝ) : temperedLossPosterior π 0 L = π := by
  have hZ : temperedLossPartition π 0 L = 1 := by simp [temperedLossPartition_eq_integral]
  rw [temperedLossPosterior_def, ProbabilityTheory.gibbsPosterior_def,
    ProbabilityTheory.weightedGibbsPosterior_def]
  have hd : (fun θ ↦ ENNReal.ofReal (ProbabilityTheory.weightedGibbsDensity π
      (fun _ ↦ 1) (fun θ' ↦ (0 : ℝ) * L θ') θ)) = 1 := by
    ext θ; rw [← ProbabilityTheory.gibbsDensity_def, ← temperedLossDensity_def,
      temperedLossDensity_apply, hZ]; simp
  rw [hd, withDensity_one]
/-- Centered empirical-objective partition function
$Z_n = \int_\Theta \exp(n\tau (L_n(\theta) - L_n(\theta^\star)))\,\mathrm{d}\pi(\theta)$. -/
noncomputable def centeredGibbsPartition (π : Measure Θ) (n : ℕ) (τ : ℝ) (Ln : Θ → ℝ)
    (θStar : Θ) : ℝ := ∫ θ, Real.exp ((n : ℝ) * τ * (Ln θ - Ln θStar)) ∂π
/-- Definitional unfolding of `centeredGibbsPartition`. -/
theorem centeredGibbsPartition_def (π : Measure Θ) (n : ℕ) (τ : ℝ) (Ln : Θ → ℝ) (θStar : Θ) :
    centeredGibbsPartition π n τ Ln θStar =
      ∫ θ, Real.exp ((n : ℝ) * τ * (Ln θ - Ln θStar)) ∂π := by rfl
/-- Equivalence between `centeredGibbsPartition` and `ProbabilityTheory.gibbsPartition`. -/
theorem centeredGibbsPartition_eq_gibbsPartition (π : Measure Θ) (n : ℕ) (τ : ℝ) (Ln : Θ → ℝ)
    (θStar : Θ) : centeredGibbsPartition π n τ Ln θStar =
      ProbabilityTheory.gibbsPartition π (fun θ ↦ -(n : ℝ) * τ * (Ln θ - Ln θStar)) := by
  rw [centeredGibbsPartition_def, ProbabilityTheory.gibbsPartition_eq_integral]
  congr with θ; ring_nf
/-- Nonnegativity of `centeredGibbsPartition`. -/
theorem centeredGibbsPartition_nonneg (π : Measure Θ) (n : ℕ) (τ : ℝ) (Ln : Θ → ℝ) (θStar : Θ) :
    0 ≤ centeredGibbsPartition π n τ Ln θStar := by
  rw [centeredGibbsPartition_def]; exact integral_nonneg fun _ ↦ Real.exp_nonneg _
/-- Strict positivity of `centeredGibbsPartition` on a nonzero prior `π`. -/
theorem centeredGibbsPartition_pos {π : Measure Θ} [NeZero π] {n : ℕ} {τ : ℝ} {Ln : Θ → ℝ}
    {θStar : Θ} (hint : Integrable (fun θ ↦ Real.exp ((n : ℝ) * τ * (Ln θ - Ln θStar))) π) :
    0 < centeredGibbsPartition π n τ Ln θStar := by
  rw [centeredGibbsPartition_eq_gibbsPartition]
  exact ProbabilityTheory.gibbsPartition_pos (by convert hint using 2 with θ; ring_nf)
/-- Centered empirical-objective Gibbs posterior measure with potential
$\theta \mapsto -n\tau (L_n(\theta) - L_n(\theta^\star))$. -/
noncomputable def centeredGibbsPosterior (π : Measure Θ) (n : ℕ) (τ : ℝ) (Ln : Θ → ℝ)
    (θStar : Θ) : Measure Θ :=
  ProbabilityTheory.gibbsPosterior π (fun θ ↦ -(n : ℝ) * τ * (Ln θ - Ln θStar))
/-- Definitional unfolding of `centeredGibbsPosterior`. -/
theorem centeredGibbsPosterior_def (π : Measure Θ) (n : ℕ) (τ : ℝ) (Ln : Θ → ℝ) (θStar : Θ) :
    centeredGibbsPosterior π n τ Ln θStar =
      ProbabilityTheory.gibbsPosterior π (fun θ ↦ -(n : ℝ) * τ * (Ln θ - Ln θStar)) := by rfl
/-- Explicit `withDensity` representation of `centeredGibbsPosterior` normalized by
`centeredGibbsPartition`. -/
theorem centeredGibbsPosterior_eq_withDensity (π : Measure Θ) (n : ℕ) (τ : ℝ) (Ln : Θ → ℝ)
    (θStar : Θ) : centeredGibbsPosterior π n τ Ln θStar =
      π.withDensity (fun θ ↦ ENNReal.ofReal
        (Real.exp ((n : ℝ) * τ * (Ln θ - Ln θStar)) / centeredGibbsPartition π n τ Ln θStar)) := by
  rw [centeredGibbsPosterior_def, ProbabilityTheory.gibbsPosterior_def,
    ProbabilityTheory.weightedGibbsPosterior_def]
  congr with θ
  rw [← ProbabilityTheory.gibbsDensity_def, ProbabilityTheory.gibbsDensity_apply,
    ← centeredGibbsPartition_eq_gibbsPartition, div_eq_inv_mul]
  congr 3; ring
/-- **Shift invariance of empirical-objective Gibbs posteriors**: `temperedLossPosterior` at
`-(n * τ)` coincides with `centeredGibbsPosterior π n τ Ln θStar`. -/
theorem temperedLossPosterior_neg_mul_eq_centeredGibbsPosterior (π : Measure Θ) (n : ℕ) (τ : ℝ)
    (Ln : Θ → ℝ) (θStar : Θ) :
    temperedLossPosterior π (-((n : ℝ) * τ)) Ln = centeredGibbsPosterior π n τ Ln θStar := by
  rw [temperedLossPosterior_def, centeredGibbsPosterior_def,
    ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.gibbsPosterior_def,
    show (fun θ ↦ -(n : ℝ) * τ * (Ln θ - Ln θStar)) =
      fun θ ↦ -((n : ℝ) * τ) * Ln θ + (n : ℝ) * τ * Ln θStar from funext fun _ ↦ by ring,
    ProbabilityTheory.weightedGibbsPosterior_add_const]
/-- Direct bridge from the uncentered Gibbs posterior `gibbsPosterior π (fun θ ↦ -n * τ * Ln θ)` to
the `centeredGibbsPartition`-normalized `withDensity` measure. -/
theorem gibbsPosterior_neg_mul_eq_withDensity_centeredGibbsPartition (π : Measure Θ) (n : ℕ)
    (τ : ℝ) (Ln : Θ → ℝ) (θStar : Θ) :
    ProbabilityTheory.gibbsPosterior π (fun θ ↦ -(n : ℝ) * τ * Ln θ) =
      π.withDensity (fun θ ↦ ENNReal.ofReal
        (Real.exp ((n : ℝ) * τ * (Ln θ - Ln θStar)) / centeredGibbsPartition π n τ Ln θStar)) := by
  rw [show (fun θ ↦ -(n : ℝ) * τ * Ln θ) = fun θ ↦ -((n : ℝ) * τ) * Ln θ from
      funext fun _ ↦ by ring, ← temperedLossPosterior_def,
    temperedLossPosterior_neg_mul_eq_centeredGibbsPosterior π n τ Ln θStar,
    centeredGibbsPosterior_eq_withDensity]
/-- Set-evaluation formula for `centeredGibbsPosterior` on any measurable event `s`. -/
theorem centeredGibbsPosterior_real_apply {π : Measure Θ} {n : ℕ} {τ : ℝ} {Ln : Θ → ℝ}
    {θStar : Θ} {s : Set Θ} (hs : MeasurableSet s)
    (hint : Integrable (fun θ ↦ Real.exp ((n : ℝ) * τ * (Ln θ - Ln θStar))) π) :
    (centeredGibbsPosterior π n τ Ln θStar).real s =
      (∫ θ in s, Real.exp ((n : ℝ) * τ * (Ln θ - Ln θStar)) ∂π) /
        centeredGibbsPartition π n τ Ln θStar := by
  set Z := centeredGibbsPartition π n τ Ln θStar
  have hZ_nn : 0 ≤ Z := centeredGibbsPartition_nonneg π n τ Ln θStar
  let g : Θ → ℝ := fun θ ↦ Real.exp ((n : ℝ) * τ * (Ln θ - Ln θStar)) / Z
  have hg_int : IntegrableOn g s π := (hint.div_const Z).integrableOn
  have hg_nn : ∀ θ, 0 ≤ g θ := fun _ ↦ div_nonneg (Real.exp_nonneg _) hZ_nn
  rw [centeredGibbsPosterior_eq_withDensity, measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn)]
  dsimp [g, Z]; rw [integral_div]
/-- On a nonzero prior `π`, `centeredGibbsPosterior` is a probability measure whenever the centered
exponential weight is `π`-integrable. -/
theorem isProbabilityMeasure_centeredGibbsPosterior {π : Measure Θ} [NeZero π] {n : ℕ} {τ : ℝ}
    {Ln : Θ → ℝ} {θStar : Θ}
    (hint : Integrable (fun θ ↦ Real.exp ((n : ℝ) * τ * (Ln θ - Ln θStar))) π) :
    IsProbabilityMeasure (centeredGibbsPosterior π n τ Ln θStar) := by
  rw [centeredGibbsPosterior_def]
  exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior
    (by convert hint using 2 with θ; ring_nf)
/-- Partition function $Z_\pi^{(\tau)}(\mathrm{lik}) = \int_\Theta \mathrm{lik}(\theta)^\tau
\,\mathrm{d}\pi(\theta)$ of the power posterior at temperature `τ`. -/
noncomputable def powerPartition (π : Measure Θ) (τ : ℝ) (lik : Θ → ℝ) : ℝ := ∫ θ, lik θ ^ τ ∂π
/-- Definitional unfolding of `powerPartition`. -/
theorem powerPartition_def (π : Measure Θ) (τ : ℝ) (lik : Θ → ℝ) :
    powerPartition π τ lik = ∫ θ, lik θ ^ τ ∂π := by rfl
/-- Normalized Radon–Nikodym density of the power posterior relative to the prior `π`. -/
noncomputable def powerDensity (π : Measure Θ) (τ : ℝ) (lik : Θ → ℝ) (θ : Θ) : ℝ :=
  (powerPartition π τ lik)⁻¹ * (lik θ ^ τ)
/-- Definitional unfolding of `powerDensity`. -/
theorem powerDensity_def (π : Measure Θ) (τ : ℝ) (lik : Θ → ℝ) :
    powerDensity π τ lik = fun θ ↦ (powerPartition π τ lik)⁻¹ * (lik θ ^ τ) := by rfl
/-- Pointwise evaluation of `powerDensity`. -/
@[simp, grind =] theorem powerDensity_apply (π : Measure Θ) (τ : ℝ) (lik : Θ → ℝ) (θ : Θ) :
    powerDensity π τ lik θ = (powerPartition π τ lik)⁻¹ * (lik θ ^ τ) := by rfl
/-- Power posterior measure $\pi^{(\tau)}(\mathrm{d}\theta) \propto \mathrm{lik}(\theta)^\tau
\,\pi(\mathrm{d}\theta)$ relative to prior `π`. -/
noncomputable def powerPosterior (π : Measure Θ) (τ : ℝ) (lik : Θ → ℝ) : Measure Θ :=
  π.withDensity (fun θ ↦ ENNReal.ofReal (powerDensity π τ lik θ))
/-- Definitional unfolding of `powerPosterior`. -/
theorem powerPosterior_def (π : Measure Θ) (τ : ℝ) (lik : Θ → ℝ) :
    powerPosterior π τ lik =
      π.withDensity (fun θ ↦ ENNReal.ofReal (powerDensity π τ lik θ)) := by rfl
/-- Evaluation of `powerPosterior` on a measurable set `s`. -/
theorem powerPosterior_apply (π : Measure Θ) (τ : ℝ) (lik : Θ → ℝ) {s : Set Θ}
    (hs : MeasurableSet s) :
    powerPosterior π τ lik s = ∫⁻ θ in s, ENNReal.ofReal (powerDensity π τ lik θ) ∂π := by
  rw [powerPosterior_def, withDensity_apply _ hs]

/-- **Bridge between `powerPartition` and `temperedLossPartition`** under `0 < lik` `π`-a.e. -/
theorem powerPartition_eq_temperedLossPartition {π : Measure Θ} (τ : ℝ) {lik : Θ → ℝ}
    (hlik : ∀ᵐ θ ∂π, 0 < lik θ) :
    powerPartition π τ lik = temperedLossPartition π τ (fun θ ↦ -Real.log (lik θ)) := by
  rw [powerPartition_def, temperedLossPartition_eq_integral]
  refine integral_congr_ae (hlik.mono fun θ hθ ↦ ?_)
  dsimp only; rw [Real.rpow_def_of_pos hθ]; congr 1; ring

/-- **Exact bridge from power posteriors to generalized Bayes posteriors**: when `0 < lik θ` holds
`π`-almost everywhere, `powerPosterior π τ lik` equals `temperedLossPosterior` for
$-\log\mathrm{lik}$. -/
theorem powerPosterior_eq_temperedLossPosterior {π : Measure Θ} (τ : ℝ) {lik : Θ → ℝ}
    (hlik : ∀ᵐ θ ∂π, 0 < lik θ) :
    powerPosterior π τ lik = temperedLossPosterior π τ (fun θ ↦ -Real.log (lik θ)) := by
  have hZ := powerPartition_eq_temperedLossPartition τ hlik
  rw [powerPosterior_def, temperedLossPosterior_def, ProbabilityTheory.gibbsPosterior_def,
    ProbabilityTheory.weightedGibbsPosterior_def]
  refine withDensity_congr_ae (hlik.mono fun θ hθ ↦ ?_)
  dsimp only
  rw [← ProbabilityTheory.gibbsDensity_def, ← temperedLossDensity_def, powerDensity_apply,
    temperedLossDensity_apply, hZ, Real.rpow_def_of_pos hθ]
  congr 3; ring
/-- Strict positivity of `powerPartition` on a nonzero prior `π` when `0 < lik` `π`-a.e. -/
theorem powerPartition_pos {π : Measure Θ} [NeZero π] {τ : ℝ} {lik : Θ → ℝ}
    (hlik : ∀ᵐ θ ∂π, 0 < lik θ) (hint : Integrable (fun θ ↦ lik θ ^ τ) π) :
    0 < powerPartition π τ lik := by
  rw [powerPartition_eq_temperedLossPartition τ hlik]
  refine temperedLossPartition_pos (hint.congr (hlik.mono fun θ hθ ↦ ?_))
  dsimp only; rw [Real.rpow_def_of_pos hθ]; congr 1; ring
/-- Whenever `0 < lik` `π`-almost everywhere on a nonzero prior `π` and `θ ↦ lik θ ^ τ` is
`π`-integrable, `powerPosterior π τ lik` is a probability measure. -/
theorem isProbabilityMeasure_powerPosterior {π : Measure Θ} [NeZero π] {τ : ℝ} {lik : Θ → ℝ}
    (hlik : ∀ᵐ θ ∂π, 0 < lik θ) (hint : Integrable (fun θ ↦ lik θ ^ τ) π) :
    IsProbabilityMeasure (powerPosterior π τ lik) := by
  rw [powerPosterior_eq_temperedLossPosterior τ hlik]
  refine isProbabilityMeasure_temperedLossPosterior (hint.congr (hlik.mono fun θ hθ ↦ ?_))
  dsimp only; rw [Real.rpow_def_of_pos hθ]; congr 1; ring
/-- Real-valued probability mass of `powerPosterior` on a measurable set `s`. -/
theorem powerPosterior_real_apply {π : Measure Θ} {τ : ℝ} {lik : Θ → ℝ} {s : Set Θ}
    (hs : MeasurableSet s) (hlik_nn : 0 ≤ᵐ[π] lik) (hint : Integrable (fun θ ↦ lik θ ^ τ) π) :
    (powerPosterior π τ lik).real s =
      (∫ θ in s, lik θ ^ τ ∂π) / powerPartition π τ lik := by
  have hrpow_nn : 0 ≤ᵐ[π] fun θ ↦ lik θ ^ τ :=
    hlik_nn.mono fun _ (hθ : 0 ≤ _) ↦ Real.rpow_nonneg hθ τ
  have hZ_nn : 0 ≤ powerPartition π τ lik := by
    rw [powerPartition_def]; exact integral_nonneg_of_ae hrpow_nn
  have hd_int : IntegrableOn (powerDensity π τ lik) s π := by
    rw [powerDensity_def]; exact (hint.const_mul _).integrableOn
  have hd_nn : 0 ≤ᵐ[π.restrict s] powerDensity π τ lik :=
    (ae_restrict_of_ae hrpow_nn).mono fun _ (hθ : 0 ≤ _) ↦ by
      rw [Pi.zero_apply, powerDensity_apply]; exact mul_nonneg (inv_nonneg.mpr hZ_nn) hθ
  rw [measureReal_def, powerPosterior_apply π τ lik hs,
    ← ofReal_integral_eq_lintegral_ofReal hd_int hd_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hd_nn)]
  simp_rw [powerDensity_apply, integral_const_mul, div_eq_inv_mul]
/-- At zero temperature $\tau = 0$, the power posterior over a probability prior `π` recovers `π`.
-/
@[simp, grind =] theorem powerPosterior_zero (π : Measure Θ) [IsProbabilityMeasure π]
    (lik : Θ → ℝ) : powerPosterior π 0 lik = π := by
  have hZ : powerPartition π 0 lik = 1 := by simp [powerPartition_def]
  rw [powerPosterior_def]
  have hd : (fun θ ↦ ENNReal.ofReal (powerDensity π 0 lik θ)) = 1 := by
    ext θ; simp [powerDensity_apply, hZ]
  rw [hd, withDensity_one]
end TemperedAndPowerPosteriors

/-! ### Posterior, prior, plug-in, and restricted-posterior predictive distributions -/

section PredictiveDensityPure
variable {Θ X : Type*} [MeasurableSpace Θ]
/-- Mixture predictive density $p_Q(x) = \int_\Theta f_\theta(x)\,\mathrm{d}Q(\theta)$ integrating
model predictive densities `f θ` against a parameter measure `Q`. -/
noncomputable def predictiveDensity (f : Θ → X → ℝ) (Q : Measure Θ) (x : X) : ℝ := ∫ θ, f θ x ∂Q
/-- Definitional unfolding of `predictiveDensity`. -/
theorem predictiveDensity_def (f : Θ → X → ℝ) (Q : Measure Θ) :
    predictiveDensity f Q = fun x ↦ ∫ θ, f θ x ∂Q := by rfl
/-- Pointwise evaluation of `predictiveDensity`. -/
@[simp, grind =] theorem predictiveDensity_apply (f : Θ → X → ℝ) (Q : Measure Θ) (x : X) :
    predictiveDensity f Q x = ∫ θ, f θ x ∂Q := by rfl
/-- Plug-in Dirac predictive identity on a measurable-singleton parameter space. -/
@[grind =] theorem predictiveDensity_dirac [MeasurableSingletonClass Θ] (f : Θ → X → ℝ)
    (θHat : Θ) (x : X) : predictiveDensity f (Measure.dirac θHat) x = f θHat x := by
  rw [predictiveDensity_apply, integral_dirac]
/-- Plug-in Dirac predictive identity when `θ ↦ f θ x` is measurable. -/
theorem predictiveDensity_dirac_of_measurable {f : Θ → X → ℝ} (θHat : Θ) (x : X)
    (hf : Measurable fun θ ↦ f θ x) : predictiveDensity f (Measure.dirac θHat) x = f θHat x := by
  rw [predictiveDensity_apply, integral_dirac' _ _ hf.stronglyMeasurable]
/-- Nonnegativity of `predictiveDensity` when `θ ↦ f θ x` is `Q`-a.e. nonnegative. -/
theorem predictiveDensity_nonneg_of_ae {f : Θ → X → ℝ} {Q : Measure Θ} {x : X}
    (hf_nn : 0 ≤ᵐ[Q] fun θ ↦ f θ x) : 0 ≤ predictiveDensity f Q x := by
  rw [predictiveDensity_apply]; exact integral_nonneg_of_ae hf_nn
/-- Pointwise nonnegativity of `predictiveDensity` when `f` is nonnegative. -/
theorem predictiveDensity_nonneg {f : Θ → X → ℝ} (Q : Measure Θ) {x : X}
    (hf_nn : ∀ θ, 0 ≤ f θ x) : 0 ≤ predictiveDensity f Q x := by
  rw [predictiveDensity_apply]; exact integral_nonneg hf_nn
/-- Restricted posterior measure $Q_A = Q(A)^{-1} Q|_A$ conditioned on a parameter subset `A`,
defined canonically via `ProbabilityTheory.cond Q A`. -/
noncomputable def restrictedPosterior (Q : Measure Θ) (A : Set Θ) : Measure Θ :=
  ProbabilityTheory.cond Q A
/-- Definitional unfolding of `restrictedPosterior` as `ProbabilityTheory.cond Q A`. -/
theorem restrictedPosterior_def (Q : Measure Θ) (A : Set Θ) :
    restrictedPosterior Q A = ProbabilityTheory.cond Q A := by rfl
/-- Explicit scalar-multiple restriction formula `(Q A)⁻¹ • Q.restrict A` for
`restrictedPosterior`. -/
theorem restrictedPosterior_eq_smul_restrict (Q : Measure Θ) (A : Set Θ) :
    restrictedPosterior Q A = (Q A)⁻¹ • Q.restrict A := by rfl
/-- For any finite measure `Q`, `restrictedPosterior Q A` equals
`ENNReal.ofReal (Q.real A)⁻¹ • Q.restrict A`. -/
theorem restrictedPosterior_eq_ofReal_inv_smul_restrict (Q : Measure Θ) [IsFiniteMeasure Q]
    (A : Set Θ) : restrictedPosterior Q A = ENNReal.ofReal (Q.real A)⁻¹ • Q.restrict A := by
  rw [restrictedPosterior_eq_smul_restrict]
  rcases eq_or_ne (Q A) 0 with h0 | hne
  · simp [h0, Measure.restrict_eq_zero.mpr h0, measureReal_def]
  · rw [measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hne (measure_ne_top Q A)),
      ENNReal.ofReal_toReal (measure_ne_top Q A)]
/-- Whenever `0 < Q.real A`, `restrictedPosterior Q A` is a probability measure. -/
theorem isProbabilityMeasure_restrictedPosterior {Q : Measure Θ} {A : Set Θ}
    (hA : 0 < Q.real A) : IsProbabilityMeasure (restrictedPosterior Q A) := by
  rw [restrictedPosterior_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (fun h0 ↦ by simp [measureReal_def, h0] at hA) (fun ht ↦ by simp [measureReal_def, ht] at hA)
/-- For a measurable parameter set `A`, `restrictedPosterior Q A` concentrates a.e. on `A`. -/
theorem ae_restrictedPosterior_mem {Q : Measure Θ} {A : Set Θ} (hA : MeasurableSet A) :
    ∀ᵐ θ ∂restrictedPosterior Q A, θ ∈ A := by
  rw [restrictedPosterior_def]; exact ProbabilityTheory.ae_cond_mem hA
/-- Integral formula for `predictiveDensity` under `restrictedPosterior Q A`. -/
theorem predictiveDensity_restrictedPosterior (f : Θ → X → ℝ) (Q : Measure Θ) (A : Set Θ)
    (x : X) :
    predictiveDensity f (restrictedPosterior Q A) x = (Q.real A)⁻¹ * ∫ θ in A, f θ x ∂Q := by
  rw [predictiveDensity_apply, restrictedPosterior_eq_smul_restrict, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

/-- **Fundamental restricted-posterior predictive lower bound**: for any parameter event `A` and
observation `x`, if `θ ↦ f θ x` is `Q`-a.e. nonnegative and `Q`-integrable, then
$Q(A)\,p_{Q_A}(x) \le p_Q(x)$. -/
theorem mul_predictiveDensity_restrictedPosterior_le {f : Θ → X → ℝ} {Q : Measure Θ} (A : Set Θ)
    {x : X} (hf_nn : 0 ≤ᵐ[Q] fun θ ↦ f θ x) (hf_int : Integrable (fun θ ↦ f θ x) Q) :
    Q.real A * predictiveDensity f (restrictedPosterior Q A) x ≤ predictiveDensity f Q x := by
  rw [predictiveDensity_restrictedPosterior, predictiveDensity_apply]
  rcases eq_or_ne (Q.real A) 0 with h0 | hne
  · rw [h0, zero_mul]; exact integral_nonneg_of_ae hf_nn
  · rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]; exact setIntegral_le_integral hf_int hf_nn
end PredictiveDensityPure

section ModelMeasurePure
variable {Θ X : Type*} [MeasurableSpace X]
/-- Observation-space model distribution $P_\theta(\mathrm{d}x) = f_\theta(x)\,\lambda(\mathrm{d}x)$
with density `f θ` relative to reference measure `lam`. -/
noncomputable def modelMeasure (lam : Measure X) (f : Θ → X → ℝ) (θ : Θ) : Measure X :=
  lam.withDensity (fun x ↦ ENNReal.ofReal (f θ x))
/-- Definitional unfolding of `modelMeasure`. -/
theorem modelMeasure_def (lam : Measure X) (f : Θ → X → ℝ) (θ : Θ) :
    modelMeasure lam f θ = lam.withDensity (fun x ↦ ENNReal.ofReal (f θ x)) := by rfl
/-- Evaluation of `modelMeasure` on a measurable observation event `s`. -/
theorem modelMeasure_apply (lam : Measure X) (f : Θ → X → ℝ) (θ : Θ) {s : Set X}
    (hs : MeasurableSet s) :
    modelMeasure lam f θ s = ∫⁻ x in s, ENNReal.ofReal (f θ x) ∂lam := by
  rw [modelMeasure_def, withDensity_apply _ hs]
private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : ∫ x, g x ∂μ = 1) : Integrable g μ := by
  by_contra hnot; linarith [integral_undef hnot]
private lemma isProbabilityMeasure_withDensity_of_integral_eq_one {lam : Measure X} {g : X → ℝ}
    (hg_nn : 0 ≤ᵐ[lam] g) (hg_int1 : ∫ x, g x ∂lam = 1) :
    IsProbabilityMeasure (lam.withDensity (ENNReal.ofReal ∘ g)) := by
  have hg_int : Integrable g lam := integrable_of_integral_eq_one hg_int1
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ x, ENNReal.ofReal (g x) ∂lam = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hg_int1, ENNReal.ofReal_one]
/-- Each model distribution `modelMeasure lam f θ` is a probability measure whenever `f θ` is
`lam`-almost everywhere nonnegative and integrates to `1`. -/
theorem isProbabilityMeasure_modelMeasure {lam : Measure X} {f : Θ → X → ℝ} {θ : Θ}
    (hf_nn : 0 ≤ᵐ[lam] f θ) (hf_int1 : ∫ x, f θ x ∂lam = 1) :
    IsProbabilityMeasure (modelMeasure lam f θ) := by
  rw [modelMeasure_def]; exact isProbabilityMeasure_withDensity_of_integral_eq_one hf_nn hf_int1
/-- Characterization of `IsProbabilityMeasure (modelMeasure lam f θ)` for nonnegative densities. -/
theorem isProbabilityMeasure_modelMeasure_iff {lam : Measure X} {f : Θ → X → ℝ} {θ : Θ}
    (hf_meas : AEMeasurable (f θ) lam) (hf_nn : 0 ≤ᵐ[lam] f θ) :
    IsProbabilityMeasure (modelMeasure lam f θ) ↔ ∫ x, f θ x ∂lam = 1 := by
  refine ⟨fun _ ↦ ?_, isProbabilityMeasure_modelMeasure hf_nn⟩
  have huniv : ∫⁻ x, ENNReal.ofReal (f θ x) ∂lam = 1 := by
    simpa [modelMeasure_def, withDensity_apply _ MeasurableSet.univ] using
      (IsProbabilityMeasure.measure_univ (μ := modelMeasure lam f θ))
  have hfin : HasFiniteIntegral (f θ) lam := by
    rw [hasFiniteIntegral_iff_eNorm]
    have hae : (fun x ↦ ‖f θ x‖ₑ) =ᵐ[lam] fun x ↦ ENNReal.ofReal (f θ x) :=
      hf_nn.mono fun x (hx : 0 ≤ f θ x) ↦ Real.eNorm_eq_ofReal hx
    rw [lintegral_congr_ae hae, huniv]; exact ENNReal.one_lt_top
  have hofReal := ofReal_integral_eq_lintegral_ofReal ⟨hf_meas.aestronglyMeasurable, hfin⟩ hf_nn
  rw [huniv] at hofReal
  have htoReal := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_nn), ENNReal.toReal_one] at htoReal
end ModelMeasurePure

section PredictiveMeasuresJoint
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
/-- Measurability of `predictiveDensity f Q` when `f` is jointly measurable and `Q` is `s`-finite.
-/
@[fun_prop] theorem measurable_predictiveDensity {f : Θ → X → ℝ} (Q : Measure Θ) [SFinite Q]
    (hf_meas : Measurable (Function.uncurry f)) : Measurable (predictiveDensity f Q) := by
  rw [predictiveDensity_def]; exact hf_meas.stronglyMeasurable.integral_prod_left.measurable
/-- Mixture predictive distribution $P_Q(\mathrm{d}x) = p_Q(x)\,\lambda(\mathrm{d}x)$ induced by
`predictiveDensity f Q` relative to reference measure `lam`. -/
noncomputable def predictiveMeasure (lam : Measure X) (f : Θ → X → ℝ) (Q : Measure Θ) :
    Measure X := lam.withDensity (fun x ↦ ENNReal.ofReal (predictiveDensity f Q x))
/-- Definitional unfolding of `predictiveMeasure`. -/
theorem predictiveMeasure_def (lam : Measure X) (f : Θ → X → ℝ) (Q : Measure Θ) :
    predictiveMeasure lam f Q =
      lam.withDensity (fun x ↦ ENNReal.ofReal (predictiveDensity f Q x)) := by rfl
/-- Evaluation of `predictiveMeasure` on a measurable observation event `s`. -/
theorem predictiveMeasure_apply (lam : Measure X) (f : Θ → X → ℝ) (Q : Measure Θ) {s : Set X}
    (hs : MeasurableSet s) :
    predictiveMeasure lam f Q s = ∫⁻ x in s, ENNReal.ofReal (predictiveDensity f Q x) ∂lam := by
  rw [predictiveMeasure_def, withDensity_apply _ hs]
/-- Plug-in Dirac predictive measure identity on a measurable-singleton parameter space. -/
@[simp, grind =] theorem predictiveMeasure_dirac [MeasurableSingletonClass Θ] (lam : Measure X)
    (f : Θ → X → ℝ) (θHat : Θ) :
    predictiveMeasure lam f (Measure.dirac θHat) = modelMeasure lam f θHat := by
  simp [predictiveMeasure_def, modelMeasure_def]
/-- Plug-in Dirac predictive measure identity when `f` is jointly measurable. -/
theorem predictiveMeasure_dirac_of_measurable (lam : Measure X) {f : Θ → X → ℝ} (θHat : Θ)
    (hf_meas : Measurable (Function.uncurry f)) :
    predictiveMeasure lam f (Measure.dirac θHat) = modelMeasure lam f θHat := by
  rw [predictiveMeasure_def, modelMeasure_def]; congr with x
  exact congrArg ENNReal.ofReal (predictiveDensity_dirac_of_measurable θHat x
    (hf_meas.comp (measurable_id.prodMk measurable_const)))
/-- Joint integrability of `(θ, x) ↦ f θ x` on `Q.prod lam` under finite `Q`. -/
theorem integrable_uncurry_modelDensity {lam : Measure X} [SFinite lam] {f : Θ → X → ℝ}
    (Q : Measure Θ) [IsFiniteMeasure Q] (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    Integrable (Function.uncurry f) (Q.prod lam) := by
  rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun θ ↦ integrable_of_integral_eq_one (hf_int1 θ), ?_⟩
  simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hf_nn _ _), hf_int1]
  exact integrable_const 1
/-- Under joint measurability, nonnegativity, and unit `lam`-integrals, `θ ↦ f θ x` is
`Q`-integrable for `lam`-almost every `x`. -/
theorem ae_integrable_modelDensity_param {lam : Measure X} [SFinite lam] {f : Θ → X → ℝ}
    (Q : Measure Θ) [IsFiniteMeasure Q] (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    ∀ᵐ x ∂lam, Integrable (fun θ ↦ f θ x) Q :=
  (integrable_uncurry_modelDensity Q hf_meas hf_nn hf_int1).prod_left_ae
/-- Integrability of `predictiveDensity f Q` against `lam` for any finite mixing measure `Q`. -/
theorem integrable_predictiveDensity {lam : Measure X} [SFinite lam] {f : Θ → X → ℝ}
    (Q : Measure Θ) [IsFiniteMeasure Q] (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    Integrable (predictiveDensity f Q) lam := by
  rw [predictiveDensity_def]
  exact (integrable_uncurry_modelDensity Q hf_meas hf_nn hf_int1).integral_prod_right
/-- **Fubini normalization of `predictiveDensity`**: if `Q` is a probability measure and every
`f θ` is nonnegative with unit `lam`-integral, then `∫ x, predictiveDensity f Q x ∂lam = 1`. -/
theorem integral_predictiveDensity {lam : Measure X} [SFinite lam] {f : Θ → X → ℝ}
    (Q : Measure Θ) [IsProbabilityMeasure Q] (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    ∫ x, predictiveDensity f Q x ∂lam = 1 := by
  have hint := integrable_uncurry_modelDensity Q hf_meas hf_nn hf_int1
  simp_rw [predictiveDensity_apply]; rw [← integral_integral_swap hint]; simp [hf_int1]
/-- **Probability-measure property of `predictiveMeasure`**: under joint measurability,
nonnegativity, unit `lam`-integrals, and `IsProbabilityMeasure Q`, `predictiveMeasure lam f Q` is a
probability measure on `X`. -/
theorem isProbabilityMeasure_predictiveMeasure {lam : Measure X} [SFinite lam] {f : Θ → X → ℝ}
    (Q : Measure Θ) [IsProbabilityMeasure Q] (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    IsProbabilityMeasure (predictiveMeasure lam f Q) := by
  rw [predictiveMeasure_def]
  exact isProbabilityMeasure_withDensity_of_integral_eq_one
    (ae_of_all _ fun x ↦ predictiveDensity_nonneg Q (hf_nn · x))
    (integral_predictiveDensity Q hf_meas hf_nn hf_int1)
end PredictiveMeasuresJoint

/-! ### Normalized total variation, squared Hellinger distance, and mixture / KL bounds -/

section PredictiveDivergencesPure
variable {X : Type*} [MeasurableSpace X]

/-- Normalized $[0, 1]$-valued total-variation distance
$d_{\mathrm{TV}}(\mu, \nu) = \frac{1}{2}\|\mu - \nu\|_{\mathrm{TV}}$. -/
noncomputable def predictiveTvDist (μ ν : Measure X) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν
/-- Definitional unfolding of `predictiveTvDist`. -/
theorem predictiveTvDist_def (μ ν : Measure X) :
    predictiveTvDist μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by rfl
/-- The normalized total-variation distance from any measure to itself is zero. -/
@[simp, grind =] theorem predictiveTvDist_self (μ : Measure X) : predictiveTvDist μ μ = 0 := by
  simp [predictiveTvDist_def]
/-- Symmetry of `predictiveTvDist`. -/
theorem predictiveTvDist_comm (μ ν : Measure X) :
    predictiveTvDist μ ν = predictiveTvDist ν μ := by
  rw [predictiveTvDist_def, predictiveTvDist_def, tvDist_comm]
/-- Nonnegativity of `predictiveTvDist`. -/
theorem predictiveTvDist_nonneg (μ ν : Measure X) : 0 ≤ predictiveTvDist μ ν := by
  rw [predictiveTvDist_def]; exact mul_nonneg (by positivity) tvDist_nonneg
/-- For probability measures `μ` and `ν`, `predictiveTvDist μ ν ≤ 1`. -/
theorem predictiveTvDist_le_one (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : predictiveTvDist μ ν ≤ 1 := by
  have h : tvDist μ ν ≤ 2 := tvDist_le_add.trans_eq (by simp; norm_num)
  rw [predictiveTvDist_def]; linarith
/-- Triangle inequality for `predictiveTvDist` through an intermediate finite measure `ν`. -/
theorem predictiveTvDist_triangle (μ ν ρ : Measure X) [IsFiniteMeasure ν] :
    predictiveTvDist μ ρ ≤ predictiveTvDist μ ν + predictiveTvDist ν ρ := by
  have h := tvDist_triangle μ ν ρ; simp only [predictiveTvDist_def]; linarith
/-- For finite measures `μ` and `ν`, `predictiveTvDist μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =] theorem predictiveTvDist_eq_zero_iff {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : predictiveTvDist μ ν = 0 ↔ μ = ν := by
  rw [predictiveTvDist_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    tvDist_eq_zero_iff]

/-- Eventwise probability difference bound `|μ.real s - ν.real s| ≤ predictiveTvDist μ ν` for
probability measures `μ` and `ν`. -/
theorem abs_measureReal_sub_le_predictiveTvDist (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set X} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ predictiveTvDist μ ν := by
  have heq : μ univ = ν univ := by simp
  have h2c (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] :
      etvDist a b ≤ 2 * ENNReal.ofReal (predictiveTvDist a b) := by
    rw [← ofReal_tvDist, predictiveTvDist_def, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf; exact le_rfl
  have h1 := ((etvDist_le_two_mul_iff heq (c := ENNReal.ofReal (predictiveTvDist μ ν))).mp
    (h2c μ ν)) s hs
  have h2 := ((etvDist_le_two_mul_iff heq.symm (c := ENNReal.ofReal (predictiveTvDist μ ν))).mp
    (by rw [predictiveTvDist_comm]; exact h2c ν μ)) s hs
  have hr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν s,
    ENNReal.ofReal_ne_top⟩) h1
  have hr2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s,
    ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add (measure_ne_top ν s) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (predictiveTvDist_nonneg μ ν)] at hr1
  rw [ENNReal.toReal_add (measure_ne_top μ s) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (predictiveTvDist_nonneg μ ν)] at hr2
  simp only [measureReal_def] at hr1 hr2 ⊢
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Density integral formula for `predictiveTvDist`**: for nonnegative `lam`-integrable densities
`f` and `g`, `predictiveTvDist (f dλ, g dλ) = (1 / 2) * ∫ x, |f x - g x| ∂lam`. -/
theorem predictiveTvDist_withDensity_ofReal {lam : Measure X} {f g : X → ℝ}
    (hf_int : Integrable f lam) (hg_int : Integrable g lam)
    (hf_nn : 0 ≤ᵐ[lam] f) (hg_nn : 0 ≤ᵐ[lam] g) :
    predictiveTvDist (lam.withDensity (ENNReal.ofReal ∘ f))
      (lam.withDensity (ENNReal.ofReal ∘ g)) = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂lam := by
  let fm : X → ℝ := hf_int.aemeasurable.mk f; let gm : X → ℝ := hg_int.aemeasurable.mk g
  have hfm_meas : Measurable fm := hf_int.aemeasurable.measurable_mk
  have hgm_meas : Measurable gm := hg_int.aemeasurable.measurable_mk
  have hfm_eq : f =ᵐ[lam] fm := hf_int.aemeasurable.ae_eq_mk
  have hgm_eq : g =ᵐ[lam] gm := hg_int.aemeasurable.ae_eq_mk
  have hfm_nn : 0 ≤ᵐ[lam] fm := hf_nn.mp (hfm_eq.mono fun _ h1 h2 ↦ h1 ▸ h2)
  have hgm_nn : 0 ≤ᵐ[lam] gm := hg_nn.mp (hgm_eq.mono fun _ h1 h2 ↦ h1 ▸ h2)
  have hfm_int : Integrable fm lam := hf_int.congr hfm_eq
  have hgm_int : Integrable gm lam := hg_int.congr hgm_eq
  let fp : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (fm x)
  let gp : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (gm x)
  have hμ_eq : lam.withDensity (ENNReal.ofReal ∘ f) = lam.withDensity fp :=
    withDensity_congr_ae (hfm_eq.mono fun _ h ↦ by dsimp [fp]; rw [h])
  have hν_eq : lam.withDensity (ENNReal.ofReal ∘ g) = lam.withDensity gp :=
    withDensity_congr_ae (hgm_eq.mono fun _ h ↦ by dsimp [gp]; rw [h])
  rw [hμ_eq, hν_eq, predictiveTvDist_def]; congr 1
  let μ := lam.withDensity fp; let ν := lam.withDensity gp
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hfm_int.2
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hgm_int.2
  let s : Set X := {x | fp x ≤ gp x}
  have hs : MeasurableSet s := measurableSet_le hfm_meas.ennreal_ofReal hgm_meas.ennreal_ofReal
  have h_hahn : IsHahnDecomposition μ ν s := ⟨hs,
    Measure.le_iff.mpr fun t ht ↦ by
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs), withDensity_apply _ (ht.inter hs)]
      exact setLIntegral_mono hgm_meas.ennreal_ofReal fun _ hx ↦ hx.2,
    Measure.le_iff.mpr fun t ht ↦ by
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs.compl), withDensity_apply _ (ht.inter hs.compl)]
      exact setLIntegral_mono hfm_meas.ennreal_ofReal fun _ hx ↦ le_of_not_ge hx.2⟩
  have hreal {h : X → ℝ} (hh_int : Integrable h lam) (hh_nn : 0 ≤ᵐ[lam] h)
      {t : Set X} (ht : MeasurableSet t) :
      (lam.withDensity (fun x ↦ ENNReal.ofReal (h x))).real t = ∫ x in t, h x ∂lam := by
    rw [measureReal_def, withDensity_apply _ ht,
      ← ofReal_integral_eq_lintegral_ofReal hh_int.integrableOn (ae_restrict_of_ae hh_nn),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hh_nn))]
  rw [h_hahn.tvDist_eq, hreal hgm_int hgm_nn hs, hreal hfm_int hfm_nn hs,
    hreal hfm_int hfm_nn hs.compl, hreal hgm_int hgm_nn hs.compl,
    ← integral_sub hgm_int.integrableOn hfm_int.integrableOn,
    ← integral_sub hfm_int.integrableOn hgm_int.integrableOn]
  have hs_abs : ∫ x in s, (gm x - fm x) ∂lam = ∫ x in s, |fm x - gm x| ∂lam := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hfm_nn, ae_restrict_of_ae hgm_nn]
      with x hxs (hfx : 0 ≤ fm x) (hgx : 0 ≤ gm x)
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hxs
    rw [ENNReal.toReal_ofReal hfx, ENNReal.toReal_ofReal hgx] at hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hsc_abs : ∫ x in sᶜ, (fm x - gm x) ∂lam = ∫ x in sᶜ, |fm x - gm x| ∂lam := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae hfm_nn, ae_restrict_of_ae hgm_nn]
      with x hxsc (hfx : 0 ≤ fm x) (hgx : 0 ≤ gm x)
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_not_ge hxsc)
    rw [ENNReal.toReal_ofReal hgx, ENNReal.toReal_ofReal hfx] at hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have habs_int : Integrable (fun x ↦ |fm x - gm x|) lam := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hfm_int.sub hgm_int).norm
  rw [hs_abs, hsc_abs, integral_add_compl hs habs_int]
  exact integral_congr_ae (hfm_eq.mp (hgm_eq.mono fun _ hy hx ↦ by dsimp only; rw [hx, hy]))

/-- Normalized $[0, 1]$-valued squared Hellinger distance
$d_{\mathrm{H}}(\mu, \nu)^2 = \frac{1}{2} H^2(\mu, \nu)$. -/
noncomputable def predictiveHellingerSq (μ ν : Measure X) : ℝ :=
  (1 / 2 : ℝ) * InformationTheory.hellingerSq μ ν
/-- Definitional unfolding of `predictiveHellingerSq`. -/
theorem predictiveHellingerSq_def (μ ν : Measure X) :
    predictiveHellingerSq μ ν = (1 / 2 : ℝ) * InformationTheory.hellingerSq μ ν := by rfl
/-- The normalized squared Hellinger distance from any measure to itself is zero. -/
@[simp, grind =] theorem predictiveHellingerSq_self (μ : Measure X) :
    predictiveHellingerSq μ μ = 0 := by simp [predictiveHellingerSq_def]
/-- Symmetry of `predictiveHellingerSq`. -/
theorem predictiveHellingerSq_comm (μ ν : Measure X) :
    predictiveHellingerSq μ ν = predictiveHellingerSq ν μ := by
  rw [predictiveHellingerSq_def, predictiveHellingerSq_def, hellingerSq_comm]
/-- Nonnegativity of `predictiveHellingerSq`. -/
theorem predictiveHellingerSq_nonneg (μ ν : Measure X) : 0 ≤ predictiveHellingerSq μ ν := by
  rw [predictiveHellingerSq_def]; exact mul_nonneg (by positivity) (hellingerSq_nonneg μ ν)
/-- For probability measures `μ` and `ν`, `predictiveHellingerSq μ ν ≤ 1`. -/
theorem predictiveHellingerSq_le_one (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : predictiveHellingerSq μ ν ≤ 1 := by
  have h := hellingerSq_le_two μ ν; rw [predictiveHellingerSq_def]; linarith
/-- For finite measures `μ` and `ν`, `predictiveHellingerSq μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =] theorem predictiveHellingerSq_eq_zero_iff {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : predictiveHellingerSq μ ν = 0 ↔ μ = ν := by
  rw [predictiveHellingerSq_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    hellingerSq_eq_zero_iff]
/-- **Density integral formula for `predictiveHellingerSq`** over a `σ`-finite measure `lam`. -/
theorem predictiveHellingerSq_withDensity_ofReal {lam : Measure X} [SigmaFinite lam]
    {f g : X → ℝ} (hf : AEMeasurable f lam) (hg : AEMeasurable g lam)
    (hf_nn : 0 ≤ᵐ[lam] f) (hg_nn : 0 ≤ᵐ[lam] g) :
    predictiveHellingerSq (lam.withDensity (ENNReal.ofReal ∘ f))
      (lam.withDensity (ENNReal.ofReal ∘ g)) =
      (1 / 2 : ℝ) * ∫ x, (√(f x) - √(g x)) ^ 2 ∂lam := by
  rw [predictiveHellingerSq_def]; congr 1
  exact ProbabilityTheory.hellingerSq_withDensity_ofReal hf hg hf_nn hg_nn
/-- Bridge between `predictiveHellingerSq` of `withDensity` measures and
`ProbabilityTheory.densityHellingerSq`. -/
theorem predictiveHellingerSq_eq_densityHellingerSq {lam : Measure X} [SigmaFinite lam]
    {f g : X → ℝ} (hf : AEMeasurable f lam) (hg : AEMeasurable g lam)
    (hf_nn : 0 ≤ᵐ[lam] f) (hg_nn : 0 ≤ᵐ[lam] g) :
    predictiveHellingerSq (lam.withDensity (ENNReal.ofReal ∘ f))
      (lam.withDensity (ENNReal.ofReal ∘ g)) = ProbabilityTheory.densityHellingerSq lam f g := by
  rw [predictiveHellingerSq_withDensity_ofReal hf hg hf_nn hg_nn,
    ProbabilityTheory.densityHellingerSq_def]

/-- **Le Cam's inequality** between normalized total variation and normalized squared Hellinger
distance on probability measures: $d_{\mathrm{TV}}(\mu, \nu)^2 \le 2\,d_{\mathrm{H}}(\mu, \nu)^2$.
-/
theorem predictiveTvDist_sq_le_two_mul_predictiveHellingerSq (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    predictiveTvDist μ ν ^ 2 ≤ 2 * predictiveHellingerSq μ ν := by
  have hle := tvDist_sq_le_hellingerSq_mul_four_sub μ ν
  have hnn := hellingerSq_nonneg μ ν
  have h4 : hellingerSq μ ν * (4 - hellingerSq μ ν) ≤ 4 * hellingerSq μ ν := by nlinarith
  have htv : tvDist μ ν ^ 2 ≤ 4 * hellingerSq μ ν := hle.trans h4
  rw [predictiveTvDist_def, predictiveHellingerSq_def]; linarith
/-- Square-root form of Le Cam's inequality:
$d_{\mathrm{TV}}(\mu, \nu) \le \sqrt{2\,d_{\mathrm{H}}(\mu, \nu)^2}$. -/
theorem predictiveTvDist_le_sqrt_two_mul_predictiveHellingerSq (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    predictiveTvDist μ ν ≤ √(2 * predictiveHellingerSq μ ν) := by
  rw [← Real.sqrt_sq (predictiveTvDist_nonneg μ ν)]
  exact Real.sqrt_le_sqrt (predictiveTvDist_sq_le_two_mul_predictiveHellingerSq μ ν)
/-- Density form of Le Cam's inequality for probability densities `f` and `g`:
$d_{\mathrm{TV}}(f\,\mathrm{d}\lambda, g\,\mathrm{d}\lambda)^2 \le
\int_X (\sqrt{f(x)} - \sqrt{g(x)})^2\,\mathrm{d}\lambda(x)$. -/
theorem predictiveTvDist_withDensity_ofReal_sq_le {lam : Measure X} [SigmaFinite lam]
    {f g : X → ℝ} (hf_nn : 0 ≤ᵐ[lam] f) (hg_nn : 0 ≤ᵐ[lam] g)
    (hf_int1 : ∫ x, f x ∂lam = 1) (hg_int1 : ∫ x, g x ∂lam = 1) :
    predictiveTvDist (lam.withDensity (ENNReal.ofReal ∘ f))
      (lam.withDensity (ENNReal.ofReal ∘ g)) ^ 2 ≤ ∫ x, (√(f x) - √(g x)) ^ 2 ∂lam := by
  have hf_int := integrable_of_integral_eq_one hf_int1
  have hg_int := integrable_of_integral_eq_one hg_int1
  have : IsProbabilityMeasure (lam.withDensity (ENNReal.ofReal ∘ f)) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hf_nn hf_int1
  have : IsProbabilityMeasure (lam.withDensity (ENNReal.ofReal ∘ g)) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hg_nn hg_int1
  refine (predictiveTvDist_sq_le_two_mul_predictiveHellingerSq _ _).trans_eq ?_
  rw [predictiveHellingerSq_withDensity_ofReal hf_int.aemeasurable hg_int.aemeasurable hf_nn hg_nn]
  ring
end PredictiveDivergencesPure

section MixtureAndKLBounds
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
private lemma measurable_apply_of_uncurry {f : Θ → X → ℝ} (θ : Θ)
    (hf_meas : Measurable (Function.uncurry f)) : Measurable (f θ) :=
  hf_meas.comp (measurable_const.prodMk measurable_id)
/-- Measurability of `θ ↦ predictiveTvDist (modelMeasure lam f θStar) (modelMeasure lam f θ)`. -/
theorem measurable_predictiveTvDist_modelMeasure {lam : Measure X} [SFinite lam] {f : Θ → X → ℝ}
    (θStar : Θ) (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    Measurable fun θ ↦ predictiveTvDist (modelMeasure lam f θStar) (modelMeasure lam f θ) := by
  have h_eq : (fun θ ↦ predictiveTvDist (modelMeasure lam f θStar) (modelMeasure lam f θ)) =
      fun θ ↦ (1 / 2 : ℝ) * ∫ x, |f θStar x - f θ x| ∂lam := by
    ext θ; rw [modelMeasure_def, modelMeasure_def]
    exact predictiveTvDist_withDensity_ofReal
      (integrable_of_integral_eq_one (hf_int1 θStar)) (integrable_of_integral_eq_one (hf_int1 θ))
      (ae_of_all _ (hf_nn θStar)) (ae_of_all _ (hf_nn θ))
  rw [h_eq]
  have hfStar := measurable_apply_of_uncurry θStar hf_meas
  have hsub : Measurable fun p : Θ × X ↦ |f θStar p.2 - f p.1 p.2| := by fun_prop
  exact measurable_const.mul hsub.stronglyMeasurable.integral_prod_right'.measurable
/-- Integrability of `θ ↦ predictiveTvDist (modelMeasure lam f θStar) (modelMeasure lam f θ)`
against any finite mixing measure `Q`. -/
theorem integrable_predictiveTvDist_modelMeasure {lam : Measure X} [SFinite lam] {f : Θ → X → ℝ}
    (θStar : Θ) (Q : Measure Θ) [IsFiniteMeasure Q]
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    Integrable (fun θ ↦ predictiveTvDist (modelMeasure lam f θStar) (modelMeasure lam f θ)) Q := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_predictiveTvDist_modelMeasure θStar hf_meas hf_nn hf_int1).aestronglyMeasurable ?_
  filter_upwards with θ
  have : IsProbabilityMeasure (modelMeasure lam f θStar) :=
    isProbabilityMeasure_modelMeasure (ae_of_all _ (hf_nn θStar)) (hf_int1 θStar)
  have : IsProbabilityMeasure (modelMeasure lam f θ) :=
    isProbabilityMeasure_modelMeasure (ae_of_all _ (hf_nn θ)) (hf_int1 θ)
  rw [Real.norm_of_nonneg (predictiveTvDist_nonneg _ _)]; exact predictiveTvDist_le_one _ _
/-- **Mixture convexity of `predictiveTvDist`**: for any probability mixing measure `Q` on `Θ`,
$d_{\mathrm{TV}}(P_{\theta^\star}, P_Q) \le \int_\Theta d_{\mathrm{TV}}(P_{\theta^\star}, P_\theta)
\,\mathrm{d}Q(\theta)$. -/
theorem predictiveTvDist_modelMeasure_predictiveMeasure_le {lam : Measure X} [SFinite lam]
    {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    predictiveTvDist (modelMeasure lam f θStar) (predictiveMeasure lam f Q) ≤
      ∫ θ, predictiveTvDist (modelMeasure lam f θStar) (modelMeasure lam f θ) ∂Q := by
  have hfStar_int : Integrable (f θStar) lam := integrable_of_integral_eq_one (hf_int1 θStar)
  have hp_int : Integrable (predictiveDensity f Q) lam :=
    integrable_predictiveDensity Q hf_meas hf_nn hf_int1
  conv_lhs =>
    rw [modelMeasure_def, predictiveMeasure_def,
      show (fun x ↦ ENNReal.ofReal (f θStar x)) = ENNReal.ofReal ∘ f θStar from rfl,
      show (fun x ↦ ENNReal.ofReal (predictiveDensity f Q x)) =
        ENNReal.ofReal ∘ predictiveDensity f Q from rfl,
      predictiveTvDist_withDensity_ofReal hfStar_int hp_int (ae_of_all _ (hf_nn θStar))
        (ae_of_all _ fun x ↦ predictiveDensity_nonneg Q (hf_nn · x))]
  let g : Θ → X → ℝ := fun θ x ↦ |f θStar x - f θ x|
  have hfStar_meas : Measurable (f θStar) := hf_meas.comp (measurable_const.prodMk measurable_id)
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable fun p : Θ × X ↦ |f θStar p.2 - f p.1 p.2|; fun_prop
  have hg_int : Integrable (Function.uncurry g) (Q.prod lam) := by
    refine ((hfStar_int.comp_snd Q).add
      (integrable_uncurry_modelDensity Q hf_meas hf_nn hf_int1)).mono'
      hg_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    change ‖|f θStar p.2 - f p.1 p.2|‖ ≤ f θStar p.2 + f p.1 p.2
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hf_nn θStar p.2), abs_of_nonneg (hf_nn p.1 p.2)])
  have hlhs_int : Integrable (fun x ↦ |f θStar x - predictiveDensity f Q x|) lam := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hfStar_int.sub hp_int).norm
  have hpt : ∀ᵐ x ∂lam, |f θStar x - predictiveDensity f Q x| ≤ ∫ θ, g θ x ∂Q := by
    filter_upwards [ae_integrable_modelDensity_param Q hf_meas hf_nn hf_int1] with x hx_int
    have hconst : f θStar x = ∫ _, f θStar x ∂Q := by simp
    have hsub_eq : ∫ θ, (f θStar x - f θ x) ∂Q = (∫ _, f θStar x ∂Q) - ∫ θ, f θ x ∂Q :=
      integral_sub (integrable_const _) hx_int
    calc |f θStar x - predictiveDensity f Q x|
        = |∫ θ, (f θStar x - f θ x) ∂Q| := by rw [predictiveDensity_apply, hsub_eq, ← hconst]
      _ ≤ ∫ θ, |f θStar x - f θ x| ∂Q := abs_integral_le_integral_abs
  have hle := integral_mono_ae hlhs_int hg_int.integral_prod_right hpt
  calc (1 / 2 : ℝ) * ∫ x, |f θStar x - predictiveDensity f Q x| ∂lam
      ≤ (1 / 2 : ℝ) * ∫ x, (∫ θ, g θ x ∂Q) ∂lam := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ∫ θ, (1 / 2 : ℝ) * (∫ x, |f θStar x - f θ x| ∂lam) ∂Q := by
        rw [← integral_integral_swap hg_int, ← integral_const_mul]
    _ = ∫ θ, predictiveTvDist (modelMeasure lam f θStar) (modelMeasure lam f θ) ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only; rw [modelMeasure_def, modelMeasure_def]
        exact (predictiveTvDist_withDensity_ofReal hfStar_int
          (integrable_of_integral_eq_one (hf_int1 θ))
          (ae_of_all _ (hf_nn θStar)) (ae_of_all _ (hf_nn θ))).symm
private lemma integrable_sqrt_of_nonneg {Q : Measure Θ} [IsFiniteMeasure Q]
    {g : Θ → ℝ} (hg_nn : ∀ θ, 0 ≤ g θ) (hg_int : Integrable g Q) :
    Integrable (fun θ ↦ √(g θ)) Q := by
  have hdom : Integrable (fun θ ↦ (1 + g θ) / 2) Q := by
    simpa only [Pi.add_apply] using ((integrable_const (1 : ℝ)).add hg_int).div_const 2
  refine hdom.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : 0 ≤ (√(g θ) - 1) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt (hg_nn θ)] at hsq; linarith
private lemma sq_sqrt_sub_sqrt_integral_le {Q : Measure Θ} [IsProbabilityMeasure Q]
    {a : ℝ} (ha : 0 ≤ a) {g : Θ → ℝ} (hg_nn : ∀ θ, 0 ≤ g θ) (hg_int : Integrable g Q) :
    (√a - √(∫ θ, g θ ∂Q)) ^ 2 ≤ ∫ θ, (√a - √(g θ)) ^ 2 ∂Q := by
  have hsqrt_int := integrable_sqrt_of_nonneg hg_nn hg_int
  set m := ∫ θ, √(g θ) ∂Q
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hcs : m ≤ √(∫ θ, g θ ∂Q) := by
    have h1 : Integrable (fun θ ↦ g θ - 2 * m * √(g θ)) Q :=
      hg_int.sub (hsqrt_int.const_mul (2 * m))
    have h0 : 0 ≤ ∫ θ, ((g θ - 2 * m * √(g θ)) + m ^ 2) ∂Q := by
      have heq : (fun θ ↦ (g θ - 2 * m * √(g θ)) + m ^ 2) = fun θ ↦ (√(g θ) - m) ^ 2 := by
        ext θ; rw [sub_sq, Real.sq_sqrt (hg_nn θ)]; ring
      rw [heq]; exact integral_nonneg fun _ ↦ sq_nonneg _
    rw [integral_add h1 (integrable_const (m ^ 2)),
      integral_sub hg_int (hsqrt_int.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
    rw [← Real.sqrt_sq hm_nn]
    exact Real.sqrt_le_sqrt (by change 0 ≤ (∫ θ, g θ ∂Q) - 2 * m * m + m ^ 2 at h0; linarith)
  have h2 : Integrable (fun θ ↦ a + g θ) Q := (integrable_const a).add hg_int
  have hexp_rhs : (fun θ ↦ (√a - √(g θ)) ^ 2) = fun θ ↦ (a + g θ) - 2 * √a * √(g θ) := by
    ext θ; rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt (hg_nn θ)]; ring
  rw [hexp_rhs, integral_sub h2 (hsqrt_int.const_mul (2 * √a)),
    integral_add (integrable_const a) hg_int, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt (integral_nonneg hg_nn)]
  have hmul := mul_le_mul_of_nonneg_left hcs (mul_nonneg (by positivity : (0 : ℝ) ≤ 2)
    (Real.sqrt_nonneg a))
  change a - 2 * √a * √(∫ θ, g θ ∂Q) + ∫ θ, g θ ∂Q ≤ a + ∫ θ, g θ ∂Q - 2 * √a * m
  linarith
/-- Measurability of `θ ↦ predictiveHellingerSq (modelMeasure lam f θStar) (modelMeasure lam f θ)`.
-/
theorem measurable_predictiveHellingerSq_modelMeasure {lam : Measure X} [SigmaFinite lam]
    {f : Θ → X → ℝ} (θStar : Θ) (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) :
    Measurable fun θ ↦
      predictiveHellingerSq (modelMeasure lam f θStar) (modelMeasure lam f θ) := by
  have hfStar_meas : Measurable (f θStar) := hf_meas.comp (measurable_const.prodMk measurable_id)
  have h_eq : (fun θ ↦ predictiveHellingerSq (modelMeasure lam f θStar) (modelMeasure lam f θ)) =
      fun θ ↦ (1 / 2 : ℝ) * ∫ x, (√(f θStar x) - √(f θ x)) ^ 2 ∂lam := by
    ext θ; rw [modelMeasure_def, modelMeasure_def]
    have hfθ_meas : Measurable (f θ) := hf_meas.comp (measurable_const.prodMk measurable_id)
    exact predictiveHellingerSq_withDensity_ofReal hfStar_meas.aemeasurable hfθ_meas.aemeasurable
      (ae_of_all _ (hf_nn θStar)) (ae_of_all _ (hf_nn θ))
  rw [h_eq]
  have hsub : Measurable fun p : Θ × X ↦ (√(f θStar p.2) - √(f p.1 p.2)) ^ 2 := by fun_prop
  exact measurable_const.mul hsub.stronglyMeasurable.integral_prod_right'.measurable
/-- Integrability of `θ ↦ predictiveHellingerSq (modelMeasure lam f θStar) (modelMeasure lam f θ)`
against any finite mixing measure `Q`. -/
theorem integrable_predictiveHellingerSq_modelMeasure {lam : Measure X} [SigmaFinite lam]
    {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ) [IsFiniteMeasure Q]
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    Integrable (fun θ ↦
      predictiveHellingerSq (modelMeasure lam f θStar) (modelMeasure lam f θ)) Q := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_predictiveHellingerSq_modelMeasure θStar hf_meas hf_nn).aestronglyMeasurable ?_
  filter_upwards with θ
  have : IsProbabilityMeasure (modelMeasure lam f θStar) :=
    isProbabilityMeasure_modelMeasure (ae_of_all _ (hf_nn θStar)) (hf_int1 θStar)
  have : IsProbabilityMeasure (modelMeasure lam f θ) :=
    isProbabilityMeasure_modelMeasure (ae_of_all _ (hf_nn θ)) (hf_int1 θ)
  rw [Real.norm_of_nonneg (predictiveHellingerSq_nonneg _ _)]
  exact predictiveHellingerSq_le_one _ _

/-- **Mixture Jensen inequality for `predictiveHellingerSq`**: for any probability mixing measure
`Q` on `Θ`, $d_{\mathrm{H}}(P_{\theta^\star}, P_Q)^2 \le
\int_\Theta d_{\mathrm{H}}(P_{\theta^\star}, P_\theta)^2\,\mathrm{d}Q(\theta)$. -/
theorem predictiveHellingerSq_modelMeasure_predictiveMeasure_le {lam : Measure X} [SigmaFinite lam]
    {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    predictiveHellingerSq (modelMeasure lam f θStar) (predictiveMeasure lam f Q) ≤
      ∫ θ, predictiveHellingerSq (modelMeasure lam f θStar) (modelMeasure lam f θ) ∂Q := by
  have hfStar_meas := measurable_apply_of_uncurry θStar hf_meas
  have hfStar_int := integrable_of_integral_eq_one (hf_int1 θStar)
  have hp_meas := measurable_predictiveDensity Q hf_meas
  have hp_int := integrable_predictiveDensity Q hf_meas hf_nn hf_int1
  conv_lhs =>
    rw [modelMeasure_def, predictiveMeasure_def,
      show (fun x ↦ ENNReal.ofReal (f θStar x)) = ENNReal.ofReal ∘ f θStar from rfl,
      show (fun x ↦ ENNReal.ofReal (predictiveDensity f Q x)) =
        ENNReal.ofReal ∘ predictiveDensity f Q from rfl,
      predictiveHellingerSq_withDensity_ofReal hfStar_meas.aemeasurable hp_meas.aemeasurable
        (ae_of_all _ (hf_nn θStar)) (ae_of_all _ fun x ↦ predictiveDensity_nonneg Q (hf_nn · x))]
  let g : Θ → X → ℝ := fun θ x ↦ (√(f θStar x) - √(f θ x)) ^ 2
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable fun p : Θ × X ↦ (√(f θStar p.2) - √(f p.1 p.2)) ^ 2; fun_prop
  have hg_int : Integrable (Function.uncurry g) (Q.prod lam) := by
    refine (((hfStar_int.comp_snd Q).add
      (integrable_uncurry_modelDensity Q hf_meas hf_nn hf_int1)).const_mul 2).mono'
      hg_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    change ‖(√(f θStar p.2) - √(f p.1 p.2)) ^ 2‖ ≤ 2 * (f θStar p.2 + f p.1 p.2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum : 0 ≤ (√(f θStar p.2) + √(f p.1 p.2)) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (hf_nn θStar p.2), Real.sq_sqrt (hf_nn p.1 p.2)]
    rw [add_sq, Real.sq_sqrt (hf_nn θStar p.2), Real.sq_sqrt (hf_nn p.1 p.2)] at hsum; linarith
  have hlhs_int : Integrable (fun x ↦ (√(f θStar x) - √(predictiveDensity f Q x)) ^ 2) lam := by
    refine ((hfStar_int.add hp_int).const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have hsum : 0 ≤ (√(f θStar x) + √(predictiveDensity f Q x)) ^ 2 := sq_nonneg _
    have hp_nn : 0 ≤ predictiveDensity f Q x := predictiveDensity_nonneg Q (hf_nn · x)
    rw [sub_sq, Real.sq_sqrt (hf_nn θStar x), Real.sq_sqrt hp_nn]
    rw [add_sq, Real.sq_sqrt (hf_nn θStar x), Real.sq_sqrt hp_nn] at hsum; linarith
  have hpt : ∀ᵐ x ∂lam,
      (√(f θStar x) - √(predictiveDensity f Q x)) ^ 2 ≤ ∫ θ, g θ x ∂Q := by
    filter_upwards [ae_integrable_modelDensity_param Q hf_meas hf_nn hf_int1] with x hx_int
    exact sq_sqrt_sub_sqrt_integral_le (hf_nn θStar x) (hf_nn · x) hx_int
  have hle := integral_mono_ae hlhs_int hg_int.integral_prod_right hpt
  calc (1 / 2 : ℝ) * ∫ x, (√(f θStar x) - √(predictiveDensity f Q x)) ^ 2 ∂lam
      ≤ (1 / 2 : ℝ) * ∫ x, (∫ θ, g θ x ∂Q) ∂lam := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ∫ θ, (1 / 2 : ℝ) * (∫ x, (√(f θStar x) - √(f θ x)) ^ 2 ∂lam) ∂Q := by
        rw [← integral_integral_swap hg_int, ← integral_const_mul]
    _ = ∫ θ, predictiveHellingerSq (modelMeasure lam f θStar) (modelMeasure lam f θ) ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only; rw [modelMeasure_def, modelMeasure_def]
        have hfθ_meas : Measurable (f θ) := hf_meas.comp (measurable_const.prodMk measurable_id)
        exact (predictiveHellingerSq_withDensity_ofReal hfStar_meas.aemeasurable
          hfθ_meas.aemeasurable (ae_of_all _ (hf_nn θStar)) (ae_of_all _ (hf_nn θ))).symm

private noncomputable def klPerspectiveENNReal (u v : ℝ) : ℝ≥0∞ :=
  if v ≤ 0 then (if u ≤ 0 then 0 else ∞)
  else ENNReal.ofReal (v * InformationTheory.klFun (u / v))
private lemma measurable_klPerspectiveENNReal :
    Measurable fun p : ℝ × ℝ ↦ klPerspectiveENNReal p.1 p.2 :=
  Measurable.ite (measurableSet_le measurable_snd measurable_const)
    (Measurable.ite (measurableSet_le measurable_fst measurable_const)
      measurable_const measurable_const) (by fun_prop)
private lemma klPerspectiveENNReal_zero_left {v : ℝ} (hv : 0 ≤ v) :
    klPerspectiveENNReal 0 v = ENNReal.ofReal v := by
  dsimp [klPerspectiveENNReal]
  by_cases hv0 : v ≤ 0
  · rw [ite_eq_left hv0, ite_eq_left le_rfl, le_antisymm hv0 hv, ENNReal.ofReal_zero]
  · rw [ite_eq_right hv0, zero_div, klFun_zero, mul_one]

private lemma klDiv_withDensity_eq_lintegral_klPerspectiveENNReal {lam : Measure X}
    [SigmaFinite lam] {u v : X → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu_int : Integrable u lam) (hv_int : Integrable v lam) :
    InformationTheory.klDiv (lam.withDensity (fun x ↦ ENNReal.ofReal (u x)))
      (lam.withDensity (fun x ↦ ENNReal.ofReal (v x))) =
      ∫⁻ x, klPerspectiveENNReal (u x) (v x) ∂lam := by
  let μ := lam.withDensity (fun x ↦ ENNReal.ofReal (u x))
  let ν := lam.withDensity (fun x ↦ ENNReal.ofReal (v x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hu_int.2
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hv_int.2
  by_cases hμν : μ ≪ ν
  · have hS0 : ν {x | v x ≤ 0} = 0 := by
      rw [withDensity_apply _ (measurableSet_le hv_meas measurable_const),
        lintegral_eq_zero_iff hv_meas.ennreal_ofReal]
      filter_upwards [ae_restrict_mem (measurableSet_le hv_meas measurable_const)] with _ hx
      exact ENNReal.ofReal_eq_zero.mpr hx
    have hμS0 : μ {x | v x ≤ 0} = 0 := hμν hS0
    have hac_ae : ∀ᵐ x ∂lam, v x ≤ 0 → u x ≤ 0 := by
      rw [withDensity_apply _ (measurableSet_le hv_meas measurable_const),
        lintegral_eq_zero_iff hu_meas.ennreal_ofReal, Filter.EventuallyEq,
        ae_restrict_iff' (measurableSet_le hv_meas measurable_const)] at hμS0
      filter_upwards [hμS0] with _ hx hvx using ENNReal.ofReal_eq_zero.mp (hx hvx)
    rw [klDiv_eq_lintegral_klFun_of_ac hμν,
      lintegral_withDensity_eq_lintegral_mul lam hv_meas.ennreal_ofReal (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [hac_ae, Measure.rnDeriv_mul_rnDeriv (κ := lam) hμν,
      Measure.rnDeriv_withDensity lam hu_meas.ennreal_ofReal,
      Measure.rnDeriv_withDensity lam hv_meas.ennreal_ofReal] with x hac hchain hrn_u hrn_v
    rw [Pi.mul_apply]; dsimp [klPerspectiveENNReal]
    by_cases hvx : v x ≤ 0
    · rw [ite_eq_left hvx, ite_eq_left (hac hvx), ENNReal.ofReal_eq_zero.mpr hvx, zero_mul]
    · rw [ite_eq_right hvx]
      have hv_pos : 0 < v x := lt_of_not_ge hvx
      have hprod : μ.rnDeriv ν x * ENNReal.ofReal (v x) = ENNReal.ofReal (u x) := by
        rw [Pi.mul_apply, hrn_u, hrn_v] at hchain; exact hchain
      have htoReal : (μ.rnDeriv ν x).toReal = u x / v x := by
        have h1 := congrArg ENNReal.toReal hprod
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hv_nn x),
          ENNReal.toReal_ofReal (hu_nn x)] at h1
        exact eq_div_of_mul_eq hv_pos.ne' h1
      rw [htoReal, ← ENNReal.ofReal_mul (hv_nn x)]
  · rw [klDiv_of_not_ac hμν]; symm; by_contra hlt
    let Bad : Set X := {x | v x ≤ 0 ∧ ¬ u x ≤ 0}
    have hBad_meas : MeasurableSet Bad := (measurableSet_le hv_meas measurable_const).inter
      (measurableSet_le hu_meas measurable_const).compl
    have hBad_top : ∫⁻ x in Bad, klPerspectiveENNReal (u x) (v x) ∂lam = ∞ * lam Bad := by
      have hcongr : EqOn (fun x ↦ klPerspectiveENNReal (u x) (v x)) (fun _ ↦ (∞ : ℝ≥0∞)) Bad :=
        fun _ hx ↦ by dsimp [klPerspectiveENNReal]; rw [ite_eq_left hx.1, ite_eq_right hx.2]
      rw [setLIntegral_congr_fun hBad_meas hcongr, lintegral_const, Measure.restrict_apply_univ]
    have hle_top : ∞ * lam Bad < ∞ :=
      hBad_top ▸ (setLIntegral_le_lintegral Bad _).trans_lt (lt_top_iff_ne_top.mpr hlt)
    have hBad0 : lam Bad = 0 := by
      by_contra hne; rw [ENNReal.top_mul hne] at hle_top; exact lt_irrefl ∞ hle_top
    refine hμν (Measure.AbsolutelyContinuous.mk fun E _ hνE ↦ ?_)
    let T := toMeasurable ν E
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable ν E
    have hνT : ν T = 0 := by rw [measure_toMeasurable, hνE]
    rw [withDensity_apply _ hT_meas, lintegral_eq_zero_iff hv_meas.ennreal_ofReal] at hνT
    have hBad_T : ∀ᵐ x ∂lam.restrict T, x ∉ Bad :=
      ae_restrict_of_ae (by rw [ae_iff]; convert hBad0 using 2; ext x; simp)
    have hμT : μ T = 0 := by
      rw [withDensity_apply _ hT_meas, lintegral_eq_zero_iff hu_meas.ennreal_ofReal]
      filter_upwards [hνT, hBad_T] with x hvx hxBad
      have hv0 : v x ≤ 0 := ENNReal.ofReal_eq_zero.mp hvx
      exact ENNReal.ofReal_eq_zero.mpr (by by_contra hnu; exact hxBad ⟨hv0, hnu⟩)
    exact measure_mono_null (subset_toMeasurable ν E) hμT

private lemma affine_le_mul_klFun_div {u V v : ℝ} (hu : 0 < u) (hV : 0 < V) (hv : 0 < v) :
    u * Real.log (u / V) + v * (1 - u / V) ≤ v * InformationTheory.klFun (u / v) := by
  have hdiff : v * InformationTheory.klFun (u / v) - (u * Real.log (u / V) + v * (1 - u / V)) =
      (u * v / V) * InformationTheory.klFun (V / v) := by
    have := hu.ne'; have := hV.ne'; have := hv.ne'
    rw [klFun_apply, klFun_apply, Real.log_div hu.ne' hv.ne', Real.log_div hu.ne' hV.ne',
      Real.log_div hV.ne' hv.ne']
    field_simp; ring
  linarith [mul_nonneg (by positivity : 0 ≤ u * v / V) (klFun_nonneg (div_nonneg hV.le hv.le))]

private lemma klPerspectiveENNReal_integral_le_lintegral {μΘ : Measure Θ}
    [IsProbabilityMeasure μΘ] {u : ℝ} (hu : 0 ≤ u) {v : Θ → ℝ}
    (hv_nn : ∀ θ, 0 ≤ v θ) (hv_int : Integrable v μΘ) :
    klPerspectiveENNReal u (∫ θ, v θ ∂μΘ) ≤ ∫⁻ θ, klPerspectiveENNReal u (v θ) ∂μΘ := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · rw [klPerspectiveENNReal_zero_left (integral_nonneg hv_nn),
      ofReal_integral_eq_lintegral_ofReal hv_int (ae_of_all _ hv_nn)]
    exact (lintegral_congr fun θ ↦ (klPerspectiveENNReal_zero_left (hv_nn θ)).symm).le
  set V := ∫ θ, v θ ∂μΘ
  rcases (integral_nonneg hv_nn : 0 ≤ V).eq_or_lt with hV0 | hV_pos
  · have hv_ae0 : v =ᵐ[μΘ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hv_nn) hv_int).mp hV0.symm
    have htop : ∀ᵐ θ ∂μΘ, klPerspectiveENNReal u (v θ) = ∞ := by
      filter_upwards [hv_ae0] with θ (hθ : v θ = 0)
      dsimp [klPerspectiveENNReal]; rw [hθ, ite_eq_left le_rfl, ite_eq_right (not_le.mpr hu_pos)]
    rw [lintegral_congr_ae htop, lintegral_const, measure_univ, mul_one]; exact le_top
  by_cases hrhs_top : (∫⁻ θ, klPerspectiveENNReal u (v θ) ∂μΘ) = ∞
  · rw [hrhs_top]; exact le_top
  have hv_pos_ae : ∀ᵐ θ ∂μΘ, 0 < v θ := by
    let Z0 : Set Θ := {θ | v θ ≤ 0}
    have hZ0_null : NullMeasurableSet Z0 μΘ :=
      nullMeasurableSet_le hv_int.aemeasurable aemeasurable_const
    have hZ0_top : ∫⁻ θ in Z0, klPerspectiveENNReal u (v θ) ∂μΘ = ∞ * μΘ Z0 := by
      have hcongr : ∀ᵐ θ ∂μΘ.restrict Z0, klPerspectiveENNReal u (v θ) = ∞ := by
        filter_upwards [ae_restrict_mem₀ hZ0_null] with θ (hθ : v θ ≤ 0)
        dsimp [klPerspectiveENNReal]; rw [ite_eq_left hθ, ite_eq_right (not_le.mpr hu_pos)]
      rw [lintegral_congr_ae hcongr, lintegral_const, Measure.restrict_apply_univ]
    have hlt : ∞ * μΘ Z0 < ∞ :=
      hZ0_top ▸ (setLIntegral_le_lintegral Z0 _).trans_lt (lt_top_iff_ne_top.mpr hrhs_top)
    have hμZ0 : μΘ Z0 = 0 := by
      by_contra hne; rw [ENNReal.top_mul hne] at hlt; exact lt_irrefl ∞ hlt
    rw [ae_iff]; convert hμZ0 using 2; ext θ; simp [Z0]
  let g : Θ → ℝ := fun θ ↦ v θ * InformationTheory.klFun (u / v θ)
  have hg_ae_eq : (fun θ ↦ klPerspectiveENNReal u (v θ)) =ᵐ[μΘ] fun θ ↦ ENNReal.ofReal (g θ) := by
    filter_upwards [hv_pos_ae] with θ hθ
    dsimp [klPerspectiveENNReal, g]; rw [ite_eq_right (not_le.mpr hθ)]
  let vm : Θ → ℝ := hv_int.aemeasurable.mk v
  have hvm_meas : Measurable vm := hv_int.aemeasurable.measurable_mk
  have hg_meas : AEStronglyMeasurable g μΘ := by
    have hgm : Measurable fun θ ↦ vm θ * InformationTheory.klFun (u / vm θ) := by fun_prop
    exact hgm.aestronglyMeasurable.congr
      (hv_int.aemeasurable.ae_eq_mk.symm.mono fun θ hθ ↦ by dsimp only [g, vm]; rw [hθ])
  have hg_nn : 0 ≤ᵐ[μΘ] g :=
    ae_of_all _ fun θ ↦ mul_nonneg (hv_nn θ) (klFun_nonneg (div_nonneg hu_pos.le (hv_nn θ)))
  have hg_int : Integrable g μΘ := (lintegral_ofReal_ne_top_iff_integrable hg_meas hg_nn).mp
    (by rwa [← lintegral_congr_ae hg_ae_eq])
  rw [lintegral_congr_ae hg_ae_eq, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  dsimp [klPerspectiveENNReal]; rw [ite_eq_right (not_le.mpr hV_pos)]
  refine ENNReal.ofReal_le_ofReal ?_
  have haff_int : Integrable (fun θ ↦ u * Real.log (u / V) + v θ * (1 - u / V)) μΘ :=
    (integrable_const _).add (hv_int.mul_const _)
  have hint_le := integral_mono_ae haff_int hg_int
    (hv_pos_ae.mono fun _ hθ ↦ affine_le_mul_klFun_div hu_pos hV_pos hθ)
  rw [integral_add (integrable_const _) (hv_int.mul_const _), integral_const, integral_mul_const,
    probReal_univ, smul_eq_mul, one_mul] at hint_le
  have hdiv : V * (u / V) = u := mul_div_cancel₀ u hV_pos.ne'
  refine le_trans (le_of_eq ?_) hint_le
  rw [klFun_apply]
  change V * (u / V * Real.log (u / V) + 1 - u / V) = u * Real.log (u / V) + V * (1 - u / V)
  linear_combination hdiv * Real.log (u / V)

private lemma klPerspectiveENNReal_domination {u v₁ v₂ c : ℝ} (hu : 0 ≤ u) (hv₁ : 0 ≤ v₁)
    (hv₂ : 0 ≤ v₂) (hc_pos : 0 < c) (hc_le1 : c ≤ 1) (hdom : c * v₁ ≤ v₂) :
    klPerspectiveENNReal u v₂ + ENNReal.ofReal v₁ ≤
      klPerspectiveENNReal u v₁ + ENNReal.ofReal (u * (-Real.log c)) + ENNReal.ofReal v₂ := by
  have hlogc_nn : 0 ≤ -Real.log c := neg_nonneg.mpr (Real.log_nonpos hc_pos.le hc_le1)
  rcases hv₁.eq_or_lt with rfl | hv₁_pos
  · rcases hu.eq_or_lt with rfl | hu_pos
    · simp [klPerspectiveENNReal_zero_left hv₂, klPerspectiveENNReal_zero_left le_rfl]
    · have hv1_top : klPerspectiveENNReal u 0 = ∞ := by
        dsimp [klPerspectiveENNReal]; rw [ite_eq_left le_rfl, ite_eq_right (not_le.mpr hu_pos)]
      simp [hv1_top]
  · have hv₂_pos : 0 < v₂ := lt_of_lt_of_le (mul_pos hc_pos hv₁_pos) hdom
    dsimp [klPerspectiveENNReal]
    rw [ite_eq_right (not_le.mpr hv₂_pos), ite_eq_right (not_le.mpr hv₁_pos)]
    have h1_nn : 0 ≤ v₂ * InformationTheory.klFun (u / v₂) :=
      mul_nonneg hv₂_pos.le (klFun_nonneg (div_nonneg hu hv₂_pos.le))
    have h2_nn : 0 ≤ v₁ * InformationTheory.klFun (u / v₁) :=
      mul_nonneg hv₁_pos.le (klFun_nonneg (div_nonneg hu hv₁_pos.le))
    have hu_log_nn : 0 ≤ u * (-Real.log c) := mul_nonneg hu hlogc_nn
    rw [← ENNReal.ofReal_add h1_nn hv₁_pos.le, ← ENNReal.ofReal_add h2_nn hu_log_nn,
      ← ENNReal.ofReal_add (add_nonneg h2_nn hu_log_nn) hv₂_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hu.eq_or_lt with rfl | hu_pos
    · simp [klFun_zero]; linarith
    · have hlog_le : Real.log (u / v₂) ≤ Real.log (u / v₁) - Real.log c := by
        have hle := Real.log_le_log (div_pos hu_pos hv₂_pos)
          (div_le_div_of_nonneg_left hu_pos.le (mul_pos hc_pos hv₁_pos) hdom)
        rwa [div_mul_eq_div_div_swap,
          Real.log_div (div_pos hu_pos hv₁_pos).ne' hc_pos.ne'] at hle
      have hmul_le := mul_le_mul_of_nonneg_left hlog_le hu_pos.le
      have hlhs_eq : v₂ * InformationTheory.klFun (u / v₂) = u * Real.log (u / v₂) + v₂ - u := by
        have := hv₂_pos.ne'; rw [klFun_apply]; field_simp
      have hrhs_eq : v₁ * InformationTheory.klFun (u / v₁) = u * Real.log (u / v₁) + v₁ - u := by
        have := hv₁_pos.ne'; rw [klFun_apply]; field_simp
      linarith

private lemma klDiv_modelMeasure_eq_lintegral {lam : Measure X} [SigmaFinite lam]
    {f : Θ → X → ℝ} (θStar θ : Θ) (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) =
      ∫⁻ x, klPerspectiveENNReal (f θStar x) (f θ x) ∂lam :=
  klDiv_withDensity_eq_lintegral_klPerspectiveENNReal
    (measurable_apply_of_uncurry θStar hf_meas) (measurable_apply_of_uncurry θ hf_meas)
    (hf_nn θStar) (hf_nn θ) (integrable_of_integral_eq_one (hf_int1 θStar))
    (integrable_of_integral_eq_one (hf_int1 θ))
private lemma klDiv_modelMeasure_predictiveMeasure_eq_lintegral {lam : Measure X} [SigmaFinite lam]
    {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q) =
      ∫⁻ x, klPerspectiveENNReal (f θStar x) (predictiveDensity f Q x) ∂lam :=
  klDiv_withDensity_eq_lintegral_klPerspectiveENNReal
    (measurable_apply_of_uncurry θStar hf_meas) (measurable_predictiveDensity Q hf_meas)
    (hf_nn θStar) (fun x ↦ predictiveDensity_nonneg Q (hf_nn · x))
    (integrable_of_integral_eq_one (hf_int1 θStar))
    (integrable_predictiveDensity Q hf_meas hf_nn hf_int1)
private lemma lintegral_ofReal_predictiveDensity_eq_one {lam : Measure X} [SFinite lam]
    {f : Θ → X → ℝ} (Q : Measure Θ) [IsProbabilityMeasure Q]
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    ∫⁻ x, ENNReal.ofReal (predictiveDensity f Q x) ∂lam = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_predictiveDensity Q hf_meas hf_nn hf_int1)
    (ae_of_all _ fun x ↦ predictiveDensity_nonneg Q (hf_nn · x)),
    integral_predictiveDensity Q hf_meas hf_nn hf_int1, ENNReal.ofReal_one]
/-- Measurability of `θ ↦ InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ)`
over a `σ`-finite reference measure `lam`. -/
theorem measurable_klDiv_modelMeasure {lam : Measure X} [SigmaFinite lam] {f : Θ → X → ℝ}
    (θStar : Θ) (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    Measurable fun θ ↦
      InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) := by
  rw [funext fun θ ↦ klDiv_modelMeasure_eq_lintegral θStar θ hf_meas hf_nn hf_int1]
  exact (measurable_klPerspectiveENNReal.comp
    (((measurable_apply_of_uncurry θStar hf_meas).comp measurable_snd).prodMk
      hf_meas)).lintegral_prod_right'
/-- **Mixture convexity of Kullback–Leibler divergence** for predictive measures:
$D_{\mathrm{KL}}(P_{\theta^\star} \Vert P_Q) \le \int_\Theta^- D_{\mathrm{KL}}(P_{\theta^\star}
\Vert P_\theta)\,\mathrm{d}Q(\theta)$. -/
theorem klDiv_modelMeasure_predictiveMeasure_le {lam : Measure X} [SigmaFinite lam]
    {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q) ≤
      ∫⁻ θ, InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) ∂Q := by
  rw [klDiv_modelMeasure_predictiveMeasure_eq_lintegral θStar Q hf_meas hf_nn hf_int1]
  have hpt : ∀ᵐ x ∂lam,
      klPerspectiveENNReal (f θStar x) (predictiveDensity f Q x) ≤
        ∫⁻ θ, klPerspectiveENNReal (f θStar x) (f θ x) ∂Q := by
    filter_upwards [ae_integrable_modelDensity_param Q hf_meas hf_nn hf_int1] with x hx_int
    rw [predictiveDensity_apply]
    exact klPerspectiveENNReal_integral_le_lintegral (hf_nn θStar x) (hf_nn · x) hx_int
  have hjoint : Measurable fun p : Θ × X ↦ klPerspectiveENNReal (f θStar p.2) (f p.1 p.2) :=
    measurable_klPerspectiveENNReal.comp
      (((measurable_apply_of_uncurry θStar hf_meas).comp measurable_snd).prodMk hf_meas)
  refine (lintegral_mono_ae hpt).trans_eq ?_
  rw [← lintegral_prod_symm _ hjoint.aemeasurable, lintegral_prod _ hjoint.aemeasurable]
  exact lintegral_congr fun θ ↦
    (klDiv_modelMeasure_eq_lintegral θStar θ hf_meas hf_nn hf_int1).symm
/-- **Restricted-posterior domination inequality for Kullback–Leibler divergence**: whenever
`0 < Q.real A` under a probability measure `Q`,
$D_{\mathrm{KL}}(P_{\theta^\star} \Vert P_Q) \le D_{\mathrm{KL}}(P_{\theta^\star} \Vert P_{Q_A}) +
\mathrm{ENNReal.ofReal}(-\log Q(A))$. -/
theorem klDiv_modelMeasure_predictiveMeasure_le_klDiv_restrictedPosterior_add
    {lam : Measure X} [SigmaFinite lam] {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {A : Set Θ} (hQA_pos : 0 < Q.real A)
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q) ≤
      InformationTheory.klDiv (modelMeasure lam f θStar)
        (predictiveMeasure lam f (restrictedPosterior Q A)) +
        ENNReal.ofReal (-Real.log (Q.real A)) := by
  have : IsProbabilityMeasure (restrictedPosterior Q A) :=
    isProbabilityMeasure_restrictedPosterior hQA_pos
  have hQA_le1 : Q.real A ≤ 1 := by simp
  have hlog_nn : 0 ≤ -Real.log (Q.real A) := neg_nonneg.mpr (Real.log_nonpos hQA_pos.le hQA_le1)
  have hfStar_meas := measurable_apply_of_uncurry θStar hf_meas
  have hp_meas := measurable_predictiveDensity Q hf_meas
  have hpA_meas := measurable_predictiveDensity (restrictedPosterior Q A) hf_meas
  have h1_fStar : ∫⁻ x, ENNReal.ofReal (f θStar x) ∂lam = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one (hf_int1 θStar))
      (ae_of_all _ (hf_nn θStar)), hf_int1 θStar, ENNReal.ofReal_one]
  have h1_p := lintegral_ofReal_predictiveDensity_eq_one Q hf_meas hf_nn hf_int1
  have h1_pA := lintegral_ofReal_predictiveDensity_eq_one (restrictedPosterior Q A) hf_meas hf_nn
    hf_int1
  rw [← ENNReal.add_le_add_iff_right ENNReal.one_ne_top,
    klDiv_modelMeasure_predictiveMeasure_eq_lintegral θStar Q hf_meas hf_nn hf_int1,
    klDiv_modelMeasure_predictiveMeasure_eq_lintegral θStar (restrictedPosterior Q A) hf_meas hf_nn
      hf_int1]
  have hm0 : Measurable fun x ↦ klPerspectiveENNReal (f θStar x) (predictiveDensity f Q x) :=
    measurable_klPerspectiveENNReal.comp (hfStar_meas.prodMk hp_meas)
  have hlhs_eq : (∫⁻ x, klPerspectiveENNReal (f θStar x) (predictiveDensity f Q x) ∂lam) + 1 =
      ∫⁻ x, (klPerspectiveENNReal (f θStar x) (predictiveDensity f Q x) +
        ENNReal.ofReal (predictiveDensity f (restrictedPosterior Q A) x)) ∂lam := by
    rw [lintegral_add_left hm0, h1_pA]
  have hm1 : Measurable fun x ↦
      klPerspectiveENNReal (f θStar x) (predictiveDensity f (restrictedPosterior Q A) x) :=
    measurable_klPerspectiveENNReal.comp (hfStar_meas.prodMk hpA_meas)
  have hm2 : Measurable fun x ↦ ENNReal.ofReal (f θStar x * (-Real.log (Q.real A))) := by fun_prop
  have hm12 : Measurable fun x ↦
      klPerspectiveENNReal (f θStar x) (predictiveDensity f (restrictedPosterior Q A) x) +
        ENNReal.ofReal (f θStar x * (-Real.log (Q.real A))) := hm1.add hm2
  have hrhs_eq : (∫⁻ x, klPerspectiveENNReal (f θStar x)
        (predictiveDensity f (restrictedPosterior Q A) x) ∂lam) +
        ENNReal.ofReal (-Real.log (Q.real A)) + 1 =
      ∫⁻ x, (klPerspectiveENNReal (f θStar x)
        (predictiveDensity f (restrictedPosterior Q A) x) +
        ENNReal.ofReal (f θStar x * (-Real.log (Q.real A))) +
        ENNReal.ofReal (predictiveDensity f Q x)) ∂lam := by
    rw [lintegral_add_left hm12, lintegral_add_left hm1, h1_p]; congr 2
    have hmul : (fun x ↦ ENNReal.ofReal (f θStar x * (-Real.log (Q.real A)))) =
        fun x ↦ ENNReal.ofReal (-Real.log (Q.real A)) * ENNReal.ofReal (f θStar x) := by
      ext x; rw [mul_comm (f θStar x), ENNReal.ofReal_mul hlog_nn]
    rw [hmul, lintegral_const_mul _ hfStar_meas.ennreal_ofReal, h1_fStar, mul_one]
  rw [hlhs_eq, hrhs_eq]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_integrable_modelDensity_param Q hf_meas hf_nn hf_int1] with x hx_int
  exact klPerspectiveENNReal_domination (hf_nn θStar x)
    (predictiveDensity_nonneg (restrictedPosterior Q A) (hf_nn · x))
    (predictiveDensity_nonneg Q (hf_nn · x)) hQA_pos hQA_le1
    (mul_predictiveDensity_restrictedPosterior_le A (ae_of_all _ (hf_nn · x)) hx_int)
/-- **Restricted-mixture Kullback–Leibler inequality** in `ℝ≥0∞`: for any event `A` with
`0 < Q.real A` under a probability measure `Q`,
$D_{\mathrm{KL}}(P_{\theta^\star} \Vert P_Q) \le
\int_\Theta^- D_{\mathrm{KL}}(P_{\theta^\star} \Vert P_\theta)\,\mathrm{d}Q_A(\theta) +
\mathrm{ENNReal.ofReal}(-\log Q(A))$. -/
theorem klDiv_modelMeasure_predictiveMeasure_le_lintegral_restrictedPosterior
    {lam : Measure X} [SigmaFinite lam] {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {A : Set Θ} (hQA_pos : 0 < Q.real A)
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) :
    InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q) ≤
      (∫⁻ θ, InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ)
        ∂restrictedPosterior Q A) + ENNReal.ofReal (-Real.log (Q.real A)) := by
  have : IsProbabilityMeasure (restrictedPosterior Q A) :=
    isProbabilityMeasure_restrictedPosterior hQA_pos
  refine (klDiv_modelMeasure_predictiveMeasure_le_klDiv_restrictedPosterior_add θStar Q hQA_pos
    hf_meas hf_nn hf_int1).trans ?_
  gcongr
  exact klDiv_modelMeasure_predictiveMeasure_le θStar (restrictedPosterior Q A) hf_meas hf_nn
    hf_int1
/-- **Uniform-on-`A` restricted-mixture Kullback–Leibler bound** in `ℝ≥0∞`: if `A` is measurable
with `0 < Q.real A`, `0 ≤ B`, and `klDiv P_⋆ P_θ ≤ ENNReal.ofReal B` for every `θ ∈ A`, then
$D_{\mathrm{KL}}(P_{\theta^\star} \Vert P_Q) \le \mathrm{ENNReal.ofReal}(B - \log Q(A))$. -/
theorem klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem
    {lam : Measure X} [SigmaFinite lam] {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {A : Set Θ} (hA_meas : MeasurableSet A) (hQA_pos : 0 < Q.real A)
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ θ ∈ A, InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) ≤
      ENNReal.ofReal B) :
    InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q) ≤
      ENNReal.ofReal (B - Real.log (Q.real A)) := by
  have : IsProbabilityMeasure (restrictedPosterior Q A) :=
    isProbabilityMeasure_restrictedPosterior hQA_pos
  have hlog_nn : 0 ≤ -Real.log (Q.real A) := neg_nonneg.mpr (Real.log_nonpos hQA_pos.le (by simp))
  have hlint_le :
      (∫⁻ θ, InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ)
        ∂restrictedPosterior Q A) ≤ ENNReal.ofReal B :=
    (lintegral_mono_ae ((ae_restrictedPosterior_mem hA_meas).mono hB)).trans_eq (by simp)
  refine (klDiv_modelMeasure_predictiveMeasure_le_lintegral_restrictedPosterior θStar Q hQA_pos
    hf_meas hf_nn hf_int1).trans ((add_le_add_left hlint_le _).trans_eq ?_)
  rw [← ENNReal.ofReal_add hB_nn hlog_nn, sub_eq_add_neg]
/-- Specialization of `klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem` to `B : ℝ≥0`. -/
theorem klDiv_modelMeasure_predictiveMeasure_le_of_nnreal_bound
    {lam : Measure X} [SigmaFinite lam] {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {A : Set Θ} (hA_meas : MeasurableSet A) (hQA_pos : 0 < Q.real A)
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) (B : ℝ≥0)
    (hB : ∀ θ ∈ A, InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) ≤
      ENNReal.ofReal B) :
    InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q) ≤
      ENNReal.ofReal ((B : ℝ) - Real.log (Q.real A)) :=
  klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem θStar Q hA_meas hQA_pos hf_meas hf_nn
    hf_int1 B.coe_nonneg hB
/-- Finiteness (`klDiv ≠ ∞`) of the predictive Kullback–Leibler divergence whenever `klDiv P_⋆ P_θ`
is uniformly bounded on a measurable event `A` of positive `Q`-probability. -/
theorem klDiv_modelMeasure_predictiveMeasure_ne_top_of_forall_mem
    {lam : Measure X} [SigmaFinite lam] {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {A : Set Θ} (hA_meas : MeasurableSet A) (hQA_pos : 0 < Q.real A)
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ θ ∈ A, InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) ≤
      ENNReal.ofReal B) :
    InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q) ≠ ∞ :=
  ne_of_lt ((klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem θStar Q hA_meas hQA_pos
    hf_meas hf_nn hf_int1 hB_nn hB).trans_lt ENNReal.ofReal_lt_top)
/-- **Real-valued restricted-mixture Kullback–Leibler bound**: under a uniform bound `B ≥ 0` on `A`
with `0 < Q.real A`, `(klDiv P_⋆ P_Q).toReal ≤ B - Real.log (Q.real A)`. -/
theorem toReal_klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem
    {lam : Measure X} [SigmaFinite lam] {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {A : Set Θ} (hA_meas : MeasurableSet A) (hQA_pos : 0 < Q.real A)
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ θ ∈ A, InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) ≤
      ENNReal.ofReal B) :
    (InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q)).toReal ≤
      B - Real.log (Q.real A) := by
  have hlog_nn : 0 ≤ -Real.log (Q.real A) := neg_nonneg.mpr (Real.log_nonpos hQA_pos.le (by simp))
  exact ENNReal.toReal_le_of_le_ofReal (by linarith)
    (klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem θStar Q hA_meas hQA_pos hf_meas hf_nn
      hf_int1 hB_nn hB)
/-- **Real-valued integral restricted-mixture Kullback–Leibler bound**: whenever `0 < Q.real A` and
`θ ↦ klDiv P_⋆ P_θ` has finite Lebesgue integral against `restrictedPosterior Q A`, both
`klDiv P_⋆ P_Q ≠ ∞` and `(klDiv P_⋆ P_Q).toReal ≤ ∫ θ, (klDiv P_⋆ P_θ).toReal ∂Q_A - log Q(A)`. -/
theorem toReal_klDiv_modelMeasure_predictiveMeasure_le_integral_restrictedPosterior
    {lam : Measure X} [SigmaFinite lam] {f : Θ → X → ℝ} (θStar : Θ) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {A : Set Θ} (hQA_pos : 0 < Q.real A)
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1)
    (hfin : (∫⁻ θ, InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ)
      ∂restrictedPosterior Q A) ≠ ∞) :
    InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q) ≠ ∞ ∧
      (InformationTheory.klDiv (modelMeasure lam f θStar) (predictiveMeasure lam f Q)).toReal ≤
        (∫ θ, (InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ)).toReal
          ∂restrictedPosterior Q A) - Real.log (Q.real A) := by
  have hle := klDiv_modelMeasure_predictiveMeasure_le_lintegral_restrictedPosterior θStar Q hQA_pos
    hf_meas hf_nn hf_int1
  have hrhs_ne_top :
      (∫⁻ θ, InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ)
        ∂restrictedPosterior Q A) + ENNReal.ofReal (-Real.log (Q.real A)) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩
  refine ⟨ne_of_lt (hle.trans_lt (lt_top_iff_ne_top.mpr hrhs_ne_top)), ?_⟩
  have hlog_nn : 0 ≤ -Real.log (Q.real A) := neg_nonneg.mpr (Real.log_nonpos hQA_pos.le (by simp))
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hle
  have hk_meas := measurable_klDiv_modelMeasure θStar hf_meas hf_nn hf_int1
  have hae_lt := ae_lt_top hk_meas hfin
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hlog_nn,
    ← integral_toReal hk_meas.aemeasurable hae_lt, ← sub_eq_add_neg] at htoReal
  exact htoReal
end MixtureAndKLBounds
end Papers.arxiv_2408_08806
