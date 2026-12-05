module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devika Khurana, Sascha Desmettre, Evelyn Buckwar, "Exact simulation of the first-passage time of
SDEs to time-dependent thresholds", arXiv:2412.13060 (v1), https://arxiv.org/abs/2412.13060.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import Papers.arxiv_2412_13060.Section2LampertiGirsanov
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.Moments.Covariance

/-!
# Section 2 (Part II): Girsanov FPT Formula, Poisson Thinning, and Rejection Density

This module formalizes the Itô–Girsanov exponent identity at moving-boundary first-passage times,
Poisson thinning representation of the pathwise acceptance weight, von Neumann rejection-sampling
output density, Brownian bridge conditional update variance, and a Wiener-space non-vacuity witness
in Section 2 of Khurana, Desmettre, and Buckwar (`arXiv:2412.13060v1`).

## Main declarations

* `Papers.«arxiv-2412.13060».stochasticExp_eq_pathExpWeight_at_passage`,
  `theorem_2_2_girsanov_fpt_expectation`, `theorem_2_2_girsanov_fpt_condExp`: Itô–Girsanov
  exponent identity at passage and rejection-probability expectation / conditional expectation.
* `Papers.«arxiv-2412.13060».hasLaw_natFloor_rejectionDomain`,
  `real_prob_rejectionDomain_eq_natCast`, `real_prob_rejectionDomain_eq_zero`,
  `real_prob_rejectionDomain_gamma_eq_pathExpWeight`, `integral_prod_poisson_void_eq_pathExpWeight`:
  Poisson zero-points thinning on `rejectionDomain` and product-space unbiasedness.
* `Papers.«arxiv-2412.13060».theorem_2_4_rejectionAcceptedLaw_eq_withDensity`,
  `normalizing_constant_pathExpWeight_eq`, `brownianBridge_step_update_cov_and_var`,
  `exists_wiener_sinusoidal_movingBoundary_witness`: rejection-sampling output density, normalizing
  constant, bridge step variance, and Wiener-space sinusoidal moving-boundary witness.

## Source correspondence

* `arXiv:2412.13060v1`, Section 2 (lines 212–368).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2412_13060

/-! ### 1. Itô–Girsanov Exponent Identity and Girsanov Rejection Probability Formula -/

section Theorem22

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ u in (0 : ℝ)..(t : ℝ), f u.toNNReal := by
  have ht_meas : timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
    rw [timeMeasure_def, nnvolume_def]
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := timeMeasure t) (g := fun u : ℝ ↦ f u.toNNReal)
  rw [map_coe_timeMeasure t, ht_meas] at hmap
  rw [intervalIntegral.integral_of_le t.coe_nonneg, hmap]
  exact integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

private lemma continuous_gamma_sum {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) :
    Continuous (fun t : ℝ ↦ gamma1 α β t + gamma2 α (x t.toNNReal)) := by
  have hg1 : Continuous (gamma1 α β) :=
    ((hα.continuous.comp hβ.continuous).mul (hβ.continuous_deriv le_rfl)).neg
  have hxt : Continuous (fun t : ℝ ↦ x t.toNNReal) := hx.comp continuous_real_toNNReal
  have hg2 : Continuous (fun t : ℝ ↦ gamma2 α (x t.toNNReal)) :=
    (((hα.continuous_deriv le_rfl).comp hxt).add ((hα.continuous.comp hxt).pow 2)).div_const 2
  exact hg1.add hg2

/-- **Itô–Girsanov exponent identity at moving-boundary first-passage**: for a strongly predictable
filtered Brownian motion $(ℱ, W, Q)$ with everywhere-continuous paths starting at $0$,
$X_t = x_0 + W_t$, $\alpha \in C^1(\mathbb{R})$, $\beta \in C^1(\mathbb{R})$, $x_0 \le \beta(0)$,
and $\tau = \mathrm{movingBoundaryPassageTime}\;x_0\;\beta\;W$, for $Q$-almost every $\omega$
with $\tau(\omega) < \top$ (letting $t = (\tau(\omega)).\mathrm{untopD}\;0$),
$$\mathcal{E}(\alpha(X) \bullet W)_t(\omega) = e^{-A(x_0) + A(\beta(0))} \cdot
  \mathrm{pathExpWeight}\;(\gamma_1\;\alpha\;\beta)\;(\gamma_2\;\alpha)\;X\;t\;\omega.$$ -/
theorem stochasticExp_eq_pathExpWeight_at_passage {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W Q) (hWp : IsStronglyPredictable ℱ W)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω)) (h0 : ∀ ω, W 0 ω = 0)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) {x₀ : ℝ} (hx₀ : x₀ ≤ β 0) :
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₀ + W t ω
    let A : ℝ → ℝ := driftPotential α 0
    let τ : Ω → WithTop ℝ≥0 := movingBoundaryPassageTime x₀ β W
    ∀ᵐ ω ∂Q, τ ω < ⊤ →
      hW.stochasticExp (fun s ω' ↦ α (X s ω')) ((τ ω).untopD 0) ω =
        Real.exp (-A x₀ + A (β 0)) *
          pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω := by
  intro X A τ
  have hcW : ∀ᵐ ω ∂Q, Continuous (fun t ↦ W t ω) := .of_forall hcont
  have hX_ito : IsItoProcess ℱ W Q X 0 1 := by
    have hsum := (IsItoProcess.const hW hcW (ξ := fun _ ↦ x₀) stronglyMeasurable_const).add
      (IsItoProcess.of_brownian hW hcW hWp)
    have hX_eq : (fun (_ : ℝ≥0) (_ : Ω) ↦ x₀) + W = X := rfl
    rwa [hX_eq, zero_add, zero_add] at hsum
  have hAX_ito := hX_ito.comp_contDiff (contDiff_driftPotential hα 0)
  have hdA : deriv A = α := funext (deriv_driftPotential hα.continuous 0)
  have hito_indist : (fun t ω ↦ A (X t ω)) ≡ᵐ[Q] fun t ω ↦
      A (X 0 ω) + (∫ s in Set.Ioc 0 t, (1 / 2 : ℝ) * deriv α (X s ω) ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ α (X s ω')) t ω := by
    have hind := hAX_ito.eq_indist
    have hμ : (fun s ω ↦ deriv (driftPotential α 0) (X s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω +
        (1 / 2) * deriv (deriv (driftPotential α 0)) (X s ω) * ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2) =
        fun s ω ↦ (1 / 2 : ℝ) * deriv α (X s ω) := by
      ext s ω; change deriv A (X s ω) * 0 + (1 / 2) * deriv (deriv A) (X s ω) * 1 ^ 2 = _
      rw [hdA]; ring
    have hσ : (fun s ω ↦ deriv (driftPotential α 0) (X s ω) * (1 : ℝ≥0 → Ω → ℝ) s ω) =
        fun s ω ↦ α (X s ω) := by
      ext s ω; change deriv A (X s ω) * 1 = α (X s ω); rw [hdA, mul_one]
    have heq_w : hAX_ito.isFilteredPreBrownian = hW := rfl
    change (fun t ω ↦ driftPotential α 0 (X t ω)) ≡ᵐ[Q] _ at hind
    rw [heq_w, hσ] at hind
    exact hind.mono fun ω hω t ↦ by
      simpa only [congrArg (fun g : ℝ≥0 → Ω → ℝ ↦ ∫ s in Set.Ioc 0 t, g s ω ∂nnvolume) hμ]
        using hω t
  filter_upwards [hito_indist] with ω hω hfin
  let t : ℝ≥0 := (τ ω).untopD 0
  have hhit : X t ω = β (t : ℝ) :=
    (movingBoundaryPassageTime_spec_of_lt_top (hcont ω) hβ.continuous (h0 ω) hx₀ hfin).1
  have ht_eq := hω t
  rw [show X 0 ω = x₀ by simp [X, h0 ω], hhit] at ht_eq
  have hloc : hW.localItoIntegral (fun s ω' ↦ α (X s ω')) t ω =
      A (β (t : ℝ)) - A x₀ - ∫ s in Set.Ioc 0 t, (1 / 2 : ℝ) * deriv α (X s ω) ∂nnvolume := by
    linarith
  have hftc : A (β (t : ℝ)) - A (β 0) = -(∫ u in (0 : ℝ)..(t : ℝ), gamma1 α β u) :=
    driftPotential_sub_eq_neg_integral_gamma1 hα hβ 0 (t : ℝ)
  have hcont_X : Continuous (fun u : ℝ ↦ X u.toNNReal ω) :=
    continuous_const.add ((hcont ω).comp continuous_real_toNNReal)
  have hcont_dα : Continuous (fun u : ℝ ↦ (1 / 2 : ℝ) * deriv α (X u.toNNReal ω)) :=
    continuous_const.mul ((hα.continuous_deriv le_rfl).comp hcont_X)
  have hcont_sq : Continuous (fun u : ℝ ↦ (α (X u.toNNReal ω)) ^ 2) :=
    (hα.continuous.comp hcont_X).pow 2
  have hcont_g1 : Continuous (gamma1 α β) :=
    ((hα.continuous.comp hβ.continuous).mul (hβ.continuous_deriv le_rfl)).neg
  have hcont_g2 : Continuous (fun u : ℝ ↦ gamma2 α (X u.toNNReal ω)) :=
    (((hα.continuous_deriv le_rfl).comp hcont_X).add hcont_sq).div_const 2
  have hI1 : ∫ s in Set.Ioc 0 t, (1 / 2 : ℝ) * deriv α (X s ω) ∂nnvolume =
      ∫ u in (0 : ℝ)..(t : ℝ), (1 / 2 : ℝ) * deriv α (X u.toNNReal ω) :=
    integral_Ioc_nnvolume_eq_intervalIntegral (f := fun s ↦ (1 / 2 : ℝ) * deriv α (X s ω)) t
  have hI2 : itoQuadVar (fun s ω' ↦ α (X s ω')) t ω =
      ∫ u in (0 : ℝ)..(t : ℝ), (α (X u.toNNReal ω)) ^ 2 := by
    rw [itoQuadVar_apply]
    exact integral_Ioc_nnvolume_eq_intervalIntegral (f := fun s ↦ (α (X s ω)) ^ 2) t
  have hsum_g2 : (∫ u in (0 : ℝ)..(t : ℝ), (1 / 2 : ℝ) * deriv α (X u.toNNReal ω)) +
        (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), (α (X u.toNNReal ω)) ^ 2) =
      ∫ u in (0 : ℝ)..(t : ℝ), gamma2 α (X u.toNNReal ω) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hcont_dα.intervalIntegrable 0 t)
        ((hcont_sq.const_mul (1 / 2)).intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun u _ ↦ by simp only [gamma2_apply]; ring
  have hsum_g12 : (∫ u in (0 : ℝ)..(t : ℝ), gamma1 α β u) +
        (∫ u in (0 : ℝ)..(t : ℝ), gamma2 α (X u.toNNReal ω)) =
      ∫ u in (0 : ℝ)..(t : ℝ), (gamma1 α β u + gamma2 α (X u.toNNReal ω)) :=
    (intervalIntegral.integral_add (hcont_g1.intervalIntegrable 0 t)
      (hcont_g2.intervalIntegrable 0 t)).symm
  rw [hW.stochasticExp_apply, hloc, hI1, hI2, pathExpWeight_apply, ← Real.exp_add]
  congr 1; linarith

/-- **Girsanov moving-boundary first-passage expectation formula (unconditioned form)**: under
$P = Q.\mathrm{withDensity}(Z_\tau)$ where $Z_\tau(\omega) =
\mathcal{E}(\alpha(X) \bullet W)_{(\tau(\omega)).\mathrm{untopD}\;0}(\omega)$, for any function
$\Psi : \mathbb{R} \to \mathbb{R}$,
$$\int_{\{\tau < \top\}} \Psi(\tau)\,\mathrm{d}P = e^{-A(x_0) + A(\beta(0))}
  \int_{\{\tau < \top\}} \Psi(\tau) \,
  \mathrm{pathExpWeight}\;(\gamma_1\;\alpha\;\beta)\;(\gamma_2\;\alpha)\;X\;\tau\,\mathrm{d}Q.$$ -/
theorem theorem_2_2_girsanov_fpt_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W Q) (hWp : IsStronglyPredictable ℱ W)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω)) (h0 : ∀ ω, W 0 ω = 0)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {x₀ : ℝ} (hx₀ : x₀ ≤ β 0) (Ψ : ℝ → ℝ) :
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₀ + W t ω
    let A : ℝ → ℝ := driftPotential α 0
    let τ : Ω → WithTop ℝ≥0 := movingBoundaryPassageTime x₀ β W
    let Zτ : Ω → ℝ := fun ω ↦ hW.stochasticExp (fun s ω' ↦ α (X s ω')) ((τ ω).untopD 0) ω
    let P : Measure Ω := Q.withDensity (fun ω ↦ ENNReal.ofReal (Zτ ω))
    ∫ ω in {ω | τ ω < ⊤}, Ψ (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∂P =
      Real.exp (-A x₀ + A (β 0)) * ∫ ω in {ω | τ ω < ⊤},
        Ψ (((τ ω).untopD 0 : ℝ≥0) : ℝ) *
          pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω ∂Q := by
  intro X A τ Zτ P
  have hτ_meas : Measurable τ := measurable_movingBoundaryPassageTime
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont hβ.continuous
  have hE : MeasurableSet {ω | τ ω < ⊤} := hτ_meas measurableSet_Iio
  have hZ_meas : Measurable Zτ := by
    have hαX_pred : IsStronglyPredictable ℱ (fun s ω ↦ α (X s ω)) :=
      hα.continuous.comp_stronglyMeasurable (stronglyMeasurable_const.add hWp)
    exact (((hW.isStronglyPredictable_stochasticExp hαX_pred).mono
      ℱ.predictable_le_prod).measurable).comp ((hτ_meas.untopD 0).prodMk measurable_id)
  have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (Zτ ω)) (Q.restrict {ω | τ ω < ⊤}) :=
    (ENNReal.measurable_ofReal.comp hZ_meas).aemeasurable
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (μ := Q) hof
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ hE]
  have hexp_id := stochasticExp_eq_pathExpWeight_at_passage hW hWp hcont h0 hα hβ hx₀
  have hcongr : ∫ ω in {ω | τ ω < ⊤},
        (ENNReal.ofReal (Zτ ω)).toReal • Ψ (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∂Q =
      ∫ ω in {ω | τ ω < ⊤}, Real.exp (-A x₀ + A (β 0)) *
        (Ψ (((τ ω).untopD 0 : ℝ≥0) : ℝ) *
          pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω) ∂Q :=
    setIntegral_congr_ae hE (hexp_id.mono fun ω hω hmem ↦ by
      rw [ENNReal.toReal_ofReal (hW.stochasticExp_nonneg _ _ _), smul_eq_mul, hω hmem]; ring)
  rw [hcongr, integral_const_mul]

/-- **Girsanov moving-boundary first-passage conditional-expectation formula**:
conditioning the pathwise exponential weight on the $\sigma$-algebra $m_\tau$ generated by the
realized hitting time $(\tau(\omega)).\mathrm{untopD}\;0$ yields the acceptance weight $\eta$
satisfying $\int_{\{\tau < \top\}} \Psi(\tau)\,\mathrm{d}P = e^{-A(x_0) + A(\beta(0))}
\int \Psi(\tau)\,\eta\,\mathrm{d}Q$. -/
theorem theorem_2_2_girsanov_fpt_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W Q) (hWp : IsStronglyPredictable ℱ W)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω)) (h0 : ∀ ω, W 0 ω = 0)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) {x₀ : ℝ} (hx₀ : x₀ ≤ β 0)
    (hW_int : Integrable (fun ω ↦
      ({ω' | movingBoundaryPassageTime x₀ β W ω' < ⊤} : Set Ω).indicator
        (fun ω' ↦ pathExpWeight (gamma1 α β) (gamma2 α) (fun t ω'' ↦ x₀ + W t ω'')
          ((movingBoundaryPassageTime x₀ β W ω').untopD 0) ω') ω) Q)
    {Ψ : ℝ → ℝ} {C : ℝ} (hΨ_meas : Measurable Ψ) (hΨ_bdd : ∀ r, |Ψ r| ≤ C) :
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₀ + W t ω
    let A : ℝ → ℝ := driftPotential α 0
    let τ : Ω → WithTop ℝ≥0 := movingBoundaryPassageTime x₀ β W
    let τR : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)
    let W_ind : Ω → ℝ := {ω | τ ω < ⊤}.indicator
      (fun ω ↦ pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω)
    let η : Ω → ℝ := Q[W_ind | MeasurableSpace.comap τR inferInstance]
    let Zτ : Ω → ℝ := fun ω ↦ hW.stochasticExp (fun s ω' ↦ α (X s ω')) ((τ ω).untopD 0) ω
    let P : Measure Ω := Q.withDensity (fun ω ↦ ENNReal.ofReal (Zτ ω))
    ∫ ω in {ω | τ ω < ⊤}, Ψ (τR ω) ∂P =
      Real.exp (-A x₀ + A (β 0)) * ∫ ω, Ψ (τR ω) * η ω ∂Q := by
  intro X A τ τR W_ind η Zτ P
  have : IsProbabilityMeasure Q := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbase := theorem_2_2_girsanov_fpt_expectation hW hWp hcont h0 hα hβ hx₀ Ψ
  rw [hbase]; congr 1
  have hτ_meas : Measurable τ := measurable_movingBoundaryPassageTime
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont hβ.continuous
  have hE : MeasurableSet {ω | τ ω < ⊤} := hτ_meas measurableSet_Iio
  have hτR_meas : Measurable τR := NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
  have hmτ_le : MeasurableSpace.comap τR inferInstance ≤ mΩ := hτR_meas.comap_le
  have hΨ_mτ : StronglyMeasurable[MeasurableSpace.comap τR inferInstance] (fun ω ↦ Ψ (τR ω)) :=
    (hΨ_meas.comp (comap_measurable τR)).stronglyMeasurable
  have hind_rew : ∫ ω in {ω | τ ω < ⊤},
        Ψ (τR ω) * pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω ∂Q =
      ∫ ω, Ψ (τR ω) * W_ind ω ∂Q := by
    rw [← integral_indicator hE]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ {ω | τ ω < ⊤} <;> simp [W_ind, hω]
  rw [hind_rew, ← integral_condExp hmτ_le (f := fun ω ↦ Ψ (τR ω) * W_ind ω)]
  exact integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hmτ_le hΨ_mτ hW_int C
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hΨ_bdd (τR ω)))

end Theorem22

/-! ### 2. Poisson Thinning / Zero-Points Probability under the Graph -/

section Theorem23

/-- **Poisson count law on `rejectionDomain`**: for a unit-intensity planar Poisson random measure
$\Phi$ on $\mathbb{R}^2$, a continuous nonnegative rate $g$ on $[0, T]$ ($0 \le T$), and
$[0, g(t)] \subseteq B_2$, the floored count of $\Phi$ in `rejectionDomain g T B₂` follows a
Poisson distribution with mean $\int_0^T g(t)\,\mathrm{d}t$. -/
theorem hasLaw_natFloor_rejectionDomain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (ℝ × ℝ)} (hΦ : IsPoissonRandomMeasure P Φ (volume.prod volume))
    {g : ℝ → ℝ} {T : ℝ} {B₂ : Set ℝ}
    (hT : 0 ≤ T) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hB₂ : MeasurableSet B₂) (hB₂_sub : ∀ t ∈ Set.Icc 0 T, Set.Icc 0 (g t) ⊆ B₂) :
    HasLaw (fun ω ↦ ⌊(Φ ω (rejectionDomain g T B₂)).toNNReal⌋₊)
      (poissonMeasure ⟨∫ t in (0 : ℝ)..T, g t, intervalIntegral.integral_nonneg hT hg_nn⟩) P := by
  have hvol := prod_volume_rejectionDomain_eq hT hg_cont hg_nn hB₂ hB₂_sub
  have hlaw := hΦ.hasLaw_natFloor (measurableSet_rejectionDomain hg_cont hB₂)
    (hvol ▸ ENNReal.ofReal_lt_top)
  have hrate : ((volume.prod (volume : Measure ℝ)) (rejectionDomain g T B₂)).toNNReal =
      ⟨∫ t in (0 : ℝ)..T, g t, intervalIntegral.integral_nonneg hT hg_nn⟩ := by
    rw [hvol]; ext; exact Real.coe_toNNReal _ (intervalIntegral.integral_nonneg hT hg_nn)
  rwa [hrate] at hlaw

/-- **Exact $k$-points probability in `rejectionDomain`**: for every $k \in \mathbb{N}$,
$P_{\mathbb{R}}\{\Phi(D) = k\} = e^{-\Lambda} \Lambda^k / k!$ where
$\Lambda = \int_0^T g(t)\,\mathrm{d}t$. -/
theorem real_prob_rejectionDomain_eq_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (ℝ × ℝ)} (hΦ : IsPoissonRandomMeasure P Φ (volume.prod volume))
    {g : ℝ → ℝ} {T : ℝ} {B₂ : Set ℝ}
    (hT : 0 ≤ T) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hB₂ : MeasurableSet B₂) (hB₂_sub : ∀ t ∈ Set.Icc 0 T, Set.Icc 0 (g t) ⊆ B₂) (k : ℕ) :
    P.real {ω | Φ ω (rejectionDomain g T B₂) = (k : ℝ≥0∞)} =
      Real.exp (-(∫ t in (0 : ℝ)..T, g t)) * (∫ t in (0 : ℝ)..T, g t) ^ k / (k ! : ℝ) := by
  have := hΦ.isProbabilityMeasure
  let r : ℝ≥0 := ⟨∫ t in (0 : ℝ)..T, g t, intervalIntegral.integral_nonneg hT hg_nn⟩
  have hD_meas := measurableSet_rejectionDomain hg_cont hB₂
  have hfin : (volume.prod (volume : Measure ℝ)) (rejectionDomain g T B₂) < ∞ :=
    (prod_volume_rejectionDomain_eq hT hg_cont hg_nn hB₂ hB₂_sub) ▸ ENNReal.ofReal_lt_top
  have hlaw := hasLaw_natFloor_rejectionDomain hΦ hT hg_cont hg_nn hB₂ hB₂_sub
  have hae_eq : {ω | Φ ω (rejectionDomain g T B₂) = (k : ℝ≥0∞)} =ᵐ[P]
      {ω | ⌊(Φ ω (rejectionDomain g T B₂)).toNNReal⌋₊ = k} :=
    (hΦ.ae_natCast_natFloor_eq hD_meas hfin).mono fun ω hω ↦ by
      change Φ ω (rejectionDomain g T B₂) = (k : ℝ≥0∞) ↔
        ⌊(Φ ω (rejectionDomain g T B₂)).toNNReal⌋₊ = k
      conv_lhs => rw [← hω]
      exact Nat.cast_inj
  have hprob : P {ω | Φ ω (rejectionDomain g T B₂) = (k : ℝ≥0∞)} = poissonMeasure r {k} :=
    (measure_congr hae_eq).trans (hlaw.measure_eq (MeasurableSet.singleton k))
  rw [Measure.real, hprob, ← Measure.real, poissonMeasure_real_singleton]; rfl

/-- **Zero-points probability in `rejectionDomain`**:
$P_{\mathbb{R}}\{\Phi(D) = 0\} = \exp\bigl(-\int_0^T g(t)\,\mathrm{d}t\bigr)$. -/
theorem real_prob_rejectionDomain_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (ℝ × ℝ)} (hΦ : IsPoissonRandomMeasure P Φ (volume.prod volume))
    {g : ℝ → ℝ} {T : ℝ} {B₂ : Set ℝ}
    (hT : 0 ≤ T) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hB₂ : MeasurableSet B₂) (hB₂_sub : ∀ t ∈ Set.Icc 0 T, Set.Icc 0 (g t) ⊆ B₂) :
    P.real {ω | Φ ω (rejectionDomain g T B₂) = 0} = Real.exp (-(∫ t in (0 : ℝ)..T, g t)) := by
  simpa using real_prob_rejectionDomain_eq_natCast hΦ hT hg_cont hg_nn hB₂ hB₂_sub 0

/-- **Pathwise specialization to `gamma1 α β + gamma2 α (X_t)`**: for any fixed continuous sample
path $X(\cdot, \omega_1)$ and horizon $T \ge 0$, the void probability of $\Phi$ on the stochastic
domain $D(\omega_1)$ equals `pathExpWeight (gamma1 α β) (gamma2 α) X T ω₁`. -/
theorem real_prob_rejectionDomain_gamma_eq_pathExpWeight
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    {Φ : Ω₂ → Measure (ℝ × ℝ)} (hΦ : IsPoissonRandomMeasure P₂ Φ (volume.prod volume))
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {X : ℝ≥0 → Ω₁ → ℝ} (ω₁ : Ω₁) (hX_cont : Continuous (fun t ↦ X t ω₁))
    (T : ℝ≥0) {B₂ : Set ℝ} (hB₂ : MeasurableSet B₂)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), 0 ≤ gamma1 α β t + gamma2 α (X t.toNNReal ω₁))
    (hB₂_sub : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      Set.Icc 0 (gamma1 α β t + gamma2 α (X t.toNNReal ω₁)) ⊆ B₂) :
    P₂.real {ω₂ | Φ ω₂
        (rejectionDomain (fun t ↦ gamma1 α β t + gamma2 α (X t.toNNReal ω₁)) (T : ℝ) B₂) = 0} =
      pathExpWeight (gamma1 α β) (gamma2 α) X T ω₁ := by
  rw [real_prob_rejectionDomain_eq_zero hΦ T.coe_nonneg
    (continuous_gamma_sum hα hβ hX_cont).continuousOn hnn hB₂ hB₂_sub, pathExpWeight_apply]

/-- **Product-space independent-Poisson thinning expectation identity**: on $(Q \otimes P_\Phi)$,
integrating $\Psi(\tau(\omega_1)) \cdot \mathbf{1}_{\{\Phi(\omega_2)(D(\omega_1)) = 0\}}$ against
the product measure recovers
$\int \Psi(\tau(\omega_1)) \cdot \mathrm{pathExpWeight}(\dots)\,\mathrm{d}Q$. -/
theorem integral_prod_poisson_void_eq_pathExpWeight
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Q : Measure Ω₁} [IsProbabilityMeasure Q] {P₂ : Measure Ω₂}
    {Φ : Ω₂ → Measure (ℝ × ℝ)} (hΦ : IsPoissonRandomMeasure P₂ Φ (volume.prod volume))
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {X : ℝ≥0 → Ω₁ → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_cont : ∀ ω₁, Continuous (fun t ↦ X t ω₁))
    {τ : Ω₁ → ℝ≥0} (hτ_meas : Measurable τ) {B₂ : Set ℝ} (hB₂ : MeasurableSet B₂)
    (hnn : ∀ ω₁, ∀ t ∈ Set.Icc (0 : ℝ) (τ ω₁ : ℝ),
      0 ≤ gamma1 α β t + gamma2 α (X t.toNNReal ω₁))
    (hB₂_sub : ∀ ω₁, ∀ t ∈ Set.Icc (0 : ℝ) (τ ω₁ : ℝ),
      Set.Icc 0 (gamma1 α β t + gamma2 α (X t.toNNReal ω₁)) ⊆ B₂)
    {Ψ : ℝ → ℝ} {C : ℝ} (hΨ_meas : Measurable Ψ) (hΨ_bdd : ∀ r, |Ψ r| ≤ C) :
    ∫ p : Ω₁ × Ω₂,
        ({q : Ω₁ × Ω₂ | Φ q.2 (rejectionDomain
          (fun t ↦ gamma1 α β t + gamma2 α (X t.toNNReal q.1)) (τ q.1 : ℝ) B₂) = 0}).indicator
          (fun q ↦ Ψ (τ q.1 : ℝ)) p ∂(Q.prod P₂) =
      ∫ ω₁, Ψ (τ ω₁ : ℝ) * pathExpWeight (gamma1 α β) (gamma2 α) X (τ ω₁) ω₁ ∂Q := by
  classical
  have : IsProbabilityMeasure P₂ := hΦ.isProbabilityMeasure
  let gX : Ω₁ → ℝ → ℝ := fun ω₁ t ↦ gamma1 α β t + gamma2 α (X t.toNNReal ω₁)
  have hgX_meas : Measurable (fun r : ℝ × Ω₁ ↦ gX r.2 r.1) :=
    ((((hα.continuous.comp hβ.continuous).mul
      (hβ.continuous_deriv le_rfl)).neg).measurable.comp measurable_fst).add
      (((((hα.continuous_deriv le_rfl).add (hα.continuous.pow 2)).div_const 2).measurable).comp
        ((measurable_uncurry_of_continuous_of_measurable hX_cont hX_meas).comp
          (continuous_real_toNNReal.measurable.prodMap measurable_id)))
  let K : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.Icc (-(n : ℝ)) (n : ℝ) ×ˢ Set.Icc (-(n : ℝ)) (n : ℝ)
  have hK_meas (n : ℕ) : MeasurableSet (K n) := measurableSet_Icc.prod measurableSet_Icc
  have hK_mono : Monotone K := fun m n hmn ↦
    Set.prod_mono (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn))
      (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn))
  have hK_iUnion : (⋃ n : ℕ, K n) = Set.univ := by
    ext ⟨x, y⟩; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨nx, hnx⟩ := exists_nat_ge |x|; obtain ⟨ny, hny⟩ := exists_nat_ge |y|
    exact ⟨max nx ny, abs_le.mp (hnx.trans (Nat.cast_le.mpr (le_max_left _ _))),
      abs_le.mp (hny.trans (Nat.cast_le.mpr (le_max_right _ _)))⟩
  have hΦ_fin_ae : ∀ᵐ ω₂ ∂P₂, ∀ n : ℕ, Φ ω₂ (K n) < ∞ :=
    ae_all_iff.mpr fun n ↦ hΦ.ae_lt_top (hK_meas n) (by
      dsimp only [K]; rw [Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  let N : Set Ω₂ := toMeasurable P₂ {ω₂ | ¬ ∀ n : ℕ, Φ ω₂ (K n) < ∞}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable P₂ _
  have hN_zero : P₂ N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hΦ_fin_ae)
  let κ : ℕ → Kernel (Ω₁ × Ω₂) (ℝ × ℝ) := fun n ↦
    { toFun := fun q ↦ if q.2 ∈ N then 0 else (Φ q.2).restrict (K n)
      measurable' := Measurable.ite (measurable_snd hN_meas) measurable_const
        ((hΦ.restrict (s := K n) (hK_meas n)).measurable.comp measurable_snd) }
  have hκ_sfin (n : ℕ) : IsSFiniteKernel (κ n) := by
    have : ∀ q : Ω₁ × Ω₂, IsFiniteMeasure (κ n q) := fun q ↦ ⟨by
      change (if q.2 ∈ N then (0 : Measure (ℝ × ℝ)) else (Φ q.2).restrict (K n)) Set.univ < ∞
      by_cases hq : q.2 ∈ N
      · simp [hq]
      · rw [ite_eq_right hq, Measure.restrict_apply_univ]
        have hnot : ¬ (¬ ∀ m : ℕ, Φ q.2 (K m) < ∞) := fun hb ↦ hq (subset_toMeasurable P₂ _ hb)
        push Not at hnot; exact hnot n⟩
    exact Kernel.isSFiniteKernel_of_isFiniteMeasure (κ n)
  let S : Set ((Ω₁ × Ω₂) × (ℝ × ℝ)) :=
    {z | 0 ≤ z.2.1 ∧ z.2.1 ≤ (τ z.1.1 : ℝ) ∧ z.2.2 ∈ B₂ ∧ 0 ≤ z.2.2 ∧ z.2.2 ≤ gX z.1.1 z.2.1}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ({z | (0 : ℝ) ≤ z.2.1} ∩ {z | z.2.1 ≤ (τ z.1.1 : ℝ)}) ∩
        {z | z.2.2 ∈ B₂} ∩ {z | (0 : ℝ) ≤ z.2.2} ∩ {z | z.2.2 ≤ gX z.1.1 z.2.1} := by
      ext z; simp [S, and_assoc]
    rw [hS_eq]
    exact ((((measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_fst.comp measurable_snd)
        (NNReal.continuous_coe.measurable.comp
          (hτ_meas.comp (measurable_fst.comp measurable_fst))))).inter
      ((measurable_snd.comp measurable_snd) hB₂)).inter
      (measurableSet_le measurable_const (measurable_snd.comp measurable_snd))).inter
      (measurableSet_le (measurable_snd.comp measurable_snd)
        (hgX_meas.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp measurable_fst))))
  let E : Set (Ω₁ × Ω₂) := {q | Φ q.2 (rejectionDomain (gX q.1) (τ q.1 : ℝ) B₂) = 0}
  let E' : Set (Ω₁ × Ω₂) := {q | q.2 ∉ N ∧ (⨆ n : ℕ, κ n q (Prod.mk q ⁻¹' S)) = 0}
  have hE'_meas : MeasurableSet E' := (measurable_snd hN_meas.compl).inter <|
    (Measurable.iSup fun n ↦ @Kernel.measurable_kernel_prodMk_left _ _ _ _ (κ n) (hκ_sfin n) S
      hS_meas) (MeasurableSet.singleton 0)
  have hsup_eq (q : Ω₁ × Ω₂) (hq : q.2 ∉ N) :
      (⨆ n : ℕ, κ n q (Prod.mk q ⁻¹' S)) = Φ q.2 (rejectionDomain (gX q.1) (τ q.1 : ℝ) B₂) := by
    have hD_meas : MeasurableSet (rejectionDomain (gX q.1) (τ q.1 : ℝ) B₂) :=
      measurableSet_rejectionDomain (continuous_gamma_sum hα hβ (hX_cont q.1)).continuousOn hB₂
    have hstep (n : ℕ) : κ n q (Prod.mk q ⁻¹' S) =
        Φ q.2 (rejectionDomain (gX q.1) (τ q.1 : ℝ) B₂ ∩ K n) := by
      change (if q.2 ∈ N then (0 : Measure (ℝ × ℝ)) else (Φ q.2).restrict (K n)) _ = _
      have hpre : Prod.mk q ⁻¹' S = rejectionDomain (gX q.1) (τ q.1 : ℝ) B₂ := by
        ext ⟨t, u⟩; simp [S, mem_rejectionDomain, and_assoc]
      rw [ite_eq_right hq, hpre, Measure.restrict_apply hD_meas]
    simp_rw [hstep]
    have hunion : (⋃ n : ℕ, rejectionDomain (gX q.1) (τ q.1 : ℝ) B₂ ∩ K n) =
        rejectionDomain (gX q.1) (τ q.1 : ℝ) B₂ := by
      rw [← Set.inter_iUnion, hK_iUnion, Set.inter_univ]
    have hmono_DK : Monotone (fun n : ℕ ↦ rejectionDomain (gX q.1) (τ q.1 : ℝ) B₂ ∩ K n) :=
      fun _ _ hmn ↦ Set.inter_subset_inter_right _ (hK_mono hmn)
    exact (hunion ▸ hmono_DK.measure_iUnion (μ := Φ q.2)).symm
  have hprod_N_zero : (Q.prod P₂) (Set.univ ×ˢ N) = 0 := by
    rw [Measure.prod_prod, hN_zero, mul_zero]
  have hind_ae : E.indicator (fun q : Ω₁ × Ω₂ ↦ Ψ (τ q.1 : ℝ)) =ᵐ[Q.prod P₂]
      E'.indicator (fun q : Ω₁ × Ω₂ ↦ Ψ (τ q.1 : ℝ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨(Set.univ ×ˢ N)ᶜ,
      compl_mem_ae_iff.mpr hprod_N_zero, fun q hq ↦ by
        have hqN : q.2 ∉ N := fun h ↦ hq ⟨trivial, h⟩
        have hiff : q ∈ E ↔ q ∈ E' := by
          simp only [E, E', mem_ofPred_eq, hqN, not_false_eq_true, true_and, hsup_eq q hqN]
        by_cases hm : q ∈ E
        · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm)]
        · rw [indicator_of_notMem hm, indicator_of_notMem (mt hiff.mpr hm)]⟩
  have hf'_meas : Measurable (E'.indicator (fun q : Ω₁ × Ω₂ ↦ Ψ (τ q.1 : ℝ))) :=
    (hΨ_meas.comp (NNReal.continuous_coe.measurable.comp (hτ_meas.comp measurable_fst))).indicator
      hE'_meas
  have hf'_int : Integrable (E'.indicator (fun q : Ω₁ × Ω₂ ↦ Ψ (τ q.1 : ℝ))) (Q.prod P₂) :=
    Integrable.of_bound hf'_meas.aestronglyMeasurable (max C 0) (.of_forall fun q ↦ by
      by_cases hq : q ∈ E'
      · rw [indicator_of_mem hq, Real.norm_eq_abs]; exact (hΨ_bdd _).trans (le_max_left _ _)
      · rw [indicator_of_notMem hq, norm_zero]; exact le_max_right _ _)
  rw [integral_congr_ae hind_ae, integral_prod _ hf'_int]
  refine integral_congr_ae (.of_forall fun ω₁ ↦ ?_); dsimp only
  have hslice_ae : (fun ω₂ : Ω₂ ↦ E'.indicator (fun q : Ω₁ × Ω₂ ↦ Ψ (τ q.1 : ℝ)) (ω₁, ω₂)) =ᵐ[P₂]
      ({ω₂ : Ω₂ | Φ ω₂ (rejectionDomain (gX ω₁) (τ ω₁ : ℝ) B₂) = 0}).indicator
        (fun _ ↦ Ψ (τ ω₁ : ℝ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Nᶜ, compl_mem_ae_iff.mpr hN_zero, fun ω₂ hω₂ ↦ by
      dsimp only; have hqN : ω₂ ∉ N := hω₂
      have hiff : (ω₁, ω₂) ∈ E' ↔ Φ ω₂ (rejectionDomain (gX ω₁) (τ ω₁ : ℝ) B₂) = 0 := by
        simp only [E', mem_ofPred_eq, hqN, not_false_eq_true, true_and, hsup_eq (ω₁, ω₂) hqN]
      by_cases hm : (ω₁, ω₂) ∈ E'
      · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm)]
      · rw [indicator_of_notMem hm, indicator_of_notMem (mt hiff.mpr hm)]⟩
  have hD_meas : MeasurableSet (rejectionDomain (gX ω₁) (τ ω₁ : ℝ) B₂) :=
    measurableSet_rejectionDomain (continuous_gamma_sum hα hβ (hX_cont ω₁)).continuousOn hB₂
  have hslice_meas : MeasurableSet {ω₂ : Ω₂ | Φ ω₂ (rejectionDomain (gX ω₁) (τ ω₁ : ℝ) B₂) = 0} :=
    ((Measure.measurable_coe hD_meas).comp hΦ.measurable) (MeasurableSet.singleton 0)
  rw [integral_congr_ae hslice_ae, integral_indicator_const _ hslice_meas, smul_eq_mul, mul_comm,
    real_prob_rejectionDomain_gamma_eq_pathExpWeight hΦ hα hβ ω₁ (hX_cont ω₁) (τ ω₁) hB₂
      (hnn ω₁) (hB₂_sub ω₁)]

end Theorem23

/-! ### 3. Rejection Sampling Output Density and Bridge Conditional Variance -/

section Theorem24AndBridge

/-- **Rejection sampling output density**: for a proposal density $f_W \ge 0$ supported
on $(0, \infty)$ with $\int_{(0, \infty)} f_W = 1$, an acceptance probability function
$0 \le \eta \le 1$, and normalizing constant $N_c = \int_{(0, \infty)} \eta f_W > 0$, the accepted
law `rejectionAcceptedLaw (volume.withDensity (ENNReal.ofReal ∘ fW)) η 1` equals
`volume.withDensity (ENNReal.ofReal ∘ acceptedDensity η fW)` and is a probability measure. -/
theorem theorem_2_4_rejectionAcceptedLaw_eq_withDensity {fW η : ℝ → ℝ}
    (hfW_meas : Measurable fW) (hfW_nn : ∀ t, 0 ≤ fW t) (hfW_nonpos : ∀ t ≤ 0, fW t = 0)
    (hfW_int_one : ∫ t in Set.Ioi (0 : ℝ), fW t = 1)
    (hη_meas : Measurable η) (hη_bounds : ∀ t, 0 ≤ η t ∧ η t ≤ 1)
    (hNc_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), η t * fW t) :
    let ν : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (fW t))
    rejectionAcceptedLaw ν η 1 =
        volume.withDensity (fun t ↦ ENNReal.ofReal (acceptedDensity η fW t)) ∧
      IsProbabilityMeasure (rejectionAcceptedLaw ν η 1) := by
  intro ν
  have hfW_ind : fW = (Set.Ioi (0 : ℝ)).indicator fW := funext fun t ↦ by
    by_cases ht : 0 < t
    · exact (indicator_of_mem ht fW).symm
    · rw [hfW_nonpos t (not_lt.mp ht), indicator_of_notMem ht]
  have hfW_int : Integrable fW volume := by
    have h1 : IntegrableOn fW (Set.Ioi 0) volume := integrable_of_integral_eq_one hfW_int_one
    exact hfW_ind ▸ (integrable_indicator_iff measurableSet_Ioi).mpr h1
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfW_int (.of_forall hfW_nn)]
    have hsplit : ∫ t, fW t = ∫ t in Set.Ioi (0 : ℝ), fW t := by
      conv_lhs => rw [hfW_ind]
      exact integral_indicator measurableSet_Ioi
    rw [hsplit, hfW_int_one, ENNReal.ofReal_one]⟩
  have hEnv : IsAERejectionEnvelope ν η 1 :=
    ⟨zero_lt_one, .of_forall fun t ↦ by rw [abs_of_nonneg (hη_bounds t).1]; exact (hη_bounds t).2⟩
  have hInt_ν : ∫ t, |η t| ∂ν = ∫ t in Set.Ioi (0 : ℝ), η t * fW t := by
    have hfW_of_meas : Measurable (fun t ↦ ENNReal.ofReal (fW t)) :=
      ENNReal.measurable_ofReal.comp hfW_meas
    change (∫ t, |η t| ∂volume.withDensity (fun t ↦ ENNReal.ofReal (fW t))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hfW_of_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun t ↦ (ENNReal.ofReal (fW t)).toReal • |η t|) =
        (Set.Ioi (0 : ℝ)).indicator (fun t ↦ η t * fW t) := funext fun t ↦ by
      rw [ENNReal.toReal_ofReal (hfW_nn t), smul_eq_mul, abs_of_nonneg (hη_bounds t).1, mul_comm]
      by_cases ht : t ∈ Set.Ioi (0 : ℝ)
      · exact (indicator_of_mem ht (fun s ↦ η s * fW s)).symm
      · rw [hfW_nonpos t (not_lt.mp ht), mul_zero, indicator_of_notMem ht]
    rw [heq, integral_indicator measurableSet_Ioi]
  refine ⟨?_, isProbabilityMeasure_rejectionAcceptedLaw hη_meas hEnv (hInt_ν ▸ hNc_pos)⟩
  rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure hη_meas hEnv,
    rejectionTargetMeasure_def, normalizedDensityMeasure_def]
  have hZ : ∫⁻ t, ENNReal.ofReal |η t| ∂ν = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), η t * fW t) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_abs_of_isAERejectionEnvelope hη_meas hEnv)
      (.of_forall fun _ ↦ abs_nonneg _)).symm.trans (congrArg ENNReal.ofReal hInt_ν)
  rw [hZ, ← ENNReal.ofReal_inv_of_pos hNc_pos]
  ext A hA
  have hη_abs_meas : Measurable (fun t ↦ ENNReal.ofReal |η t|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hη_meas)
  have hfW_of_meas : Measurable (fun t ↦ ENNReal.ofReal (fW t)) :=
    ENNReal.measurable_ofReal.comp hfW_meas
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hA, withDensity_apply _ hA]
  dsimp only [ν]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hfW_of_meas hη_abs_meas hA,
    ← lintegral_const_mul _ (hfW_of_meas.mul hη_abs_meas)]
  refine setLIntegral_congr_fun hA fun t _ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [acceptedDensity_apply, abs_of_nonneg (hη_bounds t).1,
    ENNReal.ofReal_mul (inv_nonneg.mpr hNc_pos.le),
    ENNReal.ofReal_mul (hη_bounds t).1, mul_comm (ENNReal.ofReal (fW t))]

/-- **Normalizing constant identification**: when the Girsanov first-passage measure $P$ assigns
mass $1$ to $\{\tau < \top\}$, the expected path weight under $Q$ equals
$N_c = \exp(A(x_0) - A(\beta(0)))$. -/
theorem normalizing_constant_pathExpWeight_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W Q) (hWp : IsStronglyPredictable ℱ W)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω)) (h0 : ∀ ω, W 0 ω = 0)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) {x₀ : ℝ} (hx₀ : x₀ ≤ β 0)
    (hP_fin : (Q.withDensity (fun ω ↦ ENNReal.ofReal
      (hW.stochasticExp (fun s ω' ↦ α (x₀ + W s ω'))
        ((movingBoundaryPassageTime x₀ β W ω).untopD 0) ω))).real
      {ω | movingBoundaryPassageTime x₀ β W ω < ⊤} = 1) :
    ∫ ω in {ω | movingBoundaryPassageTime x₀ β W ω < ⊤},
        pathExpWeight (gamma1 α β) (gamma2 α) (fun t ω' ↦ x₀ + W t ω')
          ((movingBoundaryPassageTime x₀ β W ω).untopD 0) ω ∂Q =
      Real.exp (driftPotential α 0 x₀ - driftPotential α 0 (β 0)) := by
  have h1 := theorem_2_2_girsanov_fpt_expectation hW hWp hcont h0 hα hβ hx₀ (fun _ ↦ (1 : ℝ))
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [hP_fin] at h1
  let A := driftPotential α 0
  have hexp_inv : Real.exp (A x₀ - A (β 0)) * Real.exp (-A x₀ + A (β 0)) = 1 := by
    rw [← Real.exp_add, show (A x₀ - A (β 0)) + (-A x₀ + A (β 0)) = 0 by ring, Real.exp_zero]
  calc ∫ ω in {ω | movingBoundaryPassageTime x₀ β W ω < ⊤},
        pathExpWeight (gamma1 α β) (gamma2 α) (fun t ω' ↦ x₀ + W t ω')
          ((movingBoundaryPassageTime x₀ β W ω).untopD 0) ω ∂Q
      = Real.exp (A x₀ - A (β 0)) * (Real.exp (-A x₀ + A (β 0)) *
          ∫ ω in {ω | movingBoundaryPassageTime x₀ β W ω < ⊤},
            pathExpWeight (gamma1 α β) (gamma2 α) (fun t ω' ↦ x₀ + W t ω')
              ((movingBoundaryPassageTime x₀ β W ω).untopD 0) ω ∂Q) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ = Real.exp (A x₀ - A (β 0)) := by rw [← h1, mul_one]

/-- **Brownian bridge conditional step update orthogonality and variance**: for a standard Brownian
bridge $L_t = \mathrm{brownianBridge}\;T\;W\;t$ and $0 \le s_0 < s_1 \le T$, letting
$c = (T - s_1) / (T - s_0)$ and $v = (T - s_1)(s_1 - s_0) / (T - s_0)$, the conditional innovation
$L_{s_1} - c L_{s_0}$ is uncorrelated with $L_{s_0}$ and has variance $v$. -/
theorem brownianBridge_step_update_cov_and_var {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {s₀ s₁ T : ℝ≥0} (hs₀₁ : s₀ < s₁) (hs₁T : s₁ ≤ T) :
    let L := brownianBridge T W
    let c : ℝ := ((T : ℝ) - (s₁ : ℝ)) / ((T : ℝ) - (s₀ : ℝ))
    let v : ℝ := ((T : ℝ) - (s₁ : ℝ)) * ((s₁ : ℝ) - (s₀ : ℝ)) / ((T : ℝ) - (s₀ : ℝ))
    cov[L s₁ - fun ω ↦ c * L s₀ ω, L s₀; P] = 0 ∧ Var[L s₁ - fun ω ↦ c * L s₀ ω; P] = v := by
  intro L c v; have := hW.isGaussianProcess.isProbabilityMeasure
  have hT_pos : 0 < T := (zero_le (a := s₀)).trans_lt (hs₀₁.trans_le hs₁T)
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT_pos).ne'
  have hs₀T : s₀ ≤ T := hs₀₁.le.trans hs₁T
  have hden_ne : (T : ℝ) - (s₀ : ℝ) ≠ 0 :=
    (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hs₀₁.trans_le hs₁T))).ne'
  have hL2 (u : ℝ≥0) : MemLp (L u) 2 P := memLp_brownianBridge hW T u (by simp)
  have hcL0 : MemLp (fun ω ↦ c * L s₀ ω) 2 P := (hL2 s₀).const_mul c
  have hcov00 : cov[L s₀, L s₀; P] = (s₀ : ℝ) - (s₀ : ℝ) * (s₀ : ℝ) / (T : ℝ) := by
    rw [covariance_brownianBridge_of_le hW hT_pos hs₀T hs₀T, min_self]
  have hcov10 : cov[L s₁, L s₀; P] = (s₀ : ℝ) - (s₁ : ℝ) * (s₀ : ℝ) / (T : ℝ) := by
    rw [covariance_brownianBridge_of_le hW hT_pos hs₁T hs₀T,
      min_eq_right (NNReal.coe_le_coe.mpr hs₀₁.le)]
  have hcov01 : cov[L s₀, L s₁; P] = (s₀ : ℝ) - (s₀ : ℝ) * (s₁ : ℝ) / (T : ℝ) := by
    rw [covariance_brownianBridge_of_le hW hT_pos hs₀T hs₁T,
      min_eq_left (NNReal.coe_le_coe.mpr hs₀₁.le)]
  have hcov11 : cov[L s₁, L s₁; P] = (s₁ : ℝ) - (s₁ : ℝ) * (s₁ : ℝ) / (T : ℝ) := by
    rw [covariance_brownianBridge_of_le hW hT_pos hs₁T hs₁T, min_self]
  have hdiff_fn : L s₁ - (fun ω ↦ c * L s₀ ω) = fun ω ↦ L s₁ ω - c * L s₀ ω := rfl
  have horth : cov[L s₁ - fun ω ↦ c * L s₀ ω, L s₀; P] = 0 := by
    rw [hdiff_fn, covariance_fun_sub_left (hL2 s₁) hcL0 (hL2 s₀), covariance_const_mul_left,
      hcov10, hcov00]
    dsimp only [c]; field_simp [hT_ne, hden_ne]; ring
  refine ⟨horth, ?_⟩
  rw [← covariance_self ((hL2 s₁).sub hcL0).aemeasurable]; nth_rw 2 [hdiff_fn]
  rw [covariance_fun_sub_right ((hL2 s₁).sub hcL0) (hL2 s₁) hcL0,
    covariance_const_mul_right, horth, mul_zero, sub_zero, hdiff_fn,
    covariance_fun_sub_left (hL2 s₁) hcL0 (hL2 s₁), covariance_const_mul_left, hcov11, hcov01]
  dsimp only [c, v]; field_simp [hT_ne, hden_ne]; ring
end Theorem24AndBridge

/-! ### 4. Intended-Domain Non-Vacuity Witness on Wiener Space -/

section WienerWitness

/-- **Intended-domain non-vacuity witness on Wiener space**: instantiates the moving-boundary
Girsanov framework on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `gluedWienerProcess`,
sinusoidal drift $\alpha(x) = 2 + \sin x$, linear moving boundary $\beta(t) = -t + 1$, and
$x_0 = 0$, verifying $\alpha, \beta \in C^1(\mathbb{R})$, $0 < \beta(0)$, nonnegativity and
boundedness $0 \le \gamma_1(t) + \gamma_2(x) \le 8$, and the almost-sure Itô–Girsanov identity at
the first-passage time. -/
theorem exists_wiener_sinusoidal_movingBoundary_witness :
    let Ω := ℕ → C(unitInterval, ℝ)
    let Q : Measure Ω := stdWienerInfinitePi
    let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
    let hm : ∀ t, StronglyMeasurable (W t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hm
    let α : ℝ → ℝ := fun x ↦ 2 + Real.sin x
    let β : ℝ → ℝ := fun t ↦ -t + 1
    let τ : Ω → WithTop ℝ≥0 := movingBoundaryPassageTime 0 β W
    ∃ hW : IsFilteredPreBrownianReal ℱ W Q,
      Nontrivial Ω ∧ ContDiff ℝ 1 α ∧ ContDiff ℝ 1 β ∧ (0 : ℝ) < β 0 ∧
      (∀ t x : ℝ, 0 ≤ gamma1 α β t + gamma2 α x ∧ gamma1 α β t + gamma2 α x ≤ 8) ∧
      (∀ᵐ ω ∂Q, τ ω < ⊤ →
        hW.stochasticExp (fun s ω' ↦ α (0 + W s ω')) ((τ ω).untopD 0) ω =
          Real.exp (-driftPotential α 0 0 + driftPotential α 0 (β 0)) *
            pathExpWeight (gamma1 α β) (gamma2 α) (fun t ω' ↦ 0 + W t ω')
              ((τ ω).untopD 0) ω) := by
  intro Ω Q W hm ℱ α β τ
  have hW : IsFilteredPreBrownianReal ℱ W Q :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hWp : IsStronglyPredictable ℱ W :=
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess
  have hα : ContDiff ℝ 1 α := contDiff_const.add Real.contDiff_sin
  have hβ : ContDiff ℝ 1 β := contDiff_id.neg.add contDiff_const
  have hβ0 : (0 : ℝ) < β 0 := by norm_num [β]
  have hdα (x : ℝ) : deriv α x = Real.cos x := ((Real.hasDerivAt_sin x).const_add 2).deriv
  have hdβ (t : ℝ) : deriv β t = -1 := ((hasDerivAt_id t).neg.add_const 1).deriv
  have hbounds (t x : ℝ) : 0 ≤ gamma1 α β t + gamma2 α x ∧ gamma1 α β t + gamma2 α x ≤ 8 := by
    rw [gamma1_apply, gamma2_apply, hdα x, hdβ t]
    have hs1 := Real.neg_one_le_sin (β t); have hs2 := Real.sin_le_one (β t)
    have hx1 := Real.neg_one_le_sin x; have hx2 := Real.sin_le_one x
    have hc1 := Real.neg_one_le_cos x; have hc2 := Real.cos_le_one x
    have hsq_low : (1 : ℝ) ≤ (2 + Real.sin x) ^ 2 := by nlinarith
    have hsq_high : (2 + Real.sin x) ^ 2 ≤ 9 := by nlinarith
    dsimp only [α]; constructor <;> linarith
  have hnontriv : Nontrivial Ω := ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0) h)⟩
  exact ⟨hW, hnontriv, hα, hβ, hβ0, hbounds,
    stochasticExp_eq_pathExpWeight_at_passage hW hWp continuous_gluedWienerProcess
      gluedWienerProcess_zero hα hβ hβ0.le⟩
end WienerWitness

end Papers.arxiv_2412_13060

end
