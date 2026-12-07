module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v3,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00502.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Papers.arxiv_2406_00502.ConvexTransport
import Papers.arxiv_2406_00502.SubdiffCalculus
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Geodesic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry

/-!
# Closedness of the Fréchet Subdifferential Graph and Sharpness Counterexamples

This module establishes the weak-Wasserstein graph-closedness theorem for Fréchet subdifferentials
of proper, lower semicontinuous, geodesically convex functionals in $\mathcal{P}_2(\mathbb{R}^d)$,
together with two sharpness and errata counterexamples on canonical Wasserstein carriers (for the
generalized-geodesic weak-subgradient counterexample, see
`Papers.«arxiv-2406.00502».GeneralizedGeodesicCounterexample`):

1. **Subdifferential graph closedness (`mem_frechetSubdiff_of_tendsto_weak`)**: if $\varphi$ is
   proper, lower semicontinuous, and geodesically convex on $\mathcal{P}_2(\mathbb{R}^d)$,
   $\mu_n \to \mu$ in $\mathcal{P}_2(\mathbb{R}^d)$ with $\mu_n, \mu \in
   \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, and $\xi_n \in \partial_F^- \varphi(\mu_n)$ has
   uniformly bounded $L^2(\mu_n)$ norms and converges weakly against bounded continuous vector
   fields to $\xi \in L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$, then
   $\xi \in \partial_F^- \varphi(\mu)$.
2. **Sharpness of lower semicontinuity (`exists_counterexample_closesubdiff_without_lsc`)**:
   omitting `LowerSemicontinuous φ` allows graph closedness to fail on $\mathcal{P}_2(\mathbb{R})$
   even when $\varphi$ is proper and geodesically convex with
   $\mathrm{dom}(\partial_F^- \varphi) \subseteq \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$, all
   $\mu_n$ and $\mu$ belong to $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ with
   $\mu \in \mathrm{dom}(\varphi)$, and $\xi_n = 0$.
3. **Sharpness of limit absolute continuity
   (`exists_counterexample_closesubdiff_without_isAbsCont`)**: omitting `IsAbsCont μ` at the limit
   law allows graph closedness to fail on $\mathcal{P}_2(\mathbb{R})$ even when $\varphi$ is proper,
   lower semicontinuous, and geodesically convex with
   $\mathrm{dom}(\partial_F^- \varphi) \subseteq \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ and
   every iterate satisfies `IsAbsCont (μs n)`.

## Main declarations

* `Papers.«arxiv-2406.00502».mem_frechetSubdiff_of_tendsto_weak`
* `Papers.«arxiv-2406.00502».exists_counterexample_closesubdiff_without_lsc`
* `Papers.«arxiv-2406.00502».exists_counterexample_closesubdiff_without_isAbsCont`

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`, Appendix B): `\label{thm:closesubdiff}` (lines 1137–1150).
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Gradient InnerProductSpace

/-! ### Section 1: Closedness of the Fréchet subdifferential graph -/

private lemma norm_disp_toLp_eq_dist {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ) (ν : WSpace d) :
    ‖(hμ.memLp_optimalTransportMap ν).toLp (optimalTransportMap μ ν) -
      (memLp_id_wMeasure μ).toLp id‖ = dist μ ν := by
  set disp := (hμ.memLp_optimalTransportMap ν).toLp (optimalTransportMap μ ν) -
    (memLp_id_wMeasure μ).toLp id
  have hsq : ‖disp‖ ^ 2 = dist μ ν ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, hμ.dist_sq_eq_integral_optimalTransportMap ν]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hμ.memLp_optimalTransportMap ν).toLp _)
        ((memLp_id_wMeasure μ).toLp id),
      (hμ.memLp_optimalTransportMap ν).coeFn_toLp, (memLp_id_wMeasure μ).coeFn_toLp]
      with x hx₁ hx₂ hx₃
    simp only [disp, Pi.sub_apply, id_eq] at hx₁ hx₂ hx₃ ⊢
    rw [hx₁, hx₂, hx₃, real_inner_self_eq_norm_sq, norm_sub_rev]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq dist_nonneg] at hsqrt

private lemma abs_integral_inner_optimalTransportMap_sub_le {d : ℕ} {μ : WSpace d}
    (hμ : IsAbsCont μ) (ν : WSpace d) (ξ : Lp (EucSpace d) 2 (wMeasure μ)) :
    |∫ x, ⟪ξ x, optimalTransportMap μ ν x - x⟫_ℝ ∂(wMeasure μ)| ≤ ‖ξ‖ * dist μ ν := by
  set disp := (hμ.memLp_optimalTransportMap ν).toLp (optimalTransportMap μ ν) -
    (memLp_id_wMeasure μ).toLp id
  have heq : ∫ x, ⟪ξ x, optimalTransportMap μ ν x - x⟫_ℝ ∂(wMeasure μ) = ⟪ξ, disp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hμ.memLp_optimalTransportMap ν).toLp _)
        ((memLp_id_wMeasure μ).toLp id),
      (hμ.memLp_optimalTransportMap ν).coeFn_toLp, (memLp_id_wMeasure μ).coeFn_toLp]
      with x hx₁ hx₂ hx₃
    simp only [disp, Pi.sub_apply, id_eq] at hx₁ hx₂ hx₃ ⊢
    rw [hx₁, hx₂, hx₃]
  rw [heq]
  exact (abs_real_inner_le_norm ξ disp).trans_eq (by rw [norm_disp_toLp_eq_dist hμ ν])

private noncomputable def dispCutoffBCF {d : ℕ}
    (Ψ : BoundedContinuousFunction (EucSpace d) (EucSpace d)) (R : ℝ) :
    BoundedContinuousFunction (EucSpace d × EucSpace d) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ max 0 (min 1 (R + 1 - ‖z.2 - z.1‖)) * ⟪z.2 - z.1, Ψ z.1⟫_ℝ)
    (by fun_prop)
    (max 0 (R + 1) * ‖Ψ‖)
    (fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      set φv : ℝ := max 0 (min 1 (R + 1 - ‖z.2 - z.1‖))
      have hφ_nn : 0 ≤ φv := le_max_left 0 _
      by_cases hv : R + 1 ≤ ‖z.2 - z.1‖
      · have hφ0 : φv = 0 := max_eq_left (min_le_of_right_le (by linarith))
        rw [hφ0, abs_zero, zero_mul]
        positivity
      · push Not at hv
        have hφ1 : φv ≤ 1 := max_le zero_le_one (min_le_left 1 _)
        have hR_pos : 0 ≤ R + 1 := (norm_nonneg _).trans hv.le
        calc |φv| * |⟪z.2 - z.1, Ψ z.1⟫_ℝ|
            ≤ 1 * (‖z.2 - z.1‖ * ‖Ψ z.1‖) :=
              mul_le_mul (by rwa [abs_of_nonneg hφ_nn])
                (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
          _ ≤ (R + 1) * ‖Ψ‖ := by
              rw [one_mul]
              exact mul_le_mul hv.le (Ψ.norm_coe_le_norm z.1) (norm_nonneg _) hR_pos
          _ = max 0 (R + 1) * ‖Ψ‖ := by rw [max_eq_right hR_pos])

private lemma abs_sub_dispCutoffBCF_le {d : ℕ}
    (Ψ : BoundedContinuousFunction (EucSpace d) (EucSpace d)) {R : ℝ} (hR : 0 < R)
    (z : EucSpace d × EucSpace d) :
    |⟪z.2 - z.1, Ψ z.1⟫_ℝ - dispCutoffBCF Ψ R z| ≤ (‖Ψ‖ / R) * ‖z.2 - z.1‖ ^ 2 := by
  change |⟪z.2 - z.1, Ψ z.1⟫_ℝ -
    max 0 (min 1 (R + 1 - ‖z.2 - z.1‖)) * ⟪z.2 - z.1, Ψ z.1⟫_ℝ| ≤ _
  set φv : ℝ := max 0 (min 1 (R + 1 - ‖z.2 - z.1‖))
  have hsub : ⟪z.2 - z.1, Ψ z.1⟫_ℝ - φv * ⟪z.2 - z.1, Ψ z.1⟫_ℝ =
      (1 - φv) * ⟪z.2 - z.1, Ψ z.1⟫_ℝ := by ring
  rw [hsub, abs_mul]
  by_cases hv : ‖z.2 - z.1‖ ≤ R
  · have hφ1 : φv = 1 := by
      dsimp [φv]
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ R + 1 - ‖z.2 - z.1‖), max_eq_right zero_le_one]
    rw [hφ1, sub_self, abs_zero, zero_mul]
    positivity
  · push Not at hv
    have hφ_nn : 0 ≤ φv := le_max_left 0 _
    have hφ_le : φv ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    have h1φ : |1 - φv| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hcs : |⟪z.2 - z.1, Ψ z.1⟫_ℝ| ≤ ‖Ψ‖ * ‖z.2 - z.1‖ := by
      calc |⟪z.2 - z.1, Ψ z.1⟫_ℝ| ≤ ‖z.2 - z.1‖ * ‖Ψ z.1‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖z.2 - z.1‖ * ‖Ψ‖ :=
            mul_le_mul_of_nonneg_left (Ψ.norm_coe_le_norm z.1) (norm_nonneg _)
        _ = ‖Ψ‖ * ‖z.2 - z.1‖ := mul_comm _ _
    calc |1 - φv| * |⟪z.2 - z.1, Ψ z.1⟫_ℝ|
        ≤ 1 * (‖Ψ‖ * ‖z.2 - z.1‖) := mul_le_mul h1φ hcs (abs_nonneg _) zero_le_one
      _ = ‖Ψ‖ * ‖z.2 - z.1‖ * 1 := by ring
      _ ≤ ‖Ψ‖ * ‖z.2 - z.1‖ * (‖z.2 - z.1‖ / R) :=
          mul_le_mul_of_nonneg_left ((one_le_div hR).2 hv.le) (by positivity)
      _ = (‖Ψ‖ / R) * ‖z.2 - z.1‖ ^ 2 := by ring

private lemma tendsto_integral_inner_disp_bcf_of_tendsto_plans {d : ℕ}
    {σs : ℕ → WSpace d} {μ ν : WSpace d} (htend_σ : Tendsto σs atTop (𝓝 μ))
    {πs : ℕ → ProbabilityMeasure (EucSpace d × EucSpace d)}
    {π : ProbabilityMeasure (EucSpace d × EucSpace d)}
    (hopt_s : ∀ k, TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
      (πs k : Measure (EucSpace d × EucSpace d)) (wMeasure (σs k)) (wMeasure ν))
    (hopt_π : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
      (π : Measure (EucSpace d × EucSpace d)) (wMeasure μ) (wMeasure ν))
    (hπ_tend : Tendsto πs atTop (𝓝 π))
    (Ψ : BoundedContinuousFunction (EucSpace d) (EucSpace d)) :
    Tendsto (fun k ↦ ∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂(πs k : Measure (EucSpace d × EucSpace d)))
      atTop (𝓝 (∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂(π : Measure (EucSpace d × EucSpace d)))) := by
  have htail : ∀ (ρ : WSpace d) (γ : Measure (EucSpace d × EucSpace d)),
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ (wMeasure ρ) (wMeasure ν) →
      ∀ {R : ℝ}, 0 < R →
        |∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂γ - ∫ z, dispCutoffBCF Ψ R z ∂γ| ≤
          (‖Ψ‖ / R) * dist ρ ν ^ 2 := by
    intro ρ γ hγ R hR
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have hdiff : MemLp (fun z : EucSpace d × EucSpace d ↦ z.2 - z.1) 2 γ :=
      ((memLp_id_wMeasure ν).comp_measurePreserving hγ.toIsCoupling.measurePreserving_snd).sub
        ((memLp_id_wMeasure ρ).comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst)
    have hΨ1 : MemLp (fun z : EucSpace d × EucSpace d ↦ Ψ z.1) 2 γ :=
      (memLp_const ‖Ψ‖).mono' (by fun_prop) (.of_forall fun z ↦ Ψ.norm_coe_le_norm z.1)
    have hint1 : Integrable (fun z : EucSpace d × EucSpace d ↦ ⟪z.2 - z.1, Ψ z.1⟫_ℝ) γ := by
      have hsq1 := (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).1 hdiff
      have hsq2 := (memLp_two_iff_integrable_sq_norm hΨ1.aestronglyMeasurable).1 hΨ1
      refine (hsq1.add hsq2).mono' (hdiff.aestronglyMeasurable.inner hΨ1.aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [abs_real_inner_le_norm (z.2 - z.1) (Ψ z.1),
        sq_nonneg (‖z.2 - z.1‖ - ‖Ψ z.1‖)]
    have hint2 : Integrable (fun z ↦ dispCutoffBCF Ψ R z) γ :=
      (dispCutoffBCF Ψ R).integrable γ
    have hsq_int : Integrable (fun z : EucSpace d × EucSpace d ↦ ‖z.2 - z.1‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).1 hdiff
    have hγ' := hγ
    rw [wMeasure_def, wMeasure_def] at hγ'
    have hdist_sq : ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ = dist ρ ν ^ 2 := by
      rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hγ']
      exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
    calc |∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂γ - ∫ z, dispCutoffBCF Ψ R z ∂γ|
        = |∫ z, (⟪z.2 - z.1, Ψ z.1⟫_ℝ - dispCutoffBCF Ψ R z) ∂γ| := by
            rw [← integral_sub hint1 hint2]
      _ ≤ ∫ z, |⟪z.2 - z.1, Ψ z.1⟫_ℝ - dispCutoffBCF Ψ R z| ∂γ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ z, (‖Ψ‖ / R) * ‖z.2 - z.1‖ ^ 2 ∂γ :=
            integral_mono (hint1.sub hint2).abs (hsq_int.const_mul _)
              (abs_sub_dispCutoffBCF_le Ψ hR)
      _ = (‖Ψ‖ / R) * dist ρ ν ^ 2 := by rw [integral_const_mul, hdist_sq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D : ℝ := dist μ ν ^ 2 + 1
  have hD_pos : 0 < D := by positivity
  set R : ℝ := 4 * (‖Ψ‖ + 1) * D / ε + 1
  have hR_pos : 0 < R := by positivity
  have hsmall : (‖Ψ‖ / R) * D < ε / 3 := by
    have hR_gt : 4 * (‖Ψ‖ + 1) * D / ε < R := by dsimp [R]; linarith
    have h1 : ‖Ψ‖ * D ≤ (‖Ψ‖ + 1) * D := by nlinarith [norm_nonneg Ψ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR_pos]
    have h2 : 4 * (‖Ψ‖ + 1) * D / ε * (ε / 3) = (4 / 3) * ((‖Ψ‖ + 1) * D) := by
      field_simp [hε.ne']
    nlinarith [mul_lt_mul_of_pos_right hR_gt (by positivity : 0 < ε / 3)]
  have hdist_ev : ∀ᶠ k in atTop, dist (σs k) ν ^ 2 ≤ D := by
    have ht : Tendsto (fun k ↦ dist (σs k) ν ^ 2) atTop (𝓝 (dist μ ν ^ 2)) :=
      ((htend_σ.dist tendsto_const_nhds).pow 2)
    have hlt_D : dist μ ν ^ 2 < D := by dsimp [D]; linarith
    filter_upwards [ht.eventually_lt_const hlt_D] with k hk
    exact hk.le
  have hconv_R := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hπ_tend
    (dispCutoffBCF Ψ R)).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))
  filter_upwards [hdist_ev, hconv_R] with k hk_dist hk_R
  rw [Real.dist_eq] at hk_R ⊢
  have hb1 := (htail (σs k) _ (hopt_s k) hR_pos).trans
    (mul_le_mul_of_nonneg_left hk_dist (by positivity))
  have hb2 := (htail μ _ hopt_π hR_pos).trans
    (mul_le_mul_of_nonneg_left (by dsimp [D]; linarith : dist μ ν ^ 2 ≤ D) (by positivity))
  have htri : |∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂(πs k : Measure (EucSpace d × EucSpace d)) -
      ∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂(π : Measure (EucSpace d × EucSpace d))| ≤
      |∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂(πs k : Measure (EucSpace d × EucSpace d)) -
          ∫ z, dispCutoffBCF Ψ R z ∂(πs k : Measure (EucSpace d × EucSpace d))| +
        |∫ z, dispCutoffBCF Ψ R z ∂(πs k : Measure (EucSpace d × EucSpace d)) -
          ∫ z, dispCutoffBCF Ψ R z ∂(π : Measure (EucSpace d × EucSpace d))| +
        |∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂(π : Measure (EucSpace d × EucSpace d)) -
          ∫ z, dispCutoffBCF Ψ R z ∂(π : Measure (EucSpace d × EucSpace d))| := by
    set a1 := ∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂(πs k : Measure (EucSpace d × EucSpace d))
    set b1 := ∫ z, dispCutoffBCF Ψ R z ∂(πs k : Measure (EucSpace d × EucSpace d))
    set a2 := ∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ ∂(π : Measure (EucSpace d × EucSpace d))
    set b2 := ∫ z, dispCutoffBCF Ψ R z ∂(π : Measure (EucSpace d × EucSpace d))
    have hid : a1 - a2 = (a1 - b1) + (b1 - b2) - (a2 - b2) := by ring
    rw [hid]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private lemma integral_norm_disp_sub_bcf_sq {d : ℕ} {σ : WSpace d} (hσ : IsAbsCont σ)
    (ν : WSpace d) (Ψ : BoundedContinuousFunction (EucSpace d) (EucSpace d)) :
    ∫ x, ‖(optimalTransportMap σ ν x - x) - Ψ x‖ ^ 2 ∂(wMeasure σ) =
      dist σ ν ^ 2 -
        2 * ∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ
          ∂(TauCeti.graphPlan (optimalTransportMap σ ν) (wMeasure σ)) +
        ∫ x, ‖Ψ x‖ ^ 2 ∂(wMeasure σ) := by
  have hdisp : MemLp (fun x ↦ optimalTransportMap σ ν x - x) 2 (wMeasure σ) :=
    (hσ.memLp_optimalTransportMap ν).sub (memLp_id_wMeasure σ)
  have hΨ : MemLp (fun x ↦ Ψ x) 2 (wMeasure σ) :=
    (memLp_const ‖Ψ‖).mono' (by fun_prop) (.of_forall fun x ↦ Ψ.norm_coe_le_norm x)
  have hint1 : Integrable (fun x ↦ ‖optimalTransportMap σ ν x - x‖ ^ 2) (wMeasure σ) :=
    (memLp_two_iff_integrable_sq_norm hdisp.aestronglyMeasurable).1 hdisp
  have hint3 : Integrable (fun x ↦ ‖Ψ x‖ ^ 2) (wMeasure σ) :=
    (memLp_two_iff_integrable_sq_norm hΨ.aestronglyMeasurable).1 hΨ
  have hint2 : Integrable (fun x ↦ ⟪optimalTransportMap σ ν x - x, Ψ x⟫_ℝ) (wMeasure σ) := by
    refine (hint1.add hint3).mono' (hdisp.aestronglyMeasurable.inner hΨ.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [abs_real_inner_le_norm (optimalTransportMap σ ν x - x) (Ψ x),
      sq_nonneg (‖optimalTransportMap σ ν x - x‖ - ‖Ψ x‖)]
  have hpt : (fun x ↦ ‖(optimalTransportMap σ ν x - x) - Ψ x‖ ^ 2) =
      fun x ↦ (‖optimalTransportMap σ ν x - x‖ ^ 2 -
        2 * ⟪optimalTransportMap σ ν x - x, Ψ x⟫_ℝ) + ‖Ψ x‖ ^ 2 := by
    ext x
    exact norm_sub_sq_real _ _
  have h1 := integral_add (hint1.sub (hint2.const_mul 2)) hint3
  have h2 := integral_sub hint1 (hint2.const_mul 2)
  have h3 : ∫ x, 2 * ⟪optimalTransportMap σ ν x - x, Ψ x⟫_ℝ ∂(wMeasure σ) =
      2 * ∫ x, ⟪optimalTransportMap σ ν x - x, Ψ x⟫_ℝ ∂(wMeasure σ) := integral_const_mul _ _
  simp only [Pi.sub_apply] at h1 h2
  rw [hpt, h1, h2, h3]
  congr 2
  · rw [hσ.dist_sq_eq_integral_optimalTransportMap ν]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [norm_sub_rev])
  · congr 1
    symm
    exact TauCeti.integral_graphPlan (measurable_optimalTransportMap σ ν).aemeasurable
      (by fun_prop)

/-- Closedness of the Fréchet subdifferential graph (`thm:closesubdiff`, Ambrosio–Gigli–Savaré
Lemma 10.1.3): if $\varphi : \mathcal{P}_2(\mathbb{R}^d) \to (-\infty, +\infty]$ is proper, lower
semicontinuous, and geodesically convex, $\mu_n \to \mu$ in $\mathcal{P}_2(\mathbb{R}^d)$ with
$\mu_n, \mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, and $\xi_n \in
\partial_F^- \varphi(\mu_n)$ has uniformly bounded $L^2(\mu_n)$ norms and converges weakly against
all bounded continuous vector fields to $\xi \in L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$, then
$\xi \in \partial_F^- \varphi(\mu)$. -/
theorem mem_frechetSubdiff_of_tendsto_weak {d : ℕ} {φ : WSpace d → EReal}
    (hφ_proper : IsProperFunctional φ) (hφ_lsc : LowerSemicontinuous φ)
    (hφ_conv : IsConvexAlongGeodesics φ)
    {μs : ℕ → WSpace d} {μ : WSpace d}
    (hμs_abs : ∀ n, IsAbsCont (μs n)) (hμ_abs : IsAbsCont μ)
    (htend : Tendsto μs atTop (𝓝 μ))
    {ξs : ∀ n, Lp (EucSpace d) 2 (wMeasure (μs n))}
    (hξ_mem : ∀ n, ξs n ∈ frechetSubdiff φ (μs n))
    (hξ_bdd : BddAbove (Set.range fun n ↦ ‖ξs n‖))
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)}
    (hweak : ∀ ζ : BoundedContinuousFunction (EucSpace d) (EucSpace d),
      Tendsto (fun n ↦ ∫ x, ⟪ζ x, ξs n x⟫_ℝ ∂(wMeasure (μs n))) atTop
        (𝓝 (∫ x, ⟪ζ x, ξ x⟫_ℝ ∂(wMeasure μ)))) :
    ξ ∈ frechetSubdiff φ μ := by
  obtain ⟨hbot, ⟨ν₀, hν₀_dom⟩⟩ := isProperFunctional_iff.1 hφ_proper
  obtain ⟨M₀, hM₀⟩ := hξ_bdd
  set B : ℝ := max M₀ 0
  have hB_nn : 0 ≤ B := le_max_right M₀ 0
  have hξ_norm : ∀ n, ‖ξs n‖ ≤ B :=
    fun n ↦ (hM₀ (mem_range_self n)).trans (le_max_left M₀ 0)
  have hdom_n : ∀ n, μs n ∈ effDom φ :=
    fun n ↦ mem_effDom_iff.2 (lt_top_iff_ne_top.2 (mem_frechetSubdiff_iff.1 (hξ_mem n)).2.1)
  have hineq_n : ∀ n, ∀ ν ∈ effDom φ,
      φ (μs n) +
        ((∫ x, ⟪ξs n x, optimalTransportMap (μs n) ν x - x⟫_ℝ ∂(wMeasure (μs n)) : ℝ) : EReal) ≤
        φ ν := fun n ↦
    (mem_frechetSubdiff_iff_forall_optimalTransportMap hbot
      hφ_conv.isConvexAlongAbsContGeodesics (hdom_n n) (hμs_abs n)).1 (hξ_mem n)
  have hμ_dom : μ ∈ effDom φ := by
    rw [mem_effDom_iff, lt_top_iff_ne_top]
    intro hμ_top
    have hν₀_top : φ ν₀ ≠ ⊤ := lt_top_iff_ne_top.1 (mem_effDom_iff.1 hν₀_dom)
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, φ ν₀ = r₀ :=
      ⟨(φ ν₀).toReal, (EReal.coe_toReal hν₀_top (hbot ν₀)).symm⟩
    set C₀ : ℝ := r₀ + B * (dist μ ν₀ + 1)
    have hlt_top : (C₀ : EReal) < φ μ := hμ_top ▸ EReal.coe_lt_top C₀
    have hev_gt : ∀ᶠ n in atTop, (C₀ : EReal) < φ (μs n) :=
      htend.eventually (hφ_lsc.lowerSemicontinuousAt μ C₀ hlt_top)
    have hev_dist : ∀ᶠ n in atTop, dist (μs n) ν₀ < dist μ ν₀ + 1 :=
      (htend.dist tendsto_const_nhds).eventually (gt_mem_nhds (by linarith))
    obtain ⟨n, hn_gt, hn_dist⟩ := (hev_gt.and hev_dist).exists
    have hn_top : φ (μs n) ≠ ⊤ := lt_top_iff_ne_top.1 (mem_effDom_iff.1 (hdom_n n))
    obtain ⟨rn, hrn⟩ : ∃ rn : ℝ, φ (μs n) = rn :=
      ⟨(φ (μs n)).toReal, (EReal.coe_toReal hn_top (hbot (μs n))).symm⟩
    have hstep := hineq_n n ν₀ hν₀_dom
    rw [hrn, hr₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
    rw [hrn, EReal.coe_lt_coe_iff] at hn_gt
    have hcs := abs_integral_inner_optimalTransportMap_sub_le (hμs_abs n) ν₀ (ξs n)
    have hbd : - (B * (dist μ ν₀ + 1)) ≤
        ∫ x, ⟪ξs n x, optimalTransportMap (μs n) ν₀ x - x⟫_ℝ ∂(wMeasure (μs n)) := by
      have h1 : |∫ x, ⟪ξs n x, optimalTransportMap (μs n) ν₀ x - x⟫_ℝ ∂(wMeasure (μs n))| ≤
          B * (dist μ ν₀ + 1) :=
        hcs.trans (mul_le_mul (hξ_norm n) hn_dist.le dist_nonneg hB_nn)
      linarith [(abs_le.1 h1).1]
    dsimp [C₀] at hn_gt
    linarith
  refine (mem_frechetSubdiff_iff_forall_optimalTransportMap hbot
    hφ_conv.isConvexAlongAbsContGeodesics hμ_dom hμ_abs).2 fun ν hν_dom ↦ ?_
  have htend_pair : Tendsto
      (fun n ↦ ∫ x, ⟪ξs n x, optimalTransportMap (μs n) ν x - x⟫_ℝ ∂(wMeasure (μs n)))
      atTop (𝓝 (∫ x, ⟪ξ x, optimalTransportMap μ ν x - x⟫_ℝ ∂(wMeasure μ))) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    set μs' : ℕ → WSpace d := fun k ↦ μs (ns k)
    have htend' : Tendsto μs' atTop (𝓝 μ) := htend.comp hns
    set cost : EucSpace d × EucSpace d → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
    have hcost_cont : Continuous cost :=
      ENNReal.continuous_rpow_const.comp continuous_edist
    have hcost_eq : ∀ σ : WSpace d,
        TauCeti.transportCost cost
          ((σ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
          ((ν : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) =
          edist σ ν ^ (2 : ℝ) := fun σ ↦ by
      have h := TauCeti.wassersteinEDist_rpow_eq_transportCost (p := 2)
        (X := EucSpace d) measurable_edist two_ne_zero ENNReal.ofNat_ne_top
        ((σ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
        ((ν : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
      simp only [ENNReal.toReal_ofNat] at h
      rw [← h, TauCeti.WassersteinSpace.edist_def]
    have hval_tend : Tendsto
        (fun k ↦ TauCeti.transportCost cost
          ((μs' k : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
          ((ν : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)))
        atTop (𝓝 (TauCeti.transportCost cost
          ((μ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
          ((ν : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)))) := by
      simp_rw [hcost_eq]
      exact (ENNReal.continuous_rpow_const.tendsto (edist μ ν)).comp
        (htend'.edist tendsto_const_nhds)
    let πs : ℕ → ProbabilityMeasure (EucSpace d × EucSpace d) := fun k ↦
      ⟨TauCeti.graphPlan (optimalTransportMap (μs' k) ν) (wMeasure (μs' k)),
        (TauCeti.isCoupling_graphPlan
          ((hμs_abs (ns k)).hasLaw_optimalTransportMap ν)).isProbabilityMeasure⟩
    have hopt_πs : ∀ k, TauCeti.IsOptimalCoupling cost (πs k).toMeasure
        ((μs' k : ProbabilityMeasure (EucSpace d)).toMeasure)
        ((ν : ProbabilityMeasure (EucSpace d)).toMeasure) := fun k ↦ by
      rw [← wMeasure_def, ← wMeasure_def]
      exact ((hμs_abs (ns k)).isOptimalCoupling_iff_eq_graphPlan ν).2 rfl
    obtain ⟨π, ms, hms_mono, hπ_tend, hπ_opt⟩ :=
      TauCeti.exists_isOptimalCoupling_tendsto_of_polishSpace
        (TauCeti.isCostLiminfStable_const hcost_cont.lowerSemicontinuous)
        (le_of_eq hval_tend.limsup_eq)
        (convergesNarrowly_iff_tendsto_probabilityMeasure.1 (Tendsto.convergesNarrowly htend'))
        tendsto_const_nhds (.of_forall hopt_πs)
    have hπ_opt' : TauCeti.IsOptimalCoupling cost (π : Measure (EucSpace d × EucSpace d))
        (wMeasure μ) (wMeasure ν) := by
      simpa only [← wMeasure_def] using hπ_opt
    have hπ_eq : (π : Measure (EucSpace d × EucSpace d)) =
        TauCeti.graphPlan (optimalTransportMap μ ν) (wMeasure μ) :=
      (hμ_abs.isOptimalCoupling_iff_eq_graphPlan ν).1 hπ_opt'
    refine ⟨ms, Metric.tendsto_nhds.2 fun δ hδ ↦ ?_⟩
    set K_norm : ℝ := B + ‖ξ‖ + 1
    have hK_pos : 0 < K_norm := by
      dsimp [K_norm]
      linarith [norm_nonneg ξ]
    set ε₁ : ℝ := δ / (4 * K_norm)
    have hε₁ : 0 < ε₁ := by positivity
    have hdisp_μ : MemLp (fun x ↦ optimalTransportMap μ ν x - x) 2 (wMeasure μ) :=
      (hμ_abs.memLp_optimalTransportMap ν).sub (memLp_id_wMeasure μ)
    obtain ⟨g, hgs, hfg, hgc, _⟩ :=
      hdisp_μ.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
        ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 (half_pos hε₁)).ne'
    obtain ⟨Cg, hCg⟩ := hgs.exists_bound_of_continuous hgc
    let Ψ : BoundedContinuousFunction (EucSpace d) (EucSpace d) :=
      BoundedContinuousFunction.ofNormedAddCommGroup g hgc Cg hCg
    have hΨ_coe : (Ψ : EucSpace d → EucSpace d) = g := rfl
    have herr_μ : ∫ x, ‖(optimalTransportMap μ ν x - x) - Ψ x‖ ^ 2 ∂(wMeasure μ) < ε₁ ^ 2 := by
      have hmem_sub : MemLp (fun x ↦ (optimalTransportMap μ ν x - x) - Ψ x) 2 (wMeasure μ) :=
        hdisp_μ.sub ((memLp_const ‖Ψ‖).mono' (by fun_prop)
          (.of_forall fun x ↦ Ψ.norm_coe_le_norm x))
      have hnorm_le : ‖hmem_sub.toLp _‖ ≤ ε₁ / 2 := by
        rw [Lp.norm_toLp]
        have hfg' : eLpNorm (fun x ↦ optimalTransportMap μ ν x - x - Ψ x) 2 (wMeasure μ) ≤
            ENNReal.ofReal (ε₁ / 2) := by
          have hsub_eq : (fun x ↦ optimalTransportMap μ ν x - x - Ψ x) =
              (fun x ↦ optimalTransportMap μ ν x - x) - g := by
            ext x
            simp [hΨ_coe]
          rwa [hsub_eq]
        exact ENNReal.toReal_le_of_le_ofReal (half_pos hε₁).le hfg'
      have hsq_eq : ‖hmem_sub.toLp _‖ ^ 2 =
          ∫ x, ‖(optimalTransportMap μ ν x - x) - Ψ x‖ ^ 2 ∂(wMeasure μ) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmem_sub.coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      rw [← hsq_eq]
      nlinarith [norm_nonneg (hmem_sub.toLp _)]
    let sqΨ : BoundedContinuousFunction (EucSpace d) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ‖Ψ x‖ ^ 2) (by fun_prop)
        (‖Ψ‖ ^ 2) (fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (Ψ.norm_coe_le_norm x) 2)
    have htend_sub : Tendsto (fun k ↦ μs' (ms k)) atTop (𝓝 μ) :=
      htend'.comp hms_mono.tendsto_atTop
    have htend_err : Tendsto
        (fun k ↦ ∫ x, ‖(optimalTransportMap (μs' (ms k)) ν x - x) - Ψ x‖ ^ 2
          ∂(wMeasure (μs' (ms k))))
        atTop (𝓝 (∫ x, ‖(optimalTransportMap μ ν x - x) - Ψ x‖ ^ 2 ∂(wMeasure μ))) := by
      have hfun : (fun k ↦ ∫ x, ‖(optimalTransportMap (μs' (ms k)) ν x - x) - Ψ x‖ ^ 2
          ∂(wMeasure (μs' (ms k)))) =
          fun k ↦ dist (μs' (ms k)) ν ^ 2 -
            2 * ∫ z, ⟪z.2 - z.1, Ψ z.1⟫_ℝ
              ∂(πs (ms k) : Measure (EucSpace d × EucSpace d)) +
            ∫ x, sqΨ x ∂(wMeasure (μs' (ms k))) := by
        ext k
        exact integral_norm_disp_sub_bcf_sq (hμs_abs (ns (ms k))) ν Ψ
      rw [hfun, integral_norm_disp_sub_bcf_sq hμ_abs ν Ψ, ← hπ_eq]
      have ht1 : Tendsto (fun k ↦ dist (μs' (ms k)) ν ^ 2) atTop (𝓝 (dist μ ν ^ 2)) :=
        (htend_sub.dist tendsto_const_nhds).pow 2
      have ht2 := tendsto_integral_inner_disp_bcf_of_tendsto_plans htend_sub
        (fun k ↦ by
          have hk : TauCeti.IsOptimalCoupling cost ((πs ∘ ms) k : Measure _)
              ((μs' (ms k) : ProbabilityMeasure _).toMeasure)
              ((ν : ProbabilityMeasure _).toMeasure) := hopt_πs (ms k)
          dsimp only [cost] at hk
          simpa only [← wMeasure_def] using hk)
        (by
          have hπ' := hπ_opt'
          dsimp only [cost] at hπ'
          exact hπ')
        hπ_tend Ψ
      have ht3 : Tendsto (fun k ↦ ∫ x, sqΨ x ∂(wMeasure (μs' (ms k)))) atTop
          (𝓝 (∫ x, sqΨ x ∂(wMeasure μ))) :=
        convergesNarrowly_iff.1 (Tendsto.convergesNarrowly htend_sub) sqΨ
      exact (ht1.sub (ht2.const_mul 2)).add ht3
    have hcs_rem : ∀ (σ : WSpace d) (hσ : IsAbsCont σ) (ζ_Lp : Lp (EucSpace d) 2 (wMeasure σ)),
        ∫ x, ‖(optimalTransportMap σ ν x - x) - Ψ x‖ ^ 2 ∂(wMeasure σ) < ε₁ ^ 2 →
        |∫ x, ⟪ζ_Lp x, optimalTransportMap σ ν x - x⟫_ℝ ∂(wMeasure σ) -
          ∫ x, ⟪Ψ x, ζ_Lp x⟫_ℝ ∂(wMeasure σ)| ≤ ‖ζ_Lp‖ * ε₁ := by
      intro σ hσ ζ_Lp hlt_err
      have hdisp_σ : MemLp (fun x ↦ optimalTransportMap σ ν x - x) 2 (wMeasure σ) :=
        (hσ.memLp_optimalTransportMap ν).sub (memLp_id_wMeasure σ)
      have hΨ_σ : MemLp (fun x ↦ Ψ x) 2 (wMeasure σ) :=
        (memLp_const ‖Ψ‖).mono' (by fun_prop) (.of_forall fun x ↦ Ψ.norm_coe_le_norm x)
      have hrem_σ : MemLp (fun x ↦ (optimalTransportMap σ ν x - x) - Ψ x) 2 (wMeasure σ) :=
        hdisp_σ.sub hΨ_σ
      have heq_inner : ∫ x, ⟪ζ_Lp x, optimalTransportMap σ ν x - x⟫_ℝ ∂(wMeasure σ) -
          ∫ x, ⟪Ψ x, ζ_Lp x⟫_ℝ ∂(wMeasure σ) = ⟪ζ_Lp, hrem_σ.toLp _⟫_ℝ := by
        have hint_a : Integrable (fun x ↦ ⟪ζ_Lp x, optimalTransportMap σ ν x - x⟫_ℝ)
            (wMeasure σ) := by
          have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ζ_Lp)).1
            (Lp.memLp ζ_Lp)
          have h2 := (memLp_two_iff_integrable_sq_norm hdisp_σ.aestronglyMeasurable).1 hdisp_σ
          refine (h1.add h2).mono' ((Lp.aestronglyMeasurable ζ_Lp).inner
            hdisp_σ.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
          simp only [Pi.add_apply, Real.norm_eq_abs]
          nlinarith [abs_real_inner_le_norm (ζ_Lp x) (optimalTransportMap σ ν x - x),
            sq_nonneg (‖ζ_Lp x‖ - ‖optimalTransportMap σ ν x - x‖)]
        have hint_b : Integrable (fun x ↦ ⟪Ψ x, ζ_Lp x⟫_ℝ) (wMeasure σ) := by
          have h1 := (memLp_two_iff_integrable_sq_norm hΨ_σ.aestronglyMeasurable).1 hΨ_σ
          have h2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ζ_Lp)).1
            (Lp.memLp ζ_Lp)
          refine (h1.add h2).mono' (hΨ_σ.aestronglyMeasurable.inner
            (Lp.aestronglyMeasurable ζ_Lp)) (.of_forall fun x ↦ ?_)
          simp only [Pi.add_apply, Real.norm_eq_abs]
          nlinarith [abs_real_inner_le_norm (Ψ x) (ζ_Lp x), sq_nonneg (‖Ψ x‖ - ‖ζ_Lp x‖)]
        rw [← integral_sub hint_a hint_b, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hrem_σ.coeFn_toLp] with x hx
        have hcomm : ⟪Ψ x, ζ_Lp x⟫_ℝ = ⟪ζ_Lp x, Ψ x⟫_ℝ := real_inner_comm (ζ_Lp x) (Ψ x)
        have hsub : ⟪ζ_Lp x, (optimalTransportMap σ ν x - x) - Ψ x⟫_ℝ =
            ⟪ζ_Lp x, optimalTransportMap σ ν x - x⟫_ℝ - ⟪ζ_Lp x, Ψ x⟫_ℝ :=
          inner_sub_right _ _ _
        rw [hx]
        linarith
      have hnorm_rem : ‖hrem_σ.toLp _‖ ≤ ε₁ := by
        have hsq_rem : ‖hrem_σ.toLp _‖ ^ 2 =
            ∫ x, ‖(optimalTransportMap σ ν x - x) - Ψ x‖ ^ 2 ∂(wMeasure σ) := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hrem_σ.coeFn_toLp] with x hx
          rw [hx, real_inner_self_eq_norm_sq]
        have hlt_sq : ‖hrem_σ.toLp _‖ ^ 2 < ε₁ ^ 2 := hsq_rem ▸ hlt_err
        have hsqrt := Real.sqrt_le_sqrt hlt_sq.le
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε₁.le] at hsqrt
      rw [heq_inner]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hnorm_rem (norm_nonneg _))
    have hev_err := htend_err.eventually (gt_mem_nhds herr_μ)
    have hev_weak := ((hweak Ψ).comp (hns.comp hms_mono.tendsto_atTop)).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 3))
    filter_upwards [hev_err, hev_weak] with k hk_err hk_weak
    rw [Real.dist_eq] at hk_weak ⊢
    have hb_k := (hcs_rem (μs' (ms k)) (hμs_abs (ns (ms k))) (ξs (ns (ms k))) hk_err).trans
      (mul_le_mul_of_nonneg_right (hξ_norm (ns (ms k))) hε₁.le)
    have hb_μ := hcs_rem μ hμ_abs ξ herr_μ
    have hsum_eps : B * ε₁ + ‖ξ‖ * ε₁ < δ / 2 := by
      have h1 : (B + ‖ξ‖) * ε₁ < K_norm * ε₁ := by
        dsimp [K_norm]
        nlinarith
      have h2 : K_norm * ε₁ = δ / 4 := by
        dsimp [ε₁]
        field_simp [hK_pos.ne']
      linarith
    set ak := ∫ x, ⟪ξs (ns (ms k)) x, optimalTransportMap (μs' (ms k)) ν x - x⟫_ℝ
      ∂(wMeasure (μs' (ms k)))
    set bk := ∫ x, ⟪Ψ x, ξs (ns (ms k)) x⟫_ℝ ∂(wMeasure (μs' (ms k)))
    set aμ := ∫ x, ⟪ξ x, optimalTransportMap μ ν x - x⟫_ℝ ∂(wMeasure μ)
    set bμ := ∫ x, ⟪Ψ x, ξ x⟫_ℝ ∂(wMeasure μ)
    have hbk_eq : ((fun n ↦ ∫ x, ⟪Ψ x, ξs n x⟫_ℝ ∂(wMeasure (μs n))) ∘ ns ∘ ms) k = bk := rfl
    rw [hbk_eq] at hk_weak
    have hid : ak - aμ = (ak - bk) + (bk - bμ) - (aμ - bμ) := by ring
    have htri : |ak - aμ| ≤ |ak - bk| + |bk - bμ| + |aμ - bμ| := by
      rw [hid]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  have hμ_top : φ μ ≠ ⊤ := lt_top_iff_ne_top.1 (mem_effDom_iff.1 hμ_dom)
  have hν_top : φ ν ≠ ⊤ := lt_top_iff_ne_top.1 (mem_effDom_iff.1 hν_dom)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, φ μ = r := ⟨(φ μ).toReal, (EReal.coe_toReal hμ_top (hbot μ)).symm⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, φ ν = s := ⟨(φ ν).toReal, (EReal.coe_toReal hν_top (hbot ν)).symm⟩
  rw [hr, hs, ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hev_φ : ∀ᶠ n in atTop, ((r - η / 2 : ℝ) : EReal) < φ (μs n) := by
    have hlt_μ : ((r - η / 2 : ℝ) : EReal) < φ μ := by
      rw [hr, EReal.coe_lt_coe_iff]
      linarith
    exact htend.eventually (hφ_lsc.lowerSemicontinuousAt μ ((r - η / 2 : ℝ) : EReal) hlt_μ)
  have hev_a : ∀ᶠ n in atTop,
      ∫ x, ⟪ξ x, optimalTransportMap μ ν x - x⟫_ℝ ∂(wMeasure μ) - η / 2 <
        ∫ x, ⟪ξs n x, optimalTransportMap (μs n) ν x - x⟫_ℝ ∂(wMeasure (μs n)) :=
    htend_pair.eventually (lt_mem_nhds (by linarith))
  obtain ⟨n, hn_φ, hn_a⟩ := (hev_φ.and hev_a).exists
  have hn_top : φ (μs n) ≠ ⊤ := lt_top_iff_ne_top.1 (mem_effDom_iff.1 (hdom_n n))
  obtain ⟨rn, hrn⟩ : ∃ rn : ℝ, φ (μs n) = rn :=
    ⟨(φ (μs n)).toReal, (EReal.coe_toReal hn_top (hbot (μs n))).symm⟩
  have hstep := hineq_n n ν hν_dom
  rw [hrn, hs, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
  rw [hrn, EReal.coe_lt_coe_iff] at hn_φ
  linarith

/-! ### Section 2: One-dimensional uniform laws and sharpness of lower semicontinuity -/

private noncomputable def eucOneIso : EucSpace 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv r := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hsqrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs] at hsqrt
    exact hsqrt.symm

private lemma eucOneIso_apply (x : EucSpace 1) : eucOneIso x = x 0 := rfl

private lemma eucOneIso_symm_apply_zero (r : ℝ) : (eucOneIso.symm r) 0 = r := rfl

private noncomputable def unifIooProb : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Ioo (0 : ℝ) 1), ⟨by simp⟩⟩

private noncomputable def unifCenteredWSpace (a : ℝ) : WSpace 1 :=
  let f : ℝ → EucSpace 1 := fun t ↦ eucOneIso.symm (a * (t - 1 / 2))
  have hf_cont : Continuous f := by fun_prop
  have hf_L2 : MemLp f 2 (unifIooProb : Measure ℝ) :=
    (memLp_const (|a| + 1)).mono' hf_cont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        simp only [f, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_mul]
        have ht1 : |t - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        nlinarith [abs_nonneg a])
  TauCeti.WassersteinSpace.mk (unifIooProb.map f) <| by
    rw [ProbabilityMeasure.toMeasure_map,
      TauCeti.hasFiniteMoment_map_iff_memLp_edist hf_cont.measurable.aemeasurable 0]
    exact (memLp_congr_eNorm hf_L2.aestronglyMeasurable
      (measurable_edist_left.comp hf_cont.measurable).aestronglyMeasurable
      (.of_forall fun t ↦ by simp [eDist_eq_eNorm_sub])).1 hf_L2

private lemma wMeasure_unifCenteredWSpace (a : ℝ) :
    wMeasure (unifCenteredWSpace a) =
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t ↦ eucOneIso.symm (a * (t - 1 / 2))) := by
  unfold unifCenteredWSpace
  rw [wMeasure_mk, ProbabilityMeasure.toMeasure_map]
  rfl

private lemma isAbsCont_unifCenteredWSpace {a : ℝ} (ha : 0 < a) :
    IsAbsCont (unifCenteredWSpace a) := by
  rw [isAbsCont_iff, wMeasure_unifCenteredWSpace]
  let fa : ℝ → ℝ := fun t ↦ a * (t - 1 / 2)
  let ga : ℝ → ℝ := fun y ↦ a⁻¹ * y + 1 / 2
  have hmap_fa : (volume.restrict (Ioo (0 : ℝ) 1)).map fa ≪ (volume : Measure ℝ) := by
    have hlip : LipschitzOnWith (Real.toNNReal a⁻¹) ga univ := by
      rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ (inv_nonneg.2 ha.le)]
      intro y₁ _ y₂ _
      simp only [ga, Real.dist_eq]
      have hsub : (a⁻¹ * y₁ + 1 / 2) - (a⁻¹ * y₂ + 1 / 2) = a⁻¹ * (y₁ - y₂) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.2 ha.le)]
    refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN_vol ↦ ?_
    rw [Measure.map_apply (by fun_prop) hN_meas]
    have hsub_pre : fa ⁻¹' N ⊆ ga '' N := fun t ht ↦
      ⟨fa t, ht, by dsimp [fa, ga]; field_simp [ha.ne']; ring⟩
    have himg0 : (volume : Measure ℝ) (ga '' N) = 0 :=
      (hlip.mono (Set.subset_univ N)).addHaar_image_eq_zero volume volume le_rfl hN_vol
    exact le_antisymm
      ((Measure.restrict_apply_le _ _).trans (le_of_eq (measure_mono_null hsub_pre himg0)))
      bot_le
  have hcomp : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t ↦ eucOneIso.symm (fa t)) =
      ((volume.restrict (Ioo (0 : ℝ) 1)).map fa).map eucOneIso.symm :=
    (Measure.map_map eucOneIso.symm.continuous.measurable (by fun_prop)).symm
  rw [hcomp]
  exact (hmap_fa.map eucOneIso.symm.continuous.measurable).trans
    eucOneIso.symm.measurePreserving.map_eq.absolutelyContinuous

private noncomputable def meanWSpace1 (ν : WSpace 1) : ℝ :=
  ∫ x, x 0 ∂(wMeasure ν)

private lemma hasQuadraticGrowth_coord0 : HasQuadraticGrowth (fun x : EucSpace 1 ↦ x 0) := by
  refine hasQuadraticGrowth_iff.2 ⟨1, zero_lt_one, fun x ↦ ?_⟩
  have hnorm : |x 0| = ‖x‖ := by
    rw [← Real.norm_eq_abs, ← eucOneIso_apply, LinearIsometryEquiv.norm_map]
  rw [hnorm, one_mul]
  nlinarith [sq_nonneg (‖x‖ - 1 / 2), norm_nonneg x]

private lemma continuous_meanWSpace1 : Continuous meanWSpace1 :=
  continuous_integral_of_hasQuadraticGrowth (EuclideanSpace.proj 0).continuous
    hasQuadraticGrowth_coord0

private lemma meanWSpace1_geodesic {ν₀ ν₁ : WSpace 1} {γ : ℝ → WSpace 1}
    (hγ : TauCeti.IsGeodesicSegment γ ν₀ ν₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    meanWSpace1 (γ t) = (1 - t) * meanWSpace1 ν₀ + t * meanWSpace1 ν₁ := by
  obtain ⟨σ, hσ, hγ_eq⟩ := (TauCeti.WassersteinSpace.isGeodesicSegment_iff_exists_isOptimalCoupling
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top).1 hγ
  have _ : IsProbabilityMeasure σ := hσ.toIsCoupling.isProbabilityMeasure
  have hfst := hσ.toIsCoupling.measurePreserving_fst
  have hsnd := hσ.toIsCoupling.measurePreserving_snd
  have hint0 : Integrable (fun x : EucSpace 1 ↦ x 0) (wMeasure ν₀) :=
    hasQuadraticGrowth_coord0.integrable ν₀ (EuclideanSpace.proj 0).continuous.aestronglyMeasurable
  have hint1 : Integrable (fun x : EucSpace 1 ↦ x 0) (wMeasure ν₁) :=
    hasQuadraticGrowth_coord0.integrable ν₁ (EuclideanSpace.proj 0).continuous.aestronglyMeasurable
  have hz1 : Integrable (fun z : EucSpace 1 × EucSpace 1 ↦ z.1 0) σ :=
    (integrable_map_measure (EuclideanSpace.proj 0).continuous.aestronglyMeasurable
      measurable_fst.aemeasurable).1 (hfst.map_eq.symm ▸ wMeasure_def ν₀ ▸ hint0)
  have hz2 : Integrable (fun z : EucSpace 1 × EucSpace 1 ↦ z.2 0) σ :=
    (integrable_map_measure (EuclideanSpace.proj 0).continuous.aestronglyMeasurable
      measurable_snd.aemeasurable).1 (hsnd.map_eq.symm ▸ wMeasure_def ν₁ ▸ hint1)
  rw [meanWSpace1, wMeasure_def, hγ_eq t ht,
    integral_map (by fun_prop) (EuclideanSpace.proj 0).continuous.aestronglyMeasurable]
  have hlin : (fun z : EucSpace 1 × EucSpace 1 ↦ ((1 - t) • z.1 + t • z.2) 0) =
      fun z ↦ (1 - t) * z.1 0 + t * z.2 0 := by
    ext z
    simp
  rw [hlin, integral_add (hz1.const_mul _) (hz2.const_mul _), integral_const_mul,
    integral_const_mul]
  have hi1 : ∫ z, z.1 0 ∂σ = meanWSpace1 ν₀ := by
    rw [meanWSpace1, wMeasure_def, ← hfst.map_eq,
      integral_map measurable_fst.aemeasurable
        (EuclideanSpace.proj 0).continuous.aestronglyMeasurable]
  have hi2 : ∫ z, z.2 0 ∂σ = meanWSpace1 ν₁ := by
    rw [meanWSpace1, wMeasure_def, ← hsnd.map_eq,
      integral_map measurable_snd.aemeasurable
        (EuclideanSpace.proj 0).continuous.aestronglyMeasurable]
  rw [hi1, hi2]

private lemma integral_Ioo_sub_half :
    ∫ t in Ioo (0 : ℝ) 1, (t - 1 / 2) = 0 := by
  rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2 / 2) (t - 1 / 2) t := fun t _ ↦ by
    simpa using (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 2).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub continuous_const).intervalIntegrable 0 1)]
  norm_num

private lemma meanWSpace1_unifCenteredWSpace_one : meanWSpace1 (unifCenteredWSpace 1) = 0 := by
  rw [meanWSpace1, wMeasure_unifCenteredWSpace,
    integral_map (by fun_prop) (EuclideanSpace.proj 0).continuous.aestronglyMeasurable]
  simpa [eucOneIso_symm_apply_zero] using integral_Ioo_sub_half

private lemma integral_inner_zero_right (ν : WSpace 1)
    (ζ : BoundedContinuousFunction (EucSpace 1) (EucSpace 1)) :
    ∫ x, ⟪ζ x, (0 : Lp (EucSpace 1) 2 (wMeasure ν)) x⟫_ℝ ∂(wMeasure ν) = 0 := by
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [Lp.coeFn_zero (EucSpace 1) 2 (wMeasure ν)] with x hx
  change (0 : Lp (EucSpace 1) 2 (wMeasure ν)) x = 0 at hx
  change ⟪ζ x, (0 : Lp (EucSpace 1) 2 (wMeasure ν)) x⟫_ℝ = 0
  rw [hx, inner_zero_right]

/-! ### Section 3: Quantile isometry on the centered uniform segment -/

private noncomputable def wSpace1ToReal : WSpace 1 ≃ᵢ TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mapIsometryEquiv (p := 2)
    eucOneIso.toHomeomorph.toMeasurableEquiv eucOneIso.isometry

private noncomputable def quantileWSpace1 (ν : WSpace 1) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  TauCeti.WassersteinSpace.quantileLp (wSpace1ToReal ν)

private lemma isometry_quantileWSpace1 : Isometry quantileWSpace1 :=
  TauCeti.WassersteinSpace.isometry_quantileLp.comp wSpace1ToReal.isometry

private lemma quantileWSpace1_dirac_zero : quantileWSpace1 (diracWSpace 0) = 0 := by
  have hmap : ((wSpace1ToReal (diracWSpace 0) : ProbabilityMeasure ℝ) : Measure ℝ) =
      Measure.dirac 0 := by
    have h1 := congrArg
      (fun p : TauCeti.WassersteinSpace 2 ℝ ↦ ((p : ProbabilityMeasure ℝ) : Measure ℝ))
      (TauCeti.WassersteinSpace.mapIsometryEquiv_apply (p := 2)
        eucOneIso.toHomeomorph.toMeasurableEquiv eucOneIso.isometry (diracWSpace 0))
    change ((wSpace1ToReal (diracWSpace 0) : ProbabilityMeasure ℝ) : Measure ℝ) = _ at h1
    rw [h1, TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map,
      ← wMeasure_def, wMeasure_diracWSpace,
      Measure.map_dirac' eucOneIso.toHomeomorph.toMeasurableEquiv.measurable]
    simp [eucOneIso_apply]
  apply Lp.ext
  filter_upwards [TauCeti.WassersteinSpace.coeFn_quantileLp (wSpace1ToReal (diracWSpace 0)),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
    ae_restrict_mem measurableSet_Ioo] with t ht h0 ht_mem
  unfold quantileWSpace1
  rw [ht, h0, hmap, Pi.zero_apply]
  exact Set.mem_singleton_iff.1 <|
    Set.ordConnected_singleton.quantile_mem
      ((ae_dirac_iff (measurableSet_singleton 0)).2 (Set.mem_singleton 0)) ht_mem.1 ht_mem.2

private lemma norm_sq_quantileWSpace1 (σ : WSpace 1) :
    ‖quantileWSpace1 σ‖ ^ 2 = ∫ x, ‖x‖ ^ 2 ∂(wMeasure σ) := by
  have hiso : ‖quantileWSpace1 σ‖ = dist σ (diracWSpace 0) := by
    rw [← dist_zero_right, ← quantileWSpace1_dirac_zero]
    exact isometry_quantileWSpace1.dist_eq σ (diracWSpace 0)
  rw [hiso]
  obtain ⟨γ, hγ⟩ :=
    TauCeti.exists_isOptimalCoupling_edist_rpow (wMeasure σ) (wMeasure (diracWSpace 0)) 2
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hγ' := hγ
  rw [wMeasure_def, wMeasure_def] at hγ'
  rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hγ']
  have hae2 : ∀ᵐ z ∂γ, z.2 = 0 := by
    have hsnd : γ.snd = Measure.dirac 0 := by
      have h0 := hγ.toIsCoupling.snd_eq
      rwa [wMeasure_diracWSpace] at h0
    rw [← ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton 0)]
    change ∀ᵐ y ∂γ.snd, y = 0
    rw [hsnd]
    exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  have heq : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ = ∫ z, ‖z.1‖ ^ 2 ∂γ :=
    integral_congr_ae (hae2.mono fun z hz ↦ by simp [hz])
  rw [heq, ← hγ.toIsCoupling.measurePreserving_fst.map_eq,
    integral_map measurable_fst.aemeasurable (by fun_prop)]

private lemma integral_inner_eq_inner_quantileWSpace1 {σ ν : WSpace 1}
    {γ : Measure (EucSpace 1 × EucSpace 1)}
    (hγ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      (wMeasure σ) (wMeasure ν)) :
    ∫ z, ⟪z.1, z.2⟫_ℝ ∂γ = ⟪quantileWSpace1 σ, quantileWSpace1 ν⟫_ℝ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hfst := hγ.toIsCoupling.measurePreserving_fst
  have hsnd := hγ.toIsCoupling.measurePreserving_snd
  have hm1 : MemLp (fun z : EucSpace 1 × EucSpace 1 ↦ z.1) 2 γ :=
    (memLp_id_wMeasure σ).comp_measurePreserving hfst
  have hm2 : MemLp (fun z : EucSpace 1 × EucSpace 1 ↦ z.2) 2 γ :=
    (memLp_id_wMeasure ν).comp_measurePreserving hsnd
  have hi1 : Integrable (fun z : EucSpace 1 × EucSpace 1 ↦ ‖z.1‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).1 hm1
  have hi2 : Integrable (fun z : EucSpace 1 × EucSpace 1 ↦ ‖z.2‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).1 hm2
  have hinner : Integrable (fun z : EucSpace 1 × EucSpace 1 ↦ ⟪z.1, z.2⟫_ℝ) γ := by
    refine (hi1.add hi2).mono' (hm1.aestronglyMeasurable.inner hm2.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [abs_real_inner_le_norm z.1 z.2, sq_nonneg (‖z.1‖ - ‖z.2‖)]
  have hγ' := hγ
  rw [wMeasure_def, wMeasure_def] at hγ'
  have hdist1 : dist σ ν ^ 2 =
      ∫ x, ‖x‖ ^ 2 ∂(wMeasure σ) - 2 * ∫ z, ⟪z.1, z.2⟫_ℝ ∂γ + ∫ y, ‖y‖ ^ 2 ∂(wMeasure ν) := by
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hγ']
    have hpt : (fun z : EucSpace 1 × EucSpace 1 ↦ ‖z.1 - z.2‖ ^ 2) =
        fun z ↦ (‖z.1‖ ^ 2 - 2 * ⟪z.1, z.2⟫_ℝ) + ‖z.2‖ ^ 2 :=
      funext fun z ↦ norm_sub_sq_real z.1 z.2
    have h1 := integral_add (hi1.sub (hinner.const_mul 2)) hi2
    have h2 := integral_sub hi1 (hinner.const_mul 2)
    have h3 : ∫ z : EucSpace 1 × EucSpace 1, 2 * ⟪z.1, z.2⟫_ℝ ∂γ =
        2 * ∫ z : EucSpace 1 × EucSpace 1, ⟪z.1, z.2⟫_ℝ ∂γ := integral_const_mul _ _
    simp only [Pi.sub_apply] at h1 h2
    rw [hpt, h1, h2, h3]
    have h1 : ∫ z, ‖z.1‖ ^ 2 ∂γ = ∫ x, ‖x‖ ^ 2 ∂(wMeasure σ) := by
      rw [← hfst.map_eq, integral_map measurable_fst.aemeasurable (by fun_prop)]
    have h2 : ∫ z, ‖z.2‖ ^ 2 ∂γ = ∫ y, ‖y‖ ^ 2 ∂(wMeasure ν) := by
      rw [← hsnd.map_eq, integral_map measurable_snd.aemeasurable (by fun_prop)]
    rw [h1, h2]
  have hdist2 : dist σ ν ^ 2 =
      ∫ x, ‖x‖ ^ 2 ∂(wMeasure σ) - 2 * ⟪quantileWSpace1 σ, quantileWSpace1 ν⟫_ℝ +
        ∫ y, ‖y‖ ^ 2 ∂(wMeasure ν) := by
    rw [← isometry_quantileWSpace1.dist_eq σ ν, dist_eq_norm, norm_sub_sq_real,
      norm_sq_quantileWSpace1 σ, norm_sq_quantileWSpace1 ν]
  linarith

private lemma memLp_quantileProfile :
    MemLp (fun t : ℝ ↦ t - 1 / 2) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_const (1 : ℝ)).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ t - 1 / 2).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2])

private noncomputable def quantileProfileLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_quantileProfile.toLp (fun t ↦ t - 1 / 2)

private lemma norm_sq_quantileProfileLp : ‖quantileProfileLp‖ ^ 2 = 1 / 12 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun t ↦ ⟪quantileProfileLp t, quantileProfileLp t⟫_ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ (t - 1 / 2) ^ 2 := by
    filter_upwards [memLp_quantileProfile.coeFn_toLp] with t ht
    change quantileProfileLp t = t - 1 / 2 at ht
    rw [ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := fun t _ ↦ by
    simpa [pow_two] using (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 3).div_const 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1)]
  norm_num

private lemma quantileProfileLp_ne_zero : quantileProfileLp ≠ 0 := by
  intro h0
  have hsq := norm_sq_quantileProfileLp
  rw [h0, norm_zero] at hsq
  norm_num at hsq

private lemma quantileWSpace1_unifCenteredWSpace {a : ℝ} (ha : 0 ≤ a) :
    quantileWSpace1 (unifCenteredWSpace a) = a • quantileProfileLp := by
  have hmap : ((wSpace1ToReal (unifCenteredWSpace a) : ProbabilityMeasure ℝ) : Measure ℝ) =
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t ↦ a * (t - 1 / 2)) := by
    have h1 := congrArg
      (fun p : TauCeti.WassersteinSpace 2 ℝ ↦ ((p : ProbabilityMeasure ℝ) : Measure ℝ))
      (TauCeti.WassersteinSpace.mapIsometryEquiv_apply (p := 2)
        eucOneIso.toHomeomorph.toMeasurableEquiv eucOneIso.isometry (unifCenteredWSpace a))
    change ((wSpace1ToReal (unifCenteredWSpace a) : ProbabilityMeasure ℝ) : Measure ℝ) = _ at h1
    rw [h1, TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map,
      ← wMeasure_def, wMeasure_unifCenteredWSpace,
      Measure.map_map eucOneIso.toHomeomorph.toMeasurableEquiv.measurable (by fun_prop)]
    rfl
  have hmono : MonotoneOn (fun t : ℝ ↦ a * (t - 1 / 2)) (Ioo 0 1) :=
    fun t₁ _ t₂ _ h12 ↦ mul_le_mul_of_nonneg_left (by linarith) ha
  apply Lp.ext
  filter_upwards [TauCeti.WassersteinSpace.coeFn_quantileLp (wSpace1ToReal (unifCenteredWSpace a)),
    hmap ▸ Measure.quantile_map_volume_Ioo_ae hmono,
    Lp.coeFn_smul a quantileProfileLp, memLp_quantileProfile.coeFn_toLp] with t h1 h2 h3 h4
  unfold quantileWSpace1
  change quantileProfileLp t = t - 1 / 2 at h4
  rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul]

private lemma unifCenteredWSpace_zero : unifCenteredWSpace 0 = diracWSpace 0 := by
  apply isometry_quantileWSpace1.injective
  rw [quantileWSpace1_unifCenteredWSpace le_rfl, zero_smul, quantileWSpace1_dirac_zero]

private lemma unifCenteredWSpace_injOn : Set.InjOn unifCenteredWSpace (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  have hq := congrArg quantileWSpace1 hab
  rw [quantileWSpace1_unifCenteredWSpace ha, quantileWSpace1_unifCenteredWSpace hb] at hq
  exact smul_left_injective ℝ quantileProfileLp_ne_zero hq

private lemma geodesic_unifCenteredWSpace {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    {γ : ℝ → WSpace 1}
    (hγ : TauCeti.IsGeodesicSegment γ (unifCenteredWSpace a₀) (unifCenteredWSpace a₁))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    γ s = unifCenteredWSpace ((1 - s) * a₀ + s * a₁) := by
  apply isometry_quantileWSpace1.injective
  have hline : quantileWSpace1 (γ s) =
      AffineMap.lineMap (quantileWSpace1 (unifCenteredWSpace a₀))
        (quantileWSpace1 (unifCenteredWSpace a₁)) s :=
    TauCeti.WassersteinSpace.quantileLp_apply_eq_lineMap
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
      (hγ.comp_isometry wSpace1ToReal.isometry) hs
  have hcomb : 0 ≤ (1 - s) * a₀ + s * a₁ := by nlinarith [hs.1, hs.2]
  rw [hline, quantileWSpace1_unifCenteredWSpace ha₀, quantileWSpace1_unifCenteredWSpace ha₁,
    quantileWSpace1_unifCenteredWSpace hcomb, AffineMap.lineMap_apply_module, add_smul,
    smul_smul, smul_smul]

private lemma isClosed_unifCenteredWSpace_Icc :
    IsClosed (unifCenteredWSpace '' Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn unifCenteredWSpace (Icc (0 : ℝ) 1) := by
    rw [isometry_quantileWSpace1.isUniformInducing.isInducing.continuousOn_iff]
    refine ContinuousOn.congr (f := fun a : ℝ ↦ a • quantileProfileLp)
      (continuous_id.smul continuous_const).continuousOn fun a ha ↦ ?_
    exact quantileWSpace1_unifCenteredWSpace ha.1
  exact (isCompact_Icc.image_of_continuousOn hcont).isClosed

/-! ### Section 4: Sharpness counterexamples for subdifferential graph closedness -/

/-- Sharpness of lower semicontinuity in `mem_frechetSubdiff_of_tendsto_weak`: on the centered
uniform geodesic segment $\{U([-a/2, a/2]) : a \in (0, 1]\} \subset
\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$, there exist a proper, geodesically convex functional
$\varphi : \mathcal{P}_2(\mathbb{R}) \to (-\infty, +\infty]$ (not lower semicontinuous)
satisfying $\mathrm{dom}(\partial_F^- \varphi) \subseteq \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$,
absolutely continuous laws $\mu_n, \mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ with
$\mu \in \mathrm{dom}(\varphi)$ and $\mu_n \to \mu$ in $\mathcal{P}_2(\mathbb{R})$, and
subgradients $\xi_n = 0 \in \partial_F^- \varphi(\mu_n)$ with bounded $L^2(\mu_n)$ norms
converging weakly to $0 \in L^2(\mathbb{R}, \mathbb{R}, \mu)$ such that
$0 \notin \partial_F^- \varphi(\mu)$. -/
theorem exists_counterexample_closesubdiff_without_lsc :
    ∃ (φ : WSpace 1 → EReal) (μs : ℕ → WSpace 1) (μ : WSpace 1)
      (ξs : ∀ n, Lp (EucSpace 1) 2 (wMeasure (μs n)))
      (ξ : Lp (EucSpace 1) 2 (wMeasure μ)),
      IsProperFunctional φ ∧
      IsConvexAlongGeodesics φ ∧
      (∀ ν : WSpace 1, (frechetSubdiff φ ν).Nonempty → IsAbsCont ν) ∧
      (∀ n, IsAbsCont (μs n)) ∧
      IsAbsCont μ ∧
      μ ∈ effDom φ ∧
      Tendsto μs atTop (𝓝 μ) ∧
      (∀ n, ξs n ∈ frechetSubdiff φ (μs n)) ∧
      BddAbove (Set.range fun n ↦ ‖ξs n‖) ∧
      (∀ ζ : BoundedContinuousFunction (EucSpace 1) (EucSpace 1),
        Tendsto (fun n ↦ ∫ x, ⟪ζ x, ξs n x⟫_ℝ ∂(wMeasure (μs n))) atTop
          (𝓝 (∫ x, ⟪ζ x, ξ x⟫_ℝ ∂(wMeasure μ)))) ∧
      ξ ∉ frechetSubdiff φ μ := by
  classical
  let φ : WSpace 1 → EReal := fun ν ↦
    if ν = unifCenteredWSpace 1 then 1
    else if ∃ a ∈ Ioo (0 : ℝ) 1, ν = unifCenteredWSpace a then 0
    else ⊤
  have hφ_ne_bot : ∀ ν, φ ν ≠ ⊥ := fun ν ↦ by
    dsimp only [φ]
    split_ifs
    · exact EReal.coe_ne_bot 1
    · exact EReal.coe_ne_bot 0
    · exact top_ne_bot
  have hφ_nonneg : ∀ ν, (0 : EReal) ≤ φ ν := fun ν ↦ by
    dsimp only [φ]
    split_ifs <;> simp
  have hφ_one : φ (unifCenteredWSpace 1) = (1 : EReal) := by
    simp [φ]
  have hφ_Ioo : ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 → φ (unifCenteredWSpace a) = (0 : EReal) := by
    intro a ha
    have hne : unifCenteredWSpace a ≠ unifCenteredWSpace 1 := fun h ↦
      ha.2.ne (unifCenteredWSpace_injOn ha.1.le zero_le_one h)
    have hex : ∃ b ∈ Ioo (0 : ℝ) 1, unifCenteredWSpace a = unifCenteredWSpace b := ⟨a, ha, rfl⟩
    simp only [φ, hne, hex, ↓reduceIte]
  have hφ_dom : ∀ ν, φ ν ≠ ⊤ → ∃ a ∈ Ioc (0 : ℝ) 1, ν = unifCenteredWSpace a := by
    intro ν hntop
    dsimp only [φ] at hntop
    split_ifs at hntop with h1 h2
    · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, h1⟩
    · rcases h2 with ⟨a, ha, rfl⟩
      exact ⟨a, ⟨ha.1, ha.2.le⟩, rfl⟩
    · exact absurd rfl hntop
  let μ : WSpace 1 := unifCenteredWSpace 1
  have hμ_abs : IsAbsCont μ := isAbsCont_unifCenteredWSpace zero_lt_one
  have hφ_proper : IsProperFunctional φ :=
    isProperFunctional_iff.2 ⟨hφ_ne_bot, ⟨μ, mem_effDom_iff.2 (by
      rw [hφ_one]
      exact EReal.coe_lt_top 1)⟩⟩
  have hφ_subdiff_abs : ∀ ν : WSpace 1, (frechetSubdiff φ ν).Nonempty → IsAbsCont ν := by
    rintro ν ⟨ζ, hζ⟩
    obtain ⟨a, ha, rfl⟩ := hφ_dom ν (mem_frechetSubdiff_iff.1 hζ).2.1
    exact isAbsCont_unifCenteredWSpace ha.1
  have hφ_conv : IsConvexAlongGeodesics φ := by
    rw [isConvexAlongGeodesics_def, TauCeti.convexAlongGeodesics_def]
    intro ν₀ ν₁ h0 h1 γ hγ
    rw [hγ.convexAlong_iff]
    obtain ⟨a₀, ha₀, rfl⟩ := hφ_dom ν₀ h0
    obtain ⟨a₁, ha₁, rfl⟩ := hφ_dom ν₁ h1
    intro t ht
    simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hγ.source]
      simp
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [hγ.target]
      simp
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    rw [geodesic_unifCenteredWSpace ha₀.1.le ha₁.1.le hγ ht]
    by_cases hz : a₀ = 1 ∧ a₁ = 1
    · have hcomb : (1 - t) * a₀ + t * a₁ = 1 := by rw [hz.1, hz.2]; ring
      rw [hcomb, hz.1, hz.2, hφ_one, mul_one, mul_one, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.2 (by linarith)
    · have hat_pos : 0 < (1 - t) * a₀ + t * a₁ := by nlinarith [ha₀.1, ha₁.1]
      have hat_lt : (1 - t) * a₀ + t * a₁ < 1 := by
        rcases eq_or_lt_of_le ha₀.2 with rfl | h0_lt
        · have h1_lt : a₁ < 1 := lt_of_le_of_ne ha₁.2 fun h1_eq ↦ hz ⟨rfl, h1_eq⟩
          nlinarith
        · nlinarith [ha₁.2]
      rw [hφ_Ioo ⟨hat_pos, hat_lt⟩]
      exact add_nonneg (EReal.mul_nonneg (EReal.coe_nonneg.2 h1t.le) (hφ_nonneg _))
        (EReal.mul_nonneg (EReal.coe_nonneg.2 ht0.le) (hφ_nonneg _))
  let a : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ha_mem : ∀ n, a n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [a]
      have hlt : 1 / ((n : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    · dsimp only [a]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  let μs : ℕ → WSpace 1 := fun n ↦ unifCenteredWSpace (a n)
  have hμs_abs : ∀ n, IsAbsCont (μs n) := fun n ↦ isAbsCont_unifCenteredWSpace (ha_mem n).1
  have htend : Tendsto μs atTop (𝓝 μ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist : ∀ n, dist (μs n) μ = (1 / ((n : ℝ) + 2)) * ‖quantileProfileLp‖ := fun n ↦ by
      rw [← isometry_quantileWSpace1.dist_eq,
        quantileWSpace1_unifCenteredWSpace (ha_mem n).1.le,
        quantileWSpace1_unifCenteredWSpace zero_le_one, dist_eq_norm, ← sub_smul, norm_smul]
      have hsub : a n - 1 = -(1 / ((n : ℝ) + 2)) := by dsimp [a]; ring
      rw [hsub, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp_rw [hdist]
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h
    simpa using h1.mul_const ‖quantileProfileLp‖
  have hξ_mem : ∀ n, (0 : Lp (EucSpace 1) 2 (wMeasure (μs n))) ∈ frechetSubdiff φ (μs n) := by
    intro n
    have hφ_n : φ (μs n) = (0 : EReal) := hφ_Ioo (ha_mem n)
    refine (hφ_conv.mem_frechetSubdiff_iff (by rw [hφ_n]; exact EReal.coe_ne_bot 0)
      (by rw [hφ_n]; exact EReal.coe_ne_top 0)).2 fun ν γ hγ ↦ ?_
    have h0 : ∫ z, ⟪(0 : Lp (EucSpace 1) 2 (wMeasure (μs n))) z.1, z.2 - z.1⟫_ℝ ∂γ = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
        (Lp.coeFn_zero (EucSpace 1) 2 (wMeasure (μs n)))] with z hz
      change (0 : Lp (EucSpace 1) 2 (wMeasure (μs n))) z.1 = 0 at hz
      change ⟪(0 : Lp (EucSpace 1) 2 (wMeasure (μs n))) z.1, z.2 - z.1⟫_ℝ = 0
      rw [hz, inner_zero_left]
    rw [hφ_n, h0, EReal.coe_zero, add_zero]
    exact hφ_nonneg ν
  have hnot_mem : (0 : Lp (EucSpace 1) 2 (wMeasure μ)) ∉ frechetSubdiff φ μ := by
    intro h0
    have hglob := isGlobalMinimizer_iff.1
      (isGlobalMinimizer_of_isFrechetStationaryPoint hφ_conv
        (isFrechetStationaryPoint_iff.2 h0)) (μs 0)
    rw [hφ_one, hφ_Ioo (ha_mem 0)] at hglob
    exact absurd (EReal.coe_le_coe_iff.1 hglob) (by norm_num)
  refine ⟨φ, μs, μ, fun _ ↦ 0, 0, hφ_proper, hφ_conv, hφ_subdiff_abs, hμs_abs, hμ_abs, ?_,
    htend, hξ_mem, ⟨0, ?_⟩, fun ζ ↦ ?_, hnot_mem⟩
  · rw [mem_effDom_iff, hφ_one]
    exact EReal.coe_lt_top 1
  · rintro _ ⟨n, rfl⟩
    simp
  · simp_rw [integral_inner_zero_right]
    exact tendsto_const_nhds

/-- Sharpness of limit Lebesgue absolute continuity in `mem_frechetSubdiff_of_tendsto_weak`:
restricting the linear quantile functional $-\langle F_\nu^{-1}, u_0\rangle_{L^2(0,1)}$ to the
compact geodesic segment $\{U([-a/2, a/2]) : a \in [0, 1]\}$ (with $a = 0$ corresponding to
$\delta_0$) yields a proper, lower semicontinuous, geodesically convex functional
$\varphi : \mathcal{P}_2(\mathbb{R}) \to (-\infty, +\infty]$ satisfying
$\mathrm{dom}(\partial_F^- \varphi) \subseteq \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$,
laws $\mu_n \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ converging in $\mathcal{P}_2(\mathbb{R})$
to $\mu = \delta_0 \in \mathrm{dom}(\varphi) \setminus \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$,
and subgradients $\xi_n \in \partial_F^- \varphi(\mu_n)$ with uniformly bounded $L^2(\mu_n)$ norms
converging weakly to $0 \in L^2(\mathbb{R}, \mathbb{R}, \mu)$ such that
$0 \notin \partial_F^- \varphi(\mu)$. -/
theorem exists_counterexample_closesubdiff_without_isAbsCont :
    ∃ (φ : WSpace 1 → EReal) (μs : ℕ → WSpace 1) (μ : WSpace 1)
      (ξs : ∀ n, Lp (EucSpace 1) 2 (wMeasure (μs n)))
      (ξ : Lp (EucSpace 1) 2 (wMeasure μ)),
      IsProperFunctional φ ∧
      LowerSemicontinuous φ ∧
      IsConvexAlongGeodesics φ ∧
      (∀ ν : WSpace 1, (frechetSubdiff φ ν).Nonempty → IsAbsCont ν) ∧
      (∀ n, IsAbsCont (μs n)) ∧
      ¬ IsAbsCont μ ∧
      μ ∈ effDom φ ∧
      Tendsto μs atTop (𝓝 μ) ∧
      (∀ n, ξs n ∈ frechetSubdiff φ (μs n)) ∧
      BddAbove (Set.range fun n ↦ ‖ξs n‖) ∧
      (∀ ζ : BoundedContinuousFunction (EucSpace 1) (EucSpace 1),
        Tendsto (fun n ↦ ∫ x, ⟪ζ x, ξs n x⟫_ℝ ∂(wMeasure (μs n))) atTop
          (𝓝 (∫ x, ⟪ζ x, ξ x⟫_ℝ ∂(wMeasure μ)))) ∧
      ξ ∉ frechetSubdiff φ μ := by
  classical
  let u₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := quantileProfileLp
  let K : Set (WSpace 1) := unifCenteredWSpace '' Icc (0 : ℝ) 1
  let φ_real : WSpace 1 → ℝ := fun ν ↦ -⟪quantileWSpace1 ν, u₀⟫_ℝ
  let φ : WSpace 1 → EReal := fun ν ↦ if ν ∈ K then (φ_real ν : EReal) else ⊤
  have hφ_real_cont : Continuous (fun ν ↦ (φ_real ν : EReal)) :=
    continuous_coe_real_ereal.comp
      ((isometry_quantileWSpace1.continuous.inner continuous_const).neg)
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    by_cases hy : y = ⊤
    · subst hy
      have hemp : φ ⁻¹' Ioi (⊤ : EReal) = ∅ := by
        ext ν
        simp
      rw [hemp]
      exact isOpen_empty
    · have hpre : φ ⁻¹' Ioi y = Kᶜ ∪ (fun ν ↦ (φ_real ν : EReal)) ⁻¹' Ioi y := by
        ext ν
        simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff, φ]
        by_cases hν : ν ∈ K
        · simp [hν]
        · simp [hν, lt_top_iff_ne_top.2 hy]
      rw [hpre]
      exact isClosed_unifCenteredWSpace_Icc.isOpen_compl.union
        ((lowerSemicontinuous_iff_isOpen_preimage.1 hφ_real_cont.lowerSemicontinuous) y)
  have hμ_mem_K : diracWSpace 0 ∈ K := ⟨0, ⟨le_rfl, zero_le_one⟩, unifCenteredWSpace_zero⟩
  have hφ_proper : IsProperFunctional φ :=
    isProperFunctional_iff.2 ⟨fun ν ↦ by
      dsimp only [φ]
      split_ifs
      · exact EReal.coe_ne_bot _
      · exact top_ne_bot,
      ⟨diracWSpace 0, mem_effDom_iff.2 (by simp [φ, hμ_mem_K, EReal.coe_lt_top])⟩⟩
  have hφ_conv : IsConvexAlongGeodesics φ := by
    rw [isConvexAlongGeodesics_def, TauCeti.convexAlongGeodesics_def]
    intro ν₀ ν₁ h0 h1 γ hγ
    rw [hγ.convexAlong_iff]
    have hν₀K : ν₀ ∈ K := by
      by_contra h
      exact h0 (by simp [φ, h])
    have hν₁K : ν₁ ∈ K := by
      by_contra h
      exact h1 (by simp [φ, h])
    obtain ⟨a₀, ha₀, rfl⟩ := hν₀K
    obtain ⟨a₁, ha₁, rfl⟩ := hν₁K
    have h0K : unifCenteredWSpace a₀ ∈ K := ⟨a₀, ha₀, rfl⟩
    have h1K : unifCenteredWSpace a₁ ∈ K := ⟨a₁, ha₁, rfl⟩
    intro s hs
    have hγs : γ s = unifCenteredWSpace ((1 - s) * a₀ + s * a₁) :=
      geodesic_unifCenteredWSpace ha₀.1 ha₁.1 hγ hs
    have hγsK : γ s ∈ K :=
      ⟨(1 - s) * a₀ + s * a₁,
        ⟨by nlinarith [hs.1, hs.2, ha₀.1, ha₁.1], by nlinarith [hs.1, hs.2, ha₀.2, ha₁.2]⟩,
        hγs.symm⟩
    have hline : quantileWSpace1 (γ s) =
        AffineMap.lineMap (quantileWSpace1 (unifCenteredWSpace a₀))
          (quantileWSpace1 (unifCenteredWSpace a₁)) s :=
      TauCeti.WassersteinSpace.quantileLp_apply_eq_lineMap
        (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
        (hγ.comp_isometry wSpace1ToReal.isometry) hs
    simp only [φ, hγsK, h0K, h1K, ↓reduceIte, φ_real, hline, AffineMap.lineMap_apply_module,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, zero_div, zero_mul, EReal.coe_zero,
      sub_zero, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 (by ring_nf; exact le_rfl)
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have ha_le_one : ∀ n, a n ≤ 1 := fun n ↦ by
    dsimp [a]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  let μs : ℕ → WSpace 1 := fun n ↦ unifCenteredWSpace (a n)
  have hμs_mem_K : ∀ n, μs n ∈ K := fun n ↦ ⟨a n, ⟨(ha_pos n).le, ha_le_one n⟩, rfl⟩
  let μ : WSpace 1 := diracWSpace 0
  have hμs_abs : ∀ n, IsAbsCont (μs n) := fun n ↦ isAbsCont_unifCenteredWSpace (ha_pos n)
  have hnot_abs : ¬ IsAbsCont μ := by
    rw [isAbsCont_iff, wMeasure_diracWSpace]
    intro habs
    have hvol0 : (volume : Measure (EucSpace 1)) ({0} : Set (EucSpace 1)) = 0 :=
      measure_singleton 0
    have hdir0 := habs hvol0
    simp at hdir0
  have htend : Tendsto μs atTop (𝓝 μ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist_eq : ∀ n, dist (μs n) μ = a n * ‖u₀‖ := fun n ↦ by
      rw [← isometry_quantileWSpace1.dist_eq, quantileWSpace1_unifCenteredWSpace (ha_pos n).le,
        quantileWSpace1_dirac_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg (ha_pos n).le]
    simp_rw [hdist_eq]
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖u₀‖
  let ξ_fun : ℕ → EucSpace 1 → EucSpace 1 := fun n x ↦ -((a n)⁻¹ • x)
  have hξ_L2 : ∀ n, MemLp (ξ_fun n) 2 (wMeasure (μs n)) :=
    fun n ↦ ((memLp_id_wMeasure (μs n)).const_smul (a n)⁻¹).neg
  let ξs : ∀ n, Lp (EucSpace 1) 2 (wMeasure (μs n)) := fun n ↦ (hξ_L2 n).toLp (ξ_fun n)
  have hξ_norm : ∀ n, ‖ξs n‖ = ‖u₀‖ := fun n ↦ by
    have hsq : ‖ξs n‖ ^ 2 = ‖u₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x ↦ ⟪ξs n x, ξs n x⟫_ℝ) =ᵐ[wMeasure (μs n)]
          fun x ↦ ((a n)⁻¹) ^ 2 * ‖x‖ ^ 2 := by
        filter_upwards [(hξ_L2 n).coeFn_toLp] with x hx
        rw [hx]
        simp only [ξ_fun, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (ha_pos n).le), mul_pow]
      rw [integral_congr_ae hae, integral_const_mul, ← norm_sq_quantileWSpace1 (μs n),
        quantileWSpace1_unifCenteredWSpace (ha_pos n).le, norm_smul,
        Real.norm_of_nonneg (ha_pos n).le]
      change ((a n)⁻¹ ^ 2 * (a n * ‖u₀‖) ^ 2) = ‖u₀‖ ^ 2
      field_simp [(ha_pos n).ne']
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hξ_mem : ∀ n, ξs n ∈ frechetSubdiff φ (μs n) := fun n ↦ by
    have hφ_n : φ (μs n) = (φ_real (μs n) : EReal) := by simp [φ, hμs_mem_K n]
    refine (hφ_conv.mem_frechetSubdiff_iff (by rw [hφ_n]; exact EReal.coe_ne_bot _)
      (by rw [hφ_n]; exact EReal.coe_ne_top _)).2 fun ν γ hγ ↦ ?_
    by_cases hνK : ν ∈ K
    · have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
      have hfst := hγ.toIsCoupling.measurePreserving_fst
      have hsnd := hγ.toIsCoupling.measurePreserving_snd
      have hm1 : MemLp (fun z : EucSpace 1 × EucSpace 1 ↦ z.1) 2 γ :=
        (memLp_id_wMeasure (μs n)).comp_measurePreserving hfst
      have hm2 : MemLp (fun z : EucSpace 1 × EucSpace 1 ↦ z.2) 2 γ :=
        (memLp_id_wMeasure ν).comp_measurePreserving hsnd
      have hi1 : Integrable (fun z : EucSpace 1 × EucSpace 1 ↦ ‖z.1‖ ^ 2) γ :=
        (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).1 hm1
      have hi2 : Integrable (fun z : EucSpace 1 × EucSpace 1 ↦ ‖z.2‖ ^ 2) γ :=
        (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).1 hm2
      have hinner12 : Integrable (fun z : EucSpace 1 × EucSpace 1 ↦ ⟪z.1, z.2⟫_ℝ) γ := by
        refine (hi1.add hi2).mono' (hm1.aestronglyMeasurable.inner hm2.aestronglyMeasurable)
          (.of_forall fun z ↦ ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [abs_real_inner_le_norm z.1 z.2, sq_nonneg (‖z.1‖ - ‖z.2‖)]
      have hae_ξ : (fun z : EucSpace 1 × EucSpace 1 ↦ ⟪ξs n z.1, z.2 - z.1⟫_ℝ) =ᵐ[γ]
          fun z ↦ -((a n)⁻¹ * (⟪z.1, z.2⟫_ℝ - ‖z.1‖ ^ 2)) := by
        filter_upwards [hfst.quasiMeasurePreserving.ae (hξ_L2 n).coeFn_toLp] with z hz
        change ξs n z.1 = -((a n)⁻¹ • z.1) at hz
        rw [hz, inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
          real_inner_self_eq_norm_sq]
      have hint_eq : ∫ z, ⟪ξs n z.1, z.2 - z.1⟫_ℝ ∂γ =
          φ_real ν - φ_real (μs n) := by
        rw [integral_congr_ae hae_ξ, integral_neg, integral_const_mul,
          integral_sub hinner12 hi1, integral_inner_eq_inner_quantileWSpace1 hγ]
        have h1 : ∫ z, ‖z.1‖ ^ 2 ∂γ = ‖quantileWSpace1 (μs n)‖ ^ 2 := by
          rw [norm_sq_quantileWSpace1 (μs n), ← hfst.map_eq,
            integral_map measurable_fst.aemeasurable (by fun_prop)]
        dsimp only [φ_real, u₀, μs]
        rw [h1, quantileWSpace1_unifCenteredWSpace (ha_pos n).le]
        simp only [inner_smul_left, RCLike.conj_to_real, norm_smul,
          Real.norm_of_nonneg (ha_pos n).le]
        have hself : ⟪quantileProfileLp, quantileProfileLp⟫_ℝ = ‖quantileProfileLp‖ ^ 2 :=
          real_inner_self_eq_norm_sq quantileProfileLp
        have hcomm : ⟪quantileProfileLp, quantileWSpace1 ν⟫_ℝ =
            ⟪quantileWSpace1 ν, quantileProfileLp⟫_ℝ :=
          real_inner_comm _ _
        have hLHS : -((a n)⁻¹ * (a n * ⟪quantileWSpace1 ν, quantileProfileLp⟫_ℝ -
            (a n * ‖quantileProfileLp‖) ^ 2)) =
            -⟪quantileWSpace1 ν, quantileProfileLp⟫_ℝ + a n * ‖quantileProfileLp‖ ^ 2 := by
          field_simp [(ha_pos n).ne']
          ring
        have hRHS : -⟪quantileWSpace1 ν, quantileProfileLp⟫_ℝ -
            -(a n * ⟪quantileProfileLp, quantileProfileLp⟫_ℝ) =
            -⟪quantileWSpace1 ν, quantileProfileLp⟫_ℝ + a n * ‖quantileProfileLp‖ ^ 2 := by
          rw [hself]
          ring
        rw [hcomm]
        exact hLHS.trans hRHS.symm
      rw [hφ_n, hint_eq]
      simp only [φ, hνK, ↓reduceIte, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.2 (by linarith)
    · simp only [φ, hνK, ↓reduceIte]
      exact le_top
  have hu₀_pos : 0 < ‖u₀‖ ^ 2 := by
    have hsq : ‖u₀‖ ^ 2 = 1 / 12 := norm_sq_quantileProfileLp
    linarith
  have hsubdiff_μ_empty : ∀ ζ : Lp (EucSpace 1) 2 (wMeasure μ), ζ ∉ frechetSubdiff φ μ := by
    intro ζ hζ
    have hφ_μ : φ μ = (0 : EReal) := by
      simp [φ, hμ_mem_K, φ_real, μ, quantileWSpace1_dirac_zero]
    have hφ_0 : φ (μs 0) = ((-‖u₀‖ ^ 2 : ℝ) : EReal) := by
      have ha0 : a 0 = 1 := by simp [a]
      rw [show φ (μs 0) = (φ_real (μs 0) : EReal) by simp [φ, hμs_mem_K 0]]
      dsimp only [φ_real, μs]
      rw [quantileWSpace1_unifCenteredWSpace (ha_pos 0).le, ha0, one_smul]
      change ((-⟪u₀, u₀⟫_ℝ : ℝ) : EReal) = _
      rw [real_inner_self_eq_norm_sq]
    obtain ⟨γ, hγ⟩ :=
      TauCeti.exists_isOptimalCoupling_edist_rpow (wMeasure μ) (wMeasure (μs 0)) 2
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have hineq := (hφ_conv.mem_frechetSubdiff_iff (by rw [hφ_μ]; exact EReal.coe_ne_bot 0)
      (by rw [hφ_μ]; exact EReal.coe_ne_top 0)).1 hζ (μs 0) γ hγ
    have hae1 : ∀ᵐ z ∂γ, z.1 = 0 := by
      have hfst : γ.fst = Measure.dirac 0 := by
        have h0 := hγ.toIsCoupling.fst_eq
        rwa [wMeasure_diracWSpace] at h0
      rw [← ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton 0)]
      change ∀ᵐ x ∂γ.fst, x = 0
      rw [hfst]
      exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    have hint0 : ∫ z, ⟪ζ z.1, z.2 - z.1⟫_ℝ ∂γ = 0 := by
      have hae : (fun z : EucSpace 1 × EucSpace 1 ↦ ⟪ζ z.1, z.2 - z.1⟫_ℝ) =ᵐ[γ]
          fun z ↦ (ζ 0) 0 * z.2 0 := by
        filter_upwards [hae1] with z hz
        rw [hz, sub_zero, ← eucOneIso.inner_map_map (ζ 0) z.2, eucOneIso_apply, eucOneIso_apply,
          RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
      have h2 : ∫ z : EucSpace 1 × EucSpace 1, z.2 0 ∂γ = meanWSpace1 (μs 0) := by
        rw [meanWSpace1, ← hγ.toIsCoupling.measurePreserving_snd.map_eq,
          integral_map measurable_snd.aemeasurable
            (EuclideanSpace.proj 0).continuous.aestronglyMeasurable]
      have hμ0 : μs 0 = unifCenteredWSpace 1 := by simp [μs, a]
      rw [integral_congr_ae hae, integral_const_mul, h2, hμ0, meanWSpace1_unifCenteredWSpace_one,
        mul_zero]
    rw [hφ_μ, hint0, EReal.coe_zero, add_zero, hφ_0, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      at hineq
    linarith
  have hφ_subdiff_abs : ∀ ν : WSpace 1, (frechetSubdiff φ ν).Nonempty → IsAbsCont ν := by
    rintro ν ⟨ζ, hζ⟩
    have hνK : ν ∈ K := by
      by_contra h
      exact (mem_frechetSubdiff_iff.1 hζ).2.1 (by simp [φ, h])
    obtain ⟨b, hb, hν_eq⟩ := hνK
    rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
    · have hνμ : ν = μ := hν_eq.symm.trans unifCenteredWSpace_zero
      subst hνμ
      exact absurd hζ (hsubdiff_μ_empty ζ)
    · rw [← hν_eq]
      exact isAbsCont_unifCenteredWSpace hb_pos
  have hnot_mem : (0 : Lp (EucSpace 1) 2 (wMeasure μ)) ∉ frechetSubdiff φ μ :=
    hsubdiff_μ_empty 0
  refine ⟨φ, μs, μ, ξs, 0, hφ_proper, hφ_lsc, hφ_conv, hφ_subdiff_abs, hμs_abs, hnot_abs,
    mem_effDom_iff.2 (by simp [φ, μ, hμ_mem_K, EReal.coe_lt_top]), htend, hξ_mem, ⟨‖u₀‖, ?_⟩,
    fun ζ ↦ ?_, hnot_mem⟩
  · rintro _ ⟨n, rfl⟩
    exact (hξ_norm n).le
  · rw [integral_inner_zero_right, Metric.tendsto_nhds]
    intro ε hε
    have hζ_cont : ContinuousAt (fun x ↦ ζ x) 0 := ζ.continuous.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hζ_cont.eventually (Metric.ball_mem_nhds (ζ 0) (by positivity : 0 < ε / (‖u₀‖ + 1))))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have han_lt : a n < δ := by
      dsimp [a]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < δ * N := by linarith [(div_lt_iff₀ hδ).1 hN]
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      nlinarith
    have hint_zero : ∫ x, ⟪ζ 0, ξ_fun n x⟫_ℝ ∂(wMeasure (μs n)) = 0 := by
      rw [wMeasure_unifCenteredWSpace, integral_map (by fun_prop) (by fun_prop)]
      have hodd : (fun t : ℝ ↦ ⟪ζ 0, ξ_fun n (eucOneIso.symm (a n * (t - 1 / 2)))⟫_ℝ) =
          fun t ↦ (-⟪ζ 0, eucOneIso.symm 1⟫_ℝ) * (t - 1 / 2) := by
        ext t
        have hlin : eucOneIso.symm (a n * (t - 1 / 2)) =
            (a n * (t - 1 / 2)) • eucOneIso.symm 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        simp only [ξ_fun, hlin, smul_smul, inner_neg_right, inner_smul_right]
        field_simp [(ha_pos n).ne']
      rw [hodd, integral_const_mul, integral_Ioo_sub_half, mul_zero]
    have hae_supp : ∀ᵐ x ∂(wMeasure (μs n)), ‖x‖ ≤ a n := by
      rw [wMeasure_unifCenteredWSpace,
        ae_map_iff (by fun_prop) (measurableSet_le measurable_norm measurable_const)]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_mul,
        abs_of_pos (ha_pos n)]
      have ht1 : |t - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      exact mul_le_of_le_one_right (ha_pos n).le ht1
    have hint_diff : ∫ x, ⟪ζ x, ξs n x⟫_ℝ ∂(wMeasure (μs n)) =
        ∫ x, ⟪ζ x - ζ 0, ξ_fun n x⟫_ℝ ∂(wMeasure (μs n)) := by
      have hae1 : (fun x ↦ ⟪ζ x, ξs n x⟫_ℝ) =ᵐ[wMeasure (μs n)] fun x ↦ ⟪ζ x, ξ_fun n x⟫_ℝ := by
        filter_upwards [(hξ_L2 n).coeFn_toLp] with x hx
        rw [hx]
      have h1 : Integrable (fun x ↦ ⟪ζ x, ξ_fun n x⟫_ℝ) (wMeasure (μs n)) := by
        have hζ_m : MemLp (fun x ↦ ζ x) 2 (wMeasure (μs n)) :=
          (memLp_const ‖ζ‖).mono' (by fun_prop) (.of_forall fun x ↦ ζ.norm_coe_le_norm x)
        have hs1 := (memLp_two_iff_integrable_sq_norm hζ_m.aestronglyMeasurable).1 hζ_m
        have hs2 := (memLp_two_iff_integrable_sq_norm (hξ_L2 n).aestronglyMeasurable).1 (hξ_L2 n)
        refine (hs1.add hs2).mono' (hζ_m.aestronglyMeasurable.inner (hξ_L2 n).aestronglyMeasurable)
          (.of_forall fun x ↦ ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [abs_real_inner_le_norm (ζ x) (ξ_fun n x), sq_nonneg (‖ζ x‖ - ‖ξ_fun n x‖)]
      have h2 : Integrable (fun x ↦ ⟪ζ 0, ξ_fun n x⟫_ℝ) (wMeasure (μs n)) := by
        have hs2 := (memLp_two_iff_integrable_sq_norm (hξ_L2 n).aestronglyMeasurable).1 (hξ_L2 n)
        refine (hs2.add (integrable_const (‖ζ 0‖ ^ 2))).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [abs_real_inner_le_norm (ζ 0) (ξ_fun n x), sq_nonneg (‖ζ 0‖ - ‖ξ_fun n x‖)]
      rw [integral_congr_ae hae1, ← sub_zero (∫ x, ⟪ζ x, ξ_fun n x⟫_ℝ ∂(wMeasure (μs n))),
        ← hint_zero, ← integral_sub h1 h2]
      exact integral_congr_ae (.of_forall fun x ↦ (inner_sub_left _ _ _).symm)
    rw [hint_diff]
    have hξ_int : Integrable (fun x ↦ ‖ξ_fun n x‖) (wMeasure (μs n)) :=
      (hξ_L2 n).norm.integrable one_le_two
    have hξ_l1 : ∫ x, ‖ξ_fun n x‖ ∂(wMeasure (μs n)) ≤ ‖u₀‖ := by
      have hsq_l1 : (∫ x, ‖ξ_fun n x‖ ∂(wMeasure (μs n))) ^ 2 ≤
          ∫ x, ‖ξ_fun n x‖ ^ 2 ∂(wMeasure (μs n)) := by
        have hvar : 0 ≤ ∫ x, (‖ξ_fun n x‖ - ∫ y, ‖ξ_fun n y‖ ∂(wMeasure (μs n))) ^ 2
            ∂(wMeasure (μs n)) := integral_nonneg fun _ ↦ sq_nonneg _
        set m1 := ∫ y, ‖ξ_fun n y‖ ∂(wMeasure (μs n))
        have hs2 := (memLp_two_iff_integrable_sq_norm (hξ_L2 n).aestronglyMeasurable).1 (hξ_L2 n)
        have hexp : (fun x ↦ (‖ξ_fun n x‖ - m1) ^ 2) =
            fun x ↦ (‖ξ_fun n x‖ ^ 2 - 2 * m1 * ‖ξ_fun n x‖) + m1 ^ 2 := by ext x; ring
        have hia := integral_add (hs2.sub (hξ_int.const_mul (2 * m1))) (integrable_const (m1 ^ 2))
        have his := integral_sub hs2 (hξ_int.const_mul (2 * m1))
        simp only [Pi.sub_apply] at hia his
        rw [hexp, hia, his, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
          one_mul] at hvar
        nlinarith
      have hrhs : ∫ x, ‖ξ_fun n x‖ ^ 2 ∂(wMeasure (μs n)) = ‖u₀‖ ^ 2 := by
        rw [← hξ_norm n, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hξ_L2 n).coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      rw [hrhs] at hsq_l1
      have hsqrt := Real.sqrt_le_sqrt hsq_l1
      rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hbd_ae : ∀ᵐ x ∂(wMeasure (μs n)),
        |⟪ζ x - ζ 0, ξ_fun n x⟫_ℝ| ≤ (ε / (‖u₀‖ + 1)) * ‖ξ_fun n x‖ := by
      filter_upwards [hae_supp] with x hx
      have hx_ball : dist x 0 < δ := by rw [dist_zero_right]; exact hx.trans_lt han_lt
      have hζ_lt : ‖ζ x - ζ 0‖ < ε / (‖u₀‖ + 1) := by
        simpa [dist_eq_norm] using hball hx_ball
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hζ_lt.le (norm_nonneg _))
    have hint_sub : Integrable (fun x ↦ ⟪ζ x - ζ 0, ξ_fun n x⟫_ℝ) (wMeasure (μs n)) := by
      refine (hξ_int.const_mul (ε / (‖u₀‖ + 1))).mono' (by fun_prop) ?_
      filter_upwards [hbd_ae] with x hx
      rwa [Real.norm_eq_abs]
    calc |∫ x, ⟪ζ x - ζ 0, ξ_fun n x⟫_ℝ ∂(wMeasure (μs n))|
        ≤ ∫ x, |⟪ζ x - ζ 0, ξ_fun n x⟫_ℝ| ∂(wMeasure (μs n)) := abs_integral_le_integral_abs
      _ ≤ ∫ x, (ε / (‖u₀‖ + 1)) * ‖ξ_fun n x‖ ∂(wMeasure (μs n)) :=
          integral_mono_ae hint_sub.abs (hξ_int.const_mul _) hbd_ae
      _ = (ε / (‖u₀‖ + 1)) * ∫ x, ‖ξ_fun n x‖ ∂(wMeasure (μs n)) := integral_const_mul _ _
      _ ≤ (ε / (‖u₀‖ + 1)) * ‖u₀‖ := mul_le_mul_of_nonneg_left hξ_l1 (by positivity)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith

end Papers.arxiv_2406_00502
