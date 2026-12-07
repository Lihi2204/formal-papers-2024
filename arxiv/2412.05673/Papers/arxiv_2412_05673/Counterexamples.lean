module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v3),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.Assumptions
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Papers.arxiv_2412_05673.GaussianProcesses
import Papers.arxiv_2412_05673.MixingAndSpectral
import Papers.arxiv_2412_05673.ObjectiveConvexity
import Papers.arxiv_2412_05673.ScaleMixture
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Errata Counterexamples and Formula Discrepancy Witnesses

Genuine-carrier counterexamples and concrete witness theorems for statement discrepancies in
`arXiv:2412.05673v3`:

1. **Triangular-array curvature counterexample for Theorem 1
   (`counterexample_thm_postmean_without_uniform_curvature`)**: demonstrates that without
   `ErrorUniformNonDegenerate`, deterministic triangular error arrays $\varepsilon_{i,n} = e^n$
   satisfy `AssumptionA1`–`AssumptionA4` while ridge mode consistency fails.
2. **Realistic sparsity cardinality counterexample for Theorem 3
   (`counterexample_thm_highDim_consistency_realistic_cardinality`)**: demonstrates that
   `AssumptionB1` ($\alpha_n^{2+\delta} \log p_n = o(n)$) permits $p_n \approx \exp(n / \log n)$
   even when $\varepsilon \equiv 0$ and `ErrorUniformNonDegenerate` holds, forcing nonempty
   $s_0 = \{0\}$ outside `realisticPatterns` and `realisticSpikeSlabProb ... s₀ = 0` identically.
3. **Formula and Supplement S.2 discrepancy witnesses**: concrete checks for the Huber loss
   boundary exponent, the pseudo-Huber / SPH quadratic limit factor $t^2 / 2 \neq t^2$, the
   Supplement S.2.1 GIG first parameter $1 + \alpha^2$ vs $\alpha^2$, the missing $\sigma^2$
   denominator factor in Supplement S.2.2, and the coordinate log-LR $\tau^2$ power.

## Main declarations

* `Papers.arxiv_2412_05673.counterexample_thm_postmean_without_uniform_curvature`
* `Papers.arxiv_2412_05673.counterexample_thm_highDim_consistency_realistic_cardinality`
* `Papers.arxiv_2412_05673.huberLoss_discontinuous_witness`
* `Papers.arxiv_2412_05673.continuous_correctedHuberLoss`
* `Papers.arxiv_2412_05673.pseudoHuberLoss_limit_ne_sq_witness`
* `Papers.arxiv_2412_05673.sphLoss_limit_ne_sq_witness`
* `Papers.arxiv_2412_05673.latentScaleCondMeasure_density_eq`
* `Papers.arxiv_2412_05673.latentScaleCondMeasure_first_param_witness`
* `Papers.arxiv_2412_05673.spikeSlab_quadForm_diff_factor_witness`
* `Papers.arxiv_2412_05673.spikeSlabCoordLogLR_power_witness`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v3`):
  Equations `\label{huber}`, Theorem 1,
  Theorem 3, and Supplement Section S.2
  (lines 170–204, 457–466, 553–557, 838–884, 978–1035).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

private instance instIsProbabilityMeasureGpMeasure : IsProbabilityMeasure gpMeasure :=
  isProbabilityMeasure_gpMeasure

private lemma log_n_add_ge_one (c : ℝ) (hc : 4 ≤ c) (n : ℕ) : 1 ≤ Real.log ((n : ℝ) + c) :=
  (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_d9.le.trans (by linarith))

private lemma log_add_sq_div_tendsto_zero (c : ℝ) (hc : 1 ≤ c) :
    Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + c)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : (fun n : ℕ ↦ (Real.log ((n : ℝ) + c)) ^ 2) =o[atTop] fun n : ℕ ↦ (n : ℝ) + c :=
    ((_root_.isLittleO_log_rpow_rpow_atTop (s := 1) 2 one_pos).comp_tendsto
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := c)))).congr'
      (Filter.Eventually.of_forall fun _ ↦ by simp) (Filter.Eventually.of_forall fun _ ↦ by simp)
  have h2 : (fun n : ℕ ↦ (n : ℝ) + c) =O[atTop] fun n : ℕ ↦ (n : ℝ) :=
    Asymptotics.IsBigO.of_bound 2 (eventually_ge_atTop (Nat.ceil c) |>.mono fun n hn ↦ by
      have hcn : c ≤ n := (Nat.le_ceil c).trans (Nat.cast_le.mpr hn)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n)]; linarith)
  exact (h1.trans_isBigO h2).tendsto_div_nhds_zero

private lemma l2_opNorm_one_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp

private lemma sphLoss_convex_tangent {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    sphLossDeriv α a * (b - a) ≤ sphLoss α b - sphLoss α a := by
  have hd : ∀ x, deriv (sphLoss α) x = sphLossDeriv α x := fun x ↦ (hasDerivAt_sphLoss hα x).deriv
  have hmono : Monotone (sphLossDeriv α) := monotone_of_deriv_nonneg
    (differentiable_sphLossDeriv hα) fun x ↦ by
      rw [(hasDerivAt_sphLossDeriv hα x).deriv]; exact (sphLossSecondDeriv_pos hα x).le
  have hdiff := differentiable_sphLoss hα
  rcases le_or_gt a b with hab | hba
  · exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun x hx ↦ by rw [hd x]; exact hmono (interior_subset hx).1)
      a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  · have h := (convex_Icc b a).image_sub_le_mul_sub_of_deriv_le hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun x hx ↦ by rw [hd x]; exact hmono (interior_subset hx).2)
      b ⟨le_rfl, hba.le⟩ a ⟨hba.le, le_rfl⟩ hba.le
    linarith

/-! ### 1. Triangular-array counterexample to Theorem 1 -/

/-- **Counterexample to Theorem 1 (`thm:postmean`) without `ErrorUniformNonDegenerate`**:
on `(gpOmega, gpMeasure)` with i.i.d. `N(0, I_{p_n})` predictors and deterministic triangular
errors `ε_{i,n} = e^n`, `AssumptionA1`–`AssumptionA4` all hold, yet for every `M > 0`, the
ridge posterior mode diverges from `β₀` at the rate `α_n √(p_n / n)` with probability tending
to `1`. -/
theorem counterexample_thm_postmean_without_uniform_curvature :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (p : ℕ → ℕ) (α τ_sq : ℕ → ℝ) (β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
      (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
      (X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n)))
      (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ) (κ₁ κ₂ K_ε : ℝ),
      AssumptionA1 p α ∧ AssumptionA2 P₀ X ε Γ κ₁ κ₂ ∧ AssumptionA3 P₀ ε κ₁ K_ε ∧
      AssumptionA4 α τ_sq β₀ ∧
      ∀ M > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω |
        M * α n * Real.sqrt ((p n : ℝ) / (n : ℝ)) <
          ‖ridgePosteriorMode (α n) (τ_sq n) (fun i ↦ X n i ω)
            (fun i ↦ linearModelResponse (X n) (β₀ n) (ε n) i ω) - β₀ n‖})
        atTop (𝓝 1) := by
  let p := pLog; let α := alphaLog
  let τ_sq : ℕ → ℝ := fun n ↦ 20 * α n * Real.sqrt ((n : ℝ) * (p n : ℝ))
  let β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)) := fun n ↦ embedTrueCoeffs eZeroSeq (p n)
  let Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ h ↦ if h = 0 then 1 else 0
  rcases exp_array_assumptions with ⟨hA1, hA2, _, _, hB3⟩
  obtain ⟨K_ε, _, hA3⟩ := assumptionB3_implies_assumptionA3 (κ₁ := 1 / 2) (by norm_num) hB3
  have hA4 : AssumptionA4 α τ_sq β₀ := by
    rw [assumptionA4_def]; refine ⟨fun n hn ↦ ?_, 20, by norm_num, fun n _ ↦ ?_⟩
    · have hp1 : 1 ≤ p n := by dsimp [p]; have := pLog_ge_two n; omega
      have := alphaLog_ge_one n
      have : 0 < Real.sqrt ((n : ℝ) * (p n : ℝ)) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hn hp1)
      dsimp [τ_sq]; positivity
    · have hp1 : 1 ≤ p n := by dsimp [p]; have := pLog_ge_two n; omega
      rw [show β₀ n = embedTrueCoeffs eZeroSeq (p n) from rfl, norm_embedTrueCoeffs_eZero hp1]
      dsimp [τ_sq]; linarith
  refine ⟨gpOmega, inferInstance, gpMeasure, inferInstance, p, α, τ_sq, β₀, expArrEps,
    gpPred p, Γ, 1 / 2, 2, K_ε, hA1, hA2, hA3, hA4, fun M hM ↦ ?_⟩
  have hrate : ∀ᶠ n : ℕ in atTop, M * α n * Real.sqrt ((p n : ℝ) / (n : ℝ)) < 1 / 2 :=
    ((tendsto_const_nhds (x := M)).mul ((assumptionA1_def p α).mp hA1).2.2.2).congr
      (fun n ↦ by ring) |>.eventually (gt_mem_nhds (by linarith [mul_zero M]))
  let E₁ : ℕ → Set gpOmega := fun n ↦
    {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gpPred p n i ω‖ ^ 2 ≤ 8 * (p n : ℝ)}
  let E₂ : ℕ → Set gpOmega := fun n ↦
    {ω | ‖∑ i : Fin n, gpPred p n i ω‖ ≤ Real.sqrt (5 * (n : ℝ) * (p n : ℝ))}
  have hE2_tail : ∀ n : ℕ, 1 ≤ n → gpMeasure.real (E₂ n)ᶜ ≤ Real.exp (-(p n : ℝ)) := fun n hn ↦ by
    have hhkz :=
      (xIID_hasLaw_sum_vec (p := p) hn).measureReal_inner_toEuclideanLin_gt_multivariateGaussian_le
        Matrix.PosSemidef.one Matrix.PosSemidef.one (by positivity : (0 : ℝ) ≤ p n)
    simp only [CFC.sqrt_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] at hhkz
    have hnorm1 : ‖(1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)‖ ≤ 1 := l2_opNorm_one_le _
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans hhkz
    change ¬ (‖∑ i : Fin n, gpPred p n i ω‖ ≤ Real.sqrt (5 * (n : ℝ) * (p n : ℝ))) at hω
    rw [not_le] at hω; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq := pow_lt_pow_left₀ hω (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at hsq
    have h5lt : 5 * (p n : ℝ) < ‖(Real.sqrt n)⁻¹ • ∑ i : Fin n, gpPred p n i ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
        inv_pow, Real.sq_sqrt hn_pos.le]
      exact (lt_inv_mul_iff₀ hn_pos).mpr (by linarith)
    change (p n : ℝ) + 2 * Real.sqrt ((p n : ℝ) * (p n : ℝ)) +
        2 * ‖(1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)‖ * (p n : ℝ) <
      ‖(Real.sqrt n)⁻¹ • ∑ i : Fin n, gpPred p n i ω‖ ^ 2
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
    nlinarith [show (0 : ℝ) ≤ p n from Nat.cast_nonneg _]
  have hGood_sub : ∀ᶠ n : ℕ in atTop, E₁ n ∩ E₂ n ⊆ {ω |
      M * α n * Real.sqrt ((p n : ℝ) / (n : ℝ)) <
        ‖ridgePosteriorMode (α n) (τ_sq n) (fun i ↦ gpPred p n i ω)
          (fun i ↦ linearModelResponse (gpPred p n) (β₀ n) (expArrEps n) i ω) - β₀ n‖} := by
    filter_upwards [eventually_ge_atTop 6, hrate, exp_array_tail_poly_bounds] with
        n hn6 hrm ⟨ha32, _, ha512⟩
    intro ω ⟨hE1, hE2⟩
    have hn1 : 1 ≤ n := by omega
    have hn4 : 4 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp1 : 1 ≤ p n := by dsimp [p]; have := pLog_ge_two n; omega
    have hp_le4n : (p n : ℝ) ≤ 4 * (n : ℝ) := pLog_le_four_nat hn6
    have hα1 := alphaLog_ge_one n; have hα_pos : 0 < α n := zero_lt_one.trans_le hα1
    have hτ_pos : 0 < τ_sq n := by dsimp [τ_sq]; positivity
    have hαn : α n ≤ n := alphaLog_le_nat n hn4
    set a : ℝ := Real.exp (n : ℝ); set L : ℝ := Real.sqrt (1 + α n ^ 2)
    have ha_pos : 0 < a := Real.exp_pos _
    have hL_le : L ≤ 2 * α n := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have htail := sphLoss_tail_bounds hα_pos (by positivity : 0 < a / 2)
    set Y : Fin n → ℝ := fun i ↦ linearModelResponse (gpPred p n) (β₀ n) (expArrEps n) i ω
    set β_hat := ridgePosteriorMode (α n) (τ_sq n) (fun i ↦ gpPred p n i ω) Y
    have hmin :=
      isMinOn_ridgePosteriorMode hn1 hα_pos hτ_pos (fun i ↦ gpPred p n i ω) Y (Set.mem_univ 0)
    suffices hfar : 1 / 2 < ‖β_hat - β₀ n‖ by exact hrm.trans hfar
    by_contra hnear; push Not at hnear
    have hnorm_β₀ : ‖β₀ n‖ = 1 := norm_embedTrueCoeffs_eZero hp1
    have hnorm_β : 1 / 2 ≤ ‖β_hat‖ := by
      have htri := norm_sub_norm_le (β₀ n) β_hat; rw [norm_sub_rev] at htri; linarith
    have ha16 : 16 * (n : ℝ) ≤ a := by
      have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hX0_bd : ∀ i : Fin n, |gpPred p n i ω ⟨0, hp1⟩| ≤ a / 2 := fun i ↦
      (coord_le_eight_mul_of_eOne hn1 hp_le4n hE1 i ⟨0, hp1⟩).trans (by linarith)
    have hY_eq : ∀ i : Fin n, Y i = a + gpPred p n i ω ⟨0, hp1⟩ := fun i ↦ by
      simp only [Y, linearModelResponse_apply, expArrEps_apply, a, β₀,
        inner_embedTrueCoeffs_eZero hp1]; ring
    have hterm_le : ∀ i : Fin n,
        sphLoss (α n) (Y i) - sphLoss (α n) (Y i - ⟪gpPred p n i ω, β_hat⟫) ≤
          2 * L * (α n / (a / 2)) ^ 2 * |gpPred p n i ω ⟨0, hp1⟩| +
            sphLossDeriv (α n) a * ⟪gpPred p n i ω, β_hat⟫ := fun i ↦ by
      have hconv := sphLoss_convex_tangent hα_pos a
        (a + gpPred p n i ω ⟨0, hp1⟩ - ⟪gpPred p n i ω, β_hat⟫)
      have ht := htail.2 a (gpPred p n i ω ⟨0, hp1⟩) (by linarith)
        (by linarith [(abs_le.mp (hX0_bd i)).1])
      rw [hY_eq i]; linarith
    have hsum_err : ∑ i : Fin n, 2 * L * (α n / (a / 2)) ^ 2 * |gpPred p n i ω ⟨0, hp1⟩| ≤ 1 := by
      rw [← Finset.mul_sum]
      have hXsum : ∑ i : Fin n, |gpPred p n i ω ⟨0, hp1⟩| ≤ 8 * (n : ℝ) ^ 2 :=
        (Finset.sum_le_card_nsmul Finset.univ _ (8 * (n : ℝ)) fun i _ ↦
          coord_le_eight_mul_of_eOne hn1 hp_le4n hE1 i ⟨0, hp1⟩).trans_eq
            (by simp [nsmul_eq_mul]; ring)
      calc (2 * L * (α n / (a / 2)) ^ 2) * ∑ i : Fin n, |gpPred p n i ω ⟨0, hp1⟩|
          ≤ (2 * (2 * α n) * (4 * α n ^ 2 / a ^ 2)) * (8 * (n : ℝ) ^ 2) := by
            refine mul_le_mul ?_ hXsum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
            rw [show (α n / (a / 2)) ^ 2 = 4 * α n ^ 2 / a ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 128 * (n : ℝ) ^ 2 * α n ^ 3 / a ^ 2 := by ring
        _ ≤ 128 * (n : ℝ) ^ 2 * (n : ℝ) ^ 3 / a ^ 2 := by gcongr
        _ ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos ha_pos)]
            have ha_sq : a ^ 2 = Real.exp (2 * (n : ℝ)) := by
              dsimp [a]; rw [← Real.exp_nat_mul]; norm_num
            have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
            have hn2 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            have hpow5 : 0 ≤ (n : ℝ) ^ 5 := by positivity
            rw [ha_sq]; nlinarith
    have hsum_lin : ∑ i : Fin n, sphLossDeriv (α n) a * ⟪gpPred p n i ω, β_hat⟫ ≤
        6 * α n * Real.sqrt ((n : ℝ) * (p n : ℝ)) * ‖β_hat‖ := by
      rw [← Finset.mul_sum, ← sum_inner]
      have hd_bd : |sphLossDeriv (α n) a| ≤ 2 * α n := (abs_sphLossDeriv_le hα_pos a).trans hL_le
      have hnorm_sum : ‖∑ i : Fin n, gpPred p n i ω‖ ≤ 3 * Real.sqrt ((n : ℝ) * (p n : ℝ)) := by
        have hsqrt5 : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        calc ‖∑ i : Fin n, gpPred p n i ω‖ ≤ Real.sqrt (5 * (n : ℝ) * (p n : ℝ)) := hE2
          _ = Real.sqrt 5 * Real.sqrt ((n : ℝ) * (p n : ℝ)) := by
              rw [mul_assoc, Real.sqrt_mul (by norm_num)]
          _ ≤ 3 * Real.sqrt ((n : ℝ) * (p n : ℝ)) :=
              mul_le_mul_of_nonneg_right hsqrt5 (Real.sqrt_nonneg _)
      calc sphLossDeriv (α n) a * ⟪∑ i : Fin n, gpPred p n i ω, β_hat⟫
          ≤ |sphLossDeriv (α n) a| * |⟪∑ i : Fin n, gpPred p n i ω, β_hat⟫| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (2 * α n) * (‖∑ i : Fin n, gpPred p n i ω‖ * ‖β_hat‖) :=
            mul_le_mul hd_bd (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
        _ ≤ (2 * α n) * (3 * Real.sqrt ((n : ℝ) * (p n : ℝ)) * ‖β_hat‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnorm_sum (norm_nonneg _)) (by positivity)
        _ = 6 * α n * Real.sqrt ((n : ℝ) * (p n : ℝ)) * ‖β_hat‖ := by ring
    have hdiff_mul : (n : ℝ) * α n *
        (ridgeObjective (α n) (τ_sq n) (fun i ↦ gpPred p n i ω) Y β_hat -
          ridgeObjective (α n) (τ_sq n) (fun i ↦ gpPred p n i ω) Y 0) =
        τ_sq n * ‖β_hat‖ ^ 2 - ∑ i : Fin n,
          (sphLoss (α n) (Y i) - sphLoss (α n) (Y i - ⟪gpPred p n i ω, β_hat⟫)) := by
      simp only [ridgeObjective_def, sphEmpiricalLoss_def, inner_zero_right, sub_zero, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        Finset.sum_sub_distrib]
      field_simp [hn_pos.ne', hα_pos.ne']; ring
    have hsum_tot := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ ↦ hterm_le i
    rw [Finset.sum_add_distrib] at hsum_tot
    have hobj_pos : 0 < (n : ℝ) * α n *
        (ridgeObjective (α n) (τ_sq n) (fun i ↦ gpPred p n i ω) Y β_hat -
          ridgeObjective (α n) (τ_sq n) (fun i ↦ gpPred p n i ω) Y 0) := by
      rw [hdiff_mul]
      have hnp1 : 2 ≤ Real.sqrt ((n : ℝ) * (p n : ℝ)) := Real.le_sqrt_of_sq_le (by
        have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        have hp2_r : (2 : ℝ) ≤ p n := by exact_mod_cast pLog_ge_two n
        nlinarith)
      have h2_lt : 1 < 2 * α n * Real.sqrt ((n : ℝ) * (p n : ℝ)) := by nlinarith
      have hpen : 2 * α n * Real.sqrt ((n : ℝ) * (p n : ℝ)) + 6 * α n *
          Real.sqrt ((n : ℝ) * (p n : ℝ)) * ‖β_hat‖ ≤ τ_sq n * ‖β_hat‖ ^ 2 := by
        dsimp [τ_sq]; have hpos_r : 0 ≤ α n * Real.sqrt ((n : ℝ) * (p n : ℝ)) := by positivity
        nlinarith [sq_nonneg (‖β_hat‖ - 1 / 2)]
      nlinarith
    have hmul_le : (n : ℝ) * α n *
        (ridgeObjective (α n) (τ_sq n) (fun i ↦ gpPred p n i ω) Y β_hat -
          ridgeObjective (α n) (τ_sq n) (fun i ↦ gpPred p n i ω) Y 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hmin)
    linarith
  have hlim_fail : Tendsto (fun n : ℕ ↦ gpMeasure.real (E₁ n)ᶜ + gpMeasure.real (E₂ n)ᶜ)
      atTop (𝓝 0) := by
    have ht2 : Tendsto (fun n : ℕ ↦ gpMeasure.real (E₂ n)ᶜ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.comp tendsto_pLog)))
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ hE2_tail n hn)
    simpa using (eOne_compl_tendsto_zero hA2).add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hlim_fail) tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp))
  filter_upwards [hGood_sub] with n hsub
  set A : Set gpOmega := {ω | M * α n * Real.sqrt ((p n : ℝ) / (n : ℝ)) <
    ‖ridgePosteriorMode (α n) (τ_sq n) (fun i ↦ gpPred p n i ω)
      (fun i ↦ linearModelResponse (gpPred p n) (β₀ n) (expArrEps n) i ω) - β₀ n‖}
  have huniv : (Set.univ : Set gpOmega) ⊆ A ∪ ((E₁ n)ᶜ ∪ (E₂ n)ᶜ) := fun ω _ ↦ by
    by_cases h1 : ω ∈ E₁ n
    · by_cases h2 : ω ∈ E₂ n
      · exact Or.inl (hsub ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
  have h1 := measureReal_mono huniv (measure_ne_top gpMeasure _)
  rw [measureReal_def, measure_univ, ENNReal.toReal_one] at h1
  linarith [h1, measureReal_union_le (μ := gpMeasure) A ((E₁ n)ᶜ ∪ (E₂ n)ᶜ),
    measureReal_union_le (μ := gpMeasure) (E₁ n)ᶜ (E₂ n)ᶜ]

/-! ### 2. Realistic sparsity cardinality counterexample under `AssumptionB1` -/

private def pCard (n : ℕ) : ℕ :=
  Nat.ceil (Real.exp ((n : ℝ) / Real.log ((n : ℝ) + 16))) + 1

private def alphaCard (n : ℕ) : ℝ := (Real.log ((n : ℝ) + 16)) ^ (1 / 4 : ℝ)

private lemma pCard_ge_two (n : ℕ) : 2 ≤ pCard n := by
  have := Nat.ceil_pos.mpr (Real.exp_pos ((n : ℝ) / Real.log ((n : ℝ) + 16)))
  dsimp [pCard]; omega

/-- **Realistic sparsity cardinality counterexample (`thm:high-dim-consistency`)**:
with `δ = 1`, `α_n = (log(n+16))^{1/4}`, `p_n = ⌈exp(n / log(n+16))⌉ + 1`, and identically zero
errors `ε ≡ 0` (so even `ErrorUniformNonDegenerate` holds), `AssumptionB1`–`AssumptionB4` all
hold, yet for nonempty `s₀ = {0}` we eventually have `s₀ ∉ realisticPatterns n p_n 1` and
`realisticSpikeSlabProb ... s₀ = 0` identically for all `ω`. -/
theorem counterexample_thm_highDim_consistency_realistic_cardinality :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (p : ℕ → ℕ) (α : ℕ → ℝ) (β₀_seq : ℕ → ℝ)
      (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
      (X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n)))
      (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ)
      (κ₁ κ₂ δ : ℝ) (q : ℕ → ℝ) (τ : ℝ),
      AssumptionB1 p α δ ∧ AssumptionB2 P₀ X ε Γ κ₁ κ₂ ∧ AssumptionB3 P₀ ε ∧
      ErrorUniformNonDegenerate P₀ ε κ₁ ∧ AssumptionB4 p α δ q τ ∧
      (∀ n : ℕ, 1 ≤ n → (trueSupport (embedTrueCoeffs β₀_seq (p n))).Nonempty) ∧
      ∀ᶠ n : ℕ in atTop, ∀ ω : Ω,
        realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
          (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
          (trueSupport (embedTrueCoeffs β₀_seq (p n))) = 0 := by
  let p := pCard; let α := alphaCard; let β₀_seq := eZeroSeq
  let ε : ∀ n : ℕ, Fin n → gpOmega → ℝ := fun _ _ _ ↦ 0
  let Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ h ↦ if h = 0 then 1 else 0
  let q : ℕ → ℝ := fun n ↦ (p n : ℝ) ^ (-(α n) ^ (2 + (1 : ℝ)))
  have hlog16 : ∀ n : ℕ, 1 ≤ Real.log ((n : ℝ) + 16) := fun n ↦
    log_n_add_ge_one 16 (by norm_num) n
  have hA2 : AssumptionA2 gpMeasure (gpPred p) ε Γ (1 / 2) 2 :=
    xIID_assumptionA2 ε (fun _ _ ↦ measurable_const)
      (fun n _ ↦ indepFun_const_right id (fun _ : Fin n ↦ (0 : ℝ)))
  have hEUN : ErrorUniformNonDegenerate gpMeasure ε (1 / 2) :=
    (errorUniformNonDegenerate_def _ _ _).mpr ⟨sphCurvatureExpectation (1 / 2) 0,
      sphCurvatureExpectation_pos (by norm_num) 0, fun _ _ ↦ by simp [ε]⟩
  have htend_α : Tendsto α atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp (Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (16 : ℝ)))))
  have htend_exp_arg : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log ((n : ℝ) + 16)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8⁻¹)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 16] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log ((n : ℝ) + 16) := zero_lt_one.trans_le (hlog16 n)
    have hnc : (n : ℝ) + 16 ≤ 2 * (n : ℝ) := by
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1 : Real.log ((n : ℝ) + 16) ≤ 4 * (2 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
      ((Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (n : ℝ) + 16)
        (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnc (by norm_num))
            (by norm_num))
    rw [Real.mul_rpow (by norm_num) hn_pos.le] at h1
    have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
      Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have hlog_bd : Real.log ((n : ℝ) + 16) ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      nlinarith [Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)]
    have hn_split : (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    dsimp only [Function.comp_apply]; rw [le_div_iff₀ hlog_pos]
    exact (mul_le_mul_of_nonneg_left hlog_bd (by positivity)).trans_eq (by
      rw [show (8 : ℝ)⁻¹ * (n : ℝ) ^ (3 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 4 : ℝ)) =
        (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) by ring, ← hn_split])
  have htend_p : Tendsto p atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    rcases Filter.eventually_atTop.mp
      ((Real.tendsto_exp_atTop.comp htend_exp_arg).eventually_ge_atTop (b : ℝ)) with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ (Nat.cast_le (α := ℝ).mp ((hN n hn).trans (Nat.le_ceil _))).trans
      (Nat.le_succ _)⟩
  have hB1 : AssumptionB1 p α 1 := by
    rw [assumptionB1_def]
    refine ⟨one_pos, htend_p, htend_α, isLittleO_of_tendsto'
      (eventually_ge_atTop 1 |>.mono fun n hn h0 ↦ absurd h0 (Nat.cast_ne_zero.mpr (by omega)))
      ?_⟩
    refine squeeze_zero_norm' (a := fun n : ℕ ↦
        Real.log 3 * ((Real.log ((n : ℝ) + 16)) ^ 2 / (n : ℝ)) +
          (Real.log ((n : ℝ) + 16)) ^ (-(1 / 4 : ℝ))) ?_ (by
      simpa using ((log_add_sq_div_tendsto_zero 16 (by norm_num)).const_mul (Real.log 3)).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
            (tendsto_const_nhds (x := (16 : ℝ)))))))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hl := hlog16 n
    have hp2 : (2 : ℝ) ≤ p n := by exact_mod_cast pCard_ge_two n
    have hlogp_nn : 0 ≤ Real.log (p n : ℝ) := Real.log_nonneg (by linarith)
    have hα_nn : 0 ≤ (α n) ^ (2 + (1 : ℝ)) := by dsimp [α, alphaCard]; positivity
    have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) / Real.log ((n : ℝ) + 16)) :=
      Real.one_le_exp (div_nonneg hn_pos.le (zero_le_one.trans hl))
    have hp_ub : (p n : ℝ) ≤ 3 * Real.exp ((n : ℝ) / Real.log ((n : ℝ) + 16)) := by
      have hceil := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) / Real.log ((n : ℝ) + 16))).le
      dsimp [p, pCard]; push_cast; linarith
    have hlogp_ub : Real.log (p n : ℝ) ≤ Real.log 3 + (n : ℝ) / Real.log ((n : ℝ) + 16) :=
      (Real.log_le_log (by positivity) hp_ub).trans_eq
        (by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp])
    have hα3_eq : (α n) ^ (2 + (1 : ℝ)) = (Real.log ((n : ℝ) + 16)) ^ (3 / 4 : ℝ) := by
      dsimp [α, alphaCard]; rw [← Real.rpow_mul (zero_le_one.trans hl)]; norm_num
    have hα3_le : (α n) ^ (2 + (1 : ℝ)) ≤ (Real.log ((n : ℝ) + 16)) ^ 2 := by
      rw [hα3_eq, ← Real.rpow_natCast (Real.log ((n : ℝ) + 16)) 2]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    have hα3_div : (α n) ^ (2 + (1 : ℝ)) * ((n : ℝ) / Real.log ((n : ℝ) + 16)) / (n : ℝ) =
        (Real.log ((n : ℝ) + 16)) ^ (-(1 / 4 : ℝ)) := by
      rw [hα3_eq, show (Real.log ((n : ℝ) + 16)) ^ (-(1 / 4 : ℝ)) =
          (Real.log ((n : ℝ) + 16)) ^ (3 / 4 : ℝ) * (Real.log ((n : ℝ) + 16)) ^ (-1 : ℝ) by
        rw [← Real.rpow_add (zero_lt_one.trans_le hl)]; norm_num, Real.rpow_neg_one]
      field_simp [hn_pos.ne', (zero_lt_one.trans_le hl).ne']
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hα_nn hlogp_nn) hn_pos.le)]
    calc (α n) ^ (2 + (1 : ℝ)) * Real.log (p n : ℝ) / (n : ℝ)
        ≤ (α n) ^ (2 + (1 : ℝ)) * (Real.log 3 + (n : ℝ) / Real.log ((n : ℝ) + 16)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogp_ub hα_nn) hn_pos.le
      _ = Real.log 3 * ((α n) ^ (2 + (1 : ℝ)) / (n : ℝ)) +
            (α n) ^ (2 + (1 : ℝ)) * ((n : ℝ) / Real.log ((n : ℝ) + 16)) / (n : ℝ) := by ring
      _ ≤ Real.log 3 * ((Real.log ((n : ℝ) + 16)) ^ 2 / (n : ℝ)) +
            (Real.log ((n : ℝ) + 16)) ^ (-(1 / 4 : ℝ)) := by
          rw [hα3_div]
          have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hα3_le hn_pos.le)
            (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
          linarith
  refine ⟨gpOmega, inferInstance, gpMeasure, inferInstance, p, α, β₀_seq, ε, gpPred p, Γ,
    1 / 2, 2, 1, q, 1, hB1, (assumptionB2_iff_assumptionA2 _ _ _ _ _ _).mpr hA2,
    const_assumptionB3 _, hEUN, (assumptionB4_def p α 1 q 1).mpr ⟨one_pos, fun _ _ ↦ rfl⟩,
    fun n _ ↦ by
      have hp2 := pCard_ge_two n; rw [trueSupport_eZero (by dsimp [p]; omega)]
      exact Finset.singleton_nonempty _, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (log_add_sq_div_tendsto_zero 16 (by norm_num)).eventually (gt_mem_nhds one_pos)]
    with n hn hdiv ω
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := hlog16 n
  have hp_ge : Real.exp ((n : ℝ) / Real.log ((n : ℝ) + 16)) ≤ (p n : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp ((n : ℝ) / Real.log ((n : ℝ) + 16)))
    dsimp [p, pCard]; push_cast; linarith
  have hlogmax_ge : (n : ℝ) / Real.log ((n : ℝ) + 16) ≤ Real.log (max (n : ℝ) (p n : ℝ)) := by
    rw [← Real.log_exp ((n : ℝ) / Real.log ((n : ℝ) + 16))]
    exact (Real.log_le_log (Real.exp_pos _) hp_ge).trans
      (Real.log_le_log (by have := pCard_ge_two n; positivity) (le_max_right _ _))
  have hsq_lt : (Real.log ((n : ℝ) + 16)) ^ 2 < (n : ℝ) := by
    have := (div_lt_iff₀ hn_pos).mp hdiv; linarith
  have hsq_ge : (n : ℝ) < (Real.log (max (n : ℝ) (p n : ℝ))) ^ (1 + (1 : ℝ)) := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hstrict : (n : ℝ) < ((n : ℝ) / Real.log ((n : ℝ) + 16)) ^ 2 := by
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hl))]; nlinarith
    exact hstrict.trans_le (pow_le_pow_left₀ (by positivity) hlogmax_ge 2)
  have hnot_mem : trueSupport (embedTrueCoeffs β₀_seq (p n)) ∉ realisticPatterns n (p n) 1 := by
    have hp2 := pCard_ge_two n
    rw [mem_realisticPatterns_iff, not_le, trueSupport_eZero (by dsimp [p]; omega),
      Finset.card_singleton, Nat.cast_one]
    exact (div_lt_one (lt_trans hn_pos hsq_ge)).mpr hsq_ge
  simp [realisticSpikeSlabProb_def, spikeSlabProbOn_def, hnot_mem]

/-! ### 3. Formula/prose discrepancy and Supplement S.2 witness lemmas -/

/-- **Huber loss boundary exponent witness**: at `α = 2`, the piecewise formula
`if α⁻¹ < |t| then 2 * α⁻¹ * |t| - α ^ 2 else t ^ 2` jumps from `1 / 4` at `t = 1 / 2` to
`-(7 / 2)` as `t → (1 / 2)⁺`, and is therefore discontinuous at `t = 1 / 2`. -/
theorem huberLoss_discontinuous_witness :
    huberLoss 2 (1 / 2) = 1 / 4 ∧
      Tendsto (huberLoss 2) (𝓝[>] (1 / 2)) (𝓝 (-(7 / 2))) ∧
      ¬ ContinuousAt (huberLoss 2) (1 / 2) := by
  have hval : huberLoss 2 (1 / 2) = 1 / 4 := by rw [huberLoss_def]; norm_num
  have hlim : Tendsto (huberLoss 2) (𝓝[>] (1 / 2)) (𝓝 (-(7 / 2))) := by
    have hcont : Continuous fun t : ℝ ↦ t - 4 := by fun_prop
    have ht := (hcont.tendsto (1 / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 / 2 : ℝ)))
    rw [show (1 / 2 : ℝ) - 4 = -(7 / 2) by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht_gt : (1 / 2 : ℝ) < t)
    rw [huberLoss_def, abs_of_pos (by linarith),
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]
    ring
  refine ⟨hval, hlim, fun hcont ↦ ?_⟩
  have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 / 2 : ℝ)))
  rw [hval] at h1
  have heq : -(7 / 2 : ℝ) = 1 / 4 := tendsto_nhds_unique hlim h1
  norm_num at heq

/-- **Continuous Huber loss formula**: replacing `α ^ 2` by `α⁻¹ ^ 2` in the linear branch yields
a globally continuous loss matching `t ^ 2 - (max 0 (|t| - α⁻¹)) ^ 2`. -/
theorem continuous_correctedHuberLoss (α : ℝ) :
    Continuous (fun t : ℝ ↦ if α⁻¹ < |t| then 2 * α⁻¹ * |t| - α⁻¹ ^ 2 else t ^ 2) := by
  have heq : (fun t : ℝ ↦ if α⁻¹ < |t| then 2 * α⁻¹ * |t| - α⁻¹ ^ 2 else t ^ 2) =
      fun t : ℝ ↦ t ^ 2 - (max 0 (|t| - α⁻¹)) ^ 2 := by
    ext t; split_ifs with h
    · rw [max_eq_right (by linarith), ← sq_abs t]; ring
    · rw [max_eq_left (by linarith)]; norm_num
  rw [heq]; fun_prop

/-- **Pseudo-Huber quadratic limit witness**: as `α → ∞`, `pseudoHuberLoss α 2`
converges to `2 = 2 ^ 2 / 2 ≠ 2 ^ 2`. -/
theorem pseudoHuberLoss_limit_ne_sq_witness :
    Tendsto (fun α : ℝ ↦ pseudoHuberLoss α 2) atTop (𝓝 2) ∧ (2 : ℝ) ≠ 2 ^ 2 :=
  ⟨by simpa [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using tendsto_pseudoHuberLoss_atTop 2,
    by norm_num⟩

/-- **SPH quadratic limit witness**: as `α → ∞`, `sphLoss α 2` converges to
`2 = 2 ^ 2 / 2 ≠ 2 ^ 2`. -/
theorem sphLoss_limit_ne_sq_witness :
    Tendsto (fun α : ℝ ↦ sphLoss α 2) atTop (𝓝 2) ∧ (2 : ℝ) ≠ 2 ^ 2 :=
  ⟨by simpa [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using tendsto_sphLoss_atTop 2,
    by norm_num⟩

/-- **Supplement S.2.1 latent-scale conditional density**:
under $\lambda \sim \mathrm{GIG}(1, 1 + \alpha^2, \alpha^2)$ and
$r \mid \lambda \sim \mathcal{N}(0, \sigma^2 \lambda)$, the joint Gaussian–GIG factor equals a
$\lambda$-free positive multiple of `gigPDFReal (1 / 2) (1 + α ^ 2) (α ^ 2 + r ^ 2 / σ ^ 2)`,
matching `latentScaleCondMeasure α σ r` (`a = 1 + α ^ 2`). -/
theorem latentScaleCondMeasure_density_eq {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (r : ℝ) :
    let c : ℝ :=
      (σ * Real.sqrt (2 * Real.pi) * ProbabilityTheory.gigNormConst 1 (1 + α ^ 2) (α ^ 2))⁻¹ *
        ProbabilityTheory.gigNormConst (1 / 2) (1 + α ^ 2) (α ^ 2 + r ^ 2 / σ ^ 2)
    0 < c ∧
      (∀ lam : ℝ,
        ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2 * lam).toNNReal r *
            ProbabilityTheory.gigPDFReal 1 (1 + α ^ 2) (α ^ 2) lam =
          c * ProbabilityTheory.gigPDFReal (1 / 2) (1 + α ^ 2) (α ^ 2 + r ^ 2 / σ ^ 2) lam) ∧
      latentScaleCondMeasure α σ r =
        volume.withDensity (fun lam ↦ ENNReal.ofReal
          (ProbabilityTheory.gigPDFReal (1 / 2) (1 + α ^ 2) (α ^ 2 + r ^ 2 / σ ^ 2) lam)) := by
  intro c
  have ha : 0 < 1 + α ^ 2 := by positivity
  have hb0 : 0 < α ^ 2 := sq_pos_of_pos hα
  have hb : 0 < α ^ 2 + r ^ 2 / σ ^ 2 := by positivity
  have hnorm0_pos : 0 < ProbabilityTheory.gigNormConst 1 (1 + α ^ 2) (α ^ 2) :=
    ProbabilityTheory.gigNormConst_pos 1 ha hb0
  have hnorm1_pos :
      0 < ProbabilityTheory.gigNormConst (1 / 2) (1 + α ^ 2) (α ^ 2 + r ^ 2 / σ ^ 2) :=
    ProbabilityTheory.gigNormConst_pos (1 / 2) ha hb
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨hc_pos, fun lam ↦ ?_, ?_⟩
  · rcases le_or_gt lam 0 with hlam | hlam
    · rw [ProbabilityTheory.gigPDFReal_of_nonpos _ _ _ hlam,
        ProbabilityTheory.gigPDFReal_of_nonpos _ _ _ hlam, mul_zero, mul_zero]
    · rw [ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal (σ ^ 2 * lam) (by positivity),
        ProbabilityTheory.gigPDFReal_of_pos 1 ha hb0 hlam,
        ProbabilityTheory.gigPDFReal_of_pos (1 / 2) ha hb hlam]
      dsimp only
      have hlam_mhalf : lam ^ (1 / 2 - 1 : ℝ) = (Real.sqrt lam)⁻¹ := by
        rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hlam.le,
          ← Real.sqrt_eq_rpow]
      have hlam_zero : lam ^ (1 - 1 : ℝ) = 1 := by norm_num
      have hsqrt_prod : Real.sqrt (2 * Real.pi * (σ ^ 2 * lam)) =
          σ * Real.sqrt (2 * Real.pi) * Real.sqrt lam := by
        rw [show 2 * Real.pi * (σ ^ 2 * lam) = σ ^ 2 * (2 * Real.pi) * lam by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
      have hexp : Real.exp (-(r - 0) ^ 2 / (2 * (σ ^ 2 * lam))) *
          Real.exp (-((1 + α ^ 2) * lam + α ^ 2 / lam) / 2) =
          Real.exp (-((1 + α ^ 2) * lam + (α ^ 2 + r ^ 2 / σ ^ 2) / lam) / 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hσ.ne', hlam.ne']; ring
      rw [hsqrt_prod, hlam_mhalf, hlam_zero, one_mul]
      calc (σ * Real.sqrt (2 * Real.pi) * Real.sqrt lam)⁻¹ *
              Real.exp (-(r - 0) ^ 2 / (2 * (σ ^ 2 * lam))) *
              (Real.exp (-((1 + α ^ 2) * lam + α ^ 2 / lam) / 2) /
                ProbabilityTheory.gigNormConst 1 (1 + α ^ 2) (α ^ 2))
          = (σ * Real.sqrt (2 * Real.pi) * Real.sqrt lam)⁻¹ /
              ProbabilityTheory.gigNormConst 1 (1 + α ^ 2) (α ^ 2) *
              (Real.exp (-(r - 0) ^ 2 / (2 * (σ ^ 2 * lam))) *
                Real.exp (-((1 + α ^ 2) * lam + α ^ 2 / lam) / 2)) := by ring
        _ = (σ * Real.sqrt (2 * Real.pi) * Real.sqrt lam)⁻¹ /
              ProbabilityTheory.gigNormConst 1 (1 + α ^ 2) (α ^ 2) *
              Real.exp (-((1 + α ^ 2) * lam + (α ^ 2 + r ^ 2 / σ ^ 2) / lam) / 2) := by
            rw [hexp]
        _ = c *
              ((Real.sqrt lam)⁻¹ *
                Real.exp (-((1 + α ^ 2) * lam + (α ^ 2 + r ^ 2 / σ ^ 2) / lam) / 2) /
                ProbabilityTheory.gigNormConst (1 / 2) (1 + α ^ 2) (α ^ 2 + r ^ 2 / σ ^ 2)) := by
            dsimp only [c]
            rw [mul_assoc _ _ (_ / _), mul_div_cancel₀ _ hnorm1_pos.ne']
            simp only [mul_inv]; ring
  · rw [latentScaleCondMeasure_def, ProbabilityTheory.gigMeasure_eq_withDensity]
    rfl

/-- **Supplement S.2.1 `a = 1 + α²` first-parameter witness**:
at `α = 1`, `σ = 1`, `r = 0`, the joint Gaussian–GIG density ratio at `λ = 2` vs `λ = 1` matches
`gigPDFReal (1 / 2) (1 + 1 ^ 2) 1` (`a = 2`), whereas `gigPDFReal (1 / 2) (1 ^ 2) 1`
(`a = α ^ 2 = 1`, `paper_arxiv.tex:843,883`) gives a strictly different ratio. -/
theorem latentScaleCondMeasure_first_param_witness :
    let jointDens : ℝ → ℝ := fun lam ↦
      ProbabilityTheory.gaussianPDFReal 0 ((1 : ℝ) ^ 2 * lam).toNNReal 0 *
        ProbabilityTheory.gigPDFReal 1 (1 + (1 : ℝ) ^ 2) ((1 : ℝ) ^ 2) lam
    jointDens 2 / jointDens 1 =
        ProbabilityTheory.gigPDFReal (1 / 2) (1 + (1 : ℝ) ^ 2)
          ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2) 2 /
          ProbabilityTheory.gigPDFReal (1 / 2) (1 + (1 : ℝ) ^ 2)
            ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2) 1 ∧
      ProbabilityTheory.gigPDFReal (1 / 2) ((1 : ℝ) ^ 2)
          ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2) 2 /
          ProbabilityTheory.gigPDFReal (1 / 2) ((1 : ℝ) ^ 2)
            ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2) 1 ≠
        jointDens 2 / jointDens 1 := by
  intro jointDens
  rcases latentScaleCondMeasure_density_eq (α := 1) (σ := 1) one_pos one_pos 0 with
    ⟨hc_pos, hdens, -⟩
  have h1 : jointDens 1 =
      ((1 * Real.sqrt (2 * Real.pi) *
          ProbabilityTheory.gigNormConst 1 (1 + (1 : ℝ) ^ 2) ((1 : ℝ) ^ 2))⁻¹ *
        ProbabilityTheory.gigNormConst (1 / 2) (1 + (1 : ℝ) ^ 2)
          ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2)) *
        ProbabilityTheory.gigPDFReal (1 / 2) (1 + (1 : ℝ) ^ 2)
          ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2) 1 := hdens 1
  have h2 : jointDens 2 =
      ((1 * Real.sqrt (2 * Real.pi) *
          ProbabilityTheory.gigNormConst 1 (1 + (1 : ℝ) ^ 2) ((1 : ℝ) ^ 2))⁻¹ *
        ProbabilityTheory.gigNormConst (1 / 2) (1 + (1 : ℝ) ^ 2)
          ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2)) *
        ProbabilityTheory.gigPDFReal (1 / 2) (1 + (1 : ℝ) ^ 2)
          ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2) 2 := hdens 2
  have hratio_eq : jointDens 2 / jointDens 1 =
      ProbabilityTheory.gigPDFReal (1 / 2) (1 + (1 : ℝ) ^ 2)
        ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2) 2 /
        ProbabilityTheory.gigPDFReal (1 / 2) (1 + (1 : ℝ) ^ 2)
          ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2) 1 := by
    rw [h1, h2, mul_div_mul_left _ _ hc_pos.ne']
  have h2pow : (2 : ℝ) ^ (1 / 2 - 1 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg zero_le_two,
      ← Real.sqrt_eq_rpow]
  have h1pow : (1 : ℝ) ^ (1 / 2 - 1 : ℝ) = 1 := by norm_num
  have hval2 : ProbabilityTheory.gigPDFReal (1 / 2) 2 1 2 /
      ProbabilityTheory.gigPDFReal (1 / 2) 2 1 1 =
      (Real.sqrt 2)⁻¹ * Real.exp (-(3 / 4 : ℝ)) := by
    have hnc : ProbabilityTheory.gigNormConst (1 / 2) 2 1 ≠ 0 :=
      (ProbabilityTheory.gigNormConst_pos (1 / 2) two_pos one_pos).ne'
    rw [ProbabilityTheory.gigPDFReal_of_pos (1 / 2) two_pos one_pos two_pos,
      ProbabilityTheory.gigPDFReal_of_pos (1 / 2) two_pos one_pos one_pos,
      div_div_div_cancel_right₀ hnc, h2pow, h1pow, one_mul, mul_div_assoc, ← Real.exp_sub]
    congr 1; ring_nf
  have hval1 : ProbabilityTheory.gigPDFReal (1 / 2) 1 1 2 /
      ProbabilityTheory.gigPDFReal (1 / 2) 1 1 1 =
      (Real.sqrt 2)⁻¹ * Real.exp (-(1 / 4 : ℝ)) := by
    have hnc : ProbabilityTheory.gigNormConst (1 / 2) 1 1 ≠ 0 :=
      (ProbabilityTheory.gigNormConst_pos (1 / 2) one_pos one_pos).ne'
    rw [ProbabilityTheory.gigPDFReal_of_pos (1 / 2) one_pos one_pos two_pos,
      ProbabilityTheory.gigPDFReal_of_pos (1 / 2) one_pos one_pos one_pos,
      div_div_div_cancel_right₀ hnc, h2pow, h1pow, one_mul, one_mul, mul_div_assoc,
      ← Real.exp_sub]
    congr 1; ring_nf
  refine ⟨hratio_eq, fun hbad ↦ ?_⟩
  rw [hratio_eq] at hbad
  have hnorm : (1 + (1 : ℝ) ^ 2 : ℝ) = 2 ∧ ((1 : ℝ) ^ 2 + 0 ^ 2 / (1 : ℝ) ^ 2 : ℝ) = 1 ∧
      ((1 : ℝ) ^ 2 : ℝ) = 1 := by norm_num
  rw [hnorm.1, hnorm.2.1, hnorm.2.2, hval1, hval2] at hbad
  have hsq2_ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)
  have hexp := mul_left_cancel₀ hsq2_ne hbad
  rw [Real.exp_eq_exp] at hexp
  norm_num at hexp

/-- **Supplement S.2.2 `σ²` denominator witness**: at `n = 1`,
`lam ≡ 1`, `σ_sq = 2`, `τ_sq = 1`, `x_j ≡ 1`, and `r_j ≡ 1`, the quadratic-form difference equals
`-(1 / 6)` rather than `-(1 / 3)`. -/
theorem spikeSlab_quadForm_diff_factor_witness :
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let x_j : Fin 1 → ℝ := fun _ ↦ 1
    let r_j : Fin 1 → ℝ := fun _ ↦ 1
    r_j ⬝ᵥ (((2 : ℝ) • Matrix.diagonal lam + (1 : ℝ) • Matrix.vecMulVec x_j x_j)⁻¹ *ᵥ r_j) -
        r_j ⬝ᵥ (((2 : ℝ) • Matrix.diagonal lam)⁻¹ *ᵥ r_j) = -(1 / 6 : ℝ) ∧
      (-(1 / 6 : ℝ) ≠ -(1 / 3 : ℝ)) := by
  intro lam x_j r_j
  have h := spikeSlab_quadForm_diff (n := 1) (lam := lam) (fun _ ↦ one_pos)
    (σ_sq := 2) (τ_sq := 1) two_pos one_pos x_j r_j
  refine ⟨?_, by norm_num⟩
  rw [h]; simp [lam, x_j, r_j]; norm_num

/-- **Supplement S.2.2 coordinate log-LR `τ²` power witness**:
at `σ_sq = 1`, `τ_sq = 4` (`τ = 2`), `t_j = 1`, `s_j = 1`, the exact marginal Gaussian density
ratio equals `exp (spikeSlabCoordLogLR 1 4 1 1)` with
`spikeSlabCoordLogLR 1 4 1 1 = -(1 / 2) * Real.log 5 + 2 / 5`, whereas the printed formula
`-(1 / 2) * Real.log (1 + τ_sq * t_j / σ_sq) +`
`(1 / 2) * (s_j * τ_sq) ^ 2 / (σ_sq * (σ_sq + τ_sq * t_j))`
evaluates to `-(1 / 2) * Real.log 5 + 8 / 5`. -/
theorem spikeSlabCoordLogLR_power_witness :
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let x_j : Fin 1 → ℝ := fun _ ↦ 1
    let r_j : Fin 1 → ℝ := fun _ ↦ 1
    let logLR_paper : ℝ :=
      -(1 / 2 : ℝ) * Real.log (1 + (4 : ℝ) * 1 / 1) +
        (1 / 2 : ℝ) * ((1 : ℝ) * 4) ^ 2 / (1 * (1 + 4 * 1))
    TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 0)
        ((1 : ℝ) • Matrix.diagonal lam + (4 : ℝ) • Matrix.vecMulVec x_j x_j)
        (WithLp.toLp 2 r_j) /
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 0)
        ((1 : ℝ) • Matrix.diagonal lam) (WithLp.toLp 2 r_j) =
      Real.exp (spikeSlabCoordLogLR 1 4 1 1) ∧
    spikeSlabCoordLogLR 1 4 1 1 = -(1 / 2 : ℝ) * Real.log 5 + 2 / 5 ∧
    logLR_paper = -(1 / 2 : ℝ) * Real.log 5 + 8 / 5 ∧
    Real.exp logLR_paper ≠ Real.exp (spikeSlabCoordLogLR 1 4 1 1) := by
  intro lam x_j r_j logLR_paper
  have hpdf := spikeSlab_gaussianPDF_ratio (n := 1) (lam := lam) (fun _ ↦ one_pos)
    (σ_sq := 1) (τ_sq := 4) one_pos (by norm_num) x_j r_j
  have ht : (∑ i : Fin 1, (lam i)⁻¹ * x_j i ^ 2) = 1 := by simp [lam, x_j]
  have hs : (∑ i : Fin 1, (lam i)⁻¹ * x_j i * r_j i) = 1 := by simp [lam, x_j, r_j]
  rw [ht, hs] at hpdf
  have hlr1 : spikeSlabCoordLogLR 1 4 1 1 = -(1 / 2 : ℝ) * Real.log 5 + 2 / 5 := by
    rw [spikeSlabCoordLogLR_def]; norm_num
  have hlr2 : logLR_paper = -(1 / 2 : ℝ) * Real.log 5 + 8 / 5 := by
    dsimp [logLR_paper]; norm_num
  refine ⟨hpdf, hlr1, hlr2, fun heq ↦ ?_⟩
  rw [Real.exp_eq_exp, hlr1, hlr2] at heq
  linarith

end Papers.arxiv_2412_05673
