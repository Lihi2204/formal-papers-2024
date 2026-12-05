module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Iutzeler, Edouard Pauwels, Samuel
   Vaiter, "Derivatives of Stochastic Gradient Descent in parametric optimization",
   arXiv:2405.15894, https://arxiv.org/abs/2405.15894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15894.JacobianInexactBridge

/-!
# Main Convergence Theorem for Parameter Derivatives of Parametric SGD

Formalization of the three convergence regimes for the mean-squared Frobenius error
$\mathbb{E}[\|\partial_\theta x_k(\theta) - \partial_\theta x^\star(\theta)\|_F^2]$ of the
parameter Jacobian iterates `sgdIterJacobian` toward the implicit optimal-solution Jacobian
`optSolJacobian` from Franck Iutzeler, Edouard Pauwels, and Samuel Vaiter, *Derivatives of
Stochastic Gradient Descent in parametric optimization* (`arXiv:2405.15894`), proved under
standard Lean axioms:

1. **General estimates**: uniform boundedness, filter boundedness/coboundedness, asymptotic
   `limsup` bound proportional to $\sigma^2 \eta_{\mathrm{lim}} / \mu$ for arbitrary positive,
   non-increasing, non-summable step sizes with $\eta_0 \le \mu / (4 L^2)$, and convergence to
   $0$ when $\eta_k \to 0$.
2. **Sublinear rate**: explicit all-index and $O(\log(k + 8\kappa^2)^2 / (k + 8\kappa^2))$ rates
   for the harmonic schedule $\eta_k = \frac{1}{\mu} \frac{2}{k + 8(L/\mu)^2}$ with constants
   explicitly given as polynomials in $\kappa = L / \mu$, $\|x_0(\theta) - x^\star(\theta)\|^2$,
   $\|\partial_\theta x_0(\theta) - \partial_\theta x^\star(\theta)\|_F^2$, $\sigma^2$, $1 / \mu$,
   $M$, and $\sqrt{m}$ (plus $\|\partial_\theta x_0(\theta)\|_F$ when nonzero).
3. **Interpolation regime**: explicit all-index and $O(k (1 - 1 / (8 \kappa^2))^k)$ linear
   convergence rates under zero optimal-point variance ($\sigma = 0$) and constant step size
   $\eta_k = \mu / (4 L^2)$.

## Main declarations

* `Papers.arxiv_2405_15894.mainResult_general_estimate_isBoundedUnder_of_diff`,
  `Papers.arxiv_2405_15894.mainResult_general_estimate_of_diff`,
  `Papers.arxiv_2405_15894.mainResult_general_estimate`,
  `Papers.arxiv_2405_15894.mainResult_general_estimate_isBoundedUnder`,
  `Papers.arxiv_2405_15894.mainResult_general_estimate_vanishing`: general boundedness, `limsup`
  estimates, and vanishing-step-size convergence for `sgdIterJacobian`.
* `Papers.arxiv_2405_15894.mainResult_sublinear_rate_explicit_of_diff`,
  `Papers.arxiv_2405_15894.mainResult_sublinear_rate_explicit`,
  `Papers.arxiv_2405_15894.mainResult_sublinear_rate_of_diff`,
  `Papers.arxiv_2405_15894.mainResult_sublinear_rate`,
  `Papers.arxiv_2405_15894.mainResult_sublinear_rate_harmonic_of_diff`,
  `Papers.arxiv_2405_15894.mainResult_sublinear_rate_harmonic`: explicit polynomial all-index
  and asymptotic big-$O$ sublinear convergence rates.
* `Papers.arxiv_2405_15894.mainResult_interpolation_rate_explicit_of_diff`,
  `Papers.arxiv_2405_15894.mainResult_interpolation_rate_explicit`,
  `Papers.arxiv_2405_15894.mainResult_interpolation_rate_of_diff`,
  `Papers.arxiv_2405_15894.mainResult_interpolation_rate`: explicit and asymptotic big-$O$ linear
  convergence rates in the interpolation regime ($\sigma = 0$).

## Source correspondence

* `Parts/setup.tex`:
  * Section 2.3, Theorem 2.2 (`\label{th:mainResultConvergenceDerivatives}`, lines 148–168):
    * Part 1 (general estimates, line 155): `mainResult_general_estimate_isBoundedUnder_of_diff`,
      `mainResult_general_estimate_of_diff`, `mainResult_general_estimate`,
      `mainResult_general_estimate_isBoundedUnder`, `mainResult_general_estimate_vanishing`.
    * Part 2 (sublinear rate, lines 158–162): `mainResult_sublinear_rate_explicit_of_diff`,
      `mainResult_sublinear_rate_explicit`, `mainResult_sublinear_rate_of_diff`,
      `mainResult_sublinear_rate`, `mainResult_sublinear_rate_harmonic_of_diff`,
      `mainResult_sublinear_rate_harmonic`.
    * Part 3 (interpolation regime, lines 164–167):
      `mainResult_interpolation_rate_explicit_of_diff`, `mainResult_interpolation_rate_explicit`,
      `mainResult_interpolation_rate_of_diff`, `mainResult_interpolation_rate`.
* `Parts/cv_sgd.tex`:
  * Section 3.2 (`\label{sec:proofMainResult}`, lines 95–124): proof of Theorem 2.2 via the
    inexact-SGD reduction and technical sequence lemmas.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15894

private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] : Nonempty α := by
  by_contra h
  have hemp : (Set.univ : Set α) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a _ ↦ h ⟨a⟩
  have h1 : Q Set.univ = 1 := measure_univ
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

private lemma integral_jacobian_err_sq_eq_zero_of_zero_dim
    {m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] {μΩ : Measure Ω}
    {P : Measure Ξ} {f : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 0)}
    {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ} (θ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ = 0 := by
  have hzero : ∀ ω, sgdIterJacobian f x₀ η ξ k θ ω = optSolJacobian f P θ :=
    fun ω ↦ Subsingleton.elim _ _
  simp [hzero]

private lemma integral_norm_sgdIterJacobian_zero_sub_sq
    {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    {P : Measure Ξ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ} (θ : EuclideanSpace ℝ (Fin m)) :
    inexactSgdRmsError μΩ (fun j ω ↦ sgdIterJacobian f x₀ η ξ j θ ω)
        (optSolJacobian f P θ) 0 ^ 2 =
      ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 := by
  rw [inexactSgdRmsError_sq]
  simp [sgdIterJacobian_zero]

private lemma limsup_const_mul_le_of_nonneg {u : ℕ → ℝ} {c L : ℝ} (hc : 0 ≤ c)
    (hbdd : ∃ M, ∀ k, u k ≤ M) (hu_nn : ∀ k, 0 ≤ u k) (hlim : Filter.limsup u atTop ≤ L) :
    Filter.limsup (fun k ↦ c * u k) atTop ≤ c * L := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    have hy' : Filter.limsup u atTop < y / c :=
      hlim.trans_lt ((lt_div_iff₀ hc_pos).mpr (by linarith))
    rcases hbdd with ⟨M, hM⟩
    have hev :=
      Filter.eventually_lt_of_limsup_lt hy' ⟨M, eventually_map.mpr (Eventually.of_forall hM)⟩
    refine Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun k ↦ mul_nonneg hc_pos.le (hu_nn k)) ?_
    filter_upwards [hev] with k hk
    exact ((mul_lt_mul_of_pos_left hk hc_pos).trans_eq (mul_div_cancel₀ y hc_pos.ne')).le

private lemma tendsto_zero_of_nonneg_of_limsup_le_zero {E : ℕ → ℝ} (hnn : ∀ k, 0 ≤ E k)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop E) (hlim : Filter.limsup E atTop ≤ 0) :
    Tendsto E atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hε) hbdd).exists_forall_of_atTop
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)]
  exact hN k hk

section MainResult

variable {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
  {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
  {M L μ σ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ}
  [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]
  {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
  {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ}

/-! ### 1. General Estimates -/

/-- Uniform boundedness, filter boundedness/coboundedness, and asymptotic `limsup` bound for
the mean-squared Jacobian error of `sgdIterJacobian` around `optSolJacobian` for general
differentiable initializations `x₀` and positive, non-increasing, non-summable step sizes with
`η 0 ≤ μ / (4 * L ^ 2)` and `η k → ηLim`. -/
theorem mainResult_general_estimate_isBoundedUnder_of_diff
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {ηLim : ℝ} (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (hη_ns : ¬ Summable η)
    (hη₀ : η 0 ≤ μ / (4 * L ^ 2)) (hη_lim : Tendsto η atTop (𝓝 ηLim)) :
    (∃ B₀ ≥ 0, ∀ k,
        ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ ≤ B₀) ∧
      IsBoundedUnder (· ≤ ·) atTop
        (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) ∧
      Filter.limsup
          (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
          atTop ≤
        (4 * σ ^ 2 * ηLim / μ) *
          (1 + 3 * M *
            (1 + max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (L / μ + 1) ^ 2)) / μ) ^ 2 := by
  have hμ := hObj.μ_pos
  have hL := hObj.L_pos
  have hσ := hNoise.σ_nonneg
  have hηLim_nn : 0 ≤ ηLim := ge_of_tendsto hη_lim (Eventually.of_forall fun k ↦ (hη_pos k).le)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hE0 : ∀ k,
        ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ = 0 :=
      fun k ↦ integral_jacobian_err_sq_eq_zero_of_zero_dim θ k
    have hEfun :
        (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) =
          fun _ ↦ (0 : ℝ) := funext hE0
    refine ⟨⟨0, le_rfl, fun k ↦ (hE0 k).le⟩,
      ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ (hE0 k).le)⟩,
      isCoboundedUnder_le_of_le atTop (fun k ↦ (hE0 k).ge), ?_⟩
    rw [hEfun, Filter.limsup_const]
    positivity
  · have : Nonempty Ξ := nonempty_of_prob P
    have hμL : μ ≤ L := hObj.le_smooth hd ⟨θ, hθ⟩
    have hη_le_quad : ∀ k, η k ≤ μ / (4 * L ^ 2) := fun k ↦ (hη_anti (Nat.zero_le k)).trans hη₀
    have hη_step : ∀ k, 4 * L ^ 2 * η k ≤ μ := fun k ↦ by
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * L ^ 2)).mp (hη_le_quad k)]
    have hη_le_L2 : ∀ k, η k ≤ μ / L ^ 2 := fun k ↦
      (hη_le_quad k).trans (div_le_div_of_nonneg_left hμ.le (sq_pos_of_pos hL) (by nlinarith))
    have hη_le_inv : ∀ k, η k ≤ 1 / μ := fun k ↦ by
      refine (hη_le_quad k).trans ?_
      rw [div_le_div_iff₀ (by positivity) hμ]
      nlinarith
    have hηLim_le : ηLim ≤ μ / (4 * L ^ 2) :=
      le_of_tendsto hη_lim (Eventually.of_forall hη_le_quad)
    have hμηLim : μ * ηLim ≤ 1 / 4 := by
      have h1 : μ * ηLim ≤ μ * (μ / (4 * L ^ 2)) := mul_le_mul_of_nonneg_left hηLim_le hμ.le
      have h2 : μ * (μ / (4 * L ^ 2)) ≤ 1 / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < 4 * L ^ 2)]
        nlinarith
      exact h1.trans h2
    let R : ℝ := max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (L / μ + 1) ^ 2)
    have hR_nn : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
    have hJ_bound : ∀ k ω, ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ≤ R := fun k ω ↦
      norm_sgdIterJacobian_le hObj hx₀ η ξ (fun j ↦ (hη_pos j).le) hη_le_L2 hθ k ω
    let Dx : ℕ → ℝ := fun k ↦
      inexactSgdRmsError μΩ (fun j ω ↦ sgdIter f x₀ η ξ j θ ω) (optSol f P θ) k
    obtain ⟨⟨Mx, hMx_nn, hDx_le⟩, hDx_lim⟩ :=
      sgdIter_limsup_le (x₀ := x₀) hObj hNoise hθ hη_pos hη_anti hη_ns hη₀ hη_lim
    let c : ℝ := M * (1 + R)
    have hc_nn : 0 ≤ c := mul_nonneg hObj.M_nonneg (by linarith)
    let u : ℕ → ℝ := fun k ↦ c * Dx k
    let BLim : ℝ := c * (2 * σ * Real.sqrt (ηLim / μ))
    have hBLim_nn : 0 ≤ BLim :=
      mul_nonneg hc_nn (mul_nonneg (mul_nonneg zero_le_two hσ) (Real.sqrt_nonneg _))
    have hu_bdd : ∃ Mu, ∀ k, u k ≤ Mu :=
      ⟨c * Mx, fun k ↦ mul_le_mul_of_nonneg_left (hDx_le k) hc_nn⟩
    have hu_lim : Filter.limsup u atTop ≤ BLim :=
      limsup_const_mul_le_of_nonneg hc_nn ⟨Mx, hDx_le⟩
        (fun k ↦ inexactSgdRmsError_nonneg _ _ _ k) hDx_lim
    obtain ⟨B, hB_nn, hB_anti, huB, hB_lim⟩ :=
      exists_antitone_upper_bound_tendsto hu_bdd hBLim_nn hu_lim
    have hB_lp : ∀ j, MeasureTheory.MemLp (derSgdError f P x₀ η ξ θ (j + 1)) 2 μΩ := fun j ↦
      memLp_two_derSgdError_succ hObj hNoise hx₀ hθ j (fun i _ ↦ (hη_pos i).le)
    have hB_sq : ∀ j, ∫ ω, ‖derSgdError f P x₀ η ξ θ (j + 1) ω‖ ^ 2 ∂μΩ ≤ B j ^ 2 := fun j ↦ by
      have h1 := integral_norm_derSgdError_succ_sq_le_of_bound hObj hNoise hx₀ hθ (hJ_bound j)
      have h2 : c ^ 2 * Dx j ^ 2 = u j ^ 2 := by dsimp [u]; ring
      have h3 : u j ^ 2 ≤ B j ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc_nn (inexactSgdRmsError_nonneg _ _ _ j)) (huB j) 2
      exact h1.trans (h2.symm ▸ h3)
    let DJ : ℕ → ℝ := fun k ↦
      inexactSgdRmsError μΩ (fun j ω ↦ sgdIterJacobian f x₀ η ξ j θ ω) (optSolJacobian f P θ) k
    have hDJ_nn : ∀ k, 0 ≤ DJ k := fun k ↦ inexactSgdRmsError_nonneg _ _ _ k
    have hDJ_sq : (fun k ↦ DJ k ^ 2) =
        (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) :=
      funext fun k ↦ inexactSgdRmsError_sq _ _ _ k
    have hrec : ∀ k, DJ (k + 1) ^ 2 ≤ (1 - μ * η k) * DJ k ^ 2 +
        2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) + 2 * η k * B k * DJ k := fun k ↦
      sgdIterJacobian_rmsError_succ_sq_le hObj hNoise hx₀ hθ hB_nn hB_anti hB_lp hB_sq
        (hη_pos k).le (hη_step k)
    have hbdd := isBoundedUnder_of_inexactSgdRecursion hμ (fun k ↦ (hη_pos k).le) hη_le_inv
      hη_anti hB_nn hB_anti hDJ_nn hrec
    have hlim_sq := limsup_sq_le_sq_inexactSgdBoundDelta hμ hη_pos hη_le_inv hη_anti hη_ns
      hB_nn hB_anti hDJ_nn hrec hη_lim hB_lim
    have hdelta := inexactSgdBoundDelta_le_two_sigma_add_three_div hμ hσ hηLim_nn hμηLim hBLim_nn
    have hdelta_sq : (inexactSgdBoundDelta μ σ ηLim BLim) ^ 2 ≤
        (4 * σ ^ 2 * ηLim / μ) * (1 + 3 * M * (1 + R) / μ) ^ 2 := by
      have hfactor : 2 * σ * Real.sqrt (ηLim / μ) + 3 * BLim / μ =
          2 * σ * Real.sqrt (ηLim / μ) * (1 + 3 * M * (1 + R) / μ) := by
        dsimp [BLim, c]; ring
      rw [hfactor] at hdelta
      have hsq := pow_le_pow_left₀ (inexactSgdBoundDelta_nonneg hμ hBLim_nn σ ηLim) hdelta 2
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hηLim_nn hμ.le)]
      ring
    rcases hbdd.1 with ⟨B₀, hB₀_nn, hB₀⟩
    refine ⟨⟨B₀ ^ 2, sq_nonneg B₀, fun k ↦ ?_⟩, ?_, ?_, ?_⟩
    · have hk := congrFun hDJ_sq k
      rw [← hk]
      exact pow_le_pow_left₀ (hDJ_nn k) (hB₀ k) 2
    · exact hDJ_sq ▸ hbdd.2.2.2.1
    · exact hDJ_sq ▸ hbdd.2.2.2.2
    · exact hDJ_sq ▸ hlim_sq.trans hdelta_sq

/-- Asymptotic `limsup` bound for the mean-squared Frobenius error of `sgdIterJacobian` for
general differentiable initializations `x₀` under positive, non-increasing, non-summable step
sizes with `η 0 ≤ μ / (4 * L ^ 2)` and `η k → ηLim`. -/
theorem mainResult_general_estimate_of_diff
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {ηLim : ℝ} (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (hη_ns : ¬ Summable η)
    (hη₀ : η 0 ≤ μ / (4 * L ^ 2)) (hη_lim : Tendsto η atTop (𝓝 ηLim)) :
    Filter.limsup
        (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) atTop ≤
      (4 * σ ^ 2 * ηLim / μ) *
        (1 + 3 * M *
          (1 + max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (L / μ + 1) ^ 2)) / μ) ^ 2 :=
  (mainResult_general_estimate_isBoundedUnder_of_diff hObj hNoise hx₀ hθ
    hη_pos hη_anti hη_ns hη₀ hη_lim).2.2.2

/-- Asymptotic `limsup` bound for the mean-squared Frobenius error of `sgdIterJacobian` when
`jacobianMatrix x₀ θ = 0` under positive, non-increasing, non-summable step sizes with
`η 0 ≤ μ / (4 * L ^ 2)` and `η k → ηLim`. -/
theorem mainResult_general_estimate
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hJx₀ : jacobianMatrix x₀ θ = 0) {ηLim : ℝ} (hη_pos : ∀ k, 0 < η k)
    (hη_anti : Antitone η) (hη_ns : ¬ Summable η) (hη₀ : η 0 ≤ μ / (4 * L ^ 2))
    (hη_lim : Tendsto η atTop (𝓝 ηLim)) :
    Filter.limsup
        (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) atTop ≤
      (4 * σ ^ 2 * ηLim / μ) *
        (1 + 3 * M * (1 + 2 * Real.sqrt m * (L / μ + 1) ^ 2) / μ) ^ 2 := by
  have h := mainResult_general_estimate_of_diff hObj hNoise hx₀ hθ hη_pos hη_anti hη_ns hη₀ hη_lim
  rwa [hJx₀, norm_zero, max_eq_right (by positivity)] at h

/-- Uniform boundedness and filter boundedness/coboundedness of the mean-squared Frobenius error
of `sgdIterJacobian` under positive, non-increasing, non-summable step sizes with
`η 0 ≤ μ / (4 * L ^ 2)`. -/
theorem mainResult_general_estimate_isBoundedUnder
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (hη_ns : ¬ Summable η)
    (hη₀ : η 0 ≤ μ / (4 * L ^ 2)) :
    (∃ B₀ ≥ 0, ∀ k,
        ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ ≤ B₀) ∧
      IsBoundedUnder (· ≤ ·) atTop
        (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) := by
  have hη_lim : Tendsto η atTop (𝓝 (⨅ k, η k)) :=
    tendsto_atTop_ciInf hη_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact (hη_pos k).le⟩
  have h := mainResult_general_estimate_isBoundedUnder_of_diff hObj hNoise hx₀ hθ
    hη_pos hη_anti hη_ns hη₀ hη_lim
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Convergence to zero of the mean-squared Frobenius error of `sgdIterJacobian` when `η k → 0`
under positive, non-increasing, non-summable step sizes with `η 0 ≤ μ / (4 * L ^ 2)`. -/
theorem mainResult_general_estimate_vanishing
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (hη_ns : ¬ Summable η)
    (hη₀ : η 0 ≤ μ / (4 * L ^ 2)) (hη_lim : Tendsto η atTop (𝓝 0)) :
    Tendsto
      (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      atTop (𝓝 0) := by
  have h := mainResult_general_estimate_isBoundedUnder_of_diff hObj hNoise hx₀ hθ
    hη_pos hη_anti hη_ns hη₀ hη_lim
  have hlim0 :
      Filter.limsup
        (fun k ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
        atTop ≤ 0 := by
    simpa using h.2.2.2
  exact tendsto_zero_of_nonneg_of_limsup_le_zero
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h.2.1 hlim0

/-! ### 2. Sublinear Rate -/

/-- Explicit all-index polynomial sublinear bound for the mean-squared Frobenius error of
`sgdIterJacobian` under the harmonic step-size schedule `η k = (1 / μ) * (2 / (k + 8 * (L / μ)²))`
and general differentiable initializations `x₀`. -/
theorem mainResult_sublinear_rate_explicit_of_diff
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hη_eq : ∀ k, η k = 1 / μ * (2 / ((k : ℝ) + 8 * (L / μ) ^ 2))) (k : ℕ) :
    ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ ≤
      (16 * (L / μ) ^ 2 * ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 +
          2 * (1 / μ) ^ 2 *
            (5 * (M ^ 2 *
              (1 + (‖jacobianMatrix x₀ θ‖ + 2 * Real.sqrt m * (L / μ + 1) ^ 2)) ^ 2 *
              (16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 36 * σ ^ 2 * (1 / μ) ^ 2)) +
              8 * σ ^ 2)) *
        (Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2)) := by
  have hμ := hObj.μ_pos
  have hL := hObj.L_pos
  have hσ := hNoise.σ_nonneg
  let R₀ : ℝ := ‖jacobianMatrix x₀ θ‖ + 2 * Real.sqrt m * (L / μ + 1) ^ 2
  have hR₀_nn : 0 ≤ R₀ := by positivity
  let C : ℝ :=
    16 * (L / μ) ^ 2 * ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 +
      2 * (1 / μ) ^ 2 *
        (5 * (M ^ 2 * (1 + R₀) ^ 2 *
          (16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 36 * σ ^ 2 * (1 / μ) ^ 2)) +
          8 * σ ^ 2)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity [hObj.M_nonneg]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [integral_jacobian_err_sq_eq_zero_of_zero_dim θ k]
    have hden : 0 < (k : ℝ) + 8 * (L / μ) ^ 2 := by positivity
    exact mul_nonneg hC_nn (div_nonneg (sq_nonneg _) hden.le)
  · have : Nonempty Ξ := nonempty_of_prob P
    have hμL : μ ≤ L := hObj.le_smooth hd ⟨θ, hθ⟩
    have hκ1 : 1 ≤ L / μ := hObj.one_le_condNum hd ⟨θ, hθ⟩
    have hη_harm : ∀ j, η j = harmonicStepSize μ L j := fun j ↦ by
      rw [hη_eq j, ← harmonicStepSize_eq_one_div_mul hμ.ne']
    have hη_pos : ∀ j, 0 < η j := fun j ↦ (hη_harm j).symm ▸ harmonicStepSize_pos hμ hL j
    have hη_le_L2 : ∀ j, η j ≤ μ / L ^ 2 := fun j ↦ by
      rw [hη_harm j]
      have h0 := (antitone_harmonicStepSize hμ.le hL (Nat.zero_le j)).trans
        (harmonicStepSize_zero μ L).le
      exact h0.trans (div_le_div_of_nonneg_left hμ.le (sq_pos_of_pos hL) (by nlinarith))
    have hη_step : ∀ j, 4 * L ^ 2 * η j ≤ μ := fun j ↦ by
      rw [hη_harm j]
      have h0 := (antitone_harmonicStepSize hμ.le hL (Nat.zero_le j)).trans
        (harmonicStepSize_zero μ L).le
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * L ^ 2)).mp h0]
    have hJ_bound : ∀ j ω, ‖sgdIterJacobian f x₀ η ξ j θ ω‖ ≤ R₀ := fun j ω ↦
      (norm_sgdIterJacobian_le hObj hx₀ η ξ (fun i ↦ (hη_pos i).le) hη_le_L2 hθ j ω).trans
        (max_le (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (norm_nonneg _)))
    let c : ℝ := M * (1 + R₀)
    let A : ℝ := c ^ 2 * (16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 4 * σ ^ 2 * (1 / μ) ^ 2)
    let B : ℝ := c ^ 2 * (32 * σ ^ 2 * (1 / μ) ^ 2)
    have hA0 : 0 ≤ A := by positivity [hObj.M_nonneg]
    have hB0 : 0 ≤ B := by positivity [hObj.M_nonneg]
    let Bseq : ℕ → ℝ := fun j ↦
      Real.sqrt ((A + B * Real.log ((j : ℝ) + 8 * (L / μ) ^ 2)) / ((j : ℝ) + 8 * (L / μ) ^ 2))
    have hB_nn : ∀ j, 0 ≤ Bseq j := fun j ↦ Real.sqrt_nonneg _
    have hB_anti : Antitone Bseq := antitone_sqrt_add_mul_log_div hκ1 hA0 hB0
    have hB_sq_eq : ∀ j, Bseq j ^ 2 =
        (A + B * Real.log ((j : ℝ) + 8 * (L / μ) ^ 2)) / ((j : ℝ) + 8 * (L / μ) ^ 2) := by
      intro j
      have hge1 : 1 ≤ (j : ℝ) + 8 * (L / μ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hlog_nn : 0 ≤ Real.log ((j : ℝ) + 8 * (L / μ) ^ 2) := Real.log_nonneg hge1
      exact Real.sq_sqrt (div_nonneg (add_nonneg hA0 (mul_nonneg hB0 hlog_nn)) (by linarith))
    have hB_lp : ∀ j, MeasureTheory.MemLp (derSgdError f P x₀ η ξ θ (j + 1)) 2 μΩ := fun j ↦
      memLp_two_derSgdError_succ hObj hNoise hx₀ hθ j (fun i _ ↦ (hη_pos i).le)
    have hB_sq : ∀ j, ∫ ω, ‖derSgdError f P x₀ η ξ θ (j + 1) ω‖ ^ 2 ∂μΩ ≤ Bseq j ^ 2 := fun j ↦ by
      have h1 := integral_norm_derSgdError_succ_sq_le_of_bound hObj hNoise hx₀ hθ (hJ_bound j)
      have hDx := sgdIter_sublinear_sq_le (x₀ := x₀) hObj hNoise hθ hη_harm j
      have hinvL : 4 * σ ^ 2 / L ^ 2 ≤ 4 * σ ^ 2 * (1 / μ) ^ 2 := by
        have hdiv : 4 * σ ^ 2 / L ^ 2 ≤ 4 * σ ^ 2 / μ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hμ)
            (pow_le_pow_left₀ hμ.le hμL 2)
        exact hdiv.trans_eq (by ring)
      have h32 : 32 * σ ^ 2 / μ ^ 2 = 32 * σ ^ 2 * (1 / μ) ^ 2 := by ring
      have hge1 : 1 ≤ (j : ℝ) + 8 * (L / μ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hlog_nn : 0 ≤ Real.log ((j : ℝ) + 8 * (L / μ) ^ 2) := Real.log_nonneg hge1
      have hden_pos : 0 < (j : ℝ) + 8 * (L / μ) ^ 2 := by linarith
      have hDx' :
          inexactSgdRmsError μΩ (fun n ω ↦ sgdIter f x₀ η ξ n θ ω) (optSol f P θ) j ^ 2 ≤
            ((16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 4 * σ ^ 2 * (1 / μ) ^ 2) +
                (32 * σ ^ 2 * (1 / μ) ^ 2) * Real.log ((j : ℝ) + 8 * (L / μ) ^ 2)) /
              ((j : ℝ) + 8 * (L / μ) ^ 2) := by
        refine hDx.trans (div_le_div_of_nonneg_right ?_ hden_pos.le)
        rw [h32]
        linarith
      have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg _
      have hmul :
          c ^ 2 * inexactSgdRmsError μΩ (fun n ω ↦ sgdIter f x₀ η ξ n θ ω) (optSol f P θ) j ^ 2 ≤
            Bseq j ^ 2 := by
        rw [hB_sq_eq j]
        exact (mul_le_mul_of_nonneg_left hDx' hc2_nn).trans_eq (by dsimp [A, B]; ring)
      exact h1.trans hmul
    let DJ : ℕ → ℝ := fun j ↦
      inexactSgdRmsError μΩ (fun n ω ↦ sgdIterJacobian f x₀ η ξ n θ ω) (optSolJacobian f P θ) j
    have hrec : ∀ j, DJ (j + 1) ^ 2 ≤ (1 - μ * harmonicStepSize μ L j) * DJ j ^ 2 +
        2 * harmonicStepSize μ L j ^ 2 * (Bseq j ^ 2 + 2 * σ ^ 2) +
        2 * harmonicStepSize μ L j * Bseq j * DJ j := fun j ↦ by
      have h1 := sgdIterJacobian_rmsError_succ_sq_le hObj hNoise hx₀ hθ
        hB_nn hB_anti hB_lp hB_sq (hη_pos j).le (hη_step j)
      rwa [hη_harm j] at h1
    have hconv := convergence_one_over_k_der_x_all hμ hμL hA0 hB0 hrec
      (fun j ↦ (hB_sq_eq j).le) k
    rw [inexactSgdRmsError_sq] at hconv
    have hDJ0 : DJ 0 ^ 2 = ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 :=
      integral_norm_sgdIterJacobian_zero_sub_sq θ
    have hC_eq :
        16 * (L / μ) ^ 2 * DJ 0 ^ 2 + 2 / μ ^ 2 * (5 * (B + A) + 8 * σ ^ 2) = C := by
      rw [hDJ0]
      dsimp [C, B, A, c]
      ring
    rwa [hC_eq] at hconv

/-- Explicit all-index polynomial sublinear bound for the mean-squared Frobenius error of
`sgdIterJacobian` when `jacobianMatrix x₀ θ = 0` under
`η k = (1 / μ) * (2 / (k + 8 * (L / μ)²))`. -/
theorem mainResult_sublinear_rate_explicit
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hJx₀ : jacobianMatrix x₀ θ = 0)
    (hη_eq : ∀ k, η k = 1 / μ * (2 / ((k : ℝ) + 8 * (L / μ) ^ 2))) (k : ℕ) :
    ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ ≤
      (16 * (L / μ) ^ 2 * ‖optSolJacobian f P θ‖ ^ 2 +
          2 * (1 / μ) ^ 2 *
            (5 * (M ^ 2 * (1 + 2 * Real.sqrt m * (L / μ + 1) ^ 2) ^ 2 *
              (16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 36 * σ ^ 2 * (1 / μ) ^ 2)) +
              8 * σ ^ 2)) *
        (Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2)) := by
  have h := mainResult_sublinear_rate_explicit_of_diff hObj hNoise hx₀ hθ hη_eq k
  simpa [hJx₀] using h

/-- Asymptotic big-$O$ sublinear convergence rate
`O(log(k + 8 * (L / μ)²)² / (k + 8 * (L / μ)²))` for `sgdIterJacobian` with general
differentiable initializations `x₀` under `η k = (1 / μ) * (2 / (k + 8 * (L / μ)²))`. -/
theorem mainResult_sublinear_rate_of_diff
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hη_eq : ∀ k, η k = 1 / μ * (2 / ((k : ℝ) + 8 * (L / μ) ^ 2))) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2)) := by
  have hμ := hObj.μ_pos
  have hL := hObj.L_pos
  let R₀ : ℝ := ‖jacobianMatrix x₀ θ‖ + 2 * Real.sqrt m * (L / μ + 1) ^ 2
  refine Asymptotics.IsBigO.of_bound
    (16 * (L / μ) ^ 2 * ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 +
      2 * (1 / μ) ^ 2 *
        (5 * (M ^ 2 * (1 + R₀) ^ 2 *
          (16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 36 * σ ^ 2 * (1 / μ) ^ 2)) +
          8 * σ ^ 2)) ?_
  filter_upwards with k
  have hden_pos : 0 < (k : ℝ) + 8 * (L / μ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le)]
  exact mainResult_sublinear_rate_explicit_of_diff hObj hNoise hx₀ hθ hη_eq k

/-- Asymptotic big-$O$ sublinear convergence rate
`O(log(k + 8 * (L / μ)²)² / (k + 8 * (L / μ)²))` for `sgdIterJacobian` when
`jacobianMatrix x₀ θ = 0` under `η k = (1 / μ) * (2 / (k + 8 * (L / μ)²))`. -/
theorem mainResult_sublinear_rate
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hJx₀ : jacobianMatrix x₀ θ = 0)
    (hη_eq : ∀ k, η k = 1 / μ * (2 / ((k : ℝ) + 8 * (L / μ) ^ 2))) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2)) := by
  have hμ := hObj.μ_pos
  have hL := hObj.L_pos
  refine Asymptotics.IsBigO.of_bound
    (16 * (L / μ) ^ 2 * ‖optSolJacobian f P θ‖ ^ 2 +
      2 * (1 / μ) ^ 2 *
        (5 * (M ^ 2 * (1 + 2 * Real.sqrt m * (L / μ + 1) ^ 2) ^ 2 *
          (16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 36 * σ ^ 2 * (1 / μ) ^ 2)) +
          8 * σ ^ 2)) ?_
  filter_upwards with k
  have hden_pos : 0 < (k : ℝ) + 8 * (L / μ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le)]
  exact mainResult_sublinear_rate_explicit hObj hNoise hx₀ hθ hJx₀ hη_eq k

/-- Wrapper of `mainResult_sublinear_rate_of_diff` formulated directly in terms of
`harmonicStepSize μ L`. -/
theorem mainResult_sublinear_rate_harmonic_of_diff
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hη_eq : ∀ k, η k = harmonicStepSize μ L k) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2)) :=
  mainResult_sublinear_rate_of_diff hObj hNoise hx₀ hθ fun k ↦ by
    rw [hη_eq k, harmonicStepSize_eq_one_div_mul hObj.μ_pos.ne']

/-- Wrapper of `mainResult_sublinear_rate` formulated directly in terms of
`harmonicStepSize μ L`. -/
theorem mainResult_sublinear_rate_harmonic
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hJx₀ : jacobianMatrix x₀ θ = 0) (hη_eq : ∀ k, η k = harmonicStepSize μ L k) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2)) :=
  mainResult_sublinear_rate hObj hNoise hx₀ hθ hJx₀ fun k ↦ by
    rw [hη_eq k, harmonicStepSize_eq_one_div_mul hObj.μ_pos.ne']

/-! ### 3. Interpolation Regime -/

/-- Explicit all-index linear convergence bound for the mean-squared Frobenius error of
`sgdIterJacobian` in the interpolation regime (`σ = 0`, `η k = μ / (4 * L ^ 2)`, `0 < d`) for
general differentiable initializations `x₀`. -/
theorem mainResult_interpolation_rate_explicit_of_diff (hd : 0 < d)
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ 0)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hη_eq : ∀ k, η k = μ / (4 * L ^ 2)) (k : ℕ) :
    ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ ≤
      (1 - 1 / (8 * (L / μ) ^ 2)) ^ k *
        (‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 +
          (k : ℝ) *
            ((M * (1 + max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (L / μ + 1) ^ 2))) ^ 2 *
              ‖x₀ θ - optSol f P θ‖ ^ 2) /
            (1 - 1 / (8 * (L / μ) ^ 2)) *
            (2 * (μ / (4 * L ^ 2)) ^ 2 + 2 * ((μ / (4 * L ^ 2)) / μ))) := by
  have hμ := hObj.μ_pos
  have hL := hObj.L_pos
  have : Nonempty Ξ := nonempty_of_prob P
  have hμL : μ ≤ L := hObj.le_smooth hd ⟨θ, hθ⟩
  have hκ1 : 1 ≤ L / μ := hObj.one_le_condNum hd ⟨θ, hθ⟩
  let ηConst : ℝ := μ / (4 * L ^ 2)
  have hη_pos : 0 < ηConst := by dsimp [ηConst]; positivity
  have hη_lt : ηConst < 1 / (2 * μ) := by
    dsimp [ηConst]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hμ, hL]
  have hη_step : 4 * L ^ 2 * ηConst ≤ μ := by
    dsimp [ηConst]
    have hL0 : L ≠ 0 := hL.ne'
    field_simp; rfl
  have hη_le_L2 : ∀ j, η j ≤ μ / L ^ 2 := fun j ↦ by
    rw [hη_eq j]
    exact div_le_div_of_nonneg_left hμ.le (sq_pos_of_pos hL) (by nlinarith)
  have hbase_eq : 1 - μ * ηConst / 2 = 1 - 1 / (8 * (L / μ) ^ 2) := by
    dsimp [ηConst]
    have hμ0 : μ ≠ 0 := hμ.ne'
    have hL0 : L ≠ 0 := hL.ne'
    field_simp; ring
  have hρ_pos : 0 < 1 - 1 / (8 * (L / μ) ^ 2) := by
    have h8 : (8 : ℝ) ≤ 8 * (L / μ) ^ 2 := by nlinarith
    have hdiv : 1 / (8 * (L / μ) ^ 2) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) h8
    linarith
  have hρ_le_one : 1 - 1 / (8 * (L / μ) ^ 2) ≤ 1 := by
    have hdiv : 0 ≤ 1 / (8 * (L / μ) ^ 2) := by positivity
    linarith
  have hρ_nn : 0 ≤ 1 - μ * ηConst / 2 := hbase_eq ▸ hρ_pos.le
  let R : ℝ := max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (L / μ + 1) ^ 2)
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
  have hJ_bound : ∀ j ω, ‖sgdIterJacobian f x₀ η ξ j θ ω‖ ≤ R := fun j ω ↦
    norm_sgdIterJacobian_le hObj hx₀ η ξ (fun i ↦ by rw [hη_eq i]; exact hη_pos.le)
      hη_le_L2 hθ j ω
  let A : ℝ := (M * (1 + R)) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2
  have hA_nn : 0 ≤ A := by positivity
  let Bseq : ℕ → ℝ := fun j ↦ Real.sqrt (A * (1 - 1 / (8 * (L / μ) ^ 2)) ^ j)
  have hB_nn : ∀ j, 0 ≤ Bseq j := fun j ↦ Real.sqrt_nonneg _
  have hB_anti : Antitone Bseq := fun i j hij ↦
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ_pos.le hρ_le_one hij) hA_nn)
  have hB_sq_eq : ∀ j, Bseq j ^ 2 = A * (1 - 1 / (8 * (L / μ) ^ 2)) ^ j := fun j ↦
    Real.sq_sqrt (mul_nonneg hA_nn (pow_nonneg hρ_pos.le j))
  have hB_lp : ∀ j, MeasureTheory.MemLp (derSgdError f P x₀ η ξ θ (j + 1)) 2 μΩ := fun j ↦
    memLp_two_derSgdError_succ hObj hNoise hx₀ hθ j (fun i _ ↦ by rw [hη_eq i]; exact hη_pos.le)
  have hB_sq : ∀ j, ∫ ω, ‖derSgdError f P x₀ η ξ θ (j + 1) ω‖ ^ 2 ∂μΩ ≤ Bseq j ^ 2 := fun j ↦ by
    have h1 := integral_norm_derSgdError_succ_sq_le_of_bound hObj hNoise hx₀ hθ (hJ_bound j)
    have hDx := sgdIter_interpolation_sq_le (x₀ := x₀) hObj hNoise hθ hη_pos.le hη_step
      hη_eq hρ_nn j
    rw [hbase_eq] at hDx
    have hmul : (M * (1 + R)) ^ 2 *
          inexactSgdRmsError μΩ (fun n ω ↦ sgdIter f x₀ η ξ n θ ω) (optSol f P θ) j ^ 2 ≤
        Bseq j ^ 2 := by
      rw [hB_sq_eq j]
      exact (mul_le_mul_of_nonneg_left hDx (sq_nonneg (M * (1 + R)))).trans_eq (by dsimp [A]; ring)
    exact h1.trans hmul
  let DJ : ℕ → ℝ := fun j ↦
    inexactSgdRmsError μΩ (fun n ω ↦ sgdIterJacobian f x₀ η ξ n θ ω) (optSolJacobian f P θ) j
  have hrec : ∀ j, DJ (j + 1) ^ 2 ≤ (1 - μ * ηConst) * DJ j ^ 2 +
      2 * ηConst ^ 2 * Bseq j ^ 2 + 2 * ηConst * Bseq j * DJ j := fun j ↦ by
    have hη_nn_j : 0 ≤ η j := by rw [hη_eq j]; exact hη_pos.le
    have hη_step_j : 4 * L ^ 2 * η j ≤ μ := by rw [hη_eq j]; exact hη_step
    have h1 := sgdIterJacobian_rmsError_succ_sq_le hObj hNoise hx₀ hθ
      hB_nn hB_anti hB_lp hB_sq hη_nn_j hη_step_j
    rw [hη_eq j] at h1
    exact h1.trans_eq (by ring)
  have hconv := convergence_linear_der_x hμ hη_pos hη_lt hrec
    (fun j ↦ by rw [hbase_eq, hB_sq_eq j]) k
  rw [inexactSgdRmsError_sq, hbase_eq] at hconv
  have hDJ0 : DJ 0 ^ 2 = ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 :=
    integral_norm_sgdIterJacobian_zero_sub_sq θ
  dsimp [ηConst] at hconv
  rwa [hDJ0] at hconv

/-- Explicit all-index linear convergence bound for the mean-squared Frobenius error of
`sgdIterJacobian` in the interpolation regime (`σ = 0`, `η k = μ / (4 * L ^ 2)`, `0 < d`) when
`jacobianMatrix x₀ θ = 0`. -/
theorem mainResult_interpolation_rate_explicit (hd : 0 < d)
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ 0)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hJx₀ : jacobianMatrix x₀ θ = 0) (hη_eq : ∀ k, η k = μ / (4 * L ^ 2)) (k : ℕ) :
    ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ ≤
      (1 - 1 / (8 * (L / μ) ^ 2)) ^ k *
        (‖optSolJacobian f P θ‖ ^ 2 +
          (k : ℝ) *
            ((M * (1 + 2 * Real.sqrt m * (L / μ + 1) ^ 2)) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2) /
            (1 - 1 / (8 * (L / μ) ^ 2)) *
            (2 * (μ / (4 * L ^ 2)) ^ 2 + 2 * ((μ / (4 * L ^ 2)) / μ))) := by
  have h := mainResult_interpolation_rate_explicit_of_diff hd hObj hNoise hx₀ hθ hη_eq k
  rwa [hJx₀, norm_zero, max_eq_right (by positivity), zero_sub, norm_neg] at h

/-- Asymptotic big-$O$ linear convergence rate `O(k * (1 - 1 / (8 * (L / μ)²))^k)` for
`sgdIterJacobian` in the interpolation regime (`σ = 0`, `η k = μ / (4 * L ^ 2)`) for general
differentiable initializations `x₀`. -/
theorem mainResult_interpolation_rate_of_diff
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ 0)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hη_eq : ∀ k, η k = μ / (4 * L ^ 2)) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ (k : ℝ) * (1 - 1 / (8 * (L / μ) ^ 2)) ^ k) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards with k
    rw [integral_jacobian_err_sq_eq_zero_of_zero_dim θ k, norm_zero, zero_mul]
  · have hμ := hObj.μ_pos
    have hL := hObj.L_pos
    have : Nonempty Ξ := nonempty_of_prob P
    have hμL : μ ≤ L := hObj.le_smooth hd ⟨θ, hθ⟩
    have hκ1 : 1 ≤ L / μ := hObj.one_le_condNum hd ⟨θ, hθ⟩
    have hρ_pos : 0 < 1 - 1 / (8 * (L / μ) ^ 2) := by
      have h8 : (8 : ℝ) ≤ 8 * (L / μ) ^ 2 := by nlinarith
      linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num) h8]
    let R : ℝ := max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (L / μ + 1) ^ 2)
    let A : ℝ := (M * (1 + R)) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2
    let C : ℝ := ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 +
      A / (1 - 1 / (8 * (L / μ) ^ 2)) *
        (2 * (μ / (4 * L ^ 2)) ^ 2 + 2 * ((μ / (4 * L ^ 2)) / μ))
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hpow_nn : 0 ≤ (1 - 1 / (8 * (L / μ) ^ 2)) ^ k := pow_nonneg hρ_pos.le k
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hk1) hpow_nn)]
    have hexp := mainResult_interpolation_rate_explicit_of_diff hd hObj hNoise hx₀ hθ hη_eq k
    have h0_le : ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 ≤
        (k : ℝ) * ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hk1
    calc
      ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ
          ≤ (1 - 1 / (8 * (L / μ) ^ 2)) ^ k *
              (‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 +
                (k : ℝ) * A / (1 - 1 / (8 * (L / μ) ^ 2)) *
                  (2 * (μ / (4 * L ^ 2)) ^ 2 + 2 * ((μ / (4 * L ^ 2)) / μ))) := hexp
      _ ≤ (1 - 1 / (8 * (L / μ) ^ 2)) ^ k *
              ((k : ℝ) * ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 +
                (k : ℝ) * A / (1 - 1 / (8 * (L / μ) ^ 2)) *
                  (2 * (μ / (4 * L ^ 2)) ^ 2 + 2 * ((μ / (4 * L ^ 2)) / μ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hpow_nn
      _ = C * ((k : ℝ) * (1 - 1 / (8 * (L / μ) ^ 2)) ^ k) := by dsimp [C]; ring

/-- Asymptotic big-$O$ linear convergence rate `O(k * (1 - 1 / (8 * (L / μ)²))^k)` for
`sgdIterJacobian` in the interpolation regime (`σ = 0`, `η k = μ / (4 * L ^ 2)`) when
`jacobianMatrix x₀ θ = 0`. -/
theorem mainResult_interpolation_rate
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ 0)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hJx₀ : jacobianMatrix x₀ θ = 0) (hη_eq : ∀ k, η k = μ / (4 * L ^ 2)) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ (k : ℝ) * (1 - 1 / (8 * (L / μ) ^ 2)) ^ k) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards with k
    rw [integral_jacobian_err_sq_eq_zero_of_zero_dim θ k, norm_zero, zero_mul]
  · have hμ := hObj.μ_pos
    have hL := hObj.L_pos
    have : Nonempty Ξ := nonempty_of_prob P
    have hμL : μ ≤ L := hObj.le_smooth hd ⟨θ, hθ⟩
    have hκ1 : 1 ≤ L / μ := hObj.one_le_condNum hd ⟨θ, hθ⟩
    have hρ_pos : 0 < 1 - 1 / (8 * (L / μ) ^ 2) := by
      have h8 : (8 : ℝ) ≤ 8 * (L / μ) ^ 2 := by nlinarith
      linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num) h8]
    let A : ℝ := (M * (1 + 2 * Real.sqrt m * (L / μ + 1) ^ 2)) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2
    let C : ℝ := ‖optSolJacobian f P θ‖ ^ 2 +
      A / (1 - 1 / (8 * (L / μ) ^ 2)) *
        (2 * (μ / (4 * L ^ 2)) ^ 2 + 2 * ((μ / (4 * L ^ 2)) / μ))
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hpow_nn : 0 ≤ (1 - 1 / (8 * (L / μ) ^ 2)) ^ k := pow_nonneg hρ_pos.le k
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hk1) hpow_nn)]
    have hexp := mainResult_interpolation_rate_explicit hd hObj hNoise hx₀ hθ hJx₀ hη_eq k
    have h0_le : ‖optSolJacobian f P θ‖ ^ 2 ≤ (k : ℝ) * ‖optSolJacobian f P θ‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hk1
    calc
      ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ
          ≤ (1 - 1 / (8 * (L / μ) ^ 2)) ^ k *
              (‖optSolJacobian f P θ‖ ^ 2 +
                (k : ℝ) * A / (1 - 1 / (8 * (L / μ) ^ 2)) *
                  (2 * (μ / (4 * L ^ 2)) ^ 2 + 2 * ((μ / (4 * L ^ 2)) / μ))) := hexp
      _ ≤ (1 - 1 / (8 * (L / μ) ^ 2)) ^ k *
              ((k : ℝ) * ‖optSolJacobian f P θ‖ ^ 2 +
                (k : ℝ) * A / (1 - 1 / (8 * (L / μ) ^ 2)) *
                  (2 * (μ / (4 * L ^ 2)) ^ 2 + 2 * ((μ / (4 * L ^ 2)) / μ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hpow_nn
      _ = C * ((k : ℝ) * (1 - 1 / (8 * (L / μ) ^ 2)) ^ k) := by dsimp [C]; ring

end MainResult

end Papers.arxiv_2405_15894
