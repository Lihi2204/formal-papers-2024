module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.Algorithms
public import Papers.arxiv_2410_18774.Assumptions

/-!
# Deterministic Primal, Consensus, and Dual Drift Bounds for `FSPDA-STORM`

This module formalizes the deterministic one-step primal-dual decompositions, iterate-step bound,
global objective descent lemma, consensus contraction recurrence, primal-dual cross inner-product
bound, and dual gradient-tracking error recurrence for `FSPDA-STORM` on
`EuclideanSpace ℝ (Fin n × Fin d)` under standard Lean axioms.

## Main declarations

- **Step decompositions and iterate-step bound**: `fspdaStorm_primal_step_decomp`,
  `dualTrackVec_fspdaStorm_decomp`, `fspdaStorm_x_diff_sq_le`.
- **Primal objective descent and consensus contraction**: `fspdaStorm_descent`,
  `fspdaStorm_consensus`, `fspdaStorm_consensus_tight`.
- **Primal-dual cross inner-product and dual tracking error**: `fspdaStorm_xv_inner`,
  `fspdaStorm_v_err`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`), Appendix D:
- Primal-dual step decompositions (`\label{eq:v_storm_update_decomp}`, lines 2035–2036):
  `dualTrackVec_fspdaStorm_decomp`,
  `fspdaStorm_primal_step_decomp`.
- Auxiliary iterate-step bound (`\label{aux_lem:x_diff}`, lines 2176–2196):
  `fspdaStorm_x_diff_sq_le`.
- Primal objective descent (`\label{lemma:descent_storm}`,
  lines 1816–1821 and 1941–1951): `fspdaStorm_descent`.
- Consensus error recurrence (`\label{lem:consensus_storm}`, lines 1856–1862 and 2008–2029):
  `fspdaStorm_consensus`, `fspdaStorm_consensus_tight`.
- Primal-dual cross inner-product bound (`\label{lem:xv_inner_storm}`, lines 1866–1874 and
  2032–2052): `fspdaStorm_xv_inner`.
- Dual gradient-tracking error recurrence (`\label{lem:v_err_storm}`, lines 1878–1885 and
  2055–2073): `fspdaStorm_v_err`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators

namespace Papers.arxiv_2410_18774

/-! ### 1. Step Decompositions and Auxiliary Iterate-Step Bound -/

private theorem norm_add_sq_le_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

private theorem norm_add_four_sq_le {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u₁ u₂ u₃ u₄ : H) :
    ‖u₁ + u₂ + u₃ + u₄‖ ^ 2 ≤
      4 * ‖u₁‖ ^ 2 + 4 * ‖u₂‖ ^ 2 + 4 * ‖u₃‖ ^ 2 + 4 * ‖u₄‖ ^ 2 := by
  rw [show u₁ + u₂ + u₃ + u₄ = (u₁ + u₂) + (u₃ + u₄) by abel]
  linarith [norm_add_sq_le_two (u₁ + u₂) (u₃ + u₄), norm_add_sq_le_two u₁ u₂,
    norm_add_sq_le_two u₃ u₄]

private theorem norm_stackedGrad_diff_sq_le {n d : ℕ} {L f_star : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖stackedGrad gradf x - stackedGrad gradf y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
  rw [norm_sq_eq_sum_agentBlock, norm_sq_eq_sum_agentBlock, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [agentBlock_sub, agentBlock_stackedGrad, agentBlock_stackedGrad, agentBlock_sub]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((hsmooth.1 i).lipschitz (agentBlock x i) (agentBlock y i)) 2).trans_eq (mul_pow L _ 2)

private theorem norm_stackedGrad_oneTensor_step_sq_le {E : Type*} {n d : ℕ} {L f_star α : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf) (s : FspdaStormState E n d) :
    ‖stackedGrad gradf (oneTensor n (netAvg (s.x - α • s.mx))) -
      stackedGrad gradf (oneTensor n (netAvg s.x))‖ ^ 2 ≤
      α ^ 2 * L ^ 2 * (n : ℝ) * ‖netAvgMom s.mx‖ ^ 2 := by
  refine (norm_stackedGrad_diff_sq_le hsmooth _ _).trans_eq ?_
  have hdiff : oneTensor n (netAvg (s.x - α • s.mx)) - oneTensor n (netAvg s.x) =
      -(α • oneTensor n (netAvgMom s.mx)) := by
    ext ⟨i, k⟩
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, oneTensor_apply, netAvg_sub,
      netAvg_smul, netAvgMom_def, smul_eq_mul]
    ring
  rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_oneTensor]; ring

/-- Expected-gossip decomposition of the deterministic `FSPDA-STORM` primal step
$\mathbf{x} - \alpha \mathbf{m}_x = (\mathbf{I} - \gamma \mathbf{A}^\top \mathbf{R}\mathbf{A})
\mathbf{x} - \eta \mathbf{v} - \alpha(\nabla\mathbf{f}(\mathbf{x}) -
\nabla\mathbf{f}(\mathbf{1}_\otimes \bar{\mathbf{x}})) - \alpha(\mathbf{m}_x -
\nabla_{\mathbf{x}}\mathcal{L}(\mathbf{x},\bm{\lambda}))$. -/
theorem fspdaStorm_primal_step_decomp {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {α η : ℝ} (hα : α ≠ 0) (hη : η ≠ 0) (γ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (s : FspdaStormState E n d) :
    s.x - α • s.mx =
      (1 - γ • (Aᵀ * R * A)).toEuclideanLin s.x -
        η • dualTrackVec α η gradf A s.x s.lam -
        α • (stackedGrad gradf s.x - stackedGrad gradf (oneTensor n (netAvg s.x))) -
        α • (s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam) := by
  have hdual : η • dualTrackVec α η gradf A s.x s.lam =
      η • Aᵀ.toEuclideanLin s.lam + α • stackedGrad gradf (oneTensor n (netAvg s.x)) := by
    rw [dualTrackVec_def, smul_add, smul_smul, mul_div_cancel₀ _ hη]
  rw [map_sub, show (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).toEuclideanLin =
      LinearMap.id from Matrix.toLpLin_one 2,
    map_smul, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, hdual, smul_sub,
    smul_sub, smul_lagPrimalGrad hα]
  abel

/-- One-step decomposition of the dual gradient-tracking vector `dualTrackVec` along a
`FSPDA-STORM` transition. -/
theorem dualTrackVec_fspdaStorm_decomp {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (α β η : ℝ) (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (s : FspdaStormState E n d) :
    dualTrackVec α η gradf A (s.x - α • s.mx) (s.lam + β • s.mlam) =
      dualTrackVec α η gradf A s.x s.lam +
        β • (Aᵀ * R * A).toEuclideanLin s.x +
        β • (Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x) +
        (α / η) • (stackedGrad gradf (oneTensor n (netAvg (s.x - α • s.mx))) -
          stackedGrad gradf (oneTensor n (netAvg s.x))) := by
  rw [dualTrackVec_def, dualTrackVec_def, map_add, map_smul, smul_sub, smul_sub]
  abel

/-- Squared norm bound on the one-step `FSPDA-STORM` primal iterate difference
$\|\mathbf{x}^{t+1} - \mathbf{x}^t\|^2$ in terms of the primal momentum error, global gradient,
dual gradient-tracking error, and consensus error. -/
theorem fspdaStorm_x_diff_sq_le {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max α η γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (hn : 0 < n) (hα : α ≠ 0) (hη : η ≠ 0) (s : FspdaStormState E n d) :
    ‖(s.x - α • s.mx) - s.x‖ ^ 2 ≤
      2 * α ^ 2 * ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 +
        8 * α ^ 2 * (n : ℝ) * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
        8 * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
          (dualTrackVec α η gradf A s.x s.lam) +
        (8 * α ^ 2 * L ^ 2 + 8 * γ ^ 2 * ρ_max ^ 2) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x := by
  let K := consensusMat n d
  let e_mx := s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam
  let w₁ := α • oneTensor n (globalGrad gradf (netAvg s.x))
  let w₂ := η • K.toEuclideanLin (dualTrackVec α η gradf A s.x s.lam)
  let w₃ := α • (stackedGrad gradf s.x - stackedGrad gradf (oneTensor n (netAvg s.x)))
  let w₄ := γ • (Aᵀ * R * A).toEuclideanLin s.x
  have hdiff : (s.x - α • s.mx) - s.x = -(α • e_mx + (w₁ + w₂ + w₃ + w₄)) := by
    have hw₂ : w₂ = η • Aᵀ.toEuclideanLin s.lam -
        α • (oneTensor n (globalGrad gradf (netAvg s.x)) -
          stackedGrad gradf (oneTensor n (netAvg s.x))) := by
      dsimp only [w₂, K]
      rw [toEuclideanLin_consensusMat_dualTrackVec hn α η gradf
        (hspec.netAvg_toEuclideanLin_transpose s.lam) s.x,
        smul_sub, smul_smul, mul_div_cancel₀ _ hη]
    dsimp only [e_mx, w₁, w₃, w₄]
    rw [hw₂, smul_sub, smul_lagPrimalGrad hα, smul_sub, smul_sub]; abel
  have h1 : ‖(s.x - α • s.mx) - s.x‖ ^ 2 ≤
      2 * ‖α • e_mx‖ ^ 2 + 2 * ‖w₁ + w₂ + w₃ + w₄‖ ^ 2 := by
    rw [hdiff, norm_neg]; exact norm_add_sq_le_two _ _
  have h2 := norm_add_four_sq_le w₁ w₂ w₃ w₄
  have hw₁_sq : ‖w₁‖ ^ 2 = α ^ 2 * ((n : ℝ) * ‖globalGrad gradf (netAvg s.x)‖ ^ 2) := by
    dsimp only [w₁]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_oneTensor]
  have hw₂_sq : ‖w₂‖ ^ 2 =
      η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
        (dualTrackVec α η gradf A s.x s.lam) := by
    dsimp only [w₂, K]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_toEuclideanLin_consensusMat]
  have hw₃_sq : ‖w₃‖ ^ 2 ≤
      α ^ 2 * (L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) := by
    dsimp only [w₃, K]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (hsmooth.norm_stackedGrad_sub_oneTensor_sq_le hn s.x)
      (sq_nonneg α)
  have hw₄_sq : ‖w₄‖ ^ 2 ≤
      γ ^ 2 * (ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) := by
    dsimp only [w₄, K]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (hspec.norm_toEuclideanLin_lap_sq_le s.x) (sq_nonneg γ)
  have hemx_sq : ‖α • e_mx‖ ^ 2 = α ^ 2 * ‖e_mx‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  dsimp only [K] at hw₂_sq hw₃_sq hw₄_sq
  linarith

/-! ### 2. Primal Objective Descent and Consensus Contraction -/

/-- One-step `FSPDA-STORM` descent inequality on the global objective evaluated at the network
average $\bar{\mathbf{x}}^{t+1} = \bar{\mathbf{x}}^t - \alpha \overline{\mathbf{m}}_x^t$. -/
theorem fspdaStorm_descent {E : Type*} {n d : ℕ} {L f_star α : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf) (hn : 0 < n)
    (hα0 : 0 ≤ α) (hαL : 2 * L * α ≤ 1) (s : FspdaStormState E n d) :
    globalObj f (netAvg (s.x - α • s.mx)) ≤
      globalObj f (netAvg s.x) - (α / 4) * ‖netAvgMom s.mx‖ ^ 2 -
        (α / 2) * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
        (α * L ^ 2 / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
        α * ‖netAvgMom s.mx - netAvg (stackedGrad gradf s.x)‖ ^ 2 := by
  let xbar := netAvg s.x
  let mbar := netAvgMom s.mx
  let gbar := globalGrad gradf xbar
  have hstep : netAvg (s.x - α • s.mx) = xbar - α • mbar := by
    dsimp only [xbar, mbar]; rw [netAvg_sub, netAvg_smul, netAvgMom_def]
  have hlip := (hsmooth.hasLipschitzGrad_globalObj hn).apply_le_add_inner_add_div_norm_sq
    xbar (xbar - α • mbar)
  rw [show (xbar - α • mbar) - xbar = -(α • mbar) by abel, inner_neg_right, inner_smul_right,
    norm_neg, norm_smul, Real.norm_of_nonneg hα0, mul_pow] at hlip
  have hpol : 2 * inner ℝ gbar mbar = ‖gbar‖ ^ 2 + ‖mbar‖ ^ 2 - ‖mbar - gbar‖ ^ 2 := by
    linarith [norm_sub_sq_real mbar gbar, real_inner_comm gbar mbar]
  have hsplit : ‖mbar - gbar‖ ^ 2 ≤
      2 * ‖mbar - netAvg (stackedGrad gradf s.x)‖ ^ 2 +
        2 * ‖netAvg (stackedGrad gradf s.x) - gbar‖ ^ 2 := by
    rw [show mbar - gbar =
      (mbar - netAvg (stackedGrad gradf s.x)) + (netAvg (stackedGrad gradf s.x) - gbar) by abel]
    exact norm_add_sq_le_two _ _
  have hα_quad : (L / 2) * (α ^ 2 * ‖mbar‖ ^ 2) - (α / 2) * ‖mbar‖ ^ 2 ≤
      -(α / 4) * ‖mbar‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (by linarith : 2 * L * α - 2 ≤ -1)
      (mul_nonneg (by positivity : 0 ≤ α / 4) (sq_nonneg ‖mbar‖))
    linarith
  rw [hstep]
  have hmul_split := mul_le_mul_of_nonneg_left hsplit (by positivity : 0 ≤ α / 2)
  have hmul_cons : α * ‖netAvg (stackedGrad gradf s.x) - globalGrad gradf (netAvg s.x)‖ ^ 2 ≤
      (α * L ^ 2 / (n : ℝ)) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x :=
    (mul_le_mul_of_nonneg_left (hsmooth.norm_netAvg_stackedGrad_sub_globalGrad_sq_le hn s.x)
      hα0).trans_eq (by ring)
  have hmul_pol := congrArg ((α / 2) * ·) hpol
  dsimp only [xbar, mbar, gbar] at hlip hmul_pol hmul_split hα_quad ⊢
  linarith

private theorem consensus_scalar_bounds {r L α : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hL0 : 0 ≤ L) (hα0 : 0 ≤ α)
    (hα_step : Real.sqrt 32 * L * α ≤ r * Real.sqrt (1 - r)) :
    let z₁ := (r / 2) / (1 - r)
    let z₂ := (r / 4) / (1 - r / 2)
    0 < z₁ ∧ 0 < z₂ ∧
      (1 + z₁) * (1 + z₂) = (1 - r / 4) / (1 - r) ∧
      (1 + z₁) * (1 + z₂) ≤ 1 / ((1 - r) * (1 - r / 2)) ∧
      1 + z₁⁻¹ ≤ 2 / r ∧
      (1 + z₁) * (1 + z₂) * (1 - r) + (1 + z₁) * (1 + z₂⁻¹) * (α ^ 2 * L ^ 2) ≤ 1 - r / 8 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2 : 0 < 1 - r / 2 := by linarith
  have h2r : 2 - r ≠ 0 := by linarith
  dsimp only
  have hz₁ : 0 < (r / 2) / (1 - r) := by positivity
  have hz₂ : 0 < (r / 4) / (1 - r / 2) := by positivity
  have hprod : (1 + (r / 2) / (1 - r)) * (1 + (r / 4) / (1 - r / 2)) =
      (1 - r / 4) / (1 - r) := by field_simp [h1r.ne', h1r2.ne', h2r]; ring
  have hprod_le : (1 + (r / 2) / (1 - r)) * (1 + (r / 4) / (1 - r / 2)) ≤
      1 / ((1 - r) * (1 - r / 2)) := by
    rw [hprod, show 1 / ((1 - r) * (1 - r / 2)) = (1 / (1 - r / 2)) / (1 - r) by
      rw [div_div, mul_comm]]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ h1r2).mpr (by nlinarith)) h1r.le
  have hz₁_inv : 1 + ((r / 2) / (1 - r))⁻¹ ≤ 2 / r := by
    have heq : 1 + ((r / 2) / (1 - r))⁻¹ = 2 / r - 1 := by field_simp [hr0.ne', h1r.ne']; ring
    linarith
  have hsq_step : 32 * (α ^ 2 * L ^ 2) ≤ r ^ 2 * (1 - r) := by
    have h1 := pow_le_pow_left₀ (by positivity) hα_step 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt h1r.le] at h1
    linarith
  have hquad : (1 + (r / 2) / (1 - r)) * (1 + (r / 4) / (1 - r / 2)) * (1 - r) +
      (1 + (r / 2) / (1 - r)) * (1 + ((r / 4) / (1 - r / 2))⁻¹) * (α ^ 2 * L ^ 2) ≤
      1 - r / 8 := by
    have hfirst : (1 + (r / 2) / (1 - r)) * (1 + (r / 4) / (1 - r / 2)) * (1 - r) =
        1 - r / 4 := by rw [hprod, div_mul_cancel₀ _ h1r.ne']
    have hsec_coeff : (1 + (r / 2) / (1 - r)) * (1 + ((r / 4) / (1 - r / 2))⁻¹) ≤
        4 / (r * (1 - r)) := by
      have heq : (1 + (r / 2) / (1 - r)) * (1 + ((r / 4) / (1 - r / 2))⁻¹) =
          4 * (1 - r / 2) * (1 - r / 4) / (r * (1 - r)) := by
        field_simp [hr0.ne', h1r.ne', h1r2.ne', h2r]; ring
      rw [heq]; exact div_le_div_of_nonneg_right (by nlinarith) (mul_pos hr0 h1r).le
    have hsec : (1 + (r / 2) / (1 - r)) * (1 + ((r / 4) / (1 - r / 2))⁻¹) * (α ^ 2 * L ^ 2) ≤
        r / 8 := by
      refine (mul_le_mul_of_nonneg_right hsec_coeff (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hr0 h1r) (by norm_num)]; linarith
    linarith
  exact ⟨hz₁, hz₂, hprod, hprod_le, hz₁_inv, hquad⟩

private theorem consensus_scalar_bounds_tight {r L α : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hL0 : 0 ≤ L) (hα0 : 0 ≤ α)
    (hα_step : Real.sqrt 32 * L * α ≤ r * Real.sqrt (1 - r)) :
    let z₁ := (r / 4) / (1 - r / 2)
    let z₂ := (r / 2) / (1 - r)
    0 < z₁ ∧ 0 < z₂ ∧
      (1 + z₁) * (1 + z₂) = (1 - r / 4) / (1 - r) ∧
      (1 + z₁) * (1 + z₂) ≤ 1 / ((1 - r) * (1 - r / 2)) ∧
      1 + z₁⁻¹ ≤ 4 / r ∧
      (1 + z₁) * (1 + z₂) * (1 - r) + (1 + z₁) * (1 + z₂⁻¹) * (α ^ 2 * L ^ 2) ≤
        1 - 3 * r / 16 := by
  obtain ⟨hz₂, hz₁, hprod0, hprod_le0, _, _⟩ := consensus_scalar_bounds hr0 hr1 hL0 hα0 hα_step
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2 : 0 < 1 - r / 2 := by linarith
  have h2r : 2 - r ≠ 0 := by linarith
  dsimp only at hz₁ hz₂ hprod0 hprod_le0 ⊢
  have hprod : (1 + (r / 4) / (1 - r / 2)) * (1 + (r / 2) / (1 - r)) = (1 - r / 4) / (1 - r) :=
    (mul_comm _ _).trans hprod0
  have hz₁_inv : 1 + ((r / 4) / (1 - r / 2))⁻¹ ≤ 4 / r := by
    have heq : 1 + ((r / 4) / (1 - r / 2))⁻¹ = 4 / r - 1 := by field_simp [hr0.ne', h1r2.ne']; ring
    linarith
  have hsq_step : 32 * (α ^ 2 * L ^ 2) ≤ r ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hα_step 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt h1r.le] at h1
    nlinarith [sq_nonneg r]
  have hquad : (1 + (r / 4) / (1 - r / 2)) * (1 + (r / 2) / (1 - r)) * (1 - r) +
      (1 + (r / 4) / (1 - r / 2)) * (1 + ((r / 2) / (1 - r))⁻¹) * (α ^ 2 * L ^ 2) ≤
      1 - 3 * r / 16 := by
    have hfirst : (1 + (r / 4) / (1 - r / 2)) * (1 + (r / 2) / (1 - r)) * (1 - r) = 1 - r / 4 := by
      rw [hprod, div_mul_cancel₀ _ h1r.ne']
    have hsec_coeff : (1 + (r / 4) / (1 - r / 2)) * (1 + ((r / 2) / (1 - r))⁻¹) ≤ 2 / r := by
      have heq : (1 + (r / 4) / (1 - r / 2)) * (1 + ((r / 2) / (1 - r))⁻¹) =
          2 * (1 - r / 4) / r := by field_simp [hr0.ne', h1r.ne', h1r2.ne', h2r]; ring
      rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hr0.le
    have hsec : (1 + (r / 4) / (1 - r / 2)) * (1 + ((r / 2) / (1 - r))⁻¹) * (α ^ 2 * L ^ 2) ≤
        r / 16 := (mul_le_mul_of_nonneg_right hsec_coeff (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_div_iff₀ hr0 (by norm_num)]; linarith)
    linarith
  exact ⟨hz₁, hz₂, hprod, (mul_comm _ _).trans_le hprod_le0, hz₁_inv, hquad⟩

private theorem fspdaStorm_consensus_gen {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max α η γ z₁ z₂ c₁ c₂ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (hn : 0 < n) (hα : 0 < α) (hη : η ≠ 0) (hγ0 : 0 < γ) (hγ_max : γ ≤ ρ_min / ρ_max ^ 2)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hprod : (1 + z₁) * (1 + z₂) = (1 - γ * ρ_min / 4) / (1 - γ * ρ_min))
    (hprod_le : (1 + z₁) * (1 + z₂) ≤ 1 / ((1 - γ * ρ_min) * (1 - γ * ρ_min / 2)))
    (hz₁_inv : 1 + z₁⁻¹ ≤ c₂ / (γ * ρ_min))
    (hquad : (1 + z₁) * (1 + z₂) * (1 - γ * ρ_min) +
      (1 + z₁) * (1 + z₂⁻¹) * (α ^ 2 * L ^ 2) ≤ 1 - c₁ * (γ * ρ_min))
    (s : FspdaStormState E n d) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s.x - α • s.mx) ≤
      (1 - c₁ * (γ * ρ_min)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
        (η ^ 2 / ((1 - γ * ρ_min) * (1 - γ * ρ_min / 2))) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) -
        (2 * η * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) *
          (consensusMat n d - γ • (Aᵀ * R * A)).weightedInner s.x
            (dualTrackVec α η gradf A s.x s.lam) +
        (c₂ * α ^ 2 / (γ * ρ_min)) *
          ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 := by
  let K := consensusMat n d; let L_mat := Aᵀ * R * A
  let v := dualTrackVec α η gradf A s.x s.lam
  let e_gx := stackedGrad gradf s.x - stackedGrad gradf (oneTensor n (netAvg s.x))
  let e_mx := s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam
  let r := γ * ρ_min
  have hK_psd : K.PosSemidef := posSemidef_consensusMat n d
  have hdecomp : s.x - α • s.mx =
      (((1 - γ • L_mat).toEuclideanLin s.x - η • v) + (-(α • e_gx))) + (-(α • e_mx)) := by
    rw [fspdaStorm_primal_step_decomp hα.ne' hη γ gradf A R s]
    dsimp only [L_mat, v, e_gx, e_mx]; abel
  have hy₁ := matWeightedNormSq_add_le_of_posSemidef hK_psd hz₁
    (((1 - γ • L_mat).toEuclideanLin s.x - η • v) + (-(α • e_gx))) (-(α • e_mx))
  have hy₂ := matWeightedNormSq_add_le_of_posSemidef hK_psd hz₂
    ((1 - γ • L_mat).toEuclideanLin s.x - η • v) (-(α • e_gx))
  have hemx_K : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (-(α • e_mx)) ≤
      α ^ 2 * ‖e_mx‖ ^ 2 := by
    rw [matWeightedNormSq_neg, ContinuousLinearMap.weightedNormSq_smul]
    exact mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d e_mx) (sq_nonneg α)
  have hegx_K : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (-(α • e_gx)) ≤
      α ^ 2 * (L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) := by
    rw [matWeightedNormSq_neg, ContinuousLinearMap.weightedNormSq_smul]
    exact mul_le_mul_of_nonneg_left
      ((weightedNormSq_consensusMat_le_norm_sq n d e_gx).trans
        (hsmooth.norm_stackedGrad_sub_oneTensor_sq_le hn s.x)) (sq_nonneg α)
  have hsub_exp :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
          ((1 - γ • L_mat).toEuclideanLin s.x - η • v) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq ((1 - γ • L_mat).toEuclideanLin s.x) -
          2 * η * (K - γ • L_mat).weightedInner s.x v +
          η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by
    rw [matWeightedNormSq_sub (isSymm_consensusMat n d), ContinuousLinearMap.weightedNormSq_smul,
      Matrix.weightedInner_smul_right]
    have hsymm : (1 - γ • L_mat).IsSymm := Matrix.isSymm_one.sub (hspec.isSymm_lap.smul γ)
    have hinn : K.weightedInner ((1 - γ • L_mat).toEuclideanLin s.x) v =
        (K - γ • L_mat).weightedInner s.x v := by
      rw [Matrix.weightedInner_def, inner_toEuclideanLin_left, hsymm.eq, ← toEuclideanLin_mul,
        Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hspec.lap_mul_consensusMat,
        ← Matrix.weightedInner_def]
    rw [hinn]; ring
  have hlap_contr := hspec.weightedNormSq_one_sub_smul_lap_le hγ0.le hγ_max s.x
  have hstep1 :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
          ((1 - γ • L_mat).toEuclideanLin s.x - η • v) ≤
        (1 - r) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x -
          2 * η * (K - γ • L_mat).weightedInner s.x v +
          η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by
    rw [hsub_exp]; dsimp only [K, L_mat, r] at hlap_contr ⊢; linarith
  have hstep2 :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
          (((1 - γ • L_mat).toEuclideanLin s.x - η • v) + (-(α • e_gx))) ≤
        (1 + z₂) * ((1 - r) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x -
            2 * η * (K - γ • L_mat).weightedInner s.x v +
            η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v) +
          (1 + z₂⁻¹) * (α ^ 2 * L ^ 2) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x := by
    have hm1 := mul_le_mul_of_nonneg_left hstep1 (by linarith : 0 ≤ 1 + z₂)
    have hm2 := mul_le_mul_of_nonneg_left hegx_K (by positivity : 0 ≤ 1 + z₂⁻¹)
    dsimp only [r] at hm1 hm2 hy₂ ⊢; linarith
  have hm3 := mul_le_mul_of_nonneg_left hstep2 (by linarith : 0 ≤ 1 + z₁)
  have hm4 := mul_le_mul_of_nonneg_left hemx_K (by positivity : 0 ≤ 1 + z₁⁻¹)
  have hm_x := mul_le_mul_of_nonneg_right hquad
    (matWeightedNormSq_nonneg_of_posSemidef hK_psd s.x)
  have hm_v :
      (1 + z₁) * (1 + z₂) * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v ≤
        (η ^ 2 / ((1 - r) * (1 - r / 2))) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le (sq_nonneg η))
      (matWeightedNormSq_nonneg_of_posSemidef hK_psd v)).trans_eq (by dsimp only [r]; ring)
  have hm_emx : (1 + z₁⁻¹) * (α ^ 2 * ‖e_mx‖ ^ 2) ≤ (c₂ * α ^ 2 / r) * ‖e_mx‖ ^ 2 :=
    (by ring : (1 + z₁⁻¹) * (α ^ 2 * ‖e_mx‖ ^ 2) = (1 + z₁⁻¹) * α ^ 2 * ‖e_mx‖ ^ 2) ▸
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz₁_inv (sq_nonneg α))
        (sq_nonneg ‖e_mx‖)).trans_eq (by dsimp only [r]; ring)
  have hcross_eq :
      (1 + z₁) * ((1 + z₂) * (2 * η * (K - γ • L_mat).weightedInner s.x v)) =
        (2 * η * (1 - r / 4) / (1 - r)) * (K - γ • L_mat).weightedInner s.x v := by
    calc (1 + z₁) * ((1 + z₂) * (2 * η * (K - γ • L_mat).weightedInner s.x v))
        = ((1 + z₁) * (1 + z₂)) * (2 * η * (K - γ • L_mat).weightedInner s.x v) := by ring
      _ = ((1 - r / 4) / (1 - r)) * (2 * η * (K - γ • L_mat).weightedInner s.x v) := by
          dsimp only [r]; rw [hprod]
      _ = (2 * η * (1 - r / 4) / (1 - r)) * (K - γ • L_mat).weightedInner s.x v := by ring
  rw [hdecomp]
  dsimp only [K, L_mat, v, r, e_gx, e_mx] at hy₁ hm3 hm4 hm_x hm_v hm_emx hcross_eq ⊢
  linarith

/-- One-step deterministic consensus error contraction bound for `FSPDA-STORM`. -/
theorem fspdaStorm_consensus {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max α η γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (hn : 0 < n) (hα : 0 < α) (hη : η ≠ 0)
    (hγ0 : 0 < γ) (hγ_max : γ ≤ ρ_min / ρ_max ^ 2) (hγ_lt : γ * ρ_min < 1)
    (hα_step : Real.sqrt 32 * L * α ≤ γ * ρ_min * Real.sqrt (1 - γ * ρ_min))
    (s : FspdaStormState E n d) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s.x - α • s.mx) ≤
      (1 - γ * ρ_min / 8) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
        (η ^ 2 / ((1 - γ * ρ_min) * (1 - γ * ρ_min / 2))) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) -
        (2 * η * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) *
          (consensusMat n d - γ • (Aᵀ * R * A)).weightedInner s.x
            (dualTrackVec α η gradf A s.x s.lam) +
        (2 * α ^ 2 / (γ * ρ_min)) *
          ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 := by
  obtain ⟨hz₁, hz₂, hprod, hprod_le, hz₁_inv, hquad⟩ :=
    consensus_scalar_bounds (mul_pos hγ0 hspec.1) hγ_lt (hsmooth.nonneg_L hn) hα.le hα_step
  simpa only [show (1 / 8 : ℝ) * (γ * ρ_min) = γ * ρ_min / 8 by ring] using
    fspdaStorm_consensus_gen (c₁ := 1 / 8) (c₂ := 2) hsmooth hspec hn hα hη hγ0 hγ_max
      hz₁ hz₂ hprod hprod_le hz₁_inv (by linarith) s

/-- Sharpened deterministic consensus contraction bound for `FSPDA-STORM` retaining the exact
primal-dual cross-term factor `2 * η * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)` while achieving
contraction `1 - 3 * γ * ρ_min / 16` at the cost `4 * α ^ 2 / (γ * ρ_min)` on the primal STORM
momentum error. -/
theorem fspdaStorm_consensus_tight {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max α η γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (hn : 0 < n) (hα : 0 < α) (hη : η ≠ 0)
    (hγ0 : 0 < γ) (hγ_max : γ ≤ ρ_min / ρ_max ^ 2) (hγ_lt : γ * ρ_min < 1)
    (hα_step : Real.sqrt 32 * L * α ≤ γ * ρ_min * Real.sqrt (1 - γ * ρ_min))
    (s : FspdaStormState E n d) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s.x - α • s.mx) ≤
      (1 - 3 * γ * ρ_min / 16) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
        (η ^ 2 / ((1 - γ * ρ_min) * (1 - γ * ρ_min / 2))) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) -
        (2 * η * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) *
          (consensusMat n d - γ • (Aᵀ * R * A)).weightedInner s.x
            (dualTrackVec α η gradf A s.x s.lam) +
        (4 * α ^ 2 / (γ * ρ_min)) *
          ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 := by
  obtain ⟨hz₁, hz₂, hprod, hprod_le, hz₁_inv, hquad⟩ :=
    consensus_scalar_bounds_tight (mul_pos hγ0 hspec.1) hγ_lt (hsmooth.nonneg_L hn) hα.le hα_step
  simpa only [show (3 / 16 : ℝ) * (γ * ρ_min) = 3 * γ * ρ_min / 16 by ring] using
    fspdaStorm_consensus_gen (c₁ := 3 / 16) (c₂ := 4) hsmooth hspec hn hα hη hγ0 hγ_max
      hz₁ hz₂ hprod hprod_le hz₁_inv (by linarith) s

/-! ### 3. Primal-Dual Cross Inner-Product and Dual Tracking Error Recurrences -/

private theorem weightedNormSq_three_weighted_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x y z : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq (x + y + z) ≤
      (44 / 21) * (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq x +
        (11 / 3) * (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq y +
        4 * (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq z := by
  have hs : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have h1 := matWeightedNormSq_nonneg_of_posSemidef hM ((44 / 21 : ℝ) • x - (11 / 3 : ℝ) • y)
  have h2 := matWeightedNormSq_nonneg_of_posSemidef hM ((44 / 21 : ℝ) • x - (4 : ℝ) • z)
  have h3 := matWeightedNormSq_nonneg_of_posSemidef hM ((11 / 3 : ℝ) • y - (4 : ℝ) • z)
  rw [matWeightedNormSq_sub hs, ContinuousLinearMap.weightedNormSq_smul,
    ContinuousLinearMap.weightedNormSq_smul, Matrix.weightedInner_smul_left, star_trivial,
    Matrix.weightedInner_smul_right] at h1 h2 h3
  have hexp : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq (x + y + z) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq x +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq y +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq z +
        2 * M.weightedInner x y + 2 * M.weightedInner x z + 2 * M.weightedInner y z := by
    rw [matWeightedNormSq_add hs, matWeightedNormSq_add hs, Matrix.weightedInner_add_left]; ring
  linarith

private theorem weightedNormSq_three_equal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x y z : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq (x + y + z) ≤
      3 * (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq x +
        3 * (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq y +
        3 * (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq z := by
  have hs : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have h1 := matWeightedNormSq_nonneg_of_posSemidef hM (x - y)
  have h2 := matWeightedNormSq_nonneg_of_posSemidef hM (x - z)
  have h3 := matWeightedNormSq_nonneg_of_posSemidef hM (y - z)
  rw [matWeightedNormSq_sub hs] at h1 h2 h3
  have hexp : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq (x + y + z) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq x +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq y +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M).weightedNormSq z +
        2 * M.weightedInner x y + 2 * M.weightedInner x z + 2 * M.weightedInner y z := by
    rw [matWeightedNormSq_add hs, matWeightedNormSq_add hs, Matrix.weightedInner_add_left]; ring
  linarith

private theorem xv_inner_scalar_coeffs (γ ρ_min ρ_max : ℝ) {α β η L : ℝ}
    (hα0 : 0 ≤ α) (hα12 : α ≤ 1 / Real.sqrt 12) (hL0 : 0 ≤ L) (hαL : 2 * L * α ≤ 1)
    (hη0 : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηβ : η * β ≤ 1 / 12) :
    -η + η / 10 + η / 12 + (β / 2 + α ^ 2 / (2 * η)) * ((11 / 3) * η ^ 2) ≤ -η / 2 ∧
      (5 * α ^ 2 * L ^ 2 / (2 * η)) +
          β * (ρ_max - γ * ρ_min ^ 2 + α * L * ρ_max + ρ_max ^ 2 / 2) +
          (β / 2 + α ^ 2 / (2 * η)) * ((44 / 21) * (1 + α * L) ^ 2) ≤
        3 * α ^ 2 * L ^ 2 / η + 2 * β * ρ_max ^ 2 - γ * β * ρ_min ^ 2 +
          5 * β / 2 + 5 * α ^ 2 / (2 * η) ∧
      (3 * α ^ 2 / η) + (β / 2) * α ^ 2 + (β / 2 + α ^ 2 / (2 * η)) * (4 * α ^ 2) ≤
        (3 / η + 1 / 2) * α ^ 2 + 2 * α ^ 2 * β + 2 * α ^ 4 / η := by
  have hα_sq : α ^ 2 ≤ 1 / 12 := by
    have h := pow_le_pow_left₀ hα0 hα12 2
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)] at h
    simpa only [one_div] using h
  have hv_coeff : -η + η / 10 + η / 12 + (β / 2 + α ^ 2 / (2 * η)) * ((11 / 3) * η ^ 2) ≤
      -η / 2 := by
    have hprod : (β / 2 + α ^ 2 / (2 * η)) * η ^ 2 = (η * β + α ^ 2) * (η / 2) := by
      field_simp [hη0.ne']
    rw [show (β / 2 + α ^ 2 / (2 * η)) * ((11 / 3) * η ^ 2) =
      (11 / 3) * ((β / 2 + α ^ 2 / (2 * η)) * η ^ 2) by ring, hprod]
    nlinarith
  have hx_coeff : (5 * α ^ 2 * L ^ 2 / (2 * η)) +
      β * (ρ_max - γ * ρ_min ^ 2 + α * L * ρ_max + ρ_max ^ 2 / 2) +
      (β / 2 + α ^ 2 / (2 * η)) * ((44 / 21) * (1 + α * L) ^ 2) ≤
      3 * α ^ 2 * L ^ 2 / η + 2 * β * ρ_max ^ 2 - γ * β * ρ_min ^ 2 +
        5 * β / 2 + 5 * α ^ 2 / (2 * η) := by
    let t := α * L
    have ht0 : 0 ≤ t := mul_nonneg hα0 hL0
    have ht_half : t ≤ 1 / 2 := by dsimp only [t]; linarith
    have ht_spare : 6 * β * t ^ 2 ≤ α ^ 2 * L ^ 2 / (2 * η) := by
      have hm := mul_le_mul_of_nonneg_right (by linarith : 12 * η * β ≤ 1)
        (by positivity : 0 ≤ t ^ 2 / (2 * η))
      have heq : 12 * η * β * (t ^ 2 / (2 * η)) = 6 * β * t ^ 2 := by field_simp [hη0.ne']; ring
      have heq2 : 1 * (t ^ 2 / (2 * η)) = α ^ 2 * L ^ 2 / (2 * η) := by dsimp only [t]; ring
      linarith
    have hα_u : (α ^ 2 / (2 * η)) * ((44 / 21) * (1 + t) ^ 2) ≤ 5 * α ^ 2 / (2 * η) :=
      (mul_le_mul_of_nonneg_left (by nlinarith : (44 / 21) * (1 + t) ^ 2 ≤ 5)
        (by positivity)).trans_eq (by ring)
    have hβ_quad : -6 * t ^ 2 + ρ_max + t * ρ_max + ρ_max ^ 2 / 2 +
        (22 / 21) * (1 + t) ^ 2 ≤ 2 * ρ_max ^ 2 + 5 / 2 := by
      have hid : (2 * ρ_max ^ 2 + 5 / 2) -
          (-6 * t ^ 2 + ρ_max + t * ρ_max + ρ_max ^ 2 / 2 + (22 / 21) * (1 + t) ^ 2) =
          (3 / 2) * (ρ_max - (1 + t) / 3) ^ 2 + (1 / 938) * ((67 * t - 17) ^ 2 + 917) := by ring
      linarith [sq_nonneg (ρ_max - (1 + t) / 3), sq_nonneg (67 * t - 17)]
    have hβ_mul := mul_le_mul_of_nonneg_left hβ_quad hβ0
    have hexp_mid : (β / 2 + α ^ 2 / (2 * η)) * ((44 / 21) * (1 + t) ^ 2) =
        β * ((22 / 21) * (1 + t) ^ 2) + (α ^ 2 / (2 * η)) * ((44 / 21) * (1 + t) ^ 2) := by ring
    have hfive : 5 * α ^ 2 * L ^ 2 / (2 * η) =
        3 * α ^ 2 * L ^ 2 / η - α ^ 2 * L ^ 2 / (2 * η) := by ring
    dsimp only [t] at hexp_mid ht_spare hα_u hβ_mul; linarith
  have hemx_coeff : (3 * α ^ 2 / η) + (β / 2) * α ^ 2 + (β / 2 + α ^ 2 / (2 * η)) * (4 * α ^ 2) ≤
      (3 / η + 1 / 2) * α ^ 2 + 2 * α ^ 2 * β + 2 * α ^ 4 / η := by
    have hexp : (β / 2 + α ^ 2 / (2 * η)) * (4 * α ^ 2) = 2 * α ^ 2 * β + 2 * α ^ 4 / η := by
      field_simp [hη0.ne']; ring
    have hβ_le := mul_le_mul_of_nonneg_right (by linarith : β / 2 ≤ 1 / 2) (sq_nonneg α)
    linarith [show (3 / η + 1 / 2) * α ^ 2 = 3 * α ^ 2 / η + (1 / 2) * α ^ 2 by ring]
  exact ⟨hv_coeff, hx_coeff, hemx_coeff⟩

/-- One-step primal-dual cross inner-product bound for `FSPDA-STORM`. -/
theorem fspdaStorm_xv_inner {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max α β η γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (hn : 0 < n) (hα0 : 0 < α) (hα12 : α ≤ 1 / Real.sqrt 12) (hαL : 2 * L * α ≤ 1)
    (hη0 : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηβ : η * β ≤ 1 / 12)
    (hγ0 : 0 ≤ γ) (hγ_max : γ ≤ ρ_min / ρ_max ^ 2)
    (s : FspdaStormState E n d) :
    let x_next := s.x - α • s.mx
    let lam_next := s.lam + β • s.mlam
    (consensusMat n d).weightedInner (dualTrackVec α η gradf A x_next lam_next) x_next ≤
      (consensusMat n d - (γ + η * β) • (Aᵀ * R * A)).weightedInner
          (dualTrackVec α η gradf A s.x s.lam) s.x -
        (η / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
          (dualTrackVec α η gradf A s.x s.lam) +
        (3 * α ^ 2 * L ^ 2 / η + 2 * β * ρ_max ^ 2 - γ * β * ρ_min ^ 2 +
          5 * β / 2 + 5 * α ^ 2 / (2 * η)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
        ((3 / η + 1 / 2) * α ^ 2 + 2 * α ^ 2 * β + 2 * α ^ 4 / η) *
          ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 +
        (β / 2) * ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖ ^ 2 +
        (α ^ 2 * L ^ 2 * (n : ℝ) / (2 * η)) * ‖netAvgMom s.mx‖ ^ 2 := by
  dsimp only
  let K := consensusMat n d
  let L_mat := Aᵀ * R * A
  let x_next := s.x - α • s.mx
  let lam_next := s.lam + β • s.mlam
  let v := dualTrackVec α η gradf A s.x s.lam
  let v_next := dualTrackVec α η gradf A x_next lam_next
  let e_gx := stackedGrad gradf s.x - stackedGrad gradf (oneTensor n (netAvg s.x))
  let e_mx := s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam
  let d_mlam := Aᵀ.toEuclideanLin s.mlam - L_mat.toEuclideanLin s.x
  let d_bar := stackedGrad gradf (oneTensor n (netAvg x_next)) -
    stackedGrad gradf (oneTensor n (netAvg s.x))
  let u := (1 - γ • L_mat).toEuclideanLin s.x - α • e_gx
  have hK_psd : K.PosSemidef := posSemidef_consensusMat n d
  have hL0 : 0 ≤ L := hsmooth.nonneg_L hn
  obtain ⟨hv_coeff, hx_coeff, hemx_coeff⟩ :=
    xv_inner_scalar_coeffs γ ρ_min ρ_max hα0.le hα12 hL0 hαL hη0 hβ0 hβ1 hηβ
  have hu_norm :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq u ≤
        (1 + α * L) ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x := by
    rw [← norm_sq_toEuclideanLin_consensusMat]
    have htri : ‖K.toEuclideanLin u‖ ≤
        ‖K.toEuclideanLin ((1 - γ • L_mat).toEuclideanLin s.x)‖ + α * ‖K.toEuclideanLin e_gx‖ := by
      dsimp only [u]; rw [map_sub, map_smul]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hα0.le])
    have h1_le : ‖K.toEuclideanLin ((1 - γ • L_mat).toEuclideanLin s.x)‖ ≤
        Real.sqrt ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toEuclideanLin_consensusMat]
      exact Real.sqrt_le_sqrt
        ((hspec.weightedNormSq_one_sub_smul_lap_le hγ0 hγ_max s.x).trans
          (mul_le_of_le_one_left (matWeightedNormSq_nonneg_of_posSemidef hK_psd s.x)
            (by nlinarith [hspec.1])))
    have h2_le : ‖K.toEuclideanLin e_gx‖ ≤
        L * Real.sqrt ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toEuclideanLin_consensusMat,
        ← Real.sqrt_sq hL0, ← Real.sqrt_mul (sq_nonneg L)]
      exact Real.sqrt_le_sqrt ((weightedNormSq_consensusMat_le_norm_sq n d e_gx).trans
        (hsmooth.norm_stackedGrad_sub_oneTensor_sq_le hn s.x))
    have hsum_le : ‖K.toEuclideanLin u‖ ≤
        (1 + α * L) * Real.sqrt ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) :=
      htri.trans ((add_le_add h1_le (mul_le_mul_of_nonneg_left h2_le hα0.le)).trans_eq (by ring))
    exact (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (matWeightedNormSq_nonneg_of_posSemidef hK_psd s.x)])
  have hx_next_K :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x_next ≤
        (44 / 21) * (1 + α * L) ^ 2 *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x +
          (11 / 3) * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
          4 * α ^ 2 * ‖e_mx‖ ^ 2 := by
    have hdec : x_next = u + (-(η • v)) + (-(α • e_mx)) := by
      dsimp only [x_next, u, v, e_gx, e_mx, L_mat]
      rw [fspdaStorm_primal_step_decomp hα0.ne' hη0.ne' γ gradf A R s]; abel
    have h3 := weightedNormSq_three_weighted_le hK_psd u (-(η • v)) (-(α • e_mx))
    rw [← hdec, matWeightedNormSq_neg, ContinuousLinearMap.weightedNormSq_smul,
      matWeightedNormSq_neg, ContinuousLinearMap.weightedNormSq_smul] at h3
    linarith [mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d e_mx)
      (by positivity : 0 ≤ 4 * α ^ 2),
      mul_le_mul_of_nonneg_left hu_norm (by norm_num : (0 : ℝ) ≤ 44 / 21)]
  have hv_dec : v_next = v + β • L_mat.toEuclideanLin s.x + β • d_mlam + (α / η) • d_bar :=
    dualTrackVec_fspdaStorm_decomp α β η gradf A R s
  have hx_dec : x_next = (1 - γ • L_mat).toEuclideanLin s.x - η • v - α • e_gx - α • e_mx :=
    fspdaStorm_primal_step_decomp hα0.ne' hη0.ne' γ gradf A R s
  have hI₁ : K.weightedInner v x_next ≤
      (K - γ • L_mat).weightedInner v s.x -
        η * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        (η / 10 + η / 12) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        (5 * α ^ 2 * L ^ 2 / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x +
        (3 * α ^ 2 / η) * ‖e_mx‖ ^ 2 := by
    have hneg : ∀ w, K.weightedInner v (-w) = -K.weightedInner v w := fun w ↦ by
      rw [Matrix.weightedInner_def, map_neg, inner_neg_right, ← Matrix.weightedInner_def]
    have hexp : K.weightedInner v x_next =
        K.weightedInner v ((1 - γ • L_mat).toEuclideanLin s.x) -
          η * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
          K.weightedInner v (-(α • e_gx)) + K.weightedInner v (-(α • e_mx)) := by
      rw [hx_dec, matWeightedInner_sub_right, matWeightedInner_sub_right,
        matWeightedInner_sub_right, Matrix.weightedInner_smul_right, hneg, hneg,
        ← matWeightedNormSq_eq_weightedInner]
      ring
    have h1 : K.weightedInner v ((1 - γ • L_mat).toEuclideanLin s.x) =
        (K - γ • L_mat).weightedInner v s.x := by
      rw [Matrix.weightedInner_def, ← toEuclideanLin_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, hspec.consensusMat_mul_lap, ← Matrix.weightedInner_def]
    have hy_gx : K.weightedInner v (-(α • e_gx)) ≤
        (η / 10) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
          (5 * α ^ 2 * L ^ 2 / (2 * η)) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x := by
      have hy := two_mul_weightedInner_le_of_posSemidef hK_psd (by positivity : 0 < η / 5)
        v (-(α • e_gx))
      rw [matWeightedNormSq_neg, ContinuousLinearMap.weightedNormSq_smul] at hy
      have hm := mul_le_mul_of_nonneg_left
        ((weightedNormSq_consensusMat_le_norm_sq n d e_gx).trans
          (hsmooth.norm_stackedGrad_sub_oneTensor_sq_le hn s.x))
        (by positivity : 0 ≤ (η / 5)⁻¹ * α ^ 2 / 2)
      have heq : (η / 5)⁻¹ * α ^ 2 / 2 *
          (L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) =
          (5 * α ^ 2 * L ^ 2 / (2 * η)) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x := by
        field_simp [hη0.ne']
      have heq2 : (η / 5) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
            (η / 5)⁻¹ * (α ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_gx) =
          2 * ((η / 10) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
            ((η / 5)⁻¹ * α ^ 2 / 2) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_gx) := by
        field_simp [hη0.ne']; ring
      dsimp only [K] at hy hm heq heq2 ⊢; linarith
    have hy_mx : K.weightedInner v (-(α • e_mx)) ≤
        (η / 12) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
          (3 * α ^ 2 / η) * ‖e_mx‖ ^ 2 := by
      have hy := two_mul_weightedInner_le_of_posSemidef hK_psd (by positivity : 0 < η / 6)
        v (-(α • e_mx))
      rw [matWeightedNormSq_neg, ContinuousLinearMap.weightedNormSq_smul] at hy
      have hmx := mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d e_mx)
        (by positivity : 0 ≤ (η / 6)⁻¹ * α ^ 2 / 2)
      have heq : (η / 6)⁻¹ * α ^ 2 / 2 * ‖e_mx‖ ^ 2 = (3 * α ^ 2 / η) * ‖e_mx‖ ^ 2 := by
        field_simp [hη0.ne']; ring
      have heq2 : (η / 6) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
            (η / 6)⁻¹ * (α ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_mx) =
          2 * ((η / 12) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
            ((η / 6)⁻¹ * α ^ 2 / 2) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_mx) := by
        field_simp [hη0.ne']; ring
      dsimp only [K] at hy hmx heq2 ⊢; linarith
    linarith
  have hI₂ : K.weightedInner (β • L_mat.toEuclideanLin s.x) x_next ≤
      -(η * β) * L_mat.weightedInner v s.x +
        β * (ρ_max - γ * ρ_min ^ 2 + α * L * ρ_max + ρ_max ^ 2 / 2) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x +
        (β / 2) * α ^ 2 * ‖e_mx‖ ^ 2 := by
    have hKL : K.toEuclideanLin (L_mat.toEuclideanLin s.x) = L_mat.toEuclideanLin s.x := by
      rw [← toEuclideanLin_mul, hspec.consensusMat_mul_lap]
    have hexp : K.weightedInner (β • L_mat.toEuclideanLin s.x) x_next =
        β * (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - γ • L_mat) * L_mat)).weightedNormSq s.x -
          (η * β) * L_mat.weightedInner v s.x +
          β * inner ℝ (L_mat.toEuclideanLin s.x) (-(α • e_gx)) +
          β * inner ℝ (L_mat.toEuclideanLin s.x) (-(α • e_mx)) := by
      rw [hx_dec, Matrix.weightedInner_smul_left, star_trivial, Matrix.weightedInner_def,
        inner_toEuclideanLin_right, (isSymm_consensusMat n d).eq, hKL, inner_sub_right,
        inner_sub_right, inner_sub_right, inner_smul_right]
      have hsymm : (1 - γ • L_mat).IsSymm := Matrix.isSymm_one.sub (hspec.isSymm_lap.smul γ)
      have h1 : inner ℝ (L_mat.toEuclideanLin s.x) ((1 - γ • L_mat).toEuclideanLin s.x) =
          (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - γ • L_mat) * L_mat)).weightedNormSq s.x := by
        rw [real_inner_comm, inner_toEuclideanLin_left, hsymm.eq, ← toEuclideanLin_mul,
          ← matWeightedNormSq_eq_inner]
      rw [h1, show inner ℝ (L_mat.toEuclideanLin s.x) v = L_mat.weightedInner v s.x by
        rw [real_inner_comm, ← Matrix.weightedInner_def], inner_neg_right, inner_neg_right]
      ring
    have hb1 := mul_le_mul_of_nonneg_left
      (hspec.weightedNormSq_one_sub_smul_lap_mul_lap_le hγ0 s.x) hβ0
    have hb2 : β * inner ℝ (L_mat.toEuclideanLin s.x) (-(α • e_gx)) ≤
        β * (α * L * ρ_max * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) := by
      refine mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans ?_) hβ0
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hα0.le]
      have hn1 : ‖L_mat.toEuclideanLin s.x‖ ≤
          ρ_max * Real.sqrt ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hspec.rho_max_pos.le,
          ← Real.sqrt_mul (sq_nonneg ρ_max)]
        exact Real.sqrt_le_sqrt (hspec.norm_toEuclideanLin_lap_sq_le s.x)
      have hn2 : ‖e_gx‖ ≤
          L * Real.sqrt ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hL0, ← Real.sqrt_mul (sq_nonneg L)]
        exact Real.sqrt_le_sqrt (hsmooth.norm_stackedGrad_sub_oneTensor_sq_le hn s.x)
      have hm := mul_le_mul hn1 (mul_le_mul_of_nonneg_left hn2 hα0.le)
        (mul_nonneg hα0.le (norm_nonneg _))
        (mul_nonneg hspec.rho_max_pos.le (Real.sqrt_nonneg _))
      exact hm.trans_eq (by
        rw [show (ρ_max * Real.sqrt ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x)) *
            (α * (L * Real.sqrt ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x))) =
            α * L * ρ_max *
              (Real.sqrt ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x)) ^ 2 by ring,
          Real.sq_sqrt (matWeightedNormSq_nonneg_of_posSemidef hK_psd s.x)])
    have hb3 : β * inner ℝ (L_mat.toEuclideanLin s.x) (-(α • e_mx)) ≤
        (β / 2) * (ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) +
          (β / 2) * α ^ 2 * ‖e_mx‖ ^ 2 := by
      have hcs : 2 * inner ℝ (L_mat.toEuclideanLin s.x) (-(α • e_mx)) ≤
          ‖L_mat.toEuclideanLin s.x‖ ^ 2 + α ^ 2 * ‖e_mx‖ ^ 2 := by
        have h := norm_sub_sq_real (L_mat.toEuclideanLin s.x) (-(α • e_mx))
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow] at h
        linarith [sq_nonneg ‖L_mat.toEuclideanLin s.x - -(α • e_mx)‖]
      linarith [mul_le_mul_of_nonneg_left
        (hcs.trans (add_le_add (hspec.norm_toEuclideanLin_lap_sq_le s.x) le_rfl))
        (by positivity : 0 ≤ β / 2)]
    dsimp only [K, L_mat] at hb1 ⊢; linarith
  have hI₃ : K.weightedInner (β • d_mlam) x_next ≤
      (β / 2) * ‖d_mlam‖ ^ 2 +
        (β / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x_next := by
    rw [Matrix.weightedInner_smul_left, star_trivial]
    have hy := two_mul_weightedInner_le_of_posSemidef hK_psd one_pos d_mlam x_next
    rw [one_mul, inv_one, one_mul] at hy
    linarith [mul_le_mul_of_nonneg_left
      (hy.trans (add_le_add (weightedNormSq_consensusMat_le_norm_sq n d d_mlam) le_rfl))
      (by positivity : 0 ≤ β / 2)]
  have hI₄ : K.weightedInner ((α / η) • d_bar) x_next ≤
      (α ^ 2 * L ^ 2 * (n : ℝ) / (2 * η)) * ‖netAvgMom s.mx‖ ^ 2 +
        (α ^ 2 / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x_next := by
    rw [Matrix.weightedInner_smul_left, star_trivial]
    have hy := two_mul_weightedInner_le_of_posSemidef hK_psd hα0 x_next d_bar
    rw [matWeightedInner_comm (isSymm_consensusMat n d)] at hy
    have hd_le := (weightedNormSq_consensusMat_le_norm_sq n d d_bar).trans
      (norm_stackedGrad_oneTensor_step_sq_le hsmooth s)
    have hm := mul_le_mul_of_nonneg_left
      (hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_le (by positivity))))
      (by positivity : 0 ≤ α / (2 * η))
    have heq1 : (α / (2 * η)) * (2 * K.weightedInner d_bar x_next) =
        (α / η) * K.weightedInner d_bar x_next := by field_simp [hη0.ne']
    have heq2 : (α / (2 * η)) *
        (α * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x_next +
          α⁻¹ * (α ^ 2 * L ^ 2 * (n : ℝ) * ‖netAvgMom s.mx‖ ^ 2)) =
        (α ^ 2 / (2 * η)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x_next +
          (α ^ 2 * L ^ 2 * (n : ℝ) / (2 * η)) * ‖netAvgMom s.mx‖ ^ 2 := by
      field_simp [hη0.ne', hα0.ne']
    linarith
  have hv_sum : K.weightedInner v_next x_next =
      K.weightedInner v x_next + K.weightedInner (β • L_mat.toEuclideanLin s.x) x_next +
        K.weightedInner (β • d_mlam) x_next + K.weightedInner ((α / η) • d_bar) x_next := by
    rw [hv_dec, Matrix.weightedInner_add_left, Matrix.weightedInner_add_left,
      Matrix.weightedInner_add_left]
  have hcross_mat : (K - γ • L_mat).weightedInner v s.x - (η * β) * L_mat.weightedInner v s.x =
      (K - (γ + η * β) • L_mat).weightedInner v s.x := by
    rw [matWeightedInner_sub_mat, matWeightedInner_smul_mat, matWeightedInner_sub_mat,
      matWeightedInner_smul_mat]; ring
  have hx_next_mul := mul_le_mul_of_nonneg_left hx_next_K
    (by positivity : 0 ≤ β / 2 + α ^ 2 / (2 * η))
  have hm_v := mul_le_mul_of_nonneg_right hv_coeff
    (matWeightedNormSq_nonneg_of_posSemidef hK_psd v)
  have hm_x := mul_le_mul_of_nonneg_right hx_coeff
    (matWeightedNormSq_nonneg_of_posSemidef hK_psd s.x)
  have hm_emx := mul_le_mul_of_nonneg_right hemx_coeff (sq_nonneg ‖e_mx‖)
  dsimp only [K, L_mat, x_next, lam_next, v, v_next, e_gx, e_mx, d_mlam,
    d_bar] at hv_sum hI₁ hI₂ hI₃ hI₄
  dsimp only [K, L_mat, x_next, lam_next, v, v_next, e_gx, e_mx, d_mlam,
    d_bar] at hcross_mat hx_next_mul hm_v hm_x hm_emx ⊢
  linarith

/-- One-step dual gradient-tracking error recurrence for `FSPDA-STORM` in the weighted seminorm
$\|\cdot\|_{b\mathbf{Q} + c\mathbf{K}}^2$. -/
theorem fspdaStorm_v_err {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max α β η b c : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (hn : 0 < n) (hα0 : 0 ≤ α) (hη0 : 0 < η) (hαη : α ≤ η)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (s : FspdaStormState E n d) :
    let K := consensusMat n d
    let Q := lapPinv A R
    let W := b • Q + c • K
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq
        (dualTrackVec α η gradf A (s.x - α • s.mx) (s.lam + β • s.mlam)) ≤
      (1 + β + α / η) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) +
        2 * β * (b • K + c • (Aᵀ * R * A)).weightedInner
          (dualTrackVec α η gradf A s.x s.lam) s.x +
        3 * β ^ 2 * ρ_max ^ 2 * (b * ρ_min⁻¹ + c) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x +
        4 * β * (b * ρ_min⁻¹ + c) *
          ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖ ^ 2 +
        (4 * (n : ℝ) * α ^ 3 * L ^ 2 / η) * (b * ρ_min⁻¹ + c) * ‖netAvgMom s.mx‖ ^ 2 := by
  dsimp only
  let K := consensusMat n d; let Q := lapPinv A R; let L_mat := Aᵀ * R * A
  let W := b • Q + c • K; let v := dualTrackVec α η gradf A s.x s.lam
  let d_mlam := Aᵀ.toEuclideanLin s.mlam - L_mat.toEuclideanLin s.x
  let d_bar := stackedGrad gradf (oneTensor n (netAvg (s.x - α • s.mx))) -
    stackedGrad gradf (oneTensor n (netAvg s.x))
  let w₁ := β • L_mat.toEuclideanLin s.x; let w₂ := β • d_mlam; let w₃ := (α / η) • d_bar
  have hW_symm : W.IsSymm := (hspec.isSymm_lapPinv.smul b).add ((isSymm_consensusMat n d).smul c)
  have hW_psd : W.PosSemidef :=
    (hspec.posSemidef_lapPinv.smul hb.le).add ((posSemidef_consensusMat n d).smul hc.le)
  have hb_pos : 0 ≤ b * ρ_min⁻¹ + c := by have := hspec.1; positivity
  have hW_le_norm : ∀ u, (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq u ≤
      (b * ρ_min⁻¹ + c) * ‖u‖ ^ 2 := fun u ↦ by
    have h1 := matrix_smul_le_smul_of_nonneg hb.le hspec.lapPinv_le_inv_rho_min
    rw [smul_smul] at h1
    have hloew : W ≤ (b * ρ_min⁻¹ + c) • K := by
      simpa only [add_smul] using add_le_add h1 (le_rfl (a := c • K))
    refine (matWeightedNormSq_le_of_le hloew u).trans ?_; rw [matWeightedNormSq_smul_mat]
    exact mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d u) hb_pos
  have hv_dec : dualTrackVec α η gradf A (s.x - α • s.mx) (s.lam + β • s.mlam) =
      v + (w₁ + w₂ + w₃) := by
    rw [dualTrackVec_fspdaStorm_decomp α β η gradf A R s]
    dsimp only [v, w₁, w₂, w₃, L_mat, d_mlam, d_bar]; abel
  have hexp : (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (v + (w₁ + w₂ + w₃)) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq v + 2 * W.weightedInner v w₁ +
        2 * W.weightedInner v w₂ + 2 * W.weightedInner v w₃ +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (w₁ + w₂ + w₃) := by
    rw [matWeightedNormSq_add hW_symm, Matrix.weightedInner_add_right,
      Matrix.weightedInner_add_right]; ring
  have hw₁_inn : 2 * W.weightedInner v w₁ =
      2 * β * (b • K + c • L_mat).weightedInner v s.x := by
    dsimp only [w₁, W, Q, K, L_mat]
    rw [Matrix.weightedInner_smul_right, Matrix.weightedInner_def, ← toEuclideanLin_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hspec.lapPinv_mul_lap,
      hspec.consensusMat_mul_lap, ← Matrix.weightedInner_def]
    ring
  have hw₂_inn : 2 * W.weightedInner v w₂ ≤
      β * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq v +
        β * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq d_mlam := by
    dsimp only [w₂]; rw [Matrix.weightedInner_smul_right]
    have hy := two_mul_weightedInner_le_of_posSemidef hW_psd one_pos v d_mlam
    rw [one_mul, inv_one, one_mul] at hy
    linarith [mul_le_mul_of_nonneg_left hy hβ0]
  have hw₃_inn : 2 * W.weightedInner v w₃ ≤
      (α / η) * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq v +
        (α / η) * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq d_bar := by
    dsimp only [w₃]; rw [Matrix.weightedInner_smul_right]
    have hy := two_mul_weightedInner_le_of_posSemidef hW_psd one_pos v d_bar
    rw [one_mul, inv_one, one_mul] at hy
    linarith [mul_le_mul_of_nonneg_left hy (div_nonneg hα0 hη0.le)]
  have h3way := weightedNormSq_three_equal_le hW_psd w₁ w₂ w₃
  rw [show (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq w₁ =
        β ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (L_mat.toEuclideanLin s.x) from
      ContinuousLinearMap.weightedNormSq_smul _ β _,
    show (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq w₂ =
        β ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq d_mlam from
      ContinuousLinearMap.weightedNormSq_smul _ β _,
    show (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq w₃ =
        (α / η) ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq d_bar from
      ContinuousLinearMap.weightedNormSq_smul _ (α / η) _] at h3way
  have hb1 : 3 * (β ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq
      (L_mat.toEuclideanLin s.x)) ≤
      3 * β ^ 2 * ρ_max ^ 2 * (b * ρ_min⁻¹ + c) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x := by
    have h := (hW_le_norm (L_mat.toEuclideanLin s.x)).trans
      (mul_le_mul_of_nonneg_left (hspec.norm_toEuclideanLin_lap_sq_le s.x) hb_pos)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg β))
      (by norm_num)).trans_eq (by dsimp only [K]; ring)
  have hb2 : (β + 3 * β ^ 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq d_mlam ≤
      4 * β * (b * ρ_min⁻¹ + c) * ‖d_mlam‖ ^ 2 :=
    ((mul_le_mul_of_nonneg_right (by nlinarith : β + 3 * β ^ 2 ≤ 4 * β)
      (matWeightedNormSq_nonneg_of_posSemidef hW_psd d_mlam)).trans
      (mul_le_mul_of_nonneg_left (hW_le_norm d_mlam) (by positivity))).trans_eq (by ring)
  have hb3 : (α / η + 3 * (α / η) ^ 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq d_bar ≤
      (4 * (n : ℝ) * α ^ 3 * L ^ 2 / η) * (b * ρ_min⁻¹ + c) * ‖netAvgMom s.mx‖ ^ 2 := by
    have hαη_div : α / η ≤ 1 := (div_le_one hη0).mpr hαη
    have hαη_nn : 0 ≤ α / η := div_nonneg hα0 hη0.le
    have hd_le := (hW_le_norm d_bar).trans
      (mul_le_mul_of_nonneg_left (norm_stackedGrad_oneTensor_step_sq_le hsmooth s) hb_pos)
    refine ((mul_le_mul_of_nonneg_right (by nlinarith : α / η + 3 * (α / η) ^ 2 ≤ 4 * (α / η))
      (matWeightedNormSq_nonneg_of_posSemidef hW_psd d_bar)).trans
      (mul_le_mul_of_nonneg_left hd_le (by positivity))).trans_eq ?_
    field_simp [hη0.ne']
  rw [hv_dec, hexp, hw₁_inn]
  dsimp only [W, Q, K, L_mat, v, d_mlam, d_bar] at hw₂_inn hw₃_inn h3way hb1 hb2 hb3 ⊢
  linarith

end Papers.arxiv_2410_18774

end
