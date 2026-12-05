module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat-Minh Le-Phan, Phuoc Doan Nguyen,
   Hyo-Sung Ahn, Minh Hoang Trinh, "Bearing-Only Solution for Fermat-Weber Location Problem:
   Generalized Algorithms", arXiv:2410.18470 (v1), https://arxiv.org/abs/2410.18470v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18470.GeometryBounds

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Single-Integrator Agent with Stationary Beacons (Gradient & Noisy Control)

This module formalizes Sections 3.1.1 and 3.1.2 of Le-Phan, Nguyen, Ahn, and Trinh
(`arXiv:2410.18470v1`, `lines 206-398`) for a single-integrator agent `p'(t) = u(t)` navigating
to the Fermat–Weber point `p*` of stationary beacons (the finite-time controller of Section 3.1.3
is formalized in `Papers.arxiv_2410_18470.FiniteTimeControl`):

1. **Gradient control law and global exponential stability (Theorem 1, Remark 1)**:
   - `BeaconConfig.gradControl`: `u(p) = ∑ i, ω_i • g_i(p)`, proven equal to `-∇f(p)` away from
     beacons (`BeaconConfig.hasGradientAt_cost_neg_gradControl`) and zero at `p*`
     (`BeaconConfig.gradControl_eq_zero_of_eq`, `BeaconConfig.gradControl_fermatWeberPoint`).
   - `BeaconConfig.norm_sub_le_exp_of_gradControl` and `BeaconConfig.tendsto_of_gradControl`:
     global exponential decay `‖p(t) - p*‖ ≤ ‖p(0) - p*‖ * exp (-σ / 2 * t)` with
     `σ = λ_min(M*) / (‖p(0) - p*‖ + max_i d_i*) > 0`, and `p(t) → p*`.
   - `BeaconConfig.mem_safeBall_of_gradControl`: if `p(0) ∈ B_R`, then `p(t) ∈ B_R` for all
     `t ≥ 0` and `ε < d_i(p(t))` (collision avoidance).

2. **Robustness against time-varying rotation measurement errors (Theorem 2, Remark 2)**:
   - `BeaconConfig.noisyGradControl`: `u(t, p) = ∑ i, ω_i • (R_i(t) g_i(p))` (`Eq. (17)`).
   - `BeaconConfig.uub_of_noisyGradControl_global`: global uniform ultimate boundedness for any
     initial point `p(0) ∈ ℝ^d` when each `R_i(t)` is orthogonal (`R_i(t)ᵀ R_i(t) = I`) and
     `2 Λ_i ≤ λ_min(R_i(t) + R_i(t)ᵀ)` with `Λ_i > 0`.
   - `BeaconConfig.exp_bound_of_noisyGradControl_mem_safeBall` and
     `BeaconConfig.uub_of_noisyGradControl_safeBall`: forward invariance of `B_R` under small
     angular error `2 (1 - Λ) f(p*) / (m Λ) < R²`, exponential decrease of `(1/2) ‖p(t) - p*‖²`,
     and ultimate bound `‖p(t) - p*‖ ≤ √(2 (1 - Λ) f(p*) / ((1 - μ) m Λ))` for `μ ∈ (0, 1)`.
   - `rot2D` and `posDef_rot2D_add_transpose_iff_abs_lt`: in 2D, `R₂(θ)` is special orthogonal
     and `R₂(θ) + R₂(θ)ᵀ` has minimum eigenvalue `2 cos θ`, so positivity holds iff `|θ| < π / 2`
     for `θ ∈ [-π, π]`.

## Main declarations

- `Papers.arxiv_2410_18470.BeaconConfig.gradControl`
- `Papers.arxiv_2410_18470.BeaconConfig.norm_sub_le_exp_of_gradControl`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_of_gradControl`
- `Papers.arxiv_2410_18470.BeaconConfig.mem_safeBall_of_gradControl`
- `Papers.arxiv_2410_18470.BeaconConfig.noisyGradControl`
- `Papers.arxiv_2410_18470.BeaconConfig.uub_of_noisyGradControl_global`
- `Papers.arxiv_2410_18470.BeaconConfig.exp_bound_of_noisyGradControl_mem_safeBall`
- `Papers.arxiv_2410_18470.BeaconConfig.uub_of_noisyGradControl_safeBall`
- `Papers.arxiv_2410_18470.rot2D`
- `Papers.arxiv_2410_18470.posDef_rot2D_add_transpose_iff_abs_lt`

## Source correspondence

- `autosam.tex`:
  - Section 3.1 (`lines 212-224`, Eqs. `(10)`–`(11)`): `BeaconConfig.gradControl`,
    `BeaconConfig.hasGradientAt_cost_neg_gradControl`.
  - Theorem 1 (`lines 309-336`): `BeaconConfig.norm_sub_le_initial_of_gradControl`,
    `BeaconConfig.norm_sub_le_exp_of_gradControl`, `BeaconConfig.tendsto_of_gradControl`.
  - Remark 1 (`lines 338-342`, ):
    `BeaconConfig.mem_safeBall_of_gradControl`.
  - Section 3.1.2 & Theorem 2 (`lines 344-384`, Eq. `(17)`): `BeaconConfig.noisyGradControl`,
    `BeaconConfig.uub_of_noisyGradControl_global`,
    `BeaconConfig.exp_bound_of_noisyGradControl_mem_safeBall`,
    `BeaconConfig.uub_of_noisyGradControl_safeBall`.
  - Remark 2 (`lines 387-396`): `rot2D`, `rot2D_transpose_mul_self`, `rot2D_det`,
    `minEigenvalue_rot2D_add_transpose`, `posDef_rot2D_add_transpose_iff_abs_lt`.

## Formalization notes

- Theorem 2 (`autosam.tex:363-384`): `BeaconConfig.uub_of_noisyGradControl_global` proves and
  generalizes the literal global UUB claim without extra hypotheses. The safe-ball quantitative
  claims (`exp_bound_of_noisyGradControl_mem_safeBall`, `uub_of_noisyGradControl_safeBall`)
  include the small-error invariance condition `hsmall` and `hΛ_lt : Λ < 1`; both unguarded
  versions are refuted in `Papers.arxiv_2410_18470.NoisyGradCounterexamples` (see
  `Papers/arxiv_2410_18470/README.md`, `## Formalization Notes`).
-/

public section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2410_18470

/-! ### Gradient Control Law, Exponential Stability, and Safe Ball Invariance -/

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-- Gradient descent bearing-only control law (`autosam.tex`, Eq. `(10)`):
`u(p) = ∑ i, ω_i • g_i(p)`. -/
@[expose] noncomputable def gradControl (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n, cfg.weight i • cfg.bearing p i

theorem gradControl_def (p : EuclideanSpace ℝ (Fin d)) :
    cfg.gradControl p = ∑ i : Fin n, cfg.weight i • cfg.bearing p i := rfl

/-- At an equilibrium `p*` satisfying `∑ i, ω_i • g_i(p*) = 0`, `gradControl p* = 0`. -/
theorem gradControl_eq_zero_of_eq {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0) :
    cfg.gradControl pStar = 0 := by
  rw [gradControl_def, heq]

/-- The gradient control law vanishes at the unique Fermat–Weber point `p*`. -/
@[simp]
theorem gradControl_fermatWeberPoint (hsub : cfg.SubgradientCondition) :
    cfg.gradControl (cfg.fermatWeberPoint hsub) = 0 :=
  cfg.gradControl_eq_zero_of_eq (cfg.sum_weight_smul_bearing_eq_zero hsub)

/-- Uniform norm bound `‖gradControl p‖ ≤ ∑ i, ω_i` valid everywhere on `ℝ^d`. -/
theorem norm_gradControl_le (p : EuclideanSpace ℝ (Fin d)) :
    ‖cfg.gradControl p‖ ≤ ∑ i : Fin n, cfg.weight i := by
  rw [gradControl_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (cfg.weight_pos i).le]
  exact mul_le_of_le_one_right (cfg.weight_pos i).le (cfg.norm_bearing_le_one p i)

/-- Away from beacons, `gradControl` is the negative gradient of `cfg.cost` (`Eq. (11)`). -/
theorem hasGradientAt_cost_neg_gradControl {p : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, p ≠ cfg.pos i) :
    HasGradientAt cfg.cost (-cfg.gradControl p) p := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  convert cfg.hasFDerivAt_cost_of_ne hne using 1
  ext w
  simp only [innerSL_apply_apply, gradControl_def, inner_neg_left, sum_inner,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]; ring

/-- Continuity of `cfg.gradControl` away from all beacons. -/
theorem continuousAt_gradControl_of_ne {p : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, p ≠ cfg.pos i) : ContinuousAt cfg.gradControl p := by
  have hfn : cfg.gradControl = ∑ i : Fin n, fun q ↦ cfg.weight i • cfg.bearing q i := by
    ext q; simp [gradControl_def]
  rw [hfn]
  refine Finset.sum_induction _ (fun f ↦ ContinuousAt f p) (fun _ _ ha hb ↦ ha.add hb)
    (continuousAt_const : ContinuousAt (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) p) fun i _ ↦ ?_
  exact (cfg.continuousAt_bearing_of_ne (hne i)).const_smul (cfg.weight i)

/-- Exact Lyapunov inner product identity along `gradControl` (`autosam.tex`, lines 317-319),
valid at all `p ∈ ℝ^d`:
`⟪p - p*, gradControl p⟫ = eqBearingLyap p* p - bearingLyap p* p`. -/
theorem inner_sub_gradControl_eq {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    (p : EuclideanSpace ℝ (Fin d)) :
    ⟪p - pStar, cfg.gradControl p⟫_ℝ = cfg.eqBearingLyap pStar p - cfg.bearingLyap pStar p := by
  rw [gradControl_def]; linarith [cfg.bearingLyap_sub_eqBearingLyap heq p]

/-- Nonpositivity of `⟪p - p*, gradControl p⟫` and upper bound `-bearingLyap p* p`. -/
theorem inner_sub_gradControl_le_neg_bearingLyap {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    (p : EuclideanSpace ℝ (Fin d)) :
    ⟪p - pStar, cfg.gradControl p⟫_ℝ ≤ -cfg.bearingLyap pStar p := by
  rw [cfg.inner_sub_gradControl_eq heq p]; linarith [cfg.eqBearingLyap_nonpos pStar p]

/-- Exact characterization of `⟪p - p*, gradControl p⟫ = 0` (`autosam.tex`, line 323). -/
theorem inner_sub_gradControl_eq_zero_iff {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    (p : EuclideanSpace ℝ (Fin d)) :
    ⟪p - pStar, cfg.gradControl p⟫_ℝ = 0 ↔ p = pStar := by
  rw [cfg.inner_sub_gradControl_eq heq p]
  refine ⟨fun h ↦ (cfg.bearingLyap_eq_zero_iff hne p).mp (by
    linarith [cfg.bearingLyap_nonneg pStar p, cfg.eqBearingLyap_nonpos pStar p]), fun hp ↦ ?_⟩
  rw [hp, cfg.eqBearingLyap_self pStar hne, cfg.bearingLyap_self pStar hne, sub_self]

/-- Nonincrease of `‖p t - p*‖` along the gradient flow Eq. `(10)` (`autosam.tex`, line 323). -/
theorem norm_sub_le_initial_of_gradControl {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖p t - pStar‖ ≤ ‖p 0 - pStar‖ := by
  have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hasDerivAt_half_norm_sq pStar (hp s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_half_norm_sq pStar (hp s hs)).hasDerivWithinAt)
    (fun s _ ↦ by
      rw [neg_zero, zero_mul]
      exact (cfg.inner_sub_gradControl_le_neg_bearingLyap heq (p s)).trans
        (neg_nonpos.mpr (cfg.bearingLyap_nonneg pStar (p s)))) ht
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at hVt
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- **Theorem 1** (`autosam.tex:309-336`): global exponential stability of `p*` under the
gradient control law Eq. `(10)`:
`‖p(t) - p*‖ ≤ ‖p(0) - p*‖ * exp (-(σ / 2) * t)` with
`σ = λ_min(M*) / (‖p(0) - p*‖ + max_i d_i*) > 0`. -/
theorem norm_sub_le_exp_of_gradControl [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t)) t) :
    let lMin := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue
    let σ := lMin / (‖p 0 - pStar‖ + cfg.maxEqDist pStar)
    0 < σ ∧
      ∀ t ≥ 0, ‖p t - pStar‖ ≤ ‖p 0 - pStar‖ * Real.exp (-(σ / 2) * t) := by
  intro lMin σ
  have hl_pos : 0 < lMin := (cfg.posDef_eqProjMatrix hne).minEigenvalue_pos
  have hd_pos : 0 < cfg.maxEqDist pStar :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne) (cfg.minEqDist_le_maxEqDist pStar)
  have hden_pos : 0 < ‖p 0 - pStar‖ + cfg.maxEqDist pStar := by
    linarith [norm_nonneg (p 0 - pStar)]
  have hσ_pos : 0 < σ := div_pos hl_pos hden_pos
  refine ⟨hσ_pos, fun t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖p s - pStar‖ ^ 2
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), ⟪p s - pStar, cfg.gradControl (p s)⟫_ℝ ≤ -σ * V s := by
    intro s hs
    have hnorm_s := cfg.norm_sub_le_initial_of_gradControl heq hp hs
    have hlow : σ * V s ≤ cfg.bearingLyap pStar (p s) := by
      calc
        σ * V s = (lMin * ‖p s - pStar‖ ^ 2) / (2 * (‖p 0 - pStar‖ + cfg.maxEqDist pStar)) := by
            dsimp only [σ, V]; field_simp [hden_pos.ne']
        _ ≤ (lMin * ‖p s - pStar‖ ^ 2) / (2 * (‖p s - pStar‖ + cfg.maxEqDist pStar)) :=
            div_le_div_of_nonneg_left (mul_nonneg hl_pos.le (sq_nonneg _))
              (by linarith [norm_nonneg (p s - pStar)]) (by linarith)
        _ ≤ cfg.bearingLyap pStar (p s) := cfg.cor1a_bearingLyap_ge hne (p s)
    linarith [cfg.inner_sub_gradControl_le_neg_bearingLyap heq (p s)]
  have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hasDerivAt_half_norm_sq pStar (hp s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_half_norm_sq pStar (hp s hs)).hasDerivWithinAt) hle ht
  rw [sub_zero] at hVt
  have hexp : Real.exp (-σ * t) = (Real.exp (-(σ / 2) * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq : ‖p t - pStar‖ ^ 2 ≤ (‖p 0 - pStar‖ * Real.exp (-(σ / 2) * t)) ^ 2 := by
    change (1 / 2 : ℝ) * ‖p t - pStar‖ ^ 2 ≤ _ at hVt
    rw [mul_pow, ← hexp]; linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))

/-- Asymptotic convergence `p(t) → p*` as `t → ∞` under Eq. `(10)` (Theorem 1). -/
theorem tendsto_of_gradControl [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t)) t) :
    Tendsto p atTop (𝓝 pStar) := by
  obtain ⟨hσ_pos, hexp⟩ := cfg.norm_sub_le_exp_of_gradControl hne heq hp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ hexp t ht⟩) ?_
  have hlim : Tendsto (fun t : ℝ ↦
      -((cfg.eqProjMatrix_isHermitian pStar).minEigenvalue /
        (‖p 0 - pStar‖ + cfg.maxEqDist pStar) / 2) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith [half_pos hσ_pos])
  simpa [mul_zero] using
    (tendsto_const_nhds (x := ‖p 0 - pStar‖)).mul (Real.tendsto_exp_atBot.comp hlim)

/-- **Remark 1** (, `autosam.tex:338-342`):
if `p(0) ∈ B_R` with `0 ≤ ε`, then under Eq. `(10)` we have `p(t) ∈ B_R` and `ε < d_i(p(t))`
for all `t ≥ 0` and all beacons `i` (collision avoidance). -/
theorem mem_safeBall_of_gradControl {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε : ℝ} {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t)) t)
    (hp0 : p 0 ∈ cfg.safeBall pStar ε) {t : ℝ} (ht : 0 ≤ t) :
    p t ∈ cfg.safeBall pStar ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t) i := by
  have hnorm := cfg.norm_sub_le_initial_of_gradControl heq hp ht
  rw [safeBall_def, Metric.mem_ball, dist_eq_norm] at hp0
  have hmem : p t ∈ cfg.safeBall pStar ε := by
    rw [safeBall_def, Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hnorm hp0
  exact ⟨hmem, fun i ↦ cfg.lt_distTo_of_mem_safeBall hmem i⟩

/-- **Theorem 1** specialized to `cfg.fermatWeberPoint hsub`. -/
theorem norm_sub_fermatWeberPoint_le_exp_of_gradControl [NeZero d]
    (hsub : cfg.SubgradientCondition) {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t)) t) :
    let pStar := cfg.fermatWeberPoint hsub
    let lMin := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue
    let σ := lMin / (‖p 0 - pStar‖ + cfg.maxEqDist pStar)
    0 < σ ∧
      ∀ t ≥ 0, ‖p t - pStar‖ ≤ ‖p 0 - pStar‖ * Real.exp (-(σ / 2) * t) :=
  cfg.norm_sub_le_exp_of_gradControl (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hp

/-- Asymptotic convergence `p(t) → cfg.fermatWeberPoint hsub` under Eq. `(10)`. -/
theorem tendsto_fermatWeberPoint_of_gradControl
    (hsub : cfg.SubgradientCondition) {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t)) t) :
    Tendsto p atTop (𝓝 (cfg.fermatWeberPoint hsub)) := by
  have : NeZero d := neZero_dim cfg
  exact cfg.tendsto_of_gradControl (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hp

/-- **Remark 1** specialized to `cfg.fermatWeberPoint hsub`. -/
theorem mem_safeBall_fermatWeberPoint_of_gradControl
    (hsub : cfg.SubgradientCondition) {ε : ℝ} {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t)) t)
    (hp0 : p 0 ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε) {t : ℝ} (ht : 0 ≤ t) :
    p t ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t) i :=
  cfg.mem_safeBall_of_gradControl (cfg.sum_weight_smul_bearing_eq_zero hsub) hp hp0 ht

end BeaconConfig

/-! ### Robustness Against Bearing Measurement Error (Theorem 2 & Remark 2) -/

section RobustnessAndRotation

variable {d : ℕ}

/-- Orthogonal matrices preserve the Euclidean norm on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_toLp_mulVec_eq_of_transpose_mul_self
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ * M = 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ = ‖x‖ := by
  have hsq : ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
      Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg x))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- `M + Mᵀ` is symmetric (`IsHermitian`) for any real square matrix `M`. -/
theorem isHermitian_add_transpose (M : Matrix (Fin d) (Fin d) ℝ) :
    (M + Mᵀ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.transpose_apply, star_trivial]
  ring

/-- Quadratic form identity `x ⬝ᵥ ((M + Mᵀ) *ᵥ x) = 2 * (x ⬝ᵥ (M *ᵥ x))`. -/
theorem dotProduct_add_transpose_mulVec (M : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    x ⬝ᵥ ((M + Mᵀ) *ᵥ x) = 2 * (x ⬝ᵥ (M *ᵥ x)) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]
  ring

/-- Lower-bound equivalence `2 * Λ ≤ λ_min(M + Mᵀ) ↔ ∀ x, Λ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)`. -/
theorem two_mul_le_minEigenvalue_add_transpose_iff [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ) :
    2 * Λ ≤ (isHermitian_add_transpose M).minEigenvalue ↔
      ∀ x : Fin d → ℝ, Λ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  let A := M + Mᵀ
  have hA : A.IsHermitian := isHermitian_add_transpose M
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hmin := (mul_le_mul_of_nonneg_right h
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))).trans
      (hA.minEigenvalue_mul_dotProduct_le x)
    rw [dotProduct_add_transpose_mulVec] at hmin
    simp only [dotProduct] at hmin ⊢
    linarith
  · rw [← sub_nonneg]
    have hA' : (A - (2 * Λ) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
      hA.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
    have hpsd : (A - (2 * Λ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA' fun x ↦ ?_
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_add_transpose_mulVec]
      linarith [h x]
    have hmin_nn : 0 ≤ hA'.minEigenvalue := hA'.posSemidef_iff_minEigenvalue_nonneg.mp hpsd
    obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    let x := (hA.eigenvectorBasis i).ofLp
    have hx_dot : x ⬝ᵥ x = 1 := by
      have h1 : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.norm_eq_one i, one_pow]
      rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at h1
    have hmin_le := hA'.minEigenvalue_mul_dotProduct_le x
    rw [hx_dot, mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hx_dot, mul_one,
      hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hx_dot, mul_one, hi] at hmin_le
    linarith

/-- **Remark 2** (`autosam.tex:387-396`): 2D planar rotation matrix `R₂(θ)`. -/
@[expose] noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

theorem rot2D_def (θ : ℝ) :
    rot2D θ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := rfl

@[simp]
theorem rot2D_apply (θ : ℝ) (i j : Fin 2) :
    rot2D θ i j =
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := rfl

/-- `rot2D θ` is orthogonal (`R₂(θ)ᵀ R₂(θ) = I₂`). -/
theorem rot2D_transpose_mul_self (θ : ℝ) : (rot2D θ)ᵀ * rot2D θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.sin_sq_add_cos_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

/-- `rot2D θ` has determinant `1` (`det R₂(θ) = 1`). -/
theorem rot2D_det (θ : ℝ) : (rot2D θ).det = 1 := by
  rw [Matrix.det_fin_two]; simp only [rot2D_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- `R₂(θ) + R₂(θ)ᵀ = (2 cos θ) • I₂`. -/
theorem rot2D_add_transpose_eq_smul (θ : ℝ) :
    rot2D θ + (rot2D θ)ᵀ = (2 * Real.cos θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem isHermitian_rot2D_add_transpose (θ : ℝ) : (rot2D θ + (rot2D θ)ᵀ).IsHermitian :=
  isHermitian_add_transpose (rot2D θ)

/-- Minimum eigenvalue of `R₂(θ) + R₂(θ)ᵀ` equals `2 cos θ`. -/
theorem minEigenvalue_rot2D_add_transpose (θ : ℝ) :
    (isHermitian_rot2D_add_transpose θ).minEigenvalue = 2 * Real.cos θ := by
  let hA := isHermitian_rot2D_add_transpose θ
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  let x := (hA.eigenvectorBasis i).ofLp
  have hx_dot : x ⬝ᵥ x = 1 := by
    have h1 : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.norm_eq_one i, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hv := hA.mulVec_eigenvectorBasis i
  change (rot2D θ + (rot2D θ)ᵀ) *ᵥ x = hA.eigenvalues i • x at hv
  rw [show (rot2D θ + (rot2D θ)ᵀ) *ᵥ x = (2 * Real.cos θ) • x by
    rw [rot2D_add_transpose_eq_smul, Matrix.smul_mulVec, Matrix.one_mulVec]] at hv
  have hdot := congrArg (fun w : Fin 2 → ℝ ↦ x ⬝ᵥ w) hv
  simp only [dotProduct_smul, smul_eq_mul, hx_dot, mul_one, hi] at hdot
  exact hdot.symm

/-- **Remark 2** (`autosam.tex:387-396`): for `θ ∈ [-π, π]`, `R₂(θ) + R₂(θ)ᵀ` is positive
definite if and only if `|θ| < π / 2`. -/
theorem posDef_rot2D_add_transpose_iff_abs_lt {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    (rot2D θ + (rot2D θ)ᵀ).PosDef ↔ |θ| < Real.pi / 2 := by
  rw [(isHermitian_rot2D_add_transpose θ).posDef_iff_minEigenvalue_pos,
    minEigenvalue_rot2D_add_transpose]
  refine ⟨fun hcos ↦ ?_, fun habs ↦ ?_⟩
  · by_contra hnot; rw [not_lt, le_abs] at hnot
    rcases hnot with hge | hle
    · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hθ.2, Real.pi_pos])]
    · have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le hle
        (by linarith [hθ.1, Real.pi_pos] : -θ ≤ Real.pi + Real.pi / 2)
      rw [Real.cos_neg] at hnonpos; linarith
  · rw [abs_lt] at habs
    exact mul_pos zero_lt_two (Real.cos_pos_of_mem_Ioo ⟨habs.1, habs.2⟩)

end RobustnessAndRotation

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-- Bearing-only control law with rotation measurement errors `R_i` (`autosam.tex`, Eq. `(17)`):
`u(p) = ∑ i, ω_i • (R_i g_i(p))`. -/
@[expose] noncomputable def noisyGradControl (R : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n, cfg.weight i • WithLp.toLp 2 (R i *ᵥ (cfg.bearing p i).ofLp)

theorem noisyGradControl_def (R : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    cfg.noisyGradControl R p =
      ∑ i : Fin n, cfg.weight i • WithLp.toLp 2 (R i *ᵥ (cfg.bearing p i).ofLp) := rfl

/-- Lyapunov drift inequality under noisy bearings (`autosam.tex:368-372`):
`⟪p - p*, noisyGradControl R p⟫ ≤ -Λ f(p) + f(p*)` where `Λ = min_i Λ_i`. -/
theorem inner_sub_noisyGradControl_le [NeZero d]
    (pStar p : EuclideanSpace ℝ (Fin d))
    {R : Fin n → Matrix (Fin d) (Fin d) ℝ} (hR_orth : ∀ i, (R i)ᵀ * R i = 1)
    {Λᵢ : Fin n → ℝ}
    (hΛᵢ : ∀ i, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i)).minEigenvalue) :
    let Λ := Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ
    ⟪p - pStar, cfg.noisyGradControl R p⟫_ℝ ≤ -Λ * cfg.cost p + cfg.cost pStar := by
  intro Λ
  rw [noisyGradControl_def, inner_sum]
  have hterm : ∀ i : Fin n,
      ⟪p - pStar, cfg.weight i • WithLp.toLp 2 (R i *ᵥ (cfg.bearing p i).ofLp)⟫_ℝ ≤
        -Λ * (cfg.weight i * cfg.distTo p i) + cfg.weight i * cfg.distTo pStar i := by
    intro i
    let yᵢ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (R i *ᵥ (cfg.bearing p i).ofLp)
    have hsplit : p - pStar =
        cfg.distTo pStar i • cfg.bearing pStar i - cfg.distTo p i • cfg.bearing p i := by
      rw [cfg.distTo_smul_bearing pStar i, cfg.distTo_smul_bearing p i, disp_def, disp_def]; abel
    have hexp : ⟪p - pStar, cfg.weight i • yᵢ⟫_ℝ =
        cfg.weight i * cfg.distTo pStar i * ⟪cfg.bearing pStar i, yᵢ⟫_ℝ -
          cfg.weight i * cfg.distTo p i * ⟪cfg.bearing p i, yᵢ⟫_ℝ := by
      rw [real_inner_smul_right, hsplit, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left]; ring
    have hy_norm : ‖yᵢ‖ ≤ 1 := by
      dsimp only [yᵢ]; rw [norm_toLp_mulVec_eq_of_transpose_mul_self (hR_orth i)]
      exact cfg.norm_bearing_le_one p i
    have hfirst : cfg.weight i * cfg.distTo pStar i * ⟪cfg.bearing pStar i, yᵢ⟫_ℝ ≤
        cfg.weight i * cfg.distTo pStar i :=
      mul_le_of_le_one_right (mul_nonneg (cfg.weight_pos i).le (cfg.distTo_nonneg pStar i))
        ((real_inner_le_norm _ _).trans
          (by nlinarith [cfg.norm_bearing_le_one pStar i, norm_nonneg yᵢ]))
    have hquad := (two_mul_le_minEigenvalue_add_transpose_iff (R i) (Λᵢ i)).mp (hΛᵢ i)
      (cfg.bearing p i).ofLp
    have hinner_y : (cfg.bearing p i).ofLp ⬝ᵥ (R i *ᵥ (cfg.bearing p i).ofLp) =
        ⟪cfg.bearing p i, yᵢ⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hΛ_le : Λ ≤ Λᵢ i := Finset.inf'_le _ (Finset.mem_univ i)
    have hsecond : Λ * cfg.distTo p i ≤ cfg.distTo p i * ⟪cfg.bearing p i, yᵢ⟫_ℝ := by
      by_cases hpi : p = cfg.pos i
      · subst hpi; rw [distTo_def, sub_self, norm_zero, mul_zero, zero_mul]
      · have hdot1 : (cfg.bearing p i).ofLp ⬝ᵥ (cfg.bearing p i).ofLp = 1 := by
          have h1 : ‖cfg.bearing p i‖ ^ 2 = 1 := by rw [cfg.norm_bearing_of_ne hpi, one_pow]
          rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial] at h1
        rw [hdot1, mul_one, hinner_y] at hquad
        nlinarith [cfg.distTo_pos_iff.mpr hpi]
    have hw_pos : 0 < cfg.weight i := cfg.weight_pos i
    rw [hexp]; nlinarith
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, cost_def, cost_def]
  simp only [distTo_def, norm_sub_rev]

/-- When `p*` is distinct from all beacons and `R_i` is orthogonal with `2 Λ_i ≤ λ_min(R_i + R_iᵀ)`,
we have `Λ = min_i Λ_i ≤ 1`. -/
theorem inf_eigen_lower_le_one [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    {R : Fin n → Matrix (Fin d) (Fin d) ℝ} (hR_orth : ∀ i, (R i)ᵀ * R i = 1)
    {Λᵢ : Fin n → ℝ}
    (hΛᵢ : ∀ i, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i)).minEigenvalue) :
    Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ ≤ 1 := by
  let i₀ : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
  have hΛ_le : Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ Λᵢ ≤ Λᵢ i₀ :=
    Finset.inf'_le _ (Finset.mem_univ i₀)
  let g₀ := cfg.bearing pStar i₀
  have hg₀_norm : ‖g₀‖ = 1 := cfg.norm_bearing_of_ne (hne i₀)
  have hdot1 : g₀.ofLp ⬝ᵥ g₀.ofLp = 1 := by
    have h1 : ‖g₀‖ ^ 2 = 1 := by rw [hg₀_norm, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hquad := (two_mul_le_minEigenvalue_add_transpose_iff (R i₀) (Λᵢ i₀)).mp (hΛᵢ i₀) g₀.ofLp
  rw [hdot1, mul_one] at hquad
  let y₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (R i₀ *ᵥ g₀.ofLp)
  have hcs : g₀.ofLp ⬝ᵥ (R i₀ *ᵥ g₀.ofLp) ≤ 1 := by
    have h1 : ⟪g₀, y₀⟫_ℝ ≤ ‖g₀‖ * ‖y₀‖ := real_inner_le_norm g₀ y₀
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hg₀_norm,
      show ‖y₀‖ = 1 by dsimp [y₀]; rw [norm_toLp_mulVec_eq_of_transpose_mul_self (hR_orth i₀),
        hg₀_norm], mul_one] at h1
    rwa [dotProduct_comm] at h1
  linarith

/-- **Theorem 2 (Global UUB)** (`autosam.tex:363-384`): under orthogonal rotation errors `R_i(t)`
satisfying `2 Λ_i ≤ λ_min(R_i(t) + R_i(t)ᵀ)` with `Λ = min_i Λ_i > 0`, every solution of Eq. `(17)`
from any initial condition `p(0) ∈ ℝ^d` is uniformly ultimately bounded. -/
theorem uub_of_noisyGradControl_global [NeZero d] (pStar : EuclideanSpace ℝ (Fin d))
    {R : Fin n → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hR_orth : ∀ i t, (R i t)ᵀ * R i t = 1)
    {Λᵢ : Fin n → ℝ}
    (hΛᵢ : ∀ i t, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i t)).minEigenvalue)
    (hΛ_pos :
      0 < Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ) :
    ∃ B > 0, ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)},
      (∀ t ≥ 0, HasDerivAt p (cfg.noisyGradControl (fun i ↦ R i t) (p t)) t) →
      ∃ T ≥ 0, ∀ t ≥ T, ‖p t - pStar‖ ≤ B := by
  let Λ := Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ
  let W := ∑ i : Fin n, cfg.weight i
  let C₀ := ∑ i : Fin n, cfg.weight i * ‖cfg.pos i‖
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ cfg.weight_pos i)
    ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
  have hC₀_nn : 0 ≤ C₀ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (cfg.weight_pos i).le (norm_nonneg _)
  have hcost_star_nn : 0 ≤ cfg.cost pStar :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (cfg.weight_pos i).le (norm_nonneg _)
  let a := Λ * W
  have ha_pos : 0 < a := mul_pos hΛ_pos hW_pos
  let C₁ := Λ * (W * ‖pStar‖ + C₀) + cfg.cost pStar
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let B₀ := (C₁ + 1) / a
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨B₀ + 1, by linarith, fun {p} hp ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖p s - pStar‖ ^ 2
  have hV_deriv : ∀ s ≥ 0,
      HasDerivAt V ⟪p s - pStar, cfg.noisyGradControl (fun i ↦ R i s) (p s)⟫_ℝ s :=
    fun s hs ↦ hasDerivAt_half_norm_sq pStar (hp s hs)
  have hV_cont : ContinuousOn V (Set.Ici (0 : ℝ)) :=
    fun s hs ↦ (hV_deriv s hs).continuousAt.continuousWithinAt
  have hV_nn : ∀ s : ℝ, 0 ≤ V s := fun s ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hV_neg : ∀ s ≥ 0, (1 / 2 : ℝ) * B₀ ^ 2 < V s →
      ⟪p s - pStar, cfg.noisyGradControl (fun i ↦ R i s) (p s)⟫_ℝ ≤ -1 := by
    intro s _ hVs
    have hnorm_gt : B₀ < ‖p s - pStar‖ := by
      have hsq : B₀ ^ 2 < ‖p s - pStar‖ ^ 2 := by dsimp only [V] at hVs; linarith
      nlinarith [norm_nonneg (p s - pStar)]
    have hdrift := cfg.inner_sub_noisyGradControl_le pStar (p s)
      (fun i ↦ hR_orth i s) (fun i ↦ hΛᵢ i s)
    dsimp only at hdrift
    have hcoerc := cfg.cost_ge_sum_weight_mul_norm_sub (p s)
    have htri : ‖p s - pStar‖ ≤ ‖p s‖ + ‖pStar‖ := norm_sub_le (p s) pStar
    have hcost_low : W * (‖p s - pStar‖ - ‖pStar‖) - C₀ ≤ cfg.cost (p s) := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith : ‖p s - pStar‖ - ‖pStar‖ ≤ ‖p s‖)
        hW_pos.le
      linarith
    have hmul_Λ := mul_le_mul_of_nonpos_left hcost_low (neg_nonpos.mpr hΛ_pos.le)
    have hid : -Λ * (W * (‖p s - pStar‖ - ‖pStar‖) - C₀) + cfg.cost pStar =
        -a * ‖p s - pStar‖ + C₁ := by dsimp only [a, C₁]; ring
    have haB : C₁ + 1 < a * ‖p s - pStar‖ := by
      calc C₁ + 1 = a * B₀ := by dsimp only [B₀]; field_simp [ha_pos.ne']
        _ < a * ‖p s - pStar‖ := mul_lt_mul_of_pos_left hnorm_gt ha_pos
    linarith
  have hex_entry : ∃ t₀ ∈ Set.Icc (0 : ℝ) (V 0 + 1), V t₀ ≤ (1 / 2 : ℝ) * B₀ ^ 2 := by
    by_contra hnot; push Not at hnot
    have hT_pos : (0 : ℝ) < V 0 + 1 := by linarith [hV_nn 0]
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope V
      (fun s ↦ ⟪p s - pStar, cfg.noisyGradControl (fun i ↦ R i s) (p s)⟫_ℝ) hT_pos
      (hV_cont.mono fun _ h ↦ h.1)
      (fun s hs ↦ hV_deriv s hs.1.le)
    have hξ_le := hV_neg ξ hξ_mem.1.le (hnot ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩)
    rw [hξ_slope, sub_zero, div_le_iff₀ hT_pos] at hξ_le
    linarith [hV_nn (V 0 + 1)]
  obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := hex_entry
  refine ⟨V 0 + 1, by linarith [hV_nn 0], fun t ht ↦ ?_⟩
  have ht₀_le_t : t₀ ≤ t := ht₀_mem.2.trans ht
  let K := (1 / 2 : ℝ) * (B₀ + 1) ^ 2
  have hhalf_lt : (1 / 2 : ℝ) * B₀ ^ 2 < K := by dsimp only [K]; nlinarith
  have hVt_lt : V t < K := by
    by_contra hge; push Not at hge
    let S : Set ℝ := {s ∈ Set.Icc t₀ t | K ≤ V s}
    have hS_closed : IsClosed S :=
      (hV_cont.mono fun _ (hs : _ ∈ Set.Icc t₀ t) ↦
        ht₀_mem.1.trans hs.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    let tstar := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht₀_le_t, le_rfl⟩, hge⟩ hS_bdd
    have htstar_gt : t₀ < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
      have : K ≤ V t₀ := h0 ▸ htstar_mem.2; linarith
    have hcont_at : ContinuousAt V tstar :=
      (hV_deriv tstar (ht₀_mem.1.trans htstar_mem.1.1)).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at (K - (1 / 2 : ℝ) * B₀ ^ 2)
      (sub_pos.mpr hhalf_lt)
    let t₁ := max t₀ (tstar - δ / 2)
    have ht₁_lt : t₁ < tstar := max_lt htstar_gt (by linarith)
    have ht₁_not : t₁ ∉ S :=
      fun hm ↦ not_lt_of_ge (csInf_le hS_bdd hm) ht₁_lt
    have ht₁_lt_K : V t₁ < K := by
      by_contra hk; exact ht₁_not ⟨⟨le_max_left _ _, ht₁_lt.le.trans htstar_mem.1.2⟩, not_lt.mp hk⟩
    have hsub_gt : ∀ s ∈ Set.Icc t₁ tstar, (1 / 2 : ℝ) * B₀ ^ 2 < V s := by
      intro s hs
      have hdist : dist s tstar < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [hs.1, le_max_right t₀ (tstar - δ / 2)]
      have hVdiff := hδ hdist
      rw [Real.dist_eq] at hVdiff
      linarith [(abs_lt.mp hVdiff).1, htstar_mem.2]
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope V
      (fun s ↦ ⟪p s - pStar, cfg.noisyGradControl (fun i ↦ R i s) (p s)⟫_ℝ) ht₁_lt
      (hV_cont.mono fun s hs ↦ ht₀_mem.1.trans ((le_max_left _ _).trans hs.1))
      (fun s hs ↦ hV_deriv s (ht₀_mem.1.trans ((le_max_left _ _).trans hs.1.le)))
    have hξ_neg := hV_neg ξ (ht₀_mem.1.trans ((le_max_left _ _).trans hξ_mem.1.le))
      (hsub_gt ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩)
    rw [hξ_slope] at hξ_neg
    have hpos_slope : 0 < (V tstar - V t₁) / (tstar - t₁) :=
      div_pos (sub_pos.mpr (lt_of_lt_of_le ht₁_lt_K htstar_mem.2)) (sub_pos.mpr ht₁_lt)
    linarith
  exact le_of_sq_le_sq (by dsimp only [V, K] at hVt_lt; linarith) (by positivity)

/-- **Theorem 2 (Safe-ball invariance and exponential bound)** (`autosam.tex:363-384`):
if `p(0) ∈ B_R` and `2 (1 - Λ) f(p*) / (m Λ) < R²`, then `p(t) ∈ B_R` for all `t ≥ 0` and
`(1/2) ‖p(t) - p*‖² ≤ (1/2) ‖p(0) - p*‖² exp(-m Λ t) + (1 - Λ) f(p*) / (m Λ)`. -/
theorem exp_bound_of_noisyGradControl_mem_safeBall [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε m : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar) (hm : 0 < m)
    (hm_bound : ∀ q ∈ cfg.safeBall pStar ε, m ≤ (cfg.hessianMatrix_isHermitian q).minEigenvalue)
    {R : Fin n → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hR_orth : ∀ i t, (R i t)ᵀ * R i t = 1)
    {Λᵢ : Fin n → ℝ}
    (hΛᵢ : ∀ i t, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i t)).minEigenvalue)
    (hΛ_pos :
      0 < Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ)
    (hsmall :
      2 * (1 - Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ) *
        cfg.cost pStar /
        (m * Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ) <
        (cfg.safeRadius pStar ε) ^ 2)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.noisyGradControl (fun i ↦ R i t) (p t)) t)
    (hp0 : p 0 ∈ cfg.safeBall pStar ε) :
    let Λ := Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ
    (∀ t ≥ 0, p t ∈ cfg.safeBall pStar ε) ∧
      ∀ t ≥ 0, (1 / 2 : ℝ) * ‖p t - pStar‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖p 0 - pStar‖ ^ 2 * Real.exp (-(m * Λ) * t) +
          (1 - Λ) * cfg.cost pStar / (m * Λ) := by
  intro Λ
  have hΛ_le_one : Λ ≤ 1 := cfg.inf_eigen_lower_le_one hne (fun i ↦ hR_orth i 0) (fun i ↦ hΛᵢ i 0)
  have hcost_star_nn : 0 ≤ cfg.cost pStar := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (cfg.weight_pos i).le (norm_nonneg _)
  let rSafe := cfg.safeRadius pStar ε
  have hrSafe_pos : 0 < rSafe := cfg.safeRadius_pos hεR
  let B := rSafe ^ 2 / 2
  have hB_pos : 0 < B := by positivity
  let μ_rate := m * Λ
  have hμ_pos : 0 < μ_rate := mul_pos hm hΛ_pos
  let c_drift := (1 - Λ) * cfg.cost pStar
  have hc_nn : 0 ≤ c_drift := mul_nonneg (sub_nonneg.mpr hΛ_le_one) hcost_star_nn
  have hc_div_lt : c_drift / μ_rate < B := by
    have h1 : 2 * c_drift < rSafe ^ 2 * μ_rate := (div_lt_iff₀ hμ_pos).mp (by
      simpa [c_drift, μ_rate, rSafe, mul_assoc] using hsmall)
    rw [div_lt_iff₀ hμ_pos]; dsimp only [B]; linarith
  have hpStar_mem : pStar ∈ cfg.safeBall pStar ε := by
    rw [safeBall_def, Metric.mem_ball, dist_self]; exact hrSafe_pos
  let V : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖p s - pStar‖ ^ 2
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt V ⟪p s - pStar, cfg.noisyGradControl (fun i ↦ R i s) (p s)⟫_ℝ
        (Set.Ici s) s :=
    fun s hs ↦ (hasDerivAt_half_norm_sq pStar (hp s hs)).hasDerivWithinAt
  have hVcont : ContinuousOn V (Set.Ici (0 : ℝ)) := fun s hs ↦
    (hasDerivAt_half_norm_sq pStar (hp s hs)).continuousAt.continuousWithinAt
  have hV_lt_iff : ∀ q : EuclideanSpace ℝ (Fin d),
      q ∈ cfg.safeBall pStar ε ↔ (1 / 2 : ℝ) * ‖q - pStar‖ ^ 2 < B := by
    intro q; rw [safeBall_def, Metric.mem_ball, dist_eq_norm]
    refine ⟨fun hq ↦ ?_, fun hV ↦ ?_⟩
    · dsimp only [B, rSafe]; nlinarith [norm_nonneg (q - pStar)]
    · dsimp only [B, rSafe] at hV; nlinarith [norm_nonneg (q - pStar)]
  have hV0_lt : V 0 < B := (hV_lt_iff (p 0)).mp hp0
  have hstep : ∀ s ≥ 0, p s ∈ cfg.safeBall pStar ε →
      ⟪p s - pStar, cfg.noisyGradControl (fun i ↦ R i s) (p s)⟫_ℝ ≤ -μ_rate * V s + c_drift := by
    intro s _ hps
    have hdrift := cfg.inner_sub_noisyGradControl_le pStar (p s)
      (fun i ↦ hR_orth i s) (fun i ↦ hΛᵢ i s)
    dsimp only at hdrift
    have hsc := cfg.cost_sub_cost_ge_of_mem_safeBall hε0 hm_bound hps hpStar_mem
    rw [heq] at hsc; simp only [neg_zero, inner_zero_left, add_zero] at hsc
    have hmul_Λ := mul_le_mul_of_nonpos_left hsc (neg_nonpos.mpr hΛ_pos.le)
    have hid : -Λ * (cfg.cost pStar + (m / 2) * ‖p s - pStar‖ ^ 2) + cfg.cost pStar =
        -μ_rate * V s + c_drift := by dsimp only [μ_rate, V, c_drift]; ring
    linarith
  have hall_in : ∀ t ≥ 0, p t ∈ cfg.safeBall pStar ε := by
    intro t ht; rw [hV_lt_iff]; by_contra hnot; push Not at hnot
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | B ≤ V s}
    have hS_closed : IsClosed S :=
      (hVcont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let tstar := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩ hS_bdd
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
      have : B ≤ V 0 := h0 ▸ htstar_mem.2; linarith
    have hlt_before : ∀ s ∈ Set.Ico (0 : ℝ) tstar, V s < B := fun s hs ↦ by
      by_contra hge; push Not at hge
      linarith [csInf_le hS_bdd (show s ∈ S from ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, hge⟩),
        hs.2]
    let M₀ := max (V 0) (c_drift / μ_rate)
    have hM₀_lt : M₀ < B := max_lt hV0_lt hc_div_lt
    have hbound_ico : ∀ s ∈ Set.Ico (0 : ℝ) tstar, V s ≤ M₀ := fun s hs ↦ by
      have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hμ_pos
        (hVcont.mono fun _ hr ↦ hr.1) (fun r hr ↦ hVd r hr.1)
        (fun r hr ↦ hstep r hr.1 ((hV_lt_iff (p r)).mpr (hlt_before r hr))) hs
      have hexp_nn : 0 ≤ Real.exp (-μ_rate * s) := (Real.exp_pos _).le
      have hexp_le : Real.exp (-μ_rate * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have h1 := mul_le_mul_of_nonneg_right (le_max_left (V 0) (c_drift / μ_rate)) hexp_nn
      have h2 := mul_le_mul_of_nonneg_right (le_max_right (V 0) (c_drift / μ_rate))
        (sub_nonneg.mpr hexp_le)
      linarith
    have hne_bot : (𝓝[Set.Ico (0 : ℝ) tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    have htstar_le : V tstar ≤ M₀ :=
      le_of_tendsto ((hVcont tstar htstar_mem.1.1).mono_left
        (nhdsWithin_mono tstar Set.Ico_subset_Ici_self))
        (eventually_nhdsWithin_of_forall hbound_ico)
    linarith [htstar_mem.2]
  refine ⟨hall_in, fun t ht ↦ ?_⟩
  have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ_pos hVcont hVd
    (fun s hs ↦ hstep s hs (hall_in s hs)) ht
  have hexp_pos : 0 < Real.exp (-μ_rate * t) := Real.exp_pos _
  have hc_div_nn : 0 ≤ c_drift / μ_rate := div_nonneg hc_nn hμ_pos.le
  dsimp only [V, μ_rate, c_drift] at haff; nlinarith

/-- **Theorem 2 (Safe-ball UUB bound)** (`autosam.tex:381-383`): under the hypotheses of
`exp_bound_of_noisyGradControl_mem_safeBall` with `Λ < 1` and `μ ∈ (0, 1)`, there exists
`T ≥ 0` such that `‖p(t) - p*‖ ≤ √(2 (1 - Λ) f(p*) / ((1 - μ) m Λ))` for all `t ≥ T`. -/
theorem uub_of_noisyGradControl_safeBall [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε m μ : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar) (hm : 0 < m)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hm_bound : ∀ q ∈ cfg.safeBall pStar ε, m ≤ (cfg.hessianMatrix_isHermitian q).minEigenvalue)
    {R : Fin n → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hR_orth : ∀ i t, (R i t)ᵀ * R i t = 1)
    {Λᵢ : Fin n → ℝ}
    (hΛᵢ : ∀ i t, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i t)).minEigenvalue)
    (hΛ_pos :
      0 < Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ)
    (hΛ_lt :
      Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ < 1)
    (hsmall :
      2 * (1 - Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ) *
        cfg.cost pStar /
        (m * Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ) <
        (cfg.safeRadius pStar ε) ^ 2)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.noisyGradControl (fun i ↦ R i t) (p t)) t)
    (hp0 : p 0 ∈ cfg.safeBall pStar ε) :
    let Λ := Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ
    ∃ T ≥ 0, ∀ t ≥ T,
      ‖p t - pStar‖ ≤ Real.sqrt (2 * (1 - Λ) * cfg.cost pStar / ((1 - μ) * m * Λ)) := by
  intro Λ
  obtain ⟨_, hexp⟩ := cfg.exp_bound_of_noisyGradControl_mem_safeBall hne heq hε0 hεR hm hm_bound
    hR_orth hΛᵢ hΛ_pos hsmall hp hp0
  have hcost_pos : 0 < cfg.cost pStar := Finset.sum_pos
    (fun i _ ↦ mul_pos (cfg.weight_pos i) (norm_pos_iff.mpr (sub_ne_zero.mpr (hne i))))
    ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
  let μ_rate := m * Λ
  have hμ_rate_pos : 0 < μ_rate := mul_pos hm hΛ_pos
  let c_drift := (1 - Λ) * cfg.cost pStar
  have hc_pos : 0 < c_drift := mul_pos (sub_pos.mpr hΛ_lt) hcost_pos
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  let η := (μ / (1 - μ)) * (c_drift / μ_rate)
  have hη_pos : 0 < η := mul_pos (div_pos hμ.1 h1μ_pos) (div_pos hc_pos hμ_rate_pos)
  let V₀ := (1 / 2 : ℝ) * ‖p 0 - pStar‖ ^ 2
  have hV₀_nn : 0 ≤ V₀ := mul_nonneg (by norm_num) (sq_nonneg _)
  refine ⟨max 0 (Real.log ((V₀ + 1) / η) / μ_rate), le_max_left _ _, fun t ht ↦ ?_⟩
  have hVt := hexp t ((le_max_left 0 _).trans ht)
  have hlog_le : Real.log ((V₀ + 1) / η) ≤ μ_rate * t := by
    have h1 := (div_le_iff₀ hμ_rate_pos).mp ((le_max_right 0 _).trans ht)
    linarith [show t * μ_rate = μ_rate * t by ring]
  have hexp_bound : V₀ * Real.exp (-μ_rate * t) ≤ η := by
    have hlog := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos (by linarith) hη_pos)] at hlog
    have h2 : V₀ + 1 ≤ η * Real.exp (μ_rate * t) := by
      linarith [(div_le_iff₀ hη_pos).mp hlog,
        show Real.exp (μ_rate * t) * η = η * Real.exp (μ_rate * t) by ring]
    calc
      V₀ * Real.exp (-μ_rate * t)
          ≤ (η * Real.exp (μ_rate * t)) * Real.exp (-μ_rate * t) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = η * (Real.exp (μ_rate * t) * Real.exp (-μ_rate * t)) := mul_assoc _ _ _
      _ = η := by
            rw [← Real.exp_add, show μ_rate * t + -μ_rate * t = 0 by ring, Real.exp_zero, mul_one]
  have hsum_eq : η + c_drift / μ_rate = c_drift / ((1 - μ) * m * Λ) := by
    dsimp only [η, μ_rate, c_drift]; field_simp [h1μ_pos.ne', hm.ne', hΛ_pos.ne']; ring
  have hsq : ‖p t - pStar‖ ^ 2 ≤ 2 * (1 - Λ) * cfg.cost pStar / ((1 - μ) * m * Λ) := by
    have hVt' : (1 / 2 : ℝ) * ‖p t - pStar‖ ^ 2 ≤ c_drift / ((1 - μ) * m * Λ) := by
      dsimp only [V₀, μ_rate, c_drift] at hexp_bound hsum_eq; linarith
    have hmul2 : ‖p t - pStar‖ ^ 2 ≤ 2 * (c_drift / ((1 - μ) * m * Λ)) := by linarith
    convert hmul2 using 1; dsimp only [c_drift]; ring
  exact Real.le_sqrt_of_sq_le hsq

/-- **Theorem 2** (safe-ball invariance & exponential bound) specialized to
`cfg.fermatWeberPoint hsub`. -/
theorem exp_bound_fermatWeberPoint_of_noisyGradControl_mem_safeBall [NeZero d]
    (hsub : cfg.SubgradientCondition) {ε m : ℝ} (hε0 : 0 < ε)
    (hεR : ε < cfg.minEqDist (cfg.fermatWeberPoint hsub)) (hm : 0 < m)
    (hm_bound : ∀ q ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε,
      m ≤ (cfg.hessianMatrix_isHermitian q).minEigenvalue)
    {R : Fin n → ℝ → Matrix (Fin d) (Fin d) ℝ} (hR_orth : ∀ i t, (R i t)ᵀ * R i t = 1)
    {Λᵢ : Fin n → ℝ}
    (hΛᵢ : ∀ i t, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i t)).minEigenvalue)
    (hΛ_pos :
      0 < Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ)
    (hsmall :
      2 * (1 - Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ) *
        cfg.cost (cfg.fermatWeberPoint hsub) /
        (m * Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ) <
        (cfg.safeRadius (cfg.fermatWeberPoint hsub) ε) ^ 2)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.noisyGradControl (fun i ↦ R i t) (p t)) t)
    (hp0 : p 0 ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε) :
    let pStar := cfg.fermatWeberPoint hsub
    let Λ := Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ
    (∀ t ≥ 0, p t ∈ cfg.safeBall pStar ε) ∧
      ∀ t ≥ 0, (1 / 2 : ℝ) * ‖p t - pStar‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖p 0 - pStar‖ ^ 2 * Real.exp (-(m * Λ) * t) +
          (1 - Λ) * cfg.cost pStar / (m * Λ) :=
  cfg.exp_bound_of_noisyGradControl_mem_safeBall (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hε0 hεR hm hm_bound hR_orth hΛᵢ hΛ_pos hsmall
    hp hp0

/-- **Theorem 2** (safe-ball UUB) specialized to `cfg.fermatWeberPoint hsub`. -/
theorem uub_fermatWeberPoint_of_noisyGradControl_safeBall [NeZero d]
    (hsub : cfg.SubgradientCondition) {ε m μ : ℝ} (hε0 : 0 < ε)
    (hεR : ε < cfg.minEqDist (cfg.fermatWeberPoint hsub)) (hm : 0 < m)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hm_bound : ∀ q ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε,
      m ≤ (cfg.hessianMatrix_isHermitian q).minEigenvalue)
    {R : Fin n → ℝ → Matrix (Fin d) (Fin d) ℝ} (hR_orth : ∀ i t, (R i t)ᵀ * R i t = 1)
    {Λᵢ : Fin n → ℝ}
    (hΛᵢ : ∀ i t, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i t)).minEigenvalue)
    (hΛ_pos :
      0 < Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ)
    (hΛ_lt :
      Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ < 1)
    (hsmall :
      2 * (1 - Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ) *
        cfg.cost (cfg.fermatWeberPoint hsub) /
        (m * Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ) <
        (cfg.safeRadius (cfg.fermatWeberPoint hsub) ε) ^ 2)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.noisyGradControl (fun i ↦ R i t) (p t)) t)
    (hp0 : p 0 ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε) :
    let pStar := cfg.fermatWeberPoint hsub
    let Λ := Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ Λᵢ
    ∃ T ≥ 0, ∀ t ≥ T,
      ‖p t - pStar‖ ≤ Real.sqrt (2 * (1 - Λ) * cfg.cost pStar / ((1 - μ) * m * Λ)) :=
  cfg.uub_of_noisyGradControl_safeBall (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hε0 hεR hm hμ hm_bound hR_orth hΛᵢ hΛ_pos hΛ_lt
    hsmall hp hp0

end BeaconConfig

end Papers.arxiv_2410_18470
