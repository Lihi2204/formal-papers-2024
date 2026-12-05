module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On saturation of the
   discrepancy principle for nonlinear Tikhonov regularization in Hilbert spaces",
   arXiv:2405.08269, https://arxiv.org/abs/2405.08269. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08269.Defs
public import Papers.arxiv_2405_08269.Linearized
public import Papers.arxiv_2405_08269.TaylorEstimates
public import Papers.arxiv_2405_08269.Spectral

/-!
# Saturation Theorems for Morozov's and the Sequential Discrepancy Principles

This module formalizes the main saturation theorems of Qinian Jin's paper
*On saturation of the discrepancy principle for nonlinear Tikhonov regularization in Hilbert
spaces* (`arXiv:2405.08269`):

* `Papers.arxiv_2405_08269.saturation_of_rangeCondition` (Theorem 2):
  saturation of Morozov's discrepancy principle (and any parameter choice satisfying
  `‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta` with `tau > 0`) under the
  local Fréchet-derivative range condition (`SatisfiesRangeCondition`) and accumulation of
  positive spectrum of `A A*` at `0`.
* `Papers.arxiv_2405_08269.eventually_residual_le_of_isTikhonovMinimizer`,
  `Papers.arxiv_2405_08269.exists_sequentialDiscrepancyPrinciple_of_eventually_le`,
  `Papers.arxiv_2405_08269.exists_sequentialDiscrepancyPrinciple`, and
  `Papers.arxiv_2405_08269.saturation_sequentialDP_of_rangeCondition` (Rule 2):
  eventual residual bound, well-definedness directly from Tikhonov minimizers, and saturation of
  the sequential discrepancy principle on `{alpha0 * gamma ^ j | j : ℕ}` under
  `SatisfiesRangeCondition`.
* `Papers.arxiv_2405_08269.saturation_compact_infiniteRank` (Theorem 1):
  Scherzer's saturation theorem for compact infinite-rank `F'(xDag)` (strengthened to `tau > 0`
  under `SatisfiesRangeCondition` alone) deduced from
  `exists_pos_mem_spectrum_tendsto_zero_of_isCompactOperator` and `saturation_of_rangeCondition`.
* `Papers.arxiv_2405_08269.saturation_of_lipschitzFDeriv_of_le` and
  `Papers.arxiv_2405_08269.saturation_of_lipschitzFDeriv_SDP`: saturation under local
  Lipschitz continuity of `F'` (`SatisfiesLipschitzFDeriv`) for any parameter choice satisfying
  `‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta` (in particular Rule 2) with
  `tau > 0`, without needing a source condition.
* `Papers.arxiv_2405_08269.saturation_of_lipschitzFDeriv_DP` and
  `Papers.arxiv_2405_08269.saturation_of_lipschitzFDeriv` (Theorem 4):
  saturation under `SatisfiesLipschitzFDeriv` and the source condition
  `xDag - xStar = (F' xDag).adjoint u` with `L * ‖u‖ < 1`, for Morozov's discrepancy principle or
  the sequential discrepancy principle with `tau > 1`.

## Source correspondence

* Theorem 1 (`\label{thm:os}`, `main.tex`, lines 167–177 & 211–213):
  `saturation_compact_infiniteRank`.
* Theorem 2 (`\label{TRH.thm1}`, `main.tex`, lines 215–363):
  `saturation_of_rangeCondition`.
* Rule 2 (`\label{SDP}`, `main.tex`, lines 368–385):
  `eventually_residual_le_of_isTikhonovMinimizer`,
  `exists_sequentialDiscrepancyPrinciple_of_eventually_le`,
  `exists_sequentialDiscrepancyPrinciple`,
  `saturation_sequentialDP_of_rangeCondition`.
* Theorem 4 (`\label{SMD:thm2}`, `main.tex`, lines 418–480):
  `saturation_of_lipschitzFDeriv_of_le`, `saturation_of_lipschitzFDeriv_DP`,
  `saturation_of_lipschitzFDeriv_SDP`, `saturation_of_lipschitzFDeriv`.
-/

public section

namespace Papers.arxiv_2405_08269

open Filter Topology
open scoped InnerProductSpace

section RateTransfer

private theorem hasUniformRateLittleOSqrt_of_eventually_le_mul
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {xReg₁ xReg₂ : ℝ → Y → X} {alpha : ℝ → Y → ℝ} {y : Y} {xDag : X}
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      ‖xReg₂ (alpha delta yDelta) yDelta - xDag‖ ≤
        C * ‖xReg₁ (alpha delta yDelta) yDelta - xDag‖)
    (hrate : HasUniformRateLittleOSqrt xReg₁ alpha y xDag) :
    HasUniformRateLittleOSqrt xReg₂ alpha y xDag := by
  rw [hasUniformRateLittleOSqrt_iff] at hrate ⊢
  intro ε hε
  set ε' : ℝ := ε / (C + 1)
  have hC1 : 0 < C + 1 := by linarith
  have hε' : 0 < ε' := div_pos hε hC1
  filter_upwards [self_mem_nhdsWithin, hbound, hrate ε' hε'] with delta (hdelta : 0 < delta) hb hr
  intro yDelta hy
  calc ‖xReg₂ (alpha delta yDelta) yDelta - xDag‖
      ≤ C * ‖xReg₁ (alpha delta yDelta) yDelta - xDag‖ := hb yDelta hy
    _ ≤ C * (ε' * Real.sqrt delta) :=
        mul_le_mul_of_nonneg_left (hr yDelta hy) hC
    _ ≤ (C + 1) * (ε' * Real.sqrt delta) := by
        have hnonneg : 0 ≤ ε' * Real.sqrt delta := by positivity
        nlinarith
    _ = ε * Real.sqrt delta := by
        dsimp only [ε']
        field_simp [hC1.ne']

private theorem eventually_mem_ball_of_hasUniformRateLittleOSqrt
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {xReg : ℝ → Y → X} {alpha : ℝ → Y → ℝ} {y : Y} {xDag : X} {rho : ℝ}
    (hrho : 0 < rho) (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      xReg (alpha delta yDelta) yDelta ∈ Metric.ball xDag rho := by
  have hrate1 := (hasUniformRateLittleOSqrt_iff xReg alpha y xDag).1 hrate 1 zero_lt_one
  have hsmall_sqrt : ∀ᶠ delta in 𝓝[>] (0 : ℝ), Real.sqrt delta < rho := by
    have hcont : ContinuousWithinAt Real.sqrt (Set.Ioi (0 : ℝ)) 0 :=
      Real.continuous_sqrt.continuousWithinAt
    have hnhds : Set.Iio rho ∈ 𝓝 (Real.sqrt 0) := by
      rw [Real.sqrt_zero]
      exact Iio_mem_nhds hrho
    exact hcont hnhds
  filter_upwards [self_mem_nhdsWithin, hrate1, hsmall_sqrt] with
    delta (hdelta : 0 < delta) hr hsq yDelta hy_ball
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖xReg (alpha delta yDelta) yDelta - xDag‖
      ≤ 1 * Real.sqrt delta := hr yDelta hy_ball
    _ = Real.sqrt delta := one_mul _
    _ < rho := hsq

private theorem exists_shifted_tail {lam : ℕ → ℝ} {S : Set ℝ} {P Q : ℝ → Prop}
    (hlam_pos : ∀ k : ℕ, 0 < lam k) (hlam_mem : ∀ k : ℕ, lam k ∈ S)
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hP : ∀ᶠ delta in 𝓝[>] (0 : ℝ), P delta) (hQ : ∀ᶠ delta in 𝓝[>] (0 : ℝ), Q delta) :
    ∃ lam' : ℕ → ℝ,
      (∀ k : ℕ, 0 < lam' k) ∧
      (∀ k : ℕ, lam' k ∈ S) ∧
      Tendsto lam' atTop (𝓝 0) ∧
      (∀ k : ℕ, P (lam' k) ∧ Q (lam' k)) := by
  rw [eventually_nhdsWithin_iff] at hP hQ
  have hev : ∀ᶠ k : ℕ in atTop, P (lam k) ∧ Q (lam k) := by
    filter_upwards [hlam_lim.eventually hP, hlam_lim.eventually hQ] with k hk1 hk2
    exact ⟨hk1 (hlam_pos k), hk2 (hlam_pos k)⟩
  rcases eventually_atTop.1 hev with ⟨N0, hN0⟩
  exact ⟨fun k ↦ lam (k + N0), fun k ↦ hlam_pos (k + N0), fun k ↦ hlam_mem (k + N0),
    hlam_lim.comp (tendsto_add_atTop_nat N0), fun k ↦ hN0 (k + N0) (Nat.le_add_left N0 k)⟩

private theorem eventually_residual_le_of_sdp {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {F : X → Y} {domF : Set X} {xStar : X} {y : Y} {tau alpha0 gamma : ℝ}
    {xReg : ℝ → Y → X} {alpha : ℝ → Y → ℝ}
    (ha0 : 0 < alpha0) (hg0 : 0 < gamma)
    (hsdp : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      SatisfiesSequentialDiscrepancyPrinciple F xReg tau alpha0 gamma delta yDelta
        (alpha delta yDelta)) :
    ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      0 < alpha delta yDelta ∧
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      ‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta := by
  filter_upwards [hsdp] with delta hd yDelta hy_ball
  rcases hd yDelta hy_ball with ⟨hmin_d, hsdp_d⟩
  rw [satisfiesSequentialDiscrepancyPrinciple_iff] at hsdp_d
  exact ⟨sequentialGrid_pos ha0 hg0 hsdp_d.1, hmin_d, hsdp_d.2.1⟩

end RateTransfer

section RangeConditionSaturation

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Theorem 2**: under `SatisfiesRangeCondition`, if `0 < lam k` lies in
`spectrum ℝ ((F' xDag).comp (F' xDag).adjoint)` with `lam k → 0`, `tau > 0`, and for small
`delta > 0` and all `‖yDelta - y‖ ≤ delta` the parameter `alpha delta yDelta > 0` satisfies
`‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta` with worst-case convergence
rate `o(delta^(1/2))` (`HasUniformRateLittleOSqrt`), then `xDag = xStar`. -/
theorem saturation_of_rangeCondition {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag : X} {y : Y} {rho kappa0 tau : ℝ}
    (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) {lam : ℕ → ℝ}
    (hmin_norm : IsMinNormSolution F domF y xStar xDag)
    (hrc : SatisfiesRangeCondition F F' domF xDag rho kappa0)
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_mem : ∀ k : ℕ, lam k ∈ spectrum ℝ ((F' xDag).comp (F' xDag).adjoint))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (htau : 0 < tau)
    (hreg : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      0 < alpha delta yDelta ∧
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      ‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta)
    (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    xDag = xStar := by
  have hy : F xDag = y := ((isMinNormSolution_iff F domF y xStar xDag).1 hmin_norm).2.1
  have hrc' := (satisfiesRangeCondition_iff F F' domF xDag rho kappa0).1 hrc
  rcases hrc' with ⟨hrho, hkappa0, hdom, hfderiv_ball, _⟩
  set A : X →L[ℝ] Y := F' xDag
  set C0 : ℝ := (3 * rho / 2 + ‖xStar - xDag‖) * kappa0
  have hC0 : 0 ≤ C0 := by positivity
  have hev_ball := eventually_mem_ball_of_hasUniformRateLittleOSqrt hrho hrate
  -- Transfer the `o(delta^(1/2))` rate from `xReg` to `linearizedMinimizer`.
  have hlin_bound :
      ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
        ‖linearizedMinimizer A xStar xDag y yDelta (alpha delta yDelta) - xDag‖ ≤
          (1 + C0) * ‖xReg (alpha delta yDelta) yDelta - xDag‖ := by
    filter_upwards [hreg, hev_ball] with delta hreg_d hball_d yDelta hy_ball
    rcases hreg_d yDelta hy_ball with ⟨halpha_pos, hmin_d, _⟩
    have hx_ball := hball_d yDelta hy_ball
    have heuler :=
      euler_equation_of_isTikhonovMinimizer hdom hx_ball hmin_d (hfderiv_ball _ hx_ball)
    exact (sub_linearizedMinimizer_norm_le_of_rangeCondition hrc hy halpha_pos hx_ball heuler).2
  have hrate_lin :
      HasUniformRateLittleOSqrt
        (fun a yd ↦ linearizedMinimizer A xStar xDag y yd a) alpha y xDag :=
    hasUniformRateLittleOSqrt_of_eventually_le_mul (by positivity) hlin_bound hrate
  rcases exists_shifted_tail hlam_pos hlam_mem hlam_lim hreg hev_ball with
    ⟨lam', hlam'_pos, hlam'_mem, hlam'_lim, htail⟩
  have halpha'_pos :
      ∀ k : ℕ, ∀ yDelta : Y, ‖yDelta - y‖ ≤ lam' k → 0 < alpha (lam' k) yDelta :=
    fun k yDelta hy_ball ↦ ((htail k).1 yDelta hy_ball).1
  -- Apply the linearized divergence theorem to obtain `ySeq` with `alpha_k / lam'_k → ∞`.
  rcases tendsto_alpha_div_delta_atTop_of_linearized_rate A xStar xDag y alpha
    hlam'_pos hlam'_mem hlam'_lim halpha'_pos hrate_lin with ⟨ySeq, hySeq_norm, hdiv_atTop⟩
  set xSeq : ℕ → X := fun k ↦ xReg (alpha (lam' k) (ySeq k)) (ySeq k)
  -- Show `xSeq k → xStar` using the Euler equation and uniform derivative bound `C1`.
  set C1 : ℝ := ‖F' xDag‖ * (1 + kappa0 * rho)
  have hC1 : 0 ≤ C1 := by positivity
  have hlim_xStar : Tendsto xSeq atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_k :
        ∀ k : ℕ, ‖xSeq k - xStar‖ ≤ (C1 * tau) / (alpha (lam' k) (ySeq k) / lam' k) := by
      intro k
      rcases (htail k).1 (ySeq k) (hySeq_norm k) with ⟨ha_pos, hmin_k, hres_k⟩
      have hx_ball := (htail k).2 (ySeq k) (hySeq_norm k)
      have heuler :=
        euler_equation_of_isTikhonovMinimizer hdom hx_ball hmin_k (hfderiv_ball _ hx_ball)
      set ak := alpha (lam' k) (ySeq k)
      have hx_eq : xSeq k - xStar = -(ak⁻¹ • (F' (xSeq k)).adjoint (F (xSeq k) - ySeq k)) := by
        have h1 : ak • (xSeq k - xStar) = -((F' (xSeq k)).adjoint (F (xSeq k) - ySeq k)) :=
          eq_neg_of_add_eq_zero_right heuler
        calc xSeq k - xStar
            = ak⁻¹ • (ak • (xSeq k - xStar)) := by
              rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
          _ = -(ak⁻¹ • (F' (xSeq k)).adjoint (F (xSeq k) - ySeq k)) := by
              rw [h1, smul_neg]
      have hfderiv_norm : ‖(F' (xSeq k)).adjoint‖ ≤ C1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact fderiv_opNorm_le_of_rangeCondition hrc hx_ball
      calc ‖xSeq k - xStar‖
          = ‖-(ak⁻¹ • (F' (xSeq k)).adjoint (F (xSeq k) - ySeq k))‖ := by rw [hx_eq]
        _ = ak⁻¹ * ‖(F' (xSeq k)).adjoint (F (xSeq k) - ySeq k)‖ := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha_pos.le)]
        _ ≤ ak⁻¹ * (‖(F' (xSeq k)).adjoint‖ * ‖F (xSeq k) - ySeq k‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_nonneg.2 ha_pos.le)
        _ ≤ ak⁻¹ * (C1 * (tau * lam' k)) := by
            gcongr
        _ = (C1 * tau) / (ak / lam' k) := by
            have hlk : lam' k ≠ 0 := (hlam'_pos k).ne'
            field_simp [ha_pos.ne', hlk]
    have ht0 : Tendsto (fun k : ℕ ↦ (C1 * tau) / (alpha (lam' k) (ySeq k) / lam' k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdiv_atTop
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound_k ht0
  -- Also `xSeq k → xDag` by `hrate`.
  have hlim_xDag : Tendsto xSeq atTop (𝓝 xDag) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrate1 := (hasUniformRateLittleOSqrt_iff xReg alpha y xDag).1 hrate 1 zero_lt_one
    rw [eventually_nhdsWithin_iff] at hrate1
    have hev1 : ∀ᶠ k : ℕ in atTop, ‖xSeq k - xDag‖ ≤ Real.sqrt (lam' k) := by
      filter_upwards [hlam'_lim.eventually hrate1] with k hk
      simpa [xSeq] using hk (hlam'_pos k) (ySeq k) (hySeq_norm k)
    have hsqrt0 : Tendsto (fun k : ℕ ↦ Real.sqrt (lam' k)) atTop (𝓝 0) := by
      have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
      rw [← h0]
      exact (Real.continuous_sqrt.tendsto 0).comp hlam'_lim
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev1 hsqrt0
  exact tendsto_nhds_unique hlim_xDag hlim_xStar

end RangeConditionSaturation

section SequentialDPWellDefinedness

/-- Eventual residual bound for Tikhonov minimizers as `a → 0⁺`: if `xDag ∈ domF` satisfies
`F xDag = y` with `‖yDelta - y‖ ≤ delta` and `xReg a yDelta` minimizes the Tikhonov functional
for small `a > 0`, then for every `ε > 0`, `‖F (xReg a yDelta) - yDelta‖ ≤ delta + ε` holds
eventually as `a → 0⁺`. -/
theorem eventually_residual_le_of_isTikhonovMinimizer
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {F : X → Y} {domF : Set X} {xStar xDag : X} {y yDelta : Y}
    (xReg : ℝ → Y → X) {delta ε : ℝ}
    (hxDag_dom : xDag ∈ domF) (hy : F xDag = y)
    (hdelta : 0 ≤ delta) (hyDelta : ‖yDelta - y‖ ≤ delta) (hε : 0 < ε)
    (hmin : ∀ᶠ a in 𝓝[>] (0 : ℝ), IsTikhonovMinimizer F domF xStar yDelta a (xReg a yDelta)) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖F (xReg a yDelta) - yDelta‖ ≤ delta + ε := by
  have hsmall :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), delta ^ 2 + a * ‖xDag - xStar‖ ^ 2 ≤ (delta + ε) ^ 2 := by
    have hcont :
        ContinuousWithinAt (fun a : ℝ ↦ delta ^ 2 + a * ‖xDag - xStar‖ ^ 2) (Set.Ioi (0 : ℝ)) 0 :=
      (continuous_const.add (continuous_id'.mul continuous_const)).continuousWithinAt
    have hlt : delta ^ 2 + 0 * ‖xDag - xStar‖ ^ 2 < (delta + ε) ^ 2 := by nlinarith
    exact hcont (Iic_mem_nhds hlt)
  filter_upwards [self_mem_nhdsWithin, hmin, hsmall] with a (ha : 0 < a) hmin_a hsm
  have hJle := ((isTikhonovMinimizer_iff F domF xStar yDelta a (xReg a yDelta)).1 hmin_a).2
    xDag hxDag_dom
  simp only [tikhonovFunctional_apply, hy] at hJle
  have hy_sq : ‖y - yDelta‖ ^ 2 ≤ delta ^ 2 := by
    rw [norm_sub_rev]
    exact (sq_le_sq₀ (norm_nonneg _) hdelta).2 hyDelta
  have hpen : 0 ≤ a * ‖xReg a yDelta - xStar‖ ^ 2 := by positivity
  have hres_sq : ‖F (xReg a yDelta) - yDelta‖ ^ 2 ≤ (delta + ε) ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 hres_sq

/-- **Remark on Rule 2**: if `0 < alpha0`, `0 < gamma`, `gamma < 1`, and
`‖F (xReg a yDelta) - yDelta‖ ≤ tau * delta` holds for all sufficiently small `a > 0`, then there
exists `alpha` satisfying
`SatisfiesSequentialDiscrepancyPrinciple F xReg tau alpha0 gamma delta yDelta alpha`. -/
theorem exists_sequentialDiscrepancyPrinciple_of_eventually_le
    {X Y : Type*} [NormedAddCommGroup Y] {F : X → Y}
    (xReg : ℝ → Y → X) {tau alpha0 gamma delta : ℝ} {yDelta : Y}
    (ha0 : 0 < alpha0) (hg0 : 0 < gamma) (hg1 : gamma < 1)
    (hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖F (xReg a yDelta) - yDelta‖ ≤ tau * delta) :
    ∃ alpha : ℝ,
      SatisfiesSequentialDiscrepancyPrinciple F xReg tau alpha0 gamma delta yDelta alpha := by
  have hgeom_lim : Tendsto (fun j : ℕ ↦ alpha0 * gamma ^ j) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hg0.le hg1)
  have hgeom_pos : ∀ j : ℕ, 0 < alpha0 * gamma ^ j := fun j ↦ mul_pos ha0 (pow_pos hg0 j)
  rw [eventually_nhdsWithin_iff] at hsmall
  have hex_j : ∃ j : ℕ, ‖F (xReg (alpha0 * gamma ^ j) yDelta) - yDelta‖ ≤ tau * delta := by
    have hev := hgeom_lim.eventually hsmall
    rcases hev.exists with ⟨j, hj⟩
    exact ⟨j, hj (hgeom_pos j)⟩
  classical
  let j0 : ℕ := Nat.find hex_j
  refine ⟨alpha0 * gamma ^ j0, ?_⟩
  rw [satisfiesSequentialDiscrepancyPrinciple_iff]
  refine ⟨(mem_sequentialGrid_iff alpha0 gamma _).2 ⟨j0, rfl⟩, Nat.find_spec hex_j, ?_⟩
  intro beta hbeta hlt
  rcases (mem_sequentialGrid_iff alpha0 gamma beta).1 hbeta with ⟨m, rfl⟩
  have hm_lt : m < j0 := by
    by_contra hge
    push Not at hge
    have hpow : gamma ^ m ≤ gamma ^ j0 := pow_le_pow_of_le_one hg0.le hg1.le hge
    have hle : alpha0 * gamma ^ m ≤ alpha0 * gamma ^ j0 :=
      mul_le_mul_of_nonneg_left hpow ha0.le
    linarith
  by_contra hle_tau
  push Not at hle_tau
  exact Nat.find_min hex_j hm_lt hle_tau

/-- **Well-definedness of Rule 2**: if `xDag ∈ domF` solves `F xDag = y`,
`‖yDelta - y‖ ≤ delta` with `0 < delta`, `1 < tau`, `0 < alpha0`, `0 < gamma < 1`, and
`xReg a yDelta` is a Tikhonov minimizer for sufficiently small `a > 0`, then there exists `alpha`
satisfying `SatisfiesSequentialDiscrepancyPrinciple F xReg tau alpha0 gamma delta yDelta alpha`. -/
theorem exists_sequentialDiscrepancyPrinciple
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {F : X → Y} {domF : Set X} {xStar xDag : X} {y yDelta : Y}
    (xReg : ℝ → Y → X) {tau alpha0 gamma delta : ℝ}
    (hxDag_dom : xDag ∈ domF) (hy : F xDag = y)
    (hdelta : 0 < delta) (hyDelta : ‖yDelta - y‖ ≤ delta)
    (htau : 1 < tau) (ha0 : 0 < alpha0) (hg0 : 0 < gamma) (hg1 : gamma < 1)
    (hmin : ∀ᶠ a in 𝓝[>] (0 : ℝ), IsTikhonovMinimizer F domF xStar yDelta a (xReg a yDelta)) :
    ∃ alpha : ℝ,
      SatisfiesSequentialDiscrepancyPrinciple F xReg tau alpha0 gamma delta yDelta alpha := by
  have hε : 0 < (tau - 1) * delta := mul_pos (by linarith) hdelta
  have hsmall := eventually_residual_le_of_isTikhonovMinimizer xReg hxDag_dom hy hdelta.le
    hyDelta hε hmin
  have heq : delta + (tau - 1) * delta = tau * delta := by ring
  rw [heq] at hsmall
  exact exists_sequentialDiscrepancyPrinciple_of_eventually_le xReg ha0 hg0 hg1 hsmall

end SequentialDPWellDefinedness

section RangeConditionSaturation

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Sequential Discrepancy Principle Saturation** (Rule 2 + Theorem 2): under
`SatisfiesRangeCondition` and spectral accumulation of `A A*` at `0`, if `alpha delta yDelta` is
chosen by `SatisfiesSequentialDiscrepancyPrinciple` with `0 < tau`, `0 < alpha0`, `0 < gamma`, and
`HasUniformRateLittleOSqrt` holds, then `xDag = xStar`. -/
theorem saturation_sequentialDP_of_rangeCondition {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag : X} {y : Y} {rho kappa0 tau alpha0 gamma : ℝ}
    (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) {lam : ℕ → ℝ}
    (hmin_norm : IsMinNormSolution F domF y xStar xDag)
    (hrc : SatisfiesRangeCondition F F' domF xDag rho kappa0)
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_mem : ∀ k : ℕ, lam k ∈ spectrum ℝ ((F' xDag).comp (F' xDag).adjoint))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (htau : 0 < tau) (ha0 : 0 < alpha0) (hg : 0 < gamma)
    (hsdp : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      SatisfiesSequentialDiscrepancyPrinciple F xReg tau alpha0 gamma delta yDelta
        (alpha delta yDelta))
    (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    xDag = xStar :=
  saturation_of_rangeCondition xReg alpha hmin_norm hrc hlam_pos hlam_mem hlam_lim
    htau (eventually_residual_le_of_sdp ha0 hg hsdp) hrate

/-- **Theorem 1** (`\label{thm:os}`, strengthened per Jin's improvement): under
`SatisfiesRangeCondition` alone (without `SatisfiesImageCondition` or smallness of
`max {kappa0, kappa1} * ‖xStar - xDag‖`), if `F' xDag` is a compact operator with
infinite-dimensional range and `alpha delta yDelta` is determined by Morozov's discrepancy
principle (`SatisfiesDiscrepancyPrinciple`) with any `tau > 0` achieving `o(delta^(1/2))`
worst-case rate, then `xDag = xStar`. -/
theorem saturation_compact_infiniteRank {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag : X} {y : Y} {rho kappa0 tau : ℝ}
    (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ)
    (hmin_norm : IsMinNormSolution F domF y xStar xDag)
    (hrc : SatisfiesRangeCondition F F' domF xDag rho kappa0)
    (hcomp : IsCompactOperator (F' xDag))
    (hinf : ¬ FiniteDimensional ℝ (LinearMap.range ((F' xDag) : X →ₗ[ℝ] Y)))
    (htau : 0 < tau)
    (hdp : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      SatisfiesDiscrepancyPrinciple F xReg tau delta yDelta (alpha delta yDelta))
    (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    xDag = xStar := by
  rcases exists_pos_mem_spectrum_tendsto_zero_of_isCompactOperator hcomp hinf with
    ⟨lam, hlam_pos, hlam_mem, hlam_lim⟩
  have hreg : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      0 < alpha delta yDelta ∧
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      ‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta := by
    filter_upwards [hdp] with delta hd yDelta hy_ball
    rcases hd yDelta hy_ball with ⟨hmin_d, hdp_d⟩
    rw [satisfiesDiscrepancyPrinciple_iff] at hdp_d
    exact ⟨hdp_d.1, hmin_d, hdp_d.2.le⟩
  exact saturation_of_rangeCondition xReg alpha hmin_norm hrc hlam_pos hlam_mem hlam_lim
    htau hreg hrate

end RangeConditionSaturation

section LipschitzSaturation

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Shared conclusion under `SatisfiesLipschitzFDeriv`: given a sequence `(lam' k, ySeq k)` with
`‖ySeq k - y‖ ≤ lam' k → 0` and `alpha (lam' k) (ySeq k) / lam' k → ∞`, the Euler equation and
the `o(delta^(1/2))` rate force `xSeq k → xStar` and `xSeq k → xDag`, hence `xDag = xStar`. -/
private theorem eq_of_tendsto_alpha_div_delta_atTop_of_lipschitzFDeriv
    {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag : X} {y : Y} {rho L tau : ℝ}
    (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) {lam' : ℕ → ℝ} {ySeq : ℕ → Y}
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (htau : 0 < tau)
    (hlam'_pos : ∀ k : ℕ, 0 < lam' k)
    (hlam'_lim : Tendsto lam' atTop (𝓝 0))
    (hySeq_norm : ∀ k : ℕ, ‖ySeq k - y‖ ≤ lam' k)
    (hk_reg : ∀ k : ℕ,
      0 < alpha (lam' k) (ySeq k) ∧
      IsTikhonovMinimizer F domF xStar (ySeq k) (alpha (lam' k) (ySeq k))
        (xReg (alpha (lam' k) (ySeq k)) (ySeq k)) ∧
      ‖F (xReg (alpha (lam' k) (ySeq k)) (ySeq k)) - ySeq k‖ ≤ tau * lam' k)
    (hk_ball : ∀ k : ℕ, xReg (alpha (lam' k) (ySeq k)) (ySeq k) ∈ Metric.ball xDag rho)
    (hdiv_atTop : Tendsto (fun k : ℕ ↦ alpha (lam' k) (ySeq k) / lam' k) atTop atTop)
    (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    xDag = xStar := by
  have hlip' := (satisfiesLipschitzFDeriv_iff F F' domF xDag rho L).1 hlip
  rcases hlip' with ⟨hrho, hL, hdom, hfderiv_ball, hflip⟩
  set xSeq : ℕ → X := fun k ↦ xReg (alpha (lam' k) (ySeq k)) (ySeq k)
  set C1 : ℝ := ‖F' xDag‖ + L * rho
  have hC1 : 0 ≤ C1 := by positivity
  have hlim_xStar : Tendsto xSeq atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_k :
        ∀ k : ℕ, ‖xSeq k - xStar‖ ≤ (C1 * tau) / (alpha (lam' k) (ySeq k) / lam' k) := by
      intro k
      rcases hk_reg k with ⟨ha_pos, hmin_k, hres_k⟩
      have hx_ball := hk_ball k
      have heuler :=
        euler_equation_of_isTikhonovMinimizer hdom hx_ball hmin_k (hfderiv_ball _ hx_ball)
      set ak := alpha (lam' k) (ySeq k)
      have hx_eq : xSeq k - xStar = -(ak⁻¹ • (F' (xSeq k)).adjoint (F (xSeq k) - ySeq k)) := by
        have h1 : ak • (xSeq k - xStar) = -((F' (xSeq k)).adjoint (F (xSeq k) - ySeq k)) :=
          eq_neg_of_add_eq_zero_right heuler
        calc xSeq k - xStar
            = ak⁻¹ • (ak • (xSeq k - xStar)) := by
              rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
          _ = -(ak⁻¹ • (F' (xSeq k)).adjoint (F (xSeq k) - ySeq k)) := by
              rw [h1, smul_neg]
      have hfderiv_norm : ‖(F' (xSeq k)).adjoint‖ ≤ C1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        have h1 : ‖F' (xSeq k)‖ - ‖F' xDag‖ ≤ ‖F' (xSeq k) - F' xDag‖ :=
          norm_sub_norm_le _ _
        have hxdist : ‖xSeq k - xDag‖ ≤ rho := by
          rw [Metric.mem_ball, dist_eq_norm] at hx_ball
          exact hx_ball.le
        have h2 := hflip (xSeq k) hx_ball xDag (Metric.mem_ball_self hrho)
        have h3 : L * ‖xSeq k - xDag‖ ≤ L * rho := mul_le_mul_of_nonneg_left hxdist hL
        dsimp only [C1]
        linarith
      calc ‖xSeq k - xStar‖
          = ‖-(ak⁻¹ • (F' (xSeq k)).adjoint (F (xSeq k) - ySeq k))‖ := by rw [hx_eq]
        _ = ak⁻¹ * ‖(F' (xSeq k)).adjoint (F (xSeq k) - ySeq k)‖ := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha_pos.le)]
        _ ≤ ak⁻¹ * (‖(F' (xSeq k)).adjoint‖ * ‖F (xSeq k) - ySeq k‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_nonneg.2 ha_pos.le)
        _ ≤ ak⁻¹ * (C1 * (tau * lam' k)) := by gcongr
        _ = (C1 * tau) / (ak / lam' k) := by
            have hlk : lam' k ≠ 0 := (hlam'_pos k).ne'
            field_simp [ha_pos.ne', hlk]
    have ht0 : Tendsto (fun k : ℕ ↦ (C1 * tau) / (alpha (lam' k) (ySeq k) / lam' k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdiv_atTop
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound_k ht0
  have hlim_xDag : Tendsto xSeq atTop (𝓝 xDag) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrate1 := (hasUniformRateLittleOSqrt_iff xReg alpha y xDag).1 hrate 1 zero_lt_one
    rw [eventually_nhdsWithin_iff] at hrate1
    have hev1 : ∀ᶠ k : ℕ in atTop, ‖xSeq k - xDag‖ ≤ Real.sqrt (lam' k) := by
      filter_upwards [hlam'_lim.eventually hrate1] with k hk
      simpa [xSeq] using hk (hlam'_pos k) (ySeq k) (hySeq_norm k)
    have hsqrt0 : Tendsto (fun k : ℕ ↦ Real.sqrt (lam' k)) atTop (𝓝 0) := by
      have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
      rw [← h0]
      exact (Real.continuous_sqrt.tendsto 0).comp hlam'_lim
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev1 hsqrt0
  exact tendsto_nhds_unique hlim_xDag hlim_xStar

/-- Common saturation core under `SatisfiesLipschitzFDeriv` given the lower bound
`((tau - 1) * gamma * delta) / (2 * ‖u‖) ≤ alpha delta yDelta` (`\eqref{TRH.13}`). -/
private theorem saturation_of_lipschitzFDeriv_of_alpha_lower_bound
    {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag : X} {y : Y} {u : Y} {rho L tau gamma : ℝ}
    (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) {lam : ℕ → ℝ}
    (hmin_norm : IsMinNormSolution F domF y xStar xDag)
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_mem : ∀ k : ℕ, lam k ∈ spectrum ℝ ((F' xDag).comp (F' xDag).adjoint))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (htau : 1 < tau) (hg0 : 0 < gamma)
    (hsrc : xDag - xStar = (F' xDag).adjoint u)
    (hLu : L * ‖u‖ < 1)
    (hreg : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      0 < alpha delta yDelta ∧
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      ‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta ∧
      ((tau - 1) * gamma * delta) / (2 * ‖u‖) ≤ alpha delta yDelta)
    (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    xDag = xStar := by
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hsrc
    exact sub_eq_zero.1 hsrc
  have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hy : F xDag = y := ((isMinNormSolution_iff F domF y xStar xDag).1 hmin_norm).2.1
  have hlip' := (satisfiesLipschitzFDeriv_iff F F' domF xDag rho L).1 hlip
  rcases hlip' with ⟨hrho, hL, _, _, _⟩
  have hsrc_neg : xStar - xDag = (F' xDag).adjoint (-u) := by
    rw [map_neg, ← hsrc]
    abel
  have hLu_neg : L * ‖-u‖ < 1 := by
    rw [norm_neg]
    exact hLu
  have h1Lu : 0 < 1 - L * ‖u‖ := by linarith
  set A : X →L[ℝ] Y := F' xDag
  set c₀ : ℝ := (tau - 1) * gamma
  have hc₀ : 0 < c₀ := mul_pos (by linarith) hg0
  set C0 : ℝ :=
    2 + 2 / c₀ + (2 + c₀) / (4 * c₀ * Real.sqrt (1 - L * ‖u‖))
  have hC0 : 0 ≤ C0 := by positivity
  have hev_ball := eventually_mem_ball_of_hasUniformRateLittleOSqrt hrho hrate
  -- Bound `‖linearizedMinimizer - xDag‖ ≤ (1 + C0 * L * ‖u‖) * ‖xReg - xDag‖`.
  have hlin_bound :
      ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
        ‖linearizedMinimizer A xStar xDag y yDelta (alpha delta yDelta) - xDag‖ ≤
          (1 + C0 * L * ‖u‖) * ‖xReg (alpha delta yDelta) yDelta - xDag‖ := by
    filter_upwards [self_mem_nhdsWithin, hreg, hev_ball] with
      delta (hdelta : 0 < delta) hreg_d hball_d yDelta hy_ball
    rcases hreg_d yDelta hy_ball with ⟨ha_pos, hmin_d, _, halpha_lb⟩
    have hx_ball := hball_d yDelta hy_ball
    have hsub_lip := sub_linearizedMinimizer_norm_le_of_lipschitzFDeriv
      hlip hy ha_pos hdelta.le hy_ball hmin_d hx_ball hsrc_neg hLu_neg
    rw [norm_neg] at hsub_lip
    have hdelta_le : delta ≤ (2 * alpha delta yDelta * ‖u‖) / c₀ := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * ‖u‖)] at halpha_lb
      rw [le_div_iff₀ hc₀]
      nlinarith
    have hterm1 :
        L * (delta + alpha delta yDelta * ‖u‖) /
            (4 * alpha delta yDelta * Real.sqrt (1 - L * ‖u‖)) ≤
          ((2 + c₀) / (4 * c₀ * Real.sqrt (1 - L * ‖u‖))) * (L * ‖u‖) := by
      have hspos : 0 < Real.sqrt (1 - L * ‖u‖) := Real.sqrt_pos.2 h1Lu
      have hdpos : 0 < 4 * alpha delta yDelta * Real.sqrt (1 - L * ‖u‖) := by positivity
      have hnum :
          delta + alpha delta yDelta * ‖u‖ ≤ ((2 + c₀) / c₀) * (alpha delta yDelta * ‖u‖) := by
        calc delta + alpha delta yDelta * ‖u‖
            ≤ (2 * alpha delta yDelta * ‖u‖) / c₀ + alpha delta yDelta * ‖u‖ := by linarith
          _ = ((2 + c₀) / c₀) * (alpha delta yDelta * ‖u‖) := by
              field_simp [hc₀.ne']
      calc L * (delta + alpha delta yDelta * ‖u‖) /
              (4 * alpha delta yDelta * Real.sqrt (1 - L * ‖u‖))
          ≤ L * (((2 + c₀) / c₀) * (alpha delta yDelta * ‖u‖)) /
              (4 * alpha delta yDelta * Real.sqrt (1 - L * ‖u‖)) := by
            gcongr
        _ = ((2 + c₀) / (4 * c₀ * Real.sqrt (1 - L * ‖u‖))) * (L * ‖u‖) := by
            field_simp [hc₀.ne', ha_pos.ne', hspos.ne']
    have hterm2 :
        L * (delta + 2 * alpha delta yDelta * ‖u‖) / alpha delta yDelta ≤
          (2 + 2 / c₀) * (L * ‖u‖) := by
      have hnum :
          delta + 2 * alpha delta yDelta * ‖u‖ ≤ (2 + 2 / c₀) * (alpha delta yDelta * ‖u‖) := by
        calc delta + 2 * alpha delta yDelta * ‖u‖
            ≤ (2 * alpha delta yDelta * ‖u‖) / c₀ + 2 * alpha delta yDelta * ‖u‖ := by linarith
          _ = (2 + 2 / c₀) * (alpha delta yDelta * ‖u‖) := by
              field_simp [hc₀.ne']
              ring
      calc L * (delta + 2 * alpha delta yDelta * ‖u‖) / alpha delta yDelta
          ≤ L * ((2 + 2 / c₀) * (alpha delta yDelta * ‖u‖)) / alpha delta yDelta := by
            gcongr
        _ = (2 + 2 / c₀) * (L * ‖u‖) := by
            field_simp [ha_pos.ne']
    have hdiff_le :
        ‖xReg (alpha delta yDelta) yDelta -
            linearizedMinimizer A xStar xDag y yDelta (alpha delta yDelta)‖ ≤
          (C0 * L * ‖u‖) * ‖xReg (alpha delta yDelta) yDelta - xDag‖ := by
      calc ‖xReg (alpha delta yDelta) yDelta -
              linearizedMinimizer A xStar xDag y yDelta (alpha delta yDelta)‖
          ≤ (L * (delta + alpha delta yDelta * ‖u‖) /
                (4 * alpha delta yDelta * Real.sqrt (1 - L * ‖u‖)) +
              L * (delta + 2 * alpha delta yDelta * ‖u‖) / alpha delta yDelta) *
              ‖xReg (alpha delta yDelta) yDelta - xDag‖ := hsub_lip
        _ ≤ (((2 + c₀) / (4 * c₀ * Real.sqrt (1 - L * ‖u‖))) * (L * ‖u‖) +
              (2 + 2 / c₀) * (L * ‖u‖)) *
              ‖xReg (alpha delta yDelta) yDelta - xDag‖ := by
            gcongr
        _ = (C0 * L * ‖u‖) * ‖xReg (alpha delta yDelta) yDelta - xDag‖ := by
            dsimp only [C0]
            ring
    calc ‖linearizedMinimizer A xStar xDag y yDelta (alpha delta yDelta) - xDag‖
        = ‖(xReg (alpha delta yDelta) yDelta - xDag) -
            (xReg (alpha delta yDelta) yDelta -
              linearizedMinimizer A xStar xDag y yDelta (alpha delta yDelta))‖ := by
          congr 1; abel
      _ ≤ ‖xReg (alpha delta yDelta) yDelta - xDag‖ +
            ‖xReg (alpha delta yDelta) yDelta -
              linearizedMinimizer A xStar xDag y yDelta (alpha delta yDelta)‖ :=
          norm_sub_le _ _
      _ ≤ ‖xReg (alpha delta yDelta) yDelta - xDag‖ +
            (C0 * L * ‖u‖) * ‖xReg (alpha delta yDelta) yDelta - xDag‖ := by linarith
      _ = (1 + C0 * L * ‖u‖) * ‖xReg (alpha delta yDelta) yDelta - xDag‖ := by ring
  have hrate_lin :
      HasUniformRateLittleOSqrt
        (fun a yd ↦ linearizedMinimizer A xStar xDag y yd a) alpha y xDag :=
    hasUniformRateLittleOSqrt_of_eventually_le_mul (by positivity) hlin_bound hrate
  rcases exists_shifted_tail hlam_pos hlam_mem hlam_lim hreg hev_ball with
    ⟨lam', hlam'_pos, hlam'_mem, hlam'_lim, htail⟩
  have halpha'_pos :
      ∀ k : ℕ, ∀ yDelta : Y, ‖yDelta - y‖ ≤ lam' k → 0 < alpha (lam' k) yDelta :=
    fun k yDelta hy_ball ↦ ((htail k).1 yDelta hy_ball).1
  rcases tendsto_alpha_div_delta_atTop_of_linearized_rate A xStar xDag y alpha
    hlam'_pos hlam'_mem hlam'_lim halpha'_pos hrate_lin with ⟨ySeq, hySeq_norm, hdiv_atTop⟩
  refine eq_of_tendsto_alpha_div_delta_atTop_of_lipschitzFDeriv xReg alpha hlip
    (zero_lt_one.trans htau) hlam'_pos hlam'_lim hySeq_norm ?_ ?_ hdiv_atTop hrate
  · intro k
    rcases (htail k).1 (ySeq k) (hySeq_norm k) with ⟨ha, hmin, hres, _⟩
    exact ⟨ha, hmin, hres⟩
  · intro k
    exact (htail k).2 (ySeq k) (hySeq_norm k)

/-- **Theorem 4 (Rule 1 branch)**: saturation under `SatisfiesLipschitzFDeriv`,
Morozov's discrepancy principle (`SatisfiesDiscrepancyPrinciple`) with `tau > 1`, and the source
condition `xDag - xStar = (F' xDag).adjoint u` with `L * ‖u‖ < 1`. -/
theorem saturation_of_lipschitzFDeriv_DP {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag : X} {y : Y} {u : Y} {rho L tau : ℝ}
    (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) {lam : ℕ → ℝ}
    (hmin_norm : IsMinNormSolution F domF y xStar xDag)
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_mem : ∀ k : ℕ, lam k ∈ spectrum ℝ ((F' xDag).comp (F' xDag).adjoint))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (htau : 1 < tau)
    (hsrc : xDag - xStar = (F' xDag).adjoint u)
    (hLu : L * ‖u‖ < 1)
    (hdp : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      SatisfiesDiscrepancyPrinciple F xReg tau delta yDelta (alpha delta yDelta))
    (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    xDag = xStar := by
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hsrc
    exact sub_eq_zero.1 hsrc
  have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hy : F xDag = y := ((isMinNormSolution_iff F domF y xStar xDag).1 hmin_norm).2.1
  have hlip' := (satisfiesLipschitzFDeriv_iff F F' domF xDag rho L).1 hlip
  rcases hlip' with ⟨hrho, _, _, _, _⟩
  have hsrc_neg : xStar - xDag = (F' xDag).adjoint (-u) := by
    rw [map_neg, ← hsrc]
    abel
  have hLu_neg : L * ‖-u‖ < 1 := by
    rw [norm_neg]
    exact hLu
  have hev_ball := eventually_mem_ball_of_hasUniformRateLittleOSqrt hrho hrate
  have hreg : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      0 < alpha delta yDelta ∧
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      ‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta ∧
      ((tau - 1) * (1 / 2 : ℝ) * delta) / (2 * ‖u‖) ≤ alpha delta yDelta := by
    filter_upwards [self_mem_nhdsWithin, hdp, hev_ball] with
      delta (hdelta : 0 < delta) hdp_d hball_d yDelta hy_ball
    rcases hdp_d yDelta hy_ball with ⟨hmin_d, hdp_eq⟩
    rw [satisfiesDiscrepancyPrinciple_iff] at hdp_eq
    have hres_ub := (source_condition_bounds_of_lipschitzFDeriv hlip hy hdp_eq.1 hdelta.le
      hy_ball hmin_d (hball_d yDelta hy_ball) hsrc_neg hLu_neg).2
    rw [norm_neg] at hres_ub
    have halpha_lb : ((tau - 1) * (1 / 2 : ℝ) * delta) / (2 * ‖u‖) ≤ alpha delta yDelta := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * ‖u‖)]
      have h1 : (tau - 1) * (1 / 2 : ℝ) * delta ≤ (tau - 1) * delta := by
        have : (1 / 2 : ℝ) ≤ 1 := by norm_num
        nlinarith
      nlinarith [hdp_eq.2]
    exact ⟨hdp_eq.1, hmin_d, hdp_eq.2.le, halpha_lb⟩
  exact saturation_of_lipschitzFDeriv_of_alpha_lower_bound xReg alpha hmin_norm hlip
    hlam_pos hlam_mem hlam_lim htau (by norm_num) hsrc hLu hreg hrate

omit [CompleteSpace Y] in
/-- Operator norm bound for a positive symmetric operator `S`: if `0 ≤ ⟪w, S w⟫_ℝ ≤ M * ‖w‖ ^ 2`
for all `w`, then `‖S w‖ ≤ M * ‖w‖` for all `w`. -/
private theorem opNorm_apply_le_of_isSymmetric_nonneg
    {S : Y →L[ℝ] Y} {M : ℝ} (hM : 0 ≤ M)
    (hSsym : (S : Y →ₗ[ℝ] Y).IsSymmetric)
    (hSquad : ∀ w : Y, 0 ≤ ⟪w, S w⟫_ℝ ∧ ⟪w, S w⟫_ℝ ≤ M * ‖w‖ ^ 2) :
    ∀ w : Y, ‖S w‖ ≤ M * ‖w‖ := by
  have hSsym' : ∀ a b : Y, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ := hSsym
  have hcs : ∀ u v : Y, ⟪u, S v⟫_ℝ ^ 2 ≤ ⟪u, S u⟫_ℝ * ⟪v, S v⟫_ℝ := by
    intro u v
    have hpoly : ∀ t : ℝ, 0 ≤ ⟪u, S u⟫_ℝ + 2 * t * ⟪u, S v⟫_ℝ + t ^ 2 * ⟪v, S v⟫_ℝ := by
      intro t
      have hnonneg := (hSquad (u + t • v)).1
      have hvu : ⟪v, S u⟫_ℝ = ⟪u, S v⟫_ℝ := by
        calc ⟪v, S u⟫_ℝ = ⟪S v, u⟫_ℝ := (hSsym' v u).symm
          _ = ⟪u, S v⟫_ℝ := real_inner_comm u (S v)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, hvu] at hnonneg
      linarith
    set a := ⟪v, S v⟫_ℝ
    set b := ⟪u, S v⟫_ℝ
    set c := ⟪u, S u⟫_ℝ
    have ha0 : 0 ≤ a := (hSquad v).1
    have hc0 : 0 ≤ c := (hSquad u).1
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
    · have hb0 : b = 0 := by
        by_contra hb_ne
        have h1 := hpoly (-(c + 1) / (2 * b))
        rw [← ha_eq, mul_zero, add_zero] at h1
        have hcancel : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
          field_simp [hb_ne]
        linarith
      rw [hb0, ← ha_eq]
      simp
    · have h1 := hpoly (-b / a)
      have hsimp : c + 2 * (-b / a) * b + (-b / a) ^ 2 * a = c - b ^ 2 / a := by
        field_simp [ha_pos.ne']
        ring
      rw [hsimp] at h1
      have h2 : b ^ 2 / a ≤ c := by linarith
      rwa [div_le_iff₀ ha_pos] at h2
  intro w
  have h4 : ‖S w‖ ^ 4 ≤ (M * ‖w‖) ^ 2 * ‖S w‖ ^ 2 := by
    have hnorm4 : ‖S w‖ ^ 4 = ⟪w, S (S w)⟫_ℝ ^ 2 := by
      have hsym_w : ⟪w, S (S w)⟫_ℝ = ‖S w‖ ^ 2 := by
        calc ⟪w, S (S w)⟫_ℝ = ⟪S w, S w⟫_ℝ := (hSsym' w (S w)).symm
          _ = ‖S w‖ ^ 2 := real_inner_self_eq_norm_sq (S w)
      rw [hsym_w]
      ring
    rw [hnorm4]
    calc ⟪w, S (S w)⟫_ℝ ^ 2
        ≤ ⟪w, S w⟫_ℝ * ⟪S w, S (S w)⟫_ℝ := hcs w (S w)
      _ ≤ (M * ‖w‖ ^ 2) * (M * ‖S w‖ ^ 2) :=
          mul_le_mul (hSquad w).2 (hSquad (S w)).2 (hSquad (S w)).1 (by positivity)
      _ = (M * ‖w‖) ^ 2 * ‖S w‖ ^ 2 := by ring
  by_cases hSw : ‖S w‖ = 0
  · rw [hSw]
    positivity
  · have hSw_pos : 0 < ‖S w‖ ^ 2 := sq_pos_of_ne_zero hSw
    have h2 : ‖S w‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2

/-- Unit spectral band test vector `v` for `T = A ∘L A*` at `0 < lam ∈ spectrum ℝ T`, aligned with
`wStar` so that `0 ≤ ⟪wStar, v⟫_ℝ` together with two-sided bounds on `A* v`, `T v`, and
`A* (T v)`. -/
private theorem exists_bandVector_bounds (A : X →L[ℝ] Y) (wStar : Y) {lam : ℝ}
    (hlam : 0 < lam) (hmem : lam ∈ spectrum ℝ (A.comp A.adjoint)) :
    ∃ v : Y,
      ‖v‖ = 1 ∧
      0 ≤ ⟪wStar, v⟫_ℝ ∧
      lam / 2 ≤ ‖A.adjoint v‖ ^ 2 ∧
      ‖A.adjoint v‖ ≤ Real.sqrt (3 * lam / 2) ∧
      ‖A (A.adjoint v)‖ ≤ 3 * lam / 2 ∧
      ‖A.adjoint (A (A.adjoint v))‖ ≤ (3 * lam / 2) * Real.sqrt (3 * lam / 2) := by
  set T : Y →L[ℝ] Y := A.comp A.adjoint
  have hTsym : (T : Y →ₗ[ℝ] Y).IsSymmetric := by
    intro a b
    simp only [ContinuousLinearMap.coe_coe, T, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right A (A.adjoint a) b,
      ContinuousLinearMap.adjoint_inner_left A (A.adjoint b) a]
  have hTsa : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hTsym
  rcases exists_spectralBandProjection hTsa hlam hmem with ⟨G, hGne, hGproj, hGcomm, hGband⟩
  have hGidem : ∀ w : Y, G (G w) = G w := fun w ↦
    congrArg (fun B : Y →L[ℝ] Y ↦ B w) hGproj.isIdempotentElem.eq
  have hGsym : ∀ a b : Y, ⟪G a, b⟫_ℝ = ⟪a, G b⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hGproj.isSelfAdjoint
  have hGnorm : ∀ w : Y, ‖G w‖ ≤ ‖w‖ := by
    intro w
    have hsq : ‖G w‖ ^ 2 ≤ ‖w‖ * ‖G w‖ := by
      calc ‖G w‖ ^ 2 = ⟪G w, G w⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪w, G (G w)⟫_ℝ := hGsym w (G w)
        _ = ⟪w, G w⟫_ℝ := by rw [hGidem]
        _ ≤ ‖w‖ * ‖G w‖ := real_inner_le_norm w (G w)
    by_cases h0 : ‖G w‖ = 0
    · rw [h0]; exact norm_nonneg w
    · have hpos : 0 < ‖G w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hex_unit : ∃ v0 : Y, G v0 = v0 ∧ ‖v0‖ = 1 := by
    have hex : ∃ w0 : Y, G w0 ≠ 0 := by
      by_contra! hall
      exact hGne (ContinuousLinearMap.ext hall)
    rcases hex with ⟨w0, hw0⟩
    refine ⟨‖G w0‖⁻¹ • G w0, ?_, ?_⟩
    · rw [map_smul, hGidem]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  classical
  let v : Y := if G wStar ≠ 0 then ‖G wStar‖⁻¹ • G wStar else Classical.choose hex_unit
  have hGv : G v = v := by
    dsimp only [v]
    split_ifs
    · rw [map_smul, hGidem]
    · exact (Classical.choose_spec hex_unit).1
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    split_ifs with h0
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · exact (Classical.choose_spec hex_unit).2
  have hv_inner : 0 ≤ ⟪wStar, v⟫_ℝ := by
    calc (0 : ℝ) ≤ ⟪G wStar, v⟫_ℝ := by
          dsimp only [v]
          split_ifs with h0
          · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
            positivity
          · push Not at h0
            rw [h0, inner_zero_left]
      _ = ⟪wStar, G v⟫_ℝ := hGsym wStar v
      _ = ⟪wStar, v⟫_ℝ := by rw [hGv]
  have hadj_sq : ‖A.adjoint v‖ ^ 2 = ⟪G v, T (G v)⟫_ℝ := by
    calc ‖A.adjoint v‖ ^ 2
        = ⟪A.adjoint v, A.adjoint v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪v, A (A.adjoint v)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left A (A.adjoint v) v
      _ = ⟪G v, T (G v)⟫_ℝ := by simp only [T, ContinuousLinearMap.comp_apply, hGv]
  have hband_v := hGband v
  simp only [hGv, hv_norm, one_pow, mul_one] at hband_v
  have hadj_lb : lam / 2 ≤ ‖A.adjoint v‖ ^ 2 := by
    rw [hadj_sq, hGv]
    exact hband_v.1
  have hadj_ub : ‖A.adjoint v‖ ≤ Real.sqrt (3 * lam / 2) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      hadj_sq, hGv]
    exact hband_v.2
  have hGTv : G (T v) = T v := by
    have hcomp := congrArg (fun B : Y →L[ℝ] Y ↦ B v) hGcomm
    simp only [ContinuousLinearMap.comp_apply, hGv] at hcomp
    exact hcomp
  set S : Y →L[ℝ] Y := G.comp (T.comp G)
  have hSsym : (S : Y →ₗ[ℝ] Y).IsSymmetric := by
    intro a b
    simp only [ContinuousLinearMap.coe_coe, S, ContinuousLinearMap.comp_apply]
    calc ⟪G (T (G a)), b⟫_ℝ = ⟪T (G a), G b⟫_ℝ := hGsym (T (G a)) b
      _ = ⟪G a, T (G b)⟫_ℝ := hTsym (G a) (G b)
      _ = ⟪a, G (T (G b))⟫_ℝ := hGsym a (T (G b))
  have hSquad : ∀ w : Y, 0 ≤ ⟪w, S w⟫_ℝ ∧ ⟪w, S w⟫_ℝ ≤ (3 * lam / 2) * ‖w‖ ^ 2 := by
    intro w
    have hEq : ⟪w, S w⟫_ℝ = ⟪G w, T (G w)⟫_ℝ := by
      simp only [S, ContinuousLinearMap.comp_apply]
      exact (hGsym w (T (G w))).symm
    rw [hEq]
    refine ⟨?_, ?_⟩
    · exact (by positivity : (0 : ℝ) ≤ (lam / 2) * ‖G w‖ ^ 2).trans (hGband w).1
    · calc ⟪G w, T (G w)⟫_ℝ ≤ (3 * lam / 2) * ‖G w‖ ^ 2 := (hGband w).2
        _ ≤ (3 * lam / 2) * ‖w‖ ^ 2 := by
            gcongr
            exact hGnorm w
  have hTv_norm : ‖T v‖ ≤ 3 * lam / 2 := by
    have hSv : S v = T v := by
      simp only [S, ContinuousLinearMap.comp_apply, hGv, hGTv]
    have h1 := opNorm_apply_le_of_isSymmetric_nonneg (by positivity) hSsym hSquad v
    rw [hSv, hv_norm, mul_one] at h1
    exact h1
  have hadjTv_norm : ‖A.adjoint (T v)‖ ≤ (3 * lam / 2) * Real.sqrt (3 * lam / 2) := by
    have hsq : ‖A.adjoint (T v)‖ ^ 2 ≤ ((3 * lam / 2) * Real.sqrt (3 * lam / 2)) ^ 2 := by
      have hid : ‖A.adjoint (T v)‖ ^ 2 = ⟪G (T v), T (G (T v))⟫_ℝ := by
        calc ‖A.adjoint (T v)‖ ^ 2
            = ⟪A.adjoint (T v), A.adjoint (T v)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪T v, T (T v)⟫_ℝ :=
              ContinuousLinearMap.adjoint_inner_left A (A.adjoint (T v)) (T v)
          _ = ⟪G (T v), T (G (T v))⟫_ℝ := by rw [hGTv]
      rw [hid, mul_pow, Real.sq_sqrt (by positivity)]
      calc ⟪G (T v), T (G (T v))⟫_ℝ
          ≤ (3 * lam / 2) * ‖G (T v)‖ ^ 2 := (hGband (T v)).2
        _ = (3 * lam / 2) * ‖T v‖ ^ 2 := by rw [hGTv]
        _ ≤ (3 * lam / 2) * (3 * lam / 2) ^ 2 := by gcongr
        _ = (3 * lam / 2) ^ 2 * (3 * lam / 2) := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  exact ⟨v, hv_norm, hv_inner, hadj_lb, hadj_ub, hTv_norm, hadjTv_norm⟩

/-- Single-step Euler pairing bound under `SatisfiesLipschitzFDeriv`: pairing the Euler equation
at `xk` with `A* vk` yields `(1 / 4) * lk ≤ Real.sqrt (3 / 2) * ε * ak` whenever
`‖xk - xDag‖ ≤ ε * Real.sqrt lk` and `ε` satisfies the smallness condition `hcoeff`. -/
private theorem quarter_lam_le_of_bandVector
    {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag xk : X} {y vk : Y} {rho L tau lk ak ε : ℝ}
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (hy : F xDag = y) (htau : 0 < tau) (hlk : 0 < lk) (hak : 0 < ak) (hε : 0 < ε)
    (hx_ball : xk ∈ Metric.ball xDag rho)
    (hmin_k : IsTikhonovMinimizer F domF xStar (y - lk • vk) ak xk)
    (hres_k : ‖F xk - (y - lk • vk)‖ ≤ tau * lk)
    (hh_le : ‖xk - xDag‖ ≤ ε * Real.sqrt lk)
    (hv_inner : 0 ≤ ⟪F' xDag (xDag - xStar), vk⟫_ℝ)
    (hv_adj_lb : lk / 2 ≤ ‖(F' xDag).adjoint vk‖ ^ 2)
    (hv_adj_ub : ‖(F' xDag).adjoint vk‖ ≤ Real.sqrt (3 * lk / 2))
    (hv_T_ub : ‖F' xDag ((F' xDag).adjoint vk)‖ ≤ 3 * lk / 2)
    (hv_adjT_ub :
      ‖(F' xDag).adjoint (F' xDag ((F' xDag).adjoint vk))‖ ≤
        (3 * lk / 2) * Real.sqrt (3 * lk / 2))
    (hcoeff :
      ((3 / 2) * Real.sqrt (3 / 2)) * ε + (3 * L / 4) * ε ^ 2 +
          (L * tau * Real.sqrt (3 / 2)) * ε ≤ 1 / 4) :
    (1 / 4) * lk ≤ Real.sqrt (3 / 2) * ε * ak := by
  have hlip' := (satisfiesLipschitzFDeriv_iff F F' domF xDag rho L).1 hlip
  rcases hlip' with ⟨hrho, hL, hdom, hfderiv_ball, hflip⟩
  set A : X →L[ℝ] Y := F' xDag
  set yk : Y := y - lk • vk
  set hk_vec : X := xk - xDag
  set rk : Y := F xk - y - A hk_vec
  set s32 : ℝ := Real.sqrt (3 / 2 : ℝ)
  have heuler :=
    euler_equation_of_isTikhonovMinimizer hdom hx_ball hmin_k (hfderiv_ball xk hx_ball)
  have hid :
      lk * ‖A.adjoint vk‖ ^ 2 + ak * ⟪A (xDag - xStar), vk⟫_ℝ =
        -(⟪hk_vec, A.adjoint (A (A.adjoint vk))⟫_ℝ +
          ⟪rk, A (A.adjoint vk)⟫_ℝ +
          ⟪(F' xk - A).adjoint (F xk - yk), A.adjoint vk⟫_ℝ +
          ak * ⟪hk_vec, A.adjoint vk⟫_ℝ) := by
    have h0 : ⟪(F' xk).adjoint (F xk - yk) + ak • (xk - xStar), A.adjoint vk⟫_ℝ = 0 := by
      rw [heuler, inner_zero_left]
    have hFx_split : (F' xk).adjoint = A.adjoint + (F' xk - A).adjoint := by
      rw [map_sub]
      abel
    have hA_res :
        A.adjoint (F xk - yk) = A.adjoint (A hk_vec) + A.adjoint rk + lk • A.adjoint vk := by
      have hres_split : F xk - yk = A hk_vec + rk + lk • vk := by
        simp only [yk, rk]
        abel
      rw [hres_split, map_add, map_add, map_smul]
    have hx_split : xk - xStar = hk_vec + (xDag - xStar) := by
      simp only [hk_vec]
      abel
    have h1 : ⟪A.adjoint (A hk_vec), A.adjoint vk⟫_ℝ =
        ⟪hk_vec, A.adjoint (A (A.adjoint vk))⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    have h2 : ⟪A.adjoint rk, A.adjoint vk⟫_ℝ = ⟪rk, A (A.adjoint vk)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left A (A.adjoint vk) rk
    have h4 : ⟪xDag - xStar, A.adjoint vk⟫_ℝ = ⟪A (xDag - xStar), vk⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right A (xDag - xStar) vk
    rw [hFx_split, add_apply, hA_res, hx_split, smul_add, inner_add_left, inner_add_left,
      inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, h1, h2, h4] at h0
    linarith
  have hsqrt_split : Real.sqrt (3 * lk / 2) = s32 * Real.sqrt lk := by
    have hrew : 3 * lk / 2 = (3 / 2 : ℝ) * lk := by ring
    rw [hrew, Real.sqrt_mul (by norm_num)]
  have hsq_lk : Real.sqrt lk * Real.sqrt lk = lk := Real.mul_self_sqrt hlk.le
  have ht1 : |⟪hk_vec, A.adjoint (A (A.adjoint vk))⟫_ℝ| ≤ ((3 / 2) * s32) * ε * lk ^ 2 := by
    calc |⟪hk_vec, A.adjoint (A (A.adjoint vk))⟫_ℝ|
        ≤ ‖hk_vec‖ * ‖A.adjoint (A (A.adjoint vk))‖ := abs_real_inner_le_norm _ _
      _ ≤ (ε * Real.sqrt lk) * ((3 * lk / 2) * Real.sqrt (3 * lk / 2)) :=
          mul_le_mul hh_le hv_adjT_ub (norm_nonneg _) (by positivity)
      _ = ((3 / 2) * s32) * ε * lk * (Real.sqrt lk * Real.sqrt lk) := by
          rw [hsqrt_split]
          ring
      _ = ((3 / 2) * s32) * ε * lk ^ 2 := by
          rw [hsq_lk]
          ring
  have ht2 : |⟪rk, A (A.adjoint vk)⟫_ℝ| ≤ (3 * L / 4) * ε ^ 2 * lk ^ 2 := by
    have hrk_le : ‖rk‖ ≤ (L / 2) * ‖hk_vec‖ ^ 2 := by
      simpa [rk, hk_vec, A, hy] using taylor_remainder_norm_le_of_lipschitzFDeriv hlip hx_ball
    have hhh_sq : ‖hk_vec‖ ^ 2 ≤ ε ^ 2 * lk := by
      calc ‖hk_vec‖ ^ 2 ≤ (ε * Real.sqrt lk) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hh_le
        _ = ε ^ 2 * (Real.sqrt lk * Real.sqrt lk) := by ring
        _ = ε ^ 2 * lk := by rw [hsq_lk]
    calc |⟪rk, A (A.adjoint vk)⟫_ℝ|
        ≤ ‖rk‖ * ‖A (A.adjoint vk)‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L / 2) * ‖hk_vec‖ ^ 2) * (3 * lk / 2) :=
          mul_le_mul hrk_le hv_T_ub (norm_nonneg _) (by positivity)
      _ ≤ ((L / 2) * (ε ^ 2 * lk)) * (3 * lk / 2) := by gcongr
      _ = (3 * L / 4) * ε ^ 2 * lk ^ 2 := by ring
  have ht3 :
      |⟪(F' xk - A).adjoint (F xk - yk), A.adjoint vk⟫_ℝ| ≤ (L * tau * s32) * ε * lk ^ 2 := by
    have hdiff_op : ‖(F' xk - A).adjoint‖ ≤ L * ‖hk_vec‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact hflip xk hx_ball xDag (Metric.mem_ball_self hrho)
    calc |⟪(F' xk - A).adjoint (F xk - yk), A.adjoint vk⟫_ℝ|
        ≤ ‖(F' xk - A).adjoint (F xk - yk)‖ * ‖A.adjoint vk‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖(F' xk - A).adjoint‖ * ‖F xk - yk‖) * ‖A.adjoint vk‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ((L * ‖hk_vec‖) * (tau * lk)) * Real.sqrt (3 * lk / 2) := by
          gcongr
      _ ≤ ((L * (ε * Real.sqrt lk)) * (tau * lk)) * Real.sqrt (3 * lk / 2) := by gcongr
      _ = (L * tau * s32) * ε * lk * (Real.sqrt lk * Real.sqrt lk) := by
          rw [hsqrt_split]
          ring
      _ = (L * tau * s32) * ε * lk ^ 2 := by
          rw [hsq_lk]
          ring
  have ht4 : |ak * ⟪hk_vec, A.adjoint vk⟫_ℝ| ≤ s32 * ε * ak * lk := by
    rw [abs_mul, abs_of_pos hak]
    calc ak * |⟪hk_vec, A.adjoint vk⟫_ℝ|
        ≤ ak * (‖hk_vec‖ * ‖A.adjoint vk‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hak.le
      _ ≤ ak * ((ε * Real.sqrt lk) * Real.sqrt (3 * lk / 2)) := by gcongr
      _ = s32 * ε * ak * (Real.sqrt lk * Real.sqrt lk) := by
          rw [hsqrt_split]
          ring
      _ = s32 * ε * ak * lk := by rw [hsq_lk]
  have hlhs : (1 / 2) * lk ^ 2 ≤ lk * ‖A.adjoint vk‖ ^ 2 + ak * ⟪A (xDag - xStar), vk⟫_ℝ := by
    have hterm_a : (1 / 2) * lk ^ 2 ≤ lk * ‖A.adjoint vk‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hv_adj_lb hlk.le
      linarith
    have hterm_b : 0 ≤ ak * ⟪A (xDag - xStar), vk⟫_ℝ := mul_nonneg hak.le hv_inner
    linarith
  have hrhs_le :
      -(⟪hk_vec, A.adjoint (A (A.adjoint vk))⟫_ℝ +
        ⟪rk, A (A.adjoint vk)⟫_ℝ +
        ⟪(F' xk - A).adjoint (F xk - yk), A.adjoint vk⟫_ℝ +
        ak * ⟪hk_vec, A.adjoint vk⟫_ℝ) ≤
      (1 / 4) * lk ^ 2 + s32 * ε * ak * lk := by
    have h1 : -⟪hk_vec, A.adjoint (A (A.adjoint vk))⟫_ℝ ≤ ((3 / 2) * s32) * ε * lk ^ 2 :=
      (neg_le_abs _).trans ht1
    have h2 : -⟪rk, A (A.adjoint vk)⟫_ℝ ≤ (3 * L / 4) * ε ^ 2 * lk ^ 2 :=
      (neg_le_abs _).trans ht2
    have h3 : -⟪(F' xk - A).adjoint (F xk - yk), A.adjoint vk⟫_ℝ ≤
        (L * tau * s32) * ε * lk ^ 2 := (neg_le_abs _).trans ht3
    have h4 : -(ak * ⟪hk_vec, A.adjoint vk⟫_ℝ) ≤ s32 * ε * ak * lk := (neg_le_abs _).trans ht4
    have hsum_lk :
        (((3 / 2) * s32) * ε + (3 * L / 4) * ε ^ 2 + (L * tau * s32) * ε) * lk ^ 2 ≤
          (1 / 4) * lk ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg lk)
    linarith
  have hmain : ((1 / 4) * lk) * lk ≤ (s32 * ε * ak) * lk := by linarith
  exact le_of_mul_le_mul_right hmain hlk

/-- General residual-bound saturation under `SatisfiesLipschitzFDeriv`: if `0 < lam k` lies in
`spectrum ℝ ((F' xDag).comp (F' xDag).adjoint)` with `lam k → 0`, `tau > 0`, and for small
`delta > 0` and all `‖yDelta - y‖ ≤ delta` the parameter `alpha delta yDelta > 0` yields a
Tikhonov minimizer with `‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta` and
worst-case rate `o(delta^(1/2))` (`HasUniformRateLittleOSqrt`), then `xDag = xStar`. -/
theorem saturation_of_lipschitzFDeriv_of_le {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag : X} {y : Y} {rho L tau : ℝ}
    (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) {lam : ℕ → ℝ}
    (hmin_norm : IsMinNormSolution F domF y xStar xDag)
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_mem : ∀ k : ℕ, lam k ∈ spectrum ℝ ((F' xDag).comp (F' xDag).adjoint))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (htau : 0 < tau)
    (hreg : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      0 < alpha delta yDelta ∧
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      ‖F (xReg (alpha delta yDelta) yDelta) - yDelta‖ ≤ tau * delta)
    (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    xDag = xStar := by
  have hy : F xDag = y := ((isMinNormSolution_iff F domF y xStar xDag).1 hmin_norm).2.1
  have hlip' := (satisfiesLipschitzFDeriv_iff F F' domF xDag rho L).1 hlip
  rcases hlip' with ⟨hrho, hL, _, _, _⟩
  set A : X →L[ℝ] Y := F' xDag
  have hev_ball := eventually_mem_ball_of_hasUniformRateLittleOSqrt hrho hrate
  rcases exists_shifted_tail hlam_pos hlam_mem hlam_lim hreg hev_ball with
    ⟨lam', hlam'_pos, hlam'_mem, hlam'_lim, htail⟩
  have hex_v : ∀ k : ℕ, ∃ v : Y,
      ‖v‖ = 1 ∧
      0 ≤ ⟪A (xDag - xStar), v⟫_ℝ ∧
      lam' k / 2 ≤ ‖A.adjoint v‖ ^ 2 ∧
      ‖A.adjoint v‖ ≤ Real.sqrt (3 * lam' k / 2) ∧
      ‖A (A.adjoint v)‖ ≤ 3 * lam' k / 2 ∧
      ‖A.adjoint (A (A.adjoint v))‖ ≤ (3 * lam' k / 2) * Real.sqrt (3 * lam' k / 2) :=
    fun k ↦ exists_bandVector_bounds A (A (xDag - xStar)) (hlam'_pos k) (hlam'_mem k)
  choose vSeq hv_norm hv_inner hv_adj_lb hv_adj_ub hv_T_ub hv_adjT_ub using hex_v
  let ySeq : ℕ → Y := fun k ↦ y - lam' k • vSeq k
  have hySeq_norm : ∀ k : ℕ, ‖ySeq k - y‖ ≤ lam' k := by
    intro k
    have hdiff : ySeq k - y = -(lam' k • vSeq k) := by
      dsimp only [ySeq]
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (hlam'_pos k).le, hv_norm k, mul_one]
  have hk_reg : ∀ k : ℕ,
      0 < alpha (lam' k) (ySeq k) ∧
      IsTikhonovMinimizer F domF xStar (ySeq k) (alpha (lam' k) (ySeq k))
        (xReg (alpha (lam' k) (ySeq k)) (ySeq k)) ∧
      ‖F (xReg (alpha (lam' k) (ySeq k)) (ySeq k)) - ySeq k‖ ≤ tau * lam' k :=
    fun k ↦ (htail k).1 (ySeq k) (hySeq_norm k)
  have hk_ball : ∀ k : ℕ, xReg (alpha (lam' k) (ySeq k)) (ySeq k) ∈ Metric.ball xDag rho :=
    fun k ↦ (htail k).2 (ySeq k) (hySeq_norm k)
  have hdiv_atTop : Tendsto (fun k : ℕ ↦ alpha (lam' k) (ySeq k) / lam' k) atTop atTop := by
    rw [tendsto_atTop]
    intro M
    set s32 : ℝ := Real.sqrt (3 / 2 : ℝ)
    have hs32 : 0 < s32 := Real.sqrt_pos.2 (by norm_num)
    set B : ℝ := (3 / 2) * s32 + L * tau * s32 + 3 * L / 4 + 1
    have hB : 0 < B := by positivity
    set M' : ℝ := max M 1
    have hM'1 : 1 ≤ M' := le_max_right M 1
    have hM'pos : 0 < M' := by linarith
    set ε : ℝ := min 1 (min (1 / (4 * B)) (1 / (4 * s32 * M')))
    have hε : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεB : ε ≤ 1 / (4 * B) := (min_le_right _ _).trans (min_le_left _ _)
    have hεM : ε ≤ 1 / (4 * s32 * M') := (min_le_right _ _).trans (min_le_right _ _)
    have hcoeff :
        ((3 / 2) * s32) * ε + (3 * L / 4) * ε ^ 2 + (L * tau * s32) * ε ≤ 1 / 4 := by
      have hε_sq : ε ^ 2 ≤ ε := by
        calc ε ^ 2 = ε * ε := sq ε
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 hε.le
          _ = ε := one_mul ε
      have h1 : (3 * L / 4) * ε ^ 2 ≤ (3 * L / 4) * ε :=
        mul_le_mul_of_nonneg_left hε_sq (by positivity)
      have hBe : B * ε ≤ 1 / 4 := by
        calc B * ε ≤ B * (1 / (4 * B)) := mul_le_mul_of_nonneg_left hεB hB.le
          _ = 1 / 4 := by field_simp [hB.ne']
      have hB_exp :
          B * ε = ((3 / 2) * s32) * ε + (L * tau * s32) * ε + (3 * L / 4) * ε + ε := by
        dsimp only [B]
        ring
      linarith
    have hMε : M * (s32 * ε) ≤ 1 / 4 := by
      have h1 : M' * (s32 * ε) ≤ 1 / 4 := by
        calc M' * (s32 * ε) ≤ M' * (s32 * (1 / (4 * s32 * M'))) := by gcongr
          _ = 1 / 4 := by field_simp [hs32.ne', hM'pos.ne']
      have h2 : M * (s32 * ε) ≤ M' * (s32 * ε) :=
        mul_le_mul_of_nonneg_right (le_max_left M 1) (by positivity)
      linarith
    have hrate_ε := (hasUniformRateLittleOSqrt_iff xReg alpha y xDag).1 hrate ε hε
    rw [eventually_nhdsWithin_iff] at hrate_ε
    have hev_k := hlam'_lim.eventually hrate_ε
    rw [eventually_atTop] at hev_k ⊢
    rcases hev_k with ⟨N1, hN1⟩
    refine ⟨N1, fun k hk ↦ ?_⟩
    rcases hk_reg k with ⟨hak, hmin_k, hres_k⟩
    have hh_le : ‖xReg (alpha (lam' k) (ySeq k)) (ySeq k) - xDag‖ ≤ ε * Real.sqrt (lam' k) :=
      hN1 k hk (hlam'_pos k) (ySeq k) (hySeq_norm k)
    have hdiv_step : (1 / 4) * lam' k ≤ s32 * ε * alpha (lam' k) (ySeq k) :=
      quarter_lam_le_of_bandVector hlip hy htau (hlam'_pos k) hak hε (hk_ball k) hmin_k hres_k
        hh_le (hv_inner k) (hv_adj_lb k) (hv_adj_ub k) (hv_T_ub k) (hv_adjT_ub k) hcoeff
    rw [le_div_iff₀ (hlam'_pos k)]
    have hs32ε : 0 < s32 * ε := mul_pos hs32 hε
    have hprod : M * lam' k * (s32 * ε) ≤ alpha (lam' k) (ySeq k) * (s32 * ε) := by
      calc M * lam' k * (s32 * ε) = (M * (s32 * ε)) * lam' k := by ring
        _ ≤ (1 / 4) * lam' k := mul_le_mul_of_nonneg_right hMε (hlam'_pos k).le
        _ ≤ s32 * ε * alpha (lam' k) (ySeq k) := hdiv_step
        _ = alpha (lam' k) (ySeq k) * (s32 * ε) := by ring
    exact le_of_mul_le_mul_right hprod hs32ε
  exact eq_of_tendsto_alpha_div_delta_atTop_of_lipschitzFDeriv xReg alpha hlip htau
    hlam'_pos hlam'_lim hySeq_norm hk_reg hk_ball hdiv_atTop hrate

/-- **Theorem 4 (Rule 2 branch)**: saturation under `SatisfiesLipschitzFDeriv`
and the sequential discrepancy principle (`SatisfiesSequentialDiscrepancyPrinciple`) with
`0 < tau`, `0 < alpha0`, and `0 < gamma`, without needing a source condition. -/
theorem saturation_of_lipschitzFDeriv_SDP {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag : X} {y : Y} {rho L tau alpha0 gamma : ℝ}
    (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) {lam : ℕ → ℝ}
    (hmin_norm : IsMinNormSolution F domF y xStar xDag)
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_mem : ∀ k : ℕ, lam k ∈ spectrum ℝ ((F' xDag).comp (F' xDag).adjoint))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (htau : 0 < tau) (ha0 : 0 < alpha0) (hg0 : 0 < gamma)
    (hsdp : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
        (xReg (alpha delta yDelta) yDelta) ∧
      SatisfiesSequentialDiscrepancyPrinciple F xReg tau alpha0 gamma delta yDelta
        (alpha delta yDelta))
    (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    xDag = xStar :=
  saturation_of_lipschitzFDeriv_of_le xReg alpha hmin_norm hlip
    hlam_pos hlam_mem hlam_lim htau (eventually_residual_le_of_sdp ha0 hg0 hsdp) hrate

/-- **Theorem 4**: under `SatisfiesLipschitzFDeriv` and spectral
accumulation of `A A*` at `0`, if `alpha delta yDelta` is chosen by either Morozov's
discrepancy principle (`SatisfiesDiscrepancyPrinciple`) or the sequential discrepancy principle
(`SatisfiesSequentialDiscrepancyPrinciple`) with `tau > 1`, and
`xDag - xStar = (F' xDag).adjoint u` with `L * ‖u‖ < 1`, then `HasUniformRateLittleOSqrt` implies
`xDag = xStar`. -/
theorem saturation_of_lipschitzFDeriv {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xStar xDag : X} {y : Y} {u : Y} {rho L tau : ℝ}
    (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) {lam : ℕ → ℝ}
    (hmin_norm : IsMinNormSolution F domF y xStar xDag)
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_mem : ∀ k : ℕ, lam k ∈ spectrum ℝ ((F' xDag).comp (F' xDag).adjoint))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (htau : 1 < tau)
    (hsrc : xDag - xStar = (F' xDag).adjoint u)
    (hLu : L * ‖u‖ < 1)
    (hrule :
      (∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
        IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
          (xReg (alpha delta yDelta) yDelta) ∧
        SatisfiesDiscrepancyPrinciple F xReg tau delta yDelta (alpha delta yDelta)) ∨
      (∃ alpha0 gamma : ℝ, 0 < alpha0 ∧ 0 < gamma ∧ gamma < 1 ∧
        ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
          IsTikhonovMinimizer F domF xStar yDelta (alpha delta yDelta)
            (xReg (alpha delta yDelta) yDelta) ∧
          SatisfiesSequentialDiscrepancyPrinciple F xReg tau alpha0 gamma delta yDelta
            (alpha delta yDelta)))
    (hrate : HasUniformRateLittleOSqrt xReg alpha y xDag) :
    xDag = xStar := by
  rcases hrule with hdp | ⟨alpha0, gamma, ha0, hg0, _, hsdp⟩
  · exact saturation_of_lipschitzFDeriv_DP xReg alpha hmin_norm hlip hlam_pos hlam_mem hlam_lim
      htau hsrc hLu hdp hrate
  · exact saturation_of_lipschitzFDeriv_SDP xReg alpha hmin_norm hlip hlam_pos hlam_mem hlam_lim
      (by linarith) ha0 hg0 hsdp hrate

end LipschitzSaturation

end Papers.arxiv_2405_08269
