module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Nonconvex
   Optimization under Minimal Continuity Assumption", arXiv:2405.03233,
   https://arxiv.org/abs/2405.03233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03233.Convergence

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuing Residual Rates, Critical-Point Bounds, and Iteration Complexity

Formalizes Sections 4.3–4.4 and Appendix D.12–D.13 of `arXiv:2405.03233`: sublinear partial-sum and
best-iterate bounds for the primal-dual step residuals, componentwise bounds on the
linear-constraint and limiting-subdifferential stationarity residuals at the surrogate iterate
`approxPoint (t + 1)`, general-exponent `p ∈ (0, 1)` ergodic criticality rates, and the optimal
`O(T^{-1/3})` ergodic rate and `O(1 / ε^3)` iteration complexity under `ConditionSU` and
`ConditionBI`.

## Main declarations

- `Papers.arxiv_2405_03233.kPrime`, `Papers.arxiv_2405_03233.kBoundConst`,
  `Papers.arxiv_2405_03233.kPrime_pos`,
  `Papers.arxiv_2405_03233.continuing_analysis_SUPow`,
  `Papers.arxiv_2405_03233.continuing_analysis_SU`,
  `Papers.arxiv_2405_03233.continuing_analysis_BIPow`,
  `Papers.arxiv_2405_03233.continuing_analysis_BI`: primal-dual residual sum and minimum rates.
- `Papers.arxiv_2405_03233.critC1`, `Papers.arxiv_2405_03233.critC2`,
  `Papers.arxiv_2405_03233.critC3`, `Papers.arxiv_2405_03233.critC4`,
  `Papers.arxiv_2405_03233.critC5`, `Papers.arxiv_2405_03233.critC6`,
  `Papers.arxiv_2405_03233.critC7`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.norm_linResidual_approxPoint_succ_le`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.infDist_stationaritySet_last_le`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.sum_infDist_stationaritySet_init_le`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.critResidual_approxPoint_succ_le`: surrogate-point
  stationarity bounds.
- `Papers.arxiv_2405_03233.ergodic_critResidual_le_SU`,
  `Papers.arxiv_2405_03233.ergodic_critResidual_le_BI`,
  `Papers.arxiv_2405_03233.ergodic_critResidual_le_BI_conformal`,
  `Papers.arxiv_2405_03233.iteration_complexity_SU`,
  `Papers.arxiv_2405_03233.iteration_complexity_BI`,
  `Papers.arxiv_2405_03233.iteration_complexity_BI_conformal`: general-`p` ergodic rates and
  `O(1 / ε^3)` iteration complexity theorems.

## Source correspondence

Formalizes Sections 4.3–4.4 and Appendix D.12–D.13 of `arXiv:2405.03233`
(`arxiv.tex`):
- Continuing primal-dual residual rates `\label{theorem:continuing:analysis}` (lines 1073–1097,
  2696–2726): `kPrime`, `kBoundConst`, `continuing_analysis_SUPow`, `continuing_analysis_SU`,
  `continuing_analysis_BIPow`, `continuing_analysis_BI`.
- Surrogate-point stationarity bounds `\label{eq:critical:123}` (lines 2738–2830):
  `critC1`–`critC7`, `IpdsAdmmRun.norm_linResidual_approxPoint_succ_le`,
  `IpdsAdmmRun.infDist_stationaritySet_last_le`,
  `IpdsAdmmRun.sum_infDist_stationaritySet_init_le`,
  `IpdsAdmmRun.critResidual_approxPoint_succ_le`.
- General-`p` ergodic criticality rate `\label{eq:ppppp}` and `O(1 / ε^3)` iteration complexity
  `\label{theorem:case:AAAAA:2}` (lines 1227–1245, 2838–2874): `ergodic_critResidual_le_SU`,
  `ergodic_critResidual_le_BI`, `ergodic_critResidual_le_BI_conformal`, `iteration_complexity_SU`,
  `iteration_complexity_BI`, `iteration_complexity_BI_conformal`.

## Formalization notes

1. In `\label{eq:critical:123}(b,c)` (lines 2744–2750, 2796, 2826), `critC3` and `critC6` use
   `|1 - 1 / σ|` so the dual-step triangle inequality holds across all `σ ∈ (0, 2)` (including
   `σ < 1` under `ConditionSU`); see `README.md#formalization-notes` Item 3.
2. In `\label{eq:critical:123}(b)` (line 2750), `critC4` uses the two-sided spectral bound `qSharp`
   (agreeing with `qPaper` whenever `1 - θ₂ ≤ qPaper`); see `README.md#formalization-notes` Item 2.
3. In `\label{eq:critical:123}(c)` (lines 2750, 2805–2810), `critC7` includes the Euclidean
   `ℓ₁`–`ℓ₂` Cauchy–Schwarz factors `√(n - 1)` and `√n`; see `README.md#formalization-notes` Item 5.
4. In `\label{theorem:continuing:analysis}` (lines 1073–1097, 2706–2714), bounding unscaled primal
   steps via `A_down > 0` requires `∀ i, P.A i ≠ 0` (`continuing_analysis_*`; see
   `README.md#formalization-notes`
   Item 4). By contrast, `\label{theorem:case:AAAAA:2}` (`ergodic_critResidual_le_*` and
   `iteration_complexity_*`) is proved unconditionally without `∀ i, P.A i ≠ 0` by bounding
   `critResidual` directly from the blockwise step energy `stepEnergy`.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2405_03233

/-! ### Weighted Primal-Dual Residual Sum and Minimum Rates -/

private lemma aDown_nonneg (P : Problem) : 0 ≤ P.aDown := by
  rw [P.aDown_def]; exact Finset.le_inf' _ _ fun j _ ↦ norm_nonneg _

private lemma le_of_nonneg_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  simpa only [Real.sqrt_sq ha, Real.sqrt_sq hb] using Real.sqrt_le_sqrt h

private lemma norm_ofLp_le {P : Problem} (d : PrimalSpace P.n P.d) (i : Fin P.n) :
    ‖d.ofLp i‖ ≤ ‖d‖ := by
  refine le_of_nonneg_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2 _ d]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖d.ofLp j‖) (Finset.mem_univ i)

private lemma sum_norm_ofLp_le {P : Problem} (s : Finset (Fin P.n)) (d : PrimalSpace P.n P.d) :
    ∑ i ∈ s, ‖d.ofLp i‖ ≤ Real.sqrt (s.card : ℝ) * ‖d‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖d.ofLp i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub : ∑ i ∈ s, ‖d.ofLp i‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 _ d]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg ‖d.ofLp j‖
  refine le_of_nonneg_of_sq_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s.card)]
  exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg s.card))

private lemma card_initBlocks_eq (n : ℕ) [NeZero n] : (initBlocks n).card = n - 1 := by
  rw [initBlocks_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- Lower-bound weight `k' = min (min ε₁ ε₂ * A_down ^ 2) ε₃` relating `stepEnergy` to primal-dual
step norms. -/
noncomputable def kPrime (P : Problem) (params : StepRule) (ε₂ : ℝ) : ℝ :=
  min (min (eps1 params) ε₂ * P.aDown ^ 2) (eps3 params)

/-- Upper-bound constant `K = eBar / kPrime` for the primal-dual step sum. -/
noncomputable def kBoundConst (P : Problem) (params : StepRule) (ε₂ eBar : ℝ) : ℝ :=
  eBar / kPrime P params ε₂

theorem kPrime_def (P : Problem) (params : StepRule) (ε₂ : ℝ) :
    kPrime P params ε₂ = min (min (eps1 params) ε₂ * P.aDown ^ 2) (eps3 params) := Eq.symm rfl
theorem kBoundConst_def (P : Problem) (params : StepRule) (ε₂ eBar : ℝ) :
    kBoundConst P params ε₂ eBar = eBar / kPrime P params ε₂ := Eq.symm rfl

/-- Strict positivity `0 < kPrime P params ε₂` when `0 < eps1 params`, `0 < ε₂`, and every block
matrix `P.A i` is nonzero. -/
theorem kPrime_pos {P : Problem} {params : StepRule} {ε₂ : ℝ} (hp : params.IsAdmissible)
    (hε₁ : 0 < eps1 params) (hε₂ : 0 < ε₂) (hA : ∀ i : Fin P.n, P.A i ≠ 0) :
    0 < kPrime P params ε₂ := by
  rw [kPrime_def, eps3_def]
  exact lt_min (mul_pos (lt_min hε₁ hε₂) (sq_pos_of_pos (P.aDown_pos_of_forall_ne_zero hA)))
    (StepRule.isAdmissible_iff.mp hp).2.1

namespace LyapunovPotential

variable {P : Problem} {params : StepRule} {run : IpdsAdmmRun P params}
  (L : LyapunovPotential P params run)

private lemma primal_dual_step_le_stepEnergy (hp : params.IsAdmissible) (t : ℕ) :
    (kPrime P params L.ε₂ / run.β t) *
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) ≤
      run.stepEnergy L.ε₂ t := by
  have hβ := run.β_pos hp t
  set kp := kPrime P params L.ε₂
  set εx := min (eps1 params) L.ε₂
  have hεx_nn : 0 ≤ εx := le_min L.eps1_pos.le L.eps2_pos.le
  have hkp_x : kp ≤ εx * P.aDown ^ 2 := by dsimp only [kp]; rw [kPrime_def]; exact min_le_left _ _
  have hkp_z : kp ≤ eps3 params := by dsimp only [kp]; rw [kPrime_def]; exact min_le_right _ _
  have hlip_ge : ∀ i : Fin P.n, run.β t * P.aDown ^ 2 ≤ P.blockLip (run.β t) i := fun i ↦ by
    rw [P.blockLip_def]
    have ha := pow_le_pow_left₀ (aDown_nonneg P) (P.aDown_le_norm_matCLM i) 2
    linarith [P.L_nonneg i, mul_le_mul_of_nonneg_left ha hβ.le]
  set dx := run.x (t + 1) - run.x t
  have hdx_sq : ‖run.β t • dx‖ ^ 2 =
      (run.β t) ^ 2 * (‖dx.ofLp P.lastIdx‖ ^ 2 + ∑ i ∈ initBlocks P.n, ‖dx.ofLp i‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hβ.le, mul_pow, PiLp.norm_sq_eq_of_L2 _ dx, initBlocks_def,
      Finset.add_sum_erase _ (fun i ↦ ‖dx.ofLp i‖ ^ 2) (Finset.mem_univ P.lastIdx)]
  have hinit : εx * (run.β t * P.aDown ^ 2) * (∑ i ∈ initBlocks P.n, ‖dx.ofLp i‖ ^ 2) ≤
      eps1 params * ∑ i ∈ initBlocks P.n, P.blockLip (run.β t) i * ‖dx.ofLp i‖ ^ 2 := by
    calc εx * (run.β t * P.aDown ^ 2) * (∑ i ∈ initBlocks P.n, ‖dx.ofLp i‖ ^ 2)
        = εx * ∑ i ∈ initBlocks P.n, (run.β t * P.aDown ^ 2) * ‖dx.ofLp i‖ ^ 2 := by
          rw [mul_assoc, Finset.mul_sum]
      _ ≤ εx * ∑ i ∈ initBlocks P.n, P.blockLip (run.β t) i * ‖dx.ofLp i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hlip_ge i) (sq_nonneg _)) hεx_nn
      _ ≤ eps1 params * ∑ i ∈ initBlocks P.n, P.blockLip (run.β t) i * ‖dx.ofLp i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (P.blockLip_nonneg hβ.le i) (sq_nonneg _))
  have hlast : εx * (run.β t * P.aDown ^ 2) * ‖dx.ofLp P.lastIdx‖ ^ 2 ≤
      L.ε₂ * P.blockLip (run.β t) P.lastIdx * ‖dx.ofLp P.lastIdx‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (min_le_right _ _) (hlip_ge P.lastIdx) (by have := aDown_nonneg P; positivity)
        L.eps2_pos.le) (sq_nonneg _)
  have hprim : (kp / run.β t) * ‖run.β t • dx‖ ^ 2 ≤
      eps1 params * (∑ i ∈ initBlocks P.n, P.blockLip (run.β t) i * ‖dx.ofLp i‖ ^ 2) +
        L.ε₂ * P.blockLip (run.β t) P.lastIdx * ‖dx.ofLp P.lastIdx‖ ^ 2 := by
    have h1 : (kp / run.β t) * ‖run.β t • dx‖ ^ 2 ≤
        ((εx * P.aDown ^ 2) / run.β t) * ‖run.β t • dx‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hkp_x hβ.le) (sq_nonneg _)
    have h2 : ((εx * P.aDown ^ 2) / run.β t) * ‖run.β t • dx‖ ^ 2 =
        εx * (run.β t * P.aDown ^ 2) * (∑ i ∈ initBlocks P.n, ‖dx.ofLp i‖ ^ 2) +
          εx * (run.β t * P.aDown ^ 2) * ‖dx.ofLp P.lastIdx‖ ^ 2 := by
      rw [hdx_sq]; field_simp [hβ.ne']; ring
    linarith
  have hdual : (kp / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2 ≤
      (eps3 params / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hkp_z hβ.le) (sq_nonneg _)
  rw [run.stepEnergy_def]
  change (kp / run.β t) * (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • dx‖ ^ 2) ≤
    (eps1 params * ∑ i ∈ initBlocks P.n, P.blockLip (run.β t) i * ‖dx.ofLp i‖ ^ 2 +
      L.ε₂ * P.blockLip (run.β t) P.lastIdx * ‖dx.ofLp P.lastIdx‖ ^ 2) +
    (eps3 params / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2
  rw [mul_add, add_comm]; exact add_le_add hprim hdual

private theorem sum_primal_dual_step_sq_le (hp : params.IsAdmissible)
    (hA : ∀ i : Fin P.n, P.A i ≠ 0) {θUnder : ℝ} (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t)
    {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T,
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) ≤
      kBoundConst P params L.ε₂ (L.eBar θUnder) * run.β T := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, _⟩
  have hkp : 0 < kPrime P params L.ε₂ := kPrime_pos hp L.eps1_pos L.eps2_pos hA
  have hβT : 0 < run.β T := run.β_pos hp T
  have hterm : ∀ t ∈ Finset.Icc 1 T, (kPrime P params L.ε₂ / run.β T) *
      (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) ≤
      run.stepEnergy L.ε₂ t := fun t ht ↦ by
    have hβt := run.β_pos hp t
    have hmono : run.β t ≤ run.β T := by
      rw [run.β_def, run.β_def]
      exact penaltySeq_mono run.β₀_pos.le hξ.le hp_mem.1.le (Finset.mem_Icc.mp ht).2
    have hdiv : kPrime P params L.ε₂ / run.β T ≤ kPrime P params L.ε₂ / run.β t :=
      div_le_div_of_nonneg_left hkp.le hβt hmono
    exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans
      (L.primal_dual_step_le_stepEnergy hp t)
  have hsum := (Finset.sum_le_sum hterm).trans (L.sum_stepEnergy_le hp hθ hT)
  rw [← Finset.mul_sum] at hsum
  rw [kBoundConst_def]
  have hscale := mul_le_mul_of_nonneg_left hsum (div_pos hβT hkp).le
  exact (show ∑ t ∈ Finset.Icc 1 T,
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) =
      (run.β T / kPrime P params L.ε₂) * ((kPrime P params L.ε₂ / run.β T) *
        ∑ t ∈ Finset.Icc 1 T,
          (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2)) by
    field_simp [hkp.ne', hβT.ne']).trans_le (hscale.trans_eq (by ring))

private theorem exists_min_primal_dual_step_sq_le (hp : params.IsAdmissible)
    (hA : ∀ i : Fin P.n, P.A i ≠ 0) {θUnder : ℝ} (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t)
    {T : ℕ} (hT : 1 ≤ T) :
    ∃ tBar ∈ Finset.Icc 1 T,
      ‖run.z (tBar + 1) - run.z tBar‖ ^ 2 + ‖run.β tBar • (run.x (tBar + 1) - run.x tBar)‖ ^ 2 ≤
        kBoundConst P params L.ε₂ (L.eBar θUnder) * run.β T / T := by
  set g : ℕ → ℝ := fun t ↦ ‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2
  have hs_ne : (Finset.Icc 1 T).Nonempty := by simp; omega
  obtain ⟨tBar, htBar_mem, htBar_min⟩ := Finset.exists_min_image (Finset.Icc 1 T) g hs_ne
  refine ⟨tBar, htBar_mem, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  rw [le_div_iff₀ hT_pos]
  calc g tBar * (T : ℝ)
      = ∑ _t ∈ Finset.Icc 1 T, g tBar := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show T + 1 - 1 = T by omega]; ring
    _ ≤ ∑ t ∈ Finset.Icc 1 T, g t := Finset.sum_le_sum fun t ht ↦ htBar_min t ht
    _ ≤ kBoundConst P params L.ε₂ (L.eBar θUnder) * run.β T :=
        L.sum_primal_dual_step_sq_le hp hA hθ hT

include L in
private theorem continuing_analysis (hp : params.IsAdmissible) (hA : ∀ i : Fin P.n, P.A i ≠ 0) :
    ∃ K : ℝ, 0 < K ∧
      (∀ T ≥ 1, ∑ t ∈ Finset.Icc 1 T,
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) ≤
          K * run.β T) ∧
      ∀ T ≥ 1, ∃ tBar ∈ Finset.Icc 1 T,
        ‖run.z (tBar + 1) - run.z tBar‖ ^ 2 +
          ‖run.β tBar • (run.x (tBar + 1) - run.x tBar)‖ ^ 2 ≤ K * run.β T / T := by
  obtain ⟨θUnder, hθ⟩ := L.theta_bddBelow hp
  set K₀ := kBoundConst P params L.ε₂ (L.eBar θUnder)
  refine ⟨max K₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1), fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · exact (L.sum_primal_dual_step_sq_le hp hA hθ hT).trans
      (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (run.β_pos hp T).le)
  · obtain ⟨tBar, hmem, hle⟩ := L.exists_min_primal_dual_step_sq_le hp hA hθ hT
    refine ⟨tBar, hmem, hle.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T))⟩
    exact mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (run.β_pos hp T).le

end LyapunovPotential

/-- Continuing primal-dual residual sum and best-iterate rate under `choiceSUPow P p` for any
`p ∈ (0, 1)` when every block constraint matrix `P.A i` is nonzero. -/
theorem continuing_analysis_SUPow {P : Problem} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hA : ∀ i : Fin P.n, P.A i ≠ 0) (run : IpdsAdmmRun P (choiceSUPow P p)) :
    ∃ K : ℝ, 0 < K ∧
      (∀ T ≥ 1, ∑ t ∈ Finset.Icc 1 T,
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) ≤
          K * run.β T) ∧
      ∀ T ≥ 1, ∃ tBar ∈ Finset.Icc 1 T,
        ‖run.z (tBar + 1) - run.z tBar‖ ^ 2 +
          ‖run.β tBar • (run.x (tBar + 1) - run.x tBar)‖ ^ 2 ≤ K * run.β T / T :=
  (run.lyapunovPotential_choiceSUPow hp).continuing_analysis (choiceSUPow_isAdmissible P hp) hA

/-- Continuing primal-dual residual sum and best-iterate rate under `choiceSU P` when every block
constraint matrix `P.A i` is nonzero. -/
theorem continuing_analysis_SU {P : Problem} (hA : ∀ i : Fin P.n, P.A i ≠ 0)
    (run : IpdsAdmmRun P (choiceSU P)) :
    ∃ K : ℝ, 0 < K ∧
      (∀ T ≥ 1, ∑ t ∈ Finset.Icc 1 T,
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) ≤
          K * run.β T) ∧
      ∀ T ≥ 1, ∃ tBar ∈ Finset.Icc 1 T,
        ‖run.z (tBar + 1) - run.z tBar‖ ^ 2 +
          ‖run.β tBar • (run.x (tBar + 1) - run.x tBar)‖ ^ 2 ≤ K * run.β T / T :=
  run.lyapunovPotential_choiceSU.continuing_analysis (choiceSU_isAdmissible P) hA

/-- Continuing primal-dual residual sum and best-iterate rate under `ConditionBI P` and
`choiceBIPow P p ξ δ σ` for any `p ∈ (0, 1)` when `1 - θ₂ ≤ qPaper` and every block constraint
matrix `P.A i` is nonzero. -/
theorem continuing_analysis_BIPow {P : Problem} (hBI : ConditionBI P) {p ξ δ σ : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hξ : 0 < ξ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hq : 1 - (choiceBIPow P p ξ δ σ).θ₂ ≤ qPaper P (choiceBIPow P p ξ δ σ))
    (hA : ∀ i : Fin P.n, P.A i ≠ 0) (run : IpdsAdmmRun P (choiceBIPow P p ξ δ σ)) :
    ∃ K : ℝ, 0 < K ∧
      (∀ T ≥ 1, ∑ t ∈ Finset.Icc 1 T,
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) ≤
          K * run.β T) ∧
      ∀ T ≥ 1, ∃ tBar ∈ Finset.Icc 1 T,
        ‖run.z (tBar + 1) - run.z tBar‖ ^ 2 +
          ‖run.β tBar • (run.x (tBar + 1) - run.x tBar)‖ ^ 2 ≤ K * run.β T / T := by
  have hadm := choiceBIPow_isAdmissible hBI hp hξ hδ hσ
  have hlyap := lyapunov_params_BIPow hBI p hξ hδ hσ
  exact (run.lyapunovPotential_BI hadm le_rfl hlyap.1 (hlyap.2.2 hq)).continuing_analysis hadm hA

/-- Continuing primal-dual residual sum and best-iterate rate under `ConditionBI P` and
`choiceBI P ξ δ σ` when `1 - θ₂ ≤ qPaper` and every block constraint matrix `P.A i` is nonzero. -/
theorem continuing_analysis_BI {P : Problem} (hBI : ConditionBI P) {ξ δ σ : ℝ}
    (hξ : 0 < ξ) (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hq : 1 - (choiceBI P ξ δ σ).θ₂ ≤ qPaper P (choiceBI P ξ δ σ))
    (hA : ∀ i : Fin P.n, P.A i ≠ 0) (run : IpdsAdmmRun P (choiceBI P ξ δ σ)) :
    ∃ K : ℝ, 0 < K ∧
      (∀ T ≥ 1, ∑ t ∈ Finset.Icc 1 T,
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) ≤
          K * run.β T) ∧
      ∀ T ≥ 1, ∃ tBar ∈ Finset.Icc 1 T,
        ‖run.z (tBar + 1) - run.z tBar‖ ^ 2 +
          ‖run.β tBar • (run.x (tBar + 1) - run.x tBar)‖ ^ 2 ≤ K * run.β T / T := by
  have hadm := choiceBI_isAdmissible hBI hξ hδ hσ
  have hlyap := lyapunov_params_BI hBI hξ hδ hσ
  exact (run.lyapunovPotential_BI hadm le_rfl hlyap.1 (hlyap.2.2 hq)).continuing_analysis hadm hA

/-! ### Critical-Point Component Bounds at the Surrogate Iterate -/

/-- Feasibility dual-step constant `C₁ = 1 / (σ * β₀)`. -/
noncomputable def critC1 (params : StepRule) (β₀ : ℝ) : ℝ := 1 / (params.σ * β₀)

/-- Feasibility inverse-penalty constant `C₂ = A_up * C_h / (δ * λ_up)`. -/
noncomputable def critC2 (P : Problem) (params : StepRule) : ℝ :=
  P.aUp * P.C_h / (params.δ * P.lamUp)

/-- Last-block stationarity dual-step constant `C₃ = |1 - 1 / σ| * A_up`. -/
noncomputable def critC3 (P : Problem) (params : StepRule) : ℝ := |1 - 1 / params.σ| * P.aUp

/-- Last-block stationarity primal-step constant `C₄ = qSharp * λ_up + L_n / β₀`. -/
noncomputable def critC4 (P : Problem) (params : StepRule) (β₀ : ℝ) : ℝ :=
  qSharp P params * P.lamUp + P.L P.lastIdx / β₀

/-- Last-block stationarity inverse-penalty constant `C₅ = L_n * C_h / (δ * λ_up)`. -/
noncomputable def critC5 (P : Problem) (params : StepRule) : ℝ :=
  P.L P.lastIdx * P.C_h / (params.δ * P.lamUp)

/-- Initial-blocks stationarity dual-step constant `C₆ = |1 - 1 / σ| * A_up * (n - 1)`. -/
noncomputable def critC6 (P : Problem) (params : StepRule) : ℝ :=
  |1 - 1 / params.σ| * P.aUp * ((P.n - 1 : ℕ) : ℝ)

/-- Initial-blocks stationarity primal-step constant
`C₇ = L_bar * √(n - 1) / β₀ + θ₁ * √(n - 1) * (L_bar / β₀ + A_up ^ 2) + A_up ^ 2 * (n - 1) * √n`.
-/
noncomputable def critC7 (P : Problem) (params : StepRule) (β₀ : ℝ) : ℝ :=
  P.lBar * Real.sqrt ((P.n - 1 : ℕ) : ℝ) / β₀ +
    params.θ₁ * Real.sqrt ((P.n - 1 : ℕ) : ℝ) * (P.lBar / β₀ + P.aUp ^ 2) +
    P.aUp ^ 2 * ((P.n - 1 : ℕ) : ℝ) * Real.sqrt (P.n : ℝ)

theorem critC1_def (params : StepRule) (β₀ : ℝ) : critC1 params β₀ = 1 / (params.σ * β₀) :=
  Eq.symm rfl
theorem critC2_def (P : Problem) (params : StepRule) :
    critC2 P params = P.aUp * P.C_h / (params.δ * P.lamUp) := Eq.symm rfl
theorem critC3_def (P : Problem) (params : StepRule) :
    critC3 P params = |1 - 1 / params.σ| * P.aUp := Eq.symm rfl
theorem critC4_def (P : Problem) (params : StepRule) (β₀ : ℝ) :
    critC4 P params β₀ = qSharp P params * P.lamUp + P.L P.lastIdx / β₀ := Eq.symm rfl
theorem critC5_def (P : Problem) (params : StepRule) :
    critC5 P params = P.L P.lastIdx * P.C_h / (params.δ * P.lamUp) := Eq.symm rfl
theorem critC6_def (P : Problem) (params : StepRule) :
    critC6 P params = |1 - 1 / params.σ| * P.aUp * ((P.n - 1 : ℕ) : ℝ) := Eq.symm rfl
theorem critC7_def (P : Problem) (params : StepRule) (β₀ : ℝ) :
    critC7 P params β₀ = P.lBar * Real.sqrt ((P.n - 1 : ℕ) : ℝ) / β₀ +
      params.θ₁ * Real.sqrt ((P.n - 1 : ℕ) : ℝ) * (P.lBar / β₀ + P.aUp ^ 2) +
      P.aUp ^ 2 * ((P.n - 1 : ℕ) : ℝ) * Real.sqrt (P.n : ℝ) := Eq.symm rfl

namespace IpdsAdmmRun

variable {P : Problem} {params : StepRule} (run : IpdsAdmmRun P params)

/-- Linear feasibility residual bound at the surrogate iterate `approxPoint (t + 1)`. -/
theorem norm_linResidual_approxPoint_succ_le (hp : params.IsAdmissible) (t : ℕ) :
    ‖P.linResidual (run.approxPoint (t + 1))‖ ≤
      critC1 params run.β₀ * ‖run.z (t + 1) - run.z t‖ + critC2 P params * (run.β t)⁻¹ := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, hδ, hσ, _⟩
  have hβ₀ := run.β₀_pos; have hβt := run.β_pos hp t
  have hβ_ge : run.β₀ ≤ run.β t := run.β_def t ▸ penaltySeq_ge_initial hβ₀.le hξ.le t
  have hres_decomp : P.linResidual (run.approxPoint (t + 1)) =
      P.linResidual (run.x (t + 1)) +
        matCLM (P.A P.lastIdx) (run.xBreve (t + 1) - (run.x (t + 1)).ofLp P.lastIdx) := by
    rw [run.approxPoint_def, P.linResidual_def, P.linResidual_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ P.lastIdx),
      ← Finset.add_sum_erase _ (fun j ↦ matCLM (P.A j) ((run.x (t + 1)).ofLp j))
        (Finset.mem_univ P.lastIdx), P.updateBlock_ofLp_self]
    have her : ∑ j ∈ Finset.univ.erase P.lastIdx,
          matCLM (P.A j) ((P.updateBlock (run.x (t + 1)) P.lastIdx (run.xBreve (t + 1))).ofLp j) =
        ∑ j ∈ Finset.univ.erase P.lastIdx, matCLM (P.A j) ((run.x (t + 1)).ofLp j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [P.updateBlock_ofLp_ne (Finset.ne_of_mem_erase hj)]
    rw [her, map_sub]; abel
  have h1 : ‖P.linResidual (run.x (t + 1))‖ ≤ critC1 params run.β₀ * ‖run.z (t + 1) - run.z t‖ := by
    have hσ_pos := hσ.1
    rw [run.linResidual_succ_eq hp t, norm_smul, Real.norm_of_nonneg (by positivity), critC1_def]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (mul_pos hσ.1 hβ₀) (mul_le_mul_of_nonneg_left hβ_ge hσ.1.le))
      (norm_nonneg _)
  have hprox := (run.step_last_properties hp t).2.2.2
  have h2 : ‖matCLM (P.A P.lastIdx) (run.xBreve (t + 1) - (run.x (t + 1)).ofLp P.lastIdx)‖ ≤
      critC2 P params * (run.β t)⁻¹ := by
    have hbrev : ‖run.xBreve (t + 1) - (run.x (t + 1)).ofLp P.lastIdx‖ ≤ run.μ t * P.C_h :=
      norm_sub_rev (run.xBreve (t + 1)) ((run.x (t + 1)).ofLp P.lastIdx) ▸ hprox
    have hop := ((matCLM (P.A P.lastIdx)).le_opNorm _).trans
      (mul_le_mul (P.norm_matCLM_le_aUp P.lastIdx) hbrev (norm_nonneg _) P.aUp_nonneg)
    refine hop.trans_eq ?_
    rw [run.μ_def, smoothingSeq_def, ← run.β_def, critC2_def]
    field_simp [hδ.ne', P.lamUp_pos.ne', hβt.ne']
  exact (hres_decomp ▸ norm_add_le _ _).trans (add_le_add h1 h2)

private lemma infDist_stationaritySet_last_le_block (hp : params.IsAdmissible) (t : ℕ) :
    Metric.infDist 0 (P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) P.lastIdx) ≤
      critC3 P params * ‖run.z (t + 1) - run.z t‖ +
        critC4 P params run.β₀ *
          (run.β t * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖) +
        critC5 P params * (run.β t)⁻¹ := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, hδ, hσ, _, hθ₂⟩
  have hβ₀ := run.β₀_pos; have hβt := run.β_pos hp t
  have hβ_ge : run.β₀ ≤ run.β t := run.β_def t ▸ penaltySeq_ge_initial hβ₀.le hξ.le t
  have hprop := run.step_last_properties hp t; dsimp only at hprop
  rcases hprop with ⟨_, hgrad0, hsub, hprox⟩
  set gt := P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) (run.β t) P.lastIdx
  set ρt := params.θ₂ * P.blockLip (run.β t) P.lastIdx
  have hρt : 0 < ρt := mul_pos hθ₂ (P.blockLip_lastIdx_pos hβt)
  set gLast := ρt • (((run.x t).ofLp P.lastIdx - ρt⁻¹ • gt) - (run.x (t + 1)).ofLp P.lastIdx)
  have hgLast_eq : gLast =
      gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) := by
    have hsm : gLast =
        -(gt + ρt • (run.x (t + 1)).ofLp P.lastIdx - ρt • (run.x t).ofLp P.lastIdx) := by
      dsimp only [gLast]; rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hρt.ne', one_smul]
      abel
    rw [smul_sub] at hgrad0; rw [hsm]
    exact eq_of_sub_eq_zero (by
      rw [show -(gt + ρt • (run.x (t + 1)).ofLp P.lastIdx - ρt • (run.x t).ofLp P.lastIdx) -
          gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) =
        -(gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) + gt +
          (ρt • (run.x (t + 1)).ofLp P.lastIdx - ρt • (run.x t).ofLp P.lastIdx)) by abel,
        hgrad0, neg_zero])
  set vLast := gradient (P.f P.lastIdx) (run.xBreve (t + 1)) + gLast +
    matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1))
  have hv_mem : vLast ∈ P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) P.lastIdx := by
    rw [P.stationaritySet_def, run.approxPoint_def, P.updateBlock_ofLp_self]
    exact ⟨gLast, hsub, rfl⟩
  have hfo := congrArg ((1 / params.σ) • ·) (run.first_order_last hp t)
  simp only [smul_add, smul_zero, smul_smul, one_div_mul_cancel hσ.1.ne', one_smul] at hfo
  have hv_eq : vLast = (1 - 1 / params.σ) • matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) -
      run.uLastSucc t +
      (gradient (P.f P.lastIdx) (run.xBreve (t + 1)) -
        gradient (P.f P.lastIdx) ((run.x t).ofLp P.lastIdx)) := by
    have hz_split : matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1)) =
        matCLM ((P.A P.lastIdx)ᵀ) (run.z t) +
          matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) := by
      rw [← map_add, add_sub_cancel]
    dsimp only [vLast]; rw [hgLast_eq, hz_split, sub_smul, one_smul]
    rw [run.wLastSucc_def] at hfo
    exact eq_of_sub_eq_zero (by rw [← add_zero (_ - _)]; nth_rw 2 [← hfo]; abel)
  have hdist : Metric.infDist 0
      (P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) P.lastIdx) ≤ ‖vLast‖ :=
    (Metric.infDist_le_dist_of_mem hv_mem).trans_eq (dist_zero_left vLast)
  have ht1 : ‖(1 - 1 / params.σ) • matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t)‖ ≤
      critC3 P params * ‖run.z (t + 1) - run.z t‖ := by
    rw [norm_smul, Real.norm_eq_abs, critC3_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((matCLM ((P.A P.lastIdx)ᵀ)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_matCLM_transpose (P.A P.lastIdx) ▸
        P.norm_matCLM_le_aUp P.lastIdx) (norm_nonneg _))) (abs_nonneg _)
  set dxn := (run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx
  have ht2 : ‖run.uLastSucc t‖ ≤ qSharp P params * P.lamUp * (run.β t * ‖dxn‖) :=
    (run.norm_uLastSucc_le hp t).trans_eq (mul_assoc _ _ _)
  have ht3 : ‖gradient (P.f P.lastIdx) (run.xBreve (t + 1)) -
      gradient (P.f P.lastIdx) ((run.x t).ofLp P.lastIdx)‖ ≤
      (P.L P.lastIdx / run.β₀) * (run.β t * ‖dxn‖) + critC5 P params * (run.β t)⁻¹ := by
    have hlip := (P.f_smooth P.lastIdx).lipschitz (run.xBreve (t + 1)) ((run.x t).ofLp P.lastIdx)
    have hsplit_x : run.xBreve (t + 1) - (run.x t).ofLp P.lastIdx =
        dxn - ((run.x (t + 1)).ofLp P.lastIdx - run.xBreve (t + 1)) := by dsimp only [dxn]; abel
    rw [hsplit_x] at hlip
    have htri := hlip.trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add le_rfl hprox)) (P.L_nonneg P.lastIdx))
    have hpart1 : P.L P.lastIdx * ‖dxn‖ ≤ (P.L P.lastIdx / run.β₀) * (run.β t * ‖dxn‖) := by
      calc P.L P.lastIdx * ‖dxn‖
          = (P.L P.lastIdx / run.β t) * (run.β t * ‖dxn‖) := by field_simp [hβt.ne']
        _ ≤ (P.L P.lastIdx / run.β₀) * (run.β t * ‖dxn‖) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (P.L_nonneg P.lastIdx) hβ₀ hβ_ge) (by positivity)
    have hpart2 : P.L P.lastIdx * (run.μ t * P.C_h) = critC5 P params * (run.β t)⁻¹ := by
      rw [run.μ_def, smoothingSeq_def, ← run.β_def, critC5_def]
      field_simp [hδ.ne', P.lamUp_pos.ne', hβt.ne']
    linarith
  have hv_norm : ‖vLast‖ ≤ ‖(1 - 1 / params.σ) • matCLM ((P.A P.lastIdx)ᵀ)
      (run.z (t + 1) - run.z t)‖ + ‖run.uLastSucc t‖ +
      ‖gradient (P.f P.lastIdx) (run.xBreve (t + 1)) -
        gradient (P.f P.lastIdx) ((run.x t).ofLp P.lastIdx)‖ :=
    (hv_eq ▸ norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [critC4_def]; linarith

/-- Last-block stationarity distance bound at `(approxPoint (t + 1), z (t + 1))`. -/
theorem infDist_stationaritySet_last_le (hp : params.IsAdmissible) (t : ℕ) :
    Metric.infDist 0 (P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) P.lastIdx) ≤
      critC3 P params * ‖run.z (t + 1) - run.z t‖ +
        critC4 P params run.β₀ * ‖run.β t • (run.x (t + 1) - run.x t)‖ +
        critC5 P params * (run.β t)⁻¹ := by
  have hβt := (run.β_pos hp t).le
  have hdx : run.β t * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ≤
      ‖run.β t • (run.x (t + 1) - run.x t)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hβt]
    exact mul_le_mul_of_nonneg_left (norm_ofLp_le (run.x (t + 1) - run.x t) P.lastIdx) hβt
  have hc4 : 0 ≤ critC4 P params run.β₀ := by
    rw [critC4_def]
    have := qSharp_nonneg P hp; have := P.lamUp_pos; have := P.L_nonneg P.lastIdx
    have := run.β₀_pos; positivity
  exact (run.infDist_stationaritySet_last_le_block hp t).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdx hc4)) le_rfl)

private lemma infDist_stationaritySet_init_le_raw (hp : params.IsAdmissible) (t : ℕ)
    {i : Fin P.n} (hi : i ∈ initBlocks P.n) :
    Metric.infDist 0 (P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) i) ≤
      |1 - 1 / params.σ| * P.aUp * ‖run.z (t + 1) - run.z t‖ +
        (P.L i + params.θ₁ * P.blockLip (run.β t) i) *
          ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ +
        run.β t * P.aUp *
          ∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, _, _, hσ, hθ₁, _⟩
  have hβt := run.β_pos hp t
  set dz := run.z (t + 1) - run.z t
  obtain ⟨gi, hgi_sub, _, hfo_raw⟩ := run.first_order_init hp t hi
  have hfo := congrArg ((1 / params.σ) • ·) hfo_raw
  simp only [smul_add, smul_zero, smul_smul, one_div_mul_cancel hσ.1.ne', one_smul] at hfo
  set vi := gradient (P.f i) ((run.x (t + 1)).ofLp i) + gi + matCLM ((P.A i)ᵀ) (run.z (t + 1))
  have hvi_mem : vi ∈ P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) i := by
    rw [P.stationaritySet_def, run.approxPoint_def,
      P.updateBlock_ofLp_ne (mem_initBlocks_iff.mp hi)]
    exact ⟨gi, hgi_sub, rfl⟩
  have hvi_eq : vi = (1 - 1 / params.σ) • matCLM ((P.A i)ᵀ) dz +
      (gradient (P.f i) ((run.x (t + 1)).ofLp i) - gradient (P.f i) ((run.x t).ofLp i)) -
      run.uInitSucc t i := by
    have hz_sp : matCLM ((P.A i)ᵀ) (run.z (t + 1)) =
        matCLM ((P.A i)ᵀ) (run.z t) + matCLM ((P.A i)ᵀ) dz := by
      dsimp only [dz]; rw [← map_add, add_sub_cancel]
    dsimp only [vi, dz] at hfo ⊢; rw [hz_sp, sub_smul, one_smul]
    exact eq_of_sub_eq_zero (by rw [← add_zero (_ - _)]; nth_rw 2 [← hfo]; abel)
  have h1 : ‖(1 - 1 / params.σ) • matCLM ((P.A i)ᵀ) dz‖ ≤ |1 - 1 / params.σ| * P.aUp * ‖dz‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((matCLM ((P.A i)ᵀ)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_matCLM_transpose (P.A i) ▸ P.norm_matCLM_le_aUp i)
        (norm_nonneg _))) (abs_nonneg _)
  have h2 := (P.f_smooth i).lipschitz ((run.x (t + 1)).ofLp i) ((run.x t).ofLp i)
  set s := ∑ j ∈ Finset.univ.filter (fun j : Fin P.n ↦ i ≤ j),
    matCLM (P.A j) ((run.x (t + 1)).ofLp j - (run.x t).ofLp j)
  have hs : ‖s‖ ≤
      ∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ (matCLM (P.A j)).le_opNorm _).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hu_sum : ‖run.β t • matCLM ((P.A i)ᵀ) s‖ ≤
      run.β t * P.aUp *
        ∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ := by
    rw [norm_smul, Real.norm_of_nonneg hβt.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((matCLM ((P.A i)ᵀ)).le_opNorm s).trans
      ((mul_le_mul_of_nonneg_right (norm_matCLM_transpose (P.A i) ▸ P.norm_matCLM_le_aUp i)
        (norm_nonneg s)).trans (mul_le_mul_of_nonneg_left hs P.aUp_nonneg))) hβt.le
  have h3 : ‖run.uInitSucc t i‖ ≤
      params.θ₁ * P.blockLip (run.β t) i * ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ +
        run.β t * P.aUp *
          ∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ := by
    rw [run.uInitSucc_def]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hu_sum)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hθ₁.le (P.blockLip_nonneg hβt.le i))]
  have hdist := (Metric.infDist_le_dist_of_mem hvi_mem).trans_eq (dist_zero_left vi)
  have hvi_norm : ‖vi‖ ≤ ‖(1 - 1 / params.σ) • matCLM ((P.A i)ᵀ) dz‖ +
      ‖gradient (P.f i) ((run.x (t + 1)).ofLp i) - gradient (P.f i) ((run.x t).ofLp i)‖ +
      ‖run.uInitSucc t i‖ :=
    (hvi_eq ▸ norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Initial-blocks stationarity distance sum bound at `(approxPoint (t + 1), z (t + 1))`. -/
theorem sum_infDist_stationaritySet_init_le (hp : params.IsAdmissible) (t : ℕ) :
    ∑ i ∈ initBlocks P.n,
        Metric.infDist 0 (P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) i) ≤
      critC6 P params * ‖run.z (t + 1) - run.z t‖ +
        critC7 P params run.β₀ * ‖run.β t • (run.x (t + 1) - run.x t)‖ := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, _, hθ₁, _⟩
  have hβ₀ := run.β₀_pos; have hβt := run.β_pos hp t
  have hβ_ge : run.β₀ ≤ run.β t := run.β_def t ▸ penaltySeq_ge_initial hβ₀.le hξ.le t
  set dx := run.x (t + 1) - run.x t
  set dz := run.z (t + 1) - run.z t
  have hlBar_β : P.lBar ≤ (P.lBar / run.β₀) * run.β t := by
    calc P.lBar = (P.lBar / run.β₀) * run.β₀ := by field_simp [hβ₀.ne']
      _ ≤ (P.lBar / run.β₀) * run.β t :=
          mul_le_mul_of_nonneg_left hβ_ge (div_nonneg P.lBar_nonneg hβ₀.le)
  have hsum_j : run.β t * P.aUp * (∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖dx.ofLp j‖) ≤
      P.aUp ^ 2 * Real.sqrt (P.n : ℝ) * ‖run.β t • dx‖ := by
    have h1 : ∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖dx.ofLp j‖ ≤
        P.aUp * (Real.sqrt (P.n : ℝ) * ‖dx‖) := by
      calc ∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖dx.ofLp j‖
          ≤ ∑ j : Fin P.n, P.aUp * ‖dx.ofLp j‖ :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (P.norm_matCLM_le_aUp j) (norm_nonneg _)
        _ = P.aUp * ∑ j : Fin P.n, ‖dx.ofLp j‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ P.aUp * (Real.sqrt (P.n : ℝ) * ‖dx‖) := mul_le_mul_of_nonneg_left
            (by simpa only [Finset.card_fin] using sum_norm_ofLp_le Finset.univ dx) P.aUp_nonneg
    calc run.β t * P.aUp * (∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖dx.ofLp j‖)
        ≤ run.β t * P.aUp * (P.aUp * (Real.sqrt (P.n : ℝ) * ‖dx‖)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hβt.le P.aUp_nonneg)
      _ = P.aUp ^ 2 * Real.sqrt (P.n : ℝ) * (run.β t * ‖dx‖) := by ring
      _ = P.aUp ^ 2 * Real.sqrt (P.n : ℝ) * ‖run.β t • dx‖ := by
          rw [norm_smul, Real.norm_of_nonneg hβt.le]
  have hpoint : ∀ i ∈ initBlocks P.n,
      Metric.infDist 0 (P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) i) ≤
        |1 - 1 / params.σ| * P.aUp * ‖dz‖ +
          (P.lBar / run.β₀ + params.θ₁ * (P.lBar / run.β₀ + P.aUp ^ 2)) *
            (run.β t * ‖dx.ofLp i‖) +
          P.aUp ^ 2 * Real.sqrt (P.n : ℝ) * ‖run.β t • dx‖ := fun i hi ↦ by
    have hraw : Metric.infDist 0 (P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) i) ≤
        |1 - 1 / params.σ| * P.aUp * ‖dz‖ +
          (P.L i + params.θ₁ * P.blockLip (run.β t) i) * ‖dx.ofLp i‖ +
          run.β t * P.aUp * ∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖dx.ofLp j‖ :=
      run.infDist_stationaritySet_init_le_raw hp t hi
    have hLi : P.L i ≤ (P.lBar / run.β₀) * run.β t := (P.L_le_lBar i).trans hlBar_β
    have hlip_i : P.blockLip (run.β t) i ≤ (P.lBar / run.β₀ + P.aUp ^ 2) * run.β t := by
      rw [P.blockLip_def, add_mul]
      exact add_le_add hLi (by
        rw [mul_comm (run.β t)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (P.norm_matCLM_le_aUp i) 2) hβt.le)
    have hcoef : (P.L i + params.θ₁ * P.blockLip (run.β t) i) * ‖dx.ofLp i‖ ≤
        (P.lBar / run.β₀ + params.θ₁ * (P.lBar / run.β₀ + P.aUp ^ 2)) *
          (run.β t * ‖dx.ofLp i‖) :=
      (mul_le_mul_of_nonneg_right (add_le_add hLi (mul_le_mul_of_nonneg_left hlip_i hθ₁.le))
        (norm_nonneg _)).trans_eq (by ring)
    linarith [hraw, hcoef, hsum_j]
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_initBlocks_eq,
    ← Finset.mul_sum] at hsum
  have hcs_init : run.β t * (∑ i ∈ initBlocks P.n, ‖dx.ofLp i‖) ≤
      Real.sqrt ((P.n - 1 : ℕ) : ℝ) * ‖run.β t • dx‖ := by
    calc run.β t * (∑ i ∈ initBlocks P.n, ‖dx.ofLp i‖)
        ≤ run.β t * (Real.sqrt ((P.n - 1 : ℕ) : ℝ) * ‖dx‖) :=
          mul_le_mul_of_nonneg_left
            (card_initBlocks_eq P.n ▸ sum_norm_ofLp_le (initBlocks P.n) dx) hβt.le
      _ = Real.sqrt ((P.n - 1 : ℕ) : ℝ) * (run.β t * ‖dx‖) := by ring
      _ = Real.sqrt ((P.n - 1 : ℕ) : ℝ) * ‖run.β t • dx‖ := by
          rw [norm_smul, Real.norm_of_nonneg hβt.le]
  have hmid := mul_le_mul_of_nonneg_left hcs_init
    (by have := P.lBar_nonneg; positivity :
      0 ≤ P.lBar / run.β₀ + params.θ₁ * (P.lBar / run.β₀ + P.aUp ^ 2))
  change _ ≤ critC6 P params * ‖dz‖ + critC7 P params run.β₀ * ‖run.β t • dx‖
  rw [critC6_def, critC7_def]
  exact (hsum.trans (add_le_add (add_le_add le_rfl hmid) le_rfl)).trans_eq (by ring)

/-- Combined approximate critical-point residual bound at `(approxPoint (t + 1), z (t + 1))`. -/
theorem critResidual_approxPoint_succ_le (hp : params.IsAdmissible) (t : ℕ) :
    P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
      (critC1 params run.β₀ + critC3 P params + critC6 P params) * ‖run.z (t + 1) - run.z t‖ +
        (critC4 P params run.β₀ + critC7 P params run.β₀) *
          ‖run.β t • (run.x (t + 1) - run.x t)‖ +
        (critC2 P params + critC5 P params) * (run.β t)⁻¹ := by
  rw [P.critResidual_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.lastIdx), ← initBlocks_def]
  linarith [run.norm_linResidual_approxPoint_succ_le hp t,
    run.infDist_stationaritySet_last_le hp t, run.sum_infDist_stationaritySet_init_le hp t]

end IpdsAdmmRun

/-! ### Ergodic and Best-Iterate Iteration Complexity -/

namespace LyapunovPotential

variable {P : Problem} {params : StepRule} {run : IpdsAdmmRun P params}
  (L : LyapunovPotential P params run)

private lemma block_energy_sqrt_le (hp : params.IsAdmissible) (t : ℕ) (j : Fin P.n) :
    Real.sqrt (run.β t *
        (P.blockLip (run.β t) j * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ ^ 2)) ≤
      Real.sqrt (1 / min (eps1 params) L.ε₂) * Real.sqrt (run.β t * run.stepEnergy L.ε₂ t) := by
  have hβt := run.β_pos hp t
  set εx := min (eps1 params) L.ε₂
  have hεx : 0 < εx := lt_min L.eps1_pos L.eps2_pos
  have hE_nn := run.stepEnergy_nonneg hp L.eps1_pos.le L.eps2_pos.le t
  have hscaled : εx * (P.blockLip (run.β t) j * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ ^ 2) ≤
      run.stepEnergy L.ε₂ t := by
    by_cases hj : j ∈ initBlocks P.n
    · have hsingle := Finset.single_le_sum
        (f := fun i ↦ P.blockLip (run.β t) i * ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2)
        (fun i _ ↦ mul_nonneg (P.blockLip_nonneg hβt.le i) (sq_nonneg _)) hj
      have h1 := (mul_le_mul_of_nonneg_left hsingle hεx.le).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.blockLip_nonneg hβt.le i) (sq_nonneg _)))
      have h2 : 0 ≤ L.ε₂ * P.blockLip (run.β t) P.lastIdx *
          ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 :=
        mul_assoc L.ε₂ _ _ ▸ mul_nonneg L.eps2_pos.le
          (mul_nonneg (P.blockLip_nonneg hβt.le P.lastIdx) (sq_nonneg _))
      have h3 : 0 ≤ (eps3 params / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2 := by
        rw [eps3_def]; have := (StepRule.isAdmissible_iff.mp hp).2.1; positivity
      rw [run.stepEnergy_def]; linarith
    · have hj_last : j = P.lastIdx := not_not.mp (mt mem_initBlocks_iff.mpr hj)
      subst hj_last
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _)
        (mul_nonneg (P.blockLip_nonneg hβt.le P.lastIdx) (sq_nonneg _))).trans_eq
        (mul_assoc _ _ _).symm).trans (run.stepEnergy_parts_le hp L.eps1_pos.le L.eps2_pos.le t).2.1
  have hdiv : P.blockLip (run.β t) j * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ ^ 2 ≤
      (1 / εx) * run.stepEnergy L.ε₂ t := by
    rw [one_div_mul_eq_div, le_div_iff₀ hεx]; linarith
  refine le_of_nonneg_of_sq_le (Real.sqrt_nonneg _) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hβt.le (mul_nonneg (P.blockLip_nonneg hβt.le j)
    (sq_nonneg _))), Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg hβt.le hE_nn)]
  exact (mul_le_mul_of_nonneg_left hdiv hβt.le).trans_eq (by ring)

include L in
private lemma critResidual_approxPoint_succ_le_stepEnergy (hp : params.IsAdmissible) :
    ∃ cStep : ℝ, 0 < cStep ∧ ∀ t : ℕ,
      P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        cStep * Real.sqrt (run.β t * run.stepEnergy L.ε₂ t) +
          (critC2 P params + critC5 P params) * (run.β t)⁻¹ := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, hσ, hθ₁, _⟩
  have hβ₀ := run.β₀_pos; have hlamUp := P.lamUp_pos; have haUp := P.aUp_nonneg
  have hlBar := P.lBar_nonneg; have hLn := P.L_nonneg P.lastIdx; have hq := qSharp_nonneg P hp
  have hεx : 0 < min (eps1 params) L.ε₂ := lt_min L.eps1_pos L.eps2_pos
  have hε₃ : 0 < eps3 params := by rw [eps3_def]; exact hξ
  have hσ_pos := hσ.1
  have hc1_pos : 0 < critC1 params run.β₀ := by rw [critC1_def]; positivity
  have hc3_nn : 0 ≤ critC3 P params := by rw [critC3_def]; positivity
  have hc4_nn : 0 ≤ critC4 P params run.β₀ := by rw [critC4_def]; positivity
  have hc6_nn : 0 ≤ critC6 P params := by rw [critC6_def]; positivity
  set cInit := Real.sqrt (P.lBar / run.β₀) +
    params.θ₁ * Real.sqrt (P.lBar / run.β₀ + P.aUp ^ 2) + P.aUp * (P.n : ℝ)
  set cStep := (critC1 params run.β₀ + critC3 P params + critC6 P params) *
      Real.sqrt (1 / eps3 params) +
    (critC4 P params run.β₀ * Real.sqrt (1 / P.lamUp) + ((P.n - 1 : ℕ) : ℝ) * cInit) *
      Real.sqrt (1 / min (eps1 params) L.ε₂)
  have hcStep_pos : 0 < cStep := by
    dsimp only [cStep, cInit]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity)))
      (by positivity)
  refine ⟨cStep, hcStep_pos, fun t ↦ ?_⟩
  have hβt := run.β_pos hp t
  have hβ_ge : run.β₀ ≤ run.β t := run.β_def t ▸ penaltySeq_ge_initial hβ₀.le hξ.le t
  have hE_nn := run.stepEnergy_nonneg hp L.eps1_pos.le L.eps2_pos.le t
  set S := Real.sqrt (run.β t * run.stepEnergy L.ε₂ t)
  set B : Fin P.n → ℝ := fun j ↦ Real.sqrt (run.β t *
    (P.blockLip (run.β t) j * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ ^ 2))
  have hB_sq : ∀ j : Fin P.n, B j ^ 2 =
      run.β t * (P.blockLip (run.β t) j * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ ^ 2) :=
    fun j ↦ Real.sq_sqrt (mul_nonneg hβt.le
      (mul_nonneg (P.blockLip_nonneg hβt.le j) (sq_nonneg _)))
  have hdz_le : ‖run.z (t + 1) - run.z t‖ ≤ Real.sqrt (1 / eps3 params) * S := by
    refine le_of_nonneg_of_sq_le (norm_nonneg _) (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg hβt.le hE_nn)]
    have h3 := (run.stepEnergy_parts_le hp L.eps1_pos.le L.eps2_pos.le t).2.2
    exact (show ‖run.z (t + 1) - run.z t‖ ^ 2 =
        (run.β t / eps3 params) * ((eps3 params / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2) by
      field_simp [hε₃.ne', hβt.ne']).trans_le
      ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring))
  have hlast_dx : run.β t * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ≤
      Real.sqrt (1 / P.lamUp) * (Real.sqrt (1 / min (eps1 params) L.ε₂) * S) := by
    have h1 : run.β t * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ≤
        Real.sqrt (1 / P.lamUp) * B P.lastIdx := by
      refine le_of_nonneg_of_sq_le (by positivity) (by positivity) ?_
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), hB_sq P.lastIdx]
      have hlip : run.β t * P.lamUp ≤ P.blockLip (run.β t) P.lastIdx := by
        rw [P.blockLip_lastIdx]; linarith
      exact (show (run.β t * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖) ^ 2 =
          (1 / P.lamUp) * (run.β t * ((run.β t * P.lamUp) *
            ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2)) by
        field_simp [hlamUp.ne']).trans_le (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlip (sq_nonneg _)) hβt.le)
          (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_left (L.block_energy_sqrt_le hp t P.lastIdx)
      (Real.sqrt_nonneg _))
  have hlBar_β : P.lBar ≤ (P.lBar / run.β₀) * run.β t := by
    calc P.lBar = (P.lBar / run.β₀) * run.β₀ := by field_simp [hβ₀.ne']
      _ ≤ (P.lBar / run.β₀) * run.β t :=
          mul_le_mul_of_nonneg_left hβ_ge (div_nonneg hlBar hβ₀.le)
  have hsum_A : run.β t * P.aUp *
        (∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖) ≤
      P.aUp * (P.n : ℝ) * (Real.sqrt (1 / min (eps1 params) L.ε₂) * S) := by
    have hj_le : ∀ j : Fin P.n,
        run.β t * (‖matCLM (P.A j)‖ * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖) ≤
          Real.sqrt (1 / min (eps1 params) L.ε₂) * S := fun j ↦ by
      refine (le_of_nonneg_of_sq_le (by positivity) (Real.sqrt_nonneg _) ?_).trans
        (L.block_energy_sqrt_le hp t j)
      rw [hB_sq j]
      have hlip_j : run.β t * ‖matCLM (P.A j)‖ ^ 2 ≤ P.blockLip (run.β t) j := by
        rw [P.blockLip_def]; linarith [P.L_nonneg j]
      exact (show (run.β t * (‖matCLM (P.A j)‖ *
            ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖)) ^ 2 =
          run.β t * ((run.β t * ‖matCLM (P.A j)‖ ^ 2) *
            ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖ ^ 2) by ring).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlip_j (sq_nonneg _)) hβt.le)
    calc run.β t * P.aUp *
          (∑ j : Fin P.n, ‖matCLM (P.A j)‖ * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖)
        = P.aUp * ∑ j : Fin P.n,
            run.β t * (‖matCLM (P.A j)‖ * ‖(run.x (t + 1)).ofLp j - (run.x t).ofLp j‖) := by
          rw [mul_comm (run.β t), mul_assoc, Finset.mul_sum]
      _ ≤ P.aUp * ∑ _j : Fin P.n, (Real.sqrt (1 / min (eps1 params) L.ε₂) * S) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_le j) haUp
      _ = P.aUp * (P.n : ℝ) * (Real.sqrt (1 / min (eps1 params) L.ε₂) * S) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hinit_pt : ∀ i ∈ initBlocks P.n,
      Metric.infDist 0 (P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) i) ≤
        |1 - 1 / params.σ| * P.aUp * ‖run.z (t + 1) - run.z t‖ +
          cInit * (Real.sqrt (1 / min (eps1 params) L.ε₂) * S) := fun i hi ↦ by
    set dxi := ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖
    have hLi_le : P.L i * dxi ≤ Real.sqrt (P.lBar / run.β₀) * B i := by
      refine le_of_nonneg_of_sq_le (mul_nonneg (P.L_nonneg i) (norm_nonneg _)) (by positivity) ?_
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), hB_sq i]
      have h1 : P.L i ≤ (P.lBar / run.β₀) * run.β t := (P.L_le_lBar i).trans hlBar_β
      have h2 : P.L i ≤ P.blockLip (run.β t) i := by
        rw [P.blockLip_def]; exact le_add_of_nonneg_right (by positivity)
      exact (show (P.L i * dxi) ^ 2 = P.L i * (P.L i * dxi ^ 2) by ring).trans_le
        ((mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
          (mul_nonneg (P.L_nonneg i) (sq_nonneg _)) (by positivity)).trans_eq (by ring))
    have hLip_le : P.blockLip (run.β t) i * dxi ≤
        Real.sqrt (P.lBar / run.β₀ + P.aUp ^ 2) * B i := by
      refine le_of_nonneg_of_sq_le
        (mul_nonneg (P.blockLip_nonneg hβt.le i) (norm_nonneg _)) (by positivity) ?_
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), hB_sq i]
      have hlip_i : P.blockLip (run.β t) i ≤ (P.lBar / run.β₀ + P.aUp ^ 2) * run.β t := by
        rw [P.blockLip_def, add_mul]
        exact add_le_add ((P.L_le_lBar i).trans hlBar_β) (by
          rw [mul_comm (run.β t)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (P.norm_matCLM_le_aUp i) 2) hβt.le)
      exact (show (P.blockLip (run.β t) i * dxi) ^ 2 =
          P.blockLip (run.β t) i * (P.blockLip (run.β t) i * dxi ^ 2) by ring).trans_le
        ((mul_le_mul_of_nonneg_right hlip_i
          (mul_nonneg (P.blockLip_nonneg hβt.le i) (sq_nonneg _))).trans_eq (by ring))
    have hBi := L.block_energy_sqrt_le hp t i
    have hcomb : (P.L i + params.θ₁ * P.blockLip (run.β t) i) * dxi ≤
        (Real.sqrt (P.lBar / run.β₀) +
          params.θ₁ * Real.sqrt (P.lBar / run.β₀ + P.aUp ^ 2)) *
          (Real.sqrt (1 / min (eps1 params) L.ε₂) * S) := by
      have hθLip := mul_le_mul_of_nonneg_left hLip_le hθ₁.le
      have hB_sc := mul_le_mul_of_nonneg_left hBi (by positivity :
        0 ≤ Real.sqrt (P.lBar / run.β₀) + params.θ₁ * Real.sqrt (P.lBar / run.β₀ + P.aUp ^ 2))
      linarith
    have hraw := run.infDist_stationaritySet_init_le_raw hp t hi
    dsimp only [cInit]; linarith
  have hinit_sum := Finset.sum_le_sum hinit_pt
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    card_initBlocks_eq] at hinit_sum
  have hfeas := run.norm_linResidual_approxPoint_succ_le hp t
  have hlast := (run.infDist_stationaritySet_last_le_block hp t).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlast_dx hc4_nn)) le_rfl)
  have hdz_sc := mul_le_mul_of_nonneg_left hdz_le
    (show 0 ≤ critC1 params run.β₀ + critC3 P params + critC6 P params by positivity)
  rw [P.critResidual_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.lastIdx), ← initBlocks_def]
  have hc6_eq : ((P.n - 1 : ℕ) : ℝ) * (|1 - 1 / params.σ| * P.aUp * ‖run.z (t + 1) - run.z t‖) =
      critC6 P params * ‖run.z (t + 1) - run.z t‖ := by rw [critC6_def]; ring
  dsimp only [cStep]; linarith

include L in
private theorem ergodic_critResidual_le (hp : params.IsAdmissible) :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧ ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        D₁ * (T : ℝ) ^ ((params.p - 1) / 2) + D₂ * (T : ℝ) ^ (-params.p) := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, hδ, _⟩
  obtain ⟨θUnder, hθ⟩ := L.theta_bddBelow hp
  obtain ⟨cStep, hcStep_pos, hpt⟩ := L.critResidual_approxPoint_succ_le_stepEnergy hp
  have hβ₀ := run.β₀_pos; have hlamUp := P.lamUp_pos; have haUp := P.aUp_nonneg
  have hLn := P.L_nonneg P.lastIdx
  set cInv := critC2 P params + critC5 P params
  have hcInv_nn : 0 ≤ cInv := by dsimp only [cInv]; rw [critC2_def, critC5_def]; positivity
  have h1p_pos : 0 < 1 - params.p := sub_pos.mpr hp_mem.2
  set E₀ := max (L.eBar θUnder) 1
  have hE₀_pos : 0 < E₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M := E₀ * run.β₀ * (1 + params.ξ)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  set D₁ := cStep * Real.sqrt M
  set D₂ := max (cInv / (run.β₀ * params.ξ * (1 - params.p))) 1
  refine ⟨D₁, D₂, mul_pos hcStep_pos (Real.sqrt_pos.mpr hM_pos),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun T hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hβT_le : run.β T ≤ run.β₀ * (1 + params.ξ) * (T : ℝ) ^ params.p := by
    rw [run.β_def, penaltySeq_def]
    have h1_le : (1 : ℝ) ≤ (T : ℝ) ^ params.p := Real.one_le_rpow hT_ge1 hp_mem.1.le
    nlinarith
  have hsum_β : ∑ t ∈ Finset.Icc 1 T, run.β t ≤ (T : ℝ) * run.β T := by
    calc ∑ t ∈ Finset.Icc 1 T, run.β t
        ≤ ∑ _t ∈ Finset.Icc 1 T, run.β T := Finset.sum_le_sum fun t ht ↦ by
          rw [run.β_def, run.β_def]
          exact penaltySeq_mono hβ₀.le hξ.le hp_mem.1.le (Finset.mem_Icc.mp ht).2
      _ = (T : ℝ) * run.β T := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show T + 1 - 1 = T by omega]
  have hsum_E : ∑ t ∈ Finset.Icc 1 T, run.stepEnergy L.ε₂ t ≤ E₀ :=
    (L.sum_stepEnergy_le hp hθ hT).trans (le_max_left _ _)
  have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T)
    (fun t ↦ Real.sqrt (run.β t)) (fun t ↦ Real.sqrt (run.stepEnergy L.ε₂ t))
  have hcs_lhs : ∑ t ∈ Finset.Icc 1 T, Real.sqrt (run.β t) * Real.sqrt (run.stepEnergy L.ε₂ t) =
      ∑ t ∈ Finset.Icc 1 T, Real.sqrt (run.β t * run.stepEnergy L.ε₂ t) :=
    Finset.sum_congr rfl fun t _ ↦ (Real.sqrt_mul (run.β_pos hp t).le _).symm
  have hcs_β : ∑ t ∈ Finset.Icc 1 T, Real.sqrt (run.β t) ^ 2 = ∑ t ∈ Finset.Icc 1 T, run.β t :=
    Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (run.β_pos hp t).le
  have hcs_E : ∑ t ∈ Finset.Icc 1 T, Real.sqrt (run.stepEnergy L.ε₂ t) ^ 2 =
      ∑ t ∈ Finset.Icc 1 T, run.stepEnergy L.ε₂ t :=
    Finset.sum_congr rfl fun t _ ↦
      Real.sq_sqrt (run.stepEnergy_nonneg hp L.eps1_pos.le L.eps2_pos.le t)
  rw [hcs_lhs, hcs_β, hcs_E] at hcs_raw
  have havg1 : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, Real.sqrt (run.β t * run.stepEnergy L.ε₂ t) ≤
      Real.sqrt M * (T : ℝ) ^ ((params.p - 1) / 2) := by
    refine le_of_nonneg_of_sq_le
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
      (by positivity) ?_
    have hprod : (∑ t ∈ Finset.Icc 1 T, Real.sqrt (run.β t * run.stepEnergy L.ε₂ t)) ^ 2 ≤
        ((T : ℝ) * (run.β₀ * (1 + params.ξ) * (T : ℝ) ^ params.p)) * E₀ :=
      hcs_raw.trans (mul_le_mul (hsum_β.trans (mul_le_mul_of_nonneg_left hβT_le hT_pos.le)) hsum_E
        (Finset.sum_nonneg fun t _ ↦ run.stepEnergy_nonneg hp L.eps1_pos.le L.eps2_pos.le t)
        (by positivity))
    have hsq_step : ((1 / (T : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, Real.sqrt (run.β t * run.stepEnergy L.ε₂ t)) ^ 2 ≤
        M * ((T : ℝ) ^ params.p / (T : ℝ)) := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq
        (by dsimp only [M]; field_simp [hT_pos.ne'])
    refine hsq_step.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hM_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le,
      show (params.p - 1) / 2 * (2 : ℕ) = params.p + -1 by push_cast; ring,
      Real.rpow_add hT_pos, Real.rpow_neg_one, div_eq_mul_inv]
  have hinv_sum : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (run.β t)⁻¹ ≤
      (1 / (run.β₀ * params.ξ * (1 - params.p))) * (T : ℝ) ^ (-params.p) := by
    have hinv_t : ∀ t ∈ Finset.Icc 1 T, (run.β t)⁻¹ ≤
        (1 / (run.β₀ * params.ξ)) * (t : ℝ) ^ (-params.p) := fun t ht ↦ by
      have ht_pos : (0 : ℝ) < (t : ℝ) :=
        by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp ht).1)
      have htp_pos : 0 < (t : ℝ) ^ params.p := Real.rpow_pos_of_pos ht_pos params.p
      have hβt_ge : run.β₀ * params.ξ * (t : ℝ) ^ params.p ≤ run.β t := by
        rw [run.β_def, penaltySeq_def]; linarith [hβ₀]
      rw [Real.rpow_neg ht_pos.le]
      exact (inv_anti₀ (by positivity) hβt_ge).trans_eq
        (by field_simp [hβ₀.ne', hξ.ne', htp_pos.ne'])
    have hsum_inv1 := Finset.sum_le_sum hinv_t; rw [← Finset.mul_sum] at hsum_inv1
    have hsum_inv := hsum_inv1.trans
      (mul_le_mul_of_nonneg_left (sum_rpow_neg_bounds hp_mem hT).2 (by positivity))
    refine (mul_le_mul_of_nonneg_left hsum_inv (by positivity)).trans_eq ?_
    have hrp : (T : ℝ) ^ (1 - params.p) / (T : ℝ) = (T : ℝ) ^ (-params.p) := by
      rw [show -params.p = (1 - params.p) + -1 by ring, Real.rpow_add hT_pos,
        Real.rpow_neg_one, div_eq_mul_inv]
    calc (1 / (T : ℝ)) * ((1 / (run.β₀ * params.ξ)) * ((T : ℝ) ^ (1 - params.p) / (1 - params.p)))
        = (1 / (run.β₀ * params.ξ * (1 - params.p))) * ((T : ℝ) ^ (1 - params.p) / (T : ℝ)) := by
          field_simp [hT_pos.ne', hβ₀.ne', hξ.ne', h1p_pos.ne']
      _ = (1 / (run.β₀ * params.ξ * (1 - params.p))) * (T : ℝ) ^ (-params.p) := by rw [hrp]
  have htot := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.Icc 1 T) fun t _ ↦ hpt t) (by positivity : 0 ≤ 1 / (T : ℝ))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add] at htot
  have h1 : (1 / (T : ℝ)) *
        (cStep * ∑ t ∈ Finset.Icc 1 T, Real.sqrt (run.β t * run.stepEnergy L.ε₂ t)) ≤
      D₁ * (T : ℝ) ^ ((params.p - 1) / 2) := by
    dsimp only [D₁]
    exact (show _ = cStep *
        ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, Real.sqrt (run.β t * run.stepEnergy L.ε₂ t)) by
      ring).trans_le ((mul_le_mul_of_nonneg_left havg1 hcStep_pos.le).trans_eq (by ring))
  have h2 : (1 / (T : ℝ)) * (cInv * ∑ t ∈ Finset.Icc 1 T, (run.β t)⁻¹) ≤
      D₂ * (T : ℝ) ^ (-params.p) := by
    have h2_raw : (1 / (T : ℝ)) * (cInv * ∑ t ∈ Finset.Icc 1 T, (run.β t)⁻¹) ≤
        (cInv / (run.β₀ * params.ξ * (1 - params.p))) * (T : ℝ) ^ (-params.p) :=
      (show _ = cInv * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (run.β t)⁻¹) by ring).trans_le
        ((mul_le_mul_of_nonneg_left hinv_sum hcInv_nn).trans_eq (by ring))
    exact h2_raw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hT_pos.le _))
  dsimp only [cInv] at h2; linarith

include L in
private theorem iteration_complexity_p_third (hp : params.IsAdmissible)
    (hp3 : params.p = 1 / 3) :
    ∃ C : ℝ, 0 < C ∧
      (∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        C * (T : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ ε > 0, ∀ T : ℕ, 1 ≤ T → (C / ε) ^ (3 : ℕ) ≤ (T : ℝ) →
        ∃ tBar ∈ Finset.Icc 1 T,
          P.IsEpsCriticalPoint ε (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) := by
  obtain ⟨D₁, D₂, hD₁, hD₂, herg⟩ := L.ergodic_critResidual_le hp
  set C := D₁ + D₂
  have hC : 0 < C := by dsimp only [C]; linarith
  have hexp : ∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) *
      ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
      C * (T : ℝ) ^ (-(1 / 3 : ℝ)) := fun T hT ↦ by
    have h := herg T hT
    rw [hp3, show ((1 / 3 : ℝ) - 1) / 2 = -(1 / 3 : ℝ) by norm_num] at h
    exact h.trans_eq (by dsimp only [C]; ring)
  refine ⟨C, hC, hexp, fun ε hε T hT hT_ge ↦ ?_⟩
  have hs_ne : (Finset.Icc 1 T).Nonempty := by simp; omega
  obtain ⟨tBar, htBar_mem, htBar_min⟩ := Finset.exists_min_image (Finset.Icc 1 T)
    (fun t ↦ P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1))) hs_ne
  refine ⟨tBar, htBar_mem, P.isEpsCriticalPoint_iff.mpr
    ⟨run.stationaritySet_approxPoint_nonempty hp tBar, ?_⟩⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hmin_le : P.critResidual (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) ≤
      (1 / (T : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hT_pos]
    calc P.critResidual (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) * (T : ℝ)
        = ∑ _t ∈ Finset.Icc 1 T,
            P.critResidual (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show T + 1 - 1 = T by omega]; ring
      _ ≤ ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) :=
          Finset.sum_le_sum fun t ht ↦ htBar_min t ht
  have hpow_le : (T : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ε / C := by
    have hdiv_pos : 0 < C / ε := div_pos hC hε
    have hr := Real.rpow_le_rpow_of_nonpos (pow_pos hdiv_pos 3) hT_ge
      (by norm_num : -(1 / 3 : ℝ) ≤ 0)
    exact hr.trans_eq (by
      rw [← Real.rpow_natCast (C / ε) 3, ← Real.rpow_mul hdiv_pos.le,
        show (3 : ℕ) * -(1 / 3 : ℝ) = -1 by push_cast; norm_num, Real.rpow_neg_one, inv_div])
  calc P.critResidual (run.approxPoint (tBar + 1)) (run.z (tBar + 1))
      ≤ C * (T : ℝ) ^ (-(1 / 3 : ℝ)) := hmin_le.trans (hexp T hT)
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hpow_le hC.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

end LyapunovPotential

/-- General-exponent `p ∈ (0, 1)` ergodic stationarity rate `O(T^{(p - 1) / 2} + T^{-p})` of
IPDS-ADMM under the surjective step-size schedule `choiceSUPow P p`. -/
theorem ergodic_critResidual_le_SU {P : Problem} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (run : IpdsAdmmRun P (choiceSUPow P p)) :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧ ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        D₁ * (T : ℝ) ^ ((p - 1) / 2) + D₂ * (T : ℝ) ^ (-p) := by
  simpa only [choiceSUPow_p] using
    (run.lyapunovPotential_choiceSUPow hp).ergodic_critResidual_le (choiceSUPow_isAdmissible P hp)

/-- General-exponent `p ∈ (0, 1)` ergodic stationarity rate `O(T^{(p - 1) / 2} + T^{-p})` of
IPDS-ADMM under `ConditionBI P` and `choiceBIPow P p ξ δ σ` when `1 - θ₂ ≤ qPaper`. -/
theorem ergodic_critResidual_le_BI {P : Problem} (hBI : ConditionBI P) {p ξ δ σ : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hξ : 0 < ξ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hq : 1 - (choiceBIPow P p ξ δ σ).θ₂ ≤ qPaper P (choiceBIPow P p ξ δ σ))
    (run : IpdsAdmmRun P (choiceBIPow P p ξ δ σ)) :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧ ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        D₁ * (T : ℝ) ^ ((p - 1) / 2) + D₂ * (T : ℝ) ^ (-p) := by
  have hadm := choiceBIPow_isAdmissible hBI hp hξ hδ hσ
  have hlyap := lyapunov_params_BIPow hBI p hξ hδ hσ
  simpa only [choiceBIPow_p] using
    (run.lyapunovPotential_BI hadm le_rfl hlyap.1 (hlyap.2.2 hq)).ergodic_critResidual_le hadm

/-- Unconditional general-exponent `p ∈ (0, 1)` ergodic stationarity rate
`O(T^{(p - 1) / 2} + T^{-p})` under `ConditionBI P` on conformal last blocks (`P.condNum = 1`) for
every `ξ > 0`, `σ ∈ [1, 2)`, and `δ ∈ (0, 1 / (6 * biVarpi P ξ σ)]`. -/
theorem ergodic_critResidual_le_BI_conformal {P : Problem} (hBI : ConditionBI P)
    (hκ1 : P.condNum = 1) {p ξ δ σ : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hξ : 0 < ξ)
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / (6 * biVarpi P ξ σ)))
    (run : IpdsAdmmRun P (choiceBIPow P p ξ δ σ)) :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧ ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        D₁ * (T : ℝ) ^ ((p - 1) / 2) + D₂ * (T : ℝ) ^ (-p) := by
  rcases choiceBIPow_eps_pos_of_condNum_eq_one hBI hκ1 p hξ hσ hδ.1 hδ.2 with ⟨hδ_mem, hq, _⟩
  exact ergodic_critResidual_le_BI hBI hp hξ hδ_mem hσ hq run

/-- Ergodic `O(T^{-1/3})` convergence and `O(1 / ε^3)` iteration complexity of IPDS-ADMM under the
surjective parameter rule `choiceSU P`. -/
theorem iteration_complexity_SU {P : Problem} (run : IpdsAdmmRun P (choiceSU P)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        C * (T : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ ε > 0, ∀ T : ℕ, 1 ≤ T → (C / ε) ^ (3 : ℕ) ≤ (T : ℝ) →
        ∃ tBar ∈ Finset.Icc 1 T,
          P.IsEpsCriticalPoint ε (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) :=
  run.lyapunovPotential_choiceSU.iteration_complexity_p_third
    (choiceSU_isAdmissible P) (choiceSU_p P)

/-- Ergodic `O(T^{-1/3})` convergence and `O(1 / ε^3)` iteration complexity of IPDS-ADMM under
`ConditionBI P` and `choiceBI P ξ δ σ` when `1 - θ₂ ≤ qPaper`. -/
theorem iteration_complexity_BI {P : Problem} (hBI : ConditionBI P) {ξ δ σ : ℝ}
    (hξ : 0 < ξ) (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hq : 1 - (choiceBI P ξ δ σ).θ₂ ≤ qPaper P (choiceBI P ξ δ σ))
    (run : IpdsAdmmRun P (choiceBI P ξ δ σ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        C * (T : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ ε > 0, ∀ T : ℕ, 1 ≤ T → (C / ε) ^ (3 : ℕ) ≤ (T : ℝ) →
        ∃ tBar ∈ Finset.Icc 1 T,
          P.IsEpsCriticalPoint ε (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) := by
  have hp := choiceBI_isAdmissible hBI hξ hδ hσ; have hlyap := lyapunov_params_BI hBI hξ hδ hσ
  exact (run.lyapunovPotential_BI hp le_rfl hlyap.1 (hlyap.2.2 hq)).iteration_complexity_p_third hp
    (choiceBI_p P ξ δ σ)

/-- Unconditional `O(T^{-1/3})` ergodic convergence and `O(1 / ε^3)` iteration complexity under
`ConditionBI P` on conformal last blocks (`P.condNum = 1`, e.g. orthogonal or signed-identity
`A_n`) for every `ξ > 0`, `σ ∈ [1, 2)`, and `δ ∈ (0, 1 / (6 * biVarpi P ξ σ)]`. -/
theorem iteration_complexity_BI_conformal {P : Problem} (hBI : ConditionBI P)
    (hκ1 : P.condNum = 1) {ξ δ σ : ℝ} (hξ : 0 < ξ) (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / (6 * biVarpi P ξ σ)))
    (run : IpdsAdmmRun P (choiceBI P ξ δ σ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, P.critResidual (run.approxPoint (t + 1)) (run.z (t + 1)) ≤
        C * (T : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ ε > 0, ∀ T : ℕ, 1 ≤ T → (C / ε) ^ (3 : ℕ) ≤ (T : ℝ) →
        ∃ tBar ∈ Finset.Icc 1 T,
          P.IsEpsCriticalPoint ε (run.approxPoint (tBar + 1)) (run.z (tBar + 1)) := by
  rcases choiceBI_eps_pos_of_condNum_eq_one hBI hκ1 hξ hσ hδ.1 hδ.2 with ⟨hδ_mem, hq, _⟩
  exact iteration_complexity_BI hBI hξ hδ_mem hσ hq run

end Papers.arxiv_2405_03233

end
