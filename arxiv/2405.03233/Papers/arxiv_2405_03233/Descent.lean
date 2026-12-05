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

public import Papers.arxiv_2405_03233.Algorithm

import PaperLib.Optimization.VariationalAnalysis.MoreauSmoothing

/-!
# Sufficient Decrease, First-Order Optimality, and Last-Block Operator Bounds

Formalizes the foundational global-convergence lemmas in Section 4 (and Appendix D.1–D.3) of
`arXiv:2405.03233`: the five-part augmented-Lagrangian sufficient decrease inequality, the
blockwise cyclic first-order optimality identities and two-step dual-difference recurrences, and the
last-block Lipschitz and operator-norm bounds.

## Main declarations

- `Papers.arxiv_2405_03233.eps1`, `Papers.arxiv_2405_03233.eps3`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.thetaLag`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.stepEnergy`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.uTail`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.sufficient_decrease`: base Lyapunov term, step energy,
  smoothing-variation tail term, and sufficient decrease inequality.
- `Papers.arxiv_2405_03233.IpdsAdmmRun.first_order_init`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.first_order_last`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.first_order_rec_BI`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.first_order_rec_SU`: blockwise optimality identities and
  bijective/surjective two-step dual recurrences.
- `Papers.arxiv_2405_03233.qPaper`, `Papers.arxiv_2405_03233.qSharp`,
  `Papers.arxiv_2405_03233.qSU`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.blockLip_last_le`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.norm_hOp_le`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.norm_uLastSucc_le`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.norm_wLastSucc_sub_le`: last-block Lipschitz, operator,
  and smoothed-gradient variation bounds.

## Source correspondence

Formalizes Section 4 (opening lemmas) and Appendix D.1–D.3 of `arXiv:2405.03233`
(`arxiv.tex`):
- `\label{lemma:suf:dec}` (lines 830–848, 2032–2134): `IpdsAdmmRun.sufficient_decrease`.
- `\label{lemma:first:order}` (lines 857–893, 2140–2189): `IpdsAdmmRun.first_order_init`,
  `IpdsAdmmRun.first_order_last`, `IpdsAdmmRun.first_order_rec_BI`,
  `IpdsAdmmRun.first_order_rec_SU`.
- `\label{lemma:reg:mu:L}` (lines 929–933, 2191–2223): `IpdsAdmmRun.blockLip_last_le`,
  `IpdsAdmmRun.norm_hOp_le`, `IpdsAdmmRun.norm_uLastSucc_le`.

## Formalization notes

1. In `\label{lemma:suf:dec}` (lines 838 and 2118), the Moreau-envelope smoothing difference
   `h_n(x_n^{t+1}; μ^{t+1}) - h_n(x_n^{t+1}; μ^t)` is bounded by
   `(1 / 2) * C_h ^ 2 * (μ^t - μ^{t+1})` (via `\label{lemma:lip:mu0}`), where the compiled text
   wrote `(1 / 2) * C_h * (μ^t - μ^{t+1})`. `IpdsAdmmRun.thetaLag` uses `(1 / 2) * C_h ^ 2 * μ^t`;
   see `README.md#formalization-notes` Item 1.
2. In `\label{lemma:reg:mu:L}(b)` (lines 930 and 2212), the symmetric operator
   `H^t = θ_2 L_n^t I - β^t A_nᵀ A_n` can have negative eigenvalues when `θ_2 < 1`, so its spectral
   norm is bounded by `β^t * λ_up * max (θ_2 * (1 + δ) - λ_down' / λ_up) (1 - θ_2)` (`qSharp`)
   rather than `β^t * λ_up * (θ_2 * (1 + δ) - λ_down' / λ_up)` (`qPaper`); when `θ_2 ≥ 1` or
   `(1 + λ_down' / λ_up) / (2 + δ) ≤ θ_2`, `qSharp = qPaper` verbatim. See
   `README.md#formalization-notes` Item 2.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2405_03233

/-! ### Sufficient Decrease of the Smoothed Augmented Lagrangian -/

section SufficientDecrease

/-- Initial-block sufficient-decrease coefficient `ε₁ = (1 / 2) * θ₁ - 1 / 2`. -/
noncomputable def eps1 (params : StepRule) : ℝ := (1 / 2 : ℝ) * params.θ₁ - 1 / 2

/-- Dual sufficient-decrease coefficient `ε₃ = ξ`. -/
def eps3 (params : StepRule) : ℝ := params.ξ

theorem eps1_def (params : StepRule) : eps1 params = (1 / 2 : ℝ) * params.θ₁ - 1 / 2 := Eq.symm rfl
theorem eps3_def (params : StepRule) : eps3 params = params.ξ := Eq.symm rfl

namespace Problem

private def gsPoint (P : Problem) (xNext xCurr : PrimalSpace P.n P.d) (k : ℕ) :
    PrimalSpace P.n P.d :=
  WithLp.toLp 2 (fun j : Fin P.n ↦ if j.val < k then xNext.ofLp j else xCurr.ofLp j)

private lemma gsPoint_zero (P : Problem) (xNext xCurr : PrimalSpace P.n P.d) :
    P.gsPoint xNext xCurr 0 = xCurr := by ext j m; simp [gsPoint]

private lemma gsPoint_last (P : Problem) (xNext xCurr : PrimalSpace P.n P.d) :
    P.gsPoint xNext xCurr P.n = xNext := by ext j m; simp [gsPoint]

private lemma updateBlock_prefixUpdated_curr (P : Problem) (xNext xCurr : PrimalSpace P.n P.d)
    (i : Fin P.n) :
    P.updateBlock (P.prefixUpdated xNext xCurr i) i (xCurr.ofLp i) =
      P.gsPoint xNext xCurr i.val := by
  ext j m
  by_cases hji : j = i
  · subst hji; simp [gsPoint]
  · rw [P.updateBlock_ofLp_ne hji, P.prefixUpdated_ofLp]
    dsimp only [gsPoint, WithLp.ofLp_toLp]
    rfl

private lemma updateBlock_prefixUpdated_next (P : Problem) (xNext xCurr : PrimalSpace P.n P.d)
    (i : Fin P.n) :
    P.updateBlock (P.prefixUpdated xNext xCurr i) i (xNext.ofLp i) =
      P.gsPoint xNext xCurr (i.val + 1) := by
  ext j m
  by_cases hji : j = i
  · subst hji; simp [gsPoint]
  · rw [P.updateBlock_ofLp_ne hji, P.prefixUpdated_ofLp]
    have hne : j.val ≠ i.val := fun hv ↦ hji (Fin.ext hv)
    have hiff : (j < i) ↔ j.val < i.val + 1 := by rw [Fin.lt_def]; omega
    simp [gsPoint, hiff]

private lemma augSmooth_sub_eq_sum_blocks (P : Problem) (xNext xCurr : PrimalSpace P.n P.d)
    (z : EuclideanSpace ℝ (Fin P.m)) (β : ℝ) :
    P.augSmooth xNext z β - P.augSmooth xCurr z β =
      ∑ i : Fin P.n,
        (P.augSmooth (P.updateBlock (P.prefixUpdated xNext xCurr i) i (xNext.ofLp i)) z β -
          P.augSmooth (P.updateBlock (P.prefixUpdated xNext xCurr i) i (xCurr.ofLp i)) z β) := by
  simp_rw [P.updateBlock_prefixUpdated_next, P.updateBlock_prefixUpdated_curr]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ P.augSmooth (P.gsPoint xNext xCurr (k + 1)) z β -
      P.augSmooth (P.gsPoint xNext xCurr k) z β),
    Finset.sum_range_sub (fun k ↦ P.augSmooth (P.gsPoint xNext xCurr k) z β) P.n,
    P.gsPoint_last, P.gsPoint_zero]

end Problem

namespace IpdsAdmmRun

variable {P : Problem} {params : StepRule} (run : IpdsAdmmRun P params)

/-- Base augmented-Lagrangian Lyapunov term
`Θ_o^t = L(x^t, z^t; β^t, μ^t) + (1 / 2) * C_h ^ 2 * μ^t`. -/
noncomputable def thetaLag (t : ℕ) : ℝ :=
  P.augLagReal (run.x t) (run.z t) (run.β t) (run.μNN t) +
    (1 / 2 : ℝ) * (P.C_h : ℝ) ^ 2 * run.μ t

/-- Step-size energy from iterate `t` to `t + 1`:
`ε₁ * ∑_{i < n} L_i^t ‖x_i^{t+1} - x_i^t‖ ^ 2 + ε₂ * L_n^t ‖x_n^{t+1} - x_n^t‖ ^ 2 +
(ε₃ / β^t) ‖z^{t+1} - z^t‖ ^ 2`. -/
noncomputable def stepEnergy (ε₂ : ℝ) (t : ℕ) : ℝ :=
  eps1 params *
      (∑ i ∈ initBlocks P.n,
        P.blockLip (run.β t) i * ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2) +
    ε₂ * P.blockLip (run.β t) P.lastIdx *
      ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 +
    (eps3 params / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2

/-- Summable smoothing-variation tail term
`U^t = C_h ^ 2 * (b / β^t) * (μ^{t-1} / μ^t - 1) ^ 2`. -/
noncomputable def uTail (b : ℝ) (t : ℕ) : ℝ :=
  (P.C_h : ℝ) ^ 2 * (b / run.β t) * (run.μ (t - 1) / run.μ t - 1) ^ 2

theorem thetaLag_def (t : ℕ) :
    run.thetaLag t = P.augLagReal (run.x t) (run.z t) (run.β t) (run.μNN t) +
      (1 / 2 : ℝ) * (P.C_h : ℝ) ^ 2 * run.μ t := Eq.symm rfl

theorem stepEnergy_def (ε₂ : ℝ) (t : ℕ) :
    run.stepEnergy ε₂ t =
      eps1 params *
          (∑ i ∈ initBlocks P.n,
            P.blockLip (run.β t) i * ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2) +
        ε₂ * P.blockLip (run.β t) P.lastIdx *
          ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 +
        (eps3 params / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2 := Eq.symm rfl

theorem uTail_def (b : ℝ) (t : ℕ) :
    run.uTail b t = (P.C_h : ℝ) ^ 2 * (b / run.β t) * (run.μ (t - 1) / run.μ t - 1) ^ 2 :=
  Eq.symm rfl

/-- Every primal block `x_i^t` at iteration `t ≥ 1` has finite nonsmooth value `h_i(x_i^t) ≠ ⊤`. -/
theorem h_ne_top_of_one_le {t : ℕ} (ht : 1 ≤ t) (i : Fin P.n) :
    P.h i ((run.x t).ofLp i) ≠ ⊤ := by
  have hteq : t = (t - 1) + 1 := by omega
  rw [hteq]
  exact run.h_ne_top_succ (t - 1) i

/-- Exact scaled residual identity `A x^{t+1} - b = (1 / (σ * β^t)) • (z^{t+1} - z^t)`. -/
theorem linResidual_succ_eq (hp : params.IsAdmissible) (t : ℕ) :
    P.linResidual (run.x (t + 1)) =
      (1 / (params.σ * run.β t)) • (run.z (t + 1) - run.z t) := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, _, _, hσ, _⟩
  have hβ : 0 < run.β t := run.β_pos hp t
  have hne : params.σ * run.β t ≠ 0 := mul_ne_zero hσ.1.ne' hβ.ne'
  have hdual := run.step_dual t
  rw [← run.β_def t] at hdual
  have hsub : run.z (t + 1) - run.z t =
      (params.σ * run.β t) • P.linResidual (run.x (t + 1)) := by
    rw [hdual, add_sub_cancel_left]
  rw [hsub, smul_smul, one_div_mul_cancel hne, one_smul]

/-- Five-part augmented-Lagrangian sufficient decrease inequality along any IPDS-ADMM trajectory
for `t ≥ 1`. -/
theorem sufficient_decrease (hp : params.IsAdmissible) (ε₂ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    run.stepEnergy ε₂ t + run.thetaLag (t + 1) - run.thetaLag t ≤
      (1 / 2 - params.θ₂ + ε₂) * P.blockLip (run.β t) P.lastIdx *
          ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 +
        (omegaConst params.ξ params.σ / (params.σ * run.β t)) *
          ‖run.z (t + 1) - run.z t‖ ^ 2 := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, hδ, hσ, _, _⟩
  have hσ_pos : 0 < params.σ := hσ.1
  have hβ_pos : 0 < run.β t := run.β_pos hp t
  have hblock_smooth : ∀ i : Fin P.n,
      P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) i) i
          ((run.x (t + 1)).ofLp i)) (run.z t) (run.β t) -
        P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) i) i
          ((run.x t).ofLp i)) (run.z t) (run.β t) ≤
      ⟪(run.x (t + 1)).ofLp i - (run.x t).ofLp i,
        P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) (run.β t) i⟫_ℝ +
        (P.blockLip (run.β t) i / 2) * ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2 := by
    intro i
    set xPref := P.prefixUpdated (run.x (t + 1)) (run.x t) i
    have hsm := P.hasLipschitzGrad_augSmooth_block xPref (run.z t) hβ_pos.le i
    have habs := hsm.abs_sub_sub_inner_le ((run.x t).ofLp i) ((run.x (t + 1)).ofLp i)
    have hgrad_eq : P.blockGrad (P.updateBlock xPref i ((run.x t).ofLp i)) (run.z t) (run.β t) i =
        P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) (run.β t) i := by
      have hup : P.updateBlock xPref i ((run.x t).ofLp i) = xPref := by
        have hself : xPref.ofLp i = (run.x t).ofLp i := by simp [xPref]
        rw [← hself, P.updateBlock_self]
      rw [hup, ← P.cyclicGrad_def]
    rw [hgrad_eq, real_inner_comm] at habs
    linarith [(le_abs_self _).trans habs]
  have hinit_opt : ∀ i ∈ initBlocks P.n,
      (P.h i ((run.x (t + 1)).ofLp i)).toReal - (P.h i ((run.x t).ofLp i)).toReal +
        ⟪(run.x (t + 1)).ofLp i - (run.x t).ofLp i,
          P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) (run.β t) i⟫_ℝ ≤
      -(params.θ₁ * P.blockLip (run.β t) i / 2) *
        ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2 := by
    intro i hi
    have hmin : P.h i ((run.x (t + 1)).ofLp i) +
        ((⟪(run.x (t + 1)).ofLp i - (run.x t).ofLp i,
            P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t)
              (penaltySeq run.β₀ params.ξ params.p t) i⟫_ℝ +
          (params.θ₁ * P.blockLip (penaltySeq run.β₀ params.ξ params.p t) i / 2) *
            ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2 : ℝ) : EReal) ≤
      P.h i ((run.x t).ofLp i) +
        ((⟪(run.x t).ofLp i - (run.x t).ofLp i,
            P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t)
              (penaltySeq run.β₀ params.ξ params.p t) i⟫_ℝ +
          (params.θ₁ * P.blockLip (penaltySeq run.β₀ params.ξ params.p t) i / 2) *
            ‖(run.x t).ofLp i - (run.x t).ofLp i‖ ^ 2 : ℝ) : EReal) :=
      run.step_init t i hi (Set.mem_univ ((run.x t).ofLp i))
    rw [← run.β_def t] at hmin
    have ht1 : P.h i ((run.x (t + 1)).ofLp i) =
        ((P.h i ((run.x (t + 1)).ofLp i)).toReal : EReal) :=
      (EReal.coe_toReal (run.h_ne_top_succ t i) (P.h_ne_bot i _)).symm
    have ht0 : P.h i ((run.x t).ofLp i) = ((P.h i ((run.x t).ofLp i)).toReal : EReal) :=
      (EReal.coe_toReal (run.h_ne_top_of_one_le ht i) (P.h_ne_bot i _)).symm
    rw [ht1, ht0, sub_self, inner_zero_left, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero, EReal.coe_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    linarith
  have hlast_opt :
      moreauEnv P.hLast (run.μNN t) ((run.x (t + 1)).ofLp P.lastIdx) -
        moreauEnv P.hLast (run.μNN t) ((run.x t).ofLp P.lastIdx) +
        ⟪(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx,
          P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) (run.β t) P.lastIdx⟫_ℝ ≤
      -params.θ₂ * P.blockLip (run.β t) P.lastIdx *
        ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 := by
    set φ := moreauEnv P.hLast (run.μNN t)
    set y₁ := (run.x (t + 1)).ofLp P.lastIdx
    set y₀ := (run.x t).ofLp P.lastIdx
    have hconv_φ : ConvexOn ℝ Set.univ φ :=
      convexOn_moreauEnv P.hLast_convex P.hLast_lip.continuous (run.μNN_pos hp t)
    have hsm_φ := (moreauEnv_properties P.hLast_convex P.hLast_lip (run.μNN_pos hp t)).2.1.1
    have hmem_sub : gradient φ y₁ ∈
        TauCeti.subdifferential (innerₗ _) (fun v ↦ (φ v : EReal)) y₁ := by
      rw [← innerLimitingSubdiff_coe_eq_convexSubdiff hconv_φ y₁,
        (innerSubdiff_coe_eq_singleton_of_hasLipschitzGrad hsm_φ y₁).2]
      exact Set.mem_singleton _
    rw [TauCeti.mem_subdifferential_iff] at hmem_sub
    have hsub_ineq := hmem_sub.2.2 y₀
    rw [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_ineq
    have hconv_step : φ y₁ - φ y₀ ≤ ⟪y₁ - y₀, gradient φ y₁⟫_ℝ := by
      have hneg : ⟪y₀ - y₁, gradient φ y₁⟫_ℝ = -⟪y₁ - y₀, gradient φ y₁⟫_ℝ := by
        rw [show y₀ - y₁ = -(y₁ - y₀) by abel, inner_neg_left]
      linarith
    have hgrad0 := (run.step_last_properties hp t).2.1
    dsimp only at hgrad0
    have hg_eq : gradient φ y₁ =
        -(P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) (run.β t) P.lastIdx +
          (params.θ₂ * P.blockLip (run.β t) P.lastIdx) • (y₁ - y₀)) :=
      eq_neg_of_add_eq_zero_left (by simpa only [φ, y₁, y₀, add_assoc] using hgrad0)
    rw [hg_eq, inner_neg_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hconv_step
    linarith
  have hprimal :
      P.augLagReal (run.x (t + 1)) (run.z t) (run.β t) (run.μNN t) -
        P.augLagReal (run.x t) (run.z t) (run.β t) (run.μNN t) ≤
      (∑ i ∈ initBlocks P.n,
          (1 / 2 - params.θ₁ / 2) * P.blockLip (run.β t) i *
            ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2) +
        (1 / 2 - params.θ₂) * P.blockLip (run.β t) P.lastIdx *
          ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 := by
    rw [P.augLagReal_def, P.augLagReal_def]
    have hgs := P.augSmooth_sub_eq_sum_blocks (run.x (t + 1)) (run.x t) (run.z t) (run.β t)
    have hsplit_gs :
        (∑ i : Fin P.n,
          (P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) i) i
              ((run.x (t + 1)).ofLp i)) (run.z t) (run.β t) -
            P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) i) i
              ((run.x t).ofLp i)) (run.z t) (run.β t))) =
        (P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) P.lastIdx) P.lastIdx
            ((run.x (t + 1)).ofLp P.lastIdx)) (run.z t) (run.β t) -
          P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) P.lastIdx) P.lastIdx
            ((run.x t).ofLp P.lastIdx)) (run.z t) (run.β t)) +
        ∑ i ∈ initBlocks P.n,
          (P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) i) i
              ((run.x (t + 1)).ofLp i)) (run.z t) (run.β t) -
            P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) i) i
              ((run.x t).ofLp i)) (run.z t) (run.β t)) := by
      rw [initBlocks_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.lastIdx)]
    have hinit_sum :
        (∑ i ∈ initBlocks P.n, (P.h i ((run.x (t + 1)).ofLp i)).toReal) -
          (∑ i ∈ initBlocks P.n, (P.h i ((run.x t).ofLp i)).toReal) +
          (∑ i ∈ initBlocks P.n,
            (P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) i) i
                ((run.x (t + 1)).ofLp i)) (run.z t) (run.β t) -
              P.augSmooth (P.updateBlock (P.prefixUpdated (run.x (t + 1)) (run.x t) i) i
                ((run.x t).ofLp i)) (run.z t) (run.β t))) ≤
        ∑ i ∈ initBlocks P.n,
          (1 / 2 - params.θ₁ / 2) * P.blockLip (run.β t) i *
            ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi ↦ by linarith [hblock_smooth i, hinit_opt i hi]
    linarith [hgs, hsplit_gs, hinit_sum, hblock_smooth P.lastIdx, hlast_opt]
  have hdual_step :
      P.augLagReal (run.x (t + 1)) (run.z (t + 1)) (run.β t) (run.μNN t) -
        P.augLagReal (run.x (t + 1)) (run.z t) (run.β t) (run.μNN t) =
      (1 / (params.σ * run.β t)) * ‖run.z (t + 1) - run.z t‖ ^ 2 := by
    rw [P.augLagReal_def, P.augLagReal_def, P.augSmooth_def, P.augSmooth_def]
    have hdiff : ⟪P.linResidual (run.x (t + 1)), run.z (t + 1)⟫_ℝ -
        ⟪P.linResidual (run.x (t + 1)), run.z t⟫_ℝ =
        (1 / (params.σ * run.β t)) * ‖run.z (t + 1) - run.z t‖ ^ 2 := by
      rw [← inner_sub_right, run.linResidual_succ_eq hp t, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    linarith
  have hpen_step :
      P.augLagReal (run.x (t + 1)) (run.z (t + 1)) (run.β (t + 1)) (run.μNN t) -
        P.augLagReal (run.x (t + 1)) (run.z (t + 1)) (run.β t) (run.μNN t) ≤
      (params.ξ / (2 * params.σ)) * (1 / (params.σ * run.β t)) *
        ‖run.z (t + 1) - run.z t‖ ^ 2 := by
    rw [P.augLagReal_def, P.augLagReal_def]
    have hβ_grow : run.β (t + 1) ≤ (1 + params.ξ) * run.β t := by
      rw [run.β_def, run.β_def]
      exact (penaltySeq_le_mul_succ run.β₀_pos hξ hp_mem t).2
    have hres_norm : ‖P.linResidual (run.x (t + 1))‖ ^ 2 =
        (1 / (params.σ * run.β t)) ^ 2 * ‖run.z (t + 1) - run.z t‖ ^ 2 := by
      rw [run.linResidual_succ_eq hp t, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow]
    have hsm_diff : P.augSmooth (run.x (t + 1)) (run.z (t + 1)) (run.β (t + 1)) -
        P.augSmooth (run.x (t + 1)) (run.z (t + 1)) (run.β t) =
        ((run.β (t + 1) - run.β t) / 2) * ‖P.linResidual (run.x (t + 1))‖ ^ 2 := by
      rw [P.augSmooth_def, P.augSmooth_def]; ring
    have hle1 : ((run.β (t + 1) - run.β t) / 2) * ‖P.linResidual (run.x (t + 1))‖ ^ 2 ≤
        ((params.ξ * run.β t) / 2) * ‖P.linResidual (run.x (t + 1))‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have heq2 : ((params.ξ * run.β t) / 2) * ‖P.linResidual (run.x (t + 1))‖ ^ 2 =
        (params.ξ / (2 * params.σ)) * (1 / (params.σ * run.β t)) *
          ‖run.z (t + 1) - run.z t‖ ^ 2 := by
      rw [hres_norm]; field_simp [hσ_pos.ne', hβ_pos.ne']
    linarith
  have hmu_step :
      P.augLagReal (run.x (t + 1)) (run.z (t + 1)) (run.β (t + 1)) (run.μNN (t + 1)) -
        P.augLagReal (run.x (t + 1)) (run.z (t + 1)) (run.β (t + 1)) (run.μNN t) ≤
      (1 / 2 : ℝ) * (P.C_h : ℝ) ^ 2 * (run.μ t - run.μ (t + 1)) := by
    rw [P.augLagReal_def, P.augLagReal_def]
    have hμ_lt_real : run.μ (t + 1) < run.μ t := by
      rw [run.μ_def, run.μ_def]
      exact smoothingSeq_strictAnti P.lamUp_pos hδ run.β₀_pos hξ hp_mem.1 (Nat.lt_succ_self t)
    have hμ_lt : run.μNN (t + 1) < run.μNN t := by
      exact_mod_cast (run.coe_μNN hp (t + 1)).symm ▸ (run.coe_μNN hp t).symm ▸ hμ_lt_real
    have hquot := (moreauEnv_param_diff_quot_bounds P.hLast_convex P.hLast_lip
      (run.μNN_pos hp (t + 1)) hμ_lt ((run.x (t + 1)).ofLp P.lastIdx)).2
    rw [run.coe_μNN hp t, run.coe_μNN hp (t + 1), div_le_iff₀ (by linarith)] at hquot
    linarith
  rw [run.stepEnergy_def, run.thetaLag_def, run.thetaLag_def, eps1_def, eps3_def, omegaConst_def]
  have hsum_combine :
      ((1 / 2 : ℝ) * params.θ₁ - 1 / 2) *
          (∑ i ∈ initBlocks P.n,
            P.blockLip (run.β t) i * ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2) +
        (∑ i ∈ initBlocks P.n,
          (1 / 2 - params.θ₁ / 2) * P.blockLip (run.β t) i *
            ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by ring
  have hz_combine :
      (params.ξ / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2 +
        (1 / (params.σ * run.β t)) * ‖run.z (t + 1) - run.z t‖ ^ 2 +
        (params.ξ / (2 * params.σ)) * (1 / (params.σ * run.β t)) *
          ‖run.z (t + 1) - run.z t‖ ^ 2 =
      ((1 + params.ξ / (2 * params.σ) + params.σ * params.ξ) / (params.σ * run.β t)) *
        ‖run.z (t + 1) - run.z t‖ ^ 2 := by
    field_simp [hσ_pos.ne', hβ_pos.ne']
    ring
  linarith [hprimal, hdual_step, hpen_step, hmu_step, hsum_combine, hz_combine]

end IpdsAdmmRun

end SufficientDecrease

/-! ### First-Order Optimality Identities and Last-Block Operator Bounds -/

section FirstOrderAndOperatorBounds

/-- Paper's last-block operator factor `q_paper = θ₂ * (1 + δ) - λ_down' / λ_up`. -/
noncomputable def qPaper (P : Problem) (params : StepRule) : ℝ :=
  params.θ₂ * (1 + params.δ) - P.lamDownPrime / P.lamUp

/-- Sharp two-sided last-block operator factor
`q_sharp = max (θ₂ * (1 + δ) - λ_down' / λ_up) (1 - θ₂)`. -/
noncomputable def qSharp (P : Problem) (params : StepRule) : ℝ :=
  max (qPaper P params) (1 - params.θ₂)

/-- Surjective-case operator factor `q_SU = θ₂ * (1 + δ)`. -/
noncomputable def qSU (params : StepRule) : ℝ :=
  params.θ₂ * (1 + params.δ)

theorem qPaper_def (P : Problem) (params : StepRule) :
    qPaper P params = params.θ₂ * (1 + params.δ) - P.lamDownPrime / P.lamUp := Eq.symm rfl

theorem qSharp_def (P : Problem) (params : StepRule) :
    qSharp P params = max (qPaper P params) (1 - params.θ₂) := Eq.symm rfl

theorem qSU_def (params : StepRule) : qSU params = params.θ₂ * (1 + params.δ) := Eq.symm rfl

theorem Problem.lamDownPrime_le_lamUp (P : Problem) : P.lamDownPrime ≤ P.lamUp := by
  set e₀ : EuclideanSpace ℝ (Fin (P.d P.lastIdx)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have h1 := P.lamDownPrime_mul_norm_sq_le e₀
  have h2 := P.norm_last_sq_le_lamUp_mul e₀
  rw [he₀, mul_one] at h1 h2
  exact h1.trans h2

theorem qSharp_nonneg (P : Problem) {params : StepRule} (hp : params.IsAdmissible) :
    0 ≤ qSharp P params := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, _, hδ, _, _, _⟩
  rw [qSharp_def]
  by_cases hθ : params.θ₂ ≤ 1
  · exact le_trans (by linarith) (le_max_right _ _)
  · have hθ' : 1 < params.θ₂ := not_le.mp hθ
    have hratio : P.lamDownPrime / P.lamUp ≤ 1 :=
      (div_le_one P.lamUp_pos).mpr P.lamDownPrime_le_lamUp
    have hq_pos : 0 ≤ qPaper P params := by rw [qPaper_def]; nlinarith
    exact le_trans hq_pos (le_max_left _ _)

theorem qSharp_eq_qPaper_of_le (P : Problem) {params : StepRule}
    (hle : 1 - params.θ₂ ≤ qPaper P params) :
    qSharp P params = qPaper P params := by
  rw [qSharp_def, max_eq_left hle]

theorem qSharp_le_qSU_of_one_le (P : Problem) {params : StepRule} (hp : params.IsAdmissible)
    (hθ₂ : 1 ≤ params.θ₂) :
    qSharp P params ≤ qSU params := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, _, hδ, _, _, _⟩
  rw [qSharp_def, qPaper_def, qSU_def]
  refine max_le ?_ (by nlinarith)
  have hnn : 0 ≤ P.lamDownPrime / P.lamUp :=
    div_nonneg P.lamDownPrime_nonneg P.lamUp_pos.le
  linarith

private lemma matCLM_gramInner_apply (P : Problem)
    (v : EuclideanSpace ℝ (Fin (P.d P.lastIdx))) :
    matCLM P.gramInner v = matCLM ((P.A P.lastIdx)ᵀ) (matCLM (P.A P.lastIdx) v) := by
  rw [matCLM_apply, matCLM_apply, matCLM_apply, P.gramInner_def]
  ext j
  change (((P.A P.lastIdx)ᵀ * P.A P.lastIdx) *ᵥ v.ofLp) j =
    ((P.A P.lastIdx)ᵀ *ᵥ (P.A P.lastIdx *ᵥ v.ofLp)) j
  rw [Matrix.mulVec_mulVec]

private lemma inner_matCLM_gramInner (P : Problem)
    (u v : EuclideanSpace ℝ (Fin (P.d P.lastIdx))) :
    ⟪matCLM P.gramInner u, v⟫_ℝ = ⟪matCLM (P.A P.lastIdx) u, matCLM (P.A P.lastIdx) v⟫_ℝ := by
  rw [matCLM_gramInner_apply, real_inner_comm, ← inner_matCLM_transpose, real_inner_comm]

private lemma selfAdjoint_opNorm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) {K : ℝ} (hK : 0 ≤ K) (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hquad : ∀ x, -K * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ ∧ ⟪T x, x⟫_ℝ ≤ K * ‖x‖ ^ 2) :
    ‖T‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound T hK fun u ↦ ?_
  by_cases hu0 : ‖u‖ = 0
  · rw [norm_eq_zero.mp hu0, map_zero, norm_zero, mul_zero]
  · by_cases hTu0 : ‖T u‖ = 0
    · rw [hTu0]; positivity
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hTu_pos : 0 < ‖T u‖ := lt_of_le_of_ne (norm_nonneg (T u)) (Ne.symm hTu0)
      set x : E := ‖u‖⁻¹ • u
      set y : E := ‖T u‖⁻¹ • T u
      have hx_norm : ‖x‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), mul_pow,
          inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hu0)]
      have hy_norm : ‖y‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTu_pos.le), mul_pow,
          inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hTu0)]
      have hpol : 4 * ⟪T x, y⟫_ℝ = ⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ := by
        have hyx : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by rw [hsym y x, real_inner_comm]
        rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
          inner_sub_left, inner_sub_right, inner_sub_right, hyx]
        ring
      have hpar : K * ‖x + y‖ ^ 2 + K * ‖x - y‖ ^ 2 = 4 * K := by
        have hsum : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
          rw [norm_add_sq_real, norm_sub_sq_real, hx_norm, hy_norm]; ring
        calc K * ‖x + y‖ ^ 2 + K * ‖x - y‖ ^ 2 = K * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by ring
          _ = 4 * K := by rw [hsum]; ring
      have h4 : 4 * ⟪T x, y⟫_ℝ ≤ 4 * K := by
        linarith [(hquad (x + y)).2, (hquad (x - y)).1]
      have hxy_val : ⟪T x, y⟫_ℝ = ‖T u‖ / ‖u‖ := by
        dsimp only [x, y]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hu0, hTu0]
      have hdiv : ‖T u‖ / ‖u‖ ≤ K := by linarith
      rwa [div_le_iff₀ hu_pos] at hdiv

namespace IpdsAdmmRun

variable {P : Problem} {params : StepRule} (run : IpdsAdmmRun P params)

/-- Initial-block Gauss-Seidel discrepancy vector
`u_i^{t+1} = θ₁ L_i^t (x_i^{t+1} - x_i^t) - β^t A_iᵀ ∑_{j ≥ i} A_j (x_j^{t+1} - x_j^t)`. -/
noncomputable def uInitSucc (t : ℕ) (i : Fin P.n) : EuclideanSpace ℝ (Fin (P.d i)) :=
  (params.θ₁ * P.blockLip (run.β t) i) • ((run.x (t + 1)).ofLp i - (run.x t).ofLp i) -
    run.β t • matCLM ((P.A i)ᵀ)
      (∑ j ∈ Finset.univ.filter (fun j : Fin P.n ↦ i ≤ j),
        matCLM (P.A j) ((run.x (t + 1)).ofLp j - (run.x t).ofLp j))

/-- Last-block proximal-penalty operator `H^t = θ₂ L_n^t I - β^t A_nᵀ A_n`. -/
noncomputable def hOp (t : ℕ) :
    EuclideanSpace ℝ (Fin (P.d P.lastIdx)) →L[ℝ] EuclideanSpace ℝ (Fin (P.d P.lastIdx)) :=
  (params.θ₂ * P.blockLip (run.β t) P.lastIdx) • ContinuousLinearMap.id ℝ _ -
    run.β t • matCLM P.gramInner

/-- Last-block discrepancy vector `u_n^{t+1} = H^t (x_n^{t+1} - x_n^t)`. -/
noncomputable def uLastSucc (t : ℕ) : EuclideanSpace ℝ (Fin (P.d P.lastIdx)) :=
  run.hOp t ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx)

/-- Last-block smoothed composite gradient
`w_n^{t+1} = ∇(moreauEnv hLast μ^t)(x_n^{t+1}) + ∇ f_n(x_n^t)`. -/
noncomputable def wLastSucc (t : ℕ) : EuclideanSpace ℝ (Fin (P.d P.lastIdx)) :=
  gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) +
    gradient (P.f P.lastIdx) ((run.x t).ofLp P.lastIdx)

/-- Bijective auxiliary dual-step vector `a^{t+1} = A_nᵀ (z^{t+1} - z^t)`. -/
noncomputable def aBISucc (t : ℕ) : EuclideanSpace ℝ (Fin (P.d P.lastIdx)) :=
  matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t)

/-- Bijective forcing vector `c^t = u_n^t - u_n^{t+1} + w_n^t - w_n^{t+1}`. -/
noncomputable def cBI (t : ℕ) : EuclideanSpace ℝ (Fin (P.d P.lastIdx)) :=
  run.uLastSucc (t - 1) - run.uLastSucc t + run.wLastSucc (t - 1) - run.wLastSucc t

/-- Surjective auxiliary dual-step vector `a^{t+1} = A_nᵀ (z^{t+1} - z^t) + σ u_n^{t+1}`. -/
noncomputable def aSUSucc (t : ℕ) : EuclideanSpace ℝ (Fin (P.d P.lastIdx)) :=
  matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) + params.σ • run.uLastSucc t

/-- Surjective forcing vector `c^t = σ u_n^t + w_n^t - w_n^{t+1}`. -/
noncomputable def cSU (t : ℕ) : EuclideanSpace ℝ (Fin (P.d P.lastIdx)) :=
  params.σ • run.uLastSucc (t - 1) + run.wLastSucc (t - 1) - run.wLastSucc t

theorem uInitSucc_def (t : ℕ) (i : Fin P.n) :
    run.uInitSucc t i =
      (params.θ₁ * P.blockLip (run.β t) i) • ((run.x (t + 1)).ofLp i - (run.x t).ofLp i) -
        run.β t • matCLM ((P.A i)ᵀ)
          (∑ j ∈ Finset.univ.filter (fun j : Fin P.n ↦ i ≤ j),
            matCLM (P.A j) ((run.x (t + 1)).ofLp j - (run.x t).ofLp j)) := Eq.symm rfl

theorem hOp_def (t : ℕ) :
    run.hOp t = (params.θ₂ * P.blockLip (run.β t) P.lastIdx) • ContinuousLinearMap.id ℝ _ -
      run.β t • matCLM P.gramInner := Eq.symm rfl

theorem uLastSucc_def (t : ℕ) :
    run.uLastSucc t = run.hOp t ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx) :=
  Eq.symm rfl

theorem wLastSucc_def (t : ℕ) :
    run.wLastSucc t =
      gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) +
        gradient (P.f P.lastIdx) ((run.x t).ofLp P.lastIdx) := Eq.symm rfl

theorem aBISucc_def (t : ℕ) :
    run.aBISucc t = matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) := Eq.symm rfl

theorem cBI_def (t : ℕ) :
    run.cBI t = run.uLastSucc (t - 1) - run.uLastSucc t +
      run.wLastSucc (t - 1) - run.wLastSucc t := Eq.symm rfl

theorem aSUSucc_def (t : ℕ) :
    run.aSUSucc t =
      matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) + params.σ • run.uLastSucc t :=
  Eq.symm rfl

theorem cSU_def (t : ℕ) :
    run.cSU t = params.σ • run.uLastSucc (t - 1) + run.wLastSucc (t - 1) - run.wLastSucc t :=
  Eq.symm rfl

private lemma cyclicGrad_decomp (hp : params.IsAdmissible) (t : ℕ) (i : Fin P.n) :
    P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) (run.β t) i =
      gradient (P.f i) ((run.x t).ofLp i) + matCLM ((P.A i)ᵀ) (run.z t) +
        (1 / params.σ) • matCLM ((P.A i)ᵀ) (run.z (t + 1) - run.z t) -
        run.β t • matCLM ((P.A i)ᵀ)
          (∑ j ∈ Finset.univ.filter (fun j : Fin P.n ↦ i ≤ j),
            matCLM (P.A j) ((run.x (t + 1)).ofLp j - (run.x t).ofLp j)) := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, _, _, hσ, _⟩
  have hβ_pos : 0 < run.β t := run.β_pos hp t
  rw [P.cyclicGrad_def, P.blockGrad_def]
  have hcoord : (P.prefixUpdated (run.x (t + 1)) (run.x t) i).ofLp i = (run.x t).ofLp i := by
    simp
  have hres_eq : P.linResidual (P.prefixUpdated (run.x (t + 1)) (run.x t) i) =
      P.linResidual (run.x (t + 1)) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin P.n ↦ i ≤ j),
          matCLM (P.A j) ((run.x (t + 1)).ofLp j - (run.x t).ofLp j) := by
    rw [P.linResidual_def, P.linResidual_def]
    have hsum :
        ∑ j : Fin P.n, matCLM (P.A j) ((P.prefixUpdated (run.x (t + 1)) (run.x t) i).ofLp j) =
          (∑ j : Fin P.n, matCLM (P.A j) ((run.x (t + 1)).ofLp j)) -
            ∑ j ∈ Finset.univ.filter (fun j : Fin P.n ↦ i ≤ j),
              matCLM (P.A j) ((run.x (t + 1)).ofLp j - (run.x t).ofLp j) := by
      have hpoint : ∀ j : Fin P.n,
          matCLM (P.A j) ((P.prefixUpdated (run.x (t + 1)) (run.x t) i).ofLp j) =
            matCLM (P.A j) ((run.x (t + 1)).ofLp j) -
              if i ≤ j then matCLM (P.A j) ((run.x (t + 1)).ofLp j - (run.x t).ofLp j) else 0 := by
        intro j
        rw [P.prefixUpdated_ofLp]
        by_cases hj : j < i
        · simp [hj, not_le.mpr hj]
        · simp only [hj, ↓reduceIte, not_lt.mp hj, map_sub]; abel
      simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.sum_filter]
    rw [hsum]; abel
  rw [hcoord, hres_eq, run.linResidual_succ_eq hp t, smul_sub, smul_smul]
  have hβ_cancel : run.β t * (1 / (params.σ * run.β t)) = 1 / params.σ := by
    field_simp [hσ.1.ne', hβ_pos.ne']
  rw [hβ_cancel, map_add, map_sub, map_smul, map_smul]
  abel

/-- First-order optimality identity on every initial block `i ∈ initBlocks P.n`: there exists a
limiting subgradient `g ∈ ∂ h_i(x_i^{t+1})` such that for `w_i^{t+1} = g + ∇ f_i(x_i^t)`,
`0 = σ A_iᵀ z^t + A_iᵀ (z^{t+1} - z^t) + σ w_i^{t+1} + σ u_i^{t+1}`. -/
theorem first_order_init (hp : params.IsAdmissible) (t : ℕ) {i : Fin P.n}
    (hi : i ∈ initBlocks P.n) :
    ∃ g ∈ VariationalAnalysis.innerLimitingSubdiff (P.h i) ((run.x (t + 1)).ofLp i),
      g = -(P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) (run.β t) i +
            (params.θ₁ * P.blockLip (run.β t) i) • ((run.x (t + 1)).ofLp i - (run.x t).ofLp i)) ∧
        params.σ • matCLM ((P.A i)ᵀ) (run.z t) + matCLM ((P.A i)ᵀ) (run.z (t + 1) - run.z t) +
          params.σ • (g + gradient (P.f i) ((run.x t).ofLp i)) +
          params.σ • run.uInitSucc t i = 0 := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, _, _, hσ, _⟩
  set g := -(P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) (run.β t) i +
    (params.θ₁ * P.blockLip (run.β t) i) • ((run.x (t + 1)).ofLp i - (run.x t).ofLp i))
  have hmin := run.step_init t i hi
  dsimp only at hmin
  rw [← run.β_def t] at hmin
  have hsub : g ∈ VariationalAnalysis.innerLimitingSubdiff (P.h i) ((run.x (t + 1)).ofLp i) :=
    (neg_mem_innerLimitingSubdiff_of_isMinOn_quad
      (P.h_ne_bot i _) (run.h_ne_top_succ t i) hmin).2
  refine ⟨g, hsub, rfl, ?_⟩
  dsimp only [g]
  rw [run.cyclicGrad_decomp hp t i, run.uInitSucc_def]
  have hσ_cancel : params.σ • ((1 / params.σ) • matCLM ((P.A i)ᵀ) (run.z (t + 1) - run.z t)) =
      matCLM ((P.A i)ᵀ) (run.z (t + 1) - run.z t) := by
    rw [smul_smul, mul_one_div_cancel hσ.1.ne', one_smul]
  simp only [neg_add_rev, neg_sub, smul_add, smul_sub, hσ_cancel]
  abel

/-- First-order optimality identity on the smoothed last block `P.lastIdx`:
`0 = σ A_nᵀ z^t + A_nᵀ (z^{t+1} - z^t) + σ w_n^{t+1} + σ u_n^{t+1}`. -/
theorem first_order_last (hp : params.IsAdmissible) (t : ℕ) :
    params.σ • matCLM ((P.A P.lastIdx)ᵀ) (run.z t) +
      matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) +
      params.σ • run.wLastSucc t + params.σ • run.uLastSucc t = 0 := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, _, _, hσ, _⟩
  have hgrad0 := (run.step_last_properties hp t).2.1
  dsimp only at hgrad0
  have hfilter_last :
      Finset.univ.filter (fun j : Fin P.n ↦ P.lastIdx ≤ j) = {P.lastIdx} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hle ↦ Fin.ext ?_, fun heq ↦ heq ▸ le_rfl⟩
    have hj := j.isLt
    have hl : P.lastIdx.val = P.n - 1 := rfl
    have hle' : P.lastIdx.val ≤ j.val := hle
    omega
  have hu_eq : run.uLastSucc t =
      (params.θ₂ * P.blockLip (run.β t) P.lastIdx) •
        ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx) -
      run.β t • matCLM ((P.A P.lastIdx)ᵀ)
        (∑ j ∈ Finset.univ.filter (fun j : Fin P.n ↦ P.lastIdx ≤ j),
          matCLM (P.A j) ((run.x (t + 1)).ofLp j - (run.x t).ofLp j)) := by
    rw [hfilter_last, Finset.sum_singleton, run.uLastSucc_def, run.hOp_def,
      sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, matCLM_gramInner_apply]
  have h0_unscaled :
      matCLM ((P.A P.lastIdx)ᵀ) (run.z t) +
        (1 / params.σ) • matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) +
        run.wLastSucc t + run.uLastSucc t = 0 := by
    rw [run.wLastSucc_def, hu_eq, ← hgrad0, run.cyclicGrad_decomp hp t P.lastIdx]
    abel
  have hscaled := congrArg (fun v ↦ params.σ • v) h0_unscaled
  simp only [smul_add, smul_zero, smul_smul, mul_one_div_cancel hσ.1.ne', one_smul] at hscaled
  exact hscaled

/-- Bijective two-step dual-difference recurrence `a^{t+1} = (1 - σ) • a^t + σ • c^t` for
`t ≥ 1`. -/
theorem first_order_rec_BI (hp : params.IsAdmissible) {t : ℕ} (ht : 1 ≤ t) :
    run.aBISucc t = (1 - params.σ) • run.aBISucc (t - 1) + params.σ • run.cBI t := by
  have ht_eq : t - 1 + 1 = t := by omega
  have hcurr := run.first_order_last hp t
  have hprev := run.first_order_last hp (t - 1)
  rw [ht_eq] at hprev
  rw [run.aBISucc_def, run.aBISucc_def, ht_eq, run.cBI_def]
  have hzt : matCLM ((P.A P.lastIdx)ᵀ) (run.z t) -
      matCLM ((P.A P.lastIdx)ᵀ) (run.z (t - 1)) =
      matCLM ((P.A P.lastIdx)ᵀ) (run.z t - run.z (t - 1)) := (map_sub _ _ _).symm
  have hdiff :
      (params.σ • matCLM ((P.A P.lastIdx)ᵀ) (run.z (t - 1)) +
          matCLM ((P.A P.lastIdx)ᵀ) (run.z t - run.z (t - 1)) +
          params.σ • run.wLastSucc (t - 1) + params.σ • run.uLastSucc (t - 1)) -
        (params.σ • matCLM ((P.A P.lastIdx)ᵀ) (run.z t) +
          matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) +
          params.σ • run.wLastSucc t + params.σ • run.uLastSucc t) = 0 := by
    rw [hprev, hcurr, sub_zero]
  calc matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t)
      = matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) +
          ((params.σ • matCLM ((P.A P.lastIdx)ᵀ) (run.z (t - 1)) +
              matCLM ((P.A P.lastIdx)ᵀ) (run.z t - run.z (t - 1)) +
              params.σ • run.wLastSucc (t - 1) + params.σ • run.uLastSucc (t - 1)) -
            (params.σ • matCLM ((P.A P.lastIdx)ᵀ) (run.z t) +
              matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) +
              params.σ • run.wLastSucc t + params.σ • run.uLastSucc t)) := by
          rw [hdiff, add_zero]
    _ = matCLM ((P.A P.lastIdx)ᵀ) (run.z t - run.z (t - 1)) -
          params.σ • (matCLM ((P.A P.lastIdx)ᵀ) (run.z t) -
            matCLM ((P.A P.lastIdx)ᵀ) (run.z (t - 1))) +
          params.σ • (run.uLastSucc (t - 1) - run.uLastSucc t +
            run.wLastSucc (t - 1) - run.wLastSucc t) := by
          simp only [smul_add, smul_sub]; abel
    _ = (1 - params.σ) • matCLM ((P.A P.lastIdx)ᵀ) (run.z t - run.z (t - 1)) +
          params.σ • (run.uLastSucc (t - 1) - run.uLastSucc t +
            run.wLastSucc (t - 1) - run.wLastSucc t) := by
          rw [hzt, sub_smul, one_smul]

/-- Surjective two-step dual-difference recurrence `a^{t+1} = (1 - σ) • a^t + σ • c^t` for
`t ≥ 1`. -/
theorem first_order_rec_SU (hp : params.IsAdmissible) {t : ℕ} (ht : 1 ≤ t) :
    run.aSUSucc t = (1 - params.σ) • run.aSUSucc (t - 1) + params.σ • run.cSU t := by
  have hbi := run.first_order_rec_BI hp ht
  have ht_eq : t - 1 + 1 = t := by omega
  rw [run.aSUSucc_def, run.aSUSucc_def, run.cSU_def]
  rw [run.aBISucc_def, run.aBISucc_def, run.cBI_def, ht_eq] at hbi
  rw [ht_eq, hbi]
  have hscal : ((1 - params.σ) * params.σ) • run.uLastSucc (t - 1) +
      (params.σ * params.σ) • run.uLastSucc (t - 1) = params.σ • run.uLastSucc (t - 1) := by
    rw [← add_smul]
    congr 1
    ring
  simp only [smul_add, smul_sub, smul_smul]
  rw [← hscal]
  abel

/-- Last-block Lipschitz bound `L_n^t ≤ β^t * λ_up * (1 + δ)` for all `t ≥ 0`. -/
theorem blockLip_last_le (hp : params.IsAdmissible) (t : ℕ) :
    P.blockLip (run.β t) P.lastIdx ≤ run.β t * P.lamUp * (1 + params.δ) := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, hδ, _⟩
  rw [P.blockLip_lastIdx, run.β_def]
  have hL := lip_le_delta_mul_penaltySeq hδ P.lamUp_pos hξ.le (P.L_nonneg P.lastIdx)
    run.β₀_ge (p := params.p) t
  linarith

/-- Sharp spectral-norm bound `‖H^t‖ ≤ β^t * λ_up * qSharp P params` for all `t ≥ 0`. -/
theorem norm_hOp_le (hp : params.IsAdmissible) (t : ℕ) :
    ‖run.hOp t‖ ≤ run.β t * P.lamUp * qSharp P params := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, _, _, _, _, hθ₂⟩
  have hβ_pos : 0 < run.β t := run.β_pos hp t
  set K := run.β t * P.lamUp * qSharp P params
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg hβ_pos.le P.lamUp_pos.le) (qSharp_nonneg P hp)
  refine selfAdjoint_opNorm_le (run.hOp t) hK_nn ?_ ?_
  · intro x y
    rw [run.hOp_def, sub_apply, sub_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      inner_matCLM_gramInner, real_inner_comm (matCLM (P.A P.lastIdx) y),
      ← inner_matCLM_gramInner, real_inner_comm (matCLM P.gramInner y) x]
  · intro x
    have hinner_eq : ⟪run.hOp t x, x⟫_ℝ =
        (params.θ₂ * P.blockLip (run.β t) P.lastIdx) * ‖x‖ ^ 2 -
          run.β t * ‖matCLM (P.A P.lastIdx) x‖ ^ 2 := by
      rw [run.hOp_def, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_matCLM_gramInner,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rw [hinner_eq]
    have hray_lo := P.lamDownPrime_mul_norm_sq_le x
    have hray_hi := P.norm_last_sq_le_lamUp_mul x
    constructor
    · have h1 : run.β t * P.lamUp ≤ P.blockLip (run.β t) P.lastIdx := by
        rw [P.blockLip_lastIdx]; linarith [P.L_nonneg P.lastIdx]
      have h2 : 1 - params.θ₂ ≤ qSharp P params := by rw [qSharp_def]; exact le_max_right _ _
      have h3 : -(run.β t * P.lamUp * qSharp P params) ≤
          -(run.β t * P.lamUp * (1 - params.θ₂)) := by
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hβ_pos.le P.lamUp_pos.le)
        linarith
      calc -K * ‖x‖ ^ 2
          ≤ -(run.β t * P.lamUp * (1 - params.θ₂)) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ ≤ (params.θ₂ * P.blockLip (run.β t) P.lastIdx) * ‖x‖ ^ 2 -
              run.β t * (P.lamUp * ‖x‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hθ₂.le) (sq_nonneg ‖x‖)
            linarith
        _ ≤ (params.θ₂ * P.blockLip (run.β t) P.lastIdx) * ‖x‖ ^ 2 -
              run.β t * ‖matCLM (P.A P.lastIdx) x‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hray_hi hβ_pos.le
            linarith
    · have h1 := run.blockLip_last_le hp t
      have h2 : qPaper P params ≤ qSharp P params := by rw [qSharp_def]; exact le_max_left _ _
      have hup1 : (params.θ₂ * P.blockLip (run.β t) P.lastIdx) * ‖x‖ ^ 2 -
          run.β t * ‖matCLM (P.A P.lastIdx) x‖ ^ 2 ≤
          (params.θ₂ * (run.β t * P.lamUp * (1 + params.δ)) -
            run.β t * P.lamDownPrime) * ‖x‖ ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hθ₂.le) (sq_nonneg ‖x‖)
        have hb := mul_le_mul_of_nonneg_left hray_lo hβ_pos.le
        linarith
      have hup2 : params.θ₂ * (run.β t * P.lamUp * (1 + params.δ)) - run.β t * P.lamDownPrime =
          run.β t * P.lamUp * qPaper P params := by
        rw [qPaper_def]; field_simp [P.lamUp_pos.ne']
      calc (params.θ₂ * P.blockLip (run.β t) P.lastIdx) * ‖x‖ ^ 2 -
            run.β t * ‖matCLM (P.A P.lastIdx) x‖ ^ 2
          ≤ (run.β t * P.lamUp * qPaper P params) * ‖x‖ ^ 2 := by rwa [hup2] at hup1
        _ ≤ K * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (mul_nonneg hβ_pos.le P.lamUp_pos.le)) (sq_nonneg _)

/-- Norm bound `‖u_n^{t+1}‖ ≤ qSharp P params * λ_up * β^t * ‖x_n^{t+1} - x_n^t‖` for all
`t ≥ 0`. -/
theorem norm_uLastSucc_le (hp : params.IsAdmissible) (t : ℕ) :
    ‖run.uLastSucc t‖ ≤
      qSharp P params * P.lamUp * run.β t *
        ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ := by
  rw [run.uLastSucc_def]
  calc ‖run.hOp t ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx)‖
      ≤ ‖run.hOp t‖ * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ :=
        (run.hOp t).le_opNorm _
    _ ≤ (run.β t * P.lamUp * qSharp P params) *
          ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ :=
        mul_le_mul_of_nonneg_right (run.norm_hOp_le hp t) (norm_nonneg _)
    _ = qSharp P params * P.lamUp * run.β t *
          ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ := by ring

/-- Variation bound on `w_n^t - w_n^{t+1}` for `t ≥ 1` combining Moreau-envelope smoothness,
smoothing-parameter Lipschitz variation, and `L_n`-smoothness of `f_n`. -/
theorem norm_wLastSucc_sub_le (hp : params.IsAdmissible) {t : ℕ} (ht : 1 ≤ t) :
    ‖run.wLastSucc (t - 1) - run.wLastSucc t‖ ≤
      (1 / run.μ t) * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ +
        (run.μ (t - 1) / run.μ t - 1) * P.C_h +
        P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, hδ, _⟩
  have ht_eq : t - 1 + 1 = t := by omega
  rw [run.wLastSucc_def, run.wLastSucc_def, ht_eq]
  set d₁ := gradient (moreauEnv P.hLast (run.μNN t)) ((run.x t).ofLp P.lastIdx) -
    gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx)
  set d₂ := gradient (moreauEnv P.hLast (run.μNN (t - 1))) ((run.x t).ofLp P.lastIdx) -
    gradient (moreauEnv P.hLast (run.μNN t)) ((run.x t).ofLp P.lastIdx)
  set d₃ := gradient (P.f P.lastIdx) ((run.x (t - 1)).ofLp P.lastIdx) -
    gradient (P.f P.lastIdx) ((run.x t).ofLp P.lastIdx)
  have hsplit :
      (gradient (moreauEnv P.hLast (run.μNN (t - 1))) ((run.x t).ofLp P.lastIdx) +
          gradient (P.f P.lastIdx) ((run.x (t - 1)).ofLp P.lastIdx)) -
        (gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) +
          gradient (P.f P.lastIdx) ((run.x t).ofLp P.lastIdx)) =
      d₁ + d₂ + d₃ := by dsimp only [d₁, d₂, d₃]; abel
  rw [hsplit]
  have htri : ‖d₁ + d₂ + d₃‖ ≤ ‖d₁‖ + ‖d₂‖ + ‖d₃‖ := by
    linarith [norm_add_le (d₁ + d₂) d₃, norm_add_le d₁ d₂]
  have h1 : ‖d₁‖ ≤ (1 / run.μ t) * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ := by
    dsimp only [d₁]
    rw [norm_sub_rev]
    have hsm := (moreauEnv_properties P.hLast_convex P.hLast_lip (run.μNN_pos hp t)).2.1.1
    simpa only [run.coe_μNN hp t] using
      hsm.lipschitz ((run.x (t + 1)).ofLp P.lastIdx) ((run.x t).ofLp P.lastIdx)
  have h2 : ‖d₂‖ ≤ (run.μ (t - 1) / run.μ t - 1) * P.C_h := by
    have hμ_lt_r : run.μ t < run.μ (t - 1) := by
      rw [run.μ_def, run.μ_def]
      exact smoothingSeq_strictAnti P.lamUp_pos hδ run.β₀_pos hξ hp_mem.1 (by omega)
    have hμ_lt : run.μNN t < run.μNN (t - 1) := by
      exact_mod_cast (run.coe_μNN hp t).symm ▸ (run.coe_μNN hp (t - 1)).symm ▸ hμ_lt_r
    simpa only [d₂, run.coe_μNN hp (t - 1), run.coe_μNN hp t] using
      norm_gradient_moreauEnv_sub_le P.hLast_convex P.hLast_lip (run.μNN_pos hp t) hμ_lt
        ((run.x t).ofLp P.lastIdx)
  have h3 : ‖d₃‖ ≤ P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ := by
    dsimp only [d₃]
    rw [norm_sub_rev]
    exact (P.f_smooth P.lastIdx).lipschitz _ _
  linarith

end IpdsAdmmRun

end FirstOrderAndOperatorBounds

end Papers.arxiv_2405_03233

end
