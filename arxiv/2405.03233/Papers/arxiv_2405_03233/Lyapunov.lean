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

public import Papers.arxiv_2405_03233.Descent

/-!
# Dual-by-Primal Bounds and Lyapunov Descent under `ConditionBI` and `ConditionSU`

Formalizes Sections 4.1 and 4.2 (and Appendix D.4–D.7) of `arXiv:2405.03233`: bounding dual
multiplier increments by primal increments and proving telescoping Lyapunov descent under both the
bijective (`ConditionBI`) and surjective (`ConditionSU`) last-block regimes.

## Main declarations

- `Papers.arxiv_2405_03233.IpdsAdmmRun.dual_bound_BI`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.lyapunov_descent_BI`,
  `Papers.arxiv_2405_03233.lyapunov_params_BI`,
  `Papers.arxiv_2405_03233.choiceBI_eps_pos_of_condNum_eq_one`: bijective dual-by-primal bound,
  Lyapunov descent, and parameter positivity.
- `Papers.arxiv_2405_03233.IpdsAdmmRun.dual_bound_SU`,
  `Papers.arxiv_2405_03233.choiceSU_eps_pos`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.lyapunov_descent_SU`: surjective dual-by-primal bound and
  unconditional Lyapunov descent under `choiceSU`.
- `Papers.arxiv_2405_03233.LyapunovPotential`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.lyapunovPotential_BI`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.lyapunovPotential_choiceSU`: unified Lyapunov descent data
  instantiated for both regimes.

## Source correspondence

Formalizes Sections 4.1–4.2 and Appendix D.4–D.7 of `arXiv:2405.03233`
(`arxiv.tex`):
- `\label{lemma:bound:dual:Case:I}` (lines 950–959, 2225–2284): `IpdsAdmmRun.dual_bound_BI`.
- `\label{lemma:rule:I}` (lines 963–972, 2287–2320): `lyapunov_params_BI`,
  `IpdsAdmmRun.lyapunov_descent_BI`, `choiceBI_eps_pos_of_condNum_eq_one`.
- `\label{lemma:bound:dual:Case:A}` (lines 987–999, 2325–2384): `IpdsAdmmRun.dual_bound_SU`.
- `\label{lemma:rule:A}` (lines 1004–1016, 2388–2429): `choiceSU_eps_pos`,
  `IpdsAdmmRun.lyapunov_descent_SU`.

## Formalization notes

In `\label{lemma:bound:dual:Case:I}` and `\label{lemma:rule:I}`, the operator-norm factor `q` must
bound `‖H^t‖ / (β^t λ_up)` (`qSharp`), which equals `qPaper` whenever `1 - θ_2 ≤ qPaper` (in
particular on the explicit nonempty interval `δ ∈ (0, 1 / (6 * biVarpi P ξ σ)]` whenever
`P.condNum = 1`, and unconditionally for `choiceSU` since `θ_2 = 3 / 2 ≥ 1`). See
`README.md#formalization-notes`
Item 2.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2405_03233

private lemma three_sq_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  have h1 : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 := by positivity
  linarith

private lemma two_sq_le {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have h1 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  linarith

/-- Bijective Lyapunov dual weight `a = ω * σ₂ / λ_down`. -/
noncomputable def aConstBI (P : Problem) (params : StepRule) : ℝ :=
  omegaConst params.ξ params.σ * sigma2 params.σ / P.lamDown

/-- Bijective Lyapunov primal-history weight `b = 3 * ω * σ₁ / λ_down`. -/
noncomputable def bConstBI (P : Problem) (params : StepRule) : ℝ :=
  3 * omegaConst params.ξ params.σ * sigma1 params.σ / P.lamDown

/-- Bijective primal coupling coefficient `χ = ϱ * (δ + q) ^ 2`. -/
noncomputable def chiBI (P : Problem) (params : StepRule) (q : ℝ) : ℝ :=
  biVarpi P params.ξ params.σ * (params.δ + q) ^ 2

/-- Bijective last-block Lyapunov descent margin `ε₂ = θ₂ - 1 / 2 - χ`. -/
noncomputable def eps2BI (P : Problem) (params : StepRule) (q : ℝ) : ℝ :=
  params.θ₂ - 1 / 2 - chiBI P params q

/-- Surjective Lyapunov dual weight `a = 2 * ω * σ₂ / λ_down`. -/
noncomputable def aConstSU (P : Problem) (params : StepRule) : ℝ :=
  2 * omegaConst params.ξ params.σ * sigma2 params.σ / P.lamDown

/-- Surjective Lyapunov primal-history weight `b = 6 * ω * σ₁ / λ_down`. -/
noncomputable def bConstSU (P : Problem) (params : StepRule) : ℝ :=
  6 * omegaConst params.ξ params.σ * sigma1 params.σ / P.lamDown

/-- Surjective primal coupling coefficient
`χ = (2 * ω * κ / σ) * (σ ^ 2 * q ^ 2 + 3 * δ ^ 2 + 3 * (δ + σ * q) ^ 2)`. -/
noncomputable def chiSU (P : Problem) (params : StepRule) (q : ℝ) : ℝ :=
  (2 * omegaConst params.ξ params.σ * P.condNum / params.σ) *
    (params.σ ^ 2 * q ^ 2 + 3 * params.δ ^ 2 + 3 * (params.δ + params.σ * q) ^ 2)

/-- Surjective last-block Lyapunov descent margin `ε₂ = θ₂ - 1 / 2 - χ`. -/
noncomputable def eps2SU (P : Problem) (params : StepRule) (q : ℝ) : ℝ :=
  params.θ₂ - 1 / 2 - chiSU P params q

theorem aConstBI_def (P : Problem) (params : StepRule) :
    aConstBI P params = omegaConst params.ξ params.σ * sigma2 params.σ / P.lamDown := Eq.symm rfl
theorem bConstBI_def (P : Problem) (params : StepRule) :
    bConstBI P params = 3 * omegaConst params.ξ params.σ * sigma1 params.σ / P.lamDown :=
  Eq.symm rfl
theorem chiBI_def (P : Problem) (params : StepRule) (q : ℝ) :
    chiBI P params q = biVarpi P params.ξ params.σ * (params.δ + q) ^ 2 := Eq.symm rfl
theorem eps2BI_def (P : Problem) (params : StepRule) (q : ℝ) :
    eps2BI P params q = params.θ₂ - 1 / 2 - chiBI P params q := Eq.symm rfl

theorem aConstSU_def (P : Problem) (params : StepRule) :
    aConstSU P params = 2 * omegaConst params.ξ params.σ * sigma2 params.σ / P.lamDown :=
  Eq.symm rfl
theorem bConstSU_def (P : Problem) (params : StepRule) :
    bConstSU P params = 6 * omegaConst params.ξ params.σ * sigma1 params.σ / P.lamDown :=
  Eq.symm rfl
theorem chiSU_def (P : Problem) (params : StepRule) (q : ℝ) :
    chiSU P params q = (2 * omegaConst params.ξ params.σ * P.condNum / params.σ) *
      (params.σ ^ 2 * q ^ 2 + 3 * params.δ ^ 2 + 3 * (params.δ + params.σ * q) ^ 2) :=
  Eq.symm rfl
theorem eps2SU_def (P : Problem) (params : StepRule) (q : ℝ) :
    eps2SU P params q = params.θ₂ - 1 / 2 - chiSU P params q := Eq.symm rfl

namespace IpdsAdmmRun

variable {P : Problem} {params : StepRule} (run : IpdsAdmmRun P params)

/-- Bijective auxiliary dual energy `A^t = (1 / β^t) * ‖a^t‖ ^ 2`. -/
noncomputable def aSeqBI (t : ℕ) : ℝ :=
  (1 / run.β t) * ‖run.aBISucc (t - 1)‖ ^ 2

/-- Bijective auxiliary primal-history energy
`B^t = (1 / β^t) * (L_n * ‖x_n^t - x_n^{t-1}‖ + ‖u_n^t‖) ^ 2`. -/
noncomputable def bSeqBI (t : ℕ) : ℝ :=
  (1 / run.β t) *
    (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
      ‖run.uLastSucc (t - 1)‖) ^ 2

/-- Bijective nonnegative Lyapunov correction `Θ_+^t = a * A^t + b * B^t`. -/
noncomputable def thetaPlusBI (t : ℕ) : ℝ :=
  aConstBI P params * run.aSeqBI t + bConstBI P params * run.bSeqBI t

/-- Full bijective Lyapunov potential `Θ^t = Θ_o^t + Θ_+^t`. -/
noncomputable def thetaBI (t : ℕ) : ℝ :=
  run.thetaLag t + run.thetaPlusBI t

/-- Surjective auxiliary dual energy `A^t = (1 / β^t) * ‖a^t‖ ^ 2`. -/
noncomputable def aSeqSU (t : ℕ) : ℝ :=
  (1 / run.β t) * ‖run.aSUSucc (t - 1)‖ ^ 2

/-- Surjective auxiliary primal-history energy
`B^t = (1 / β^t) * (L_n * ‖x_n^t - x_n^{t-1}‖ + σ * ‖u_n^t‖) ^ 2`. -/
noncomputable def bSeqSU (t : ℕ) : ℝ :=
  (1 / run.β t) *
    (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
      params.σ * ‖run.uLastSucc (t - 1)‖) ^ 2

/-- Surjective nonnegative Lyapunov correction `Θ_+^t = a * A^t + b * B^t`. -/
noncomputable def thetaPlusSU (t : ℕ) : ℝ :=
  aConstSU P params * run.aSeqSU t + bConstSU P params * run.bSeqSU t

/-- Full surjective Lyapunov potential `Θ^t = Θ_o^t + Θ_+^t`. -/
noncomputable def thetaSU (t : ℕ) : ℝ :=
  run.thetaLag t + run.thetaPlusSU t

theorem aSeqBI_def (t : ℕ) : run.aSeqBI t = (1 / run.β t) * ‖run.aBISucc (t - 1)‖ ^ 2 :=
  Eq.symm rfl
theorem bSeqBI_def (t : ℕ) :
    run.bSeqBI t = (1 / run.β t) *
      (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
        ‖run.uLastSucc (t - 1)‖) ^ 2 := Eq.symm rfl
theorem thetaPlusBI_def (t : ℕ) :
    run.thetaPlusBI t = aConstBI P params * run.aSeqBI t + bConstBI P params * run.bSeqBI t :=
  Eq.symm rfl
theorem thetaBI_def (t : ℕ) : run.thetaBI t = run.thetaLag t + run.thetaPlusBI t := Eq.symm rfl

theorem aSeqSU_def (t : ℕ) : run.aSeqSU t = (1 / run.β t) * ‖run.aSUSucc (t - 1)‖ ^ 2 :=
  Eq.symm rfl
theorem bSeqSU_def (t : ℕ) :
    run.bSeqSU t = (1 / run.β t) *
      (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
        params.σ * ‖run.uLastSucc (t - 1)‖) ^ 2 := Eq.symm rfl
theorem thetaPlusSU_def (t : ℕ) :
    run.thetaPlusSU t = aConstSU P params * run.aSeqSU t + bConstSU P params * run.bSeqSU t :=
  Eq.symm rfl
theorem thetaSU_def (t : ℕ) : run.thetaSU t = run.thetaLag t + run.thetaPlusSU t := Eq.symm rfl

/-- Bounding dual differences by primal differences for `t ≥ 1` under the bijective recurrence
formulation, valid for any upper bound `q ≥ qSharp P params`. -/
theorem dual_bound_BI (hp : params.IsAdmissible) {q : ℝ} (hq : qSharp P params ≤ q) {t : ℕ}
    (ht : 1 ≤ t) :
    (omegaConst params.ξ params.σ / (params.σ * run.β t)) * ‖run.z (t + 1) - run.z t‖ ^ 2 ≤
      run.thetaPlusBI t - run.thetaPlusBI (t + 1) +
        chiBI P params q * P.blockLip (run.β t) P.lastIdx *
          ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 +
        run.uTail (bConstBI P params) t := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, hδ, hσ, _⟩
  have hσ_pos : 0 < params.σ := hσ.1
  have hβ_pos : 0 < run.β t := run.β_pos hp t
  have hβ_le : run.β t ≤ run.β (t + 1) := by
    rw [run.β_def, run.β_def]
    exact (penaltySeq_le_mul_succ run.β₀_pos hξ hp_mem t).1
  have hinv_β : 1 / run.β (t + 1) ≤ 1 / run.β t := one_div_le_one_div_of_le hβ_pos hβ_le
  have hω_pos : 0 < omegaConst params.ξ params.σ := omegaConst_pos hξ hσ_pos
  have hs1_pos : 0 < sigma1 params.σ := sigma1_pos hσ
  have hs2_nn : 0 ≤ sigma2 params.σ := sigma2_nonneg hσ
  have hlam_pos : 0 < P.lamDown := P.lamDown_pos
  have hlamUp_pos : 0 < P.lamUp := P.lamUp_pos
  have hb_pos : 0 < bConstBI P params := by rw [bConstBI_def]; positivity
  have hμ_pos : 0 < run.μ t := run.μ_pos hp t
  have hLn_nn : 0 ≤ P.L P.lastIdx := P.L_nonneg P.lastIdx
  set dx := ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖
  have hdx_nn : 0 ≤ dx := norm_nonneg _
  have hc_norm : ‖run.cBI t‖ ≤
      ((1 / run.μ t) * dx + ‖run.uLastSucc t‖) +
        (run.μ (t - 1) / run.μ t - 1) * P.C_h +
        (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
          ‖run.uLastSucc (t - 1)‖) := by
    have hrew : run.cBI t = (run.wLastSucc (t - 1) - run.wLastSucc t) +
        (run.uLastSucc (t - 1) - run.uLastSucc t) := by rw [run.cBI_def]; abel
    rw [hrew]
    have htri1 := norm_add_le (run.wLastSucc (t - 1) - run.wLastSucc t)
      (run.uLastSucc (t - 1) - run.uLastSucc t)
    have htri2 := norm_sub_le (run.uLastSucc (t - 1)) (run.uLastSucc t)
    have hw := run.norm_wLastSucc_sub_le hp ht
    linarith
  have hc_sq : ‖run.cBI t‖ ^ 2 ≤
      3 * ((1 / run.μ t) * dx + ‖run.uLastSucc t‖) ^ 2 +
        3 * ((run.μ (t - 1) / run.μ t - 1) * P.C_h) ^ 2 +
        3 * (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
            ‖run.uLastSucc (t - 1)‖) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hc_norm 2).trans (three_sq_le _ _ _)
  have hinv_μ : 1 / run.μ t = P.lamUp * params.δ * run.β t := by
    rw [run.μ_def, smoothingSeq_def, ← run.β_def, one_div_one_div]
  have hLn_le : P.L P.lastIdx ≤ params.δ * run.β t * P.lamUp := by
    rw [run.β_def]
    exact lip_le_delta_mul_penaltySeq hδ hlamUp_pos hξ.le hLn_nn run.β₀_ge (p := params.p) t
  have hu_le : ‖run.uLastSucc t‖ ≤ q * P.lamUp * run.β t * dx := by
    refine (run.norm_uLastSucc_le hp t).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hlamUp_pos.le) hβ_pos.le) hdx_nn
  have hterm1 : ((1 / run.μ t) * dx + ‖run.uLastSucc t‖) ^ 2 ≤
      ((params.δ + q) * P.lamUp * run.β t * dx) ^ 2 := by
    have hsum : (1 / run.μ t) * dx + ‖run.uLastSucc t‖ ≤
        (params.δ + q) * P.lamUp * run.β t * dx := by rw [hinv_μ]; linarith
    exact pow_le_pow_left₀ (by positivity) hsum 2
  have hterm2 : (P.L P.lastIdx * dx + ‖run.uLastSucc t‖) ^ 2 ≤
      ((params.δ + q) * P.lamUp * run.β t * dx) ^ 2 := by
    have hsum : P.L P.lastIdx * dx + ‖run.uLastSucc t‖ ≤
        (params.δ + q) * P.lamUp * run.β t * dx := by
      have hLdx : P.L P.lastIdx * dx ≤ params.δ * run.β t * P.lamUp * dx :=
        mul_le_mul_of_nonneg_right hLn_le hdx_nn
      linarith
    exact pow_le_pow_left₀ (by positivity) hsum 2
  have hbSeq_next :
      (1 / run.β (t + 1)) * (P.L P.lastIdx * dx + ‖run.uLastSucc t‖) ^ 2 =
        run.bSeqBI (t + 1) := by
    rw [run.bSeqBI_def, Nat.add_sub_cancel]
  have hc_weighted :
      (omegaConst params.ξ params.σ * sigma1 params.σ / (P.lamDown * run.β t)) *
          ‖run.cBI t‖ ^ 2 ≤
        chiBI P params q * P.blockLip (run.β t) P.lastIdx * dx ^ 2 +
          run.uTail (bConstBI P params) t +
          bConstBI P params * (run.bSeqBI t - run.bSeqBI (t + 1)) := by
    have hw_c :
        (omegaConst params.ξ params.σ * sigma1 params.σ / (P.lamDown * run.β t)) *
            ‖run.cBI t‖ ^ 2 ≤
          (bConstBI P params / run.β t) * ((1 / run.μ t) * dx + ‖run.uLastSucc t‖) ^ 2 +
            run.uTail (bConstBI P params) t + bConstBI P params * run.bSeqBI t := by
      have hfac := mul_le_mul_of_nonneg_left hc_sq
        (show 0 ≤ omegaConst params.ξ params.σ * sigma1 params.σ / (P.lamDown * run.β t) by
          positivity)
      rw [run.uTail_def, bConstBI_def, run.bSeqBI_def]
      refine hfac.trans_eq ?_
      field_simp [hlam_pos.ne', hβ_pos.ne']
    have hb_step : bConstBI P params * run.bSeqBI (t + 1) ≤
        (bConstBI P params / run.β t) * (P.L P.lastIdx * dx + ‖run.uLastSucc t‖) ^ 2 := by
      rw [← hbSeq_next]
      have hle1 : (1 / run.β (t + 1)) * (P.L P.lastIdx * dx + ‖run.uLastSucc t‖) ^ 2 ≤
          (1 / run.β t) * (P.L P.lastIdx * dx + ‖run.uLastSucc t‖) ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_β (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hle1 hb_pos.le).trans_eq (by ring)
    have hchi_step :
        (bConstBI P params / run.β t) *
            (((1 / run.μ t) * dx + ‖run.uLastSucc t‖) ^ 2 +
              (P.L P.lastIdx * dx + ‖run.uLastSucc t‖) ^ 2) ≤
          chiBI P params q * P.blockLip (run.β t) P.lastIdx * dx ^ 2 := by
      have h12 : ((1 / run.μ t) * dx + ‖run.uLastSucc t‖) ^ 2 +
          (P.L P.lastIdx * dx + ‖run.uLastSucc t‖) ^ 2 ≤
          2 * ((params.δ + q) * P.lamUp * run.β t * dx) ^ 2 := by linarith [hterm1, hterm2]
      have hmul := mul_le_mul_of_nonneg_left h12
        (show 0 ≤ bConstBI P params / run.β t by positivity)
      have heq_chi : (bConstBI P params / run.β t) *
          (2 * ((params.δ + q) * P.lamUp * run.β t * dx) ^ 2) =
          chiBI P params q * (run.β t * P.lamUp) * dx ^ 2 := by
        rw [bConstBI_def, chiBI_def, biVarpi_def, P.condNum_def]
        field_simp [hlam_pos.ne', hβ_pos.ne']
        ring
      have hLip_ge : run.β t * P.lamUp ≤ P.blockLip (run.β t) P.lastIdx := by
        rw [P.blockLip_lastIdx]; linarith
      have hchi_nn : 0 ≤ chiBI P params q := by
        rw [chiBI_def]; exact mul_nonneg (biVarpi_pos P hξ hσ).le (sq_nonneg _)
      exact (hmul.trans_eq heq_chi).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLip_ge hchi_nn) (sq_nonneg _))
    linarith [hw_c, hb_step, hchi_step]
  have hrel := relaxed_combination_norm_sq_le hσ (a := run.cBI t) (b := run.aBISucc (t - 1))
    (bPlus := run.aBISucc t) (by rw [run.first_order_rec_BI hp ht, add_comm])
  have hray : P.lamDown * ‖run.z (t + 1) - run.z t‖ ^ 2 ≤ ‖run.aBISucc t‖ ^ 2 := by
    rw [run.aBISucc_def]; exact P.lamDown_mul_norm_sq_le _
  have hz_to_a :
      (omegaConst params.ξ params.σ / (params.σ * run.β t)) * ‖run.z (t + 1) - run.z t‖ ^ 2 ≤
        (omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
          ((1 / params.σ) * ‖run.aBISucc t‖ ^ 2) := by
    have hdiv_ray : ‖run.z (t + 1) - run.z t‖ ^ 2 ≤ (1 / P.lamDown) * ‖run.aBISucc t‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlam_pos]; linarith
    calc (omegaConst params.ξ params.σ / (params.σ * run.β t)) * ‖run.z (t + 1) - run.z t‖ ^ 2
        ≤ (omegaConst params.ξ params.σ / (params.σ * run.β t)) *
            ((1 / P.lamDown) * ‖run.aBISucc t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv_ray (by positivity)
      _ = (omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
            ((1 / params.σ) * ‖run.aBISucc t‖ ^ 2) := by
          field_simp [hσ_pos.ne', hlam_pos.ne', hβ_pos.ne']
  have ha_step :
      (omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
          (sigma2 params.σ * (‖run.aBISucc (t - 1)‖ ^ 2 - ‖run.aBISucc t‖ ^ 2)) ≤
        aConstBI P params * (run.aSeqBI t - run.aSeqBI (t + 1)) := by
    rw [aConstBI_def, run.aSeqBI_def, run.aSeqBI_def, Nat.add_sub_cancel]
    have h1 : (1 / run.β (t + 1)) * ‖run.aBISucc t‖ ^ 2 ≤
        (1 / run.β t) * ‖run.aBISucc t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hinv_β (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ omegaConst params.ξ params.σ * sigma2 params.σ / P.lamDown by positivity)
    have hid :
        (omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
          (sigma2 params.σ * (‖run.aBISucc (t - 1)‖ ^ 2 - ‖run.aBISucc t‖ ^ 2)) =
        (omegaConst params.ξ params.σ * sigma2 params.σ / P.lamDown) *
          ((1 / run.β t) * ‖run.aBISucc (t - 1)‖ ^ 2 - (1 / run.β t) * ‖run.aBISucc t‖ ^ 2) := by
      field_simp [hlam_pos.ne', hβ_pos.ne']
    linarith
  have hrel_scaled := mul_le_mul_of_nonneg_left hrel
    (show 0 ≤ omegaConst params.ξ params.σ / (P.lamDown * run.β t) by positivity)
  have hrel_split :
      (omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
          (sigma1 params.σ * ‖run.cBI t‖ ^ 2 +
            sigma2 params.σ * (‖run.aBISucc (t - 1)‖ ^ 2 - ‖run.aBISucc t‖ ^ 2)) =
      (omegaConst params.ξ params.σ * sigma1 params.σ / (P.lamDown * run.β t)) *
          ‖run.cBI t‖ ^ 2 +
        (omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
          (sigma2 params.σ * (‖run.aBISucc (t - 1)‖ ^ 2 - ‖run.aBISucc t‖ ^ 2)) := by ring
  rw [run.thetaPlusBI_def, run.thetaPlusBI_def]
  linarith [hz_to_a, hrel_scaled, hrel_split, hc_weighted, ha_step]

/-- Lyapunov descent `stepEnergy (eps2BI P params q) t ≤ thetaBI t - thetaBI (t + 1) + uTail b t`
under the bijective recurrence for all `t ≥ 1` and `q ≥ qSharp P params`. -/
theorem lyapunov_descent_BI (hp : params.IsAdmissible) {q : ℝ} (hq : qSharp P params ≤ q)
    {t : ℕ} (ht : 1 ≤ t) :
    run.stepEnergy (eps2BI P params q) t ≤
      run.thetaBI t - run.thetaBI (t + 1) + run.uTail (bConstBI P params) t := by
  have hsuf := run.sufficient_decrease hp (eps2BI P params q) ht
  have hdual := run.dual_bound_BI hp hq ht
  rw [run.thetaBI_def, run.thetaBI_def]
  have hcancel : (1 / 2 - params.θ₂ + eps2BI P params q + chiBI P params q) *
      P.blockLip (run.β t) P.lastIdx *
      ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 = 0 := by
    rw [eps2BI_def]; ring
  linarith

/-- Bounding dual differences by primal differences for `t ≥ 1` under the surjective recurrence
formulation when `σ ∈ (0, 1)`, valid for any upper bound `q ≥ qSharp P params`. -/
theorem dual_bound_SU (hp : params.IsAdmissible) (hσ1 : params.σ < 1) {q : ℝ}
    (hq : qSharp P params ≤ q) {t : ℕ} (ht : 1 ≤ t) :
    (omegaConst params.ξ params.σ / (params.σ * run.β t)) * ‖run.z (t + 1) - run.z t‖ ^ 2 ≤
      run.thetaPlusSU t - run.thetaPlusSU (t + 1) +
        chiSU P params q * P.blockLip (run.β t) P.lastIdx *
          ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 +
        run.uTail (bConstSU P params) t := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, hδ, hσ, _⟩
  have hσ_pos : 0 < params.σ := hσ.1
  have hσ_01 : params.σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hσ_pos, hσ1⟩
  have hs1_eq : sigma1 params.σ = 1 / params.σ := sigma1_of_lt_one hσ_01
  have hs1_pos : 0 < sigma1 params.σ := sigma1_pos hσ
  have hs2_nn : 0 ≤ sigma2 params.σ := sigma2_nonneg hσ
  have hβ_pos : 0 < run.β t := run.β_pos hp t
  have hβ_le : run.β t ≤ run.β (t + 1) := by
    rw [run.β_def, run.β_def]
    exact (penaltySeq_le_mul_succ run.β₀_pos hξ hp_mem t).1
  have hinv_β : 1 / run.β (t + 1) ≤ 1 / run.β t := one_div_le_one_div_of_le hβ_pos hβ_le
  have hω_pos : 0 < omegaConst params.ξ params.σ := omegaConst_pos hξ hσ_pos
  have hlam_pos : 0 < P.lamDown := P.lamDown_pos
  have hlamUp_pos : 0 < P.lamUp := P.lamUp_pos
  have hb_pos : 0 < bConstSU P params := by rw [bConstSU_def]; positivity
  have hLn_nn : 0 ≤ P.L P.lastIdx := P.L_nonneg P.lastIdx
  have hq_nn : 0 ≤ q := (qSharp_nonneg P hp).trans hq
  set dx := ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖
  have hdx_nn : 0 ≤ dx := norm_nonneg _
  have hc_norm : ‖run.cSU t‖ ≤
      (1 / run.μ t) * dx +
        (run.μ (t - 1) / run.μ t - 1) * P.C_h +
        (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
          params.σ * ‖run.uLastSucc (t - 1)‖) := by
    have hrew : run.cSU t = (run.wLastSucc (t - 1) - run.wLastSucc t) +
        params.σ • run.uLastSucc (t - 1) := by rw [run.cSU_def]; abel
    rw [hrew]
    have htri := norm_add_le (run.wLastSucc (t - 1) - run.wLastSucc t)
      (params.σ • run.uLastSucc (t - 1))
    rw [norm_smul, Real.norm_of_nonneg hσ_pos.le] at htri
    have hw := run.norm_wLastSucc_sub_le hp ht
    linarith
  have hc_sq : ‖run.cSU t‖ ^ 2 ≤
      3 * ((1 / run.μ t) * dx) ^ 2 +
        3 * ((run.μ (t - 1) / run.μ t - 1) * P.C_h) ^ 2 +
        3 * (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
            params.σ * ‖run.uLastSucc (t - 1)‖) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hc_norm 2).trans (three_sq_le _ _ _)
  have hinv_μ : 1 / run.μ t = P.lamUp * params.δ * run.β t := by
    rw [run.μ_def, smoothingSeq_def, ← run.β_def, one_div_one_div]
  have hLn_le : P.L P.lastIdx ≤ params.δ * run.β t * P.lamUp := by
    rw [run.β_def]
    exact lip_le_delta_mul_penaltySeq hδ hlamUp_pos hξ.le hLn_nn run.β₀_ge (p := params.p) t
  have hu_le : ‖run.uLastSucc t‖ ≤ q * P.lamUp * run.β t * dx := by
    refine (run.norm_uLastSucc_le hp t).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hlamUp_pos.le) hβ_pos.le) hdx_nn
  have hu_sq : ‖run.uLastSucc t‖ ^ 2 ≤ (q * P.lamUp * run.β t * dx) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu_le 2
  have hb_term : (P.L P.lastIdx * dx + params.σ * ‖run.uLastSucc t‖) ^ 2 ≤
      ((params.δ + params.σ * q) * P.lamUp * run.β t * dx) ^ 2 := by
    have hsum : P.L P.lastIdx * dx + params.σ * ‖run.uLastSucc t‖ ≤
        (params.δ + params.σ * q) * P.lamUp * run.β t * dx := by
      have h1 := mul_le_mul_of_nonneg_right hLn_le hdx_nn
      have h2 := mul_le_mul_of_nonneg_left hu_le hσ_pos.le
      linarith
    exact pow_le_pow_left₀ (by positivity) hsum 2
  have hbSeq_next :
      (1 / run.β (t + 1)) * (P.L P.lastIdx * dx + params.σ * ‖run.uLastSucc t‖) ^ 2 =
        run.bSeqSU (t + 1) := by
    rw [run.bSeqSU_def, Nat.add_sub_cancel]
  have hc_weighted :
      (2 * omegaConst params.ξ params.σ * params.σ / (P.lamDown * run.β t)) *
          ‖run.uLastSucc t‖ ^ 2 +
        (2 * omegaConst params.ξ params.σ * sigma1 params.σ / (P.lamDown * run.β t)) *
          ‖run.cSU t‖ ^ 2 ≤
      chiSU P params q * P.blockLip (run.β t) P.lastIdx * dx ^ 2 +
        run.uTail (bConstSU P params) t +
        bConstSU P params * (run.bSeqSU t - run.bSeqSU (t + 1)) := by
    have hw_c :
        (2 * omegaConst params.ξ params.σ * sigma1 params.σ / (P.lamDown * run.β t)) *
            ‖run.cSU t‖ ^ 2 ≤
          (bConstSU P params / run.β t) * ((1 / run.μ t) * dx) ^ 2 +
            run.uTail (bConstSU P params) t + bConstSU P params * run.bSeqSU t := by
      have hfac := mul_le_mul_of_nonneg_left hc_sq
        (show 0 ≤ 2 * omegaConst params.ξ params.σ * sigma1 params.σ / (P.lamDown * run.β t) by
          positivity)
      rw [run.uTail_def, bConstSU_def, run.bSeqSU_def]
      refine hfac.trans_eq ?_
      field_simp [hlam_pos.ne', hβ_pos.ne']
      ring
    have hb_step : bConstSU P params * run.bSeqSU (t + 1) ≤
        (bConstSU P params / run.β t) *
          (P.L P.lastIdx * dx + params.σ * ‖run.uLastSucc t‖) ^ 2 := by
      rw [← hbSeq_next]
      have hle1 : (1 / run.β (t + 1)) * (P.L P.lastIdx * dx + params.σ * ‖run.uLastSucc t‖) ^ 2 ≤
          (1 / run.β t) * (P.L P.lastIdx * dx + params.σ * ‖run.uLastSucc t‖) ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_β (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hle1 hb_pos.le).trans_eq (by ring)
    have hchi_step :
        (2 * omegaConst params.ξ params.σ * params.σ / (P.lamDown * run.β t)) *
            ‖run.uLastSucc t‖ ^ 2 +
          (bConstSU P params / run.β t) *
            (((1 / run.μ t) * dx) ^ 2 +
              (P.L P.lastIdx * dx + params.σ * ‖run.uLastSucc t‖) ^ 2) ≤
        chiSU P params q * P.blockLip (run.β t) P.lastIdx * dx ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hu_sq
        (show 0 ≤ 2 * omegaConst params.ξ params.σ * params.σ / (P.lamDown * run.β t) by
          positivity)
      have h2 := mul_le_mul_of_nonneg_left hb_term
        (show 0 ≤ bConstSU P params / run.β t by positivity)
      have hsum_chi :
          (2 * omegaConst params.ξ params.σ * params.σ / (P.lamDown * run.β t)) *
              (q * P.lamUp * run.β t * dx) ^ 2 +
            (bConstSU P params / run.β t) * ((1 / run.μ t) * dx) ^ 2 +
            (bConstSU P params / run.β t) *
              ((params.δ + params.σ * q) * P.lamUp * run.β t * dx) ^ 2 =
          chiSU P params q * (run.β t * P.lamUp) * dx ^ 2 := by
        rw [hinv_μ, bConstSU_def, hs1_eq, chiSU_def, P.condNum_def]
        field_simp [hσ_pos.ne', hlam_pos.ne', hβ_pos.ne']
        ring
      have hLip_ge : run.β t * P.lamUp ≤ P.blockLip (run.β t) P.lastIdx := by
        rw [P.blockLip_lastIdx]; linarith
      have hchi_nn : 0 ≤ chiSU P params q := by
        rw [chiSU_def]
        have hκ_pos : 0 < P.condNum := lt_of_lt_of_le zero_lt_one P.one_le_condNum
        positivity
      exact (by linarith [h1, h2, hsum_chi] :
          (2 * omegaConst params.ξ params.σ * params.σ / (P.lamDown * run.β t)) *
              ‖run.uLastSucc t‖ ^ 2 +
            (bConstSU P params / run.β t) *
              (((1 / run.μ t) * dx) ^ 2 +
                (P.L P.lastIdx * dx + params.σ * ‖run.uLastSucc t‖) ^ 2) ≤
          chiSU P params q * (run.β t * P.lamUp) * dx ^ 2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLip_ge hchi_nn) (sq_nonneg _))
    linarith [hw_c, hb_step, hchi_step]
  have hrel := relaxed_combination_norm_sq_le hσ (a := run.cSU t) (b := run.aSUSucc (t - 1))
    (bPlus := run.aSUSucc t) (by rw [run.first_order_rec_SU hp ht, add_comm])
  have hray : P.lamDown * ‖run.z (t + 1) - run.z t‖ ^ 2 ≤
      2 * ‖run.aSUSucc t‖ ^ 2 + 2 * params.σ ^ 2 * ‖run.uLastSucc t‖ ^ 2 := by
    have h0 := P.lamDown_mul_norm_sq_le (run.z (t + 1) - run.z t)
    have hsub : matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1) - run.z t) =
        run.aSUSucc t - params.σ • run.uLastSucc t := by
      rw [run.aSUSucc_def, add_sub_cancel_right]
    have htwo := two_sq_le (run.aSUSucc t) (params.σ • run.uLastSucc t)
    rw [norm_smul, Real.norm_of_nonneg hσ_pos.le, mul_pow] at htwo
    rw [hsub] at h0
    linarith
  have hz_to_a :
      (omegaConst params.ξ params.σ / (params.σ * run.β t)) * ‖run.z (t + 1) - run.z t‖ ^ 2 ≤
        (2 * omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
            ((1 / params.σ) * ‖run.aSUSucc t‖ ^ 2) +
          (2 * omegaConst params.ξ params.σ * params.σ / (P.lamDown * run.β t)) *
            ‖run.uLastSucc t‖ ^ 2 := by
    have hdiv_ray : ‖run.z (t + 1) - run.z t‖ ^ 2 ≤
        (1 / P.lamDown) * (2 * ‖run.aSUSucc t‖ ^ 2 + 2 * params.σ ^ 2 * ‖run.uLastSucc t‖ ^ 2) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlam_pos]; linarith
    calc (omegaConst params.ξ params.σ / (params.σ * run.β t)) * ‖run.z (t + 1) - run.z t‖ ^ 2
        ≤ (omegaConst params.ξ params.σ / (params.σ * run.β t)) *
            ((1 / P.lamDown) *
              (2 * ‖run.aSUSucc t‖ ^ 2 + 2 * params.σ ^ 2 * ‖run.uLastSucc t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hdiv_ray (by positivity)
      _ = (2 * omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
              ((1 / params.σ) * ‖run.aSUSucc t‖ ^ 2) +
            (2 * omegaConst params.ξ params.σ * params.σ / (P.lamDown * run.β t)) *
              ‖run.uLastSucc t‖ ^ 2 := by
          field_simp [hσ_pos.ne', hlam_pos.ne', hβ_pos.ne']
  have ha_step :
      (2 * omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
          (sigma2 params.σ * (‖run.aSUSucc (t - 1)‖ ^ 2 - ‖run.aSUSucc t‖ ^ 2)) ≤
        aConstSU P params * (run.aSeqSU t - run.aSeqSU (t + 1)) := by
    rw [aConstSU_def, run.aSeqSU_def, run.aSeqSU_def, Nat.add_sub_cancel]
    have h1 : (1 / run.β (t + 1)) * ‖run.aSUSucc t‖ ^ 2 ≤
        (1 / run.β t) * ‖run.aSUSucc t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hinv_β (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 2 * omegaConst params.ξ params.σ * sigma2 params.σ / P.lamDown by positivity)
    have hid :
        (2 * omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
          (sigma2 params.σ * (‖run.aSUSucc (t - 1)‖ ^ 2 - ‖run.aSUSucc t‖ ^ 2)) =
        (2 * omegaConst params.ξ params.σ * sigma2 params.σ / P.lamDown) *
          ((1 / run.β t) * ‖run.aSUSucc (t - 1)‖ ^ 2 - (1 / run.β t) * ‖run.aSUSucc t‖ ^ 2) := by
      field_simp [hlam_pos.ne', hβ_pos.ne']
    linarith
  have hrel_scaled := mul_le_mul_of_nonneg_left hrel
    (show 0 ≤ 2 * omegaConst params.ξ params.σ / (P.lamDown * run.β t) by positivity)
  have hrel_split :
      (2 * omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
          (sigma1 params.σ * ‖run.cSU t‖ ^ 2 +
            sigma2 params.σ * (‖run.aSUSucc (t - 1)‖ ^ 2 - ‖run.aSUSucc t‖ ^ 2)) =
      (2 * omegaConst params.ξ params.σ * sigma1 params.σ / (P.lamDown * run.β t)) *
          ‖run.cSU t‖ ^ 2 +
        (2 * omegaConst params.ξ params.σ / (P.lamDown * run.β t)) *
          (sigma2 params.σ * (‖run.aSUSucc (t - 1)‖ ^ 2 - ‖run.aSUSucc t‖ ^ 2)) := by ring
  rw [run.thetaPlusSU_def, run.thetaPlusSU_def]
  linarith [hz_to_a, hrel_scaled, hrel_split, hc_weighted, ha_step]

/-- Lyapunov descent `stepEnergy (eps2SU P params q) t ≤ thetaSU t - thetaSU (t + 1) + uTail b t`
under the surjective recurrence for all `t ≥ 1`, `σ < 1`, and `q ≥ qSharp P params`. -/
theorem lyapunov_descent_SU_gen (hp : params.IsAdmissible) (hσ1 : params.σ < 1) {q : ℝ}
    (hq : qSharp P params ≤ q) {t : ℕ} (ht : 1 ≤ t) :
    run.stepEnergy (eps2SU P params q) t ≤
      run.thetaSU t - run.thetaSU (t + 1) + run.uTail (bConstSU P params) t := by
  have hsuf := run.sufficient_decrease hp (eps2SU P params q) ht
  have hdual := run.dual_bound_SU hp hσ1 hq ht
  rw [run.thetaSU_def, run.thetaSU_def]
  have hcancel : (1 / 2 - params.θ₂ + eps2SU P params q + chiSU P params q) *
      P.blockLip (run.β t) P.lastIdx *
      ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 = 0 := by
    rw [eps2SU_def]; ring
  linarith

end IpdsAdmmRun

/-- Under `ConditionBI P` and `choiceBIPow P p ξ δ σ`, `0 < eps1` and `0 < eps2BI` with `qPaper`,
and whenever `1 - θ₂ ≤ qPaper` (so `qSharp = qPaper`), `0 < eps2BI` holds with `qSharp` as well. -/
theorem lyapunov_params_BIPow {P : Problem} (hBI : ConditionBI P) (p : ℝ) {ξ δ σ : ℝ}
    (hξ : 0 < ξ) (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2) :
    0 < eps1 (choiceBIPow P p ξ δ σ) ∧
      0 < eps2BI P (choiceBIPow P p ξ δ σ) (qPaper P (choiceBIPow P p ξ δ σ)) ∧
      (1 - (choiceBIPow P p ξ δ σ).θ₂ ≤ qPaper P (choiceBIPow P p ξ δ σ) →
        0 < eps2BI P (choiceBIPow P p ξ δ σ) (qSharp P (choiceBIPow P p ξ δ σ))) := by
  have hσ_ioo : σ ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_of_lt_of_le zero_lt_one hσ.1, hσ.2⟩
  have hϱ : 0 < biVarpi P ξ σ := biVarpi_pos P hξ hσ_ioo
  have heps1 : 0 < eps1 (choiceBIPow P p ξ δ σ) := by rw [eps1_def, choiceBIPow_θ₁]; norm_num
  have hlam_ratio : P.lamDownPrime / P.lamUp = 1 / P.condNum := by
    rw [← hBI.lamDown_eq_lamDownPrime, P.condNum_def, one_div_div]
  have heps2_paper : 0 < eps2BI P (choiceBIPow P p ξ δ σ) (qPaper P (choiceBIPow P p ξ δ σ)) := by
    have hquad := biQuadObj_biThetaBar_ge hBI.condNum_mem_Ico hδ hϱ
    have heq : eps2BI P (choiceBIPow P p ξ δ σ) (qPaper P (choiceBIPow P p ξ δ σ)) =
        biQuadObj P.condNum δ (biVarpi P ξ σ) (biThetaBar P.condNum δ (biVarpi P ξ σ)) := by
      rw [eps2BI_def, chiBI_def, qPaper_def, hlam_ratio, biQuadObj_def]
      simp only [choiceBIPow_ξ, choiceBIPow_δ, choiceBIPow_σ, choiceBIPow_θ₂]
      ring
    rw [heq]
    exact lt_of_lt_of_le (by positivity) hquad
  refine ⟨heps1, heps2_paper, fun hle ↦ ?_⟩
  rwa [qSharp_eq_qPaper_of_le P hle]

/-- Under `ConditionBI P` and `choiceBI P ξ δ σ`, `0 < eps1` and `0 < eps2BI` with `qPaper`, and
whenever `1 - θ₂ ≤ qPaper` (so `qSharp = qPaper`), `0 < eps2BI` holds with `qSharp` as well. -/
theorem lyapunov_params_BI {P : Problem} (hBI : ConditionBI P) {ξ δ σ : ℝ}
    (hξ : 0 < ξ) (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2) :
    0 < eps1 (choiceBI P ξ δ σ) ∧
      0 < eps2BI P (choiceBI P ξ δ σ) (qPaper P (choiceBI P ξ δ σ)) ∧
      (1 - (choiceBI P ξ δ σ).θ₂ ≤ qPaper P (choiceBI P ξ δ σ) →
        0 < eps2BI P (choiceBI P ξ δ σ) (qSharp P (choiceBI P ξ δ σ))) := by
  rw [choiceBI_eq_choiceBIPow]
  exact lyapunov_params_BIPow hBI (1 / 3) hξ hδ hσ

/-- Explicit nonempty parameter regime on conformal bijective last blocks (`P.condNum = 1`) for
`choiceBIPow P p ξ δ σ` at arbitrary exponent `p`. -/
theorem choiceBIPow_eps_pos_of_condNum_eq_one {P : Problem} (hBI : ConditionBI P)
    (hκ1 : P.condNum = 1) (p : ℝ) {ξ δ σ : ℝ} (hξ : 0 < ξ) (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / (6 * biVarpi P ξ σ)) :
    δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)) ∧
      1 - (choiceBIPow P p ξ δ σ).θ₂ ≤ qPaper P (choiceBIPow P p ξ δ σ) ∧
      0 < eps2BI P (choiceBIPow P p ξ δ σ) (qSharp P (choiceBIPow P p ξ δ σ)) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ.1
  have hω_gt_1 : 1 < omegaConst ξ σ := by
    rw [omegaConst_def]
    have : 0 < ξ / (2 * σ) + σ * ξ := by positivity
    linarith
  have hs1_ge_1 : 1 ≤ sigma1 σ := by
    rw [sigma1_def, abs_of_nonpos (by linarith [hσ.1])]
    have hsub : 1 - -(1 - σ) = 2 - σ := by ring
    rw [hsub]
    have hden_pos : 0 < 2 - σ := by linarith [hσ.2]
    have hden_le : (2 - σ) ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
    rw [one_le_div (pow_pos hden_pos 2)]
    linarith [hσ.1]
  have hϱ_gt_6 : 6 < biVarpi P ξ σ := by
    rw [biVarpi_def, hκ1, mul_one]
    nlinarith
  have hϱ_pos : 0 < biVarpi P ξ σ := by linarith
  have hδ_lt_third : δ < 1 / 3 := by
    have hinv : 1 / (6 * biVarpi P ξ σ) < 1 / 36 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)) := by
    refine ⟨hδ_pos, ?_⟩
    rw [hκ1]; linarith
  have hlam_ratio : P.lamDownPrime / P.lamUp = 1 := by
    rw [← hBI.lamDown_eq_lamDownPrime]
    have hκ_eq : P.lamUp / P.lamDown = 1 := P.condNum_def.symm.trans hκ1
    have hlam_eq : P.lamUp = P.lamDown := (div_eq_one_iff_eq P.lamDown_pos.ne').mp hκ_eq
    rw [hlam_eq, div_self P.lamDown_pos.ne']
  have hle_q : 1 - (choiceBIPow P p ξ δ σ).θ₂ ≤ qPaper P (choiceBIPow P p ξ δ σ) := by
    rw [qPaper_def, hlam_ratio, choiceBIPow_θ₂, choiceBIPow_δ, biThetaBar_def, hκ1]
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hden_pos : 0 < 2 * biVarpi P ξ σ * (1 + δ) ^ 2 := by positivity
    have h1 : (1 + δ) * (3 + δ) ≤ 6 := by nlinarith
    have h2 : δ * (1 + δ) * (3 + δ) ≤ 6 * δ := by nlinarith
    have h3 : 6 * δ ≤ 1 / biVarpi P ξ σ := by
      have := mul_le_mul_of_nonneg_left hδ_le (by norm_num : (0 : ℝ) ≤ 6)
      calc 6 * δ ≤ 6 * (1 / (6 * biVarpi P ξ σ)) := this
        _ = 1 / biVarpi P ξ σ := by field_simp [hϱ_pos.ne']
    have h4 : 1 / biVarpi P ξ σ ≤ (2 + δ) / (2 * biVarpi P ξ σ) := by
      rw [div_le_div_iff₀ hϱ_pos (by positivity)]
      nlinarith
    have hgoal : δ * (1 + δ) * (3 + δ) ≤ (2 + δ) / (2 * biVarpi P ξ σ) := by linarith
    have hmul : δ * (3 + δ) / (1 + δ) ≤ (2 + δ) / (2 * biVarpi P ξ σ * (1 + δ) ^ 2) := by
      rw [div_le_div_iff₀ h1δ_pos hden_pos]
      have hgoal' := mul_le_mul_of_nonneg_right hgoal (by positivity : 0 ≤ 2 * biVarpi P ξ σ)
      have hrhs_c : (2 + δ) / (2 * biVarpi P ξ σ) * (2 * biVarpi P ξ σ) = 2 + δ :=
        div_mul_cancel₀ _ (by positivity)
      rw [hrhs_c] at hgoal'
      nlinarith
    have hident :
        ((1 / (2 * biVarpi P ξ σ * (1 + δ) ^ 2) + (1 / 1 - δ) / (1 + δ)) * (1 + δ) - 1) -
          (1 - (1 / (2 * biVarpi P ξ σ * (1 + δ) ^ 2) + (1 / 1 - δ) / (1 + δ))) =
        (2 + δ) / (2 * biVarpi P ξ σ * (1 + δ) ^ 2) - δ * (3 + δ) / (1 + δ) := by
      field_simp [h1δ_pos.ne', hϱ_pos.ne']
      ring
    linarith
  exact ⟨hδ_mem, hle_q, (lyapunov_params_BIPow hBI p hξ hδ_mem hσ).2.2 hle_q⟩

/-- Explicit nonempty parameter regime on conformal bijective last blocks (`P.condNum = 1`, e.g.
orthogonal or signed-identity `A_n`): for every `ξ > 0`, `σ ∈ [1, 2)`, and
`δ ∈ (0, 1 / (6 * biVarpi P ξ σ)]`, `choiceBI P ξ δ σ` satisfies both the paper's `δ` bound and
`1 - θ₂ ≤ qPaper`, hence `0 < eps2BI P (choiceBI P ξ δ σ) (qSharp P (choiceBI P ξ δ σ))`. -/
theorem choiceBI_eps_pos_of_condNum_eq_one {P : Problem} (hBI : ConditionBI P)
    (hκ1 : P.condNum = 1) {ξ δ σ : ℝ} (hξ : 0 < ξ) (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / (6 * biVarpi P ξ σ)) :
    δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)) ∧
      1 - (choiceBI P ξ δ σ).θ₂ ≤ qPaper P (choiceBI P ξ δ σ) ∧
      0 < eps2BI P (choiceBI P ξ δ σ) (qSharp P (choiceBI P ξ δ σ)) := by
  rw [choiceBI_eq_choiceBIPow]
  exact choiceBIPow_eps_pos_of_condNum_eq_one hBI hκ1 (1 / 3) hξ hσ hδ_pos hδ_le

/-- Unconditional positivity `0 < eps1 (choiceSUPow P p)` and
`1 / 50 < eps2SU P (choiceSUPow P p) (qSU (choiceSUPow P p))` under `choiceSUPow P p`. -/
theorem choiceSUPow_eps_pos (P : Problem) (p : ℝ) :
    0 < eps1 (choiceSUPow P p) ∧
      (1 / 50 : ℝ) < eps2SU P (choiceSUPow P p) (qSU (choiceSUPow P p)) ∧
      0 < eps2SU P (choiceSUPow P p) (qSU (choiceSUPow P p)) := by
  have heps1 : 0 < eps1 (choiceSUPow P p) := by rw [eps1_def, choiceSUPow_θ₁]; norm_num
  have hκ1 : 1 ≤ P.condNum := P.one_le_condNum
  have hκ_pos : 0 < P.condNum := lt_of_lt_of_le zero_lt_one hκ1
  set c : ℝ := (1 / 100 : ℝ) / P.condNum
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le : c ≤ 1 / 100 := by
    dsimp only [c]
    exact (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hκ1).trans_eq (by norm_num)
  have hω_le : omegaConst c c ≤ 2 := by
    have hdiv : c / (2 * c) = 1 / 2 := by field_simp [hc_pos.ne']
    rw [omegaConst_def, hdiv]
    nlinarith
  have hq_eq : qSU (choiceSUPow P p) = (3 / 2 : ℝ) * (1 + c) := by
    rw [qSU_def, choiceSUPow_θ₂, choiceSUPow_δ]
  have hq_nn : 0 ≤ qSU (choiceSUPow P p) := by rw [hq_eq]; positivity
  have hq_le : qSU (choiceSUPow P p) ≤ 303 / 200 := by rw [hq_eq]; linarith
  have hchi_le : chiSU P (choiceSUPow P p) (qSU (choiceSUPow P p)) < 98 / 100 := by
    have hchi_id : chiSU P (choiceSUPow P p) (qSU (choiceSUPow P p)) =
        (2 / 100 : ℝ) * omegaConst c c *
          (qSU (choiceSUPow P p) ^ 2 + 3 + 3 * (1 + qSU (choiceSUPow P p)) ^ 2) := by
      rw [chiSU_def, choiceSUPow_ξ, choiceSUPow_δ, choiceSUPow_σ]
      change (2 * omegaConst c c * P.condNum / ((1 / 100 : ℝ) / P.condNum)) *
          (((1 / 100 : ℝ) / P.condNum) ^ 2 * qSU (choiceSUPow P p) ^ 2 +
            3 * ((1 / 100 : ℝ) / P.condNum) ^ 2 +
            3 * ((1 / 100 : ℝ) / P.condNum +
              ((1 / 100 : ℝ) / P.condNum) * qSU (choiceSUPow P p)) ^ 2) =
        (2 / 100 : ℝ) * omegaConst c c *
          (qSU (choiceSUPow P p) ^ 2 + 3 + 3 * (1 + qSU (choiceSUPow P p)) ^ 2)
      field_simp [hκ_pos.ne']
    rw [hchi_id]
    have hω_pos : 0 < omegaConst c c := omegaConst_pos hc_pos hc_pos
    have h1 : (2 / 100 : ℝ) * omegaConst c c ≤ 4 / 100 := by linarith
    have h2 : qSU (choiceSUPow P p) ^ 2 + 3 + 3 * (1 + qSU (choiceSUPow P p)) ^ 2 ≤
        (303 / 200 : ℝ) ^ 2 + 3 + 3 * (1 + 303 / 200 : ℝ) ^ 2 := by nlinarith
    have hprod : (2 / 100 : ℝ) * omegaConst c c *
          (qSU (choiceSUPow P p) ^ 2 + 3 + 3 * (1 + qSU (choiceSUPow P p)) ^ 2) ≤
        (4 / 100 : ℝ) * ((303 / 200 : ℝ) ^ 2 + 3 + 3 * (1 + 303 / 200 : ℝ) ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by norm_num)
    have hnum : (4 / 100 : ℝ) * ((303 / 200 : ℝ) ^ 2 + 3 + 3 * (1 + 303 / 200 : ℝ) ^ 2) <
        98 / 100 := by norm_num
    linarith
  have heps2_gt : (1 / 50 : ℝ) < eps2SU P (choiceSUPow P p) (qSU (choiceSUPow P p)) := by
    rw [eps2SU_def, choiceSUPow_θ₂]; linarith
  exact ⟨heps1, heps2_gt, by linarith⟩

/-- Unconditional positivity `0 < eps1 (choiceSU P)` and
`1 / 50 < eps2SU P (choiceSU P) (qSU (choiceSU P))` under the surjective step-size schedule
`choiceSU P`. -/
theorem choiceSU_eps_pos (P : Problem) :
    0 < eps1 (choiceSU P) ∧
      (1 / 50 : ℝ) < eps2SU P (choiceSU P) (qSU (choiceSU P)) ∧
      0 < eps2SU P (choiceSU P) (qSU (choiceSU P)) := by
  rw [choiceSU_eq_choiceSUPow]
  exact choiceSUPow_eps_pos P (1 / 3)

/-- Lyapunov descent under `ConditionSU` (`choiceSUPow P p`) for any `p ∈ (0, 1)` and `t ≥ 1`. -/
theorem IpdsAdmmRun.lyapunov_descent_SUPow {P : Problem} {p : ℝ}
    (hp_mem : p ∈ Set.Ioo (0 : ℝ) 1) (run : IpdsAdmmRun P (choiceSUPow P p))
    {t : ℕ} (ht : 1 ≤ t) :
    run.stepEnergy (eps2SU P (choiceSUPow P p) (qSU (choiceSUPow P p))) t ≤
      run.thetaSU t - run.thetaSU (t + 1) + run.uTail (bConstSU P (choiceSUPow P p)) t := by
  have hp := choiceSUPow_isAdmissible P hp_mem
  have hσ1 : (choiceSUPow P p).σ < 1 := by
    rw [choiceSUPow_σ]
    calc (1 / 100 : ℝ) / P.condNum ≤ (1 / 100 : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by norm_num) zero_lt_one P.one_le_condNum
      _ < 1 := by norm_num
  have hq : qSharp P (choiceSUPow P p) ≤ qSU (choiceSUPow P p) :=
    qSharp_le_qSU_of_one_le P hp (by rw [choiceSUPow_θ₂]; norm_num)
  exact run.lyapunov_descent_SU_gen hp hσ1 hq ht

/-- Unconditional Lyapunov descent under `ConditionSU` (`choiceSU P`) for all `t ≥ 1`. -/
theorem IpdsAdmmRun.lyapunov_descent_SU {P : Problem} (run : IpdsAdmmRun P (choiceSU P))
    {t : ℕ} (ht : 1 ≤ t) :
    run.stepEnergy (eps2SU P (choiceSU P) (qSU (choiceSU P))) t ≤
      run.thetaSU t - run.thetaSU (t + 1) + run.uTail (bConstSU P (choiceSU P)) t := by
  have hp := choiceSU_isAdmissible P
  have hσ1 : (choiceSU P).σ < 1 := by
    rw [choiceSU_σ]
    calc (1 / 100 : ℝ) / P.condNum ≤ (1 / 100 : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by norm_num) zero_lt_one P.one_le_condNum
      _ < 1 := by norm_num
  have hq : qSharp P (choiceSU P) ≤ qSU (choiceSU P) :=
    qSharp_le_qSU_of_one_le P hp (by rw [choiceSU_θ₂]; norm_num)
  exact run.lyapunov_descent_SU_gen hp hσ1 hq ht

/-- Telescoping Lyapunov potential shared by `ConditionBI` and `ConditionSU`. -/
structure LyapunovPotential (P : Problem) (params : StepRule) (run : IpdsAdmmRun P params) where
  /-- Primal-history weight `b ≥ 0` scaling `uTail b t`. -/
  b : ℝ
  /-- Last-block step-energy coefficient `ε₂ > 0`. -/
  ε₂ : ℝ
  /-- Potential sequence `Θ : ℕ → ℝ`. -/
  Θ : ℕ → ℝ
  /-- Nonnegativity `0 ≤ b`. -/
  b_nonneg : 0 ≤ b
  /-- Positivity `0 < eps1 params`. -/
  eps1_pos : 0 < eps1 params
  /-- Positivity `0 < ε₂`. -/
  eps2_pos : 0 < ε₂
  /-- Lower bound `thetaLag t ≤ Θ t` for all `t ≥ 1`. -/
  thetaLag_le : ∀ t ≥ 1, run.thetaLag t ≤ Θ t
  /-- Telescoping Lyapunov descent inequality for all `t ≥ 1`. -/
  descent : ∀ t ≥ 1, run.stepEnergy ε₂ t + Θ (t + 1) - Θ t ≤ run.uTail b t

/-- Canonical `LyapunovPotential` induced by `thetaBI` whenever `0 < eps1 params` and
`0 < eps2BI P params q` (`q ≥ qSharp P params`). -/
noncomputable def IpdsAdmmRun.lyapunovPotential_BI {P : Problem} {params : StepRule}
    (run : IpdsAdmmRun P params) (hp : params.IsAdmissible) {q : ℝ} (hq : qSharp P params ≤ q)
    (heps1 : 0 < eps1 params) (heps2 : 0 < eps2BI P params q) :
    LyapunovPotential P params run where
  b := bConstBI P params
  ε₂ := eps2BI P params q
  Θ := run.thetaBI
  b_nonneg := by
    rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, hσ, _⟩
    rw [bConstBI_def]
    have := omegaConst_pos hξ hσ.1
    have := sigma1_pos hσ
    have := P.lamDown_pos
    positivity
  eps1_pos := heps1
  eps2_pos := heps2
  thetaLag_le := fun t _ ↦ by
    rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, hσ, _⟩
    rw [run.thetaBI_def, run.thetaPlusBI_def, aConstBI_def, bConstBI_def,
      run.aSeqBI_def, run.bSeqBI_def]
    have := omegaConst_pos hξ hσ.1
    have := sigma1_pos hσ
    have := sigma2_nonneg hσ
    have := P.lamDown_pos
    have := run.β_pos hp t
    have hnn : 0 ≤ (omegaConst params.ξ params.σ * sigma2 params.σ / P.lamDown) *
        ((1 / run.β t) * ‖run.aBISucc (t - 1)‖ ^ 2) +
        (3 * omegaConst params.ξ params.σ * sigma1 params.σ / P.lamDown) *
          ((1 / run.β t) *
            (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
              ‖run.uLastSucc (t - 1)‖) ^ 2) := by positivity
    linarith
  descent := fun t ht ↦ by linarith [run.lyapunov_descent_BI hp hq ht]

/-- Canonical `LyapunovPotential` induced by `choiceSUPow P p` for any `p ∈ (0, 1)`. -/
noncomputable def IpdsAdmmRun.lyapunovPotential_choiceSUPow {P : Problem} {p : ℝ}
    (hp_mem : p ∈ Set.Ioo (0 : ℝ) 1) (run : IpdsAdmmRun P (choiceSUPow P p)) :
    LyapunovPotential P (choiceSUPow P p) run where
  b := bConstSU P (choiceSUPow P p)
  ε₂ := eps2SU P (choiceSUPow P p) (qSU (choiceSUPow P p))
  Θ := run.thetaSU
  b_nonneg := by
    have hp := choiceSUPow_isAdmissible P hp_mem
    rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, hσ, _⟩
    rw [bConstSU_def]
    have := omegaConst_pos hξ hσ.1
    have := sigma1_pos hσ
    have := P.lamDown_pos
    positivity
  eps1_pos := (choiceSUPow_eps_pos P p).1
  eps2_pos := (choiceSUPow_eps_pos P p).2.2
  thetaLag_le := fun t _ ↦ by
    have hp := choiceSUPow_isAdmissible P hp_mem
    rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, hσ, _⟩
    rw [run.thetaSU_def, run.thetaPlusSU_def, aConstSU_def, bConstSU_def,
      run.aSeqSU_def, run.bSeqSU_def]
    have := omegaConst_pos hξ hσ.1
    have := sigma1_pos hσ
    have := sigma2_nonneg hσ
    have := P.lamDown_pos
    have := run.β_pos hp t
    have hnn : 0 ≤ (2 * omegaConst (choiceSUPow P p).ξ (choiceSUPow P p).σ *
          sigma2 (choiceSUPow P p).σ / P.lamDown) * ((1 / run.β t) * ‖run.aSUSucc (t - 1)‖ ^ 2) +
        (6 * omegaConst (choiceSUPow P p).ξ (choiceSUPow P p).σ *
          sigma1 (choiceSUPow P p).σ / P.lamDown) *
          ((1 / run.β t) *
            (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
              (choiceSUPow P p).σ * ‖run.uLastSucc (t - 1)‖) ^ 2) := by positivity
    linarith
  descent := fun t ht ↦ by linarith [run.lyapunov_descent_SUPow hp_mem ht]

/-- Canonical `LyapunovPotential` induced by `choiceSU P` on any `Problem`. -/
noncomputable def IpdsAdmmRun.lyapunovPotential_choiceSU {P : Problem}
    (run : IpdsAdmmRun P (choiceSU P)) :
    LyapunovPotential P (choiceSU P) run where
  b := bConstSU P (choiceSU P)
  ε₂ := eps2SU P (choiceSU P) (qSU (choiceSU P))
  Θ := run.thetaSU
  b_nonneg := by
    have hp := choiceSU_isAdmissible P
    rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, hσ, _⟩
    rw [bConstSU_def]
    have := omegaConst_pos hξ hσ.1
    have := sigma1_pos hσ
    have := P.lamDown_pos
    positivity
  eps1_pos := (choiceSU_eps_pos P).1
  eps2_pos := (choiceSU_eps_pos P).2.2
  thetaLag_le := fun t _ ↦ by
    have hp := choiceSU_isAdmissible P
    rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, hσ, _⟩
    rw [run.thetaSU_def, run.thetaPlusSU_def, aConstSU_def, bConstSU_def,
      run.aSeqSU_def, run.bSeqSU_def]
    have := omegaConst_pos hξ hσ.1
    have := sigma1_pos hσ
    have := sigma2_nonneg hσ
    have := P.lamDown_pos
    have := run.β_pos hp t
    have hnn : 0 ≤ (2 * omegaConst (choiceSU P).ξ (choiceSU P).σ * sigma2 (choiceSU P).σ /
          P.lamDown) * ((1 / run.β t) * ‖run.aSUSucc (t - 1)‖ ^ 2) +
        (6 * omegaConst (choiceSU P).ξ (choiceSU P).σ * sigma1 (choiceSU P).σ / P.lamDown) *
          ((1 / run.β t) *
            (P.L P.lastIdx * ‖(run.x t).ofLp P.lastIdx - (run.x (t - 1)).ofLp P.lastIdx‖ +
              (choiceSU P).σ * ‖run.uLastSucc (t - 1)‖) ^ 2) := by positivity
    linarith
  descent := fun t ht ↦ by linarith [run.lyapunov_descent_SU ht]

end Papers.arxiv_2405_03233

end
