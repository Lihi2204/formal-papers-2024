module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan He, Charalambos D. Charalambous,
   Photios A. Stavrou, "A New Finite-Horizon Dynamic Programming Analysis of Nonanticipative
   Rate-Distortion Function for Markov Sources", arXiv:2411.11698 (v1),
   https://arxiv.org/abs/2411.11698. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11698.Defs
public import PaperLib.InformationTheory.RateDistortion.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stagewise Lagrangian Dual, Bayes Belief Recursion, and Cost-to-Go

Formalization of the stagewise Lagrangian cost-to-go functional (`\eqref{DP-time-n}`,
`\eqref{DP-time-t}`), belief-state Bayes filter recursion (`main.tex:352-355`), and single-stage
backward DP cost-to-go operator from Section III of `arXiv:2411.11698v1`.

## Main declarations

- `Papers.arxiv_2411_11698.stageLagrangian`,
  `Papers.arxiv_2411_11698.stageLagrangian_def`,
  `Papers.arxiv_2411_11698.stageLagrangian_le_of_feasible`: stagewise Lagrangian cost-to-go
  functional and weak-duality inequality (`\eqref{DP-time-n}`, `\eqref{DP-time-t}`).
- `Papers.arxiv_2411_11698.beliefBayesUpdate`,
  `Papers.arxiv_2411_11698.beliefBayesUpdate_mul_channelOutputPMF`,
  `Papers.arxiv_2411_11698.marginalStageJointPMF`,
  `Papers.arxiv_2411_11698.marginalBayesUpdate`,
  `Papers.arxiv_2411_11698.marginalBayesUpdate_mul_outputProb`,
  `Papers.arxiv_2411_11698.unweightedBayesUpdate`,
  `Papers.arxiv_2411_11698.marginalBayesUpdate_uniform_eq_unweighted`,
  `Papers.arxiv_2411_11698.unweightedBayesUpdate_ne_marginalBayesUpdate`,
  `Papers.arxiv_2411_11698.dpCostToGo`, `Papers.arxiv_2411_11698.dpCostToGo_def`:
  posterior belief-state Bayes recursion (both fixed-history and `pYPrev`-weighted marginal
  updates), literal unweighted formula from `main.tex:354`, and single-stage backward DP
  operator.

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\eqref{DP-time-n}`, `\eqref{DP-time-t}`, lines 352–355: `stageLagrangian`,
  `stageLagrangian_le_of_feasible`, `beliefBayesUpdate`, `beliefBayesUpdate_mul_channelOutputPMF`,
  `marginalStageJointPMF`, `marginalBayesUpdate`, `marginalBayesUpdate_mul_outputProb`,
  `unweightedBayesUpdate`, `marginalBayesUpdate_uniform_eq_unweighted`,
  `unweightedBayesUpdate_ne_marginalBayesUpdate`, `dpCostToGo`.

## Formalization notes

See `Papers/arxiv_2411_11698/README.md` (`## Formalization Notes`, `main.tex:352-355`): the
displayed Bayes recursion for $P_{t+1}^o(x_t \mid y_t) = P_t(x_t, y_t)/P_t(y_t)$ omits the prior
marginal weight $P_t(y_{t-1})$ inside both sums over $y_{t-1}$ (`unweightedBayesUpdate`). This
matches the exact posterior `marginalBayesUpdate` when $P_t(y_{t-1})$ is uniform
(`marginalBayesUpdate_uniform_eq_unweighted`) and differs strictly on general non-uniform priors
(`unweightedBayesUpdate_ne_marginalBayesUpdate`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_11698

/-! ### 1. Stagewise Lagrangian Dual, Bayes Belief Recursion, and Backward DP -/

section LagrangianAndDP

/-- Stagewise Lagrangian cost-to-go functional
$\mathbb{E}^{P_{t+1}^o}\{\log(W/q) - s_{t+1}\rho_{t+1} + R_{t+2} \mid Y_t = y_t\} + s_{t+1} D_{t+1}$
appearing in `\eqref{DP-time-n}` and `\eqref{DP-time-t}`. -/
def stageLagrangian {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) : ℝ :=
  beliefCondMutualInfo src t belief W -
    s * (beliefCondDistortion src ρ t belief W - D_stage) +
    ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
      (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
        costToGoNext yNext

/-- Definitional unfolding of `stageLagrangian`. -/
lemma stageLagrangian_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    stageLagrangian src ρ t belief s D_stage costToGoNext W =
      beliefCondMutualInfo src t belief W -
        s * (beliefCondDistortion src ρ t belief W - D_stage) +
        ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
          (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
            costToGoNext yNext := rfl

/-- Weak duality bound: for any Lagrange multiplier $s \le 0$ and any test channel $W$ satisfying
$\mathbb{E}\{\rho_{t+1}(X_{t+1}, Y_{t+1}) \mid Y_t = y_t\} \le D_{t+1}$, the stagewise Lagrangian
lower-bounds the mutual-information plus cost-to-go objective. -/
theorem stageLagrangian_le_of_feasible {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) {s D_stage : ℝ} (hs : s ≤ 0)
    (costToGoNext : Y t.succ → ℝ)
    {W : DiscreteChannel (X t.succ) (Y t.succ)}
    (hfeas : beliefCondDistortion src ρ t belief W ≤ D_stage) :
    stageLagrangian src ρ t belief s D_stage costToGoNext W ≤
      beliefCondMutualInfo src t belief W +
        ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
          (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
            costToGoNext yNext := by
  rw [stageLagrangian]
  have hpen : s * (beliefCondDistortion src ρ t belief W - D_stage) ≥ 0 :=
    mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr hfeas)
  linarith

/-- Posterior belief-state Bayes recursion
$P_{t+2}^o(x_{t+1} \mid y_{t+1}) = \frac{P_{t+1}^{\mathrm{M}o}(x_{t+1} \mid y_t)
W(y_{t+1} \mid x_{t+1})}{\sum_{x'_{t+1}} P_{t+1}^{\mathrm{M}o}(x'_{t+1} \mid y_t)
W(y_{t+1} \mid x'_{t+1})}$ (`\eqref{DP-time-t}`), falling back to uniform on zero-probability
observations. -/
def beliefBayesUpdate {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Nonempty (X t.succ)]
    (belief : PMF (X t.castSucc))
    (W : DiscreteChannel (X t.succ) (Y t.succ)) (yNext : Y t.succ) : PMF (X t.succ) :=
  let pIn := beliefPredictedInput src t belief
  let py : ℝ≥0∞ := channelOutputPMF pIn W yNext
  if hpy : py = 0 then
    PMF.uniformFintype (X t.succ)
  else
    PMF.ofFintype (fun xNext ↦ pIn xNext * W xNext yNext / py) (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← channelOutputPMF_apply_fintype, ← div_eq_mul_inv]
      exact ENNReal.div_self hpy ((channelOutputPMF pIn W).apply_ne_top yNext))

/-- Definitional unfolding of `beliefBayesUpdate`. -/
lemma beliefBayesUpdate_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Nonempty (X t.succ)]
    (belief : PMF (X t.castSucc))
    (W : DiscreteChannel (X t.succ) (Y t.succ)) (yNext : Y t.succ) :
    beliefBayesUpdate src t belief W yNext =
      if hpy : channelOutputPMF (beliefPredictedInput src t belief) W yNext = 0 then
        PMF.uniformFintype (X t.succ)
      else
        PMF.ofFintype
          (fun xNext ↦ beliefPredictedInput src t belief xNext * W xNext yNext /
            channelOutputPMF (beliefPredictedInput src t belief) W yNext)
          (by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
            rw [← channelOutputPMF_apply_fintype, ← div_eq_mul_inv]
            exact ENNReal.div_self hpy
              ((channelOutputPMF (beliefPredictedInput src t belief) W).apply_ne_top yNext)) :=
  rfl

/-- Bayes product identity for `beliefBayesUpdate`:
$P_{t+1}^o(x_{t+1} \mid y_{t+1}) P_{t+1}(y_{t+1} \mid y_t) =
P_{t+1}^{\mathrm{M}o}(x_{t+1} \mid y_t) W(y_{t+1} \mid x_{t+1})$. -/
theorem beliefBayesUpdate_mul_channelOutputPMF {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Nonempty (X t.succ)]
    (belief : PMF (X t.castSucc))
    (W : DiscreteChannel (X t.succ) (Y t.succ)) (xNext : X t.succ) (yNext : Y t.succ) :
    beliefBayesUpdate src t belief W yNext xNext *
        channelOutputPMF (beliefPredictedInput src t belief) W yNext =
      beliefPredictedInput src t belief xNext * W xNext yNext := by
  let pIn := beliefPredictedInput src t belief
  rw [beliefBayesUpdate_def]
  split_ifs with hpy
  · have hsum0 : ∑ x : X t.succ, pIn x * W x yNext = 0 := by
      simpa [channelOutputPMF_apply_fintype, pIn] using hpy
    have hterm0 : pIn xNext * W xNext yNext = 0 := nonpos_iff_eq_zero.mp (le_trans
      (Finset.single_le_sum (f := fun x ↦ pIn x * W x yNext) (fun _ _ ↦ bot_le)
        (Finset.mem_univ xNext))
      hsum0.le)
    change _ * channelOutputPMF pIn W yNext = _
    rw [hpy, mul_zero, hterm0]
  · change (PMF.ofFintype (fun x ↦ pIn x * W x yNext / channelOutputPMF pIn W yNext) _) xNext *
        channelOutputPMF pIn W yNext =
      pIn xNext * W xNext yNext
    rw [PMF.ofFintype_apply]
    exact ENNReal.div_mul_cancel hpy ((channelOutputPMF pIn W).apply_ne_top yNext)

/-- Marginal stagewise joint distribution $P_t(x_{t+1}, y_{t+1})$ induced by output marginal
`pYPrev : PMF (Y t.castSucc)`, observation-indexed beliefs `belief`, and policies `W`. -/
def marginalStageJointPMF {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) (pYPrev : PMF (Y t.castSucc))
    (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    PMF (X t.succ × Y t.succ) :=
  pYPrev.bind fun yPrev ↦
    channelJointPMF (beliefPredictedInput src t (belief yPrev)) (W yPrev)

lemma marginalStageJointPMF_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) (pYPrev : PMF (Y t.castSucc))
    (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    marginalStageJointPMF src t pYPrev belief W = pYPrev.bind fun yPrev ↦
      channelJointPMF (beliefPredictedInput src t (belief yPrev)) (W yPrev) := rfl

lemma marginalStageJointPMF_apply {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (Y t.castSucc)]
    (pYPrev : PMF (Y t.castSucc)) (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (xNext : X t.succ) (yNext : Y t.succ) :
    marginalStageJointPMF src t pYPrev belief W (xNext, yNext) =
      ∑ yPrev : Y t.castSucc,
        pYPrev yPrev * (beliefPredictedInput src t (belief yPrev) xNext * W yPrev xNext yNext) := by
  rw [marginalStageJointPMF_def, PMF.bind_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun yPrev _ ↦ by rw [channelJointPMF_apply]

lemma marginalStageJointPMF_snd_apply {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)]
    (pYPrev : PMF (Y t.castSucc)) (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) (yNext : Y t.succ) :
    (marginalStageJointPMF src t pYPrev belief W).map Prod.snd yNext =
      ∑ xNext : X t.succ, marginalStageJointPMF src t pYPrev belief W (xNext, yNext) := by
  rw [PMF.map_apply, tsum_prod']
  trans ∑' xNext : X t.succ, marginalStageJointPMF src t pYPrev belief W (xNext, yNext)
  · refine tsum_congr fun xNext ↦ ?_
    classical
    rw [tsum_eq_single yNext]
    · simp
    · intro y hy; simp [hy.symm]
  · exact tsum_fintype _

lemma marginalBayesUpdate_sum_aux {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)]
    (pYPrev : PMF (Y t.castSucc)) (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) (yNext : Y t.succ)
    (hpy : (marginalStageJointPMF src t pYPrev belief W).map Prod.snd yNext ≠ 0) :
    ∑ xNext : X t.succ,
      marginalStageJointPMF src t pYPrev belief W (xNext, yNext) /
        (marginalStageJointPMF src t pYPrev belief W).map Prod.snd yNext = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul,
    ← marginalStageJointPMF_snd_apply src t pYPrev belief W yNext, ← div_eq_mul_inv]
  exact ENNReal.div_self hpy
    (((marginalStageJointPMF src t pYPrev belief W).map Prod.snd).apply_ne_top yNext)

/-- Exact `pYPrev`-weighted marginal posterior Bayes belief recursion
$P_{t+1}^o(x_t \mid y_t) = P_t(x_t, y_t) / P_t(y_t)$ (`main.tex:352-355`), repairing the omitted
$P_t(y_{t-1})$ weight inside the marginalization sums over $y_{t-1}$ and falling back to uniform
on null outputs. -/
def marginalBayesUpdate {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Nonempty (X t.succ)]
    (pYPrev : PMF (Y t.castSucc)) (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (yNext : Y t.succ) : PMF (X t.succ) :=
  if hpy : (marginalStageJointPMF src t pYPrev belief W).map Prod.snd yNext = 0 then
    PMF.uniformFintype (X t.succ)
  else
    PMF.ofFintype
      (fun xNext ↦ marginalStageJointPMF src t pYPrev belief W (xNext, yNext) /
        (marginalStageJointPMF src t pYPrev belief W).map Prod.snd yNext)
      (marginalBayesUpdate_sum_aux src t pYPrev belief W yNext hpy)

lemma marginalBayesUpdate_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Nonempty (X t.succ)]
    (pYPrev : PMF (Y t.castSucc)) (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (yNext : Y t.succ) :
    marginalBayesUpdate src t pYPrev belief W yNext =
      if hpy : (marginalStageJointPMF src t pYPrev belief W).map Prod.snd yNext = 0 then
        PMF.uniformFintype (X t.succ)
      else
        PMF.ofFintype
          (fun xNext ↦ marginalStageJointPMF src t pYPrev belief W (xNext, yNext) /
            (marginalStageJointPMF src t pYPrev belief W).map Prod.snd yNext)
          (marginalBayesUpdate_sum_aux src t pYPrev belief W yNext hpy) := rfl

/-- Bayes product identity for `marginalBayesUpdate`:
$P_{t+1}^o(x_{t+1} \mid y_{t+1}) P_{t+1}(y_{t+1}) = P_{t+1}(x_{t+1}, y_{t+1})$. -/
theorem marginalBayesUpdate_mul_outputProb {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Nonempty (X t.succ)]
    (pYPrev : PMF (Y t.castSucc)) (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (xNext : X t.succ) (yNext : Y t.succ) :
    marginalBayesUpdate src t pYPrev belief W yNext xNext *
        (marginalStageJointPMF src t pYPrev belief W).map Prod.snd yNext =
      marginalStageJointPMF src t pYPrev belief W (xNext, yNext) := by
  let pJoint := marginalStageJointPMF src t pYPrev belief W
  let pOut := pJoint.map Prod.snd
  rw [marginalBayesUpdate_def]
  split_ifs with hpy
  · have hsum0 : ∑ x : X t.succ, pJoint (x, yNext) = 0 := by
      simpa [marginalStageJointPMF_snd_apply, pJoint] using hpy
    have hterm0 : pJoint (xNext, yNext) = 0 := nonpos_iff_eq_zero.mp (le_trans
      (Finset.single_le_sum (f := fun x ↦ pJoint (x, yNext)) (fun _ _ ↦ bot_le)
        (Finset.mem_univ xNext))
      hsum0.le)
    change _ * pOut yNext = pJoint (xNext, yNext)
    rw [hpy, mul_zero, hterm0]
  · change (PMF.ofFintype (fun x ↦ pJoint (x, yNext) / pOut yNext) _) xNext * pOut yNext =
      pJoint (xNext, yNext)
    rw [PMF.ofFintype_apply]
    exact ENNReal.div_mul_cancel hpy (pOut.apply_ne_top yNext)

lemma unweightedBayesUpdate_sum_aux {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n)
    [Fintype (Y t.castSucc)] [Fintype (X t.succ)]
    (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (yNext : Y t.succ)
    (hden : (∑ xNext : X t.succ, ∑ yPrev : Y t.castSucc,
      beliefPredictedInput src t (belief yPrev) xNext * W yPrev xNext yNext) ≠ 0) :
    ∑ xNext : X t.succ,
      (∑ yPrev : Y t.castSucc,
        beliefPredictedInput src t (belief yPrev) xNext * W yPrev xNext yNext) /
        (∑ x' : X t.succ, ∑ yPrev : Y t.castSucc,
          beliefPredictedInput src t (belief yPrev) x' * W yPrev x' yNext) = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  refine ENNReal.div_self hden (ne_of_lt (ENNReal.sum_lt_top.mpr fun x _ ↦
    ENNReal.sum_lt_top.mpr fun y _ ↦ ENNReal.mul_lt_top
      ((beliefPredictedInput src t (belief y)).apply_lt_top x) ((W y x).apply_lt_top yNext)))

/-- Literal unweighted Bayes update printed in `main.tex:354`, omitting the `pYPrev` marginal
weight inside both sums over `Y t.castSucc`, falling back to uniform on zero sums. -/
def unweightedBayesUpdate {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n)
    [Fintype (Y t.castSucc)] [Fintype (X t.succ)] [Nonempty (X t.succ)]
    (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (yNext : Y t.succ) : PMF (X t.succ) :=
  let num : X t.succ → ℝ≥0∞ := fun xNext ↦
    ∑ yPrev : Y t.castSucc, beliefPredictedInput src t (belief yPrev) xNext * W yPrev xNext yNext
  let den : ℝ≥0∞ := ∑ xNext : X t.succ, num xNext
  if hden : den = 0 then
    PMF.uniformFintype (X t.succ)
  else
    PMF.ofFintype (fun xNext ↦ num xNext / den)
      (unweightedBayesUpdate_sum_aux src t belief W yNext hden)

lemma unweightedBayesUpdate_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n)
    [Fintype (Y t.castSucc)] [Fintype (X t.succ)] [Nonempty (X t.succ)]
    (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (yNext : Y t.succ) :
    unweightedBayesUpdate src t belief W yNext =
      let num : X t.succ → ℝ≥0∞ := fun xNext ↦ ∑ yPrev : Y t.castSucc,
        beliefPredictedInput src t (belief yPrev) xNext * W yPrev xNext yNext
      let den : ℝ≥0∞ := ∑ xNext : X t.succ, num xNext
      if hden : den = 0 then PMF.uniformFintype (X t.succ)
      else PMF.ofFintype (fun xNext ↦ num xNext / den)
        (unweightedBayesUpdate_sum_aux src t belief W yNext hden) := rfl

/-- When `pYPrev` is uniform on `Y t.castSucc`, `marginalBayesUpdate` agrees identically with
`unweightedBayesUpdate`. -/
theorem marginalBayesUpdate_uniform_eq_unweighted {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n)
    [Fintype (Y t.castSucc)] [Nonempty (Y t.castSucc)]
    [Fintype (X t.succ)] [Nonempty (X t.succ)]
    (belief : Y t.castSucc → PMF (X t.castSucc))
    (W : Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    marginalBayesUpdate src t (PMF.uniformFintype (Y t.castSucc)) belief W =
      unweightedBayesUpdate src t belief W := by
  ext yNext xNext
  let c : ℝ≥0∞ := (Fintype.card (Y t.castSucc) : ℝ≥0∞)⁻¹
  have hc0 : c ≠ 0 := by simp [c, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]
  have hctop : c ≠ ⊤ := by simp [c, ENNReal.inv_eq_top, Nat.cast_eq_zero, Fintype.card_ne_zero]
  let num : X t.succ → ℝ≥0∞ := fun x ↦
    ∑ yPrev : Y t.castSucc, beliefPredictedInput src t (belief yPrev) x * W yPrev x yNext
  let den : ℝ≥0∞ := ∑ x : X t.succ, num x
  have hj : ∀ x : X t.succ,
      marginalStageJointPMF src t (PMF.uniformFintype (Y t.castSucc)) belief W (x, yNext) =
        c * num x := fun x ↦ by
    rw [marginalStageJointPMF_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun yPrev _ ↦ by rw [PMF.uniformFintype_apply]
  have ho :
      (marginalStageJointPMF src t (PMF.uniformFintype (Y t.castSucc)) belief W).map Prod.snd
          yNext = c * den := by
    rw [marginalStageJointPMF_snd_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hj x
  rw [marginalBayesUpdate_def, unweightedBayesUpdate_def]
  dsimp only
  simp only [ho]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ((mul_eq_zero.mp h1).resolve_left hc0))
  · exact False.elim (h1 (h2 ▸ mul_zero c))
  · simp only [PMF.ofFintype_apply, hj xNext]
    exact ENNReal.mul_div_mul_left (num xNext) den hc0 hctop

/-- Strictly positive counterexample showing that the literal unweighted expression
`unweightedBayesUpdate` in `main.tex:354` diverges from the true marginal posterior
`marginalBayesUpdate` when `pYPrev = channelOutputPMF src.init W₀` is non-uniform. -/
theorem unweightedBayesUpdate_ne_marginalBayesUpdate :
    ∃ (src : MarkovSource 1 (fun _ ↦ Bool)) (W₀ : DiscreteChannel Bool Bool)
      (belief : Bool → PMF Bool) (W : Bool → DiscreteChannel Bool Bool),
      (∀ x, src.init x ≠ 0) ∧ (∀ x x', src.step 0 x x' ≠ 0) ∧
      (∀ y x, belief y x ≠ 0) ∧ (∀ y x y', W y x y' ≠ 0) ∧
      (∀ y, channelOutputPMF src.init W₀ y ≠ 0) ∧
      unweightedBayesUpdate (Y := fun _ ↦ Bool) src 0 belief W ≠
        marginalBayesUpdate (Y := fun _ ↦ Bool) src 0 (channelOutputPMF src.init W₀) belief W := by
  let b14 := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
  let b16 := binarySymmetricChannel (1 / 6) (by norm_num) (by norm_num)
  let src : MarkovSource 1 (fun _ ↦ Bool) := ⟨b14 false, fun _ ↦ b14⟩
  let W₀ : DiscreteChannel Bool Bool := b16
  let belief : Bool → PMF Bool := b14
  let W : Bool → DiscreteChannel Bool Bool := fun _ ↦ b14
  have hb14 : ∀ a b, b14 a b ≠ 0 := fun a b ↦ by
    cases a <;> cases b <;> simp [b14, binarySymmetricChannel_apply] <;> norm_num
  have hpY : ∀ y, (channelOutputPMF src.init W₀ y).toReal = if y then 1 / 3 else 2 / 3 := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
    dsimp only [src, W₀, b14, b16]
    simp_rw [toReal_binarySymmetricChannel_apply]
    cases y <;> simp <;> norm_num
  have hpY_ne : ∀ y, channelOutputPMF src.init W₀ y ≠ 0 := fun y h ↦ by
    have hy := hpY y; rw [h, ENNReal.toReal_zero] at hy; split_ifs at hy <;> norm_num at hy
  refine ⟨src, W₀, belief, W, hb14 false, hb14, hb14, fun _ ↦ hb14, hpY_ne, fun heq ↦ ?_⟩
  have hpred (yPrev xNext : Bool) :
      (beliefPredictedInput src 0 (belief yPrev) xNext).toReal =
        if yPrev = xNext then 5 / 8 else 3 / 8 := by
    rw [toReal_beliefPredictedInput_apply, Fintype.sum_bool]
    dsimp only [src, belief, b14]
    simp_rw [toReal_binarySymmetricChannel_apply]
    cases yPrev <;> cases xNext <;> simp <;> norm_num
  let pJoint := marginalStageJointPMF (Y := fun _ ↦ Bool)
    src 0 (channelOutputPMF src.init W₀) belief W
  have hjoint (x : Bool) : (pJoint (x, false)).toReal = if x then 11 / 96 else 13 / 32 := by
    dsimp only [pJoint]
    rw [marginalStageJointPMF_apply, ENNReal.toReal_sum (fun yPrev _ ↦ ENNReal.mul_ne_top
      ((channelOutputPMF src.init W₀).apply_ne_top yPrev) (ENNReal.mul_ne_top
        ((beliefPredictedInput src 0 (belief yPrev)).apply_ne_top x)
        ((W yPrev x).apply_ne_top false)))]
    simp_rw [ENNReal.toReal_mul, Fintype.sum_bool, hpY, hpred]
    dsimp only [W, b14]
    simp_rw [toReal_binarySymmetricChannel_apply]
    cases x <;> norm_num
  have hout0 : (pJoint.map Prod.snd false).toReal = 25 / 48 := by
    have hsnd : (pJoint.map Prod.snd) false = ∑ x : Bool, pJoint (x, false) :=
      marginalStageJointPMF_snd_apply (Y := fun _ ↦ Bool)
        src 0 (channelOutputPMF src.init W₀) belief W false
    rw [hsnd, ENNReal.toReal_sum (fun x _ ↦ pJoint.apply_ne_top (x, false)), Fintype.sum_bool]
    change (pJoint (true, false)).toReal + (pJoint (false, false)).toReal = _
    rw [hjoint false, hjoint true]
    norm_num
  have hmul : (marginalBayesUpdate (Y := fun _ ↦ Bool)
      src 0 (channelOutputPMF src.init W₀) belief W false false).toReal *
      (pJoint.map Prod.snd false).toReal = (pJoint (false, false)).toReal := by
    have hm := congrArg ENNReal.toReal (marginalBayesUpdate_mul_outputProb (Y := fun _ ↦ Bool)
      src 0 (channelOutputPMF src.init W₀) belief W false false)
    rwa [ENNReal.toReal_mul] at hm
  let num : Bool → ℝ≥0∞ := fun x ↦
    ∑ yPrev : Bool, beliefPredictedInput src 0 (belief yPrev) x * W yPrev x false
  let den : ℝ≥0∞ := ∑ x : Bool, num x
  have hnum (x : Bool) : (num x).toReal = if x then 1 / 4 else 3 / 4 := by
    dsimp only [num]
    rw [ENNReal.toReal_sum (fun yPrev _ ↦ ENNReal.mul_ne_top
      ((beliefPredictedInput src 0 (belief yPrev)).apply_ne_top x)
      ((W yPrev x).apply_ne_top false))]
    simp_rw [ENNReal.toReal_mul, Fintype.sum_bool, hpred]
    dsimp only [W, b14]
    simp_rw [toReal_binarySymmetricChannel_apply]
    cases x <;> norm_num
  have hden_toReal : den.toReal = 1 := by
    dsimp only [den]
    rw [ENNReal.toReal_sum (fun x _ ↦ ne_of_lt (ENNReal.sum_lt_top.mpr fun yPrev _ ↦
      ENNReal.mul_lt_top ((beliefPredictedInput src 0 (belief yPrev)).apply_lt_top x)
        ((W yPrev x).apply_lt_top false))), Fintype.sum_bool]
    change (num true).toReal + (num false).toReal = 1
    rw [hnum false, hnum true]
    norm_num
  have hden0 : den ≠ 0 := fun h ↦ by simp [h] at hden_toReal
  have hunw : (unweightedBayesUpdate (Y := fun _ ↦ Bool) src 0 belief W false false).toReal =
      3 / 4 := by
    rw [unweightedBayesUpdate_def]
    dsimp only
    split_ifs with h
    · exact False.elim (hden0 h)
    · rw [PMF.ofFintype_apply, ENNReal.toReal_div, hnum false, hden_toReal, div_one]
      norm_num
  have hpt : (unweightedBayesUpdate (Y := fun _ ↦ Bool) src 0 belief W false false).toReal =
      (marginalBayesUpdate (Y := fun _ ↦ Bool)
        src 0 (channelOutputPMF src.init W₀) belief W false false).toReal :=
    congrArg (fun f ↦ (f false false).toReal) heq
  rw [← hpt, hunw, hout0, hjoint false] at hmul
  norm_num at hmul

/-- Backward dynamic programming value function $R_{t+1}(D_{t+1}[y_t, P_{t+1}^o])$
(`\eqref{DP-time-n}`, `\eqref{DP-time-t}`) defined as the infimum of `stageLagrangian` over all
discrete channels $W : \mathcal{X}_{t+1} \to \mathrm{PMF}(\mathcal{Y}_{t+1})$. -/
def dpCostToGo {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) : ℝ :=
  sInf (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
    stageLagrangian src ρ t belief s D_stage costToGoNext W)

/-- Definitional unfolding of `dpCostToGo`. -/
lemma dpCostToGo_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) :
    dpCostToGo src ρ t belief s D_stage costToGoNext =
      sInf (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
        stageLagrangian src ρ t belief s D_stage costToGoNext W) := rfl

lemma sum_mul_toReal_ge_neg_sum_abs {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : DiscreteChannel α β) (f : α → β → ℝ) :
    -(∑ x : α, ∑ y : β, |f x y|) ≤
      ∑ x : α, ∑ y : β, (p x).toReal * (W x y).toReal * f x y := by
  simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  have hpx : (p x).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
  have hwy : (W x y).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one y)
  have hc_nn : 0 ≤ (p x).toReal * (W x y).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hc_le : (p x).toReal * (W x y).toReal ≤ 1 :=
    (mul_le_mul hpx hwy ENNReal.toReal_nonneg zero_le_one).trans_eq (one_mul 1)
  calc -|f x y| = 1 * (-|f x y|) := (one_mul _).symm
    _ ≤ ((p x).toReal * (W x y).toReal) * (-|f x y|) := by nlinarith [abs_nonneg (f x y)]
    _ ≤ (p x).toReal * (W x y).toReal * f x y :=
        mul_le_mul_of_nonneg_left (neg_abs_le (f x y)) hc_nn

theorem bddBelow_stageLagrangian_range {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) :
    BddBelow (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
      stageLagrangian src ρ t belief s D_stage costToGoNext W) := by
  let f : X t.succ → Y t.succ → ℝ := fun xNext yNext ↦
    costToGoNext yNext - s * ρ t.succ xNext yNext
  refine ⟨s * D_stage - ∑ xNext : X t.succ, ∑ yNext : Y t.succ, |f xNext yNext|, ?_⟩
  rintro _ ⟨W, rfl⟩
  dsimp only
  have hmi : 0 ≤ beliefCondMutualInfo src t belief W := beliefCondMutualInfo_nonneg src t belief W
  have hrew : stageLagrangian src ρ t belief s D_stage costToGoNext W =
      beliefCondMutualInfo src t belief W + s * D_stage +
        ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
          (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
            f xNext yNext := by
    rw [stageLagrangian_def, beliefCondDistortion_def, mul_sub, Finset.mul_sum]
    simp_rw [Finset.mul_sum, f]
    have hsub : (∑ x : X t.succ, ∑ y : Y t.succ,
          (beliefPredictedInput src t belief x).toReal * (W x y).toReal * costToGoNext y) -
        ∑ x : X t.succ, ∑ y : Y t.succ, s *
          ((beliefPredictedInput src t belief x).toReal * (W x y).toReal * ρ t.succ x y) =
        ∑ x : X t.succ, ∑ y : Y t.succ,
          (beliefPredictedInput src t belief x).toReal * (W x y).toReal *
            (costToGoNext y - s * ρ t.succ x y) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  linarith [sum_mul_toReal_ge_neg_sum_abs (beliefPredictedInput src t belief) W f]

theorem dpCostToGo_le_stageLagrangian_univ {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    dpCostToGo src ρ t belief s D_stage costToGoNext ≤
      stageLagrangian src ρ t belief s D_stage costToGoNext W :=
  csInf_le (bddBelow_stageLagrangian_range src ρ t belief s D_stage costToGoNext) ⟨W, rfl⟩

end LagrangianAndDP

end Papers.arxiv_2411_11698
